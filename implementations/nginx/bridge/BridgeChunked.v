(** * nginx chunked bodies: the fv-http model is what the C code computes.

    Two models of [ngx_http_parse_chunked] exist:
    - [NgxChunked.ngx_chunked] (fv-http), read from the source by hand,
      with the request-body caller's data copy folded in; [ngx_refines]
      and the profile theorems are stated about it;
    - [SpecChunked.chunked] (fv-nginx, pinned in [bridge/nginx/]), one
      call of the C function, which the VST proof
      [Verif_chunked.body_ngx_http_parse_chunked] shows the compiled C
      code computes.

    [caller] is the request-body caller ([ngx_http_request_body_chunked_filter])
    on one buffer that holds the whole input: call the parser; on [NGX_OK]
    take [ctx->size] data bytes (or ask for more if the buffer has fewer),
    leave [ctx->state] at [sw_chunk_data] with [ctx->size = 0] and call
    again; [NGX_DONE] ends the body, [NGX_AGAIN] asks for more, anything
    else is an error.  [keep_trailers] is 0 on this path.

    [chunked_bridge]: [caller] and [NgxChunked.ngx_chunked lim] agree on
    every input: same body, same remainder, same errors, same "need more",
    for [lim = NGX_MAX_OFF_T_VALUE / 16] (64-bit [off_t]). *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Deviation NgxChunked.
From FvNgxBridge Require ReqLineStep.
From NginxFV Require SpecChunked.
Import ListNotations.
Local Open Scope nat_scope.

Module C := NginxFV.SpecChunked.
Notation bz := ReqLineStep.bz.
Notation zs := ReqLineStep.zs.

(** ** The caller *)

Inductive cres := CDone (body rest : list Z) | CErr | CAgain.

Fixpoint caller (fuel : nat) (s : list Z) (pos : Z) (q : C.cst) (sz : Z) (body : list Z) : cres :=
  match fuel with
  | 0 => CAgain
  | S f =>
      let r := C.chunked false s pos q sz in
      if (C.r_rc r =? C.NGX_OK)%Z then
        match C.r_pos r with
        | Some k =>
            if (Z.of_nat (length s) - k <? C.r_size r)%Z then CAgain
            else caller f s (k + C.r_size r)%Z C.CData 0
                   (body ++ firstn (Z.to_nat (C.r_size r)) (skipn (Z.to_nat k) s))
        | None => CErr
        end
      else if (C.r_rc r =? C.NGX_DONE)%Z then
        match C.r_pos r with Some k => CDone body (skipn (Z.to_nat k) s) | None => CErr end
      else if (C.r_rc r =? C.NGX_AGAIN)%Z then CAgain
      else CErr
  end.

Definition lift (body : list Z) (o : nres) : cres :=
  match o with
  | NDone b r => CDone (body ++ zs b) (zs r)
  | NError => CErr
  | NAgain => CAgain
  end.

(** The states, named alike. *)
Definition cm (st : nst) : C.cst :=
  match st with
  | StChunkStart => C.CStart | StChunkSize => C.CSize | StChunkExt => C.CExt
  | StChunkExtAD => C.CExtAlmost | StChunkData => C.CData | StAfterData => C.CAfter
  | StAfterDataAD => C.CAfterAlmost | StLastExt => C.CLastExt | StLastExtAD => C.CLastExtAlmost
  | StTrailer => C.CTrailer | StTrailerAD => C.CTrailerAlmost | StTrailerHdr => C.CTHeader
  | StTrailerHdrAD => C.CTHeaderAlmost
  end.

(** ** Bytes *)

Definition hexz (z : Z) : option Z :=
  if C.is_digit z then Some (z - 48)%Z
  else if C.is_hexl z then Some (Z.lor z 32 - 87)%Z else None.

Lemma hexz_corr c : hexz (bz c) = option_map Z.of_nat (hexval c).
Proof. destruct c; vm_compute; reflexivity. Qed.

Lemma eq13 c : (bz c =? 13)%Z = byte_eqb c CR.
Proof. destruct c; reflexivity. Qed.

Lemma eq10 c : (bz c =? 10)%Z = byte_eqb c LF.
Proof. destruct c; reflexivity. Qed.

Lemma ext_corr c : C.is_ext (bz c) = ext_start c.
Proof. destruct c; reflexivity. Qed.

Lemma C_step_start kt sz z :
  C.step kt C.CStart sz z = match hexz z with Some v => C.RCont C.CSize v | None => C.RInval end.
Proof. unfold C.step, hexz. destruct (C.is_digit z), (C.is_hexl z); reflexivity. Qed.

Lemma C_step_size kt sz z :
  C.step kt C.CSize sz z =
  if (sz >? C.MAXOFF / 16)%Z then C.RInval else
  match hexz z with
  | Some v => C.RCont C.CSize (sz * 16 + v)
  | None =>
      if (sz =? 0)%Z then
        (if (z =? 13)%Z then C.RCont C.CLastExtAlmost sz
         else if C.is_ext z then C.RCont C.CLastExt sz else C.RInval)
      else
        (if (z =? 13)%Z then C.RCont C.CExtAlmost sz
         else if C.is_ext z then C.RCont C.CExt sz else C.RInval)
  end.
Proof. unfold C.step, hexz. destruct (C.is_digit z), (C.is_hexl z); reflexivity. Qed.

(** ** The size limit *)

Section Lim.
Variable lim : nat.
Hypothesis Hlim : Z.of_nat lim = (C.MAXOFF / 16)%Z.

Lemma gt_lim size : (Z.of_nat size >? C.MAXOFF / 16)%Z = (lim <? size).
Proof.
  rewrite <- Hlim. apply eq_true_iff_eq. rewrite Z.gtb_ltb, Z.ltb_lt, Nat.ltb_lt. lia.
Qed.

Lemma cap_corr size : (Z.of_nat size >? C.MAXOFF - 9)%Z = (size_cap lim <? size).
Proof.
  assert (E : (C.MAXOFF - 9 = 16 * (C.MAXOFF / 16) + 6)%Z) by (vm_compute; reflexivity).
  rewrite E, <- Hlim. unfold size_cap.
  apply eq_true_iff_eq. rewrite Z.gtb_ltb, Z.ltb_lt, Nat.ltb_lt. lia.
Qed.

Lemma z0 n : (Z.of_nat n =? 0)%Z = (n =? 0).
Proof. destruct n; reflexivity. Qed.

(** What [ctx->size] can be in each state. *)
Definition Inv (st : nst) (size : nat) : Prop :=
  match st with
  | StChunkExt | StChunkExtAD | StChunkData => 0 < size <= lim
  | _ => True
  end.

Lemma step_inv st size c st' s' :
  Inv st size -> ngx_step lim st size c = SNext st' s' -> Inv st' s'.
Proof.
  intros Hi H. destruct st; cbn [ngx_step] in H; unfold skip_byte, lf_byte in H;
  repeat match type of H with
  | context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E
  | context [match hexval c with _ => _ end] => destruct (hexval c)
  end;
  try discriminate; injection H as <- <-; cbn [Inv] in *; auto;
  rewrite ?Nat.ltb_ge, ?Nat.eqb_neq in *; lia.
Qed.

Lemma step_corr st size c : st <> StChunkData ->
  C.step false (cm st) (Z.of_nat size) (bz c) =
  match ngx_step lim st size c with
  | SNext st' s' => C.RCont (cm st') (Z.of_nat s')
  | SDone => C.RDone
  | SInvalid => C.RInval
  end.
Proof.
  intros Hd. destruct st; [| | | |congruence| | | | | | | |]; cbn [cm ngx_step];
    rewrite ?C_step_start, ?C_step_size, ?hexz_corr, ?gt_lim, ?z0; cbn [C.step];
    rewrite ?eq13, ?eq10, ?ext_corr; unfold skip_byte, lf_byte.
  - destruct (hexval c); reflexivity.
  - destruct (lim <? size); [reflexivity|]. destruct (hexval c); cbn [option_map].
    + f_equal. lia.
    + destruct (size =? 0), (byte_eqb c CR), (ext_start c); reflexivity.
  - destruct (byte_eqb c CR), (byte_eqb c LF); reflexivity.
  - destruct (byte_eqb c LF); reflexivity.
  - destruct (byte_eqb c CR); reflexivity.
  - destruct (byte_eqb c LF); reflexivity.
  - destruct (byte_eqb c CR), (byte_eqb c LF); reflexivity.
  - destruct (byte_eqb c LF); reflexivity.
  - destruct (byte_eqb c CR), (byte_eqb c LF); reflexivity.
  - destruct (byte_eqb c LF); reflexivity.
  - destruct (byte_eqb c CR), (byte_eqb c LF); reflexivity.
  - destruct (byte_eqb c LF); reflexivity.
Qed.

Lemma adjust_inv st size : Inv st size -> C.adjust (cm st) (Z.of_nat size) = cm st.
Proof.
  destruct st; cbn; auto. intros [H _]. rewrite z0. destruct size; [lia|reflexivity].
Qed.

Lemma skipn_zs k x : skipn k (zs x) = zs (skipn k x).
Proof. apply skipn_map. Qed.

Lemma caller_data0 g s p b : caller g s p C.CData 0 b = caller g s p C.CAfter 0 b.
Proof. destruct g; reflexivity. Qed.

(** ** The simulation *)

Lemma chunked_byte x k st size :
  st <> StChunkData -> Inv st size -> k < length x ->
  C.chunked false (zs x) (Z.of_nat k) (cm st) (Z.of_nat size) =
  match ngx_step lim st size (nth k x x00) with
  | SNext st' s' => C.chunked false (zs x) (Z.of_nat (S k)) (cm st') (Z.of_nat s')
  | SDone => C.finish (C.ODone (Z.of_nat k) (Z.of_nat size))
  | SInvalid => C.finish (C.OInval (Z.of_nat size))
  end.
Proof.
  intros Hd Hi Hk. unfold C.chunked at 1.
  rewrite Nat2Z.id, (adjust_inv _ _ Hi), skipn_zs, (ReqLineStep.skipn_cons_nth x k Hk).
  change (zs (nth k x x00 :: skipn (S k) x)) with (bz (nth k x x00) :: zs (skipn (S k) x)).
  cbn [C.run]. rewrite (step_corr _ _ _ Hd).
  destruct (ngx_step lim st size (nth k x x00)) as [st' s'| |] eqn:E; try reflexivity.
  pose proof (step_inv _ _ _ _ _ Hi E) as Hi'.
  unfold C.chunked. rewrite Nat2Z.id, (adjust_inv _ _ Hi'), skipn_zs.
  replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) by lia. reflexivity.
Qed.

Lemma caller_byte g x k st size body :
  st <> StChunkData -> Inv st size -> k < length x ->
  caller (S g) (zs x) (Z.of_nat k) (cm st) (Z.of_nat size) body =
  match ngx_step lim st size (nth k x x00) with
  | SNext st' s' => caller (S g) (zs x) (Z.of_nat (S k)) (cm st') (Z.of_nat s') body
  | SDone => CDone body (zs (skipn (S k) x))
  | SInvalid => CErr
  end.
Proof.
  intros Hd Hi Hk. cbn [caller]. rewrite (chunked_byte x k st size Hd Hi Hk).
  destruct (ngx_step lim st size (nth k x x00)); try reflexivity.
  rewrite <- skipn_zs. replace (S k) with (Z.to_nat (Z.of_nat k + 1)) by lia. reflexivity.
Qed.

Lemma sim x : forall f st size k g body,
  Inv st size -> k <= length x -> length x - k < f -> length x - k < g ->
  caller g (zs x) (Z.of_nat k) (cm st) (Z.of_nat size) body =
  lift body (ngx_run lim f st size (skipn k x)).
Proof.
  induction f as [|f IH]; intros st size k g body Hi Hk Hf Hg; [lia|].
  destruct g as [|g]; [lia|].
  destruct (Nat.eq_dec k (length x)) as [->|Hlt].
  - (* the buffer ends: the check after the loop *)
    cbn [caller]. unfold C.chunked.
    rewrite Nat2Z.id, (adjust_inv _ _ Hi), skipn_zs, skipn_all.
    change (zs []) with (@nil Z). cbn [C.run C.finish]. rewrite cap_corr.
    destruct st; cbn [ngx_run];
      try (assert (Hc : (size_cap lim <? size) = false)
             by (apply Nat.ltb_ge; unfold size_cap; cbn [Inv] in Hi; lia); rewrite Hc;
           destruct (Nat.ltb_spec (length (@nil byte)) size); [|cbn in *; lia]);
      destruct (size_cap lim <? size); reflexivity.
  - assert (Hk' : k < length x) by lia.
    destruct st.
    5: { (* chunk data: the caller takes [ctx->size] bytes *)
      cbn [caller]. unfold C.chunked. rewrite Nat2Z.id, (adjust_inv _ _ Hi), skipn_zs.
      destruct (skipn k x) as [|c y] eqn:Ey.
      { apply (f_equal (@length _)) in Ey. rewrite length_skipn in Ey. cbn in Ey. lia. }
      assert (HL : length (c :: y) = length x - k) by (rewrite <- Ey, length_skipn; reflexivity).
      change (zs (c :: y)) with (bz c :: zs y).
      cbn [cm C.run C.step C.finish].
      assert (Hc : (size_cap lim <? size) = false)
        by (apply Nat.ltb_ge; unfold size_cap; cbn [Inv] in Hi; lia).
      rewrite cap_corr, Hc. cbn [C.r_rc C.r_pos C.r_size]. rewrite Z.eqb_refl.
      rewrite !Nat2Z.id, skipn_zs, Ey. change (bz c :: zs y) with (zs (c :: y)).
      cbn [ngx_run].
      replace (Z.of_nat (length (zs x)) - Z.of_nat k <? Z.of_nat size)%Z with (length (c :: y) <? size)
        by (unfold ReqLineStep.zs; rewrite length_map, HL;
            apply eq_true_iff_eq; rewrite Z.ltb_lt, Nat.ltb_lt; lia).
      destruct (Nat.ltb_spec (length (c :: y)) size) as [Hs|Hs]; [reflexivity|].
      rewrite caller_data0, <- Nat2Z.inj_add.
      transitivity (lift (body ++ firstn size (zs (c :: y)))
                         (ngx_run lim f StAfterData 0 (skipn (k + size) x))).
      { apply (IH StAfterData 0 (k + size) g); cbn [Inv] in *; [exact I|lia|lia|lia]. }
      rewrite <- Ey, skipn_skipn, Nat.add_comm, Ey.
      unfold ReqLineStep.zs. rewrite firstn_map.
      destruct (ngx_run lim f StAfterData 0 (skipn (size + k) x)); cbn [lift]; try reflexivity.
      unfold ReqLineStep.zs. rewrite map_app, app_assoc. reflexivity. }
    all: rewrite caller_byte by (assumption || discriminate);
      rewrite (ReqLineStep.skipn_cons_nth x k Hk'); cbn [ngx_run];
      destruct (ngx_step lim _ size (nth k x x00)) eqn:E;
      [ apply IH; [eapply step_inv; eassumption | lia | lia | lia]
      | cbn [lift]; change (zs []) with (@nil Z); rewrite app_nil_r; reflexivity
      | reflexivity ].
Qed.

(** ** The theorem *)

Theorem chunked_bridge x :
  caller (S (length x)) (zs x) 0 C.CStart 0 [] = lift [] (ngx_chunked lim x).
Proof.
  unfold ngx_chunked. apply (sim x (S (length x)) StChunkStart 0 0 (S (length x)) []); cbn; lia.
Qed.

Corollary chunked_bridge_cases x :
  match ngx_chunked lim x with
  | NDone b r => caller (S (length x)) (zs x) 0 C.CStart 0 [] = CDone (zs b) (zs r)
  | NError => caller (S (length x)) (zs x) 0 C.CStart 0 [] = CErr
  | NAgain => caller (S (length x)) (zs x) 0 C.CStart 0 [] = CAgain
  end.
Proof. rewrite chunked_bridge. destruct (ngx_chunked lim x); reflexivity. Qed.

End Lim.

Print Assumptions chunked_bridge.
