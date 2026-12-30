(** * CC07: the request-body callers, composed

    nginx reads a chunked body with [ngx_http_request_body_chunked_filter]:
    it calls [ngx_http_parse_chunked] on the bytes from [b->pos]; on
    NGX_AGAIN it waits for more bytes; on NGX_OK ([sw_chunk_data], the
    chunk's size in [ctx->size]) it takes what of the chunk's data the
    buffer holds, lowers [ctx->size] by it, and calls again; on NGX_DONE
    the body ends.  A buffer whose bytes were all taken is reused from its
    start.  A body with [Content-Length] is the same loop without the
    parser: take what the buffer holds until the length is reached.

    Here a pure state machine over the client's byte stream:

    - [KStep]: read ([KRead]), a call that returns NGX_AGAIN ([KAgain]) or
      NGX_OK ([KData]), taking any number of the chunk's bytes ([KTake]),
      the buffer reused ([KReset]);
    - [KRef]: what the reference caller [BridgeChunked.caller] (the one
      [c_read_body] runs, on the whole stream) does, as a relation;
    - [kinv_step]: each step keeps [KInv]: on every extension of the
      stream, what [KRef] gives from the caller's position, after what was
      taken so far, is what it gives from the body's start;
    - [body_caller]: when a call returns NGX_DONE, the data taken and the
      bytes after the body are [KRef]'s on the stream, hence
      ([body_caller_bc]) [BridgeChunked.caller]'s;
    - [length_caller]: the [Content-Length] loop takes [firstn n].

    The chunked filter's own bookkeeping ([ctx->length], the output chain,
    [rb->rest]) is not modelled. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From NginxFV Require SpecChunked SpecProcessLine.
From FvNgxBridge Require BridgeChunked ParseResume.
From NginxFV Require SpecLineCaller.
From NginxFV Require Import SpecBodyCaller.
Import ListNotations.

Module K := NginxFV.SpecChunked.
Module L := NginxFV.SpecProcessLine.
Module BC := FvNgxBridge.BridgeChunked.
Module PR := FvNgxBridge.ParseResume.
Module CL := NginxFV.SpecLineCaller.

Local Open Scope Z_scope.

(** ** The parser's loop, moved and extended *)

Definition kshift (a : Z) (o : K.out) : K.out :=
  match o with
  | K.OEnd rc k q sz => K.OEnd rc (k + a) q sz
  | K.ODone k sz => K.ODone (k + a) sz
  | K.OInval sz => K.OInval sz
  end.

Lemma krun_shift a : forall l k q sz, K.run false (k + a) l q sz = kshift a (K.run false k l q sz).
Proof.
  induction l as [|c l IH]; intros k q sz; cbn [K.run]; [reflexivity|].
  destruct (K.step false q sz c); [|reflexivity..].
  replace (k + a + 1) with (k + 1 + a) by lia. apply IH.
Qed.

Lemma krun_pos : forall l k q sz,
  match K.run false k l q sz with
  | K.OEnd rc k1 _ _ => k <= k1 <= k + Z.of_nat (length l) /\
      (rc = K.NGX_OK /\ k1 < k + Z.of_nat (length l) \/ rc = K.NGX_AGAIN /\ k1 = k + Z.of_nat (length l))
  | K.ODone k1 _ => k <= k1 < k + Z.of_nat (length l)
  | K.OInval _ => True
  end.
Proof.
  induction l as [|c l IH]; intros k q sz; cbn [K.run length].
  - split; [lia|right; split; [reflexivity|lia]].
  - destruct (K.step false q sz c) as [q' sz'| | |] eqn:S.
    + specialize (IH (k + 1) q' sz').
      destruct (K.run false (k + 1) l q' sz') as [rc k1 q1 sz1|k1 sz1|sz1]; [|lia|exact I].
      destruct IH as [H1 [[-> H2]|[-> H2]]]; (split; [lia|]); [left|right]; split; (reflexivity || lia).
    + split; [lia|left; split; [reflexivity|lia]].
    + lia.
    + exact I.
Qed.

Lemma run_data W p sz : 0 <= p < L.blen W -> sz <> 0 ->
  K.run false p (skipn (Z.to_nat p) W) (K.adjust K.CData sz) sz = K.OEnd K.NGX_OK p K.CData sz.
Proof.
  intros Hp Hs. unfold K.adjust. rewrite (proj2 (Z.eqb_neq _ _) Hs).
  destruct (skipn (Z.to_nat p) W) as [|x l] eqn:Es; [|reflexivity].
  exfalso. apply (f_equal (@length Z)) in Es. rewrite length_skipn in Es. unfold L.blen in Hp. cbn in Es. lia.
Qed.

Lemma adjust_id q sz : K.wf q sz -> K.adjust q sz = q.
Proof.
  intros (_ & H). destruct q; try reflexivity. unfold K.adjust.
  rewrite (proj2 (Z.eqb_neq sz 0)) by (specialize (H (or_intror (or_intror eq_refl))); lia). reflexivity.
Qed.

Lemma wf_after : K.wf (K.adjust K.CData 0) 0.
Proof. split; [unfold K.MAXOFF; lia|intros [X|[X|X]]; discriminate X]. Qed.

Lemma wf_start : K.wf (K.adjust K.CStart 0) 0.
Proof. split; [unfold K.MAXOFF; lia|intros [X|[X|X]]; discriminate X]. Qed.

Lemma wf_take sz t : K.wf (K.adjust K.CData sz) sz -> 0 < t <= sz -> K.wf (K.adjust K.CData (sz - t)) (sz - t).
Proof.
  intros (H1 & _) Ht. unfold K.wf, K.adjust. destruct (sz - t =? 0) eqn:E.
  - split; [unfold K.MAXOFF in *; lia|intros [X|[X|X]]; discriminate X].
  - apply Z.eqb_neq in E. split; [lia|intros _; lia].
Qed.

Lemma seg_app_l (w r : list Z) i j : 0 <= i <= j -> j <= L.blen w -> L.seg (w ++ r) i j = L.seg w i j.
Proof.
  intros H1 H2. unfold L.seg, L.blen in *. rewrite skipn_app, firstn_app, length_skipn.
  replace (Z.to_nat (j - i) - (length w - Z.to_nat i))%nat with 0%nat by lia.
  rewrite firstn_O, app_nil_r. reflexivity.
Qed.

Lemma bytes_app (a b : list Z) : K.bytes_ok a -> K.bytes_ok b -> K.bytes_ok (a ++ b).
Proof. unfold K.bytes_ok. intros. apply Forall_app. split; assumption. Qed.

(** ** The reference: [BridgeChunked.caller] on the whole stream *)

(** From offset [p], state [q], [ctx->size = sz]: [n] chunks with data
    [out], then the body ends before offset [e]. *)
Inductive KRef (W : list Z) : Z -> K.cst -> Z -> nat -> list Z -> Z -> Prop :=
  | KRDone p q sz k sz1 : 0 <= p ->
      K.run false p (skipn (Z.to_nat p) W) (K.adjust q sz) sz = K.ODone k sz1 ->
      KRef W p q sz 0 [] (k + 1)
  | KRData p q sz k q1 sz1 n out e : 0 <= p ->
      K.run false p (skipn (Z.to_nat p) W) (K.adjust q sz) sz = K.OEnd K.NGX_OK k q1 sz1 ->
      k + sz1 <= L.blen W ->
      KRef W (k + sz1) K.CData 0 n out e ->
      KRef W p q sz (S n) (L.seg W k (k + sz1) ++ out) e.

Lemma kref_same W p q sz p' q' sz' n out e : 0 <= p' ->
  K.run false p' (skipn (Z.to_nat p') W) (K.adjust q' sz') sz' = K.run false p (skipn (Z.to_nat p) W) (K.adjust q sz) sz ->
  KRef W p q sz n out e -> KRef W p' q' sz' n out e.
Proof.
  intros Hp E R. destruct R as [p q sz k sz1 _ Er|p q sz k q1 sz1 n out e _ Er Hk R].
  - apply (KRDone W p' q' sz' k sz1 Hp). rewrite E. exact Er.
  - apply (KRData W p' q' sz' k q1 sz1 n out e Hp); [rewrite E; exact Er|exact Hk|exact R].
Qed.

Lemma kref_data_inv W p sz n out e : 0 <= p -> sz <> 0 -> KRef W p K.CData sz n out e ->
  exists n0 out0, n = S n0 /\ out = L.seg W p (p + sz) ++ out0 /\ p + sz <= L.blen W /\ KRef W (p + sz) K.CData 0 n0 out0 e.
Proof.
  intros Hp Hs R. inversion R as [p1 q1 sz2 k sz1 _ Er|p1 q1 sz2 k q2 sz1 n0 out0 e0 _ Er Hk R']; subst;
    unfold K.adjust in Er; rewrite (proj2 (Z.eqb_neq _ _) Hs) in Er;
    destruct (skipn (Z.to_nat p) W) as [|x l]; cbn [K.run K.step] in Er; try discriminate Er.
  injection Er as <- <- <-. exists n0, out0. repeat split; assumption.
Qed.

Lemma caller_S f s pos q sz body : BC.caller (S f) s pos q sz body =
  let r := K.chunked false s pos q sz in
  if (K.r_rc r =? K.NGX_OK)%Z then
    match K.r_pos r with
    | Some k =>
        if (Z.of_nat (length s) - k <? K.r_size r)%Z then BC.CAgain
        else BC.caller f s (k + K.r_size r)%Z K.CData 0
               (body ++ firstn (Z.to_nat (K.r_size r)) (skipn (Z.to_nat k) s))
    | None => BC.CErr
    end
  else if (K.r_rc r =? K.NGX_DONE)%Z then
    match K.r_pos r with Some k => BC.CDone body (skipn (Z.to_nat k) s) | None => BC.CErr end
  else if (K.r_rc r =? K.NGX_AGAIN)%Z then BC.CAgain
  else BC.CErr.
Proof. reflexivity. Qed.

(** Once a size line is read past its digits, the size is at most
    [NGX_MAX_OFF_T_VALUE / 16]: the check in sw_chunk_size runs before the
    octet that ends the digits too.  So the check behind the loop, on
    [NGX_MAX_OFF_T_VALUE - 9], refuses no chunk whose data is taken, and it
    does not matter that [KStep] leaves it out. *)
Definition Small_size (q : K.cst) (sz : Z) : Prop := q = K.CExt \/ q = K.CExtAlmost \/ q = K.CData -> sz <= K.MAXOFF / 16.
Lemma small_step kt q sz c q1 sz1 : Small_size q sz -> K.step kt q sz c = K.RCont q1 sz1 -> Small_size q1 sz1.
Proof.
  intros H E. unfold K.step in E. destruct q; [| |assert (B : sz <= K.MAXOFF / 16) by (apply H; auto)|assert (B : sz <= K.MAXOFF / 16) by (apply H; auto)|discriminate E|..].
  2:{ destruct (Z.gtb_spec sz (K.MAXOFF / 16)) as [|B]; [discriminate E|].
    repeat match type of E with context [if ?b then _ else _] => destruct b end; try discriminate E; injection E as <- <-; intros [Q|[Q|Q]]; try discriminate Q; exact B. }
  all: repeat match type of E with context [if ?b then _ else _] => destruct b end; try discriminate E; injection E as <- <-; first [intros _; exact B|intros [Q|[Q|Q]]; discriminate Q].
Qed.
Lemma small_run kt : forall l k q sz, Small_size q sz -> match K.run kt k l q sz with K.OEnd _ _ q1 sz1 => Small_size q1 sz1 | _ => True end.
Proof.
  induction l as [|c l IH]; intros k q sz H; cbn [K.run]; [exact H|]. destruct (K.step kt q sz c) as [q1 sz1| | |] eqn:E; [exact (IH _ _ _ (small_step _ _ _ _ _ _ H E))|exact H|exact I|exact I].
Qed.
Lemma small_after : Small_size (K.adjust K.CData 0) 0. Proof. intros [Q|[Q|Q]]; discriminate Q. Qed.
Lemma small_start : Small_size (K.adjust K.CStart 0) 0. Proof. intros [Q|[Q|Q]]; discriminate Q. Qed.

(** The relation is [BridgeChunked.caller], given enough fuel. *)
Theorem kref_caller W p q sz n out e : K.bytes_ok W -> Small_size (K.adjust q sz) sz ->
  K.wf (K.adjust q sz) sz -> KRef W p q sz n out e ->
  forall f body, (n <= f)%nat -> BC.caller (S f) W p q sz body = BC.CDone (body ++ out) (skipn (Z.to_nat e) W).
Proof.
  intros Hb Hm Hw R. revert Hm Hw.
  induction R as [p q sz k sz1 Hp Er|p q sz k q1 sz1 n out e Hp Er Hk R IH]; intros Hm Hw f body Hf.
  - cbn [BC.caller]. unfold K.chunked. rewrite Er. cbn [K.finish K.r_rc K.r_pos].
    rewrite app_nil_r. reflexivity.
  - destruct f as [|f]; [lia|].
    pose proof (krun_pos (skipn (Z.to_nat p) W) p (K.adjust q sz) sz) as Ps. rewrite Er in Ps.
    pose proof (K.run_wf false p _ _ _ (K.bytes_ok_skipn (Z.to_nat p) W Hb) Hw) as Wf. rewrite Er in Wf.
    destruct Wf as ((W1 & W2) & W3 & _). specialize (W3 eq_refl). subst q1.
    specialize (W2 (or_intror (or_intror eq_refl))).
    destruct Ps as (P1 & _).
    pose proof (small_run false (skipn (Z.to_nat p) W) p _ _ Hm) as Sm. rewrite Er in Sm. specialize (Sm (or_intror (or_intror eq_refl))).
    assert (Hs : (sz1 >? K.MAXOFF - 9) = false) by (rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold K.MAXOFF in *; change (9223372036854775807 / 16) with 576460752303423487 in Sm; lia).
    rewrite caller_S. cbv zeta. unfold K.chunked. rewrite Er. unfold K.finish. rewrite Hs.
    cbn [K.r_rc K.r_pos K.r_size]. rewrite Z.eqb_refl.
    assert (Hl : (Z.of_nat (length W) - k <? sz1) = false) by (apply Z.ltb_ge; unfold L.blen in Hk; lia).
    rewrite Hl. rewrite (IH small_after wf_after f) by lia.
    unfold L.seg. replace (k + sz1 - k) with sz1 by lia. rewrite app_assoc. reflexivity.
Qed.

(** Each chunk has a byte of data: the count is below the length. *)
Lemma kref_count W p q sz n out e : K.bytes_ok W -> K.wf (K.adjust q sz) sz -> KRef W p q sz n out e ->
  Z.of_nat n + p <= L.blen W.
Proof.
  intros Hb Hw R. revert Hw.
  induction R as [p q sz k sz1 Hp Er|p q sz k q1 sz1 n out e Hp Er Hk R IH]; intros Hw.
  - pose proof (krun_pos (skipn (Z.to_nat p) W) p (K.adjust q sz) sz) as Ps. rewrite Er in Ps.
    rewrite length_skipn in Ps. unfold L.blen. lia.
  - pose proof (krun_pos (skipn (Z.to_nat p) W) p (K.adjust q sz) sz) as Ps. rewrite Er in Ps.
    pose proof (K.run_wf false p _ _ _ (K.bytes_ok_skipn (Z.to_nat p) W Hb) Hw) as Wf. rewrite Er in Wf.
    destruct Wf as ((W1 & W2) & W3 & _). specialize (W3 eq_refl). subst q1.
    specialize (W2 (or_intror (or_intror eq_refl))). specialize (IH wf_after). lia.
Qed.

(** ** CC07: the chunked body caller *)

(** [kcfg], [kbuf], [kcall], [KStep], [KStar] (and below [lcfg], [lbuf],
    [LStep], [LStarB]) are in [SpecBodyCaller] (CPJ08: pinned from
    fv-nginx, where the body filters' contracts are projected onto them). *)

Lemma blen_L x : blen x = L.blen x.
Proof. reflexivity. Qed.

Lemma seg_L x i j : seg x i j = L.seg x i j.
Proof. reflexivity. Qed.

(** What is left to do from the caller's position, after what it took,
    is what is to do from the body's start: on every extension. *)
Definition KLoop (o : Z) (c : kcfg) : Prop :=
  forall rest n out e, KRef (k_w c ++ rest) (k_d c + k_p c) (k_q c) (k_sz c) n out e ->
    exists n', KRef (k_w c ++ rest) o K.CStart 0 n' (k_out c ++ out) e.

Definition KInv (o : Z) (c : kcfg) : Prop :=
  0 <= k_d c <= L.blen (k_w c) /\ 0 <= k_p c <= L.blen (kbuf c) /\ K.bytes_ok (k_w c) /\
  K.wf (K.adjust (k_q c) (k_sz c)) (k_sz c) /\ 0 <= o <= k_d c + k_p c /\ KLoop o c.

(** The call on the buffer is the call on the stream. *)
Lemma kstream c rest : 0 <= k_d c <= L.blen (k_w c) -> 0 <= k_p c <= L.blen (kbuf c) ->
  K.run false (k_d c + k_p c) (skipn (Z.to_nat (k_d c + k_p c)) (k_w c ++ rest)) (K.adjust (k_q c) (k_sz c)) (k_sz c) =
  match kshift (k_d c) (kcall c) with
  | K.OEnd rc k1 q1 sz1 => if (rc =? K.NGX_AGAIN)%Z then K.run false k1 rest q1 sz1 else K.OEnd rc k1 q1 sz1
  | o => o
  end.
Proof.
  intros Hd Hp. assert (Lb : L.blen (kbuf c) = L.blen (k_w c) - k_d c) by (apply CL.blen_skipn; lia).
  assert (Sk : skipn (Z.to_nat (k_d c + k_p c)) (k_w c ++ rest) = skipn (Z.to_nat (k_p c)) (kbuf c) ++ rest).
  { rewrite skipn_app. replace (Z.to_nat (k_d c + k_p c) - length (k_w c))%nat with 0%nat by (unfold L.blen in *; lia).
    rewrite skipn_O. unfold kbuf. rewrite CL.skipn_skipn_z by lia. reflexivity. }
  rewrite Sk, PR.krun_app. replace (k_d c + k_p c) with (k_p c + k_d c) by lia. rewrite krun_shift.
  unfold kcall. destruct (K.run false (k_p c) _ _ _); reflexivity.
Qed.

Theorem kinv_step o c c' : KInv o c -> KStep c c' -> KInv o c'.
Proof.
  intros I St. pose proof I as (Hd & Hp & Hb & Hw & Ho & Lp).
  assert (Lb : L.blen (kbuf c) = L.blen (k_w c) - k_d c) by (apply CL.blen_skipn; lia).
  destruct St as [c more Bm|c k q1 sz1 A|c k q1 sz1 A|c t Q Ht Hpt|c Pf]; rewrite ?blen_L, ?seg_L in *; unfold KInv, KLoop in *;
    cbn [k_w k_d k_p k_q k_sz k_out] in *.
  - (* read *)
    assert (Lw : L.blen (k_w c ++ more) = L.blen (k_w c) + L.blen more) by apply CL.blen_app.
    assert (Lm : 0 <= L.blen more) by (unfold L.blen; lia).
    assert (Lb' : L.blen (skipn (Z.to_nat (k_d c)) (k_w c ++ more)) = L.blen (k_w c ++ more) - k_d c)
      by (apply CL.blen_skipn; lia).
    unfold kbuf in *; cbn [k_w k_d] in *.
    split; [lia|]. split; [lia|]. split; [apply bytes_app; assumption|]. split; [exact Hw|]. split; [exact Ho|].
    intros rest n out e R. rewrite <- app_assoc in R |- *. exact (Lp (more ++ rest) n out e R).
  - (* NGX_AGAIN *)
    pose proof (krun_pos (skipn (Z.to_nat (k_p c)) (kbuf c)) (k_p c) (K.adjust (k_q c) (k_sz c)) (k_sz c)) as Ps.
    fold (kcall c) in Ps. rewrite A in Ps. rewrite length_skipn in Ps.
    destruct Ps as (_ & [(X & _)|(_ & Ek)]); [discriminate X|].
    pose proof (K.run_wf false (k_p c) _ _ _ (K.bytes_ok_skipn (Z.to_nat (k_p c)) (kbuf c) (K.bytes_ok_skipn (Z.to_nat (k_d c)) _ Hb)) Hw) as Wf.
    fold (kcall c) in Wf. rewrite A in Wf. destruct Wf as (W1 & _).
    unfold kbuf in *; cbn [k_w k_d] in *. unfold L.blen in *.
    split; [lia|]. split; [lia|]. split; [exact Hb|]. split; [apply K.adjust_wf; exact W1|]. split; [lia|].
    intros rest n out e R. apply (Lp rest n out e). revert R. apply kref_same; [lia|].
    rewrite (kstream c rest) by (unfold L.blen, kbuf; lia). rewrite A. cbn [kshift].
    change (K.NGX_AGAIN =? K.NGX_AGAIN) with true. cbv iota.
    rewrite (adjust_id _ _ W1).
    replace (skipn (Z.to_nat (k_d c + k)) (k_w c ++ rest)) with rest.
    + f_equal. lia.
    + rewrite skipn_app. replace (Z.to_nat (k_d c + k) - length (k_w c))%nat with 0%nat by lia.
      rewrite skipn_all2 by lia. reflexivity.
  - (* NGX_OK *)
    pose proof (krun_pos (skipn (Z.to_nat (k_p c)) (kbuf c)) (k_p c) (K.adjust (k_q c) (k_sz c)) (k_sz c)) as Ps.
    fold (kcall c) in Ps. rewrite A in Ps. rewrite length_skipn in Ps.
    destruct Ps as (P1 & [(_ & Pk)|(X & _)]); [|discriminate X].
    pose proof (K.run_wf false (k_p c) _ _ _ (K.bytes_ok_skipn (Z.to_nat (k_p c)) (kbuf c) (K.bytes_ok_skipn (Z.to_nat (k_d c)) _ Hb)) Hw) as Wf.
    fold (kcall c) in Wf. rewrite A in Wf. destruct Wf as ((W1 & W2) & W3 & _). specialize (W3 eq_refl). subst q1.
    specialize (W2 (or_intror (or_intror eq_refl))).
    assert (Wd : K.wf (K.adjust K.CData sz1) sz1).
    { unfold K.adjust. rewrite (proj2 (Z.eqb_neq sz1 0)) by lia. split; [lia|intros _; lia]. }
    unfold kbuf in *; cbn [k_w k_d] in *. unfold L.blen in *.
    split; [lia|]. split; [lia|]. split; [exact Hb|]. split; [exact Wd|]. split; [lia|].
    intros rest n out e R. apply (Lp rest n out e). revert R. apply kref_same; [lia|].
    rewrite (kstream c rest) by (unfold L.blen, kbuf; lia). rewrite A. cbn [kshift].
    change (K.NGX_OK =? K.NGX_AGAIN) with false. cbv iota.
    replace (k + k_d c) with (k_d c + k) by lia.
    symmetry. apply run_data; [unfold L.blen; rewrite length_app; lia|lia].
  - (* taking data *)
    subst. unfold kbuf in *; cbn [k_w k_d] in *.
    split; [lia|]. split; [lia|]. split; [exact Hb|]. split; [rewrite Q in Hw; exact (wf_take _ _ Hw Ht)|].
    split; [lia|].
    assert (Sg : L.seg (skipn (Z.to_nat (k_d c)) (k_w c)) (k_p c) (k_p c + t) =
                 L.seg (k_w c) (k_d c + k_p c) (k_d c + k_p c + t)).
    { rewrite CL.seg_skipn by lia. f_equal. lia. }
    rewrite Q in Hw.
    intros rest n out e R. rewrite <- app_assoc.
    assert (Lr : L.blen (k_w c) <= L.blen (k_w c ++ rest)) by (rewrite CL.blen_app; unfold L.blen; lia).
    assert (Ex : exists n0, KRef (k_w c ++ rest) (k_d c + k_p c) K.CData (k_sz c) n0
                   (L.seg (skipn (Z.to_nat (k_d c)) (k_w c)) (k_p c) (k_p c + t) ++ out) e).
    { rewrite Sg, <- (seg_app_l (k_w c) rest) by lia.
      destruct (Z.eq_dec (k_sz c - t) 0) as [Z0|Z0].
      - exists (S n). replace (k_d c + k_p c + t) with (k_d c + k_p c + k_sz c) by lia.
        apply (KRData _ _ _ _ (k_d c + k_p c) K.CData (k_sz c)); [lia| |lia|].
        + apply run_data; lia.
        + replace (k_d c + k_p c + k_sz c) with (k_d c + (k_p c + t)) by lia. rewrite <- Z0. exact R.
      - destruct (kref_data_inv (k_w c ++ rest) (k_d c + (k_p c + t)) (k_sz c - t) n out e ltac:(lia) Z0 R) as (n0 & out0 & -> & -> & Hk & R0).
        exists (S n0). replace (k_d c + (k_p c + t)) with (k_d c + k_p c + t) in * by lia.
        replace (k_d c + k_p c + t + (k_sz c - t)) with (k_d c + k_p c + k_sz c) in * by lia.
        rewrite app_assoc, <- CL.seg_split by lia.
        apply (KRData _ _ _ _ (k_d c + k_p c) K.CData (k_sz c)); [lia| |lia|exact R0].
        apply run_data; lia. }
    destruct Ex as (n0 & R0). rewrite Q in Lp. exact (Lp rest n0 _ e R0).
  - (* the buffer reused *)
    unfold kbuf in *; cbn [k_w k_d] in *.
    assert (L0 : L.blen (skipn (Z.to_nat (k_d c + k_p c)) (k_w c)) = 0)
      by (rewrite CL.blen_skipn by lia; lia).
    rewrite L0. split; [lia|]. split; [lia|]. split; [exact Hb|]. split; [exact Hw|].
    rewrite Z.add_0_r. split; [lia|exact Lp].
Qed.

Theorem kinv_star o c c' : KInv o c -> KStar c c' -> KInv o c'.
Proof. intros I S. induction S as [c|c c1 c2 St _ IH]; [exact I|]. exact (IH (kinv_step o c c1 I St)). Qed.

Lemma kinv_init o w : 0 <= o <= L.blen w -> K.bytes_ok w -> KInv o (KC w 0 o K.CStart 0 []).
Proof.
  intros H Hb. unfold KInv, KLoop, kbuf. cbn [k_w k_d k_p k_q k_sz k_out Z.to_nat skipn].
  split; [lia|]. split; [lia|]. split; [exact Hb|]. split; [exact wf_start|]. split; [lia|].
  intros rest n out e R. exists n. exact R.
Qed.

(** When a call returns NGX_DONE, the data taken and where the body ends
    are what the reference gives on the stream, whatever reads, partial
    takes and reused buffers came before. *)
Theorem body_caller o w c k sz1 : 0 <= o <= L.blen w -> K.bytes_ok w ->
  KStar (KC w 0 o K.CStart 0 []) c -> kcall c = K.ODone k sz1 ->
  forall rest, exists n, KRef (k_w c ++ rest) o K.CStart 0 n (k_out c) (k_d c + k + 1).
Proof.
  intros H Hb S Dn rest. pose proof (kinv_star o _ c (kinv_init o w H Hb) S) as I.
  pose proof I as (Hd & Hp & _ & _ & _ & Lp). unfold KLoop in Lp.
  assert (R : KRef (k_w c ++ rest) (k_d c + k_p c) (k_q c) (k_sz c) 0 [] (k_d c + k + 1)).
  { replace (k_d c + k + 1) with ((k + k_d c) + 1) by lia. apply (KRDone _ _ _ _ _ sz1); [lia|].
    rewrite (kstream c rest) by assumption. rewrite Dn. reflexivity. }
  destruct (Lp rest 0%nat [] _ R) as (n & Rn). rewrite app_nil_r in Rn. exists n. exact Rn.
Qed.

(** Hence [BridgeChunked.caller] with the fuel [c_read_body] gives it
    (the stream from offset 0: the bytes after the header). *)
Corollary body_caller_bc w c k sz1 rest : K.bytes_ok w ->
  KStar (KC w 0 0 K.CStart 0 []) c -> kcall c = K.ODone k sz1 ->
  K.bytes_ok rest ->
  BC.caller (S (length (k_w c ++ rest))) (k_w c ++ rest) 0 K.CStart 0 [] =
  BC.CDone (k_out c) (skipn (Z.to_nat (k_d c + k + 1)) (k_w c ++ rest)).
Proof.
  intros Hb S Dn Br.
  assert (Bw : K.bytes_ok (k_w c)) by (exact (proj1 (proj2 (proj2 (kinv_star 0 _ c (kinv_init 0 w ltac:(unfold L.blen; lia) Hb) S))))).
  destruct (body_caller 0 w c k sz1 ltac:(unfold L.blen; lia) Hb S Dn rest) as (n & R).
  pose proof (kref_count _ _ _ _ _ _ _ (bytes_app _ _ Bw Br) wf_start R) as Cn.
  rewrite (kref_caller _ _ _ _ _ _ _ (bytes_app _ _ Bw Br) small_start wf_start R); [reflexivity|].
  unfold L.blen in Cn. lia.
Qed.

(** ** CC07: the [Content-Length] body *)

(** The data taken is the stream's first bytes, up to the caller's
    position, and [rb->rest] is what is left of the length. *)
Definition LInv (n : Z) (c : lcfg) : Prop :=
  0 <= l_d c <= L.blen (l_w c) /\ 0 <= l_p c <= L.blen (lbuf c) /\
  l_rest c = n - (l_d c + l_p c) /\ l_out c = firstn (Z.to_nat (l_d c + l_p c)) (l_w c).

Lemma linv_step n c c' : LInv n c -> LStep c c' -> LInv n c'.
Proof.
  intros (Hd & Hp & Hr & Ho) St. assert (Lb : L.blen (lbuf c) = L.blen (l_w c) - l_d c) by (apply CL.blen_skipn; lia).
  destruct St as [c more|c t Ht Hpt|c Pf]; rewrite ?blen_L, ?seg_L in *; unfold LInv, lbuf in *; cbn [l_w l_d l_p l_rest l_out] in *.
  - assert (Lw : L.blen (l_w c ++ more) = L.blen (l_w c) + L.blen more) by apply CL.blen_app.
    assert (Lm : 0 <= L.blen more) by (unfold L.blen; lia).
    assert (Lb' : L.blen (skipn (Z.to_nat (l_d c)) (l_w c ++ more)) = L.blen (l_w c ++ more) - l_d c)
      by (apply CL.blen_skipn; lia).
    split; [lia|]. split; [lia|]. split; [exact Hr|].
    rewrite Ho, firstn_app. replace (Z.to_nat (l_d c + l_p c) - length (l_w c))%nat with 0%nat by (unfold L.blen in *; lia).
    rewrite firstn_O, app_nil_r. reflexivity.
  - split; [lia|]. split; [lia|]. split; [lia|].
    rewrite Ho, CL.seg_skipn by lia. unfold L.seg.
    rewrite <- (firstn_skipn (Z.to_nat (l_d c + l_p c)) (l_w c)) at 3.
    rewrite firstn_app, firstn_firstn, length_firstn.
    replace (Nat.min (Z.to_nat (l_d c + (l_p c + t))) (Z.to_nat (l_d c + l_p c))) with (Z.to_nat (l_d c + l_p c)) by lia.
    replace (Z.to_nat (l_d c + (l_p c + t)) - Nat.min (Z.to_nat (l_d c + l_p c)) (length (l_w c)))%nat
      with (Z.to_nat (l_d c + (l_p c + t) - (l_d c + l_p c))) by (unfold L.blen in *; lia).
    reflexivity.
  - assert (L0 : L.blen (skipn (Z.to_nat (l_d c + l_p c)) (l_w c)) = 0) by (rewrite CL.blen_skipn by lia; lia).
    rewrite L0. split; [lia|]. split; [lia|]. rewrite Z.add_0_r. split; assumption.
Qed.

Lemma linv_star n c c' : LInv n c -> LStarB c c' -> LInv n c'.
Proof. intros I S. induction S as [c|c c1 c2 St _ IH]; [exact I|]. exact (IH (linv_step n c c1 I St)). Qed.

(** When [rb->rest] reaches 0, the data taken is the first [n] bytes of
    the stream and the body ends at [n]: [c_read_body]'s [firstn]/[skipn]. *)
Theorem length_caller n w c : 0 <= n -> LStarB (LC w 0 0 n []) c -> l_rest c = 0 ->
  l_out c = firstn (Z.to_nat n) (l_w c) /\ l_d c + l_p c = n /\ n <= L.blen (l_w c).
Proof.
  intros Hn S Z0.
  assert (I : LInv n c).
  { assert (I0 : LInv n (LC w 0 0 n [])).
    { unfold LInv, lbuf; cbn [l_w l_d l_p l_rest l_out Z.to_nat skipn]. unfold L.blen. repeat split; try lia. }
    exact (linv_star n _ c I0 S). }
  destruct I as (Hd & Hp & Hr & Ho). assert (Lb : L.blen (lbuf c) = L.blen (l_w c) - l_d c) by (apply CL.blen_skipn; lia).
  split; [rewrite Ho; f_equal; lia|]. split; lia.
Qed.
