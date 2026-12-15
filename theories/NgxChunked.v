(** * nginx 1.31.10 chunked parser: a byte-level model and its refinement.

    [ngx_step]/[ngx_run] transcribe [ngx_http_parse_chunked] from
    src/http/ngx_http_parse.c (release-1.31.10), on the request-body path
    (keep_trailers = 0), state by state and byte by byte.  The chunk-data
    state stands for the caller in ngx_http_request_body.c, which consumes
    [ctx->size] data bytes and calls the parser again.  The model sees the
    whole input at once: [NAgain] means "more bytes needed".

    Main results:
    - [ngx_refines]: nginx accepts exactly what [XChunked (nginx_dev lim)]
      accepts, with the same body and the same remainder, where
      [nginx_dev lim] selects the deviations [ext_skip] and [trailer_skip]
      and the size limit [lim] (NGX_MAX_OFF_T_VALUE / 16 in the source).
    - [ext_skip_needed], [trailer_skip_needed]: each deviation is used.
      nginx accepts a message that no RFC profile accepts as a chunked body,
      so the refinement to the plain spec fails exactly at these points.

    The model is a transcription by hand; that the C code computes it is
    [BridgeChunked.chunked_bridge] (bridge/, docs/nginx-bridge.md), which
    joins it to the VST proof in fv-nginx. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation Mono.
Import ListNotations.

(** ** The model *)

(** [ch >= '0' && ch <= '9'], else [c = ch | 0x20; c >= 'a' && c <= 'f']. *)
Definition hexval (c : byte) : option nat :=
  let n := bnat c in
  if (48 <=? n) && (n <=? 57) then Some (n - 48)
  else let l := Nat.lor n 32 in
       if (97 <=? l) && (l <=? 102) then Some (l - 87) else None.

Inductive nst :=
| StChunkStart | StChunkSize | StChunkExt | StChunkExtAD | StChunkData
| StAfterData | StAfterDataAD | StLastExt | StLastExtAD
| StTrailer | StTrailerAD | StTrailerHdr | StTrailerHdrAD.

Inductive step_res := SNext (st : nst) (size : nat) | SDone | SInvalid.

Inductive nres := NDone (body rest : bytes) | NError | NAgain.

(** sw_chunk_extension, sw_last_chunk_extension, sw_trailer_header:
    CR moves on, LF is invalid, any other byte is skipped. *)
Definition skip_byte (st ad : nst) (size : nat) (ch : byte) : step_res :=
  if byte_eqb ch CR then SNext ad size
  else if byte_eqb ch LF then SInvalid else SNext st size.

(** The *_almost_done states: LF moves on, anything else is invalid. *)
Definition lf_byte (nx : nst) (size : nat) (ch : byte) : step_res :=
  if byte_eqb ch LF then SNext nx size else SInvalid.

(** One iteration of the [for] loop, for every state but sw_chunk_data.
    [lim] is NGX_MAX_OFF_T_VALUE / 16. *)
Definition ngx_step (lim : nat) (st : nst) (size : nat) (ch : byte) : step_res :=
  match st with
  | StChunkStart =>
      match hexval ch with Some v => SNext StChunkSize v | None => SInvalid end
  | StChunkSize =>
      if lim <? size then SInvalid else
      match hexval ch with
      | Some v => SNext StChunkSize (size * 16 + v)
      | None =>
          if byte_eqb ch CR then SNext (if size =? 0 then StLastExtAD else StChunkExtAD) size
          else if ext_start ch then SNext (if size =? 0 then StLastExt else StChunkExt) size
          else SInvalid
      end
  | StChunkExt => skip_byte StChunkExt StChunkExtAD size ch
  | StChunkExtAD => lf_byte StChunkData size ch
  | StChunkData => SInvalid  (* not a byte step: see [ngx_run] *)
  | StAfterData => if byte_eqb ch CR then SNext StAfterDataAD size else SInvalid
  | StAfterDataAD => lf_byte StChunkStart size ch
  | StLastExt => skip_byte StLastExt StLastExtAD size ch
  | StLastExtAD => lf_byte StTrailer size ch
  | StTrailer =>
      if byte_eqb ch CR then SNext StTrailerAD size
      else if byte_eqb ch LF then SInvalid else SNext StTrailerHdr size
  | StTrailerAD => if byte_eqb ch LF then SDone else SInvalid
  | StTrailerHdr => skip_byte StTrailerHdr StTrailerHdrAD size ch
  | StTrailerHdrAD => lf_byte StTrailer size ch
  end.

(** When the buffer ends, the code after the loop ([data:]) rejects a
    [ctx->size] above NGX_MAX_OFF_T_VALUE - 9, which is [16 * lim + 6] for
    [lim] = NGX_MAX_OFF_T_VALUE / 16.  The size can get there only in the
    middle of a chunk-size line (the check before each byte in
    [sw_chunk_size] keeps a complete one at most [lim]), so this only makes
    nginx reject such a line before its next byte arrives rather than at
    it. *)
Definition size_cap (lim : nat) : nat := 16 * lim + 6.

(** The parser loop together with the caller's data copy.  [fuel] only
    makes the function structural; [ngx_chunked] gives enough. *)
Fixpoint ngx_run (lim fuel : nat) (st : nst) (size : nat) (x : bytes) : nres :=
  match fuel with
  | 0 => NAgain
  | S f =>
      match st with
      | StChunkData =>
          if length x <? size then NAgain
          else match ngx_run lim f StAfterData 0 (skipn size x) with
               | NDone b r => NDone (firstn size x ++ b) r
               | o => o
               end
      | _ =>
          match x with
          | [] => if size_cap lim <? size then NError else NAgain
          | ch :: x' =>
              match ngx_step lim st size ch with
              | SNext st' s' => ngx_run lim f st' s' x'
              | SDone => NDone [] x'
              | SInvalid => NError
              end
          end
      end
  end.

Definition ngx_chunked (lim : nat) (x : bytes) : nres :=
  ngx_run lim (S (length x)) StChunkStart 0 x.

(** nginx's place in the deviation vocabulary. *)
Definition nginx_dev (lim : nat) : ChunkDev := mkChunkDev true true (Some lim) false false.

(** ** Byte facts *)

Lemma beq_refl b : byte_eqb b b = true.
Proof. apply byte_eqb_eq. reflexivity. Qed.

Lemma byte_eqb_false a b : a <> b -> byte_eqb a b = false.
Proof. intros H. destruct (byte_eqb a b) eqn:E; [apply byte_eqb_eq in E; contradiction|reflexivity]. Qed.

Lemma byte_eqb_neq a b : byte_eqb a b = false -> a <> b.
Proof. intros H ->. rewrite beq_refl in H. discriminate. Qed.

Lemma hexval_spec c : hexval c = if is_hexdig c then Some (hex_digit_value c) else None.
Proof. destruct c; vm_compute; reflexivity. Qed.

Lemma hexval_hex c : is_hexdig c = true -> hexval c = Some (hex_digit_value c).
Proof. intros H. rewrite hexval_spec, H. reflexivity. Qed.

Lemma hexdig_zero c : is_hexdig c = true -> hex_digit_value c = 0 -> c = x30.
Proof. destruct c; vm_compute; intros H1 H2; first [reflexivity | discriminate H1 | discriminate H2]. Qed.

Lemma ext_start_cases b : ext_start b = true -> b = x3b \/ b = SP \/ b = HTAB.
Proof.
  unfold ext_start. rewrite !orb_true_iff, !byte_eqb_eq. tauto.
Qed.

Lemma hexval_ext b : ext_start b = true -> hexval b = None.
Proof. intros H. apply ext_start_cases in H as [->|[->| ->]]; reflexivity. Qed.

Lemma ext_not_cr b : ext_start b = true -> byte_eqb b CR = false.
Proof. intros H. apply ext_start_cases in H as [->|[->| ->]]; reflexivity. Qed.

Lemma ext_not_lf b : ext_start b = true -> b <> LF.
Proof. intros H. apply ext_start_cases in H as [->|[->| ->]]; discriminate. Qed.

Lemma chunk_size_hexdig : alpha_ok is_hexdig chunk_size = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Lines *)

Definition no_crlf (u : bytes) : Prop := Forall (fun c => c <> CR /\ c <> LF) u.

Lemma no_crlf_of u : Forall (fun c => c <> CR) u -> ~ In LF u -> no_crlf u.
Proof.
  induction 1 as [|c u Hc _ IH]; intros Hn; constructor.
  - split; [exact Hc|]. intros ->. apply Hn. left. reflexivity.
  - apply IH. intros H. apply Hn. right. exact H.
Qed.

Lemma no_crlf_cr u : no_crlf u -> Forall (fun c => c <> CR) u.
Proof. induction 1 as [|c u [Hc _] _ IH]; constructor; auto. Qed.

Lemma no_crlf_lf u : no_crlf u -> ~ In LF u.
Proof. induction 1 as [|c u [_ Hc] _ IH]; [intros []|]. intros [E|E]; [congruence|auto]. Qed.

Lemma split_lf_crlf c x1 : ~ In LF c -> split_lf (c ++ CR :: LF :: x1) = Some (c ++ [CR], x1).
Proof.
  induction c as [|a c IH]; intros Hn; [reflexivity|].
  simpl. rewrite byte_eqb_false by (intros ->; apply Hn; left; reflexivity).
  rewrite IH by (intros H; apply Hn; right; exact H). reflexivity.
Qed.

Lemma strip_cr_app c : strip_cr (c ++ [CR]) = Some c.
Proof.
  unfold strip_cr. rewrite rev_app_distr. cbn [rev app]. rewrite beq_refl, rev_involutive. reflexivity.
Qed.

Lemma next_line_crlf c x1 : ~ In LF c -> next_line false (c ++ CR :: LF :: x1) = LOk c x1.
Proof. intros Hn. unfold next_line. rewrite split_lf_crlf, strip_cr_app by exact Hn. reflexivity. Qed.

Lemma next_line_inv x c x1 : next_line false x = LOk c x1 -> x = c ++ CR :: LF :: x1 /\ ~ In LF c.
Proof.
  unfold next_line. intros H.
  destruct (split_lf x) as [[raw z]|] eqn:E; [|discriminate].
  destruct (strip_cr raw) as [c0|] eqn:S; [|simpl in H; discriminate].
  injection H as <- <-. apply split_lf_spec in E as [-> Hn].
  unfold strip_cr in S. destruct (rev raw) as [|c1 r] eqn:R; [discriminate|].
  destruct (byte_eqb c1 CR) eqn:Ec; [|discriminate]. apply byte_eqb_eq in Ec. subst c1.
  injection S as <-.
  assert (Hr : raw = rev r ++ [CR]) by (rewrite <- (rev_involutive raw), R; reflexivity).
  subst raw. split.
  - rewrite <- app_assoc. reflexivity.
  - intros H. apply Hn. apply in_or_app. left. exact H.
Qed.

(** ** Running the model *)

Lemma run_cons lim f st s c x : st <> StChunkData ->
  ngx_run lim (S f) st s (c :: x) =
  match ngx_step lim st s c with
  | SNext st' s' => ngx_run lim f st' s' x
  | SDone => NDone [] x
  | SInvalid => NError
  end.
Proof. intros H. destruct st; try reflexivity; congruence. Qed.

Lemma run_data lim f n x :
  ngx_run lim (S f) StChunkData n x =
  if length x <? n then NAgain
  else match ngx_run lim f StAfterData 0 (skipn n x) with
       | NDone b r => NDone (firstn n x ++ b) r
       | o => o
       end.
Proof. reflexivity. Qed.

Lemma run_done_inv lim f st s x b r : st <> StChunkData ->
  ngx_run lim f st s x = NDone b r ->
  exists f0 c x', f = S f0 /\ x = c :: x' /\
    match ngx_step lim st s c with
    | SNext st' s' => ngx_run lim f0 st' s' x' = NDone b r
    | SDone => b = [] /\ r = x'
    | SInvalid => False
    end.
Proof.
  intros Hs H. destruct f as [|f0]; [discriminate|].
  destruct x as [|c x'].
  - destruct st; try congruence; simpl in H; destruct (size_cap lim <? s); discriminate.
  - rewrite run_cons in H by exact Hs. exists f0, c, x'. split; [reflexivity|split; [reflexivity|]].
    destruct (ngx_step lim st s c); [exact H|injection H as <- <-; auto|discriminate].
Qed.

(** *** Skip states *)

Lemma skip_fwd lim st ad nx
    (Hst : st <> StChunkData) (Had : ad <> StChunkData)
    (Hstep : forall s c, ngx_step lim st s c = skip_byte st ad s c)
    (Hadstep : forall s c, ngx_step lim ad s c = lf_byte nx s c)
    s u x1 f :
  no_crlf u -> length (u ++ CR :: LF :: x1) < f ->
  exists f', length x1 < f' /\ ngx_run lim f st s (u ++ CR :: LF :: x1) = ngx_run lim f' nx s x1.
Proof.
  revert f. induction u as [|c u IH]; intros f Hu Hl.
  - rewrite app_nil_l in *. destruct f as [|[|f]]; simpl in Hl; try lia.
    rewrite run_cons, Hstep by exact Hst. unfold skip_byte. rewrite beq_refl. cbv beta iota.
    rewrite run_cons, Hadstep by exact Had. unfold lf_byte. rewrite beq_refl. cbv beta iota.
    exists f. split; [lia|reflexivity].
  - inversion Hu as [|? ? [Hc1 Hc2] Hu']; subst.
    destruct f as [|f]; [simpl in Hl; lia|].
    rewrite <- app_comm_cons, run_cons, Hstep by exact Hst. unfold skip_byte.
    rewrite (byte_eqb_false _ _ Hc1), (byte_eqb_false _ _ Hc2). cbv beta iota.
    apply IH; [exact Hu'|simpl in Hl; lia].
Qed.

Lemma skip_back lim st ad nx
    (Hst : st <> StChunkData) (Had : ad <> StChunkData)
    (Hstep : forall s c, ngx_step lim st s c = skip_byte st ad s c)
    (Hadstep : forall s c, ngx_step lim ad s c = lf_byte nx s c)
    s x : forall f b r,
  ngx_run lim f st s x = NDone b r ->
  exists u x1 f', f' < f /\ x = u ++ CR :: LF :: x1 /\ no_crlf u /\ ngx_run lim f' nx s x1 = NDone b r.
Proof.
  induction x as [|c x IH]; intros f b r H.
  - apply run_done_inv in H as (f0 & c & x' & _ & E & _); [discriminate|exact Hst].
  - apply run_done_inv in H as (f0 & c' & x' & -> & E & H); [|exact Hst].
    injection E as <- <-. rewrite Hstep in H. unfold skip_byte in H.
    destruct (byte_eqb c CR) eqn:Ecr; cbv beta iota in H.
    + apply byte_eqb_eq in Ecr. subst c.
      apply run_done_inv in H as (f1 & d & x'' & -> & -> & H); [|exact Had].
      rewrite Hadstep in H. unfold lf_byte in H.
      destruct (byte_eqb d LF) eqn:Elf; cbv beta iota in H; [|destruct H].
      apply byte_eqb_eq in Elf. subst d.
      exists [], x'', f1. split; [lia|split; [reflexivity|split; [constructor|exact H]]].
    + destruct (byte_eqb c LF) eqn:Elf; cbv beta iota in H; [destruct H|].
      destruct (IH _ _ _ H) as (u & x1 & f' & Hf & -> & Hu & H').
      exists (c :: u), x1, f'. split; [lia|split; [reflexivity|split; [|exact H']]].
      constructor; [split; apply byte_eqb_neq; assumption|exact Hu].
Qed.

Definition skip_fwd_ext lim := skip_fwd lim StChunkExt StChunkExtAD StChunkData
  ltac:(discriminate) ltac:(discriminate) (fun _ _ => eq_refl) (fun _ _ => eq_refl).
Definition skip_fwd_last lim := skip_fwd lim StLastExt StLastExtAD StTrailer
  ltac:(discriminate) ltac:(discriminate) (fun _ _ => eq_refl) (fun _ _ => eq_refl).
Definition skip_fwd_hdr lim := skip_fwd lim StTrailerHdr StTrailerHdrAD StTrailer
  ltac:(discriminate) ltac:(discriminate) (fun _ _ => eq_refl) (fun _ _ => eq_refl).
Definition skip_back_ext lim := skip_back lim StChunkExt StChunkExtAD StChunkData
  ltac:(discriminate) ltac:(discriminate) (fun _ _ => eq_refl) (fun _ _ => eq_refl).
Definition skip_back_last lim := skip_back lim StLastExt StLastExtAD StTrailer
  ltac:(discriminate) ltac:(discriminate) (fun _ _ => eq_refl) (fun _ _ => eq_refl).
Definition skip_back_hdr lim := skip_back lim StTrailerHdr StTrailerHdrAD StTrailer
  ltac:(discriminate) ltac:(discriminate) (fun _ _ => eq_refl) (fun _ _ => eq_refl).

(** *** chunk-size *)

Definition hstep (acc : nat) (c : byte) : nat := acc * 16 + hex_digit_value c.
Definition all_hex (u : bytes) : Prop := Forall (fun c => is_hexdig c = true) u.

Lemma hex_value_app u v : hex_value (u ++ v) = fold_left hstep v (hex_value u).
Proof. unfold hex_value, hstep. apply fold_left_app. Qed.

Lemma fold_hstep_ge u : forall acc, acc <= fold_left hstep u acc.
Proof.
  induction u as [|c u IH]; intros acc; simpl; [lia|].
  specialize (IH (hstep acc c)). unfold hstep in *. lia.
Qed.

Lemma hex_value_zero_inv u : forall acc, all_hex u -> fold_left hstep u acc = 0 ->
  acc = 0 /\ Forall (fun b => b = x30) u.
Proof.
  induction u as [|c u IH]; intros acc Hu H; simpl in H; [split; [exact H|constructor]|].
  inversion Hu as [|? ? Hc Hu']; subst.
  destruct (IH _ Hu' H) as [H0 Hz]. unfold hstep in H0.
  split; [lia|]. constructor; [apply hexdig_zero; [exact Hc|lia]|exact Hz].
Qed.

Lemma hex_zero_zeros u : u <> [] -> all_hex u -> hex_value u = 0 -> matches zeros u.
Proof.
  intros Hne Hu H. destruct (hex_value_zero_inv u 0 Hu H) as [_ Hz].
  apply plus_of; [exact Hne|]. eapply Forall_impl; [|exact Hz]. intros b ->. reflexivity.
Qed.

Lemma hex_fwd lim u : forall acc x f, all_hex u -> fold_left hstep u acc <= lim ->
  length (u ++ x) < f ->
  exists f', length x < f' /\
    ngx_run lim f StChunkSize acc (u ++ x) = ngx_run lim f' StChunkSize (fold_left hstep u acc) x.
Proof.
  induction u as [|c u IH]; intros acc x f Hu Hlim Hl.
  - exists f. split; [exact Hl|reflexivity].
  - inversion Hu as [|? ? Hc Hu']; subst.
    destruct f as [|f]; [simpl in Hl; lia|].
    assert (Hle : acc <= lim).
    { pose proof (fold_hstep_ge u (hstep acc c)). simpl in Hlim. unfold hstep in *. lia. }
    rewrite <- app_comm_cons, run_cons by discriminate. unfold ngx_step.
    rewrite (proj2 (Nat.ltb_ge lim acc) Hle), (hexval_hex c Hc). cbv beta iota.
    exact (IH (hstep acc c) x f Hu' Hlim ltac:(simpl in Hl; lia)).
Qed.

Definition ext_tail_ok (ext : bytes) : Prop :=
  ext = [] \/ exists b u, ext = b :: u /\ ext_start b = true /\ no_crlf u.

Definition after_size (n : nat) : nst := if n =? 0 then StTrailer else StChunkData.

Lemma hex_back lim x : forall f acc b r,
  ngx_run lim f StChunkSize (hex_value acc) x = NDone b r ->
  exists hs ext x1 f', f' < f /\ x = hs ++ ext ++ CR :: LF :: x1 /\ all_hex hs /\
    ext_tail_ok ext /\ hex_value (acc ++ hs) <= lim /\
    ngx_run lim f' (after_size (hex_value (acc ++ hs))) (hex_value (acc ++ hs)) x1 = NDone b r.
Proof.
  induction x as [|c x IH]; intros f acc b r H.
  - apply run_done_inv in H as (f0 & c & x' & _ & E & _); discriminate.
  - apply run_done_inv in H as (f0 & c' & x' & -> & E & H); [|discriminate].
    injection E as <- <-. unfold ngx_step in H.
    destruct (lim <? hex_value acc) eqn:Elim; cbv beta iota in H; [destruct H|].
    apply Nat.ltb_ge in Elim.
    rewrite hexval_spec in H. destruct (is_hexdig c) eqn:Ehex; cbv beta iota in H.
    + replace (hex_value acc * 16 + hex_digit_value c) with (hex_value (acc ++ [c])) in H
        by (rewrite hex_value_app; reflexivity).
      destruct (IH _ _ _ _ H) as (hs & ext & x1 & f' & Hf & -> & Hhs & Hext & Hl & H').
      rewrite <- app_assoc in Hl, H'.
      exists (c :: hs), ext, x1, f'.
      split; [lia|split; [reflexivity|split; [constructor; assumption|]]].
      split; [exact Hext|split; [exact Hl|exact H']].
    + destruct (byte_eqb c CR) eqn:Ecr; cbv beta iota in H.
      * apply byte_eqb_eq in Ecr. subst c.
        destruct (hex_value acc =? 0) eqn:Ez; cbv beta iota in H;
          (apply run_done_inv in H as (f1 & d & x'' & -> & -> & H); [|discriminate]);
          unfold ngx_step, lf_byte in H;
          (destruct (byte_eqb d LF) eqn:Elf; cbv beta iota in H; [|destruct H]);
          apply byte_eqb_eq in Elf; subst d;
          exists [], [], x'', f1; rewrite app_nil_r; unfold after_size; rewrite Ez;
          (split; [lia|split; [reflexivity|split; [constructor|split; [left; reflexivity|split; [exact Elim|exact H]]]]]).
      * destruct (ext_start c) eqn:Ee; cbv beta iota in H; [|destruct H].
        destruct (hex_value acc =? 0) eqn:Ez; cbv beta iota in H;
          [destruct (skip_back_last lim _ _ _ _ _ H) as (u & x1 & f' & Hf & -> & Hu & H')
          |destruct (skip_back_ext lim _ _ _ _ _ H) as (u & x1 & f' & Hf & -> & Hu & H')];
          exists [], (c :: u), x1, f'; rewrite app_nil_r; unfold after_size; rewrite Ez;
          (split; [lia|split; [reflexivity|split; [constructor|split; [right; exists c, u; auto|split; [exact Elim|exact H']]]]]).
Qed.

(** One whole chunk-size line, forwards. *)
Lemma line_fwd lim hs ext x1 s f :
  hs <> [] -> all_hex hs -> hex_value hs <= lim -> ext_tail_ok ext ->
  length (hs ++ ext ++ CR :: LF :: x1) < f ->
  exists f', length x1 < f' /\
    ngx_run lim f StChunkStart s (hs ++ ext ++ CR :: LF :: x1) =
    ngx_run lim f' (after_size (hex_value hs)) (hex_value hs) x1.
Proof.
  intros Hne Hhex Hlim Hext Hl. destruct hs as [|h hs]; [congruence|].
  inversion Hhex as [|? ? Hh Hhex']; subst.
  destruct f as [|f]; [simpl in Hl; lia|].
  rewrite <- app_comm_cons, run_cons by discriminate. unfold ngx_step.
  rewrite (hexval_hex h Hh). cbv beta iota.
  assert (Hv : hex_value (h :: hs) = fold_left hstep hs (hex_digit_value h)) by reflexivity.
  destruct (hex_fwd lim hs (hex_digit_value h) (ext ++ CR :: LF :: x1) f Hhex'
              ltac:(rewrite <- Hv; exact Hlim) ltac:(simpl in Hl; lia)) as (f1 & Hl1 & E).
  rewrite E, <- Hv. clear E. set (v := hex_value (h :: hs)) in *.
  destruct Hext as [-> | (b & u & -> & Hb & Hu)].
  - rewrite app_nil_l in *. destruct f1 as [|[|f1]]; simpl in Hl1; try lia.
    rewrite run_cons by discriminate. unfold ngx_step.
    rewrite (proj2 (Nat.ltb_ge lim v) Hlim). change (hexval CR) with (@None nat).
    rewrite beq_refl. cbv beta iota. unfold after_size.
    destruct (v =? 0); rewrite run_cons by discriminate; unfold ngx_step, lf_byte;
      rewrite beq_refl; cbv beta iota; exists f1; (split; [lia|reflexivity]).
  - destruct f1 as [|f1]; [simpl in Hl1; lia|].
    rewrite <- app_comm_cons, run_cons by discriminate. unfold ngx_step.
    rewrite (proj2 (Nat.ltb_ge lim v) Hlim), (hexval_ext b Hb), (ext_not_cr b Hb), Hb.
    cbv beta iota. unfold after_size.
    destruct (v =? 0); cbv beta iota;
      [apply (skip_fwd_last lim)|apply (skip_fwd_ext lim)]; (exact Hu || (simpl in Hl1; lia)).
Qed.

(** *** Chunk data *)

Lemma skipn_len (l y : bytes) : skipn (length l) (l ++ y) = y.
Proof. induction l; simpl; auto. Qed.

Lemma firstn_len (l y : bytes) : firstn (length l) (l ++ y) = l.
Proof. induction l; simpl; congruence. Qed.

Lemma data_fwd lim f d x2 : 0 < length d -> length (d ++ CR :: LF :: x2) < f ->
  exists f', length x2 < f' /\
    ngx_run lim f StChunkData (length d) (d ++ CR :: LF :: x2) =
    match ngx_run lim f' StChunkStart 0 x2 with NDone b r => NDone (d ++ b) r | o => o end.
Proof.
  intros Hd Hl. rewrite length_app in Hl. simpl in Hl.
  destruct f as [|f]; [lia|]. rewrite run_data.
  rewrite (proj2 (Nat.ltb_ge _ _)) by (rewrite length_app; simpl; lia).
  rewrite skipn_len, firstn_len.
  destruct f as [|[|f]]; try lia.
  rewrite run_cons by discriminate. unfold ngx_step. rewrite beq_refl. cbv beta iota.
  rewrite run_cons by discriminate. unfold ngx_step, lf_byte. rewrite beq_refl. cbv beta iota.
  exists f. split; [lia|reflexivity].
Qed.

Lemma data_back lim f n x b r : 0 < n -> ngx_run lim f StChunkData n x = NDone b r ->
  exists d x2 data f', f' < f /\ length d = n /\ x = d ++ CR :: LF :: x2 /\ b = d ++ data /\
    ngx_run lim f' StChunkStart 0 x2 = NDone data r.
Proof.
  intros Hn H. destruct f as [|f]; [discriminate|]. rewrite run_data in H.
  destruct (length x <? n) eqn:L; [discriminate|]. apply Nat.ltb_ge in L.
  destruct (ngx_run lim f StAfterData 0 (skipn n x)) as [b0 r0| |] eqn:E; try discriminate.
  injection H as <- <-.
  apply run_done_inv in E as (f1 & c & x' & -> & Ex & E); [|discriminate].
  unfold ngx_step in E. destruct (byte_eqb c CR) eqn:Ecr; cbv beta iota in E; [|destruct E].
  apply byte_eqb_eq in Ecr. subst c.
  apply run_done_inv in E as (f2 & c & x'' & -> & -> & E); [|discriminate].
  unfold ngx_step, lf_byte in E. destruct (byte_eqb c LF) eqn:Elf; cbv beta iota in E; [|destruct E].
  apply byte_eqb_eq in Elf. subst c.
  exists (firstn n x), x'', b0, f2. split; [lia|]. split; [apply firstn_length_le; lia|].
  split; [rewrite <- Ex; symmetry; apply firstn_skipn|]. split; [reflexivity|exact E].
Qed.

(** *** Trailer section *)

Lemma trailer_fwd lim p x x' : Trailers (nginx_dev lim) p x x' ->
  forall f s, length x < f -> ngx_run lim f StTrailer s x = NDone [] x'.
Proof.
  induction 1 as [x tr x' Hs _ | x x' _ E | x x1 b c x' _ E Hc _ IH]; intros f s Hf.
  - discriminate Hs.
  - apply next_line_inv in E as [-> _]. rewrite app_nil_l in *.
    destruct f as [|[|f]]; simpl in Hf; try lia.
    rewrite run_cons by discriminate. unfold ngx_step. rewrite beq_refl. cbv beta iota.
    rewrite run_cons by discriminate. unfold ngx_step. rewrite beq_refl. reflexivity.
  - apply next_line_inv in E as [-> Hn].
    inversion Hc as [|? ? Hb Hc']; subst.
    assert (Hu : no_crlf c) by (apply no_crlf_of; [exact Hc'|intros H; apply Hn; right; exact H]).
    destruct f as [|f]; [simpl in Hf; lia|].
    rewrite <- app_comm_cons, run_cons by discriminate. unfold ngx_step.
    rewrite (byte_eqb_false _ _ Hb), (byte_eqb_false b LF) by (intros ->; apply Hn; left; reflexivity).
    cbv beta iota.
    destruct (skip_fwd_hdr lim s c x1 f Hu ltac:(simpl in Hf; lia)) as (f' & Hl' & ->).
    apply IH. exact Hl'.
Qed.

Lemma trailer_back lim p f : forall s x b r,
  ngx_run lim f StTrailer s x = NDone b r -> b = [] /\ Trailers (nginx_dev lim) p x r.
Proof.
  induction f as [f IH] using lt_wf_ind. intros s x b r H.
  apply run_done_inv in H as (f0 & c & x' & -> & -> & H); [|discriminate].
  unfold ngx_step in H.
  destruct (byte_eqb c CR) eqn:Ecr; cbv beta iota in H.
  - apply byte_eqb_eq in Ecr. subst c.
    apply run_done_inv in H as (f1 & d & x'' & -> & -> & H); [|discriminate].
    unfold ngx_step in H. destruct (byte_eqb d LF) eqn:Elf; cbv beta iota in H; [|destruct H].
    apply byte_eqb_eq in Elf. subst d. destruct H as [-> ->]. split; [reflexivity|].
    apply T_end; [reflexivity|]. apply (next_line_crlf [] x''). intros [].
  - destruct (byte_eqb c LF) eqn:Elf; cbv beta iota in H; [destruct H|].
    destruct (skip_back_hdr lim _ _ _ _ _ H) as (u & x1 & f' & Hf & -> & Hu & H').
    destruct (IH f' ltac:(lia) s x1 b r H') as [-> HT]. split; [reflexivity|].
    apply (T_line _ _ _ x1 c u); [reflexivity| | |exact HT].
    + apply (next_line_crlf (c :: u) x1).
      intros [E|E]; [apply (byte_eqb_neq _ _ Elf); auto|exact (no_crlf_lf _ Hu E)].
    + constructor; [apply byte_eqb_neq; exact Ecr|exact (no_crlf_cr _ Hu)].
Qed.

(** ** Refinement *)

Lemma ngx_sound lim p f : bare_cr_chunk p = false -> forall s x b r,
  ngx_run lim f StChunkStart s x = NDone b r -> XChunked (nginx_dev lim) p x b r.
Proof.
  intros Hcr. induction f as [f IH] using lt_wf_ind. intros s x b r H.
  apply run_done_inv in H as (f0 & h & x' & -> & -> & H); [|discriminate].
  unfold ngx_step in H. rewrite hexval_spec in H.
  destruct (is_hexdig h) eqn:Eh; cbv beta iota in H; [|destruct H].
  change (hex_digit_value h) with (hex_value [h]) in H.
  destruct (hex_back lim x' f0 [h] b r H) as (hs & ext & x1 & f' & Hf & -> & Hhs & Hext & Hlim & H').
  change ([h] ++ hs) with (h :: hs) in Hlim, H'.
  assert (Hnoext : ~ In LF ext).
  { destruct Hext as [-> | (c & u & -> & Hc & Hu)]; [intros []|].
    intros [E|E]; [exact (ext_not_lf c Hc E)|exact (no_crlf_lf _ Hu E)]. }
  assert (Hnl : next_line false (h :: hs ++ ext ++ CR :: LF :: x1) = LOk ((h :: hs) ++ ext) x1).
  { change (h :: hs ++ ext ++ CR :: LF :: x1) with ((h :: hs) ++ ext ++ CR :: LF :: x1).
    rewrite app_assoc. apply next_line_crlf.
    intros E. apply in_app_or in E as [E|E]; [|exact (Hnoext E)].
    assert (Hall : all_hex (h :: hs)) by (constructor; assumption).
    pose proof (proj1 (Forall_forall _ _) Hall LF E) as HL. vm_compute in HL. discriminate HL. }
  assert (Hall : all_hex (h :: hs)) by (constructor; assumption).
  assert (Hext' : chunk_ext_ok (nginx_dev lim) ext).
  { unfold chunk_ext_ok. simpl.
    destruct Hext as [-> | (c & u & -> & Hc & Hu)]; [left; reflexivity|].
    right. exists c, u. split; [reflexivity|split; [exact Hc|exact (no_crlf_cr _ Hu)]]. }
  unfold after_size in H'. destruct (hex_value (h :: hs) =? 0) eqn:Ez.
  - apply Nat.eqb_eq in Ez. destruct (trailer_back lim p f' _ _ _ _ H') as [-> HT].
    eapply XC_last; [rewrite Hcr, line_nocr; exact Hnl| |exact Hext'|exact HT].
    apply hex_zero_zeros; [discriminate|exact Hall|exact Ez].
  - apply Nat.eqb_neq in Ez.
    destruct (data_back lim f' (hex_value (h :: hs)) _ _ _ ltac:(lia) H') as (d & x2 & data & f'' & Hf' & Hd & Ex1 & -> & H'').
    eapply XC_chunk; [rewrite Hcr, line_nocr; exact Hnl| |exact Hext'|lia|exact Hlim|exact Hd|exact Ex1|].
    + apply plus_of; [discriminate|exact Hall].
    + exact (IH f'' ltac:(lia) 0 x2 data r H'').
Qed.

Lemma ext_tail_of lim hs ext : chunk_ext_ok (nginx_dev lim) ext -> ~ In LF (hs ++ ext) -> ext_tail_ok ext.
Proof.
  unfold chunk_ext_ok. simpl. intros [-> | (b & u & -> & Hb & Hu)] Hn; [left; reflexivity|].
  right. exists b, u. split; [reflexivity|split; [exact Hb|]].
  apply no_crlf_of; [exact Hu|]. intros E. apply Hn. apply in_or_app. right. right. exact E.
Qed.

Lemma ngx_complete lim p x b r : bare_cr_chunk p = false -> XChunked (nginx_dev lim) p x b r ->
  forall f s, length x < f -> ngx_run lim f StChunkStart s x = NDone b r.
Proof.
  intros Hcr.
  induction 1 as [x x1 zs ext x' E Hz He Ht | x x1 hs ext d x2 data x' E Hh He Hp Hw Hl Ex1 _ IH];
    intros f s Hf; rewrite Hcr, line_nocr in E.
  - apply next_line_inv in E as [-> Hn]. rewrite <- app_assoc in *.
    pose proof (alpha_ok_sound _ _ _ zeros_zero Hz) as Hz0.
    assert (Hv : hex_value zs = 0).
    { apply hex_value_zeros. eapply Forall_impl; [|exact Hz0]. intros c Hc. apply byte_eqb_eq. exact Hc. }
    destruct (line_fwd lim zs ext x1 s f (not_nullable_nonempty _ _ zeros_nn Hz)
                (alpha_ok_sound _ _ _ zeros_hexdig Hz) ltac:(lia) (ext_tail_of lim zs ext He Hn) Hf)
      as (f' & Hl' & ->).
    rewrite Hv. exact (trailer_fwd lim p _ _ Ht f' 0 Hl').
  - apply next_line_inv in E as [-> Hn]. rewrite <- app_assoc in *.
    destruct (line_fwd lim hs ext x1 s f (not_nullable_nonempty _ _ chunk_size_nn Hh)
                (alpha_ok_sound _ _ _ chunk_size_hexdig Hh) Hw (ext_tail_of lim hs ext He Hn) Hf)
      as (f' & Hl' & ->).
    unfold after_size. rewrite (proj2 (Nat.eqb_neq (hex_value hs) 0) ltac:(lia)). subst x1.
    rewrite <- Hl.
    destruct (data_fwd lim f' d x2 ltac:(lia) Hl') as (f'' & Hl'' & ->).
    rewrite (IH f'' 0 Hl''). reflexivity.
Qed.

(** nginx's chunked parser is [XChunked] with nginx's deviations, for every
    profile that, like nginx, treats a bare CR in a chunk line as invalid
    (the rest of the profile only matters for RFC trailers, which nginx
    skips). *)
Theorem ngx_refines lim p x b r : bare_cr_chunk p = false ->
  ngx_chunked lim x = NDone b r <-> XChunked (nginx_dev lim) p x b r.
Proof.
  intros Hcr. split.
  - apply ngx_sound. exact Hcr.
  - intros H. apply (ngx_complete lim p x b r Hcr H). lia.
Qed.

(** ** Each deviation is used *)

Lemma chunked_line p x d tr x' : Chunked p x d tr x' ->
  exists hs ext x1, line false (bare_cr_chunk p) x = LOk (hs ++ ext) x1 /\
    ((matches zeros hs /\ matches chunk_ext ext /\ Fields p PTrailer None false x1 tr x')
     \/ (matches chunk_size hs /\ 0 < hex_value hs)).
Proof.
  destruct 1 as [x x1 zs ext tr x' E Hz He HF | x x1 hs ext d x2 data tr x' E Hh He Hp _ _ _].
  - exists zs, ext, x1. split; [exact E|left; auto].
  - exists hs, ext, x1. split; [exact E|right; auto].
Qed.

Lemma fields_line p pos cur first x fs x' : Fields p pos cur first x fs x' ->
  exists c x1, pline p pos x = LOk c x1 /\
    (c = [] \/ (exists n r, c = n ++ COLON :: r) \/ (cur = None /\ first = true)
     \/ (exists n r, cur = Some (n, r))).
Proof.
  destruct 1 as [cur first x x' o E _ | cur first x x1 n r o fs x' E _ _ _
                | cur first x x1 n w r o fs x' _ E _ _ _ _ _
                | x x1 b c fs x' _ E _ _ | first x x1 n r b c k fs x' _ E _ _].
  - exists [], x'. split; [exact E|left; reflexivity].
  - exists (n ++ COLON :: r), x1. split; [exact E|right; left; eauto].
  - exists (n ++ w ++ COLON :: r), x1. split; [exact E|right; left].
    exists (n ++ w), r. rewrite <- app_assoc. reflexivity.
  - exists (b :: c), x1. split; [exact E|right; right; left; auto].
  - exists (b :: c), x1. split; [exact E|right; right; right; eauto].
Qed.

(** A first line with chunk-size "0" and content [c], [c] not a valid
    zeros+chunk-ext and not a positive chunk-size. *)
Lemma zero_line_inv hs ext : hs ++ ext = [x30] -> matches zeros hs -> ext = [].
Proof.
  intros E Hz. destruct hs as [|h [|h2 hs]].
  - exfalso. exact (not_nullable_nonempty _ _ zeros_nn Hz eq_refl).
  - injection E as _ E. exact E.
  - discriminate E.
Qed.

(** "0 \r\n\r\n": a bare SP after the last chunk-size. *)
Definition w_ext : bytes := [x30; SP; CR; LF; CR; LF].

Theorem ext_skip_needed lim :
  ngx_chunked lim w_ext = NDone [] [] /\ forall p d tr x', ~ Chunked p w_ext d tr x'.
Proof.
  split; [reflexivity|]. intros p d tr x' H.
  apply chunked_line in H as (hs & ext & x1 & E & H).
  assert (E0 : line false (bare_cr_chunk p) w_ext = LOk [x30; SP] [CR; LF])
    by (destruct (bare_cr_chunk p); reflexivity).
  rewrite E0 in E.
  injection E as E _.
  destruct H as [(Hz & He & _) | (Hh & Hp)].
  - destruct hs as [|h [|h2 hs]].
    + exact (not_nullable_nonempty _ _ zeros_nn Hz eq_refl).
    + simpl in E. injection E as E1 E2. subst. apply matchb_spec in He. vm_compute in He. discriminate He.
    + simpl in E. injection E as E1 E2 E3. subst. pose proof (alpha_ok_sound _ _ _ zeros_zero Hz) as Hf.
      inversion Hf as [|? ? _ Hf']; subst. inversion Hf'. discriminate.
  - destruct hs as [|h [|h2 hs]].
    + exact (not_nullable_nonempty _ _ chunk_size_nn Hh eq_refl).
    + simpl in E. injection E as E1 E2. subst. vm_compute in Hp. lia.
    + simpl in E. injection E as E1 E2 E3. subst. pose proof (alpha_ok_sound _ _ _ chunk_size_hexdig Hh) as Hf.
      inversion Hf as [|? ? _ Hf']; subst. inversion Hf'. discriminate.
Qed.

(** "0\r\n\x01\r\n\r\n": a trailer line that is not a field line. *)
Definition w_tr : bytes := [x30; CR; LF; x01; CR; LF; CR; LF].

Theorem trailer_skip_needed lim :
  ngx_chunked lim w_tr = NDone [] [] /\ forall p d tr x', ~ Chunked p w_tr d tr x'.
Proof.
  split; [reflexivity|]. intros p d tr x' H.
  apply chunked_line in H as (hs & ext & x1 & E & H).
  assert (E0 : line false (bare_cr_chunk p) w_tr = LOk [x30] [x01; CR; LF; CR; LF])
    by (destruct (bare_cr_chunk p); reflexivity).
  rewrite E0 in E.
  injection E as E <-.
  destruct H as [(Hz & _ & HF) | (Hh & Hp)].
  - apply fields_line in HF as (c & x1 & E2 & Hc).
    assert (E3 : pline p PTrailer [x01; CR; LF; CR; LF] = LOk [x01] [CR; LF])
      by (unfold pline; destruct (bare_lf p PTrailer), (bare_cr p PTrailer); reflexivity).
    rewrite E3 in E2. injection E2 as <- _.
    destruct Hc as [Hc | [(n & r & Hc) | [(_ & Hc) | (n & r & Hc)]]]; try discriminate Hc.
    destruct n as [|a [|a2 n]]; simpl in Hc; injection Hc; intros; discriminate.
  - destruct hs as [|h [|h2 hs]].
    + exact (not_nullable_nonempty _ _ chunk_size_nn Hh eq_refl).
    + simpl in E. injection E as E1 E2. subst. vm_compute in Hp. lia.
    + discriminate E.
Qed.

(** ** Agreement with RFC receivers

    Every RFC profile whose trailer lines need CRLF accepts a subset of
    what nginx accepts (up to nginx's size limit), and nginx is a function,
    so when both accept they find the same end of the chunked body
    ([nginx_rfc_agree]).  The deviations make nginx accept more; they never
    move a boundary that an RFC receiver also accepts. *)

Definition not_cr (b : byte) : bool := negb (byte_eqb b CR).

Lemma field_rest_not_cr : alpha_ok not_cr field_line_rest = true.
Proof. vm_compute. reflexivity. Qed.
Lemma token_not_cr : alpha_ok not_cr token = true.
Proof. vm_compute. reflexivity. Qed.
Lemma chunk_ext_not_cr : alpha_ok not_cr chunk_ext = true.
Proof. vm_compute. reflexivity. Qed.
Lemma chunk_ext_first_start : first_ok ext_start chunk_ext = true.
Proof. vm_compute. reflexivity. Qed.

Lemma no_cr_of_alpha r u : alpha_ok not_cr r = true -> matches r u -> ~ In CR u.
Proof.
  intros Ha Hm Hin. pose proof (alpha_ok_sound _ _ _ Ha Hm) as H.
  apply (proj1 (Forall_forall _ _) H) in Hin. vm_compute in Hin. discriminate Hin.
Qed.

Lemma forall_not_cr u : ~ In CR u -> Forall (fun c => c <> CR) u.
Proof. intros H. apply Forall_forall. intros c Hc ->. contradiction. Qed.

Lemma ltrim_cr u : In CR u -> In CR (ltrim u).
Proof.
  induction u as [|b u IH]; [intros []|]. intros H. simpl.
  destruct (is_sp_htab b) eqn:Eb; [|exact H].
  destruct H as [->|H]; [vm_compute in Eb; discriminate Eb|exact (IH H)].
Qed.

Lemma rtrim_cr u : In CR u -> In CR (rtrim u).
Proof. intros H. unfold rtrim. apply (proj1 (in_rev _ _)), ltrim_cr, (proj1 (in_rev _ _)), H. Qed.

Lemma flush_no_cr p pos cur o : flush p pos cur = Some o -> forall n r, cur = Some (n, r) -> ~ In CR r.
Proof.
  intros H n r ->. pose proof (flush_crfree _ _ _ _ _ H) as Hc. intros Hin.
  apply (proj1 (Forall_forall _ _) Hc) in Hin. vm_compute in Hin. discriminate Hin.
Qed.

Lemma fields_trailers lim p cur first x fs x' : Fields p PTrailer cur first x fs x' ->
  bare_lf p PTrailer = false -> bare_cr p PTrailer = false -> first = false ->
  (forall n r, cur = Some (n, r) -> ~ In CR r) /\ Trailers (nginx_dev lim) p x x'.
Proof.
  induction 1 as [cur first x x' o E Hfl | cur first x x1 n r o fs x' E Hn Hfl _ IH
                 | cur first x x1 n w r o fs x' _ E Hn _ Hwf Hfl _ IH
                 | x x1 b c fs x' _ E _ _ _ | first x x1 n r b c k fs x' _ E Hb _ IH];
    intros Hblf Hbcr Hfirst; unfold pline in E; rewrite Hbcr, line_nocr in E.
  - rewrite Hblf in E. split; [exact (flush_no_cr _ _ _ _ Hfl)|apply T_end; [reflexivity|exact E]].
  - rewrite Hblf in E. destruct (IH Hblf Hbcr eq_refl) as [Hr HT]. split; [exact (flush_no_cr _ _ _ _ Hfl)|].
    assert (Hno : ~ In CR (n ++ COLON :: r)).
    { intros Hin. apply in_app_or in Hin as [Hin|[Hin|Hin]].
      - exact (no_cr_of_alpha _ _ token_not_cr Hn Hin).
      - discriminate Hin.
      - exact (Hr n r eq_refl Hin). }
    destruct (n ++ COLON :: r) as [|b0 c0] eqn:Ec; [destruct n; discriminate|].
    apply (T_line _ _ _ x1 b0 c0); [reflexivity|exact E|apply forall_not_cr; exact Hno|exact HT].
  - rewrite Hblf in E. destruct (IH Hblf Hbcr eq_refl) as [Hr HT]. split; [exact (flush_no_cr _ _ _ _ Hfl)|].
    assert (Hno : ~ In CR (n ++ w ++ COLON :: r)).
    { intros Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (no_cr_of_alpha _ _ token_not_cr Hn Hin)|].
      apply in_app_or in Hin as [Hin|[Hin|Hin]].
      - eapply forallb_forall in Hwf; [|exact Hin]. vm_compute in Hwf. discriminate Hwf.
      - discriminate Hin.
      - exact (Hr n r eq_refl Hin). }
    destruct (n ++ w ++ COLON :: r) as [|b0 c0] eqn:Ec; [destruct n, w; discriminate|].
    apply (T_line _ _ _ x1 b0 c0); [reflexivity|exact E|apply forall_not_cr; exact Hno|exact HT].
  - discriminate Hfirst.
  - rewrite Hblf in E. destruct (IH Hblf Hbcr eq_refl) as [Hr HT].
    pose proof (Hr n (rtrim r ++ repeat SP (S k) ++ ltrim (b :: c)) eq_refl) as Hr'. split.
    + intros n0 r0 E0. injection E0 as <- <-. intros Hin. apply Hr'. apply in_or_app. left.
      apply rtrim_cr. exact Hin.
    + apply (T_line _ _ _ x1 b c); [reflexivity|exact E| |exact HT].
      apply forall_not_cr. intros Hin. apply Hr'. apply in_or_app. right. apply in_or_app. right.
      apply ltrim_cr. exact Hin.
Qed.

Lemma chunk_ext_tail lim ext : matches chunk_ext ext -> chunk_ext_ok (nginx_dev lim) ext.
Proof.
  unfold chunk_ext_ok. simpl. intros H.
  destruct ext as [|b r]; [left; reflexivity|right]. exists b, r. split; [reflexivity|split].
  - exact (first_ok_sound _ _ _ _ chunk_ext_first_start H).
  - apply forall_not_cr. intros Hin. apply (no_cr_of_alpha _ _ chunk_ext_not_cr H). right. exact Hin.
Qed.

Theorem rfc_to_nginx p x d tr x' : Chunked p x d tr x' -> bare_lf p PTrailer = false ->
  bare_cr_trailer p = false ->
  exists L, forall lim, L <= lim -> XChunked (nginx_dev lim) p x d x'.
Proof.
  intros H Hb Hbcr.
  induction H as [x x1 zs ext tr x' E Hz He HF | x x1 hs ext d x2 data tr x' E Hh He Hp Hl Ex1 _ IH].
  - exists 0. intros lim _. eapply XC_last; [exact E|exact Hz|apply chunk_ext_tail; exact He|].
    exact (proj2 (fields_trailers lim p _ _ _ _ _ HF Hb Hbcr eq_refl)).
  - destruct IH as [L IH]. exists (Nat.max (hex_value hs) L). intros lim Hlim.
    eapply XC_chunk; [exact E|exact Hh|apply chunk_ext_tail; exact He|exact Hp| |exact Hl|exact Ex1|].
    + unfold within. simpl. lia.
    + apply IH. lia.
Qed.

Lemma trailers_lim lim lim' p x x' : Trailers (nginx_dev lim) p x x' -> Trailers (nginx_dev lim') p x x'.
Proof.
  induction 1 as [x tr x' Hs _ | x x' _ E | x x1 b c x' _ E Hc _ IH].
  - discriminate Hs.
  - apply T_end; [reflexivity|exact E].
  - apply (T_line _ _ _ x1 b c); [reflexivity|exact E|exact Hc|exact IH].
Qed.

Lemma xchunked_lim lim lim' p x b r : lim <= lim' ->
  XChunked (nginx_dev lim) p x b r -> XChunked (nginx_dev lim') p x b r.
Proof.
  intros Hle. induction 1 as [x x1 zs ext x' E Hz He Ht | x x1 hs ext d x2 data x' E Hh He Hp Hw Hl Ex1 _ IH].
  - eapply XC_last; [exact E|exact Hz|exact He|exact (trailers_lim _ _ _ _ _ Ht)].
  - eapply XC_chunk; [exact E|exact Hh|exact He|exact Hp| |exact Hl|exact Ex1|exact IH].
    unfold within in *. simpl in *. lia.
Qed.

(** When nginx and an RFC receiver (trailer lines with CRLF, bare CR
    invalid in chunk and trailer lines) both accept a chunked body, they
    agree on its content and on where it ends. *)
Theorem nginx_rfc_agree lim p x b r d tr x' :
  ngx_chunked lim x = NDone b r -> Chunked p x d tr x' -> bare_lf p PTrailer = false ->
  bare_cr_chunk p = false -> bare_cr_trailer p = false ->
  b = d /\ r = x'.
Proof.
  intros Hn Hc Hb Hcc Hct. destruct (rfc_to_nginx p x d tr x' Hc Hb Hct) as [L HL].
  pose proof (HL (Nat.max lim L) ltac:(lia)) as H1.
  apply (ngx_refines lim p) in Hn; [|exact Hcc]. apply (xchunked_lim lim (Nat.max lim L)) in Hn; [|lia].
  apply (ngx_refines _ p) in Hn, H1; [|exact Hcc|exact Hcc]. rewrite Hn in H1. injection H1 as -> ->. auto.
Qed.
