(** * Models of the request body filters (nginx-1.31.10), independent of
    CompCert's syntax and of VST's logic.

    - [pc]: one call of ngx_http_parse_chunked, as the proved model
      [SpecChunked.chunked] gives it (keep_trailers = 0);
    - [cwf]: the parser state a filter may hold between calls;
    - [dloop]/[dfinal]: the loop of ngx_http_discard_request_body_filter
      over one buffer. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecChunked VerifLib.

Definition vl (z : Z) : val := Vlong (Int64.repr z).

(** [ctx->state] back to the machine state (the codes are those of
    [cst_code]; other values do not occur). *)
Definition cst_of (z : Z) : cst :=
  if z =? 1 then CSize else if z =? 2 then CExt else if z =? 3 then CExtAlmost
  else if z =? 4 then CData else if z =? 5 then CAfter else if z =? 6 then CAfterAlmost
  else if z =? 7 then CLastExt else if z =? 8 then CLastExtAlmost
  else if z =? 9 then CTrailer else if z =? 10 then CTrailerAlmost
  else if z =? 11 then CTHeader else if z =? 12 then CTHeaderAlmost else CStart.

Lemma cst_of_code q : cst_of (cst_code q) = q.
Proof. destruct q; reflexivity. Qed.

(** One call of [ngx_http_parse_chunked(r, b, ctx, 0)] on the buffer [s]
    with [b->pos] at [pos] and [*ctx = (q, sz, _)]. *)
Definition pc (s : list byte) (pos : Z) (q : cst) (sz : Z) : result :=
  chunked false (bytes s) pos q sz.

(** What the call leaves in [b->pos] and [ctx->state]. *)
Definition opos (r : result) (pos : Z) : Z :=
  match r_pos r with Some k => k | None => pos end.
Definition ost (r : result) (q : cst) : cst :=
  match r_state r with Some c => cst_of c | None => q end.
Definition olen (r : result) (len : val) : val :=
  match r_length r with Some l => vl l | None => len end.

(** The parser state a caller holds between calls: [ctx->size] a valid
    [off_t], and [wf] once a chunk whose data was all taken
    ([sw_chunk_data] with size 0) is read as [sw_after_data], as the parser
    reads it. *)
Definition cwf (q : cst) (sz : Z) : Prop := 0 <= sz <= MAXOFF /\ wf (adjust q sz) sz.

(** ** The discard filter's loop *)

(** How the loop ends: [NGX_DONE] (state 0), [NGX_AGAIN] (the state saved),
    invalid ([ctx->state] code), or out of fuel (never: [dfinal_fuel]). *)
Inductive dout :=
  | DDone (pos sz : Z) (len : val)
  | DAgain (pos : Z) (q : cst) (sz : Z) (len : val)
  | DInval (st pos sz : Z) (len : val)
  | DFuel.

Definition ost_code (r : result) (q : cst) : Z :=
  match r_state r with Some c => c | None => cst_code q end.

Fixpoint dloop (n : nat) (s : list byte) (pos : Z) (q : cst) (sz : Z) (len : val) : dout :=
  match n with
  | O => DFuel
  | S n' =>
      let r := pc s pos q sz in
      let pos1 := opos r pos in
      let q1 := ost r q in
      let sz1 := r_size r in
      let len1 := olen r len in
      if r_rc r =? NGX_OK then
        if Zlength s - pos1 >? sz1 then dloop n' s (pos1 + sz1) q1 0 len1
        else dloop n' s (Zlength s) q1 (sz1 - (Zlength s - pos1)) len1
      else if r_rc r =? NGX_DONE then DDone pos1 sz1 len1
      else if r_rc r =? NGX_AGAIN then DAgain pos1 q1 sz1 len1
      else DInval (ost_code r q) pos1 sz1 len1
  end.

Definition dfuel (s : list byte) (pos : Z) : nat := Z.to_nat (Zlength s - pos + 1).

Definition dfinal (s : list byte) (pos : Z) (q : cst) (sz : Z) (len : val) : dout :=
  dloop (dfuel s pos) s pos q sz len.

(** ** Facts about one call of the parser *)

Lemma run_range kt k l q sz :
  match run kt k l q sz with
  | OEnd rc k' _ _ =>
      k <= k' <= k + Z.of_nat (length l) /\
      (rc = NGX_OK -> k' < k + Z.of_nat (length l)) /\
      (rc = NGX_AGAIN -> k' = k + Z.of_nat (length l))
  | ODone k' _ => k <= k' < k + Z.of_nat (length l)
  | OInval _ => True
  end.
Proof.
  revert k q sz. induction l as [|c l IH]; intros k q sz; simpl.
  - split; [lia|]. split; [intro E; discriminate E|]. intros _; lia.
  - destruct (step kt q sz c) as [q' sz'| | |] eqn:E.
    + specialize (IH (k + 1) q' sz').
      destruct (run kt (k + 1) l q' sz') as [rc k' ? ?|k' ?|?]; [|lia|exact I].
      destruct IH as (? & ? & ?). split; [lia|]. split; intro; [|subst]; lia.
    + split; [lia|]. split; intro; [lia|subst; discriminate].
    + lia.
    + exact I.
Qed.

Lemma bytes_ok_bytes s : bytes_ok (bytes s).
Proof.
  unfold bytes_ok, bytes. rewrite Forall_map. apply Forall_forall.
  intros x _. pose proof (Byte.unsigned_range_2 x). unfold Byte.max_unsigned, Byte.modulus, Byte.wordsize, Wordsize_8.wordsize in *. simpl in *. lia.
Qed.

Lemma adjust_idem q sz : adjust (adjust q sz) sz = adjust q sz.
Proof. destruct q; simpl; auto. destruct (sz =? 0) eqn:E; simpl; rewrite ?E; reflexivity. Qed.

Lemma pc_adjust s pos q sz : pc s pos q sz = pc s pos (adjust q sz) sz.
Proof. unfold pc, chunked. rewrite adjust_idem. reflexivity. Qed.

Lemma length_skipn_bytes s pos :
  0 <= pos <= Zlength s -> Z.of_nat (length (skipn (Z.to_nat pos) (bytes s))) = Zlength s - pos.
Proof.
  intro. rewrite length_skipn. unfold bytes. rewrite length_map.
  rewrite Zlength_correct in *. lia.
Qed.

Lemma wf_cwf q sz : wf q sz -> cwf q sz.
Proof.
  intros [Hs Hq]. split; [lia|]. split; [lia|].
  intro H. apply Hq. destruct q; simpl in H; auto.
Qed.

Lemma ost_code_some r q c : r_state r = Some (cst_code c) -> ost r q = c.
Proof. unfold ost. intros ->. apply cst_of_code. Qed.

Lemma pc_facts s pos q sz :
  0 <= pos <= Zlength s -> cwf q sz ->
  let r := pc s pos q sz in
  pos <= opos r pos <= Zlength s /\ 0 <= r_size r <= MAXOFF /\
  (r_rc r = NGX_OK \/ r_rc r = NGX_AGAIN \/ r_rc r = NGX_DONE \/ r_rc r = NGX_ERROR) /\
  (r_rc r = NGX_OK ->
     opos r pos < Zlength s /\ ost r q = CData /\ r_state r = Some (cst_code CData) /\
     0 < r_size r /\ exists l, r_length r = Some l /\ 1 <= l <= MAXOFF) /\
  (r_rc r = NGX_AGAIN ->
     opos r pos = Zlength s /\ cwf (ost r q) (r_size r) /\
     (exists c, r_state r = Some (cst_code c)) /\
     exists l, r_length r = Some l /\ 1 <= l <= MAXOFF) /\
  (r_rc r = NGX_DONE -> r_state r = Some 0).
Proof.
  intros Hp [Hsz Hw] r. subst r. rewrite pc_adjust.
  assert (Ea : adjust (adjust q sz) sz = adjust q sz) by apply adjust_idem.
  remember (adjust q sz) as q' eqn:Eq'. clear Eq'.
  pose proof (chunked_size_ok false (bytes s) pos q' sz (bytes_ok_bytes s) Hw) as HS.
  pose proof (chunked_length_ok false (bytes s) pos q' sz (bytes_ok_bytes s) Hw) as HL.
  pose proof (chunked_inv false (bytes s) pos q' sz) as HI.
  pose proof (length_skipn_bytes s pos Hp) as Hlen.
  pose proof (run_range false pos (skipn (Z.to_nat pos) (bytes s)) q' sz) as R.
  rewrite Hlen in R.
  unfold pc. cbv zeta in HL. unfold chunked in *. rewrite Ea in *.
  destruct (run false pos (skipn (Z.to_nat pos) (bytes s)) q' sz) as [rc k qq sz1|k sz1|sz1] eqn:Erun;
    cbn [finish] in *.
  - destruct (Z.gtb_spec sz1 (MAXOFF - 9)); cbn [r_rc r_pos r_size r_state r_length opos] in *.
    + split; [lia|]. split; [auto|]. split; [right; right; right; reflexivity|].
      split; [intro E; discriminate E|]. split; [intro E; discriminate E|]. intro E; discriminate E.
    + destruct R as (R1 & R2 & R3).
      assert (Hrc : rc = NGX_OK \/ rc = NGX_AGAIN).
      { pose proof (run_wf false pos (skipn (Z.to_nat pos) (bytes s)) q' sz
          (bytes_ok_skipn _ _ (bytes_ok_bytes s)) Hw) as W.
        rewrite Erun in W. tauto. }
      split; [lia|]. split; [auto|]. split; [destruct Hrc; subst; auto|].
      split.
      * intro E. subst rc. specialize (HL (or_introl eq_refl)). destruct HL as [HL1 HL2].
        destruct (HL2 eq_refl) as [Hst Hpos]. split; [lia|].
        split; [unfold ost; rewrite Hst; reflexivity|]. split; [auto|]. split; [auto|]. auto.
      * split.
        -- intro E. subst rc. specialize (HL (or_intror eq_refl)). destruct HL as [HL1 _].
           split; [lia|]. split.
           ++ unfold ost. cbn. rewrite cst_of_code. apply wf_cwf.
              apply (HI qq NGX_AGAIN); auto using bytes_ok_bytes.
           ++ split; [eauto|]. auto.
        -- intro E; destruct Hrc; subst; discriminate.
  - cbn [r_rc r_pos r_size r_state r_length opos] in *.
    split; [lia|]. split; [auto|]. split; [right; right; left; reflexivity|].
    split; [intro E; discriminate E|]. split; [intro E; discriminate E|]. auto.
  - cbn [r_rc r_pos r_size r_state r_length opos] in *.
    split; [lia|]. split; [auto|]. split; [right; right; right; reflexivity|].
    split; [intro E; discriminate E|]. split; [intro E; discriminate E|]. intro E; discriminate E.
Qed.

(** ** The discard loop terminates within its fuel *)

Lemma cwf_data_taken sz : 0 <= sz <= MAXOFF -> cwf CData sz.
Proof.
  intro. split; [lia|]. unfold wf, adjust. destruct (Z.eqb_spec sz 0).
  - split; [lia|]. intros [E|[E|E]]; discriminate.
  - split; [lia|]. intros _. lia.
Qed.

Lemma dloop_stable N : forall n m s pos q sz len,
  (n <= N)%nat -> (dfuel s pos <= n)%nat -> (dfuel s pos <= m)%nat ->
  0 <= pos <= Zlength s -> cwf q sz ->
  dloop n s pos q sz len = dloop m s pos q sz len /\ dloop n s pos q sz len <> DFuel.
Proof.
  induction N as [|N IH]; intros n m s pos q sz len HN Hn Hm Hp Hw;
    unfold dfuel in *.
  - lia.
  - destruct n as [|n]; [lia|]. destruct m as [|m]; [lia|].
    pose proof (pc_facts s pos q sz Hp Hw) as (F1 & F2 & F3 & FOK & FAG & FDN).
    cbn [dloop].
    destruct (Z.eqb_spec (r_rc (pc s pos q sz)) NGX_OK) as [Eok|Eok].
    + destruct (FOK Eok) as (O1 & O2 & O3 & O4 & _). rewrite O2.
      destruct (Z.gtb_spec (Zlength s - opos (pc s pos q sz) pos) (r_size (pc s pos q sz))).
      * apply IH; unfold dfuel; try lia. apply cwf_data_taken. unfold MAXOFF; lia.
      * apply IH; unfold dfuel; try lia. apply cwf_data_taken. lia.
    + destruct (Z.eqb_spec (r_rc (pc s pos q sz)) NGX_DONE); [split; [auto|discriminate]|].
      destruct (Z.eqb_spec (r_rc (pc s pos q sz)) NGX_AGAIN); split; auto; discriminate.
Qed.

Lemma dfinal_eq s pos q sz len :
  0 <= pos <= Zlength s -> cwf q sz ->
  dfinal s pos q sz len =
    (let r := pc s pos q sz in
     let pos1 := opos r pos in
     let q1 := ost r q in
     let sz1 := r_size r in
     let len1 := olen r len in
     if r_rc r =? NGX_OK then
       if Zlength s - pos1 >? sz1 then dfinal s (pos1 + sz1) q1 0 len1
       else dfinal s (Zlength s) q1 (sz1 - (Zlength s - pos1)) len1
     else if r_rc r =? NGX_DONE then DDone pos1 sz1 len1
     else if r_rc r =? NGX_AGAIN then DAgain pos1 q1 sz1 len1
     else DInval (ost_code r q) pos1 sz1 len1) /\
  dfinal s pos q sz len <> DFuel.
Proof.
  intros Hp Hw. unfold dfinal.
  pose proof (dloop_stable (dfuel s pos) (dfuel s pos) (dfuel s pos) s pos q sz len
                ltac:(lia) ltac:(lia) ltac:(lia) Hp Hw) as [_ Hnf].
  split; [|exact Hnf].
  pose proof (pc_facts s pos q sz Hp Hw) as (F1 & F2 & F3 & FOK & FAG & FDN).
  unfold dfuel. destruct (Z.to_nat (Zlength s - pos + 1)) as [|n] eqn:En; [lia|].
  cbn [dloop]. cbv zeta.
  destruct (Z.eqb_spec (r_rc (pc s pos q sz)) NGX_OK) as [Eok|Eok]; auto.
  destruct (FOK Eok) as (O1 & O2 & O3 & O4 & _). rewrite O2.
  destruct (Z.gtb_spec (Zlength s - opos (pc s pos q sz) pos) (r_size (pc s pos q sz)));
    apply dloop_stable with (N := n); unfold dfuel; try lia; apply cwf_data_taken; unfold MAXOFF in *; lia.
Qed.

Lemma cwf_start : cwf CStart 0.
Proof. split; [unfold MAXOFF; lia|]. split; [unfold MAXOFF; lia|]. intros [E|[E|E]]; discriminate. Qed.
