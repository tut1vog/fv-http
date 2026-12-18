(** * IR2-T7: resuming the header-line and chunked parsers

    nginx parses a header line, and a chunked body, as the bytes come:
    when the buffer ends inside a line ([NGX_AGAIN]) the parser saves its
    state and is called again once [recv()] brought more bytes.
    [ImplDecide.c_req] calls each parser once on everything received, so
    the implementation refinement relied on the two being the same
    (trusted item T7).  For the request line fv-nginx proves it
    ([SpecProcessLine.reach_parse]); here are the other two, on the C
    models (VST-proven in fv-nginx):

    - [parse_two_calls]: [ngx_http_parse_header_line] on [s1 ++ s2] from
      offset [pos] gives what two calls give: one on [s1] that ends with
      [NGX_AGAIN], then one from offset [|s1|] that starts from the state
      the first saved in [r] ([resume]: [r->state], [header_hash],
      [lowcase_index], [lowcase_header], [header_name_start]); the
      pointers the second call does not write are those the first wrote
      ([omerge]: they stay in [r]).  [resume_ok]: a call from a new line
      always saves a usable state.
    - [chunked_two_calls]: the same for [ngx_http_parse_chunked], whose
      state is [ctx->state] and [ctx->size].

    Not covered: the callers' own loops across reads
    ([ngx_http_read_request_header], the request body filters) and the
    move of a partial line to a larger buffer
    ([ngx_http_alloc_large_header_buffer]), which rewrites every saved
    pointer by the same offset. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From NginxFV Require SpecHeader SpecChunked.
Import ListNotations.

Module C := NginxFV.SpecHeader.
Module K := NginxFV.SpecChunked.

Local Open Scope Z_scope.

(** ** Header lines *)

Definition orelse (a b : option Z) : option Z := match a with Some _ => a | None => b end.

(** The fields a call leaves in [r]: those it wrote, else those that were there. *)
Definition merge (o m : C.pm) : C.pm :=
  C.PM (C.st m) (C.hsh m) (C.idx m) (C.lc m) (orelse (C.inv m) (C.inv o)) (orelse (C.hns m) (C.hns o))
       (orelse (C.hne m) (C.hne o)) (orelse (C.hvs m) (C.hvs o)) (orelse (C.hve m) (C.hve o)).

Definition rmerge (o : C.pm) (r : C.res) : C.res :=
  match r with
  | C.RCont m => C.RCont (merge o m) | C.RDone m => C.RDone (merge o m)
  | C.RHDone m => C.RHDone (merge o m) | C.RInval m => C.RInval (merge o m)
  end.

Definition omerge (o : C.pm) (x : C.out) : C.out :=
  match x with
  | C.OAgain m => C.OAgain (merge o m) | C.ODone k m => C.ODone k (merge o m)
  | C.OHDone k m => C.OHDone k (merge o m) | C.OInval m => C.OInval (merge o m)
  end.

Lemma step_merge s k c o m : C.step false false s k c (merge o m) = rmerge o (C.step false false s k c m).
Proof.
  unfold C.step. cbn [merge C.st]. rewrite !andb_false_r. cbn [andb].
  destruct (C.st m); repeat match goal with |- context [if ?e then _ else _] => destruct e end; reflexivity.
Qed.

Lemma run_merge s : forall l k o m, C.run false false s k l (merge o m) = omerge o (C.run false false s k l m).
Proof.
  induction l as [|c l IH]; intros k o m; [reflexivity|]. cbn [C.run].
  rewrite step_merge. destruct (C.step false false s k c m); cbn [rmerge omerge]; [apply IH|reflexivity..].
Qed.

(** The buffer itself is read only through the byte given, outside the
    IIS check of upstream responses. *)
Lemma step_buf s s' k c m : C.step false false s k c m = C.step false false s' k c m.
Proof.
  unfold C.step. rewrite !andb_false_r. reflexivity.
Qed.

Lemma run_buf s s' : forall l k m, C.run false false s k l m = C.run false false s' k l m.
Proof.
  induction l as [|c l IH]; intros k m; [reflexivity|]. cbn [C.run].
  rewrite (step_buf s s'). destruct (C.step false false s' k c m); [apply IH|reflexivity..].
Qed.

Lemma run_app s : forall l1 l2 k m,
  C.run false false s k (l1 ++ l2) m =
  match C.run false false s k l1 m with
  | C.OAgain m1 => C.run false false s (k + Z.of_nat (length l1)) l2 m1
  | o => o
  end.
Proof.
  induction l1 as [|c l1 IH]; intros l2 k m; cbn [app C.run length].
  - rewrite Z.add_0_r. reflexivity.
  - destruct (C.step false false s k c m); try reflexivity.
    rewrite IH. destruct (C.run false false s (k + 1) l1 m0); try reflexivity.
    f_equal. lia.
Qed.

(** The state the next call starts from. *)
Definition resume (m : C.pm) : C.pm :=
  C.init (C.st m) (C.hsh m) (C.idx m) (C.lc m) (match C.hns m with Some h => h | None => 0 end).

Lemma merge_resume m : (C.st m = C.SName -> C.hns m <> None) -> merge m (resume m) = m.
Proof.
  destruct m as [q h i l iv a b c d]. cbn [C.st C.hns]. intros H.
  unfold merge, resume, C.init. cbn.
  destruct q; try reflexivity.
  destruct a as [a|]; [reflexivity|]. exfalso. apply (H eq_refl). reflexivity.
Qed.

Definition Saved (m : C.pm) : Prop := C.st m = C.SName -> C.hns m <> None.

Lemma step_saved s k c m m' : Saved m -> C.step false false s k c m = C.RCont m' -> Saved m'.
Proof.
  unfold Saved, C.step. rewrite !andb_false_r. cbn [andb]. intros H S.
  destruct (C.st m) eqn:Q;
    repeat match type of S with context [if ?e then _ else _] => destruct e end;
    try discriminate S; injection S as <-;
    cbn [C.st C.hns C.set_st C.set_inv C.set_hns C.set_hne C.set_hvs C.set_hve C.first C.push C.reset];
    rewrite ?Q; first [discriminate | exact H | intros _; discriminate].
Qed.

Lemma run_saved s : forall l k m m1, Saved m -> C.run false false s k l m = C.OAgain m1 -> Saved m1.
Proof.
  induction l as [|c l IH]; intros k m m1 H E; cbn [C.run] in E.
  - injection E as <-. exact H.
  - destruct (C.step false false s k c m) as [m'|m'|m'|m'] eqn:S; try discriminate E.
    exact (IH _ _ _ (step_saved s k c m m' H S) E).
Qed.

Theorem parse_two_calls s1 s2 pos m0 m1 :
  (0 <= pos <= Z.of_nat (length s1))%Z ->
  C.parse false false s1 pos m0 = C.OAgain m1 -> Saved m1 ->
  C.parse false false (s1 ++ s2) pos m0 =
  omerge m1 (C.parse false false (s1 ++ s2) (Z.of_nat (length s1)) (resume m1)).
Proof.
  intros Hp E Hs. unfold C.parse in *.
  rewrite skipn_app. replace (Z.to_nat pos - length s1)%nat with 0%nat by lia. rewrite skipn_O.
  rewrite run_app, (run_buf (s1 ++ s2) s1), E.
  rewrite length_skipn. replace (pos + Z.of_nat (length s1 - Z.to_nat pos)) with (Z.of_nat (length s1)) by lia.
  rewrite skipn_app, Nat2Z.id, skipn_all, Nat.sub_diag, skipn_O. cbn [app].
  rewrite <- run_merge, (merge_resume m1 Hs). reflexivity.
Qed.

(** A call from the start of a line saves a usable state. *)
Corollary resume_ok s pos m1 : C.parse false false s pos C.fresh = C.OAgain m1 -> Saved m1.
Proof.
  unfold C.parse. intros E. apply (run_saved s (skipn (Z.to_nat pos) s) pos C.fresh m1); [|exact E].
  unfold Saved. cbn. discriminate.
Qed.

(** ** Chunked bodies *)

Lemma krun_app kt : forall l1 l2 k q sz,
  K.run kt k (l1 ++ l2) q sz =
  match K.run kt k l1 q sz with
  | K.OEnd rc k1 q1 sz1 => if (rc =? K.NGX_AGAIN)%Z then K.run kt k1 l2 q1 sz1 else K.OEnd rc k1 q1 sz1
  | o => o
  end.
Proof.
  induction l1 as [|c l1 IH]; intros l2 k q sz; cbn [app K.run]; [reflexivity|].
  destruct (K.step kt q sz c); [apply IH|reflexivity..].
Qed.

(** If the first call ends with [NGX_AGAIN] at the end of [s1], in state
    [q1] with [ctx->size = sz1], a second call from there on [s1 ++ s2]
    finishes as one call on all of it.  The premise on [adjust] says the
    second call's [sw_chunk_data]-with-size-0 fix-up does not apply (the
    caller sets that state itself after taking a chunk's data). *)
Theorem chunked_two_calls kt s1 s2 pos q0 sz0 q1 sz1 :
  (0 <= pos <= Z.of_nat (length s1))%Z ->
  K.run kt pos (skipn (Z.to_nat pos) s1) (K.adjust q0 sz0) sz0 = K.OEnd K.NGX_AGAIN (Z.of_nat (length s1)) q1 sz1 ->
  K.adjust q1 sz1 = q1 ->
  K.chunked kt (s1 ++ s2) pos q0 sz0 = K.chunked kt (s1 ++ s2) (Z.of_nat (length s1)) q1 sz1.
Proof.
  intros Hp E Ha. unfold K.chunked. f_equal.
  rewrite skipn_app. replace (Z.to_nat pos - length s1)%nat with 0%nat by lia. rewrite skipn_O.
  rewrite krun_app, E. cbn [Z.eqb Pos.eqb]. unfold K.NGX_AGAIN. rewrite Z.eqb_refl.
  rewrite skipn_app, Nat2Z.id, skipn_all, Nat.sub_diag, skipn_O. cbn [app]. rewrite Ha. reflexivity.
Qed.
