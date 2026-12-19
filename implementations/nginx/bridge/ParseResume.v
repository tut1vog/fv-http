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

    AD2-05: [parse_calls], [chunked_calls]: the same for any number of
    calls, one after each piece of input; the [adjust] premise of
    [chunked_two_calls] holds on every saved state ([KInv],
    [chunked_saved_adjust]).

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

(** ** AD2-05: any number of calls *)

(** The bytes arrive as [buf], then the pieces [ss]; nginx calls the
    header-line parser on what it has, and again from where it stopped,
    resuming the saved state, after each piece, until a call ends with
    something other than [NGX_AGAIN].  The pointers a later call does not
    write stay as earlier calls left them ([omerge]). *)
Fixpoint calls (buf : list Z) (pos : Z) (m : C.pm) (ss : list (list Z)) : C.out :=
  match ss with
  | [] => C.parse false false buf pos m
  | s :: ss' =>
      match C.parse false false buf pos m with
      | C.OAgain m1 => omerge m1 (calls (buf ++ s) (Z.of_nat (length buf)) (resume m1) ss')
      | o => o
      end
  end.

Lemma saved_resume m : Saved (resume m).
Proof. unfold Saved, resume, C.init. destruct (C.st m); cbn; discriminate. Qed.

(** A call that ends before the buffer does ends the same on any longer one. *)
Lemma parse_prefix s z pos m o : (0 <= pos <= Z.of_nat (length s))%Z ->
  C.parse false false s pos m = o -> (forall m1, o <> C.OAgain m1) -> C.parse false false (s ++ z) pos m = o.
Proof.
  intros Hp E Ho. unfold C.parse in *.
  rewrite skipn_app. replace (Z.to_nat pos - length s)%nat with 0%nat by lia. rewrite skipn_O.
  rewrite run_app, (run_buf (s ++ z) s), E.
  destruct o as [m1| | |]; [exfalso; exact (Ho m1 eq_refl)|reflexivity..].
Qed.

(** However the bytes were split, the calls give what one call on all of
    them gives. *)
Theorem parse_calls ss : forall buf pos m, (0 <= pos <= Z.of_nat (length buf))%Z -> Saved m ->
  calls buf pos m ss = C.parse false false (buf ++ concat ss) pos m.
Proof.
  induction ss as [|s ss IH]; intros buf pos m Hp Hs; cbn [calls concat].
  - rewrite app_nil_r. reflexivity.
  - destruct (C.parse false false buf pos m) as [m1|k m1|k m1|m1] eqn:E.
    + assert (Hs1 : Saved m1) by (unfold C.parse in E; exact (run_saved _ _ _ _ _ Hs E)).
      rewrite IH by (try apply saved_resume; rewrite length_app; lia).
      rewrite <- app_assoc. symmetry. exact (parse_two_calls buf (s ++ concat ss) pos m m1 Hp E Hs1).
    + symmetry. apply (parse_prefix _ _ _ _ _ Hp E). discriminate.
    + symmetry. apply (parse_prefix _ _ _ _ _ Hp E). discriminate.
    + symmetry. apply (parse_prefix _ _ _ _ _ Hp E). discriminate.
Qed.

(** From the start of a line. *)
Corollary parse_calls_fresh ss buf pos : (0 <= pos <= Z.of_nat (length buf))%Z ->
  calls buf pos C.fresh ss = C.parse false false (buf ++ concat ss) pos C.fresh.
Proof. intros Hp. apply parse_calls; [exact Hp|]. unfold Saved. cbn. discriminate. Qed.

(** *** Chunked bodies *)

(** [ctx->size] is not 0 in the states between a chunk's size and its
    data, so [adjust] never fires on a state the parser saved. *)
Definition KInv (q : K.cst) (sz : Z) : Prop :=
  match q with K.CExt | K.CExtAlmost | K.CData => sz <> 0 | _ => True end.

Lemma kstep_inv kt q sz c q' sz' : KInv q sz -> K.step kt q sz c = K.RCont q' sz' -> KInv q' sz'.
Proof.
  unfold KInv, K.step. intros H S.
  destruct q;
    repeat match type of S with context [if ?e then _ else _] => let E := fresh "E" in destruct e eqn:E end;
    try discriminate S; injection S as <- <-; try exact I; try exact H.
  all: try (apply Z.eqb_neq; assumption).
Qed.

Lemma krun_inv kt : forall l k q sz rc k1 q1 sz1, KInv q sz ->
  K.run kt k l q sz = K.OEnd rc k1 q1 sz1 -> KInv q1 sz1 /\ (rc = K.NGX_OK \/ (rc = K.NGX_AGAIN /\ k1 = k + Z.of_nat (length l))).
Proof.
  induction l as [|c l IH]; intros k q sz rc k1 q1 sz1 H E; cbn [K.run] in E.
  - injection E as <- <- <- <-. split; [exact H|right; split; [reflexivity|cbn; lia]].
  - destruct (K.step kt q sz c) as [q' sz'| | |] eqn:S; try discriminate E.
    + destruct (IH _ _ _ _ _ _ _ (kstep_inv kt q sz c q' sz' H S) E) as [H1 [Hr|[Hr Hk]]].
      * split; [exact H1|left; exact Hr].
      * split; [exact H1|right; split; [exact Hr|rewrite Hk, length_cons; lia]].
    + injection E as <- <- <- <-. split; [exact H|left; reflexivity].
Qed.

Lemma adjust_inv q sz : KInv q sz -> K.adjust q sz = q.
Proof. unfold KInv, K.adjust. destruct q; try reflexivity. intros H. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.

(** The same caller for [ngx_http_parse_chunked]. *)
Fixpoint kcalls (kt : bool) (buf : list Z) (pos : Z) (q : K.cst) (sz : Z) (ss : list (list Z)) : K.out :=
  match ss with
  | [] => K.run kt pos (skipn (Z.to_nat pos) buf) (K.adjust q sz) sz
  | s :: ss' =>
      match K.run kt pos (skipn (Z.to_nat pos) buf) (K.adjust q sz) sz with
      | K.OEnd rc k q1 sz1 => if (rc =? K.NGX_AGAIN)%Z then kcalls kt (buf ++ s) k q1 sz1 ss' else K.OEnd rc k q1 sz1
      | o => o
      end
  end.

Theorem chunked_calls kt ss : forall buf pos q sz, (0 <= pos <= Z.of_nat (length buf))%Z -> KInv (K.adjust q sz) sz ->
  kcalls kt buf pos q sz ss = K.run kt pos (skipn (Z.to_nat pos) (buf ++ concat ss)) (K.adjust q sz) sz.
Proof.
  induction ss as [|s ss IH]; intros buf pos q sz Hp Hi; cbn [kcalls concat].
  - rewrite app_nil_r. reflexivity.
  - rewrite skipn_app. replace (Z.to_nat pos - length buf)%nat with 0%nat by lia. rewrite skipn_O, krun_app.
    destruct (K.run kt pos (skipn (Z.to_nat pos) buf) (K.adjust q sz) sz) as [rc k q1 sz1| |] eqn:E; try reflexivity.
    destruct (rc =? K.NGX_AGAIN)%Z eqn:Erc; [|reflexivity].
    apply Z.eqb_eq in Erc. subst rc.
    destruct (krun_inv kt _ _ _ _ _ _ _ _ Hi E) as [H1 [Hr|[_ Hk]]]; [unfold K.NGX_OK, K.NGX_AGAIN in Hr; lia|].
    rewrite length_skipn in Hk.
    rewrite IH by (try (rewrite adjust_inv by exact H1; exact H1); rewrite length_app; lia).
    rewrite (adjust_inv q1 sz1 H1). f_equal.
    replace (Z.to_nat k) with (length buf) by lia. rewrite <- app_assoc, skipn_app, skipn_all, Nat.sub_diag, skipn_O.
    reflexivity.
Qed.

(** Hence the call nginx's caller ends with, [finish]ed, is one call of
    [ngx_http_parse_chunked] on everything, however the bytes came.  At
    the start of a body ([sw_chunk_start], size 0) the premise holds. *)
Corollary chunked_calls_finish kt ss buf pos q sz : (0 <= pos <= Z.of_nat (length buf))%Z -> KInv (K.adjust q sz) sz ->
  K.finish (kcalls kt buf pos q sz ss) = K.chunked kt (buf ++ concat ss) pos q sz.
Proof. intros Hp Hi. rewrite chunked_calls by assumption. reflexivity. Qed.

Lemma kinv_start : KInv (K.adjust K.CStart 0) 0.
Proof. exact I. Qed.

(** The premise of [chunked_two_calls] holds on every state a call
    saves when it started from one satisfying [KInv]. *)
Corollary chunked_saved_adjust kt l k q sz k1 q1 sz1 : KInv q sz ->
  K.run kt k l q sz = K.OEnd K.NGX_AGAIN k1 q1 sz1 -> K.adjust q1 sz1 = q1.
Proof. intros H E. apply adjust_inv. exact (proj1 (krun_inv kt _ _ _ _ _ _ _ _ H E)). Qed.
