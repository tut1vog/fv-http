(** * HS667 (file HSH3Blk): the resident table, the pending sections and
      what they decode to (F334)

    Every witness so far asserted blocking by computing one section
    against one table.  F334 asked for the correspondence itself: in any
    reader of the domain, a queued field section waits exactly when the
    reader's own resident table is behind the count the section requires,
    that table moves only when an encoder instruction is read, and a
    section is delivered only once the table has caught up - with the
    number of waiting sections never above the budget the reader
    announced.

    - [wait_iff]: waiting is exactly "the table is behind";
    - [in_bound], [blocked_within_budget]: along any reader of the
      domain the decoder keeps its bound, and its allowance is the
      blocked-stream budget it was built with;
    - [table_steady], [table_needs_instruction]: the resident table
      changes only on reading an encoder instruction, so a waiting
      section stays waiting until one is read;
    - [delivery_needs_table]: a delivered section was in the queue, its
      required count was reached, and it decoded to the fields
      delivered;
    - the three executions of the domain, at the moment that matters:
      [fit_blocked_state] and [fit_unblocked_state] (HS660: blocked,
      then released), [mix_blocked_state] (HS663: blocked while the
      other stream completes), [cut_blocked_state] and
      [cut_abandon_clears] (HS666: blocked, then given up);
    - [xstop_mono], [cut_no_read_ever]: a stopped lane stays stopped, so
      no later read of it is a run however many events come between
      (F342);
    - [mix_three_orders]: which order is reversed, and which is not
      (F344). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once HSH3Mix HSH3Cut HSH3Fin.
From FvHttp Require XH3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** Waiting is exactly "the table is behind" *)

Theorem wait_iff tb policy s : decode_section tb policy s = Wait <-> inserted tb < ric s.
Proof.
  unfold decode_section. destruct (inserted tb <? ric s) eqn:E.
  - split; [intros _; apply Nat.ltb_lt; exact E|reflexivity].
  - split.
    + destruct (_ || _); [discriminate|]. destruct (expand _ _ _); discriminate.
    + intros L. apply Nat.ltb_lt in L. rewrite L in E. discriminate E.
Qed.

(** ** What a decoder step keeps *)

Lemma step_allowance d op d' : decoder_step d op d' -> allowance d' = allowance d.
Proof.
  intros S. destruct S.
  all: try reflexivity.
  match goal with E : enqueue _ _ = Some _ |- _ =>
    unfold enqueue in E; destruct (_ <=? _); [|discriminate E]; injection E as <- end.
  reflexivity.
Qed.

Lemma step_table d op d' : decoder_step d op d' ->
  (exists c, op = Instruction c) \/ resident_table d' = resident_table d.
Proof.
  intros S. destruct S.
  all: try (right; reflexivity).
  - right. match goal with E : enqueue _ _ = Some _ |- _ =>
      unfold enqueue in E; destruct (_ <=? _); [|discriminate E]; injection E as <- end.
    reflexivity.
  - left. eauto.
Qed.

Section Blocked.
Variables (p q : limits) (m b : nat) (w : side).

(** ** The budget the reader announced is kept *)

Lemma in_bound t i : In_ p q m b w t i ->
  decoder_bound (i_dec i) /\ allowance (i_dec i) = b.
Proof.
  induction 1.
  all: try (exact (conj (Nat.le_0_l _) eq_refl)).
  all: try exact IHIn_.
  all: split; [ eapply decoder_step_bound; [exact (proj1 IHIn_)|eassumption]
              | erewrite step_allowance by eassumption; exact (proj2 IHIn_) ].
Qed.

Theorem blocked_within_budget t i : In_ p q m b w t i ->
  blocked_count (actual (i_dec i)) (pending (i_dec i)) <= b.
Proof.
  intros H. destruct (in_bound _ _ H) as [B A].
  unfold decoder_bound, within_limit in B. rewrite A in B. exact B.
Qed.

(** ** The table moves only on an encoder instruction *)

Lemma table_steady t e i' : In_ p q m b w (t ++ [e]) i' ->
  (exists sid txt c, e = XRead w sid txt (UIns c)) \/
  (exists i, In_ p q m b w t i /\ resident_table (i_dec i') = resident_table (i_dec i)).
Proof.
  intros H. destruct (in_snoc _ _ _ _ _ _ _ _ H) as (i & H0 & S).
  destruct S.
  all: try (right; exists i; split; [exact H0|reflexivity]).
  all: match goal with Sd : decoder_step _ _ _ |- _ =>
    destruct (step_table _ _ _ Sd) as [(c0 & Ec)|Et];
      [ first [left; solve [eauto] | discriminate Ec]
      | right; exists i; split; [exact H0|cbn [i_dec]; exact Et] ]
  end.
Qed.

(** So a waiting section stays waiting until one is read. *)
Theorem table_needs_instruction t u i' : In_ p q m b w (t ++ u) i' ->
  (forall sid txt c, ~ List.In (XRead w sid txt (UIns c)) u) ->
  exists i, In_ p q m b w t i /\ resident_table (i_dec i') = resident_table (i_dec i).
Proof.
  revert i'. induction u as [|e u IH] using rev_ind; intros i' H N.
  - rewrite app_nil_r in H. exists i'. split; [exact H|reflexivity].
  - rewrite app_assoc in H. destruct (table_steady _ _ _ H) as [(sid & txt & c & Ee)|(i0 & H0 & Et)].
    + exfalso. apply (N sid txt c). rewrite Ee. apply in_or_app. right. left. reflexivity.
    + assert (N' : forall sid0 txt0 c0, ~ List.In (XRead w sid0 txt0 (UIns c0)) u)
        by (intros sid0 txt0 c0 I; apply (N sid0 txt0 c0); apply in_or_app; left; exact I).
      destruct (IH _ H0 N') as (i & Hi & Eti).
      exists i. split; [exact Hi|rewrite Et; exact Eti].
Qed.

(** ** A delivery happens only once the table has caught up *)

Theorem delivery_needs_table t1 t2 i' s fs f j :
  In_ p q m b w (t1 ++ XDec w (Deliver s fs f) j :: t2) i' ->
  exists i, In_ p q m b w t1 i
    /\ ric s <= actual (i_dec i)
    /\ List.In s (pending (i_dec i))
    /\ exists policy, decode_section (resident_table (i_dec i)) policy s = Decoded fs.
Proof.
  intros H.
  assert (E : t1 ++ XDec w (Deliver s fs f) j :: t2
                = (t1 ++ [XDec w (Deliver s fs f) j]) ++ t2)
    by (rewrite <- app_assoc; reflexivity).
  rewrite E in H. destruct (in_prefix _ _ _ _ _ _ _ _ H) as (i1 & H1).
  destruct (in_snoc _ _ _ _ _ _ _ _ H1) as (i & H0 & S).
  inversion S; subst;
    [|match goal with Q : quiet _ _ = true |- _ =>
        cbn in Q; rewrite same_side_refl in Q; discriminate Q end].
  match goal with Sd : decoder_step _ (Deliver _ _ _) _ |- _ =>
    pose proof (not_early _ _ _ _ _ Sd) as NE;
    destruct (in_stream_order _ _ _ _ _ Sd) as (a & c & Pa & _ & _);
    exists i; split; [exact H0|];
    split; [exact NE|];
    split; [rewrite Pa; apply in_or_app; right; left; reflexivity|];
    inversion Sd; eauto
  end.
Qed.

(** A queued section whose count is not reached is waiting - the other
    half of the correspondence. *)
Theorem queued_waits t i s policy : In_ p q m b w t i ->
  List.In s (pending (i_dec i)) -> actual (i_dec i) < ric s ->
  decode_section (resident_table (i_dec i)) policy s = Wait.
Proof. intros _ _ L. apply wait_iff. exact L. Qed.

End Blocked.

(** ** A stopped lane stays stopped (F342) *)

Lemma xstep_stop s e s' v sid : XStep s e s' -> x_stop s v sid = true -> x_stop s' v sid = true.
Proof.
  intros S H. destruct S; cbn; try exact H.
  unfold at_lane. destruct (same_side v (opposite who) && (sid =? sid0)); [reflexivity|exact H].
Qed.

Lemma xstop_mono t u st st' v sid :
  XRun t st -> XRun (t ++ u) st' -> x_stop st v sid = true -> x_stop st' v sid = true.
Proof.
  revert st'. induction u as [|e u IH] using rev_ind; intros st' R R' H.
  - rewrite app_nil_r in R'. rewrite (xrun_det _ _ _ R' R). exact H.
  - rewrite app_assoc in R'. destruct (xrun_last _ _ _ R') as (s1 & R1 & S1).
    exact (xstep_stop _ _ _ _ _ S1 (IH _ R R1 H)).
Qed.

(** So after HS666's cancellation no read of that lane is a run, however
    many events come in between. *)
Theorem cut_no_read_ever u txt u0 st :
  ~ XRun (cut_t ++ u ++ [XRead AtServer 0 txt u0]) st.
Proof.
  intros R. rewrite app_assoc in R.
  destruct (xrun_last _ _ _ R) as (s1 & R1 & S1).
  destruct cut_stops_stream0 as (st0 & R0 & St).
  pose proof (xstop_mono _ _ _ _ _ _ R0 R1 St) as Stop.
  inversion S1; subst.
  match goal with H : x_stop _ _ _ = false |- _ => cbn in H; rewrite Stop in H; discriminate H end.
Qed.

(** ** The three executions, at the moment that matters *)

(** HS660: when the server has just read the request's HEADERS frame,
    the section is in its queue and its table is behind. *)
Theorem fit_blocked_state : exists i,
  In_ unlimited unlimited 128 1 AtServer (snocs [] (firstn 19 fit_events)) i
  /\ List.In qsec (pending (i_dec i))
  /\ actual (i_dec i) < ric qsec
  /\ decode_section (resident_table (i_dec i)) false qsec = Wait
  /\ blocked_count (actual (i_dec i)) (pending (i_dec i)) <= 1.
Proof.
  eexists. split; [cbv beta iota fix delta [snocs fit_events firstn]; fir|].
  split; [vm_compute; tauto|]. split; [vm_compute; lia|].
  split; [vm_compute; reflexivity|vm_compute; lia].
Qed.

(** And after it reads the two insertions, the same section decodes. *)
Theorem fit_unblocked_state : exists i,
  In_ unlimited unlimited 128 1 AtServer (snocs [] (firstn 24 fit_events)) i
  /\ List.In qsec (pending (i_dec i))
  /\ ric qsec <= actual (i_dec i)
  /\ decode_section (resident_table (i_dec i)) false qsec = Decoded query.
Proof.
  eexists. split; [cbv beta iota fix delta [snocs fit_events firstn]; fir|].
  split; [vm_compute; tauto|]. split; [vm_compute; lia|vm_compute; reflexivity].
Qed.

(** HS663: stream 0's section is still waiting at the end of the first
    phase, while stream 4's exchange is already complete. *)
Theorem mix_blocked_state : exists i,
  In_ unlimited unlimited 128 1 AtServer mix_upto4 i
  /\ List.In qsec (pending (i_dec i))
  /\ actual (i_dec i) < ric qsec
  /\ decode_section (resident_table (i_dec i)) false qsec = Wait.
Proof.
  eexists. split; [cbv beta iota fix delta [mix_upto4 snocs mix_events firstn mix_phase1]; fir|].
  split; [vm_compute; tauto|]. split; [vm_compute; lia|vm_compute; reflexivity].
Qed.

(** HS666: it is still waiting when the server gives it up, and the
    abandon takes it out of the queue. *)
Theorem cut_blocked_state : exists i,
  In_ unlimited unlimited 128 1 AtServer (snocs [] (firstn 31 cut_events)) i
  /\ List.In qsec (pending (i_dec i))
  /\ actual (i_dec i) < ric qsec
  /\ decode_section (resident_table (i_dec i)) false qsec = Wait.
Proof.
  eexists. split; [cbv beta iota fix delta [snocs cut_events firstn]; fir|].
  split; [vm_compute; tauto|]. split; [vm_compute; lia|vm_compute; reflexivity].
Qed.

Theorem cut_abandon_clears : exists i,
  In_ unlimited unlimited 128 1 AtServer (snocs [] (firstn 32 cut_events)) i
  /\ pending (i_dec i) = []
  /\ i_owe i = [HFQpackState.Cancel 0].
Proof.
  eexists. split; [cbv beta iota fix delta [snocs cut_events firstn]; fir|].
  split; vm_compute; reflexivity.
Qed.

(** ** Which order is reversed (F344) *)

(** Three orders live in HS663's witness, and only one of them is
    reversed with respect to the requests. *)
Theorem mix_three_orders :
  nth_error mix_t 14 = Some (XSay AtClient 0 qhead (UFrame (FHeaders qblk)) (Some query))
  /\ nth_error mix_t 15 = Some (XFin AtClient 0)
  /\ nth_error mix_t 16 = Some (XSay AtClient 4 q4head (UFrame (FHeaders blk4)) (Some q2))
  /\ nth_error mix_t 17 = Some (XFin AtClient 4)
  /\ nth_error mix_t 23 = Some (XDec AtServer (Deliver sec4 q2 None) 0)
  /\ nth_error mix_t 36 = Some (XDec AtServer (Deliver qsec query (Some (Ack 0))) 0)
  /\ nth_error mix_t 27 = Some (XFin AtServer 4)
  /\ nth_error mix_t 43 = Some (XFin AtServer 0).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.
