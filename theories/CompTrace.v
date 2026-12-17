(** * Trace safety: no smuggling at every moment of every interleaving

    Phase two of the composition theory, last layer.  [CompRefine.hop_safe]
    compares the back end's requests with the front end's on the whole
    carrier, read in one go.  A real connection is a run of events: the
    front end commits a write, the network delivers some bytes, the back
    end reads what it has, commits a request, closes.  Writing [F_t] for
    what the front end has committed by time [t] and [B_t] for what the
    back end has committed, the claim is

      forall t,  B_t  is a prefix of  F_t  (up to the observation)

    and, while the back end keeps the connection open, it stands exactly
    at the end of the [|B_t|]-th write: the boundary invariant.

    The system ([st], [Step]) has one front end, one connection and one
    back end ([mreader]).  Events: the front end commits a write
    ([EWrite]); it aborts a write after part of its bytes and closes the
    connection ([EAbort]: a request it could not finish, e.g. the client
    went away mid-body); bytes are delivered ([EDeliver]); the back end
    reads what has been delivered ([ERead]), rejects, or closes
    ([EBClose]).  Delivery and reading interleave arbitrarily.

    [trace_safe] ([Inv] holds in every reachable state) needs exactly:

    - [faithful_tr]: on one write of the class followed by anything, the
      back end takes the written request and stops at its end, or closes
      after it having consumed at least the write; on no bytes it takes
      nothing;
    - [mr_stable] (first half): a request the back end takes from a
      prefix of the carrier, it takes from the whole carrier --
      [CompAgree.stable_of_well_behaved] derives this from [Observe]'s
      [WellBehaved] for any reader that consumes a prefix.

    Stability is what lifts the one-shot theorem to every moment: a
    decision on what has been delivered so far is the decision on the
    whole carrier.  The abort rule is what keeps connection termination
    from moving bytes between requests: [abort_reuse_breaks] is the same
    back end, faithful and stable, behind a front end that aborts a write
    and then keeps using the connection -- it takes a request that was
    never written. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompAgree CompRefine.
Import ListNotations.

Section Trace.
  Variables (A W Q Q' : Type).
  Variable wbytes : W -> list A.
  Variable view : W -> Q.
  Variable R : Q' -> Q -> Prop.
  Variable P : W -> Prop.
  Variable mr : mreader Q' A.

  Definition faithful_tr : Prop :=
    (forall q r c, mr [] <> MAcc q r c) /\
    forall w y q r c, P w -> mr (wbytes w ++ y) = MAcc q r c ->
      R q (view w) /\ (r = y \/ (c = true /\ exists y1, y = y1 ++ r)).

  Definition accept_stable : Prop :=
    forall x z q r c, mr x = MAcc q r c -> mr (x ++ z) = MAcc q (r ++ z) c.

  Record st := St {
    s_fwd : list W;      (** committed by the front end, in order *)
    s_tail : list A;     (** bytes of an aborted write *)
    s_fclosed : bool;    (** the front end closed the connection *)
    s_dlv : nat;         (** bytes delivered to the back end *)
    s_got : list Q';     (** committed by the back end *)
    s_pos : nat;         (** where the back end stands *)
    s_bclosed : bool;    (** the back end closed the connection *)
  }.

  Definition wire (s : st) : list A := carrier wbytes (s_fwd s) ++ s_tail s.

  (** What the back end has in hand: delivered, not yet consumed. *)
  Definition avail (s : st) : list A := firstn (s_dlv s - s_pos s) (skipn (s_pos s) (wire s)).

  Definition init : st := St [] [] false 0 [] 0 false.

  Inductive ev := EWrite (w : W) | EAbort (w : W) (k : nat) | EDeliver (d : nat) | ERead | EBClose.

  Inductive Step : st -> ev -> st -> Prop :=
  | SWrite s w : P w -> s_fclosed s = false ->
      Step s (EWrite w) (St (s_fwd s ++ [w]) (s_tail s) false (s_dlv s) (s_got s) (s_pos s) (s_bclosed s))
  | SAbort s w k : P w -> s_fclosed s = false -> k < length (wbytes w) ->
      Step s (EAbort w k) (St (s_fwd s) (firstn k (wbytes w)) true (s_dlv s) (s_got s) (s_pos s) (s_bclosed s))
  | SDeliver s d : s_dlv s <= d -> d <= length (wire s) ->
      Step s (EDeliver d) (St (s_fwd s) (s_tail s) (s_fclosed s) d (s_got s) (s_pos s) (s_bclosed s))
  | SReadAcc s q r c : s_bclosed s = false -> mr (avail s) = MAcc q r c ->
      Step s ERead (St (s_fwd s) (s_tail s) (s_fclosed s) (s_dlv s) (s_got s ++ [q])
                       (s_pos s + (length (avail s) - length r)) c)
  | SReadRej s : s_bclosed s = false -> mr (avail s) = MRej ->
      Step s ERead (St (s_fwd s) (s_tail s) (s_fclosed s) (s_dlv s) (s_got s) (s_pos s) true)
  | SBClose s : Step s EBClose (St (s_fwd s) (s_tail s) (s_fclosed s) (s_dlv s) (s_got s) (s_pos s) true)
  (** The parser needs more input: the read changes nothing, the back end
      waits for the next delivery (the incremental parser's NeedMore). *)
  | SReadMore s : s_bclosed s = false -> mr (avail s) = MMore -> Step s ERead s.

  Inductive Reach : st -> Prop :=
  | RInit : Reach init
  | RStep s e s' : Reach s -> Step s e s' -> Reach s'.

  Definition Inv (s : st) : Prop :=
    Forall P (s_fwd s) /\ prefix_by R (s_got s) (map view (s_fwd s)) /\
    (s_bclosed s = false -> s_pos s = length (carrier wbytes (firstn (length (s_got s)) (s_fwd s)))) /\
    (s_tail s = [] \/ (s_fclosed s = true /\ exists w k, P w /\ k < length (wbytes w) /\ s_tail s = firstn k (wbytes w))).

  (** *** List facts *)
  Lemma carrier_app l1 l2 : carrier wbytes (l1 ++ l2) = carrier wbytes l1 ++ carrier wbytes l2.
  Proof. unfold carrier. apply flat_map_app. Qed.

  Lemma skipn_carrier k l :
    skipn (length (carrier wbytes (firstn k l))) (carrier wbytes l) = carrier wbytes (skipn k l).
  Proof.
    rewrite <- (firstn_skipn k l) at 2. rewrite carrier_app. apply skipn_len_app.
  Qed.

  Lemma firstn_prefix (x : list A) n : exists z, x = firstn n x ++ z.
  Proof. exists (skipn n x). symmetry. apply firstn_skipn. Qed.

  Lemma prefix_by_snoc {X Y} (Rel : X -> Y -> Prop) (got : list X) (F : list Y) (pre : list Y) b post q :
    F = pre ++ b :: post -> length got = length pre -> prefix_by Rel got F -> Rel q b ->
    prefix_by Rel (got ++ [q]) F.
  Proof.
    intros -> L H Hq. apply prefix_by_k in H. apply prefix_by_intro.
    - rewrite !length_app. cbn. lia.
    - rewrite L, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all in H.
      rewrite length_app, L. cbn.
      replace (length pre + 1) with (S (length pre)) by lia.
      rewrite firstn_app, firstn_all2 by lia.
      replace (S (length pre) - length pre) with 1 by lia. cbn.
      apply Forall2_app; [exact H|constructor; [exact Hq|constructor]].
  Qed.

  (** *** The invariant *)
  Theorem inv_init : Inv init.
  Proof.
    split; [constructor|]. split; [apply prefix_by_nil|]. split; [intros _; reflexivity|]. left. reflexivity.
  Qed.

  Hypothesis Hf : faithful_tr.
  Hypothesis Hs : accept_stable.

  (** The heart of it: what the back end takes from what it has in hand
      is the next write, and it consumes exactly that write (unless it
      closes). *)
  Lemma read_next s q r c :
    Inv s -> s_bclosed s = false -> mr (avail s) = MAcc q r c ->
    exists pre w post, s_fwd s = pre ++ w :: post /\ length pre = length (s_got s) /\
      R q (view w) /\ (c = false -> length (avail s) - length r = length (wbytes w)).
  Proof.
    intros (I0 & I1 & I2 & I3) B E. specialize (I2 B).
    set (k := length (s_got s)) in *.
    pose proof (prefix_by_length _ _ _ I1) as Lk. rewrite length_map in Lk.
    assert (Sk : skipn (s_pos s) (wire s) = carrier wbytes (skipn k (s_fwd s)) ++ s_tail s).
    { unfold wire. rewrite I2.
      rewrite <- (firstn_skipn k (s_fwd s)) at 2. rewrite carrier_app, <- app_assoc. apply skipn_len_app. }
    destruct (firstn_prefix (skipn (s_pos s) (wire s)) (s_dlv s - s_pos s)) as [z Ez].
    fold (avail s) in Ez. rewrite Sk in Ez.
    pose proof (Hs _ z _ _ _ E) as E'. rewrite <- Ez in E'.
    destruct (skipn k (s_fwd s)) as [|w post] eqn:Ek.
    - (* nothing left to read but the tail of an aborted write *)
      exfalso. destruct Hf as [Hn Hw]. cbn [carrier flat_map app] in E'. unfold carrier in E'. cbn in E'.
      destruct I3 as [Tn|(_ & w & j & Pw & Lj & Tj)].
      + rewrite Tn in E'. exact (Hn _ _ _ E').
      + rewrite Tj in E'.
        assert (Ew : wbytes w = firstn j (wbytes w) ++ skipn j (wbytes w)) by (symmetry; apply firstn_skipn).
        pose proof (Hs _ (skipn j (wbytes w)) _ _ _ E') as E2. rewrite <- Ew in E2.
        assert (E3 : mr (wbytes w ++ []) = MAcc q ((r ++ z) ++ skipn j (wbytes w)) c)
          by (rewrite app_nil_r; exact E2).
        destruct (Hw _ _ _ _ _ Pw E3) as [_ [Hr|(_ & y1 & Hy)]].
        * apply (f_equal (@length A)) in Hr. rewrite !length_app, length_skipn in Hr. cbn in Hr. lia.
        * symmetry in Hy. apply app_eq_nil in Hy as [_ Hy]. apply app_eq_nil in Hy as [_ Hy].
          apply (f_equal (@length A)) in Hy. rewrite length_skipn in Hy. cbn in Hy. lia.
    - exists (firstn k (s_fwd s)), w, post. split; [rewrite <- Ek; symmetry; apply firstn_skipn|].
      split; [rewrite length_firstn; unfold k in *; lia|].
      cbn [carrier flat_map] in Ez, E'. unfold carrier in Ez, E'. cbn [flat_map] in Ez, E'.
      rewrite <- app_assoc in E'. destruct Hf as [_ Hw].
      assert (Pw : P w).
      { rewrite <- (firstn_skipn k (s_fwd s)), Ek in I0. apply Forall_app in I0 as [_ I0].
        inversion I0; assumption. }
      destruct (Hw _ _ _ _ _ Pw E') as [Hq Hr]. split; [exact Hq|].
      intros Hc. destruct Hr as [Hr|[Hc' _]]; [|congruence].
      apply (f_equal (@length A)) in Ez. rewrite !length_app in Ez.
      apply (f_equal (@length A)) in Hr. rewrite !length_app in Hr. lia.
  Qed.

  Lemma prefix_by_extend {X Y} (Rel : X -> Y -> Prop) l1 l2 t :
    prefix_by Rel l1 l2 -> prefix_by Rel l1 (l2 ++ t).
  Proof.
    intros (k & Hk & F). exists k. split; [rewrite length_app; lia|].
    rewrite firstn_app. replace (k - length l2) with 0 by lia. rewrite firstn_O, app_nil_r. exact F.
  Qed.

  Theorem inv_step s e s' : Inv s -> Step s e s' -> Inv s'.
  Proof.
    intros I St. pose proof I as (I0 & I1 & I2 & I3).
    pose proof (prefix_by_length _ _ _ I1) as Lk. rewrite length_map in Lk.
    destruct St as [s w Pw Fc|s w k Pw Fc Lk'|s d _ _|s q r c B E|s B E|s|s B E]; unfold Inv; cbn [s_fwd s_tail s_fclosed s_got s_pos s_bclosed s_dlv].
    - split; [apply Forall_app; split; [exact I0|constructor; [exact Pw|constructor]]|].
      split; [rewrite map_app; apply prefix_by_extend, I1|].
      split; [intros B; rewrite (I2 B), firstn_app; replace (length (s_got s) - length (s_fwd s)) with 0 by lia;
              rewrite firstn_O, app_nil_r; reflexivity|].
      left. destruct I3 as [T|[T _]]; [exact T|congruence].
    - split; [exact I0|]. split; [exact I1|]. split; [exact I2|].
      right. split; [reflexivity|]. exists w, k. auto.
    - exact I.
    - destruct (read_next s q r c I B E) as (pre & w & post & Ef & Lp & Hq & Hc).
      split; [exact I0|]. split; [exact (prefix_by_snoc R _ _ (map view pre) (view w) (map view post) q
                                    (eq_trans (f_equal (map view) Ef) (map_app _ _ _)) (eq_trans (eq_sym Lp) (eq_sym (length_map _ _))) I1 Hq)|].
      split; [|exact I3].
      intros Hc0. rewrite (Hc Hc0), (I2 B), Ef, length_app, <- Lp. cbn [length].
      assert (F1 : firstn (length pre) (pre ++ w :: post) = pre)
        by (rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all; reflexivity).
      assert (F2 : firstn (length pre + 1) (pre ++ w :: post) = pre ++ [w]).
      { rewrite firstn_app, firstn_all2 by lia. replace (length pre + 1 - length pre) with 1 by lia. reflexivity. }
      rewrite F1, F2, carrier_app, length_app. unfold carrier. cbn. rewrite app_nil_r. lia.
    - split; [exact I0|]. split; [exact I1|]. split; [discriminate|exact I3].
    - split; [exact I0|]. split; [exact I1|]. split; [discriminate|exact I3].
    - exact I.
  Qed.

  Theorem trace_safe s : Reach s -> Inv s.
  Proof. induction 1; [apply inv_init|eapply inv_step; eassumption]. Qed.

  (** B_t is a prefix of F_t, at every moment. *)
  Corollary trace_prefix s : Reach s -> prefix_by R (s_got s) (map view (s_fwd s)).
  Proof. intros H. exact (proj1 (proj2 (trace_safe s H))). Qed.

  (** And while the connection is open, the back end stands at the end of
      the |B_t|-th write. *)
  Corollary trace_boundary s :
    Reach s -> s_bclosed s = false -> s_pos s = length (carrier wbytes (firstn (length (s_got s)) (s_fwd s))).
  Proof. intros H. exact (proj1 (proj2 (proj2 (trace_safe s H)))). Qed.

  (** *** Incremental reads are the batch parser on the final wire

      The back end reads whatever has been delivered, waits when the
      parser needs more ([SReadMore]), and stops on a reject or a
      close.  What it has committed at any reachable state is exactly
      what the parser, run once on the whole wire as it stands, returns
      first: the reads interleaved with deliveries simulate the batch
      execution [mstream].  [mrun k x] is the batch parser's first [k]
      decisions with where it stands and whether it closed. *)
  Fixpoint mrun (k : nat) (x : list A) : option (list Q' * list A * bool) :=
    match k with
    | 0 => Some ([], x, false)
    | Datatypes.S k' =>
        match mr x with
        | MAcc q r c =>
            if c then match k' with 0 => Some ([q], r, true) | _ => None end
            else match mrun k' r with Some (qs, r', c') => Some (q :: qs, r', c') | None => None end
        | _ => None
        end
    end.

  Lemma mrun_mstream k : forall x qs r c N, mrun k x = Some (qs, r, c) -> k <= N ->
    firstn k (mstream mr N x) = qs.
  Proof.
    induction k as [|k IH]; intros x qs r c N E L.
    - cbn in E. injection E as <- _ _. reflexivity.
    - destruct N as [|N]; [lia|]. cbn [mrun] in E. cbn [mstream].
      destruct (mr x) as [q r1 c1| |]; try discriminate E.
      destruct c1.
      + destruct k; [|discriminate E]. injection E as <- _ _. reflexivity.
      + destruct (mrun k r1) as [[[qs1 r2] c2]|] eqn:E1; [|discriminate E].
        injection E as <- _ _. cbn [firstn]. rewrite (IH _ _ _ _ N E1) by lia. reflexivity.
  Qed.

  Lemma mrun_app k : forall x qs r c z, mrun k x = Some (qs, r, c) -> mrun k (x ++ z) = Some (qs, r ++ z, c).
  Proof.
    induction k as [|k IH]; intros x qs r c z E.
    - cbn in *. injection E as <- <- <-. reflexivity.
    - cbn [mrun] in *. destruct (mr x) as [q r1 c1| |] eqn:M; try discriminate E.
      rewrite (Hs _ z _ _ _ M). destruct c1.
      + destruct k; [|discriminate E]. injection E as <- <- <-. reflexivity.
      + destruct (mrun k r1) as [[[qs1 r2] c2]|] eqn:E1; [|discriminate E].
        rewrite (IH _ _ _ _ z E1). injection E as <- <- <-. reflexivity.
  Qed.

  Lemma mrun_snoc k : forall x qs r q r' c, mrun k x = Some (qs, r, false) -> mr r = MAcc q r' c ->
    mrun (Datatypes.S k) x = Some (qs ++ [q], r', c).
  Proof.
    induction k as [|k IH]; intros x qs r q r' c E M.
    - cbn in E. injection E as <- <-. cbn. rewrite M. destruct c; reflexivity.
    - cbn [mrun] in E. destruct (mr x) as [q1 r1 c1| |] eqn:M1; try discriminate E.
      destruct c1.
      + destruct k; discriminate E.
      + destruct (mrun k r1) as [[[qs1 r2] c2]|] eqn:E1; [|discriminate E].
        injection E as <- <- ->.
        change (mrun (Datatypes.S (Datatypes.S k)) x) with
          (match mr x with
           | MAcc q0 r0 c0 =>
               if c0 then match Datatypes.S k with 0 => Some ([q0], r0, true) | _ => None end
               else match mrun (Datatypes.S k) r0 with Some (qs0, r3, c3) => Some (q0 :: qs0, r3, c3) | None => None end
           | _ => None
           end).
        rewrite M1, (IH _ _ _ _ _ _ E1 M). reflexivity.
  Qed.

  Lemma length_carrier_firstn k l : length (carrier wbytes (firstn k l)) <= length (carrier wbytes l).
  Proof. rewrite <- (firstn_skipn k l) at 2. rewrite carrier_app, length_app. lia. Qed.

  (** After an accepted read that does not close, the back end stands
      where the batch parser does. *)
  Lemma read_rest s q r :
    Inv s -> s_bclosed s = false -> mr (avail s) = MAcc q r false ->
    skipn (s_pos s + (length (avail s) - length r)) (wire s)
      = r ++ skipn (s_dlv s - s_pos s) (skipn (s_pos s) (wire s)).
  Proof.
    intros I B E. pose proof I as (I0 & I1 & I2 & I3).
    destruct (read_next s q r false I B E) as (pre & w & post & Ef & Lp & _ & Hc).
    rewrite (Hc eq_refl).
    assert (Sk : skipn (s_pos s) (wire s) = wbytes w ++ (carrier wbytes post ++ s_tail s)).
    { unfold wire. rewrite (I2 B), Ef, <- Lp.
      assert (F1 : firstn (length pre) (pre ++ w :: post) = pre)
        by (rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all; reflexivity).
      rewrite F1, carrier_app, <- app_assoc, skipn_len_app. unfold carrier. cbn. rewrite app_assoc. reflexivity. }
    set (Z := skipn (s_dlv s - s_pos s) (skipn (s_pos s) (wire s))).
    assert (AZ : avail s ++ Z = skipn (s_pos s) (wire s)) by apply firstn_skipn.
    pose proof (Hs _ Z _ _ _ E) as E'. rewrite AZ, Sk in E'.
    assert (Pw : P w) by (rewrite Ef in I0; apply Forall_app in I0 as [_ I0]; inversion I0; assumption).
    destruct (proj2 Hf _ _ _ _ _ Pw E') as [_ [Hr|[Hc' _]]]; [|discriminate Hc'].
    rewrite Nat.add_comm, <- skipn_skipn, Sk, skipn_len_app. symmetry. exact Hr.
  Qed.

  Definition JInv (s : st) : Prop :=
    exists r c, mrun (length (s_got s)) (wire s) = Some (s_got s, r, c) /\
      (s_bclosed s = false -> r = skipn (s_pos s) (wire s) /\ c = false).

  Lemma wire_grows s e s' : Inv s -> Step s e s' -> exists z, wire s' = wire s ++ z.
  Proof.
    intros (_ & _ & _ & I3) St.
    destruct St as [s w Pw Fc|s w k Pw Fc Lk'|s d _ _|s q r c B E|s B E|s|s B E];
      try (exists []; rewrite app_nil_r; reflexivity).
    - destruct I3 as [T|[T _]]; [|congruence]. exists (wbytes w). unfold wire. cbn [s_fwd s_tail].
      rewrite T, carrier_app, !app_nil_r. unfold carrier at 2. cbn. rewrite app_nil_r. reflexivity.
    - destruct I3 as [T|[T _]]; [|congruence]. exists (firstn k (wbytes w)). unfold wire. cbn [s_fwd s_tail].
      rewrite T, app_nil_r. reflexivity.
  Qed.

  Lemma jinv_step s e s' : Inv s -> JInv s -> Step s e s' -> JInv s'.
  Proof.
    intros I (r0 & c0 & J1 & J2) St. pose proof I as (I0 & I1 & I2 & I3).
    destruct (wire_grows s e s' I St) as [z Wz].
    destruct St as [s w Pw Fc|s w k Pw Fc Lk'|s d _ _|s q r c B E|s B E|s|s B E]; unfold JInv.
    1,2: exists (r0 ++ z), c0; cbn [s_got s_bclosed s_pos] in *; rewrite Wz; split; [exact (mrun_app _ _ _ _ _ z J1)|];
         intros B; destruct (J2 B) as [-> ->]; split; [|reflexivity];
         rewrite skipn_app; replace (s_pos s - length (wire s)) with 0;
         [reflexivity|rewrite (I2 B); unfold wire; rewrite length_app;
                      pose proof (length_carrier_firstn (length (s_got s)) (s_fwd s)); lia].
    - exists r0, c0. exact (conj J1 J2).
    - destruct (J2 B) as [Er Ec]. subst r0 c0. unfold wire at 1 2. cbn [s_fwd s_tail s_got s_bclosed s_pos].
      fold (wire s).
      set (Z := skipn (s_dlv s - s_pos s) (skipn (s_pos s) (wire s))).
      assert (AZ : avail s ++ Z = skipn (s_pos s) (wire s)) by apply firstn_skipn.
      pose proof (Hs _ Z _ _ _ E) as E'. rewrite AZ in E'.
      pose proof (mrun_snoc _ _ _ _ _ _ _ J1 E') as J'.
      exists (r ++ Z), c. rewrite length_app, Nat.add_1_r. split; [exact J'|].
      intros Hc. subst c. split; [|reflexivity]. symmetry. exact (read_rest s q r I B E).
    - exists r0, c0. exact (conj J1 (fun H => False_ind _ (Bool.diff_true_false H))).
    - exists r0, c0. exact (conj J1 (fun H => False_ind _ (Bool.diff_true_false H))).
    - exists r0, c0. exact (conj J1 J2).
  Qed.

  Lemma trace_jinv s : Reach s -> Inv s /\ JInv s.
  Proof.
    induction 1 as [|s e s' Hr [I J] St].
    - split; [apply inv_init|]. exists (wire init), false. split; [reflexivity|]. intros _. split; reflexivity.
    - split; [exact (inv_step s e s' I St)|exact (jinv_step s e s' I J St)].
  Qed.

  (** The simulation: whatever the delivery schedule, at every reachable
      state the back end's committed list is the first part of the batch
      parser's output on the wire as it stands. *)
  Theorem trace_batch s N : Reach s -> length (s_got s) <= N ->
    s_got s = firstn (length (s_got s)) (mstream mr N (wire s)).
  Proof.
    intros H L. destruct (trace_jinv s H) as [_ (r & c & J1 & _)].
    symmetry. exact (mrun_mstream _ _ _ _ _ N J1 L).
  Qed.

  (** Waiting is a no-op: a run with its [SReadMore] steps removed reaches
      the same states. *)
  Lemma read_more_noop s s' : Step s ERead s' -> mr (avail s) = MMore -> s' = s.
  Proof. intros St M. inversion St; subst; congruence. Qed.

End Trace.

Arguments faithful_tr {A W Q Q'}.
Arguments accept_stable {A Q'}.

(** Stability from [Observe]: for a back end that consumes a prefix,
    [WellBehaved] is enough. *)
Theorem trace_safe_wb {A W Q Q'} (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) P
    (mr : mreader Q' A) s :
  mr_suffix mr -> Observe.WellBehaved (mr_reader mr) -> faithful_tr wbytes view R P mr ->
  Reach A W Q' wbytes P mr s -> prefix_by R (s_got A W Q' s) (map view (s_fwd A W Q' s)).
Proof.
  intros Sx Wb F Rs. apply (trace_prefix A W Q Q' wbytes view R P mr); [exact F| |exact Rs].
  exact (proj1 (stable_of_well_behaved mr Sx Wb)).
Qed.

(** ** A length-prefixed carrier: the theorems are not vacuous, and the
    abort rule is needed

    A write is a list of symbols, sent as its length followed by its
    symbols; the back end reads a length and that many symbols. *)
Definition lp_bytes (w : list nat) : list nat := length w :: w.

Definition lp_read : mreader (list nat) nat := fun x =>
  match x with
  | [] => MMore
  | n :: t => if n <=? length t then MAcc (firstn n t) (skipn n t) false else MMore
  end.

Theorem lp_faithful : faithful_tr lp_bytes (fun w => w) eq (fun _ => True) lp_read.
Proof.
  split; [intros q r c E; discriminate E|].
  intros w y q r c _ E. cbn in E.
  rewrite (proj2 (Nat.leb_le _ _)) in E by (rewrite length_app; lia).
  injection E as <- <- <-. split.
  - rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity.
  - left. rewrite skipn_app, Nat.sub_diag, skipn_all. reflexivity.
Qed.

Theorem lp_stable : accept_stable lp_read.
Proof.
  intros x z q r c E. destruct x as [|n t]; [discriminate E|]. cbn in E |- *.
  destruct (n <=? length t) eqn:L; [|discriminate E]. apply Nat.leb_le in L.
  injection E as <- <- <-.
  rewrite (proj2 (Nat.leb_le _ _)) by (rewrite length_app; lia).
  rewrite firstn_app, skipn_app. replace (n - length t) with 0 by lia. rewrite firstn_O, skipn_O, app_nil_r.
  reflexivity.
Qed.

Theorem lp_trace_safe s :
  Reach nat (list nat) (list nat) lp_bytes (fun _ => True) lp_read s ->
  prefix_by eq (s_got _ _ _ s) (s_fwd _ _ _ s).
Proof.
  intros H. pose proof (trace_prefix _ _ _ _ lp_bytes (fun w => w) eq _ lp_read lp_faithful lp_stable s H) as P.
  rewrite map_id in P. exact P.
Qed.

(** The front end aborts the write [5;5;5] after two of its four symbols
    and, instead of closing, sends the next write [9] on the same
    connection.  The faithful, stable back end takes [5;1;9]: a request
    no one wrote. *)
Theorem abort_reuse_breaks :
  mstream lp_read 2 (firstn 2 (lp_bytes [5; 5; 5]) ++ lp_bytes [9]) = [[5; 1; 9]] /\
  ~ prefix_by eq (mstream lp_read 2 (firstn 2 (lp_bytes [5; 5; 5]) ++ lp_bytes [9])) [[9]].
Proof.
  split; [reflexivity|]. cbn. intros (k & _ & F). destruct k; inversion F; subst. discriminate.
Qed.
