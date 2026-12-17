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
  | SBClose s : Step s EBClose (St (s_fwd s) (s_tail s) (s_fclosed s) (s_dlv s) (s_got s) (s_pos s) true).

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
    destruct St as [s w Pw Fc|s w k Pw Fc Lk'|s d _ _|s q r c B E|s B E|s]; unfold Inv; cbn [s_fwd s_tail s_fclosed s_got s_pos s_bclosed s_dlv].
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
