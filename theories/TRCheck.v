(** * SD-2.0-VI: [Fair], computed

    A sufficient test for [TRActual.Fair], for executions given as lists:
    [fairb_right].  It takes no response that was cut short, although one that
    ends with the connection may be.  It looks at every response generated, also at one of
    which nothing has been written yet. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFServerRead HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QAPair TRBook TRPairs TRSurplusEx TRCommon TRHop TRAcross TROrigin TRActual.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition restsb (t : list xev) (p j : nat) : bool := match nth_error (bk_back (book_of t)) p with Some (Some (a, n)) => forallb (fun q => of_reqb t q j) (seq a (Nat.max 1 n)) | _ => false end.
Lemma restsb_right t p j : restsb t p j = true -> Rests t p j.
Proof.
  unfold restsb. destruct (nth_error (bk_back (book_of t)) p) as [[[a n]|]|] eqn:N; try discriminate. rewrite forallb_forall. intros H. exists a, n. split; [exact N|]. intros q L. apply of_reqb_iff, H, in_seq. exact L.
Qed.
Definition endsb (t : list xev) : bool := forallb (fun x => let '(g, l, s) := x in forallb (fun y => let '(i, a, z, f, s') := y in
  negb (Nat.max (ri_at g) a <? Nat.min (stop g) z) || (ri_at g =? a) && (stop g =? z) && Bool.eqb l f && (negb l || Bool.eqb s s')) (files_ t)) (gives_ t).
Lemma endsb_right t : endsb t = true -> (forall g, In g (gens t) -> ri_at g < stop g) -> Ends_ t /\ Out_ t.
Proof.
  intros H Ne. assert (K : forall g l s i a z f s', In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> Nat.max (ri_at g) a < Nat.min (stop g) z -> ri_at g = a /\ stop g = z /\ l = f /\ (l = true -> s = s')).
  { unfold endsb in H. rewrite forallb_forall in H. intros g l s i a z f s' I J L. specialize (H _ I). cbn beta iota in H. rewrite forallb_forall in H. specialize (H _ J). cbn beta iota in H. rewrite (proj2 (Nat.ltb_lt _ _) L) in H. cbn [negb orb] in H.
    rewrite !andb_true_iff, !Nat.eqb_eq, Bool.eqb_true_iff in H. destruct H as (((A & B) & C) & D). repeat split; auto. intros ->. cbn in D. now apply Bool.eqb_true_iff. }
  split.
  - intros g l s i a z f s' I J L. destruct (K _ _ _ _ _ _ _ _ I J L) as (A & B & C & _). repeat split; auto. lia.
  - intros g s i z s' I J L. pose proof (Ne _ (gives_in _ _ _ _ I)). exact (proj2 (proj2 (proj2 (K _ _ _ _ _ _ _ _ I J ltac:(lia)))) eq_refl).
Qed.
Definition hop_fairb (t : list xev) : bool := boundaryb t && hopb t && endsb t.

Section Check.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Local Abbreviation PairR := (Pair rd ru cd sd cu su G).
Definition causedb (t : list (pev F)) (h : hand) (i : nat) : bool := existsb (fun j => restsb (up_ev (h_conn h) t) (h_at h) j &&
  match nth_error (on_conn cd sd t (h_conn h)) j with Some z => match origin_of cd sd t (sd_src z) with Some (ClientRequest i') => i' =? i | _ => false end | None => false end) (seq 0 (len (on_conn cd sd t (h_conn h)))).
Lemma causedb_right t h i : causedb t h i = true -> Caused cd sd t h (ClientRequest i).
Proof.
  unfold causedb. rewrite existsb_exists. intros (j & _ & H). apply andb_true_iff in H as [A B]. destruct (nth_error _ j) as [z|] eqn:N; [|discriminate B]. destruct (origin_of _ _ _ _) as [[|i']|] eqn:O; try discriminate B. apply Nat.eqb_eq in B as ->. exists j, z. split; [now apply restsb_right|]. auto.
Qed.
Definition backb (t : list (pev F)) : bool := forallb (fun x : HFXRun.rinst * HFXProxy.source => match hand_of cd sd t (snd x) with
  | Some h => causedb t h (ri_group (fst x)) && forallb (fun y => let '(g, l, _) := y in negb (ri_at g =? h_at h) || l) (gives_ (up_ev (h_conn h) t)) | None => true end) (gives (F := F) t).
Theorem fairb_right n t s : PairR t s -> (forall c, n <= c -> up_ev (F := F) c t = []) -> hop_fairb (down_ev (F := F) t) && forallb (fun c => hop_fairb (up_ev (F := F) c t)) (seq 0 n) && backb t = true -> Fair cd sd t.
Proof.
  intros R Z H. rewrite !andb_true_iff in H. destruct H as ((D & U) & B). rewrite forallb_forall in U. split.
  - assert (K : forall r c d b (u : list xev), QARead.Run r c d u b -> hop_fairb u = true -> BoundaryB u /\ HopB u /\ Ends_ u /\ Out_ u).
    { intros r c d b u Ru X. unfold hop_fairb in X. rewrite !andb_true_iff in X. destruct X as ((X1 & X2) & X3). split; [now apply boundaryb_iff|]. split; [now apply hopb_right|]. apply (endsb_right _ X3). intros g I. exact (gen_some _ _ _ _ _ _ Ru I). }
    intros [c|]; cbn [hop_ev]; [|exact (K _ _ _ _ _ (qa_pair_down _ _ _ _ _ _ _ _ _ R) D)]. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ c R) as (b & Rb). apply (K _ _ _ _ _ Rb).
    destruct (Nat.lt_ge_cases c n) as [L|L]; [apply U, in_seq; lia|rewrite (Z _ L); reflexivity].
  - intros x src h Be H. destruct (began_put _ _ _ _ _ Be) as [_ Gx]. unfold backb in B. rewrite forallb_forall in B. specialize (B _ Gx). cbn [fst snd] in B. rewrite H in B. apply andb_true_iff in B as [B _]. now apply causedb_right.
Qed.
(** What it finds besides: final ones are made of final ones. *)
Theorem fairb_final t : backb t = true -> FinalTo cd sd t.
Proof.
  intros B x src h w g l s0 Be H _ Ig Eg. destruct (began_put _ _ _ _ _ Be) as [_ Gx]. unfold backb in B. rewrite forallb_forall in B. specialize (B _ Gx). cbn [fst snd] in B. rewrite H in B. apply andb_true_iff in B as [_ B]. rewrite forallb_forall in B. specialize (B _ Ig). cbn beta iota in B. rewrite Eg, Nat.eqb_refl in B. exact B.
Qed.
End Check.
