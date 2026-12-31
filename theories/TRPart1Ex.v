(** * SD-2.1 (file TRPart1Ex): a response that breaks off, and was used

    [still]: a client asks for two things on one connection, and both
    requests are taken; of the response to the first 20 octets are written
    and come.  [broken]: and then the connection is lost.  The client has
    those 20 for the first part of a response and uses one of them for its
    request [n]:

    - [used_t n]: with the connection still there, and [then_t n], the same
      and after it the loss;
    - [part_t n]: only after the loss, of what it had kept.

    - [used_told] (SD21-F07): used for the request it was made for ([n] is
      0) there is no desync, before the loss or after; used for the other
      one there is one before the connection is lost, and it is there after;
    - [broken_told]: the same for what is used after the loss; and in no
      execution of [TRMade1.RRun] with the events of [broken] is anything
      used, whenever it was, and [TRLinks.pledge1] finds nothing in any of
      them. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerRead HFServerConn HFClientConn HFConn HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXProxy HFXHops HFXPairEx HFDuplexEx QARead QABound TRHop TRCommon TRGate TRDesync TRPledge TRShape TRUnits TRSpots TRRelay TRMade1 TRLinks TRPassEx TRSafe TRPart1.
From FvHttp Require QAPair HFMulti TRHistOrder TRSurplusEx TRCheck TRPrefix.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation rp := (QARead.std px).
Lemma run_ends r cc sc t b : QARead.Run r cc sc t b -> b = fold_left (fun b e => xapply e b) t jfresh.
Proof. induction 1 as [|t b e b' R IH (_ & E & _)]; [reflexivity|]. rewrite fold_left_app. cbn. now rewrite E, IH. Qed.
Definition some_ok : bytes := firstn 20 ok3.
Definition still : list xev := firstn 8 Cd ++ [XsWrite some_ok; XcArrive some_ok].
Definition broken : list xev := firstn 8 Cd ++ [XsWrite some_ok; XcArrive some_ok; XcEnd ELost].
Definition Either (c : list xev) : Prop := c = still \/ c = broken.
Lemma one_on t b e : QARead.Run rp cl2 px t b -> Asks rp cl2 px e b /\ xfacts e b -> QARead.Run rp cl2 px (t ++ [e]) (xapply e b).
Proof. intros R [A F]. exact (Run_step _ _ _ _ _ _ _ R (conj A (conj eq_refl F))). Qed.
Lemma both_run : (exists b, QARead.Run rp cl2 px still b) /\ exists b, QARead.Run rp cl2 px broken b.
Proof.
  destruct tale_pair as (s & R). apply (QAPair.qa_pair_down _ _ _ _ _ _ _ _ _) in R. change (down_ev (HFXPairEx.tale 0)) with Cd in R. rewrite <- (firstn_skipn 8 Cd) in R. destruct (whole_front _ _ _ _ _ _ R) as (b & R8). clear R s.
  pose proof (run_ends _ _ _ _ _ R8) as E. vm_compute in E. subst b.
  apply (one_on _ _ (XsWrite some_ok)) in R8; [|split; [split; [split; [exists (skipn 20 ok3); vm_compute; reflexivity|left; reflexivity]|split; [exists []; vm_compute; reflexivity|intros _ X; vm_compute in X; discriminate X]]|exists (skipn 20 ok3); vm_compute; reflexivity]].
  apply (one_on _ _ (XcArrive some_ok)) in R8; [|split; [split; [split; [reflexivity|vm_compute; discriminate]|split; [exists []; vm_compute; reflexivity|intros _ X; vm_compute in X; discriminate X]]|exact I]].
  split; [rewrite <- !app_assoc in R8; eexists; exact R8|].
  apply (one_on _ _ (XcEnd ELost)) in R8; [|split; [split; [split; [reflexivity|discriminate]|split; [exists []; vm_compute; reflexivity|intros _ X; vm_compute in X; discriminate X]]|exact I]].
  rewrite <- !app_assoc in R8. eexists. exact R8.
Qed.
Lemma either_run c : Either c -> exists b, QARead.Run rp cl2 px c b.
Proof. intros [->| ->]; apply both_run. Qed.
Lemma quiet_part c : Either c -> ~ Desync (pledged_deeds rp cl2 px c).
Proof.
  intros Ei. destruct (either_run _ Ei) as (b & R). assert (So := solid_std px). assert (Q : TRHistOrder.fine c = true) by (destruct Ei as [->| ->]; vm_compute; reflexivity). unfold TRHistOrder.fine in Q. rewrite !andb_true_iff, forallb_forall in Q. destruct Q as (((B & H) & E) & G).
  assert (C : Core (TRHop.Wire c)). { apply (hop_is _ _ _ So _ _ R). split; [now apply TRSurplusEx.boundaryb_iff|]. split; [now apply TRSurplusEx.hopb_right|]. apply TRCheck.endsb_right; [exact E|]. intros g I. apply Nat.ltb_lt. exact (G _ I). }
  intros D. apply (proj1 (pledged_core _ _ _ So _ _ R) (settled_core _ _ _ So _ _ R ltac:(destruct Ei as [->| ->]; vm_compute; reflexivity) C)).
  refine (desync_more _ _ _ D). intros d [X|X]; [left|right; exact X]. destruct X as [d Mk W|g q I F|g I F]; [exact W|destruct F|destruct F].
Qed.

(** ** What the client had of it *)
Definition tell (n : nat) : list tev := [PPart 0 20 true; PEv (RTake 5 n)].
Definition used_t (n : nat) : list tev := map PEv (lift for0 still) ++ tell n.
Definition then_t (n : nat) : list tev := used_t n ++ [PEv (ROf (XcEnd ELost))].
Definition part_t (n : nat) : list tev := map PEv (lift for0 broken) ++ tell n.
Lemma either_ready c : Either c -> Ready for0 c.
Proof.
  intros Ei c1 v c2 p j E _ [= <-]. assert (N : nth_error c (len c1) = Some (XsWrite v)) by (rewrite E, nth_error_app2, Nat.sub_diag by lia; reflexivity). assert (F : c1 = firstn (len c1) c) by (rewrite E, firstn_app, Nat.sub_diag, firstn_all; cbn; now rewrite app_nil_r).
  rewrite F. clear E F. destruct Ei as [->| ->]; destruct (len c1) as [|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]; try (vm_compute in N; discriminate N); first [vm_compute; lia|destruct k; vm_compute in N; discriminate N].
Qed.
(** All of them are, but for the uses, on the one connection or the other,
    with the same part taken and the same octet used. *)
Definition Like (c : list xev) (n : nat) (t : list tev) : Prop := (exists b, PRun rp cl2 px t b) /\ bare t = idle (lift for0 c) /\ (forall a z f, In_part t a z f -> a = 0 /\ z = 20 /\ f = true) /\ forall p k, Ptakes t p k <-> p = 5 /\ k = n.
Lemma tell_only c n w : (forall a z f, ~ In (PPart a z f) w) -> (forall p k, ~ In (PEv (RTake p k)) w) -> let t := (map PEv (lift for0 c) ++ tell n) ++ w in
  (forall a z f, In_part t a z f -> a = 0 /\ z = 20 /\ f = true) /\ forall p k, Ptakes t p k <-> p = 5 /\ k = n.
Proof.
  intros W1 W2. split.
  - unfold In_part, tell. intros a z f I. rewrite !in_app_iff in I. destruct I as [[I|[I|[I|[]]]]|I]; [apply in_map_iff in I as (? & X & _); discriminate X|injection I as <- <- <-; auto|discriminate I|destruct (W1 _ _ _ I)].
  - unfold Ptakes, tell. intros p k. rewrite !in_app_iff. split; [|intros [-> ->]; left; right; right; now left]. intros [[I|[I|[I|[]]]]|I]; [apply in_map_iff in I as (? & [= ->] & I); destruct (lift_takes _ _ _ _ I)|discriminate I|injection I as <- <-; auto|destruct (W2 _ _ I)].
Qed.
Lemma tell_run c n : Either c -> n < 2 -> exists b, QARead.Run rp cl2 px c b /\ PRun rp cl2 px (map PEv (lift for0 c) ++ tell n) b.
Proof.
  intros Ei L. destruct (either_run _ Ei) as (b & R). destruct (lift_run _ _ _ for0 _ _ R (either_ready _ Ei)) as (Rl & _).
  exists b. split; [exact R|]. unfold tell. change [PPart 0 20 true; PEv (RTake 5 n)] with ([PPart 0 20 true] ++ [PEv (RTake 5 n)]). rewrite app_assoc. pose proof (run_ends _ _ _ _ _ R) as Eb.
  apply PR_take; [apply PR_part; [exact (old_run _ _ _ _ _ Rl)|rewrite Eb; destruct Ei as [->| ->]; vm_compute; reflexivity|rewrite Eb; destruct Ei as [->| ->]; vm_compute; lia]|right; exists 0, 20, true; split; [apply in_or_app; right; now left|lia]|].
  rewrite pconn_app. apply begun1_more. unfold pconn. rewrite bare_old, (proj1 (idle_same _)). unfold lift. rewrite lifts_conn. unfold Begun1. assert (X : len (begun c) = 2) by (destruct Ei as [->| ->]; vm_compute; reflexivity). lia.
Qed.
Lemma tell_bare c n : bare (map PEv (lift for0 c) ++ tell n) = idle (lift for0 c).
Proof. rewrite bare_app, bare_old. apply app_nil_r. Qed.
Lemma told_like c n : Either c -> n < 2 -> Like c n (map PEv (lift for0 c) ++ tell n).
Proof.
  intros Ei L. destruct (tell_run _ _ Ei L) as (b & _ & R). split; [eauto|]. split; [apply tell_bare|]. rewrite <- (app_nil_r (_ ++ tell n)). apply tell_only; intros * [].
Qed.
Lemma then_like n : n < 2 -> Like broken n (then_t n).
Proof.
  intros L. destruct (tell_run still n (or_introl eq_refl) L) as (b & _ & R). assert (E : bare (used_t n) ++ [ROf (XcEnd ELost)] = idle (lift for0 broken)) by (unfold used_t; rewrite tell_bare; vm_compute; reflexivity).
  split; [|split; [unfold then_t; rewrite bare_app; exact E|unfold then_t, used_t; apply tell_only; intros * [X|[]]; discriminate X]].
  destruct (either_run broken (or_intror eq_refl)) as (b' & R'). destruct (lift_run _ _ _ for0 _ _ R' (either_ready _ (or_intror eq_refl))) as (Rl & _). exists b'. apply (PR_old _ _ _ _ b); [exact R|reflexivity|]. rewrite E. now apply idle_run.
Qed.
Section Of.
Variables (c : list xev) (n : nat) (t : list tev).
Hypothesis Ei : Either c.
Hypothesis Lk : Like c n t.
Lemma like_conn : pconn t = c.
Proof. unfold pconn. rewrite (proj1 (proj2 Lk)), (proj1 (idle_same _)). apply lifts_conn. Qed.
Lemma like_messages : ~ Desync (part_deeds rp cl2 px t).
Proof.
  destruct Lk as ((b & R) & _ & On & _). intros D. apply (quiet_part _ Ei). unfold part_deeds in D. pose proof (parts_low _ _ _ _ _ R) as Lo. pose proof (prun_shape _ _ _ (solid_std px) _ _ R) as Sh. rewrite like_conn in *. refine (proj1 (part_right _ _ _ _ _ Sh Lo _) D).
  intros a z f I. apply On in I as (-> & -> & ->). assert (X : existsb (fun x => let '(g, l, s) := x in (ri_at g =? 0) && (20 <=? stop g) && l && negb s) (gives_ c) = true) by (destruct Ei as [->| ->]; vm_compute; reflexivity).
  apply existsb_exists in X as (((g & l) & s) & J & X). rewrite !andb_true_iff in X. destruct X as (((X1 & X2) & ->) & X3). apply Nat.eqb_eq in X1. apply Nat.leb_le in X2. exists g, s. repeat split; auto. intros _. now destruct s.
Qed.
(** Octet 5 is of what was made for request 0. *)
Lemma like_made : exists q, Made_for (bare t) tt 5 q /\ part_deeds rp cl2 px t (Asked q 0).
Proof.
  assert (L : 5 < wrote_ c) by (destruct Ei as [->| ->]; vm_compute; lia). destruct (nth_error (begun c) 0) as [y|] eqn:Y; [|destruct Ei as [->| ->]; vm_compute in Y; discriminate Y]. destruct (idle_same (lift for0 c)) as (Ec & El & Em). exists (true, qi_at y). split.
  - exists 5, 0, y. unfold Octet, Right. rewrite (proj1 (proj2 Lk)), Ec, El, Em. unfold lift. rewrite lifts_conn, (proj1 (lifts_labels _ _ _)), (proj2 (lifts_labels _ _ _)), nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) L). auto.
  - apply old_asked, asked1. rewrite like_conn. eauto.
Qed.
Lemma like_is : Desync_on (part_side rp cl2 px t) <-> n <> 0.
Proof.
  pose proof Lk as ((b & R) & _ & _ & Us). pose proof (part_fair _ _ _ (solid_std px) _ _ R) as F. destruct like_made as (q & M & A). rewrite (side_desync _ F). unfold Acts_of. rewrite (acts_desync _ _ _ _ (f_plain _ F)). split.
  - intros [[D|(x & p & m & T & H)]|(? & ? & ? & [] & _)]; [destruct (like_messages D)|]. cbn [part_side s_takes s_for s_none s_deeds] in *. apply Us in T as [-> ->]. destruct x.
    destruct H as [Z|(q' & j & M' & A' & Ne)]; [destruct (f_not _ F tt 5 q M Z)|]. pose proof (f_for _ F tt 5 q q' M M') as <-. rewrite <- (f_owner _ F _ _ _ A A') in Ne. congruence.
  - intros N. left. right. exists tt, 5, n. split; [now apply Us|]. right. exists q, 0. repeat split; auto.
Qed.
End Of.
(** Used while the connection is there, and then it is lost. *)
Theorem used_told : (forall n, n < 2 -> (exists b, PRun rp cl2 px (used_t n) b) /\ (exists b, PRun rp cl2 px (then_t n) b) /\ pconn (used_t n) = still /\ then_t n = used_t n ++ [PEv (ROf (XcEnd ELost))] /\ pconn (then_t n) = broken) /\
  (~ Desync_on (part_side rp cl2 px (used_t 0)) /\ ~ Desync_on (part_side rp cl2 px (then_t 0))) /\ Desync_on (part_side rp cl2 px (used_t 1)) /\ Desync_on (part_side rp cl2 px (then_t 1)).
Proof.
  assert (Es : Either still) by now left. assert (Eb : Either broken) by now right. assert (Lu : forall n, n < 2 -> Like still n (used_t n)) by (intros n; now apply told_like).
  assert (L0 : 0 < 2) by lia. assert (L1 : 1 < 2) by lia. split; [|rewrite (like_is _ _ _ Es (Lu _ L0)), (like_is _ _ _ Es (Lu _ L1)), (like_is _ _ _ Eb (then_like _ L0)), (like_is _ _ _ Eb (then_like _ L1)); lia].
  intros n L. split; [apply (Lu n L)|]. split; [apply (then_like n L)|]. split; [exact (like_conn _ _ _ (Lu n L))|]. split; [reflexivity|exact (like_conn _ _ _ (then_like n L))].
Qed.
(** Used only after that, of what was kept. *)
Theorem broken_told : (forall n, n < 2 -> (exists b, PRun rp cl2 px (part_t n) b) /\ pconn (part_t n) = broken) /\
  ~ Desync_on (part_side rp cl2 px (part_t 0)) /\ Desync_on (part_side rp cl2 px (part_t 1)) /\
  forall t b, RRun rp cl2 px t b -> conn t = broken -> (forall p n, ~ Takes t p n) /\ ~ Desync_on (pledge1 rp cl2 px t).
Proof.
  assert (So := solid_std px). assert (Eb : Either broken) by now right. assert (Lp : forall n, n < 2 -> Like broken n (part_t n)) by (intros n; now apply told_like).
  split; [intros n L; split; [apply (Lp n L)|exact (like_conn _ _ _ (Lp n L))]|]. split; [rewrite (like_is _ _ _ Eb (Lp 0 ltac:(lia))); lia|]. split; [rewrite (like_is _ _ _ Eb (Lp 1 ltac:(lia))); lia|].
  intros t b R E. assert (Nt : forall p n, ~ Takes t p n). { intros p n T. destruct (takes_ok _ _ _ _ _ _ _ R T) as ((i & a & z & f & s & I & _) & _). rewrite E in I. vm_compute in I. exact I. }
  split; [exact Nt|]. pose proof (fair1p _ _ _ So _ _ R) as F. rewrite (side_desync _ F). intros [D|(? & ? & ? & [] & _)]. unfold Acts_of in D. apply (acts_desync _ _ _ _ (f_plain _ F)) in D as [D|(x & p & n & T & _)]; [|exact (Nt _ _ T)].
  apply (quiet_part _ Eb). rewrite <- E. exact D.
Qed.
