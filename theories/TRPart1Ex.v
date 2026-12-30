(** * SD-2.1 (file TRPart1Ex): a response that breaks off, and was used

    [broken]: a client asks for two things on one connection, and both
    requests are taken; of the response to the first 20 octets are written
    and come, and then the connection is lost.  With [part_t n] the client
    had those 20 for the first part of a response and used one of them for
    its request [n].

    - [broken_told]: for the request it was made for there is no desync
      ([n] is 0), for the other one there is; the connection is the same.  In
      no execution of [TRMade1.RRun] with these events is anything used,
      and [TRLinks.pledge1] finds nothing in any of them. *)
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
Definition broken : list xev := firstn 8 Cd ++ [XsWrite some_ok; XcArrive some_ok; XcEnd ELost].
Lemma one_on t b e : QARead.Run rp cl2 px t b -> Asks rp cl2 px e b /\ xfacts e b -> QARead.Run rp cl2 px (t ++ [e]) (xapply e b).
Proof. intros R [A F]. exact (Run_step _ _ _ _ _ _ _ R (conj A (conj eq_refl F))). Qed.
Lemma broken_run : exists b, QARead.Run rp cl2 px broken b.
Proof.
  destruct tale_pair as (s & R). apply (QAPair.qa_pair_down _ _ _ _ _ _ _ _ _) in R. change (down_ev (HFXPairEx.tale 0)) with Cd in R. rewrite <- (firstn_skipn 8 Cd) in R. destruct (whole_front _ _ _ _ _ _ R) as (b & R8). clear R s.
  pose proof (run_ends _ _ _ _ _ R8) as E. vm_compute in E. subst b.
  apply (one_on _ _ (XsWrite some_ok)) in R8; [|split; [split; [split; [exists (skipn 20 ok3); vm_compute; reflexivity|left; reflexivity]|split; [exists []; vm_compute; reflexivity|intros _ X; vm_compute in X; discriminate X]]|exists (skipn 20 ok3); vm_compute; reflexivity]].
  apply (one_on _ _ (XcArrive some_ok)) in R8; [|split; [split; [split; [reflexivity|vm_compute; discriminate]|split; [exists []; vm_compute; reflexivity|intros _ X; vm_compute in X; discriminate X]]|exact I]].
  apply (one_on _ _ (XcEnd ELost)) in R8; [|split; [split; [split; [reflexivity|discriminate]|split; [exists []; vm_compute; reflexivity|intros _ X; vm_compute in X; discriminate X]]|exact I]].
  rewrite <- !app_assoc in R8. eexists. exact R8.
Qed.
Lemma quiet_part : ~ Desync (pledged_deeds rp cl2 px broken).
Proof.
  destruct broken_run as (b & R). assert (So := solid_std px). assert (Q : TRHistOrder.fine broken = true) by (vm_compute; reflexivity). unfold TRHistOrder.fine in Q. rewrite !andb_true_iff, forallb_forall in Q. destruct Q as (((B & H) & E) & G).
  assert (C : Core (TRHop.Wire broken)). { apply (hop_is _ _ _ So _ _ R). split; [now apply TRSurplusEx.boundaryb_iff|]. split; [now apply TRSurplusEx.hopb_right|]. apply TRCheck.endsb_right; [exact E|]. intros g I. apply Nat.ltb_lt. exact (G _ I). }
  intros D. apply (proj1 (pledged_core _ _ _ So _ _ R) (settled_core _ _ _ So _ _ R ltac:(vm_compute; reflexivity) C)).
  refine (desync_more _ _ _ D). intros d [X|X]; [left|right; exact X]. destruct X as [d Mk W|g q I F|g I F]; [exact W|destruct F|destruct F].
Qed.

(** ** What the client had of it *)
Definition part_t (n : nat) : list tev := map PEv (lift for0 broken) ++ [PPart 0 20 true; PEv (RTake 5 n)].
Lemma broken_ready : Ready for0 broken.
Proof.
  intros c1 v c2 p j E _ [= <-]. assert (N : nth_error broken (len c1) = Some (XsWrite v)) by (rewrite E, nth_error_app2, Nat.sub_diag by lia; reflexivity). assert (F : c1 = firstn (len c1) broken) by (rewrite E, firstn_app, Nat.sub_diag, firstn_all; cbn; now rewrite app_nil_r).
  rewrite F. clear E F. destruct (len c1) as [|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]; try (vm_compute in N; discriminate N); [vm_compute; lia|]. destruct k; vm_compute in N; discriminate N.
Qed.
Lemma part_bare n : bare (part_t n) = idle (lift for0 broken).
Proof. unfold part_t. rewrite bare_app, bare_old. apply app_nil_r. Qed.
Lemma part_conn n : pconn (part_t n) = broken.
Proof. unfold pconn. rewrite part_bare, (proj1 (idle_same _)). apply lifts_conn. Qed.
Lemma part_run n : n < 2 -> exists b, PRun rp cl2 px (part_t n) b.
Proof.
  intros L. destruct broken_run as (b & R). destruct (lift_run _ _ _ for0 _ _ R broken_ready) as (Rl & _).
  exists b. unfold part_t. change [PPart 0 20 true; PEv (RTake 5 n)] with ([PPart 0 20 true] ++ [PEv (RTake 5 n)]). rewrite app_assoc. pose proof (run_ends _ _ _ _ _ R) as Eb.
  apply PR_take; [apply PR_part; [exact (old_run _ _ _ _ _ Rl)|rewrite Eb; vm_compute; reflexivity|rewrite Eb; vm_compute; lia]|right; exists 0, 20, true; split; [apply in_or_app; right; now left|lia]|].
  rewrite pconn_app. apply begun1_more. unfold pconn. rewrite bare_old, (proj1 (idle_same _)). unfold lift. rewrite lifts_conn. unfold Begun1. assert (X : len (begun broken) = 2) by (vm_compute; reflexivity). lia.
Qed.
Lemma part_only n a z f : In_part (part_t n) a z f -> a = 0 /\ z = 20 /\ f = true.
Proof. unfold In_part, part_t. intros I. apply in_app_or in I as [I|[I|[I|[]]]]; [apply in_map_iff in I as (? & X & _); discriminate X|injection I as <- <- <-; auto|discriminate I]. Qed.
Lemma part_uses n p k : Ptakes (part_t n) p k <-> p = 5 /\ k = n.
Proof.
  unfold Ptakes, part_t. split; [|intros [-> ->]; apply in_or_app; right; right; now left]. intros I. apply in_app_or in I as [I|[I|[I|[]]]]; [apply in_map_iff in I as (? & [= ->] & I); destruct (lift_takes _ _ _ _ I)|discriminate I|injection I as <- <-; auto].
Qed.
Lemma part_messages n b : PRun rp cl2 px (part_t n) b -> ~ Desync (part_deeds rp cl2 px (part_t n)).
Proof.
  intros R D. apply quiet_part. unfold part_deeds in D. pose proof (parts_low _ _ _ _ _ R) as Lo. pose proof (prun_shape _ _ _ (solid_std px) _ _ R) as Sh. rewrite part_conn in *. refine (proj1 (part_right _ _ _ _ _ Sh Lo _) D).
  intros a z f I. apply part_only in I as (-> & -> & ->). assert (X : existsb (fun x => let '(g, l, s) := x in (ri_at g =? 0) && (20 <=? stop g) && l && negb s) (gives_ broken) = true) by (vm_compute; reflexivity).
  apply existsb_exists in X as (((g & l) & s) & J & X). rewrite !andb_true_iff in X. destruct X as (((X1 & X2) & ->) & X3). apply Nat.eqb_eq in X1. apply Nat.leb_le in X2. exists g, s. repeat split; auto. intros _. now destruct s.
Qed.
(** Octet 5 is of what was made for request 0. *)
Lemma part_made n : exists q, Made_for (bare (part_t n)) tt 5 q /\ part_deeds rp cl2 px (part_t n) (Asked q 0).
Proof.
  assert (L : 5 < wrote_ broken) by (vm_compute; lia). destruct (nth_error (begun broken) 0) as [y|] eqn:Y; [|vm_compute in Y; discriminate Y]. destruct (idle_same (lift for0 broken)) as (Ec & El & Em). exists (true, qi_at y). split.
  - exists 5, 0, y. unfold Octet, Right. rewrite part_bare, Ec, El, Em. unfold lift. rewrite lifts_conn, (proj1 (lifts_labels _ _ _)), (proj2 (lifts_labels _ _ _)), nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) L). auto.
  - apply old_asked, asked1. rewrite part_conn. eauto.
Qed.
Theorem broken_told : (forall n, n < 2 -> (exists b, PRun rp cl2 px (part_t n) b) /\ pconn (part_t n) = broken) /\
  ~ Desync_on (part_side rp cl2 px (part_t 0)) /\ Desync_on (part_side rp cl2 px (part_t 1)) /\
  forall t b, RRun rp cl2 px t b -> conn t = broken -> (forall p n, ~ Takes t p n) /\ ~ Desync_on (pledge1 rp cl2 px t).
Proof.
  assert (So := solid_std px). split; [intros n L; split; [exact (part_run n L)|apply part_conn]|]. split; [|split].
  - destruct (part_run 0 ltac:(lia)) as (b & R). pose proof (part_fair _ _ _ So _ _ R) as F. rewrite (side_desync _ F). intros [D|(? & ? & ? & [] & _)]. unfold Acts_of in D. apply (acts_desync _ _ _ _ (f_plain _ F)) in D as [D|(x & p & n & T & H)]; [exact (part_messages _ _ R D)|].
    cbn [part_side s_takes s_for s_none s_deeds] in *. apply part_uses in T as [-> ->]. destruct x, (part_made 0) as (q & M & A). destruct H as [Z|(q' & j & M' & A' & Ne)]; [exact (f_not _ F tt 5 q M Z)|].
    apply Ne. pose proof (f_for _ F tt 5 q q' M M') as <-. exact (f_owner _ F _ _ _ A' A).
  - destruct (part_run 1 ltac:(lia)) as (b & R). pose proof (part_fair _ _ _ So _ _ R) as F. apply (side_desync _ F). left. unfold Acts_of. apply (acts_desync _ _ _ _ (f_plain _ F)). right.
    destruct (part_made 1) as (q & M & A). exists tt, 5, 1. split; [now apply part_uses|]. right. exists q, 0. repeat split; auto.
  - intros t b R E. assert (Nt : forall p n, ~ Takes t p n). { intros p n T. destruct (takes_ok _ _ _ _ _ _ _ R T) as ((i & a & z & f & s & I & _) & _). rewrite E in I. vm_compute in I. exact I. }
    split; [exact Nt|]. pose proof (fair1p _ _ _ So _ _ R) as F. rewrite (side_desync _ F). intros [D|(? & ? & ? & [] & _)]. unfold Acts_of in D. apply (acts_desync _ _ _ _ (f_plain _ F)) in D as [D|(x & p & n & T & _)]; [|exact (Nt _ _ T)].
    apply quiet_part. rewrite <- E. exact D.
Qed.
