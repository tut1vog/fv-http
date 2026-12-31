(** * IV1317, IV1318 (file PartFull): the same, with what was read in part

    [TRPart1.part_side] is an interface beside [TRLinks.pledge1]: [PRun] has
    what [RRun] has, and an event for a client that takes the first part of a
    response.  With it nothing of the responses is left out:

    - [Full_seen F c t t0]: [t0] is as in [PartSeen], and [t] has besides each
      part that the client of the account holds, and each use of an octet,
      also of a response that never ends;
    - [full_quiet] (IV1317): if the account is [Lined] and [Firm], then
      [part_side] finds no desync in [t];
    - [full_spoken] (IV1318): for texts that fit there is such a [t], also if
      the client has the next response as far as [z].

    What the account has and [t] has not is that a request was read in part
    and its end is not known.  [TRPart1] is not a part of the SD 2.1 that is
    frozen, and has not been reviewed.

    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require TRCommon TRDesync TRUnits TRSpots TRRelay TRLinks TRMade1 TRHop TRShape TRPart1 HFXRun QARead QABound HFServerConn HFClientConn HFContext.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
From IVDelta Require Import DeltaPath DeltaSerial.
From IVPair Require Import PairLined ConnSide PledgeSame OneConn PartRun PartSeen.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Module V := FvHttp.TRPart1.
Import FvHttp.Bytes FvHttp.Spec.

Section FULL.
Variables (r : FvHttp.QARead.rule) (cc : FvHttp.HFClientConn.ccfg) (sc : FvHttp.HFServerConn.scfg).
Variables (F : nat -> cfact -> Prop) (c : conn) (t : list V.tev) (t0 : list M.rev1).
Local Abbreviation back := (Line c ToClient).
Record Full_seen : Prop := mkFullSeen {
  fu_same : M.conn t0 = V.pconn t /\ M.labels t0 = M.labels (V.bare t) /\ M.makes t0 = M.makes (V.bare t);
  fu_seen : Part_seen r cc sc F c t0;
  fu_part : forall a z f, V.In_part t a z f -> exists k i g, F k (Got back i a z g f);
  fu_all : forall k i a z g f, F k (Got back i a z g f) -> a < z -> exists z', z <= z' /\ (V.In_part t a z' f \/ exists n s, In (n, a, z', f, s) (Hp.files_ (V.pconn t)));
  fu_used : forall p n, V.Ptakes t p n <-> Used_c F c tt p n }.
Hypothesis So : FvHttp.QABound.Solid r.
Variables (b b0 : FvHttp.HFClientConn.cconn * FvHttp.HFServerConn.sconn).
Hypotheses (R : V.PRun r cc sc t b) (R0 : M.RRun r cc sc t0 b0).
Hypothesis Q : Full_seen.
Hypotheses (L : Lined F) (W : Firm F c).
Lemma made_t p q : M.Made_for (V.bare t) tt p q <-> M.Made_for t0 tt p q.
Proof. destruct (fu_same Q) as (Ec & El & Em). unfold M.Made_for, M.Octet, M.Right. rewrite Ec, El, Em. reflexivity. Qed.
Lemma parts_right : V.Right_parts (V.pconn t) (V.In_part t).
Proof.
  intros a z f I. destruct (fu_part Q _ _ _ I) as (k & i & g & G). destruct (li_got F L _ _ _ _ _ _ _ G) as [(X0 & _)|(z' & g' & P & Le & Wr & _)]; [discriminate X0|]. pose proof (V.parts_low r cc sc t b R _ _ _ I) as (Lz & _). assert (Lw : z <= Hp.wrote_ (M.conn t0)) by (apply (ps_wrote _ _ _ _ _ _ (fu_seen Q)); eauto). destruct (ps_put _ _ _ _ _ _ (fu_seen Q) _ _ _ _ _ _ P ltac:(lia)) as (x & s & Ix & -> & Lx & _).
  pose proof (proj2 (ps_framed _ _ _ _ _ _ (fu_seen Q) _ _ _ Ix)) as Es. rewrite (proj1 (fu_same Q)) in Ix. exists x, s. repeat split; auto; lia.
Qed.
(** IV1317 *)
Theorem full_quiet : ~ TRRelay.Desync_on (V.part_side r cc sc t).
Proof.
  pose proof (part_quiet r cc sc F c t0 So b0 R0 (fu_seen Q) L W) as N0. pose proof (V.part_fair r cc sc So t b R) as Fa. intros D. unfold TRRelay.Desync_on in D. rewrite (TRSpots.spots_desync _ _ _ _ (TRRelay.f_plain _ Fa)), TRUnits.desync_u_is in D. destruct D as [[D|(l & p & n & X & _)]|D].
  - apply N0. unfold TRRelay.Desync_on. rewrite (TRSpots.spots_desync _ _ _ _ (b_all r cc sc t0)), TRUnits.desync_u_is. left. left.
    apply (V.part_right M.no_for M.no_none _ _ _ (V.prun_shape r cc sc So t b R) (V.parts_low r cc sc t b R) parts_right) in D. cbn [TRLinks.pledge1 TRRelay.s_deeds]. unfold TRLinks.pledged_deeds. rewrite (proj1 (fu_same Q)). exact D.
  - destruct l; exact X.
  - destruct D as (x & p & n & U & D). destruct x. cbn in U. apply (fu_used Q) in U. destruct D as [(k & O & N)|(q & j & Md & As & Ne)].
    + apply (ps_none _ _ _ _ _ _ (fu_seen Q) p). exists k. unfold M.Octet in *. destruct (fu_same Q) as (_ & -> & ->). auto.
    + cbn in Md, As. apply made_t in Md. refine (Ne (used_made r cc sc F c t0 So b0 R0 (fu_seen Q) L p n q j U Md _)). destruct (fu_same Q) as (Ec & _). inversion As as [d D0 E1| |]; subst. unfold TRLinks.pledged_deeds. rewrite Ec. exact D0.
Qed.
End FULL.

(** ** The execution *)
Definition held (pa : option (nat * bool)) (far : nat) : nat := match pa with Some (z, _) => z | None => far end.
Definition part_ev (far : nat) (pa : option (nat * bool)) : list V.tev := match pa with Some (z, f) => [V.PPart far z f] | None => [] end.
Definition part_uses (src : nat -> option nat) (l : list nat) : list V.tev := map V.PEv (uses src l).
Lemma uses_only src l : Forall (fun e => V.uses e = true) (uses src l).
Proof. unfold uses. induction l as [|p l IH]; [constructor|]. cbn. apply Forall_app. split; [destruct (src p); repeat constructor|exact IH]. Qed.
Lemma idle_uses src l : V.idle (uses src l) = [].
Proof. induction (uses_only src l) as [|e w U _ IH]; [reflexivity|]. cbn. now rewrite U. Qed.
Record Shown_full (ql : list (request * bytes)) (n : nat) (ll : list (list item)) (v : bytes) (m : nat) (sh : bool) (pa : option (nat * bool)) (t1 t2 : list M.rev1) (t : list V.tev) : Prop := {
  sf_old : Shown_part ql n ll v m sh t1 t2;
  sf_at : t = map V.PEv t1 ++ map V.PEv t2 ++ part_ev (read_far ll m) pa ++ part_uses (src_ ll) (seq (read_far ll m) (held pa (read_far ll m) - read_far ll m)) }.
Section SHOWN.
Variables (ql : list (request * bytes)) (n : nat) (ll : list (list item)) (v : bytes) (m : nat) (sh : bool) (pa : option (nat * bool)) (t1 t2 : list M.rev1) (t : list V.tev).
Hypothesis S : Shown_full ql n ll v m sh pa t1 t2 t.
Hypothesis Ok : match pa with Some (z, _) => read_far ll m < z | None => True end.
Lemma full_bare : V.bare t = V.idle (t1 ++ t2).
Proof. rewrite (sf_at _ _ _ _ _ _ _ _ _ _ S), !V.bare_app, !V.bare_old, V.idle_app. unfold part_uses. rewrite V.bare_old, idle_uses. destruct pa as [[z f]|]; cbn; now rewrite !app_nil_r. Qed.
Lemma full_same : M.conn (t1 ++ t2) = V.pconn t /\ M.labels (t1 ++ t2) = M.labels (V.bare t) /\ M.makes (t1 ++ t2) = M.makes (V.bare t).
Proof. unfold V.pconn. rewrite full_bare. destruct (V.idle_same (t1 ++ t2)) as (-> & -> & ->). auto. Qed.
Lemma full_part a z f : V.In_part t a z f <-> pa = Some (z, f) /\ a = read_far ll m.
Proof.
  unfold V.In_part. rewrite (sf_at _ _ _ _ _ _ _ _ _ _ S), !in_app_iff. unfold part_uses. rewrite !in_map_iff. destruct pa as [[z0 f0]|]; cbn [part_ev In].
  - split; [intros [(x & X & _)|[(x & X & _)|[[X|[]]|(x & X & _)]]]; try discriminate X; injection X as <- <- <-; auto|intros ([= -> ->] & ->); auto].
  - split; [intros [(x & X & _)|[(x & X & _)|[[]|(x & X & _)]]]; discriminate X|intros (X & _); discriminate X].
Qed.
Lemma full_used p j : V.Ptakes t p j <-> p < held pa (read_far ll m) /\ src_ ll p = Some j.
Proof.
  assert (I : forall w, In (V.PEv (M.RTake p j)) (map V.PEv w) <-> In (M.RTake p j) w) by (intros w; rewrite in_map_iff; split; [intros (x & [= ->] & X); exact X|eauto]).
  unfold V.Ptakes. rewrite (sf_at _ _ _ _ _ _ _ _ _ _ S), !in_app_iff. unfold part_uses. rewrite !I, uses_in, in_seq. pose proof (sp_used _ _ _ _ _ _ _ _ (sf_old _ _ _ _ _ _ _ _ _ _ S) p j) as U. unfold M.Takes in U. rewrite in_app_iff in U.
  assert (P : ~ In (V.PEv (M.RTake p j)) (part_ev (read_far ll m) pa)) by (destruct pa as [[z f]|]; cbn; [intros [X|[]]; discriminate X|auto]).
  destruct pa as [[z f]|]; cbn [held] in *; [|split; [intros [H|[H|[H|H]]]; try tauto; lia|tauto]]. split; [intros [H|[H|[H|(H & E0)]]]; [| |tauto|split; [lia|exact E0]]|].
  - destruct (proj1 U ltac:(auto)); split; [lia|assumption].
  - destruct (proj1 U ltac:(auto)); split; [lia|assumption].
  - intros (Lp & E0). destruct (Nat.lt_ge_cases p (read_far ll m)) as [B|B]; [destruct (proj2 U (conj B E0)); auto|]. right. right. right. split; [lia|exact E0].
Qed.
End SHOWN.
(** IV1318 *)
Theorem full_spoken c d ql n ll v m sh pa : FvHttp.HFClientConn.c_persist c = true -> FvHttp.HFServerConn.k_persist d = true -> FvHttp.HFServerConn.k_lv d = FvHttp.HFContext.Must -> Partly (FvHttp.HFServerConn.k_proxy d) ql n ll v m ->
  match pa with Some (z, _) => read_far ll m < z <= len (text_ ll v) | None => True end ->
  exists t1 t2 t b, M.RRun (FvHttp.QARead.std d) c d (t1 ++ t2) b /\ V.PRun (FvHttp.QARead.std d) c d t b /\ Shown_full ql n ll v m sh pa t1 t2 t.
Proof.
  intros Pc Pd Lv P Ok. destruct (part_spoken c d ql n ll v m sh Pc Pd Lv P) as (t1 & t2 & b & R & Sh & Ka & Kp). exists t1, t2. eexists. exists b. split; [exact R|]. split; [|split; [exact Sh|reflexivity]].
  pose proof (V.old_run _ _ _ _ _ R) as R1. rewrite map_app in R1. rewrite app_assoc. set (t0 := map V.PEv t1 ++ map V.PEv t2) in *. destruct pa as [[z f]|]; cbn [part_ev held]; [|rewrite Nat.sub_diag; cbn; rewrite app_nil_r; exact R1].
  assert (R2 : V.PRun (FvHttp.QARead.std d) c d (t0 ++ [V.PPart (read_far ll m) z f]) b) by (apply V.PR_part; [exact R1|symmetry; exact Kp|rewrite Ka; exact Ok]). rewrite app_assoc. set (t3 := t0 ++ _) in *.
  assert (Bg : forall j, (exists p, src_ ll p = Some j) -> M.Begun1 j (V.pconn t3)).
  { intros j (p & E0). destruct (lab_at _ _ 0 _ _ E0) as (g & I & Eg & _). destruct (gins_in _ _ _ _ I) as (l & _ & N & _). rewrite Nat.sub_0_r, Eg in N. pose proof (said_fewer _ _ _ (proj2 (pt_said _ _ _ _ _ _ P))) as Lq. assert (Lj : j < len ll) by (apply nth_error_Some; congruence).
    unfold t3, t0. rewrite V.pconn_app. unfold V.pconn at 1. rewrite <- map_app, V.bare_old, (proj1 (V.idle_same _)), M.conn_app. apply M.begun1_more. unfold M.Begun1. rewrite (tp_begun _ _ _ _ _ _ _ _ (sp_told _ _ _ _ _ _ _ _ Sh)), qins_len. lia. }
  assert (G : forall k, k <= z - read_far ll m -> V.PRun (FvHttp.QARead.std d) c d (t3 ++ part_uses (src_ ll) (seq (read_far ll m) k)) b); [|exact (G _ (le_n _))].
  induction k as [|k IH]; intros Lk; [cbn; rewrite app_nil_r; exact R2|]. specialize (IH ltac:(lia)). rewrite seq_S. unfold part_uses, uses in *. rewrite flat_map_app, map_app, app_assoc. cbn [flat_map]. rewrite app_nil_r. destruct (src_ ll (read_far ll m + k)) as [j|] eqn:E0; [|cbn; rewrite app_nil_r; exact IH].
  cbn [map]. apply V.PR_take; [exact IH| |].
  - apply V.has_more. right. exists (read_far ll m), z, f. split; [apply in_or_app; right; left; reflexivity|lia].
  - rewrite V.pconn_app. apply M.begun1_more. apply Bg. eauto.
Qed.
