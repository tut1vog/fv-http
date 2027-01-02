(** * SK-Q7-E3 (file SKPartSide): a response that did not end, told to the
    side that takes parts

    [SKCutOne.cut1]: what an HTTP/1.1 client has in hand of a response that
    has not ended, and a cache may keep.  SD 2.3 is given a use only of a
    response that was read whole.  [TRPart1.part_side], which was there
    since SD 2.1, is given parts as well.

    - [cut_part]: what the client has in hand of such a response can be told
      to [part_side], it is a part of the response that is there, and its
      octets may be used then.  The server sent what it made, as SD 2.3 has
      it, and has not switched protocols;
    - [side_use]: with such parts alone, [part_side] has a desync exactly
      where the connection has one without them, or an octet was used for a
      request it was not made for. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRHop TRCommon TRGate TRDesync TRPledge TRShape TRUnits TRSpots TRRelay TRMade1 TRLinks TRStandard HSDWire HSDH1 HSDStraight HSDInterp TRPart1 TREnds TRBook TRSafe TRNumber TRAcross FSHead SKH1Ends SKCutOne.
From FvHttp Require HFGiven TRFound.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** Each part that was told of begins where a response does and reaches no
    further. *)
Definition Of_one (t : list tev) : Prop := Right_parts (pconn t) (In_part t).
Lemma of_one_more t e : Of_one t -> (forall a z f, e <> PPart a z f) -> Of_one (t ++ [e]).
Proof.
  intros O N a z f I. apply in_app_or in I as [I|[I|[]]]; [|now destruct (N a z f)]. destruct (O _ _ _ I) as (g & s & G & H).
  exists g, s. split; [|exact H]. rewrite pconn_app. unfold gives_. rewrite flat_map_app. apply in_or_app. now left.
Qed.

Section Told.
Variables (c : ccfg) (d : scfg).
Local Abbreviation PR := (PRun (std d) c d).

(** The server has not switched to another protocol. *)
Definition No_switch (t : list xev) : Prop := forall i gs, ~ In (XsSwitch i gs) t.
Lemma unmarked gs g l s : In (g, l, s) (marks false gs) -> s = false /\ (l = false -> exists u v, gs = u ++ g :: v /\ v <> []).
Proof.
  induction gs as [|h [|h' gs] IH]; [intros []|intros [[= <- <- <-]|[]]; now split|]. change (marks false (h :: h' :: gs)) with ((h, false, false) :: marks false (h' :: gs)).
  intros [[= <- <- <-]|I]; [split; [reflexivity|]; intros _; exists [], (h' :: gs); now split|]. destruct (IH I) as (E & K). split; [exact E|]. intros L. destruct (K L) as (u & v & -> & N). exists (h :: u), v. now split.
Qed.
Lemma final_mark r t b g l s : QARead.Run r c d t b -> No_switch t -> In (g, l, s) (gives_ t) -> interim (rsp_status (ri_rsp g)) = false -> l = true /\ s = false.
Proof.
  intros R N I F. unfold gives_ in I. apply in_flat_map in I as (e & I & J). pose proof I as I0. apply in_split in I as (t1 & t2 & ->). destruct (run_at _ _ _ _ _ _ _ R) as ([k v] & b1 & R0 & (O & _)). unfold Asks, SAsks in O.
  destruct e; try contradiction J; cbn [server_ev asks SOccurs fst snd ev_gives] in O, J.
  - destruct O as ((_ & _ & a & k0 & _ & Rp & _) & _). destruct (unmarked _ _ _ _ J) as (-> & K). split; [|reflexivity]. destruct l; [reflexivity|]. destruct (K eq_refl) as (u & w & -> & Nw).
    apply TRNumber.replied_last in Rp as (l' & r0 & E & _ & Al). unfold news in E. destruct (exists_last Nw) as (w' & z & ->). rewrite map_app in E. cbn [map] in E. rewrite map_app in E. cbn [map] in E. rewrite app_comm_cons, !app_assoc in E. apply app_inj_tail in E as [E _].
    rewrite Forall_forall in Al. rewrite <- E in Al. rewrite (Al (ri_rsp g)) in F; [discriminate F|]. rewrite !in_app_iff. cbn. tauto.
  - destruct (N _ _ I0).
  - destruct J as [[= -> <- <-]|[]]. rewrite F. now split.
Qed.

(** ** What is in hand of a response that did not end can be told *)
Theorem cut_part t b i m a : PR t b -> Of_one t -> H1sent (pconn t) -> Straight_ (pconn t) -> No_switch (pconn t) -> cut1 (bare t) i m a ->
  let k := fst b in let t' := t ++ [PPart (kpos k) (kpos k + len (c_in k)) true] in
  PR t' b /\ Of_one t' /\ pconn t' = pconn t /\ forall p n, hand1 (bare t) i tt p -> Begun1 n (pconn t) -> PR (t' ++ [PEv (RTake p n)]) b /\ Of_one (t' ++ [PEv (RTake p n)]).
Proof.
  intros R O Hs St Ns (q & mi & st & rs & fs & dd & Ei & Q & P & Le & U & _). pose proof (proj1 (run_std c d _ _) (prun_x _ _ _ _ _ R)) as X. pose proof (xrun_state _ _ _ _ X) as Eb.
  unfold at_client, pconn in *. rewrite <- Eb in *. destruct b as [k s]. cbn [fst] in *. subst i. destruct (in_hand _ _ _ _ _ _ _ _ X Hs St Q P U) as (g & y & Ig & _ & Ag & Et).
  assert (Ne : 0 < len (c_in k)) by (apply TRFound.part_some in P; destruct (c_in k); [now destruct P|cbn; lia]).
  cbn zeta. set (t' := t ++ _). assert (Ec : conn (bare t') = conn (bare t)) by (unfold t'; rewrite bare_app; cbn; now rewrite app_nil_r).
  assert (R' : PR t' (k, s)) by (apply PR_part; [exact R|reflexivity|cbn [fst]; unfold kpos; pose proof (proj2 (in_kept _ _ _ _ _ (proj2 (run_std c d _ _) X))) as L; cbn [fst] in L; lia]).
  assert (O' : Of_one t').
  { intros a0 z0 f0 I. unfold pconn. rewrite Ec. apply in_app_or in I as [I|[I|[]]]; [exact (O _ _ _ I)|]. injection I as <- <- <-.
    pose proof Ig as Ig0. rewrite <- gives_gens in Ig. apply in_map_iff in Ig as (((g' & l) & s') & E & J). cbn in E. subst g'.
    assert (F : rsp_status (ri_rsp g) = st).
    { destruct (made_rhead c d _ _ _ _ X Ig0) as (mi' & x & _ & H). apply (RHead_mono rstrict rlenient (rprofile_le_lenient _)) in H. apply (HFGiven.rsp_part_more _ _ _ _ y) in P. rewrite <- Et in P. destruct P as (x1 & H1 & _). destruct (HFGiven.rhead_one _ _ _ _ _ _ _ _ _ _ _ H1 H) as (_ & E & _). now symmetry. }
    destruct (final_mark _ _ _ _ _ _ (prun_x _ _ _ _ _ R) Ns J) as (-> & ->); [rewrite F; unfold interim; destruct (Nat.ltb_spec st 200); [lia|now rewrite andb_false_r]|].
    exists g, false. split; [exact J|]. split; [exact Ag|]. split; [unfold stop; rewrite Ag, Et, length_app; lia|reflexivity]. }
  split; [exact R'|]. split; [exact O'|]. split; [exact Ec|]. intros p n (_ & L) B. unfold at_client, pconn in L. rewrite <- Eb in L. cbn [fst] in L. split.
  - apply PR_take; [exact R'| |unfold pconn; rewrite Ec; exact B]. right. eexists _, _, _. split; [apply in_or_app; right; now left|lia].
  - apply of_one_more; [exact O'|discriminate].
Qed.
End Told.

(** ** And what [part_side] says of it *)
Section Use.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Theorem side_use t b : PRun r cc sc t b -> Of_one t ->
  (Desync_on (part_side r cc sc t) <-> Desync (pledged_deeds r cc sc (pconn t)) \/
    exists p n, Ptakes t p n /\ (Made_none (bare t) tt p \/ exists q j, Made_for (bare t) tt p q /\ pledged_deeds r cc sc (pconn t) (Asked q j) /\ j <> n)).
Proof.
  intros R O. pose proof (part_fair _ _ _ So _ _ R) as F. pose proof (part_right no_for no_none (pconn t) (Bound_in r cc sc (pconn t)) (In_part t) (prun_shape _ _ _ So _ _ R) (parts_low _ _ _ _ _ R) O) as E.
  change (Desync (part_deeds r cc sc t) <-> Desync (pledged_deeds r cc sc (pconn t))) in E. rewrite (side_desync _ F). unfold Acts_of. rewrite (acts_desync _ _ _ _ (f_plain _ F)). cbn [part_side s_takes s_for s_none s_deeds] in *. unfold Strays. rewrite E. split.
  - intros [[D|([] & p & n & T & [N|(q & j & M & A & Ne)])]|(? & ? & ? & [] & _)]; [now left|right; eauto|]. right. exists p, n. split; [exact T|]. right. exists q, j. split; [exact M|]. split; [now apply old_asked in A|exact Ne].
  - intros [D|(p & n & T & H)]; [now left; left|]. left. right. exists tt, p, n. split; [exact T|]. destruct H as [N|(q & j & M & A & Ne)]; [now left|]. right. exists q, j. split; [exact M|]. split; [now apply old_asked|exact Ne].
Qed.
End Use.
