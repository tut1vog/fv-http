(** * FS87 (file FactBack): the other two states, and where the account has
      another end than SD 2.2

    On the domain of [FactNgx] both sides are [Safe].  That [states_same] has
    something to say of the other two states is shown here, by an account
    that is read off an execution of HF ([acct]).  It is made from the other
    side, so it is no evidence that two sources agree; that is [FactConn] and
    [FactNgx].  It only shows that the premises of [states_same] can be met
    in each state.

    - [acct_seen]: [acct t] has the same facts as [t], if every response that
      was under way when the server closed is cut for the method of its
      request ([Cut_there]);
    - [viol_case], [pending_case]: [FSCandEx.head8] is [Viol] and [head8r] is
      [Pending], on both sides;
    - [closed_head]: without [Cut_there] the verdicts differ.  In [head8s]
      the server closes behind the header section of an answer to a HEAD that
      has a content.  An account of octets, ends and closing has it as given
      up, and that is a desync; SD 2.2 has it as whole for a HEAD, and is
      [Safe].  What is missing is one fact: whether what is written of it is
      whole for the method of the request.  On the domain of [FactNgx] that
      cannot be: there it is always cut ([FactConn.conn_cut]).

    No program is named.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require TRLinks TRShape TRPledge QABound HSDBound TRSafe TRRelay TRSpots TRUnits TRLinkHist.
From FvHttp Require Import Bytes Spec HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead TRBook TRHop TRMade1 TRShape FSEnd FSCand FSCandState HSDHead FSHead FSEndEx FSCandEx HSIdle HSRefuse.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
From IVPair Require Import ConnSide.
From IVWhole Require Import FactSame.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Module T := FvHttp.TRDesync.

(** What a server takes for a request lies in one. *)
Lemma taken_in cc sc t b a z v : XRun cc sc (TRMade1.conn t) b -> TRLinks.pledged_deeds (QARead.std sc) cc sc (TRMade1.conn t) (T.Got true a z v) -> In_request t a z v.
Proof.
  intros X [H|(a0 & n & B & X0)].
  - inversion H as [d _ H0| |]; subst. inversion H0 as [| |t1 t2 a0 k f Et I| | | | | | | | |]; subst. assert (X1 : exists b1, XRun cc sc t1 b1) by (pose proof X as X0; rewrite Et in X0; destruct (xrun_split _ _ _ _ _ X0) as (b1 & X1 & _); eauto). destruct X1 as (b1 & X1).
    destruct (HSDBound.run_boundary _ _ _ _ X1 _ _ _ I) as (y & Iy & <- & Lk & Ek). apply In_nth_error in Iy as (i & Y). exists i, y. split; [rewrite Et, TRSafe.begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y|]. split; [reflexivity|]. split; [lia|]. intros V. rewrite (Ek V). reflexivity.
  - injection X0 as -> ->. destruct B as (t1 & t2 & E1 & [[At Po] (t' & b' & R1 & Tk) _]). pose proof (QABound.solid_std sc) as So. pose proof (proj2 (QARead.run_std cc sc _ _) X) as Rs. rewrite E1 in Rs. destruct (TRSafe.whole_front _ _ _ _ _ _ Rs) as (b1 & R0).
    pose proof (TRSafe.sound _ _ _ (QABound.so_head _ So) _ _ R0) as S. destruct (TRSafe.sd_at _ _ S At) as (l & El). assert (J : In (bk_pos (book_of t1), 0, false) (bk_got (book_of t1))) by (rewrite El; apply in_elt).
    pose proof (TRSafe.sd_got _ _ S _ _ _ J) as Q. unfold TRSafe.in_reach in Q. cbn [fst snd] in Q. destruct (req_over _ _ _ So _ _ (bk_pos (book_of t1)) R0 ltac:(lia)) as (i & y & Y & L). rewrite Po in L.
    destruct (HSDBound.run_boundary _ _ _ _ (proj1 (QARead.run_std _ _ _ _) R1) _ _ _ Tk) as (y2 & Iy & A2 & _ & Ek). apply In_nth_error in Iy as (j & Y2).
    assert (Y1 : nth_error (begun (t1 ++ t')) i = Some y) by (rewrite TRSafe.begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y).
    pose proof (TRShape.run_shape _ _ _ _ _ So R1) as Sh. pose proof (TRShape.h_ask _ Sh _ _ Y2) as Ps. assert (i = j) as <- by (apply (TRShape.h_one _ Sh a0); [exists y|exists y2]; (split; [assumption|lia])). rewrite Y1 in Y2. injection Y2 as <-.
    exists i, y. split; [rewrite E1, TRSafe.begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y|]. split; [auto|]. specialize (Ek eq_refl). split; [lia|]. intros _. lia.
Qed.

Section ACCT.
Variables (u : conn) (cc : ccfg) (sc : scfg) (t : list rev1).
Local Abbreviation std := (QARead.std sc).
Local Abbreviation e := (TRMade1.conn t).
Local Abbreviation wr := (wrote_ e).
Definition acct (_ : nat) (f : cfact) : Prop := match f with
  | Put (Line w ToServer) i a z g fin => w = u /\ g = Complete /\ fin = true /\ exists y, nth_error (begun e) i = Some y /\ a = qi_at y /\ z = qi_at y + len (qi_text y)
  | Got (Line w ToServer) i a z g fin => w = u /\ fin = true /\ (exists y, nth_error (begun e) i = Some y /\ a = qi_at y) /\ ((z = a /\ g = SoFar) \/ exists v, TRLinks.pledged_deeds std cc sc e (T.Got true a z v) /\ g = if v then Complete else SoFar)
  | Put (Line w ToClient) i a z g fin => w = u /\ exists x s, nth_error (gives_ e) i = Some (x, fin, s) /\ a = ri_at x /\ (stop x <= wr /\ g = Complete /\ z = stop x \/ a < wr < stop x /\ g = SoFar /\ z = wr)
  | Got (Line w ToClient) i a z g fin => w = u /\ g = Complete /\ exists n s, nth_error (files_ e) i = Some (n, a, z, fin, s)
  | Answer w i j => w = u /\ exists x l s, nth_error (gives_ e) i = Some (x, l, s) /\ j = ri_group x
  | Paired w i j => w = u /\ exists a z f s, nth_error (files_ e) i = Some (j, a, z, f, s)
  | Written (Line w ToClient) n => w = u /\ n <= wr
  | Shuts (Line w ToClient) => w = u /\ In XsShut e
  | _ => False end.
Variable b : cconn * sconn.
Hypothesis R : RRun std cc sc t b.
Hypothesis Mt : Made_in_turn t.
Hypothesis Ut : forall p j, Takes t p j <-> Filed_as e p j.
Hypothesis Pf : forall x, In x (gives_ e) -> TRHop.Framed (fst (fst x)) /\ snd x = false.
Hypothesis Ps : forall x, In x (files_ e) -> snd x = false.
Local Abbreviation X := (proj1 (QARead.run_std cc sc _ _) (rrun_x _ _ _ _ _ R)).
Local Abbreviation shape := (TRShape.run_shape _ _ _ _ _ (QABound.solid_std sc) (rrun_x _ _ _ _ _ R)).
(** Each response under way at the close is cut for its request. *)
Definition Cut_there : Prop := forall g, In g (gens e) -> In XsShut e -> ri_at g < wr < stop g -> Is_cut by_request e g.
Lemma some_give g l s : In (g, l, s) (gives_ e) -> ri_at g < stop g. Proof. intros I. exact (TRShape.sh_some no_for TRMade1.no_none _ shape _ (gives_in _ _ _ _ I)). Qed.
Lemma a_put i g l s : nth_error (gives_ e) i = Some (g, l, s) -> ri_at g < wr -> exists z gr, acct 0 (Put (Line u ToClient) i (ri_at g) z gr l) /\ Nat.min (stop g) wr = z /\ (stop g <= wr -> gr = Complete) /\ (wr < stop g -> gr = SoFar).
Proof.
  intros N L. destruct (Nat.le_gt_cases (stop g) wr) as [Y|Y]; [exists (stop g), Complete|exists wr, SoFar]; (split; [split; [reflexivity|]; exists g, s; split; [exact N|]; split; [reflexivity|]; auto|]); repeat split; lia || auto.
Qed.
Lemma octet_there p : p < wr -> exists k, Octet t p k.
Proof. intros L. unfold Octet. destruct (nth_error (labels t) p) as [k|] eqn:N; [eauto|]. apply nth_error_None in N. rewrite (labels_len _ _ _ _ _ R) in N. lia. Qed.
Theorem acct_seen : Cut_there -> Seen22 std cc sc acct u t.
Proof.
  intros Ce. constructor.
  - intros i a z. cbn. split; [intros (_ & _ & _ & _ & Y); exact Y|intros Y; exists 0; auto].
  - intros a z v H. right. exact (taken_in _ _ _ _ _ _ _ X H).
  - intros a z v H. inversion H as [| |k i a0 z0 g fin G Lz|k i a0 z0 D| | | | | |]; subst; [|destruct D]. left. destruct G as (_ & _ & _ & [(-> & _)|(w & P & ->)]); [lia|]. destruct w; exact P.
  - intros g l s I L. apply In_nth_error in I as (i & N). destruct (a_put _ _ _ _ N L) as (z & gr & P & Ez & G1 & _). exists 0, i, z, gr, l. split; [exact P|]. split; [split; [reflexivity|lia]|]. split; [lia|]. split; [intros Y; split; [auto|lia]|auto].
  - intros k i a z g fin (_ & x & s & N & -> & H) L. exists x, fin, s. split; [exact (nth_error_In _ _ N)|]. split; [reflexivity|]. destruct H as [(A & -> & ->)|(A & -> & ->)]; repeat split; auto; try lia; discriminate.
  - intros n. cbn. split; [intros (_ & _ & L); exact L|intros L; exists 0; auto].
  - cbn. split; [intros (_ & _ & L); exact L|intros L; exists 0; auto].
  - intros g l s I Sh L. split; [exact (Ce _ (gives_in _ _ _ _ I) Sh L)|]. apply In_nth_error in I as (i & N). destruct (a_put _ _ _ _ N (proj1 L)) as (z & gr & P & Ez & _ & G2). rewrite (G2 (proj2 L)) in P. exists 0, i, z, SoFar, l. split; [split; [exact P|right; split; [split; [reflexivity|exact Sh]|auto]]|]. split; [split; [reflexivity|lia]|lia].
  - intros k i a n z g fin (((_ & x & s & N & -> & H) & B) & (_ & W) & L). left. destruct H as [(A & -> & ->)|(A & -> & ->)].
    + destruct B as [B|(_ & [B|B])]; [discriminate B|discriminate B|destruct B; split; [reflexivity|exact A]].
    + destruct B as [B|((_ & Sh) & _)]; [discriminate B|]. split; [exact Sh|]. exists x, fin, s. split; [exact (nth_error_In _ _ N)|]. split; [reflexivity|apply A].
  - intros a z f. split; [intros (k & i & _ & _ & n & s & N); exists n, s; exact (nth_error_In _ _ N)|]. intros (n & s & I). apply In_nth_error in I as (i & N). exists 0, i. split; [reflexivity|]. split; [reflexivity|eauto].
  - intros p n. rewrite Ut. split.
    + intros (a & z & f & s & I & L). apply In_nth_error in I as (i & N). exists 0, i, a, z, f. split; [split; [reflexivity|]; split; [reflexivity|eauto]|]. split; [exact L|]. split; [reflexivity|eauto 6].
    + intros (k & i & a & z & f & (_ & _ & n' & s & N) & L & (_ & a' & z' & f' & s' & N')). rewrite N in N'. injection N' as -> _ _ _ _. exists a, z, f, s. split; [exact (nth_error_In _ _ N)|exact L].
  - intros p j L. destruct (octet_there _ L) as (o & O). split.
    + intros (k & i & (a & z & g & fin & (_ & x & s & N & -> & H) & Lp) & (_ & x' & l' & s' & N' & ->)). rewrite N in N'. injection N' as <- _ _. exists o. split; [exact O|]. apply (Mt p o x O (gives_in _ _ _ _ (nth_error_In _ _ N))). destruct H as [(? & _ & ->)|(? & _ & ->)]; lia.
    + intros (o' & O' & Rt). destruct (TRShape.sh_at no_for _ shape p L) as (g & l & s & I & Lg). pose proof (Mt p o' g O' (gives_in _ _ _ _ I) Lg) as Rt'. unfold Right in Rt, Rt'. rewrite Rt in Rt'. injection Rt' as ->.
      apply In_nth_error in I as (i & N). destruct (a_put _ _ _ _ N ltac:(lia)) as (z & gr & P & Ez & _). exists 0, i. split; [exists (ri_at g), z, gr, l; split; [exact P|lia]|]. split; [reflexivity|eauto 6].
  - intros p j a L _. split; [intros (k & z & g & fin & (_ & _ & Y & _)); exact Y|]. intros Y. exists 0, a, SoFar, true. split; [reflexivity|]. split; [reflexivity|]. split; [exact Y|auto].
  - split.
    + intros p (k & O & N). assert (L : p < wr) by (rewrite <- (labels_len _ _ _ _ _ R); apply nth_error_Some; unfold Octet in O; congruence). destruct (TRShape.sh_at no_for _ shape p L) as (g & f & s & I & Lg). pose proof (Mt p k g O (gives_in _ _ _ _ I) Lg) as Rt. unfold Right in Rt. congruence.
    + intros p (k & i & (a & z & g & fin & (_ & x & s & N & _) & _) & Na). apply (Na (ri_group x)). split; [reflexivity|eauto].
  - intros g l s I. exact (Pf _ I).
  - intros n a z f s I. exact (Ps _ I).
  - intros (l & p & n & _ & (k & A & _)). exact A.
Qed.
Theorem acct_fair : Read_fair acct u t.
Proof. intros k i a z g f (_ & -> & _) _. now left. Qed.
Theorem acct_states : Cut_there -> (A_viol acct u <-> Viol std cc sc t) /\ (A_pending acct u <-> Pending std cc sc t) /\ (A_safe acct u <-> Safe std cc sc t).
Proof. intros Ce. exact (states_same _ _ _ _ _ _ (QABound.solid_std sc) b R (acct_seen Ce) acct_fair). Qed.
End ACCT.

(** ** The register of [TRLinkHist.enrich] is such a one *)
Lemma turn_from : forall gs a g p, Tiles a (map IRsp gs) -> In g gs -> ri_at g <= a + p < stop g -> nth p (flat_map (fun g => repeat (Some (ri_group g)) (len (ri_text g))) gs) None = Some (ri_group g).
Proof.
  induction gs as [|x gs IH]; intros a g p Ti I L; [destruct I|]. destruct Ti as (A & Ti). cbn [mi_at] in A. unfold mi_end in Ti. cbn [mi_at mi_text] in Ti. rewrite A in Ti. cbn [flat_map].
  assert (Lo : forall gs a, Tiles a (map IRsp gs) -> In g gs -> a <= ri_at g).
  { clear. induction gs as [|y gs IH]; intros a Ti I; [destruct I|]. destruct Ti as (A & Ti). unfold mi_end in Ti. cbn [mi_at mi_text] in *. destruct I as [->|I]; [lia|]. pose proof (IH _ Ti I). lia. }
  destruct I as [->|I].
  - unfold stop in L. rewrite app_nth1 by (rewrite repeat_length; lia). rewrite nth_repeat_lt by lia. reflexivity.
  - pose proof (Lo _ _ Ti I). rewrite app_nth2 by (rewrite repeat_length; lia). rewrite repeat_length. apply (IH (a + len (ri_text x))); [exact Ti|exact I|lia].
Qed.
Lemma told_turn cc sc t b : XRun cc sc t b -> Made_in_turn (told t).
Proof.
  intros X p k g O I L. unfold told in *. rewrite TRLinkHist.enrich_conn in I. destruct (TRLinkHist.enrich_octet _ _ _ _ O) as (-> & Lp). unfold Right. rewrite TRLinkHist.enrich_makes by exact Lp. f_equal.
  destruct (TRHop.gens_lie _ _ _ (QABound.solid_std sc) _ _ (proj2 (QARead.run_std _ _ _ _) X)) as (Ti & _). exact (turn_from _ 0 g p Ti I L).
Qed.
Lemma told_used t p j : Takes (told t) p j <-> Filed_as (TRMade1.conn (told t)) p j.
Proof. unfold told. rewrite TRLinkHist.enrich_conn. apply TRLinkHist.enrich_takes. Qed.

(** ** Three cases *)
Lemma one_framed t : gives_ t = [(g8, true, false)] -> forall x, In x (gives_ t) -> TRHop.Framed (fst (fst x)) /\ snd x = false.
Proof. intros -> x [<-|[]]. split; [exact g8_framed|reflexivity]. Qed.
Theorem viol_case u : A_viol (acct u cl_should origin_late (told head8)) u /\ Viol (QARead.std origin_late) cl_should origin_late (told head8).
Proof.
  assert (V : Viol (QARead.std origin_late) cl_should origin_late (told head8)) by (apply (heads_both _ _ _ head8); [now left|unfold told; apply TRLinkHist.enrich_conn]). split; [|exact V].
  destruct (run_register _ _ _ _ (TRLinkHist.in_turn head8) head8_xrun ltac:(vm_compute; reflexivity)) as (R & Ec).
  refine (proj2 (proj1 (acct_states u _ _ _ _ R (told_turn _ _ _ _ head8_xrun) (told_used head8) _ _ _)) V); change (TRMade1.conn (TRLinkHist.enrich (TRLinkHist.in_turn head8) head8)) with (TRMade1.conn (told head8)) in Ec; rewrite ?Ec.
  - apply one_framed. vm_compute. reflexivity.
  - intros x I. vm_compute in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I.
  - intros g I Sh L. exfalso. rewrite ?Ec in Sh. vm_compute in Sh. repeat (destruct Sh as [Sh|Sh]; [discriminate Sh|]). exact Sh.
Qed.
Theorem pending_case u : A_pending (acct u cl_should origin_late (told head8r)) u /\ Pending (QARead.std origin_late) cl_should origin_late (told head8r).
Proof.
  destruct head8r_state as ((b & R) & _ & _ & P & _). split; [|exact P]. assert (Ec : TRMade1.conn (told head8r) = head8r) by (unfold told; apply TRLinkHist.enrich_conn).
  pose proof (proj1 (QARead.run_std _ _ _ _) (rrun_x _ _ _ _ _ R)) as X. rewrite Ec in X.
  refine (proj2 (proj1 (proj2 (acct_states u _ _ _ _ R (told_turn _ _ _ _ X) (told_used head8r) _ _ _))) P); rewrite ?Ec.
  - apply one_framed. vm_compute. reflexivity.
  - intros x I. vm_compute in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I.
  - intros g I Sh L. exfalso. rewrite ?Ec in Sh. vm_compute in Sh. repeat (destruct Sh as [Sh|Sh]; [discriminate Sh|]). exact Sh.
Qed.
Theorem closed_head u : A_viol (acct u cl_should origin_late (told head8s)) u /\ Safe (QARead.std origin_late) cl_should origin_late (told head8s) /\ ~ Cut_there (told head8s).
Proof.
  destruct head8s_state as (_ & _ & S). assert (Ec : TRMade1.conn (told head8s) = head8s) by (unfold told; apply TRLinkHist.enrich_conn). split; [|split; [exact S|]].
  - unfold A_viol, TRRelay.Desync_on. rewrite (TRSpots.spots_desync _ _ _ _ (conn_plain (acct u cl_should origin_late (told head8s)) u)), TRUnits.desync_u_is. left. left. left. assert (W : wrote_ head8s = z8) by (vm_compute; reflexivity).
    assert (P : acct u cl_should origin_late (told head8s) 0 (Put (Line u ToClient) 0 0 z8 SoFar true)).
    { unfold acct. rewrite Ec, W. split; [reflexivity|]. exists g8, false. split; [vm_compute; reflexivity|]. split; [reflexivity|]. right. split; [split; apply Nat.ltb_lt; vm_compute; reflexivity|auto]. }
    assert (Wt : acct u cl_should origin_late (told head8s) 0 (Written (Line u ToClient) z8)) by (unfold acct; rewrite Ec, W; auto).
    assert (Sh : acct u cl_should origin_late (told head8s) 0 (Shuts (Line u ToClient))) by (unfold acct; rewrite Ec; split; [reflexivity|vm_compute; tauto]).
    assert (G : acct u cl_should origin_late (told head8s) 0 (Got (Line u ToClient) 0 0 z8 Complete true)) by (unfold acct; rewrite Ec; split; [reflexivity|]; split; [reflexivity|]; exists 0, false; vm_compute; reflexivity).
    assert (Lz : 0 < z8) by (apply Nat.ltb_lt; vm_compute; reflexivity).
    refine (T.DM_cut _ _ _ _ _ (CD_broken _ u 0 0 0 z8 SoFar true z8 (conj P (or_intror (conj Sh (or_introl eq_refl)))) Wt Lz (le_n _)) (CD_got _ u 0 0 0 z8 Complete true G Lz) _). exact Lz.
  - intros Ce. unfold Cut_there in Ce. rewrite Ec in Ce. apply (judge_once head8s g8); [exact head8s_whole|]. apply Ce; [vm_compute; now left|vm_compute; tauto|]. split; apply Nat.ltb_lt; vm_compute; reflexivity.
Qed.
