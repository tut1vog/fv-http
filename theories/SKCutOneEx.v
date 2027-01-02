(** * SK-Q7-E3-C2 (file SKCutOneEx): beginnings over HTTP/1.1 (T133, T134)

    A GET; the server writes a 200 with Content-Length 2, and all but the last
    octet of it comes ([hold1]).

    - [cut_turned]: the response was made for the request.  The client has a
      beginning ([SKCutOne.cut1]), a cache can put it down as such, and every
      condition of [SKCutLink.cut_own] holds.  When the connection is then
      lost, it is given up ([lost_up]);
    - [cut_unturned]: the same octets, made for no request.  The record is
      [Trusted_of] all the same: in SD 2.3 nobody uses the octets of a
      response that is not there to its end, so its verdict says nothing of
      them.  That is why [SKCutLink.Turned] is asked for over HTTP/1.1.

    These are executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXInst HFXPairEx HFXOctets QARead QABound TRCommon TRTalk TRMade1 TRNumber HSDInterp HSDH1 HSLimit HSRefuse HSIdle HSDZero HSDHead FSHead FSLocal FSInterp FSOrder FSApart FSCandSide FSCandState SKH1Ends SKH1Duty FS23Nine FS23Trust.
From FvHttp Require TRLinks HFContext FSH3Entry TRLinkHist RefStream SKReuseEx SKCacheLinkEx SKCacheRun SKReuse SKPart SKPartRun SKPartLink SKCut.
From FvHttp Require Import SKReuse SKCacheLink SKCacheOneEx SKCutOne SKCutLink.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := TRMade1.conn.
Local Abbreviation mkResp := HFContext.mkResp.
Local Abbreviation rule_ := (std origin2).
Local Abbreviation all1 := (fun _ : unit => Http1).
Local Abbreviation alone := (fun (_ : unit) (_ _ : nat) => False).

(** ** The connection *)
Definition some_ : bytes := firstn (len t200 - 1) t200.
Definition hold_moves : list xev := ask_1 ++ [XsWrite t200; XcArrive some_].
Ltac yes3 := first [reflexivity | discriminate | left; reflexivity | exact fine_a | exact text_200 | intros z; exact (reads_it _ _ _ z text_200)
  | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Lemma hold_run : exists b, XRun cl2 origin2 hold_moves b.
Proof.
  assert (R : XRun cl2 origin2 [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  unfold hold_moves, ask_1. cbn [app].
  go1 (XcStart 0 qa ga 0). go1 (XcWrite ga). go1 (XsArrive ga). go1 (XsTake 0 (HFSeq.Took qa) 0 (len ga) Reading false). go1 (XsAnswer 0 [one_a] false). go1 (XsWrite t200). go1 (XcArrive some_).
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma hold_base : Base LShould cl2 origin2 hold_moves.
Proof. pose proof (closed_run _ _ _ hold_run) as X. apply base_of; try exact I; [exact X|reflexivity|]. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|[|i]]]; discriminate. Qed.
Theorem hold_conf Ls Lc si ci : Conf Ls Lc si ci cl2 origin2 hold_moves.
Proof.
  destruct si as [z h]. pose proof (local_of _ _ _ (closed_run _ _ _ hold_run)) as S. apply bare_conf; [exact hold_base| | |].
  - apply (no_idle _ _ _ S). intros j f a e md b I0. cbn in I0. repeat destruct I0 as [I0|I0]; try discriminate I0; exact I0.
  - apply bare_of; [|exact (take_once _ _ S)]. intros g Ig. unfold hold_moves, ask_1, gens in Ig. cbn [sevs filter server_ev flat_map ev_gens app] in Ig. destruct Ig as [<-|[]]; right.
    exists qa, [XsArrive ga], 0, (len ga), Reading, false. eexists. reflexivity.
  - destruct ci; [intros n e _; exact I|]. refine (proj1 (crule_part Strict hold_moves) _). unfold ClientStrict. vm_compute. repeat apply Forall_cons; try apply Forall_nil; intros (i & r & a & z' & m & E & _); discriminate E.
Qed.

(** ** The record, by what the response was made for *)
Definition hold1 (src : option nat) : list rev1 := map ROf ask_1 ++ map (fun _ => RMake src) (seq 0 (len t200)) ++ [RWrite t200 (seq 0 (len t200)); ROf (XcArrive some_)].
Lemma hold1_conn src : conn (hold1 src) = hold_moves. Proof. destruct src; vm_compute; reflexivity. Qed.
Theorem hold1_run src : src = Some 0 \/ src = None -> exists b, RRun rule_ cl2 origin2 (hold1 src) b.
Proof.
  intros Sr. destruct hold_run as (b & R). exists b. apply TRLinkHist.told_run; [|rewrite hold1_conn; exact (proj2 (run_std _ _ _ _) R)]. unfold hold1.
  change [RWrite t200 (seq 0 (len t200)); ROf (XcArrive some_)] with ([RWrite t200 (seq 0 (len t200))] ++ map ROf [XcArrive some_]). rewrite !app_assoc. apply told_ofs; [|reflexivity]. apply told_write; [|destruct Sr as [->| ->]; apply Nat.leb_le; vm_compute; reflexivity].
  apply (TRLinkHist.told_makes _ (fun _ => src)); [apply (told_ofs []); [constructor|reflexivity]|]. intros p j _ E. destruct Sr as [->| ->]; [injection E as <-; apply Nat.ltb_lt; vm_compute; reflexivity|discriminate E].
Qed.
Theorem hold1_trusted src : src = Some 0 \/ src = None -> Trusted_of rule_ cl2 origin2 Http1 (hold1 src).
Proof.
  intros Sr. destruct (hold1_run src Sr) as (b & R). destruct (conf_fine LMust LMust (mkS WSend HSent) CFiles cl2 origin2 hold_moves eq_refl) as (W & _ & _); [vm_compute; reflexivity|apply hold_conf|].
  split; [|exact I]. split.
  - intros V. apply (viol_is cl2 origin2 _ _ R) in V; [|rewrite hold1_conn; exact W]. revert V. apply all_right. destruct Sr as [->| ->]; vm_compute; reflexivity.
  - change (~ FSCandState.Unsettled (conn (hold1 src))). rewrite hold1_conn. apply settled_full. intros g Ig. vm_compute in Ig. destruct Ig as [<-|[]]. apply Nat.leb_le. vm_compute. reflexivity.
Qed.

(** ** What the client has *)
Definition ans_h : HFContext.resp := mkResp 200 (rsp_fields r200) (B "h").
Lemma some_part : RspPart (B "GET") some_ (1, 200, B "OK", rsp_fields r200) (B "h").
Proof.
  assert (A : rhead_exec rlenient (S (len some_)) some_ = Ok (((1, 1), 200, B "OK"), rsp_fields r200) (B "h")) by (vm_compute; reflexivity).
  apply rhead_exec_sound in A. exists (B "h"). split; [exact A|].
  destruct (framing_exec (rp_base rlenient) 1 (rsp_fields r200) (B "h")) as [[[b tr] f] r| | |] eqn:F; [|vm_compute in F; discriminate F..].
  pose proof (framing_exec_sound _ _ _ _ _ _ _ _ F) as (_ & _ & _ & K). split; [unfold RspFramed; eauto 6|]. apply RefStream.available_ok. vm_compute. reflexivity.
Qed.
Lemma some_open : Unended (B "GET") some_.
Proof.
  intros u z r h E O. pose proof (proj2 (O false) z) as O1. rewrite <- E in O1. destruct (resp_exec_complete rlenient false (B "GET") some_ r z h O1 (S (len some_)) (Nat.lt_succ_diag_r _)) as (r' & c' & X & _). vm_compute in X. discriminate X.
Qed.
Lemma hold_cut src m : cut1 (hold1 src) 0 m ans_h.
Proof.
  exists qa, 1, 200, (B "OK"), (rsp_fields r200), (B "h"). assert (A : at_client (hold1 src) = fst (HFXRun.replay hold_moves)) by (unfold at_client; now rewrite hold1_conn). rewrite A. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  replace (c_in (fst (HFXRun.replay hold_moves))) with some_ by (vm_compute; reflexivity). split; [exact some_part|]. split; [lia|]. split; [exact some_open|reflexivity].
Qed.
(** Before the last event the client has nothing in hand. *)
Lemma hold_last src a b i m r : src = Some 0 \/ src = None -> hold1 src = a ++ b -> cut1 a i m r -> b = [] /\ i = 0.
Proof.
  intros Sr E (q & mi & st & rs & fs & d & -> & Q & P & _). pose proof (TRFound.part_some _ _ _ _ P) as Ne. destruct b as [|e b].
  - split; [reflexivity|]. rewrite app_nil_r in E. subst a. destruct Sr as [->| ->]; vm_compute; reflexivity.
  - exfalso. apply Ne. assert (F : forallb (fun n => match c_in (at_client (firstn n (hold1 src))) with [] => true | _ => false end) (seq 0 (len (hold1 src))) = true) by (destruct Sr as [->| ->]; vm_compute; reflexivity).
    assert (L : In (len a) (seq 0 (len (hold1 src)))) by (apply in_seq; rewrite E, length_app; cbn; lia). apply (proj1 (forallb_forall _ _) F) in L. cbv beta in L. rewrite E, firstn_app, firstn_all, Nat.sub_diag in L. cbn [firstn] in L. rewrite app_nil_r in L. destruct (c_in (at_client a)); [reflexivity|discriminate L].
Qed.
Local Abbreviation Seen_ src := (Seen_at rule_ cl2 origin2 FSH3Entry.base3 unit all1 (fun _ => http_) (fun _ => hold1 src) (fun _ _ => 6) alone).
Definition ex_h := Exch ask1_a ans_h 5 10.
Lemma hold_seen src : src = Some 0 \/ src = None -> Seen_ src (tt, 0) ex_h false.
Proof.
  intros Sr. exists (hold1 src), []. split; [symmetry; apply app_nil_r|]. split; [|split; [left; auto|intros j []]]. split; [|split; [exact (hold_cut src _)|split; [|split; [intros; cbn; lia|cbn; lia]]]].
  - exists (mkQinst 0 qa ga 0). cbn [snd]. change (nth_error (begun (conn (hold1 src))) 0 = Some (mkQinst 0 qa ga 0) /\ x_ask ex_h = ask1 http_ (qi_req (mkQinst 0 qa ga 0))). rewrite hold1_conn. split; vm_compute; reflexivity.
  - exists tt, 0. change (hand1 (hold1 src) 0 tt 0). unfold hand1, at_client. rewrite hold1_conn. split; [vm_compute; reflexivity|]. split; [apply Nat.leb_le|apply Nat.ltb_lt]; vm_compute; reflexivity.
Qed.
Lemma hold_whole src x ex : ~ Seen_ src x ex true.
Proof.
  intros (a & b & E & (_ & (w & u & z & m & I & _) & _) & _). change (hold1 src = a ++ b) in E. change (In (XcRead (snd x) w u z true m) (conn a)) in I. assert (J : In (XcRead (snd x) w u z true m) (conn (hold1 src))) by (rewrite E, conn_app; apply in_or_app; now left).
  rewrite hold1_conn in J. vm_compute in J. repeat (destruct J as [J|J]; [discriminate J|]). destruct J.
Qed.

(** ** Rightly *)
Lemma hold_owned p : p < len some_ -> exists k t0, SKCacheLink.Oct (reads1_cut rule_ cl2 origin2 http_) (hold1 (Some 0)) tt p k /\ SKCacheLink.Mk (reads1_cut rule_ cl2 origin2 http_) (hold1 (Some 0)) k 0 t0 /\ (SKCacheLink.Asks_ (reads1_cut rule_ cl2 origin2 http_) 0 -> SKCacheLink.Beg (reads1_cut rule_ cl2 origin2 http_) t0 0).
Proof.
  intros L. destruct (hold1_run (Some 0) (or_introl eq_refl)) as (b & R).
  assert (F : forallb (fun p => match nth_error (labels (hold1 (Some 0))) p with Some k => match nth_error (makes (hold1 (Some 0))) k with Some (Some 0) => true | _ => false end | None => false end) (seq 0 (len some_)) = true) by (vm_compute; reflexivity).
  assert (I : In p (seq 0 (len some_))) by (apply in_seq; lia). apply (proj1 (forallb_forall _ _) F) in I. cbv beta in I. destruct (nth_error (labels _) p) as [k|] eqn:N; [|discriminate I]. destruct (nth_error (makes _) k) as [[[|j]|]|] eqn:M; try discriminate I.
  destruct (made_begun1 _ _ _ _ _ _ _ (solid_std origin2) R M) as (t0 & t1 & E & K & Bg). exists k, t0. split; [exact N|]. split; [exists t1; auto|]. intros _. exact Bg.
Qed.
Theorem hold_turned : Turned rule_ cl2 origin2 FSH3Entry.base3 http_ Http1 (hold1 (Some 0)).
Proof.
  intros _ a b n m z E C. change (cut1 a n m z) in C. destruct (hold_last _ _ _ _ _ _ (or_introl eq_refl) E C) as (-> & ->). rewrite app_nil_r in E. subst a.
  intros [] p (_ & Lp). apply hold_owned. unfold at_client in Lp. rewrite hold1_conn in Lp. replace (len some_) with (kpos (fst (HFXRun.replay hold_moves)) + len (c_in (fst (HFXRun.replay hold_moves)))) by (vm_compute; reflexivity). exact (proj2 Lp).
Qed.
(** All that is there is the beginning of a true 200. *)
Theorem cut_turned : (forall Ls Lc si ci, Conf Ls Lc si ci cl2 origin2 (conn (hold1 (Some 0)))) /\ Runs_ rule_ cl2 origin2 unit all1 (fun _ => hold1 (Some 0)) /\ Trusted_all rule_ cl2 origin2 unit all1 (fun _ => hold1 (Some 0)) /\
  Turned rule_ cl2 origin2 FSH3Entry.base3 http_ Http1 (hold1 (Some 0)) /\ Seen_ (Some 0) (tt, 0) ex_h false /\ (forall x ex, ~ Seen_ (Some 0) x ex true).
Proof.
  split; [intros; rewrite hold1_conn; apply hold_conf|]. split; [intros c; split; [apply hold1_run; now left|exact I]|]. split; [intros c; apply hold1_trusted; now left|]. split; [exact hold_turned|]. split; [apply hold_seen; now left|exact (hold_whole _)].
Qed.
(** Then the connection is lost: what has come is given up. *)
Definition lost1 : list rev1 := hold1 (Some 0) ++ [ROf (XcEnd ELost)].
Lemma lost_conf Ls Lc si ci : Conf Ls Lc si ci cl2 origin2 (conn lost1).
Proof.
  assert (X0 : exists b, XRun cl2 origin2 (hold_moves ++ [XcEnd ELost]) b) by (destruct hold_run as (b & R); rewrite (xrun_state _ _ _ _ R), (surjective_pairing (HFXRun.replay hold_moves)) in R; eexists; refine (XR_step _ _ _ _ _ _ R (x_end _ _ _ _ _ _)); [vm_compute; reflexivity|apply begins_firstn'; vm_compute; reflexivity]).
  assert (Q : conn lost1 = hold_moves ++ [XcEnd ELost]) by (vm_compute; reflexivity). rewrite Q. destruct si as [z h]. pose proof (local_of _ _ _ (closed_run _ _ _ X0)) as S. apply bare_conf.
  - pose proof (closed_run _ _ _ X0) as X. apply base_of; try exact I; [exact X|reflexivity|]. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|[|i]]]; discriminate.
  - apply (no_idle _ _ _ S). intros j f a e md b I0. cbn in I0. repeat destruct I0 as [I0|I0]; try discriminate I0; exact I0.
  - apply bare_of; [|exact (take_once _ _ S)]. intros g Ig. unfold hold_moves, ask_1, gens in Ig. cbn [sevs filter server_ev flat_map ev_gens app] in Ig. destruct Ig as [<-|[]]; right.
    exists qa, [XsArrive ga], 0, (len ga), Reading, false. eexists. reflexivity.
  - destruct ci; [intros n e _; exact I|]. refine (proj1 (crule_part Strict _) _). unfold ClientStrict. vm_compute. repeat apply Forall_cons; try apply Forall_nil; intros (i & r & a & z' & m & E & _); discriminate E.
Qed.
Theorem lost_up : (forall Ls Lc si ci, Conf Ls Lc si ci cl2 origin2 (conn lost1)) /\ SKCut.Says (ans1 lost1 0 (B "GET")) (cut1 lost1 0 (B "GET")) (broke1 RoleUA lost1 0) (SKCut.Given_up ans_h).
Proof.
  split; [exact lost_conf|]. apply SKCut.Sy_cut; [|split; [vm_compute; reflexivity|left; vm_compute; discriminate]].
  exists qa, 1, 200, (B "OK"), (rsp_fields r200), (B "h"). split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  replace (c_in (at_client lost1)) with some_ by (vm_compute; reflexivity). split; [exact some_part|]. split; [lia|]. split; [exact some_open|reflexivity].
Qed.
(** ** Made for no request *)
Theorem cut_unturned : (forall Ls Lc si ci, Conf Ls Lc si ci cl2 origin2 (conn (hold1 None))) /\ Runs_ rule_ cl2 origin2 unit all1 (fun _ => hold1 None) /\ Trusted_all rule_ cl2 origin2 unit all1 (fun _ => hold1 None) /\ Seen_ None (tt, 0) ex_h false /\
  conn (hold1 None) = conn (hold1 (Some 0)) /\ (forall k n t0, ~ Mk (reads1_cut rule_ cl2 origin2 http_) (hold1 None) k n t0) /\ ~ Turned rule_ cl2 origin2 FSH3Entry.base3 http_ Http1 (hold1 None).
Proof.
  split; [intros; rewrite hold1_conn; apply hold_conf|]. split; [intros c; split; [apply hold1_run; now right|exact I]|]. split; [intros c; apply hold1_trusted; now right|]. split; [apply hold_seen; now right|]. split; [now rewrite !hold1_conn|].
  assert (N : forall k n t0, ~ Mk (reads1_cut rule_ cl2 origin2 http_) (hold1 None) k n t0).
  { intros k n t0 (t1 & E & _). assert (F : forallb (fun e => match e with RMake (Some _) => false | _ => true end) (hold1 None) = true) by (vm_compute; reflexivity). rewrite E, forallb_app in F. apply andb_true_iff in F as [_ F]. discriminate F. }
  split; [exact N|]. intros T. destruct (hold_seen None (or_intror eq_refl)) as (a & b & E & (_ & An & (s & p & O) & _) & _). destruct (T eq_refl a b 0 _ _ E An s p O) as (k & t0 & _ & M & _).
  destruct M as (t1 & Ea & K). apply (N k 0 t0). exists (t1 ++ b). change (hold1 None = a ++ b) in E. split; [rewrite E, Ea, <- app_assoc; reflexivity|exact K].
Qed.
