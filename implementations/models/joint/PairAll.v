(** * DELTA35, DELTA38, DELTA39: nothing is left out, on the older domain

    [BodyAll] for the joint executions of [ReuseAgree.Domain].  Each statement
    comes from the one there, where the meaning and what is outside are said.
    Here no request is refused, so [requests_told] has the end as [end_of], and
    a finished request in the form of HTTP/0.9 does not occur.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller.
From IVLife Require Import NgxLife.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxEnds NgxOctets.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require RespHead PassOn.
From DMJoint Require Import NgxCorr PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ChunkPass BodyPair BodyAgree OldPair PairFacts PairCause PairStop.
From DMJoint Require BodyFacts BodyCause BodyStop BodyAll.
Module PO := DMJoint.PassOn.
Module NE := DMNginx.NgxEnds.
Module XF := DMNgxProxy.NgxProxyFacts.
Module XL := DMNgxProxy.NgxProxyLife.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).
Notation SideSame := BodyAll.SideSame (only parsing).
Notation ss_got := BodyAll.ss_got (only parsing).
Notation ss_wire := BodyAll.ss_wire (only parsing).
Notation ss_lives := BodyAll.ss_lives (only parsing).
Notation ss_resp := BodyAll.ss_resp (only parsing).
Notation ss_text := BodyAll.ss_text (only parsing).
Notation conn0 := BodyAll.conn0 (only parsing).
Notation ConnSame := BodyAll.ConnSame (only parsing).
Notation cs_att := BodyAll.cs_att (only parsing).
Notation cs_wire := BodyAll.cs_wire (only parsing).
Notation cs_got := BodyAll.cs_got (only parsing).
Notation cs_rd := BodyAll.cs_rd (only parsing).
Notation cs_open := BodyAll.cs_open (only parsing).
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).
Theorem put_there (j : Jt) l q : Prun (jo_px j) -> modelled l -> q < gen (jo_client j) (jo_px j) (jo_or j) l -> exists i a z g fin, jsays j (Put l i a z g fin) /\ a <= q < z.
Proof. intros. pose proof (BodyAll.put_there cd1 cd2 hostv (old_as cd1 cd2 hostv j) l q) as H_. old_by H_. Qed.
Theorem taken_there (j : Jt) q : Dom j -> q < used cd1 cd2 (jo_px j) (jo_or j) asking -> jsays j (Consumed asking q).
Proof. intros. pose proof (BodyAll.taken_there cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) q) as H_. old_by H_. Qed.
Theorem requests_told (j : Jt) i l : jo_run (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B j -> (nth_error (D.s_lives (X.p_n (jo_px j))) i = Some l -> jsays j (Got from_client i (first_of cd1 l) (end_of cd1 l) Complete true)) /\ (nth_error (D.s_lives (jo_or j)) i = Some l -> jsays j (Got asking i (first_of cd2 l) (end_of cd2 l) Complete true)).
Proof.
  intros J. destruct (BodyAll.requests_told cd1 cd2 hostv (old_as cd1 cd2 hostv j) i l) as (A & C). split; intros E.
  - rewrite <- (life_whole cd1 l (lives_whole _ _ _ (px_of _ _ _ _ _ _ J) _ (nth_error_In _ _ E))). exact (A E).
  - rewrite <- (life_whole cd2 l (origin_whole _ _ (proj2 (body_roles _ _ _ _ _ _ (old_pair_is_body _ _ _ _ _ _ (sized_joined _ _ _ _ _ _ J)))) _ (nth_error_In _ _ E))). exact (C E).
Qed.
Definition Hand (l : line) (n : D.st) (j : Jt) : Prop := forall o, D.s_cur n = Some o -> D.o_left o = true -> let i := len (D.s_lives n) in
  (forall b e, half n = Some (b, e) -> jsays j (Got l i b e SoFar true)) /\ (half n = None -> NE.Broken n \/ taken o = 0) /\ (NE.Over n -> NE.Nine n \/ jsays j (Quit l i)).
Theorem at_hand (j : Jt) : Hand from_client (X.p_n (jo_px j)) j /\ Hand asking (jo_or j) j.
Proof. intros. pose proof (BodyAll.at_hand cd1 cd2 hostv (old_as cd1 cd2 hostv j)) as H_. old_by H_. Qed.
Theorem responses_told (j : Jt) i e : (nth_error (D.s_resp (jo_or j)) i = Some e -> exists a z, jsays j (Put answering i a z (grade_of (D.e_upto e)) (D.e_final e)) /\ z = a + len (D.e_text e) /\ jsays j (Answer (Up 0) i (D.e_no e))) /\
  (Dom j -> nth_error (D.s_resp (X.p_n (jo_px j))) i = Some e -> exists a z, jsays j (Put to_client i a z (grade_of (D.e_upto e)) (D.e_final e)) /\ z = a + len (D.e_text e) /\ jsays j (Answer Down i (D.e_no e)) /\
     (D.e_final e = true -> (exists k m, jsays j (Source i k m)) \/ jsays j (SelfMade i))).
Proof.
  pose proof (BodyAll.responses_told cd1 cd2 hostv Cl B (old_as cd1 cd2 hostv j) i e) as (A & C). split; [exact A|]. intros Do. exact (C (old_domain_body _ _ _ _ _ Ct1 Ct2 Nh Ex _ Do)).
Qed.
Theorem attempts_told (j : Jt) k u m a : nth_error (X.p_cs (jo_px j)) k = Some u -> nth_error (X.u_att u) m = Some a -> jsays j (Put (Line (Up k) ToServer) m (X.a_beg a) (X.a_beg a + len (X.a_text a)) Complete true) /\ jsays j (Behalf k m (X.a_no a)).
Proof. intros. pose proof (BodyAll.attempts_told cd1 cd2 hostv (old_as cd1 cd2 hostv j) k u m a) as H_. old_by H_. Qed.
Theorem readings_told (j : Jt) k u m r : nth_error (X.p_cs (jo_px j)) k = Some u -> nth_error (X.u_rd u) m = Some r -> let l := Line (Up k) ToClient in
  exists z g, jsays j (Got l m (X.r_beg r) z g (X.r_fin r)) /\ jsays j (Paired (Up k) m (X.r_for r)) /\ (X.r_end r = None -> z = X.u_used u /\ (X.u_open u = false -> g = GivenUp /\ jsays j (Quit l m))) /\ (forall e, X.r_end r = Some e -> z = e /\ g = Complete).
Proof. intros. pose proof (BodyAll.readings_told cd1 cd2 hostv (old_as cd1 cd2 hostv j) k u m r) as H_. old_by H_. Qed.
Theorem nothing_silent (j j' : Jt) : jo_run (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B j -> Step j j' -> (forall f, jsays j' f -> jsays j f) ->
  len (jo_client j') = len (jo_client j) /\ len (jo_net j') = len (jo_net j) /\ SideSame (X.p_n (jo_px j)) (X.p_n (jo_px j')) /\ SideSame (jo_or j) (jo_or j') /\ (forall x, In x (X.p_src (jo_px j')) -> In x (X.p_src (jo_px j))) /\
  forall k u', nth_error (X.p_cs (jo_px j')) k = Some u' -> ConnSame (match nth_error (X.p_cs (jo_px j)) k with Some u => u | None => conn0 end) u'.
Proof. intros J St. exact (BodyAll.nothing_silent cd1 cd2 hostv Cl (old_as cd1 cd2 hostv j) (old_as cd1 cd2 hostv j') (old_step _ _ _ _ _ _ _ J St)). Qed.
Theorem quit_never_whole h M l i k k' a z fin : History h M -> Dom (h M) -> k <= k' -> k' <= M -> jsays (h k) (Quit l i) -> ~ jsays (h k') (Got l i a z Complete fin).
Proof. intros. pose proof (BodyAll.quit_never_whole cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M l i k k' a z fin) as H_. old_by H_. Qed.
Local Abbreviation Fact := (PairFacts.Fact cd1 cd2 hostv).
Definition Stopped (h : nat -> Jt) (M k : nat) : Prop := k < M /\ ~ NE.Broken (jo_or (h k)) /\ forall i, k < i <= M -> NE.Broken (jo_or (h i)) /\ D.s_got (jo_or (h i)) = D.s_got (jo_or (h k)) /\ D.s_lives (jo_or (h i)) = D.s_lives (jo_or (h k)).
Theorem stop_seen h M : History h M -> Dom (h M) -> NE.Broken (jo_or (h M)) -> exists k, Stopped h M k.
Proof. intros. pose proof (BodyAll.stop_seen cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M) as H_. old_by H_. Qed.
Theorem stop_facts h M k : History h M -> Dom (h M) -> Stopped h M k -> let n := len (D.s_lives (jo_or (h M))) in
  jsays (h M) (Quit asking n) /\
  (forall b e, half (jo_or (h k)) = Some (b, e) -> Fact h M (Got asking n b e SoFar true) /\ b < e /\ exists z, e <= z /\ jsays (h M) (Put asking n b z Complete true)) /\
  (forall c q, c <= M -> Since jsays h c (Consumed asking q) -> c <= k).
Proof. intros. pose proof (BodyAll.stop_facts cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M k) as H_. old_by H_. Qed.
End PAIR.
