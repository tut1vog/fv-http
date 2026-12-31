(** * DELTA32 to DELTA35: the facts of a proxy and an origin that are both nginx,
    on the older domain

    The functions that read the facts off a state are those of [BodyFacts].
    Here is what is said of them for the joint executions of
    [ReuseAgree.Domain], where no body comes in chunks and no request is
    refused: each statement is the one of [BodyFacts], used through [OldPair].
    What the facts mean, and what is outside, is said there.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller.
From IVLife Require Import NgxLife.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxEnds NgxOctets.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require RespHead PassOn.
From DMJoint Require Import NgxCorr PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ChunkPass BodyPair BodyAgree OldPair.
From DMJoint Require BodyFacts.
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
Notation grade_of := BodyFacts.grade_of (only parsing).
Notation resp_at := BodyFacts.resp_at (only parsing).
Notation foreseen := BodyFacts.foreseen (only parsing).
Notation life_end := BodyFacts.life_end (only parsing).
Notation life_whole := BodyFacts.life_whole (only parsing).
Notation req_at := BodyFacts.req_at (only parsing).
Notation req_end := BodyFacts.req_end (only parsing).
Notation quits := BodyFacts.quits (only parsing).
Notation quits_dec := BodyFacts.quits_dec (only parsing).
Notation req_used := BodyFacts.req_used (only parsing).
Notation att_at := BodyFacts.att_at (only parsing).
Notation rd_at := BodyFacts.rd_at (only parsing).
Notation rd_end := BodyFacts.rd_end (only parsing).
Notation on_conn := BodyFacts.on_conn (only parsing).
Notation gen := BodyFacts.gen (only parsing).
Notation wrote := BodyFacts.wrote (only parsing).
Notation arrived := BodyFacts.arrived (only parsing).
Notation brought := BodyFacts.brought (only parsing).
Notation used := BodyFacts.used (only parsing).
Notation put := BodyFacts.put (only parsing).
Notation got := BodyFacts.got (only parsing).
Notation count := BodyFacts.count (only parsing).
Notation in_msg := BodyFacts.in_msg (only parsing).
Notation lost_at := BodyFacts.lost_at (only parsing).
Notation dropped := BodyFacts.dropped (only parsing).
Notation decided := BodyFacts.decided (only parsing).
Notation gave_for := BodyFacts.gave_for (only parsing).
Notation took_for := BodyFacts.took_for (only parsing).
Notation sent_for := BodyFacts.sent_for (only parsing).
Notation shuts := BodyFacts.shuts (only parsing).
Notation quit := BodyFacts.quit (only parsing).
Notation quit_dec := BodyFacts.quit_dec (only parsing).
Notation says := BodyFacts.says (only parsing).
Notation says_dec := BodyFacts.says_dec (only parsing).
Notation got_count := BodyFacts.got_count (only parsing).
Notation in_msg_is := BodyFacts.in_msg_is (only parsing).
Notation away_split := BodyFacts.away_split (only parsing).
Notation texts_le := BodyFacts.texts_le (only parsing).
Notation more_texts := BodyFacts.more_texts (only parsing).
Notation lives_req := BodyFacts.lives_req (only parsing).
Notation RespOn := BodyFacts.RespOn (only parsing).
Notation mkRespOn := BodyFacts.mkRespOn (only parsing).
Notation ro_long := BodyFacts.ro_long (only parsing).
Notation ro_each := BodyFacts.ro_each (only parsing).
Notation ro_shut := BodyFacts.ro_shut (only parsing).
Notation resp_refl := BodyFacts.resp_refl (only parsing).
Notation resp_app := BodyFacts.resp_app (only parsing).
Notation moves_resp := BodyFacts.moves_resp (only parsing).
Notation resp_at_on := BodyFacts.resp_at_on (only parsing).
Notation eat_some := BodyFacts.eat_some (only parsing).
Notation Still := BodyFacts.Still (only parsing).
Notation st_open := BodyFacts.st_open (only parsing).
Notation st_used := BodyFacts.st_used (only parsing).
Notation st_rd := BodyFacts.st_rd (only parsing).
Notation st_wire := BodyFacts.st_wire (only parsing).
Notation st_got := BodyFacts.st_got (only parsing).
Notation st_att := BodyFacts.st_att (only parsing).
Notation more_len_z := BodyFacts.more_len_z (only parsing).
Notation half_on := BodyFacts.half_on (only parsing).
Notation put_asked := BodyFacts.put_asked (only parsing).
Notation text_some := BodyFacts.text_some (only parsing).
Notation whole_decided := BodyFacts.whole_decided (only parsing).
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Definition jsays (j : Jt) : cfact -> Prop := says cd1 cd2 (jo_client j) (jo_px j) (jo_net j) (jo_or j).
Theorem closed_stays (j j' : Jt) k u : Dom j -> Step j j' -> nth_error (X.p_cs (jo_px j)) k = Some u -> X.u_open u = false -> exists u', nth_error (X.p_cs (jo_px j')) k = Some u' /\ Still u u'.
Proof. intros. pose proof (BodyFacts.closed_stays cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) (old_as cd1 cd2 hostv j') k u) as H_. old_by H_. Qed.
Theorem closing_keeps (j j' : Jt) k u u' : Dom j -> Step j j' -> nth_error (X.p_cs (jo_px j)) k = Some u -> nth_error (X.p_cs (jo_px j')) k = Some u' -> X.u_open u = true -> X.u_open u' = false -> u' = X.closed u.
Proof. intros. pose proof (BodyFacts.closing_keeps cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) (old_as cd1 cd2 hostv j') k u u') as H_. old_by H_. Qed.
Lemma or_moves (j j' : Jt) : Step j j' -> jo_or j' = jo_or j \/ XL.moves cd2 (jo_or j) (jo_or j').
Proof. intros S. destruct S as [c p r s x H|c p r s p' H H1 H2|c p r s x H|c p r s s' H H1]; cbn; auto. right. destruct H as [Sd|h b m r0 A _ _ _]; [exact (XL.MSide _ _ _ Sd)|exact (XL.MAnswer _ _ _ _ _ _ A)]. Qed.
Theorem says_grows (j j' : Jt) f : Dom j -> Step j j' -> Lasting f = true -> jsays j f -> jsays j' f.
Proof. intros. pose proof (BodyFacts.says_grows cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) (old_as cd1 cd2 hostv j') f) as H_. old_by H_. Qed.
Theorem half_read j u m r : Dom j -> nth_error (X.p_cs (jo_px j)) 0 = Some u -> nth_error (X.u_rd u) m = Some r -> X.r_end r = None -> X.u_used u <= upto (D.s_resp (jo_or j)) (S m).
Proof. intros. pose proof (BodyFacts.half_read cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) u m r) as H_. old_by H_. Qed.
Local Abbreviation jput j := (put (jo_px j) (jo_or j)).
Local Abbreviation jgot j := (got cd1 cd2 (jo_px j) (jo_or j)).
Local Abbreviation jdecided j := (decided cd1 cd2 (jo_px j) (jo_or j)).
Theorem got_is_put_req j i a z g fin : Dom j -> jgot j asking i = Some (a, z, g, fin) ->
  exists z', jput j asking i = Some (a, z', Complete, fin) /\ a < z /\ z <= z' /\ z <= len (D.s_got (jo_or j)) /\ (g = Complete -> z = z').
Proof. intros. pose proof (BodyFacts.got_is_put_req cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) i a z g fin) as H_. old_by H_. Qed.
Theorem got_is_put_resp j i a z g fin : Dom j -> jgot j answering i = Some (a, z, g, fin) ->
  exists z', jput j answering i = Some (a, z', Complete, fin) /\ a <= z /\ z <= z' /\ z <= used cd1 cd2 (jo_px j) (jo_or j) answering /\ (g = Complete -> z = z').
Proof. intros. pose proof (BodyFacts.got_is_put_resp cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) i a z g fin) as H_. old_by H_. Qed.
Theorem sent_up j w : Dom j -> let c := jo_client j in let p := jo_px j in let r := jo_net j in let s := jo_or j in let l := Line (Up 0) w in
  arrived p s l <= brought p r s l /\ brought p r s l <= wrote c p s l /\ wrote c p s l <= gen c p s l.
Proof. intros. pose proof (BodyFacts.sent_up cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) w) as H_. old_by H_. Qed.
Theorem lined_up j w : Dom j -> let c := jo_client j in let p := jo_px j in let r := jo_net j in let s := jo_or j in let l := Line (Up 0) w in
  used cd1 cd2 p s l <= arrived p s l /\ arrived p s l <= brought p r s l /\ brought p r s l <= wrote c p s l /\ wrote c p s l <= gen c p s l.
Proof. intros. pose proof (BodyFacts.lined_up cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) w) as H_. old_by H_. Qed.
Theorem consumed_arrived j w q : Dom j -> jsays j (Consumed (Line (Up 0) w) q) -> jsays j (Arrived (Line (Up 0) w) (S q)).
Proof. intros. pose proof (BodyFacts.consumed_arrived cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) w q) as H_. old_by H_. Qed.
Theorem decided_right j w i a z : Dom j -> jdecided j (Line (Up 0) w) i = Some (a, z) -> exists fin, jput j (Line (Up 0) w) i = Some (a, z, Complete, fin).
Proof. intros. pose proof (BodyFacts.decided_right cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) w i a z) as H_. old_by H_. Qed.
Theorem resp_decided_by_head (j j' : Jt) i a z : Dom j' -> Dom j -> Step j j' -> jdecided j answering i = None -> jdecided j' answering i = Some (a, z) ->
  exists u x ca h d m n, nth_error (X.p_cs (jo_px j)) 0 = Some u /\ X.p_tx (jo_px j) = Some x /\ X.t_ph x = X.THead 0 ca /\ i = len (X.u_rd u) /\ X.read_head (X.there u) = Some h /\ X.decide_head h = Some d /\
    X.method_of (X.p_n (jo_px j)) m /\ X.up_frame (X.is_head m) (X.uh_code h) d = X.FLen n /\ a = X.u_used u /\ z = a + X.uh_len h + Z.to_nat n.
Proof. intros. pose proof (BodyFacts.resp_decided_by_head cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) (old_as cd1 cd2 hostv j') i a z) as H_. old_by H_. Qed.
Theorem req_decided_by_hand (j j' : Jt) i a z : Dom j -> Step j j' -> jdecided j asking i = None -> jdecided j' asking i = Some (a, z) ->
  i = len (D.s_lives (jo_or j)) /\ exists o o', D.s_cur (jo_or j) = Some o /\ D.s_cur (jo_or j') = Some o' /\ D.o_hand o = false /\ D.o_hand o' = true /\ exists h k, c_ph (D.o_c o) = PClose h k.
Proof. intros. pose proof (BodyFacts.req_decided_by_hand cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) (old_as cd1 cd2 hostv j') i a z) as H_. old_by H_. Qed.
Definition Fact (h : nat -> Jt) (M : nat) (f : cfact) : Prop := Known jsays h M f.
Theorem lasting_along h M f i k : History h M -> Dom (h M) -> Lasting f = true -> i <= k -> k <= M -> jsays (h i) f -> jsays (h k) f.
Proof. intros. pose proof (BodyFacts.lasting_along cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M f i k) as H_. old_by H_. Qed.
Theorem fact_now h M f : History h M -> Dom (h M) -> Lasting f = true -> (Fact h M f <-> jsays (h M) f).
Proof. intros. pose proof (BodyFacts.fact_now cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M f) as H_. old_by H_. Qed.
Theorem fact_kept h h' M N f : Same h h' M -> M <= N -> Fact h M f -> Fact h' N f.
Proof. intros. pose proof (BodyFacts.fact_kept cd1 cd2 hostv (fun k0 => old_as cd1 cd2 hostv (h k0)) (fun k0 => old_as cd1 cd2 hostv (h' k0)) M N f) as H_. old_by H_. Qed.
Theorem fact_moment h M f : Fact h M f -> exists k, k <= M /\ Since jsays h k f /\ (forall k', Since jsays h k' f -> k' = k) /\ forall h' N, Same h h' M -> M <= N -> Since jsays h' k f.
Proof.
  intros X. destruct (since_some jsays h M f (fun s => says_dec _ _ _ _ _ _ f) X) as (k & K & S). exists k. split; [exact K|]. split; [exact S|]. split; [intros k' S'; exact (since_one _ _ _ _ _ S' S)|]. intros h' N E L. exact (since_same _ _ _ M _ _ E K S).
Qed.
Theorem octet_moments h M w q : History h M -> Dom (h M) -> let l := Line (Up 0) w in Fact h M (Consumed l q) ->
  exists g wr d a c, g <= wr /\ wr <= d /\ d <= a /\ a <= c /\ c <= M /\ Since jsays h g (Generated l (S q)) /\ Since jsays h wr (Written l (S q)) /\ Since jsays h d (Delivered l (S q)) /\ Since jsays h a (Arrived l (S q)) /\ Since jsays h c (Consumed l q).
Proof. intros. pose proof (BodyFacts.octet_moments cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M w q) as H_. old_by H_. Qed.
Theorem decided_moment h M w i a z fin : History h M -> Dom (h M) -> let l := Line (Up 0) w in Fact h M (Got l i a z Complete fin) ->
  exists kd kc, kd <= kc /\ kc <= M /\ Since jsays h kd (Decided l i a z) /\ Since jsays h kc (Got l i a z Complete fin) /\ jsays (h M) (Put l i a z Complete true) /\ (forall k a' z', k <= M -> jsays (h k) (Decided l i a' z') -> a' = a /\ z' = z).
Proof. intros. pose proof (BodyFacts.decided_moment cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M w i a z fin) as H_. old_by H_. Qed.
End PAIR.
Notation hist_dom := OldPair.hist_dom (only parsing).
Notation hist_step := OldPair.hist_step (only parsing).
Notation hist_later := OldPair.hist_later (only parsing).
