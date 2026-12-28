(** * IV916 to IV918: the two-hop theorems, on states of runs

    The runs are those of [HccXSafeWit], with a client beside them that
    reads by RFC 9112 with the strict profile.  The verdicts come from
    [HccTwoSafe]; the states only have to be in the domain and at rest.

    - [plain_two]: one request, its body read by the handler;
    - [early_two] (IV918): the response before the body, and the body
      discarded;
    - [reuse_two] (IV916, IV917): then a second request with the same octets
      on the same connections, and a second response with the same octets.
      The client has one response for each, HAProxy's records say which
      response is for which request, and the verdict is [TSafe];
    - [reuse_two], last part, and [swapped]: the same two observations with
      HAProxy's forwarding record the other way round are [TViol], though each hop is safe and all
      contents are the same: so the verdict sees whose response it is;
    - [unread_gap]: the same state with a client that has read nothing is
      [TGap], though the hop to nginx is safe: the first hop counts;
    - [early_two], first part: a response for a request whose body is still
      with the client is [TGap], and not a violation.

    Runs of function models; no octet of them was sent to a real program.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RResp5 RField5.
From FvHttp Require SNTarget.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdRec HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC HapReqWit HapRelay HapRespSrc HapRelayRules HapRespObs HapRespHop4.
From IVLife Require Import RespText NgxRespGen NgxRespText NgxServed NgxRespGenWit HapRespOut NgxToClient NgxToClientWit HccMap HccView HccConn HccLife HccLifeWit CloseRules NgxClose HapClose HccClose HccCloseWit NgxJoint HapPtr HccJoint HccJointWit.
From IVLife Require HapPartial NgxPartial HapStops.
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim HccInterimWit HapFeed HapFeedOut HapFeedSrc HccFeed HccFeedWit NgxLate NgxLateRun NgxLateNext HccLate HccLateWit.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccLess HccEarly HccEarlyWit HccEarlyTwo NgxOctets HapNums NgxPlace HapWire HccWhose.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
From IVLife Require Import HccEarlyRun HccOctets HccXLess HccXSeen.
From FvHttp Require Import HFOctets XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView HFUri HFConnEx Exec.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope nat_scope.

From IVLife Require Import HccXRun HccXLook HccXSafe HccPlainRun.
From IVLife Require Import HccXSafeWit HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst HccTwoSafe.
From FvHttp Require Import XTwo.

Local Abbreviation QS := [q_exp; q_exp].
Local Abbreviation ENV := (HccXSafe.Env unit 1024 hd2 QS [] cxh).
Local Abbreviation SETTLED := (HccXSafe.Settled unit).
Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Definition TRUN := (trun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation ENV2 := (Env2 unit 1024 hd2 QS [] cxh).
Local Abbreviation REST := (Settled2 unit QS []).
Local Abbreviation VW1 := (Views1 unit cxh QS []).
Local Abbreviation VW2 := (HccXSeen.Views unit cxh []).
Definition Ex2 (t : two_st unit) (v1 v2 : views) : two hobs hobs := seen_two unit [] QS [] t v1 v2.
(** The verdict of a state, whatever views fit; and some do. *)
Definition Verdict (P : two hobs hobs -> Prop) (t : two_st unit) : Prop :=
  (exists v1 v2, VW1 t v1 /\ VW2 (t_e unit t) v2) /\ forall v1 v2, VW1 t v1 -> VW2 (t_e unit t) v2 -> P (Ex2 t v1 v2).

(** ** The general theorems for these programs *)
Lemma verdict_two t : TRUN t -> ENV2 t -> (REST t -> Verdict (TSafe J) t) /\ (~ REST t -> Verdict (TGap J) t).
Proof.
  intros R E. assert (V : exists v1 v2, VW1 t v1 /\ VW2 (t_e unit t) v2) by exact (two_views unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls QS [] cxh rstrict t R E).
  split; intros S; (split; [exact V|]); intros v1 v2 X1 X2; destruct (two_hop_verdicts unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls QS [] cxh HapStops.cf_stops rstrict t v1 v2 R E X1 X2) as (A & B); [exact (A S)|exact (B S)].
Qed.
Lemma reach e : Erun2 e -> ENV e -> (forall x, ~ In (x, None) (l_W (h_l unit e))) -> SETTLED e -> HapFwdObs.begun (length (h_c unit e)) (map ser QS ++ []) = length (hlog unit e) ->
  (forall k, k < length (hlog unit e) -> exists x, In x (evs (l_W (h_l unit e))) /\ ev_fin x = true /\ ev_no x = k) ->
  exists t, t_e unit t = e /\ TRUN t /\ ENV2 t /\ REST t /\ c_evs (t_k unit t) = evs (l_W (h_l unit e)).
Proof. intros A B D F G H. exact (rest_reached unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls QS [] cxh HapStops.cf_stops rstrict e A B D (Forall_nil _) F G H). Qed.
Lemma unread e : Erun2 e -> ENV e -> (forall x, ~ In (x, None) (l_W (h_l unit e))) -> exists t, t_e unit t = e /\ TRUN t /\ ENV2 t /\ t_k unit t = cli0.
Proof.
  intros A B D. destruct (run_beside unit top CF kf 1024 IRw none1 calls1 _ _ _ _ _ Asks100 Sends2 hd2 [] rstrict QS e A) as (n & R). exists (T2 unit e n cli0). split; [reflexivity|]. split; [exact R|]. split; [|reflexivity]. split; [exact B|exact D|constructor].
Qed.

(** ** What HAProxy wrote in these states *)
Lemma go_trans a b c : go a b -> go b c -> go a c.
Proof. intros A B. induction B as [|g g' _ IH S]; [exact A|]. eapply GoS; [exact IH|exact S]. Qed.
Local Transparent V2 V4 Y6.
Definition WA : list wev := Eval vm_compute in l_W (snd V4).
Definition WP : list wev := Eval vm_compute in l_W (snd Y6).
Definition W1 : list wev := Eval vm_compute in l_W (snd V2).
Lemma ws_are : l_W (snd V4) = WA /\ l_W (snd Y6) = WP /\ l_W (snd V2) = W1. Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma none_of (l : list wev) : forallb (fun y => match snd y with Some _ => true | None => false end) l = true -> forall x, ~ In (x, None) l.
Proof. intros H x I. rewrite forallb_forall in H. discriminate (H _ I). Qed.
Lemma fins_of (l : list wev) m : forallb (fun k => fin_of k (evs l)) (seq 0 m) = true -> forall k, k < m -> exists x, In x (evs l) /\ ev_fin x = true /\ ev_no x = k.
Proof. intros H k L. apply fin_is. rewrite forallb_forall in H. apply H. apply in_seq. lia. Qed.
(** A state of the runs that is at rest, with the client that read all. *)
Lemma reach_at e x W : Hap_at e x -> l_W (snd x) = W -> Erun2 e -> ENV e -> SETTLED e -> forallb (fun y => match snd y with Some _ => true | None => false end) W = true ->
  HapFwdObs.begun (length (h_c unit e)) (map ser QS ++ []) = length (logs x) -> forallb (fun k => fin_of k (evs W)) (seq 0 (length (logs x))) = true ->
  exists t, t_e unit t = e /\ TRUN t /\ ENV2 t /\ REST t /\ c_evs (t_k unit t) = evs W.
Proof.
  intros (P & L) Ew R E S Sr Bg Fa. assert (El : l_W (h_l unit e) = W) by (rewrite L; exact Ew). assert (Eg : length (hlog unit e) = length (logs x)) by (unfold hlog; rewrite P; reflexivity).
  rewrite <- El. apply reach; [exact R|exact E|rewrite El; exact (none_of _ Sr)|exact S|rewrite Eg; exact Bg|rewrite El, Eg; exact (fins_of _ _ Fa)].
Qed.

(** ** The states *)
Theorem two_states : exists tq tb tf ta tu,
  (forall t, In t [tq; tb; tf; ta; tu] -> TRUN t /\ ENV2 t) /\
  (* the body for the handler, then the response *)
  ((forall h r, Went h 0 r (x_f (h_n unit (t_e unit tq))) <-> h = Processed /\ (Z.of_nat (length th) <= r < Z.of_nat (length t_exp))%Z) /\ REST tq) /\
  (* the response, then the body discarded *)
  ((forall h r, Went h 0 r (x_f (h_n unit (t_e unit tb))) <-> h = Discarded /\ (Z.of_nat (length th) <= r < Z.of_nat (length t_exp))%Z) /\ REST tb) /\
  (* and a second request on the same connections *)
  (go (t_e unit tb) (t_e unit tf) /\ REST tf /\ Hap_at (t_e unit tf) U6 /\ c_evs (t_k unit tf) = evs W5) /\
  (* the response is there, the body is with the client *)
  (go (t_e unit ta) (t_e unit tb) /\ h_c unit (t_e unit ta) = hd2 /\ ~ SETTLED (t_e unit ta)) /\
  (* all is done, but the client has read nothing *)
  (t_e unit tu = t_e unit tf /\ SETTLED (t_e unit tu) /\ t_k unit tu = cli0).
Proof.
  destruct run_all as (a & b & c & d & e & l1 & o & cc & (Ra & G1 & G2 & G3 & G4 & (Ha1 & Ha2 & _ & Ha4 & Ha5 & _ & Ha7) & (Hb1 & _ & _ & Hb4 & Hb5 & Hb6 & _ & _ & Hb9) & _) &
    (Pa & Pb & _) & _ & _ & _ & (_ & Sa & Sb & _) & _ & _ & _ & _ & _ & _ & (f & l2 & o2 & G5 & Hf1 & _ & Pf & _ & _ & Hf5 & Hf6 & _ & _ & _ & _ & _ & Sf) & _).
  destruct run_plain as (p & q & l & Rp & G7 & _ & (Hq1 & _ & _ & _ & Hq5 & Hq6 & _ & Hq8 & Pq & Sq)).
  pose proof (go_run _ _ Ra G1) as Rb. pose proof (go_run _ _ Rb G2) as Rc. pose proof (go_run _ _ Rc G3) as Rd. pose proof (go_run _ _ Rd G4) as Re. pose proof (go_run _ _ Re G5) as Rf. pose proof (go_run _ _ Rp G7) as Rq.
  destruct shows as (S2 & S4 & S5 & T4 & T6). destruct plain_shows as (_ & Y6s). destruct ws_are as (Wb & Wq & Wa).
  assert (Ds : forall x, Scene unit 1024 hd2 QS [] (gof unit x) -> ENV x) by (intros x S; split; [exact S|exact exp_dom]).
  assert (Ob : SETTLED b) by (apply (settled_at _ _ _ _ _ _ _ Pb S4 Hb6); split; vm_compute; reflexivity). assert (Of : SETTLED f) by (apply (settled_at _ _ _ _ _ _ _ Pf T6 Hf6); split; vm_compute; reflexivity).
  assert (Oq : SETTLED q) by (apply (settled_at _ _ _ _ _ _ _ Pq Y6s Hq6); split; vm_compute; reflexivity). assert (Na : ~ SETTLED a) by (intros S; apply (settled_at _ _ _ _ _ _ _ Pa S2 Ha7) in S; destruct S as (S & _); discriminate S).
  destruct (reach_at q Y6 WP Pq Wq Rq (Ds q Sq) Oq) as (tq & <- & Tq1 & Tq2 & Tq3 & _); [reflexivity|rewrite Hq1, (proj1 Y6s); vm_compute; reflexivity|rewrite (proj1 Y6s); vm_compute; reflexivity|].
  destruct (reach_at b V4 WA Pb Wb Rb (Ds b Sb) Ob) as (tb & <- & Tb1 & Tb2 & Tb3 & _); [reflexivity|rewrite Hb1, (proj1 S4); vm_compute; reflexivity|rewrite (proj1 S4); vm_compute; reflexivity|].
  destruct (reach_at f U6 W5 Pf u6_W Rf (Ds f Sf) Of) as (tf & Ef & Tf1 & Tf2 & Tf3 & Tf4); [reflexivity|rewrite Hf1, (proj1 T6); vm_compute; reflexivity|rewrite (proj1 T6); vm_compute; reflexivity|].
  assert (La : forall x, ~ In (x, None) (l_W (h_l unit a))) by (rewrite (proj2 Pa), Wa; apply none_of; reflexivity). destruct (unread a Ra (Ds a Sa) La) as (ta & Ea & Ta1 & Ta2 & _).
  assert (Lf : forall x, ~ In (x, None) (l_W (h_l unit f))) by (rewrite (proj2 Pf), u6_W; apply none_of; reflexivity). destruct (unread f Rf (Ds f Sf) Lf) as (tu & Eu & Tu1 & Tu2 & Tu3).
  exists tq, tb, tf, ta, tu. split; [intros t I; repeat (destruct I as [<-|I]; [auto|]); destruct I|]. split; [auto|]. split; [auto|].
  split; [rewrite Ef; split; [exact (go_trans _ _ _ (go_trans _ _ _ (go_trans _ _ _ G2 G3) G4) G5)|auto]|]. split; [rewrite Ea; auto|]. rewrite Eu, Ef. auto.
Qed.

(** ** The verdicts *)
Lemma safe_two t : TRUN t -> ENV2 t -> REST t -> Verdict (TSafe J) t. Proof. intros R E S. exact (proj1 (verdict_two t R E) S). Qed.
Lemma gap_two t : TRUN t -> ENV2 t -> ~ REST t -> Verdict (TGap J) t. Proof. intros R E S. exact (proj2 (verdict_two t R E) S). Qed.
Theorem plain_two : exists t, TRUN t /\ (forall h r, Went h 0 r (x_f (h_n unit (t_e unit t))) <-> h = Processed /\ (Z.of_nat (length th) <= r < Z.of_nat (length t_exp))%Z) /\ Verdict (TSafe J) t.
Proof. destruct two_states as (tq & tb & tf & ta & tu & D & (Wq & Sq) & _). destruct (D tq ltac:(cbn; tauto)) as (R & E). exists tq. split; [exact R|]. split; [exact Wq|exact (safe_two tq R E Sq)]. Qed.
(** IV918 *)
Theorem early_two : exists ta tb tf, TRUN ta /\ TRUN tb /\ TRUN tf /\ go (t_e unit ta) (t_e unit tb) /\ go (t_e unit tb) (t_e unit tf) /\
  (* the response, and the client has not sent the body *)
  (h_c unit (t_e unit ta) = hd2 /\ Verdict (TGap J) ta) /\
  (* the body was discarded *)
  ((forall h r, Went h 0 r (x_f (h_n unit (t_e unit tb))) <-> h = Discarded /\ (Z.of_nat (length th) <= r < Z.of_nat (length t_exp))%Z) /\ Verdict (TSafe J) tb) /\
  (* the connections are used again *)
  (map HC.text (hlog unit (t_e unit tf)) = [t_exp; t_exp] /\ Verdict (TSafe J) tf).
Proof.
  destruct two_states as (tq & tb & tf & ta & tu & D & _ & (Wb & Sb) & (Gf & Sf & Pf & _) & (Ga & Ca & Na) & _). destruct (D ta ltac:(cbn; tauto)) as (Ra & Ea). destruct (D tb ltac:(cbn; tauto)) as (Rb & Eb). destruct (D tf ltac:(cbn; tauto)) as (Rf & Ef).
  exists ta, tb, tf. do 5 (split; [assumption|]). split; [split; [exact Ca|apply gap_two; [exact Ra|exact Ea|intros (S & _); exact (Na S)]]|]. split; [split; [exact Wb|exact (safe_two tb Rb Eb Sb)]|].
  split; [unfold hlog; rewrite (proj1 Pf); exact u6_log|exact (safe_two tf Rf Ef Sf)].
Qed.
(** The first hop counts: the hop to nginx is safe, the client has read
    nothing. *)
Theorem unread_gap : exists t, TRUN t /\ t_k unit t = cli0 /\ (forall v2, VW2 (t_e unit t) v2 -> HSafe (HccXSeen.seen unit [] true true (t_e unit t) v2)) /\ Verdict (TGap J) t.
Proof.
  destruct two_states as (tq & tb & tf & ta & tu & D & _ & _ & (_ & _ & Pf & _) & _ & (Eu & Su & Ku)). destruct (D tu ltac:(cbn; tauto)) as (R & E). exists tu. do 2 (split; [assumption|]). split.
  - intros v2 X. pose proof (e2_env _ _ _ _ _ _ _ E) as Ev. destruct (verdict_here _ v2 (s_run unit top CF kf 1024 IRw none1 calls1 _ _ _ _ _ Asks100 Sends2 hd2 [] QS rstrict tu R) Ev X) as [(_ & S)|(S & _)]; [exact S|destruct (S Su)].
  - apply gap_two; [exact R|exact E|]. intros (_ & _ & F). rewrite Ku in F. destruct (F 0) as (x & [] & _). unfold hlog. rewrite Eu, (proj1 Pf). assert (Q : length (map HC.text (HapBack.b_log (HapPtr.p_back (HapInterim.q_p (fst U6))))) = 2) by (rewrite u6_log; reflexivity). rewrite length_map in Q. rewrite Q. lia.
Qed.

(** ** Two requests, two responses, all with the same octets (IV916, IV917) *)
Definition swapped (t : two hobs hobs) : two hobs hobs := Two (ta t) (tb t) [(1, 0); (0, 1)] (fqc t) (fo t) (fr t) (frc t) (fx t) (fd t).
Theorem reuse_two : exists t, TRUN t /\ ENV2 t /\ REST t /\
  (* the client's requests are [QS]; the same octets on the way *)
  map HC.text (hlog unit (t_e unit t)) = [t_exp; t_exp] /\
  at_place (p_out (p_of unit (h_s unit (t_e unit t)))) (25, 120) = at_place (p_out (p_of unit (h_s unit (t_e unit t)))) (145, 240) /\
  (* what the client read, for its requests 0 and 1 *)
  c_evs (t_k unit t) = [Ev 0 false (0, 25); Ev 0 true (25, 120); Ev 1 false (120, 145); Ev 1 true (145, 240)] /\
  (* HAProxy's records *)
  forwards (t_n unit t) = [(0, 0); (1, 1)] /\ relays (l_W (h_l unit (t_e unit t))) = [((0, 0), Relayed (0, 0)); ((0, 1), Relayed (0, 1)); ((0, 2), Relayed (0, 2)); ((0, 3), Relayed (0, 3))] /\
  Verdict (TSafe J) t /\
  (* the records the other way round *)
  Verdict (fun o => TViol J (swapped o) /\ JSafe h1p (ta (swapped o)) /\ JSafe h1p (tb (swapped o)) /\ Assoc J (swapped o)) t.
Proof.
  destruct two_states as (tq & tb0 & tf & ta0 & tu & D & _ & _ & (_ & Sf & Pf & Cf) & _). destruct (D tf ltac:(cbn; tauto)) as (R & E). exists tf. pose proof (safe_two tf R E Sf) as Vd.
  assert (Lg : map HC.text (hlog unit (t_e unit tf)) = [t_exp; t_exp]) by (unfold hlog; rewrite (proj1 Pf); exact u6_log). assert (Ln : length (hlog unit (t_e unit tf)) = 2) by (rewrite <- (length_map HC.text), Lg; reflexivity).
  assert (Lw : l_W (h_l unit (t_e unit tf)) = W5) by (rewrite (proj2 Pf); exact u6_W).
  destruct (proj1 Vd) as (v0 & _ & X0 & _). do 3 (split; [assumption|]). split; [exact Lg|]. split; [rewrite (proj1 Pf); vm_compute; reflexivity|]. split; [rewrite Cf; reflexivity|].
  split; [unfold forwards; rewrite (att_all unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls QS [] cxh HapStops.cf_stops rstrict tf R E v0 X0 Sf), Ln; reflexivity|]. split; [rewrite Lw; reflexivity|]. split; [exact Vd|]. split; [exact (proj1 Vd)|].
  intros v1 v2 X1 X2. pose proof (proj2 Vd v1 v2 X1 X2) as S. destruct (tsafe_hops J _ S) as (H1 & H2). destruct S as ((A1 & A2 & A3 & _) & _).
  assert (As : Assoc J (swapped (Ex2 tf v1 v2))).
  { split; [reflexivity|]. assert (Rl : l_R (h_l unit (t_e unit tf)) = R2) by (rewrite (proj2 Pf); exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 shows)))))))).
    destruct (r_b_there unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls QS [] cxh rstrict tf R E v2 X2 1 (nth 1 R2 (Ev 0 true (0, 0)))) as (x & Ix & Sx); [rewrite Rl; reflexivity|].
    destruct (r_b unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls QS [] cxh rstrict tf R E v2 X2 x Ix) as (k & r & Er & Kx & Sx' & _). rewrite Sx in Sx'. injection Sx' as <-. rewrite Rl in Er. vm_compute in Er. injection Er as <-.
    exists (Wr (0, 1) (Some 0) (v_ans v1 1)), (0, 1), x, 0, 0. split; [|split; [reflexivity|split; [|split; [exact Ix|split; [exact Sx|split; [exact Kx|]]]]]].
    - apply wrote. exists 1. eexists. split; [apply HccTwoLook.bw_r; exists (Ev 0 true (25, 120)); split; [rewrite Lw; reflexivity|reflexivity]|reflexivity].
    - cbn [wi]. change (fr (swapped (Ex2 tf v1 v2))) with (relays (l_W (h_l unit (t_e unit tf)))). rewrite Lw. right. left. reflexivity.
    - intros [Q|[Q|[]]]; discriminate Q. }
  split; [split; [|right; right; right; left; exact As]|split; [exact H1|split; [exact H2|exact As]]].
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. cbn [swapped fq]. constructor; [intros [Q|[]]; discriminate Q|]. constructor; [intros []|constructor].
Qed.
