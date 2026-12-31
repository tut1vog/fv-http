(** * IV1276 (file OverWit): the premises of [OverNgx] are met

    The history is that of [WholeWit.two_whole]: a HEAD and a POST on one
    connection, through the proxy to the origin, and both responses read.

    - [over_two] (IV1276): at its end both connections are over and keep the
      connection after the first exchange, so each has its execution of
      [TRMade1.RRun].  In it the client uses octet [n1], the first of the
      second response, for the second request.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRRelay TRLinks TRMade1 TRHop QARead HFXInst.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require NgxProxy.
From DMJoint Require PairRun PairTwo.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun ClientOwn WholeLined ConnSide PledgeSame OneConn OverConn OverText OverNgx WholeConn WholeWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import PairRun PairTwo.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation wtext := NgxNormal.wtext.

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cw := (cw ro lv).
Local Abbreviation whole := (whole cdp cdr hostb).
Local Abbreviation Dom := (Domain_w cdp cdr hostb).
Local Abbreviation Whist := (whist cw cdp cdr hostb).
Lemma host_there : hostb <> []. Proof. discriminate. Qed.
Section THIS.
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : Whist h M) (Do : Dom (h M)) (La : Last (h M)).
Local Abbreviation G := (Upto_w cw cdp cdr hostb h M).
Local Abbreviation Lw := (whole_lined cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do).
Lemma by_joint f : PairFacts.jsays cdp cdr hostb (w_j (h M)) f -> G M f. Proof. intros X. split; [apply le_n|left; exact X]. Qed.
Lemma by_client f : client_facts cw t3 (kof t3) f -> G M f. Proof. destruct La as (Et & Ek & _). intros X. split; [apply le_n|right]. rewrite Et, Ek. exact X. Qed.
Lemma lives_two s : methods s [mhead; NgxNormal.wpost] -> len (D.s_lives s) = 2. Proof. intros Q. exact (Forall2_length Q). Qed.
Lemma heard_all cd s i : len (D.s_lives s) = 2 -> i < 2 -> exists a z, req_at cd s i = Some (a, z, Complete, true).
Proof. intros Q L. unfold req_at. destruct (nth_error (D.s_lives s) i) eqn:N; [eauto|]. apply nth_error_None in N. lia. Qed.
Lemma said_two s i : D.s_resp s = [D.OutEv 0 true wdown D.Whole; D.OutEv 1 true wtext D.Whole] -> i < 2 -> (exists a z g, resp_at s i = Some (a, z, g, true)) /\ option_map D.e_no (nth_error (D.s_resp s) i) = Some i.
Proof. intros Q L. unfold resp_at. rewrite Q. destruct i as [|[|i]]; [| |lia]; (split; [do 3 eexists; reflexivity|reflexivity]). Qed.
Lemma down_closed : Closed_out G Down.
Proof.
  destruct La as (Et & Ek & Bo). apply (closed_by G Down M 2 2 Lw (firm_down cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do)).
  - intros k i a z P. destruct (put_whose cw cdp cdr hostb h M H _ _ _ _ _ _ _ P) as [(_ & Q)|(_ & _ & _ & _ & x & N & _)]; [destruct (Q eq_refl)|]. rewrite Et in N. change 2 with (len (starts_of t3)). apply nth_error_Some. congruence.
  - intros i Li. destruct (heard_all cdp _ i (lives_two _ (proj1 (bo_methods _ Bo))) Li) as (a & z & Q). exists a, z, true. apply by_joint. exact Q.
  - intros k i a z g fin P. apply (put_later cw cdp cdr hostb h M H) in P as (z' & g' & P). apply (resp_down cw cdp cdr hostb h M H) in P as (_ & P). apply resp_in in P as (e & N & _). rewrite (proj1 (bo_down _ Bo)) in N. change 2 with (len [D.OutEv 0 true wdown D.Whole; D.OutEv 1 true wtext D.Whole]). apply nth_error_Some. congruence.
  - intros [|[|i]] Li; [exists 0, n1, true|exists n1, (n1 + n2), true|lia]; apply by_client; left; (split; [reflexivity|]); [exists 0|exists 1]; vm_compute; reflexivity.
  - intros j Lj. destruct (said_two _ j (proj1 (bo_down _ Bo)) Lj) as ((a & z & g & Q) & An). exists j, a, z, g. split; apply by_joint; [exact Q|exact An].
Qed.
Lemma up_closed : Closed_out G (Up 0).
Proof.
  destruct La as (Et & Ek & Bo). apply (closed_by G (Up 0) M 2 2 Lw (firm_up cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do 0)).
  - intros k i a z P. apply (last_line cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do) in P; [|discriminate]. destruct (put_whose cw cdp cdr hostb h M H _ _ _ _ _ _ _ P) as [((_ & J) & _)|(Q & _)]; [|discriminate Q].
    unfold PairFacts.jsays in J. cbn [PairFacts.says put] in J. unfold on_conn in J. rewrite (proj1 (bo_conn _ Bo)) in J. destruct i as [|[|i]]; [lia|lia|]. destruct i; discriminate J.
  - intros i Li. destruct (heard_all cdr _ i (lives_two _ (proj2 (bo_methods _ Bo))) Li) as (a & z & Q). exists a, z, true. apply by_joint. exact Q.
  - intros k i a z g fin P. apply (put_later cw cdp cdr hostb h M H) in P as (z' & g' & P). apply (resp_up cw cdp cdr hostb h M H) in P as (_ & _ & P). apply resp_in in P as (e & N & _). rewrite (proj1 (bo_origin _ Bo)) in N. change 2 with (len [D.OutEv 0 true wdown D.Whole; D.OutEv 1 true wtext D.Whole]). apply nth_error_Some. congruence.
  - intros i Li. assert (Q : exists a z, on_conn (jo_px (w_j (h M))) 0 None (fun u => rd_at u i) = Some (a, z, Complete, true)) by (unfold on_conn; rewrite (proj1 (bo_conn _ Bo)); destruct i as [|[|i]]; [do 2 eexists; reflexivity|do 2 eexists; reflexivity|lia]).
    destruct Q as (a & z & Q). exists a, z, true. apply by_joint. exact Q.
  - intros j Lj. destruct (said_two _ j (proj1 (bo_origin _ Bo)) Lj) as ((a & z & g & Q) & An). exists j, a, z, g. split; apply by_joint; [exact Q|exact An].
Qed.
(** What was sent keeps the connection. *)
Lemma goes_on_two px q1 u1 q2 u2 : req_method q1 = mhead -> ReqPersists px q1 -> Keeps px [(q1, u1); (q2, u2)] [D.OutEv 0 true wdown D.Whole; D.OutEv 1 true wtext D.Whole].
Proof.
  intros Mq P. constructor.
  - intros [|[|j]] q u N L; cbn in N, L; [injection N as <- _; exact P|lia|lia].
  - intros e q u [<-|[<-|[]]] _ N L; cbn in N, L |- *; [|lia]. injection N as <- _. rewrite Mq. rewrite (proj1 (proj2 head_response)). apply final_goes; [exact NgxNormal.wresp_ok|vm_compute; reflexivity|reflexivity].
Qed.
Lemma down_keeps px : Keeps px [(rq1, cl1); (rq2, cl2)] (gave_on cdp cdr hostb Down (h M)).
Proof. destruct La as (_ & _ & Bo). cbn [gave_on]. rewrite (proj1 (bo_down _ Bo)). apply goes_on_two; [vm_compute; reflexivity|]. apply persists_iff. split; [vm_compute; reflexivity|left; vm_compute; lia]. Qed.
Definition uq1 : request := Eval vm_compute in match Exec.spec strict up1 with OAccept q _ _ => q | _ => no_req end.
Lemma up_kept px : Both (w_j (h M)) -> exists qu, asked_on cdp cdr hostb (Up 0) (h M) qu /\ len qu = 2 /\ Keeps px qu (gave_on cdp cdr hostb (Up 0) (h M)).
Proof.
  intros Bo. destruct (asked_all cdp hostb cdp_contracts host_there _ (dom_proxy _ _ _ _ Do) (proj2 Do)) as (qs & Q).
  assert (As : asked (jo_px (w_j (h M))) = [a1; a2]) by (unfold asked; rewrite (proj1 (bo_conn _ Bo)); reflexivity). rewrite As in Q. inversion Q as [|? q1 ? l1 Q1 Q2]; subst. inversion Q2 as [|? q2 ? l2 Q3 Q4]; subst. inversion Q4; subst.
  assert (Wr : Writes [(q1, X.a_text a1); (q2, X.a_text a2)]).
  { intros [|[|[|j]]] q w N; cbn in N; try discriminate N; injection N as <- <-; [destruct (mo_text _ _ _ _ Q1) as (cl & U)|destruct (mo_text _ _ _ _ Q3) as (cl & U)];
      (eapply writes_one; [exact U|vm_compute; reflexivity|vm_compute; reflexivity|apply req_text; vm_compute; reflexivity]). }
  destruct (Wr 0 _ _ eq_refl) as (cl & U).
  exists [(q1, X.a_text a1); (q2, X.a_text a2)]. split; [split; [rewrite As; constructor; [split; [reflexivity|exact Q1]|constructor; [split; [reflexivity|exact Q3]|constructor]]|exact Wr]|]. split; [reflexivity|]. cbn [gave_on]. rewrite (proj1 (bo_origin _ Bo)).
  change (X.a_text a1) with up1 in U. assert (V : ReqOctets strict up1 uq1 false) by (apply req_text; vm_compute; reflexivity).
  destruct (req_one_cut _ _ _ _ _ _ _ _ _ (proj2 U []) (proj2 V [])) as (_ & (E1 & _ & E3 & E4 & _)). apply goes_on_two; [rewrite E1; vm_compute; reflexivity|].
  unfold ReqPersists. rewrite E3. apply P_11; [rewrite (HFDuplex.says_close_sim _ _ E4); vm_compute; reflexivity|vm_compute; lia].
Qed.
Lemma up_keeps px : exists qu, asked_on cdp cdr hostb (Up 0) (h M) qu /\ len qu = 2 /\ Keeps px qu (gave_on cdp cdr hostb (Up 0) (h M)).
Proof. exact (up_kept px (proj2 (proj2 La))). Qed.
(** Octet [n1] is used for the second request, by the client and by nginx. *)
Lemma second_used u : u = Down \/ u = Up 0 -> Used_c G u tt n1 1.
Proof.
  destruct La as (_ & _ & Bo). intros [-> | ->]; exists M, 1, n1, (n1 + n2), Complete, true; (split; [|split; [vm_compute; lia|]]).
  - apply by_client. left. split; [reflexivity|]. exists 1. vm_compute. reflexivity.
  - apply by_client. left. exists n1, (n1 + n2), true. vm_compute. reflexivity.
  - apply by_joint. unfold PairFacts.jsays. cbn [PairFacts.says got]. unfold on_conn. rewrite (proj1 (bo_conn _ Bo)). reflexivity.
  - apply by_joint. unfold PairFacts.jsays. cbn [PairFacts.says]. unfold took_for, on_conn. rewrite (proj1 (bo_conn _ Bo)). reflexivity.
Qed.
End THIS.
(** IV1276 *)
Theorem over_two cc sc : c_persist cc = true -> k_persist sc = true -> k_lv sc = Must -> exists h M, Whist h M /\ Dom (h M) /\ forall u, u = Down \/ u = Up 0 ->
  let G := Upto_w cw cdp cdr hostb h M in Closed_out G u /\
  exists t b, TRMade1.RRun (QARead.std sc) cc sc t b /\ Same_seen (QARead.std sc) cc sc G u t /\ TRMade1.Takes t n1 1 /\ ~ TRRelay.Desync_on (conn_side G u) /\ ~ TRRelay.Desync_on (TRLinks.pledge1 (QARead.std sc) cc sc t).
Proof.
  intros Pc Pd Lv. destruct (two_whole ro lv) as (h & M & H & Do & La). exists h, M. split; [exact H|]. split; [exact Do|]. intros u Hu G.
  assert (Q : exists qu, asked_on cdp cdr hostb u (h M) qu /\ Closed_out G u /\ Keeps (k_proxy sc) qu (gave_on cdp cdr hostb u (h M))).
  { destruct Hu as [-> | ->].
    - exists [(rq1, cl1); (rq2, cl2)]. split; [|split; [exact (down_closed h M H Do La)|exact (down_keeps h M La _)]]. cbn [asked_on]. rewrite (proj1 La). vm_compute. reflexivity.
    - destruct (up_keeps h M Do La (k_proxy sc)) as (qu & A & _ & K). exists qu. split; [exact A|split; [exact (up_closed h M H Do La)|exact K]]. }
  destruct Q as (qu & A & Co & K). split; [exact Co|]. destruct (ngx_expressed cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M cc sc u qu H Do Pc Pd Lv A Co K) as (t & b & R & Sm & (V1 & _) & N).
  exists t, b. split; [exact R|]. split; [exact Sm|]. split; [exact (proj1 (ss_used _ _ _ _ _ _ Sm n1 1) (second_used h M La u Hu))|]. split; [|exact N]. intros X. exact (N (V1 X)).
Qed.
End WIT.
