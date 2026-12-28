(** * IV881 to IV887: the general theorems of [HccXSafe], on states of runs

    Nine states of two runs with the same programs, contracts and requests:
    [HccEarlyRun.run_all] ([a] to [g]) and [HccPlainRun.run_plain] ([p],
    [q]).  Each is in the domain ([Run], [Env]) and has views.  The verdicts
    are not computed from an observation here, as in [HccXRun]: they come from
    the general theorems, by whether the state is [Settled].

    | state | settled | verdict |
    | [q]: the body read by the handler, then the response | yes | Safe |
    | [b]: the response first, the body discarded | yes | Safe |
    | [c]: the same, and the connection kept | yes | Safe |
    | [f]: a second, identical request on that connection | yes | Safe |
    | [p]: the 100 out, no body and no response | no | Gap |
    | [a], [d]: a response, its body not sent by the client | no | Gap |
    | [e]: the body with HAProxy, not with nginx | no | Gap |
    | [g]: the connection closed on the body | no | Gap |

    [closed_stays_gap] (IV-F208): once nginx has closed on a body, each later
    state is a gap, as long as it is in the domain.

    [f_apart]: in [f] the two requests have the same octets, and so have the
    two responses; each response is still for its own request.

    Runs of function models; no octet of them was sent to a real program. *)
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

Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation Ex := (seen unit []).
Local Abbreviation VIEWS := (Views unit cxh []).
Local Abbreviation ENV := (Env unit 1024 hd2 [q_exp; q_exp] [] cxh).
Local Abbreviation SETTLED := (Settled unit).

(** ** The general theorems for these programs *)
Lemma exp_dom : Forall (Dom cxh) [q_exp; q_exp].
Proof. assert (D : Dom cxh q_exp) by (split; vm_compute; reflexivity). constructor; [exact D|constructor; [exact D|constructor]]. Qed.
Theorem never_here e v wc : Erun2 e -> ENV e -> VIEWS e v -> ~ HViol (Ex true wc e v).
Proof. exact (never_viol unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls _ _ _ e v wc). Qed.
Theorem verdict_here e v : Erun2 e -> ENV e -> VIEWS e v -> (SETTLED e /\ HSafe (Ex true true e v)) \/ (~ SETTLED e /\ HGap (Ex true true e v)).
Proof. exact (two_verdicts unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls _ _ _ e v). Qed.
Theorem views_here e : Erun2 e -> ENV e -> exists v, VIEWS e v.
Proof. exact (views_there unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls _ _ _ e). Qed.

(** ** Which states are settled *)
Lemma settled_at e x log n R i ls : Hap_at e x -> Shows x log n R i -> j_lives (nj unit e) = ls -> (SETTLED e <-> length ls = length log /\ forallb (fun k => fin_of k R) (seq 0 (length log)) = true).
Proof.
  intros (P & L) (S1 & _ & S3 & _) <-. unfold Settled, hlog. rewrite P, L. unfold logs in S1. rewrite S1, S3. rewrite forallb_forall. split; intros (A & B); (split; [exact A|]).
  - intros k Ik. apply fin_is, B. apply in_seq in Ik. lia.
  - intros k Lk. apply fin_is, B. apply in_seq. lia.
Qed.
Local Transparent Y1 Y2 Y3 Y4 Y5 Y6.
Lemma plain_shows : Shows Y3 [mP] n_th [Ev 0 false (0, 25)] s100 /\ Shows Y6 [mW] n_t R1 i2.
Proof. unfold Shows. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Local Opaque Y1 Y2 Y3 Y4 Y5 Y6.

(** ** The states *)
Theorem states : exists a b c d e f g p q,
  (Erun2 a /\ go a b /\ go b c /\ go c d /\ go d e /\ go e f /\ go a g) /\ (Erun2 p /\ go p q) /\
  (* each is in the domain, and has views *)
  (forall x, In x [a; b; c; d; e; f; g; p; q] -> Erun2 x /\ ENV x /\ exists v, VIEWS x v) /\
  (* IV881: the body for the handler, then the response *)
  ((forall h r, Went h 0 r (x_f (h_n unit q)) <-> h = Processed /\ (Z.of_nat (length th) <= r < Z.of_nat (length t_exp))%Z) /\ x_e (h_n unit p) = [Tev 0 false s100] /\ x_e (h_n unit q) = EA) /\
  (* IV882: the response, then the body discarded *)
  (NgxEarly.early (nj unit a) = true /\ (forall h r, Went h 0 r (x_f (h_n unit b)) <-> h = Discarded /\ (Z.of_nat (length th) <= r < Z.of_nat (length t_exp))%Z)) /\
  (* IV883: the connection kept, and used again *)
  (j_cur (nj unit c) = None /\ j_over (nj unit c) = false /\ length (j_lives (nj unit f)) = 2) /\
  (* IV885: a body on its way *)
  (h_c unit a = hd2 /\ h_c unit d = (hd2 ++ bd) ++ hd2 /\ h_c unit e = all_c /\ h_n unit e = h_n unit d) /\
  (* IV886: closed on the body *)
  (h_c unit g = hd2 /\ j_over (nj unit g) = true /\ x_f (h_n unit g) = [FShut]) /\
  (* what is settled *)
  (forall x, In x [b; c; f; q] -> SETTLED x) /\ (forall x, In x [a; d; e; g; p] -> ~ SETTLED x) /\
  (Hap_at f U6 /\ x_e (h_n unit f) = E5).
Proof.
  destruct run_all as (a & b & c & d & e & l1 & o & cc & (Ra & G1 & G2 & G3 & G4 & (Ha1 & Ha2 & _ & Ha4 & Ha5 & _ & Ha7) & (Hb1 & _ & _ & Hb4 & Hb5 & Hb6 & _ & _ & Hb9) & (Hc1 & _ & Hc3 & Hc4) & (Hd1 & _ & _ & Hd4 & Hd5 & _ & Hd7 & Hd8 & _ & _ & _ & Sd) & (He1 & He2 & _ & Tw)) &
    (Pa & Pb & Pc & Pd & Pe) & _ & _ & _ & (_ & Sa & Sb & Sc & Se) & _ & _ & (_ & _ & Vc) & _ & _ & _ & (f & l2 & o2 & G5 & Hf1 & _ & Pf & _ & _ & Hf5 & Hf6 & _ & _ & _ & _ & _ & Sf) & (g & o3 & G6 & Hg1 & _ & Pg & _ & Hg5 & Vg & Hg6 & _ & _ & _ & _ & Sg)).
  destruct run_plain as (p & q & l & Rp & G7 & (_ & _ & _ & Hp4 & _ & Hp6 & Pp & Sp) & (_ & _ & _ & _ & Hq5 & Hq6 & _ & Hq8 & Pq & Sq)).
  pose proof (go_run _ _ Ra G1) as Rb. pose proof (go_run _ _ Rb G2) as Rc. pose proof (go_run _ _ Rc G3) as Rd. pose proof (go_run _ _ Rd G4) as Re. pose proof (go_run _ _ Re G5) as Rf. pose proof (go_run _ _ Ra G6) as Rg. pose proof (go_run _ _ Rp G7) as Rq.
  destruct shows as (S2 & S4 & S5 & T4 & T6). destruct plain_shows as (Y3s & Y6s).
  assert (He6 : j_lives (nj unit e) = [l1]) by (unfold nj; rewrite He2; exact Hd7).
  exists a, b, c, d, e, f, g, p, q. split; [repeat split; assumption|]. split; [split; assumption|]. split.
  { assert (D : forall x, Erun2 x -> Scene unit 1024 hd2 [q_exp; q_exp] [] (gof unit x) -> Erun2 x /\ ENV x /\ exists v, VIEWS x v) by (intros x R S; assert (En : ENV x) by (split; [exact S|exact exp_dom]); split; [exact R|split; [exact En|exact (views_here x R En)]]).
    intros x I. repeat (destruct I as [<-|I]; [apply D; assumption|]). destruct I. }
  split; [split; [exact Hq8|split; assumption]|]. split; [split; assumption|]. split; [split; [exact Hc1|split; [exact Vc|unfold nj; rewrite Hf6; reflexivity]]|]. split; [repeat split; assumption|]. split; [repeat split; assumption|].
  split; [|split; [|split; assumption]].
  - intros x I. destruct I as [<-|[<-|[<-|[<-|[]]]]]; [apply (settled_at _ _ _ _ _ _ _ Pb S4 Hb6)|apply (settled_at _ _ _ _ _ _ _ Pc S5 Hc3)|apply (settled_at _ _ _ _ _ _ _ Pf T6 Hf6)|apply (settled_at _ _ _ _ _ _ _ Pq Y6s Hq6)]; split; vm_compute; reflexivity.
  - intros x I. destruct I as [<-|[<-|[<-|[<-|[<-|[]]]]]]; intros S;
      [apply (settled_at _ _ _ _ _ _ _ Pa S2 Ha7) in S|apply (settled_at _ _ _ _ _ _ _ Pd T4 Hd7) in S|apply (settled_at _ _ _ _ _ _ _ Pe T6 He6) in S|apply (settled_at _ _ _ _ _ _ _ Pg S2 Hg6) in S|apply (settled_at _ _ _ _ _ _ _ Pp Y3s Hp6) in S]; destruct S as (S & _); discriminate S.
Qed.
(** The verdicts, with every views that fit. *)
Theorem verdicts : exists a b c d e f g p q,
  (Erun2 a /\ go a b /\ go b c /\ go c d /\ go d e /\ go e f /\ go a g /\ Erun2 p /\ go p q) /\
  (forall x, In x [q; b; c; f] -> (exists v, VIEWS x v) /\ forall v, VIEWS x v -> HSafe (Ex true true x v)) /\
  (forall x, In x [a; d; e; g; p] -> (exists v, VIEWS x v) /\ forall v, VIEWS x v -> HGap (Ex true true x v)).
Proof.
  destruct states as (a & b & c & d & e & f & g & p & q & (R1' & R2' & R3' & R4' & R5' & R6' & R7') & (R8 & R9) & D & _ & _ & _ & _ & _ & Y & N & _). exists a, b, c, d, e, f, g, p, q. split; [repeat (split; [assumption|]); assumption|]. split.
  - intros x I. destruct (D x) as (Rx & Ex' & Vx); [cbn in *; tauto|]. split; [exact Vx|]. intros v V. destruct (verdict_here x v Rx Ex' V) as [(_ & S)|(S & _)]; [exact S|]. destruct S. apply Y. cbn in *. tauto.
  - intros x I. destruct (D x) as (Rx & Ex' & Vx); [cbn in *; tauto|]. split; [exact Vx|]. intros v V. destruct (verdict_here x v Rx Ex' V) as [(S & _)|(_ & S)]; [|exact S]. exfalso. revert S. apply N. cbn in *. tauto.
Qed.

(** ** Two requests with the same octets (IV884) *)
Theorem f_apart : exists f n, Erun2 f /\ ENV f /\ SETTLED f /\ map HC.text (hlog unit f) = [t_exp; t_exp] /\
  nlog unit Q1 kf 1024 (begin unit Q1 false hd2) (h_s unit f) (h_l unit f) n /\
  nth_error (l_W (h_l unit f)) 1 = Some (Ev 0 true (25, 120), Some 1) /\ nth_error (l_W (h_l unit f)) 3 = Some (Ev 1 true (145, 240), Some 3) /\
  (exists x1 x3, nth_error (x_e (h_n unit f)) 1 = Some x1 /\ nth_error (x_e (h_n unit f)) 3 = Some x3 /\ t_txt x1 = t_txt x3) /\
  (Forwarded unit [q_exp; q_exp] (gof unit f) n 0 0 /\ GeneratedFor unit [] [q_exp; q_exp] (gof unit f) 1 0 /\ DeliveredFor unit (gof unit f) (Ev 0 true (25, 120)) 1 0) /\
  (Forwarded unit [q_exp; q_exp] (gof unit f) n 1 1 /\ GeneratedFor unit [] [q_exp; q_exp] (gof unit f) 3 1 /\ DeliveredFor unit (gof unit f) (Ev 1 true (145, 240)) 3 1).
Proof.
  destruct states as (a & b & c & d & e & f & g & p & q & _ & _ & D & _ & _ & _ & _ & _ & Y & _ & (Pf & Ef)). destruct (D f ltac:(cbn; tauto)) as (Rf & Nf & (v & Vf)). pose proof (Y f ltac:(cbn; tauto)) as Sf.
  destruct (settled_whose unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Sends2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same NgxHFWitness.calls _ _ _ f v Rf Nf Vf Sf) as (_ & n & Nl & Wh).
  destruct Pf as (Pf & Lf). assert (E1 : nth_error (l_W (h_l unit f)) 1 = Some (Ev 0 true (25, 120), Some 1)) by (rewrite Lf, u6_W; reflexivity). assert (E3 : nth_error (l_W (h_l unit f)) 3 = Some (Ev 1 true (145, 240), Some 3)) by (rewrite Lf, u6_W; reflexivity).
  exists f, n. do 3 (split; [assumption|]). split; [unfold hlog; rewrite Pf; exact u6_log|]. do 3 (split; [assumption|]). split; [do 2 eexists; rewrite Ef; split; [reflexivity|split; reflexivity]|]. split.
  - destruct (Wh _ _ _ E1) as (k & Fk & Gk & Dk). assert (k = 0) as -> by (destruct Gk as (te & Et & <- & _); change (g_e unit (gof unit f)) with (x_e (h_n unit f)) in Et; rewrite Ef in Et; injection Et as <-; reflexivity). auto.
  - destruct (Wh _ _ _ E3) as (k & Fk & Gk & Dk). assert (k = 1) as -> by (destruct Gk as (te & Et & <- & _); change (g_e unit (gof unit f)) with (x_e (h_n unit f)) in Et; rewrite Ef in Et; injection Et as <-; reflexivity). auto.
Qed.

(** ** Closed on a body (IV-F208)

    [HccXRun.closed_never_safe] and [never_viol] together.  [ENV] and [VIEWS]
    are asked of the later state, and are not shown to last. *)
Theorem closed_stays_gap g g' v : Erun2 g -> j_over (nj unit g) = true -> NgxPartial.ngx_ip (nj unit g) <> None -> go g g' -> ENV g' -> VIEWS g' v -> HGap (Ex true true g' v).
Proof.
  intros R Ov N G En Vw. destruct (verdict_here g' v (go_run _ _ R G) En Vw) as [(_ & S)|(_ & S)]; [|exact S].
  destruct (closed_never_safe g g' Ov N G true true v S).
Qed.
(** For the closed state of [run_all], with a later state in the domain: the
    client sends the body after nginx has closed. *)
Theorem closed_gaps : exists g g1, Erun2 g /\ x_f (h_n unit g) = [FShut] /\ j_over (nj unit g) = true /\ go g g1 /\ h_c unit g = hd2 /\ h_c unit g1 = hd2 ++ bd /\
  (ENV g /\ exists v, VIEWS g v) /\ (ENV g1 /\ exists v, VIEWS g1 v) /\ forall g' v, go g g' -> ENV g' -> VIEWS g' v -> HGap (Ex true true g' v).
Proof.
  destruct run_all as (a & b & c & d & e & l1 & o & cc & (Ra & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (g & o3 & G6 & Hg1 & _ & _ & _ & Hg5 & Vg & _ & _ & _ & _ & Ip & Sg)).
  pose proof (go_run _ _ Ra G6) as Rg. assert (S1 : starts (hd2 ++ bd) all_c) by (exists (hd2 ++ bd); unfold all_c; rewrite <- !app_assoc; reflexivity).
  destruct g as [c0 s l r n]. cbn [h_c h_n] in *. subst c0. pose proof (go_client hd2 s l r n bd S1) as G1.
  assert (E0 : ENV (Est unit hd2 s l r n)) by (split; [exact Sg|exact exp_dom]).
  assert (E1 : ENV (Est unit (hd2 ++ bd) s l r n)).
  { split; [|exact exp_dom]. destruct Sg as [A1 A2 _ A4 A5 A6 A7 A8 A9]. split; first [assumption|apply writes_qs; exact S1]. }
  exists (Est unit hd2 s l r n), (Est unit (hd2 ++ bd) s l r n). do 3 (split; [assumption|]). split; [exact G1|]. do 2 (split; [reflexivity|]).
  split; [split; [exact E0|exact (views_here _ Rg E0)]|]. split; [split; [exact E1|exact (views_here _ (go_run _ _ Rg G1) E1)]|].
  intros g' v G En Vw. refine (closed_stays_gap _ g' v Rg Vg _ G En Vw). unfold nj. cbn [h_n]. rewrite Ip. discriminate.
Qed.
