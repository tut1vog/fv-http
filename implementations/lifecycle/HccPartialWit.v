(** * IV718, IV720: both programs in the middle of a request

    One client connection with a HEAD and three POSTs.  HAProxy has read
    three requests and sent all three on; nginx has answered two.  HAProxy
    is at one of five points of the fourth request ([HapPartialWit]), nginx
    at one of four of the third ([NgxPartialWit]), in any combination.
    [partial_run]: all premises of [HccPartial] hold at once, both intervals
    are the expected ones, and the verdict is [HCCv1.Safe], with nothing said
    about an interval by the observer.

    In all of them octets of the next request have arrived on either
    connection ([h0 + 9], [n3 + np + 20]).  In the states [None] and
    [Unread] the interval is [None] all the same: they are in a buffer, and
    were not read.

    Runs of function models; no octet of them was sent to a real program.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RHccI RHop2 RResp5.
From FvHttp Require HCCv1 SNTarget.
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
From IVLife Require Import HccPartial NgxPartialWit HapPartialWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.


(** ** HAProxy's streams and responses: the third request is on nginx's
    connection, its response is not there *)
Definition cmds4 : list pcmd := cmds3 ++ [MBack KDetach; MNext; MFree 3; MRead 3 h_post; MTake] ++ write_out 9.
Theorem hap_four f : Front3 f -> exists p, plog true unit f p log3 /\ p_out p = out3 /\ p_in p = nhd ++ nt true /\ b_sent (p_back p) = t_head ++ t_post ++ t_post /\ b_log (p_back p) = [(phi0, h_head); (phi0, h_post); (phi0, h_post)].
Proof.
  intros F. destruct (pgo p0 [] cmds4) as [(p, l)|] eqn:E; [|exfalso; clear F; vm_compute in E; discriminate E].
  assert (R : plog true unit f p l).
  { refine (pgo_run unit f cmds4 p0 [] (p, l) (PL0 _ _ _) E (asked _ _ _ _ _ _)).
    - assert (X : fst (asks p0 cmds4) = [(0, h_head); (1, h_post); (2, h_post)]) by (clear; vm_compute; reflexivity). rewrite X. constructor; [exact (f3_one _ F)|constructor; [exact (f3_two _ F)|constructor; [exact (f3_three _ F)|constructor]]].
    - assert (X : snd (asks p0 cmds4) = [value_of m_head (rep true); value_of m_post (rep true)]) by (clear; vm_compute; reflexivity). rewrite X. constructor; [exact (value_out _ _ (rep_ok true))|constructor; [exact (value_out _ _ (rep_ok true))|constructor]]. }
  exists p. clear F. vm_compute in E. injection E as Ep El. split; [subst l; exact R|]. clear R. subst p. repeat (split; [vm_compute; reflexivity|]). vm_compute. reflexivity.
Qed.

(** ** Both hops *)
Local Abbreviation B4 := (ser q_head ++ firstn 9 (ser q_post)).
Local Abbreviation us4 := [ser q_post].
Local Abbreviation rcv4 := (t_head ++ t_post ++ t_post).
Local Abbreviation JOINT := (Joint unit top CF kf 1024 (fun i => i = SI.new_request) calls4 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs4 us4 B4).
Local Abbreviation READING := (Reading unit top CF kf 1024 qs4 us4 [q_post]).
Lemma plain4 : Forall Plain qs4.
Proof. repeat constructor; try discriminate; vm_compute; reflexivity. Qed.
Theorem partial_joint : exists f p, forall (v1 : option point) (v2 : point), exists r nw j, JOINT f p [] j rcv4 log3 /\ READING f r nw j /\ p_out p = out3 /\
  HapPartial.hap_ip unit f nw = hap_at v1 /\ NgxPartial.ngx_ip j = ngx_at v2 /\ n3 + np + 20 <= length (j_got j) /\ h0 + 9 <= length (arrived unit f).
Proof.
  destruct front3 as (f & F). destruct (hap_four f F) as (p & R & Eo & Ei & Es & El). pose proof F as [F1 F2 F3 F4 F5 Ga F6 _ _ _]. destruct ngx_third as (e & T & Rp & Co & Run3).
  assert (LB : length B4 <= 1024) by (apply Nat.leb_le; vm_compute; reflexivity).
  assert (Sh : NgxHF.Short (concat (map HC.text [(phi0, h_head); (phi0, h_post); (phi0, h_post)]) ++ probe ++ probe)) by (unfold NgxHF.Short; vm_compute; discriminate).
  assert (Wr : Wrote unit qs4 f us4) by (exists (skipn 9 (ser q_post)); rewrite Ga; vm_compute; reflexivity).
  assert (Lb : d_stat unit (snd (x_end f)) = DBlk) by apply F5.
  destruct (simulated_log unit f p log3 R) as (y & k & a & nm & (Hr & _) & [_ _ _ _ _ _ _ _ (_ & _ & _ & Eb & _)]).
  set (t := mkHops unit f (y_x y) rcv4 e kept3).
  assert (Hp : Hops unit top CF kf 1024 (fun i => i = SI.new_request) calls4 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs4 us4 B4 t).
  { split; cbn [t t_front t_mid t_rcv t_ngx t_kept]; auto; [exact plain4|rewrite F2; reflexivity|exact (run_x _ _ _ _ (z_run _ _ _ _ _ (hrun_z _ _ _ _ _ _ _ Hr)))|rewrite Eb, Es; exists []; rewrite app_nil_r; reflexivity|unfold sent_texts; cbn [t t_mid]; rewrite Eb, El; exact Sh]. }
  pose proof (fun x X => proj1 (ok4 x X)) as K1. pose proof (fun x X => proj2 (ok4 x X)) as K2.
  destruct (ngx_values unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls4 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs4 us4 B4 t Hp) as (ds & Hd & _).
  assert (Ld : length ds = 2) by (rewrite (proj1 Hd), (proj1 (ngx_texts unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls4 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs4 us4 B4 t Hp)); reflexivity).
  destruct ds as [|d1 [|d2 [|? ?]]]; try discriminate Ld.
  assert (M1 : req_method d1 = m_head).
  { destruct (log_method unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls4 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs4 us4 B4 t Hp _ 0 d1 (phi0, h_head) Hd eq_refl) as (Q & _); [cbn [t t_mid]; rewrite Eb, El; reflexivity|]. rewrite <- Q. vm_compute. reflexivity. }
  assert (M2 : req_method d2 = m_post).
  { destruct (log_method unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls4 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs4 us4 B4 t Hp _ 1 d2 (phi0, h_post) Hd eq_refl) as (Q & _); [cbn [t t_mid]; rewrite Eb, El; reflexivity|]. rewrite <- Q. vm_compute. reflexivity. }
  destruct (proj2 Hd 0 d1 eq_refl) as (r1 & o1 & z1 & A1 & D1). destruct (proj2 Hd 1 d2 eq_refl) as (r2 & o2 & ? & ? & z2 & z2' & _ & A2 & D2). cbn [t t_ngx] in A1, A2.
  exists f, p. intros v1 v2. destruct (hap_fourth f v1 F) as (r & nw & Ah & W4 & _ & I1).
  destruct (Run3 d1 d2 ltac:(do 4 eexists; split; [exact A1|exact D1]) ltac:(do 4 eexists; split; [exact A2|exact D2]) M1 M2 v2) as (j & Rj & Lj & Wj & (zj & Ej) & Gl & Go & I2).
  exists r, nw, j. split; [|split; [|split; [exact Eo|]]].
  3: { repeat (split; [assumption|]). rewrite Ga. apply Nat.leb_le. vm_compute. reflexivity. }
  - split; auto.
    + exact plain4.
    + rewrite F2. reflexivity.
    + rewrite Es. exists []. rewrite app_nil_r. reflexivity.
    + rewrite El. exact Sh.
    + exists zj. exact Ej.
    + exists []. rewrite app_nil_r, Wj, Ei. reflexivity.
  - split; [exact Ah|exact W4| | |exact Go].
    + exact (ConnSafe.sers_texts [q_post] ltac:(repeat constructor)).
    + intros w E. injection E as <-. split; [discriminate|vm_compute; reflexivity].
Qed.

(** The verdict: in each of the twenty states, for the numbers that
    [HccPartial.numbered] gives, and for any others
    ([HccPartial.partial_verdict]). *)
Theorem partial_run : exists f p, forall (v1 : option point) (v2 : point), exists r nw j, JOINT f p [] j rcv4 log3 /\ READING f r nw j /\
  HapPartial.hap_ip unit f nw = hap_at v1 /\ NgxPartial.ngx_ip j = ngx_at v2 /\ h0 + 9 <= length (arrived unit f) /\ n3 + np + 20 <= length (j_got j) /\
  exists t y ay n an ds o e2 Wu Wc Rc,
    Numbering unit top CF kf 1024 (fun i => i = SI.new_request) calls4 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs4 us4 B4 f p j rcv4 log3 t y ay n an ds /\
    PObserved unit qs4 us4 t y (p_out p) n ds log3 p j nw [q_post] o e2 2 cxh out3 [] Wu Wc Rc /\
    HCCv1.Safe (hcc_ctl y ay n an o e2 2 cxh Wu Wc Rc) /\ ip o = hap_at v1 /\ ip (up e2) = ngx_at v2.
Proof.
  destruct partial_joint as (f & p & X). exists f, p. intros v1 v2. destruct (X v1 v2) as (r & nw & j & J & Re & Eo & I1 & I2 & L2 & L1).
  exists r, nw, j. split; [exact J|]. split; [exact Re|]. split; [exact I1|]. split; [exact I2|]. split; [exact L1|]. split; [exact L2|].
  pose proof (fun x X => proj1 (ok4 x X)) as K1. pose proof (fun x X => proj2 (ok4 x X)) as K2.
  destruct (numbered unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls4 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls _ _ _ _ _ _ _ _ _ J) as (t & y & ay & n & an & ds & N).
  destruct (partial_exists unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls4 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls _ _ _ _ _ _ _ _ _ _ _ Re t y ay n an ds 2 cxh out3 [] N) as (o & e2 & Wu & Wc & Rc & O & _).
  { repeat constructor; first [apply head_dom|apply post_dom]. } { rewrite app_nil_r. exact Eo. } { cbn. lia. } { repeat constructor. }
  { intros [|[|i]] q E; [injection E as <-..|destruct i; discriminate E]; apply Nat.leb_le; vm_compute; reflexivity. }
  exists t, y, ay, n, an, ds, o, e2, Wu, Wc, Rc. split; [exact N|]. split; [exact O|].
  destruct (partial_verdict unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads HapStops.cf_stops cap_ok _ calls4 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls _ _ _ _ _ _ _ _ _ _ _ _ J Re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N O) as (_ & _ & S & _).
  split; [apply S; split; [repeat constructor|constructor; [vm_compute; reflexivity|constructor]]|].
  destruct O as (_ & _ & _ & _ & _ & _ & _ & _ & P1 & P2). destruct N as [(_ & Ef & _) _ _ _ _]. rewrite P1, P2, Ef. auto.
Qed.
