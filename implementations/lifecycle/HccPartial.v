(** * IV711 to IV719: what each program is reading, from its own state

    In [HccJoint.joint_observed] the reading in progress is chosen by whoever
    observes: none, or all octets that have arrived ([HccLife.Begun_client],
    [Begun_server]).  Here it is computed:
    - at HAProxy's client connection by [HapPartial.hap_ip], from the state
      of the parser ([HapPartial.Ahead]: the state, reached by the program's
      steps, and the octets received since the last request was complete);
    - at nginx's connection by [NgxPartial.ngx_ip], from [NgxJoint.jst].

    [Reading] is what is added to [HccJoint.Joint]: that HAProxy's parser has
    come to this state, on the octets that the client wrote, and the domain
    of the next message on either connection.  It names no message that is
    being read, and does not say that a reading fits one.

    - [client_reading], [server_reading] (IV712, IV713): [IpOK] and [Fits] of
      both intervals, proved;
    - [kernel_begun] (IV714): the message nginx is reading is one that has
      begun on the wire.  [on_wire] is the number of these, and is the one
      cut at which the observation is taken; it was a free [m];
    - [silent_client], [silent_server] (IV715): when an interval is [None];
    - [partial_verdict], [partial_exists] (IV716, IV719): the verdicts, for
      both intervals as computed, and that there is such an observation for
      every numbering of the run.  No condition on [ip] is left;
    - [numbers_free] (IV717): two observations of the same run have the same
      intervals and the same verdict, whatever numbers they chose.
    No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser SpRun HSExec HFOctets.
From FvHttp Require Import RHccI RHop2 RHop5 RResp5 RCore5 RField5.
From FvHttp Require RHop3 RHop4 HCCv1 SNTarget HFTargetUri Client.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HeadStop HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdC HapReads NgxReads ReqProj HapReqC HapRelay HapRespSrc HapRespObs HapRespHop4.
From IVLife Require Import HapLength RespText NgxRespGen NgxRespText NgxServed HapRespOut NgxToClient HccMap HccView HccConn HccLife CloseRules NgxClose HapClose HccClose NgxJoint HapPtr HccJoint.
From IVLife Require HapPartial NgxPartial.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The messages of which an octet was taken by the kernel, on the
    connection to nginx. *)
Definition on_wire (p : pst) : nat := begun (length (HB.b_sent (p_back p))) (map HC.text (HB.b_log (p_back p))).

Section MAIN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Local Abbreviation Jt := (Joint K Kq C kf cap IR BR V Call Disp PCall KR).
Local Abbreviation Hp := (Hops K Kq C kf cap IR BR V Call Disp PCall KR).

(** [r]: the octets HAProxy received behind its last whole request; [nw]: the
    h1 stream that has been created since, if there is one. *)
Record Reading (qs : list request) (us : list bytes) (vs : list request) (F : HS1.exec K) (r : HapOct.octs) (nw : option (HapDemux.dst K)) (j : jst) : Prop := mkReading {
  re_ahead : HapPartial.Ahead K Kq C kf cap F r nw;
  re_wrote : exists z, xs (map H1Ser.ser qs ++ us) = HS1.arrived K F ++ r ++ z;
  re_texts : ConnSafe.TextsOf us vs;
  re_next : HapPartial.NextOk vs;                         (* the client's next message: its body by length *)
  re_going : NgxPartial.Going j }.                        (* nginx: neither refused nor cut off; body by length *)
Lemma reading_wrote qs us vs F r nw j : Reading qs us vs F r nw j -> HS1.Wrote K qs F us.
Proof. intros [_ (z & E) _ _ _]. exists (r ++ z). exact E. Qed.

(** ** The client connection *)
Theorem client_reading qs us B F p K0 j rcv lg vs r nw : Jt qs us B F p K0 j rcv lg -> Reading qs us vs F r nw j ->
  (forall sp, HapPartial.hap_ip K F nw = Some sp -> fst sp < snd sp) /\ Fits (client_all qs us vs) (length qs) (HapPartial.hap_ip K F nw).
Proof.
  intros [J1 J2 J3 J4 J5 J6 _ _ _ _ _ _ _ _ _] [R1 R2 R3 R4 _].
  exact (HapPartial.ahead_fits K Kok Kq C kf OK QOK IO HR HS cap Hcap qs B F us vs J1 J2 J3 J4 J6 J5 R3 R4 r nw R1 R2).
Qed.
Theorem client_received qs us B F p K0 j rcv lg vs r nw sp : Jt qs us B F p K0 j rcv lg -> Reading qs us vs F r nw j ->
  HapPartial.hap_ip K F nw = Some sp -> snd sp <= length (HS1.arrived K F ++ r).
Proof.
  intros [J1 J2 J3 J4 J5 J6 _ _ _ _ _ _ _ _ _] [R1 R2 R3 R4 _].
  exact (HapPartial.ahead_received K Kok Kq C kf OK QOK IO HR HS cap Hcap qs B F us vs J1 J2 J3 J4 J6 J5 R3 R4 r nw R1 R2 sp).
Qed.
(** IV715: no interval, exactly if no h1 stream has been created since, or
    its parser has not been given an octet. *)
Theorem silent_client F nw : HapPartial.hap_ip K F nw = None <-> nw = None \/ exists w, nw = Some w /\ HapPartial.seen w = 0.
Proof.
  unfold HapPartial.hap_ip. destruct nw as [w|]; [|split; auto]. destruct (Nat.eqb_spec (HapPartial.seen w) 0) as [E|E]; split; auto.
  - intros _. right. eauto.
  - discriminate.
  - intros [Q|(w' & Q & E')]; [discriminate Q|]. injection Q as <-. contradiction.
Qed.
Theorem silent_server j : NgxPartial.ngx_ip j = None <-> forall o, j_cur j = Some o -> o_left o = true -> NgxPartial.taken o = 0.
Proof.
  unfold NgxPartial.ngx_ip. destruct (j_cur j) as [o|]; [|split; [intros _ o E; discriminate E|reflexivity]]. destruct (o_left o) eqn:L; [|split; [intros _ o' E L'; injection E as <-; congruence|reflexivity]].
  destruct (Nat.eqb_spec (NgxPartial.taken o) 0) as [E|E]; split; auto; try discriminate.
  - intros _ o' Q _. injection Q as <-. exact E.
  - intros A. destruct (E (A o eq_refl L)).
Qed.

(** ** The connection to nginx *)
Section Of.
Variables (qs : list request) (us : list bytes) (B : HapOct.octs) (F : HS1.exec K) (p : pst) (K0 : list Z) (j : jst) (rcv : bytes) (lg : list ((nat * nat) * bool)).
Hypothesis J : Jt qs us B F p K0 j rcv lg.
Hypothesis Go : NgxPartial.Going j.
Variable t : hops K.
Hypotheses (H : Hp qs us B t) (Eb : HO.x_back (t_mid K t) = p_back p).

Lemma log_octets : Forall (fun u => exists a c, ReqOctets strict u a c) (map HC.text (HB.b_log (p_back p))).
Proof.
  destruct (mid_sourced K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H) as (rs & Sd & _). rewrite Eb in Sd.
  induction Sd as [|x (q, a) l rs S1 _ IH]; cbn [map]; constructor; [|exact IH]. destruct (source_octets K Kok Kq C cap OK QOK HR Hcap x q a S1) as (U & _). eauto.
Qed.
(** Where nginx reads is in the third message of HAProxy's, from its first
    octet on; and an octet of it is on the wire. *)
Theorem server_place sp : NgxPartial.ngx_ip j = Some sp -> exists u, nth_error (texts (t_mid K t)) 2 = Some u /\ fst sp = fst (place (texts (t_mid K t)) 2) /\ fst sp < snd sp /\ snd sp <= snd (place (texts (t_mid K t)) 2) /\
  snd sp <= length rcv /\ 2 < on_wire p.
Proof.
  intros Ei. pose proof log_octets as Lo. pose proof J as [_ _ _ _ _ _ _ _ _ (yn & Jn) Js Jj Jt' (zr & Jr) _].
  destruct (net_front K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H) as (r0 & Ef).
  assert (Ef' : exists r1, concat (map HC.text (HB.b_log (p_back p))) = rcv ++ r1).
  { destruct (HO.run_back K _ _ (ho_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as (es & R). rewrite Eb in R.
    destruct (mid_sourced K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H) as (rs & Sd & _). rewrite Eb in Sd.
    destruct (HC.received_arranged _ _ _ _ R (HC.sourced_text K Kok Kq C cap OK QOK HR Hcap _ _ Sd) Jn) as (m & pp & A). exact (HC.arranged_prefix _ _ _ _ A). }
  destruct Ef' as (r1 & Ec). unfold on_wire, texts. rewrite Eb. set (ts := map HC.text (HB.b_log (p_back p))) in *.
  destruct (ngx_texts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as (_ & L2). unfold texts in L2. rewrite Eb in L2. fold ts in L2.
  destruct ts as [|u1 [|u2 us3]]; try (cbn in L2; lia). inversion Lo as [|? ? (a1 & c1 & U1) Lo1]; subst. inversion Lo1 as [|? ? (a2 & c2 & U2) Lo2]; subst.
  destruct (j_lives j) as [|l1 [|l2 [|l3 ls]]] eqn:Q; try discriminate Jt'.
  assert (Sh : NgxHF.Short (u1 ++ u2 ++ concat us3)).
  { unfold NgxHF.Short in *. cbn [concat] in Js. rewrite <- !app_assoc in Js. rewrite !length_app in *. set (T := (SpecChunked.MAXOFF - 9)%Z) in *. clearbody T. lia. }
  assert (Ew : enc (u1 ++ u2 ++ concat us3) = j_got j ++ (zr ++ enc r1)).
  { cbn [concat] in Ec. rewrite Ec. unfold ReqLineStep.zs. rewrite map_app. fold (enc rcv). rewrite Jr, <- app_assoc. reflexivity. }
  destruct (NgxPartial.ngx_ip_in on V Call Disp PCall KR CS IR BR K0 IRm BRm BRi j l1 l2 u1 a1 c1 u2 a2 c2 us3 _ Jj Q Go U1 U2 Lo2 Sh Ew sp Ei) as (u & Eu & E1 & E2 & E3 & E4 & _).
  assert (X2 : xlen 2 (u1 :: u2 :: us3) = length u1 + length u2) by (rewrite !xlen_cons; unfold xlen; cbn [firstn]; rewrite xs_concat; cbn; lia).
  assert (X3 : xlen 3 (u1 :: u2 :: us3) = xlen 2 (u1 :: u2 :: us3) + length u) by (apply HapOrigin.xlen_next; exact Eu).
  assert (Lr : length (j_got j) <= length rcv) by (apply (f_equal (@length _)) in Jr; unfold ReqLineStep.zs in Jr; rewrite length_map, length_app in Jr; lia).
  exists u. split; [exact Eu|]. unfold place. cbn [fst snd]. split; [lia|]. split; [exact E2|]. split; [lia|]. split; [lia|].
  apply begun_iff; [assert (us3 <> []) by (intros ->; discriminate Eu); destruct us3; [contradiction|cbn; lia]|]. rewrite Jn, length_app, X2. lia.
Qed.
(** nginx has begun the request that one of its handlers has. *)
Theorem server_handed ob : j_cur j = Some ob -> o_left ob = true -> o_hand ob = true -> NgxPartial.ngx_ip j <> None.
Proof.
  intros Eo Lo Ho. pose proof log_octets as Oc. pose proof J as [_ _ _ _ _ _ _ _ _ (yn & Jn) Js Jj Jt' (zr & Jr) _].
  assert (Ef : exists r1, concat (map HC.text (HB.b_log (p_back p))) = rcv ++ r1).
  { destruct (HO.run_back K _ _ (ho_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as (es & R). rewrite Eb in R.
    destruct (mid_sourced K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H) as (rs & Sd & _). rewrite Eb in Sd.
    destruct (HC.received_arranged _ _ _ _ R (HC.sourced_text K Kok Kq C cap OK QOK HR Hcap _ _ Sd) Jn) as (m & pp & A). exact (HC.arranged_prefix _ _ _ _ A). }
  destruct Ef as (r1 & Ec). destruct (ngx_texts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as (_ & L2). unfold texts in L2. rewrite Eb in L2.
  set (ts := map HC.text (HB.b_log (p_back p))) in *. destruct ts as [|u1 [|u2 us3]]; try (cbn in L2; lia). inversion Oc as [|? ? (a1 & c1 & U1) Oc1]; subst. inversion Oc1 as [|? ? (a2 & c2 & U2) _]; subst.
  destruct (j_lives j) as [|l1 [|l2 [|l3 ls]]] eqn:Q; try discriminate Jt'.
  assert (Sh : NgxHF.Short (u1 ++ u2 ++ concat us3)).
  { unfold NgxHF.Short in *. cbn [concat] in Js. rewrite <- !app_assoc in Js. rewrite !length_app in *. set (T := (SpecChunked.MAXOFF - 9)%Z) in *. clearbody T. lia. }
  refine (NgxPartial.handed_begun on V Call Disp PCall KR CS IR BR K0 IRm BRm BRi j l1 l2 ob u1 a1 c1 u2 a2 c2 (concat us3) (zr ++ enc r1) Jj Q Go U1 U2 Sh _ Eo Lo Ho).
  cbn [concat] in Ec. rewrite Ec. unfold ReqLineStep.zs. rewrite map_app. fold (enc rcv). rewrite Jr, <- app_assoc. reflexivity.
Qed.
Lemma wire_cut : on_wire p = by_kernel (t_mid K t).
Proof. unfold on_wire, by_kernel, texts. rewrite Eb. reflexivity. Qed.
Theorem kernel_begun : 2 <= on_wire p <= length (HB.b_log (p_back p)).
Proof. rewrite wire_cut, <- Eb. exact (kernel_cut K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H). Qed.
Theorem server_reading m : on_wire p <= m -> (forall sp, NgxPartial.ngx_ip j = Some sp -> fst sp < snd sp) /\ Fits (firstn m (up_w K (t_front K t) (t_mid K t))) 2 (NgxPartial.ngx_ip j).
Proof.
  intros Lm. split; intros sp Ei; destruct (server_place sp Ei) as (u & Eu & E1 & E2 & E3 & _ & Lk); [exact E2|].
  assert (La : 2 < length (HB.b_log (HO.x_back (t_mid K t)))) by (unfold texts in Eu; rewrite <- (length_map HC.text); apply nth_error_Some; congruence).
  destruct (ents_ K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H 2 La) as (n & x & q & a' & En).
  exists (place (texts (t_mid K t)) 2), a'. split; [exact (ups_at K Kq C cap qs t m 2 _ _ _ _ ltac:(lia) En)|]. auto.
Qed.
End Of.

(** ** IV716, IV719: the verdicts

    [m] is gone: the cut is [on_wire p].  Both [ip] are what the states say. *)
Definition PObserved (qs : list request) (us : list bytes) (t : hops K) (y : yst) (z : bytes) (n : nst) (ds : list request) (lg : list ((nat * nat) * bool)) (p : pst) (j : jst) (nw : option (HapDemux.dst K)) (vs : list request) (o : @iobs request) (e2 : @hop2 request)
  (c : nat) (cx : HFTargetUri.inbound) (w more : bytes) (Wu Wc Rc : list rview) : Prop :=
  Sees K qs us t (on_wire p) vs ds o e2 /\ SeesNgx y n o e2 c /\ Forall (Dom cx) qs /\ z = w ++ more /\ (forall i q, nth_error (firstn c (map fst lg)) i = Some q -> snd q <= length w) /\
  Seen (NgxView ds) (map snd (made n)) Wu /\ Seen (fun _ => PutView y z (ir o)) (y_wr y) Wc /\ Seen (CliView qs w) (firstn c (map wr_at (y_wr y))) Rc /\
  ip o = HapPartial.hap_ip K (t_front K t) nw /\ ip (up e2) = NgxPartial.ngx_ip j.
Definition Ties (qs : list request) (us : list bytes) (B : HapOct.octs) (F : HS1.exec K) (p : pst) (j : jst) (rcv : bytes) (lg : list ((nat * nat) * bool)) (t : hops K) (y : yst) (n : nst) : Prop :=
  Hp qs us B t /\ t_front K t = F /\ t_rcv K t = rcv /\ x_back (y_x y) = p_back p /\ y_in y = p_in p /\ n_wire n = j_wire j /\ zrun code K F y (p_out p) /\ y_x y = t_mid K t /\ map wr_is (y_wr y) = lg.

(** The numbers under which the run is put on record: streams, messages and
    responses are counted in [t], [y], [n], [ds]; [ay], [an] are the recorded
    decisions to go on. *)
Record Numbering (qs : list request) (us : list bytes) (B : HapOct.octs) (F : HS1.exec K) (p : pst) (j : jst) (rcv : bytes) (lg : list ((nat * nat) * bool)) (t : hops K) (y : yst) (ay : list bool) (n : nst) (an : list bool) (ds : list request) : Prop := mkNumbering {
  nu_ties : Ties qs us B F p j rcv lg t y n;
  nu_front : exists k, hrun as_read K (t_front K t) y (p_out p) k ay;
  nu_holds : NgxReads.Holds K t ds;
  nu_ngx : exists k, crun as_read (length ds) (Ans ds) n k an;
  nu_wire : Wire n y }.
Theorem numbered qs us B F p K0 j rcv lg : Jt qs us B F p K0 j rcv lg -> exists t y ay n an ds, Numbering qs us B F p j rcv lg t y ay n an ds.
Proof.
  intros J. destruct (joined K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS _ _ _ _ _ _ _ _ _ J) as (t & y & k & a & nm & n & kn & an & ds & H & Ef & Er & Hr & Ey & Rl & Hd & Hn & Sh & Wi & L & Hl).
  pose proof Rl as [_ _ _ _ _ _ _ _ (_ & _ & _ & Eb & _ & Ei & _)]. pose proof (hrun_z _ _ _ _ _ _ _ Hr) as Rz.
  exists t, y, a, n, an, ds. split; [|exists k; exact Hr|exact Hd|exists kn; exact Hn|exact Wi].
  split; [exact H|]. split; [exact Ef|]. split; [exact Er|]. split; [exact Eb|]. split; [exact Ei|]. split; [apply Sh|]. split; [rewrite <- Ef; exact Rz|]. split; [exact Ey|exact Hl].
Qed.

Section Verdict.
Variables (qs : list request) (us : list bytes) (B : HapOct.octs) (F : HS1.exec K) (p : pst) (K0 : list Z) (j : jst) (rcv : bytes) (lg : list ((nat * nat) * bool)) (r : HapOct.octs) (nw : option (HapDemux.dst K)) (vs : list request).
Hypotheses (J : Jt qs us B F p K0 j rcv lg) (Re : Reading qs us vs F r nw j).

(** For every numbering, and every observation that it allows. *)
Theorem partial_verdict t y ay n an ds o e2 c cx w more Wu Wc Rc : Numbering qs us B F p j rcv lg t y ay n an ds -> PObserved qs us t y (p_out p) n ds lg p j nw vs o e2 c cx w more Wu Wc Rc ->
  let e := hcc_ctl y ay n an o e2 c cx Wu Wc Rc in
  HCCv1.WF e /\ HCCv1.Consistent e /\ (Full lg /\ All_ident vs cx <-> HCCv1.Safe e) /\ (~ (Full lg /\ All_ident vs cx) <-> HCCv1.Gap e).
Proof.
  intros [(H & Ef & Er & Eb & Ei & _ & Rz & Ey & Hl) (k & Hr) Hd (kn & Hn) Wi] (Se & Sn & Dq & Ew & Ar & Vu & Vc & Vr & P1 & P2) e.
  pose proof (log_places _ _ Hl) as Pl. pose proof (crun_answers _ _ _ _ _ Hn) as Rn. rewrite <- Pl in Ar. pose proof (log_full _ _ Hl) as Lf. rewrite Ef in P1.
  assert (Eb' : HO.x_back (t_mid K t) = p_back p) by (rewrite <- Ey; exact Eb). pose proof (re_going _ _ _ _ _ _ _ Re) as Go.
  pose proof (kernel_begun qs us B p t H Eb') as Lk. assert (Lj : on_wire p <= length (HapBack.b_log (x_back (t_mid K t)))) by (rewrite Eb'; apply Lk).
  destruct (client_reading _ _ _ _ _ _ _ _ _ _ _ _ J Re) as (I1 & F1). destruct (server_reading qs us B F p K0 j rcv lg J Go t H Eb' (on_wire p) (le_n _)) as (I2 & F2).
  assert (Io : IpOK o) by (intros sp E; apply I1; rewrite <- P1; exact E). assert (Iu : IpOK (up e2)) by (intros sp E; apply I2; rewrite <- P2; exact E). rewrite <- P1 in F1. rewrite <- P2 in F2.
  assert (Wf : HCCv1.WF e) by (eapply ctl_wf; eassumption || apply Lk). assert (Cs : HCCv1.Consistent e) by (eapply closed_consistent; eauto; apply Lk).
  assert (Cm : HCCv1.Complete e <-> Full lg /\ All_ident vs cx) by (rewrite <- Lf; eapply closed_complete; eauto; apply Lk).
  split; [exact Wf|]. split; [exact Cs|]. unfold HCCv1.Safe, HCCv1.Gap. rewrite <- Cm. tauto.
Qed.
(** There are such observations; and a client that stops where it is told to
    reads those places. *)
Theorem partial_exists t y ay n an ds c cx w more : Numbering qs us B F p j rcv lg t y ay n an ds -> Forall (Dom cx) qs -> p_out p = w ++ more -> c <= length lg -> Full (firstn c lg) -> (forall i q, nth_error (firstn c (map fst lg)) i = Some q -> snd q <= length w) ->
  exists o e2 Wu Wc Rc, PObserved qs us t y (p_out p) n ds lg p j nw vs o e2 c cx w more Wu Wc Rc /\ forall eof, cl_run eof w (map req_method (firstn c qs)) 0 = firstn c (map fst lg).
Proof.
  intros [(H & Ef & Er & Eb & Ei & _ & Rz & Ey & Hl) (k & Hr) Hd (kn & Hn) Wi] Dq Ew Lc Fc Ar. rewrite <- Ef in Rz.
  pose proof (log_places _ _ Hl) as Pl. pose proof (crun_answers _ _ _ _ _ Hn) as Rn. rewrite <- Pl in Ar.
  assert (Eb' : HO.x_back (t_mid K t) = p_back p) by (rewrite <- Ey; exact Eb).
  pose proof (kernel_begun qs us B p t H Eb') as Lk. assert (Lj : on_wire p <= length (HapBack.b_log (x_back (t_mid K t)))) by (rewrite Eb'; apply Lk).
    destruct (sees_any K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H (on_wire p) vs (IObs None [] (HapPartial.hap_ip K F nw) (cl_ig y) (cl_ic c y)) (IObs None [] (NgxPartial.ngx_ip j) (up_ig (made n)) (up_ic y)) (rel y) (re_texts _ _ _ _ _ _ _ Re)) as (ds' & o & e2 & Se & Fr & P1 & G1 & C1 & P2 & G2 & C2).
    assert (Eds : ds' = ds).
    { pose proof (se_holds _ _ _ _ _ _ _ _ _ Se) as (Ld & Td). apply nth_error_ext. intros i. destruct (nth_error ds' i) as [d|] eqn:E1; destruct (nth_error ds i) as [d'|] eqn:E2; auto.
      - f_equal. exact (takes_one K _ _ _ _ (Td i d E1) (proj2 Hd i d' E2)).
      - exfalso. apply nth_error_None in E2. rewrite (proj1 Hd), <- Ld in E2. apply nth_error_None in E2. congruence.
      - exfalso. apply nth_error_None in E1. rewrite Ld, <- (proj1 Hd) in E1. apply nth_error_None in E1. congruence. }
    subst ds'. cbn [ip ig ic] in *.
    assert (Al : forall i x, i < c -> nth_error (y_wr y) i = Some x -> wr_from x <> None).
    { intros i x Li Ex Q. unfold Full in Fc. rewrite Forall_forall in Fc. pose proof (map_nth_error wr_is _ _ Ex) as El. rewrite Hl in El. rewrite <- (firstn_skipn c lg), nth_error_app1 in El by (rewrite length_firstn; lia).
      specialize (Fc _ (nth_error_In _ _ El)). unfold wr_is in Fc. cbn [snd] in Fc. rewrite Q in Fc. discriminate Fc. }
    destruct (views_exist K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y (p_out p) n ds Rz Ey Hd Rn Wi o c w more Ew Ar Al) as (Wu & Wc & Rc & Vu & Vc & Vr).
    assert (Sn : SeesNgx y n o e2 c) by (split; assumption).
    exists o, e2, Wu, Wc, Rc. split.
    + repeat (split; [first [assumption|rewrite <- Pl; assumption]|]). split; [rewrite Ef; exact P1|exact P2].
    + intros eof. rewrite <- Pl. eapply (client_reads K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y (p_out p) k ay n kn an ds Hr Ey Hd Hn Wi (on_wire p) vs o e2 c Se (proj1 Lk) Lj w more Wc Ew Ar Vc eof); [|exact Al]. rewrite <- (length_map wr_is), Hl. exact Lc.
Qed.
(** IV717: another numbering of the same run changes neither what was
    written and read on the client connection, nor either interval, nor the
    verdict. *)
Theorem numbers_free t y ay n an ds t' y' ay' n' an' ds' o e2 o' e2' c cx w more Wu Wc Rc Wu' Wc' Rc' :
  Numbering qs us B F p j rcv lg t y ay n an ds -> Numbering qs us B F p j rcv lg t' y' ay' n' an' ds' ->
  PObserved qs us t y (p_out p) n ds lg p j nw vs o e2 c cx w more Wu Wc Rc -> PObserved qs us t' y' (p_out p) n' ds' lg p j nw vs o' e2' c cx w more Wu' Wc' Rc' ->
  (iw o = iw o' /\ ir o = ir o' /\ ip o = ip o' /\ ip (up e2) = ip (up e2')) /\
  (HCCv1.Safe (hcc_ctl y ay n an o e2 c cx Wu Wc Rc) <-> HCCv1.Safe (hcc_ctl y' ay' n' an' o' e2' c cx Wu' Wc' Rc')) /\
  (HCCv1.Gap (hcc_ctl y ay n an o e2 c cx Wu Wc Rc) <-> HCCv1.Gap (hcc_ctl y' ay' n' an' o' e2' c cx Wu' Wc' Rc')).
Proof.
  intros N1 N2 O1 O2. destruct (partial_verdict _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N1 O1) as (_ & _ & S1 & G1). destruct (partial_verdict _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N2 O2) as (_ & _ & S2 & G2).
  split; [|split; [rewrite <- S1, <- S2; reflexivity|rewrite <- G1, <- G2; reflexivity]].
  destruct O1 as (Se & _ & _ & _ & _ & _ & _ & _ & P1 & P2). destruct O2 as (Se' & _ & _ & _ & _ & _ & _ & _ & P1' & P2').
  pose proof (proj1 (proj2 (nu_ties _ _ _ _ _ _ _ _ _ _ _ _ _ _ N1))) as Ef. pose proof (proj1 (proj2 (nu_ties _ _ _ _ _ _ _ _ _ _ _ _ _ _ N2))) as Ef'.
  rewrite (se_wrote _ _ _ _ _ _ _ _ _ Se), (se_wrote _ _ _ _ _ _ _ _ _ Se'), (se_read _ _ _ _ _ _ _ _ _ Se), (se_read _ _ _ _ _ _ _ _ _ Se'), P1, P2, P1', P2', Ef, Ef'. auto.
Qed.
End Verdict.
End MAIN.
