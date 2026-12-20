(** * ES-VI-E1-B, part 3: sources (B2) and the joint bridge with IP (ES257-ES260)

    - ES257 (B2) [b2_foot]: in the scope of [ESBridgeRun.Scope], IP's
      byte-position footprint of a stream ([SDGenericH2.WFoot]: the
      frames of the run that carry a message part and are labelled with
      the stream) is exactly the set of frames ES's receiver routes to
      that stream ([eattr]: [absf] succeeds and the abstract frame's
      stream is it; [ESBi.qrecv] routes by [xsid]).  [b2_commit]: the
      i-th commit names its stream through the run's own log; INV146
      [b2_unique]: no stream is committed twice
      ([SDObsInst.h2_front_commits_nodup]); INV145 [b2_pos]: the i-th
      commit, the i-th write and the i-th log entry are one position.
    - INV148 [b2_iso]: the run has one connection; the map from its
      stream ids to ES keys on one slot and generation is injective.
      Across connections the stream id is not an identity
      ([ESMuxWitness.sid_not_identity]) and ES's ids are a renaming
      ([ESBridgeRun.sid_sep]).
    - ES258 / ES260 [es260]: on every reachable state of IP's HTTP/2
      joint run ([IPXUnify.ipu_h2]'s premises, the same [K], [h] and the
      same witnesses [hx t1 t3]) inside the scope: every conclusion of
      [ipu_h2]; ES's receiver on the run's frames, related to the run
      (B1); the footprint correspondence (B2); and for every final
      commit [c] with IP source [i] (log entry [e], decoded request [x]):
      the stream of [e] is the i-th commit, ES's receiver at that commit
      relates to [e]'s input, and whenever ES's message of that stream is
      complete and valid for an RFC profile ([ESReq.ReqValid]), the
      downgrade [h1_req t_base q] of ES's request agrees with IP's
      decoded request [x] and with the final commit [c] on method,
      target and body (B3 on the common domain).  The sources are not
      assumed equal: IP's source is [OriginP] on byte positions, ES's
      is the stream its receiver routes the frames to, and the
      theorem derives that they name the same stream and agreeing
      requests.
    - ES259 [es259]: the same on IP's concrete instance (the SD140
      parameters of [IPXUnify.ipu_h2_nonempty]); [es260_nonempty]: the
      SD140 run is inside the scope, ES's receiver delivers both of its
      requests (POST /a with body "hi", GET /b), and each agrees with
      IP's decoded request of the same stream. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate H2Run H3Run SDChainInt.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg H2Wire.
From FvHttp Require Import IPIntent IPSeq IPOrigin3 IPAttrComp IPPathN IPSDBridge IPMultiBridge IPLinear IPLinearBridge
  IPH23Bridge IPH23Instance IPFieldObs IPFieldAudit IPFieldChain IPXComp IPXJoint IPXUnify.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree.
From FvHttp Require ESFrame ESMsgFrame ESReq ESBridge ESBridgeRun RelayClose.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Abbreviation xsid := ESFrame.xsid.

(** ** ES257: footprints and commit positions *)
Definition eattr (fs : list H2Wire.frame) (k s : nat) : Prop :=
  exists f xf, nth_error fs k = Some f /\ ESBridgeRun.absf f = Some xf /\ xsid xf = s.

Lemma carries_eq f : ESBridgeRun.carries f = SDGenericH2.carries f.
Proof. reflexivity. Qed.

Lemma absf_carries f xf : ESBridgeRun.absf f = Some xf -> ESBridgeRun.carries f = true.
Proof.
  unfold ESBridgeRun.absf, ESBridgeRun.carries.
  destruct (Nat.eqb _ H2Wire.FT_HEADERS); [reflexivity|]. destruct (Nat.eqb _ H2Wire.FT_CONTINUATION); [reflexivity|].
  destruct (Nat.eqb _ H2Wire.FT_DATA); [reflexivity|discriminate].
Qed.

Lemma dok_absf fs : forall o k f, ESBridgeRun.dok o fs = true -> nth_error fs k = Some f -> ESBridgeRun.carries f = true ->
  exists xf, ESBridgeRun.absf f = Some xf.
Proof.
  induction fs as [|g fs IH]; intros o k f D E C; [destruct k; discriminate E|].
  cbn [ESBridgeRun.dok] in D. destruct (ESBridgeRun.dnext o g) as [o'|] eqn:Dn; [|discriminate D].
  destruct k as [|k]; cbn in E.
  - injection E as ->. unfold ESBridgeRun.dnext in Dn. rewrite C in Dn.
    destruct (ESBridgeRun.absf f) as [xf|]; [eexists; reflexivity|discriminate Dn].
  - exact (IH o' k f D E C).
Qed.

Section Joint.
Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
Variables (wb : qwrite -> bytes) (mr2 : mreader request byte).

Local Abbreviation HR := (HReach p r limit early hostv buffering part hp ch wb mr2).

Theorem b2_foot S s k : ESBridgeRun.Scope S ->
  WFoot (h_fr S) s (HFrame k) <-> eattr (map fst (h_fr S)) k s.
Proof.
  intros (_ & us & G). pose proof (ESBridgeRun.glue_dok _ _ _ G) as D. split.
  - intros (f & ok & E & C & Es).
    assert (Ef : nth_error (map fst (h_fr S)) k = Some f) by (rewrite nth_error_map, E; reflexivity).
    rewrite <- carries_eq in C. destruct (dok_absf _ _ _ _ D Ef C) as (xf & Ab).
    exists f, xf. split; [exact Ef|]. split; [exact Ab|]. rewrite (ESBridgeRun.absf_sid _ _ Ab). exact Es.
  - intros (f & xf & Ef & Ab & Es). rewrite nth_error_map in Ef.
    destruct (nth_error (h_fr S) k) as [[f0 ok]|] eqn:E; [|discriminate Ef]. injection Ef as <-.
    exists f0, ok. split; [first [reflexivity|exact E]|]. split; [rewrite <- carries_eq; exact (absf_carries _ _ Ab)|].
    rewrite <- (ESBridgeRun.absf_sid _ _ Ab). exact Es.
Qed.

Theorem b2_commit S i s : HR S -> (nth_error (h_cm S) i = Some s <-> exists x, nth_error (h_log S) i = Some (s, x)).
Proof.
  intros H. destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S H) as (_ & Em & _). rewrite <- Em, nth_error_map. split.
  - destruct (nth_error (h_log S) i) as [[s0 x]|]; intros E; [injection E as ->; eexists; reflexivity|discriminate E].
  - intros (x & ->). reflexivity.
Qed.

(** INV146 *)
Theorem b2_unique S : HR S -> NoDup (h_cm S).
Proof. exact (h2_front_commits_nodup p r limit early hostv buffering part hp ch wb mr2 S). Qed.

(** INV145: commit, write and log entry share one position. *)
Theorem b2_pos S : HR S -> length (h_cm S) = length (h_log S) /\ length (h_ws S) = length (h_log S).
Proof.
  intros H. destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S H) as (_ & Em & Fl & _).
  split; [rewrite <- Em, length_map; reflexivity|symmetry; exact (Forall2_length Fl)].
Qed.
End Joint.

(** INV148 *)
Definition ekey (s : nat) : nat * nat * nat := (0, 1, s).

Theorem b2_iso s s' : ekey s = ekey s' <-> s = s'.
Proof. unfold ekey. split; [intros E; injection E as ->; reflexivity|intros ->; reflexivity]. Qed.

(** ** ES258 / ES260 *)
Section IPB.
  Variables (p : H2State.sprofile) (rl : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte).
  Hypotheses (Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2) (Hs2 : accept_stable mr2).
  Variable me : list byte -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request wb qw_ok_ws_rt mr2 me.
  Hypothesis Hne : forall w, qw_ok_ws_rt w -> wb w <> [].
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Variable me3 : list byte -> nat.
  Hypothesis Hmf3 : MsgFaithful byte qwrite request wb3 P3 mr3 me3.
  Hypothesis Hne3 : forall w, P3 w -> wb3 w <> [].
  Variable cv3 : qwrite -> request.

  Local Abbreviation Stp := (HStep p rl limit early hostv buffering part hp ch wb mr2).
  Local Abbreviation KS := (KStep hj Stp h_s2 fwd wb3 P3 mr3).

  Variable hostv' : bytes.
  Hypothesis HF : forall q, Conforms (ngx_spec hostv') q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms sim_spec (cv3 w) c.

  (** ES's request profile. *)
  Variable pm : H2Msg.mprofile.

  Definition Concl (K : hj * CompTrace.st byte qwrite request) (h : list (hj * CompTrace.st byte qwrite request)) : Prop :=
    exists hx t1 t3, ReachH _ (hinit hp) Stp (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s0 := srcw (h_ws S) in let s1 := srcw (s_fwd _ _ _ (snd K)) in
      let s := srcN (src3 s0 s1) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let tr := ktrace hj h_s2 ncm2 (fun c => nth c (h_cm S) 0) h K in
      let Y := s_got _ _ _ (snd K) in
      let XP := XEConf Dec2 hostv (ngx_spec hostv') sim_spec in
      let AP := EConf Dec2 (chain_spec hostv (ngx_spec hostv') sim_spec) in
      (** IP119, unchanged *)
      ((forall k, k <= 2 -> HopSI (H3f A B1 B2 k) /\ Exclusive (hr (H3f A B1 B2 k))) /\
       RequestIntegrity A B2 s (ca2 S) (nth_error Y) XP /\
       ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error Y) XP tr /\ ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error Y) AP tr /\
       (forall i j, OriginP B2 s i j <-> acomp (OriginP B1 s0) (OriginP B2 s1) i j) /\
       LinearSound XP (h_log S) Y (OriginP B2 s) /\ LinearSound AP (h_log S) Y (OriginP B2 s)) /\
      (** B1: ES's receiver on the run's frames *)
      (exists st, ESBridgeRun.rrun hp (ESBridgeRun.rinit hp) (map fst (h_fr S)) = Some st /\
         ESBridgeRun.RInv (H2Chain.h_hp S, H2Chain.h_in S) st) /\
      (** B2: footprints and positions *)
      (forall sid k, WFoot (h_fr S) sid (HFrame k) <-> eattr (map fst (h_fr S)) k sid) /\
      NoDup (h_cm S) /\
      (** ES258: per final commit, IP's source and ES's request *)
      forall j c, nth_error Y j = Some c ->
        exists i e x, OriginP B2 s i j /\ ca2 S i = Some e /\ Dec2 e x /\
          oeq (obs_O ngx_kept) x c /\ NgxFinal hostv' c /\ FrameOK c /\
          (forall i', OriginP B2 s i' j -> i' = i) /\
          nth_error (h_cm S) i = Some (fst e) /\
          exists k st, k <= length (h_fr S) /\
            ESBridgeRun.rrun hp (ESBridgeRun.rinit hp) (firstn k (map fst (h_fr S))) = Some st /\
            ESBridgeRun.fe (snd e) (ESBridgeRun.sfold (ESBridgeRun.r_ev st (fst e))) /\
            forall m q, ESBridgeRun.emsg st (fst e) = (ESFrame.RDone, m) -> ESReq.ReqValid pm m q ->
              oeq obs_method (h1_req t_base q) x /\ oeq obs_target (h1_req t_base q) x /\ oeq obs_body (h1_req t_base q) x /\
              oeq obs_method (h1_req t_base q) c /\ oeq obs_target (h1_req t_base q) c /\ oeq obs_body (h1_req t_base q) c.

  Theorem es260 K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) -> ESBridgeRun.Scope (fst K) ->
    Concl K h.
  Proof.
    intros H Rt Sc. unfold Concl.
    destruct (ipu_h2 p rl limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne fwd
                wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 hostv' HF HR3 K h H Rt)
      as (hx & t1 & t3 & Hx & X1 & X3 & IP).
    assert (HRS : HReach p rl limit early hostv buffering part hp ch wb mr2 (fst K))
      by (apply h2_joint_iff; exists hx; exact Hx).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    cbv zeta. cbv zeta in IP. set (S := fst K) in *.
    destruct IP as (L & RI & CX & CA & OA & LX & LA & W).
    split; [split; [exact L|split; [exact RI|split; [exact CX|split; [exact CA|split; [exact OA|split; [exact LX|exact LA]]]]]]|].
    split; [exact (ESBridgeRun.b1_run p rl limit early hostv buffering part hp ch wb mr2 S HRS Sc)|].
    split; [intros sid k; exact (b2_foot S sid k Sc)|].
    split; [exact (b2_unique p rl limit early hostv buffering part hp ch wb mr2 S HRS)|].
    intros j c Ec. destruct (W j c Ec) as (i & e & x & O & Ee & D & _ & _ & Ob & N & Fo & U & _ & _).
    exists i, e, x. split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact Ob|]. split; [exact N|].
    split; [exact Fo|]. split; [exact U|].
    destruct e as [sid xin]. unfold ca2 in Ee.
    split; [apply (b2_commit p rl limit early hostv buffering part hp ch wb mr2 S i sid HRS); exists xin; exact Ee|].
    destruct (ESBridgeRun.b1_log p rl limit early hostv buffering part hp ch wb mr2 S i sid xin HRS Sc Ee)
      as (k & st & Lk & Rr & Fe & Ms).
    exists k, st. split; [exact Lk|]. split; [exact Rr|]. split; [exact Fe|].
    intros m q M (Mi & Rq). destruct (Ms m M) as (Fs & Bd).
    unfold Dec2 in D. cbn [snd] in D.
    assert (Ha : exists fs tr0, i_fs xin = Some fs /\ H2Msg.accept pm fs [concat (i_data xin)] tr0 = Some q).
    { exists (ESFrame.mhead m), (ESFrame.mtrail m). split; [exact Fs|]. rewrite Bd. exact Rq. }
    destruct (ESBridge.dec_obs pm t_base xin x q eq_refl eq_refl D Ha) as (O1 & O2 & O3).
    apply obs_O_oeq in Ob. destruct Ob as (C1 & C2 & C3 & _).
    split; [exact O1|]. split; [exact O2|]. split; [exact O3|].
    cbn in O1, O2, O3, C1, C2, C3 |- *. split; [congruence|]. split; congruence.
  Qed.
End IPB.

(** ** ES259: IP's concrete instance (the SD140 parameters) *)
Theorem es259 pm K h :
  let fw := fwd_of hostv_h2 true part_h2 in
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex
               ReqFwdSp.qw_bytes_sp (spec_full_mr strict) in
  ReachH _ (k0 hj (hinit Hpack.p_std)) (KStep hj Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h ->
  rt_ok (h_ws (fst K)) -> ESBridgeRun.Scope (fst K) ->
  Concl H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex ReqFwdSp.qw_bytes_sp
    (spec_full_mr strict) me_sp ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) me_sp hostv_h2 pm K h.
Proof.
  intros fw Stp HK Rt Sc. pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  exact (es260 _ _ _ _ _ _ _ _ _ hostv_h2_ok Hp _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
           me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
           qw_bytes_sp_ne_ok qw_full hostv_h2 (hf_ngx_spec _ _ _) hr3_sim_spec pm K h HK Rt Sc).
Qed.

(** The SD140 run is in the scope, and ES's receiver delivers both of
    its requests, which agree with IP's decoded requests of the same
    streams. *)
Definition pm0 : H2Msg.mprofile := H2Msg.mkMProfile VMinimal VMinimal PlByteClass false.

Definition v3 (r : request) : bytes * bytes * bytes := (req_method r, req_target r, req_body r).

Theorem es260_nonempty : exists S st m1 m3 q1 q3 r1 r3,
  HReach H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex ReqFwdSp.qw_bytes_sp
    (spec_full_mr strict) S /\
  ESBridgeRun.Scope S /\ h_cm S = [3; 1] /\
  ESBridgeRun.rrun Hpack.p_std (ESBridgeRun.rinit Hpack.p_std) (map fst (h_fr S)) = Some st /\
  ESBridgeRun.emsg st 1 = (ESFrame.RDone, m1) /\ ESReq.ReqValid pm0 m1 q1 /\
  ESBridgeRun.emsg st 3 = (ESFrame.RDone, m3) /\ ESReq.ReqValid pm0 m3 q3 /\
  h2_req (H2Chain.h_in S 1) = Some r1 /\ h2_req (H2Chain.h_in S 3) = Some r3 /\
  v3 (h1_req t_base q1) = v3 r1 /\ v3 (h1_req t_base q3) = v3 r3 /\
  v3 r1 = (RelayClose.b2 "POST", RelayClose.b2 "/a", RelayClose.b2 "hi") /\ v3 r3 = (RelayClose.b2 "GET", RelayClose.b2 "/b", []).
Proof.
  destruct run_d_some as [S HS]. pose proof (run_d_reach S HS) as HR. vm_compute in HS. injection HS as <-.
  do 8 eexists. split; [exact HR|].
  split; [split; [vm_compute; reflexivity|eexists; vm_compute; reflexivity]|].
  repeat split; vm_compute; reflexivity.
Qed.
