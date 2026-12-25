(** * IV453: both hops as runs of HF, computed

    [both_twice]: a client writes the same POST twice; HAProxy reads both,
    hands both on over one connection, and nginx accepts both.  Each hop is
    a run of HF's client and server; every premise of
    [HapToNgxHF.both_hops_run] holds at once, with the modes ([ExeM]) of the
    first hop.  The two requests that the second server takes are equal and
    come from number 0 and number 1.  [both_get]: the same for a POST and a
    GET.

    [left_ex]: a Connection value with "close" in it and out of it, one of
    them inside a quoted string, as HAProxy leaves it.

    [asked_close], [silent_close]: the mode and the text can differ.  With
    "server-close" on the backend HAProxy writes "close"; if it pretends to
    keep the connection ([p_fake_ka]) the text says nothing and yet the
    message is not [HapKeep.Open], so no other message follows it.

    Function models, as in [HapToNgxWit].  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HSKeep HSObs.
From FvHttp Require Import SDGeneric SDTrans SDAudit SDCore.
From FvHttp Require Import HFContext HFOctets HFPersist HFSeq HFServerConn HFClientConn HFConn HSJoint.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From IVHF Require NgxHFWitness.
From IVLife Require Import ConnSafe HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapSafeWit HapOrigin.
From IVLife Require HapKeep.
From IVLife Require Import HapToNgxWit.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation St := (Stream unit Q1 (no_undo unit) 1024).
Local Abbreviation from B := (LOut, begin unit Q1 false B).

(** ** The first hop with its modes *)
Definition ReadsM (q : request) (r : hreq) (len : N) (dt z : bytes) : Prop :=
  exists tr w m, St (from (ser q ++ z)) tr (LOut, w) m /\ is_kal (mode m) = true /\ d_recvd unit tr = [] /\ Done w z dt /\ d_eos unit w = false /\
    rec_of unit w = Some (rec_from r len) /\ FlagsOf q (d_flags unit w).
Ltac one_done_m R := do 3 eexists; split; [exact R|]; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; split; [repeat split; vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; flags.
Ltac one_post_m B := let R := fresh in pose proof (StStart unit Q1 (no_undo unit) 1024 (from B)) as R; calc R; enter_s R; head_s R (length (ser q_post) - 5) MData 17%N 5%N q_post (req_fields q_post); data_s R 5; fin_s R; one_done_m R.
Lemma m_post_get9 : ReadsM q_post r_post 5 (b "hello") (firstn 9 (ser q_get)).
Proof. one_post_m (ser q_post ++ firstn 9 (ser q_get)). Qed.
Lemma m_post_post9 : ReadsM q_post r_post 5 (b "hello") (firstn 9 (ser q_post)).
Proof. one_post_m (ser q_post ++ firstn 9 (ser q_post)). Qed.
Lemma m_post_only : ReadsM q_post r_post 5 (b "hello") [].
Proof. one_post_m (ser q_post ++ []). Qed.
Lemma m_get_only : ReadsM q_get r_get 0 [] [].
Proof.
  pose proof (StStart unit Q1 (no_undo unit) 1024 (from (ser q_get ++ []))) as R. calc R. enter_s R. head_s R (length (ser q_get)) MDone 16%N 0%N q_get (req_fields q_get). fin_s R. one_done_m R.
Qed.

Lemma front_m q2 r2 len dt h2 : ReadsM q_post r_post 5 (b "hello") (firstn 9 (ser q2)) -> ReadsM q2 r2 len dt [] -> D (rec_from r2 len) = DFwd h2 ->
  skipn 9 (ser q2) <> [] -> length (ser q2) <= 1024 -> ~ prefaced (ser q2) ->
  exists f, Front q2 h2 f /\ ExeM unit Q1 (no_undo unit) kf 1024 1024 f /\ HapSafe.arrived unit f = ser q_post ++ ser q2 /\ d_eos unit (snd (x_end f)) = false.
Proof.
  intros (tr1 & w1 & m1 & R1 & M1 & V1 & D1 & _ & Rc1 & F1) (tr2 & w2 & m2 & R2 & _ & V2 & D2 & Eo & Rc2 & F2) HD Ne L P.
  assert (J : firstn 9 (ser q2) ++ skipn 9 (ser q2) = ser q2 ++ []) by (rewrite app_nil_r; apply firstn_skipn).
  pose proof D2 as (_ & _ & _ & G2 & _ & B2 & _).
  set (f := Exec unit (begin unit Q1 false (ser q_post ++ firstn 9 (ser q2))) [Item unit tr1 w1 m1 (skipn 9 (ser q2)) (begin unit Q1 false (ser q2 ++ []))] tr2 (LOut, w2)).
  assert (X : ExeM unit Q1 (no_undo unit) kf 1024 1024 f).
  { unfold ExeM, f. cbn [x_start x_kept x_steps x_end]. rewrite <- J. apply (kept_item _ _ _ _ _ _ _ _ _ _ R1 M1 D1 Ne); [rewrite J, app_nil_r; exact L|rewrite J, app_nil_r; exact P|].
    rewrite J. constructor. exact (stream_star _ _ _ _ _ _ _ _ R2). }
  assert (Ar : HapSafe.arrived unit f = ser q_post ++ ser q2).
  { unfold HapSafe.arrived, later_got, f. cbn [x_start x_kept x_steps flat_map i_steps i_idle]. rewrite V1, V2, begin_buf. cbn [app]. rewrite !app_nil_r, <- app_assoc, firstn_skipn. reflexivity. }
  exists f. split; [|split; [exact X|split; [exact Ar|exact Eo]]]. split.
  - reflexivity.
  - reflexivity.
  - exact (exem_exe _ _ _ _ _ _ _ X).
  - exact G2.
  - exists []. rewrite Ar. cbn. rewrite !app_nil_r. reflexivity.
  - unfold FlagsRead, HapOrigin.ends, f. cbn [x_kept x_end map app i_end snd]. constructor; [exact F1|constructor; [exact F2|constructor]].
  - exists w1, (rec_from r_post 5). split; [reflexivity|]. split; [exact Rc1|vm_compute; reflexivity].
  - exists w2, (rec_from r2 len). split; [reflexivity|]. split; [exact Rc2|exact HD].
Qed.

(** ** Both hops *)
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS NgxTwoSafe HapToNgx HapToNgxHF.
Local Abbreviation Whole BR := (Hops unit top CF kf 1024 (fun i => i = SI.new_request) BR gHost (gCall 1001) (gDisp gT) gPrh gKeep).

(** What the two theorems below say of a run: [k1], [h1] the first hop,
    [k2], [h2] the second. *)
Record Both (q2 : request) (c1 : ccfg) (d1 : scfg) (c2 : ccfg) (d2 : scfg) (t : hops unit) (k1 : cconn) (h1 : sconn) (k2 : cconn) (h2 : sconn) (a1 a2 : request) : Prop := mkBoth {
  bo_run1 : JRun c1 d1 jfresh (k1, h1);
  bo_run2 : JRun c2 d2 jfresh (k2, h2);
  bo_out1 : c_out k1 = ser q_post ++ ser q2;
  bo_out2 : c_out k2 = b_sent (x_back (t_mid unit t));
  bo_log1 : s_log h1 = [Took q_post; Took q2];
  bo_log2 : s_log h2 = [Took a1; Took a2];
  bo_from1 : Traced unit [q_post; q2] t 0 0 /\ FwdCorr q_post a1;
  bo_from2 : Traced unit [q_post; q2] t 1 1 /\ FwdCorr q2 a2;
  bo_obs1 : conn_obs k1 h1 = HapSafe.hap_obs unit (map ser [q_post; q2]) (t_front unit t);
  bo_safe : ~ ChainSmuggling (conn_obs k1 h1) 0 /\ ~ ChainSmuggling (conn_obs k2 h2) 0 }.

Lemma both BR q2 h2 f t c1 d1 c2 d2 : (forall x, BR x -> SE.kept_ok x /\ SE.kept_in x) -> Front q2 h2 f -> ExeM unit Q1 (no_undo unit) kf 1024 1024 f ->
  HapSafe.arrived unit f = ser q_post ++ ser q2 -> d_eos unit (snd (x_end f)) = false -> t_front unit t = f -> x_gone (t_mid unit t) = [] -> Whole BR [q_post; q2] [] (ser q_post ++ firstn 9 (ser q2)) t ->
  ser_ok q2 = true -> c_persist c1 = true -> c_persist c2 = true -> k_proxy d2 = false ->
  exists k1 h1 k2 h2 a1 a2, Both q2 c1 d1 c2 d2 t k1 h1 k2 h2 a1 a2.
Proof.
  intros Bk F X Ar Eo Tf Gn W O2 C1 C2 Px. subst f.
  assert (O1 : Forall (fun q => ser_ok q = true) ([q_post] ++ [q2])) by (constructor; [vm_compute; reflexivity|constructor; [exact O2|constructor]]).
  pose proof (client_run c1 [q_post] q2 (ser q2) [] false C1 O1 ltac:(constructor; [vm_compute; reflexivity|constructor]) (eq_sym (app_nil_r _))) as R1.
  set (k1 := client_at [q_post] q2 (ser q2) [] false) in *. assert (Ok : c_out k1 = ser q_post ++ ser q2) by (unfold k1, client_at; cbn [c_out]; rewrite xs_concat; cbn [map concat]; rewrite app_nil_r; reflexivity).
  destruct (both_hops_run unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads ltac:(lia) _ BR _ _ _ _ _ _ (fun i X => X) (fun x X => proj1 (Bk x X)) (fun x X => proj2 (Bk x X)) NgxHFWitness.calls _ _ _ _ W
    c1 d1 k1 (map ser [q_post; q2]) c2 d2 cf_flags X) as (h1 & k2 & j & h2' & m1 & m2 & J1 & J2 & Eo2 & _ & L1 & _ & (T1 & qa & a1 & A1 & A2 & A3 & A4) & (T2 & qb & a2 & B1 & B2 & B3 & B4) & L2 & Ob & _ & N1 & N2).
  - rewrite Ar. split; [exact R1|]. split; [reflexivity|]. split; [exists []; rewrite app_nil_r; exact Ok|discriminate].
  - rewrite Eo. discriminate.
  - exact (sers_texts _ O1).
  - rewrite Ok. unfold k1, client_at. cbn [c_left]. rewrite xs_concat. cbn [map concat]. rewrite !app_nil_r. reflexivity.
  - exact C2.
  - exact Px.
  - destruct (both_back _ _ _ _ Bk W Gn) as (U0 & U1 & _). pose proof (origin_unique _ _ _ _ _ _ T1 U0) as ->. pose proof (origin_unique _ _ _ _ _ _ T2 U1) as ->.
    cbn in A3, B3. injection A3 as <-. injection B3 as <-. exists k1, h1, k2, h2', a1, a2. split; try assumption; auto.
    destruct (s_log h2') as [|x1 [|x2 [|x3 l]]]; try discriminate L2. cbn in A2, B2. congruence.
Qed.

(** Every premise at once, for equal requests: equal texts too, and two
    origins. *)
Theorem both_twice c1 d1 c2 d2 : c_persist c1 = true -> c_persist c2 = true -> k_proxy d2 = false ->
  exists t x k1 h1 k2 h2 a1 a2, b_log (x_back (t_mid unit t)) = [x; x] /\ c_out k2 = text x ++ text x /\ Both q_post c1 d1 c2 d2 t k1 h1 k2 h2 a1 a2.
Proof.
  intros C1 C2 Px. destruct (front_m q_post r_post 5 (b "hello") h_post m_post_post9 m_post_only) as (f & F & X & Ar & Eo); [vm_compute; reflexivity|vm_compute; discriminate|le_c|intros (z & E); discriminate E|].
  destruct run2 as (e & T & R & G).
  destruct (whole q_post h_post f 9 t_post calls2 kept2 e ltac:(repeat split; try discriminate; vm_compute; reflexivity) F) as (s & _ & Gn & El & W); try assumption.
  - intros b1 E1. vm_compute in E1. injection E1 as <-. eexists. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
  - unfold NgxHF.Short. vm_compute. discriminate.
  - destruct (both _ _ _ f (mkHops unit f s (t_post ++ t_post) e kept2) c1 d1 c2 d2 ok2 F X Ar Eo eq_refl Gn W ltac:(vm_compute; reflexivity) C1 C2 Px) as (k1 & h1 & k2 & h2 & a1 & a2 & Bo).
    exists (mkHops unit f s (t_post ++ t_post) e kept2), (phi0, h_post), k1, h1, k2, h2, a1, a2. split; [exact El|]. split; [|exact Bo]. rewrite (bo_out2 _ _ _ _ _ _ _ _ _ _ _ _ Bo).
    destruct (ho_net _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W) as (y & Ey). destruct (HapOrigin.run_back _ _ _ (ho_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W)) as (es & Rb).
    assert (Tx : Forall Has_text (b_log (x_back s))) by (rewrite El; repeat constructor; eexists; vm_compute; reflexivity).
    destruct (sent_arranged _ _ Rb Tx) as (m & p & A). destruct (arranged_prefix _ _ _ _ A) as (r & Er). cbn [t_mid t_rcv] in *. rewrite El, Ey in Er. rewrite Ey.
    apply (f_equal (@length _)) in Er. rewrite !length_app in Er. assert (Ly : length y = 0) by (assert (length (concat (map text [(phi0, h_post); (phi0, h_post)])) = length t_post + length t_post) by (vm_compute; reflexivity); lia).
    destruct y; [|discriminate Ly]. rewrite app_nil_r. vm_compute. reflexivity.
Qed.
(** And for a POST and a GET. *)
Theorem both_get c1 d1 c2 d2 : c_persist c1 = true -> c_persist c2 = true -> k_proxy d2 = false ->
  exists t k1 h1 k2 h2 a1 a2, t_rcv unit t = t_post ++ t_get /\ Both q_get c1 d1 c2 d2 t k1 h1 k2 h2 a1 a2.
Proof.
  intros C1 C2 Px. destruct (front_m q_get r_get 0 [] h_get m_post_get9 m_get_only) as (f & F & X & Ar & Eo); [vm_compute; reflexivity|vm_compute; discriminate|le_c|intros (z & E); discriminate E|].
  destruct NW.run as (e & T & R & G).
  destruct (whole q_get h_get f 5 t_get NW.o_calls NW.o_kept e ltac:(repeat split; try discriminate; vm_compute; reflexivity) F) as (s & _ & Gn & El & W); try assumption.
  - intros b1 E1. vm_compute in E1. injection E1 as <-. eexists. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
  - unfold NgxHF.Short. vm_compute. discriminate.
  - destruct (both _ _ _ f (mkHops unit f s (t_post ++ t_get) e NW.o_kept) c1 d1 c2 d2 NW.o_ok F X Ar Eo eq_refl Gn W ltac:(vm_compute; reflexivity) C1 C2 Px) as (k1 & h1 & k2 & h2 & a1 & a2 & Bo).
    exists (mkHops unit f s (t_post ++ t_get) e NW.o_kept), k1, h1, k2, h2, a1, a2. split; [reflexivity|exact Bo].
Qed.

(** ** What is left of a Connection value, and the mode *)
Theorem left_ex : conn_left (b "close, X-A , Keep-Alive,X-B") = b "X-A,X-B" /\ conn_left (b " X-A , close") = b " X-A " /\
  conn_left ([Byte.x22] ++ b "a, close" ++ [Byte.x22] ++ b ", close") = [Byte.x22] ++ b "a, close" ++ [Byte.x22] /\ conn_left (b "Close") = [].
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The backend closes after each request ("http-server-close" there). *)
Definition phi_clo : phi := Phi false false true false false.
Definition phi_fake : phi := Phi false false true false true.
Local Abbreviation plain := (HRec (r_line r_get) [(b "Host", b "a")] 16 0 []).
Theorem asked_close : ~ HapKeep.Open (phi_clo, h_of plain) /\ ~ ReqPersists false (fwd_request phi_clo plain).
Proof. split; [vm_compute; discriminate|]. intros P. apply persists_iff in P as [P _]. vm_compute in P. discriminate P. Qed.
Theorem silent_close : ~ HapKeep.Open (phi_fake, h_of plain) /\ ReqPersists false (fwd_request phi_fake plain).
Proof. split; [vm_compute; discriminate|]. apply persists_iff. split; [vm_compute; reflexivity|right; left; reflexivity]. Qed.
