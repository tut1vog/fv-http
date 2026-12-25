(** * IV449 to IV451: the hop from HAProxy to nginx, as a run of HF

    [HapToNgx.Hops] is one execution of two hops: two requests of a client,
    read by HAProxy, handed on, written, sent, and accepted by nginx.  Here
    its second hop is a run of HF's client and server, on HAProxy's own
    octets:

    - [second_client] (IV449): HF's client that stands for HAProxy's side of
      the connection.  It has written what the kernel accepted from HAProxy
      ([b_sent]), no more and no less; the requests that it has begun are
      those of the attached messages, from the first on.  That it exists
      needs that no message but the last one says "close", which is
      [HapKeep.reused_persists];
    - [Second], [second_hop_run] (IV450): with it nginx's two acceptances are
      one run of HF's connection, in which the server takes [a1] and [a2]
      from HAProxy's texts.  Its hop is the one that [HapToNgx] observes, so
      [HapToNgx.second_hop_safe] is HS's theorem about that run;
    - [both_hops_run] (IV451): next to it the run of the first hop
      ([HapSafe.hap_safe]).  The [i]-th request that the server of the
      second hop takes goes back, as in [HapToNgx.Traced], to a request that
      the server of the first hop took, and corresponds to it
      ([HapForward.FwdCorr]); the two come from different ones, in order.

    These are two runs side by side, one for each connection.  It is not a
    run of HF's proxy: nothing here says when HAProxy forwards, what it
    answers, or how a response goes back.  No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec HSRel HSKeep HSObs HFOctets.
From FvHttp Require Import SDGeneric SDTrans SDAudit SDCore.
From FvHttp Require Import HFContext HFPersist HFSeq HFServerConn HFClientConn HFConn HSJoint.
From IVLife Require ConnSafe.
From HapFV Require HapObs HapInc HapFinal HapDemux HapDemuxSem.
From FvHapBridge Require HeadSpec HapNext HapHtx HapEmit HapBack.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF HapHF.
From IVLife Require HapForward HapMany HapKeep.
From IVLife Require Import NgxLife LifeHS NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS NgxTwoSafe NgxTextHF HapToNgx.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module HK := HapKeep.

Section Hops.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (us : list bytes) (B : HapOct.octs) (t : hops K).
Hypothesis H : Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t.
Local Abbreviation e := (t_front K t).
Local Abbreviation s := (t_mid K t).
Local Abbreviation b := (HO.x_back (t_mid K t)).
Local Abbreviation n := (t_ngx K t).
Local Abbreviation Src := (HC.Source K Kq C cap).

Lemma source_text x q a : Src x q a -> Text (HC.text x) a.
Proof.
  intros S. pose proof (proj1 (source_octets K Kok Kq C cap OK QOK HR Hcap _ _ _ S)) as U. split; [exact U|]. destruct S as [_ _ (y & r & rest & len & _ & _ & _ & ->)]. reflexivity.
Qed.

(** ** HAProxy's side as a client of HF (IV449) *)

(** What each request that this client has begun is: read from the text of
    the attached message of that number, whose request on the client
    connection it corresponds to. *)
Definition Begun (as_ : list request) : Prop := forall i a, nth_error as_ i = Some a ->
  exists x m q, nth_error (HB.b_log b) i = Some x /\ nth_error (HO.x_who s) i = Some m /\ nth_error qs m = Some q /\ Src x q a /\ Text (HC.text x) a /\ HapForward.FwdCorr q a.

Theorem second_client c : c_persist c = true -> HB.b_sent b <> [] -> exists k j,
  ConnSafe.Client c k (HB.b_sent b) /\ c_out k = HB.b_sent b /\ Begun (c_sent k) /\
  ConnSafe.TextsOf (firstn j (sent_texts K t)) (c_sent k) /\ xs (firstn j (sent_texts K t)) = c_out k ++ c_left k.
Proof.
  intros Cp N. destruct (mid_sourced K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H) as (rs & So & Wh). destruct (HO.run_back K _ _ (ho_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as (es & R).
  pose proof (HC.sourced_text K Kok Kq C cap OK QOK HR Hcap _ _ So) as Tx. pose proof (HC.sourced_each K Kq C cap _ _ So) as Ea. pose proof (Forall2_length So) as Ln.
  destruct (HC.sent_arranged _ _ R Tx) as (m & p & A). destruct (HC.arranged_prefix _ _ _ _ A) as (r & E). change (map HC.text (HB.b_log b)) with (sent_texts K t) in E. rewrite <- xs_concat in E.
  assert (F : ConnSafe.TextsOf (sent_texts K t) (map snd rs)).
  { unfold sent_texts. clear - So OK QOK HR Hcap. induction So as [|x y l rs S _ IH]; constructor; [|exact IH]. eexists. exact (tx_reads _ _ (source_text _ _ _ S)). }
  assert (G : Forall ConnSafe.Goes (removelast (map snd rs))).
  { rewrite removelast_firstn_len, length_map. apply Forall_forall. intros a Ia. destruct (In_nth_error _ _ Ia) as (i & Ei). assert (Li : i < pred (length rs)).
    { assert (L : i < length (firstn (pred (length rs)) (map snd rs))) by (apply nth_error_Some; congruence). rewrite length_firstn in L. lia. }
    rewrite nth_error_firstn in Ei. destruct (Nat.ltb_spec i (pred (length rs))); [|lia]. rewrite nth_error_map in Ei. destruct (nth_error rs i) as [y|] eqn:Er; [|discriminate]. injection Ei as <-.
    destruct (nth_error (HB.b_log b) i) as [x|] eqn:Ex; [|apply nth_error_None in Ex; lia].
    exact (ConnSafe.persists_goes _ _ (HK.reused_persists K Kok Kq C cap OK QOK HR Hcap _ _ _ _ _ _ R So Ex Er ltac:(lia))). }
  destruct (texts_cover c _ _ _ _ false Cp F G N E) as (k & j & Ck & Eo & _ & Es & Ft & Ex). exists k, j. split; [exact Ck|]. split; [exact Eo|]. split; [|split; [exact Ft|exact Ex]].
  intros i a Ei. rewrite Es, nth_error_firstn in Ei. destruct (i <? j); [|discriminate]. rewrite nth_error_map in Ei. destruct (nth_error rs i) as [y|] eqn:Er; [|discriminate]. injection Ei as <-.
  destruct (nth_error (HB.b_log b) i) as [x|] eqn:El; [|apply nth_error_None in El; assert (i < length rs) by (apply nth_error_Some; congruence); lia].
  destruct (HO.forall2_at _ _ _ Wh _ _ Er) as (m0 & Em & Eq). pose proof (Ea _ _ _ El Er) as S0. exists x, m0, (fst y). split; [reflexivity|]. split; [exact Em|]. split; [exact Eq|]. split; [exact S0|].
  split; [exact (source_text _ _ _ S0)|exact (proj2 (source_octets K Kok Kq C cap OK QOK HR Hcap _ _ _ S0))].
Qed.

(** ** The run of the second hop (IV450) *)

(** [k], [h]: HF's client and server; [j]: how many of HAProxy's texts the
    client has begun. *)
Record Second (c : ccfg) (d : scfg) (m1 m2 : nat) (q1 q2 a1 a2 : request) (x1 x2 : HapEmit.phi * HapHtx.htx) (later : bytes) (k : cconn) (j : nat) (h : sconn) : Prop := mkSecond {
  se_pair : Pair K Kq C cap qs t m1 m2 q1 q2 a1 a2 x1 x2 later;
  se_out : c_out k = HB.b_sent b;
  se_begun : Begun (c_sent k);
  se_log : s_log h = [Took a1; Took a2];
  se_got : exists z, t_rcv K t = s_all h ++ z;
  se_run : JRun c d jfresh (k, h);
  se_taken : TextTaken Q.conf_default V Call Disp PCall KR d (HC.text x1) (HC.text x2) a1 a2 [later] n h;
  se_obs : conn_obs k h = ngx_obs (firstn j (sent_texts K t)) n;
  se_safe : ~ ChainSmuggling (conn_obs k h) 0;
  se_written : Written k 0 /\ Written k 1 }.

Lemma first_persists m1 m2 q1 q2 a1 a2 x1 x2 later : Pair K Kq C cap qs t m1 m2 q1 q2 a1 a2 x1 x2 later -> ReqPersists false a1.
Proof.
  intros P. destruct (pa_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P) as (l & El). destruct (HO.run_back K _ _ (ho_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as (es & R).
  destruct (mid_sourced K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H) as (rs & So & _).
  pose proof (HC.sourced_text K Kok Kq C cap OK QOK HR Hcap _ _ So) as Tx.
  exact (HK.source_persists K Kok Kq C cap OK QOK HR Hcap _ _ _ (pa_src1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P) (HK.reused_open _ _ 0 x1 R Tx ltac:(rewrite El; reflexivity) ltac:(rewrite El; cbn; lia))).
Qed.

Theorem second_hop_run c d : c_persist c = true -> k_proxy d = false ->
  exists m1 m2 q1 q2 a1 a2 x1 x2 later k j h, Second c d m1 m2 q1 q2 a1 a2 x1 x2 later k j h.
Proof.
  intros Cp Px. destruct (two_requests K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as (m1 & m2 & q1 & q2 & a1 & a2 & x1 & x2 & later & P).
  pose proof (first_persists _ _ _ _ _ _ _ _ _ P) as Pe. pose proof P as [_ _ _ _ S1 S2 Er _ _ _ _ _].
  pose proof (ho_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as T. pose proof (ho_repr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Rp. pose proof (ho_cont _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as G. pose proof (ho_short _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Sh.
  destruct (ho_net _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (y & En).
  assert (Ex : t_rcv K t = xs (HC.text x1 :: HC.text x2 :: [later])) by (rewrite xs_concat, Er; cbn [concat]; rewrite app_nil_r; reflexivity).
  assert (Sh' : NgxHF.Short (xs (HC.text x1 :: HC.text x2 :: [later]))).
  { rewrite <- Ex. destruct (net_front K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H) as (r & E). unfold NgxHF.Short in *. rewrite E, !length_app in Sh. lia. }
  rewrite Ex in T. pose proof (source_text _ _ _ S1) as U1. pose proof (source_text _ _ _ S2) as U2.
  assert (Ns : HB.b_sent b <> []) by (rewrite En, Er; destruct (tx_reads _ _ U1) as [N _]; destruct (HC.text x1); [contradiction|discriminate]).
  destruct (second_client c Cp Ns) as (k & j & (Rk & Ak & _ & Fk) & Eo & Bg & Ft & Et).
  destruct (texts_arrived_front IR IRm BR BRm BRi on V Call Disp PCall KR CS _ _ _ _ [later] U1 U2 Sh' n (t_kept K t) T Rp G Pe) as (z & Ez).
  assert (Ck : ConnSafe.Client c k (arrived n)).
  { split; [exact Rk|]. split; [exact Ak|]. split; [|exact Fk]. exists (z ++ y). rewrite Eo, En, Ex, Ez, app_assoc. reflexivity. }
  destruct (ngx_texts_safe IR IRm BR BRm BRi on V Call Disp PCall KR CS _ _ _ _ [later] U1 U2 Sh' n (t_kept K t) T Rp G c d k _ Px Pe Ck Ft Et) as (h & [Tk J Ob Sf (W0 & W1 & _) _]).
  exists m1, m2, q1, q2, a1, a2, x1, x2, later, k, j, h. split; [exact P|exact Eo|exact Bg|exact (xt_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tk)| |exact J|exact Tk|exact Ob|rewrite Ob; exact Sf|split; assumption].
  exists z. rewrite (texts_arrived IR IRm BR BRm BRi on V Call Disp PCall KR CS _ _ _ _ [later] U1 U2 Sh' n (t_kept K t) T Rp G d h Tk), Ex. exact Ez.
Qed.

(** ** Both hops (IV451) *)

(** The [i]-th request taken in the run of the second hop, next to the one
    taken in the first from which it comes. *)
Definition Follows12 (h1 h2 : sconn) (i m : nat) : Prop :=
  Traced K qs t i m /\ exists q a, nth_error (s_log h1) m = Some (Took q) /\ nth_error (s_log h2) i = Some (Took a) /\ nth_error qs m = Some q /\ HapForward.FwdCorr q a.

(** [k1]: the client's side of the first hop, a premise as in
    [HapSafe.hap_safe]; so are the evidence about the modes ([ExeM]) and
    [HeadFlags], which the first hop needs and the second does not. *)
Theorem both_hops_run c1 d1 k1 vs c2 d2 :
  HeadSpec.HeadFlags (HapInc.whole0 K C) -> HS1.ExeM K Qs (HapDemuxSem.no_undo K) kf cap cap e ->
  ConnSafe.Client c1 k1 (HS1.arrived K e) -> (HapDemux.d_eos K (snd (HS1.x_end e)) = true -> ConnSafe.Ended k1 (HS1.arrived K e)) -> ConnSafe.TextsOf vs (c_sent k1) -> xs vs = c_out k1 ++ c_left k1 ->
  c_persist c2 = true -> k_proxy d2 = false ->
  exists h1 k2 j h2 m1 m2, JRun c1 d1 jfresh (k1, h1) /\ JRun c2 d2 jfresh (k2, h2) /\
    c_out k2 = HB.b_sent b /\ Begun (c_sent k2) /\
    s_log h1 = map Took qs /\ m1 < m2 /\ Follows12 h1 h2 0 m1 /\ Follows12 h1 h2 1 m2 /\ length (s_log h2) = 2 /\
    conn_obs k1 h1 = HS1.hap_obs K vs e /\ conn_obs k2 h2 = ngx_obs (firstn j (sent_texts K t)) n /\
    ~ ChainSmuggling (conn_obs k1 h1) 0 /\ ~ ChainSmuggling (conn_obs k2 h2) 0.
Proof.
  intros HF X Ck Fk Fv Ev Cp Px. pose proof H as [Pq Lq LB St _ Gd W _ _ _ _ _ _ _].
  destruct (HS1.hap_safe K Kok Kq C kf OK QOK IO HR cap cap qs B e Hcap Hcap Pq Lq LB St Gd HF X c1 d1 k1 vs us W Ck Fk Fv Ev) as (h1 & _ & (Fo & J1 & O1 & N1 & _)).
  pose proof (HapServer.fo_log _ _ _ _ _ _ _ Fo) as L1.
  destruct (second_hop_run c2 d2 Cp Px) as (m1 & m2 & q1 & q2 & a1 & a2 & x1 & x2 & later & k2 & j & h2 & [P Eo Bg L2 _ J2 _ O2 N2 _]).
  destruct (traced_pair K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H _ _ _ _ _ _ _ _ _ P) as (T1 & T2). destruct P as [_ _ E1 E2 _ _ _ _ C1 C2 _ _].
  exists h1, k2, j, h2, m1, m2. split; [exact J1|]. split; [exact J2|]. split; [exact Eo|]. split; [exact Bg|]. split; [exact L1|].
  split; [exact (proj1 (origin_order K Kq C kf cap IR BR V Call Disp PCall KR qs us B t H 0 1 m1 m2 Nat.lt_0_1 T1 T2))|].
  split; [split; [exact T1|]; exists q1, a1; rewrite L1, L2, nth_error_map, E1; auto|]. split; [split; [exact T2|]; exists q2, a2; rewrite L1, L2, nth_error_map, E2; auto|].
  split; [rewrite L2; reflexivity|]. split; [exact O1|]. split; [exact O2|]. split; [rewrite O1; exact N1|exact N2].
Qed.
End Hops.
