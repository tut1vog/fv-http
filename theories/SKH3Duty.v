(** * SK-Q7-T31 to T40: what the two ends of HTTP/3 have to do, and the
      verdict of SD 2.2

    SD 2.2 on one direct HTTP/3 connection: [Viol3], [Pending3], [Safe3].
    [viol3_side]: [Viol3] is the direct verdict [FSFinalNine.sideF_of] of
    [Http3].

    What conformance gives, with the duty to complete ([FSH3Done.Read_out],
    HSD-H3-G5, Required) and nothing else:
    - [conf22_verdict]: a desync is exactly [FSJoinGap.Astray_open], an
      octet that is used and whose response was bound to a request of a
      stream on which the client had written nothing.  The message rules
      are not needed: [FSThree22.full22_verdict] asks for them;
    - [never_pending3]: no boundary is ever left open, so [Pending3] never
      happens; [viol_stays3]: a desync is never undone, so [prefix_safe3]:
      no desync at the end means [Safe3] on every prefix.

    The conditions (T32, T37, T38):
    - [open_safe]: conformance, [Read_out], [FSH3Entry.Timely_open],
      [HXMade3.Own_stream] and [TRMade3.By_stream] leave [Safe3] on every
      prefix.  [FSH3DutyEx.filed_safe] asks for [FSH3Duty.Filed], which is
      strictly more: [filed_weaker], [filed_strict];
    - [viol_exact3]: with [Own_stream] and [By_stream] a desync is exactly
      a used octet whose response was bound to its own stream before
      anything was written there ([Used_unopened]);
    - [used_begun]: the client uses an octet only for a request that it has
      begun.  That is of [TRMade3.W_take], not a contract of the
      application;
    - [opened_frame]: a stream is opened by a whole frame that the client
      wrote on it, of any type, the unknown ones too (RFC 9114 sections 4.1
      and 9); octets that have only come do not open it.

    The witnesses (T34, T35, T36):
    - [early3]: the two responses are bound to the two requests before the
      client has opened either stream.  Both ends go by the stream, the
      content is used, and it is a desync, under every reading, at both
      levels, under every method rule, and of a server that is independent
      and always keeps the rules ([bound_early]).  So the reachable domain
      of an independent server rules none of it out: it is a record of the
      model, as [SKH2Duty.timing_needed] is for HTTP/2;
    - [ahead_split]: on the connection of [FSH3Use.ahead_], where the
      client wrote a frame of an unknown type first and the server answered
      on that stream, the response is bound to a stream that is opened and
      whose request has not begun.  SD 2.1 has a desync; SD 2.2 has none,
      and every prefix is [Safe3].  Of the answers before the request that
      were looked at, this one has a ground of its own in the text, and SD
      2.2 does not count it.  What it is given is [Conf21] and [Read_out],
      not [FullMessageConf22] and not [Bound]: docs/sk-q7-t31.md says what
      is shown of it and what is not;
    - [right_safe3]: the execution that meets every condition, whose
      content is used, is [Safe3] on every prefix, under every reading and
      every method rule.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackSection HFXH3Free HFXH3Units HFXH3Plays HFXH3End HXMade3 TRCommon TRConn3 TRDesyncThree TRUnits3 TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Use FSH3Entry FSJoinGap.
From FvHttp Require Import FSH3Resp FSH3Stage FSH3Msg.
From FvHttp Require TRTalk TRRelay TRSides TRExact3 TRDesyncPair FSJoinState FSFinalNine FSH3Side FSH3Done FSH3Full FSThree22 FSH3Duty FSH3DutyEx FSServer FSEarly.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The three states of SD 2.2 on one direct connection *)
Definition Viol3 (t : list wev) : Prop := TRRelay.Desync_on (FSH3Side.side3o t).
Definition Pending3 (t : list wev) : Prop := ~ Viol3 t /\ FSJoinState.Open_end (TRSides.side3 t).
Definition Safe3 (t : list wev) : Prop := ~ Viol3 t /\ ~ FSJoinState.Open_end (TRSides.side3 t).
Theorem viol3_side rd cc sc t : Viol3 t <-> TRRelay.Desync_on (FSFinalNine.sideF_of rd cc sc TRTalk.Http3 t).
Proof. reflexivity. Qed.

(** ** Beginnings of an execution *)
Theorem conn_app a b : conn (a ++ b) = conn a ++ conn b.
Proof. unfold conn. now rewrite inner_app, under_app. Qed.
Lemma wrun_front a b s : WRun (a ++ b) s -> exists s0, WRun a s0.
Proof.
  revert s. induction b as [|e b IH] using rev_ind; intros s W; [rewrite app_nil_r in W; eauto|]. rewrite app_assoc in W.
  remember ((a ++ b) ++ [e]) as l eqn:El. destruct W as [|t s' e' s'' W _|t s' i p n W _ _ _ _ _];
    [destruct (a ++ b); discriminate El|idtac..]; apply app_inj_tail in El as [El _]; subst t; exact (IH _ W).
Qed.

(** ** What conformance and the duty to complete give *)
Section Conform.
Variables (v : side -> level) (r : timing) (cfg : config).

Lemma conf21_front a b : Conf21 v r cfg (a ++ b) -> Conf21 v r cfg a.
Proof. intros ((s & W) & C). split; [exact (wrun_front _ _ _ W)|]. rewrite conn_app in C. exact (conf_front _ _ _ _ _ C). Qed.

(** The verdict, with no premise on the messages. *)
Theorem conf22_verdict t : Conf21 v r cfg t -> FSH3Done.Read_out (conn t) -> (Viol3 t <-> Astray_open t).
Proof.
  intros C O. pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & _). pose proof (wrun_c _ _ W) as R.
  pose proof (FSH3Done.unmet_exact _ _ R Sd) as U. pose proof (FSH3Done.out_unmet _ _ R Sd O) as Um.
  unfold Viol3. rewrite (FSH3Side.desync3o _ _ W (FSThree22.sound_good _ Sd (FSThree22.out_then _ _ R Sd O))). apply U in Um. tauto.
Qed.
(** No boundary is left open. *)
Theorem never_pending3 t : Conf21 v r cfg t -> FSH3Done.Read_out (conn t) -> ~ Pending3 t.
Proof.
  intros C O [_ X]. pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & _). exact (FSThree22.out_closed _ _ W Sd O X).
Qed.
(** A desync is not undone. *)
Lemma astray_open_front a b s : WRun (a ++ b) s -> Astray_open a -> Astray_open (a ++ b).
Proof.
  intros W (i & p & n & k & T & O & N). destruct (wrun_front _ _ _ W) as (s0 & W0). exists i, p, n, k. split; [apply in_or_app; now left|].
  split; [rewrite inner_app; exact (octet_more _ _ _ _ _ O)|]. intros (m0 & M & Op). apply N.
  destruct (octet_made _ _ _ _ _ (wrun_m _ _ W0) O) as (src & m1 & M1). rewrite inner_app in M.
  destruct (made_one _ _ _ _ _ _ M (made_more _ (inner b) _ _ _ M1)) as [E1 E2]. subst m1. exists m0. split; [rewrite E1; exact M1|exact Op].
Qed.
Theorem viol_stays3 a b : Conf21 v r cfg (a ++ b) -> FSH3Done.Read_out (conn (a ++ b)) -> Viol3 a -> Viol3 (a ++ b).
Proof.
  intros C O X. pose proof (conf21_front _ _ C) as Ca. rewrite conn_app in O. pose proof (FSH3Full.full_front _ _ O) as Oa.
  rewrite (conf22_verdict _ C ltac:(now rewrite conn_app)). rewrite (conf22_verdict _ Ca Oa) in X. destruct C as ((s & W) & _). exact (astray_open_front _ _ _ W X).
Qed.
Theorem prefix_safe3 t : Conf21 v r cfg t -> FSH3Done.Read_out (conn t) -> ~ Astray_open t -> forall a b, t = a ++ b -> Safe3 a.
Proof.
  intros C O N a b ->. pose proof (conf21_front _ _ C) as Ca. rewrite conn_app in O. pose proof (FSH3Full.full_front _ _ O) as Oa.
  split; [rewrite (conf22_verdict _ Ca Oa)|].
  - intros A. destruct C as ((s & W) & _). exact (N (astray_open_front _ _ _ W A)).
  - pose proof (conf21_sound _ _ _ _ Ca) as Sd. destruct Ca as ((s & W) & _). exact (FSThree22.out_closed _ _ W Sd Oa).
Qed.

(** ** The conditions *)
(** The weakest of the three duties that are known to be enough. *)
Theorem open_safe t : Conf21 v r cfg t -> FSH3Done.Read_out (conn t) -> Timely_open (inner t) -> Own_stream (inner t) -> By_stream t -> forall a b, t = a ++ b -> Safe3 a.
Proof.
  intros C O G S B. apply (prefix_safe3 _ C O). destruct C as ((s & W) & _). exact (there_fine _ _ W G S B).
Qed.
(** A response whose content is used, bound to its own stream before
    anything was written there. *)
Definition Used_unopened (t : list wev) : Prop := exists i p k m0, Takes t i p i /\ Octet (inner t) i p k /\ Made (inner t) k (Some i) m0 /\ ~ Opened i (under m0).
Theorem viol_exact3 t : Conf21 v r cfg t -> FSH3Done.Read_out (conn t) -> Own_stream (inner t) -> By_stream t -> (Viol3 t <-> Used_unopened t).
Proof.
  intros C O S B. rewrite (conf22_verdict _ C O). pose proof C as ((s & W) & _). split.
  - intros (i & p & n & k & T & Oc & N). pose proof (B _ _ _ T) as ->. destruct (own_source _ _ _ _ _ W S Oc) as (m0 & M).
    exists i, p, k, m0. split; [exact T|]. split; [exact Oc|]. split; [exact M|]. intros Op. apply N. exists m0. auto.
  - intros (i & p & k & m0 & T & Oc & M & N). exists i, p, i, k. split; [exact T|]. split; [exact Oc|].
    intros (m1 & M1 & Op). destruct (made_one _ _ _ _ _ _ M M1) as [_ <-]. exact (N Op).
Qed.
End Conform.

(** The client uses an octet only for a request that it has begun: of the
    execution, not of the application. *)
Theorem used_begun t s i p n : WRun t s -> Takes t i p n -> Begun n (conn t).
Proof.
  induction 1 as [|t s e s' W IH _|t s i' p' n' W IH _ _ _ _ B]; intros T; [destruct T|idtac..];
    apply in_app_or in T as [T|[T|[]]]; try discriminate T;
    try (unfold conn; rewrite inner_app, under_app; exact (begun_stays _ _ _ (IH T)));
    try (injection T as -> -> ->; unfold conn; rewrite inner_app, under_app; exact (begun_stays _ _ _ B)).
Qed.

(** ** A stream is opened by a whole frame of any type *)
Theorem opened_frame j c : Opened j c <-> exists txt u fs c1 c2, c = c1 ++ CX (XSay AtClient j txt u fs) :: c2.
Proof.
  unfold Opened. split.
  - intros N. destruct (said AtClient j (xs c)) as [|[txt u] l] eqn:E; [now destruct N|]. clear N.
    assert (I : In (txt, u) (said AtClient j (xs c))) by (rewrite E; now left). apply said_in in I as (fs & I).
    apply cx_in_xs, in_split in I as (c1 & c2 & E2). exists txt, u, fs, c1, c2. exact E2.
  - intros (txt & u & fs & c1 & c2 & ->) E. assert (I : In (XSay AtClient j txt u fs) (xs (c1 ++ CX (XSay AtClient j txt u fs) :: c2))).
    { apply cx_in_xs. apply in_or_app. right. now left. }
    assert (Q : In (txt, u) (said AtClient j (xs (c1 ++ CX (XSay AtClient j txt u fs) :: c2)))) by (apply said_in; now exists fs).
    rewrite E in Q. destruct Q.
Qed.

(** ** The responses bound before the streams are opened *)
Definition early3 : list wev := put_next before_bye (len greet) by_lane [Some 0; Some 4] used_ ++ map WOf (map MConn farewell).
Lemma early3_conn : conn early3 = full_. Proof. vm_compute. reflexivity. Qed.
Lemma early3_goes : goes_w early3 = true. Proof. vm_compute. reflexivity. Qed.
Theorem early_record (q : rule) (v : side -> level) (r : timing) : FSThree22.FullMessageConf22 q base3 v r plain early3 /\ Own_stream (inner early3) /\ By_stream early3 /\ (exists i p n, Takes early3 i p n) /\ ~ Timely_open (inner early3) /\ Viol3 early3.
Proof.
  assert (C : MessageConf21 q base3 v r plain early3) by (apply msg_on; [exact early3_goes|exact early3_conn]).
  assert (O : FSH3Done.Read_out (conn early3)) by (rewrite early3_conn; exact full_out).
  assert (S : Own_stream (inner early3)) by (apply own_streamb_ok; vm_compute; reflexivity).
  assert (B : By_stream early3) by (apply by_streamb_ok; vm_compute; reflexivity).
  assert (T : Takes early3 0 0 0) by (unfold Takes; vm_compute; tauto).
  assert (Oc : Octet (inner early3) 0 0 0) by (exact (owner_ok 0 0 0 (inner early3) [] ltac:(vm_compute; reflexivity))).
  assert (X : Used_unopened early3).
  { destruct (cause [] 0 (inner early3)) as [[src c]|] eqn:Ec; [|vm_compute in Ec; discriminate Ec].
    destruct (cause_ok src c (inner early3) [] 0 Ec) as (m1 & M & Uc). cbn [app makes List.length Nat.add] in M.
    vm_compute in Ec. injection Ec as <- <-. exists 0, 0, 0, m1. split; [exact T|]. split; [exact Oc|]. split; [exact M|].
    unfold Opened. rewrite Uc. vm_compute. intros Z. exact (Z eq_refl). }
  split; [split; [exact C|exact O]|]. split; [exact S|]. split; [exact B|]. split; [exists 0, 0, 0; exact T|].
  assert (V : Viol3 early3) by (apply (viol_exact3 v r plain _ (proj1 C) O S B); exact X).
  split; [|exact V]. intros G. refine (proj1 (open_safe v r plain _ (proj1 C) O G S B early3 [] ltac:(now rewrite app_nil_r)) _). exact V.
Qed.
(** It is of a server that is independent and always keeps the rules. *)
Theorem bound_early (q : rule) (v : side -> level) (r : timing) : FSH3Duty.Bound q base3 v r plain (FSH3Duty.under_ early3).
Proof.
  assert (F : forall q0, FSH3Duty.Full_ q0 base3 v r plain early3) by (intros q0; split; [apply msg_on; [exact early3_goes|exact early3_conn]|rewrite early3_conn; exact full_out]).
  assert (T : FSH3Full.Told_first AtServer (conn early3)) by (rewrite early3_conn; intros i c1 c2 Ec; exact (proj1 full_whole AtServer i c1 c2 Ec)).
  assert (L : q <> SentR -> FSH3Duty.Bound q base3 v r plain (FSH3Duty.under_ early3)) by (intros N; now apply (FSH3Duty.bound_local _ _ _ _ _ _ N (F q))).
  destruct q; [apply L; discriminate|exact (FSH3Duty.cautious_bound _ _ _ _ _ (F CautiousR) T)|apply L; discriminate].
Qed.

(** ** [Filed] is strictly more than the three duties *)
Theorem filed_weaker q p (v : side -> level) r cfg t : FSH3Duty.Full_ q p v r cfg t -> FSH3Duty.Filed (FSH3Duty.under_ t) -> Timely_open (inner t) /\ Own_stream (inner t).
Proof.
  intros F Fd. destruct (FSH3Duty.filed_fine _ Fd) as [S T]. rewrite (FSH3DutyEx.under_bare _ _ _ _ _ _ F) in S, T. auto.
Qed.

(** A record that meets the three duties, and is not [Filed]: the
    responses are bound once the client has written both requests, before
    any octet of them has come to the server. *)
Definition mid3 : list wev := put_next before_bye (len greet + 4) by_lane [Some 0; Some 4] used_ ++ map WOf (map MConn farewell).
Theorem filed_strict (q : rule) (v : side -> level) (r : timing) : FSThree22.FullMessageConf22 q base3 v r plain mid3 /\ Timely_open (inner mid3) /\ Own_stream (inner mid3) /\ By_stream mid3 /\
  (exists i p n, Takes mid3 i p n) /\ (forall a b, mid3 = a ++ b -> Safe3 a) /\ ~ FSH3Duty.Filed (FSH3Duty.under_ mid3).
Proof.
  assert (C : MessageConf21 q base3 v r plain mid3) by (apply msg_on; [vm_compute; reflexivity|vm_compute; reflexivity]).
  assert (O : FSH3Done.Read_out (conn mid3)) by (replace (conn mid3) with full_ by (vm_compute; reflexivity); exact full_out).
  assert (G : Timely_open (inner mid3)) by (apply openb_ok; vm_compute; reflexivity).
  assert (S : Own_stream (inner mid3)) by (apply own_streamb_ok; vm_compute; reflexivity).
  assert (B : By_stream mid3) by (apply by_streamb_ok; vm_compute; reflexivity).
  split; [split; [exact C|exact O]|]. split; [exact G|]. split; [exact S|]. split; [exact B|]. split; [exists 0, 0, 0; unfold Takes; vm_compute; tauto|].
  split; [exact (open_safe v r plain _ (proj1 C) O G S B)|].
  intros [_ H]. specialize (H (map SOf (firstn 14 (inner mid3))) (SOf (MMake (Some 0))) (map SOf (skipn 15 (inner mid3))) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  vm_compute in H. exact (H eq_refl).
Qed.

(** ** The duties on the server layer *)
Theorem servers_safe3 q p (v : side -> level) (r : timing) cfg : FSH3Duty.ServersM3 q p v r cfg
  (fun t => Timely_open (inner t) -> Own_stream (inner t) -> By_stream t -> forall a b, t = a ++ b -> Safe3 a).
Proof. apply FSH3Duty.servers3_msg. intros t [C O] _ G S B. exact (open_safe v r cfg t (proj1 C) O G S B). Qed.

(** ** The same octets, bound at another time *)
Definition srcs_of (t : list wev) : list (option nat) := makes (inner t).
Theorem rebind3 (q : rule) (v : side -> level) (r : timing) : conn early3 = conn right_ /\ srcs_of early3 = srcs_of right_ /\
  (forall i p n, Takes early3 i p n <-> Takes right_ i p n) /\ Viol3 early3 /\ ~ Viol3 right_.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [intros i p n; unfold Takes; vm_compute; tauto|].
  split; [destruct (early_record q v r) as (_ & _ & _ & _ & _ & V); exact V|].
  assert (C : MessageConf21 q base3 v r plain right_) by (apply msg_on; [vm_compute; reflexivity|vm_compute; reflexivity]).
  assert (O : FSH3Done.Read_out (conn right_)) by (vm_compute; exact full_out).
  assert (G : Timely_open (inner right_)) by (apply openb_ok; vm_compute; reflexivity).
  assert (S : Own_stream (inner right_)) by (apply own_streamb_ok; vm_compute; reflexivity).
  assert (B : By_stream right_) by (apply by_streamb_ok; vm_compute; reflexivity).
  exact (proj1 (open_safe v r plain _ (proj1 C) O G S B right_ [] ltac:(now rewrite app_nil_r))).
Qed.

(** ** The conditions are not empty *)
Theorem right_safe3 (q : rule) (v : side -> level) (r : timing) : FSThree22.FullMessageConf22 q base3 v r plain right_ /\ Timely_open (inner right_) /\ Own_stream (inner right_) /\ By_stream right_ /\
  (exists i p n, Takes right_ i p n) /\ forall a b, right_ = a ++ b -> Safe3 a.
Proof.
  assert (C : MessageConf21 q base3 v r plain right_) by (apply msg_on; [vm_compute; reflexivity|vm_compute; reflexivity]).
  assert (O : FSH3Done.Read_out (conn right_)) by (vm_compute; exact full_out).
  assert (G : Timely_open (inner right_)) by (apply openb_ok; vm_compute; reflexivity).
  assert (S : Own_stream (inner right_)) by (apply own_streamb_ok; vm_compute; reflexivity).
  assert (B : By_stream right_) by (apply by_streamb_ok; vm_compute; reflexivity).
  split; [split; [exact C|exact O]|]. split; [exact G|]. split; [exact S|]. split; [exact B|]. split; [exists 0, 0, 0; unfold Takes; vm_compute; tauto|].
  exact (open_safe v r plain _ (proj1 C) O G S B).
Qed.

(** ** A frame of an unknown type, and the two verdicts *)
Theorem ahead_split (v : side -> level) : Conf21 v ByteG plain ahead_x /\ FSH3Done.Read_out (conn ahead_x) /\ Own_stream (inner ahead_x) /\ By_stream ahead_x /\
  Timely_open (inner ahead_x) /\ ~ Timely (inner ahead_x) /\ Desync_plus ahead_x /\ ~ Viol3 ahead_x /\ forall a b, ahead_x = a ++ b -> Safe3 a.
Proof.
  destruct (next_ahead v) as (C & O & G & S & B & D & N).
  assert (Q : ~ Viol3 ahead_x) by (rewrite (conf22_verdict v ByteG plain _ C O); exact N).
  split; [exact C|]. split; [exact O|]. split; [exact S|]. split; [exact B|]. split; [exact G|].
  split; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (ahead_there v))))))|]. split; [exact D|]. split; [exact Q|].
  exact (open_safe v ByteG plain _ C O G S B).
Qed.
