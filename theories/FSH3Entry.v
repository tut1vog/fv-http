(** * FS-III-B, FS54 to FS57 and FS59: HTTP/3 conformance with the rules on
      messages

    [MessageConf21 q p v r cfg t]: [FSH3Use.Conf21] with [FSH3Msg.Asks] of
    the client, and [Shaped] and [Answers q] of the server.  [p] is HF's
    parameter for the checks on fields, [q] says when a method binds.

    - [msg_exact]: there is no desync if and only if nothing is [Astray]
      and the declarations are [TRJust.Unmet]; [msg_verdict]: with
      [FSH3Done.Read_out] a desync is [Astray] and nothing else;
    - [msg_there]: at every level, under every reading and every rule it
      has an execution with two requests, their answers, right sources and
      right uses;
    - [msg_source], [msg_use]: one with a desync by the source alone, and
      one by the use alone.  So no rule on messages gives
      [HXMade3.Own_stream] or [TRMade3.By_stream];
    - [msg_done]: and no rule on messages gives the premise on
      declarations.  The client has read a whole response of the length
      that its Content-Length says, and declares it.  The server then
      resets the stream ([len_cut]), or sends trailers ([len_more]).
      Either is a desync.  The client here has failed the duty to complete
      (HSD-H3-G5, ruled 2027-01-01), which this entry does not ask for:
      [FSH3Full.FullMessageConf21] does, and neither is in it;
    - [msg_answers]: every response that is ended answers, by its method,
      the request on its stream;
    - [fine_but_ill]: without a desync, and a response that is none;
      [blind_apart]: the same connection is right when a method binds that
      the server knows, and wrong when it binds at once;
    - [msg_mono], [msg_all_formal], [within_msg], [msg_ends]: for SK and
      for DELTA;
    - [msg_next]: for SD 2.2 ([FSThree22]).  It keeps what the connection shows by itself
      and has another verdict on the source.  So any [V] of that form is
      settled by [Unmet], and with [Read_out] it is that verdict;
      [there_fine]: with [FSJoinGap.Astray_open] for it, where every
      response is made once its request is there.  A frame of an unknown
      type is enough, and [TRMade3.Begun] is not asked for;
      [next_ahead]: the connection on which SD 2.1 goes too far. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HFXPairEx HSH3Dom HSH3Inst TRCommon TRConn3 TRDesync TRDesyncThree TRExact3 TRJust TRUnits TRUnits3 TRVia3Ex TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Src FSH3Use FSJoinGap FSH3Done FSH3Msg FSH3Resp.
From FvHttp Require HFH3Fields HFH3Message HFH3Frames HFH3Examples.
From FvHttp Require FSInterp HFXH2PairEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation ans := HFXH2PairEx.ans.
Local Abbreviation fields2 := HFXH2PairEx.fields2.
Local Abbreviation len := List.length.

Definition MessageConf21 (q : rule) (p : policy) v r cfg (t : list wev) : Prop := Conf21 v r cfg t /\ Asks p (conn t) /\ Shaped p (conn t) /\ Answers q p (conn t).
Theorem msg_exact q p v r cfg t : MessageConf21 q p v r cfg t -> (~ Desync_plus t <-> ~ Astray t /\ Unmet (conn t)).
Proof. intros (C & _). exact (done21 _ _ _ _ C). Qed.
Theorem msg_verdict q p v r cfg t : MessageConf21 q p v r cfg t -> Read_out (conn t) -> (Desync_plus t <-> Astray t).
Proof. intros (C & _). exact (out21 _ _ _ _ C). Qed.
Theorem msg_answers p v r cfg t i m : MessageConf21 SentR p v r cfg t -> is_req i -> In (XFin AtServer i) (xs (conn t)) -> method_of (events AtClient i (conn t)) = Some m -> m <> s_CONNECT -> accepted p (HFH3Frames.Reply m) (events AtServer i (conn t)).
Proof. intros ((_ & R & _) & _ & _ & A) Rq F M N. exact (answers_right _ _ _ _ A Rq F M N R). Qed.

(** ** Messages that are right *)
Definition base3 : policy := Policy HFH3Fields.unextended HFH3Examples.no_hop HFH3Examples.no_extra.
Definition ask_ (m : bytes) (c : bytes) : list field := [(HFH3Fields.method_name, m); (HFH3Fields.scheme_name, B "http"); (HFH3Fields.path_name, c); (HFH3Fields.authority_name, B "a")].
Definition ok_ : list field := [(HFH3Fields.status_name, B "200")].
Definition get_ : bytes := B "GET".
Lemma ask_right m c : m = get_ \/ m = s_HEAD -> c = B "/a" \/ c = B "/b" -> accepted base3 HFH3Frames.Request [HFH3Frames.Headers (ask_ m c)].
Proof.
  intros Hm Hc. exists [], (ask_ m c), []. left. split; [reflexivity|]. split; [reflexivity|]. exists m. split; [split|].
  - exists (ask_ m c), []. split; [symmetry; apply app_nil_r|]. split; [|constructor]. unfold ask_. repeat (apply Forall_cons; [split; [reflexivity|]; split; [reflexivity|]; split; [discriminate|]; left; cbn; auto 6|]). constructor.
  - split; [reflexivity|]. right. exists (B "http"), c, (Some (B "a")), None. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [destruct Hm as [->| ->]; discriminate|]. split; [apply matchb_spec; destruct Hm as [->| ->]; reflexivity|]. split; [apply matchb_spec; reflexivity|]. left.
    split; [left; reflexivity|]. split; [left; apply matchb_spec; destruct Hc as [->| ->]; reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [exact I|]. unfold HFWebTarget.h3_required. cbn. intuition discriminate.
  - split; [exact I|]. split; [intros ->; destruct Hm as [Hm|Hm]; discriminate Hm|]. unfold HFH3Message.request_size. destruct Hm as [->| ->]; left; reflexivity.
Qed.
Lemma ok_layout fs : Forall (HFH3Fields.ordinary_line HFH3Examples.no_hop HFH3Fields.ResponseHead) fs -> HFH3Fields.layout HFH3Fields.unextended HFH3Examples.no_hop HFH3Fields.ResponseHead (ok_ ++ fs).
Proof. intros F. exists ok_, fs. split; [reflexivity|]. split; [|exact F]. constructor; [|constructor]. split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|]. left. reflexivity. Qed.
Lemma ok_status fs : field_values HFH3Fields.status_name (ok_ ++ fs) = [B "200"] -> HFH3Fields.response_control (ok_ ++ fs) 200.
Proof. intros E. exists (B "200"). split; [exact E|]. split; [apply matchb_spec; reflexivity|]. split; [reflexivity|]. lia. Qed.
Lemma ok_final m fs b tr : m <> s_CONNECT -> m <> s_HEAD -> Forall (HFH3Fields.ordinary_line HFH3Examples.no_hop HFH3Fields.ResponseHead) fs -> field_values HFH3Fields.status_name (ok_ ++ fs) = [B "200"] -> HFH3Message.length_ok (ok_ ++ fs) b -> HFH3Message.trailers HFH3Fields.unextended HFH3Examples.no_hop tr ->
  HFH3Message.final_message HFH3Fields.unextended HFH3Examples.no_hop m (ok_ ++ fs) b tr.
Proof.
  intros N N' F S L T. exists 200. split; [split; [exact (ok_layout _ F)|exact (ok_status _ S)]|]. split; [lia|]. split; [exact T|]. split; [intros [X|X]; discriminate X|]. right.
  split; [intros [E _]; exact (N E)|]. right. split; [|exact L]. unfold HFH3Message.no_content. intros [E|E]; [exact (N' E)|lia].
Qed.
Lemma get_plain : get_ <> s_CONNECT /\ get_ <> s_HEAD. Proof. split; discriminate. Qed.
Lemma ok_right b : accepted base3 (HFH3Frames.Reply get_) [HFH3Frames.Headers ok_; HFH3Frames.Data b].
Proof. exists [], ok_, [b]. left. split; [reflexivity|]. split; [constructor|]. destruct get_plain. apply (ok_final get_ [] [b] None); auto; [now left|exact I]. Qed.
Lemma other_get m : m <> s_CONNECT -> accepted base3 (HFH3Frames.Reply m) [HFH3Frames.Headers ok_].
Proof.
  intros N. exists [], ok_, []. left. split; [reflexivity|]. split; [constructor|]. exists 200. split; [split; [exact (ok_layout [] (Forall_nil _))|exact (ok_status [] eq_refl)]|]. split; [lia|]. split; [exact I|]. split; [intros [X|X]; discriminate X|]. right.
  split; [intros [E _]; exact (N E)|]. destruct (bytes_eqb m s_HEAD) eqn:E; [left; apply bytes_eqb_eq in E; split; [now left|reflexivity]|right]. split; [|now left]. unfold HFH3Message.no_content. intros [X|X]; [rewrite X in E; vm_compute in E; discriminate E|lia].
Qed.

(** ** Streams of a given connection *)
Lemma asks_by p c : (forall i, is_req i -> events AtClient i c = [] \/ accepted p HFH3Frames.Request (events AtClient i c)) -> (forall i, is_req i -> events AtClient i c = [] -> ~ In (XFin AtClient i) (xs c)) -> Asks p c.
Proof.
  intros H N i Rq. destruct (H i Rq) as [E|A]; [|split; [intros _; exact (accepted_well _ _ _ A)|auto]]. split; [now rewrite E|]. intros F. destruct (N i Rq E F).
Qed.
Theorem sent_by p c s : CRun c s -> (forall i m, is_req i -> m <> s_CONNECT -> method_of (events AtClient i c) = Some m -> Fits_ p (HFH3Frames.Reply m) (events AtServer i c) (In (XFin AtServer i) (xs c))) -> Answers SentR p c.
Proof.
  intros R H i m c1 x c2 Rq N E B. destruct (H i m Rq N B) as [W F]. assert (Ec : events AtServer i c = events AtServer i (c1 ++ [CX x]) ++ events AtServer i c2) by (rewrite E, <- events_app, <- app_assoc; reflexivity). split.
  - intros (txt & u & fs & ->). apply (well_front p _ _ (events AtServer i c2)). rewrite <- Ec. apply W. rewrite Ec, events_app. intros Z. apply app_eq_nil in Z as [Z _]. apply app_eq_nil in Z as [_ Z]. unfold events in Z. cbn in Z. rewrite Nat.eqb_refl in Z. discriminate Z.
  - intros ->. assert (E' : c = (c1 ++ [CX (XFin AtServer i)]) ++ c2) by (rewrite E, <- app_assoc; reflexivity). rewrite E' in R. destruct (fin_events AtServer i _ _ _ R ltac:(rewrite xs_app; apply in_or_app; right; now left)) as [J Z]. rewrite <- E' in J.
    specialize (F J). rewrite Ec, Z, app_nil_r, events_app in F. cbn in F. now rewrite app_nil_r in F.
Qed.
Lemma learned_by a b ms : (forall i m, In (i, m) ms -> Knows a i m) -> forallb (fun e => match e with CX (XSay AtServer i _ _ _) | CX (XFin AtServer i) => negb (i mod 4 =? 0) | _ => true end) a = true ->
  forallb (fun e => match e with CX (XSay AtServer i _ _ _) | CX (XFin AtServer i) => negb (i mod 4 =? 0) || existsb (fun x => fst x =? i) ms | _ => true end) b = true -> Learned (a ++ b).
Proof.
  intros K A S i c1 x c2 Rq E P. apply app_eq_app in E as (y & [[E1 E2]|[E1 E2]]).
  - destruct y as [|e y]; cbn in E2.
    + subst b. rewrite app_nil_r in E1. subst c1. cbn [forallb] in S. apply andb_true_iff in S as [S _]. unfold is_req in Rq. assert (Q : existsb (fun x => fst x =? i) ms = true) by (destruct P as [(txt & u & fs & ->)| ->]; cbn beta iota in S; rewrite Rq in S; exact S).
      apply existsb_exists in Q as ([j m] & I & Q). cbn in Q. apply Nat.eqb_eq in Q as ->. exists m. exact (K _ _ I).
    + injection E2 as <- _. exfalso. rewrite E1, forallb_app in A. apply andb_true_iff in A as [_ A]. cbn [forallb] in A. apply andb_true_iff in A as [A _]. unfold is_req in Rq. destruct P as [(txt & u & fs & ->)| ->]; cbn beta iota in A; rewrite Rq in A; discriminate A.
  - subst b. rewrite forallb_app in S. apply andb_true_iff in S as [_ S]. cbn [forallb] in S. apply andb_true_iff in S as [S _]. unfold is_req in Rq. assert (Q : existsb (fun x => fst x =? i) ms = true) by (destruct P as [(txt & u & fs & ->)| ->]; cbn beta iota in S; rewrite Rq in S; exact S).
    apply existsb_exists in Q as ([j m] & I & Q). cbn in Q. apply Nat.eqb_eq in Q as ->. exists m. subst c1. exact (knows_more _ _ _ _ (K _ _ I)).
Qed.
Ltac lanes i Rq := destruct i as [|[|[|[|[|i]]]]]; try discriminate Rq.
Ltac quiet_lane := vm_compute; reflexivity.
Lemma state_run c : goes_c c = true -> CRun c (state_ c). Proof. exact (goes_ c). Qed.

(** ** Executions *)
Lemma full_asks : Asks base3 full_.
Proof.
  apply asks_by; intros i Rq; lanes i Rq; try (left; quiet_lane); try (intros _; absent).
  - right. replace (events AtClient 0 full_) with [HFH3Frames.Headers (ask_ get_ (B "/a"))] by quiet_lane. apply ask_right; auto.
  - right. replace (events AtClient 4 full_) with [HFH3Frames.Headers (ask_ get_ (B "/b"))] by quiet_lane. apply ask_right; auto.
  - intros E. vm_compute in E. discriminate E.
  - intros E. vm_compute in E. discriminate E.
Qed.
Lemma full_shaped : Shaped base3 full_.
Proof.
  intros i Rq. exists get_. split; [discriminate|]. assert (X : events AtServer i full_ = [] /\ ~ In (XFin AtServer i) (xs full_) \/ events AtServer i full_ = [HFH3Frames.Headers ok_; HFH3Frames.Data (B "abc")]) by (lanes i Rq; [right; quiet_lane|right; quiet_lane|left; split; [quiet_lane|absent]]).
  destruct X as [[E N]| ->]; [split; [now rewrite E|intros F; destruct (N F)]|]. split; [intros _; apply accepted_well|intros _]; apply ok_right.
Qed.
Lemma full_sent : Answers SentR base3 full_.
Proof.
  apply (sent_by _ _ _ (state_run full_ ltac:(vm_compute; reflexivity))). intros i m Rq N M. assert (X : events AtServer i full_ = [] /\ ~ In (XFin AtServer i) (xs full_) \/ events AtServer i full_ = [HFH3Frames.Headers ok_; HFH3Frames.Data (B "abc")] /\ m = get_).
  { lanes i Rq; [right; split; [quiet_lane|]|right; split; [quiet_lane|]|left; split; [quiet_lane|absent]]; vm_compute in M; injection M as <-; reflexivity. }
  destruct X as [[E Nf]|[-> ->]]; [split; [now rewrite E|intros F; destruct (Nf F)]|]. split; [intros _; apply accepted_well|intros _]; apply ok_right.
Qed.
Ltac knows_here j s fs f := exists j, s, fs, f; split; [|split; [there|split; vm_compute; reflexivity]].
Lemma full_learned : Learned full_.
Proof.
  unfold full_. rewrite app_assoc. apply (learned_by _ _ [(0, get_); (4, get_)]); [|vm_compute; reflexivity|vm_compute; reflexivity]. intros i m [[= <- <-]|[[= <- <-]|[]]].
  - knows_here 0 (sec_ 0 (blk_ x61)) (fields2 qa) (@None feedback). exists [], (blocks (blk_ x61)), (UFrame (FHeaders (blk_ x61))), []. vm_compute. auto.
  - knows_here 0 (sec_ 4 (blk_ x62)) (fields2 qb) (@None feedback). exists [], (blocks (blk_ x62)), (UFrame (FHeaders (blk_ x62))), []. vm_compute. auto.
Qed.
Lemma full_answers q : Answers q base3 full_.
Proof.
  pose proof (conf_sound _ _ _ _ (there_is (fun _ => LMust) ByteG) AtClient) as Sd. pose proof (sent_known _ _ Sd full_sent) as K. destruct q; [exact K|exact full_sent|exact (learned_same _ _ full_learned K)].
Qed.
Lemma msg_on q t v r : goes_w t = true -> conn t = full_ -> MessageConf21 q base3 v r plain t.
Proof. intros G E. split; [split; [exact (goes_run _ G)|rewrite E; apply there_is]|]. rewrite E. split; [exact full_asks|]. split; [exact full_shaped|apply full_answers]. Qed.
Lemma full_out : Read_out full_.
Proof. pose proof (there_is (fun _ => LMust) ByteG) as C. pose proof (conf_sound _ _ _ _ C) as Sd. destruct C as ((s & R) & _). exact (told_out _ _ R Sd (proj1 full_whole)). Qed.
Theorem msg_there q v r : exists t, MessageConf21 q base3 v r plain t /\ Read_out (conn t) /\ Grounded (inner t) /\ By_stream t /\ Own_stream (inner t) /\ (exists i p n, Takes t i p n) /\ ~ Desync_plus t.
Proof.
  exists right_. assert (E : conn right_ = full_) by (vm_compute; reflexivity). assert (C : MessageConf21 q base3 v r plain right_) by (apply msg_on; [vm_compute; reflexivity|exact E]).
  assert (G : Grounded (inner right_)) by (apply grounded_ok; vm_compute; reflexivity). assert (B : By_stream right_) by (apply by_streamb_ok; vm_compute; reflexivity). assert (O : Own_stream (inner right_)) by (apply own_streamb_ok; vm_compute; reflexivity).
  split; [exact C|]. split; [rewrite E; exact full_out|]. split; [exact G|]. split; [exact B|]. split; [exact O|]. split; [exists 0, 0, 0; unfold Takes; vm_compute; tauto|].
  rewrite (msg_verdict _ _ _ _ _ _ C) by (rewrite E; exact full_out). apply fine_ok. vm_compute. reflexivity.
Qed.
Theorem msg_source q v r : exists t, MessageConf21 q base3 v r plain t /\ Read_out (conn t) /\ Grounded (inner t) /\ By_stream t /\ ~ Own_stream (inner t) /\ Desync_plus t.
Proof.
  exists wrong_source. assert (E : conn wrong_source = full_) by (vm_compute; reflexivity). assert (C : MessageConf21 q base3 v r plain wrong_source) by (apply msg_on; [vm_compute; reflexivity|exact E]).
  assert (G : Grounded (inner wrong_source)) by (apply grounded_ok; vm_compute; reflexivity). assert (B : By_stream wrong_source) by (apply by_streamb_ok; vm_compute; reflexivity). assert (A : Astray wrong_source) by (apply (astray_at _ 0 0 0); [vm_compute; tauto|vm_compute; reflexivity]).
  split; [exact C|]. split; [rewrite E; exact full_out|]. split; [exact G|]. split; [exact B|]. split; [|rewrite (msg_verdict _ _ _ _ _ _ C) by (rewrite E; exact full_out); exact A].
  intros O. destruct C as (C & _). pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & _). exact (proj1 (own_fine _ _ W Sd G O B) A).
Qed.
Theorem msg_use q v r : exists t, MessageConf21 q base3 v r plain t /\ Read_out (conn t) /\ Grounded (inner t) /\ Own_stream (inner t) /\ ~ By_stream t /\ Desync_plus t.
Proof.
  exists wrong_use. assert (E : conn wrong_use = full_) by (vm_compute; reflexivity). assert (C : MessageConf21 q base3 v r plain wrong_use) by (apply msg_on; [vm_compute; reflexivity|exact E]).
  assert (G : Grounded (inner wrong_use)) by (apply grounded_ok; vm_compute; reflexivity). assert (O : Own_stream (inner wrong_use)) by (apply own_streamb_ok; vm_compute; reflexivity). assert (A : Astray wrong_use) by (apply (astray_at _ 0 0 4); [vm_compute; tauto|vm_compute; reflexivity]).
  split; [exact C|]. split; [rewrite E; exact full_out|]. split; [exact G|]. split; [exact O|]. split; [|rewrite (msg_verdict _ _ _ _ _ _ C) by (rewrite E; exact full_out); exact A].
  intros B. destruct C as (C & _). pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & _). exact (proj1 (own_fine _ _ W Sd G O B) A).
Qed.

(** ** Messages that are right, and declared too soon *)
Definition tr_ : list field := [(B "accept-ranges", B "bytes")].
Definition blk_tr : bytes := [x00; x00; xe0].
Definition tr_t : bytes := [x01; x03] ++ blk_tr.
Definition measured_ : list cev := asked_ ++ [CX (XSay AtServer 0 len_t (UFrame (FHeaders blk_len)) (Some with_len)); say_d 0; come 0 13; CX (XRead AtClient 0 len_t (UFrame (FHeaders blk_len))); CX (XDec AtClient (Deliver (sec_ 0 blk_len) with_len None) 0); get_d 0; done0].
Definition len_cut : list cev := measured_ ++ [CX (XReset AtServer 0)].
Definition len_more : list cev := measured_ ++ [CX (XSay AtServer 0 tr_t (UFrame (FHeaders blk_tr)) (Some tr_)); fin_ 0].
Lemma len_conf v r c : c = len_cut \/ c = len_more -> Conf v r plain c.
Proof.
  intros H. apply plain_conf; [destruct H as [->| ->]; vm_compute; reflexivity|destruct H as [->| ->]; ends_play|]. unfold fits. generalize (v AtClient); generalize (v AtServer). intros a b. destruct H as [->| ->]; destruct a, b, r; vm_compute; reflexivity.
Qed.
Lemma len_line : Forall (HFH3Fields.ordinary_line HFH3Examples.no_hop HFH3Fields.ResponseHead) [(B "content-length", B "3")].
Proof.
  constructor; [|constructor]. split; [reflexivity|]. split; [reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [unfold HFH3Fields.fixed_hop; cbn [In fst]; intuition discriminate|]. split; [intro X; destruct X|discriminate].
Qed.
Lemma tr_layout : HFH3Message.trailers HFH3Fields.unextended HFH3Examples.no_hop (Some tr_).
Proof.
  exists [], tr_. split; [reflexivity|]. split; [constructor|]. constructor; [|constructor]. split; [reflexivity|]. split; [reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [unfold HFH3Fields.fixed_hop; cbn [In fst]; intuition discriminate|]. split; [intro X; destruct X|discriminate].
Qed.
Lemma len_ok : HFH3Message.length_ok with_len [B "abc"].
Proof. right. split; [discriminate|]. change (Forall (fun v => HFH3Message.decimal v 3) [B "3"]). constructor; [|constructor]. split; [apply matchb_spec|]; reflexivity. Qed.
Lemma len_right tr : tr = None \/ tr = Some tr_ -> accepted base3 (HFH3Frames.Reply get_) ([HFH3Frames.Headers with_len; HFH3Frames.Data (B "abc")] ++ match tr with None => [] | Some x => [HFH3Frames.Headers x] end).
Proof.
  intros H. destruct get_plain as [N1 N2]. exists [], with_len, [B "abc"]. destruct H as [->| ->]; [left|right; exists tr_]; (split; [reflexivity|]); (split; [constructor|]).
  - apply (ok_final get_ [(B "content-length", B "3")]); auto; [exact len_line|exact len_ok|exact I].
  - apply (ok_final get_ [(B "content-length", B "3")]); auto; [exact len_line|exact len_ok|exact tr_layout].
Qed.
Lemma len_messages q c : c = len_cut \/ c = len_more -> Asks base3 c /\ Shaped base3 c /\ Answers q base3 c.
Proof.
  intros H. assert (Fs : forall i, is_req i -> Fits_ base3 (HFH3Frames.Reply get_) (events AtServer i c) (In (XFin AtServer i) (xs c))).
  { intros i Rq. assert (X : events AtServer i c = [] /\ ~ In (XFin AtServer i) (xs c) \/ i = 0) by (lanes i Rq; [now right|left|left]; (split; [destruct H as [->| ->]; quiet_lane|destruct H as [->| ->]; absent])). destruct X as [[E N]| ->]; [split; [now rewrite E|intros F; destruct (N F)]|].
    destruct H as [->| ->].
    - replace (events AtServer 0 len_cut) with [HFH3Frames.Headers with_len; HFH3Frames.Data (B "abc")] by quiet_lane. split; [intros _; apply accepted_well; exact (len_right None (or_introl eq_refl))|absent].
    - replace (events AtServer 0 len_more) with [HFH3Frames.Headers with_len; HFH3Frames.Data (B "abc"); HFH3Frames.Headers tr_] by quiet_lane. split; [intros _; apply accepted_well|intros _]; exact (len_right (Some tr_) (or_intror eq_refl)). }
  assert (Q : Asks base3 c).
  { apply asks_by; intros i Rq; lanes i Rq; try (left; destruct H as [->| ->]; quiet_lane); try (intros _; destruct H as [->| ->]; absent).
    - right. replace (events AtClient 0 c) with [HFH3Frames.Headers (ask_ get_ (B "/a"))] by (destruct H as [->| ->]; quiet_lane). apply ask_right; auto.
    - intros E. destruct H as [->| ->]; vm_compute in E; discriminate E. }
  split; [exact Q|]. split; [intros i Rq; exists get_; split; [discriminate|exact (Fs i Rq)]|].
  assert (S : Answers SentR base3 c).
  { apply (sent_by _ _ (state_ c)); [destruct H as [->| ->]; apply state_run; vm_compute; reflexivity|]. intros i m Rq N M. assert (m = get_) as ->; [|exact (Fs i Rq)]. lanes i Rq; destruct H as [->| ->]; vm_compute in M; try discriminate M; injection M as <-; reflexivity. }
  pose proof (conf_sound _ _ _ _ (len_conf (fun _ => LMust) ByteG c H) AtClient) as Sd. pose proof (sent_known _ _ Sd S) as K. destruct q; [exact K|exact S|]. apply learned_same; [|exact K].
  assert (L : exists b, c = asked_ ++ b /\ forallb (fun e => match e with CX (XSay AtServer i _ _ _) | CX (XFin AtServer i) => negb (i mod 4 =? 0) || existsb (fun x => fst x =? i) [(0, get_)] | _ => true end) b = true)
    by (destruct H as [->| ->]; unfold len_cut, len_more, measured_; rewrite <- app_assoc; eexists; (split; [reflexivity|vm_compute; reflexivity])).
  destruct L as (b & -> & L). apply (learned_by _ _ [(0, get_)]); [|vm_compute; reflexivity|exact L]. intros i m [[= <- <-]|[]].
  knows_here 0 (sec_ 0 (blk_ x61)) (fields2 qa) (@None feedback). exists [], (blocks (blk_ x61)), (UFrame (FHeaders (blk_ x61))), []. vm_compute. auto.
Qed.
Definition len0 : nat -> option (list field) := fun j => match j with 0 => Some with_len | _ => None end.
Lemma len_soon (v : side -> level) (r : timing) c : c = len_cut \/ c = len_more -> D_message (deeds3 c) /\ ~ Unmet c.
Proof.
  intros H. pose proof (len_conf v r c H) as C. pose proof (conf_sound _ _ _ _ C) as Sd. pose proof C as ((s & R) & _).
  assert (D0 : Decodes AtClient 0 (xs c) len0) by (intros [|j] fs E; [injection E as <-|discriminate E]; exists (sec_ 0 blk_len), None; split; [destruct H as [->| ->]; there|reflexivity]).
  assert (K : exists c1 c2 z', c = c1 ++ done0 :: c2 /\ In (0, 13, true, true) (msgs false true 0 (place 0 0 len0 (heard AtClient 0 (xs c1)))) /\ In (0, z', true, false) (msgs false false 0 (full3 c false 0)) /\ (13 < z' \/ Gone false 0 c)).
  { exists (removelast measured_). destruct H as [->| ->].
    - exists [CX (XReset AtServer 0)], 13. split; [reflexivity|]. split; [there|]. split; [there|]. right. split; [absent|there].
    - exists [CX (XSay AtServer 0 tr_t (UFrame (FHeaders blk_tr)) (Some tr_)); fin_ 0], 18. split; [reflexivity|]. split; [there|]. split; [there|]. left. lia. }
  destruct K as (c1 & c2 & z' & E & I & I' & Q). split; [exact (more_breaks c s false 0 c1 c2 len0 0 13 z' R Sd eq_refl E D0 I I' Q)|]. intros U. destruct (gone_or_more c s c1 c2 len0 13 z' R Sd E D0 I I' Q U).
Qed.
Theorem msg_done q v r c : c = len_cut \/ c = len_more -> (exists t, MessageConf21 q base3 v r plain t /\ conn t = c) /\ ~ Unmet c /\ forall t, MessageConf21 q base3 v r plain t -> conn t = c -> Desync_plus t.
Proof.
  intros H. pose proof (len_conf v r c H) as C. pose proof (conf_sound _ _ _ _ C) as Sd. pose proof (len_messages q c H) as M. destruct (conf21_onto v r plain c 1 (fun _ _ => 0) (fun _ => None) C) as (t & Ct & Et & _); [intros; lia|intros n j E; discriminate E|].
  split; [exists t; split; [split; [exact Ct|rewrite Et; exact M]|exact Et]|]. pose proof C as ((s & R) & _).
  destruct (len_soon v r c H) as [Dm Nu].
  assert (All : forall t, MessageConf21 q base3 v r plain t -> conn t = c -> Desync_plus t) by (intros t' (((s' & W) & _) & _) Et'; apply (desync_is _ _ W); left; now rewrite Et').
  split; [exact Nu|exact All].
Qed.

(** ** Messages that are wrong *)
Definition ill_ : list cev := asked_ ++ [say_d 0; fin_ 0; come 0 5; get_d 0].
Definition ill_t : list wev := put_next ill_ (len asked_) (fun _ _ => 0) [Some 0] (use 0 5 0).
Theorem fine_but_ill v r : Conf21 v r plain ill_t /\ Asks base3 (conn ill_t) /\ Grounded (inner ill_t) /\ By_stream ill_t /\ Own_stream (inner ill_t) /\ (exists p, Takes ill_t 0 p 0) /\ ~ Desync_plus ill_t /\ forall p, ~ Shaped p (conn ill_t).
Proof.
  assert (E : conn ill_t = ill_) by (vm_compute; reflexivity). assert (Cc : Conf v r plain ill_).
  { apply plain_conf; [vm_compute; reflexivity|ends_play|]. unfold fits. generalize (v AtClient); generalize (v AtServer). intros a b. destruct a, b, r; vm_compute; reflexivity. }
  assert (C : Conf21 v r plain ill_t) by (split; [apply goes_run; vm_compute; reflexivity|rewrite E; exact Cc]). split; [exact C|]. rewrite E. split; [|split; [|split; [|split; [|split; [|split]]]]].
  - apply asks_by; intros i Rq; lanes i Rq; try (left; quiet_lane); try (intros _; absent).
    + right. replace (events AtClient 0 ill_) with [HFH3Frames.Headers (ask_ get_ (B "/a"))] by quiet_lane. apply ask_right; auto.
    + intros X. vm_compute in X. discriminate X.
  - apply grounded_ok. vm_compute. reflexivity. - apply by_streamb_ok. vm_compute. reflexivity. - apply own_streamb_ok. vm_compute. reflexivity. - exists 0. unfold Takes. vm_compute. tauto.
  - rewrite (conf21_verdict _ _ _ _ C) by (rewrite E; apply promptb_right; vm_compute; reflexivity). apply fine_ok. vm_compute. reflexivity.
  - intros p S. destruct (S 0 eq_refl) as (m & _ & _ & A). specialize (A ltac:(there)). replace (events AtServer 0 ill_) with [HFH3Frames.Data (B "abc")] in A by quiet_lane. exact (well_order _ _ _ (accepted_well _ _ _ A) eq_refl).
Qed.
(** The server writes content before it has read that the method is HEAD. *)
Definition blk_head : bytes := [x00; x00; xd2; xd6; x51; x02; x2f; x61; x50; x01; x61].
Definition blind_ : list cev := greet ++ [CX (XSay AtClient 0 (blocks blk_head) (UFrame (FHeaders blk_head)) (Some (ask_ s_HEAD (B "/a")))); CX (XFin AtClient 0); CX (XArrive AtClient 0 5); say_h 0; say_d 0; fin_ 0].
Theorem blind_apart v : Conf v ByteG plain blind_ /\ Asks base3 blind_ /\ Shaped base3 blind_ /\ Answers KnownR base3 blind_ /\ (forall p, ~ Answers SentR p blind_) /\ forall cfg, ~ Conf v ReadG cfg blind_.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - apply plain_conf; [vm_compute; reflexivity|ends_play|]. unfold fits. generalize (v AtClient); generalize (v AtServer). intros a b. destruct a, b; vm_compute; reflexivity.
  - apply asks_by; intros i Rq; lanes i Rq; try (left; quiet_lane); try (intros _; absent).
    + right. replace (events AtClient 0 blind_) with [HFH3Frames.Headers (ask_ s_HEAD (B "/a"))] by quiet_lane. apply ask_right; auto.
    + intros X. vm_compute in X. discriminate X.
  - intros i Rq. exists get_. split; [discriminate|]. assert (X : events AtServer i blind_ = [] /\ ~ In (XFin AtServer i) (xs blind_) \/ events AtServer i blind_ = [HFH3Frames.Headers ok_; HFH3Frames.Data (B "abc")]) by (lanes i Rq; [right; quiet_lane|left; split; [quiet_lane|absent]|left; split; [quiet_lane|absent]]).
    destruct X as [[E N]| ->]; [split; [now rewrite E|intros F; destruct (N F)]|]. split; [intros _; apply accepted_well|intros _]; apply ok_right.
  - intros i m c1 x c2 Rq N E (j & _ & _ & _ & (a & txt & u & b & H & _) & _). exfalso. assert (Z : heard AtServer i (xs blind_) = []) by (lanes i Rq; quiet_lane). rewrite E, xs_app, heard_app, H in Z. destruct a; discriminate Z.
  - intros p A. assert (Q : B "abc" = []) by (apply (head_no_content p blind_ 0 A eq_refl); [quiet_lane|vm_compute; auto]). discriminate Q.
  - intros cfg C. assert (E : own AtServer blind_ = own AtServer (greet ++ [CX (XArrive AtClient 0 5)]) ++ say_h 0 :: [say_d 0; fin_ 0]) by (vm_compute; reflexivity). pose proof (proj2 (need_at _ _ _ _ _ _ _ _ _ _ C E eq_refl eq_refl)) as Q. vm_compute in Q. discriminate Q.
Qed.
Theorem msg_proper q v r : (forall p cfg t, MessageConf21 q p v r cfg t -> Conf21 v r cfg t) /\ exists t, Conf21 v r plain t /\ forall p, ~ MessageConf21 q p v r plain t.
Proof. split; [intros p cfg t (C & _); exact C|]. destruct (fine_but_ill v r) as (C & _ & _ & _ & _ & _ & _ & N). exists ill_t. split; [exact C|]. intros p (_ & _ & S & _). exact (N p S). Qed.

(** ** For SK, and for DELTA *)
Definition MsgWithin21 q p v r (P : list wev -> Prop) : Prop := forall cfg t, MessageConf21 q p v r cfg t -> P t.
Definition qle (q q' : rule) : bool := match q, q' with CautiousR, _ | SentR, (SentR | KnownR) | KnownR, KnownR => true | _, _ => false end.
Lemma answers_mono q q' p c : Sound3 AtClient (xs c) -> qle q q' = true -> Answers q p c -> Answers q' p c.
Proof. intros S L A. destruct q, q'; try discriminate L; auto; [exact (sent_known _ _ S A)|exact (sent_known _ _ S (cautious_sent _ _ S A))|exact (cautious_sent _ _ S A)]. Qed.
Theorem msg_mono q q' p v r v' r' P : qle q q' = true -> conf_le v r v' r' -> MsgWithin21 q' p v' r' P -> MsgWithin21 q p v r P.
Proof.
  intros Q L H cfg t (C & A & S & An). apply (H cfg t). pose proof (conf21_sound _ _ _ _ C AtClient) as Sd. destruct C as (R & C). split; [split; [exact R|exact (conf_mono _ _ _ _ _ _ L C)]|]. split; [exact A|]. split; [exact S|exact (answers_mono _ _ _ _ Sd Q An)].
Qed.
(** docs/fs-i-a.md, D9 and the rulings on H0, H1, H2. *)
Definition rule_standing (q : rule) : FSInterp.standing := match q with KnownR => FSInterp.Unresolved | SentR => FSInterp.Admissible | CautiousR => FSInterp.Policy end.
Theorem msg_all_formal p v P : (forall q r, FSInterp.ruled (rule_standing q) -> Formal r -> MsgWithin21 q p v r P) <-> MsgWithin21 SentR p v ByteG P.
Proof.
  split; [intros H; apply H; [now right|now apply formal_is]|]. intros W q r Q F. apply formal_is in F as ->. destruct q; [destruct Q as [Q|Q]; discriminate Q|exact W|destruct Q as [Q|Q]; discriminate Q].
Qed.
Theorem within_msg q p v r P : Within21 v r P -> MsgWithin21 q p v r P. Proof. intros W cfg t (C & _). exact (W cfg t C). Qed.
(** Each end by its own events.  [SentR] is of both, so a server is shown
    to keep [KnownR] or [CautiousR] by itself. *)
Theorem msg_ends q p v r cfg t s : q <> SentR -> WRun t s ->
  EndConf (v AtClient) r cfg AtClient (own AtClient (conn t)) -> Asks p (own AtClient (conn t)) ->
  EndConf (v AtServer) r cfg AtServer (own AtServer (conn t)) -> Shaped p (own AtServer (conn t)) -> Answers q p (own AtServer (conn t)) -> MessageConf21 q p v r cfg t.
Proof.
  intros N W Ec A Es S An. split; [split; [now exists s|exact (ends_conf _ _ _ _ _ (wrun_c _ _ W) Ec Es)]|]. split; [now apply asks_own|]. split; [now apply shaped_own|now apply (local_own q p (conn t) N)].
Qed.
Corollary cautious_ends p v r cfg t s : WRun t s ->
  EndConf (v AtClient) r cfg AtClient (own AtClient (conn t)) -> Asks p (own AtClient (conn t)) ->
  EndConf (v AtServer) r cfg AtServer (own AtServer (conn t)) -> Shaped p (own AtServer (conn t)) -> Answers CautiousR p (own AtServer (conn t)) -> MessageConf21 SentR p v r cfg t.
Proof.
  intros W Ec A Es S An. destruct (msg_ends CautiousR p v r cfg t s ltac:(discriminate) W Ec A Es S An) as (C & A' & S' & An'). split; [exact C|]. split; [exact A'|]. split; [exact S'|]. exact (cautious_sent _ _ (conf21_sound _ _ _ _ C AtClient) An').
Qed.

(** ** For SD 2.2
    [V] and [S] are its verdict and its verdict on the source. *)
Theorem msg_next q p v r cfg t (V S : Prop) : MessageConf21 q p v r cfg t -> (V <-> D_message (deeds3 (conn t)) \/ D_state (deeds3 (conn t)) \/ D_unsourced (Took3 (conn t)) (Unsent3 (conn t)) \/ S) ->
  (~ V <-> ~ S /\ Unmet (conn t)) /\ (Read_out (conn t) -> (V <-> S)).
Proof.
  intros (C & _) E. pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & _). pose proof (wrun_c _ _ W) as R. pose proof (unmet_exact _ _ R Sd) as U. split; [tauto|]. intros O. pose proof (out_unmet _ _ R Sd O). tauto.
Qed.
Definition Timely_open (m : list mev) : Prop := forall m1 j m2, m = m1 ++ MMake (Some j) :: m2 -> Opened j (under m1).
Theorem timely_opens m : Timely m -> Timely_open m.
Proof. intros H m1 j m2 E. exact (begun_opened _ _ (H _ _ _ E)). Qed.
Theorem there_fine t s : WRun t s -> Timely_open (inner t) -> Own_stream (inner t) -> By_stream t -> ~ Astray_open t.
Proof.
  intros W G O B (i & p & n & k & T & Oc & N). pose proof (B _ _ _ T) as ->. destruct (own_source _ _ _ _ _ W O Oc) as (m0 & K). apply N. exists m0. split; [exact K|]. destruct K as (m3 & Em & _). exact (G _ _ _ Em).
Qed.
Corollary next_fine q p v r cfg t (V : Prop) : MessageConf21 q p v r cfg t -> (V <-> D_message (deeds3 (conn t)) \/ D_state (deeds3 (conn t)) \/ D_unsourced (Took3 (conn t)) (Unsent3 (conn t)) \/ Astray_open t) ->
  Read_out (conn t) -> Timely_open (inner t) -> Own_stream (inner t) -> By_stream t -> ~ V.
Proof. intros C E U G O B. rewrite (proj2 (msg_next _ _ _ _ _ _ _ _ C E) U). destruct C as (((s & W) & _) & _). exact (there_fine _ _ W G O B). Qed.
Fixpoint openb (a m : list mev) : bool := match m with
  | [] => true | e :: r => match e with MMake (Some j) => match said AtClient j (xs (under a)) with [] => false | _ => true end | _ => true end && openb (a ++ [e]) r end.
Lemma openb_ok m : openb [] m = true -> Timely_open m.
Proof.
  intros H m1 j m2 ->. revert H. change (under m1) with (under ([] ++ m1)). generalize (@nil mev) as a. induction m1 as [|e m1 IH]; intros a H; cbn [app openb] in H; apply andb_true_iff in H as [H1 H2].
  - rewrite app_nil_r. unfold Opened. destruct (said AtClient j (xs (under a))); discriminate.
  - specialize (IH _ H2). now rewrite <- app_assoc in IH.
Qed.
Theorem next_ahead v : Conf21 v ByteG plain ahead_x /\ Read_out (conn ahead_x) /\ Timely_open (inner ahead_x) /\ Own_stream (inner ahead_x) /\ By_stream ahead_x /\ Desync_plus ahead_x /\ ~ Astray_open ahead_x.
Proof.
  destruct (ahead_there v) as (C & E & O & B & _ & _ & D). pose proof (conf21_sound _ _ _ _ C) as Sd. pose proof C as ((s & W) & _).
  assert (G : Timely_open (inner ahead_x)) by (apply openb_ok; vm_compute; reflexivity).
  split; [exact C|]. split; [exact (told_out _ _ (wrun_c _ _ W) Sd ltac:(rewrite E; exact (proj2 (ahead_conf v))))|]. split; [exact G|]. split; [exact O|]. split; [exact B|]. split; [exact D|]. exact (there_fine _ _ W G O B).
Qed.
