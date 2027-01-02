(** * SK-Q7-E2-C (file SKH3Push23): the results on HTTP/3 pushes, on SD 2.3

    [SKH3Push] and [SKH3PushServe] have their own candidate executions and
    verdict.  Here they are moved to those of SD 2.3 ([FSH3Push],
    [FSH3PushConf], [FSH3PushMsg], [FS23Nine], [FS23Trust]).  Nothing of
    either is changed.

    How the two stand to one another:
    - [cand]: an execution of SD 2.3 as one of SK.  [cand_run]: it is one;
      [cand_conn], [cand_app]: of the same connection, and beginnings go to
      beginnings; [cand_octet], [cand_made], [cand_take]: with the same
      octets of the same responses, and the same uses;
    - [astray_up]: what SD 2.3 calls a wrong source, SK does too, in each of
      the four readings.  So what is safe for SK is safe for SD 2.3;
    - [astray_exact]: and the one thing more that SK calls wrong is
      [Only_opened]: the response to a request of the client, made when a
      frame of some other type was on the stream and no frame of a message.
      SD 2.2 has that as no desync, and SD 2.3 keeps it so.  Of pushes the
      two say the same.

    What SK had as premises, conformance gives ([FSH3PushConf.PushConf]):
    - [joint_sound], [joint_header], [joint_once], [joint_fields],
      [joint_decodes]: [Sound3], [HeaderFirst], [OnceHeader], [SameFields],
      [DecodesTrue];
    - [bytx_lane], [own_filed], [told_waits], [timely_open]: the duties of
      SK are those of FS, and the last is stronger than that of FS.

    The guarantees, for one connection that conforms, on every beginning:
    - [astray_when]: if both ends go by the stream, a desync is a response
      to a request made before its stream was opened, or a pushed response
      used before its promise.  When a pushed response is made is in neither;
    - [conf_trusted]: so with the duties every beginning is
      [FS23Trust.Trusted_of]; [cand_trusted]: and so it is whenever SK has no
      wrong source in it;
    - [viol_when]: the same for [FS23Nine.Viol23];
    - [said_evidence]: when a pushed response is used and that is no desync,
      a promise of its Push ID is there, and the fields are on the record
      ([FS23Fields.Known3], which is not [SKH3PushServe.Known3]: that one
      says that the client has decoded them, see [known_decoded]).

    Servers, records and their existence are in [SKH3Push23Serve].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFServerConn HFClientConn HFConn HFH3ControlWire HFH3Control HFH3Transport HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXBackH3 HFXH3End HXMade3 TRCommon TRConn3 TRUnits3 TRSpots TRMade3 TRTalk TRRelay TRLink FSEarly FSJoinGap FSH3Local FSH3Conf FSH3Stage FSH3Done FSH3Ident FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg FSH3PushServe FS23Narrow FS23Fields FS23Nine FS23Trust.
From FvHttp Require SKH3Push SKH3PushServe SKH2PushServe.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := FSH3Push.conn.
Local Abbreviation makes := FSH3Push.makes.
Local Abbreviation Octet := FSH3Push.Octet.
Local Abbreviation Made := FSH3Push.Made.
Local Abbreviation Takes := FSH3Push.Takes.
Local Abbreviation Known := FSH3Push.Known.

(** ** An execution of SD 2.3 as one of SK *)
Definition ctx (x : tx) : SKH3Push.tx := match x with TReq i => SKH3Push.TReq i | TPush q => SKH3Push.TPush q end.
Definition cand1 (e : qev) : SKH3Push.qev := match e with
  | QMake src => SKH3Push.QMake (option_map ctx src) | QPut k e => SKH3Push.QPut k e | QConn e => SKH3Push.QConn e
  | QDecode j op => SKH3Push.QConn (CX (XDec AtClient op j)) | QTake i p n => SKH3Push.QTake i p (ctx n) end.
Definition cand (t : list qev) : list SKH3Push.qev := map cand1 t.
Definition crd (r : when) : SKH3Push.reading := match r with RMake => SKH3Push.RMake | RSend => SKH3Push.RSend | RUse => SKH3Push.RUse | RTold => SKH3Push.RTold end.
Lemma ctx_inj x y : ctx x = ctx y -> x = y.
Proof. destruct x, y; cbn; congruence. Qed.
Theorem cand_app a b : cand (a ++ b) = cand a ++ cand b. Proof. apply map_app. Qed.
Theorem cand_conn t : SKH3Push.qunder (cand t) = conn t.
Proof. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite cand_app, SKH3Push.qunder_app, conn_app, IH. f_equal. destruct e; reflexivity. Qed.
Lemma cand_makes t : SKH3Push.qmakes (cand t) = map (option_map ctx) (makes t).
Proof. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite cand_app, SKH3Push.qmakes_app, makes_app, map_app, IH. f_equal. destruct e; reflexivity. Qed.
Theorem cand_run t s : QRun t s -> SKH3Push.QRun (cand t) s.
Proof.
  induction 1 as [|t s src R IH L N|t s k e s' R IH S C L|t s e s' R IH S C|t s j op R IH L|t s i p n R IH L Q I N]; [constructor|..]; rewrite cand_app; cbn [cand map cand1].
  - constructor; [exact IH|exact L|]. intros i E. destruct src as [[j|q]|]; try discriminate E. injection E as ->. exact (N _ eq_refl).
  - refine (SKH3Push.Q_put _ _ _ _ _ IH S C _). now rewrite cand_makes, length_map.
  - exact (SKH3Push.Q_conn _ _ _ _ IH S C).
  - apply (SKH3Push.Q_conn _ s (CX (XDec AtClient op j)) s IH); [|reflexivity]. constructor. now constructor.
  - constructor; [exact IH|exact L|]. now rewrite cand_conn.
Qed.
Lemma cand_split t : forall a e b, cand t = a ++ e :: b -> exists a' e' b', t = a' ++ e' :: b' /\ a = cand a' /\ e = cand1 e' /\ b = cand b'.
Proof.
  induction t as [|x t IH]; intros a e b E; [destruct a; discriminate E|]. destruct a as [|y a]; cbn in E; injection E as <- E; [now exists [], x, t|].
  destruct (IH _ _ _ E) as (a' & e' & b' & -> & -> & -> & ->). now exists (x :: a'), e', b'.
Qed.
Theorem cand_octet t i p k t1 : SKH3Push.QOctet_at (cand t) i p k t1 <-> exists a e b, t1 = cand a /\ t = a ++ e :: b /\ (exists txt u fs, e = QPut k (CX (XSay AtServer i txt u fs)) /\ at_octet i (conn a) <= p < at_octet i (conn a) + len txt).
Proof.
  split.
  - intros (txt & u & fs & t2 & E & L). apply cand_split in E as (a & e & b & -> & -> & X & _). destruct e; try discriminate X. injection X as <- <-. rewrite cand_conn in L. eexists a, _, b. eauto 8.
  - intros (a & e & b & -> & -> & txt & u & fs & -> & L). exists txt, u, fs, (cand b). rewrite cand_app, cand_conn. auto.
Qed.
Theorem cand_made t k src t0 : SKH3Push.QMade (cand t) k src t0 <-> exists x a, src = option_map ctx x /\ t0 = cand a /\ Made t k x a.
Proof.
  split.
  - intros (t3 & E & L). apply cand_split in E as (a & e & b & -> & -> & X & _). destruct e; try discriminate X. injection X as ->. rewrite cand_makes, length_map in L. eexists _, a. split; [reflexivity|]. split; [reflexivity|]. now exists b.
  - intros (x & a & -> & -> & b & -> & L). exists (cand b). rewrite cand_app, cand_makes, length_map. auto.
Qed.
Theorem cand_take t i p n tu : SKH3Push.QTake_at (cand t) i p n tu <-> exists a m b, tu = cand a /\ n = ctx m /\ t = a ++ QTake i p m :: b.
Proof.
  split.
  - intros (t3 & E). apply cand_split in E as (a & e & b & -> & -> & X & _). destruct e; try discriminate X. injection X as -> -> ->. eauto 6.
  - intros (a & m & b & -> & -> & ->). exists (cand b). now rewrite cand_app.
Qed.
Lemma psaid_is q c : SKH3Push.PSaid c q <-> Promised q c.
Proof. split; [intros (i & fs & txt & blk & I)|intros (i & txt & blk & fs & I)]; [exists i, txt, blk, fs|exists i, fs, txt, blk]; exact I. Qed.
Lemma octet_at t i p k : Octet t i p k <-> exists t1, SKH3Push.QOctet_at (cand t) i p k t1.
Proof.
  split.
  - intros (a & txt & u & fs & b & E & L). exists (cand a). apply cand_octet. eexists a, _, b. eauto 8.
  - intros (t1 & O). apply cand_octet in O as (a & e & b & _ & -> & txt & u & fs & -> & L). exists a, txt, u, fs, b. auto.
Qed.

(** ** The two verdicts *)
Lemma told_said c q : SKH3Push.Sound3 c -> Told q c -> Promised q c.
Proof. intros S T. apply psaid_is. exact (SKH3Push.told_said _ _ S T). Qed.
Lemma sound_cut a b : SKH3Push.Sound3 (conn (a ++ b)) -> SKH3Push.Sound3 (conn a).
Proof. rewrite conn_app. apply SKH3Push.sound_front. Qed.
(** What is right for SK, of one use. *)
Lemma right_made r t i p k n tu : SKH3Push.QRight r (cand t) i p k (ctx n) tu -> exists t0 t1, Made t k (Some n) t0 /\ SKH3Push.QOctet_at (cand t) i p k t1 /\ SKH3Push.Stands3 r (ctx n) (conn t0) (SKH3Push.qunder t1) (SKH3Push.qunder tu).
Proof.
  intros (t0 & t1 & M & O & St). apply cand_made in M as ([x|] & a & E & -> & M); [|discriminate E]. injection E as E. apply ctx_inj in E as <-. rewrite cand_conn in St. eauto 6.
Qed.
Theorem astray_up r t s : QRun t s -> SKH3Push.Sound3 (conn t) -> AstrayQ r t -> SKH3Push.QAstray (crd r) (cand t).
Proof.
  intros R Sd (i & p & n & k & T & O & N). destruct (octet_made _ _ _ _ _ R O) as (src & t0 & M). pose proof (proj1 (octet_at _ _ _ _) O) as O'.
  assert (Any : (forall a b, t = a ++ QTake i p n :: b -> ~ SKH3Push.QRight (crd r) (cand t) i p k (ctx n) (cand a)) -> SKH3Push.QAstray (crd r) (cand t)).
  { intros Z. pose proof T as T'. apply in_split in T' as (a & b & E). exists i, p, (ctx n), k, (cand a). split; [apply cand_take; eauto 6|]. split; [exact O'|exact (Z _ _ E)]. }
  destruct n as [j|q].
  { apply Any. intros a b E Q. apply right_made in Q as (t1 & ? & M1 & _ & St). apply N. exists t1. split; [exact M1|]. cbn in *. exact (begun_opened _ _ St). }
  assert (D : src = Some (TPush q) \/ src <> Some (TPush q)) by (destruct src as [x|]; [destruct (tx_dec x (TPush q)) as [->|X]; [now left|right; congruence]|right; discriminate]).
  destruct D as [->|D]; [|apply Any; intros a b E Q; apply right_made in Q as (t1 & ? & M1 & _); destruct (made_one _ _ _ _ _ _ M M1); congruence].
  assert (Up : forall a b, t = a ++ b -> Promised q (conn a) -> Promised q (conn t)) by (intros a b E; exact (promised_in _ _ _ _ E)).
  assert (Tk : forall a n' b, t = a ++ QTake i p n' :: b -> ~ Known r q (conn a) -> r = RUse \/ r = RTold -> SKH3Push.QAstray (crd r) (cand t)).
  { intros a n' b E Z Er. exists i, p, (ctx n'), k, (cand a). split; [apply cand_take; eauto 6|]. split; [exact O'|]. intros Q. apply right_made in Q as (t1 & ? & M1 & _ & St). destruct (made_one _ _ _ _ _ _ M M1) as [X _]. injection X as <-. rewrite cand_conn in St.
    apply Z. destruct Er as [-> | ->]; cbn in *; [now apply psaid_is|]. split; [|exact St]. rewrite E in Sd. exact (told_said _ _ (sound_cut _ _ Sd) St). }
  destruct (known_dec r q (conn t)) as [K|K].
  2:{ apply in_split in T as (a & b & E). destruct r.
    - apply Any. intros a' b' E' Q. apply right_made in Q as (t1 & ? & (c & E1 & _) & _ & St). apply K. cbn in *. apply (Up _ _ E1). now apply psaid_is.
    - apply Any. intros a' b' E' Q. apply right_made in Q as (t1 & t2 & _ & O2 & St). apply K. apply cand_octet in O2 as (c & e & d & -> & E2 & _). rewrite cand_conn in St. apply (Up _ _ E2). now apply psaid_is.
    - apply (Tk _ _ _ E); [|now left]. intros K'. apply K. exact (Up _ _ E K').
    - apply (Tk _ _ _ E); [|now right]. intros K'. apply K. rewrite E, conn_app. now apply known_stays. }
  destruct (late_dec r t i p q t0) as [L|L]; [|destruct N; exists t0; split; [exact M|now split]]. destruct r; cbn [Late] in L.
  - apply Any. intros a b E Q. apply right_made in Q as (t1 & ? & M1 & _ & St). destruct (made_one _ _ _ _ _ _ M M1) as [_ <-]. apply L. now apply psaid_is.
  - destruct L as (a & e & b & E & (k' & txt & u & fs & -> & L) & Z). apply Any. intros a' b' E' Q. apply right_made in Q as (t1 & t2 & _ & O2 & St).
    assert (O1 : SKH3Push.QOctet_at (cand t) i p k' (cand a)) by (apply cand_octet; eexists a, _, b; eauto 8). destruct (SKH3Push.octet_one3 _ _ _ _ _ _ _ O1 O2) as [_ <-]. rewrite cand_conn in St. apply Z. now apply psaid_is.
  - destruct L as (a & e & b & E & (n' & ->) & Z). apply (Tk _ _ _ E Z). now left.
  - destruct L as (a & e & b & E & (n' & ->) & Z). apply (Tk _ _ _ E Z). now right.
Qed.
(** The response to a request on whose stream there was something, and no
    frame of a message, when it was made. *)
Definition Only_opened (t : list qev) : Prop := exists i p j k t0, Takes t i p (TReq j) /\ Octet t i p k /\ Made t k (Some (TReq j)) t0 /\ Opened j (conn t0) /\ ~ Begun j (conn t0).
Lemma begun_dec3 j c : Begun j c \/ ~ Begun j c.
Proof.
  destruct (existsb (fun x => of_message (snd x)) (said AtClient j (xs c))) eqn:E; [left|right].
  - apply existsb_exists in E as (x & I & M). now exists x.
  - intros (x & I & M). assert (X : existsb (fun x => of_message (snd x)) (said AtClient j (xs c)) = true) by (apply existsb_exists; eauto). congruence.
Qed.
Theorem astray_exact r t s : QRun t s -> SKH3Push.Sound3 (conn t) -> (SKH3Push.QAstray (crd r) (cand t) <-> AstrayQ r t \/ Only_opened t).
Proof.
  intros R Sd. split; [|intros [A|(i & p & j & k & t0 & T & O & M & _ & N)]; [exact (astray_up _ _ _ R Sd A)|]].
  - intros (i & p & n & k & tu & U & O & N). apply cand_take in U as (a & m & b & -> & -> & E). apply octet_at in O. assert (T : Takes t i p m) by (unfold FSH3Push.Takes; rewrite E; apply in_elt).
    destruct (right_dec r t s i p k m R O) as [(t0 & M & Y)|Y]; [|left; now exists i, p, m, k]. pose proof (proj1 (octet_at _ _ _ _) O) as (t1 & O1).
    assert (Q : SKH3Push.Stands3 (crd r) (ctx m) (conn t0) (SKH3Push.qunder t1) (conn a) -> False).
    { intros St. apply N. exists (cand t0), t1. split; [apply cand_made; exists (Some m), t0; auto|]. split; [exact O1|]. now rewrite !cand_conn. }
    destruct m as [j|q].
    + right. exists i, p, j, k, t0. repeat (split; [assumption|]). exact Q.
    + left. exfalso. apply Q. destruct Y as [K L]. destruct r; cbn [crd ctx SKH3Push.Stands3 Late] in *.
      * apply psaid_is. destruct (promised_dec q (conn t0)); [assumption|contradiction].
      * apply cand_octet in O1 as (c & e & d & -> & E1 & H). rewrite cand_conn. apply psaid_is. destruct (promised_dec q (conn c)) as [P|P]; [exact P|]. destruct L. exists c, e, d. split; [exact E1|]. split; [|exact P]. destruct H as (txt & u & fs & H). now exists k, txt, u, fs.
      * apply psaid_is. destruct (known_dec RUse q (conn a)) as [P|P]; [exact P|]. destruct L. exists a, (QTake i p (TPush q)), b. eauto.
      * destruct (known_dec RTold q (conn a)) as [P|P]; [exact (proj2 P)|]. destruct L. exists a, (QTake i p (TPush q)), b. eauto.
  - pose proof T as T'. apply in_split in T' as (a & b & E). exists i, p, (ctx (TReq j)), k, (cand a). split; [apply cand_take; eauto 6|]. split; [now apply octet_at|]. intros Q. apply right_made in Q as (t1 & ? & M1 & _ & St). destruct (made_one _ _ _ _ _ _ M M1) as [_ <-]. exact (N St).
Qed.
(** So what is safe for SK has no wrong source in SD 2.3; not the other way
    round. *)
Corollary cand_safe r t s : QRun t s -> SKH3Push.Sound3 (conn t) -> ~ SKH3Push.QAstray (crd r) (cand t) -> ~ AstrayQ r t /\ ~ Only_opened t.
Proof. intros R S N. split; intros A; apply N, (astray_exact r t s R S); auto. Qed.

(** ** Rules of an execution *)
Lemma take_rule a i p n b s : QRun (a ++ QTake i p n :: b) s -> reply_lane i = true /\ In_message (heard AtClient i (xs (conn a))) p /\ Nameable (conn a) n /\ exists s0, QRun (a ++ [QTake i p n]) s0.
Proof.
  intros R. change (QTake i p n :: b) with ([QTake i p n] ++ b) in R. rewrite app_assoc in R. apply qrun_front in R as (s0 & R). pose proof R as R0.
  inversion R as [E|t0 s1 src _ _ _ E|t0 s1 k' e' s2 _ _ _ _ E|t0 s1 e' s2 _ _ _ E|t0 s1 j op _ _ E|t0 s1 i' p' n' _ _ Q I N E]; [destruct a; discriminate E|..]; apply app_inj_tail in E as [-> E]; try discriminate E. injection E as -> -> ->. eauto 6.
Qed.
Lemma conn_rule a e b s : QRun (a ++ QConn e :: b) s -> carriesq e = false.
Proof.
  intros R. change (QConn e :: b) with ([QConn e] ++ b) in R. rewrite app_assoc in R. apply qrun_front in R as (s0 & R).
  inversion R as [E|t0 s1 src _ _ _ E|t0 s1 k' e' s2 _ _ _ _ E|t0 s1 e' s2 _ _ C E|t0 s1 j op _ _ E|t0 s1 i' p' n' _ _ _ _ _ E]; [destruct a; discriminate E|..]; apply app_inj_tail in E as [-> E]; try discriminate E. now injection E as ->.
Qed.
Lemma in_mid (a b : list cev) x : In x (xs (a ++ CX x :: b)).
Proof. rewrite xs_app. apply in_or_app. right. now left. Qed.
Lemma put_lane i u : reply_lane i && message_frame u = true -> (on_request i = true \/ own_uni i = true) /\ exists f, u = UFrame f.
Proof. intros Q. apply andb_true_iff in Q as [Q M]. split; [now apply orb_true_iff in Q|]. destruct u as [|f| |]; try discriminate M. eauto. Qed.

(** ** What a lane is for, as the server writes it *)
Definition lane_tx (l : list (bytes * unit3)) (i : nat) : option tx := if on_request i then Some (TReq i) else if own_uni i then option_map TPush (SKH3Push.header_of l) else None.
Lemma lane_ctx l i : option_map ctx (lane_tx l i) = SKH3Push.stream_tx l i.
Proof. unfold lane_tx, SKH3Push.stream_tx. destruct (on_request i); [reflexivity|]. change (SKH3Push.server_uni i) with (own_uni i). destruct (own_uni i); [|reflexivity]. now destruct (SKH3Push.header_of l). Qed.
Lemma heads_is q l : Heads q l <-> SKH3Push.header_of l = Some q.
Proof.
  split.
  - intros (a & b & r & ->). reflexivity.
  - destruct l as [|[a [[|[|n]]| | |]] [|[b [m| | |]] l]]; cbn; intros E; try discriminate E. injection E as ->. now exists a, b, l.
Qed.
Lemma uni_req i : own_uni i = true -> on_request i = false. Proof. exact (SKH3PushServe.uni_not_req i). Qed.
Lemma lane_req l i : on_request i = true -> lane_tx l i = Some (TReq i). Proof. unfold lane_tx. now intros ->. Qed.
Lemma lane_push l i q : own_uni i = true -> Heads q l -> lane_tx l i = Some (TPush q).
Proof. unfold lane_tx. intros U H. rewrite (uni_req _ U), U. now rewrite (proj1 (heads_is _ _) H). Qed.
Lemma map_ctx_inj x y : option_map ctx x = option_map ctx y -> x = y.
Proof. destruct x, y; cbn; intros E; try discriminate E; [|reflexivity]. injection E as E. f_equal. now apply ctx_inj. Qed.
(** The server's account is kept by what it has written: each frame of a
    message is of a response made for the transaction of its lane.  Each act
    can be checked when it is done. *)
Definition Booked (t : list qev) : Prop := forall a k i txt u fs b, t = a ++ QPut k (CX (XSay AtServer i txt u fs)) :: b -> nth_error (makes a) k = Some (lane_tx (said AtServer i (xs (conn a))) i).
Theorem own_booked t : SKH3Push.OwnTx (cand t) <-> Booked t.
Proof.
  split.
  - intros O a k i txt u fs b E. specialize (O (cand a) k i txt u fs (cand b)). rewrite E, cand_app, cand_conn, cand_makes, nth_error_map, <- lane_ctx in O. specialize (O eq_refl). destruct (nth_error (makes a) k) as [src|]; [|discriminate O]. injection O as O. now rewrite (map_ctx_inj _ _ O).
  - intros B t1 k i txt u fs t2 E. apply cand_split in E as (a & e & b & E & -> & X & _). destruct e; try discriminate X. injection X as <- <-. rewrite cand_conn, cand_makes, nth_error_map, <- lane_ctx, (B _ _ _ _ _ _ _ E). reflexivity.
Qed.

(** ** What SK had as premises (F-H3-6, F-H3-9) *)
Section Conf.
Variables (P : nat -> bool) (o : order) (v : HFH3Control.side -> level) (r : timing) (cfg : config).
Local Abbreviation PConf := (PushConf P o v r cfg).
Local Abbreviation Linked := (FSH3PushMsg.Linked P o v r cfg).
Theorem joint_sound c : PConf c -> SKH3Push.Sound3 c.
Proof. intros C c1 c2 E w i. rewrite E in C. apply push_front in C. pose proof (units_alike _ _ _ _ _ _ C (opposite w) i) as U. rewrite opposite_twice in U. eexists. rewrite U. symmetry. apply firstn_skipn. Qed.
Lemma frame_lane c1 i txt u fs c2 : PConf (c1 ++ CX (XSay AtServer i txt u fs) :: c2) -> own_uni i = true -> message_frame u = true -> exists q, Push_lane c1 i q.
Proof.
  intros C U M. destruct u as [|f| |]; try discriminate M. pose proof (reply_lanes _ _ _ _ _ _ i txt (UFrame f) fs C (in_mid _ _ _) M U) as L. exact (frame_after_id _ _ _ _ _ _ _ _ _ _ _ C L).
Qed.
Theorem joint_header c : PConf c -> SKH3Push.HeaderFirst c.
Proof. intros C c1 i txt u fs c2 E U M. rewrite E in C. destruct (frame_lane _ _ _ _ _ _ C U M) as (q & _ & H). rewrite (proj1 (heads_is _ _) H). discriminate. Qed.
Theorem joint_once c : PConf c -> SKH3Push.OnceHeader c.
Proof. intros C i j q [U H] [U' H']. apply (one_stream _ _ _ _ _ _ i j q C); (split; [assumption|now apply heads_is]). Qed.
Theorem joint_fields c : PConf c -> SKH3Push.SameFields c.
Proof. intros C i i' q fs fs' (t & b & I) (t' & b' & I'). apply (conf_fields3 _ _ _ _ _ _ q C); [exists i, t, b|exists i', t', b']; assumption. Qed.
Theorem joint_decodes c : PConf c -> SKH3PushServe.DecodesTrue c.
Proof.
  intros C i j txt blk s fs f q N I Es. subst i. apply SKH3Push.in_xs in I. apply in_split in I as (a & b & E). apply (unit_same _ _ _ _ _ _ AtServer _ _ _ C) in N. destruct (sections_alike _ _ _ _ _ _ C AtServer _ _ _ _ _ _ E) as (txt' & u & blk' & S & _).
  rewrite said_sayings, nth_error_map, S in N. cbn in N. injection N as -> ->. exists txt, blk. apply SKH3Push.in_xs. exact (sayings_in _ _ _ _ _ _ (nth_error_In _ _ S)).
Qed.
Theorem known_decoded c q fs : SKH3PushServe.Known3 c q fs <-> Decoded_promise c q fs.
Proof.
  split.
  - intros (i & j & txt & blk & s & f & N & I & <-). apply SKH3Push.in_xs in I. apply in_split in I as (a & b & E). exists a, b, s, f, j, txt, blk. auto.
  - intros (a & b & s & f & j & txt & blk & E & N). exists (stream s), j, txt, blk, s, f. split; [exact N|]. split; [|reflexivity]. apply SKH3Push.in_xs. rewrite E. apply in_elt.
Qed.

(** ** The duties *)
Section Duties.
Variables (t : list qev) (s : ist).
Hypothesis R : QRun t s.
Hypothesis C : PConf (conn t).
Lemma conf_at a b : t = a ++ b -> PConf (conn a).
Proof. intros E. rewrite E, conn_app in C. exact (push_front _ _ _ _ _ _ _ C). Qed.
Lemma put_at a k i txt u fs b : t = a ++ QPut k (CX (XSay AtServer i txt u fs)) :: b -> k < len (makes a) /\ (on_request i = true \/ exists q, own_uni i = true /\ Push_lane (conn a) i q).
Proof.
  intros E. destruct (put_known _ _ _ _ _ _ R E) as [L Q]. split; [exact L|]. change (reply_lane i && message_frame u = true) in Q. destruct (put_lane _ _ Q) as [[Rq|U] _]; [now left|right]. apply andb_true_iff in Q as [_ M].
  pose proof C as C0. rewrite E, conn_app in C0. destruct (frame_lane _ _ _ _ _ _ C0 U M) as (q & H). eauto.
Qed.
Theorem booked_filed : Booked t <-> Filed t.
Proof.
  split.
  - intros B i u k src t0 (a & txt & x & fs & b & E & _) M. pose proof (B _ _ _ _ _ _ _ E) as N. destruct (made_nth _ _ _ N) as (t1 & M1). apply (made_more a (QPut k (CX (XSay AtServer i txt x fs)) :: b)) in M1. rewrite <- E in M1. destruct (made_one _ _ _ _ _ _ M M1) as [-> _]. split.
    + apply lane_req.
    + intros q L. destruct (put_at _ _ _ _ _ _ _ E) as [_ [Rq|(q' & U & L')]]; [rewrite (uni_req _ (proj1 L)) in Rq; discriminate Rq|]. assert (q' = q) as -> by (refine (one_push_id (conn t) i _ _ _ L); rewrite E, conn_app; now apply push_lane_stays). exact (lane_push _ _ _ U (proj2 L')).
  - intros F a k i txt u fs b E. destruct (put_at _ _ _ _ _ _ _ E) as [L W]. destruct (nth_error (makes a) k) as [src|] eqn:N; [|apply nth_error_None in N; lia]. destruct (made_nth _ _ _ N) as (t0 & M). apply (made_more a (QPut k (CX (XSay AtServer i txt u fs)) :: b)) in M. rewrite <- E in M.
    assert (O : Octet t i (at_octet i (conn a)) k).
    { exists a, txt, u, fs, b. split; [exact E|]. destruct (whole_said _ _ _ _ _ _ _ (proj2 C AtServer) i) as [W0 _]. assert (I : In (txt, u) (said AtServer i (xs (conn t)))).
      { rewrite E, conn_app, xs_app, said_app. apply in_or_app. right. unfold said. cbn. rewrite Nat.eqb_refl. now left. }
      pose proof (lane_full _ _ _ _ W0 I) as Nn. cbn in Nn. destruct txt; [now destruct Nn|cbn; lia]. }
    destruct (F _ _ _ _ _ O M) as [F1 F2]. f_equal. destruct W as [Rq|(q & U & H)]; [rewrite (F1 Rq); symmetry; now apply lane_req|]. assert (H' : Push_lane (conn t) i q) by (rewrite E, conn_app; now apply push_lane_stays). rewrite (F2 _ H'). symmetry. exact (lane_push _ _ _ U (proj2 H)).
Qed.
Corollary own_filed : SKH3Push.OwnTx (cand t) <-> Filed t. Proof. rewrite own_booked. exact booked_filed. Qed.
Lemma read_lane a b i u n : t = a ++ QTake i u n :: b -> own_uni i = true -> exists q, Push_seen (conn a) i q.
Proof.
  intros E U. pose proof R as R0. rewrite E in R0. destruct (take_rule _ _ _ _ _ _ R0) as (_ & I & _ & s0 & R1). pose proof (conf_at _ _ E) as Ca. destruct I as (x & txt & w & y & Eh & M & _).
  destruct (joint_sound _ Ca (conn a) [] (eq_sym (app_nil_r _)) AtClient i) as (z & Es). cbn [opposite] in Es. assert (J : In (txt, w) (said AtServer i (xs (conn a)))) by (rewrite Es, Eh; apply in_or_app; left; apply in_elt).
  destruct (SKH3Push.in_said3 _ _ _ _ J) as (fs & K). apply in_split in K as (c1 & c2 & Ec). cbn [fst snd] in Ec. rewrite SKH3Push.of_message_frame in M. pose proof Ca as C1. rewrite Ec in C1. destruct (frame_lane _ _ _ _ _ _ C1 U M) as (q & L).
  assert (Ea : conn (a ++ [QTake i u n]) = conn a) by (rewrite conn_app; apply app_nil_r). exists q. rewrite <- Ea. refine (seen_used _ _ _ _ _ _ _ R1 _ i u n q _ _); rewrite ?Ea; [exact Ca|apply in_elt|]. rewrite Ec. now apply push_lane_stays.
Qed.
Lemma seen_more a b i q : Push_seen (conn a) i q -> Push_seen (conn (a ++ b)) i q.
Proof. intros [U H]. split; [exact U|]. rewrite conn_app, xs_app, heard_app. now apply heads_more. Qed.
Lemma seen_one i q q' : Push_seen (conn t) i q -> Push_seen (conn t) i q' -> q = q'.
Proof. intros [_ H] [_ H']. apply heads_is in H, H'. congruence. Qed.
Theorem bytx_lane : SKH3Push.ByTx (cand t) <-> By_lane t.
Proof.
  split.
  - intros B i u n T. pose proof T as T'. apply in_split in T' as (a & b & E). pose proof (B i u (ctx n) (cand a) (proj2 (cand_take _ _ _ _ _) ltac:(eauto 6))) as X. rewrite cand_conn, <- lane_ctx in X. change (Some (ctx n)) with (option_map ctx (Some n)) in X. apply map_ctx_inj in X. split.
    + intros Q. rewrite (lane_req _ _ Q) in X. congruence.
    + intros q S. destruct (read_lane _ _ _ _ _ E (proj1 S)) as (q' & S'). assert (q' = q) as -> by (refine (seen_one _ _ _ _ S); rewrite E; now apply seen_more). rewrite (lane_push _ _ _ (proj1 S') (proj2 S')) in X. congruence.
  - intros By i u n' tu T. apply cand_take in T as (a & m & b & -> & -> & E). rewrite cand_conn, <- lane_ctx. change (Some (ctx m)) with (option_map ctx (Some m)). f_equal. assert (T : Takes t i u m) by (unfold FSH3Push.Takes; rewrite E; apply in_elt). destruct (By _ _ _ T) as [B1 B2].
    pose proof R as R0. rewrite E in R0. destruct (take_rule _ _ _ _ _ _ R0) as (Q & _). apply orb_true_iff in Q as [Q|U]; [rewrite (B1 Q); now apply lane_req|]. destruct (read_lane _ _ _ _ _ E U) as (q & S). rewrite (B2 q); [exact (lane_push _ _ _ U (proj2 S))|]. rewrite E. now apply seen_more.
Qed.
Theorem told_waits : SKH3Push.ToldFirst (cand t) <-> Waits t.
Proof.
  split.
  - intros F a i u q b E. assert (T : SKH3Push.QTake_at (cand t) i u (SKH3Push.TPush q) (cand a)) by (apply cand_take; exists a, (TPush q), b; auto). apply F in T. now rewrite cand_conn in T.
  - intros W i u q tu T. apply cand_take in T as (a & m & b & -> & X & E). destruct m as [j|q']; [discriminate X|]. injection X as <-. rewrite cand_conn. exact (W _ _ _ _ _ E).
Qed.
Theorem timely_open : SKH3Push.TimelyReq (cand t) -> Timely_open_ t.
Proof.
  intros G a i b E. specialize (G (cand a) i (cand b) ltac:(now rewrite E, cand_app)). rewrite cand_conn in G. apply begun_opened. exact (SKH3Push.heard_begun _ _ (joint_sound _ (conf_at _ _ E)) G).
Qed.

(** ** When there is a desync *)
Definition Early (t0 : list qev) : Prop := exists i p k a, Takes t0 i p (TReq i) /\ Octet t0 i p k /\ Made t0 k (Some (TReq i)) a /\ ~ Opened i (conn a).
Definition Blind (t0 : list qev) : Prop := exists i p k q a b, t0 = a ++ QTake i p (TPush q) :: b /\ Octet t0 i p k /\ ~ Promised q (conn a).
(** If both ends go by the lane, these are all.  When a pushed response was
    made, and when it was sent, is in neither. *)
Theorem astray_when : Filed t -> By_lane t -> (AstrayQ RUse t <-> Early t \/ Blind t).
Proof.
  intros Fi By. split.
  - intros (i & u & n & k & T & O & N). destruct (octet_made _ _ _ _ _ R O) as (src & t0 & M). destruct (Fi _ _ _ _ _ O M) as [F1 F2]. destruct (By _ _ _ T) as [B1 B2]. destruct (octet_where _ _ _ _ _ _ _ R C _ _ _ O) as [Q|(q & L)].
    + left. rewrite (F1 Q) in M. rewrite (B1 Q) in T, N. exists i, u, k, t0. repeat (split; [assumption|]). intros Op. apply N. now exists t0.
    + right. rewrite (F2 _ L) in M. pose proof (B2 _ (seen_used _ _ _ _ _ _ _ R C _ _ _ _ T L)) as ->. pose proof T as T'. apply in_split in T' as (a & b & E).
      destruct (promised_dec q (conn a)) as [Pr|Pr]; [|exists i, u, k, q, a, b; auto]. destruct (late_dec RUse t i u q t0) as [(a' & e & b' & E' & (n' & ->) & Z)|Z].
      * assert (T' : Takes t i u n') by (unfold FSH3Push.Takes; rewrite E'; apply in_elt). rewrite (proj2 (By _ _ _ T') _ (seen_used _ _ _ _ _ _ _ R C _ _ _ _ T' L)) in E'. exists i, u, k, q, a', b'. auto.
      * destruct N. exists t0. split; [exact M|]. split; [|exact Z]. exact (promised_in _ _ _ _ E Pr).
  - intros [(i & u & k & a & T & O & M & N)|(i & u & k & q & a & b & E & O & N)].
    + exists i, u, (TReq i), k. split; [exact T|]. split; [exact O|]. intros (t1 & M1 & Op). destruct (made_one _ _ _ _ _ _ M M1) as [_ <-]. exact (N Op).
    + exists i, u, (TPush q), k. split; [unfold FSH3Push.Takes; rewrite E; apply in_elt|]. split; [exact O|]. intros (t1 & _ & _ & L). apply L. exists a, (QTake i u (TPush q)), b. eauto.
Qed.
(** The server may take the duty of the promise from the client, whatever the
    order of the domain is: it writes a promise before the frames of the
    pushed response. *)
Definition Promise_sent (t0 : list qev) : Prop := forall a k i txt u fs b q, t0 = a ++ QPut k (CX (XSay AtServer i txt u fs)) :: b -> Push_lane (conn a) i q -> Promised q (conn a).
Theorem sent_safe : Filed t -> Timely_open_ t -> By_lane t -> Promise_sent t -> ~ AstrayQ RSend t.
Proof.
  intros Fi Ti By Se (i & u & n & k & T & O & N). destruct (kept_for _ _ _ _ _ _ _ R C Fi Ti By _ _ _ _ T O) as (t0 & M & H). apply N. exists t0. split; [exact M|]. destruct n as [j|q]; [exact H|].
  assert (K : forall a e b, t = a ++ e :: b -> Holds i u a e -> Promised q (conn a)).
  { intros a e b E (k' & txt & x & fs & -> & _). destruct (put_at _ _ _ _ _ _ _ E) as [_ [Rq|(q' & U & L)]]; [rewrite (uni_req _ (proj1 H)) in Rq; discriminate Rq|]. assert (q' = q) as -> by (refine (one_push_id (conn t) i _ _ _ H); rewrite E, conn_app; now apply push_lane_stays). exact (Se _ _ _ _ _ _ _ _ E L). }
  split; [|intros (a & e & b & E & Ho & Z); exact (Z (K _ _ _ E Ho))]. destruct O as (a & txt & x & fs & b & E & L). apply (promised_in _ _ _ _ E). apply (K _ _ _ E). exists k, txt, x, fs. auto.
Qed.
End Duties.

(** ** The guarantee, by the verdict of SD 2.3 *)
Theorem linked_front a b : Linked (a ++ b) -> Linked a.
Proof.
  intros ((s & R) & C & L & O). split; [exact (qrun_front _ _ _ R)|]. rewrite conn_app in C, O. split; [exact (push_front _ _ _ _ _ _ _ C)|]. split; [exact (labelled_front _ _ L)|]. intros w i c1 c2 E. apply (O w i c1 (c2 ++ conn b)). now rewrite E, <- app_assoc.
Qed.
Section Verdict.
Variables (qr : QARead.rule) (cc : HFClientConn.ccfg) (sc : HFServerConn.scfg).
Local Abbreviation Trusted t := (Trusted_of qr cc sc TRTalk.Http3 t).
(** No wrong source: every beginning may be relied on. *)
Theorem safe_trusted t : Linked t -> ~ AstrayQ RUse t -> forall x y, t = x ++ y -> Trusted x.
Proof.
  intros K N x y E. rewrite E in K, N. pose proof (linked_front _ _ K) as Kx. destruct K as ((s & R) & _). assert (Nx : ~ AstrayQ RUse x) by (intros A; exact (N (astray_stays _ _ _ _ R A))).
  apply (conf_trusted3 _ _ _ P o v r cfg); [exact (proj1 Kx)|exact (push_good _ _ _ _ _ _ Kx)|exact (proj1 (proj2 Kx))|]. split; [|exact (push_closed _ _ _ _ _ _ Kx)]. intros V. exact (Nx (proj1 (push_verdict _ _ _ _ _ _ Kx) V)).
Qed.
(** Whatever SK had as safe is. *)
Theorem cand_trusted t rd : Linked t -> ~ SKH3Push.QAstray rd (cand t) -> forall x y, t = x ++ y -> Trusted x.
Proof.
  intros K N. apply (safe_trusted t K). destruct K as ((s & R) & C & _). pose proof (joint_sound _ C) as S. intros A. pose proof (cand_run _ _ R) as Rc. assert (Sc : SKH3Push.Sound3 (SKH3Push.qunder (cand t))) by now rewrite cand_conn.
  exact (SKH3PushServe.use_weakest rd _ _ Rc Sc N (astray_up RUse _ _ R S A)).
Qed.
Theorem conf_trusted t : Linked t -> Filed t -> Timely_open_ t -> By_lane t -> Waits t \/ o = PromiseFirst \/ Promise_sent t -> forall x y, t = x ++ y -> Trusted x.
Proof.
  intros K Fi Ti By W. apply (safe_trusted t K). destruct W as [W|[W|W]].
  - intros A. exact (proj1 (linked_safe _ _ _ _ _ _ K Fi Ti By (or_introl W)) (proj2 (push_verdict _ _ _ _ _ _ K) A)).
  - intros A. exact (proj1 (linked_safe _ _ _ _ _ _ K Fi Ti By (or_intror W)) (proj2 (push_verdict _ _ _ _ _ _ K) A)).
  - destruct K as ((s & R) & C & _). intros A. exact (sent_safe _ _ R C Fi Ti By W (proj1 (astray_chain _ _ R) A)).
Qed.
Theorem viol_when t : Linked t -> Filed t -> By_lane t -> (Viol23 t <-> Early t \/ Blind t).
Proof. intros K Fi By. rewrite (push_verdict _ _ _ _ _ _ K). destruct K as ((s & R) & C & _). exact (astray_when _ _ R C Fi By). Qed.
End Verdict.
(** When a pushed response is used and that is no desync, the promise is
    there with its fields, and so are all of its Push ID. *)
Theorem said_evidence t : Linked t -> ~ AstrayQ RUse t -> forall a i p k q, Use3 t a i p k q -> Known3 (conn a) q.
Proof. intros ((s & R) & C & _) N. exact (conf_clear3 _ _ _ _ _ _ _ R C N). Qed.
End Conf.
