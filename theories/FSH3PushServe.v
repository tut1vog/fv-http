(** * FS-VI-B, FS115 (file FSH3PushServe): servers of HTTP/3 that push, each
      by itself

    [FSEarly] has servers of any version, as sets of executions that go by
    what the server has seen.  [FSServer.Three] is that for HTTP/3 without
    pushes.  Here it is for [FSH3Push.QRun], so for pushes too.

    - [viewq]: the server sees the octets that have come, the ends of
      streams that it is told of, and its own acts: what it has made, for
      which request or Push ID, and what it has written.  [viewq_lawful]:
      this is a view as [FSEarly] asks;
    - [mineq_seen]: the server's own events are settled by that;
    - [client_unseen]: what the client does is not in it.  So whether the
      client has read a promise, and what it has used, a server does not
      know ([FSH3Push.RUse] and [FSH3Push.RTold] are of the client, and
      [RMake] and [RSend] are of the server).

    Two layers, and they are not the same:
    - the layer of the connection, [ConnEnd]: frames, streams, Push IDs,
      GOAWAY, QPACK.  [conn_servers], [conn_served];
    - the layer of messages, [MsgEnd]: with the content of responses, of
      promises and of pushed responses.  [msg_servers], [msg_served].  Here
      the method that binds a response is one that the server can know
      ([qr <> SentR], [FSH3Msg.binds_own]).
    In each of them: what is so of every server that always keeps the rules,
    with any client that keeps its own, is so of every execution of the
    domain, and back.

    The duty to complete, [FSH3Done.Read_out], is of the two ends together
    and of none of them alone.  [full_servers] has it as a premise beside the
    server, and is then about the whole domain [FSH3PushMsg.FullPushConf].

    - [conn_server_safe]: at the layer of the connection, and [server_safe]
      at that of messages (with [Serves]): a server that keeps the rules, writes the
      response to a request or to a Push ID where that belongs, and makes one
      for a request only after it has read something of it, gives [Safe23]
      with every client that uses what it reads by the stream it is on and
      waits for the promise.  If the server promises before it opens the push
      stream, a client that does not wait is safe as well.

    That a server applies a request ([FSH3Serve.SApply]) is no event here;
    what it makes of it is one.

    No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXBackH3 HFXH3End HXMade3 TRUnits3 TRSpots FSEarly FSJoinGap FSH3Local FSH3Conf FSH3Stage FSH3Msg FSH3Done FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg.
From FvHttp Require HFH3Frames HFH2Push FSH3Src FSH3Early.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := FSH3Push.conn.
Local Abbreviation makes := FSH3Push.makes.
Local Abbreviation Octet := FSH3Push.Octet.
Local Abbreviation Made := FSH3Push.Made.
Local Abbreviation Takes := FSH3Push.Takes.

(** ** What the server sees *)
Inductive sightq := CameQ (i : nat) (b : bytes) | OverQ (i : nat) | DidQ (e : qev).
Definition actq (e : qev) : bool := match e with
  | QMake _ | QPut _ _ => true
  | QConn (CX (XArrive _ _ _)) | QConn (CEnd _ _) => false
  | QConn x => by_c AtServer x
  | QDecode _ _ | QTake _ _ _ => false end.
Definition xofq (e : qev) : option xev := match e with QPut _ (CX x) | QConn (CX x) => Some x | _ => None end.
Definition afterq (s : ist) (e : qev) : ist := match xofq e with Some x => xnext s x | None => s end.
Definition showsq (s : ist) (e : qev) : list sightq := match e with
  | QConn (CX (XArrive AtClient i m)) => [CameQ i (firstn m (skipn (x_come s AtClient i) (x_txt s AtClient i)))]
  | QConn (CEnd AtServer i) => [OverQ i]
  | _ => if actq e then [DidQ e] else [] end.
Fixpoint seenq_ (s : ist) (h : list qev) : list sightq := match h with [] => [] | e :: r => showsq s e ++ seenq_ (afterq s e) r end.
Definition seenq : list qev -> list sightq := seenq_ ist0.
Definition mine_q (a : sightq) : bool := match a with DidQ _ => true | _ => false end.
Definition runsq (t : list qev) : Prop := exists s, QRun t s.
Lemma seenq_app a b : forall s, seenq_ s (a ++ b) = seenq_ s a ++ seenq_ (fold_left afterq a s) b.
Proof. induction a as [|e a IH]; intros s; [reflexivity|]. cbn [app seenq_ fold_left]. now rewrite IH, app_assoc. Qed.
Lemma cstep_after s e s' : CStep s e s' -> s' = match e with CX x => xnext s x | _ => s end.
Proof. intros S. inversion S as [x s1 X| |]; subst; [exact (FSH3Early.xstep_next _ _ _ X)|reflexivity..]. Qed.
Lemma qrun_state h s : QRun h s -> s = fold_left afterq h ist0.
Proof.
  induction 1 as [|t s src R IH _ _|t s k e s' R IH S _ _|t s e s' R IH S _|t s j op R IH L|t s i p n R IH _ _ _ _]; [reflexivity|..]; rewrite fold_left_app; cbn [fold_left]; rewrite <- IH; try reflexivity; rewrite (cstep_after _ _ _ S); destruct e; reflexivity.
Qed.
Lemma qrun_last h e s : QRun (h ++ [e]) s -> exists s0, QRun h s0 /\ match e with QPut _ c => CStep s0 c s /\ carriesq c = true | QConn c => CStep s0 c s /\ carriesq c = false | _ => s = s0 end.
Proof.
  intros R. remember (h ++ [e]) as l eqn:E. destruct R as [|t s src R L N|t s k c s' R S C K|t s c s' R S C|t s j op R L|t s i p n R L Q M N]; [destruct h; discriminate E|..]; apply app_inj_tail in E as [-> <-]; eauto.
Qed.
Lemma seenq_snoc h e s : QRun h s -> seenq (h ++ [e]) = seenq h ++ showsq s e.
Proof. intros R. unfold seenq. rewrite seenq_app, <- (qrun_state _ _ R). cbn [seenq_]. now rewrite app_nil_r. Qed.
Lemma showsq_act s e : actq e = true -> showsq s e = [DidQ e].
Proof. destruct e as [src|k c|[[v i txt u fs|v i m|v i txt u|v op j|v i|v i|v i|v y|v]|v i|v i]|j op|i p n]; cbn; try discriminate; try reflexivity; intros ->; reflexivity. Qed.
Definition viewq : FSEarly.view := FSEarly.View qev sightq runsq actq seenq DidQ mine_q.
Theorem viewq_lawful : FSEarly.Lawful viewq.
Proof.
  constructor; cbn [viewq FSEarly.v_run FSEarly.v_act FSEarly.v_seen FSEarly.v_did FSEarly.v_mine].
  - exists ist0. constructor.
  - intros a b (s & R). exact (qrun_front _ _ _ R).
  - reflexivity.
  - intros h e (s & R) A. destruct (qrun_last _ _ _ R) as (s0 & R0 & _). now rewrite (seenq_snoc _ _ _ R0), (showsq_act _ _ A).
  - intros h e (s & R) A. destruct (qrun_last _ _ _ R) as (s0 & R0 & _). rewrite (seenq_snoc _ _ _ R0).
    destruct e as [src|k c|[[[] i txt u fs|[] i m|[] i txt u|[] op j|[] i|[] i|[] i|[] y|[]]|[] i|[] i]|j op|i p n]; try discriminate A; cbn; first [left; apply app_nil_r|right; eexists; split; reflexivity].
  - reflexivity.
Qed.

(** ** Its own events *)
Definition by_q (e : qev) : bool := match e with QMake _ => true | QPut _ c | QConn c => by_c AtServer c | _ => false end.
Definition mineq (t : list qev) : list qev := filter by_q t.
Definition ownsq (a : sightq) : list qev := match a with CameQ i b => [QConn (CX (XArrive AtClient i (len b)))] | OverQ i => [QConn (CEnd AtServer i)] | DidQ e => [e] end.
Lemma mineq_app a b : mineq (a ++ b) = mineq a ++ mineq b. Proof. apply filter_app. Qed.
Theorem mineq_seen h : runsq h -> mineq h = flat_map ownsq (seenq h).
Proof.
  intros (s & R). revert s R. induction h as [|e h IH] using rev_ind; intros s R; [reflexivity|]. destruct (qrun_last _ _ _ R) as (s0 & R0 & S). rewrite (seenq_snoc _ _ _ R0), mineq_app, flat_map_app, (IH _ R0). f_equal.
  destruct e as [src|k c|c|j op|i p n]; try reflexivity.
  - destruct S as [_ C]. destruct c as [[[] i txt u fs| | | | | | | |]|w x|w x]; try discriminate C. reflexivity.
  - destruct S as [S _]. destruct c as [x|[] i|[] i]; try reflexivity. destruct x as [[] i txt u fs|[] i m|[] i txt u|[] op j|[] i|[] i|[] i|[] y|[]]; try reflexivity.
    inversion S as [x0 s1 X| |]; subst. inversion X; subst. cbn. rewrite length_firstn, length_skipn. do 4 f_equal. lia.
Qed.
Lemma conn_mineq t : conn (mineq t) = own AtServer (conn t).
Proof. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite mineq_app, !conn_app, own_app, IH. f_equal. destruct e as [src|k c|c|j op|i p n]; try reflexivity; cbn [mineq filter by_q conn flat_map app own]; destruct (by_c AtServer c); reflexivity. Qed.
Lemma makes_mineq t s : QRun t s -> makes (mineq t) = makes t.
Proof. intros _. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite mineq_app, !makes_app, IH. f_equal. destruct e as [src|k c|c|j op|i p n]; try reflexivity; cbn [mineq filter by_q]; destruct (by_c AtServer c); reflexivity. Qed.
(** What is the client's leaves no mark. *)
Definition of_client (e : qev) : bool := match e with QDecode _ _ | QTake _ _ _ => true | QConn c => negb (by_c AtServer c) | _ => false end.
Theorem client_unseen es : forall h, runsq (h ++ es) -> forallb of_client es = true -> seenq (h ++ es) = seenq h.
Proof.
  induction es as [|e es IH] using rev_ind; intros h (s & R) A; [now rewrite app_nil_r|]. rewrite forallb_app in A. apply andb_true_iff in A as [A B]. cbn in B. rewrite andb_true_r in B. rewrite app_assoc in *. destruct (qrun_last _ _ _ R) as (s0 & R0 & _).
  rewrite (seenq_snoc _ _ _ R0), (IH _ (ex_intro _ _ R0) A). replace (showsq s0 e) with (@nil sightq); [apply app_nil_r|].
  destruct e as [src|k c|[[[] i txt u fs|[] i m|[] i txt u|[] op j|[] i|[] i|[] i|[] y|[]]|[] i|[] i]|j op|i p n]; try discriminate B; reflexivity.
Qed.
(** So with a server that goes by its view it is as if that had not been. *)
Corollary client_blind B h es acts : Serving viewq B -> Independent viewq B -> B (h ++ acts) -> runsq ((h ++ es) ++ acts) -> forallb of_client es = true -> forallb actq acts = true -> B ((h ++ es) ++ acts).
Proof. intros Sv I H R A Ac. apply (unseen_same viewq viewq_lawful B Sv I h es acts H R); [|exact Ac]. destruct R as (s & R). destruct (qrun_front _ _ _ R) as (s0 & R0). exact (client_unseen _ _ (ex_intro _ _ R0) A). Qed.

(** ** A duty on them *)
Section Own_duty.
Variable D : list qev -> Prop.
Hypothesis front : forall a b, runsq (a ++ b) -> D (mineq (a ++ b)) -> D (mineq a).
Definition of_mine (t : list qev) : Prop := D (mineq t).
Lemma mine_local : Local_duty viewq of_mine.
Proof. intros h h' R R' E H. cbn in E, R, R'. unfold of_mine in *. now rewrite (mineq_seen _ R'), E, <- (mineq_seen _ R). Qed.
Lemma mine_still e : actq e = false -> by_q e = true -> exists i, (exists m, e = QConn (CX (XArrive AtClient i m))) \/ e = QConn (CEnd AtServer i).
Proof. destruct e as [src|k c|[[[] i txt u fs|[] i m|[] i txt u|[] op j|[] i|[] i|[] i|[] y|[]]|[] i|[] i]|j op|i p n]; cbn; try discriminate; eauto. Qed.
(** What comes to it does not break it. *)
Hypothesis still : forall t e, runsq (t ++ [e]) -> actq e = false -> by_q e = true -> D (mineq t) -> D (mineq t ++ [e]).
Lemma mine_stable : Stable viewq of_mine.
Proof.
  apply (local_stable viewq viewq_lawful); [exact mine_local|]. intros h e R A H. unfold of_mine in *. rewrite mineq_app. cbn [mineq filter]. destruct (by_q e) eqn:B; [exact (still _ _ R A B H)|]. now rewrite app_nil_r.
Qed.
Theorem mine_always t : runsq t -> (Always viewq (Shadow viewq of_mine) t <-> of_mine t).
Proof.
  intros R. split.
  - intros A. exact (A t [] (eq_sym (app_nil_r t)) t R eq_refl).
  - intros H a b E. rewrite E in H, R. apply (shadow_local viewq of_mine a mine_local (lw_front _ viewq_lawful _ _ R)). exact (front _ _ R H).
Qed.
Theorem mine_exact (Q : list qev -> Prop) : ((forall B, Good viewq of_mine B -> forall t, B t -> Q t) <-> forall t, runsq t -> of_mine t -> Q t) /\
  ((forall B, Good viewq of_mine B -> One_way viewq B -> forall t, B t -> Q t) <-> forall t, runsq t -> of_mine t -> Q t).
Proof.
  destruct (over_exact viewq viewq_lawful of_mine Q mine_stable) as [O1 O2]. assert (S : (forall h, v_run viewq h -> Always viewq (Shadow viewq of_mine) h -> Q h) <-> forall t, runsq t -> of_mine t -> Q t).
  { split; intros H t R M; apply (H t R), (mine_always t R), M. }
  split; rewrite <- S; assumption.
Qed.
Theorem mine_served t : runsq t -> of_mine t -> exists B, Good viewq of_mine B /\ One_way viewq B /\ B t.
Proof. intros R H. exact (served viewq viewq_lawful _ t mine_stable R (proj2 (mine_always t R) H)). Qed.
End Own_duty.

(** A server answers for its own acts.  What comes may be wrong, and is then
    the client's: so a rule is asked of it after each of its acts, and not
    after what has come.  This is [FSH3Serve.Good] for pushes. *)
Section Acting.
Variable D : list qev -> Prop.
Definition Acting (l : list qev) : Prop := forall x e y, l = x ++ e :: y -> actq e = true -> D (x ++ [e]).
Definition Kept (B : list qev -> Prop) : Prop := Good viewq (of_mine Acting) B.
Lemma acting_front a b : Acting (mineq (a ++ b)) -> Acting (mineq a).
Proof. rewrite mineq_app. intros H x e y E A. apply (H x e (y ++ mineq b)); [now rewrite E, <- app_assoc|exact A]. Qed.
Lemma acting_still l e : actq e = false -> Acting l -> Acting (l ++ [e]).
Proof. intros A H x e' y E A'. apply split_end in E as [(_ & -> & _)|(b' & _ & E)]; [rewrite A in A'; discriminate A'|exact (H _ _ _ E A')]. Qed.
Hypothesis front : forall a b, runsq (a ++ b) -> D (mineq (a ++ b)) -> D (mineq a).
Lemma acts_by e : actq e = true -> (exists s h s', QRun h s /\ QRun (h ++ [e]) s') -> by_q e = true.
Proof. intros A (s & h & s' & _ & R). destruct (qrun_last _ _ _ R) as (s0 & _ & S). destruct e as [src|k c|c|j op|i p n]; try discriminate A; [reflexivity| |]; [destruct S as [_ C]; destruct c as [[[] i txt u fs| | | | | | | |]|w x|w x]; try discriminate C; reflexivity|]. destruct c as [[v i txt u fs|v i m|v i txt u|v op j|v i|v i|v i|v y|v]|v i|v i]; try discriminate A; exact A. Qed.
Lemma mineq_split t : forall x e y, mineq t = x ++ e :: y -> exists a b, t = a ++ e :: b /\ mineq a = x /\ by_q e = true.
Proof.
  induction t as [|z t IH]; intros x e y E; [destruct x; discriminate E|]. cbn [mineq filter] in E. destruct (by_q z) eqn:B.
  - destruct x as [|x0 x]; injection E as <- E; [now exists [], t|]. destruct (IH _ _ _ E) as (a & b & -> & M & Q). exists (z :: a), b. split; [reflexivity|]. split; [|exact Q]. cbn [mineq filter]. rewrite B. f_equal. exact M.
  - destruct (IH _ _ _ E) as (a & b & -> & M & Q). exists (z :: a), b. split; [reflexivity|]. split; [|exact Q]. cbn [mineq filter]. rewrite B. exact M.
Qed.
Lemma whole_acting t : runsq t -> D (mineq t) -> Acting (mineq t).
Proof.
  intros R H x e y E A. destruct (mineq_split _ _ _ _ E) as (a & b & -> & M & Q). change (e :: b) with ([e] ++ b) in R, H. rewrite app_assoc in R, H. apply front in H; [|exact R]. rewrite mineq_app, M in H. cbn [mineq filter] in H. now rewrite Q in H.
Qed.
Theorem kept_served t : runsq t -> D (mineq t) -> exists B, Kept B /\ One_way viewq B /\ B t.
Proof.
  intros R H. apply (mine_served Acting); [intros a b _; apply acting_front|intros g e _ A _; exact (acting_still _ _ A)|exact R|exact (whole_acting t R H)].
Qed.
(** What is so of every server that keeps [D], in what has [D] as a whole
    and [C] beside it, is so of all that has the two. *)
Theorem kept_exact (C Q : list qev -> Prop) : ((forall B, Kept B -> forall t, B t -> D (mineq t) -> C t -> Q t) <-> forall t, runsq t -> D (mineq t) -> C t -> Q t) /\
  ((forall B, Kept B -> One_way viewq B -> forall t, B t -> D (mineq t) -> C t -> Q t) <-> forall t, runsq t -> D (mineq t) -> C t -> Q t).
Proof.
  split; split.
  - intros H t R Dt. destruct (kept_served t R Dt) as (B & K & _ & Bt). exact (H B K t Bt Dt).
  - intros H B K t Bt. exact (H t (sv_runs _ _ (proj1 K) _ Bt)).
  - intros H t R Dt. destruct (kept_served t R Dt) as (B & K & O & Bt). exact (H B K O t Bt Dt).
  - intros H B K _ t Bt. exact (H t (sv_runs _ _ (proj1 K) _ Bt)).
Qed.
(** The last act of the server, in an execution of such a server. *)
Lemma kept_act B t e : Kept B -> B (t ++ [e]) -> actq e = true -> D (mineq (t ++ [e])).
Proof.
  intros (Sv & _ & G) H A. pose proof (sv_runs _ _ Sv _ H) as (s & R). destruct (qrun_last _ _ _ R) as (s0 & R0 & _). pose proof (acts_by e A ltac:(eauto 6)) as Q. pose proof (G _ H) as X. unfold of_mine, Acting in X. rewrite mineq_app in *. cbn [mineq filter] in *. rewrite Q in *. exact (X _ _ [] eq_refl A).
Qed.
End Acting.

(** ** The two layers *)
Section Layers.
Variables (P : nat -> bool) (o : order) (v : HFH3Control.side -> level) (r : timing) (cfg : config).
Variables (qr : rule) (p : policy) (f : HFH3Control.side -> HFH2Push.facts).
Hypothesis known : qr <> SentR.

(** *** The connection *)
Definition ConnEnd (l : list qev) : Prop := PushEnd P o (v AtServer) r cfg AtServer (conn l).
Definition ConnClient (t : list qev) : Prop := PushEnd P o (v AtClient) r cfg AtClient (own AtClient (conn t)).
Lemma connend_front a b : runsq (a ++ b) -> ConnEnd (mineq (a ++ b)) -> ConnEnd (mineq a).
Proof. intros _. unfold ConnEnd. rewrite mineq_app, conn_app. apply push_end_front. Qed.
Theorem conn_ends t : runsq t -> (ConnEnd (mineq t) /\ ConnClient t <-> PushConf P o v r cfg (conn t)).
Proof.
  intros (s & R). unfold ConnEnd, ConnClient. rewrite conn_mineq. split.
  - intros [A B]. split; [exists s; exact (qrun_c _ _ R)|]. intros []; assumption.
  - intros (_ & C). split; apply C.
Qed.
Theorem conn_servers (Q : list qev -> Prop) : (forall B, Kept ConnEnd B -> forall t, B t -> PushConf P o v r cfg (conn t) -> Q t) <-> (forall t, runsq t -> PushConf P o v r cfg (conn t) -> Q t).
Proof.
  split.
  - intros H t R C. pose proof (proj1 (proj2 (conn_ends t R) C)) as Dt. destruct (kept_served _ connend_front t R Dt) as (B & K & _ & Bt). exact (H B K t Bt C).
  - intros H B K t Bt. exact (H t (sv_runs _ _ (proj1 K) _ Bt)).
Qed.
Theorem conn_served t : runsq t -> PushConf P o v r cfg (conn t) -> exists B, Kept ConnEnd B /\ One_way viewq B /\ B t.
Proof. intros R C. exact (kept_served _ connend_front t R (proj1 (proj2 (conn_ends t R) C))). Qed.

(** *** With the messages *)
Lemma cx_own x c : by_x AtServer x = true -> (In (CX x) (own AtServer c) <-> In (CX x) c).
Proof. intros B. unfold own. rewrite filter_In. cbn [by_c]. tauto. Qed.
Lemma own_in x c : In (CX x) (own AtServer c) -> In (CX x) c.
Proof. intros I. now apply filter_In in I. Qed.
Theorem smsgs_own c : SMsgs P qr p f (own AtServer c) <-> SMsgs P qr p f c.
Proof.
  unfold SMsgs. rewrite strip_own, shaped_own, (local_own qr p (strip P c) known).
  assert (Pr : Promises3 p (f AtServer) (own AtServer c) <-> Promises3 p (f AtServer) c) by (split; intros H i txt q blk fs I; apply (H i txt q blk fs); [apply cx_own; [reflexivity|exact I]|exact (own_in _ _ I)]).
  assert (Me : forall q m, Method_for q (own AtServer c) m <-> Method_for q c m) by (intros q m; split; intros (i & txt & blk & fs & I & M); exists i, txt, blk, fs; (split; [|exact M]); [exact (own_in _ _ I)|apply cx_own; [reflexivity|exact I]]).
  assert (Pu : Pushed_fits p (own AtServer c) <-> Pushed_fits p c).
  { unfold Pushed_fits, Fits_, Push_lane, push_events. setoid_rewrite own_said_. setoid_rewrite events_own. setoid_rewrite fin_own. setoid_rewrite Me. reflexivity. }
  now rewrite Pr, Pu.
Qed.
Definition MsgEnd (l : list qev) : Prop := ConnEnd l /\ SMsgs P qr p f (conn l).
Definition MsgClient (t : list qev) : Prop := ConnClient t /\ Labelled t /\ Asks p (strip P (conn t)) /\ Heeds3 p (f AtClient) t.
Lemma msgend_front a b : runsq (a ++ b) -> MsgEnd (mineq (a ++ b)) -> MsgEnd (mineq a).
Proof.
  intros R [A B]. split; [exact (connend_front _ _ R A)|]. destruct R as (s & R). apply qrun_c in R. rewrite conn_mineq in *. apply smsgs_own. apply (proj1 (smsgs_own _)) in B. rewrite conn_app in R, B. exact (smsgs_front _ _ _ _ _ _ _ R B).
Qed.
Theorem msg_ends3 t : runsq t -> (MsgEnd (mineq t) /\ MsgClient t <-> PushMsg P o v r cfg qr p f t).
Proof.
  intros R. pose proof (conn_ends t R) as C. unfold MsgEnd, MsgClient, PushMsg, Msgs. rewrite conn_mineq, smsgs_own. unfold SMsgs. split.
  - intros ((A & (S & N) & Q) & B & L & As & H). split; [exact R|]. split; [exact (proj1 C (conj A B))|]. split; [exact L|]. tauto.
  - intros (_ & D & L & ((As & S & N) & Q) & H). apply C in D as [A B]. tauto.
Qed.
Theorem msg_servers (Q : list qev -> Prop) : (forall B, Kept MsgEnd B -> forall t, B t -> PushMsg P o v r cfg qr p f t -> Q t) <-> (forall t, PushMsg P o v r cfg qr p f t -> Q t).
Proof.
  split.
  - intros H t C. pose proof (proj1 C) as R. pose proof (proj1 (proj2 (msg_ends3 t R) C)) as Dt. destruct (kept_served _ msgend_front t R Dt) as (B & K & _ & Bt). exact (H B K t Bt C).
  - intros H B K t Bt. exact (H t).
Qed.
Theorem msg_served t : PushMsg P o v r cfg qr p f t -> exists B, Kept MsgEnd B /\ One_way viewq B /\ B t.
Proof. intros C. exact (kept_served _ msgend_front t (proj1 C) (proj1 (proj2 (msg_ends3 t (proj1 C)) C))). Qed.
(** The whole domain.  [Read_out] stays a premise: it is of the two ends. *)
Theorem full_servers (Q : list qev -> Prop) : (forall B, Kept MsgEnd B -> forall t, B t -> MsgEnd (mineq t) -> MsgClient t -> Read_out (conn t) -> Q t) <-> (forall t, FullPushConf P o v r cfg qr p f t -> Q t).
Proof.
  split.
  - intros H t [C O]. pose proof (proj2 (msg_ends3 t (proj1 C)) C) as [Dt Ct]. destruct (msg_served t C) as (B & K & _ & Bt). exact (H B K t Bt Dt Ct O).
  - intros H B K t Bt Dt Ct O. apply H. split; [|exact O]. apply (msg_ends3 t (sv_runs _ _ (proj1 K) _ Bt)). auto.
Qed.
(** A server of the one layer is one of the other, and not back. *)
Theorem msg_kept_conn B : Kept MsgEnd B -> Kept ConnEnd B.
Proof. intros (Sv & I & G). split; [exact Sv|]. split; [exact I|]. intros h H x e y E A. exact (proj1 (G h H x e y E A)). Qed.

(** *** A server that answers what it was asked *)
(** It has read something of the request before it makes the response. *)
Definition Hears (l : list qev) : Prop := forall a i b, l = a ++ QMake (Some (TReq i)) :: b -> heard AtServer i (xs (conn a)) <> [].
Definition Serves (l : list qev) : Prop := MsgEnd l /\ Filed l /\ Hears l.
Lemma octet_mine t s i u k : QRun t s -> Octet t i u k -> Octet (mineq t) i u k.
Proof.
  intros R (a & txt & x & fs & b & -> & H). exists (mineq a), txt, x, fs, (mineq b). split; [now rewrite mineq_app|]. unfold at_octet in *. now rewrite conn_mineq, own_said_.
Qed.
Lemma made_mine t s k src t0 : QRun t s -> Made t k src t0 -> Made (mineq t) k src (mineq t0).
Proof. intros R (b & -> & L). destruct (qrun_front _ _ _ R) as (s0 & R0). exists (mineq b). split; [now rewrite mineq_app|]. now rewrite (makes_mineq _ _ R0). Qed.
Lemma lane_mine t i q : Push_lane (conn (mineq t)) i q <-> Push_lane (conn t) i q.
Proof. unfold Push_lane. now rewrite conn_mineq, own_said_. Qed.
Theorem filed_mine t : runsq t -> Filed (mineq t) -> Filed t.
Proof.
  intros (s & R) F i u k src t0 O M. destruct (F i u k src (mineq t0) (octet_mine _ _ _ _ _ R O) (made_mine _ _ _ _ _ R M)) as [A B]. split; [exact A|]. intros q L. apply B. now apply lane_mine.
Qed.
Theorem hears_mine t : PushConf P o v r cfg (conn t) -> Hears (mineq t) -> Timely_open_ t.
Proof.
  intros C H a i b E. pose proof (H (mineq a) i (mineq b) ltac:(now rewrite E, mineq_app)) as N. rewrite conn_mineq, own_heard_ in N. rewrite E, conn_app in C. apply push_front in C. pose proof (units_alike _ _ _ _ _ _ C AtClient i) as U. cbn [opposite] in U.
  intros Z. apply N. rewrite U, Z. apply firstn_nil.
Qed.
Lemma filed_front x y : Filed (x ++ y) -> Filed x.
Proof.
  intros F i u k src t0 (a & txt & w & fs & b & E & H) (b' & E' & L). destruct (F i u k src t0) as [A B]; [exists a, txt, w, fs, (b ++ y); split; [now rewrite E, <- app_assoc|exact H]|exists (b' ++ y); split; [now rewrite E', <- app_assoc|exact L]|].
  split; [exact A|]. intros q Q. apply B. rewrite conn_app. now apply push_lane_stays.
Qed.
Lemma serves_front a b : runsq (a ++ b) -> Serves (mineq (a ++ b)) -> Serves (mineq a).
Proof.
  intros R (M & F & H). split; [exact (msgend_front _ _ R M)|]. rewrite mineq_app in F, H. split; [exact (filed_front _ _ F)|]. intros x i y E. apply (H x i (y ++ mineq b)). now rewrite E, <- app_assoc.
Qed.
Theorem server_safe B : Kept Serves B -> forall t, B t -> Serves (mineq t) -> MsgClient t -> Read_out (conn t) -> By_lane t -> Waits t \/ o = PromiseFirst -> Safe23 t.
Proof.
  intros K t Bt (M & F & H) Ct O By W. pose proof (sv_runs _ _ (proj1 K) _ Bt) as R. pose proof (proj1 (msg_ends3 t R) (conj M Ct)) as C. pose proof C as (_ & Cc & _).
  exact (push_safe _ _ _ _ _ _ _ _ _ (conj C O) (filed_mine _ R F) (hears_mine _ Cc H) By W).
Qed.
(** And by the layer of the connection alone. *)
Definition ConnServes (l : list qev) : Prop := ConnEnd l /\ Filed l /\ Hears l.
Theorem conn_server_safe B : Kept ConnServes B -> forall t, B t -> ConnServes (mineq t) -> ConnClient t -> Labelled t -> Read_out (conn t) -> By_lane t -> Waits t \/ o = PromiseFirst -> Safe23 t.
Proof.
  intros K t Bt (M & F & H) Ct L O By W. pose proof (sv_runs _ _ (proj1 K) _ Bt) as R. pose proof (proj1 (conn_ends t R) (conj M Ct)) as C.
  exact (linked_safe _ _ _ _ _ _ (conj R (conj C (conj L O))) (filed_mine _ R F) (hears_mine _ C H) By W).
Qed.
Theorem serves_served t : FullPushConf P o v r cfg qr p f t -> Serves (mineq t) -> exists B, Kept Serves B /\ One_way viewq B /\ B t.
Proof. intros F S. exact (kept_served _ serves_front t (proj1 (proj1 F)) S). Qed.
End Layers.
