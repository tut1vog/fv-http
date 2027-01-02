(** * SK-Q7-T82 to T89: what a server that pushes on HTTP/3 has to do, what
      the client knows when it uses a push, and which records there are

    [SKH3Push] has the guarantee for one execution.  Here it is for
    servers, by what each end can check as it goes, and for every
    connection.  The interface is the candidate one of [SKH3Push] ([tx],
    [QRun], [QAstray]); nothing of HF, HF-X, FS or SD is changed.

    The readings (T82):
    - [astray_order]: a desync under [RUse] is one under [RSend], and so
      under [RMake] ([make_send]); and it is one under [RTold].  So [RUse]
      is the weakest of the four ([use_weakest]): what is safe under any is
      safe under it.  [main3] is [RUse], as the review ruled; the others
      are kept next to it ([sent_before_use]: an octet is sent before it is
      used).

    The server's part (T83), [Serves3 r]:
    - [sok]: a response to the client's request [i] is made once a frame of
      a message on [i] has been read; a frame goes out as a frame of a
      response made for the transaction of its stream.  For a push nothing
      more under [RUse] and [RTold]; under [RMake] the promise is said
      before the response is made, under [RSend] before the frame is sent;
    - [serves3_step]: it is checked act by act, by what there is before;
      [serves3_act]: and by the server's own acts alone;
      [serves3_iff]: it is [OwnTx], [TimelyReq] and the duty of the
      reading, of [SKH3Push];
    - [serves3_safe]: with what the client does ([Client3]) every prefix is
      without desync; [server_carries]: under [RUse] the server can carry
      the duty of the push in the client's place, by saying the promise
      before the pushed response ([Serves3 RSend]).

    The client's part (T84): three things it may have of a promise when it
    uses a pushed response.
    - [Recv3]: it has read a PUSH_PROMISE with the push ID ([Told3]);
    - [Known3]: its decoder has given the fields of that promise ([XDec]);
    - [Vetted3 ok]: and they pass the client's check [ok] (cacheable, safe,
      no content, authoritative: RFC 9114 §4.6);
    - [known_recv], [vetted_known]: each gives the one before; the
      examples ([SKH3PushServeEx]) show that neither is given back.
      [ToldFirst] is [UsesAfter Recv3] ([told_first_uses]): it gives that
      the transaction is there ([told_first_said]) and that the client has
      its push ID, not that it has the request;
    - [known_request]: with [DecodesTrue] and [SameFields], what is decoded
      is the promised request, whichever promise.

    Servers (T85, T86):
    - [viewq]: the server with what it makes, over [QRun]: what has come
      to it, the ends it was told of, and its own acts;
    - [QKept r]: independent, and always [Serves3 r].  [qservers_exact]:
      a claim on all of them is one on the executions with [Serves3 r];
      [qserved]: each such execution is one of such a server, with no
      choice left;
    - [push_servers_safe3]: [SKH3Duty.servers_safe3], with pushes.
      [old_again3]: without push it gives back [TRMade3.Astray], whose
      start of a request is [Begun] (the verdict of SD 2.1 under
      [Read_out]); [open_old] and [old_again_open]: SD 2.2 goes by
      [FSJoinGap.Astray_open], which only asks that the stream be opened,
      so no [Astray] means no [Astray_open] too.  The converse fails:
      [SKH3Duty.ahead_split].

    Records (T87, T88):
    - [every_conn3]: a connection has a record that [Serves3 r] exactly if
      the server writes an answer on a request stream only after it has
      read a frame of a message there ([AnswerAfter]), and, under the two
      strict readings, says a promise before the pushed response
      ([PromiseBefore]).  [push_every_conn3]: and it is a record of an
      independent server;
    - [every_use3]: given what the client may use ([Elig], by what it has
      read and a level [lb] of what it knows of the promise) and any part
      [U] of it, there is a record in which the client uses exactly that,
      each octet for the transaction of its stream, and every prefix is
      without desync.  A pushed octet whose promise the client does not
      know is not eligible; one whose promise it knows is, so nothing is
      vacuous.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackSection HFQpackDecode HFXH3Free HFXH3End HFXBackH3 HXMade3 TRConn3 TRUnits3 TRMade3 SKH3Push.
From FvHttp Require FSEarly SKH2PushServe FSJoinGap.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The readings (T82) *)
Definition main3 : reading := RUse.
Definition strong3 : reading := RTold.

Lemma octets_app a b : octets (a ++ b) = octets a ++ octets b. Proof. apply flat_map_app. Qed.
Lemma in_message_lt l p : In_message l p -> p < len (octets l).
Proof. intros (v & txt & u & w & -> & _ & L). rewrite octets_app, length_app. change (octets ((txt, u) :: w)) with (txt ++ octets w). rewrite length_app. lia. Qed.
(** An octet is sent before it is used. *)
Theorem sent_before_use t st s pos k t1 n tu : QRun t st -> Sound3 (qunder t) -> QOctet_at t s pos k t1 -> QTake_at t s pos n tu -> exists w, tu = t1 ++ w.
Proof.
  intros R S (txt & u & fs & t2 & Ep & L) (t3 & Eu). pose proof R as R0. rewrite Eu in R0. apply take_in_qrun, in_message_lt in R0.
  assert (Sd : exists z, said AtServer s (xs (qunder tu)) = heard AtClient s (xs (qunder tu)) ++ z) by (rewrite Eu, qunder_app in S; exact (S _ _ eq_refl AtClient s)).
  destruct Sd as (z & Sd). rewrite Ep in Eu. apply app_eq_app in Eu as (x & [[A _]|[A _]]).
  - exfalso. rewrite A, qunder_app, at_octet_app in L. unfold at_octet in L. rewrite Sd, octets_app, length_app in L. lia.
  - exists x. exact A.
Qed.
Theorem send_use t st s pos k n tu : QRun t st -> Sound3 (qunder t) -> QTake_at t s pos n tu -> QRight RSend t s pos k n tu -> QRight RUse t s pos k n tu.
Proof.
  intros R S U (t0 & t1 & M & O & St). exists t0, t1. split; [exact M|]. split; [exact O|]. destruct n as [i|p]; [exact St|]. cbn in St |- *.
  destruct (sent_before_use _ _ _ _ _ _ _ _ R S O U) as (w & ->). rewrite qunder_app. now apply psaid_more.
Qed.
Theorem told_use t st s pos k n tu : QRun t st -> Sound3 (qunder t) -> QTake_at t s pos n tu -> QRight RTold t s pos k n tu -> QRight RUse t s pos k n tu.
Proof.
  intros R S U (t0 & t1 & M & O & St). exists t0, t1. split; [exact M|]. split; [exact O|]. destruct n as [i|p]; [exact St|]. cbn in St |- *.
  destruct U as (t3 & Eu). exact (told_said _ _ (run_sound _ _ R S _ _ Eu) St).
Qed.
(** From the strictest: a desync under [RUse] is one under every other. *)
Theorem astray_order t st : QRun t st -> Sound3 (qunder t) -> (QAstray RSend t -> QAstray RMake t) /\ (QAstray RUse t -> QAstray RSend t) /\ (QAstray RUse t -> QAstray RTold t).
Proof.
  intros R S. split; [|split]; intros (s & pos & n & k & tu & U & O & N); exists s, pos, n, k, tu; (split; [exact U|]); (split; [exact O|]); intros Q; apply N.
  - exact (make_send _ _ _ _ _ _ _ R Q).
  - exact (send_use _ _ _ _ _ _ _ R S U Q).
  - exact (told_use _ _ _ _ _ _ _ R S U Q).
Qed.
Corollary use_weakest r t st : QRun t st -> Sound3 (qunder t) -> ~ QAstray r t -> ~ QAstray main3 t.
Proof. intros R S N A. unfold main3 in A. destruct (astray_order _ _ R S) as (A1 & A2 & A3). destruct r; apply N; [exact (A1 (A2 A))|exact (A2 A)|exact A|exact (A3 A)]. Qed.

(** ** What the server checks, at each step (T83) *)
Definition Steps (P : list qev -> qev -> Prop) (t : list qev) : Prop := forall a e b, t = a ++ e :: b -> P a e.
Lemma snoc_at {A} (h a b : list A) x e : h ++ [x] = a ++ e :: b -> (h = a /\ x = e /\ b = []) \/ exists b', b = b' ++ [x] /\ h = a ++ e :: b'.
Proof.
  intros E. destruct b as [|y b _] using rev_ind; [left; apply app_inj_tail in E as [-> ->]; auto|right]. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> ->]. eauto.
Qed.
Lemma steps_snoc P t e : Steps P (t ++ [e]) <-> Steps P t /\ P t e.
Proof.
  split.
  - intros H. split; [intros a x b ->; apply (H a x (b ++ [e])); now rewrite <- app_assoc|exact (H t e [] eq_refl)].
  - intros [H Pe] a x b E. apply snoc_at in E as [(-> & -> & _)|(b' & _ & E)]; [exact Pe|exact (H _ _ _ E)].
Qed.
Lemma steps_front P a b : Steps P (a ++ b) -> Steps P a.
Proof. intros H x e y E. apply (H x e (y ++ b)). rewrite E, <- app_assoc. reflexivity. Qed.

(** The check of one act of the server, by what there is before it. *)
Definition sok (r : reading) (past : list qev) (e : qev) : Prop :=
  match e with
  | QMake (Some (TReq i)) => Heard_of i (qunder past)
  | QMake (Some (TPush p)) => r = RMake -> PSaid (qunder past) p
  | QPut k (CX (XSay AtServer s _ _ _)) => nth_error (qmakes past) k = Some (stream_tx (said AtServer s (xs (qunder past))) s) /\
      (r = RSend -> forall p, stream_tx (said AtServer s (xs (qunder past))) s = Some (TPush p) -> PSaid (qunder past) p)
  | _ => True end.
Definition Serves3 (r : reading) (t : list qev) : Prop := Steps (sok r) t.
Theorem serves3_step r t e : Serves3 r (t ++ [e]) <-> Serves3 r t /\ sok r t e.
Proof. apply steps_snoc. Qed.
Lemma serves3_front r a b : Serves3 r (a ++ b) -> Serves3 r a.
Proof. apply steps_front. Qed.
(** It is the conditions of [SKH3Push] on whole executions. *)
Theorem serves3_iff r t : Serves3 r t <-> OwnTx t /\ TimelyReq t /\ (r = RMake -> PromiseMade t) /\ (r = RSend -> PromiseSent t).
Proof.
  split.
  - intros H. split; [|split; [|split]].
    + intros t1 k s txt u fs t2 E. exact (proj1 (H _ _ _ E)).
    + intros t0 i t3 E. exact (H _ _ _ E).
    + intros Er t0 p t3 E. exact (H _ _ _ E Er).
    + intros Er t1 k s txt u fs t2 p E X. exact (proj2 (H _ _ _ E) Er p X).
  - intros (O & G & M & S) a e b E. destruct e as [[[i|p]|]|k [[[] s txt u fs| | | | | | | |]| |]|e|s pos n]; cbn [sok]; try exact I.
    + exact (G _ _ _ E).
    + intros Er. exact (M Er _ _ _ E).
    + split; [exact (O _ _ _ _ _ _ _ E)|]. intros Er p X. exact (S Er _ _ _ _ _ _ _ p E X).
Qed.
(** The two late readings ask the same of the server, and the least. *)
Corollary serves3_late r r' t : Late r' = true -> Serves3 r t -> Serves3 r' t.
Proof.
  intros L H. apply serves3_iff. apply serves3_iff in H as (O & G & _). split; [exact O|]. split; [exact G|]. split; intros E; subst r'; discriminate L.
Qed.

(** *** It goes by the server's own acts *)
Definition cact (e : cev) : bool := match e with
  | CX (XSay w _ _ _ _) | CX (XRead w _ _ _) | CX (XDec w _ _) | CX (XFin w _) | CX (XReset w _) | CX (XStop w _) | CX (XRefuse w _) | CX (XLeave w) | CDone w _ => same_side w AtServer
  | _ => false end.
Definition qact (e : qev) : bool := match e with QMake _ => true | QPut _ e | QConn e => cact e | QTake _ _ _ => false end.
Lemma qunder_act t : qunder (filter qact t) = filter cact (qunder t).
Proof.
  induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite filter_app, !qunder_app, filter_app, IH. f_equal.
  destruct e as [src|k e|e|s p n]; cbn; [reflexivity| | |reflexivity]; destruct (cact e); reflexivity.
Qed.
Lemma qmakes_act t : qmakes (filter qact t) = qmakes t.
Proof.
  induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite filter_app, !qmakes_app, IH. f_equal.
  destruct e as [src|k e|e|s p n]; cbn; [reflexivity| | |reflexivity]; destruct (cact e); reflexivity.
Qed.
Lemma said_act i c : said AtServer i (xs (filter cact c)) = said AtServer i (xs c).
Proof.
  induction c as [|e c IH]; [reflexivity|]. change (e :: c) with ([e] ++ c). rewrite filter_app, !xs_app, !said_app, IH. f_equal.
  destruct e as [[w i' txt u fs|w i' m|w i' txt u|w op j|w i'|w i'|w i'|w y|w]|w i'|w i']; destruct w; reflexivity.
Qed.
Lemma heard_act i c : heard AtServer i (xs (filter cact c)) = heard AtServer i (xs c).
Proof.
  induction c as [|e c IH]; [reflexivity|]. change (e :: c) with ([e] ++ c). rewrite filter_app, !xs_app, !heard_app, IH. f_equal.
  destruct e as [[w i' txt u fs|w i' m|w i' txt u|w op j|w i'|w i'|w i'|w y|w]|w i'|w i']; destruct w; reflexivity.
Qed.
Lemma psaid_act c p : PSaid (filter cact c) p <-> PSaid c p.
Proof. split; intros (i & fs & txt & blk & I); exists i, fs, txt, blk; [now apply filter_In in I|apply filter_In; split; [exact I|reflexivity]]. Qed.
Lemma sok_act r past e : sok r (filter qact past) e <-> sok r past e.
Proof.
  destruct e as [[[i|p]|]|k [[[] s txt u fs| | | | | | | |]| |]|e|s pos n]; cbn [sok]; try reflexivity; rewrite ?qunder_act, ?qmakes_act.
  - unfold Heard_of. now rewrite heard_act.
  - now rewrite psaid_act.
  - rewrite said_act. split; intros [A B]; (split; [exact A|]); intros Er p X; apply psaid_act; exact (B Er p X) || (apply psaid_act; exact (B Er p X)).
Qed.
Lemma sok_rest r past e : qact e = false -> sok r past e.
Proof. intros A. destruct e as [[[i|p]|]|k [[[] s txt u fs| | | | | | | |]| |]|e|s pos n]; cbn in *; try discriminate A; exact I. Qed.
Theorem serves3_act r t : Serves3 r (filter qact t) <-> Serves3 r t.
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite filter_app. unfold Serves3 in *. rewrite (steps_snoc _ t e). cbn [filter].
  destruct (qact e) eqn:A.
  - rewrite steps_snoc, IH, sok_act. reflexivity.
  - rewrite app_nil_r, IH. pose proof (sok_rest r t e A). tauto.
Qed.
Lemma serves3_rest r h e : qact e = false -> Serves3 r h -> Serves3 r (h ++ [e]).
Proof. intros A H. apply serves3_step. split; [exact H|exact (sok_rest _ _ _ A)]. Qed.

(** *** The guarantee, by what the two ends check *)
(** What FS is to give ([SKH3Push]): the units read are the units written,
    and a push stream begins with its push ID. *)
Definition Joint3 (t : list qev) : Prop := Sound3 (qunder t) /\ HeaderFirst (qunder t).
(** The client: by the stream, and under the late readings once it has
    read a promise of the push ID. *)
Definition Client3 (r : reading) (t : list qev) : Prop := ByTx t /\ (Late r = true -> ToldFirst t).
Theorem serves3_safe r t st : QRun t st -> Joint3 t -> Client3 r t -> Serves3 r t -> forall x y, t = x ++ y -> ~ QAstray r x.
Proof.
  intros R (S & H) (B & F) V. apply serves3_iff in V as (O & G & M & P). apply (push_safe3 r t st R S H B O G).
  destruct r; cbn; [exact (M eq_refl)|exact (P eq_refl)|exact (told_first_said _ _ R S (F eq_refl))|exact (F eq_refl)].
Qed.
(** Under [RUse] the server can carry the duty of the push: a promise said
    before the pushed response is sent is there when it is used. *)
Theorem server_carries t st : QRun t st -> Joint3 t -> ByTx t -> Serves3 RSend t -> forall x y, t = x ++ y -> ~ QAstray main3 x.
Proof.
  intros R J B V x y E A. assert (C : Client3 RSend t) by (split; [exact B|discriminate]).
  apply (serves3_safe RSend t st R J C V x y E). rewrite E in R. destruct (qrun_front _ _ _ R) as (s0 & Rx).
  destruct J as (S & _). rewrite E, qunder_app in S. apply sound_front in S. exact (proj1 (proj2 (astray_order _ _ Rx S)) A).
Qed.

(** ** What the client has of a promise (T84) *)
(** Read: a PUSH_PROMISE with the push ID. *)
Definition Recv3 (c : list cev) (p : nat) : Prop := Told3 c p.
(** Decoded: the decoder has given the fields of the section of that
    frame, named by its place among the units read on its stream. *)
Definition Known3 (c : list cev) (p : nat) (fs : list field) : Prop :=
  exists i j txt blk s f, nth_error (heard AtClient i (xs c)) j = Some (txt, UFrame (FPromise p blk)) /\ In (CX (XDec AtClient (Deliver s fs f) j)) c /\ stream s = i.
(** Checked: and the fields pass the client's check [ok] (§4.6: cacheable,
    safe, no content, and a server that is authoritative). *)
Definition Vetted3 (ok : list field -> Prop) (c : list cev) (p : nat) : Prop := exists fs, Known3 c p fs /\ ok fs.
(** A pushed octet is used once the client has [L] of its push ID. *)
Definition UsesAfter (L : list cev -> nat -> Prop) (t : list qev) : Prop := forall s pos p tu, QTake_at t s pos (TPush p) tu -> L (qunder tu) p.
Theorem told_first_uses t : ToldFirst t <-> UsesAfter Recv3 t. Proof. reflexivity. Qed.
Lemma heard_read3 w i x c : In x (heard w i (xs c)) -> In (CX (XRead w i (fst x) (snd x))) c.
Proof.
  unfold heard. rewrite in_flat_map. intros (e & I & J). destruct e as [| |w' i' txt u| | | | | |]; cbn in J; try contradiction.
  destruct (same_side w' w && (i' =? i)) eqn:E; [|destruct J]. destruct J as [<-|[]]. apply andb_true_iff in E as [E1 E2].
  apply same_side_iff in E1. apply Nat.eqb_eq in E2. subst. now apply in_xs.
Qed.
Theorem known_recv c p fs : Known3 c p fs -> Recv3 c p.
Proof. intros (i & j & txt & blk & s & f & N & _ & _). apply nth_error_In, heard_read3 in N. exists i, txt, blk. exact N. Qed.
Theorem vetted_known ok c p : Vetted3 ok c p -> exists fs, Known3 c p fs.
Proof. intros (fs & K & _). eauto. Qed.
Lemma uses_weaker (L L' : list cev -> nat -> Prop) t : (forall c p, L c p -> L' c p) -> UsesAfter L t -> UsesAfter L' t.
Proof. intros W U s pos p tu T. exact (W _ _ (U _ _ _ _ T)). Qed.
Corollary known_first_told t : UsesAfter (fun c p => exists fs, Known3 c p fs) t -> ToldFirst t.
Proof. apply uses_weaker. intros c p (fs & K). exact (known_recv _ _ _ K). Qed.
Corollary vetted_first_told ok t : UsesAfter (Vetted3 ok) t -> ToldFirst t.
Proof. intros U. apply known_first_told. revert U. apply uses_weaker. intros c p V. exact (vetted_known _ _ _ V). Qed.
(** What [ToldFirst] gives of each used push: the transaction is there
    ([RUse]), and the client has its push ID ([RTold]). *)
Theorem told_gives t st : QRun t st -> Sound3 (qunder t) -> ToldFirst t -> forall s pos p tu, QTake_at t s pos (TPush p) tu -> PSaid (qunder tu) p /\ Recv3 (qunder tu) p.
Proof. intros R S F s pos p tu U. split; [exact (told_first_said _ _ R S F _ _ _ _ U)|exact (F _ _ _ _ U)]. Qed.
(** What the client decodes of a promise is what the server put in it:
    what FS is to give of QPACK (F-H3-6). *)
Definition DecodesTrue (c : list cev) : Prop := forall i j txt blk s fs f p, nth_error (heard AtClient i (xs c)) j = Some (txt, UFrame (FPromise p blk)) ->
  In (CX (XDec AtClient (Deliver s fs f) j)) c -> stream s = i -> Promise_said c i p (Some fs).
(** Then what is decoded is the pushed request, of every promise. *)
Theorem known_request c p fs : DecodesTrue c -> SameFields c -> Known3 c p fs -> Preq c p (Some fs) /\ forall fs', Preq c p fs' -> fs' = Some fs.
Proof.
  intros D Sf (i & j & txt & blk & s & f & N & I & E). pose proof (D _ _ _ _ _ _ _ _ N I E) as P. split; [exists i; exact P|].
  intros fs' Q. exact (preq_one _ _ _ _ Sf Q (ex_intro _ i P)).
Qed.

(** ** Servers (T85, T86) *)
(** What the server sees: what has come to it, the ends it was told of,
    and its own acts (as [FSH3Early.seen]); with what it makes. *)
Inductive qsight := QCame (i : nat) (b : bytes) | QOver (i : nat) | QMine (e : qev).
Definition cnext3 (s : ist) (e : cev) : ist := match e with CX x => xnext s x | _ => s end.
Definition qsees (s : ist) (e : qev) : list qsight :=
  if qact e then [QMine e] else match e with
  | QConn (CX (XArrive AtClient i m)) => [QCame i (firstn m (skipn (x_come s AtClient i) (x_txt s AtClient i)))]
  | QConn (CEnd AtServer i) => [QOver i]
  | _ => [] end.
Fixpoint qseen_from (c : list cev) (t : list qev) : list qsight :=
  match t with [] => [] | e :: t => qsees (fold_left cnext3 c ist0) e ++ qseen_from (c ++ qunder [e]) t end.
Definition qseen (t : list qev) : list qsight := qseen_from [] t.
Lemma qseen_snoc t e : qseen (t ++ [e]) = qseen t ++ qsees (fold_left cnext3 (qunder t) ist0) e.
Proof.
  unfold qseen. assert (G : forall c, qseen_from c (t ++ [e]) = qseen_from c t ++ qsees (fold_left cnext3 (c ++ qunder t) ist0) e); [|exact (G [])].
  induction t as [|x t IH]; intros c; [cbn; now rewrite !app_nil_r|]. cbn [app qseen_from]. rewrite IH, app_assoc. replace (qunder (x :: t)) with (qunder [x] ++ qunder t) by (rewrite <- qunder_app; reflexivity). now rewrite (app_assoc c).
Qed.
Definition qmine (a : qsight) : bool := match a with QMine _ => true | _ => false end.
Definition qruns (t : list qev) : Prop := exists s, QRun t s.
Definition viewq : FSEarly.view := FSEarly.View qev qsight qruns qact qseen QMine qmine.
Theorem viewq_lawful : FSEarly.Lawful viewq.
Proof.
  constructor; cbn [viewq FSEarly.v_run FSEarly.v_act FSEarly.v_seen FSEarly.v_did FSEarly.v_mine].
  - exists ist0. constructor.
  - intros a b (s & R). exact (qrun_front _ _ _ R).
  - reflexivity.
  - intros h e _ A. rewrite qseen_snoc. unfold qsees. now rewrite A.
  - intros h e _ A. rewrite qseen_snoc. unfold qsees. rewrite A. destruct e as [src|k e|e|s p n]; [discriminate A|left; apply app_nil_r| |left; apply app_nil_r].
    destruct e as [[w i txt u fs|w i m|w i txt u|w op j|w i|w i|w i|w y|w]|w i|w i]; destruct w; try (left; apply app_nil_r); right; eexists; split; reflexivity.
  - intros; reflexivity.
Qed.
Definition qdid (l : list qsight) : list qev := flat_map (fun a => match a with QMine e => [e] | _ => [] end) l.
Theorem qacts_seen t : qdid (qseen t) = filter qact t.
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. unfold qdid in *. rewrite qseen_snoc, flat_map_app, IH, filter_app. f_equal. unfold qsees.
  destruct (qact e) eqn:A; cbn [filter]; rewrite A; [reflexivity|]. destruct e as [src|k e|e|s p n]; try reflexivity.
  destruct e as [[w i txt u fs|w i m|w i txt u|w op j|w i|w i|w i|w y|w]|w i|w i]; destruct w; reflexivity.
Qed.
Lemma serves3_local r : FSEarly.Local_duty viewq (Serves3 r).
Proof. intros h h' _ _ E H. cbn in E. apply serves3_act. apply serves3_act in H. now rewrite <- qacts_seen, E, qacts_seen. Qed.
(** An independent server that always does its part. *)
Definition QKept (r : reading) (B : list qev -> Prop) : Prop := FSEarly.Good viewq (Serves3 r) B.
Theorem qservers_exact r P : ((forall B, QKept r B -> forall t, B t -> P t) <-> forall t, qruns t -> Serves3 r t -> P t) /\
  ((forall B, QKept r B -> FSEarly.One_way viewq B -> forall t, B t -> P t) <-> forall t, qruns t -> Serves3 r t -> P t).
Proof. exact (SKH2PushServe.duty_exact viewq viewq_lawful (Serves3 r) (serves3_local r) (serves3_front r) (fun h e _ => serves3_rest r h e) P). Qed.
(** Each execution that does it is one of such a server, with no choice
    left. *)
Theorem qserved r t st : QRun t st -> Serves3 r t -> exists B, QKept r B /\ FSEarly.One_way viewq B /\ B t.
Proof. intros R S. exact (SKH2PushServe.duty_served viewq viewq_lawful (Serves3 r) (serves3_local r) (serves3_front r) (fun h e _ => serves3_rest r h e) t (ex_intro _ st R) S). Qed.
(** [SKH3Duty.servers_safe3], with pushes. *)
Theorem push_servers_safe3 r B : QKept r B -> forall t, B t -> Joint3 t -> Client3 r t -> forall x y, t = x ++ y -> ~ QAstray r x.
Proof. revert B. apply (proj1 (qservers_exact r (fun t => Joint3 t -> Client3 r t -> forall x y, t = x ++ y -> ~ QAstray r x))). intros t (s & R) S J C. exact (serves3_safe r t s R J C S). Qed.
(** The same servers under [RSend] keep [RUse] with no duty on the client
    but by the stream. *)
Theorem send_servers_use B : QKept RSend B -> forall t, B t -> Joint3 t -> ByTx t -> forall x y, t = x ++ y -> ~ QAstray main3 x.
Proof. revert B. apply (proj1 (qservers_exact RSend (fun t => Joint3 t -> ByTx t -> forall x y, t = x ++ y -> ~ QAstray main3 x))). intros t (s & R) S J Bt. exact (server_carries t s R J Bt S). Qed.

(** *** Without pushes *)
Lemma pushless_header c : Pushless3 c -> HeaderFirst c.
Proof.
  intros P c1 s txt u fs c2 E Us Mu. exfalso. pose proof (P _ _ _ _ _ _ E Mu) as Rs. unfold on_request, server_uni in *.
  apply Nat.eqb_eq in Rs, Us. lia.
Qed.
Lemma emb_told t : ToldFirst (emb t).
Proof.
  intros s pos p tu (t3 & Eu). destruct (map_split _ _ _ _ _ Eu) as (a0 & x0 & b0 & _ & _ & Ex & _). destruct x0 as [[src|k e|e]|i q n]; discriminate Ex.
Qed.
(** On the old domain the new guarantee gives no [TRMade3.Astray]. *)
Theorem old_again3 t s : WRun t s -> Pushless3 (conn t) -> Sound3 (conn t) -> ByTx (emb t) -> Serves3 main3 (emb t) -> forall x y, t = x ++ y -> ~ Astray x.
Proof.
  intros W P S B V x y E. rewrite <- (old_verdict3 main3). assert (R : QRun (emb t) s) by exact (old_run3 _ _ W P).
  assert (J : Joint3 (emb t)) by (unfold Joint3; rewrite qunder_emb; exact (conj S (pushless_header _ P))).
  exact (serves3_safe main3 (emb t) s R J (conj B (fun _ => emb_told t)) V (emb x) (emb y) ltac:(rewrite E; apply emb_app)).
Qed.
(** SD 2.2 asks less of the start of a request: an opened stream. *)
Lemma open_old t : FSJoinGap.Astray_open t -> Astray t.
Proof.
  intros (i & p & n & k & T & O & N). exists i, p, n, k. split; [exact T|]. split; [exact O|].
  intros (m0 & M & B). apply N. exists m0. split; [exact M|exact (FSJoinGap.begun_opened _ _ B)].
Qed.
Corollary old_again_open t s : WRun t s -> Pushless3 (conn t) -> Sound3 (conn t) -> ByTx (emb t) -> Serves3 main3 (emb t) -> forall x y, t = x ++ y -> ~ FSJoinGap.Astray_open x.
Proof. intros W P S B V x y E A. exact (old_again3 t s W P S B V x y E (open_old _ A)). Qed.


(** ** Every connection that allows it has a record (T87) *)
(** The server writes an answer on a request stream only once it has read
    a frame of a message there. *)
Definition AnswerAfter (c : list cev) : Prop := forall c1 i txt u fs c2, c = c1 ++ CX (XSay AtServer i txt u fs) :: c2 -> on_request i = true -> message_frame u = true -> Heard_of i c1.
(** It says a promise of a push ID before the frames of its push stream. *)
Definition PromiseBefore (c : list cev) : Prop := forall c1 s txt u fs c2 p, c = c1 ++ CX (XSay AtServer s txt u fs) :: c2 -> message_frame u = true ->
  header_of (said AtServer s (xs c1)) = Some p -> server_uni s = true -> PSaid c1 p.

(** The record made as each frame is written, for the transaction of its
    stream. *)
Definition src_of (t : list qev) (e : cev) : option tx := match e with CX (XSay _ s _ _ _) => stream_tx (said AtServer s (xs (qunder t))) s | _ => None end.
Definition bind1 (t : list qev) (e : cev) : list qev := if qcarries e then [QMake (src_of t e); QPut (len (qmakes t)) e] else [QConn e].
Definition bindc (c : list cev) : list qev := fold_left (fun t e => t ++ bind1 t e) c [].
Lemma bindc_snoc c e : bindc (c ++ [e]) = bindc c ++ bind1 (bindc c) e.
Proof. unfold bindc. now rewrite fold_left_app. Qed.
Lemma bindc_under c : qunder (bindc c) = c.
Proof. induction c as [|e c IH] using rev_ind; [reflexivity|]. rewrite bindc_snoc, qunder_app, IH. unfold bind1. destruct (qcarries e); reflexivity. Qed.
Lemma qcarries_say e : qcarries e = true -> exists s txt u fs, e = CX (XSay AtServer s txt u fs) /\ (on_request s || server_uni s) = true /\ message_frame u = true.
Proof. destruct e as [[w s txt u fs| | | | | | | |]| |]; cbn; try discriminate. destruct w; try discriminate. intros H. apply andb_true_iff in H as [A B]. eauto 7. Qed.
Lemma stream_tx_req l i j : stream_tx l i = Some (TReq j) -> j = i /\ on_request i = true.
Proof. unfold stream_tx. destruct (on_request i) eqn:R; [intros E; injection E as ->; auto|]. destruct (server_uni i); [destruct (header_of l); discriminate|discriminate]. Qed.
Lemma stream_tx_push l i p : stream_tx l i = Some (TPush p) -> server_uni i = true /\ header_of l = Some p.
Proof. unfold stream_tx. destruct (on_request i); [discriminate|]. destruct (server_uni i); [|discriminate]. destruct (header_of l); [intros E; now injection E as ->|discriminate]. Qed.
Lemma uni_not_req s : server_uni s = true -> on_request s = false.
Proof. unfold server_uni, on_request. intros H. apply Nat.eqb_eq in H. apply Nat.eqb_neq. lia. Qed.
Theorem bindc_run c st : CRun c st -> QRun (bindc c) st.
Proof.
  induction 1 as [|c s e s' R IH S]; [constructor|]. rewrite bindc_snoc. unfold bind1. destruct (qcarries e) eqn:C.
  - destruct (qcarries_say _ C) as (i & txt & u & fs & -> & _ & _). change [QMake ?a; QPut ?b ?d] with ([QMake a] ++ [QPut b d]). rewrite app_assoc.
    refine (Q_put _ s _ _ _ (Q_make _ _ _ IH _ _) S C _).
    + inversion S as [x s1 X| |]; subst. inversion X; assumption.
    + intros j E. cbn [src_of] in E. exact (proj2 (stream_tx_req _ _ _ E)) || (destruct (stream_tx_req _ _ _ E) as [-> Ri]; exact Ri).
    + rewrite qmakes_app, length_app. cbn. lia.
  - exact (Q_conn _ _ _ _ IH S C).
Qed.
Theorem bindc_serves r c : AnswerAfter c -> (Late r = false -> PromiseBefore c) -> Serves3 r (bindc c).
Proof.
  intros A P. assert (G : forall a d, c = a ++ d -> Serves3 r (bindc a)); [|exact (G c [] (eq_sym (app_nil_r c)))].
  induction a as [|e a IH] using rev_ind; intros d E; [intros [|? ?] ? ? Q; discriminate Q|].
  rewrite <- app_assoc in E. specialize (IH _ E). rewrite bindc_snoc. unfold bind1. destruct (qcarries e) eqn:C.
  - destruct (qcarries_say _ C) as (i & txt & u & fs & -> & _ & Mu). change [QMake ?a; QPut ?b ?d] with ([QMake a] ++ [QPut b d]). rewrite app_assoc.
    apply serves3_step. split; [apply serves3_step; split; [exact IH|]|].
    + cbn [src_of]. rewrite bindc_under. destruct (stream_tx (said AtServer i (xs a)) i) as [[j|p]|] eqn:X; cbn [sok]; rewrite ?bindc_under; [|intros Er|exact I].
      * apply stream_tx_req in X as [-> Ri]. exact (A a i txt u fs d E Ri Mu).
      * subst r. apply stream_tx_push in X as [Us Hd]. exact (P eq_refl a i txt u fs d p E Mu Hd Us).
    + cbn [sok]. rewrite qunder_app, qmakes_app. cbn [src_of]. rewrite bindc_under. change (qunder [QMake (stream_tx (said AtServer i (xs a)) i)]) with (@nil cev). rewrite app_nil_r. split.
      * rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
      * intros Er p X. subst r. apply stream_tx_push in X as [Us Hd]. exact (P eq_refl a i txt u fs d p E Mu Hd Us).
  - apply serves3_step. split; [exact IH|exact I].
Qed.

(** *** And no other *)
Lemma qunder_split t : forall c1 x c2, qunder t = c1 ++ x :: c2 -> exists t1 y t2, t = t1 ++ y :: t2 /\ qunder t1 = c1 /\ ((exists k, y = QPut k x) \/ y = QConn x).
Proof.
  induction t as [|e t IH]; intros c1 x c2 E; [destruct c1; discriminate E|]. destruct e as [src|k y|y|s p n].
  - change (qunder (QMake src :: t)) with (qunder t) in E. destruct (IH _ _ _ E) as (t1 & y & t2 & -> & Q & H). exists (QMake src :: t1), y, t2. split; [reflexivity|split; [exact Q|exact H]].
  - change (qunder (QPut k y :: t)) with (y :: qunder t) in E. destruct c1 as [|z c1]; cbn [app] in E; injection E as E1 E2.
    + subst. exists [], (QPut k x), t. split; [reflexivity|]. split; [reflexivity|]. left. eauto.
    + destruct (IH _ _ _ E2) as (t1 & y' & t2 & -> & Q & H). exists (QPut k y :: t1), y', t2. split; [reflexivity|]. split; [|exact H]. change (y :: qunder t1 = z :: c1). now rewrite Q, E1.
  - change (qunder (QConn y :: t)) with (y :: qunder t) in E. destruct c1 as [|z c1]; cbn [app] in E; injection E as E1 E2.
    + subst. exists [], (QConn x), t. split; [reflexivity|]. split; [reflexivity|]. now right.
    + destruct (IH _ _ _ E2) as (t1 & y' & t2 & -> & Q & H). exists (QConn y :: t1), y', t2. split; [reflexivity|]. split; [|exact H]. change (y :: qunder t1 = z :: c1). now rewrite Q, E1.
  - change (qunder (QTake s p n :: t)) with (qunder t) in E. destruct (IH _ _ _ E) as (t1 & y & t2 & -> & Q & H). exists (QTake s p n :: t1), y, t2. split; [reflexivity|split; [exact Q|exact H]].
Qed.
Lemma heard_of_more i a b : Heard_of i a -> Heard_of i (a ++ b).
Proof. intros (x & I & M). exists x. split; [|exact M]. rewrite xs_app, heard_app. apply in_or_app. now left. Qed.
(** A record that does its part has the server answer after a request. *)
Theorem serves_answer r t st : QRun t st -> Serves3 r t -> AnswerAfter (qunder t).
Proof.
  intros R V c1 i txt u fs c2 E Ri Mu. apply serves3_iff in V as (O & G & _). destruct (qunder_split _ _ _ _ E) as (t1 & y & t2 & Et & Q & [(k & ->)| ->]).
  - pose proof (O _ _ _ _ _ _ _ Et) as N. rewrite Q in N. unfold stream_tx in N. rewrite Ri in N. destruct (nth_made _ _ _ N) as (t0 & t3 & E0 & _).
    assert (Et' : t = t0 ++ QMake (Some (TReq i)) :: (t3 ++ QPut k (CX (XSay AtServer i txt u fs)) :: t2)) by (rewrite Et, E0, <- app_assoc; reflexivity).
    pose proof (G _ _ _ Et') as H. rewrite <- Q, E0, qunder_app. now apply heard_of_more.
  - exfalso. rewrite Et in R. apply conn_in_qrun in R. cbn [qcarries] in R. rewrite Ri, Mu in R. discriminate R.
Qed.
(** Under the strict readings, the promise before the pushed response. *)
Theorem serves_promise r t st : Late r = false -> QRun t st -> Serves3 r t -> PromiseBefore (qunder t).
Proof.
  intros L R V c1 s txt u fs c2 p E Mu Hd Us. apply serves3_iff in V as (O & _ & M & S). destruct (qunder_split _ _ _ _ E) as (t1 & y & t2 & Et & Q & [(k & ->)| ->]).
  - assert (X : stream_tx (said AtServer s (xs (qunder t1))) s = Some (TPush p)) by (rewrite Q; unfold stream_tx; rewrite (uni_not_req _ Us), Us, Hd; reflexivity).
    destruct r; try discriminate L.
    + pose proof (O _ _ _ _ _ _ _ Et) as N. rewrite X in N. destruct (nth_made _ _ _ N) as (t0 & t3 & E0 & _). rewrite <- Q, E0, qunder_app. apply psaid_more.
      apply (M eq_refl t0 p (t3 ++ QPut k (CX (XSay AtServer s txt u fs)) :: t2)). rewrite Et, E0, <- app_assoc. reflexivity.
    + rewrite <- Q. exact (S eq_refl _ _ _ _ _ _ _ p Et X).
  - exfalso. rewrite Et in R. apply conn_in_qrun in R. cbn [qcarries] in R. rewrite Us, Mu, orb_true_r in R. discriminate R.
Qed.
(** Exactly the connections where the server answers after the request
    (and under the strict readings promises first) have a record that
    does the server's part. *)
Theorem every_conn3 r c st : CRun c st -> ((exists rt, qunder rt = c /\ QRun rt st /\ Serves3 r rt) <-> AnswerAfter c /\ (Late r = false -> PromiseBefore c)).
Proof.
  intros R. split.
  - intros (rt & <- & Rt & V). split; [exact (serves_answer _ _ _ Rt V)|intros L; exact (serves_promise _ _ _ L Rt V)].
  - intros [A P]. exists (bindc c). split; [apply bindc_under|]. split; [exact (bindc_run _ _ R)|]. exact (bindc_serves _ _ A P).
Qed.
Theorem push_every_conn3 r c st : CRun c st -> AnswerAfter c -> (Late r = false -> PromiseBefore c) ->
  exists rt, qunder rt = c /\ QRun rt st /\ Serves3 r rt /\ exists B, QKept r B /\ FSEarly.One_way viewq B /\ B rt.
Proof.
  intros R A P. exists (bindc c). pose proof (bindc_run _ _ R) as Rb. pose proof (bindc_serves _ _ A P) as V.
  split; [apply bindc_under|]. split; [exact Rb|]. split; [exact V|]. exact (qserved _ _ _ Rb V).
Qed.

(** ** What the client may use, and a record of it (T88) *)
(** An octet that the client holds is eligible for the transaction of its
    stream; if that is a push, once the client has [lb] of its push ID.
    It goes by what the client has read, and by nothing of the verdict. *)
Definition Elig (lb : list cev -> nat -> bool) (c : list cev) (s pos : nat) (n : tx) : Prop :=
  In_message (heard AtClient s (xs c)) pos /\ stream_tx (heard AtClient s (xs c)) s = Some n /\ (forall p, n = TPush p -> lb c p = true).
Definition tx_at (c : list cev) (s : nat) : option tx := stream_tx (heard AtClient s (xs c)) s.
Definition sids (c : list cev) : list nat := flat_map (fun e => match e with CX (XRead AtClient s _ _) => [s] | _ => [] end) c.
Definition held (c : list cev) : list (nat * nat) :=
  flat_map (fun s => map (fun p => (s, p)) (filter (in_message 0 (heard AtClient s (xs c))) (seq 0 (len (octets (heard AtClient s (xs c))))))) (sids c).
Lemma held_iff c s pos : In (s, pos) (held c) <-> In_message (heard AtClient s (xs c)) pos.
Proof.
  unfold held. rewrite in_flat_map. split.
  - intros (s' & _ & I). apply in_map_iff in I as (p' & E & I). injection E as -> ->. apply filter_In in I as [_ I]. exact (proj1 (in_message_is _ _ 0) I).
  - intros H. exists s. split.
    + destruct H as (v & txt & u & w & E & _). assert (I : In (txt, u) (heard AtClient s (xs c))) by (rewrite E; apply in_or_app; right; now left).
      apply heard_read3 in I. unfold sids. apply in_flat_map. exists (CX (XRead AtClient s txt u)). split; [exact I|now left].
    + apply in_map_iff. exists pos. split; [reflexivity|]. apply filter_In. split; [apply in_seq; pose proof (in_message_lt _ _ H); lia|]. exact (proj2 (in_message_is _ _ 0) H).
Qed.
Definition elig_b (lb : list cev -> nat -> bool) (c : list cev) (n : tx) : bool := match n with TReq _ => true | TPush p => lb c p end.
Definition take_of (lb : list cev -> nat -> bool) (U : nat -> nat -> bool) (c : list cev) (sp : nat * nat) : list qev :=
  match tx_at c (fst sp) with Some n => if U (fst sp) (snd sp) && elig_b lb c n then [QTake (fst sp) (snd sp) n] else [] | None => [] end.
Definition uses3 (lb : list cev -> nat -> bool) (U : nat -> nat -> bool) (c : list cev) : list qev := flat_map (take_of lb U c) (held c).
Definition record3 (lb : list cev -> nat -> bool) (U : nat -> nat -> bool) (c : list cev) : list qev := bindc c ++ uses3 lb U c.
Lemma in_uses3 lb U c e : In e (uses3 lb U c) <-> exists s pos n, e = QTake s pos n /\ U s pos = true /\ Elig lb c s pos n.
Proof.
  unfold uses3. rewrite in_flat_map. split.
  - intros ([s pos] & I & J). unfold take_of in J. cbn [fst snd] in J. destruct (tx_at c s) as [n|] eqn:X; [|destruct J].
    destruct (U s pos && elig_b lb c n) eqn:B; [|destruct J]. destruct J as [<-|[]]. apply andb_true_iff in B as [Bu Be]. exists s, pos, n.
    split; [reflexivity|]. split; [exact Bu|]. split; [exact (proj1 (held_iff _ _ _) I)|]. split; [exact X|]. intros p ->. exact Be.
  - intros (s & pos & n & -> & Bu & Ih & X & Lb). exists (s, pos). split; [exact (proj2 (held_iff _ _ _) Ih)|]. unfold take_of. cbn [fst snd]. unfold tx_at. rewrite X, Bu.
    replace (elig_b lb c n) with true by (destruct n as [i|p]; [reflexivity|symmetry; exact (Lb p eq_refl)]). now left.
Qed.
Lemma qunder_takes l : (forall e, In e l -> exists s pos n, e = QTake s pos n) -> qunder l = [].
Proof. induction l as [|e l IH]; intros H; [reflexivity|]. destruct (H e (or_introl eq_refl)) as (s & pos & n & ->). apply IH. intros x I. exact (H x (or_intror I)). Qed.
Lemma takes_run l : forall t st, (forall e, In e l -> exists s pos n, e = QTake s pos n /\ In_message (heard AtClient s (xs (qunder t))) pos) -> QRun t st -> x_live st AtClient = true -> QRun (t ++ l) st.
Proof.
  induction l as [|e l IH]; intros t st H R L; [now rewrite app_nil_r|]. destruct (H e (or_introl eq_refl)) as (s & pos & n & -> & M).
  replace (t ++ QTake s pos n :: l) with ((t ++ [QTake s pos n]) ++ l) by (rewrite <- app_assoc; reflexivity). apply IH; [|exact (Q_take _ _ _ _ _ R L M)|exact L].
  intros x I. destruct (H x (or_intror I)) as (s' & pos' & n' & -> & M'). exists s', pos', n'. split; [reflexivity|]. rewrite qunder_app. change (qunder [QTake s pos n]) with (@nil cev). now rewrite app_nil_r.
Qed.
Lemma bindc_no_take c s pos n : ~ In (QTake s pos n) (bindc c).
Proof. induction c as [|e c IH] using rev_ind; [intros []|]. rewrite bindc_snoc. intros I. apply in_app_or in I as [I|I]; [exact (IH I)|]. unfold bind1 in I. destruct (qcarries e); cbn in I; intuition discriminate. Qed.
Lemma take_in_record lb U c s pos n tu : QTake_at (record3 lb U c) s pos n tu -> qunder tu = c /\ In (QTake s pos n) (uses3 lb U c).
Proof.
  intros (t3 & E). unfold record3 in E. apply app_eq_app in E as (x & [[A B]|[A B]]).
  - destruct x as [|y x].
    + rewrite app_nil_r in A. subst tu. rewrite bindc_under. split; [reflexivity|]. cbn in B. first [rewrite B | rewrite <- B]; now left.
    + exfalso. cbn in B. injection B as <- _. apply (bindc_no_take c s pos n). rewrite A. apply in_or_app. right. now left.
  - subst tu. rewrite qunder_app, bindc_under. rewrite (qunder_takes x).
    + rewrite app_nil_r. split; [reflexivity|]. rewrite B. apply in_or_app. right. now left.
    + intros e I. assert (J : In e (uses3 lb U c)) by (rewrite B; apply in_or_app; now left). apply in_uses3 in J as (s' & pos' & n' & -> & _). eauto.
Qed.
Lemma record3_serves r lb U c : AnswerAfter c -> (Late r = false -> PromiseBefore c) -> Serves3 r (record3 lb U c).
Proof.
  intros A P. unfold record3. assert (Tk : forall e, In e (uses3 lb U c) -> exists s pos n, e = QTake s pos n) by (intros e I; apply in_uses3 in I as (s & pos & n & -> & _); eauto).
  revert Tk. generalize (uses3 lb U c) as l. induction l as [|e l IH] using rev_ind; intros T; [rewrite app_nil_r; exact (bindc_serves _ _ A P)|].
  rewrite app_assoc. destruct (T e ltac:(apply in_or_app; right; now left)) as (s & pos & n & ->). apply serves3_rest; [reflexivity|]. apply IH. intros x I. apply T. apply in_or_app. now left.
Qed.
(** Any part [U] of what is eligible is used, and nothing else; each
    octet for the transaction of its stream; with [lb] known of each used
    push; the server does its part; and every prefix is without desync. *)
Theorem every_use3 lb U c st : CRun c st -> x_live st AtClient = true -> AnswerAfter c -> Sound3 c -> HeaderFirst c -> (forall c' p, lb c' p = true -> Told3 c' p) ->
  let rt := record3 lb U c in
  QRun rt st /\ qunder rt = c /\ (forall s pos n, (exists tu, QTake_at rt s pos n tu) <-> U s pos = true /\ Elig lb c s pos n) /\
  ByTx rt /\ UsesAfter (fun c' p => lb c' p = true) rt /\ Serves3 main3 rt /\ forall r, Late r = true -> forall x y, rt = x ++ y -> ~ QAstray r x.
Proof.
  intros R L A S H Lb rt. assert (Tk : forall e, In e (uses3 lb U c) -> exists s pos n, e = QTake s pos n) by (intros e I; apply in_uses3 in I as (s & pos & n & -> & _); eauto).
  assert (Eu : qunder rt = c) by (unfold rt, record3; rewrite qunder_app, bindc_under, (qunder_takes _ Tk); apply app_nil_r).
  assert (Rt : QRun rt st).
  { apply takes_run; [|exact (bindc_run _ _ R)|exact L]. intros e I. apply in_uses3 in I as (s & pos & n & -> & _ & M & _). exists s, pos, n. split; [reflexivity|]. now rewrite bindc_under. }
  assert (Ex : forall s pos n, (exists tu, QTake_at rt s pos n tu) <-> U s pos = true /\ Elig lb c s pos n).
  { intros s pos n. split.
    - intros (tu & T). apply take_in_record in T as [_ I]. apply in_uses3 in I as (s' & pos' & n' & E & Bu & El). injection E as -> -> ->. auto.
    - intros [Bu El]. assert (I : In (QTake s pos n) (uses3 lb U c)) by (apply in_uses3; exists s, pos, n; auto). apply in_split in I as (a & b & E).
      exists (bindc c ++ a). exists b. unfold rt, record3. rewrite E, <- app_assoc. reflexivity. }
  assert (B : ByTx rt).
  { intros s pos n tu T. apply take_in_record in T as [Q I]. rewrite Q. apply in_uses3 in I as (s' & pos' & n' & E & _ & _ & X & _). injection E as -> -> ->. exact X. }
  assert (Ua : UsesAfter (fun c' p => lb c' p = true) rt).
  { intros s pos p tu T. apply take_in_record in T as [Q I]. rewrite Q. apply in_uses3 in I as (s' & pos' & n' & E & _ & _ & _ & Lp). injection E as -> -> <-. exact (Lp p eq_refl). }
  assert (V : Serves3 main3 rt) by (apply record3_serves; [exact A|discriminate]).
  split; [exact Rt|]. split; [exact Eu|]. split; [exact Ex|]. split; [exact B|]. split; [exact Ua|]. split; [exact V|].
  intros r Lr. apply (serves3_safe r rt st Rt); [unfold Joint3; rewrite Eu; exact (conj S H)|split; [exact B|intros _; exact (uses_weaker _ _ _ Lb Ua)]|exact (serves3_late _ _ _ Lr V)].
Qed.
