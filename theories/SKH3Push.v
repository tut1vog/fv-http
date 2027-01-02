(** * SK-Q7-T74 to T79: HTTP/3 connections on which the server pushes

    RFC 9114 §4.6: "Each server push is assigned a unique push ID by the
    server."  The push ID is said in one or more PUSH_PROMISE frames, on
    request streams, and once at the head of the push stream that carries
    the response (§6.2.2).  Unlike HTTP/2, where a promise reserves a
    stream and the promised request is named by that stream, here the
    request that a pushed response answers has a name of its own, and the
    streams that it is associated with are not a part of it.

    This is a candidate interface of SK.  Nothing of HF, HF-X, FS or SD
    is changed: the transport is [HFXH3End.CRun], as frozen.  The formal
    definitions are FS-VI-B's ([FSH3Push], [FSH3Push23]), which keep the
    names used here; once they are there the results are moved (E2-C).

    - [tx]: a transaction is the request of a client's stream, [TReq i],
      or a pushed request, [TPush p], by its push ID alone (Q1);
    - [QRun]: [TRMade3.WRun] where a response may be made for either, a
      frame on a push stream is a frame of a response, and the client may
      use any octet of a message that it has read for any transaction;
    - [reading]: four readings of when a pushed request is there for a
      response: its promise was said before the response was made
      ([RMake]), before the octet was sent ([RSend], the later reading of
      HTTP/2), before the octet was used ([RUse]), or had been read by the
      client before it used the octet ([RTold]);
    - [QAstray]: an octet is used for a transaction that its response was
      not made for, or that was not there in the sense of the reading.

    The results are in the sections below.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFXH3Free HFXH3End HFXBackH3 HXMade3 TRConn3 TRUnits3 TRMade3.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Transactions (T74) *)
Inductive tx := TReq (i : nat) | TPush (p : nat).
Lemma tx_dec (a b : tx) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
(** The two kinds never meet: a push ID is not a stream. *)
Theorem tx_apart i p : TReq i <> TPush p. Proof. discriminate. Qed.

(** ** What the server says of a push *)
Definition server_uni (s : nat) : bool := s mod 4 =? 3.
(** A push stream begins with its type, 0x01, and the push ID (§6.2.2).
    Both are variable-length integers; the second is written as a unit
    [UType p] too. *)
Definition header_of (l : list (bytes * unit3)) : option nat :=
  match l with (_, UType 1) :: (_, UType p) :: _ => Some p | _ => None end.
(** The transaction of what is on stream [s], by what is on it. *)
Definition stream_tx (l : list (bytes * unit3)) (s : nat) : option tx :=
  if on_request s then Some (TReq s) else if server_uni s then option_map TPush (header_of l) else None.
(** The server said a PUSH_PROMISE for [p] on stream [i], holding the
    fields [fs]; stream [i] is a parent of the push. *)
Definition Promise_said (c : list cev) (i p : nat) (fs : option (list field)) : Prop :=
  exists txt blk, In (CX (XSay AtServer i txt (UFrame (FPromise p blk)) fs)) c.
Definition PSaid (c : list cev) (p : nat) : Prop := exists i fs, Promise_said c i p fs.
Definition Parent (c : list cev) (p i : nat) : Prop := exists fs, Promise_said c i p fs.
(** The client has read a PUSH_PROMISE for [p]. *)
Definition Told3 (c : list cev) (p : nat) : Prop := exists i txt blk, In (CX (XRead AtClient i txt (UFrame (FPromise p blk)))) c.
(** Stream [s] is the push stream of [p]. *)
Definition Pushes (c : list cev) (s p : nat) : Prop := server_uni s = true /\ header_of (said AtServer s (xs c)) = Some p.

Lemma header_more l z p : header_of l = Some p -> header_of (l ++ z) = Some p.
Proof. destruct l as [|[a u] [|[b v] l]]; cbn; intros H; try discriminate H; destruct u as [n| | |]; try discriminate H; destruct n as [|[|n]]; try discriminate H; destruct v; try discriminate H; exact H. Qed.
Lemma psaid_more c c' p : PSaid c p -> PSaid (c ++ c') p.
Proof. intros (i & fs & txt & blk & I). exists i, fs, txt, blk. apply in_or_app. now left. Qed.
Lemma told_more c c' p : Told3 c p -> Told3 (c ++ c') p.
Proof. intros (i & txt & blk & I). exists i, txt, blk. apply in_or_app. now left. Qed.

(** ** Responses and uses *)
Inductive qev := QMake (src : option tx) | QPut (k : nat) (e : cev) | QConn (e : cev) | QTake (s pos : nat) (n : tx).
Definition qunder (t : list qev) : list cev := flat_map (fun e => match e with QPut _ e | QConn e => [e] | _ => [] end) t.
Definition qmakes (t : list qev) : list (option tx) := flat_map (fun e => match e with QMake src => [src] | _ => [] end) t.
(** A frame of a message that the server says on a request stream or on
    a stream of its own: on a push stream it is of the pushed response. *)
Definition qcarries (e : cev) : bool := match e with CX (XSay AtServer i _ u _) => (on_request i || server_uni i) && message_frame u | _ => false end.
Definition QNamed (src : option tx) : Prop := forall i, src = Some (TReq i) -> on_request i = true.
Inductive QRun : list qev -> ist -> Prop :=
| Q_here : QRun [] ist0
| Q_make t s src : QRun t s -> x_live s AtServer = true -> QNamed src -> QRun (t ++ [QMake src]) s
| Q_put t s k e s' : QRun t s -> CStep s e s' -> qcarries e = true -> k < len (qmakes t) -> QRun (t ++ [QPut k e]) s'
| Q_conn t s e s' : QRun t s -> CStep s e s' -> qcarries e = false -> QRun (t ++ [QConn e]) s'
| Q_take t s i p n : QRun t s -> x_live s AtClient = true -> In_message (heard AtClient i (xs (qunder t))) p -> QRun (t ++ [QTake i p n]) s.

Lemma qunder_app a b : qunder (a ++ b) = qunder a ++ qunder b. Proof. apply flat_map_app. Qed.
Lemma qmakes_app a b : qmakes (a ++ b) = qmakes a ++ qmakes b. Proof. apply flat_map_app. Qed.
Lemma qrun_last t e s' : QRun (t ++ [e]) s' -> exists s, QRun t s.
Proof.
  intros R. inversion R as [E|t0 s0 src R0 _ _ E|t0 s0 k e0 s1 R0 _ _ _ E|t0 s0 e0 s1 R0 _ _ E|t0 s0 i p n R0 _ _ E];
    [destruct t; discriminate E|..]; apply app_inj_tail in E as [-> _]; eauto.
Qed.
Lemma qrun_front b : forall a s, QRun (a ++ b) s -> exists s0, QRun a s0.
Proof.
  induction b as [|e b IH] using rev_ind; intros a s R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R.
  apply qrun_last in R as (s0 & R). exact (IH _ _ R).
Qed.
Theorem qrun_c t s : QRun t s -> CRun (qunder t) s.
Proof.
  induction 1 as [|t s src R IH|t s k e s' R IH S|t s e s' R IH S|t s i p n R IH]; rewrite ?qunder_app; cbn; rewrite ?app_nil_r; try constructor; auto; econstructor; eassumption.
Qed.
Lemma put_in_qrun t1 k e t2 s : QRun (t1 ++ QPut k e :: t2) s -> qcarries e = true /\ k < len (qmakes t1).
Proof.
  intros R. change (QPut k e :: t2) with ([QPut k e] ++ t2) in R. rewrite app_assoc in R. apply qrun_front in R as (s0 & R).
  inversion R as [E|t0 s1 src _ _ _ E|t0 s1 k' e' s2 _ _ C L E|t0 s1 e' s2 _ _ _ E|t0 s1 i p n _ _ _ E]; [destruct t1; discriminate E|..];
    apply app_inj_tail in E as [-> E]; try discriminate E. injection E as -> ->. auto.
Qed.
Lemma conn_in_qrun t1 e t2 s : QRun (t1 ++ QConn e :: t2) s -> qcarries e = false.
Proof.
  intros R. change (QConn e :: t2) with ([QConn e] ++ t2) in R. rewrite app_assoc in R. apply qrun_front in R as (s0 & R).
  inversion R as [E|t0 s1 src _ _ _ E|t0 s1 k' e' s2 _ _ C L E|t0 s1 e' s2 _ _ C E|t0 s1 i p n _ _ _ E]; [destruct t1; discriminate E|..];
    apply app_inj_tail in E as [-> E]; try discriminate E. injection E as ->. exact C.
Qed.
Lemma take_in_qrun t1 i p n t2 s : QRun (t1 ++ QTake i p n :: t2) s -> In_message (heard AtClient i (xs (qunder t1))) p.
Proof.
  intros R. change (QTake i p n :: t2) with ([QTake i p n] ++ t2) in R. rewrite app_assoc in R. apply qrun_front in R as (s0 & R).
  inversion R as [E|t0 s1 src _ _ _ E|t0 s1 k' e' s2 _ _ C L E|t0 s1 e' s2 _ _ C E|t0 s1 i' p' n' _ _ H E]; [destruct t1; discriminate E|..];
    apply app_inj_tail in E as [-> E]; try discriminate E. injection E as -> -> ->. exact H.
Qed.

(** *** Of which response an octet is, and when that was made *)
Definition QOctet_at (t : list qev) (s pos k : nat) (t1 : list qev) : Prop :=
  exists txt u fs t2, t = t1 ++ QPut k (CX (XSay AtServer s txt u fs)) :: t2 /\ at_octet s (qunder t1) <= pos < at_octet s (qunder t1) + len txt.
Definition QOctet (t : list qev) (s pos k : nat) : Prop := exists t1, QOctet_at t s pos k t1.
Definition QMade (t : list qev) (k : nat) (src : option tx) (t0 : list qev) : Prop := exists t3, t = t0 ++ QMake src :: t3 /\ len (qmakes t0) = k.
Definition QTake_at (t : list qev) (s pos : nat) (n : tx) (tu : list qev) : Prop := exists t3, t = tu ++ QTake s pos n :: t3.

Inductive reading := RMake | RSend | RUse | RTold.
(** The two readings that look at the use, not at the server. *)
Definition Late (r : reading) : bool := match r with RUse | RTold => true | _ => false end.
(** Request [n] is there: [tm] is what had happened when the response was
    made, [ts] when the octet was sent, [tu] when it was used. *)
Definition Stands3 (r : reading) (n : tx) (tm ts tu : list cev) : Prop :=
  match n with
  | TReq i => Begun i tm
  | TPush p => match r with RMake => PSaid tm p | RSend => PSaid ts p | RUse => PSaid tu p | RTold => Told3 tu p end
  end.
Definition QRight (r : reading) (t : list qev) (s pos k : nat) (n : tx) (tu : list qev) : Prop :=
  exists t0 t1, QMade t k (Some n) t0 /\ QOctet_at t s pos k t1 /\ Stands3 r n (qunder t0) (qunder t1) (qunder tu).
Definition QAstray (r : reading) (t : list qev) : Prop :=
  exists s pos n k tu, QTake_at t s pos n tu /\ QOctet t s pos k /\ ~ QRight r t s pos k n tu.

(** The readings, from the strictest: what is right in one is right in
    the next ([RTold] to [RUse] with [Sound3] below). *)
Lemma made_nth t k src t0 : QMade t k src t0 -> nth_error (qmakes t) k = Some src.
Proof.
  intros (t3 & -> & L). rewrite qmakes_app. cbn. rewrite nth_error_app2 by lia. now rewrite L, Nat.sub_diag.
Qed.
Lemma nth_made t k src : nth_error (qmakes t) k = Some src -> exists t0 t3, t = t0 ++ QMake src :: t3 /\ len (qmakes t0) = k.
Proof.
  revert k. induction t as [|e t IH]; intros k N; [destruct k; discriminate N|].
  destruct e as [src'|k' e'|e'|s' p' n']; cbn in N.
  - destruct k as [|k]; cbn in N.
    + injection N as ->. exists [], t. auto.
    + destruct (IH _ N) as (t0 & t3 & -> & L). exists (QMake src' :: t0), t3. split; [reflexivity|]. change (S (len (qmakes t0)) = S k). now rewrite L.
  - destruct (IH _ N) as (t0 & t3 & -> & L). exists (QPut k' e' :: t0), t3. split; [reflexivity|exact L].
  - destruct (IH _ N) as (t0 & t3 & -> & L). exists (QConn e' :: t0), t3. split; [reflexivity|exact L].
  - destruct (IH _ N) as (t0 & t3 & -> & L). exists (QTake s' p' n' :: t0), t3. split; [reflexivity|exact L].
Qed.
Lemma made_one3 t k src t0 src' t0' : QMade t k src t0 -> QMade t k src' t0' -> src = src' /\ t0 = t0'.
Proof.
  intros (a & E & L) (b & E' & L'). rewrite E in E'. apply app_eq_app in E' as (x & [[A B]|[A B]]);
    (destruct x as [|e x]; cbn in B; [rewrite app_nil_r in A; injection B as -> _; auto|injection B as <- _]); exfalso; subst; rewrite qmakes_app, length_app in *; cbn in *; lia.
Qed.
Lemma octets_say3 i txt u fs : octets (said AtServer i (xs [CX (XSay AtServer i txt u fs)])) = txt.
Proof. apply octets_say. Qed.
Lemma at_octet_put s a k txt u fs b : at_octet s (qunder (a ++ QPut k (CX (XSay AtServer s txt u fs)) :: b)) >= at_octet s (qunder a) + len txt.
Proof.
  rewrite qunder_app, at_octet_app. change (qunder (QPut k (CX (XSay AtServer s txt u fs)) :: b)) with ([CX (XSay AtServer s txt u fs)] ++ qunder b).
  rewrite at_octet_app. unfold at_octet at 2. rewrite octets_say. lia.
Qed.
Lemma octet_one3 t s pos k t1 k' t1' : QOctet_at t s pos k t1 -> QOctet_at t s pos k' t1' -> k = k' /\ t1 = t1'.
Proof.
  intros (txt & u & fs & b & E & L) (txt' & u' & fs' & b' & E' & L'). rewrite E in E'. apply app_eq_app in E' as (x & [[A B]|[A B]]);
    (destruct x as [|e x]; cbn in B; [rewrite app_nil_r in A; injection B as -> _ _ _; auto|injection B as <- _]); exfalso; subst.
  - pose proof (at_octet_put s t1' k' txt' u' fs' x). lia.
  - pose proof (at_octet_put s t1 k txt u fs x). lia.
Qed.
Theorem make_send t st s pos k n tu : QRun t st -> QRight RMake t s pos k n tu -> QRight RSend t s pos k n tu.
Proof.
  intros R (t0 & t1 & M & O & S). exists t0, t1. split; [exact M|]. split; [exact O|]. destruct n as [i|p]; [exact S|]. cbn in S |- *.
  destruct O as (txt & u & fs & t2 & E & _). pose proof E as E0. rewrite E in R. apply put_in_qrun in R as [_ L].
  destruct (nth_error (qmakes t1) k) as [src|] eqn:N; [|apply nth_error_None in N; lia]. destruct (nth_made _ _ _ N) as (a & b & Ea & La).
  assert (M' : QMade t k src a) by (exists (b ++ QPut k (CX (XSay AtServer s txt u fs)) :: t2); split; [rewrite E0, Ea, <- app_assoc; reflexivity|exact La]).
  destruct (made_one3 _ _ _ _ _ _ M M') as [_ <-]. rewrite Ea, qunder_app. now apply psaid_more.
Qed.

(** ** Candidate obligations of the protocol (FS)

    What FS-VI-B is to give of a conforming HTTP/3 connection with
    pushes.  Each is a MUST of RFC 9114, or what [FSH3Conf.conf_consistent]
    gives without pushes.  They are premises here, and listed in
    docs/sk-q7-t72.md as FS maintenance needs. *)
(** Every unit that is read is the one that was written, at every point
    (HF-X [same_units], with push streams and PUSH_PROMISE). *)
Definition Sound3 (c : list cev) : Prop := forall c1 c2, c = c1 ++ c2 -> forall w i, exists z, said (opposite w) i (xs c1) = heard w i (xs c1) ++ z.
(** A push stream says its type and push ID before any frame (§6.2.2). *)
Definition HeaderFirst (c : list cev) : Prop := forall c1 s txt u fs c2, c = c1 ++ CX (XSay AtServer s txt u fs) :: c2 -> server_uni s = true -> message_frame u = true -> header_of (said AtServer s (xs c1)) <> None.
(** A push ID is at the head of one push stream only (§6.2.2). *)
Definition OnceHeader (c : list cev) : Prop := forall s s' p, Pushes c s p -> Pushes c s' p -> s = s'.
(** The promises of one push ID hold the same fields (§4.6, §7.2.5). *)
Definition SameFields (c : list cev) : Prop := forall i i' p fs fs', Promise_said c i p fs -> Promise_said c i' p fs' -> fs = fs'.

Lemma sound_front a b : Sound3 (a ++ b) -> Sound3 a.
Proof. intros S c1 c2 E. apply (S c1 (c2 ++ b)). rewrite E, app_assoc. reflexivity. Qed.
Lemma header_first_front a b : HeaderFirst (a ++ b) -> HeaderFirst a.
Proof. intros H c1 s txt u fs c2 E. apply (H c1 s txt u fs (c2 ++ b)). rewrite E, <- app_assoc. reflexivity. Qed.
Lemma in_xs x c : In x (xs c) <-> In (CX x) c.
Proof.
  unfold xs. rewrite in_flat_map. split.
  - intros (e & I & J). destruct e as [y| |]; [|destruct J..]. destruct J as [<-|[]]. exact I.
  - intros I. exists (CX x). split; [exact I|now left].
Qed.
Lemma in_said3 w i x c : In x (said w i (xs c)) -> exists fs, In (CX (XSay w i (fst x) (snd x) fs)) c.
Proof.
  unfold said. rewrite in_flat_map. intros (e & I & J). destruct e as [w' i' txt u fs| | | | | | | |]; [|destruct J..].
  destruct (same_side w' w && (i' =? i)) eqn:E; [|destruct J]. destruct J as [<-|[]]. apply andb_true_iff in E as [E1 E2].
  apply same_side_iff in E1. apply Nat.eqb_eq in E2. subst. exists fs. now apply in_xs.
Qed.
Lemma read_heard3 w i txt u c : In (CX (XRead w i txt u)) c -> In (txt, u) (heard w i (xs c)).
Proof.
  intros I. apply in_xs in I. unfold heard. apply in_flat_map. exists (XRead w i txt u). split; [exact I|]. cbn. rewrite (proj2 (same_side_iff w w) eq_refl), Nat.eqb_refl. now left.
Qed.
(** What is read of a promise was said. *)
Theorem told_said c p : Sound3 c -> Told3 c p -> PSaid c p.
Proof.
  intros S (i & txt & blk & I). destruct (S c [] ltac:(now rewrite app_nil_r) AtClient i) as (z & E). apply read_heard3 in I.
  assert (J : In (txt, UFrame (FPromise p blk)) (said AtServer i (xs c))) by (cbn [opposite] in E; rewrite E; apply in_or_app; now left).
  destruct (in_said3 _ _ _ _ J) as (fs & K). exists i, fs, txt, blk. exact K.
Qed.
Lemma of_message_frame u : of_message u = message_frame u. Proof. destruct u as [| [] | |]; reflexivity. Qed.
(** What the server has read of a request, the client had begun. *)
Theorem heard_begun c i : Sound3 c -> Heard_of i c -> Begun i c.
Proof.
  intros S (x & I & M). destruct (S c [] ltac:(now rewrite app_nil_r) AtServer i) as (z & E). cbn [opposite] in E.
  exists x. split; [rewrite E; apply in_or_app; now left|now rewrite of_message_frame].
Qed.

(** ** What the two ends do (T79)

    The client: an octet is used for the transaction of the stream it came
    on, as the client has read that stream ([ByTx]); and an octet of a
    pushed response is used once a promise of its push ID has been read
    ([ToldFirst]).  Nothing is asked of what comes or is read before. *)
Definition ByTx (t : list qev) : Prop := forall s pos n tu, QTake_at t s pos n tu -> stream_tx (heard AtClient s (xs (qunder tu))) s = Some n.
Definition ToldFirst (t : list qev) : Prop := forall s pos p tu, QTake_at t s pos (TPush p) tu -> Told3 (qunder tu) p.
(** The server: a frame is of a response made for the transaction of its
    stream, as the server has written that stream ([OwnTx]); a response to
    a request of the client is made once something of that has been read
    ([TimelyReq]).  Both go by what has happened. *)
Definition OwnTx (t : list qev) : Prop := forall t1 k s txt u fs t2, t = t1 ++ QPut k (CX (XSay AtServer s txt u fs)) :: t2 -> nth_error (qmakes t1) k = Some (stream_tx (said AtServer s (xs (qunder t1))) s).
Definition TimelyReq (t : list qev) : Prop := forall t0 i t3, t = t0 ++ QMake (Some (TReq i)) :: t3 -> Heard_of i (qunder t0).
(** What the two strict readings ask more of the server: the promise said
    before the response is made, or before its octet is sent. *)
Definition PromiseMade (t : list qev) : Prop := forall t0 p t3, t = t0 ++ QMake (Some (TPush p)) :: t3 -> PSaid (qunder t0) p.
Definition PromiseSent (t : list qev) : Prop := forall t1 k s txt u fs t2 p, t = t1 ++ QPut k (CX (XSay AtServer s txt u fs)) :: t2 -> stream_tx (said AtServer s (xs (qunder t1))) s = Some (TPush p) -> PSaid (qunder t1) p.
(** What [RUse] asks: the promise said before the octet is used.  The
    client cannot see that; [ToldFirst] is what it can see, and gives it
    ([told_first_said]). *)
Definition SaidFirst (t : list qev) : Prop := forall s pos p tu, QTake_at t s pos (TPush p) tu -> PSaid (qunder tu) p.
Definition PushDuty (r : reading) (t : list qev) : Prop := match r with RMake => PromiseMade t | RSend => PromiseSent t | RUse => SaidFirst t | RTold => ToldFirst t end.

(** The transaction of a frame, as the server wrote its stream, is the one
    of the octet, as the client read it. *)
Lemma same_tx t st s pos n tu t1 k txt u fs t2 : QRun t st -> Sound3 (qunder t) -> HeaderFirst (qunder t) -> QTake_at t s pos n tu ->
  stream_tx (heard AtClient s (xs (qunder tu))) s = Some n -> t = t1 ++ QPut k (CX (XSay AtServer s txt u fs)) :: t2 -> stream_tx (said AtServer s (xs (qunder t1))) s = Some n.
Proof.
  intros R S H (t3 & Eu) B Ep. rewrite Ep in R. apply put_in_qrun in R as [C _].
  assert (Mu : message_frame u = true) by (cbn [qcarries] in C; apply andb_true_iff in C; tauto). clear C. rename Mu into C.
  unfold stream_tx in *. destruct (on_request s); [exact B|]. destruct (server_uni s) eqn:Us; [|discriminate B].
  destruct (header_of (heard AtClient s (xs (qunder tu)))) as [p|] eqn:Hh; [|discriminate B]. cbn in B.
  rewrite Ep, qunder_app in H. cbn [qunder flat_map app] in H. destruct (header_of (said AtServer s (xs (qunder t1)))) as [p1|] eqn:H1; [|destruct (H _ _ _ _ _ _ eq_refl Us C H1)].
  rewrite Eu, qunder_app in S. destruct (S _ _ eq_refl AtClient s) as (z & Es). cbn [opposite] in Es.
  assert (Hu : header_of (said AtServer s (xs (qunder tu))) = Some p) by (rewrite Es; exact (header_more _ _ _ Hh)).
  assert (F : qunder tu ++ qunder (QTake s pos n :: t3) = qunder t1 ++ qunder (QPut k (CX (XSay AtServer s txt u fs)) :: t2)) by (rewrite <- !qunder_app, <- Eu; exact (f_equal qunder Ep)).
  apply (f_equal (fun c => header_of (said AtServer s (xs c)))) in F. rewrite !xs_app, !said_app in F. rewrite (header_more _ _ _ Hu), (header_more _ _ _ H1) in F. rewrite <- F. exact B.
Qed.
Lemma run_sound t st : QRun t st -> Sound3 (qunder t) -> forall a b, t = a ++ b -> Sound3 (qunder a).
Proof. intros _ S a b ->. rewrite qunder_app in S. exact (sound_front _ _ S). Qed.
(** Every octet that is used is right, under each reading with its duty. *)
Theorem right_of r t st s pos n tu k t1 : QRun t st -> Sound3 (qunder t) -> HeaderFirst (qunder t) -> ByTx t -> OwnTx t -> TimelyReq t -> PushDuty r t ->
  QTake_at t s pos n tu -> QOctet_at t s pos k t1 -> QRight r t s pos k n tu.
Proof.
  intros R S H B O G D U Oc. pose proof Oc as (txt & u & fs & t2 & Ep & _). pose proof (same_tx _ _ _ _ _ _ _ _ _ _ _ _ R S H U (B _ _ _ _ U) Ep) as X.
  pose proof (O _ _ _ _ _ _ _ Ep) as N. rewrite X in N. destruct (nth_made _ _ _ N) as (a & b & Ea & La).
  assert (M : QMade t k (Some n) a) by (exists (b ++ QPut k (CX (XSay AtServer s txt u fs)) :: t2); split; [rewrite Ep, Ea, <- app_assoc; reflexivity|exact La]).
  exists a, t1. split; [exact M|]. split; [exact Oc|]. destruct M as (t3 & Em & _).
  destruct n as [i|p]; cbn [Stands3].
  - apply (heard_begun _ _ (run_sound _ _ R S _ _ Em)). exact (G _ _ _ Em).
  - destruct r; cbn in D.
    + exact (D _ _ _ Em).
    + exact (D _ _ _ _ _ _ _ _ Ep X).
    + exact (D _ _ _ _ U).
    + exact (D _ _ _ _ U).
Qed.
Lemma told_first_said t st : QRun t st -> Sound3 (qunder t) -> ToldFirst t -> SaidFirst t.
Proof. intros R S F s pos p tu U. pose proof U as (t3 & Eu). apply told_said; [exact (run_sound _ _ R S _ _ Eu)|exact (F _ _ _ _ U)]. Qed.
(** A client that reads the promise first does for both late readings. *)
Lemma told_duty r t st : Late r = true -> QRun t st -> Sound3 (qunder t) -> ToldFirst t -> PushDuty r t.
Proof. intros L R S F. destruct r; try discriminate L; cbn; [exact (told_first_said _ _ R S F)|exact F]. Qed.
Theorem push_right3 r t st : QRun t st -> Sound3 (qunder t) -> HeaderFirst (qunder t) -> ByTx t -> OwnTx t -> TimelyReq t -> PushDuty r t -> ~ QAstray r t.
Proof. intros R S H B O G D (s & pos & n & k & tu & U & (t1 & Oc) & N). exact (N (right_of _ _ _ _ _ _ _ _ _ R S H B O G D U Oc)). Qed.

(** *** A desync is not undone *)
Theorem qastray_stays r a b st : QRun (a ++ b) st -> QAstray r a -> QAstray r (a ++ b).
Proof.
  intros R (s & pos & n & k & tu & (t3 & Eu) & (t1 & Oc) & N). exists s, pos, n, k, tu. split; [exists (t3 ++ b); rewrite Eu, <- app_assoc; reflexivity|].
  destruct Oc as (txt & u & fs & t2 & Ep & L).
  assert (Oc' : QOctet_at (a ++ b) s pos k t1) by (exists txt, u, fs, (t2 ++ b); split; [rewrite Ep, <- app_assoc; reflexivity|exact L]).
  split; [exists t1; exact Oc'|]. intros (t0' & t1' & M & O & St). apply N.
  destruct (octet_one3 _ _ _ _ _ _ _ O Oc') as [_ ->].
  pose proof R as R0. rewrite Ep, <- app_assoc in R0. apply put_in_qrun in R0 as [_ Lk].
  destruct (nth_error (qmakes t1) k) as [src|] eqn:Nk; [|apply nth_error_None in Nk; lia]. destruct (nth_made _ _ _ Nk) as (c & d & Ec & Lc).
  assert (M' : QMade (a ++ b) k src c) by (exists (d ++ QPut k (CX (XSay AtServer s txt u fs)) :: t2 ++ b); split; [rewrite Ep, Ec, <- !app_assoc; reflexivity|exact Lc]).
  destruct (made_one3 _ _ _ _ _ _ M M') as [<- <-]. exists t0', t1. split; [|split; [exists txt, u, fs, t2; auto|exact St]].
  exists (d ++ QPut k (CX (XSay AtServer s txt u fs)) :: t2). split; [rewrite Ep, Ec, <- app_assoc; reflexivity|exact Lc].
Qed.
(** On every beginning of the execution. *)
Theorem push_safe3 r t st : QRun t st -> Sound3 (qunder t) -> HeaderFirst (qunder t) -> ByTx t -> OwnTx t -> TimelyReq t -> PushDuty r t ->
  forall x y, t = x ++ y -> ~ QAstray r x.
Proof. intros R S H B O G D x y -> A. exact (push_right3 _ _ _ R S H B O G D (qastray_stays _ _ _ _ R A)). Qed.

(** *** Which duty is needed where (Q3) *)
Definition Early_req (t : list qev) : Prop := exists s pos k tu t0, QTake_at t s pos (TReq s) tu /\ QOctet t s pos k /\ QMade t k (Some (TReq s)) t0 /\ ~ Begun s (qunder t0).
Definition Unpromised (r : reading) (t : list qev) : Prop := exists s pos p k tu, QTake_at t s pos (TPush p) tu /\ QOctet t s pos k /\ ~ Stands3 r (TPush p) [] [] (qunder tu).
Lemma late_blind r p a b a' b' c : Late r = true -> Stands3 r (TPush p) a b c <-> Stands3 r (TPush p) a' b' c.
Proof. destruct r; cbn; try discriminate; tauto. Qed.
(** With the two ends going by the stream, a desync is exactly a response
    to a request of the client made before it began it, or a pushed
    response used before its promise.  When a pushed response was made is
    in neither. *)
Theorem timing_exactly3 r t st : Late r = true -> QRun t st -> Sound3 (qunder t) -> HeaderFirst (qunder t) -> ByTx t -> OwnTx t ->
  (QAstray r t <-> Early_req t \/ Unpromised r t).
Proof.
  intros Lr R S H B O. split.
  - intros (s & pos & n & k & tu & U & (t1 & Oc) & N). pose proof Oc as (txt & u & fs & t2 & Ep & _). pose proof (B _ _ _ _ U) as Bs.
    pose proof (same_tx _ _ _ _ _ _ _ _ _ _ _ _ R S H U Bs Ep) as X. pose proof (O _ _ _ _ _ _ _ Ep) as Nk. rewrite X in Nk. destruct (nth_made _ _ _ Nk) as (a & b & Ea & La).
    assert (M : QMade t k (Some n) a) by (exists (b ++ QPut k (CX (XSay AtServer s txt u fs)) :: t2); split; [rewrite Ep, Ea, <- app_assoc; reflexivity|exact La]).
    destruct n as [i|p].
    + left. assert (Ei : i = s) by (unfold stream_tx in Bs; destruct (on_request s); [now injection Bs|destruct (server_uni s); [destruct (header_of _); discriminate|discriminate]]). subst i.
      exists s, pos, k, tu, a. split; [exact U|]. split; [exists t1; exact Oc|]. split; [exact M|]. intros Bg. apply N. exists a, t1. auto.
    + right. exists s, pos, p, k, tu. split; [exact U|]. split; [exists t1; exact Oc|]. intros St. apply N. exists a, t1. split; [exact M|]. split; [exact Oc|]. exact (proj1 (late_blind _ _ _ _ _ _ _ Lr) St).
  - intros [(s & pos & k & tu & t0 & U & Oc & M & N)|(s & pos & p & k & tu & U & Oc & N)].
    + exists s, pos, (TReq s), k, tu. split; [exact U|]. split; [exact Oc|]. intros (t0' & t1 & M' & _ & St). destruct (made_one3 _ _ _ _ _ _ M M') as [_ <-]. exact (N St).
    + exists s, pos, (TPush p), k, tu. split; [exact U|]. split; [exact Oc|]. intros (t0' & t1 & _ & _ & St). exact (N (proj1 (late_blind _ _ _ _ _ _ _ Lr) St)).
Qed.
(** Of a client that reads the promise first, the time at which a pushed
    response is made asks nothing. *)
Theorem push_untimed3 r t st : Late r = true -> QRun t st -> Sound3 (qunder t) -> HeaderFirst (qunder t) -> ByTx t -> OwnTx t -> ToldFirst t -> (QAstray r t <-> Early_req t).
Proof.
  intros Lr R S H B O F. rewrite (timing_exactly3 _ _ _ Lr R S H B O). split; [|tauto]. intros [E|(s & pos & p & k & tu & U & _ & N)]; [exact E|]. exfalso. apply N.
  pose proof (F _ _ _ _ U) as T. destruct r; try discriminate Lr; cbn; [|exact T]. destruct U as (t3 & Eu). apply told_said; [exact (run_sound _ _ R S _ _ Eu)|exact T].
Qed.

(** ** Identity of a push (T74, T75) *)
(** A transaction has one stream: of a request its own, of a push the one
    push stream with its push ID. *)
Theorem tx_stream c s s' n : OnceHeader c -> stream_tx (said AtServer s (xs c)) s = Some n -> stream_tx (said AtServer s' (xs c)) s' = Some n -> s = s'.
Proof.
  intros Oh. unfold stream_tx. destruct (on_request s) eqn:Rs, (on_request s') eqn:Rs'.
  - intros E E'. rewrite <- E' in E. now injection E.
  - intros E E'. injection E as <-. destruct (server_uni s'); [destruct (header_of (said AtServer s' (xs c))); discriminate E'|discriminate E'].
  - intros E E'. injection E' as <-. destruct (server_uni s); [destruct (header_of (said AtServer s (xs c))); discriminate E|discriminate E].
  - destruct (server_uni s) eqn:Us, (server_uni s') eqn:Us'; try discriminate. destruct (header_of (said AtServer s (xs c))) as [p|] eqn:Hs, (header_of (said AtServer s' (xs c))) as [p'|] eqn:Hs'; try discriminate.
    intros E E'. rewrite <- E' in E. injection E as ->. exact (Oh _ _ _ (conj Us Hs) (conj Us' Hs')).
Qed.
(** The pushed request of [p]: the fields of a promise of [p].  With
    [SameFields] it does not depend on which promise, so on no parent. *)
Definition Preq (c : list cev) (p : nat) (fs : option (list field)) : Prop := exists i, Promise_said c i p fs.
Theorem preq_one c p fs fs' : SameFields c -> Preq c p fs -> Preq c p fs' -> fs = fs'.
Proof. intros Sf (i & A) (i' & B). exact (Sf _ _ _ _ _ A B). Qed.
(** What a reading asks of a push is of its push ID alone: two histories
    with the same promised and read push IDs and the same begun requests
    leave every transaction there in both or in neither, whatever the
    parents of the promises are, and however many. *)
Theorem stands_blind r n (a b c a' b' c' : list cev) :
  (forall i, Begun i a <-> Begun i a') -> (forall p, PSaid a p <-> PSaid a' p) -> (forall p, PSaid b p <-> PSaid b' p) -> (forall p, PSaid c p <-> PSaid c' p) -> (forall p, Told3 c p <-> Told3 c' p) ->
  (Stands3 r n a b c <-> Stands3 r n a' b' c').
Proof. intros A Pa Pb Pc Tc. destruct n; [apply A|]. destruct r; cbn; auto. Qed.

(** ** Without pushes (T78) *)
(** A registered HTTP/3 execution ([TRMade3.WRun]) is one here. *)
Definition emb_src (src : option nat) : option tx := option_map TReq src.
Definition emb1 (e : wev) : qev := match e with WOf (MMake src) => QMake (emb_src src) | WOf (MPut k e) => QPut k e | WOf (MConn e) => QConn e | WTake i p n => QTake i p (TReq n) end.
Definition emb (t : list wev) : list qev := map emb1 t.
Lemma emb_app a b : emb (a ++ b) = emb a ++ emb b. Proof. apply map_app. Qed.
Lemma qunder_emb t : qunder (emb t) = under (inner t).
Proof.
  induction t as [|e t IH]; [reflexivity|]. change (emb (e :: t)) with ([emb1 e] ++ emb t). change (e :: t) with ([e] ++ t).
  rewrite qunder_app, inner_app, under_app, IH. destruct e as [[src|k e|e]|i p n]; reflexivity.
Qed.
Lemma qmakes_emb t : qmakes (emb t) = map emb_src (makes (inner t)).
Proof.
  induction t as [|e t IH]; [reflexivity|]. change (emb (e :: t)) with ([emb1 e] ++ emb t). change (e :: t) with ([e] ++ t).
  rewrite qmakes_app, inner_app, makes_app, map_app, IH. destruct e as [[src|k e|e]|i p n]; reflexivity.
Qed.
(** No frame of a message on a stream that is not a request stream: no
    push stream.  Without pushes the verdict does not need it; only the
    execution does. *)
Definition Pushless3 (c : list cev) : Prop := forall c1 s txt u fs c2, c = c1 ++ CX (XSay AtServer s txt u fs) :: c2 -> message_frame u = true -> on_request s = true.
Lemma mrun_det m s1 s2 : MRun m s1 -> MRun m s2 -> s1 = s2.
Proof. intros A B. exact (xrun_det _ _ _ (crun_x _ _ (under_run _ _ A)) (crun_x _ _ (under_run _ _ B))). Qed.
Lemma carries_q e : carries e = true -> qcarries e = true.
Proof. destruct e as [[w i txt u fs| | | | | | | |]| |]; try discriminate. destruct w; [discriminate|]. cbn. rewrite andb_true_iff. intros [A B]. now rewrite A, B. Qed.
Theorem old_run3 t s : WRun t s -> Pushless3 (conn t) -> QRun (emb t) s.
Proof.
  induction 1 as [|t s e s' W IH M|t s i p n W IH L _ _ Im _]; intros P; [constructor| |].
  - assert (Pt : Pushless3 (conn t)) by (intros c1 s0 txt u fs c2 E; apply (P c1 s0 txt u fs (c2 ++ conn [WOf e])); unfold conn in *; rewrite inner_app, under_app, E, <- app_assoc; reflexivity).
    specialize (IH Pt). rewrite emb_app. cbn [emb map].
    inversion M as [E|t0 s0 src M0 Lv Nm E|t0 s0 k x s1 M0 C Ca Lk E|t0 s0 x s1 M0 C Ca E]; [destruct (inner t); discriminate E|..];
      apply app_inj_tail in E as [E0 <-]; subst t0; pose proof (mrun_det _ _ _ M0 (wrun_m _ _ W)) as ->; cbn [emb1].
    + constructor; [exact IH|exact Lv|]. intros i Ei. destruct src as [j|]; [|discriminate Ei]. injection Ei as <-. exact (Nm _ eq_refl).
    + econstructor; [exact IH|exact C|exact (carries_q _ Ca)|]. rewrite qmakes_emb, length_map. exact Lk.
    + econstructor; [exact IH|exact C|]. destruct x as [[w i txt u fs| | | | | | | |]| |]; try reflexivity. destruct w; [reflexivity|]. cbn [carries qcarries] in Ca |- *.
      destruct (message_frame u) eqn:Mu; [|now rewrite !andb_false_r]. exfalso.
      assert (Ri : on_request i = true) by (apply (P (conn t) i txt u fs []); [unfold conn; rewrite inner_app, under_app; reflexivity|exact Mu]). rewrite Ri in Ca. discriminate Ca.
  - rewrite emb_app. cbn [emb map emb1]. replace (conn (t ++ [WTake i p n])) with (conn t) in P by (unfold conn; rewrite inner_app; cbn; now rewrite app_nil_r). constructor; [apply IH; exact P|exact L|]. rewrite qunder_emb. destruct Im as (v & txt & u & w & E & Mu & Lp). exists v, txt, u, w. auto.
Qed.
Lemma map_split {A B} (f : A -> B) l : forall a x b, map f l = a ++ x :: b -> exists a0 x0 b0, l = a0 ++ x0 :: b0 /\ map f a0 = a /\ f x0 = x /\ map f b0 = b.
Proof.
  induction l as [|y l IH]; intros a x b E; [destruct a; discriminate E|]. destruct a as [|z a]; cbn in E; injection E as E1 E2.
  - exists [], y, l. auto.
  - destruct (IH _ _ _ E2) as (a0 & x0 & b0 & -> & <- & <- & <-). exists (y :: a0), x0, b0. cbn. rewrite E1. auto.
Qed.
Lemma inner_split t : forall m1 x m2, inner t = m1 ++ x :: m2 -> exists t1 t2, t = t1 ++ WOf x :: t2 /\ inner t1 = m1.
Proof.
  induction t as [|e t IH]; intros m1 x m2 E; [destruct m1; discriminate E|]. destruct e as [y|i p n]; cbn in E.
  - destruct m1 as [|z m1]; cbn in E; injection E as E1 E2.
    + subst y. exists [], t. auto.
    + destruct (IH _ _ _ E2) as (t1 & t2 & -> & <-). exists (WOf y :: t1), t2. cbn. now rewrite E1.
  - destruct (IH _ _ _ E) as (t1 & t2 & -> & <-). exists (WTake i p n :: t1), t2. auto.
Qed.
Lemma lift_made t k src m0 : Made (inner t) k src m0 -> exists t0, QMade (emb t) k (emb_src src) t0 /\ qunder t0 = under m0.
Proof.
  intros (m3 & E & L). destruct (inner_split _ _ _ _ E) as (t1 & t2 & -> & <-). exists (emb t1). split; [|apply qunder_emb].
  exists (emb t2). rewrite emb_app. split; [reflexivity|]. rewrite qmakes_emb, length_map. exact L.
Qed.
(** Without pushes the verdict is [TRMade3.Astray], under every reading.
    That one starts a request at [Begun]; the verdict of SD 2.2 is
    [FSJoinGap.Astray_open], which starts it at [Opened], so this is not
    the whole verdict of SD 2.2 (SK-Q7-F27, docs/sk-q7-t72.md). *)
Theorem old_verdict3 r t : QAstray r (emb t) <-> Astray t.
Proof.
  split.
  - intros (s & pos & n & k & tu & (t3 & Eu) & (t1 & txt & u & fs & t2 & Ep & L) & N).
    destruct (map_split _ _ _ _ _ Eu) as (a0 & x0 & b0 & Et & _ & Ex & _). destruct x0 as [[src|k' e|e]|i p n0]; cbn in Ex; try discriminate Ex. injection Ex as -> -> <-.
    destruct (map_split _ _ _ _ _ Ep) as (a1 & y0 & b1 & Et' & Ea1 & Ey & _). destruct y0 as [[src|k' e|e]|i p n1]; cbn in Ey; try discriminate Ey. injection Ey as -> ->.
    exists s, pos, n0, k. split; [rewrite Et; apply in_or_app; right; now left|]. split.
    + exists (inner a1), txt, u, fs, (inner b1). split; [rewrite Et', inner_app; reflexivity|]. rewrite <- qunder_emb. unfold emb. rewrite Ea1. exact L.
    + intros (m0 & M & Bg). apply N. destruct (lift_made _ _ _ _ M) as (t0 & M' & Eq). exists t0, t1. split; [exact M'|]. split; [exists txt, u, fs, t2; auto|]. cbn. rewrite Eq. exact Bg.
  - intros (i & p & n & k & T & (m1 & txt & u & fs & m2 & Em & L) & N). apply in_split in T as (a & b & Et).
    destruct (inner_split _ _ _ _ Em) as (t1 & t2 & Et1 & Ei). exists i, p, (TReq n), k, (emb a). split; [exists (emb b); rewrite Et, emb_app; reflexivity|]. split.
    + exists (emb t1), txt, u, fs, (emb t2). split; [rewrite Et1, emb_app; reflexivity|]. rewrite qunder_emb, Ei. exact L.
    + intros (t0 & t1' & M & _ & Bg). apply N. pose proof (made_nth _ _ _ _ M) as Nk. rewrite qmakes_emb, nth_error_map in Nk.
      destruct (nth_error (makes (inner t)) k) as [src|] eqn:E; [|discriminate Nk]. injection Nk as Es. destruct src as [j|]; [|discriminate Es]. injection Es as ->.
      destruct (made_at _ _ _ E) as (m0 & m3 & Em0 & Lm). assert (M0 : Made (inner t) k (Some n) m0) by (exists m3; auto).
      destruct (lift_made _ _ _ _ M0) as (t0' & M' & Eq). destruct (made_one3 _ _ _ _ _ _ M M') as [_ <-]. exists m0. split; [exact M0|]. cbn in Bg. rewrite <- Eq. exact Bg.
Qed.
(** So on the old domain the execution and the verdict are as they were. *)
Theorem old_same3 r t s : WRun t s -> Pushless3 (conn t) -> QRun (emb t) s /\ (QAstray r (emb t) <-> Astray t).
Proof. intros W P. exact (conj (old_run3 _ _ W P) (old_verdict3 _ _)). Qed.
