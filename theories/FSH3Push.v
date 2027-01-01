(** * FS-VI-B, FS108 and FS112 (file FSH3Push): an HTTP/3 connection with
      pushes, whose requests are of two kinds

    Over HTTP/2 a promised request is named by the stream that its response
    comes on.  Over HTTP/3 three numbers are apart (RFC 9114 §4.6): the
    request stream that carries a PUSH_PROMISE, the Push ID in it, and the
    push stream that the response comes on, whose first two units are the
    stream type 1 and the Push ID.  One Push ID may be promised on more than
    one request stream, and that is one promise made again: "the same push
    ID" is for "the same server push".

    - [tx]: the request that a response is for: [TReq i], which the client
      begins on stream [i], or [TPush p], which the promises of Push ID [p]
      give.  The streams that carry the promises are no part of it;
    - [Promised_on p i c], [Push_lane c q p]: what ties a Push ID to a
      request stream and to a push stream.  They are relations of the
      connection, and give no request of their own;
    - [QRun]: an execution.  The transport is [HFXH3End.CRun] as it was.
      Next to its events are the acts of [HXMade3] and [TRMade3]: a response
      is made for a [tx] or for none ([QMake]), a frame of a message on a
      request stream or a stream of the server's is of one response
      ([QPut]), the client uses an octet for a [tx] ([QTake]).  A field
      section of a PUSH_PROMISE that is decoded is marked so ([QDecode]):
      it is no part of a message.  The client may use an octet for a Push
      ID of which it has read no promise: that this is so or is not has to
      be asked, and cannot be if there is no such execution.

    When a promised request is there, for a response to be of it, can be
    read in several ways ([when]):
    - [RMake]: a promise is written before the response is made;
    - [RSend]: before the octet is written.  Over HTTP/2 this is the later
      reading, which SD 2.3 has as its candidate;
    - [RUse]: before the client uses the octet;
    - [RTold]: and by then the client has read one.

    [side23 r]: the facts and the deeds of the candidate in each: those of
    SD 2.2 ([FSH3Side]), where a push stream is one more stream that a
    response comes on, and each Push ID that is promised has one more line,
    where its request stands once, however often it is promised.  The core
    ([TRCommon.Core]) and the desync ([TRUnits.Desync_u]) are as they were.

    - [astray23], [desync23]: the desync is that of the messages of the
      connection, or [AstrayQ]: an octet used for a request that its
      response was not made for, or for one that was not there;
    - [fair23], [exact23]: the core holds exactly where there is none, of
      any two ends;
    - [grows23], [lawful23]: what is there stays, and the whole is what
      [TRLink] asks of a connection, in each of the four readings, so the
      relay theorems hold as they are ([FSH3Push23]).  In [RUse] and
      [RTold] an octet of a push stream whose promise is not there, and
      which was not used, has no source yet: [g_came] leaves it out, so an
      intermediary that hands it on is not in the executions of a relay.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith ZifyNat.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXBackH3 HFXH3End HXMade3 TRCommon TRGate TRDesync TRBreach TRUnits TRUnits3 TRSpots TRConn3 TRDesyncThree TRExact3 TRBreach3 TRMade3 TRRelay TRDesyncPair TRSides TRLink TRPrefix TRLinks FSJoinGap FSH3Side.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** FS108: the two kinds of request *)
Inductive tx := TReq (i : nat) | TPush (p : nat).
Lemma tx_dec (x y : tx) : {x = y} + {x <> y}. Proof. decide equality; apply Nat.eq_dec. Qed.
(** The streams a response of the server's may come on: a request stream, or
    a unidirectional one of its own. *)
Definition own_uni (i : nat) : bool := i mod 4 =? 3.
Definition reply_lane (i : nat) : bool := on_request i || own_uni i.
Definition Promised_on (q i : nat) (c : list cev) : Prop := exists txt blk fs, In (CX (XSay AtServer i txt (UFrame (FPromise q blk)) fs)) c.
Definition Promised (q : nat) (c : list cev) : Prop := exists i, Promised_on q i c.
Definition Told_on (q i : nat) (c : list cev) : Prop := exists txt blk, In (CX (XRead AtClient i txt (UFrame (FPromise q blk)))) c.
Definition Told (q : nat) (c : list cev) : Prop := exists i, Told_on q i c.
(** A push stream: its type, then its Push ID, then frames.  Both are
    integers of the same form, and both are written here as [UType]. *)
Definition Heads (q : nat) (l : list (bytes * unit3)) : Prop := exists a b r, l = (a, UType 1) :: (b, UType q) :: r.
Definition Push_lane (c : list cev) (i q : nat) : Prop := own_uni i = true /\ Heads q (said AtServer i (xs c)).
Definition Push_seen (c : list cev) (i q : nat) : Prop := own_uni i = true /\ Heads q (heard AtClient i (xs c)).
Theorem one_push_id c i q q' : Push_lane c i q -> Push_lane c i q' -> q = q'.
Proof. intros [_ (a & b & r & E)] [_ (a' & b' & r' & E')]. rewrite E in E'. now injection E'. Qed.
Lemma heads_more q l r : Heads q l -> Heads q (l ++ r).
Proof. intros (a & b & v & ->). now exists a, b, (v ++ r). Qed.
Theorem push_lane_stays c c' i q : Push_lane c i q -> Push_lane (c ++ c') i q.
Proof. intros [U H]. split; [exact U|]. rewrite xs_app, said_app. now apply heads_more. Qed.

Definition promise_of (q : nat) (e : cev) : bool := match e with CX (XSay AtServer _ _ (UFrame (FPromise q' _)) _) => q' =? q | _ => false end.
Definition told_of (q : nat) (e : cev) : bool := match e with CX (XRead AtClient _ _ (UFrame (FPromise q' _))) => q' =? q | _ => false end.
Lemma promised_is q c : Promised q c <-> existsb (promise_of q) c = true.
Proof.
  rewrite existsb_exists. split; [intros (i & txt & blk & fs & I); eexists; split; [exact I|apply Nat.eqb_refl]|]. intros (e & I & B).
  destruct e as [[w i txt u fs|w i m|w i txt u|w op j|w i|w i|w i|w y|w]|w i|w i]; try discriminate B. destruct w; [discriminate B|]. destruct u as [ty|f|x|f]; try discriminate B. destruct f; try discriminate B. apply Nat.eqb_eq in B as ->. now exists i, txt, block, fs.
Qed.
Lemma told_is q c : Told q c <-> existsb (told_of q) c = true.
Proof.
  rewrite existsb_exists. split; [intros (i & txt & blk & I); eexists; split; [exact I|apply Nat.eqb_refl]|]. intros (e & I & B).
  destruct e as [[w i txt u fs|w i m|w i txt u|w op j|w i|w i|w i|w y|w]|w i|w i]; try discriminate B. destruct w; [|discriminate B]. destruct u as [ty|f|x|f]; try discriminate B. destruct f; try discriminate B. apply Nat.eqb_eq in B as ->. now exists i, txt, block.
Qed.
Lemma promised_dec q c : Promised q c \/ ~ Promised q c.
Proof. rewrite promised_is. destruct (existsb _ c); auto. Qed.
Lemma told_dec q c : Told q c \/ ~ Told q c.
Proof. rewrite told_is. destruct (existsb _ c); auto. Qed.
Lemma promised_stays q c c' : Promised q c -> Promised q (c ++ c').
Proof. rewrite !promised_is, existsb_app. now intros ->. Qed.
Lemma told_stays q c c' : Told q c -> Told q (c ++ c').
Proof. rewrite !told_is, existsb_app. now intros ->. Qed.

(** ** The execution *)
Inductive qev := QMake (src : option tx) | QPut (k : nat) (e : cev) | QConn (e : cev) | QDecode (j : nat) (op : operation) | QTake (i p : nat) (n : tx).
Definition conn (t : list qev) : list cev := flat_map (fun e => match e with QPut _ e | QConn e => [e] | QDecode j op => [CX (XDec AtClient op j)] | _ => [] end) t.
Definition makes (t : list qev) : list (option tx) := flat_map (fun e => match e with QMake src => [src] | _ => [] end) t.
Definition carriesq (e : cev) : bool := match e with CX (XSay AtServer i _ u _) => reply_lane i && message_frame u | _ => false end.
Definition NamedQ (src : option tx) : Prop := forall i, src = Some (TReq i) -> on_request i = true.
(** What the client can name: a request it has begun, or a Push ID. *)
Definition Nameable (c : list cev) (n : tx) : Prop := match n with TReq i => is_req i /\ Begun i c | TPush _ => True end.
Inductive QRun : list qev -> ist -> Prop :=
| QR_here : QRun [] ist0
| QR_make t s src : QRun t s -> x_live s AtServer = true -> NamedQ src -> QRun (t ++ [QMake src]) s
| QR_put t s k e s' : QRun t s -> CStep s e s' -> carriesq e = true -> k < len (makes t) -> QRun (t ++ [QPut k e]) s'
| QR_conn t s e s' : QRun t s -> CStep s e s' -> carriesq e = false -> QRun (t ++ [QConn e]) s'
| QR_decode t s j op : QRun t s -> x_live s AtClient = true -> QRun (t ++ [QDecode j op]) s
| QR_take t s i p n : QRun t s -> x_live s AtClient = true -> reply_lane i = true -> In_message (heard AtClient i (xs (conn t))) p -> Nameable (conn t) n -> QRun (t ++ [QTake i p n]) s.
Lemma conn_app a b : conn (a ++ b) = conn a ++ conn b. Proof. apply flat_map_app. Qed.
Lemma makes_app a b : makes (a ++ b) = makes a ++ makes b. Proof. apply flat_map_app. Qed.
Theorem qrun_c t s : QRun t s -> CRun (conn t) s.
Proof.
  induction 1 as [|t s src R IH _ _|t s k e s' R IH S _ _|t s e s' R IH S _|t s j op R IH L|t s i p n R IH _ _ _ _]; [constructor|..]; rewrite conn_app; cbn [conn flat_map app]; rewrite ?app_nil_r; try exact IH; try exact (CR_step _ _ _ _ IH S).
  refine (CR_step _ _ _ _ IH _). constructor. now constructor.
Qed.
Theorem qrun_front a b s : QRun (a ++ b) s -> exists s0, QRun a s0.
Proof.
  revert s. induction b as [|e b IH] using rev_ind; intros s R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R.
  remember ((a ++ b) ++ [e]) as l eqn:El. destruct R as [|t s' src R _ _|t s' k e' s'' R _ _ _|t s' e' s'' R _ _|t s' j op R _|t s' i p n R _ _ _ _];
    [destruct (a ++ b); discriminate El|idtac..]; apply app_inj_tail in El as [El _]; subst t; exact (IH _ R).
Qed.

(** Of which response an octet of stream [i] is, and when that was made. *)
Definition Octet (t : list qev) (i p k : nat) : Prop := exists a txt u fs b, t = a ++ QPut k (CX (XSay AtServer i txt u fs)) :: b /\ at_octet i (conn a) <= p < at_octet i (conn a) + len txt.
Definition Made (t : list qev) (k : nat) (src : option tx) (t0 : list qev) : Prop := exists b, t = t0 ++ QMake src :: b /\ len (makes t0) = k.
Definition Takes (t : list qev) (i p : nat) (n : tx) : Prop := In (QTake i p n) t.

(** ** When a promised request is there *)
Inductive when := RMake | RSend | RUse | RTold.
Definition Known (r : when) (q : nat) (c : list cev) : Prop := match r with RTold => Promised q c /\ Told q c | _ => Promised q c end.
Definition Holds (i p : nat) (a : list qev) (e : qev) : Prop := exists k txt u fs, e = QPut k (CX (XSay AtServer i txt u fs)) /\ at_octet i (conn a) <= p < at_octet i (conn a) + len txt.
(** It was not, at the time that the reading looks at. *)
Definition Late (r : when) (t : list qev) (i p q : nat) (t0 : list qev) : Prop := match r with
  | RMake => ~ Promised q (conn t0)
  | RSend => exists a e b, t = a ++ e :: b /\ Holds i p a e /\ ~ Promised q (conn a)
  | RUse | RTold => exists a e b, t = a ++ e :: b /\ (exists n, e = QTake i p n) /\ ~ Known r q (conn a) end.
Definition Ready (r : when) (t : list qev) (i p : nat) (x : tx) (t0 : list qev) : Prop := match x with
  | TReq j => Opened j (conn t0) | TPush q => Known r q (conn t) /\ ~ Late r t i p q t0 end.
Definition Missing (r : when) (t : list qev) (i p : nat) (x : tx) (t0 : list qev) : Prop := match x with
  | TReq j => ~ Opened j (conn t0) | TPush q => Late r t i p q t0 end.
Definition RightQ (r : when) (t : list qev) (i p k : nat) (n : tx) : Prop := exists t0, Made t k (Some n) t0 /\ Ready r t i p n t0.
Definition AstrayQ (r : when) (t : list qev) : Prop := exists i p n k, Takes t i p n /\ Octet t i p k /\ ~ RightQ r t i p k n.

Lemma split_dec {A} (P : list A -> A -> Prop) (D : forall a e, P a e \/ ~ P a e) l : (exists a e b, l = a ++ e :: b /\ P a e) \/ ~ exists a e b, l = a ++ e :: b /\ P a e.
Proof.
  induction l as [|e l IH] using rev_ind; [right; intros (a & e & b & E & _); destruct a; discriminate E|]. destruct IH as [(a & x & b & -> & H)|N]; [left; exists a, x, (b ++ [e]); rewrite <- app_assoc; auto|].
  destruct (D l e) as [H|N']; [left; exists l, e, []; auto|right]. intros (a & x & b & E & H). destruct b as [|y b _] using rev_ind; [apply app_inj_tail in E as [-> ->]; auto|]. change (x :: b ++ [y]) with ((x :: b) ++ [y]) in E. rewrite app_assoc in E. apply app_inj_tail in E as [-> _]. apply N. now exists a, x, b.
Qed.
Lemma known_dec r q c : Known r q c \/ ~ Known r q c.
Proof. destruct (promised_dec q c), (told_dec q c), r; cbn; tauto. Qed.
Lemma known_stays r q c c' : Known r q c -> Known r q (c ++ c').
Proof. destruct r; cbn; intros H; first [now apply promised_stays|destruct H; auto using promised_stays, told_stays]. Qed.
Lemma holds_dec i p a e : Holds i p a e \/ ~ Holds i p a e.
Proof.
  destruct e as [src|k [[w i' txt u fs|w i' m|w i' txt u|w op j|w i'|w i'|w i'|w y|w]|w i'|w i']|e|j op|i' p' n]; try (right; intros (? & ? & ? & ? & E & _); discriminate E). destruct w; [right; intros (? & ? & ? & ? & E & _); discriminate E|].
  destruct (Nat.eq_dec i' i) as [->|N]; [|right; intros (? & ? & ? & ? & E & _); injection E; congruence]. destruct (le_lt_dec (at_octet i (conn a)) p), (le_lt_dec (at_octet i (conn a) + len txt) p); try (right; intros (k' & t' & u' & f' & E & L); injection E as <- <- <- <-; lia).
  left. exists k, txt, u, fs. split; [reflexivity|lia].
Qed.
Lemma late_dec r t i p q t0 : Late r t i p q t0 \/ ~ Late r t i p q t0.
Proof.
  destruct r; cbn.
  - destruct (promised_dec q (conn t0)); tauto.
  - apply (split_dec (fun a e => Holds i p a e /\ ~ Promised q (conn a))). intros a e. destruct (holds_dec i p a e), (promised_dec q (conn a)); tauto.
  - apply (split_dec (fun a e => (exists n, e = QTake i p n) /\ ~ Known RUse q (conn a))). intros a e. assert (D : (exists n, e = QTake i p n) \/ ~ exists n, e = QTake i p n) by (destruct e as [| | | |i' p' n]; try (right; intros (? & E); discriminate E); destruct (Nat.eq_dec i' i) as [->|], (Nat.eq_dec p' p) as [->|]; try (right; intros (? & E); injection E; congruence); left; now exists n).
    destruct D, (known_dec RUse q (conn a)); tauto.
  - apply (split_dec (fun a e => (exists n, e = QTake i p n) /\ ~ Known RTold q (conn a))). intros a e. assert (D : (exists n, e = QTake i p n) \/ ~ exists n, e = QTake i p n) by (destruct e as [| | | |i' p' n]; try (right; intros (? & E); discriminate E); destruct (Nat.eq_dec i' i) as [->|], (Nat.eq_dec p' p) as [->|]; try (right; intros (? & E); injection E; congruence); left; now exists n).
    destruct D, (known_dec RTold q (conn a)); tauto.
Qed.
Lemma ready_dec r t i p x t0 : Ready r t i p x t0 \/ ~ Ready r t i p x t0.
Proof. destruct x as [j|q]; cbn; [apply opened_dec|]. destruct (known_dec r q (conn t)), (late_dec r t i p q t0); tauto. Qed.
Lemma ready_missing r t i p x t0 : Ready r t i p x t0 -> ~ Missing r t i p x t0.
Proof. destruct x; cbn; tauto. Qed.

(** ** The same connection with its streams renamed
    The facts of [FSH3Side] are of request streams, whose numbers are the
    multiples of 4.  Here each stream that a response may come on has such a
    number: request stream [4k] is [12k], the server's stream [4k+3] is
    [12k+4].  The promised request of Push ID [p] has the number [12p+8],
    which is of no stream. *)
Definition xl (i : nat) : nat := match i mod 4 with 0 => 3 * i | 3 => 12 * (i / 4) + 4 | _ => i end.
Definition code (x : tx) : nat := match x with TReq i => xl i | TPush p => 12 * p + 8 end.
Local Ltac arith := PreOmega.zify; PreOmega.Z.to_euclidean_division_equations; lia.
Lemma xl_cases i : (i mod 4 = 0 /\ xl i = 3 * i) \/ (i mod 4 = 3 /\ xl i = 12 * (i / 4) + 4) \/ (i mod 4 <> 0 /\ i mod 4 <> 3 /\ xl i = i).
Proof. unfold xl. destruct (i mod 4) as [|[|[|[|n]]]] eqn:E; auto 6; right; right; repeat split; lia. Qed.
Lemma xl_inj i j : xl i = xl j -> i = j.
Proof. intros E. destruct (xl_cases i) as [[A H]|[[A H]|(A & A' & H)]], (xl_cases j) as [[B K]|[[B K]|(B & B' & K)]]; rewrite H, K in E; clear H K; arith. Qed.
Lemma xl_eqb i j : (xl i =? xl j) = (i =? j).
Proof. destruct (Nat.eqb_spec i j) as [->|N]; [apply Nat.eqb_refl|]. apply Nat.eqb_neq. intros E. exact (N (xl_inj _ _ E)). Qed.
Lemma xl_req i : on_request (xl i) = reply_lane i.
Proof. unfold reply_lane, on_request, own_uni. destruct (xl_cases i) as [[A H]|[[A H]|(A & A' & H)]]; rewrite H; destruct (Nat.eqb_spec (i mod 4) 0), (Nat.eqb_spec (i mod 4) 3); try lia; cbn [orb]; first [apply Nat.eqb_eq|apply Nat.eqb_neq]; clear H; arith. Qed.
Lemma reply_req i : reply_lane i = true -> is_req (xl i).
Proof. rewrite <- xl_req. apply Nat.eqb_eq. Qed.
Lemma req_reply i : is_req i -> reply_lane i = true.
Proof. intros H. unfold reply_lane, on_request. rewrite (proj2 (Nat.eqb_eq _ _) H). reflexivity. Qed.
Lemma code_inj x y : code x = code y -> x = y.
Proof.
  assert (N : forall i q, xl i <> 12 * q + 8) by (intros i q E; destruct (xl_cases i) as [[A H]|[[A H]|(A & A' & H)]]; rewrite H in E; clear H; arith).
  destruct x as [i|q], y as [j|q']; cbn [code]; intros E; [f_equal; now apply xl_inj|now destruct (N i q')|now destruct (N j q)|f_equal; lia].
Qed.

Definition xop (op : operation) : operation := match op with
  | Begin s => Begin (SectionData (xl (stream s)) (ric s) (base s) (lines s)) | Deliver s fs f => Deliver (SectionData (xl (stream s)) (ric s) (base s) (lines s)) fs f
  | Abandon id f => Abandon (xl id) f | _ => op end.
Definition hx (e : xev) : xev := match e with
  | XSay w i txt u fs => XSay w (xl i) txt u fs | XArrive w i m => XArrive w (xl i) m | XRead w i txt u => XRead w (xl i) txt u | XDec w op j => XDec w (xop op) j
  | XFin w i => XFin w (xl i) | XReset w i => XReset w (xl i) | XStop w i => XStop w (xl i) | _ => e end.
Definition hc (e : cev) : cev := match e with CX e => CX (hx e) | CEnd w i => CEnd w (xl i) | CDone w i => CDone w (xl i) end.
(** The acts of [HXMade3], on the renamed connection.  A promise that is
    decoded, and what is used, have none. *)
Definition lanes (t : list qev) : list mev := flat_map (fun e => match e with QMake src => [MMake (option_map code src)] | QPut k e => [MPut k (hc e)] | QConn e => [MConn (hc e)] | _ => [] end) t.
Definition wc (t : list qev) : list cev := under (lanes t).
Lemma lanes_app a b : lanes (a ++ b) = lanes a ++ lanes b. Proof. apply flat_map_app. Qed.
Lemma wc_app a b : wc (a ++ b) = wc a ++ wc b. Proof. unfold wc. now rewrite lanes_app, under_app. Qed.
Lemma lanes_makes t : HXMade3.makes (lanes t) = map (option_map code) (makes t).
Proof. induction t as [|e t IH]; [reflexivity|]. destruct e; cbn [lanes HXMade3.makes makes flat_map map app]; try exact IH. f_equal. exact IH. Qed.

Lemma said_cons w i e l : said w i (e :: l) = said w i [e] ++ said w i l. Proof. change (e :: l) with ([e] ++ l). apply said_app. Qed.
Lemma heard_cons w i e l : heard w i (e :: l) = heard w i [e] ++ heard w i l. Proof. change (e :: l) with ([e] ++ l). apply heard_app. Qed.
Lemma said_hx w i e : said w (xl i) [hx e] = said w i [e].
Proof. destruct e; cbn; rewrite ?xl_eqb; reflexivity. Qed.
Lemma heard_hx w i e : heard w (xl i) [hx e] = heard w i [e].
Proof. destruct e; cbn; rewrite ?xl_eqb; reflexivity. Qed.
Lemma xs_cons e c : xs (e :: c) = xs [e] ++ xs c. Proof. change (e :: c) with ([e] ++ c). apply xs_app. Qed.
Theorem said_wc w i t : said w (xl i) (xs (wc t)) = said w i (xs (conn t)).
Proof.
  induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite wc_app, conn_app, !xs_app, !said_app, IH. f_equal.
  destruct e as [src|k [e|v j|v j]|[e|v j|v j]|j op|j p n]; try reflexivity; exact (said_hx w i e).
Qed.
Theorem heard_wc w i t : heard w (xl i) (xs (wc t)) = heard w i (xs (conn t)).
Proof.
  induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite wc_app, conn_app, !xs_app, !heard_app, IH. f_equal.
  destruct e as [src|k [e|v j|v j]|[e|v j|v j]|j op|j p n]; try reflexivity; exact (heard_hx w i e).
Qed.
Lemma octet_wc i t : at_octet (xl i) (wc t) = at_octet i (conn t).
Proof. unfold at_octet. now rewrite said_wc. Qed.
Lemma opened_wc i t : Opened (xl i) (wc t) <-> Opened i (conn t).
Proof. unfold Opened. now rewrite said_wc. Qed.

Record Alike (s s' : ist) : Prop := { al_txt : forall w i, x_txt s' w (xl i) = x_txt s w i; al_come : forall w i, x_come s' w (xl i) = x_come s w i; al_took : forall w i, x_took s' w (xl i) = x_took s w i;
  al_fin : forall w i, x_fin s' w (xl i) = x_fin s w i; al_reset : forall w i, x_reset s' w (xl i) = x_reset s w i; al_stop : forall w i, x_stop s' w (xl i) = x_stop s w i; al_live : forall w, x_live s' w = x_live s w }.
Lemma at_lane_xl {A} (f g : HFH3Control.side -> nat -> A) w i x : (forall v j, g v (xl j) = f v j) -> forall v j, at_lane g w (xl i) x v (xl j) = at_lane f w i x v j.
Proof. intros H v j. unfold at_lane. rewrite xl_eqb. destruct (same_side v w && (j =? i)); [reflexivity|apply H]. Qed.
Lemma step_alike s e s1 s2 : CStep s e s1 -> Alike s s2 -> exists s3, CStep s2 (hc e) s3 /\ Alike s1 s3.
Proof.
  intros S [T C K F R P L]. destruct S as [e s1 S|w i Lv St Fi Al|w i Lv].
  - destruct S; (eexists; split; [cbn [hc hx]; constructor; econstructor; rewrite ?T, ?C, ?K, ?F, ?R, ?P, ?L; assumption|]);
      constructor; cbn [x_txt x_come x_took x_fin x_reset x_stop x_live]; try assumption; try (rewrite ?T, ?C, ?K; now apply at_lane_xl); intros v; unfold at_side; now rewrite ?L.
  - exists s2. split; [constructor; rewrite ?T, ?K, ?F, ?P, ?L; assumption|now constructor].
  - exists s2. split; [constructor; now rewrite L|now constructor].
Qed.
Lemma carries_hc e : carries (hc e) = carriesq e.
Proof. destruct e as [[[] i txt u fs| | | | | | | |]| |]; try reflexivity. change (on_request (xl i) && message_frame u = reply_lane i && message_frame u). now rewrite xl_req. Qed.
Lemma code_named src : NamedQ src -> Named (option_map code src).
Proof.
  intros N j E. destruct src as [[i|q]|]; [|injection E as <-; cbn [code]; unfold on_request; apply Nat.eqb_eq; arith|discriminate E].
  injection E as <-. cbn [code]. rewrite xl_req. unfold reply_lane. now rewrite (N i eq_refl).
Qed.
Theorem lanes_run t s : QRun t s -> exists s', MRun (lanes t) s' /\ Alike s s'.
Proof.
  induction 1 as [|t s src R IH L N|t s k e s' R IH S C L|t s e s' R IH S C|t s j op R IH L|t s i p n R IH _ _ _ _]; [exists ist0; split; constructor; reflexivity|..]; destruct IH as (s2 & M & A); rewrite lanes_app; cbn [lanes flat_map app]; rewrite ?app_nil_r.
  - exists s2. split; [|exact A]. constructor; [exact M|now rewrite (al_live _ _ A)|now apply code_named].
  - destruct (step_alike _ _ _ _ S A) as (s3 & S' & A'). exists s3. split; [|exact A']. refine (MR_put _ _ _ _ _ M S' _ _); [now rewrite carries_hc|now rewrite lanes_makes, length_map].
  - destruct (step_alike _ _ _ _ S A) as (s3 & S' & A'). exists s3. split; [|exact A']. refine (MR_conn _ _ _ _ M S' _). now rewrite carries_hc.
  - eauto. - eauto.
Qed.
Definition lw (t : list qev) : list wev := map WOf (lanes t).
Lemma lw_inner t : inner (lw t) = lanes t.
Proof. unfold lw. induction (lanes t) as [|e l IH]; [reflexivity|exact (f_equal (cons e) IH)]. Qed.
Lemma lw_conn t : TRMade3.conn (lw t) = wc t.
Proof. unfold TRMade3.conn. now rewrite lw_inner. Qed.
Theorem lw_run t s : QRun t s -> exists s', WRun (lw t) s' /\ MRun (lanes t) s' /\ CRun (wc t) s' /\ Alike s s'.
Proof. intros R. destruct (lanes_run _ _ R) as (s' & M & A). exists s'. split; [exact (proj1 (mrun_w _ _ M))|]. split; [exact M|]. split; [exact (under_run _ _ M)|exact A]. Qed.

(** *** Octets and responses *)
Lemma lanes_split t : forall m1 x m2, lanes t = m1 ++ x :: m2 -> exists a e b, t = a ++ e :: b /\ lanes a = m1 /\ lanes [e] = [x].
Proof.
  induction t as [|e t IH]; intros m1 x m2 E; [destruct m1; discriminate E|]. assert (D : lanes [e] = [] \/ exists y, lanes [e] = [y]) by (destruct e; cbn; eauto).
  change (e :: t) with ([e] ++ t) in E. rewrite lanes_app in E. destruct D as [D|(y & D)]; rewrite D in E; cbn [app] in E.
  - destruct (IH _ _ _ E) as (a & e' & b & -> & L & X). exists (e :: a), e', b. split; [reflexivity|]. split; [|exact X]. change (e :: a) with ([e] ++ a). now rewrite lanes_app, D, L.
  - destruct m1 as [|y' m1]; injection E as -> E; [exists [], e, t; auto|]. destruct (IH _ _ _ E) as (a & e' & b & -> & L & X). exists (e :: a), e', b. split; [reflexivity|]. split; [|exact X]. change (e :: a) with ([e] ++ a). now rewrite lanes_app, D, L.
Qed.
Lemma octet_lane t i p k : Octet t i p k <-> TRMade3.Octet (lanes t) (xl i) p k.
Proof.
  split.
  - intros (a & txt & u & fs & b & -> & L). exists (lanes a), txt, u, fs, (lanes b). split; [now rewrite lanes_app|]. fold (wc a). now rewrite octet_wc.
  - intros (m1 & txt & u & fs & m2 & E & L). apply lanes_split in E as (a & e & b & -> & <- & X). fold (wc a) in L. rewrite octet_wc in L.
    destruct e as [src|k' [[w i' txt' u' fs'| | | | | | | |]|? ?|? ?]|e|j op|i' p' n]; try discriminate X. injection X as -> -> E -> -> ->. apply xl_inj in E as ->. exists a, txt, u, fs, b. auto.
Qed.
Lemma octet_one t i p k k' : Octet t i p k -> Octet t i p k' -> k = k'.
Proof. rewrite !octet_lane. apply TRMade3.octet_one. Qed.
Lemma made_one t k src t0 src' t0' : Made t k src t0 -> Made t k src' t0' -> src = src' /\ t0 = t0'.
Proof.
  intros (a & E & L) (b & E' & L'). rewrite E in E'. apply app_eq_app in E' as (x & [[A B]|[A B]]); (destruct x as [|e x]; cbn in B; [rewrite app_nil_r in A; injection B as -> _; auto|injection B as <- _]; exfalso; subst; rewrite makes_app, length_app in *; cbn in *; lia).
Qed.
Lemma made_nth t : forall k src, nth_error (makes t) k = Some src -> exists t0, Made t k src t0.
Proof.
  induction t as [|e t IH] using rev_ind; intros k src N; [destruct k; discriminate N|]. rewrite makes_app in N. destruct (lt_dec k (len (makes t))) as [L|L].
  - rewrite nth_error_app1 in N by exact L. destruct (IH _ _ N) as (t0 & b & -> & E). exists t0, (b ++ [e]). split; [now rewrite <- app_assoc|exact E].
  - rewrite nth_error_app2 in N by lia. destruct e; cbn in N; try (destruct (k - len (makes t)); discriminate N). destruct (k - len (makes t)) as [|[|m]] eqn:Q; try discriminate N. injection N as <-. exists t, []. split; [reflexivity|lia].
Qed.
Lemma put_known t s a k e b : QRun t s -> t = a ++ QPut k e :: b -> k < len (makes a) /\ carriesq e = true.
Proof.
  intros R ->. change (QPut k e :: b) with ([QPut k e] ++ b) in R. rewrite app_assoc in R. destruct (qrun_front _ _ _ R) as (s0 & R0). remember (a ++ [QPut k e]) as l eqn:El.
  destruct R0; [destruct a; discriminate El|idtac..]; apply app_inj_tail in El as [-> El]; try discriminate El. injection El as -> ->. auto.
Qed.
Lemma octet_made t s i p k : QRun t s -> Octet t i p k -> exists src t0, Made t k src t0.
Proof.
  intros R (a & txt & u & fs & b & E & _). destruct (put_known _ _ _ _ _ _ R E) as [L _]. destruct (nth_error (makes a) k) as [src|] eqn:N; [|apply nth_error_None in N; lia].
  destruct (made_nth _ _ _ N) as (t0 & c & -> & K). exists src, t0. eexists. rewrite E, <- app_assoc. split; [reflexivity|exact K].
Qed.
(** A response is made before any frame of it is written. *)
Lemma made_before t s i p k src t0 a e b : QRun t s -> t = a ++ e :: b -> Holds i p a e -> Octet t i p k -> Made t k src t0 -> exists c, a = t0 ++ QMake src :: c.
Proof.
  intros R E (k' & txt & u & fs & -> & L) O (c & E' & K). assert (O' : Octet t i p k') by (exists a, txt, u, fs, b; auto). rewrite (octet_one _ _ _ _ _ O' O) in E. destruct (put_known _ _ _ _ _ _ R E) as [Lk _].
  rewrite E in E'. apply app_eq_app in E' as (y & [[A B]|[A B]]).
  - destruct y as [|z y]; [rewrite app_nil_r in A; subst; lia|]. injection B as <- _. now exists y.
  - subst t0. rewrite makes_app, length_app in K. lia.
Qed.
Lemma named_q t s k j t0 : QRun t s -> Made t k (Some (TReq j)) t0 -> is_req j.
Proof.
  intros R (b & -> & _). change (QMake (Some (TReq j)) :: b) with ([QMake (Some (TReq j))] ++ b) in R. rewrite app_assoc in R. destruct (qrun_front _ _ _ R) as (s0 & R0). remember (t0 ++ [QMake (Some (TReq j))]) as l eqn:El.
  destruct R0; [destruct t0; discriminate El|idtac..]; apply app_inj_tail in El as [-> El]; try discriminate El. injection El as ->. exact (proj1 (Nat.eqb_eq _ _) (H0 _ eq_refl)).
Qed.
Lemma takes_at t s i p n : QRun t s -> Takes t i p n -> exists a b, t = a ++ QTake i p n :: b /\ reply_lane i = true /\ In_message (heard AtClient i (xs (conn a))) p /\ Nameable (conn a) n.
Proof.
  intros R T. apply in_split in T as (a & b & ->). exists a, b. split; [reflexivity|]. change (QTake i p n :: b) with ([QTake i p n] ++ b) in R. rewrite app_assoc in R. destruct (qrun_front _ _ _ R) as (s0 & R0).
  remember (a ++ [QTake i p n]) as l eqn:El. destruct R0; [destruct a; discriminate El|idtac..]; apply app_inj_tail in El as [-> El]; try discriminate El. injection El as -> -> ->. auto.
Qed.
Lemma heard_more l c c' i p : l = c ++ c' -> In_message (heard AtClient i (xs c)) p -> In_message (heard AtClient i (xs l)) p.
Proof. intros -> H. rewrite xs_app, heard_app. apply in_message_app; [exact (in_message_low _ _ H)|exact H]. Qed.
Lemma takes_heard t s i p n : QRun t s -> Takes t i p n -> is_req (xl i) /\ In_message (heard AtClient (xl i) (xs (wc t))) p.
Proof. intros R T. destruct (takes_at _ _ _ _ _ R T) as (a & b & -> & L & I & _). split; [now apply reply_req|]. rewrite heard_wc. refine (heard_more _ _ _ _ _ _ I). apply conn_app. Qed.
Lemma heard_put t s i p : QRun t s -> ~ D_unsourced (Took3 (wc t)) (Unsent3 (wc t)) -> reply_lane i = true -> In_message (heard AtClient i (xs (conn t))) p -> exists k, Octet t i p k.
Proof.
  intros R Nu L I. destruct (lw_run _ _ R) as (s' & W & M & C & _). rewrite <- heard_wc in I. apply reply_req in L. assert (Q : exists k, TRMade3.Octet (lanes t) (xl i) p k); [|destruct Q as (k & Q); exists k; now apply octet_lane].
  apply (octet_there _ _ _ _ M L). apply in_message_dec. destruct (in_message 0 _ p) eqn:Q; [reflexivity|]. destruct Nu.
  assert (Tk : Took3 (wc t) (xl i, false) p (xl i)) by (split; [exact L|]; split; [reflexivity|exact I]). exists (xl i, false), p, (xl i). split; [exact Tk|]. split; [exact (took_written _ _ _ _ _ C Tk)|]. rewrite in_message_dec. cbn [snd fst wr]. fold (wc t) in Q. rewrite Q. discriminate.
Qed.

(** ** FS112: the facts and the deeds of the candidate *)
Local Abbreviation lineq := (line3 + nat)%type.
Definition spot (x : tx) : lineq * nat := match x with TReq j => (inl (xl j, true), 0) | TPush q => (inr q, 0) end.
Inductive wireq (t : list qev) : @fact nat lineq -> Prop :=
| V_old f : Re inl (wire3o (wc t)) f -> wireq t f
| V_promise q : Promised q (conn t) -> wireq t (Says (Claim (Some (code (TPush q))) (inr q) 0 1 TRCommon.Whole true)).
Inductive askq (t : list qev) : deed lineq -> Prop :=
| B_old d : asks3o (wc t) d -> askq t (up_deed (X := nat) d)
| B_ask q : Promised q (conn t) -> askq t (Asked (inr q, 0) (code (TPush q))).
Definition ForQ (r : when) (t : list qev) (i p : nat) (l : lineq * nat) : Prop := exists x k t0, Octet t i p k /\ Made t k (Some x) t0 /\ Ready r t i p x t0 /\ l = spot x.
Definition NoneQ (r : when) (t : list qev) (i p : nat) : Prop := exists k src t0, Octet t i p k /\ Made t k src t0 /\ forall x, src = Some x -> Missing r t i p x t0.
Definition side23 (r : when) (t : list qev) : side lineq nat :=
  Side _ _ (wireq t) (askq t) (fun i p n => exists x, Takes t i p x /\ n = code x) (ForQ r t) (NoneQ r t) (Took_up (X := nat) (Took3 (wc t))) (Unsent_up (X := nat) (Unsent3 (wc t))).

(** When something is used, it is for one or for none. *)
Lemma used_ready r t s i p n x t0 : QRun t s -> Takes t i p n -> ~ Missing r t i p x t0 -> (exists k, Octet t i p k /\ Made t k (Some x) t0) -> Ready r t i p x t0.
Proof.
  intros R T N (k & O & M). destruct x as [j|q]; cbn in *; [destruct (opened_dec j (conn t0)); tauto|]. split; [|exact N]. destruct (takes_at _ _ _ _ _ R T) as (a & b & E & _).
  assert (Up : forall a b, t = a ++ b -> forall r, Known r q (conn a) -> Known r q (conn t)) by (intros a0 b0 -> r0 K; rewrite conn_app; now apply known_stays). destruct r; cbn [Late] in N.
  - destruct (promised_dec q (conn t0)) as [P|P]; [|tauto]. destruct M as (c & E' & _). exact (Up _ _ E' RMake P).
  - destruct O as (a' & txt & u & fs & b' & E' & L). destruct (promised_dec q (conn a')) as [P|P]; [exact (Up _ _ E' RSend P)|]. destruct N. exists a', (QPut k (CX (XSay AtServer i txt u fs))), b'. split; [exact E'|]. split; [exists k, txt, u, fs; auto|exact P].
  - destruct (known_dec RUse q (conn a)) as [K|K]; [exact (Up _ _ E RUse K)|]. destruct N. exists a, (QTake i p n), b. eauto.
  - destruct (known_dec RTold q (conn a)) as [K|K]; [exact (Up _ _ E RTold K)|]. destruct N. exists a, (QTake i p n), b. eauto.
Qed.
Lemma missing_dec r t i p x t0 : Missing r t i p x t0 \/ ~ Missing r t i p x t0.
Proof. destruct x; cbn; [destruct (opened_dec i0 (conn t0)); tauto|apply late_dec]. Qed.
Lemma cause_q r t s i p n k : QRun t s -> Takes t i p n -> Octet t i p k -> (exists x, ForQ r t i p (spot x) /\ RightQ r t i p k x) \/ NoneQ r t i p.
Proof.
  intros R T O. destruct (octet_made _ _ _ _ _ R O) as ([x|] & t0 & M); [|right; exists k, None, t0; split; [exact O|]; split; [exact M|discriminate]].
  destruct (missing_dec r t i p x t0) as [Z|Z]; [right; exists k, (Some x), t0; split; [exact O|]; split; [exact M|]; now intros y [= <-]|left].
  pose proof (used_ready _ _ _ _ _ _ _ _ R T Z ltac:(eauto)) as Rd. exists x. split; [exists x, k, t0; auto|exists t0; auto].
Qed.
Lemma wc_hello c : match hello c with Claim (Some n) l _ _ _ _ => n = fst l | _ => False end. Proof. reflexivity. Qed.
Lemma askq_old t q j : askq t (Asked (inl (fst q), snd q) j) <-> asks3o (wc t) (Asked q j).
Proof.
  split; [|intros H; exact (B_old _ _ H)]. intros H. inversion H as [d D E|]; subst. destruct d; try discriminate E. injection E as E1 E2 <-. destruct q, q0. cbn in E1, E2. subst. exact D.
Qed.
Lemma askq_is t l n : askq t (Asked l n) <-> (exists j, l = (inl (j, true), 0) /\ n = j /\ is_req j /\ Opened j (wc t)) \/ exists q, l = (inr q, 0) /\ n = code (TPush q) /\ Promised q (conn t).
Proof.
  split.
  - intros H. inversion H as [d D E|q P]; subst; [left|right; now exists q]. destruct d as [| | |q m| | | | | |]; try discriminate E. injection E as <- <-. apply asks3o_is in D as (-> & Rq & O). now exists m.
  - intros [(j & -> & -> & Rq & O)|(q & -> & -> & P)]; [|now constructor]. apply (B_old t (Asked ((j, true), 0) j)). now constructor.
Qed.
Lemma wireq_says t c : wireq t (Says c) -> (exists d, c = re_claim inl d /\ wire3o (wc t) (Says d)) \/ exists q, c = Claim (Some (code (TPush q))) (inr q) 0 1 TRCommon.Whole true /\ Promised q (conn t).
Proof. intros H. inversion H as [f F|q P]; subst; [left; now apply re_says_ in F|right; now exists q]. Qed.
Lemma wire3o_who t s d x : CRun (wc t) s -> wire3o (wc t) (Says d) -> c_who d = Some x -> x = fst (c_line d).
Proof. intros C H W. inversion H as [f B|j Rq O]; subst; [exact (who_line _ _ C _ _ B W)|]. cbn in *. now injection W. Qed.

Section One.
Variables (r : when) (t : list qev) (s : ist).
Hypothesis R : QRun t s.
Theorem astray23 : Stray_on (side23 r t) <-> AstrayQ r t.
Proof.
  split.
  - intros (i & p & n & (x & T & ->) & [(k & src & t0 & O & M & Z)|(l & j & (y & k & t0 & O & M & Rd & ->) & A & N)]); exists i, p, x, k; (split; [exact T|]; split; [exact O|]); intros (t1 & M' & Rx); destruct (made_one _ _ _ _ _ _ M M') as [E <-].
    + exact (ready_missing _ _ _ _ _ _ Rx (Z _ E)).
    + injection E as ->. apply N. cbn [side23 s_deeds] in A. apply askq_is in A as [(j' & E & -> & _ & _)|(q & E & -> & _)]; destruct x as [h|h]; cbn [spot] in E; try discriminate E; injection E as <-; reflexivity.
  - intros (i & p & n & k & T & O & N). exists i, p, (code n). split; [now exists n|]. destruct (cause_q r _ _ _ _ _ _ R T O) as [(x & F & Rx)|F]; [right|now left].
    exists (spot x), (code x). split; [exact F|]. split; [|intros E; apply code_inj in E as ->; exact (N Rx)].
    destruct F as (x' & k' & t0 & O' & M & Rd & E). assert (x' = x) as -> by (destruct x, x'; cbn in E; try discriminate E; injection E as E; [f_equal; symmetry; now apply xl_inj|now subst]).
    cbn [side23 s_deeds]. apply askq_is. destruct x as [j|q]; cbn [spot code] in *; [left; exists (xl j)|right; exists q]; repeat split; auto.
    + exact (reply_req _ (req_reply _ (named_q _ _ _ _ _ R M))).
    + apply opened_wc. destruct M as (b & -> & _). rewrite conn_app. now apply opened_stays.
    + destruct Rd as [K _]. destruct r; cbn in K; tauto.
Qed.
Lemma twice i p k n n' : Octet t i p k -> Takes t i p n -> Takes t i p n' -> n <> n' -> AstrayQ r t.
Proof.
  intros O T T' N. destruct (octet_made _ _ _ _ _ R O) as (src & t0 & M). assert (D : src = Some n \/ src <> Some n) by (destruct src as [x|]; [destruct (tx_dec x n); [left; congruence|right; congruence]|right; discriminate]).
  destruct D as [->|D]; [exists i, p, n', k|exists i, p, n, k]; (split; [assumption|]; split; [exact O|]); intros (t1 & M1 & _); destruct (made_one _ _ _ _ _ _ M M1) as [E _]; congruence.
Qed.
Lemma askq_plain d : askq t d -> plain d.
Proof. intros [e H|q P]; [|exact I]. pose proof (plain3o _ _ H) as Q. destruct e; exact Q. Qed.
Lemma askq_got l a z v : askq t (Got l a z v) -> exists l0, l = inl l0 /\ asks3o (wc t) (Got l0 a z v).
Proof. intros H. inversion H as [d D Q|]; subst. destruct d; try discriminate Q. injection Q as <- <- <- <-. eauto. Qed.
Lemma askq_put l a z e : askq t (Put l a z e) -> exists l0, l = inl l0 /\ asks3o (wc t) (Put l0 a z e).
Proof. intros H. inversion H as [d D Q|]; subst. destruct d; try discriminate Q. injection Q as <- <- <- <-. eauto. Qed.
Lemma askq_then b m x : askq t (Then_ b m x) -> exists m0, m = (inl (fst m0), snd m0) /\ asks3o (wc t) (Then_ b m0 x).
Proof. intros H. inversion H as [d D Q|]; subst. destruct d; try discriminate Q. injection Q as <- <- <-. eauto. Qed.
Theorem askq_desync : Desync (askq t) <-> Desync (asks3o (wc t)).
Proof.
  rewrite (wire_only _ askq_plain), (wire_only _ (plain3o (wc t))). split; intros [D|(m & x & y & A & B & N)]; [left|right|left|right].
  - destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; apply askq_got in G as (l0 & -> & G); apply askq_put in O as (l1 & E & O); injection E as <-;
      [exact (DM_inside _ _ _ _ _ _ _ _ O G M)|exact (DM_across _ _ _ _ _ _ _ _ O G M1 M2)|exact (DM_short _ _ _ _ _ _ O G M)|exact (DM_long _ _ _ _ _ _ O G M)|exact (DM_cut _ _ _ _ _ O G M)].
  - apply askq_then in A as ([l a] & -> & A). apply askq_then in B as ([l' a'] & Q & B). cbn in Q. injection Q as <- <-. now exists (l, a), x, y.
  - destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; apply B_old in O, G; cbn in O, G;
      [exact (DM_inside _ _ _ _ _ _ _ _ O G M)|exact (DM_across _ _ _ _ _ _ _ _ O G M1 M2)|exact (DM_short _ _ _ _ _ _ O G M)|exact (DM_long _ _ _ _ _ _ O G M)|exact (DM_cut _ _ _ _ _ O G M)].
  - exists (inl (fst m), snd m), x, y. split; [exact (B_old _ _ A)|]. split; [exact (B_old _ _ B)|exact N].
Qed.
Lemma lineq_inl (a b : line3) : @inl line3 nat a = inl b -> a = b. Proof. now intros [= ->]. Qed.
Theorem wireq_core : Core (wireq t) <-> Core (wire3o (wc t)).
Proof.
  rewrite <- (re_core (@inl line3 nat) lineq_inl). split; [exact (core_less _ _ (V_old _))|]. intros C.
  assert (In_ : forall f, wire3o (wc t) f -> match f with Says _ => True | _ => False end) by (intros f [g H|j _ _]; [destruct g; try exact I; destruct H|exact I]). constructor.
  - intros c d A B M. inversion A as [f FA Ef|q PA Ec]; subst; inversion B as [f' FB Ef'|q' PB Ed]; subst.
    + exact (k_line _ C _ _ FA FB M).
    + apply re_says_ in FA as (c0 & -> & _). destruct M as [M _]. discriminate M.
    + apply re_says_ in FB as (c0 & -> & _). destruct M as [M _]. discriminate M.
    + destruct M as [M _]. cbn in M. injection M as <-. repeat split; cbn; auto; intros; try congruence; discriminate.
  - intros m q c d x y A. inversion A as [f F|]; subst. apply re_answers_ in F as (? & ? & _ & _ & F). destruct (In_ _ F).
  - intros m q s0 A. inversion A as [f F|]; subst. apply re_answers_ in F as (? & ? & _ & _ & F). destruct (In_ _ F).
  - intros m c A. inversion A as [f F|]; subst. apply re_stray_ in F as (? & _ & F). destruct (In_ _ F).
  - assert (X : forall m b, wireq t (Exits m b) -> Re inl (wire3o (wc t)) (Exits m b)) by (intros m0 b0 J; now inversion J). intros m b b' A B. exact (k_out _ C _ _ _ (X _ _ A) (X _ _ B)).
Qed.

Hypothesis Gd : Good3 (wc t).
Lemma old_fair : Fair (side3o (lw t)).
Proof. destruct (lw_run _ _ R) as (s' & W & _). apply (fair3o _ _ W). now rewrite lw_conn. Qed.
Theorem fair23 : Fair (side23 r t).
Proof.
  destruct (lw_run _ _ R) as (s' & W & _ & C & _). pose proof old_fair as F0.
  assert (Nu0 : ~ Loose_on (side23 r t) -> ~ D_unsourced (Took3 (wc t)) (Unsent3 (wc t))) by (intros N (l & p & n & A & B); apply N; now exists (inl l), p, n).
  assert (Put_ : ~ Loose_on (side23 r t) -> forall i p n, Takes t i p n -> exists k, Octet t i p k) by (intros N i p n T; destruct (takes_at _ _ _ _ _ R T) as (a & b & E & L & I & _); apply (heard_put _ _ _ _ R (Nu0 N) L); refine (heard_more _ _ _ _ _ _ I); rewrite E; apply conn_app).
  constructor; cbn [side23 s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f [g H|q _]; [|exact I]. pose proof (f_in _ F0) as Fi. cbn [side3o s_facts] in Fi. rewrite lw_conn in Fi. destruct H as [d H|m q H|m q H|m H|m H|m b H]; exact I || exact (Fi _ H).
  - exact askq_plain.
  - rewrite wireq_core, askq_desync. pose proof (f_exact _ F0) as E. cbn [side3o s_facts s_deeds] in E. now rewrite lw_conn in E.
  - intros i p l (x & k & t0 & O & M & Rd & ->). exists (code x). split; [|split; [|split]].
    + apply askq_is. destruct x as [j|q]; cbn [spot code] in *; [left; exists (xl j)|right; exists q]; repeat split; auto.
      * exact (reply_req _ (req_reply _ (named_q _ _ _ _ _ R M))).
      * apply opened_wc. destruct M as (b & -> & _). rewrite conn_app. now apply opened_stays.
      * destruct Rd as [K _]. destruct r; cbn in K; tauto.
    + intros n H. apply askq_is in H as [(j' & E & -> & _ & _)|(q & E & -> & _)]; destruct x as [h|h]; cbn [spot] in E; try discriminate E; injection E as <-; reflexivity.
    + destruct x as [j|q].
      * exists (re_claim inl (hello (xl j))). split; [|repeat split; unfold Some_unit; cbn; lia]. apply V_old. constructor. apply H_hello; [exact (reply_req _ (req_reply _ (named_q _ _ _ _ _ R M)))|]. apply opened_wc. destruct M as (b & -> & _). rewrite conn_app. now apply opened_stays.
      * exists (Claim (Some (code (TPush q))) (inr q) 0 1 TRCommon.Whole true). split; [apply V_promise; destruct Rd as [K _]; destruct r; cbn in K; tauto|]. repeat split; unfold Some_unit; cbn; lia.
    + intros c n H E Wh. apply wireq_says in H as [(d & -> & H)|(q & -> & P)].
      * destruct x as [j|q]; [|rewrite re_spot in E; destruct (c_at d); discriminate E]. rewrite re_spot in E. destruct d as [w l a z e la]. cbn in E. injection E as -> ->. exact (wire3o_who _ _ _ _ C H Wh).
      * destruct x as [j|q']; [discriminate E|]. cbn in E, Wh. injection E as ->. now injection Wh.
  - intros l p n n'. destruct l as [l|l]; cbn; [apply took3_one|intros []].
  - intros Nu i p n n' (x & T & ->) (x' & T' & ->). destruct (tx_dec x x') as [->|N]; [now left|right; right]. destruct (Put_ Nu _ _ _ T) as (k & O). apply astray23. exact (twice _ _ _ _ _ O T T' N).
  - intros Nu i p n (x & T & ->). destruct (Put_ Nu _ _ _ T) as (k & O). destruct (cause_q r _ _ _ _ _ _ R T O) as [(y & F & _)|F]; [left; now exists (spot y)|now right].
  - intros i p l l' (x & k & t0 & O & M & _ & ->) (x' & k' & t0' & O' & M' & _ & ->). rewrite <- (octet_one _ _ _ _ _ O O') in M'. destruct (made_one _ _ _ _ _ _ M M') as [E _]. now injection E as ->.
  - intros i p l (x & k & t0 & O & M & Rd & _) (k' & src & t0' & O' & M' & Z). rewrite <- (octet_one _ _ _ _ _ O O') in M'. destruct (made_one _ _ _ _ _ _ M M') as [E <-]. exact (ready_missing _ _ _ _ _ _ Rd (Z _ (eq_sym E))).
  - assert (Nc : forall j q, is_req j -> Opened j (wc t) -> j <> code (TPush q)).
    { intros j q _ O E. apply O. subst j. clear. induction t as [|e u IH]; [reflexivity|]. change (e :: u) with ([e] ++ u). rewrite wc_app, xs_app, said_app, IH, app_nil_r. assert (N : forall i, (xl i =? code (TPush q)) = false) by (intros i; apply Nat.eqb_neq; intros E; change (code (TReq i) = code (TPush q)) in E; now apply code_inj in E).
      destruct e as [src|k [[]| |]|[[]| |]| |]; cbn -[code xl]; rewrite ?N, ?andb_false_r; reflexivity. }
    intros l l' j H H'. apply askq_is in H as [(a & -> & -> & Rq & O)|(q & -> & -> & P)], H' as [(a' & -> & E & Rq' & O')|(q' & -> & E & P')].
    + now subst.
    + destruct (Nc _ _ Rq O E).
    + destruct (Nc _ _ Rq' O' (eq_sym E)).
    + apply code_inj in E. now injection E as ->.
  - intros l i j H H'. apply askq_is in H as [(a & -> & -> & _ & _)|(q & -> & -> & P)], H' as [(a' & E & -> & _ & _)|(q' & E & -> & P')]; try discriminate E; now injection E as ->.
  - intros l j c H Hc E Su. apply wireq_says in Hc as [(d & -> & Hc)|(q & -> & P)]; [|reflexivity]. apply askq_is in H as [(a & -> & -> & Rq & O)|(q & -> & -> & P)]; [|rewrite re_spot in E; destruct (c_at d); discriminate E].
    pose proof (f_last _ F0 ((a, true), 0) a d) as L. cbn [side3o s_facts s_deeds] in L. rewrite lw_conn in L. apply L; [now apply asks3o_is|exact Hc| |exact Su]. rewrite re_spot in E. destruct (c_at d) as [l0 b0]. cbn in E. now injection E as -> ->.
Qed.
(** ** The core and the desync *)
Definition FactsQ : @fact nat ((lineq + nat) + (lineq + nat)) -> Prop := Spot_facts (s_facts (side23 r t)) (s_takes (side23 r t)) (s_for (side23 r t)) (s_none (side23 r t)) (s_took (side23 r t)) (s_unsent (side23 r t)).
Theorem exact23 : Core FactsQ <-> ~ Desync_on (side23 r t).
Proof. exact (fair_core _ fair23). Qed.
Theorem desync23 : Desync_on (side23 r t) <-> D_message (deeds3 (wc t)) \/ D_state (deeds3 (wc t)) \/ D_unsourced (Took3 (wc t)) (Unsent3 (wc t)) \/ AstrayQ r t.
Proof.
  rewrite (side_desync _ fair23). unfold Acts_of. rewrite (acts_desync _ _ _ _ askq_plain). change (Strays (s_deeds (side23 r t)) (s_takes (side23 r t)) (s_for (side23 r t)) (s_none (side23 r t))) with (Stray_on (side23 r t)). rewrite astray23.
  change (s_deeds (side23 r t)) with (askq t). rewrite askq_desync, asks3o_desync, wire3_all. assert (E : Loose_on (side23 r t) <-> D_unsourced (Took3 (wc t)) (Unsent3 (wc t))); [|tauto].
  split; [intros ([l|l] & p & n & A & B); [now exists l, p, n|destruct A]|intros (l & p & n & A & B); now exists (inl l), p, n].
Qed.
(** Two ends that read alike: of the sources nothing else can go wrong. *)
Theorem sound23 : (forall w, Sound3 w (xs (wc t))) -> ~ D_message (deeds3 (wc t)) -> ~ D_state (deeds3 (wc t)) -> (Desync_on (side23 r t) <-> AstrayQ r t).
Proof. intros Sd Nm Ns. pose proof (sound_sourced _ Sd) as Nu. rewrite desync23. tauto. Qed.
End One.

(** ** What is there stays *)
Lemma octet_more t t' i p k : Octet t i p k -> Octet (t ++ t') i p k.
Proof. intros (a & txt & u & fs & b & -> & L). exists a, txt, u, fs, (b ++ t'). now rewrite <- app_assoc. Qed.
Lemma made_more t t' k src t0 : Made t k src t0 -> Made (t ++ t') k src t0.
Proof. intros (b & -> & L). exists (b ++ t'). now rewrite <- app_assoc. Qed.
Lemma takes_more t t' i p n : Takes t i p n -> Takes (t ++ t') i p n.
Proof. intros H. apply in_or_app. now left. Qed.
Lemma cut_more {A} (t t' a b : list A) e : t ++ t' = a ++ e :: b -> (exists b', t = a ++ e :: b') \/ exists a', a = t ++ a'.
Proof. intros E. apply app_eq_app in E as (x & [[-> B]|[-> B]]); [destruct x as [|y x]; [right; exists []; now rewrite !app_nil_r|injection B as <- _; left; now exists x]|right; now exists x]. Qed.
Lemma octet_low t i p k : Octet t i p k -> p < at_octet i (conn t).
Proof. intros (a & txt & u & fs & b & -> & L). rewrite conn_app, at_octet_app. change (QPut k (CX (XSay AtServer i txt u fs)) :: b) with ([QPut k (CX (XSay AtServer i txt u fs))] ++ b). rewrite conn_app, at_octet_app. unfold at_octet at 2. cbn [conn flat_map app]. rewrite octets_say. lia. Qed.
Lemma late_more r t t' i p q t0 : Late r t i p q t0 -> Late r (t ++ t') i p q t0.
Proof. destruct r; cbn; [auto|..]; intros (a & e & b & -> & H); exists a, e, (b ++ t'); (split; [now rewrite <- app_assoc|exact H]). Qed.
Lemma ready_more r t t' i p k x t0 : Octet t i p k -> Ready r t i p x t0 -> Ready r (t ++ t') i p x t0.
Proof.
  destruct x as [j|q]; cbn; [auto|]. intros O [K N]. split; [rewrite conn_app; now apply known_stays|]. intros L. apply N. destruct r; cbn [Late] in *; [exact L|..]; destruct L as (a & e & b & E & H & Z); apply cut_more in E as [(b' & E)|(a' & ->)]; try (exists a, e, b'; auto; fail); exfalso.
  - destruct H as (k' & txt & u & fs & _ & L). apply octet_low in O. rewrite conn_app, at_octet_app in L. lia.
  - apply Z. rewrite conn_app. now apply known_stays.
  - apply Z. rewrite conn_app. now apply known_stays.
Qed.
Lemma missing_more r t t' i p x t0 : Missing r t i p x t0 -> Missing r (t ++ t') i p x t0.
Proof. destruct x; cbn; [auto|apply late_more]. Qed.
Theorem grows23 r t t' : Grows (side23 r t) (side23 r (t ++ t')).
Proof.
  pose proof (grows3o (lw t) (lw t')) as G. replace (lw t ++ lw t') with (lw (t ++ t')) in G by (unfold lw; now rewrite lanes_app, map_app).
  constructor; cbn [side23 s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - assert (Up : forall f, wire3o (wc t) f -> wire3o (wc (t ++ t')) f) by (intros f H; pose proof (gr_facts _ _ G f) as Q; cbn [side3o s_facts] in Q; rewrite !lw_conn in Q; exact (Q H)).
    intros f [g H|q P]; [apply V_old; destruct H; constructor; now apply Up|apply V_promise; rewrite conn_app; now apply promised_stays].
  - intros l j H. apply askq_is in H. apply askq_is. destruct H as [(a & -> & -> & Rq & O)|(q & -> & -> & P)]; [left; exists a|right; exists q]; repeat split; auto; [rewrite wc_app; now apply opened_stays|rewrite conn_app; now apply promised_stays].
  - intros i p n (x & T & E). exists x. auto using takes_more.
  - intros i p l (x & k & t0 & O & M & Rd & E). exists x, k, t0. split; [now apply octet_more|]. split; [now apply made_more|]. split; [exact (ready_more _ _ _ _ _ _ _ _ O Rd)|exact E].
  - intros i p (k & src & t0 & O & M & Z). exists k, src, t0. split; [now apply octet_more|]. split; [now apply made_more|]. intros x E. apply missing_more. auto.
  - intros [l|l] p n H; [|destruct H]. cbn in *. rewrite wc_app. now apply took_stays.
  - intros [l|l] p H; [|destruct H]. cbn in *. rewrite wc_app. now apply unsent_stays.
Qed.

(** What an intermediary may hand on: what has come to it, and whose
    request is there or is known not to be. *)
Definition CameQ (r : when) (t : list qev) (i p : nat) : Prop := reply_lane i = true /\ In_message (heard AtClient i (xs (conn t))) p /\ Is_made (side23 r t) i p.
Definition engine23 (r : when) : engine := Engine qev lineq nat (fun t => exists s, QRun t s) (fun t => Good3 (wc t)) (side23 r) (CameQ r) cev conn (fun c => exists s, CRun c s).
Lemma octet_dec t s i p : QRun t s -> (exists k, Octet t i p k) \/ ~ exists k, Octet t i p k.
Proof.
  intros R. destruct (octet3_dec (lanes t) (xl i) p) as [(k & O)|N]; [left; exists k; now apply octet_lane|right]. intros (k & O). apply N. exists k. now apply octet_lane.
Qed.
Lemma is_made23 r t s i p : QRun t s -> Is_made (side23 r t) i p \/ ~ Is_made (side23 r t) i p.
Proof.
  intros R. destruct (octet_dec _ _ i p R) as [(k & O)|N]; [|right; intros [(l & x & k & t0 & O & _)|(k & src & t0 & O & _)]; apply N; now exists k].
  destruct (octet_made _ _ _ _ _ R O) as ([x|] & t0 & M); [|left; right; exists k, None, t0; split; [exact O|]; split; [exact M|discriminate]].
  destruct (missing_dec r t i p x t0) as [Z|Z]; [left; right; exists k, (Some x), t0; split; [exact O|]; split; [exact M|]; now intros y [= <-]|].
  destruct (ready_dec r t i p x t0) as [Y|Y]; [left; left; exists (spot x), x, k, t0; auto|right].
  intros [(l & x' & k' & t0' & O' & M' & Rd & _)|(k' & src & t0' & O' & M' & Z')]; rewrite <- (octet_one _ _ _ _ _ O O') in M'; destruct (made_one _ _ _ _ _ _ M M') as [E <-]; [injection E as <-; exact (Y Rd)|exact (Z (Z' _ (eq_sym E)))].
Qed.
(** In the two readings that look at the server alone every octet has its
    source when it is written. *)
Theorem made_when_sent r t s i p k : QRun t s -> r = RMake \/ r = RSend -> Octet t i p k -> Is_made (side23 r t) i p.
Proof.
  intros R Er O. destruct (octet_made _ _ _ _ _ R O) as ([x|] & t0 & M); [|right; exists k, None, t0; split; [exact O|]; split; [exact M|discriminate]].
  destruct (missing_dec r t i p x t0) as [Z|Z]; [right; exists k, (Some x), t0; split; [exact O|]; split; [exact M|]; now intros y [= <-]|]. left. exists (spot x), x, k, t0. repeat (split; [assumption|]). split; [|reflexivity].
  destruct x as [j|q]; cbn in *; [destruct (opened_dec j (conn t0)); tauto|]. split; [|exact Z]. destruct Er as [-> | ->]; cbn in *.
  - destruct (promised_dec q (conn t0)) as [P|P]; [|tauto]. destruct M as (b & -> & _). rewrite conn_app. now apply promised_stays.
  - destruct O as (a & txt & u & fs & b & E & L). destruct (promised_dec q (conn a)) as [P|P]; [rewrite E, conn_app; now apply promised_stays|]. destruct Z. exists a, (QPut k (CX (XSay AtServer i txt u fs))), b. split; [exact E|]. split; [exists k, txt, u, fs; auto|exact P].
Qed.
Lemma good_front a b : Good3 (wc (a ++ b)) -> Good3 (wc a).
Proof. rewrite wc_app. apply good3_less. Qed.
Lemma crun_last c e s : CRun (c ++ [e]) s -> exists s0, CRun c s0 /\ CStep s0 e s.
Proof. intros H. remember (c ++ [e]) as l eqn:El. destruct H as [|c0 s0 e0 s1 R0 S]; [destruct c; discriminate El|]. apply app_inj_tail in El as [-> ->]. now exists s0. Qed.
Theorem lawful23 r : Lawful (engine23 r).
Proof.
  constructor; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run engine23].
  - exists ist0. constructor.
  - intros j (l & H). apply askq_is in H as [(a & _ & _ & _ & O)|(q & _ & _ & (i & txt & blk & fs & []))]. now apply O.
  - intros i p [(l & x & k & t0 & (a & txt & u & fs & b & E & _) & _)|(k & src & t0 & (a & txt & u & fs & b & E & _) & _)]; destruct a; discriminate E.
  - intros t t' (s & R). exact (qrun_front _ _ _ R).
  - intros t t'. apply good_front.
  - intros t (s & R) G. exact (fair23 r _ _ R G).
  - intros t t' _. apply grows23.
  - intros t j _. destruct (Nat.eq_dec (j mod 4) 0) as [Rq|Rq].
    + destruct (opened_dec j (wc t)) as [O|O]; [left; eexists; apply askq_is; left; now exists j|].
      destruct (Nat.eq_dec j (code (TPush (j / 12)))) as [E|E]; [destruct (promised_dec (j / 12) (conn t)) as [P|P]; [left; eexists; apply askq_is; right; now exists (j / 12)|]|]; right; intros (l & H); apply askq_is in H as [(a & _ & -> & _ & O')|(q & _ & Eq & P')]; try exact (O O').
      * apply P. replace (j / 12) with q; [exact P'|]. rewrite E in Eq. apply code_inj in Eq. now injection Eq.
      * apply E. rewrite Eq at 1. f_equal. f_equal. rewrite Eq. cbn [code]. clear. arith.
    + right. intros (l & H). apply askq_is in H as [(a & _ & -> & Rq' & _)|(q & _ & -> & _)]; [exact (Rq Rq')|]. apply Rq. cbn [code]. clear. arith.
  - intros t i p (s & R). exact (is_made23 r _ _ _ _ R).
  - intros t i p (s & R) _ _ (_ & _ & H). exact H.
  - intros t t' i p _ (L & I & H). split; [exact L|]. split; [refine (heard_more _ _ _ _ _ _ I); apply conn_app|]. pose proof (grows23 r t t') as G. destruct H as [(l & H)|H]; [left; exists l; exact (gr_for _ _ G _ _ _ H)|right; exact (gr_none _ _ G _ _ H)].
  - intros t t' (s & R) G D. apply askq_desync. apply askq_desync in D. destruct (qrun_front _ _ _ R) as (s0 & R0). destruct (lw_run _ _ R) as (s1 & W1 & _), (lw_run _ _ R0) as (s2 & W2 & _).
    pose proof (g_desync_stays _ lawful3o (lw t) (lw t')) as Q. cbn [engine3o g_ev g_run g_good g_side side3o s_deeds engine3] in Q. replace (lw t ++ lw t') with (lw (t ++ t')) in Q by (unfold lw; now rewrite lanes_app, map_app). rewrite !lw_conn in Q. apply Q; [now exists s1|exact G|exact D].
  - intros t (s & R). exists s. exact (qrun_c _ _ R).
  - reflexivity.
  - intros t e (s & R) (s' & Rb). apply crun_last in Rb as (s0 & R0 & S). rewrite (crun_det _ _ _ R0 (qrun_c _ _ R)) in S. destruct (carriesq e) eqn:C.
    + assert (Lv : x_live s AtServer = true) by (destruct S as [x s2 S| |]; try discriminate C; destruct S; try discriminate C; destruct who; [discriminate C|assumption]).
      exists [QMake None; QPut (len (makes t)) e]. split; [exists s'|now rewrite conn_app]. change [QMake None; QPut (len (makes t)) e] with ([QMake None] ++ [QPut (len (makes t)) e]). rewrite app_assoc.
      apply (QR_put _ s); [constructor; [exact R|exact Lv|discriminate]|exact S|exact C|]. rewrite makes_app, length_app. cbn. lia.
    + exists [QConn e]. split; [exists s'|now rewrite conn_app]. exact (QR_conn _ _ _ _ R S C).
Qed.
(** A desync is not undone by what comes later. *)
Theorem stays23 r t t' s : QRun (t ++ t') s -> Good3 (wc (t ++ t')) -> Desync_on (side23 r t) -> Desync_on (side23 r (t ++ t')).
Proof.
  intros R G D. destruct (qrun_front _ _ _ R) as (s0 & R0). pose proof (good_front _ _ G) as G0.
  exact (side_stays _ _ (grows23 r t t') (fair23 r _ _ R0 G0) (fair23 r _ _ R G) (g_desync_stays _ (lawful23 r) t t' (ex_intro _ s R) G) D).
Qed.
