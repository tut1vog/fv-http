(** * HF-X-IX, HFX86 (file HFXBackH3): an HTTP/3 connection upstream

    [h3_back] is a connection of [HFXH3Free], by the octets of its QUIC
    streams and by what each end holds them to be, on which the intermediary
    is the client, as a [HFXBack.back].

    - A request begins with the first HEADERS or DATA frame that the client
      writes on a request stream ([asks3]).  Other frames may come before it
      (RFC 9114 Section 4.1), and what follows belongs to it.  Its place is
      the stream, from its beginning.
    - What may be taken in hand is a response as far as the intermediary has
      read it ([shows3]).  Its header section has to be decoded: a HEADERS
      frame that was read and not yet decoded shows nothing, and nothing
      after it either.  The place is the stream, and the octet of the stream
      where its HEADERS frame begins.
    - The end of a response is no frame.  It may be taken for whole
      ([se_whole]) only when the server has ended the stream and all of its
      octets have been read, which is when the transport may say so
      ([Over3]); the intermediary may as well not know it yet.  [Shown3] has
      that condition as a parameter.

    An execution of [HFXH3Free] has no act by which a stream is opened, and
    either end may be wrong about what it reads.  So here a response can
    be shown on a stream with no request on it ([HFXBackEx.unasked]), which
    HTTP/2's streams exclude ([HFXBackH2.shown2_asked]).

    - [conn_h3]: an execution of [h3_back] is one of [HFXH3Free];
    - [h3_once]: no two requests of a connection begin on one stream;
    - [h3_all_asked]: whatever HEADERS or DATA the client has written on a
      request stream is of a request with a record;
    - [shown3_said]: if the client reads what the server wrote
      ([HFXH3Life.Consistent3]), what may be taken in hand is a beginning of
      what the server wrote at that place; if it is whole, all of it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXProxy HFXBack HFXH3Free HFXH3Life.
From FvHttp Require HFXH2Front.
From FvHttp Require Import HFXBackH2.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation interim_fields := HFXH2Front.interim_fields.

(** ** Requests *)
(** Streams that a client opens in both directions (RFC 9114 Section 6.1). *)
Definition on_request (sid : nat) : bool := sid mod 4 =? 0.
Definition message_frame (u : unit3) : bool := match u with UFrame (FHeaders _) | UFrame (FData _) => true | _ => false end.
Definition written_on (i : nat) (t : list xev) : bool := existsb (fun x => message_frame (snd x)) (said AtClient i t).
Definition asks3 (past : list xev) (e : xev) : option request2 :=
  match e with
  | XSay AtClient sid _ u fs => if on_request sid && message_frame u && negb (written_on sid past) then Some (Request2 sid (match u with UFrame (FHeaders _) => fs | _ => None end)) else None
  | _ => None end.

(** ** Responses *)
(** The frames of messages, each with the octets it takes up on the stream
    from [a] on.  The fields of the section in unit [n] are [d n], if they
    are known. *)
Inductive part := Sect (o : option (list field)) | Cont (b : bytes).
Fixpoint frames3 (a n : nat) (d : nat -> option (list field)) (l : list (bytes * unit3)) : list (nat * nat * part) :=
  match l with
  | [] => []
  | (txt, u) :: r =>
      let q := frames3 (a + length txt) (S n) d r in
      match u with
      | UFrame (FHeaders _) => (a, a + length txt, Sect (d n)) :: q
      | UFrame (FData b) => (a, a + length txt, Cont b) :: q
      | _ => q end end.
Definition contents (l : list (nat * nat * part)) : bytes := flat_map (fun x => match snd x with Cont b => b | _ => [] end) l.
Fixpoint trailers (l : list (nat * nat * part)) : list field :=
  match l with [] => [] | (_, Sect (Some fs)) :: r => fs ++ trailers r | (_, Sect None) :: _ => [] | (_, Cont _) :: r => trailers r end.
Definition all_known (l : list (nat * nat * part)) : bool := forallb (fun x => match snd x with Sect None => false | _ => true end) l.
(** The responses on a stream, each with the octet where it begins; [e]: the
    end of the stream is known.  Content before any header section begins no
    response. *)
Fixpoint responses3 (e : bool) (l : list (nat * nat * part)) : list (nat * seen) :=
  match l with
  | (a, _, Sect (Some fs)) :: r => if interim_fields fs then (a, Seen fs [] [] true) :: responses3 e r else [(a, Seen fs (contents r) (trailers r) (e && all_known r))]
  | _ => [] end.
(** Some of the sections that [who] has decoded on stream [i], by the number
    of their units there. *)
Definition Decoded_on (who : side) (i : nat) (t : list xev) (d : nat -> option (list field)) : Prop :=
  forall j fs, d j = Some fs -> exists s f, In (XDec who (Deliver s fs f) j) t /\ stream s = i.
Definition Shown3 (Over : nat -> Prop) (t : list xev) (r : response2) : Prop :=
  on_request (p2_stream r) = true /\ exists d e, Decoded_on AtClient (p2_stream r) t d /\ (e = true -> Over (p2_stream r)) /\
    In (p2_start r, p2_seen r) (responses3 e (frames3 0 0 d (heard AtClient (p2_stream r) t))).
Definition Over3 (s : ist) (i : nat) : Prop := x_fin s AtServer i = true /\ x_took s AtServer i = length (x_txt s AtServer i).
Definition shows3 (past : list xev) (s : ist) (r : response2) : Prop := Shown3 (Over3 s) past r.

Definition h3_back : back := mkBack ist xev request2 response2 (nat * nat) ist0 XStep asks3 (fun q => (q2_stream q, 0)) shows3 (fun r => (p2_stream r, p2_start r)).
Lemma conn_h3 l s : BConn h3_back l s -> XRun l s.
Proof. induction 1 as [|l s e s' _ IH S]; [constructor|exact (XR_step _ _ _ _ IH S)]. Qed.

(** ** One request on a stream *)
Lemma written_app i t t' : written_on i (t ++ t') = written_on i t || written_on i t'.
Proof. unfold written_on. rewrite said_app. apply existsb_app. Qed.
Lemma asks3_some past e a : asks3 past e = Some a -> exists txt u fs, e = XSay AtClient (q2_stream a) txt u fs /\ on_request (q2_stream a) = true /\ message_frame u = true /\ written_on (q2_stream a) past = false.
Proof.
  unfold asks3. destruct e as [w sid txt u fs| | | | | | | |]; try discriminate. destruct w; [|discriminate]. destruct (_ && _) eqn:T; [|discriminate]. intros [= <-]. cbn. apply andb_true_iff in T as [T W]. apply andb_true_iff in T as [T M]. apply negb_true_iff in W. eauto 8.
Qed.
Lemma written_now sid txt u fs : message_frame u = true -> written_on sid [XSay AtClient sid txt u fs] = true.
Proof. intros M. unfold written_on. cbn. rewrite Nat.eqb_refl. cbn. rewrite M. reflexivity. Qed.
Lemma asked_written l a : In a (asks_of h3_back l) -> written_on (q2_stream a) l = true.
Proof.
  induction l as [|e l IH] using rev_ind; [intros []|]. rewrite asks_snoc, written_app. intros I. apply orb_true_iff. apply in_app_or in I as [I|I]; [auto|right].
  cbn [b_asks h3_back] in I. destruct (asks3 l e) as [b|] eqn:E; [|destruct I]. destruct I as [->|[]]. destruct (asks3_some _ _ _ E) as (txt & u & fs & -> & _ & M & _). exact (written_now _ _ _ _ M).
Qed.
Lemma asks3_once l : NoDup (map q2_stream (asks_of h3_back l)).
Proof.
  induction l as [|e l IH] using rev_ind; [constructor|]. rewrite asks_snoc, map_app. cbn [b_asks h3_back]. destruct (asks3 l e) as [a|] eqn:E; [|cbn; rewrite app_nil_r; exact IH]. cbn [opt map].
  destruct (asks3_some _ _ _ E) as (txt & u & fs & _ & _ & _ & W). apply NoDup_app; [exact IH|repeat constructor; intros []|]. intros i I [<-|[]]. apply in_map_iff in I as (b & Eb & I). apply asked_written in I. congruence.
Qed.
Theorem h3_once : Once h3_back.
Proof. intros l s _. cbn [b_at h3_back]. rewrite <- (map_map q2_stream (fun i => (i, 0))). apply streams_apart, asks3_once. Qed.
Theorem h3_all_asked l i : on_request i = true -> written_on i l = true -> exists a, In a (asks_of h3_back l) /\ q2_stream a = i.
Proof.
  intros Rq. induction l as [|e l IH] using rev_ind; [discriminate|]. rewrite written_app, asks_snoc. intros W. destruct (written_on i l) eqn:P; [destruct (IH eq_refl) as (a & I & E); exists a; split; [apply in_or_app; auto|exact E]|].
  cbn [orb] in W. unfold written_on in W. destruct e as [w sid txt u fs| | | | | | | |]; try discriminate W. cbn in W. destruct (same_side w AtClient && (sid =? i)) eqn:Q; [|discriminate W]. apply andb_true_iff in Q as [Q1 Q2]. apply same_side_iff in Q1 as ->. apply Nat.eqb_eq in Q2 as ->. cbn in W. rewrite orb_false_r in W.
  eexists. split; [apply in_or_app; right; cbn [b_asks h3_back asks3]; rewrite Rq, W, P; left; reflexivity|reflexivity].
Qed.

(** ** What is shown was written *)
(** [v] is [w] as far as it goes; all of it, if [v] is whole. *)
Definition Beginning (v w : seen) : Prop :=
  se_fields v = se_fields w /\ (exists b, se_body w = se_body v ++ b) /\ (exists tr, se_trailer w = se_trailer v ++ tr) /\ (se_whole v = true -> se_body w = se_body v /\ se_trailer w = se_trailer v).
(** What the server held its sections on stream [i] to carry. *)
Definition meant (i : nat) (t : list xev) (j : nat) : option (list field) := match nth_error (sayings AtServer i t) j with Some (_, _, o) => o | None => None end.
Inductive Fewer : list (nat * nat * part) -> list (nat * nat * part) -> Prop :=
| Fw_nil l : Fewer [] l
| Fw_cons x p q v l : p = q \/ p = Sect None /\ (exists o, q = Sect o) -> Fewer v l -> Fewer ((x, p) :: v) ((x, q) :: l).
Lemma frames_fewer d d' r l : (forall j fs, d j = Some fs -> d' j = Some fs) -> forall a n, Fewer (frames3 a n d l) (frames3 a n d' (l ++ r)).
Proof.
  intros H. induction l as [|[txt u] l IH]; intros a n; [constructor|]. cbn [app frames3]. destruct u as [ty|f|c|f]; try apply IH. destruct f; try apply IH; (constructor; [|apply IH]); [left; reflexivity|].
  destruct (d n) as [fs|] eqn:E; [left; rewrite (H _ _ E); reflexivity|right; eauto].
Qed.
Lemma fewer_rest v l : Fewer v l -> (exists b, contents l = contents v ++ b) /\ (exists tr, trailers l = trailers v ++ tr) /\ (all_known v = true -> length v = length l -> contents l = contents v /\ trailers l = trailers v).
Proof.
  induction 1 as [l|x p q v l E _ ((b & IH1) & (tr & IH2) & IH3)]; [split; [eexists; reflexivity|]; split; [eexists; reflexivity|]; intros _ L; destruct l; [auto|discriminate L]|].
  unfold contents in *. cbn [flat_map trailers snd all_known forallb]. destruct E as [->|(-> & o & ->)].
  - split; [exists b; rewrite IH1, app_assoc; reflexivity|]. split; [destruct q as [[fs|]|c]; [exists tr; rewrite IH2, app_assoc; reflexivity|exists []; reflexivity|eauto]|].
    intros K L. apply andb_true_iff in K as [K0 K]. destruct (IH3 K (eq_add_S _ _ L)) as [-> E2]. split; [reflexivity|]. destruct q as [[fs|]|c]; [rewrite E2; reflexivity|reflexivity|exact E2].
  - split; [exists b; exact IH1|]. split; [eexists; reflexivity|]. discriminate.
Qed.
Lemma responses_fewer e e' v l : Fewer v l -> (e = true -> length v = length l) -> forall a w, In (a, w) (responses3 e v) -> exists w', In (a, w') (responses3 e' l) /\ Beginning w w'.
Proof.
  induction 1 as [l|x p q v l E Fw IH]; intros L a w I; [destruct I|]. destruct x as [a0 z0]. destruct E as [->|(-> & o & ->)]; [|destruct I]. cbn [responses3] in *. destruct q as [[fs|]|c]; try destruct I. destruct (interim_fields fs).
  - destruct I as [I|I]; [injection I as <- <-; eexists; split; [left; reflexivity|]; repeat split; exists []; reflexivity|].
    destruct (IH ltac:(intros Q; exact (eq_add_S _ _ (L Q))) _ _ I) as (w' & I' & Bg). exists w'. split; [right; exact I'|exact Bg].
  - destruct I as [I|[]]. injection I as <- <-. eexists. split; [left; reflexivity|]. destruct (fewer_rest _ _ Fw) as (X & Y & Z). split; [reflexivity|]. split; [exact X|]. split; [exact Y|]. cbn. intros W. apply andb_true_iff in W as [-> W]. exact (Z W (eq_add_S _ _ (L eq_refl))).
Qed.
Lemma frames_length d d' l : forall a n, length (frames3 a n d l) = length (frames3 a n d' l).
Proof. induction l as [|[txt u] l IH]; intros a n; [reflexivity|]. cbn [frames3]. destruct u as [ty|f|c|f]; try apply IH. destruct f; cbn [length]; try rewrite (IH _ _); auto. Qed.
Theorem shown3_said l s r : BConn h3_back l s -> shows3 l s r -> Consistent3 AtServer l -> (forall x, In x (said AtServer (p2_stream r) l) -> fst x <> []) ->
  exists w, In (p2_start r, w) (responses3 true (frames3 0 0 (meant (p2_stream r) l) (said AtServer (p2_stream r) l))) /\ Beginning (p2_seen r) w.
Proof.
  intros R (_ & d & e & D & O & I) [C1 C2] Ne. apply conn_h3 in R. set (i := p2_stream r) in *. specialize (C1 i). cbn [opposite] in *.
  assert (Dm : forall j fs, d j = Some fs -> meant i l j = Some fs).
  { intros j fs E. destruct (D _ _ E) as (sc & f & J & Es). apply in_split in J as (t1 & t2 & J). destruct (C2 _ _ _ _ _ _ J) as (txt & blk & N). rewrite Es in N. unfold meant. rewrite N. reflexivity. }
  set (h := heard AtClient i l) in *. set (w := said AtServer i l) in *. assert (Ew : w = h ++ skipn (length h) w) by (rewrite C1 at 1; symmetry; apply firstn_skipn).
  assert (Lo : e = true -> skipn (length h) w = []).
  { intros Q. destruct (O Q) as [_ T]. destruct (carried _ _ R AtServer i) as [Tx Tk _ _]. cbn [opposite] in Tk. fold w in Tx. fold h in Tk. rewrite Tk, Tx, Ew, octets_app, length_app in T.
    destruct (skipn (length h) w) as [|x q] eqn:Sk; [reflexivity|]. exfalso. apply (Ne x); [rewrite Ew; apply in_or_app; right; left; reflexivity|]. destruct x as [txt u]. cbn in T |- *. rewrite length_app in T. destruct txt; [reflexivity|cbn in T; lia]. }
  refine (responses_fewer e true _ _ _ _ _ _ I); [rewrite Ew; exact (frames_fewer _ _ _ _ Dm 0 0)|]. intros Q. rewrite Ew, (Lo Q), app_nil_r. apply frames_length.
Qed.
