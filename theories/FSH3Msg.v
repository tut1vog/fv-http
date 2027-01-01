(** * FS-III-B, FS54: the messages of an HTTP/3 connection

    [FSH3Conf.Conf] asks nothing of the order of the frames of a message
    nor of what is in them (HSD-H3-08).  Here is that, for each end and
    of its own events.

    - [events w i c]: what [w] has written on stream [i], as the frames of
      a message of [HFH3Frames];
    - [Goes_well d l]: [l] is the beginning of a message that is accepted
      as [d].  So no frame is out of order, no section that is there is
      malformed, and no content is there that may not be.  An end that
      has not finished owes this, one that has ended the half owes
      [HFH3Frames.accepted] ([Fits_]);
    - [Asks p c]: of the client;
    - [Shaped p c]: of the server: each response is one to some method;
    - [Answers q p c]: each response is one to the method of its request.
      [q] is when that method binds (docs/fs-i-a.md, D9): [KnownR], when
      the server has read and decoded it; [SentR], always, whether the
      server knows it or not; [CautiousR], a server that does not know it
      writes only what any method allows.
      [cautious_sent], [sent_known]: each of these is in the next one.
      [learned_same]: for a server that waits for the method they are
      the same.  [FSH3Entry.blind_apart]: under [ByteG] the first two part; a server that
      writes content before it has read that the method is HEAD conforms
      to [KnownR] and not to [SentR].  This is H0 and H1 of HTTP/1.1, and
      on HTTP/2 it cannot be ([FSH2Msg.knows_request]).

    - [method_same]: what the server has decoded for the method is what
      the client wrote;
    - [answers_right]: a response that is ended, to a request whose method
      was sent, is an accepted response to this method;
    - [head_no_content]: to HEAD there is no content, ended or not;
    - [asks_own], [shaped_own], [local_own]: each of these
      is of the events of one end.  [SentR] is not, and cannot be.

    CONNECT is left out, as in [FSH3Local]; so is server push.  What a
    receiver has to do with a malformed message is not here. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Life HFXH3Plays HFXH3End HFXBackH3 HXMade3 HSH3Dom HSH3Inst TRConn3 TRUnits3 TRMade3 FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Src.
From FvHttp Require HFH3Fields HFH3Message HFH3Frames.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The frames of an end as those of a message *)
Abbreviation event := HFH3Frames.event.
Definition event_of (x : bytes * unit3 * option (list field)) : event := match x with
  | (_, UFrame (FHeaders _), Some fs) => HFH3Frames.Headers fs
  | (_, UFrame (FData b), _) => HFH3Frames.Data b
  | (_, UFrame (FUnknown _ _), _) => HFH3Frames.Unknown
  | _ => HFH3Frames.InvalidPlacement end.
Definition events (w : side) (i : nat) (c : list cev) : list event := map event_of (sayings w i (xs c)).
Lemma sayings_app w i a b : sayings w i (a ++ b) = sayings w i a ++ sayings w i b. Proof. apply flat_map_app. Qed.
Lemma events_app w i a b : events w i (a ++ b) = events w i a ++ events w i b. Proof. unfold events. now rewrite xs_app, sayings_app, map_app. Qed.
Lemma ownx_sayings w i t : sayings w i (ownx w t) = sayings w i t.
Proof.
  unfold ownx, sayings. induction t as [|e t IH]; [reflexivity|]. cbn [filter flat_map]. destruct (by_x w e) eqn:B; [cbn [flat_map]; now rewrite IH|]. rewrite IH. destruct e; try reflexivity. cbn in B. now rewrite B.
Qed.
Lemma events_own w i c : events w i (own w c) = events w i c. Proof. unfold events. now rewrite xs_own, ownx_sayings. Qed.

(** The readings of the checks on fields that HF leaves open. *)
Record policy := Policy { p_ext : HFH3Fields.additional; p_hop : bytes -> Prop; p_other : HFH3Fields.nonweb }.
Definition accepted (p : policy) (d : HFH3Frames.direction) (l : list event) : Prop := HFH3Frames.accepted (p_ext p) (p_hop p) (p_other p) d l.
Definition Goes_well (p : policy) (d : HFH3Frames.direction) (l : list event) : Prop := exists z, accepted p d (l ++ z).
Theorem well_front p d a b : Goes_well p d (a ++ b) -> Goes_well p d a.
Proof. intros (z & A). exists (b ++ z). now rewrite app_assoc. Qed.
Lemma accepted_well p d l : accepted p d l -> Goes_well p d l.
Proof. intros A. exists []. now rewrite app_nil_r. Qed.
Theorem well_order p d l : Goes_well p d l -> HFH3Frames.scan d l <> None.
Proof. intros (z & is_ & h & bs & A) N. rewrite (HFH3Frames.invalid_prefix _ _ _ N) in A. destruct A as [[A _]|(tr & A & _)]; discriminate A. Qed.

(** ** Methods *)
Definition method_in (fs : list field) : option bytes := match field_values HFH3Fields.method_name fs with [m] => Some m | _ => None end.
Fixpoint first_head (l : list event) : option (list field) := match l with [] => None | HFH3Frames.Headers fs :: _ => Some fs | _ :: r => first_head r end.
Definition method_of (l : list event) : option bytes := match first_head l with Some fs => method_in fs | None => None end.
Lemma method_more a b m : method_of a = Some m -> method_of (a ++ b) = Some m.
Proof. unfold method_of. induction a as [|[] a IH]; cbn; try discriminate; auto. Qed.
(** The server has read the first HEADERS frame of the request, and
    decoded it. *)
Definition is_head (u : unit3) : bool := match u with UFrame (FHeaders _) => true | _ => false end.
Definition First_at (l : list (bytes * unit3)) (j : nat) : Prop := exists a txt u b, l = a ++ (txt, u) :: b /\ len a = j /\ is_head u = true /\ forallb (fun x => negb (is_head (snd x))) a = true.
Definition Knows (c : list cev) (i : nat) (m : bytes) : Prop := exists j s fs f, First_at (heard AtServer i (xs c)) j /\ In (XDec AtServer (Deliver s fs f) j) (xs c) /\ stream s = i /\ method_in fs = Some m.
Lemma knows_more a b i m : Knows a i m -> Knows (a ++ b) i m.
Proof.
  intros (j & s & fs & f & (x & txt & u & y & E & L & H & F) & I & S & M). exists j, s, fs, f. rewrite xs_app, heard_app. split; [|split; [apply in_or_app; now left|auto]].
  exists x, txt, u, (y ++ heard AtServer i (xs b)). rewrite E, <- app_assoc. auto.
Qed.
Lemma knows_own c i m : Knows (own AtServer c) i m <-> Knows c i m.
Proof.
  unfold Knows. rewrite own_heard_, xs_own. split; intros (j & s & fs & f & F & I & R); exists j, s, fs, f; (split; [exact F|]); (split; [|exact R]); apply (ownx_in AtServer (XDec AtServer (Deliver s fs f) j)); auto.
Qed.
Lemma first_section : forall l j txt blk fs, First_at (map fst l) j -> nth_error l j = Some (txt, UFrame (FHeaders blk), Some fs) -> first_head (map event_of l) = Some fs \/ exists x, In x l /\ is_head (snd (fst x)) = true /\ snd x = None.
Proof.
  intros l j txt blk fs (a & t0 & u & b & E & L & H & F) N. left. subst j. revert a E F N. induction l as [|[[t1 u1] o] l IH]; intros a E F N; [destruct a; discriminate E|]. destruct a as [|[t2 u2] a].
  - cbn in N. injection N as -> -> ->. reflexivity.
  - cbn in E. injection E as -> -> E. cbn [forallb snd] in F. apply andb_true_iff in F as [F0 F]. cbn in N. specialize (IH a E F N). cbn [map]. destruct u2 as [|[]| |]; try discriminate F0; exact IH.
Qed.
(** It is the method that the client wrote. *)
Theorem method_same c i m : Sound3 AtClient (xs c) -> Knows c i m -> method_of (events AtClient i c) = Some m.
Proof.
  intros [[P D] _] (j & s & fs & f & F & I & <- & M). apply in_split in I as (a & b & I). destruct (D _ _ _ _ _ _ I) as (txt & blk & N).
  assert (F' : First_at (map fst (sayings AtClient (stream s) (xs c))) j).
  { rewrite <- said_sayings. specialize (P (stream s)). cbn [opposite] in P. destruct F as (x & t0 & u & y & E & L & H & Q). exists x, t0, u, (y ++ skipn (len (heard AtServer (stream s) (xs c))) (said AtClient (stream s) (xs c))).
    split; [|auto]. change ((t0, u) :: y ++ ?z) with (((t0, u) :: y) ++ z). rewrite app_assoc, <- E. rewrite P at 1. symmetry. apply firstn_skipn. }
  unfold method_of, events. destruct (first_section _ _ _ _ _ F' N) as [->|(x & _)]; [exact M|]. destruct F' as (a0 & t0 & u & b0 & E & L & H & Q).
  clear - E L H Q N M. replace (first_head _) with (Some fs); [exact M|]. symmetry. subst j. revert a0 E Q N. induction (sayings AtClient (stream s) (xs c)) as [|[[t1 u1] o] l IH]; intros a0 E Q N; [destruct a0; discriminate E|]. destruct a0 as [|[t2 u2] a0].
  - cbn in N. injection N as -> -> ->. reflexivity.
  - cbn in E. injection E as -> -> E. cbn [forallb snd] in Q. apply andb_true_iff in Q as [F0 Q]. cbn in N. specialize (IH a0 E Q N). cbn [map]. destruct u2 as [|[]| |]; try discriminate F0; exact IH.
Qed.
Theorem knows_one c i m m' : Sound3 AtClient (xs c) -> Knows c i m -> Knows c i m' -> m = m'.
Proof. intros S A B. apply (method_same _ _ _ S) in A, B. congruence. Qed.

(** ** What each end owes *)
Definition Fits_ (p : policy) (d : HFH3Frames.direction) (l : list event) (ended : Prop) : Prop := (l <> [] -> Goes_well p d l) /\ (ended -> accepted p d l).
Definition Asks (p : policy) (c : list cev) : Prop := forall i, is_req i -> Fits_ p HFH3Frames.Request (events AtClient i c) (In (XFin AtClient i) (xs c)).
Definition Shaped (p : policy) (c : list cev) : Prop := forall i, is_req i -> exists m, m <> s_CONNECT /\ Fits_ p (HFH3Frames.Reply m) (events AtServer i c) (In (XFin AtServer i) (xs c)).

Inductive rule := KnownR | SentR | CautiousR.
(** At an act of the server in [c] with [c1] before it, [m] binds. *)
Definition Binds (q : rule) (c c1 : list cev) (i : nat) (m : bytes) : Prop := match q with
  | KnownR => Knows c1 i m | SentR => method_of (events AtClient i c) = Some m | CautiousR => forall m', Knows c1 i m' -> m' = m end.
Definition Answers (q : rule) (p : policy) (c : list cev) : Prop := forall i m c1 x c2, is_req i -> m <> s_CONNECT -> c = c1 ++ CX x :: c2 -> Binds q c c1 i m ->
  ((exists txt u fs, x = XSay AtServer i txt u fs) -> Goes_well p (HFH3Frames.Reply m) (events AtServer i (c1 ++ [CX x]))) /\ (x = XFin AtServer i -> accepted p (HFH3Frames.Reply m) (events AtServer i c1)).

Lemma fin_own w i c : In (XFin w i) (xs (own w c)) <-> In (XFin w i) (xs c).
Proof. rewrite xs_own. apply ownx_in. cbn. apply same_side_refl. Qed.
Theorem asks_own p c : Asks p (own AtClient c) <-> Asks p c.
Proof. unfold Asks, Fits_. split; intros H i Rq; specialize (H i Rq); rewrite events_own, fin_own in *; exact H. Qed.
Theorem shaped_own p c : Shaped p (own AtServer c) <-> Shaped p c.
Proof. unfold Shaped, Fits_. split; intros H i Rq; specialize (H i Rq); rewrite events_own in *; setoid_rewrite fin_own in H || setoid_rewrite fin_own; exact H. Qed.
Lemma binds_own q c c' c1 i m : q <> SentR -> (Binds q c (own AtServer c1) i m <-> Binds q c' c1 i m).
Proof. intros N. destruct q; [apply knows_own|now destruct N|]. cbn. split; intros H m' K; apply H; now apply knows_own. Qed.
Theorem local_own q p c : q <> SentR -> (Answers q p (own AtServer c) <-> Answers q p c).
Proof.
  intros N. split; intros H i m c1 x c2 Rq Nc E B.
  - destruct (by_x AtServer x) eqn:Q.
    + assert (E' : own AtServer c = own AtServer c1 ++ CX x :: own AtServer c2) by (rewrite E, own_app; cbn [own filter by_c]; now rewrite Q). destruct (H i m _ _ _ Rq Nc E' (proj2 (binds_own q (own AtServer c) c c1 i m N) B)) as [X Y].
      split; [intros P; specialize (X P)|intros P; specialize (Y P)]; [|now rewrite events_own in Y]. rewrite events_app, events_own in X. now rewrite events_app.
    + split; [intros (txt & u & fs & ->)|intros ->]; discriminate Q.
  - destruct (own_split _ _ _ _ _ E) as (d1 & d2 & Ec & <- & Q). destruct (H i m _ _ _ Rq Nc Ec (proj1 (binds_own q (own AtServer c) c d1 i m N) B)) as [X Y].
    split; [intros P; specialize (X P)|intros P; specialize (Y P)]; [|now rewrite events_own]. rewrite events_app, events_own. now rewrite events_app in X.
Qed.

(** All of them hold at every earlier point. *)
Lemma in_xs_split x c : In x (xs c) -> exists a b, c = a ++ CX x :: b.
Proof. intros I. apply cx_in_xs in I. apply in_split in I as (a & b & E). eauto. Qed.
Lemma fits_front p d a b (F F' : Prop) : (F -> F' /\ b = []) -> Fits_ p d (a ++ b) F' -> Fits_ p d a F.
Proof.
  intros E [A B]. split; [|intros f; destruct (E f) as [f' ->]; specialize (B f'); now rewrite app_nil_r in B]. intros N. apply (well_front p d a b). apply A. destruct a; [now destruct N|discriminate].
Qed.
Lemma fin_events w i a b s : CRun (a ++ b) s -> In (XFin w i) (xs a) -> In (XFin w i) (xs (a ++ b)) /\ events w i b = [].
Proof.
  intros R I. split; [rewrite xs_app; apply in_or_app; now left|]. pose proof (crun_x _ _ R) as X. rewrite xs_app in X. apply in_split in I as (x & y & I). rewrite I, <- app_assoc in X. cbn [app] in X.
  pose proof (closed_after_fin _ _ _ _ _ X) as Q. rewrite said_app in Q. change (XFin w i :: y ++ xs b) with ((XFin w i :: y) ++ xs b) in Q. rewrite said_app, <- (app_nil_r (said w i x)) in Q at 1. 
  assert (Z : said w i (xs b) = []) by (apply (f_equal (@List.length _)) in Q; rewrite !length_app in Q; destruct (said w i (xs b)); [reflexivity|cbn in Q; lia]).
  unfold events. rewrite said_sayings in Z. apply map_eq_nil in Z. now rewrite Z.
Qed.
Theorem asks_front p a b s : CRun (a ++ b) s -> Asks p (a ++ b) -> Asks p a.
Proof. intros R H i Rq. specialize (H i Rq). rewrite events_app in H. refine (fits_front _ _ _ _ _ _ _ H). exact (fin_events _ _ _ _ _ R). Qed.
Theorem shaped_front p a b s : CRun (a ++ b) s -> Shaped p (a ++ b) -> Shaped p a.
Proof. intros R H i Rq. destruct (H i Rq) as (m & N & F). exists m. split; [exact N|]. rewrite events_app in F. refine (fits_front _ _ _ _ _ _ _ F). exact (fin_events _ _ _ _ _ R). Qed.
Theorem answers_front q p a b : Answers q p (a ++ b) -> Answers q p a.
Proof.
  intros H i m c1 x c2 Rq N -> B. apply (H i m c1 x (c2 ++ b) Rq N); [now rewrite <- app_assoc|]. destruct q; cbn in *; auto. rewrite events_app. now apply method_more.
Qed.

(** ** The three, and when they are one *)
Theorem cautious_sent p c : Sound3 AtClient (xs c) -> Answers CautiousR p c -> Answers SentR p c.
Proof.
  intros S H i m c1 x c2 Rq N E B. apply (H i m c1 x c2 Rq N E). intros m' K. cbn in B. rewrite E in B, S. pose proof (method_same _ _ _ S (knows_more _ (CX x :: c2) _ _ K)) as M. congruence.
Qed.
Theorem sent_known p c : Sound3 AtClient (xs c) -> Answers SentR p c -> Answers KnownR p c.
Proof. intros S H i m c1 x c2 Rq N E B. apply (H i m c1 x c2 Rq N E). cbn in *. rewrite E in S |- *. exact (method_same _ _ _ S (knows_more _ (CX x :: c2) _ _ B)). Qed.
(** A server that waits: it knows the method at whatever it writes on the
    stream, and at the end of it. *)
Definition Learned (c : list cev) : Prop := forall i c1 x c2, is_req i -> c = c1 ++ CX x :: c2 -> (exists txt u fs, x = XSay AtServer i txt u fs) \/ x = XFin AtServer i -> exists m, Knows c1 i m.
Theorem learned_same p c : Learned c -> Answers KnownR p c -> Answers CautiousR p c.
Proof.
  intros L H i m c1 x c2 Rq N E B. cbn in B. split; intros P.
  - destruct (L i c1 x c2 Rq E (or_introl P)) as (m' & K). pose proof (B _ K) as ->. exact (proj1 (H i m c1 x c2 Rq N E K) P).
  - destruct (L i c1 x c2 Rq E (or_intror P)) as (m' & K). pose proof (B _ K) as ->. exact (proj2 (H i m c1 x c2 Rq N E K) P).
Qed.

(** ** What the answer is to *)
Theorem answers_right p c i m : Answers SentR p c -> is_req i -> In (XFin AtServer i) (xs c) -> method_of (events AtClient i c) = Some m -> m <> s_CONNECT -> (exists s, CRun c s) -> accepted p (HFH3Frames.Reply m) (events AtServer i c).
Proof.
  intros H Rq I M N (s & R). destruct (in_xs_split _ _ I) as (a & b & E). pose proof (proj2 (H i m _ _ _ Rq N E M) eq_refl) as A. assert (E' : c = (a ++ [CX (XFin AtServer i)]) ++ b) by (rewrite E, <- app_assoc; reflexivity).
  rewrite E' in R. destruct (fin_events AtServer i _ _ _ R ltac:(rewrite xs_app; apply in_or_app; right; now left)) as [_ Z]. rewrite E', events_app, Z, app_nil_r, events_app. cbn. now rewrite app_nil_r.
Qed.
(** Every frame so far is of a response to that method, ended or not. *)
Theorem answers_well p c i m : Answers SentR p c -> is_req i -> method_of (events AtClient i c) = Some m -> m <> s_CONNECT -> events AtServer i c <> [] -> Goes_well p (HFH3Frames.Reply m) (events AtServer i c).
Proof.
  intros H Rq M N Nn. assert (X : exists c1 x c2, c = c1 ++ CX x :: c2 /\ (exists txt u fs, x = XSay AtServer i txt u fs) /\ events AtServer i c2 = []).
  { clear H M. induction c as [|e c IH] using rev_ind; [now destruct Nn|]. rewrite events_app in Nn. destruct (events AtServer i [e]) as [|v l] eqn:Q.
    - rewrite app_nil_r in Nn. destruct (IH Nn) as (c1 & x & c2 & -> & P & Z). exists c1, x, (c2 ++ [e]). split; [now rewrite <- app_assoc|]. split; [exact P|]. now rewrite events_app, Z, Q.
    - destruct e as [[w j txt u fs| | | | | | | |]| |]; try discriminate Q. unfold events in Q. cbn in Q. destruct (same_side w AtServer && (j =? i)) eqn:B; [|discriminate Q]. apply andb_true_iff in B as [B1 B2]. apply same_side_iff in B1 as ->. apply Nat.eqb_eq in B2 as ->. exists c, (XSay AtServer i txt u fs), []. split; [reflexivity|]. split; [eauto|reflexivity]. }
  destruct X as (c1 & x & c2 & E & P & Z). pose proof (proj1 (H i m _ _ _ Rq N E M) P) as A. rewrite E. change (CX x :: c2) with ([CX x] ++ c2). rewrite app_assoc, events_app, Z, app_nil_r. exact A.
Qed.
Lemma pieces_kept d : forall l s is_ h bs, (HFH3Frames.consume d s l = Some (HFH3Frames.Content is_ h bs) \/ exists tr, HFH3Frames.consume d s l = Some (HFH3Frames.Ended is_ h bs tr)) ->
  (forall b, In (HFH3Frames.Data b) l -> In b bs) /\ (forall is0 h0 bs0, s = HFH3Frames.Content is0 h0 bs0 -> forall b, In b bs0 -> In b bs).
Proof.
  induction l as [|e l IH]; intros s is_ h bs H.
  - split; [intros b []|]. intros is0 h0 bs0 -> b I. destruct H as [H|(tr & H)]; [cbn in H; injection H as _ _ <-; exact I|discriminate H].
  - cbn [HFH3Frames.consume] in H. destruct (HFH3Frames.step d s e) as [s'|] eqn:S; [|destruct H as [H|(tr & H)]; discriminate H]. destruct (IH _ _ _ _ H) as [A B]. split.
    + intros b [->|I]; [|exact (A b I)]. destruct s as [|is0 h0 bs0|]; try discriminate S. cbn in S. injection S as <-. apply (B _ _ _ eq_refl). apply in_or_app. right. now left.
    + intros is0 h0 bs0 -> b I. destruct e; cbn in S; try discriminate S.
      * destruct (HFH3Frames.switches d h0); [discriminate S|]. injection S as <-. destruct H as [H|(tr & H)].
        -- exfalso. clear - H. assert (K : forall l is0 h0 bs0 tr0, HFH3Frames.consume d (HFH3Frames.Ended is0 h0 bs0 tr0) l <> Some (HFH3Frames.Content is_ h bs)) by (clear; induction l as [|e l IH]; intros; cbn; [discriminate|]; destruct e; cbn; try discriminate; try apply IH; [destruct d; try discriminate; apply IH|match goal with |- context [if ?b then Some _ else None] => destruct b end; [apply IH|discriminate]]). exact (K _ _ _ _ _ H).
        -- assert (K : forall l is0 h0 bs0 tr0, HFH3Frames.consume d (HFH3Frames.Ended is0 h0 bs0 tr0) l = Some (HFH3Frames.Ended is_ h bs tr) -> bs0 = bs) by (clear; induction l as [|e l IH]; intros is0 h0 bs0 tr0; cbn; [now intros [= _ _ -> _]|]; destruct e; cbn; try discriminate; try apply IH; [destruct d; try discriminate; apply IH|match goal with |- context [if ?b then Some _ else None] => destruct b end; [apply IH|discriminate]]). now rewrite <- (K _ _ _ _ _ H).
      * injection S as <-. apply (B _ _ _ eq_refl). apply in_or_app. now left.
      * destruct d; try discriminate S. match type of S with (if ?b then _ else _) = _ => destruct b end; [discriminate S|]. injection S as <-. exact (B _ _ _ eq_refl b I).
      * injection S as <-. exact (B _ _ _ eq_refl b I).
      * match type of S with (if ?b then _ else _) = _ => destruct b end; [|discriminate S]; injection S as <-; exact (B _ _ _ eq_refl b I).
Qed.
Lemma head_empty p l : Goes_well p (HFH3Frames.Reply s_HEAD) l -> forall b, In (HFH3Frames.Data b) l -> b = [].
Proof.
  intros (z & is_ & h & bs & A) b I. assert (Q : exists tr, HFH3Message.final_message (p_ext p) (p_hop p) s_HEAD h bs tr) by (destruct A as [[_ [_ W]]|(tr & _ & [_ W])]; eauto).
  assert (J : In b bs) by (apply (proj1 (pieces_kept (HFH3Frames.Reply s_HEAD) (l ++ z) (HFH3Frames.Await []) is_ h bs ltac:(destruct A as [[A _]|(tr & A & _)]; [now left|right; eauto]))); apply in_or_app; now left).
  destruct Q as (tr & st & _ & _ & _ & _ & [[[T _] _]|[_ [[_ D]|[T _]]]]); [discriminate T| |destruct T; left; reflexivity]. rewrite HFH3Message.octets_concat in D. apply length_zero_iff_nil in D. apply in_split in J as (x & y & ->). rewrite concat_app in D. apply app_eq_nil in D as [_ D]. cbn in D. now apply app_eq_nil in D as [-> _].
Qed.
Corollary head_no_content p c i : Answers SentR p c -> is_req i -> method_of (events AtClient i c) = Some s_HEAD -> forall b, In (HFH3Frames.Data b) (events AtServer i c) -> b = [].
Proof. intros H Rq M b I. refine (head_empty p _ (answers_well _ _ _ _ H Rq M _ _) b I); [discriminate|]. intros E. rewrite E in I. destruct I. Qed.
