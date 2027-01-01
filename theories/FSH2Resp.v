(** * FS-II-C, FS40 and FS42: what the rules of HTTP/2 settle about the
      use and the source of a response, and what they do not

    [TRMade2.own_fine] rules out a desync from premises about the two
    ends: [TRMade2.By_filing] of the client, [Own_source] with [Grounded2]
    of the server.  Here is how much of each follows from the rules.

    The client.  [By_filing] is taken apart:

    - [used_on], by framing alone: every octet that is used is on exactly
      one stream, and the client has made a request there;
    - [Per_stream ex A]: the client's association of streams with requests
      is that of RFC 9113 §8.1, but for the streams in [ex].  This is the
      duty of the protocol (D10).  [ex] is for the exception of RFC 9110
      §2.4, of a client that takes the other end to be in error;
    - [Uses_by A]: what the client uses, it uses by its association.
      This is of its inside: no rule has it;
    - [filing_split]: [By_filing] is the last two with nothing in [ex],
      for some [A].  [filing_from]: for an [A] that is given, the two give
      [By_filing].  [filing_by_map]: for the [A] that the connection
      gives they are the same as [By_filing], so this is a way to say it
      and no weaker premise;
      [exempt_marked]: with some, every use that does not go by the stream
      is on one of them, and [exempt_seen] has such a one.

    The server.  [astray_server]: with the client's premise, a desync is a
    matter of the sources alone; [astray_client]: with the server's, of
    the client's uses alone.

    The source.  The rules say which stream a response goes on, and what
    its content may be ([FSH2Msg]).  They do not say what it was made of:

    - [well_but_astray]: all messages right, by the stream on both sides,
      and a desync by the source; [fine_but_ill]: no desync, and a
      response that HTTP does not allow.  Neither settles the other;
    - [registered]: on a connection that conforms, for an octet on stream
      [i] used for [i], the verdict is only whether the source that is
      registered is [i].  So for a response made for [i] out of content
      that was made for [j]: [reuse_for] with the request it is made FOR
      registered, there is a run without desync;
      [reuse_from] with the request that the content comes FROM, there is
      one with a desync; [reuse_judged] with the first
      if it is allowed and the second if not, a desync exactly if it is
      not.  SD 2.1 judges what is registered: that a reuse is allowed is
      to be shown before.  These say that there is such a run, with one
      source for all its responses; for what holds of every run, see
      [FSH2Reuse].

    No axiom, and no definition of SD is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Into HFXH2Ex TRFreeTwo TRFreeRun TRUnits TRUnits2 TRMade2 TRTurn2 TRMade2Ex FSH2Dom FSH2Src FSH2Local FSH2Conf FSH2Msg FSH2Use.
From FvHttp Require HFH2Frames HFH2Fields HFH2Message HFHpack HFH2Examples.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).

(** ** FS40: the client *)
Definition On_stream (t : list rev2) (p i : nat) : Prop := Held (took2 (conn t) false) false i p.
Lemma held_said t s p i : RRun t s -> Consistent Client (conn t) -> On_stream t p i -> exists k, Spoken t p k i.
Proof.
  intros R C (m & a & z & I & J & L). destruct (mess_frames _ _ _ I _ _ J) as (kd & K). destruct (mess_kind _ _ _ I _ _ J) as (im & f & K'). apply own_in in K'.
  assert (Al : exists n, took2 (conn t) false = firstn n (wrote2 (conn t) false)) by (unfold took2, wrote2; unfold Consistent in C; change (HFH2Control.other (from_ false)) with Client; rewrite C; apply firstn_frames).
  destruct Al as (n & Al). rewrite Al in K'. apply firstn_in in K'. exact (frame_spoken _ _ _ _ _ _ _ _ R K' L).
Qed.
(** A server that behaves says nothing on a stream without a request. *)
Lemma said_begun pol limit t s l p k i : RRun t s -> Consistent Server (conn t) -> Behaves pol limit Server (conn t) l -> (exists im f txt x a b, t = a ++ RSay k (ISay Server txt x) :: b /\ kind_of x = Some (i, KMsg im f) /\ at2 (conn a) <= p < at2 (conn a) + len txt) -> Begun2 i (conn t).
Proof.
  intros R C B (im & f & txt & x & a & b & E & K & _). assert (Ec : conn t = conn a ++ [ISay Server txt x] ++ conn b) by (rewrite E, conn_app; reflexivity).
  assert (H : had2 (conn a) i <> []).
  { rewrite Ec in B. rewrite app_assoc in B. apply behaves_front in B as (l1 & B). apply behaves_last in B as (l0 & B & D). pose proof (behaves_reads _ _ _ _ B i) as Q. cbn [Did] in D. rewrite is_end_same in D. destruct D as (pc & k0 & c & q & _ & _ & _ & _ & [_ Sp] & _).
    assert (Kx : exists y op, x = Some (i, y) /\ op_of y = Some op) by (destruct x as [[j [[[g|pr] fs|g d z|]| |g]]|]; cbn in K; try discriminate K; injection K as <- _; eexists _, _; split; reflexivity). destruct Kx as (y & op & -> & Op).
    destruct Sp as [st (op' & Op' & A & _) _|g _ E']; [|subst y; discriminate Op]. destruct (say_open _ _ _ _ Op' A) as [N1 N2]. destruct Q as [[Q _]|[Q|Q]]; [now destruct N1|now destruct N2|exact Q]. }
  rewrite Ec. apply begun_stays. refine (had_begun (conn a) ([ISay Server txt x] ++ conn b) s i _ _ H); rewrite <- Ec; [exact (rrun_i _ _ R)|exact C].
Qed.
Theorem used_on v r pol limit rt p n : Conf21 v r pol limit rt -> Takes rt p n -> exists i, On_stream rt p i /\ (forall j, On_stream rt p j -> j = i) /\ Begun2 i (conn rt).
Proof.
  intros C T. pose proof (conf21_consistent _ _ _ _ _ C) as Co. destruct C as ((s & R) & C). destruct (take_there _ _ _ _ R T) as (i & H). destruct (held_said _ _ _ _ R (Co Client) H) as (k & S). exists i. split; [exact H|].
  split; [intros j Hj; exact (filed_same _ _ _ _ _ _ R (Co Client) S Hj)|]. destruct (conf_normal _ _ _ _ _ C) as (s' & L & _ & B). destruct S as (a & txt & x & b & kd & E & K & Lp).
  assert (Cr : carries2 (ISay Server txt x) = true) by (refine (proj1 (said_in_run _ _ k _ R _)); rewrite E; apply in_or_app; right; now left). cbn in Cr. rewrite K in Cr. destruct kd as [im f|]; [|discriminate Cr].
  refine (said_begun _ _ _ _ _ p k i R (Co Server) (B Server) _). exists im, f, txt, x, a, b. auto.
Qed.
Definition assoc := nat -> nat -> Prop.
Definition Per_stream (ex : nat -> Prop) (A : assoc) : Prop := forall i n, A i n -> n = i \/ ex i.
Definition Uses_by (A : assoc) (t : list rev2) : Prop := forall p n, Takes t p n -> exists i, On_stream t p i /\ A i n.
Definition nowhere : nat -> Prop := fun _ => False.
Theorem filing_split t : By_filing t <-> exists A, Per_stream nowhere A /\ Uses_by A t.
Proof.
  split.
  - intros F. exists (fun i n => n = i). split; [now left|]. intros p n T. exists n. split; [exact (F _ _ T)|reflexivity].
  - intros (A & P & U) p n T. destruct (U _ _ T) as (i & H & K). destruct (P _ _ K) as [->|[]]. exact H.
Qed.
Theorem exempt_marked ex A t p n : Per_stream ex A -> Uses_by A t -> Takes t p n -> On_stream t p n \/ exists i, ex i /\ On_stream t p i.
Proof. intros P U T. destruct (U _ _ T) as (i & H & K). destruct (P _ _ K) as [->|X]; [now left|right; now exists i]. Qed.
(** With an association that is given beforehand.  [A] is a parameter: no
    run in HF-X or SD 2.1 has a record of what the client takes a stream
    to be, so nothing here says that a client has such an [A]. *)
Theorem filing_from A t : Per_stream nowhere A -> Uses_by A t -> By_filing t.
Proof. intros P U. apply filing_split. now exists A. Qed.
(** The one association that the connection itself gives: a stream is for
    the request begun on it. *)
Definition stream_map (c : list iev) : assoc := fun i n => n = i /\ Begun2 i c.
Theorem map_per_stream c : Per_stream nowhere (stream_map c).
Proof. intros i n [-> _]. now left. Qed.
(** To use by that one is [By_filing] again, and no less. *)
Theorem filing_by_map v r pol limit rt : Conf21 v r pol limit rt -> (Uses_by (stream_map (conn rt)) rt <-> By_filing rt).
Proof.
  intros C. split; [exact (filing_from _ _ (map_per_stream _))|]. intros F p n T. exists n. split; [exact (F _ _ T)|]. split; [reflexivity|].
  destruct (used_on _ _ _ _ _ _ _ C T) as (i & _ & One & B). now rewrite (One _ (F _ _ T)).
Qed.
(** Any uses at all are by some association: only the two duties
    together say something. *)
Theorem some_assoc t s : RRun t s -> Uses_by (fun _ _ => True) t /\ Per_stream (fun _ => True) (fun _ _ => True).
Proof. intros R. split; [intros p n T; destruct (take_there _ _ _ _ R T) as (i & H); now exists i|now right]. Qed.
Lemma all_takes t (f : nat -> nat -> bool) : forallb (fun e => match e with RTake p n => f p n | _ => true end) t = true -> forall p n, Takes t p n -> f p n = true.
Proof. intros H p n T. exact (proj1 (forallb_forall _ _) H _ T). Qed.
Theorem exempt_seen v r : exists rt, Conf21 v r lims tops rt /\ Grounded2 rt /\ Own_source rt /\ Astray rt /\ ~ By_filing rt /\ exists A, Per_stream (fun i => i = 3) A /\ Uses_by A rt.
Proof.
  exists wrong_use.
  assert (C : Conf21 v r lims tops wrong_use) by (split; [apply goes_run; vm_compute; reflexivity|replace (conn wrong_use) with pair_c by (vm_compute; reflexivity); apply crossing_conf]).
  assert (G : Grounded2 wrong_use) by (apply grounded_ok; vm_compute; reflexivity). assert (O : Own_source wrong_use) by (apply ownb_ok; vm_compute; reflexivity).
  assert (A : Astray wrong_use) by (apply (astray_at _ 24 1 3); [vm_compute; tauto|vm_compute; reflexivity]).
  split; [exact C|]. split; [exact G|]. split; [exact O|]. split; [exact A|]. split; [intros F; pose proof (conf21_consistent _ _ _ _ _ C) as Co; destruct C as ((s & R) & _); exact (own_fine _ _ R Co G O F A)|].
  exists (fun i n => n = 1 /\ (i = 3 \/ i = 1)). split; [intros i n [-> [->| ->]]; auto|].
  intros p n T. pose proof (all_takes wrong_use (fun p n => (n =? 1) && (heldb (took2 (conn wrong_use) false) 3 p || heldb (took2 (conn wrong_use) false) 1 p)) ltac:(vm_compute; reflexivity) p n T) as K. cbn beta in K. destruct (andb_prop _ _ K) as [K1 K2]. apply Nat.eqb_eq in K1. destruct (orb_prop _ _ K2) as [K3|K3]; [exists 3|exists 1]; (split; [unfold On_stream; exact (heldb_ok _ _ _ K3)|split; [exact K1|first [left; reflexivity|right; reflexivity]]]).
Qed.

(** ** Each end by itself *)
Section Ends.
Variables (t : list rev2) (s : ist).
Hypothesis R : RRun t s.
Hypothesis Co : forall who, Consistent who (conn t).
Theorem astray_server : By_filing t -> (Astray t <-> exists p i k, Takes t p i /\ Spoken t p k i /\ ~ Right t k i).
Proof.
  intros F. split.
  - intros (p & n & k & T & (i & S) & N). pose proof (filed_same _ _ _ _ _ _ R (Co Client) S (F _ _ T)) as ->. now exists p, i, k.
  - intros (p & i & k & T & S & N). exists p, i, k. split; [exact T|]. split; [now exists i|exact N].
Qed.
Theorem astray_client : Grounded2 t -> Own_source t -> (Astray t <-> exists p n, Takes t p n /\ ~ On_stream t p n).
Proof.
  intros G O. split.
  - intros (p & n & k & T & (i & S) & N). exists p, n. split; [exact T|]. intros H. pose proof (filed_same _ _ _ _ _ _ R (Co Client) S H) as ->. destruct (octet_made _ _ _ _ R (ex_intro _ i S)) as (src & t0 & M). pose proof (O _ _ _ _ _ S M) as ->. apply N. exists t0. split; [exact M|]. destruct M as (t3 & E & _).
    assert (Ec : conn t = conn t0 ++ conn t3) by (rewrite E, conn_app; reflexivity). refine (had_begun _ (conn t3) s _ _ _ (G _ _ _ E)); rewrite <- Ec; [exact (rrun_i _ _ R)|exact (Co Server)].
  - intros (p & n & T & N). destruct (take_there _ _ _ _ R T) as (i & H). destruct (held_said _ _ _ _ R (Co Client) H) as (k & S). exists p, n, k. split; [exact T|]. split; [now exists i|].
    intros (t0 & M & _). pose proof (O _ _ _ _ _ S M) as E. injection E as ->. exact (N H).
Qed.
End Ends.

(** ** FS42: what is registered *)
Section Registered.
Variables (v : endpoint -> level) (r : endpoint -> reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> Z) (c : list iev).
Hypothesis C : Conf v r pol limit c.
Variables (s : ist) (c1 : list iev) (txt : bytes) (x : meaning) (c2 : list iev) (p i : nat).
Hypothesis I : IRun c s.
Hypothesis Lv : live2 s.
Hypothesis E : c = c1 ++ ISay Server txt x :: c2.
Hypothesis K : carries2 (ISay Server txt x) = true.
Hypothesis L : at2 c1 <= p < at2 c1 + len txt.
Hypothesis H : Held (took2 c false) false i p.
Hypothesis B : Begun2 i c1.
Theorem registered src : exists rt, Conf21 v r pol limit rt /\ conn rt = c /\ Takes rt p i /\ (Desync_plus rt <-> src <> Some i) /\ forall k, k < carried c -> nth_error (makes rt) k = Some src.
Proof.
  destruct (either_way c s c1 txt x c2 p i i I Lv E K L H B src) as (rt & R & Ec & T & A & M). assert (C' : Conf21 v r pol limit rt) by (split; [now exists s|now rewrite Ec]).
  exists rt. split; [exact C'|]. split; [exact Ec|]. split; [exact T|]. split; [rewrite (conf21_verdict _ _ _ _ _ C'); exact A|exact M].
Qed.
(** [Legal]: that content made for [j] may be used again for [i]. *)
Variables (j : nat) (Legal : Prop).
Hypothesis Ne : j <> i.
Corollary reuse_for : exists rt, Conf21 v r pol limit rt /\ conn rt = c /\ Takes rt p i /\ ~ Desync_plus rt.
Proof. destruct (registered (Some i)) as (rt & C' & Ec & T & A & _). exists rt. repeat split; try apply C'; auto. rewrite A. intros X. now apply X. Qed.
Corollary reuse_from : exists rt, Conf21 v r pol limit rt /\ conn rt = c /\ Takes rt p i /\ Desync_plus rt.
Proof. destruct (registered (Some j)) as (rt & C' & Ec & T & A & _). exists rt. repeat split; try apply C'; auto. rewrite A. congruence. Qed.
Corollary reuse_judged : (Legal \/ ~ Legal) -> exists src rt, (Legal -> src = Some i) /\ (~ Legal -> src = Some j) /\ Conf21 v r pol limit rt /\ conn rt = c /\ Takes rt p i /\ (forall k, k < carried c -> nth_error (makes rt) k = Some src) /\ (Desync_plus rt <-> ~ Legal).
Proof.
  intros [G|G]; [destruct (registered (Some i)) as (rt & C' & Ec & T & A & M); exists (Some i), rt|destruct (registered (Some j)) as (rt & C' & Ec & T & A & M); exists (Some j), rt]; (split; [tauto|]); (split; [tauto|]); (split; [exact C'|]); (split; [exact Ec|]); (split; [exact T|]); (split; [exact M|]); rewrite A; split; try tauto; congruence.
Qed.
End Registered.

(** ** The meaning and the source are apart *)
Definition only_on (js : list nat) (l : list (bytes * meaning)) : bool := forallb (fun q => match snd q with Some (j, Msg _) => existsb (Nat.eqb j) js | _ => true end) l.
Lemma else_quiet js l i : only_on js l = true -> ~ In i js -> flat_map (fun q => on_ i (snd q)) l = [].
Proof.
  intros O N. induction l as [|[txt x] l IH]; [reflexivity|]. cbn [only_on forallb snd] in O. apply andb_true_iff in O as [O1 O2]. cbn [flat_map snd]. rewrite (IH O2), app_nil_r. destruct x as [[j [y| |g]]|]; try reflexivity.
  apply existsb_exists in O1 as (j' & I & Q). apply Nat.eqb_eq in Q. subst j'. apply on_other. now intros ->.
Qed.
Lemma said_quiet js who i t : only_on js (isaid who t) = true -> ~ In i js -> said_on who i t = [].
Proof. exact (else_quiet js (isaid who t) i). Qed.
Definition get_by (a : bytes) : list field := [(B ":method", B "GET"); (B ":path", B "/"); (B ":scheme", B "http"); (B ":authority", a)].
Definition status_ (a : bytes) : list field := [(B ":status", a)].
Import HFH2Fields HFH2Message HFH2Frames.
Lemma get_valid a : a = B "a" \/ a = B "b" -> valid base (Request (B "GET")) (get_by a).
Proof.
  intros [->| ->]; HFH2Examples.valid_section (get_by (B "a")) (@nil field) || HFH2Examples.valid_section (get_by (B "b")) (@nil field).
  all: split; [reflexivity|]; left; split; [discriminate|]; split; [apply matchb_spec; reflexivity|]; exists (B "http"),(B "/"); split; [reflexivity|]; split; [reflexivity|]; split; [apply matchb_spec; reflexivity|];
    left; split; [left; reflexivity|]; split; [left; apply matchb_spec; reflexivity|]; constructor; [apply matchb_spec; reflexivity|constructor].
Qed.
Lemma get_request a : a = B "a" \/ a = B "b" -> request base (B "GET") (get_by a) [Head true (get_by a)].
Proof. intros A. split; [now apply get_valid|]. exists true, []. split; [reflexivity|]. split; [reflexivity|]. intros n [N _]. exfalso. apply N. destruct A as [->| ->]; reflexivity. Qed.
Lemma ok_response d : response base (B "GET") 200 (status_ (B "200")) [Head false (status_ (B "200")); Chunk true d].
Proof.
  split.
  - HFH2Examples.valid_section (status_ (B "200")) (@nil field). exists (B "200"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [reflexivity|discriminate].
  - split; [lia|]. split; [reflexivity|]. exists [], false, [Chunk true d]. split; [reflexivity|]. split; [constructor|]. split; [apply LastData|]. split; [unfold trailer_free; lia|]. intros n [N _]. exfalso. apply N. reflexivity.
Qed.
Lemma asks_pair : Asks base pair_c.
Proof.
  intros i. destruct (Nat.eq_dec i 1) as [->|N1]; [|destruct (Nat.eq_dec i 3) as [->|N3]].
  - replace (said_on Client 1 pair_c) with [Head true (get_by (B "a"))] by (vm_compute; reflexivity). split; [intros f fs rest [= <- <- <-]; exists (B "GET"); apply get_valid; auto|]. intros _ _. eexists _, _. apply get_request. auto.
  - replace (said_on Client 3 pair_c) with [Head true (get_by (B "b"))] by (vm_compute; reflexivity). split; [intros f fs rest [= <- <- <-]; exists (B "GET"); apply get_valid; auto|]. intros _ _. eexists _, _. apply get_request. auto.
  - rewrite (said_quiet [1; 3] Client i pair_c); [split; discriminate|vm_compute; reflexivity|]. intros [<-|[<-|[]]]; auto.
Qed.
Lemma answers_pair : Answers base pair_c.
Proof.
  intros i m. destruct (Nat.eq_dec i 1) as [->|N1]; [|destruct (Nat.eq_dec i 3) as [->|N3]].
  - replace (said_on Server 1 pair_c) with [Head false (status_ (B "200")); Chunk true (B "hi")] by (vm_compute; reflexivity). replace (heard_on Server 1 pair_c) with [Head true (get_by (B "a"))] by (vm_compute; reflexivity). intros _ M _. replace m with (B "GET") by (vm_compute in M; injection M as <-; reflexivity). eexists _, _. apply ok_response.
  - replace (said_on Server 3 pair_c) with [Head false (status_ (B "200")); Chunk true (B "ho")] by (vm_compute; reflexivity). replace (heard_on Server 3 pair_c) with [Head true (get_by (B "b"))] by (vm_compute; reflexivity). intros _ M _. replace m with (B "GET") by (vm_compute in M; injection M as <-; reflexivity). eexists _, _. apply ok_response.
  - rewrite (said_quiet [1; 3] Server i pair_c); [intros X; discriminate X|vm_compute; reflexivity|]. intros [<-|[<-|[]]]; auto.
Qed.
Theorem well_but_astray v r : exists rt, Conf21 v r lims tops rt /\ Asks base (conn rt) /\ Answers base (conn rt) /\ Grounded2 rt /\ By_filing rt /\ Desync_plus rt.
Proof.
  exists wrong_source. replace (conn wrong_source) with pair_c by (vm_compute; reflexivity).
  assert (C : Conf21 v r lims tops wrong_source) by (split; [apply goes_run; vm_compute; reflexivity|replace (conn wrong_source) with pair_c by (vm_compute; reflexivity); apply crossing_conf]).
  split; [exact C|]. split; [exact asks_pair|]. split; [exact answers_pair|]. split; [apply grounded_ok; vm_compute; reflexivity|]. split; [apply filedb_ok; vm_compute; reflexivity|]. rewrite (conf21_verdict _ _ _ _ _ C). apply (astray_at _ 24 3 3); [vm_compute; tauto|vm_compute; reflexivity].
Qed.
(** 204 with content, to the one GET. *)
Definition ill_c : list iev := run_ (hello ++ get1 ++ pass_ Server 0 (HFXH2Ex.head_ 1 4 [o 137]) ++ pass_ Server 0 (HFXH2Ex.data_ 1 1 (B "hi")) ++ pass_ Server 0 (bye_ 1) ++ pass_ Client 0 (bye_ 0)).
Definition ill_ : list rev2 := put_next ill_c (first_answer ill_c) (fun _ => 0) [Some 1] (use 24 45 1).
Theorem fine_but_ill v r : exists rt, Conf21 v r lims tops rt /\ Asks base (conn rt) /\ Grounded2 rt /\ By_filing rt /\ Own_source rt /\ ~ Desync_plus rt /\ forall c, ~ Answers c (conn rt).
Proof.
  exists ill_. assert (Ec : conn ill_ = ill_c) by (vm_compute; reflexivity). rewrite Ec.
  assert (C : Conf21 v r lims tops ill_) by (split; [apply goes_run; vm_compute; reflexivity|rewrite Ec; apply conf_there; [vm_compute; reflexivity|]; intros who; destruct who, (v _), (r _); vm_compute; reflexivity]).
  assert (G : Grounded2 ill_) by (apply grounded_ok; vm_compute; reflexivity). assert (F : By_filing ill_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source ill_) by (apply ownb_ok; vm_compute; reflexivity).
  split; [exact C|]. split; [|split; [exact G|split; [exact F|split; [exact O|split]]]].
  - intros i. destruct (Nat.eq_dec i 1) as [->|N1].
    + replace (said_on Client 1 ill_c) with [Head true (get_by (B "a"))] by (vm_compute; reflexivity). split; [intros f fs rest [= <- <- <-]; exists (B "GET"); apply get_valid; auto|]. intros _ _. eexists _, _. apply get_request. auto.
    + rewrite (said_quiet [1] Client i ill_c); [split; discriminate|vm_compute; reflexivity|]. intros [<-|[]]; auto.
  - rewrite (conf21_verdict _ _ _ _ _ C). pose proof (conf21_consistent _ _ _ _ _ C) as Co. destruct C as ((s & R) & _). exact (own_fine _ _ R Co G O F).
  - intros c A. destruct (A 1 (B "GET")) as (st & fs & V & NI & _ & infos & fin & es & E & Inf & _ & _ & Mc); [vm_compute; reflexivity|vm_compute; reflexivity|discriminate|].
    replace (said_on Server 1 ill_c) with [Head false (status_ (B "204")); Chunk true (B "hi")] in E by (vm_compute; reflexivity).
    destruct infos as [|e infos]; cbn [app] in E; [|injection E as <- E; destruct infos as [|e' infos]; cbn [app] in E; [discriminate E|injection E as _ E; destruct infos; discriminate E]]. injection E as <- <- <-.
    destruct (status_required _ _ _ V) as (code & Q & _ & Ds & _). vm_compute in Q. injection Q as <-. vm_compute in Ds. subst st. vm_compute in Mc. discriminate Mc.
Qed.
