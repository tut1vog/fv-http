(** * SK-Q7-T15 to T24: what the two ends of HTTP/2 have to do, and the
      verdict of SD 2.2

    [FSThree22.h2_safe] asks, of an execution whose connection conforms
    ([FSH2Use.Conf21]), for three things: [Grounded2] (the server makes a
    response for the request on stream [j] only once it has read something
    of [j]), [Own_source] (a frame on stream [i] is of a response made for
    [i]) and [By_filing] (the client uses an octet for the request under
    whose stream it filed it).  Here is what of this the protocol already
    gives, and what is left to each end.

    SD 2.2 on one direct HTTP/2 connection: [Viol2], [Pending2], [Safe2].
    [viol2_side]: [Viol2] is the direct verdict [FSFinalNine.sideF_of] of
    [Http2].

    What conformance gives, under every reading of the negative window
    (W-literal, W-default, W-lenient) and at both levels, at either end:
    - [never_pending]: no boundary is ever left open, so [Pending2] never
      happens; [viol_stays]: a desync is never undone, so [prefix_safe]: no
      desync at the end means [Safe2] on every prefix;
    - [conf_turn], [said_heard]: a frame of a response on stream [i] is
      said only once the server has read something of the request on [i]
      (RFC 9113 section 5.1: a client opens a stream; the server cannot
      send on it before that);
    - [filing_is]: [By_filing] is the same as [Uses_stream], that the
      client's caller uses an octet for the request of the stream that the
      octet came on.  The filing by stream is the protocol's; what is left
      is the contract of the client's interface.

    The server's part:
    - [source_is]: [Own_source] is the same as an instance map [h] with
      [Out_by h] (what instance [k] puts out is on stream [h k]) and
      [Label_by h] (instance [k] is recorded as made for [h k]);
    - [Prompt]: the server says the first frame of a response that it makes
      before it reads anything more from the client.  [prompt_safe]: with
      the stream rule of the protocol this does what [Grounded2] does.

    The verdicts:
    - [duty_safe]: conformance, [By_filing], [Own_source], and either
      [Grounded2] or [Prompt], leave [Safe2] on every prefix.
      [servers_safe]: the same of every server that keeps the rules
      ([FSServer.Two.ServersM]);
    - [viol_exact]: with [By_filing] and [Own_source], a desync is exactly an
      octet that is used and was made for its request before the client had
      begun that request ([Early]).  [early_viol]: [Early] is a desync with
      no condition;
    - [viol_client]: with [Own_source] and [Grounded2], a desync is exactly
      an octet used for a request other than the one on whose stream it
      came;
    - [timing_needed], [no_timing_server]: without the timing duty there is
      a conforming execution, at every level and under every reading, of a
      server that keeps the rules, in which both ends go by the stream, the
      content is used, and the response was made before the request began:
      a desync.  It is a record of the model, and no clause of RFC 9113 is
      shown to call for it;
    - [right_safe]: an execution that meets every condition, whose content
      is used, is [Safe2] on every prefix, under every reading.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free TRCommon TRFreeTwo TRFreeRun TRUnits TRUnits2 TRMade2 FSH2Conf FSH2Use.
From FvHttp Require TRTalk TRRelay TRMade2Ex TRTurn2 TRSides FSJoinState FSFinalNine FSThree FSServer FSH2Msg FSH2Resp FSH2Entry FSH2Local HFH2Fields HFHpack HFXH2Ex.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation lims := (fun _ : endpoint => HFXH2Ex.lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).

(** ** The three states of SD 2.2 on one direct connection *)
Definition Viol2 (t : list rev2) : Prop := Desync_plus t.
Definition Pending2 (t : list rev2) : Prop := ~ Desync_plus t /\ FSJoinState.Open_end (TRSides.side2 t).
Definition Safe2 (t : list rev2) : Prop := ~ Desync_plus t /\ ~ FSJoinState.Open_end (TRSides.side2 t).
Theorem viol2_side rd cc sc t : Viol2 t <-> TRRelay.Desync_on (FSFinalNine.sideF_of rd cc sc TRTalk.Http2 t).
Proof. reflexivity. Qed.

(** ** Beginnings of an execution *)
Lemma rrun_front a b s : RRun (a ++ b) s -> exists s0, RRun a s0.
Proof.
  revert s. induction b as [|e b IH] using rev_ind; intros s R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R.
  remember ((a ++ b) ++ [e]) as l eqn:El. destruct R as [|t s' src R _|t s' k e' s'' R _ _ _|t s' e' s'' R _ _|t s' p n R _ _ _];
    [destruct (a ++ b); discriminate El|idtac..]; apply app_inj_tail in El as [El _]; subst t; exact (IH _ R).
Qed.
Lemma say_made a k e b s : RRun (a ++ RSay k e :: b) s -> k < len (makes a).
Proof.
  intros R. replace (a ++ RSay k e :: b) with ((a ++ [RSay k e]) ++ b) in R by (now rewrite <- app_assoc). destruct (rrun_front _ _ _ R) as (s0 & R0).
  remember (a ++ [RSay k e]) as l eqn:El. destruct R0 as [|t s' src _ _|t s' k' e' s'' _ _ _ L|t s' e' s'' _ _ _|t s' p n _ _ _ _];
    [destruct a; discriminate El|idtac..]; apply app_inj_tail in El as [El1 El2]; try discriminate El2. injection El2 as <- <-. now subst t.
Qed.
Lemma astray_front a b s : RRun (a ++ b) s -> Astray a -> Astray (a ++ b).
Proof.
  intros R (p & n & k & T & O & N). destruct (rrun_front _ _ _ R) as (s0 & R0). exists p, n, k. split; [apply in_or_app; now left|].
  split; [destruct O as (i & S); exists i; now apply spoken_stays|]. intros (t0 & M & B). apply N. destruct (octet_made _ _ _ _ R0 O) as (src & t0' & M0).
  destruct (made_one _ _ _ _ _ _ M (made_stays _ b _ _ _ M0)) as [E1 E2]. subst t0'. exists t0. split; [rewrite E1; exact M0|exact B].
Qed.
Lemma conf21_front v r pol limit a b : Conf21 v r pol limit (a ++ b) -> Conf21 v r pol limit a.
Proof. intros ((s & R) & C). split; [exact (rrun_front _ _ _ R)|]. rewrite conn_app in C. exact (conf_front _ _ _ _ _ _ C). Qed.

(** ** What conformance gives *)
Section Conform.
Variables (v : endpoint -> FSH2Local.level) (r : endpoint -> FSH2Local.reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> BinInt.Z).

(** No boundary is left open, at any point. *)
Theorem never_pending rt : Conf21 v r pol limit rt -> ~ Pending2 rt.
Proof. intros C [_ X]. exact (FSJoinState.same_closed2 _ (conf21_consistent _ _ _ _ _ C) X). Qed.
(** A desync is not undone. *)
Theorem viol_stays a b : Conf21 v r pol limit (a ++ b) -> Viol2 a -> Viol2 (a ++ b).
Proof.
  intros C X. pose proof (conf21_front _ _ _ _ _ _ C) as Ca. unfold Viol2 in *. rewrite (conf21_verdict _ _ _ _ _ C). rewrite (conf21_verdict _ _ _ _ _ Ca) in X.
  destruct C as ((s & R) & _). exact (astray_front _ _ _ R X).
Qed.
Theorem prefix_safe rt : Conf21 v r pol limit rt -> ~ Astray rt -> forall a b, rt = a ++ b -> Safe2 a.
Proof.
  intros C N a b ->. pose proof (conf21_front _ _ _ _ _ _ C) as Ca. split; [|exact (FSJoinState.same_closed2 _ (conf21_consistent _ _ _ _ _ Ca))].
  rewrite (conf21_verdict _ _ _ _ _ Ca). intros A. destruct C as ((s & R) & _). exact (N (astray_front _ _ _ R A)).
Qed.

(** The server says nothing on a stream before it has read the request
    there (RFC 9113 section 5.1). *)
Theorem conf_turn t : Conf v r pol limit t -> In_turn2 t.
Proof. intros C. destruct (conf_normal _ _ _ _ _ C) as (s & L & _ & B). exact (TRTurn2.behaves_turn _ _ _ _ (B Server)). Qed.
Theorem said_heard rt t1 k txt x t2 i kd : Conf21 v r pol limit rt -> rt = t1 ++ RSay k (ISay Server txt x) :: t2 -> txt <> [] -> kind_of x = Some (i, kd) -> had2 (conn t1) i <> [].
Proof.
  intros (_ & C) E N K H. apply (conf_turn _ C (i, len (octets (isaid Server (conn t1))))). exists (conn t1). split; [|exact H].
  exists txt, x, kd, (conn t2). rewrite E, conn_app. split; [reflexivity|]. split; [exact N|]. split; [exact K|reflexivity].
Qed.

(** *** The client: filing by stream, and using *)
(** The caller uses an octet for the request of the stream it came on. *)
Definition Uses_stream (t : list rev2) : Prop := forall p n k i, Takes t p n -> Spoken t p k i -> n = i.
Theorem filing_is rt : Conf21 v r pol limit rt -> (By_filing rt <-> Uses_stream rt).
Proof.
  intros C. pose proof (conf21_consistent _ _ _ _ _ C) as Co. destruct C as ((s & R) & _). split.
  - intros F p n k i T S. exact (filed_same _ _ _ _ _ _ R (Co Client) S (F _ _ T)).
  - intros U p n T. destruct (take_there _ _ _ _ R T) as (j & H). pose proof H as (m & a & z & I & J & L).
    destruct (mess_kind _ _ _ I _ _ J) as (im & f & Q). apply own_in in Q.
    assert (Al : exists q, took2 (conn rt) false = firstn q (wrote2 (conn rt) false)).
    { unfold took2, wrote2. pose proof (Co Client) as E. unfold Consistent in E. change (other (from_ false)) with Client. rewrite E. apply firstn_frames. }
    destruct Al as (q & Al). rewrite Al in Q. apply firstn_in in Q. destruct (frame_spoken _ _ _ _ _ _ _ p R Q L) as (k & S). now rewrite (U _ _ _ _ T S).
Qed.

(** *** The server: stream, instance, and the record of the source *)
(** Instance [k] puts out its frames on stream [h k]. *)
Definition Out_by (h : nat -> nat) (t : list rev2) : Prop := forall p k i, Spoken t p k i -> i = h k.
(** Instance [k], if it puts out anything, is recorded as made for [h k]. *)
Definition Label_by (h : nat -> nat) (t : list rev2) : Prop := forall p k i src t0, Spoken t p k i -> Made t k src t0 -> src = Some (h k).
Theorem source_is rt s : RRun rt s -> (Own_source rt <-> exists h, Out_by h rt /\ Label_by h rt).
Proof.
  intros R. split.
  - intros O. exists (fun k => match nth_error (makes rt) k with Some (Some j) => j | _ => 0 end).
    assert (Hk : forall p k i, Spoken rt p k i -> nth_error (makes rt) k = Some (Some i)).
    { intros p k i S. destruct (octet_made _ _ _ _ R (ex_intro _ i S)) as (src & t0 & M). rewrite <- (O _ _ _ _ _ S M). exact (FSH2Use.made_nth _ _ _ _ M). }
    split; [intros p k i S; now rewrite (Hk _ _ _ S)|]. intros p k i src t0 S M. rewrite (Hk _ _ _ S). exact (O _ _ _ _ _ S M).
  - intros (h & Ob & Lb) p k i src t0 S M. rewrite (Lb _ _ _ _ _ S M), (Ob _ _ _ S). reflexivity.
Qed.
(** What an instance puts out is on a stream of which the server has read
    something first. *)
Corollary out_heard h rt t1 k txt x t2 i kd : Conf21 v r pol limit rt -> Out_by h rt -> rt = t1 ++ RSay k (ISay Server txt x) :: t2 -> txt <> [] -> kind_of x = Some (i, kd) ->
  i = h k /\ had2 (conn t1) i <> [].
Proof.
  intros C Ob E N K. split; [|exact (said_heard _ _ _ _ _ _ _ _ C E N K)]. apply (Ob (at2 (conn t1))). exists t1, txt, x, t2, kd. split; [exact E|]. split; [exact K|].
  destruct txt; [now destruct N|]. cbn [List.length]. lia.
Qed.

(** *** The time at which a response is made *)
(** Nothing read by the server in [e]. *)
Definition quietb (e : iev) : bool := match iread Server [e] with [] => true | _ => false end.
Definition unsaid (k : nat) (l : list rev2) : bool := forallb (fun y => match y with RSay k' _ => negb (k' =? k) | _ => true end) l.
(** Of what follows the making of response [k]: either the first frame of
    [k] has some content and comes before the server reads anything, or [k]
    is never said. *)
Fixpoint soon (k : nat) (l : list rev2) : bool := match l with [] => true
  | RSay k' e :: r => if k' =? k then match e with ISay Server (_ :: _) _ => true | _ => false end else if quietb e then soon k r else unsaid k r
  | ROf e :: r => if quietb e then soon k r else unsaid k r
  | _ :: r => soon k r end.
Definition Prompt (t : list rev2) : Prop := forall t0 src t3, t = t0 ++ RMake src :: t3 -> soon (len (makes t0)) t3 = true.
Lemma unsaid_not k l e : unsaid k l = true -> ~ In (RSay k e) l.
Proof. intros U I. pose proof (proj1 (forallb_forall _ _) U _ I) as Q. cbn in Q. now rewrite Nat.eqb_refl in Q. Qed.
Lemma quiet_conn e l : quietb e = true -> iread Server (e :: l) = iread Server l.
Proof. intros Q. change (e :: l) with ([e] ++ l). rewrite iread_app. unfold quietb in Q. destruct (iread Server [e]); [reflexivity|discriminate Q]. Qed.
Lemma soon_ok k l e : soon k l = true -> In (RSay k e) l -> exists t1 txt x t2, l = t1 ++ RSay k (ISay Server txt x) :: t2 /\ txt <> [] /\ iread Server (conn t1) = [].
Proof.
  induction l as [|y l IH]; intros S I; [destruct I|]. destruct y as [src|k' e'|e'|p n]; cbn [soon] in S.
  - destruct I as [I|I]; [discriminate I|]. destruct (IH S I) as (t1 & txt & x & t2 & E & N & Q). exists (RMake src :: t1), txt, x, t2. rewrite E. auto.
  - destruct (Nat.eqb_spec k' k) as [<-|Ne].
    + destruct e' as [w txt x| | | | | | |]; try discriminate S. destruct w; try discriminate S. destruct txt as [|b bs]; [discriminate S|]. exists [], (b :: bs), x, l. split; [reflexivity|]. split; [discriminate|reflexivity].
    + destruct I as [I|I]; [injection I as <- _; now destruct Ne|]. destruct (quietb e') eqn:Q; [|exfalso; exact (unsaid_not _ _ _ S I)].
      destruct (IH S I) as (t1 & txt & x & t2 & E & N & Z). exists (RSay k' e' :: t1), txt, x, t2. rewrite E. split; [reflexivity|]. split; [exact N|]. cbn [conn flat_map wire1 app]. now rewrite quiet_conn.
  - destruct I as [I|I]; [discriminate I|]. destruct (quietb e') eqn:Q; [|exfalso; exact (unsaid_not _ _ _ S I)].
    destruct (IH S I) as (t1 & txt & x & t2 & E & N & Z). exists (ROf e' :: t1), txt, x, t2. rewrite E. split; [reflexivity|]. split; [exact N|]. cbn [conn flat_map wire1 app]. now rewrite quiet_conn.
  - destruct I as [I|I]; [discriminate I|]. destruct (IH S I) as (t1 & txt & x & t2 & E & N & Q). exists (RTake p n :: t1), txt, x, t2. rewrite E. auto.
Qed.
(** The frames of a response come after it is made. *)
Lemma said_late rt s t0 src t3 k e : RRun rt s -> rt = t0 ++ RMake src :: t3 -> len (makes t0) = k -> In (RSay k e) rt -> In (RSay k e) t3.
Proof.
  intros R E L I. rewrite E in I. apply in_app_or in I as [I|[I|I]]; [exfalso|discriminate I|exact I]. apply in_split in I as (a & b & ->).
  rewrite E, <- app_assoc in R. cbn [app] in R. pose proof (say_made _ _ _ _ _ R) as Q. rewrite makes_app, length_app in L. lia.
Qed.
Lemma had_same c c' j : iread Server c' = [] -> had2 (c ++ c') j = had2 c j.
Proof. intros Z. unfold had2, took2. change (other (from_ true)) with Server. now rewrite iread_app, Z, app_nil_r. Qed.
(** With the stream rule, [Prompt] does what [Grounded2] does. *)
Theorem prompt_safe rt : Conf21 v r pol limit rt -> By_filing rt -> Own_source rt -> Prompt rt -> ~ Astray rt.
Proof.
  intros C F O P (p & n & k & T & (i & S) & N). pose proof (conf21_consistent _ _ _ _ _ C) as Co. pose proof C as ((s & R) & _).
  pose proof (filed_same _ _ _ _ _ _ R (Co Client) S (F _ _ T)) as <-. destruct (octet_made _ _ _ _ R (ex_intro _ n S)) as (src & t0 & M). pose proof (O _ _ _ _ _ S M) as ->.
  destruct M as (t3 & E & L). destruct S as (a & txt & x & b & kd & Ea & K & La).
  assert (Is : In (RSay k (ISay Server txt x)) t3) by (refine (said_late _ _ _ _ _ _ _ R E L _); rewrite Ea; apply in_or_app; right; now left).
  pose proof (P _ _ _ E) as Sn. rewrite L in Sn. destruct (soon_ok _ _ _ Sn Is) as (t1 & txt' & x' & t2 & E3 & Nt & Z).
  assert (E' : rt = (t0 ++ RMake (Some n) :: t1) ++ RSay k (ISay Server txt' x') :: t2) by (rewrite E, E3, <- app_assoc; reflexivity).
  destruct (said_in_run _ _ _ _ R (ltac:(rewrite E'; apply in_or_app; right; now left) : In (RSay k (ISay Server txt' x')) rt)) as [Cr _].
  cbn in Cr. destruct (kind_of x') as [[i' kd']|] eqn:K'; [|discriminate Cr].
  pose proof (said_heard _ _ _ _ _ _ _ _ C E' Nt K') as H.
  assert (Sp : Spoken rt (at2 (conn (t0 ++ RMake (Some n) :: t1))) k i').
  { exists (t0 ++ RMake (Some n) :: t1), txt', x', t2, kd'. split; [exact E'|]. split; [exact K'|]. destruct txt'; [now destruct Nt|]. cbn [List.length]. lia. }
  assert (Mk : Made rt k (Some n) t0) by (exists t3; split; [exact E|exact L]).
  pose proof (O _ _ _ _ _ Sp Mk) as Q. injection Q as <-.
  rewrite conn_app in H. change (conn (RMake (Some n) :: t1)) with (conn t1) in H. rewrite (had_same _ _ _ Z) in H.
  apply N. exists t0. split; [exact Mk|]. assert (Ec : conn rt = conn t0 ++ conn (RMake (Some n) :: t3)) by (rewrite E, conn_app; reflexivity).
  refine (had_begun (conn t0) (conn (RMake (Some n) :: t3)) s _ _ _ H); rewrite <- Ec; [exact (rrun_i _ _ R)|exact (Co Server)].
Qed.

(** ** The guarantee *)
Theorem duty_safe rt : Conf21 v r pol limit rt -> By_filing rt -> Own_source rt -> Grounded2 rt \/ Prompt rt -> forall a b, rt = a ++ b -> Safe2 a.
Proof.
  intros C F O G. apply (prefix_safe _ C). destruct G as [G|G]; [|exact (prompt_safe _ C F O G)].
  pose proof (conf21_consistent _ _ _ _ _ C) as Co. destruct C as ((s & R) & _). exact (own_fine _ _ R Co G O F).
Qed.

(** ** Where the desync is *)
(** A used octet of a response made for its request before the client had
    begun that request. *)
Definition Early (t : list rev2) : Prop := exists p n k t0, Takes t p n /\ Octet t p k /\ Made t k (Some n) t0 /\ ~ Begun2 n (conn t0).
Theorem early_viol rt : Conf21 v r pol limit rt -> Early rt -> Viol2 rt.
Proof.
  intros C (p & n & k & t0 & T & Ok & M & B). unfold Viol2. rewrite (conf21_verdict _ _ _ _ _ C). exists p, n, k. split; [exact T|]. split; [exact Ok|].
  intros (t1 & M1 & B1). destruct (made_one _ _ _ _ _ _ M M1) as [_ <-]. exact (B B1).
Qed.
Theorem viol_exact rt : Conf21 v r pol limit rt -> By_filing rt -> Own_source rt -> (Viol2 rt <-> Early rt).
Proof.
  intros C F O. split; [|exact (early_viol _ C)]. unfold Viol2. rewrite (conf21_verdict _ _ _ _ _ C). pose proof (conf21_consistent _ _ _ _ _ C) as Co. destruct C as ((s & R) & _).
  intros (p & n & k & T & (i & S) & N). pose proof (filed_same _ _ _ _ _ _ R (Co Client) S (F _ _ T)) as ->.
  destruct (octet_made _ _ _ _ R (ex_intro _ i S)) as (src & t0 & M). pose proof (O _ _ _ _ _ S M) as ->.
  exists p, i, k, t0. split; [exact T|]. split; [now exists i|]. split; [exact M|]. intros B. apply N. exists t0. split; [exact M|exact B].
Qed.
Theorem viol_client rt : Conf21 v r pol limit rt -> Own_source rt -> Grounded2 rt -> (Viol2 rt <-> exists p n k i, Takes rt p n /\ Spoken rt p k i /\ i <> n).
Proof.
  intros C O G. unfold Viol2. rewrite (conf21_verdict _ _ _ _ _ C). pose proof (conf21_consistent _ _ _ _ _ C) as Co. destruct C as ((s & R) & _). split.
  - intros (p & n & k & T & (i & S) & N). exists p, n, k, i. split; [exact T|]. split; [exact S|]. intros ->.
    destruct (octet_made _ _ _ _ R (ex_intro _ n S)) as (src & t0 & M). pose proof (O _ _ _ _ _ S M) as ->. apply N. exists t0. split; [exact M|].
    destruct M as (t3 & E & _). assert (Ec : conn rt = conn t0 ++ conn t3) by (rewrite E, conn_app; reflexivity).
    refine (had_begun _ (conn t3) s _ _ _ (G _ _ _ E)); rewrite <- Ec; [exact (rrun_i _ _ R)|exact (Co Server)].
  - intros (p & n & k & i & T & S & Ne). exists p, n, k. split; [exact T|]. split; [now exists i|]. intros (t0 & M & _).
    pose proof (O _ _ _ _ _ S M) as Q. injection Q as ->. now apply Ne.
Qed.
End Conform.

(** ** Every server that keeps the rules *)
Theorem servers_safe c v r pol limit : FSServer.Two.ServersM c v r pol limit
  (fun t => forall rt s, conn rt = t -> RRun rt s -> By_filing rt -> Own_source rt -> Grounded2 rt \/ Prompt rt -> forall a b, rt = a ++ b -> Safe2 a).
Proof.
  apply FSServer.Two.servers2_msg. intros t C _ _ rt s E R F O G. refine (duty_safe v r pol limit rt _ F O G). split; [now exists s|now rewrite E].
Qed.

(** ** Examples, on the connection of [FSH2Use]: two GETs, answered in the
      other order *)
Fixpoint promptg (n : nat) (t : list rev2) : bool := match t with [] => true | RMake _ :: l => soon n l && promptg (S n) l | _ :: l => promptg n l end.
Lemma promptg_ok t : forall t0, promptg (len (makes t0)) t = true -> forall t1 src t2, t = t1 ++ RMake src :: t2 -> soon (len (makes (t0 ++ t1))) t2 = true.
Proof.
  induction t as [|e t IH]; intros t0 G t1 src t2 E; [destruct t1; discriminate E|]. destruct t1 as [|e1 t1]; injection E as -> E.
  - subst t. cbn [promptg] in G. apply andb_true_iff in G as [G _]. now rewrite app_nil_r.
  - replace (t0 ++ e1 :: t1) with ((t0 ++ [e1]) ++ t1) by (now rewrite <- app_assoc). refine (IH (t0 ++ [e1]) _ t1 src t2 E).
    rewrite makes_app, length_app. destruct e1 as [s0|k e|e|p n]; cbn [promptg] in G.
    + apply andb_true_iff in G as [_ G]. change (len (makes [RMake s0])) with 1. now rewrite Nat.add_1_r.
    + change (len (makes [RSay k e])) with 0. now rewrite Nat.add_0_r.
    + change (len (makes [ROf e])) with 0. now rewrite Nat.add_0_r.
    + change (len (makes [RTake p n])) with 0. now rewrite Nat.add_0_r.
Qed.
Lemma prompt_ok t : promptg 0 t = true -> Prompt t.
Proof. intros G t0 src t3 E. exact (promptg_ok t [] G t0 src t3 E). Qed.

(** Every condition is met, and the content of both responses is used. *)
Theorem right_safe v r : FSH2Entry.MessageConf21 HFH2Fields.base v r lims tops right_ /\ By_filing right_ /\ Uses_stream right_ /\ Own_source right_ /\ Grounded2 right_ /\ Prompt right_ /\
  Takes right_ 24 3 /\ Takes right_ 45 1 /\ forall a b, right_ = a ++ b -> Safe2 a.
Proof.
  assert (E : conn right_ = pair_c) by (vm_compute; reflexivity). assert (C : Conf21 v r lims tops right_) by (split; [apply TRMade2Ex.goes_run; vm_compute; reflexivity|rewrite E; apply crossing_conf]).
  assert (F : By_filing right_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source right_) by (apply ownb_ok; vm_compute; reflexivity).
  assert (G : Grounded2 right_) by (apply TRMade2Ex.grounded_ok; vm_compute; reflexivity).
  split; [split; [exact C|rewrite E; split; [exact FSH2Resp.asks_pair|exact FSH2Resp.answers_pair]]|]. split; [exact F|]. split; [exact (proj1 (filing_is _ _ _ _ _ C) F)|]. split; [exact O|]. split; [exact G|].
  split; [apply prompt_ok; vm_compute; reflexivity|]. split; [vm_compute; tauto|]. split; [vm_compute; tauto|]. exact (duty_safe _ _ _ _ _ C F O (or_introl G)).
Qed.

(** Both responses made before anything is said: both ends go by the
    stream, and the response on stream 3 was made before the client began
    the request there. *)
Definition early_ := TRMade2Ex.put_next pair_c 0 lane_ [Some 3; Some 1] (TRMade2Ex.use 24 45 3 ++ TRMade2Ex.use 45 66 1).
Theorem timing_needed v r : FSH2Entry.MessageConf21 HFH2Fields.base v r lims tops early_ /\ By_filing early_ /\ Own_source early_ /\ Takes early_ 24 3 /\
  ~ Grounded2 early_ /\ ~ Prompt early_ /\ Early early_ /\ Viol2 early_.
Proof.
  assert (E : conn early_ = pair_c) by (vm_compute; reflexivity). assert (C : Conf21 v r lims tops early_) by (split; [apply TRMade2Ex.goes_run; vm_compute; reflexivity|rewrite E; apply crossing_conf]).
  assert (F : By_filing early_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source early_) by (apply ownb_ok; vm_compute; reflexivity).
  assert (A : Astray early_) by (apply (TRMade2Ex.astray_at _ 24 3 3); [vm_compute; tauto|vm_compute; reflexivity]).
  assert (X : Viol2 early_) by (unfold Viol2; rewrite (conf21_verdict _ _ _ _ _ C); exact A).
  split; [split; [exact C|rewrite E; split; [exact FSH2Resp.asks_pair|exact FSH2Resp.answers_pair]]|]. split; [exact F|]. split; [exact O|]. split; [vm_compute; tauto|].
  split; [intros G; pose proof (conf21_consistent _ _ _ _ _ C) as Co; destruct C as ((s & R) & _); exact (own_fine _ _ R Co G O F A)|].
  split; [intros P; exact (prompt_safe _ _ _ _ _ C F O P A)|]. split; [exact (proj1 (viol_exact _ _ _ _ _ C F O) X)|exact X].
Qed.

(** The same, of a server that keeps the rules. *)
Theorem no_timing_server v r : ~ FSServer.Two.ServersM HFH2Fields.base v r lims tops (fun t => forall rt s, conn rt = t -> RRun rt s -> By_filing rt -> Own_source rt -> (exists p n, Takes rt p n) -> ~ Viol2 rt).
Proof.
  rewrite FSServer.Two.servers2_msg. intros H. destruct (timing_needed v r) as (((R & _) & _) & F & O & T & _ & _ & _ & X). destruct R as (s & R).
  exact (H pair_c (crossing_conf v r) FSH2Resp.asks_pair FSH2Resp.answers_pair early_ s ltac:(vm_compute; reflexivity) R F O (ex_intro _ 24 (ex_intro _ 3 T)) X).
Qed.
