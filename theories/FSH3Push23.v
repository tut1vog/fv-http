(** * FS-VI-B, FS111 to FS114 (file FSH3Push23): SD 2.3 as a candidate, for
      pushes over HTTP/3

    [FSH3Push] has the facts and the deeds in four readings of when a
    promised request is there.  Here is what the readings have to do with
    one another, what the candidate says of the beginnings of an execution,
    and how it stands to SD 2.2.

    FS111, the readings:
    - [make_send], [send_use], [told_use]: what is right by [RMake] is right
      by [RSend], and that by [RUse]; what is right by [RTold] is right by
      [RUse].  [RTold] and [RSend] are not comparable ([FSH3Push23Ex]);
    - [make_exact], [send_exact], [told_exact]: what each has that [RUse] or
      [RSend] has not: a response made before its promise ([Made_early]),
      written before it ([Sent_early]), or used before the client had read
      it ([Used_blind]), and for the rest right;
    - [EverAstray]: no time is asked: some promise, at any time, will do.
      It is no candidate.  [use_is]: [RUse] has a wrong source exactly where
      some beginning of the execution has one by it.  So [RUse] is the
      weakest of the readings that a later promise cannot repair, and it
      has to be taken from nowhere else: it is what "used for a request
      that is not there" says when it is said at each moment.

    FS113, beginnings:
    - [fixed_use]: once an octet is used, whether its source is right is
      settled, in all four readings; [astray_stays]: a later promise, or
      anything else, repairs nothing.  [FSH3Push.stays23] has it of the
      whole desync.  [idle_stays]: and what is not a use, or a source,
      breaks nothing.

    FS112, the candidate: [Viol23], [Pending23], [Safe23], in the reading
    [RUse].  [Pending] is as in SD 2.2: an end of a message that is open
    ([FSJoinState.Open_end]).  [Waiting] and [Unproved] are states of the
    client, and are apart from it: content of a push stream has come and no
    promise has, or one has and its fields are not decoded.
    [waiting_silent]: a stream of which nothing is used has no wrong source.
    That nothing is used is a premise of its own: neither state says so, and
    neither excludes a desync that is there already.
    [decode_silent], [take_silent]: a decoding or a use leaves the open ends
    as they are.  [FSH3Push23Ex.waits_here]: each of the two states is there
    in some safe execution.

    FS114, SD 2.2:
    - [old], [old_run]: what SD 2.2 can hold of an execution: pushed
      responses are then events of the connection with no source, and uses
      of them, or for them, are left out;
    - [split22]: the wrong sources of the candidate are those of SD 2.2 and
      those of the pushes, in every reading, for any execution.  Over HTTP/2
      there was a third part ([FSPush23.Clash]), and here there is none: a
      Push ID is not a stream number;
    - [new], [old_new], [new_same]: every execution of SD 2.2 is one of the
      candidate, and its sources are wrong in the one where they are in the
      other.

    The relay: [relay23h_exact], [relay23h_stays]: a client with pushes, and
    connections of any kind upstream.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackDecode HFQpackSection HFXH3Free HFXH3Units HFXH3Plays HFXH3Life HFXBackH3 HFXH3End HXMade3 TRCommon TRGate TRDesync TRBreach TRUnits TRUnits3 TRSpots TRConn3 TRDesyncThree TRExact3 TRBreach3 TRMade3 TRRelay TRDesyncPair TRSides TRLink TRPrefix TRLinks FSJoin FSJoinGap FSFinal FSH3Side FSH3Push.
From FvHttp Require FSJoinState.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := FSH3Push.conn.
Local Abbreviation makes := FSH3Push.makes.
Local Abbreviation Octet := FSH3Push.Octet.
Local Abbreviation Made := FSH3Push.Made.
Local Abbreviation Takes := FSH3Push.Takes.

(** ** FS111: the readings, next to one another *)
Lemma at_more i a b : at_octet i (conn a) <= at_octet i (conn (a ++ b)).
Proof. rewrite conn_app, at_octet_app. lia. Qed.
(** An octet is used after it is written. *)
Lemma put_taken t s i p n k a b : QRun t s -> t = a ++ QTake i p n :: b -> Octet t i p k -> Octet a i p k.
Proof.
  intros R E (a' & txt & u & fs & b' & E' & L). assert (I : p < at_octet i (conn a)).
  { rewrite E in R. change (QTake i p n :: b) with ([QTake i p n] ++ b) in R. rewrite app_assoc in R. destruct (qrun_front _ _ _ R) as (s0 & R0). destruct (qrun_front _ _ _ R0) as (s1 & R1).
    destruct (takes_at _ _ i p n R0) as (c & d & Ec & _ & I & _); [apply in_or_app; right; now left|]. pose proof (carried _ _ (crun_x _ _ (qrun_c _ _ R1)) AtServer i) as K.
    assert (C : conn a = conn (c ++ QTake i p n :: d)) by (rewrite <- Ec, conn_app; cbn; now rewrite app_nil_r). assert (I' : In_message (heard AtClient i (xs (conn a))) p) by (refine (heard_more _ _ _ _ _ _ I); rewrite C; apply conn_app). apply in_message_low in I'.
    unfold at_octet. pose proof (ca_le _ _ _ _ K) as Le. rewrite (ca_txt _ _ _ _ K) in Le. pose proof (ca_took _ _ _ _ K) as Tk. cbn [opposite] in Tk. lia. }
  rewrite E in E'. symmetry in E'. apply app_eq_app in E' as (x & [[A B]|[A B]]).
  - subst a'. pose proof (at_more i a x). lia.
  - destruct x as [|y x]; [cbn in B; injection B as B _; discriminate B|]. injection B as <- _. exists a', txt, u, fs, x. auto.
Qed.
Lemma right_dec r t s i p k n : QRun t s -> Octet t i p k -> RightQ r t i p k n \/ ~ RightQ r t i p k n.
Proof.
  intros R O. destruct (octet_made _ _ _ _ _ R O) as (src & t0 & M). destruct src as [x|]; [destruct (tx_dec x n) as [->|N]|]; [destruct (ready_dec r t i p n t0) as [Y|Y]; [left; now exists t0|]| |]; right; intros (t1 & M1 & Y'); destruct (made_one _ _ _ _ _ _ M M1) as [E E']; [subst; auto|congruence|discriminate E].
Qed.
(** Made for the Push ID, and the promise was not there yet: when it was
    made, when the octet was written, or, read by the client, when it was
    used. *)
Definition Made_early (t : list qev) (i p k q : nat) : Prop := exists t0, Made t k (Some (TPush q)) t0 /\ ~ Promised q (conn t0).
Definition Sent_early (t : list qev) (i p k q : nat) : Prop := exists a e b, t = a ++ e :: b /\ Holds i p a e /\ ~ Promised q (conn a).
Definition Used_blind (t : list qev) (i p q : nat) : Prop := exists a n b, t = a ++ QTake i p n :: b /\ ~ (Promised q (conn a) /\ Told q (conn a)).
Lemma promised_in q t a b : t = a ++ b -> Promised q (conn a) -> Promised q (conn t).
Proof. intros ->. rewrite conn_app. apply promised_stays. Qed.
Theorem make_send t s i p k n : QRun t s -> Octet t i p k -> (RightQ RMake t i p k n <-> RightQ RSend t i p k n /\ forall q, n = TPush q -> ~ Made_early t i p k q).
Proof.
  intros R O. split.
  - intros (t0 & M & Y). split.
    + exists t0. split; [exact M|]. destruct n as [j|q]; [exact Y|]. destruct Y as [K N]. split; [exact K|]. cbn in *. intros (a & e & b & E & H & Z). destruct (made_before _ _ _ _ _ _ _ _ _ _ R E H O M) as (c & ->). apply N. intros P. apply Z. rewrite conn_app. now apply promised_stays.
    + intros q -> (t1 & M1 & Z). destruct (made_one _ _ _ _ _ _ M M1) as [_ <-]. destruct Y as [_ N]. exact (N Z).
  - intros ((t0 & M & Y) & Z). exists t0. split; [exact M|]. destruct n as [j|q]; [exact Y|]. destruct Y as [K _]. split; [exact K|]. intros N. apply (Z q eq_refl). now exists t0.
Qed.
Theorem send_use t s i p k n : QRun t s -> Octet t i p k -> (RightQ RSend t i p k n <-> RightQ RUse t i p k n /\ forall q, n = TPush q -> ~ Sent_early t i p k q).
Proof.
  intros R O. split.
  - intros (t0 & M & Y). split.
    + exists t0. split; [exact M|]. destruct n as [j|q]; [exact Y|]. destruct Y as [K N]. split; [exact K|]. cbn in *. intros (a & e & b & E & (n & ->) & Z). apply N. destruct (put_taken _ _ _ _ _ _ _ _ R E O) as (a' & txt & u & fs & b' & -> & L).
      exists a', (QPut k (CX (XSay AtServer i txt u fs))), (b' ++ QTake i p n :: b). split; [rewrite E, <- app_assoc; reflexivity|]. split; [now exists k, txt, u, fs|]. intros P. apply Z. rewrite conn_app. now apply promised_stays.
    + intros q -> Z. destruct Y as [_ N]. exact (N Z).
  - intros ((t0 & M & Y) & Z). exists t0. split; [exact M|]. destruct n as [j|q]; [exact Y|]. destruct Y as [K _]. split; [exact K|]. exact (Z q eq_refl).
Qed.
Theorem told_use t s i p k n : QRun t s -> Takes t i p n -> (RightQ RTold t i p k n <-> RightQ RUse t i p k n /\ forall q, n = TPush q -> ~ Used_blind t i p q).
Proof.
  intros R T. split.
  - intros (t0 & M & Y). split.
    + exists t0. split; [exact M|]. destruct n as [j|q]; [exact Y|]. destruct Y as [[K K'] N]. split; [exact K|]. cbn in *. intros (a & e & b & E & H & Z). apply N. exists a, e, b. tauto.
    + intros q -> (a & m & b & E & Z). destruct Y as [_ N]. apply N. exists a, (QTake i p m), b. split; [exact E|]. split; [now exists m|exact Z].
  - intros ((t0 & M & Y) & Z). exists t0. split; [exact M|]. destruct n as [j|q]; [exact Y|]. destruct Y as [K _]. assert (L : ~ Late RTold t i p q t0) by (intros (a & e & b & E & (n & ->) & N); apply (Z q eq_refl); now exists a, n, b).
    split; [|exact L]. destruct (takes_at _ _ _ _ _ R T) as (a & b & E & _). destruct (known_dec RTold q (conn a)) as [Kn|Kn]; [rewrite E, conn_app; now apply known_stays|]. destruct L. exists a, (QTake i p (TPush q)), b. eauto.
Qed.
(** The wrong sources of each. *)
Definition Early_by (Bad : list qev -> nat -> nat -> nat -> nat -> Prop) (t : list qev) (r : when) : Prop := exists i p q k, Takes t i p (TPush q) /\ Octet t i p k /\ RightQ r t i p k (TPush q) /\ Bad t i p k q.
Lemma exact_by (Bad : list qev -> nat -> nat -> nat -> nat -> Prop) r r' t s : QRun t s ->
  (forall i p k n, Takes t i p n -> Octet t i p k -> (RightQ r t i p k n <-> RightQ r' t i p k n /\ forall q, n = TPush q -> ~ Bad t i p k q)) -> (forall i p k q, Bad t i p k q \/ ~ Bad t i p k q) ->
  (AstrayQ r t <-> AstrayQ r' t \/ Early_by Bad t r').
Proof.
  intros R H D. split.
  - intros (i & p & n & k & T & O & N). destruct (right_dec r' _ _ _ _ _ n R O) as [Y|Y]; [right|left; now exists i, p, n, k]. destruct n as [j|q]; [destruct N; apply H; auto; split; [exact Y|discriminate]|].
    exists i, p, q, k. repeat (split; [assumption|]). destruct (D i p k q) as [B|B]; [exact B|]. destruct N. apply H; auto. split; [exact Y|]. now intros q' [= <-].
  - intros [(i & p & n & k & T & O & N)|(i & p & q & k & T & O & Y & B)]; [exists i, p, n, k|exists i, p, (TPush q), k]; (split; [exact T|]; split; [exact O|]); intros X; apply H in X as [X Z]; auto. exact (Z q eq_refl B).
Qed.
Lemma made_early_dec t s i p k q : QRun t s -> Octet t i p k -> Made_early t i p k q \/ ~ Made_early t i p k q.
Proof.
  intros R O. destruct (octet_made _ _ _ _ _ R O) as (src & t0 & M). destruct (promised_dec q (conn t0)) as [P|P]; [right; intros (t1 & M1 & N); now destruct (made_one _ _ _ _ _ _ M M1) as [_ <-]|].
  destruct src as [x|]; [destruct (tx_dec x (TPush q)) as [->|N]; [left; now exists t0|]|]; right; intros (t1 & M1 & _); destruct (made_one _ _ _ _ _ _ M M1) as [E _]; congruence.
Qed.
Theorem make_exact t s : QRun t s -> (AstrayQ RMake t <-> AstrayQ RSend t \/ exists i p q k, Takes t i p (TPush q) /\ Octet t i p k /\ RightQ RSend t i p k (TPush q) /\ Made_early t i p k q).
Proof.
  intros R. split.
  - intros (i & p & n & k & T & O & N). destruct (right_dec RSend _ _ _ _ _ n R O) as [Y|Y]; [right|left; now exists i, p, n, k]. destruct n as [j|q]; [destruct N; apply (make_send _ _ _ _ _ _ R O); split; [exact Y|discriminate]|].
    exists i, p, q, k. repeat (split; [assumption|]). destruct (made_early_dec _ _ i p k q R O) as [B|B]; [exact B|]. destruct N. apply (make_send _ _ _ _ _ _ R O). split; [exact Y|]. now intros q' [= <-].
  - intros [(i & p & n & k & T & O & N)|(i & p & q & k & T & O & Y & B)]; [exists i, p, n, k|exists i, p, (TPush q), k]; (split; [exact T|]; split; [exact O|]); intros X; apply (make_send _ _ _ _ _ _ R O) in X as [X Z]; [exact (N X)|exact (Z q eq_refl B)].
Qed.
Theorem send_exact t s : QRun t s -> (AstrayQ RSend t <-> AstrayQ RUse t \/ Early_by Sent_early t RUse).
Proof. intros R. apply (exact_by _ _ _ _ s R); [intros i p k n _ O; exact (send_use _ _ _ _ _ _ R O)|]. intros i p k q. exact (late_dec RSend t i p q []). Qed.
Theorem told_exact t s : QRun t s -> (AstrayQ RTold t <-> AstrayQ RUse t \/ Early_by (fun t i p _ => Used_blind t i p) t RUse).
Proof.
  intros R. apply (exact_by _ _ _ _ s R); [intros i p k n T _; exact (told_use _ _ _ _ _ _ R T)|]. intros i p _ q. destruct (late_dec RTold t i p q []) as [(a & e & b & E & (n & ->) & N)|N]; [left; now exists a, n, b|right].
  intros (a & n & b & E & Z). apply N. exists a, (QTake i p n), b. split; [exact E|]. split; [now exists n|exact Z].
Qed.
Corollary astray_chain t s : QRun t s -> (AstrayQ RUse t -> AstrayQ RSend t) /\ (AstrayQ RSend t -> AstrayQ RMake t) /\ (AstrayQ RUse t -> AstrayQ RTold t).
Proof. intros R. rewrite (make_exact _ _ R), (told_exact _ _ R), (send_exact _ _ R). tauto. Qed.

(** ** FS113: once used, settled *)
Theorem fixed_use r t t' s i p n k : QRun (t ++ t') s -> Takes t i p n -> Octet t i p k -> (RightQ r (t ++ t') i p k n <-> RightQ r t i p k n).
Proof.
  intros R T O. destruct (qrun_front _ _ _ R) as (s0 & R0). destruct (octet_made _ _ _ _ _ R0 O) as (src & t0 & M). pose proof (made_more _ t' _ _ _ M) as M'. split; intros (t1 & M1 & Y).
  - destruct (made_one _ _ _ _ _ _ M' M1) as [E <-]. subst src. exists t0. split; [exact M|]. apply (used_ready _ _ _ _ _ _ _ _ R0 T); [|now exists k]. intros Z. exact (ready_missing _ _ _ _ _ _ Y (missing_more _ _ t' _ _ _ _ Z)).
  - destruct (made_one _ _ _ _ _ _ M M1) as [E <-]. subst src. exists t0. split; [exact M'|]. exact (ready_more _ _ _ _ _ _ _ _ O Y).
Qed.
Theorem astray_stays r t t' s : QRun (t ++ t') s -> AstrayQ r t -> AstrayQ r (t ++ t').
Proof. intros R (i & p & n & k & T & O & N). exists i, p, n, k. split; [now apply takes_more|]. split; [now apply octet_more|]. now rewrite (fixed_use _ _ _ _ _ _ _ _ R T O). Qed.
(** Where nothing more is used, nothing more is wrong, whatever else
    happens. *)
Theorem idle_stays r t t' s : QRun (t ++ t') s -> (forall i p n, ~ Takes t' i p n) -> ~ D_unsourced (Took3 (wc t)) (Unsent3 (wc t)) -> (AstrayQ r (t ++ t') <-> AstrayQ r t).
Proof.
  intros R N Nu. split; [|now apply (astray_stays r t t' s)]. destruct (qrun_front _ _ _ R) as (s0 & R0). intros (i & p & n & k & T & O & Z). apply in_app_or in T as [T|T]; [|destruct (N _ _ _ T)].
  destruct (takes_at _ _ _ _ _ R0 T) as (a & b & E & L & I & _). destruct (heard_put _ _ i p R0 Nu L) as (k0 & O0); [refine (heard_more _ _ _ _ _ _ I); rewrite E; apply conn_app|].
  pose proof (octet_one _ _ _ _ _ O (octet_more _ t' _ _ _ O0)) as ->. exists i, p, n, k0. split; [exact T|]. split; [exact O0|]. now rewrite <- (fixed_use _ _ _ _ _ _ _ _ R T O0).
Qed.

(** *** A promise at any time *)
Definition EverAstray (t : list qev) : Prop := exists i p n k, Takes t i p n /\ Octet t i p k /\
  ~ exists t0, Made t k (Some n) t0 /\ match n with TReq j => Opened j (conn t0) | TPush q => Promised q (conn t) end.
Theorem use_is t s : QRun t s -> (AstrayQ RUse t <-> exists a b, t = a ++ b /\ EverAstray a).
Proof.
  intros R. split.
  - intros (i & p & n & k & T & O & N). destruct (octet_made _ _ _ _ _ R O) as (src & t0 & M).
    assert (Whole_ : (forall t1, Made t k (Some n) t1 -> ~ match n with TReq j => Opened j (conn t1) | TPush q => Promised q (conn t) end) -> exists a b, t = a ++ b /\ EverAstray a).
    { intros Z. exists t, []. split; [now rewrite app_nil_r|]. exists i, p, n, k. split; [exact T|]. split; [exact O|]. intros (t1 & M1 & P). exact (Z _ M1 P). }
    destruct n as [j|q]; [apply Whole_; intros t1 M1 P; apply N; now exists t1|]. destruct (late_dec RUse t i p q t0) as [(a & e & b & E & (n & ->) & Z)|L].
    + assert (D : src = Some (TPush q) \/ src <> Some (TPush q)) by (destruct src as [x|]; [destruct (tx_dec x (TPush q)) as [->|X]; [now left|right; congruence]|right; discriminate]).
      destruct D as [->|D]; [|apply Whole_; intros t1 M1 _; apply D; exact (proj1 (made_one _ _ _ _ _ _ M M1))]. exists (a ++ [QTake i p n]), b. split; [rewrite <- app_assoc; exact E|]. exists i, p, n, k. split; [apply in_or_app; right; now left|].
      split; [apply octet_more; exact (put_taken _ _ _ _ _ _ _ _ R E O)|]. intros (t1 & M1 & P). pose proof (made_more _ b _ _ _ M1) as M2. rewrite <- app_assoc in M2. cbn [app] in M2. rewrite <- E in M2. destruct (made_one _ _ _ _ _ _ M M2) as [Q _]. injection Q as <-.
      apply Z. rewrite conn_app in P. cbn in P. now rewrite app_nil_r in P.
    + apply Whole_. intros t1 M1 P. apply N. exists t1. split; [exact M1|]. split; [exact P|]. destruct (made_one _ _ _ _ _ _ M M1) as [_ <-]. exact L.
  - intros (a & b & -> & i & p & n & k & T & O & N). apply (astray_stays _ _ _ _ R). destruct (qrun_front _ _ _ R) as (s0 & R0). exists i, p, n, k. split; [exact T|]. split; [exact O|]. intros (t0 & M & Y). apply N. exists t0. split; [exact M|]. destruct n as [j|q]; [exact Y|]. exact (proj1 Y).
Qed.

(** ** FS112: the candidate *)
Definition Viol23 (t : list qev) : Prop := Desync_on (side23 RUse t).
Definition Open23 (t : list qev) : Prop := FSJoinState.Open_end (side3 (lw t)).
Definition Pending23 (t : list qev) : Prop := ~ Viol23 t /\ Open23 t.
Definition Safe23 (t : list qev) : Prop := ~ Viol23 t /\ ~ Open23 t.
Theorem apart23 t : ~ (Viol23 t /\ Pending23 t) /\ ~ (Viol23 t /\ Safe23 t) /\ ~ (Pending23 t /\ Safe23 t).
Proof. unfold Pending23, Safe23. tauto. Qed.
Theorem viol_stays t t' s : QRun (t ++ t') s -> Good3 (wc (t ++ t')) -> Viol23 t -> Viol23 (t ++ t').
Proof. apply stays23. Qed.

(** *** What the client knows is not what it has done *)
(** Content has come on the push stream of a Push ID, and no promise of it
    was read. *)
Definition Waiting (t : list qev) (i q : nat) : Prop := Push_seen (conn t) i q /\ (exists p, In_message (heard AtClient i (xs (conn t))) p) /\ ~ Told q (conn t).
(** A promise was read, at index [j] of stream [h], and its fields are not
    decoded. *)
Definition Opened_at (h j : nat) (t : list qev) : Prop := exists s fs f, In (QDecode j (Deliver s fs f)) t /\ stream s = h.
Definition Unproved (t : list qev) (q : nat) : Prop := Told q (conn t) /\ forall h j txt blk, nth_error (heard AtClient h (xs (conn t))) j = Some (txt, UFrame (FPromise q blk)) -> ~ Opened_at h j t.
Theorem waiting_ends t t' i q : Waiting (t ++ t') i q -> ~ Told q (conn t).
Proof. intros (_ & _ & N) T. apply N. rewrite conn_app. now apply told_stays. Qed.
(** They are of what was read.  A use is none of that, and the wrong
    sources are of the uses. *)
Theorem waiting_silent r t i : (forall p n, ~ Takes t i p n) -> ~ exists p n k, Takes t i p n /\ Octet t i p k /\ ~ RightQ r t i p k n.
Proof. intros N (p & n & k & T & _). exact (N _ _ T). Qed.
Lemma lw_app a b : lw (a ++ b) = lw a ++ lw b. Proof. unfold lw. now rewrite lanes_app, map_app. Qed.
(** To read or to decode a promise, and to use something, is not an act on
    the messages: [Pending] is as it was. *)
Theorem open_silent t t' : lanes t' = [] -> (Open23 (t ++ t') <-> Open23 t).
Proof. intros E. unfold Open23. rewrite lw_app. assert (L : lw t' = []) by (unfold lw; now rewrite E). now rewrite L, app_nil_r. Qed.
Corollary decode_silent t j op : Open23 (t ++ [QDecode j op]) <-> Open23 t. Proof. now apply open_silent. Qed.
Corollary take_silent t i p n : Open23 (t ++ [QTake i p n]) <-> Open23 t. Proof. now apply open_silent. Qed.

(** *** An intermediary *)
Lemma few23 r t : g_run (engine23 r) t -> exists l, forall x p, Is_made (side23 r t) x p -> In (x, p) l.
Proof.
  intros _. exists (flat_map (fun e => match e with QPut _ (CX (XSay AtServer i _ _ _)) => map (pair i) (seq 0 (at_octet i (conn t))) | _ => [] end) t). intros i p M.
  assert (O : exists k, Octet t i p k) by (destruct M as [(l & x & k & t0 & O & _)|(k & src & t0 & O & _)]; now exists k). destruct O as (k & O). pose proof (octet_low _ _ _ _ O) as L. destruct O as (a & txt & u & fs & b & E & _).
  apply in_flat_map. exists (QPut k (CX (XSay AtServer i txt u fs))). split; [rewrite E; apply in_or_app; right; now left|]. apply in_map, in_seq. lia.
Qed.
Theorem wider23h r : Wider (engine23 r) (side23 r).
Proof. constructor; cbn [engine23 g_side g_run g_ev g_L g_X]; try (intros; assumption); [tauto|]. exact (few23 r). Qed.
Section Relay.
Variables (r : when) (up : engine) (sup : list (g_ev up) -> side (g_L up) (g_X up)).
Hypothesis Lu : Lawful up.
Hypothesis Lu' : Lawful (with_side up sup).
Theorem relay23h_exact t : JRun (engine23 r) up t -> Goods (engine23 r) up t -> (Core (FL_facts (engine23 r) up (side23 r) sup t) <-> ~ FL_desync (engine23 r) up (side23 r) sup t).
Proof. exact (finalg_exact _ _ _ _ (lawful23 r) Lu (lawful23 r) Lu' (wider23h r) t). Qed.
Theorem relay23h_stays t t' : JRun (engine23 r) up (t ++ t') -> Goods (engine23 r) up (t ++ t') -> FL_desync (engine23 r) up (side23 r) sup t -> FL_desync (engine23 r) up (side23 r) sup (t ++ t').
Proof. exact (finalg_stays _ _ _ _ (lawful23 r) Lu (lawful23 r) Lu' (wider23h r) t t'). Qed.
End Relay.

(** ** FS114: next to SD 2.2 *)
Definition old1 (e : qev) : list wev := match e with
  | QMake (Some (TReq i)) => [WOf (MMake (Some i))] | QMake _ => [WOf (MMake None)]
  | QPut k e => [WOf (if carries e then MPut k e else MConn e)] | QConn e => [WOf (MConn e)] | QDecode j op => [WOf (MConn (CX (XDec AtClient op j)))]
  | QTake i p (TReq n) => if on_request i then [WTake i p n] else [] | QTake _ _ _ => [] end.
Definition old (t : list qev) : list wev := flat_map old1 t.
Lemma old_app a b : old (a ++ b) = old a ++ old b. Proof. apply flat_map_app. Qed.
Theorem old_conn t : TRMade3.conn (old t) = conn t.
Proof.
  unfold TRMade3.conn. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite old_app, inner_app, under_app, IH, conn_app. f_equal.
  destruct e as [[[i|q]|]|k e|e|j op|i p [n|q]]; try reflexivity; cbn -[on_request]; [destruct (carries e); reflexivity|destruct (on_request i); reflexivity].
Qed.
Lemma old_makes t : len (HXMade3.makes (inner (old t))) = len (makes t).
Proof.
  induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite old_app, inner_app, HXMade3.makes_app, makes_app, !length_app, IH. f_equal.
  destruct e as [[[i|q]|]|k e|e|j op|i p [n|q]]; try reflexivity; cbn -[on_request]; [destruct (carries e); reflexivity|destruct (on_request i); reflexivity].
Qed.
Lemma carries_less e : carries e = true -> carriesq e = true.
Proof. destruct e as [[[] i txt u fs| | | | | | | |]| |]; try discriminate. cbn -[on_request]. unfold reply_lane. intros H. apply andb_true_iff in H as [-> ->]. reflexivity. Qed.
Theorem old_run t s : QRun t s -> WRun (old t) s.
Proof.
  induction 1 as [|t s src R IH L N|t s k e s' R IH S C L|t s e s' R IH S C|t s j op R IH L|t s i p n R IH Lv L I Nm]; [constructor|..]; rewrite old_app; cbn [old flat_map app]; rewrite app_nil_r; pose proof (wrun_m _ _ IH) as M.
  - destruct src as [[i|q]|]; cbn [old1]; refine (W_of _ _ _ _ IH _); constructor; try assumption; try discriminate. intros j [= <-]. exact (N _ eq_refl).
  - cbn [old1]. refine (W_of _ _ _ _ IH _). destruct (carries e) eqn:Ce; [refine (MR_put _ _ _ _ _ M S Ce _); now rewrite old_makes|exact (MR_conn _ _ _ _ M S Ce)].
  - cbn [old1]. refine (W_of _ _ _ _ IH _). refine (MR_conn _ _ _ _ M S _). destruct (carries e) eqn:Ce; [|reflexivity]. rewrite (carries_less _ Ce) in C. discriminate C.
  - cbn [old1]. refine (W_of _ _ _ _ IH _). refine (MR_conn _ s (CX (XDec AtClient op j)) s M _ eq_refl). constructor. now constructor.
  - cbn [old1]. destruct n as [n|q]; [|now rewrite app_nil_r]. destruct (on_request i) eqn:Rq; [|now rewrite app_nil_r]. destruct Nm as [Rn B]. apply W_take; try assumption; [now apply Nat.eqb_eq|now rewrite old_conn|now rewrite old_conn].
Qed.
Lemma old_takes t i p n : TRMade3.Takes (old t) i p n <-> Takes t i p (TReq n) /\ is_req i.
Proof.
  unfold TRMade3.Takes, Takes, old. rewrite in_flat_map. split.
  - intros (e & I & H). destruct e as [[[i'|q]|]|k e|e|j op|i' p' [n'|q]]; cbn -[on_request] in H; try (destruct H as [H|[]]; discriminate H); try destruct H. destruct (on_request i') eqn:Rq; [|destruct H]. destruct H as [H|[]]. injection H as -> -> ->. split; [exact I|now apply Nat.eqb_eq].
  - intros [I Rq]. exists (QTake i p (TReq n)). split; [exact I|]. cbn -[on_request]. unfold on_request. rewrite (proj2 (Nat.eqb_eq _ _) Rq). now left.
Qed.
Lemma old_inner_split t : forall m1 x m2, inner (old t) = m1 ++ x :: m2 -> exists a e b, t = a ++ e :: b /\ inner (old a) = m1 /\ inner (old [e]) = [x].
Proof.
  induction t as [|e t IH]; intros m1 x m2 E; [destruct m1; discriminate E|]. assert (D : inner (old [e]) = [] \/ exists y, inner (old [e]) = [y]) by (destruct e as [[[i|q]|]|k e|e|j op|i p [n|q]]; cbn -[on_request]; eauto; destruct (on_request i); cbn -[on_request]; auto).
  change (e :: t) with ([e] ++ t) in E. rewrite old_app, inner_app in E. destruct D as [D|(y & D)]; rewrite D in E; cbn [app] in E.
  - destruct (IH _ _ _ E) as (a & e' & b & -> & L & X). exists (e :: a), e', b. split; [reflexivity|]. split; [|exact X]. change (e :: a) with ([e] ++ a). now rewrite old_app, inner_app, D, L.
  - destruct m1 as [|y' m1]; injection E as -> E; [exists [], e, t; auto|]. destruct (IH _ _ _ E) as (a & e' & b & -> & L & X). exists (e :: a), e', b. split; [reflexivity|]. split; [|exact X]. change (e :: a) with ([e] ++ a). now rewrite old_app, inner_app, D, L.
Qed.
Lemma old_octet t i p k s : QRun t s -> is_req i -> (TRMade3.Octet (inner (old t)) i p k <-> Octet t i p k).
Proof.
  intros R Rq. split.
  - intros (m1 & txt & u & fs & m2 & E & L). apply old_inner_split in E as (a & e & b & -> & <- & X). change (under (inner (old a))) with (TRMade3.conn (old a)) in L. rewrite old_conn in L.
    destruct e as [[[i'|q]|]|k' e|e|j op|i' p' [n|q]]; cbn -[on_request] in X; try discriminate X; [|destruct (on_request i'); discriminate X]. destruct (carries e) eqn:C; cbn -[on_request] in X; [|discriminate X]. injection X as -> ->. exists a, txt, u, fs, b. auto.
  - intros (a & txt & u & fs & b & E & L). destruct (put_known _ _ _ _ _ _ R E) as [_ C]. assert (C' : carries (CX (XSay AtServer i txt u fs)) = true) by (change (on_request i && message_frame u = true); change (reply_lane i && message_frame u = true) in C; apply andb_true_iff in C as [_ ->]; unfold on_request; now rewrite (proj2 (Nat.eqb_eq _ _) Rq)).
    exists (inner (old a)), txt, u, fs, (inner (old b)). change (under (inner (old a))) with (TRMade3.conn (old a)). rewrite old_conn. split; [|exact L]. rewrite E. change (QPut k (CX (XSay AtServer i txt u fs)) :: b) with ([QPut k (CX (XSay AtServer i txt u fs))] ++ b). rewrite !old_app, !inner_app. cbn [old flat_map old1]. rewrite C'. reflexivity.
Qed.
Lemma old_made t k n t0 : Made t k (Some (TReq n)) t0 -> TRMade3.Made (inner (old t)) k (Some n) (inner (old t0)).
Proof. intros (b & -> & L). exists (inner (old b)). change (QMake (Some (TReq n)) :: b) with ([QMake (Some (TReq n))] ++ b). rewrite !old_app, !inner_app, old_makes. auto. Qed.
Lemma old_made_back t k n m0 : TRMade3.Made (inner (old t)) k (Some n) m0 -> exists t0, Made t k (Some (TReq n)) t0 /\ m0 = inner (old t0).
Proof.
  intros (m3 & E & L). apply old_inner_split in E as (a & e & b & -> & <- & X). rewrite old_makes in L. destruct e as [[[i|q]|]|k' e|e|j op|i p [n'|q]]; cbn -[on_request] in X; try discriminate X; try (destruct (carries e); discriminate X); try (destruct (on_request i); discriminate X). injection X as ->. exists a. split; [now exists b|reflexivity].
Qed.
(** The uses that SD 2.2 has no place for: of a push stream, or for a Push
    ID. *)
Definition Push_use (i : nat) (n : tx) : Prop := ~ is_req i \/ exists q, n = TPush q.
Definition PushAstray (r : when) (t : list qev) : Prop := exists i p n k, Push_use i n /\ Takes t i p n /\ Octet t i p k /\ ~ RightQ r t i p k n.
Theorem split22 r t s : QRun t s -> (AstrayQ r t <-> Astray_open (old t) \/ PushAstray r t).
Proof.
  intros R. assert (Same : forall i p k n, RightQ r t i p k (TReq n) <-> Right_open (inner (old t)) k n).
  { intros i p k n. split.
    - intros (t0 & M & O). exists (inner (old t0)). split; [now apply old_made|]. change (under (inner (old t0))) with (TRMade3.conn (old t0)). now rewrite old_conn.
    - intros (m0 & M & O). apply old_made_back in M as (t0 & M & ->). exists t0. split; [exact M|]. change (under (inner (old t0))) with (TRMade3.conn (old t0)) in O. now rewrite old_conn in O. }
  split.
  - intros (i & p & n & k & T & O & N). destruct n as [n|q]; [|right; exists i, p, (TPush q), k; split; [right; now exists q|auto]]. destruct (Nat.eq_dec (i mod 4) 0) as [Rq|Rq]; [left|right; exists i, p, (TReq n), k; split; [now left|auto]].
    exists i, p, n, k. split; [now apply old_takes|]. split; [now apply (old_octet _ _ _ _ _ R Rq)|]. now rewrite <- (Same i p).
  - intros [(i & p & n & k & T & O & N)|(i & p & n & k & _ & T & O & N)]; [|exists i, p, n, k; auto]. apply old_takes in T as [T Rq]. apply (old_octet _ _ _ _ _ R Rq) in O. exists i, p, (TReq n), k. split; [exact T|]. split; [exact O|]. now rewrite Same.
Qed.
(** With no such use the two are the same, in every reading, whatever is
    promised. *)
Corollary no_push_same r t s : QRun t s -> (forall i p n, Takes t i p n -> ~ Push_use i n) -> (AstrayQ r t <-> Astray_open (old t)).
Proof. intros R N. rewrite (split22 r _ _ R). split; [|tauto]. intros [A|(i & p & n & k & U & T & _)]; [exact A|destruct (N _ _ _ T U)]. Qed.

(** *** Every execution of SD 2.2 is there *)
Definition new1 (e : wev) : qev := match e with WOf (MMake src) => QMake (option_map TReq src) | WOf (MPut k e) => QPut k e | WOf (MConn e) => QConn e | WTake i p n => QTake i p (TReq n) end.
(** A frame that a server puts on a stream of its own, and that only a push
    stream may have, is of no response of SD 2.2. *)
Definition No_stray_frame (c : list cev) : Prop := forall e, In e c -> carriesq e = true -> carries e = true.
Definition new (t : list wev) : list qev := map new1 t.
Lemma new_conn t : conn (new t) = TRMade3.conn t.
Proof.
  unfold TRMade3.conn. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). unfold new in *. rewrite map_app, conn_app, IH, inner_app, under_app. f_equal. destruct e as [[src|k e|e]|i p n]; reflexivity.
Qed.
Lemma new_makes t : makes (new t) = map (option_map TReq) (HXMade3.makes (inner t)).
Proof.
  induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). unfold new in *. rewrite map_app, makes_app, IH, inner_app, HXMade3.makes_app, map_app. f_equal. destruct e as [[src|k e|e]|i p n]; reflexivity.
Qed.
Theorem new_run t s : WRun t s -> No_stray_frame (TRMade3.conn t) -> QRun (new t) s.
Proof.
  intros W. induction W as [|t s e s' W IH M|t s i p n W IH Lv Ri Rn I B]; intros N; [constructor|..]; unfold new; rewrite map_app; fold (new t); unfold TRMade3.conn in N; rewrite inner_app, under_app in N.
  - specialize (IH (fun x I => N x (in_or_app _ _ _ (or_introl I)))). pose proof (wrun_m _ _ W) as M0. remember (inner t ++ [e]) as l eqn:El. destruct M as [|m s0 src M L Nm|m s0 k x s1 M S C L|m s0 x s1 M S C]; [destruct (inner t); discriminate El|..]; apply app_inj_tail in El as [-> <-]; rewrite (crun_det _ _ _ (under_run _ _ M) (under_run _ _ M0)) in *; cbn [map new1].
    + constructor; [exact IH|exact L|]. intros i E. destruct src as [j|]; [|discriminate E]. injection E as ->. exact (Nm _ eq_refl).
    + refine (QR_put _ _ _ _ _ IH S (carries_less _ C) _). now rewrite new_makes, length_map.
    + refine (QR_conn _ _ _ _ IH S _). destruct (carriesq x) eqn:Cq; [|reflexivity]. rewrite (N x) in C; [discriminate C|apply in_or_app; right; now left|exact Cq].
  - cbn [map new1]. cbn in N. rewrite app_nil_r in N. apply QR_take; [now apply IH|exact Lv|now apply req_reply|now rewrite new_conn|]. split; [exact Rn|now rewrite new_conn].
Qed.
Theorem old_new t s : WRun t s -> old (new t) = t.
Proof.
  induction 1 as [|t s e s' W IH M|t s i p n W IH _ Ri _ _ _]; [reflexivity|..]; unfold new; rewrite map_app, old_app; fold (new t); rewrite IH; f_equal.
  - remember (inner t ++ [e]) as l eqn:El. destruct M as [|m s0 src M _ _|m s0 k x s1 M _ C _|m s0 x s1 M _ C]; [destruct (inner t); discriminate El|..]; apply app_inj_tail in El as [_ <-]; [now destruct src| |reflexivity]. cbn -[on_request]. now rewrite C.
  - cbn -[on_request]. unfold on_request. rewrite (proj2 (Nat.eqb_eq _ _) Ri). reflexivity.
Qed.
Theorem new_same r t s : WRun t s -> No_stray_frame (TRMade3.conn t) -> QRun (new t) s /\ conn (new t) = TRMade3.conn t /\ (AstrayQ r (new t) <-> Astray_open t).
Proof.
  intros W N. pose proof (new_run _ _ W N) as R. split; [exact R|]. split; [apply new_conn|]. rewrite (no_push_same r _ _ R), (old_new _ _ W); [reflexivity|].
  intros i p n T U. unfold FSH3Push.Takes, new in T. apply in_map_iff in T as ([[src|k e|e]|i' p' n'] & E & I); try discriminate E. injection E as -> -> <-. destruct U as [U|(q & E)]; [|discriminate E]. exact (U (proj1 (take_heard _ _ _ _ _ W I))).
Qed.
