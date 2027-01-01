(** * SK-Q7-T44: three HTTP/2 connections that the domain is asked about

    The report (docs/sk-q7-t41.md) goes through what the domain of the
    three guarantees is said to leave out.  Each of these is one connection;
    none says that the model holds all that the target domain does:

    - [tunnel2_safe]: a CONNECT that is answered 200, and DATA both ways
      after it.  [SKH2Duty.duty_safe] holds of it: every prefix is safe.
      [Conf21] says nothing of the method, and [MessageConf21] leaves the
      messages of a CONNECT out of its rules but not out of its domain;
    - [early2_safe]: a request that is written, and that arrives, before
      the server has said anything at all.  [SKH2Duty.duty_safe] holds of it
      too.  It is given [Conf21], not [MessageConf21], and nothing of TLS:
      that early data is such a run is not shown;
    - [held2_viol]: a GET that is made again with If-None-Match is
      answered 304, and the client takes the content of the first response
      for it, written down as a second use of the same octets.  RFC 9111
      §4.3.3 and §4.3.4 let a cache use what it has stored; how a cache
      chooses and validates is not here, nor that its use must be written
      down so.  The
      connection conforms, messages and all, and the server keeps every
      condition of [SKH2Duty.duty_safe]; [SKH2Duty.Uses_stream] is what
      fails, and the verdict of SD 2.2 is a desync.  SD 2.2 as it is
      frozen does not know of a leave to use stored content again, so
      this marks where the criterion stops, and is not counted as a NO.

    No definition of FS or of SD is changed.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFWebTarget HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Into HFXH2Ex TRFreeTwo TRFreeRun TRUnits TRUnits2 TRMade2 TRMade2Ex FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp FSH2Entry SKH2Duty.
From FvHttp Require HFH2Fields HFH2Message HFH2Frames HFH2Examples.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).
Local Abbreviation base := HFH2Fields.base.
Import HFH2Fields HFH2Message HFH2Frames.

Local Ltac there := apply conf_there; [vm_compute; reflexivity|intros who; destruct who; match goal with |- context [fits (?v _) (?r _) _ _] => destruct (v _), (r _) end; vm_compute; reflexivity].

(** ** A tunnel *)
Definition dial_ : bytes := map o [66; 7] ++ B "CONNECT" ++ auth (B "a:1").
Definition tunnel_c : list iev := run_ (hello ++ pass_ Client 0 (HFXH2Ex.head_ 1 4 dial_) ++ pass_ Server 0 (HFXH2Ex.head_ 1 4 HFXH2Ex.ok_) ++
  pass_ Client 0 (HFXH2Ex.data_ 1 0 (B "up")) ++ pass_ Server 0 (HFXH2Ex.data_ 1 0 (B "dn")) ++ pass_ Client 0 (HFXH2Ex.data_ 1 1 []) ++ pass_ Server 0 (HFXH2Ex.data_ 1 1 (B "x")) ++ pass_ Server 0 (bye_ 1) ++ pass_ Client 0 (bye_ 0)).
Definition tunnel2 : list rev2 := put_next tunnel_c (first_answer tunnel_c) (fun _ => 0) [Some 1] (use 34 55 1).
Definition dials : list field := [(B ":method", s_CONNECT); (B ":authority", B "a:1")].
Lemma dial_valid : valid base (Request s_CONNECT) dials.
Proof.
  HFH2Examples.valid_section dials (@nil field). split; [reflexivity|]. right. split; [reflexivity|]. left.
  split; [reflexivity|]. split; [reflexivity|]. exists (B "a:1"). split; [reflexivity|]. split; [apply matchb_spec; vm_compute; reflexivity|]. vm_compute. discriminate.
Qed.
Lemma tunnel_msgs : Asks base tunnel_c /\ Answers base tunnel_c.
Proof.
  split.
  - intros i. destruct (Nat.eq_dec i 1) as [->|N1].
    + replace (said_on Client 1 tunnel_c) with [Head false dials; Chunk false (B "up"); Chunk true []] by (vm_compute; reflexivity).
      split; [intros f fs rest [= <- <- <-]; exists s_CONNECT; exact dial_valid|]. intros _ N. destruct N. vm_compute. reflexivity.
    + rewrite (said_quiet [1] Client i tunnel_c); [split; discriminate|vm_compute; reflexivity|]. intros [<-|[]]; auto.
  - intros i m. destruct (Nat.eq_dec i 1) as [->|N1].
    + replace (heard_on Server 1 tunnel_c) with [Head false dials; Chunk false (B "up"); Chunk true []] by (vm_compute; reflexivity).
      intros _ M N. destruct N. vm_compute in M. injection M as <-. reflexivity.
    + rewrite (said_quiet [1] Server i tunnel_c); [intros X; discriminate X|vm_compute; reflexivity|]. intros [<-|[]]; auto.
Qed.
Theorem tunnel2_safe v r : MessageConf21 base v r lims tops tunnel2 /\ FSH2Msg.method_of (said_on Client 1 (conn tunnel2)) = Some s_CONNECT /\
  (exists d, In (Chunk false d) (said_on Client 1 (conn tunnel2)) /\ d <> []) /\ (exists p, Takes tunnel2 p 1) /\
  By_filing tunnel2 /\ Own_source tunnel2 /\ Grounded2 tunnel2 /\ forall a b, tunnel2 = a ++ b -> Safe2 a.
Proof.
  assert (E : conn tunnel2 = tunnel_c) by (vm_compute; reflexivity).
  assert (C : Conf21 v r lims tops tunnel2) by (split; [apply goes_run; vm_compute; reflexivity|rewrite E; there]).
  assert (F : By_filing tunnel2) by (apply filedb_ok; vm_compute; reflexivity). assert (S : Own_source tunnel2) by (apply ownb_ok; vm_compute; reflexivity).
  assert (G : Grounded2 tunnel2) by (apply grounded_ok; vm_compute; reflexivity).
  split; [split; [exact C|rewrite E; exact tunnel_msgs]|]. split; [vm_compute; reflexivity|]. split; [exists (B "up"); split; [vm_compute; tauto|discriminate]|]. split; [exists 34; vm_compute; tauto|].
  split; [exact F|]. split; [exact S|]. split; [exact G|]. exact (duty_safe _ _ _ _ _ C F S (or_introl G)).
Qed.

(** ** A request before the server has said anything *)
Definition early_c : list iev := run_ (pass_ Client magic_len (settings_ 5) ++ get1 ++ pass_ Server 0 (settings_ 5) ++ pass_ Client 0 acks_ ++ pass_ Server 0 acks_ ++
  pass_ Server 0 (HFXH2Ex.head_ 1 4 HFXH2Ex.ok_) ++ pass_ Server 0 (HFXH2Ex.data_ 1 1 (B "hi")) ++ pass_ Server 0 (bye_ 1) ++ pass_ Client 0 (bye_ 0)).
Definition early2 : list rev2 := put_next early_c (first_answer early_c) (fun _ => 0) [Some 1] (use 24 45 1).
Theorem early2_safe v r : Conf21 v r lims tops early2 /\ (exists a b, conn early2 = a ++ b /\ heard_on Server 1 a <> [] /\ isaid Server a = []) /\ (exists p, Takes early2 p 1) /\
  By_filing early2 /\ Own_source early2 /\ Grounded2 early2 /\ forall a b, early2 = a ++ b -> Safe2 a.
Proof.
  assert (E : conn early2 = early_c) by (vm_compute; reflexivity).
  assert (C : Conf21 v r lims tops early2) by (split; [apply goes_run; vm_compute; reflexivity|rewrite E; there]).
  assert (F : By_filing early2) by (apply filedb_ok; vm_compute; reflexivity). assert (S : Own_source early2) by (apply ownb_ok; vm_compute; reflexivity).
  assert (G : Grounded2 early2) by (apply grounded_ok; vm_compute; reflexivity).
  set (n := length (run_ (pass_ Client magic_len (settings_ 5) ++ get1))).
  split; [exact C|]. split; [exists (firstn n (conn early2)), (skipn n (conn early2)); split; [symmetry; apply firstn_skipn|]; split; [vm_compute; discriminate|vm_compute; reflexivity]|]. split; [exists 24; vm_compute; tauto|].
  split; [exact F|]. split; [exact S|]. split; [exact G|]. exact (duty_safe _ _ _ _ _ C F S (or_introl G)).
Qed.

(** ** Content that is taken again after a 304 *)
Definition tag_ : bytes := map o [34; 120; 34].
Definition asks_a : list act := hello ++ get1.
Definition asks_b : list act := asks_a ++ pass_ Server 0 (HFXH2Ex.head_ 1 4 (HFXH2Ex.ok_ ++ map o [98; 3] ++ tag_)) ++ pass_ Server 0 (HFXH2Ex.data_ 1 1 (B "hi")) ++
  pass_ Client 0 (HFXH2Ex.head_ 3 5 (HFXH2Ex.get_ ++ first_ ++ map o [105; 3] ++ tag_)).
Definition held_c : list iev := run_ (asks_b ++ pass_ Server 0 (HFXH2Ex.head_ 3 5 (map o [139; 190])) ++ pass_ Server 0 (bye_ 3) ++ pass_ Client 0 (bye_ 0)).
Definition lane3 (a : nat) : nat := if a <? 50 then 0 else 1.
(** The second response is made when the second request is there.  The
    client uses each response for its own request, and the two octets of
    "hi" for the second request as well. *)
Definition held2 : list rev2 := let a := length (run_ asks_a) in let b := length (run_ asks_b) in
  label lane3 [] (firstn a held_c) ++ RMake (Some 1) :: label lane3 (firstn a held_c) (firstn (b - a) (skipn a held_c)) ++
  RMake (Some 3) :: label lane3 (firstn b held_c) (skipn b held_c) ++ use 24 50 1 ++ use 50 61 3 ++ use 48 50 3.
Definition tagged (a : bytes) : list field := status_ a ++ [(B "etag", tag_)].
Definition again : list field := get_by (B "a") ++ [(B "if-none-match", tag_)].
Lemma again_valid : valid base (Request (B "GET")) again.
Proof.
  HFH2Examples.valid_section (get_by (B "a")) [(B "if-none-match", tag_)].
  split; [reflexivity|]. left. split; [discriminate|]. split; [apply matchb_spec; reflexivity|]. exists (B "http"), (B "/"). split; [reflexivity|]. split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
  left. split; [left; reflexivity|]. split; [left; apply matchb_spec; reflexivity|]. constructor; [apply matchb_spec; reflexivity|constructor].
Qed.
Lemma tagged_ok d : response base (B "GET") 200 (tagged (B "200")) [Head false (tagged (B "200")); Chunk true d].
Proof.
  split.
  - HFH2Examples.valid_section (status_ (B "200")) [(B "etag", tag_)]. exists (B "200"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [reflexivity|discriminate].
  - split; [lia|]. split; [reflexivity|]. exists [], false, [Chunk true d]. split; [reflexivity|]. split; [constructor|]. split; [apply LastData|]. split; [unfold trailer_free; lia|]. intros n [N _]. exfalso. apply N. reflexivity.
Qed.
Lemma not_modified : response base (B "GET") 304 (tagged (B "304")) [Head true (tagged (B "304"))].
Proof.
  split.
  - HFH2Examples.valid_section (status_ (B "304")) [(B "etag", tag_)]. exists (B "304"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [reflexivity|discriminate].
  - split; [lia|]. split; [reflexivity|]. exists [], true, []. split; [reflexivity|]. split; [constructor|]. split; [reflexivity|]. split; [intros _ fin fs []|]. reflexivity.
Qed.
Lemma held_msgs : Asks base held_c /\ Answers base held_c.
Proof.
  split.
  - intros i. destruct (Nat.eq_dec i 1) as [->|N1]; [|destruct (Nat.eq_dec i 3) as [->|N3]].
    + replace (said_on Client 1 held_c) with [Head true (get_by (B "a"))] by (vm_compute; reflexivity). split; [intros f fs rest [= <- <- <-]; exists (B "GET"); apply get_valid; auto|]. intros _ _. eexists _, _. apply get_request. auto.
    + replace (said_on Client 3 held_c) with [Head true again] by (vm_compute; reflexivity). split; [intros f fs rest [= <- <- <-]; exists (B "GET"); exact again_valid|]. intros _ _. exists (B "GET"), again.
      split; [exact again_valid|]. exists true, []. split; [reflexivity|]. split; [reflexivity|]. intros n [N _]. exfalso. apply N. reflexivity.
    + rewrite (said_quiet [1; 3] Client i held_c); [split; discriminate|vm_compute; reflexivity|]. intros [<-|[<-|[]]]; auto.
  - intros i m. destruct (Nat.eq_dec i 1) as [->|N1]; [|destruct (Nat.eq_dec i 3) as [->|N3]].
    + replace (said_on Server 1 held_c) with [Head false (tagged (B "200")); Chunk true (B "hi")] by (vm_compute; reflexivity). replace (heard_on Server 1 held_c) with [Head true (get_by (B "a"))] by (vm_compute; reflexivity).
      intros _ M _. replace m with (B "GET") by (vm_compute in M; injection M as <-; reflexivity). eexists _, _. apply tagged_ok.
    + replace (said_on Server 3 held_c) with [Head true (tagged (B "304"))] by (vm_compute; reflexivity). replace (heard_on Server 3 held_c) with [Head true again] by (vm_compute; reflexivity).
      intros _ M _. replace m with (B "GET") by (vm_compute in M; injection M as <-; reflexivity). eexists _, _. exact not_modified.
    + rewrite (said_quiet [1; 3] Server i held_c); [intros X; discriminate X|vm_compute; reflexivity|]. intros [<-|[<-|[]]]; auto.
Qed.
Theorem held2_viol v r : MessageConf21 base v r lims tops held2 /\ Own_source held2 /\ Grounded2 held2 /\
  (exists fs, field_values (B "if-none-match") fs = [tag_] /\ said_on Client 3 (conn held2) = [Head true fs]) /\
  (exists fs, field_values (B ":status") fs = [B "304"] /\ field_values (B "etag") fs = [tag_] /\ said_on Server 3 (conn held2) = [Head true fs]) /\
  Takes held2 48 1 /\ Takes held2 48 3 /\ ~ Uses_stream held2 /\ Viol2 held2.
Proof.
  assert (E : conn held2 = held_c) by (vm_compute; reflexivity).
  assert (C : Conf21 v r lims tops held2) by (split; [apply goes_run; vm_compute; reflexivity|rewrite E; there]).
  assert (S : Own_source held2) by (apply ownb_ok; vm_compute; reflexivity).
  assert (G : Grounded2 held2) by (apply grounded_ok; vm_compute; reflexivity).
  assert (D : Viol2 held2) by (apply (proj2 (conf21_verdict _ _ _ _ _ C)), (astray_at _ 48 3 1); [vm_compute; tauto|vm_compute; reflexivity]).
  split; [split; [exact C|rewrite E; exact held_msgs]|]. split; [exact S|]. split; [exact G|].
  split; [exists again; split; [reflexivity|rewrite E; vm_compute; reflexivity]|]. split; [exists (tagged (B "304")); split; [reflexivity|]; split; [reflexivity|rewrite E; vm_compute; reflexivity]|].
  split; [vm_compute; tauto|]. split; [vm_compute; tauto|]. split; [|exact D]. intros U.
  exact (proj1 (duty_safe _ _ _ _ _ C (proj2 (filing_is _ _ _ _ _ C) U) S (or_introl G) held2 [] (eq_sym (app_nil_r _))) D).
Qed.
