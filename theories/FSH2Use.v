(** * FS-II-B, FS38: the conformance of HTTP/2 under SD 2.1, and how to
      use it

    [Conf21]: an execution [TRMade2.RRun], as SD 2.1 takes it, whose
    connection conforms.  It says nothing of what a response was made for
    or used for:

    - [conf21_onto]: every connection that conforms carries any source;
    - [conf21_open]: at every level and under every reading there is one
      connection with three executions, each of them [Conf21].  One has no
      SD 2.1 desync.  In one the source is of another request and the use
      goes by the stream; in one the source is right and the use does not
      go by the stream; each of these two is a desync.  So no conformance
      here has [~ Astray], [~ Desync_plus], [TRMade2.By_filing] or
      [TRMade2.Own_source] in it;
    - [conf21_verdict]: with both ends conforming, SD 2.1's desync is
      [Astray] and nothing else, under every reading.

    For SK, a proposition of each of the three kinds:

    - [Within v r P], [Within21 v r P]: of every run under one choice;
      [within_mono], [within21_mono];
    - [all_formal], [all_formal21]: of every run under every formal
      reading, each end having its own.  It is the same as of those under
      [Len] at both ends, for these have the runs of the others;
    - [given21]: of the runs that also meet a condition [C], which is kept
      apart from conformance.

    For DELTA: [ends_fit]: an end shown to conform by itself makes a
    connection that conforms with every other that does.  No axiom, and
    no definition of SD is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Into HFXH2Ex TRFreeTwo TRFreeRun TRUnits TRUnits2 TRMade2 TRMade2Ex FSH2Dom FSH2Src FSH2Local FSH2Conf.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).

Definition Conf21 v r pol limit (rt : list rev2) : Prop := (exists s, RRun rt s) /\ Conf v r pol limit (conn rt).
Theorem conf21_onto v r pol limit t : Conf v r pol limit t -> forall src, Conf21 v r pol limit (lift src t) /\ conn (lift src t) = t.
Proof. intros C src. pose proof C as ((s & R) & _). destruct (lift_run src _ _ R) as (R2 & E). split; [|exact E]. split; [now exists s|now rewrite E]. Qed.
Theorem conf21_consistent v r pol limit rt : Conf21 v r pol limit rt -> forall who, Consistent who (conn rt).
Proof. intros (_ & C). exact (conf_consistent _ _ _ _ _ C). Qed.
Theorem conf21_verdict v r pol limit rt : Conf21 v r pol limit rt -> (Desync_plus rt <-> Astray rt).
Proof. intros C. pose proof (conf21_consistent _ _ _ _ _ C) as Co. destruct C as ((s & R) & _). exact (sound_desync _ _ R Co). Qed.
(** Refusals left out, it is over a [WRun] ([FSH2Src]). *)
Theorem conf21_wired v r pol limit rt : Conf21 v r pol limit rt -> exists h w s, WRun HFHpack.arbitrary (Z.max (limit Client) (limit Server)) h w /\ RRun (drop_ rt) s /\ conn (drop_ rt) = map shape h /\ (Astray (drop_ rt) <-> Astray rt).
Proof.
  intros ((s & R) & C). destruct (conf_wired _ _ _ _ _ C) as (h & w & W & _ & E). destruct (drop_run _ _ R) as (s' & R' & _). exists h, w, s'. split; [exact W|]. split; [exact R'|]. split; [now rewrite drop_conn, E|exact (proj2 (proj2 (proj2 (drop_same rt))))].
Qed.

(** ** One connection, three executions *)
Definition filedb (t : list rev2) : bool := forallb (fun e => match e with RTake p n => heldb (took2 (conn t) false) n p | _ => true end) t.
Lemma filedb_ok t : filedb t = true -> By_filing t.
Proof. intros F p n T. exact (heldb_ok _ _ _ (proj1 (forallb_forall _ _) F _ T)). Qed.
Definition ownb (t : list rev2) : bool := forallb (fun e => match e with
  | RSay k (ISay Server _ x) => match kind_of x, nth_error (makes t) k with Some (i, _), Some (Some j) => i =? j | _, _ => false end | _ => true end) t.
Lemma made_nth t k src t0 : Made t k src t0 -> nth_error (makes t) k = Some src.
Proof. intros (t3 & -> & L). rewrite makes_app, nth_error_app2 by lia. rewrite L, Nat.sub_diag. reflexivity. Qed.
Lemma ownb_ok t : ownb t = true -> Own_source t.
Proof.
  intros F p k i src t0 (a & txt & x & b & kd & E & K & _) M. apply made_nth in M. assert (I : In (RSay k (ISay Server txt x)) t) by (rewrite E; apply in_or_app; right; now left).
  pose proof (proj1 (forallb_forall _ _) F _ I) as Q. cbn beta iota in Q. rewrite K, M in Q. destruct src as [j|]; [|discriminate Q]. apply Nat.eqb_eq in Q. now subst.
Qed.
(** Two GETs, answered in the other order, on a connection that begins
    with SETTINGS and ends with GOAWAY. *)
Definition pair_ : list act := hello ++ get1 ++ pass_ Client 0 (HFXH2Ex.head_ 3 5 (HFXH2Ex.get_ ++ auth (B "b"))) ++
  pass_ Server 0 (HFXH2Ex.head_ 3 4 HFXH2Ex.ok_) ++ pass_ Server 0 (HFXH2Ex.data_ 3 1 (B "ho")) ++ pass_ Server 0 (HFXH2Ex.head_ 1 4 HFXH2Ex.ok_) ++ pass_ Server 0 (HFXH2Ex.data_ 1 1 (B "hi")) ++ pass_ Server 0 (bye_ 3) ++ pass_ Client 0 (bye_ 0).
Definition pair_c : list iev := run_ pair_.
Lemma crossing_conf v r : Conf v r lims tops pair_c.
Proof. apply conf_there; [vm_compute; reflexivity|]. intros who. destruct who, (v _), (r _); vm_compute; reflexivity. Qed.
Fixpoint first_answer (c : list iev) : nat := match c with [] => 0 | e :: r => if carries2 e then 0 else S (first_answer r) end.
(** The server's octets from 24 on are the response on stream 3, and from
    45 on that on stream 1. *)
Definition lane_ (a : nat) : nat := if a <? 45 then 0 else 1.
Definition pair_x (src : list (option nat)) (uses : list rev2) : list rev2 := put_next pair_c (first_answer pair_c) lane_ src uses.
Definition right_ := pair_x [Some 3; Some 1] (use 24 45 3 ++ use 45 66 1).
Definition wrong_source := pair_x [Some 1; Some 1] (use 24 45 3 ++ use 45 66 1).
Definition wrong_use := pair_x [Some 3; Some 1] (use 24 45 1 ++ use 45 66 1).
Theorem conf21_open v r : exists t, Conf v r lims tops t /\
  (exists rt, conn rt = t /\ Conf21 v r lims tops rt /\ Grounded2 rt /\ By_filing rt /\ Own_source rt /\ (exists p n, Takes rt p n) /\ ~ Astray rt /\ ~ Desync_plus rt) /\
  (exists rt, conn rt = t /\ Conf21 v r lims tops rt /\ Grounded2 rt /\ By_filing rt /\ ~ Own_source rt /\ Astray rt /\ Desync_plus rt) /\
  (exists rt, conn rt = t /\ Conf21 v r lims tops rt /\ Grounded2 rt /\ ~ By_filing rt /\ Own_source rt /\ Astray rt /\ Desync_plus rt).
Proof.
  assert (Mk : forall rt, goes_r rt = true -> conn rt = pair_c -> Conf21 v r lims tops rt) by (intros rt G E; split; [exact (goes_run _ G)|rewrite E; apply crossing_conf]).
  assert (C1 : Conf21 v r lims tops right_) by (apply Mk; vm_compute; reflexivity). assert (C2 : Conf21 v r lims tops wrong_source) by (apply Mk; vm_compute; reflexivity). assert (C3 : Conf21 v r lims tops wrong_use) by (apply Mk; vm_compute; reflexivity).
  assert (Fine : forall rt, Conf21 v r lims tops rt -> Grounded2 rt -> Own_source rt -> By_filing rt -> ~ Astray rt) by (intros rt C G O F; pose proof (conf21_consistent _ _ _ _ _ C) as Co; destruct C as ((s & R) & _); exact (own_fine _ _ R Co G O F)).
  exists pair_c. split; [apply crossing_conf|]. split; [|split].
  - exists right_. assert (G : Grounded2 right_) by (apply grounded_ok; vm_compute; reflexivity). assert (F : By_filing right_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source right_) by (apply ownb_ok; vm_compute; reflexivity).
    split; [vm_compute; reflexivity|]. split; [exact C1|]. split; [exact G|]. split; [exact F|]. split; [exact O|]. split; [exists 24, 3; vm_compute; tauto|]. rewrite (conf21_verdict _ _ _ _ _ C1). split; exact (Fine _ C1 G O F).
  - exists wrong_source. assert (G : Grounded2 wrong_source) by (apply grounded_ok; vm_compute; reflexivity). assert (F : By_filing wrong_source) by (apply filedb_ok; vm_compute; reflexivity).
    assert (A : Astray wrong_source) by (apply (astray_at _ 24 3 3); [vm_compute; tauto|vm_compute; reflexivity]).
    split; [vm_compute; reflexivity|]. split; [exact C2|]. split; [exact G|]. split; [exact F|]. split; [intros O; exact (Fine _ C2 G O F A)|]. rewrite (conf21_verdict _ _ _ _ _ C2). auto.
  - exists wrong_use. assert (G : Grounded2 wrong_use) by (apply grounded_ok; vm_compute; reflexivity). assert (O : Own_source wrong_use) by (apply ownb_ok; vm_compute; reflexivity).
    assert (A : Astray wrong_use) by (apply (astray_at _ 24 1 3); [vm_compute; tauto|vm_compute; reflexivity]).
    split; [vm_compute; reflexivity|]. split; [exact C3|]. split; [exact G|]. split; [intros F; exact (Fine _ C3 G O F A)|]. split; [exact O|]. rewrite (conf21_verdict _ _ _ _ _ C3). auto.
Qed.

(** ** For SK *)
Definition Within v r (P : list iev -> Prop) : Prop := forall pol limit t, Conf v r pol limit t -> P t.
Definition Within21 v r (P : list rev2 -> Prop) : Prop := forall pol limit rt, Conf21 v r pol limit rt -> P rt.
Theorem within_mono v r v' r' P : conf_le v r v' r' -> Within v' r' P -> Within v r P.
Proof. intros L W pol limit t C. exact (W pol limit t (conf_mono _ _ _ _ _ _ _ L C)). Qed.
Theorem within21_mono v r v' r' P : conf_le v r v' r' -> Within21 v' r' P -> Within21 v r P.
Proof. intros L W pol limit rt (R & C). exact (W pol limit rt (conj R (conf_mono _ _ _ _ _ _ _ L C))). Qed.
Definition widest : endpoint -> reading_of := fun _ => Len.
Definition Formals (r : endpoint -> reading_of) : Prop := forall who, Formal (r who).
Lemma widest_formal : Formals widest. Proof. intros who. discriminate. Qed.
Lemma lle_refl v : lle v v = true. Proof. destruct v; reflexivity. Qed.
Lemma below_widest v r : conf_le v r v widest.
Proof. intros who. split; [apply lle_refl|]. destruct (r who); reflexivity. Qed.
Theorem all_formal v P : (forall r, Formals r -> Within v r P) <-> Within v widest P.
Proof. split; [intros H; exact (H _ widest_formal)|intros W r _; exact (within_mono _ _ _ _ _ (below_widest _ _) W)]. Qed.
Theorem all_formal21 v P : (forall r, Formals r -> Within21 v r P) <-> Within21 v widest P.
Proof. split; [intros H; exact (H _ widest_formal)|intros W r _; exact (within21_mono _ _ _ _ _ (below_widest _ _) W)]. Qed.
(** With a condition, whose origin is for the one who states it to give. *)
Definition Given21 v r (C P : list rev2 -> Prop) : Prop := Within21 v r (fun rt => C rt -> P rt).
Theorem given21 v r : Given21 v r (fun rt => Grounded2 rt /\ Own_source rt /\ By_filing rt) (fun rt => ~ Desync_plus rt).
Proof. intros pol limit rt C (G & O & F). rewrite (conf21_verdict _ _ _ _ _ C). pose proof (conf21_consistent _ _ _ _ _ C) as Co. destruct C as ((s & R) & _). exact (own_fine _ _ R Co G O F). Qed.

(** ** For DELTA *)
Theorem ends_fit v r pol limit t s : IRun t s -> EndConf (v Client) (r Client) (pol Client) (limit Client) Client (own Client t) -> EndConf (v Server) (r Server) (pol Server) (limit Server) Server (own Server t) -> Conf v r pol limit t.
Proof. intros R A B. split; [now exists s|]. intros []; assumption. Qed.
