(** * HS690 (file HSVers): the three versions side by side

    HS-VI-D asked, for each HTTP version, whether what the connection
    shows is enough to decide SD 2.1.  HTTP/3 was answered in
    [HSH3Seen], HTTP/2 in [HSH2Seen] and [HSH2Made], and the
    HTTP/1.1 execution with a source registration has been in
    [HSDSd21] since HSD-IV-A.  This file states the HTTP/1.1 answer in
    the same frame as the other two ([HSSeen.Settles]) and puts the
    three next to each other in one theorem.

    The HTTP/1.1 instance uses HSD-IV-A's own run: [HSDH1.head8z] is
    one HTTP/1.1 connection, [HSDSd21.zt src j] registers that the
    server made the used octet for request [src] and that the client
    used it for request [j], and [HSDSd21.zt_is] says SD 2.1 has a
    desync there exactly when [src <> j].  Four registrations over one
    wire, so:

    - [h1_take_not_on_conn]: the projection alone does not settle what
      the client used an octet for ([HSDSd21.zt] 0 0 against 0 1);
    - [h1_plus_not_on_use]: the projection together with the client's
      use facts does not settle the SD 2.1 verdict ([HSDSd21.zt] 1 0
      against 0 0: same wire, same use, opposite verdicts).

    [versions_table] collects the two for each version.  What it says
    is about information, not about safety: each line says that a
    verdict is not a function of that view, not that the version has a
    desync.  The sufficient conditions are elsewhere and are not
    weakened by any of this — [HSDSd21.s21_safe] for HTTP/1.1,
    [TRMade2.own_fine] with [TRMade2.sound_desync] for HTTP/2,
    [TRMade3.own_fine] with [TRMade3.sound_desync] for HTTP/3 — and
    each of them asks for a fact of the inside of an end. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRBook TRSettled TRHop TRCommon TRGate TRDesync TRPledge TRShape TRUnits TRSpots TRRelay TRTalk TRLink TRLinks TRLinkOld TRNumber TRMade1 HSIdle HSRefuse HSDOne HSDInterp HSDZero HSDH1 HSDStraight HSDVerdict HSDSd21 HSSeen.
From FvHttp Require TRMade2 TRMade3 HSH2Made HSH3Seen.
Import ListNotations.
Set Default Goal Selector "!".

(** ** HTTP/1.1 in the HS-VI-D frame *)

Definition R1Ran (rt : list rev1) : Prop :=
  exists b, TRMade1.RRun (QARead.std origin_late) cl_should origin_late rt b.

Definition Same_conn1 (t1 t2 : list rev1) : Prop := TRMade1.conn t1 = TRMade1.conn t2.
Definition Same_use1 (t1 t2 : list rev1) : Prop :=
  TRMade1.conn t1 = TRMade1.conn t2
  /\ forall p n, TRMade1.Takes t1 p n <-> TRMade1.Takes t2 p n.

Definition On_conn1 (P : list rev1 -> Prop) : Prop := Settles R1Ran Same_conn1 P.
Definition On_use1 (P : list rev1 -> Prop) : Prop := Settles R1Ran Same_use1 P.

(** SD 2.1 on that connection, as HSD-IV-A states it. *)
Definition Plus1 (rt : list rev1) : Prop :=
  Desync_on (pledge1 (QARead.std origin_late) cl_should origin_late rt).

Lemma zt_ran src j : src < 2 -> j < 2 -> R1Ran (zt src j).
Proof. intros Ls Lj. eexists. exact (zt_run src j Ls Lj). Qed.

Lemma zt_same_conn src j src' j' : Same_conn1 (zt src j) (zt src' j').
Proof. unfold Same_conn1. now rewrite !zt_conn. Qed.

Lemma zt_same_use src src' j : Same_use1 (zt src j) (zt src' j).
Proof.
  split; [apply zt_same_conn|].
  intros p n. rewrite !zt_takes. reflexivity.
Qed.

Theorem h1_take_not_on_conn : ~ On_conn1 (fun rt => TRMade1.Takes rt 0 0).
Proof.
  intros S.
  assert (T : TRMade1.Takes (zt 0 1) 0 0).
  { apply (proj1 (S (zt 0 0) (zt 0 1) (zt_ran 0 0 ltac:(lia) ltac:(lia))
                    (zt_ran 0 1 ltac:(lia) ltac:(lia)) (zt_same_conn 0 0 0 1))).
    apply zt_takes. auto. }
  apply zt_takes in T as (_ & E). discriminate E.
Qed.

Theorem h1_plus_not_on_use : ~ On_use1 Plus1.
Proof.
  intros S.
  assert (D : Plus1 (zt 0 0)).
  { apply (proj1 (S (zt 1 0) (zt 0 0) (zt_ran 1 0 ltac:(lia) ltac:(lia))
                    (zt_ran 0 0 ltac:(lia) ltac:(lia)) (zt_same_use 1 0 0))).
    unfold Plus1. apply zt_is; [lia|lia|discriminate]. }
  unfold Plus1 in D. apply (zt_is 0 0 ltac:(lia) ltac:(lia)) in D. exact (D eq_refl).
Qed.

(** ** HS-F388: which way the negatives inherit

    With the view [same] and the property [P] fixed, a negative result
    grows with the domain: every run of the smaller domain is a run of
    the larger one, so the two witnesses are still there.  This is the
    contrapositive of [HSSeen.settles_domain], written out because the
    first version of HS690's report had the direction wrong.  It says
    nothing about a change of projection, of verdict or of execution
    representation: each of those needs its own correspondence. *)

Corollary not_settles_grows {T} (small big : T -> Prop) (same : T -> T -> Prop)
  (P : T -> Prop) :
  (forall t, small t -> big t) -> ~ Settles small same P -> ~ Settles big same P.
Proof. intros Sub NS S. exact (NS (settles_domain big small same P Sub S)). Qed.

(** ** The three versions in one statement

    Each line: the client's use facts are not settled by the formal
    connection projection, and the SD 2.1 verdict is not settled by the
    projection together with those use facts. *)
Theorem versions_table :
  (~ On_conn1 (fun rt => TRMade1.Takes rt 0 0) /\ ~ On_use1 Plus1)
  /\ (~ HSH2Made.On_conn (fun t => TRMade2.Takes t 0 3)
      /\ ~ HSH2Made.On_use2 TRMade2.Desync_plus)
  /\ (~ HSH3Seen.On_record (fun t => TRMade3.Takes t 0 0 0)
      /\ ~ HSH3Seen.On_use TRMade3.Desync_plus).
Proof.
  split; [split; [exact h1_take_not_on_conn|exact h1_plus_not_on_use]|].
  split; [split; [exact HSH2Made.take_not_on_conn|exact HSH2Made.plus_not_on_use2]|].
  split; [exact HSH3Seen.take_not_on_record|exact HSH3Seen.plus_not_on_use].
Qed.
