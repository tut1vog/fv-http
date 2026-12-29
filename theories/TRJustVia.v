(** * SD-2.0: in step, and on grounds (SD2-F36, SD2-F37)

    The stronger condition for one intermediary and all its connections:
    the facts satisfy the core, what must be known is known, and every
    message that an end held to be whole was held so on grounds
    ([TRJust], [TRJustOne]).

    With an HTTP/3 client:
    - [Secure3]; [secure3_core]: it has the core;
    - [secure3_is]: in an execution read alike it is [TRVia3.InStep3], and
      that the ends of the HTTP/3 connection had grounds.  [Prompted] is
      no premise: grounds take its place;
    - [secure3_excludes]: then no response is filed under another request
      ([Misfiled3]), no message is declared whole before its sender ended
      it ([TRJust.Wrong_done]), and each that was declared is there, whole,
      as its sender wrote it.  Both errors are said without the core;
    - [unjust3_stays]: what was declared without grounds stays so.

    With HTTP/1.1 on both sides:
    - [Secure1]; [secure1_is]: it is [TRActual.InStep], no more, since in
      every execution the ends keep to their own rules of reading.  So all
      that was found in step stays so, read to its end or not;
    - [secure1_filed]: no response is filed under another request.

    Nothing is asked of how far an intermediary has read what it hands on:
    [Justified1] speaks of a message when it is taken as whole, and an
    intermediary that has taken only the head of it has not. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXProxy QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRCommon TRHop TRNumber TROnePlace TROrigin TRActual TRCause TRFound TRStand TRPublic TRGate HFH3Control HFH3Transport HFXH3Free HFXH3Units HFXH3Life TRConn3 TRVia3 TRJust TRJustOne.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section Three.
Variables (G : program h3_front) (cu : ccfg) (su : scfg).
Local Abbreviation Run := (PRun (F := h3_front) G cu su hst30).
Definition Grounded3 (t : list (pev h3_front)) : Prop := Justified3 (conn_ t) /\ forall c, Justified1 su (up_ev c t).
Definition Secure3 (t : list (pev h3_front)) : Prop := Core (All3 t) /\ Known (All3 t) /\ Grounded3 t.
Definition Misfiled3 (t : list (pev h3_front)) : Prop := exists i k a src h o v, is_req i /\ In (((i, k), a), src) (gives t) /\ in_hand h3_front t src = Some h /\ owed3 t i k v /\ CausedBy h3_front t h o /\ o <> ClientRequest i.
Lemma up_grounds t s : Run t s -> forall c, Justified1 su (up_ev c t).
Proof. intros R c. destruct (TRGate.up_run _ _ _ _ _ _ _ c R) as (b & Rb). apply run_std in Rb. exact (just1_run _ _ _ _ Rb). Qed.
Theorem secure3_core t : Secure3 t -> Core (All3 t).
Proof. now intros [C _]. Qed.
Theorem secure3_is t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> Alike (conn_ t) -> In_turn (conn_ t) -> (Secure3 t <-> InStep3 t /\ Justified3 (conn_ t)).
Proof.
  intros R St Sd Tu. pose proof (via3_is _ _ _ _ _ R St) as V. pose proof (via3_wire _ _ _ _ _ R) as W. pose proof (up_grounds _ _ R) as U. split.
  - intros (C & K & J & _). split; [exact (proj2 (proj2 V (conj C K)))|exact J].
  - intros [I J]. destruct (proj1 V (conj (just_core _ _ W Sd Tu J) I)) as [C K]. exact (conj C (conj K (conj J U))).
Qed.
Theorem secure3_filed t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> Secure3 t -> ~ Misfiled3 t.
Proof. intros R St (C & _) (i & k & a & src & h & o & v & Rq & I & H & N & Ca & Ne). exact (via3_wrong _ _ _ _ _ _ _ _ _ _ _ _ R St Rq I H N Ca Ne C). Qed.
Theorem secure3_excludes t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> (forall t1 t2, conn_ t = t1 ++ t2 -> Alike t1) -> Secure3 t ->
  ~ Misfiled3 t /\ forall up i t1 t2, is_req i -> conn_ t = t1 ++ CDone (opposite (wr up)) i :: t2 -> ~ Wrong_done up i t1 /\ exists f z, There up i f z t1.
Proof.
  intros R St Sd Se. split; [exact (secure3_filed _ _ R St Se)|]. intros up i t1 t2 Rq E. pose proof (via3_wire _ _ _ _ _ R) as W. destruct Se as (_ & _ & J & _). split; [exact (just_not_wrong _ _ _ _ _ _ W J Rq E)|].
  destruct (proj1 (just_is _) J _ _ _ _ Rq E) as (d & f & z & Ev). exists f, z. rewrite E in W. destruct (crun_split _ _ _ W) as (s1 & R1). refine (proj2 (evidence_supports _ _ _ _ _ _ _ R1 (Sd _ _ E) Ev) t1 _ (Sd _ _ E)). split; [eauto|reflexivity].
Qed.
Theorem unjust3_stays t t' : ~ Justified3 (conn_ t) -> ~ Secure3 (t ++ t').
Proof.
  intros N (_ & _ & J & _). apply N. unfold conn_, down_ev in *. rewrite flat_map_app, cevs_app in J. exact (just_prefix _ _ J).
Qed.
End Three.

Section One.
Variables (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Local Abbreviation run_ := (Pair (std sd) (std su) cd sd cu su G).
Definition Grounded1 (t : list (pev F)) : Prop := Justified1 sd (down_ev (F := F) t) /\ forall c, Justified1 su (up_ev (F := F) c t).
Definition Secure1 (t : list (pev F)) : Prop := Core (Actual cd sd t) /\ Known (Actual cd sd t) /\ Grounded1 t.
Theorem grounded1_run t s : run_ t s -> Grounded1 t.
Proof.
  intros R. split; [exact (just1_run _ _ _ _ (proj1 (run_std _ _ _ _) (qa_pair_down _ _ _ _ _ _ _ _ _ R)))|]. intros c. apply qa_pair_std in R. destruct (TRGate.up_run _ _ _ _ _ _ _ c R) as (b & Rb). exact (just1_run _ _ _ _ (proj1 (run_std _ _ _ _) Rb)).
Qed.
Theorem secure1_is t s : run_ t s -> (forall c, Straight_ (up_ev (F := F) c t)) -> (Secure1 t <-> InStep cd sd t).
Proof.
  intros R St. rewrite (public_is _ _ _ _ _ _ _ (solid_std _) (solid_std _) (stops_std _) (moves_std _) _ _ R St). pose proof (grounded1_run _ _ R) as Gr. unfold Secure1. tauto.
Qed.
Theorem secure1_filed t s : run_ t s -> (forall h, Straight_ (TRAcross.hop_ev cd sd t h)) -> (forall c, Straight_ (up_ev (F := F) c t)) -> Secure1 t -> ~ Wrongly_filed cd sd t.
Proof.
  intros R Sh St Se W. exact (proj1 (public_wrong _ _ _ _ _ _ _ (solid_std _) (solid_std _) (stops_std _) (moves_std _) _ _ R Sh W) (proj1 (secure1_is _ _ R St) Se)).
Qed.
End One.
