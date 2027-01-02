(** * FS-VI-C, FS126 (file FS23Take): the evidence of FS-V, for SD 2.3

    What FS-V asks of a program that keeps its own records ([FSTake]) is
    stated for any two kinds of connection.  Here it is for those of
    [FS23Nine], in all nine pairs.

    Used again as it is:
    - [Registers23_]: [Registers22], with the sides of SD 2.3;
    - [take23_viol], [take23_safe], [take23_pending], [take23_always],
      [take23_source]: fewer takings than are on record;
    - [reg23_safe], [reg23_found], [reg23_same], [reg23_source],
      [program23_registers]: the program beside the record;
    - [reg23_formal]: a formal verdict needs the record to be [Covered].

    Needed besides, where there are pushes:
    - which promise a response and a use are for, by kind and not by number
      alone: [kind_needed];
    - whether the promise was there when an octet was used, so the order of
      the two: [moment_needed2], [moment_needed3];
    - for what the promise asks, its fields: [FS23Fields.split3].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn QARead QABound TRHop TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRSides TRTalk TRLink TRLinks TRLinkReal FSEnd21 FSCandSide FSJoin FSJoinState FSJoinAsk FSJoinGap FSH3Side FSFinal FSFinalNine FSTake FS23H2 FS23Read FSH3Push FSH3Push23 FS23Narrow FS23Nine.
From FvHttp Require TRMade2 SKH2PushDuty.
Import ListNotations.
Set Default Goal Selector "!".

Section Pairs.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Variables vd vu : version.
Local Abbreviation A := (engine23_of rd cd sd vd).
Local Abbreviation B := (engine23_of ru cu su vu).
Local Abbreviation sA := (side23_of rd cd sd vd).
Local Abbreviation sB := (side23_of ru cu su vu).
Local Abbreviation La := (lawful23_of rd cd sd Sd vd).
Local Abbreviation Lb := (lawful23_of ru cu su Su vu).
Local Abbreviation La2 := (lawful23s_of rd cd sd Sd vd).
Local Abbreviation Lb2 := (lawful23s_of ru cu su Su vu).
Local Abbreviation Wa := (wider23_of rd cd sd vd).
Local Abbreviation Viol_ := (Sd23_viol rd ru cd sd cu su vd vu).
Local Abbreviation Pending_ := (Sd23_pending rd ru cd sd cu su vd vu).
Local Abbreviation Safe_ := (Sd23_quiet rd ru cd sd cu su vd vu).
Local Abbreviation Open_ := (Sd23_open rd ru cd sd cu su vd vu).
Local Abbreviation Covered_ := (Covered rd ru cd sd cu su vd vu).
Local Abbreviation Formal_ := (Sd23_safe rd ru cd sd cu su vd vu).
Local Abbreviation jev := (jev A B).

Theorem open23_wide (s t : list jev) : Widens A B s t -> (Open_ s <-> Open_ t).
Proof. intros W. destruct (widens_conns _ _ _ _ W) as [Ed Eu]. unfold Sd23_open. rewrite Ed. split; (intros [H|(c & H)]; [now left|right; exists c]); [now rewrite <- Eu|now rewrite Eu]. Qed.

Section Two.
Variables s t : list jev.
Hypothesis W : Widens A B s t.
Hypothesis R : JRun A B t.
Hypothesis G : Goods A B t.
Theorem take23_viol : Viol_ s -> Viol_ t.
Proof. exact (viol_wide _ _ _ _ La Lb La2 Lb2 Wa s t W R G). Qed.
Theorem take23_safe : Safe_ t -> Safe_ s.
Proof. intros [N O]. split; [intros V; exact (N (take23_viol V))|now rewrite (open23_wide _ _ W)]. Qed.
Theorem take23_pending : Pending_ t -> Pending_ s.
Proof. intros [N O]. split; [intros V; exact (N (take23_viol V))|now apply (open23_wide _ _ W)]. Qed.
Lemma take23_covered : Covered_ t <-> Covered_ s.
Proof. destruct (widens_conns _ _ _ _ W) as [Ed Eu]. unfold Covered. rewrite Ed. split; intros [A B]; (split; [exact A|]); intros c; [rewrite Eu|rewrite <- Eu]; exact (B c). Qed.
Theorem take23_formal : Formal_ t -> Formal_ s.
Proof. intros [K S]. split; [now apply take23_covered|exact (take23_safe S)]. Qed.
(** A taking that is missing in [s] is not made good: it stays unknown. *)
Theorem take23_source x p n : On_record A B t -> Safe_ t -> s_takes (sA (dn A B s)) x p n -> forall l c y p', Rec_of A B s x p (Some l) -> In (c, (y, p')) l ->
  exists q' j, s_for (sB (ups A B c s)) y p' q' /\ s_deeds (sB (ups A B c s)) (Asked q' j) /\ Is_asked (g_side B (ups A B c s)) j /\ snt_ A B s c j (ClientRequest n).
Proof. intros O [N _] T l c y p' Rl I. exact (source_wide _ _ _ _ La Lb La2 Lb2 Wa s t W R G x p n l c y p' O N T Rl I). Qed.
Definition Bad_ : list jev -> g_X A -> nat -> nat -> g_X B -> nat -> Prop := Bad_at A B sA sB.
Definition Wire_ : list jev -> Prop := Wire_desync A B sA sB.
Theorem take23_extra : Viol_ t /\ ~ Viol_ s <-> ~ Wire_ t /\ (exists x p c y p', drew_ A B t x p c y p' /\ Bad_ t x p c y p') /\ forall x p c y p', Bad_ t x p c y p' -> ~ drew_ A B s x p c y p'.
Proof. exact (viol_extra _ _ _ _ La Lb La2 Lb2 Wa s t W R G). Qed.
Theorem take23_same : (forall x p c y p', drew_ A B t x p c y p' -> Bad_ t x p c y p' -> drew_ A B s x p c y p') -> (Viol_ s <-> Viol_ t) /\ (Pending_ s <-> Pending_ t) /\ (Safe_ s <-> Safe_ t).
Proof.
  intros H. pose proof (viol_same _ _ _ _ La Lb La2 Lb2 Wa s t W R G H) as V. change (Viol_ s <-> Viol_ t) in V. pose proof (open23_wide _ _ W) as O. split; [exact V|]. unfold Sd23_pending, Sd23_quiet. rewrite V, O. tauto.
Qed.
End Two.
(** What is found of the record is so at every moment. *)
Theorem take23_always s1 s2 t : Widens A B (s1 ++ s2) t -> JRun A B t -> Goods A B t -> exists t1 t2, t = t1 ++ t2 /\ Widens A B s1 t1 /\ (Viol_ s1 -> Viol_ t1) /\ (Safe_ t1 -> Safe_ s1) /\ (~ Viol_ t -> ~ Viol_ s1).
Proof.
  intros W R G. destruct (widens_front _ _ _ _ _ W) as (t1 & t2 & -> & W1). pose proof (jrun_front _ _ _ _ R) as R1. pose proof (goods_front _ _ La Lb _ _ G) as G1. exists t1, t2. split; [reflexivity|]. split; [exact W1|].
  split; [exact (take23_viol _ _ W1 R1 G1)|]. split; [exact (take23_safe _ _ W1 R1 G1)|]. intros N V. apply N. exact (sd23_stays _ _ _ _ _ _ Sd Su _ _ _ _ R G (take23_viol _ _ W1 R1 G1 V)).
Qed.

(** ** The program beside the record *)
Definition Registers23_ : list jev -> real22 A B -> Prop := Registers22 A B sA sB Open_.
Local Abbreviation Real_ := (Real22_desync A B).
Section Of.
Variables (t : list jev) (r : real22 A B).
Hypothesis K : Registers23_ t r.
Hypothesis R : JRun A B t.
Hypothesis G : Goods A B t.
Theorem reg23_safe : Safe_ t -> ~ Real_ r /\ ~ r_open _ _ r.
Proof. exact (registered22_settled _ _ _ _ La Lb La2 Lb2 Wa _ t r K R G). Qed.
Theorem reg23_source x p n : Safe_ t -> s_takes (r_dn r) x p n -> (exists l, Rec_of A B t x p (Some l)) /\
  forall c y p', r_took r x p c y p' -> exists q' j, s_for (r_up r c) y p' q' /\ s_deeds (r_up r c) (Asked q' j) /\ Is_asked (g_side B (ups A B c t)) j /\ r_sent r c j (ClientRequest n).
Proof. intros [N _]. exact (registered22_source _ _ _ _ La Lb La2 Lb2 Wa _ t r K R G x p n N). Qed.
Hypothesis Tell : forall c j, r_soon _ _ r c j \/ ~ r_soon _ _ r c j.
Theorem reg23_found : Wire_ t \/ (exists x p c y p', r_took r x p c y p' /\ Bad_ t x p c y p') <-> Real_ r.
Proof. exact (registered22_found _ _ _ _ La Lb La2 Lb2 Wa _ t r K R G Tell). Qed.
Theorem reg23_same : (forall x p c y p', drew_ A B t x p c y p' -> Bad_ t x p c y p' -> r_took r x p c y p') -> (Viol_ t <-> Real_ r).
Proof. exact (registered22_same _ _ _ _ La Lb La2 Lb2 Wa _ t r K R G Tell). Qed.
End Of.
Definition program23_of : list jev -> real22 A B := real_of A B sA sB Open_.
Lemma program23_is s : Real_ (program23_of s) <-> Viol_ s.
Proof. apply real_of_is. Qed.
Theorem program23_registers s t : Widens A B s t -> JRun A B t -> On_record A B t -> Registers23_ t (program23_of s).
Proof. exact (widens_registers _ _ sA sB La _ open23_wide s t). Qed.

(** What a program keeps is judged by the formal candidate only where the
    record is covered. *)
Theorem reg23_formal t r : Registers23_ t r -> JRun A B t -> Goods A B t -> Formal_ t -> Covered_ t /\ ~ Real_ r /\ ~ r_open _ _ r.
Proof. intros K R G [C S]. split; [exact C|exact (reg23_safe t r K R G S)]. Qed.
End Pairs.

(** ** What pushes ask for besides *)
(** HTTP/2: from numbers alone no program can say what an execution comes to:
    where the two requests of a number are both there, a sound reading is
    right and another is wrong. *)
Theorem kind_needed t s : SKH2PushDuty.PRun t s -> ~ Certain t -> Unclear t -> ~ exists says : list TRMade2.rev2 -> Prop, forall h, Sound_reading h t -> (says (nums h) <-> Desync_on (side2p h)).
Proof.
  intros R N U (says & H). destruct (best_sound _ _ R N) as (h & S & _ & _ & Q). destruct (proj1 (unclear_is _ _ R N) U) as (h' & S' & D). apply Q, (H h S). apply (H h' S') in D. destruct S as [[E _] _], S' as [[E' _] _]. now rewrite E, <- E'.
Qed.
(** The same octets, sources and uses, and the promise before or after the
    use: one is right and the other is not. *)
Theorem moment_needed2 t s p n k q t0 : HRun t s -> Takes2 t p n -> Octet2 t p k -> Made2 t k (Some (TPush q)) t0 -> Late2 t p q -> Desync_on (side2p t).
Proof.
  intros R T O M L. apply (desync2p _ _ R). right. right. exists p, n, k. split; [exact T|]. split; [exact O|]. intros (t1 & M1 & Rd). destruct (made2_one _ _ _ _ _ _ M M1) as [E _]. injection E as <-. exact (proj2 Rd L).
Qed.
Theorem moment_needed3 t s i p n k q t0 : QRun t s -> Takes t i p n -> Octet t i p k -> Made t k (Some (TPush q)) t0 -> Late RUse t i p q t0 -> AstrayQ RUse t.
Proof.
  intros R T O M L. exists i, p, n, k. split; [exact T|]. split; [exact O|]. intros (t1 & M1 & Rd). destruct (made_one _ _ _ _ _ _ M M1) as [E <-]. injection E as <-. exact (proj2 Rd L).
Qed.
