(** * FS-V-C: the takings and the record, for the nine pairs of versions
      (FS91, FS92, FS94)

    [FSTake] for HTTP/1.1, HTTP/2 and HTTP/3 on either side, with the three
    states of [FSFinalNine].

    - [open_wide]: whether an end is open is a matter of the connections, so
      more takings do not change it;
    - [take_viol], [take_safe], [take_pending], [take_bounds],
      [take_attributed]: [s] has the takings that were, [t] is on record;
      [take_always]: and so at every moment;
    - [take_extra], [take_same]: a desync that is only on record, and when
      the three states are the same;
    - [Registers_]: [Registers22] for a pair; [reg_safe], [reg_found],
      [reg_same], [reg_source];
    - [early_h3], [timeless]: only with HTTP/3 to the servers does it matter
      when an octet was taken; else what was taken is enough.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn QARead QABound TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRSides TRTalk TRLink TRLinks TRLinkReal FSEnd21 FSCandSide FSJoin FSJoinState FSJoinAsk FSJoinGap FSH3Side FSFinal FSFinalNine FSTake.
Import ListNotations.
Set Default Goal Selector "!".

Section Pairs.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Variables vd vu : version.
Local Abbreviation A := (engine_of rd cd sd vd).
Local Abbreviation B := (engine_of ru cu su vu).
Local Abbreviation sA := (sideF_of rd cd sd vd).
Local Abbreviation sB := (sideF_of ru cu su vu).
Local Abbreviation La := (lawful_of rd cd sd Sd vd).
Local Abbreviation Lb := (lawful_of ru cu su Su vu).
Local Abbreviation La2 := (lawfulF_of rd cd sd Sd vd).
Local Abbreviation Lb2 := (lawfulF_of ru cu su Su vu).
Local Abbreviation Wa := (wider_of rd cd sd vd).
Local Abbreviation Viol_ := (Final_viol rd ru cd sd cu su vd vu).
Local Abbreviation Pending_ := (Final_pending rd ru cd sd cu su vd vu).
Local Abbreviation Safe_ := (Final_safe rd ru cd sd cu su vd vu).
Local Abbreviation Open_ := (Final_open rd ru cd sd cu su vd vu).
Local Abbreviation Bounds_ := (Bounds_safe rd ru cd sd cu su vd vu).
Local Abbreviation jev := (jev A B).

Theorem open_wide (s t : list jev) : Widens A B s t -> (Open_ s <-> Open_ t).
Proof. intros W. destruct (widens_conns _ _ _ _ W) as [Ed Eu]. unfold Final_open. rewrite Ed. split; (intros [H|(c & H)]; [now left|right; exists c]); [now rewrite <- Eu|now rewrite Eu]. Qed.

Section Two.
Variables s t : list jev.
Hypothesis W : Widens A B s t.
Hypothesis R : JRun A B t.
Hypothesis G : Goods A B t.
Theorem take_viol : Viol_ s -> Viol_ t.
Proof. exact (viol_wide _ _ _ _ La Lb La2 Lb2 Wa s t W R G). Qed.
Theorem take_safe : Safe_ t -> Safe_ s.
Proof. intros [N O]. split; [intros V; exact (N (take_viol V))|now rewrite (open_wide _ _ W)]. Qed.
Theorem take_pending : Pending_ t -> Pending_ s.
Proof. intros [N O]. split; [intros V; exact (N (take_viol V))|now apply (open_wide _ _ W)]. Qed.
Theorem take_bounds : Bounds_ t -> Bounds_ s.
Proof. destruct (widens_conns _ _ _ _ W) as [Ed Eu]. intros (S & Ad & Au). split; [exact (take_safe S)|]. split; [now rewrite Ed|intros c; now rewrite Eu]. Qed.
(** With each taking declared in [s] itself: of the program, not only of
    what is on record. *)
Theorem take_attributed : On_record A B s -> Bounds_ t -> Attributed rd ru cd sd cu su vd vu s.
Proof. intros O S. split; [exact (take_bounds S)|exact O]. Qed.
(** A taking that is missing in [s] is not made good: it stays unknown. *)
Theorem take_source x p n : On_record A B t -> Safe_ t -> s_takes (sA (dn A B s)) x p n -> forall l c y p', Rec_of A B s x p (Some l) -> In (c, (y, p')) l ->
  exists q' j, s_for (sB (ups A B c s)) y p' q' /\ s_deeds (sB (ups A B c s)) (Asked q' j) /\ Is_asked (g_side B (ups A B c s)) j /\ snt_ A B s c j (ClientRequest n).
Proof. intros O [N _] T l c y p' Rl I. exact (source_wide _ _ _ _ La Lb La2 Lb2 Wa s t W R G x p n l c y p' O N T Rl I). Qed.
Definition Bad_ : list jev -> g_X A -> nat -> nat -> g_X B -> nat -> Prop := Bad_at A B sA sB.
Definition Wire_ : list jev -> Prop := Wire_desync A B sA sB.
Theorem take_extra : Viol_ t /\ ~ Viol_ s <-> ~ Wire_ t /\ (exists x p c y p', drew_ A B t x p c y p' /\ Bad_ t x p c y p') /\ forall x p c y p', Bad_ t x p c y p' -> ~ drew_ A B s x p c y p'.
Proof. exact (viol_extra _ _ _ _ La Lb La2 Lb2 Wa s t W R G). Qed.
Theorem take_same : (forall x p c y p', drew_ A B t x p c y p' -> Bad_ t x p c y p' -> drew_ A B s x p c y p') -> (Viol_ s <-> Viol_ t) /\ (Pending_ s <-> Pending_ t) /\ (Safe_ s <-> Safe_ t).
Proof.
  intros H. pose proof (viol_same _ _ _ _ La Lb La2 Lb2 Wa s t W R G H) as V. change (Viol_ s <-> Viol_ t) in V. pose proof (open_wide _ _ W) as O. split; [exact V|]. unfold Final_pending, Final_safe. rewrite V, O. tauto.
Qed.
End Two.
(** What is found of the record is so at every moment. *)
Theorem take_always s1 s2 t : Widens A B (s1 ++ s2) t -> JRun A B t -> Goods A B t -> exists t1 t2, t = t1 ++ t2 /\ Widens A B s1 t1 /\ (Viol_ s1 -> Viol_ t1) /\ (Safe_ t1 -> Safe_ s1) /\ (~ Viol_ t -> ~ Viol_ s1).
Proof.
  intros W R G. destruct (widens_front _ _ _ _ _ W) as (t1 & t2 & -> & W1). pose proof (jrun_front _ _ _ _ R) as R1. pose proof (goods_front _ _ La Lb _ _ G) as G1. exists t1, t2. split; [reflexivity|]. split; [exact W1|].
  split; [exact (take_viol _ _ W1 R1 G1)|]. split; [exact (take_safe _ _ W1 R1 G1)|]. intros N V. apply N. exact (final_stays _ _ _ _ _ _ Sd Su _ _ _ _ R G (take_viol _ _ W1 R1 G1 V)).
Qed.

(** ** The program beside the record *)
Definition Registers_ : list jev -> real22 A B -> Prop := Registers22 A B sA sB Open_.
Local Abbreviation Real_ := (Real22_desync A B).
Section Of.
Variables (t : list jev) (r : real22 A B).
Hypothesis K : Registers_ t r.
Hypothesis R : JRun A B t.
Hypothesis G : Goods A B t.
Theorem reg_safe : Safe_ t -> ~ Real_ r /\ ~ r_open _ _ r.
Proof. exact (registered22_settled _ _ _ _ La Lb La2 Lb2 Wa _ t r K R G). Qed.
Theorem reg_source x p n : Safe_ t -> s_takes (r_dn r) x p n -> (exists l, Rec_of A B t x p (Some l)) /\
  forall c y p', r_took r x p c y p' -> exists q' j, s_for (r_up r c) y p' q' /\ s_deeds (r_up r c) (Asked q' j) /\ Is_asked (g_side B (ups A B c t)) j /\ r_sent r c j (ClientRequest n).
Proof. intros [N _]. exact (registered22_source _ _ _ _ La Lb La2 Lb2 Wa _ t r K R G x p n N). Qed.
Hypothesis Tell : forall c j, r_soon _ _ r c j \/ ~ r_soon _ _ r c j.
Theorem reg_found : Wire_ t \/ (exists x p c y p', r_took r x p c y p' /\ Bad_ t x p c y p') <-> Real_ r.
Proof. exact (registered22_found _ _ _ _ La Lb La2 Lb2 Wa _ t r K R G Tell). Qed.
Theorem reg_same : (forall x p c y p', drew_ A B t x p c y p' -> Bad_ t x p c y p' -> r_took r x p c y p') -> (Viol_ t <-> Real_ r).
Proof. exact (registered22_same _ _ _ _ La Lb La2 Lb2 Wa _ t r K R G Tell). Qed.
End Of.
Definition program_of : list jev -> real22 A B := real_of A B sA sB Open_.
Lemma program_is s : Real_ (program_of s) <-> Viol_ s.
Proof. apply real_of_is. Qed.
Theorem program_registers s t : Widens A B s t -> JRun A B t -> On_record A B t -> Registers_ t (program_of s).
Proof. exact (widens_registers _ _ sA sB La _ open_wide s t). Qed.

(** ** When an octet was taken *)
Lemma early_h3 t c j : vu <> Http3 -> ~ Early_ rd ru cd sd cu su vd vu t c j.
Proof.
  intros Nu (t1 & e & ds & t2 & _ & ? & ? & ? & ? & ? & q' & _ & _ & _ & _ & _ & X & N). apply N. exists q'. assert (K : Like (g_side B (ups A B c t1)) (sB (ups A B c t1))) by (destruct vu; [exact (like_of ru cu su Http1 _)|apply like_refl|congruence]). now apply (lk_asked _ _ K).
Qed.
(** The two need not go event by event. *)
Theorem timeless s t : vu <> Http3 -> JRun A B s -> Goods A B s -> JRun A B t -> Goods A B t -> dn A B s = dn A B t -> (forall c, ups A B c s = ups A B c t) ->
  (forall c j o, snt_ A B s c j o <-> snt_ A B t c j o) -> (forall x p c y p', drew_ A B s x p c y p' -> drew_ A B t x p c y p') -> (Viol_ s -> Viol_ t) /\ (Safe_ t -> Safe_ s).
Proof.
  intros Nu R G R' G' Ed Eu Es Dr. assert (V : Viol_ s -> Viol_ t).
  { intros V. apply (final_is _ _ _ _ _ _ Sd Su _ _ _ R G) in V. apply (final_is _ _ _ _ _ _ Sd Su _ _ _ R' G'). destruct V as [V|[(c & V)|[(x & p & q & i & c & y & p' & F & Aq & D & H)|(c & j & V)]]]; [left; now rewrite <- Ed|right; left; exists c; now rewrite <- Eu| |destruct (early_h3 _ _ _ Nu V)].
    right. right. left. exists x, p, q, i, c, y, p'. rewrite <- Ed, <- Eu. split; [exact F|]. split; [exact Aq|]. split; [now apply Dr|]. destruct H as [Z|(q' & j & o & F' & A' & S & Ne)]; [now left|right]. exists q', j, o. split; [exact F'|]. split; [exact A'|]. split; [now apply Es|exact Ne]. }
  split; [exact V|]. intros [N O]. split; [auto|]. intros X. apply O. unfold Final_open in *. destruct X as [X|(c & X)]; [left; now rewrite <- Ed|right; exists c; now rewrite <- Eu].
Qed.
End Pairs.
