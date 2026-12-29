(** * SD-2.0-X: units that were in no message, on HTTP/2 (SD2-F54)

    As [TRUnits3], of [TRFreeRun].  A unit is an octet of one way of the
    connection.  A reader has it in a message, on the stream where it files
    that; its peer has it in none, on whatever stream.  One that is filed
    under another stream was in a message, so it is not of this kind.

    - [src2_exact], [src2_core]: a breach is a desync and back, of every
      execution, with these units;
    - [unsourced2_then], [unsourced2_stays]: it is settled when the octet
      is read, and is for good;
    - [same_sourced]: there is none where each end has the frames as they
      were written;
    - [ghost2_out]: a frame of no message, taken for a response; and
      [refiled_sourced]: [TRFreeRun.refiled] has none. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Front TRCommon TRDesync TRBreach TRFreeTwo TRFreeRun TRUnits.
From FvHttp Require HFUri HFH2Frames.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Local Abbreviation len := List.length.

(** ** Octets in a message among these frames *)
Definition Held (l : list frame) (up : bool) (i p : nat) : Prop := exists m a z, In m (mess_of up (own i l)) /\ In (a, z) (m_fr m) /\ a <= p < z.
Lemma close_less w B : (forall a z k, In (a, z, k) w -> B <= a) -> forall v z y e fr y' e' fr', close v z = (y, e, fr) -> close (v ++ w) z = (y', e', fr') -> forall a b, In (a, b) fr' -> a < B -> In (a, b) fr.
Proof.
  intros H. induction v as [|[[a0 z0] [im f|]] v IH]; intros z y e fr y' e' fr' E E' a b I L; cbn [app close] in *.
  - exfalso. destruct (close_frames _ _ _ _ _ E' _ _ I) as (k & J). specialize (H _ _ _ J). lia.
  - destruct f; [injection E as <- <- <-; injection E' as <- <- <-; exact I|]. destruct (close v z0) as [[x e0] fr0] eqn:C, (close (v ++ w) z0) as [[x' e0'] fr0'] eqn:C'. injection E as <- <- <-. injection E' as <- <- <-. destruct I as [I|I]; [now left|right; exact (IH _ _ _ _ _ _ _ C C' _ _ I L)].
  - injection E' as <- <- <-. destruct I.
Qed.
Lemma mess_less up w B : (forall a z k, In (a, z, k) w -> B <= a) -> forall v m a b, In m (mess_of up (v ++ w)) -> In (a, b) (m_fr m) -> a < B -> exists m0, In m0 (mess_of up v) /\ In (a, b) (m_fr m0).
Proof.
  intros H. induction v as [|[[a0 z0] [im f|]] v IH]; intros m a b I J L; cbn [app mess_of] in *.
  - exfalso. destruct (mess_frames _ _ _ I _ _ J) as (k & K). specialize (H _ _ _ K). lia.
  - destruct (negb up && im).
    + destruct I as [<-|I]; [eexists; split; [now left|exact J]|]. destruct (IH _ _ _ I J L) as (m0 & I0 & J0). exists m0. split; [now right|exact J0].
    + destruct f; [destruct I as [<-|[]]; eexists; split; [now left|exact J]|]. destruct (close v z0) as [[x e] fr] eqn:C, (close (v ++ w) z0) as [[x' e'] fr'] eqn:C'. destruct I as [<-|[]]. eexists. split; [now left|]. cbn in *. destruct J as [J|J]; [now left|right; exact (close_less _ _ H _ _ _ _ _ _ _ _ C C' _ _ J L)].
  - destruct I.
Qed.
Lemma held_more l l' b up i p : Rows b (l ++ l') -> Held l up i p -> Held (l ++ l') up i p.
Proof.
  intros R (m & a & z & I & J & L). apply In_nth_error in I as (k & N). pose proof (rows_own i _ _ R) as R'. rewrite own_app in R'. destruct (mess_more up _ _ _ _ _ R' N) as (m' & N' & _ & _ & _ & Inc & _). exists m', a, z. rewrite own_app. split; [exact (nth_error_In _ _ N')|]. split; [exact (Inc _ J)|exact L].
Qed.
Lemma held_less l l' b up i p : Rows b (l ++ l') -> (forall a z j k, In (a, z, j, k) l' -> p < a) -> Held (l ++ l') up i p -> Held l up i p.
Proof.
  intros R H (m & a & z & I & J & L). rewrite own_app in I. destruct (mess_less up (own i l') (S p) ltac:(intros a0 z0 k0 K; apply own_in in K; exact (H _ _ _ _ K)) _ _ _ _ I J ltac:(lia)) as (m0 & I0 & J0). exists m0, a, z. auto.
Qed.

(** ** On a connection *)
Section Conn.
Variable t : list iev.
Definition Took2 (l : line2f) (p n : nat) : Prop := n = fst l /\ Held (took2 t (snd l)) (snd l) (fst l) p.
Definition Unsent2 (l : line2f) (p : nat) : Prop := p < len (octets (isaid (from_ (snd l)) t)) /\ forall i, ~ Held (wrote2 t (snd l)) (snd l) i p.
Lemma took2_one l p n n' : Took2 l p n -> Took2 l p n' -> n = n'. Proof. intros (-> & _) (-> & _). reflexivity. Qed.
Definition Src2 := With_units (Free t) Took2 Unsent2.
Definition Desync2 : Prop := Desync_u (free_deeds t) Took2 Unsent2.
Theorem src2_exact : Breach Src2 <-> Desync2. Proof. exact (units_exact _ _ _ _ took2_one (free_exact t)). Qed.
Theorem src2_core : Core Src2 <-> ~ Desync2. Proof. exact (units_core _ _ _ _ took2_one (free_core t)). Qed.
End Conn.
Lemma isaid_app who t t' : isaid who (t ++ t') = isaid who t ++ isaid who t'. Proof. apply flat_map_app. Qed.
Lemma frames_high l : forall a b z i k, In (b, z, i, k) (frames_of a l) -> z <= a + len (octets l).
Proof.
  induction l as [|[txt x] l IH]; intros a b z i k I; [destruct I|]. cbn [frames_of] in I. change (octets ((txt, x) :: l)) with (txt ++ octets l). rewrite length_app. destruct txt as [|c txt]; [specialize (IH _ _ _ _ _ I); cbn in *; lia|].
  destruct (kind_of x) as [[j k0]|]; [destruct I as [I|I]; [injection I; intros; subst; cbn; lia|]|]; specialize (IH _ _ _ _ _ I); cbn in *; lia.
Qed.
Lemma held_there l up i p : Held (frames_of 0 l) up i p -> p < len (octets l).
Proof. intros (m & a & z & I & J & L). destruct (mess_frames _ _ _ I _ _ J) as (k & K). apply own_in in K. pose proof (frames_high _ _ _ _ _ _ K). lia. Qed.
Lemma held_same l l' up i p : p < len (octets l) -> (Held (frames_of 0 (l ++ l')) up i p <-> Held (frames_of 0 l) up i p).
Proof.
  intros L. pose proof (frames_rows (l ++ l') 0 0 (le_n 0)) as R. rewrite frames_app in *. split; [|exact (held_more _ _ _ _ _ _ R)]. apply (held_less _ _ _ _ _ _ R). intros a z j k I. destruct (rows_low _ _ _ _ _ _ (frames_rows l' (0 + len (octets l)) _ (le_n _)) I). lia.
Qed.
Lemma took_written2 t s l p n : IRun t s -> Took2 t l p n -> p < len (octets (isaid (from_ (snd l)) t)).
Proof. intros R (_ & H). apply held_there in H. destruct (read_octets _ _ (other (from_ (snd l))) R) as (z & E). replace (other (other (from_ (snd l)))) with (from_ (snd l)) in E by (now destruct (snd l)). rewrite E, length_app. lia. Qed.
Lemma irun_split t t' : forall s, IRun (t ++ t') s -> exists s1, IRun t s1.
Proof. induction t' as [|e t' IH] using rev_ind; intros s R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. inversion R as [E|t0 s0 e0 s1 R0 S E]; [now destruct (t ++ t')|]. apply app_inj_tail in E as [-> _]. eauto. Qed.
Theorem unsourced2_then t s l p n t1 t2 : IRun t s -> t = t1 ++ t2 -> Took2 t1 l p n -> (Unsent2 t l p <-> forall i, ~ Held (wrote2 t1 (snd l)) (snd l) i p).
Proof.
  intros R -> T. destruct (irun_split _ _ _ R) as (s1 & R1). pose proof (took_written2 _ _ _ _ _ R1 T) as L. unfold Unsent2, wrote2. rewrite isaid_app, octets_app, length_app. split.
  - intros (_ & N) i H. apply (N i). now apply held_same.
  - intros N. split; [lia|]. intros i H. apply (N i). now apply held_same in H.
Qed.
Lemma took2_stays t t' l p n : Took2 t l p n -> Took2 (t ++ t') l p n.
Proof. intros (E & H). split; [exact E|]. unfold took2. rewrite iread_app. apply held_same; [exact (held_there _ _ _ _ H)|exact H]. Qed.
Lemma unsent2_stays t t' l p : Unsent2 t l p -> Unsent2 (t ++ t') l p.
Proof. intros (L & N). unfold Unsent2, wrote2. rewrite isaid_app, octets_app, length_app. split; [lia|]. intros i H. apply (N i). now apply held_same in H. Qed.
Theorem unsourced2_stays t t' : D_unsourced (Took2 t) (Unsent2 t) -> D_unsourced (Took2 (t ++ t')) (Unsent2 (t ++ t')) /\ Desync2 (t ++ t') /\ ~ Core (Src2 (t ++ t')).
Proof.
  intros (l & p & n & T & U). assert (D : D_unsourced (Took2 (t ++ t')) (Unsent2 (t ++ t'))) by (exists l, p, n; split; [now apply took2_stays|now apply unsent2_stays]).
  assert (D' : Desync2 (t ++ t')) by (left; now right). split; [exact D|]. split; [exact D'|]. apply breach_out. now apply src2_exact.
Qed.
Theorem same_sourced t : (forall who, Consistent who t) -> ~ D_unsourced (Took2 t) (Unsent2 t).
Proof.
  intros C ([i up] & p & n & (_ & H) & _ & N). cbn [fst snd] in *. apply (N i). unfold wrote2. pose proof (C (other (from_ up))) as E. unfold Consistent in E. replace (other (other (from_ up))) with (from_ up) in E by (now destruct up).
  pose proof (held_there _ _ _ _ H) as L. rewrite <- (firstn_skipn (len (iread (other (from_ up)) t)) (isaid (from_ up) t)), <- E. now apply held_same.
Qed.

(** ** Two executions *)
(** The server writes an octet in no message; the client has it for the
    response to the request on 1. *)
Definition ghost2 : list iev := asks2 ++ say_ Server [x63] None ++ [IRead Client [x63] (head_ 1 true ok_) true].
Theorem ghost2_out : (exists s, IRun ghost2 s) /\ D_unsourced (Took2 ghost2) (Unsent2 ghost2) /\ Desync2 ghost2 /\ Breach (Src2 ghost2) /\ Core (Free ghost2) /\ ~ Desync (free_deeds ghost2).
Proof.
  split; [apply (igo_run ghost2 [] ist0); [constructor|vm_compute; reflexivity]|].
  assert (D : D_unsourced (Took2 ghost2) (Unsent2 ghost2)).
  { exists (1, false), 0, 1. split; [split; [reflexivity|]; exists (Mess 0 1 true Over [(0, 1)]), 0, 1; split; [vm_compute; now left|split; [now left|lia]]|]. split; [vm_compute; lia|]. intros i (m & a & z & I & _). vm_compute in I. destruct I. }
  assert (D' : Desync2 ghost2) by (left; now right). split; [exact D|]. split; [exact D'|]. split; [now apply src2_exact|].
  assert (S0 : forall i, sent (wrote2 ghost2) false i = []) by (intros i; vm_compute; reflexivity).
  assert (C : Core (Free ghost2)); [|split; [exact C|now apply free_core]].
  assert (Al : forall up, up = true -> took2 ghost2 up = wrote2 ghost2 up) by (intros up ->; vm_compute; reflexivity).
  assert (Sy : forall c, Free ghost2 (Says c) -> snd (c_line c) = true /\ Free2 (fun _ => wrote2 ghost2 true) (fun _ => wrote2 ghost2 true) (fun _ _ => False) (fun _ => False) (Says c)).
  { intros c H. inversion H as [up i n m I|up j i n m m' I J T| |]; subst; (destruct up; [|exfalso]).
    - split; [reflexivity|]. exact (F_said (fun _ => wrote2 ghost2 true) (fun _ => wrote2 ghost2 true) _ _ true i n m I).
    - destruct (said_all (wrote2 ghost2) (fun up => frames_rows _ 0 0 (le_n 0)) false n i m I) as (m' & J & _). rewrite S0 in J. destruct J.
    - split; [reflexivity|]. rewrite (Al true eq_refl) in I. exact (F_read (fun _ => wrote2 ghost2 true) (fun _ => wrote2 ghost2 true) _ _ true j i n m m' I J T).
    - rewrite S0 in J. destruct J. }
  assert (C0 : Core (Free2 (fun _ => wrote2 ghost2 true) (fun _ => wrote2 ghost2 true) (fun _ _ => False) (fun _ => False))).
  { apply two_same; [intros _; apply frames_rows; lia|intros _; apply frames_rows; lia|intros _; exists (len (wrote2 ghost2 true)); now rewrite firstn_all|tauto|tauto]. }
  constructor.
  - intros c d A B. exact (k_line _ C0 _ _ (proj2 (Sy _ A)) (proj2 (Sy _ B))).
  - intros m q c d x y A. apply answers2 in A as (i & x0 & _ & _ & I & _). rewrite S0 in I. destruct I.
  - intros m q r A. apply answers2 in A as (i & x0 & _ & _ & I & _). rewrite S0 in I. destruct I.
  - intros m c A. apply stray2 in A as (i & x0 & I & _). rewrite S0 in I. destruct I.
  - intros c d x A B. exact (k_life _ C0 _ _ _ (proj2 (Sy _ A)) (proj2 (Sy _ B))).
  - intros m b b' A. inversion A.
Qed.
Theorem refiled_sourced : ~ D_unsourced (Took2 refiled) (Unsent2 refiled) /\ D_attribution (free_deeds refiled).
Proof.
  split; [|exact (proj2 (proj2 refiled_out))]. intros ([i up] & p & n & (_ & H) & _ & N). cbn [fst snd] in *. destruct up.
  - apply (N i). exact H.
  - apply (N 1). destruct H as (m & a & z & I & J & L). assert (Q : a = 0 /\ z = 1) by (destruct i as [|[|[|[|i]]]]; vm_compute in I; try (destruct I; fail); destruct I as [<-|[]]; destruct J as [[= <- <-]|[]]; auto). destruct Q as [-> ->].
    exists (Mess 0 1 true Over [(0, 1)]), 0, 1. split; [vm_compute; now left|]. split; [now left|exact L].
Qed.
