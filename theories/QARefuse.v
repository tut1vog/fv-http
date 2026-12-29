(** * QA-II-C, QA-F13 and QA-F14 (file QARefuse): what a refusal does to a
      request boundary, in the two readings of an execution

    Two readings of the same events are there.  [QATold.deed]: octets that
    were gone over for a refusal, or for an entry of no request, are
    passed over; no request was begun there.  [TRLine.acts_of] (SD-TR): a
    refusal is of a request that was begun, so that its stretch is one,
    without an end.  Here is what each of the two asks of the events, for
    any rule that both allow ([Solid], [TRLine.Orderly]).

    - [Marked]: the stretches that the events themselves say of: the
      header sections, the requests, and the refusals;
    - [framed_marks]: the boundary of SD-TR is that each of them lies in
      a request of the client's, from its first octet on (to its last, if
      it was taken for whole);
    - [framed_cutting]: so it is [Cutting], which is the boundary of QA,
      and [Turned]: each refusal that is about octets starts where a
      request starts, and does not go beyond it;
    - QA-F13: [no_refusal]: without a refusal the two are one.  And
      ([both_turned]) they are one wherever the refusals are placed right;
    - QA-F14: [turned_std]: with HF's rule every refusal is, so the two
      never differ there ([both_std]).  With another rule they do:
      [refused_twice] is an execution whose only entries are two refusals,
      one octet each: no boundary is wrong by QA, and by SD-TR one is.

    Which of the two is meant is not for this file: SD2-F05. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFDuplex HFXRun HFXInst HFXOctets QAFrame QARead QAKeep QADiffer QABound HFAssoc HFDuplexEx HFPersist HFMultiEx HFExpectConnEx HFXPairEx QAPair QAPairEx.
From FvHttp Require TREarly TRGround TRConsume TRBound TRJoint TRFree TRServe TRLine TRServe QATold.
Import ListNotations.
Import TRJoint TRServe TRLine.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The stretches that the events say of *)
Definition mark : Type := (nat * nat * bool)%type.
Definition marks1 (t1 : list xev) (e : xev) : list mark := match e with
  | XsHead _ _ => [(reached t1, 1, false)]
  | XsTake _ en a z _ _ => if a <? z then [(a, z - a, took en)] else if refused en && (a <? len (ins ToServer t1)) then [(a, 1, false)] else []
  | _ => [] end.
Definition Marked (t : list xev) (v : mark) : Prop := exists t1 e t2, t = t1 ++ e :: t2 /\ In v (marks1 t1 e).
Definition Lies (t : list xev) (v : mark) : Prop := let '(a, m, f) := v in exists y, In y (begun t) /\ qi_at y = a /\ m <= len (qi_text y) /\ (f = true -> m = len (qi_text y)).
Lemma marked_one t e v : Marked (t ++ [e]) v <-> Marked t v \/ In v (marks1 t e).
Proof.
  split.
  - intros (t1 & e1 & t2 & E & I). destruct t2 as [|x t2 _] using rev_ind.
    + apply app_inj_tail in E as [<- <-]. auto.
    + rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. left. exists t1, e1, t2. auto.
  - intros [(t1 & e1 & t2 & -> & I)|I]; [exists t1, e1, (t2 ++ [e]); rewrite <- app_assoc; auto|exists t, e, []; auto].
Qed.

(** ** The account of SD-TR has these and no others *)
Section Marks.
Variables (r : rule) (c : ccfg) (d : scfg).
Hypothesis Or : Orderly r.
(** A stretch that was begun may have grown since. *)
Definition Held (l : list mark) (v : mark) : Prop := let '(a, m, f) := v in exists m' f', In (a, m', f') l /\ m <= m' /\ (f = true -> m' = m /\ f' = true).
Lemma held_there l v : In v l -> Held l v.
Proof. destruct v as [[a m] f]. intros I. exists m, f. auto. Qed.
Lemma held_more l l' v : Held l v -> Held (l ++ l') v.
Proof. destruct v as [[a m] f]. intros (m' & f' & I & H). exists m', f'. split; [apply in_or_app; now left|exact H]. Qed.
Lemma held_grown l a m f v : Held (l ++ [(a, 1, false)]) v -> 1 <= m -> Held (l ++ [(a, m, f)]) v.
Proof.
  destruct v as [[a0 m0] f0]. intros (m' & f' & I & L & H) Le. apply in_app_or in I as [I|[I|[]]]; [exists m', f'; split; [apply in_or_app; now left|auto]|].
  injection I as <- <- <-. exists m, f. split; [apply in_or_app; right; now left|]. split; [lia|]. intros F. destruct (H F) as (_ & X). discriminate X.
Qed.
Theorem line_marks u h : TRServe.URun l0 (lstep r c d) u h -> forall v, (In v (l_eps (snd u)) -> Marked (wire 0 h) v) /\ (Marked (wire 0 h) v -> Held (l_eps (snd u)) v).
Proof.
  induction 1 as [|u h x u' U IH (e & S & K & -> & E)]; intros v.
  - split; [intros []|]. intros (t1 & e & t2 & X & _). destruct t1; discriminate X.
  - rewrite wire_app, wire_one. cbn [on_wire tn_wire flat_map fst snd Nat.eqb app]. rewrite marked_one, E.
    destruct (follow _ _ _ Or _ _ U) as (st & _ & I). destruct u as [[k s] L]. cbn [fst snd] in *. assert (R : QARead.Run r c d (wire 0 h) (k, s)) by (apply (line_run r c d); eauto).
    pose proof (reached_run _ _ _ _ _ R) as Pr. cbn [snd] in Pr. pose proof (state_ins _ _ _ ToServer _ _ R) as Ia. cbn [r_side snd] in Ia. pose proof (i_in _ _ _ _ I) as Wi. pose proof (i_sin _ _ _ _ I) as Si. cbn [fst snd] in Wi, Si.
    destruct S as (A & _ & Fa). destruct L as [p o w]. cbn [l_eps l_in] in *.
    assert (Quiet : line_on s (Ln p o w) e = Ln p o w -> marks1 (wire 0 h) e = [] -> (In v (l_eps (line_on s (Ln p o w) e)) -> Marked (wire 0 h) v \/ In v (marks1 (wire 0 h) e)) /\ (Marked (wire 0 h) v \/ In v (marks1 (wire 0 h) e) -> Held (l_eps (line_on s (Ln p o w) e)) v)).
    { intros -> ->. cbn [l_eps]. destruct (IH v) as (H1 & H2). split; [auto|]. intros [H|[]]. auto. }
    destruct e; try (apply Quiet; reflexivity); clear Quiet.
    + cbn [xfacts snd] in Fa. destruct Fa as (_ & Ea & Le). unfold Asks in A. cbn [server_ev fst snd] in A. destruct A as ((_ & Nb & T) & _). cbn [marks1 line_on].
      assert (Vm : v_mode (view s) = s_mode s /\ v_in (view s) = s_in s) by (split; reflexivity). destruct Vm as (Vm & Vi).
      destruct w.
      * destruct (Wi eq_refl) as (W1 & W2 & Ns & l & El). destruct (s_mode s) as [| | |q] eqn:M; [now destruct W2|destruct (o_pass _ Or _ _ _ _ _ ltac:(rewrite Vm; now left) Ns T)|destruct (o_pass _ Or _ _ _ _ _ ltac:(rewrite Vm; now right) Ns T)|].
        pose proof (o_body _ Or _ _ _ _ _ _ Vm T) as Pg. rewrite Vi, length_skipn in Pg. rewrite (proj2 (Nat.ltb_lt _ _)) by lia. subst p. rewrite removelast_last, <- Ea in *. cbn [l_eps]. split.
        -- intros J. apply in_app_or in J as [J|J]; [left; apply (proj1 (IH v)); apply in_or_app; now left|right; exact J].
        -- intros [J|J]; [apply (held_grown l a); [exact (proj2 (IH v) J)|lia]|apply held_there, in_or_app; now right].
      * assert (Sz : (0 <? len (s_in s)) = (a <? len (ins ToServer (wire 0 h)))) by (rewrite <- Ia, Ea; unfold spos; destruct (Nat.ltb_spec 0 (len (s_in s))), (Nat.ltb_spec (len (s_all s) - len (s_in s)) (len (s_all s))); lia || reflexivity).
        rewrite Sz. destruct (a <? e); [|destruct (refused en && _)]; cbn [l_eps]; (split; [intros J; try apply in_app_or in J as [J|J]; auto; left; exact (proj1 (IH v) J)|intros [J|J]; [first [apply held_more; exact (proj2 (IH v) J)|exact (proj2 (IH v) J)]|first [destruct J; fail|apply held_there, in_or_app; now right]]]).
    + cbn [marks1 line_on l_eps]. rewrite <- Pr. split; [intros J; apply in_app_or in J as [J|J]; [left; exact (proj1 (IH v) J)|auto]|intros [J|J]; [apply held_more; exact (proj2 (IH v) J)|apply held_there, in_or_app; now right]].
    + cbn [marks1 line_on l_eps]. split; [intros J; left; exact (proj1 (IH v) J)|intros [J|[]]; exact (proj2 (IH v) J)].
Qed.
Theorem framed_marks u h : TRServe.URun l0 (lstep r c d) u h -> (Framed (snd u) (wire 0 h) <-> forall v, Marked (wire 0 h) v -> Lies (wire 0 h) v).
Proof.
  intros U. split.
  - intros F [[a m] f] M. destruct (proj2 (line_marks _ _ U _) M) as (m' & f' & I & L & H). destruct (F _ _ _ I) as (y & Iy & Ey & Ly & Al). exists y. split; [exact Iy|]. split; [exact Ey|]. split; [lia|]. intros Z. destruct (H Z) as (<- & Q). exact (Al Q).
  - intros H a m f I. exact (H (a, m, f) (proj1 (line_marks _ _ U _) I)).
Qed.

(** ** The refusals apart *)
(** A refusal, or an entry of no request, that is about octets: those that
    it goes over, or the next one, if it goes over none and there is one. *)
Definition Turned (t : list xev) : Prop := forall t1 i en a z m due t2, t = t1 ++ XsTake i en a z m due :: t2 -> took en = false -> forall v, In v (marks1 t1 (XsTake i en a z m due)) -> Lies t v.
Hypothesis So : Solid r.
Theorem marks_cutting t b : QARead.Run r c d t b -> ((forall v, Marked t v -> Lies t v) <-> Cutting t /\ Turned t).
Proof.
  intros R. assert (Lt : forall t1 i q a z m due t2, t = t1 ++ XsTake i (Took q) a z m due :: t2 -> a < z).
  { intros t1 i q a z m due t2 ->. destruct (run_at _ _ _ _ _ _ _ R) as (b0 & b1 & R0 & S). exact (solid_step _ _ _ So _ _ _ _ _ _ _ _ _ R0 S). }
  split.
  - intros H. split; [split|].
    + intros x q I T. unfold takes in I. apply in_flat_map in I as (e & I & J). apply in_split in I as (t1 & t2 & E). destruct e; try destruct J as [<-|[]]; try destruct J. cbn [tk_entry] in T. subst en. pose proof (Lt _ _ _ _ _ _ _ _ E) as L.
      destruct (H (a, e - a, true)) as (y & Iy & Ey & _ & Al); [exists t1; eexists; exists t2; split; [exact E|]; cbn [marks1 took]; rewrite (proj2 (Nat.ltb_lt _ _) L); now left|].
      exists y. split; [exact Iy|]. specialize (Al eq_refl). split; cbn [tk_from tk_to]; lia.
    + intros t1 i q t2 E. destruct (H (reached t1, 1, false)) as (y & Iy & Ey & _); [exists t1, (XsHead i q), t2; split; [exact E|now left]|eauto].
    + intros t1 i en a z m due t2 E T v I. apply H. exists t1; eexists; exists t2. split; [exact E|exact I].
  - intros ((W & P) & N) v (t1 & e & t2 & E & I). destruct e; try (now destruct I).
    + destruct (took en) eqn:T; [|exact (N _ _ _ _ _ _ _ _ E T _ I)]. destruct en as [q| |]; try discriminate T. pose proof (Lt _ _ _ _ _ _ _ _ E) as L. cbn [marks1 took] in I. rewrite (proj2 (Nat.ltb_lt _ _) L) in I. destruct I as [<-|[]].
      destruct (W (mkTaking i (Took q) a e) q) as (y & Iy & S1 & S2); [|reflexivity|cbn [tk_from tk_to] in *; exists y; repeat split; try lia; exact Iy]. rewrite E. unfold takes. apply in_flat_map. eexists. split; [apply in_or_app; right; now left|now left].
    + destruct (P _ _ _ _ E) as (y & Iy & Ey). destruct I as [<-|[]]. exists y. split; [exact Iy|]. split; [exact Ey|]. split; [|discriminate].
      unfold begun in Iy. apply in_flat_map in Iy as (e & Ie & Iy). apply in_split in Ie as (t3 & t4 & E3). destruct e; try destruct Iy as [<-|[]]; try destruct Iy. subst t. rewrite E3 in R.
      destruct (run_at _ _ _ _ _ _ _ R) as (b0 & b1 & _ & (_ & _ & Fa)). destruct Fa as (_ & _ & _ & cl & (Nu & _)). cbn [qi_text]. destruct u; [contradiction|cbn; lia].
Qed.
Theorem framed_cutting u h : TRServe.URun l0 (lstep r c d) u h -> (Framed (snd u) (wire 0 h) <-> Cutting (wire 0 h) /\ Turned (wire 0 h)).
Proof. intros U. rewrite (framed_marks _ _ U). destruct u as [b L]. apply (marks_cutting _ b). apply (line_run r c d). eauto. Qed.
End Marks.
(** Without a refusal, and without an entry of no request, there is
    nothing more to ask. *)
Definition Served (t : list xev) : Prop := forall x, In x (takes t) -> took (tk_entry x) = true.
Lemma served_turned t : Served t -> Turned t.
Proof.
  intros S t1 i en a z m due t2 E T. exfalso. assert (X : took en = true) by (apply (S (mkTaking i en a z)); rewrite E; unfold takes; apply in_flat_map; eexists; split; [apply in_or_app; right; now left|now left]). congruence.
Qed.

(** ** The two verdicts (QA-F13) *)
(** Of one execution: [h] is SD-TR's history of it, and [h'] any that says
    of the way of the requests what [QATold] has it say. *)
Section Verdicts.
Variables (r : rule) (c : ccfg) (d : scfg).
Hypotheses (Or : Orderly r) (So : Solid r).
Theorem both_turned u h s h' : TRServe.URun l0 (lstep r c d) u h -> TRFree.Laid h s -> QATold.Told_as (map (pair 0) (wire 0 h)) h' ->
  (TRBound.BoundaryOK s <-> TRJoint.Boundary h' /\ Turned (wire 0 h)).
Proof.
  intros U L T. rewrite (line_boundary _ _ _ Or _ _ _ U L), (framed_cutting _ _ _ Or So _ _ U). destruct (proj2 (line_run r c d (wire 0 h) (fst u)) ltac:(exists (snd u), h; rewrite <- surjective_pairing; auto)) as (R & _).
  rewrite (QATold.boundary_one _ _ _ _ _ _ So R T). reflexivity.
Qed.
Corollary no_refusal u h s h' : TRServe.URun l0 (lstep r c d) u h -> TRFree.Laid h s -> QATold.Told_as (map (pair 0) (wire 0 h)) h' -> Served (wire 0 h) -> (TRBound.BoundaryOK s <-> TRJoint.Boundary h').
Proof. intros U L T Sv. rewrite (both_turned _ _ _ _ U L T). pose proof (served_turned _ Sv). tauto. Qed.
End Verdicts.

(** ** HF's own refusals are placed right (QA-F14) *)
Lemma reading_place c d t k s : XRun c d t (k, s) -> s_mode s = Reading \/ (exists q, s_mode s = Bodying q) -> s_in s <> [] ->
  exists y w rest q, In y (begun t) /\ qi_at y = reached t /\ Text q (qi_text y) /\ s_in s ++ w = qi_text y ++ rest.
Proof.
  intros R Md Ne. destruct (begun_sent _ _ _ _ _ R) as (us & Lu & Eb & Ec & Fu). destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & R2 & (w & Bw) & _).
  assert (Q : Sequence (k_proxy d) (k_lim d) (k_lv d) (s_all s) (s_log s) Reading (s_in s)) by (pose proof (server_log _ _ R2) as Q; destruct Md as [Md|(q0 & Md)]; rewrite Md in Q; [exact Q|exact (bodying_reading _ _ _ _ _ _ _ Q)]).
  assert (E : s_all s ++ (w ++ c_left k) = concat us) by (rewrite Ec, Bw, app_assoc; reflexivity).
  destruct (cut_alike _ _ _ _ _ _ _ _ _ Q Fu E) as (_ & Al).
  assert (Es : s_in s ++ (w ++ c_left k) = concat (skipn (len (s_log s)) us)).
  { rewrite Al, <- app_assoc in E. rewrite <- (firstn_skipn (len (s_log s)) us) in E at 2. rewrite concat_app in E. exact (app_inv_head _ _ _ E). }
  destruct (nth_error us (len (s_log s))) as [u|] eqn:N.
  - destruct (qinsts_at _ _ 0 0 _ _ Lu N) as (q1 & Ny). rewrite Eb.
    assert (Tx : exists q, Text q u) by (clear -Fu N; revert N; generalize (len (s_log s)); induction Fu as [|q0 u0 qs us0 H _ IH]; intros [|n] B; try discriminate; cbn in *; [injection B as ->; exists q0; exact H|eauto]).
    destruct Tx as (q & Tx). eexists _, _, (concat (skipn (S (len (s_log s))) us)), q. split; [exact (nth_error_In _ _ Ny)|]. cbn [qi_at qi_text Nat.add]. split.
    { rewrite <- (reached_run _ _ _ _ _ (run_embeds _ _ _ _ R)). cbn [snd]. unfold spos. rewrite Al at 1. rewrite length_app. lia. }
    split; [exact Tx|]. rewrite Es. clear -N. revert us N. induction (len (s_log s)) as [|n IH]; intros [|v us] N; try discriminate N; [injection N as ->; reflexivity|exact (IH _ N)].
  - apply nth_error_None in N. rewrite skipn_all2 in Es by exact N. cbn in Es. apply app_eq_nil in Es as [Z _]. contradiction.
Qed.
Lemma lies_more t t' v : Lies t v -> Lies (t ++ t') v.
Proof. destruct v as [[a m] f]. intros (y & I & H). exists y. split; [|exact H]. unfold begun in *. rewrite flat_map_app. apply in_or_app. now left. Qed.
Theorem turned_std c d t b : XRun c d t b -> Turned t.
Proof.
  intros R t1 i en a z m due t2 E T v I. subst t. apply lies_more. apply run_embeds in R. destruct (run_at _ _ _ _ _ _ _ R) as ([k s] & b1 & R0 & S). pose proof (run_returns _ _ _ _ R0) as X0.
  pose proof (reached_run _ _ _ _ _ R0) as Pr. pose proof (state_ins _ _ _ ToServer _ _ R0) as Ia. pose proof (run_kept _ _ _ _ _ R0) as Kp. unfold Kept in Kp. cbn [r_side snd] in Pr, Ia, Kp.
  destruct S as (A & _ & Fa). cbn [xfacts snd] in Fa. destruct Fa as (_ & Ea & Le). unfold Asks in A. cbn [server_ev fst snd] in A. destruct A as ((_ & _ & (Rd & _)) & _). cbn [view v_mode v_in] in Rd. cbn [marks1] in I.
  assert (Sk : len (skipn (z - a) (s_in s)) = len (s_in s) - (z - a)) by apply length_skipn. unfold spos in *.
  inversion Rd as [| |st a0 m0 z0 r0 _ D Q1 Q2 Q3 Q4| |z0 a0 _ Q1 Q2 Q3 Q4| | |]; subst en; try discriminate T.
  - assert (Ne : s_in s <> []).
    { intros Z. rewrite Z in *. cbn [List.length] in *. destruct (Nat.ltb_spec a z); [lia|]. rewrite <- Ia in I. destruct (Nat.ltb_spec a (len (s_all s))); [lia|]. rewrite andb_false_r in I. destruct I. }
    destruct (reading_place _ _ _ _ _ X0 (or_introl (eq_sym Q1)) Ne) as (y & w & rest & q & Iy & Ay & Tx & Es).
    assert (Pos : 0 < len (qi_text y)) by (destruct Tx as (cl & Nu & _); destruct (qi_text y); [contradiction|cbn; lia]).
    destruct (Nat.ltb_spec a z) as [Lt|Lt].
    + destruct I as [<-|[]]. exists y. split; [exact Iy|]. split; [lia|]. split; [|discriminate]. destruct D as [[D _]|[P _]]; [rewrite D in Sk; lia|].
      destruct (text_reads _ _ rest Tx) as (cl & Rq). rewrite <- Es in Rq. pose proof (passed_end strict _ _ _ _ _ eq_refl Rq (passed_more _ _ w (passed_by_passed _ _ _ P))) as En. apply (f_equal (@List.length _)) in En, Es. rewrite !length_app in *. lia.
    + destruct (_ && _) in I; [|destruct I]. destruct I as [<-|[]]. exists y. split; [exact Iy|]. split; [lia|]. split; [lia|discriminate].
  - assert (a = z \/ z < a) as Zz. { lia. }
    destruct (Nat.ltb_spec a z); [lia|]. destruct I.
Qed.
(** So for HF-X the two readings are the same, and both are right. *)
Theorem both_std c d u h s h' : TRServe.URun l0 (lstep (std d) c d) u h -> TRFree.Laid h s -> QATold.Told_as (map (pair 0) (wire 0 h)) h' -> TRBound.BoundaryOK s /\ TRJoint.Boundary h'.
Proof.
  intros U L T. pose proof (both_turned _ _ _ (std_orderly d) (solid_std d) _ _ _ _ U L T) as E. destruct (proj2 (line_run (std d) c d (wire 0 h) (fst u)) ltac:(exists (snd u), h; rewrite <- surjective_pairing; auto)) as (R & _).
  assert (B : TRJoint.Boundary h') by (apply (QATold.boundary_one _ _ _ _ _ _ (solid_std d) R T); exact (cutting_std _ _ _ _ (run_returns _ _ _ _ R))). split; [|exact B]. apply E. split; [exact B|exact (turned_std _ _ _ _ (run_returns _ _ _ _ R))].
Qed.

(** ** Another rule's are not *)
(** It refuses whatever is there, an octet at a time. *)
Definition nibble : rule := mkRule (fun v a m due z => v_mode v = Reading /\ (exists x, v_in v = x :: z) /\ (exists st w, a = Refused st w) /\ m = Reading) (fun _ _ => False) (fun _ _ _ => False).
Lemma nibble_orderly : Orderly nibble.
Proof.
  constructor; cbn; try contradiction.
  - intros v q a m due z M (M' & _). congruence.
  - intros v a m due z M _ (M' & _). destruct M; congruence.
  - intros v st a m due z (_ & (x & ->) & _). left. cbn. lia.
Qed.
Lemma nibble_solid : Solid nibble.
Proof. constructor; cbn; [|contradiction]. intros v q m due z (_ & _ & (st & w & E) & _). discriminate E. Qed.
Definition bite (i : nat) : xev := XsTake i (Refused 400 []) i (S i) Reading false.
Theorem refused_twice : exists c d t b, QARead.Run nibble c d t b /\ forallb (fun e => negb (skips e)) t = true /\ Cutting t /\ ~ Turned t /\
  (forall h', QATold.Told_as (map (pair 0) t) h' -> TRJoint.Boundary h') /\
  exists u h s, TRServe.URun l0 (lstep nibble c d) u h /\ wire 0 h = t /\ TRFree.Laid h s /\ ~ TRBound.BoundaryOK s.
Proof.
  destruct (here_write (fun _ => qa) (fun _ => 1) (fun _ => ok3) cl2 origin2 (fun _ => fine_a) (fun _ => eq_refl) eq_refl nibble 0 0 0 0 [] cfresh sfresh (Run_here _ _ _)) as (k & s & R & H); [constructor; try reflexivity; cbn; lia|reflexivity|].
  destruct H as [H1 H2 H3 H4 H5 H6 H7 H8 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 T1 T2 L1 L2 L3 L4].
  assert (I0 : s_in s = ga) by (rewrite G2; reflexivity). assert (A0 : s_all s = ga) by (rewrite G1; reflexivity). assert (Lg : s_log s = []) by (rewrite G4; reflexivity). clear H1 H2 H3 H4 H5 H6 H7 H8 G1 G2 G4 G6 G7 G8 G9 G11 L1 L2 L3 L4 T1 T2.
  cbn [app] in R. match type of R with QARead.Run _ _ _ ?t0 _ => set (t := t0) in * end.
  assert (R1 : QARead.Run nibble cl2 origin2 (t ++ [bite 0]) (xapply (bite 0) (k, s))).
  { apply ask_step; try reflexivity; try assumption; [split; [discriminate|]; cbn [r_take nibble view v_in v_mode]; rewrite I0; split; [exact G5|]; split; [eexists; vm_compute; reflexivity|]; split; [eauto|reflexivity]|]. cbn [bite xfacts snd]. unfold spos. rewrite I0, A0, Lg, Nat.sub_diag. split; [reflexivity|]. split; [reflexivity|]. vm_compute. lia. }
  assert (R2 : QARead.Run nibble cl2 origin2 ((t ++ [bite 0]) ++ [bite 1]) (xapply (bite 1) (xapply (bite 0) (k, s)))).
  { unfold xapply at 2. cbn [fst snd]. unfold xapply in R1. cbn [fst snd] in R1. apply ask_step; try reflexivity; try assumption.
    - split; [discriminate|]. cbn [r_take nibble view v_in v_mode sapply bite s_in s_mode]. rewrite I0. split; [reflexivity|]. split; [eexists; vm_compute; reflexivity|]. split; [eauto|reflexivity].
    - cbn [bite xfacts snd sapply s_log]. unfold spos. cbn [s_all s_in]. rewrite I0, A0, Lg. split; [reflexivity|]. split; [reflexivity|]. vm_compute. lia. }
  rewrite <- app_assoc in R2. cbn [app] in R2. set (t2 := t ++ [bite 0; bite 1]) in *.
  assert (Pl : forallb (fun e => negb (skips e)) t2 = true) by reflexivity.
  assert (Cu : Cutting t2).
  { split; [intros x q I T; destruct I as [<-|[<-|[]]]; discriminate T|]. intros t1 i q t3 E. assert (I : In (XsHead i q) t2) by (rewrite E; apply in_or_app; right; now left). repeat destruct I as [I|I]; discriminate I || destruct I. }
  assert (Nt : ~ Turned t2).
  { intros N. destruct (N (t ++ [bite 0]) 1 (Refused 400 []) 1 2 Reading false [] eq_refl eq_refl (1, 1, false) (or_introl eq_refl)) as (y & [<-|[]] & E & _). discriminate E. }
  exists cl2, origin2, t2. eexists. split; [exact R2|]. do 3 (split; [assumption|]).
  split; [intros h' T; exact (proj2 (QATold.boundary_one _ _ _ _ _ _ nibble_solid R2 T) Cu)|].
  destruct (proj1 (line_run nibble cl2 origin2 _ _) (conj R2 Pl)) as (L & h & U & W). destruct (line_happened _ _ _ nibble_orderly _ _ U) as (st & La). eexists _, h, st. split; [exact U|]. split; [exact W|]. split; [exact La|].
  intros B. apply (line_boundary _ _ _ nibble_orderly _ _ _ U La) in B. apply (framed_cutting _ _ _ nibble_orderly nibble_solid _ _ U) in B as (_ & B). rewrite W in B. exact (Nt B).
Qed.
