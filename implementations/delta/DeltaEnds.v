(** * IV-XII-A, IV947 (file DeltaEnds): five ends of one response

    Of one response that was generated on a connection, five different
    places can be called its end.  Each is read off an execution of HF-X
    alone, as a place in the octets of the connection; none mentions a
    judgement.

    - [generated_end]: where the text that the server generated ends;
    - [written_through]: how far the server has written it;
    - [Committed]: the end that the octets written so far bind the sender
      to.  With a length, or without content, it is there from the end of
      the header section on, whatever is written after it
      ([declared_head]), and also when the rest is never written.  Where
      only the end of the connection ends the message, there is none
      before the sender has shut the connection; then it is where the
      writing stopped;
    - [read_through]: how far the receiver has read it;
    - [Confirmed]: the end that the receiver found by the protocol.

    [Committed] and [Confirmed] are relations with at most one value
    ([committed_one], [confirmed_one]): there may be none.

    - [ends_order]: read, written, generated, in this order;
    - [declared_generated]: a declared end is the generated one, if the
      text is one that a length or its status ends;
    - [declared_kept, shut_kept, confirmed_kept, committed_kept]: what a longer execution keeps;
    - [confirmed_written], [confirmed_committed]: the receiver's end is
      never past what was written; and for a text that carries its own
      end, it is the committed one.

    [DeltaEndsEx] has the ends of [HFXOctetsEx.cut_short].  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Mono SpRun Response RRole HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets.
From FvHttp Require TwoHop.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The ends *)
Definition clip (m : minst) (z : nat) : nat := Nat.min (mi_end m) (Nat.max (mi_at m) z).
Definition generated_end (m : minst) : nat := mi_end m.
Definition written_through (w : dir) (t : list xev) (m : minst) : nat := clip m (len (outs w t)).
Definition arrived_through (w : dir) (t : list xev) (m : minst) : nat := clip m (len (ins w t)).
(** Where the reader of this direction is. *)
Definition read_place (w : dir) (t : list xev) : nat := match w with ToClient => kpos (fst (replay t)) | ToServer => spos (snd (replay t)) end.
Definition read_through (w : dir) (t : list xev) (m : minst) : nat := clip m (read_place w t).
(** The octets of the message that were written. *)
Definition part_of (w : dir) (t : list xev) (m : minst) : bytes := firstn (len (mi_text m)) (skipn (mi_at m) (outs w t)).

(** The header section is in [x]; and in whatever way the octets go on,
    whoever reads the response reads [n] octets. *)
Definition Declared (meth x : bytes) (n : nat) : Prop :=
  (exists minor st rs fs x1, RHead rlenient x (1, minor) st rs fs x1) /\
  (exists y r c z, Resp rlenient false meth (x ++ y) r z c /\ len (x ++ y) = n + len z) /\
  (forall y r c z, Resp rlenient false meth (x ++ y) r z c -> len (x ++ y) = n + len z).
Definition Shut (t : list xev) : Prop := s_write (snd (replay t)) = WShut \/ s_write (snd (replay t)) = WGone.
Inductive Committed (meth : bytes) (t : list xev) (m : minst) : nat -> Prop :=
| C_declared n : Declared meth (part_of ToClient t m) n -> Committed meth t m (mi_at m + n)
| C_shut : Shut t -> (forall n, ~ Declared meth (part_of ToClient t m) n) -> (exists r, Resp rlenient true meth (part_of ToClient t m) r [] CClose) ->
    Committed meth t m (mi_at m + len (part_of ToClient t m)).
Definition Confirmed (t : list xev) (m : minst) (z : nat) : Prop := exists x, In x (reads_in t) /\ rd_from x = mi_at m /\ rd_to x = z.

(** ** The order *)
Lemma clip_mono m a b : a <= b -> clip m a <= clip m b. Proof. unfold clip. lia. Qed.
Lemma read_ins w c d t b : XRun c d t b -> read_place w t <= len (ins w t).
Proof. intros R. rewrite <- (ins_state w _ _ _ _ R), (xrun_state _ _ _ _ R). unfold read_place, r_side, kpos, spos. destruct w; lia. Qed.
Theorem ends_order w c d t b m : XRun c d t b -> mi_at m <= read_through w t m <= arrived_through w t m /\ arrived_through w t m <= written_through w t m <= generated_end m.
Proof.
  intros R. pose proof (read_ins w _ _ _ _ R) as A. pose proof (begins_le _ _ (ins_outs w _ _ _ _ R)) as B. pose proof (clip_mono m _ _ A). pose proof (clip_mono m _ _ B).
  unfold read_through, arrived_through, written_through, generated_end in *. repeat split; auto; unfold clip, mi_end; lia.
Qed.

(** ** A declared end *)
Lemma declared_one meth x n n' : Declared meth x n -> Declared meth x n' -> n = n'.
Proof. intros (_ & (y & r & c & z & R & E) & _) (_ & _ & F). specialize (F _ _ _ _ R). lia. Qed.
Lemma strict_lenient meth u r k y : RspOctets rstrict meth u r k -> Resp rlenient false meth (u ++ y) r y k.
Proof. intros H. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (H false) y)). Qed.
(** It is the generated one. *)
Theorem declared_generated meth u r k x v n : RspOctets rstrict meth u r k -> u = x ++ v -> Declared meth x n -> n = len u.
Proof. intros H -> (_ & _ & F). pose proof (strict_lenient _ _ _ _ [] H) as R. rewrite app_nil_r in R. specialize (F _ _ _ _ R). cbn in F. lia. Qed.
(** Where a length or the status ends the message, the end is there as soon
    as the header section is written. *)
Theorem declared_head meth u r k x v ver st rs fs x1 : RspOctets rstrict meth u r k -> u = x ++ v -> RHead rlenient x ver st rs fs x1 ->
  (field_values s_transfer_encoding fs = [] \/ v = []) -> Declared meth x (len u).
Proof.
  intros H -> Hh Te. pose proof (strict_lenient _ _ _ _ [] H) as R0. rewrite app_nil_r in R0.
  assert (V : exists minor, ver = (1, minor)).
  { inversion R0 as [x0 maj minor st0 rs0 fs0 x2 body tr x' c0 c Hd Mj Hb Hc E1 E2 E3 E4]; subst. destruct (same_head rlenient _ v _ [] _ _ _ _ _ _ _ _ _ _ (rprofile_le_lenient _) Hh Hd ltac:(rewrite app_nil_r; reflexivity)) as (E & _). exists minor. exact E. }
  destruct V as (minor & ->). split; [exists minor, st, rs, fs, x1; exact Hh|]. split; [exists v, r, k, []; split; [exact R0|cbn; lia]|].
  intros y r' c z R.
  (* the framing that the whole text shows, on any octets that are enough *)
  assert (Fr : exists n0, forall w, n0 <= len w -> exists r1 c1, Resp rlenient false meth (x ++ w) r1 (skipn n0 w) c1 /\ (len v = n0)).
  { destruct Te as [Te| ->]; [|exists 0; intros w _; exists r, k; split; [rewrite app_nil_r in H; exact (strict_lenient _ _ _ _ w H)|reflexivity]].
    inversion R0 as [x0 maj m1 st1 rs1 fs1 x2 b1 tr1 z1 c1 c2 Hd1 Mj1 Hb1 Hc1 E1 E2 E3 E4]; subst.
    destruct (same_head rlenient _ v _ [] _ _ _ _ _ _ _ _ _ _ (rprofile_le_lenient _) Hh Hd1 ltac:(rewrite app_nil_r; reflexivity)) as (Ev1 & <- & _ & F1 & X1). rewrite app_nil_r in X1. injection Ev1 as <-.
    destruct (rhead_cut _ _ _ _ _ _ _ Hd1) as (h & Eh & _ & G). destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (h' & -> & _ & _). rewrite <- X1, <- app_assoc in Eh. apply app_inv_tail in Eh. subst h'. subst x2.
    pose proof (TwoHop.fs_sim_values s_transfer_encoding _ _ F1) as T1. rewrite Te in T1. cbn [map] in T1. symmetry in T1. apply map_eq_nil in T1.
    assert (Bd : exists n1, len (x1 ++ v) = n1 /\ forall w, n1 <= len w -> exists b2 tr2, RBody (rp_base rlenient) false meth st minor fs1 w b2 tr2 (skipn n1 w) c1).
    { remember (x1 ++ v) as i eqn:Ei. clear Ei. inversion Hb1 as [x0 Tn1|x0 Tn1 Nb1|x0 Tn1 Nb1 Tc1 Eo1|x0 Tn1 Nb1 Ta1 Ca1 Eo1|x0 bb tt xx ff Tn1 Nb1 Or1 Bd1]; subst; try discriminate.
      - exists 0. split; [reflexivity|]. intros w _. exists [], []. apply RB_tunnel. exact Tn1.
      - exists 0. split; [reflexivity|]. intros w _. exists [], []. apply RB_nobody; assumption.
      - inversion Bd1 as [|x0 n1 bb1 xx1 T2 Ne1 Fm Fa1 Du Eb Ln1|x0 T2 Cn]; subst; [congruence| |destruct Or1; congruence]. exists (len b1). split; [rewrite length_app; cbn; lia|].
        intros w Lw. exists (firstn (len b1) w), []. apply (RB_framed _ _ _ _ _ _ _ _ _ _ false); [exact Tn1|exact Nb1|exact Or1|]. apply (B_length _ _ _ _ (len b1)); auto; [symmetry; apply firstn_skipn|rewrite length_firstn; lia]. }
    destruct Bd as (n1 & Ln & Bd). exists (len v). intros w Lw. destruct (Bd (x1 ++ w)) as (b2 & tr2 & B2); [rewrite length_app in *; lia|]. exists (mkResponse (1, minor) st rs1 fs1 b2 tr2), k. split; [|reflexivity].
    replace (skipn (len v) w) with (skipn n1 (x1 ++ w)) by (rewrite <- Ln, length_app, skipn_app, skipn_all2 by lia; cbn [app]; f_equal; lia). rewrite <- app_assoc. exact (Rs_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (G _) eq_refl B2 Hc1). }
  destruct Fr as (n0 & Fr). set (pad := repeat (Byte.x00) n0). assert (Lp : len pad = n0) by apply repeat_length.
  destruct (Fr (y ++ pad)) as (r1 & c1 & R1 & Lv); [rewrite length_app; lia|]. pose proof (rsp_more _ false _ _ _ _ _ pad R) as R2. rewrite <- app_assoc in R2.
  destruct (rsp_one_cut _ _ _ _ _ _ _ _ _ _ _ R1 R2) as (E & _). apply (f_equal (@List.length _)) in E. rewrite length_skipn, !length_app in E. rewrite !length_app. lia.
Qed.
(** A text that only the end of the connection ends declares none. *)
Theorem close_undeclared meth x minor st rs fs x1 : RHead rlenient x (1, minor) st rs fs x1 -> tunnel meth st = false -> no_body meth st = false ->
  field_values s_transfer_encoding fs = [] -> field_values s_content_length fs = [] -> forall n, ~ Declared meth x n.
Proof.
  intros Hh Tn Nb Te Cl n (_ & (y & r & c & z & R & _) & _). inversion R as [x0 maj m2 st2 rs2 fs2 x3 b2 tr2 z2 c3 c4 Hd2 Mj2 Hb2 Hc2 E1 E2 E3 E4]; subst.
  destruct (same_head rlenient _ y _ [] _ _ _ _ _ _ _ _ _ _ (rprofile_le_lenient _) Hh Hd2 ltac:(rewrite app_nil_r; reflexivity)) as (_ & <- & _ & F2 & _).
  pose proof (TwoHop.fs_sim_values s_transfer_encoding _ _ F2) as T2. pose proof (TwoHop.fs_sim_values s_content_length _ _ F2) as L2. rewrite Te in T2. rewrite Cl in L2. symmetry in T2, L2. apply map_eq_nil in T2, L2.
  inversion Hb2 as [x0 Tn1|x0 Tn1 Nb1|x0 Tn1 Nb1 Tc1 Eo1|x0 Tn1 Nb1 Ta1 Ca1 Eo1|x0 bb tt xx ff Tn1 Nb1 Or1 Bd1]; subst; try discriminate; try congruence. destruct Or1; congruence.
Qed.

(** ** One end, and it stays *)
Theorem committed_one meth t m z z' : Committed meth t m z -> Committed meth t m z' -> z = z'.
Proof. intros [n D|S N _] [n' D'|S' N' _]; [rewrite (declared_one _ _ _ _ D D'); reflexivity|destruct (N' _ D)|destruct (N _ D')|reflexivity]. Qed.
Lemma reads_apart c d t b : XRun c d t b -> len (c_in (fst b)) <= len (c_all (fst b)) /\ (forall x, In x (reads_in t) -> rd_from x < rd_to x <= kpos (fst b)) /\
  forall x y, In x (reads_in t) -> In y (reads_in t) -> rd_from x = rd_from y -> x = y.
Proof.
  induction 1 as [|t b e b' R (K & A & B) S]; [cbn; split; [lia|split; [intros x []|intros x y []]]|]. pose proof (xstep_parts _ _ _ _ _ S) as (_ & -> & Fa). destruct b as [k s]. cbn [fst] in *.
  assert (H : len (c_in (kapply e k)) <= len (c_all (kapply e k)) /\ kpos k <= kpos (kapply e k) /\ forall y, In y (ev_reads e) -> ev_reads e = [y] /\ rd_from y = kpos k /\ rd_from y < rd_to y <= kpos (kapply e k)).
  { split; [destruct e; cbn; rewrite ?length_app, ?length_skipn; lia|]. split; [destruct e; unfold kpos; cbn; rewrite ?length_app, ?length_skipn; lia|].
    intros y Iy. destruct e; try (now destruct Iy). destruct Iy as [<-|[]]. cbn [rd_from rd_to xfacts fst snd] in *. destruct Fa as (_ & Ea & Le & _). split; [reflexivity|]. split; [exact Ea|]. unfold kpos in *. cbn. rewrite length_skipn. lia. }
  destruct H as (H1 & H2 & H3). cbn [xapply fst]. unfold reads_in in *. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. split; [exact H1|]. split.
  - intros x I. apply in_app_or in I as [I|I]; [specialize (A _ I); lia|exact (proj2 (proj2 (H3 _ I)))].
  - intros x y Ix Iy E. apply in_app_or in Ix as [Ix|Ix], Iy as [Iy|Iy].
    + exact (B _ _ Ix Iy E).
    + specialize (A _ Ix). destruct (H3 _ Iy) as (_ & Z & _). lia.
    + specialize (A _ Iy). destruct (H3 _ Ix) as (_ & Z & _). lia.
    + destruct (H3 _ Ix) as (Z & _). rewrite Z in Iy. destruct Iy as [<-|[]]. reflexivity.
Qed.
Theorem confirmed_one c d t b m z z' : XRun c d t b -> Confirmed t m z -> Confirmed t m z' -> z = z'.
Proof. intros R (x & I & F & <-) (y & J & G & <-). rewrite (proj2 (proj2 (reads_apart _ _ _ _ R)) _ _ I J); congruence. Qed.
(** The receiver's end is not past what was written. *)
Theorem confirmed_written c d t b m z : XRun c d t b -> Confirmed t m z -> mi_at m < z <= len (ins ToClient t) /\ z <= len (outs ToClient t).
Proof.
  intros R (x & I & F & <-). destruct (proj1 (proj2 (reads_apart _ _ _ _ R)) _ I) as (L1 & L2). pose proof (begins_le _ _ (ins_outs ToClient _ _ _ _ R)). rewrite <- (ins_state ToClient _ _ _ _ R) in *. unfold kpos in L2. cbn [r_side] in *. lia.
Qed.

Lemma cut_more (x y : bytes) a n : exists v, firstn n (skipn a (x ++ y)) = firstn n (skipn a x) ++ v.
Proof. rewrite skipn_app, firstn_app. eauto. Qed.
Lemma part_more w t t' m : exists v, part_of w (t ++ t') m = part_of w t m ++ v.
Proof. unfold part_of, outs. rewrite flat_map_app. apply cut_more. Qed.
(** What a longer execution keeps: the end that was generated; an end that
    was declared, for a text with an end of its own; the end by shutting;
    the receiver's end. *)
Theorem declared_kept meth t t' m r k n : RspOctets rstrict meth (mi_text m) r k -> (exists v, mi_text m = part_of ToClient (t ++ t') m ++ v) ->
  Declared meth (part_of ToClient t m) n -> Declared meth (part_of ToClient (t ++ t') m) n /\ n = len (mi_text m).
Proof.
  intros H (v & Ev) D. destruct (part_more ToClient t t' m) as (u & Eu). assert (En : n = len (mi_text m)) by (apply (declared_generated _ _ _ _ (part_of ToClient t m) (u ++ v) n H); [rewrite app_assoc, <- Eu; exact Ev|exact D]). split; [|exact En].
  destruct D as ((minor & st & rs & fs & x1 & Hh) & (y & r1 & c1 & z & R1 & E1) & F). rewrite Eu in *. split; [|split].
  - destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (h & Eh & _ & G). exists minor, st, rs, fs, (x1 ++ u). rewrite Eh, <- app_assoc. apply G.
  - exists v, r, k, []. rewrite <- Ev. split; [pose proof (strict_lenient _ _ _ _ [] H) as X; rewrite app_nil_r in X; exact X|cbn; lia].
  - intros y0 r0 c0 z0 R0. rewrite <- !app_assoc in *. exact (F _ _ _ _ R0).
Qed.
Theorem shut_kept c d t t' b b' m : XRun c d t b -> XRun c d (t ++ t') b' -> Shut t -> Shut (t ++ t') /\ part_of ToClient (t ++ t') m = part_of ToClient t m.
Proof.
  intros R R' S. unfold Shut in *. rewrite <- (xrun_state _ _ _ _ R) in S. rewrite <- (xrun_state _ _ _ _ R'). destruct (xrun_split _ _ _ _ _ R') as (b0 & R0 & J). rewrite (xrun_state _ _ _ _ R0), <- (xrun_state _ _ _ _ R) in J.
  destruct (stopped_run ToClient _ _ _ _ J S) as (S' & E). cbn [Stopped] in S'. split; [exact S'|]. unfold part_of. rewrite <- (outs_state ToClient _ _ _ _ R'), <- (outs_state ToClient _ _ _ _ R), E. reflexivity.
Qed.
Theorem confirmed_kept t t' m z : Confirmed t m z -> Confirmed (t ++ t') m z.
Proof. intros (x & I & E). exists x. split; [unfold reads_in; rewrite flat_map_app; apply in_or_app; left; exact I|exact E]. Qed.
Theorem committed_kept c d meth t t' b b' m z : XRun c d t b -> XRun c d (t ++ t') b' -> (exists v, mi_text m = part_of ToClient (t ++ t') m ++ v) ->
  (Shut t \/ exists r k, RspOctets rstrict meth (mi_text m) r k) -> Committed meth t m z -> Committed meth (t ++ t') m z.
Proof.
  intros R R' P H C.
  assert (Sh : Shut t -> Committed meth (t ++ t') m z).
  { intros S. destruct (shut_kept _ _ _ _ _ _ m R R' S) as (S' & E). destruct C as [n D|S0 N X]; rewrite <- E in *; [apply C_declared; exact D|apply C_shut; [exact S'|exact N|exact X]]. }
  destruct H as [S|(r & k & H)]; [exact (Sh S)|]. destruct C as [n D|S N X]; [|apply Sh; exact S]. apply C_declared. exact (proj1 (declared_kept _ _ _ _ _ _ _ H P D)).
Qed.
(** Octets that are there past the end of a text do not matter to where a
    receiver finds the end of it. *)
Theorem confirmed_committed meth u r k y eof r' z c : RspOctets rstrict meth u r k -> Resp rlenient eof meth (u ++ y) r' z c -> z = y.
Proof.
  intros H R. pose proof (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (H eof) y)) as R1. exact (proj1 (rsp_one_cut _ _ _ _ _ _ _ _ _ _ _ R R1)).
Qed.
