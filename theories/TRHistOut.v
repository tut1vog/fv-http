(** * SD-2.0-X-A: past mechanisms that no execution of HF-X can have

    In HF-X the rules by which either end reads can be exchanged
    ([QARead], [QARecv]); how a request or a response is written can not.
    So a mechanism that needs a message which is not in order when it is
    sent has no execution, whatever the rules of reading are, on the
    connection to a client or on the one behind an intermediary.  All
    that is used here is [TRHistMech.Links].

    - [begun_strict], [given_strict]: what is sent as one message is one,
      by RFC 9112's own grammar and framing;
    - [one_framing], [one_length], [no_coding_10] (CL.TE, TE.CL, H2.TE,
      and CL.CL with two fields): not with both a coding and a length, not
      with two lengths, no coding in HTTP/1.0;
    - [no_reader_differs]: whoever reads by any of the profiles of [Spec],
      the most lenient one included, reads the message to its end and no
      further.  So there is no request that holds two (PH-09, 23), none
      with a length that is wrong for its content (PH-19), and none that
      stops short of what it says (PH-22);
    - [none_abandoned] (PH-22, and PH-06 by F-101): a client that has begun
      a message begins no other before it is out;
    - [given_one_framing], [given_whole] (PH-43, 44): the same of responses;
    - [answers_in_turn] (PH-42): the server answers its entries one after
      the other, and what it writes is for the one whose turn it is;
    - [interim_goes_on] (PH-40): a client that reads a response of status
      100 does not take it for the final one. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response RRole HFOctets HFAssoc HFServerRead HFClientRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead TREnds TRBook TRCommon TRHop TRHistMech.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Requests *)
Lemma begun_event t y : In y (begun t) -> exists t1 t2, t = t1 ++ XcStart (qi_num y) (qi_req y) (qi_text y) (qi_at y) :: t2.
Proof.
  unfold begun. rewrite in_flat_map. intros (e & I & J). destruct e; cbn in J; try contradiction. destruct J as [<-|[]]. cbn. exact (in_split _ _ I).
Qed.
Theorem begun_strict t b y : Links t b -> In y (begun t) -> exists cl, ReqOctets strict (qi_text y) (qi_req y) cl.
Proof. intros R I. destruct (begun_event _ _ I) as (t1 & t2 & ->). destruct (links_at _ _ _ _ R) as (b0 & _ & F). exact (proj2 (proj2 (proj2 F))). Qed.
Lemma strict_framing u q cl : ReqOctets strict u q cl -> exists m, fst (req_version q) = 1 /\ snd (req_version q) = m /\ exists f, Framing strict m (req_fields q) f.
Proof.
  intros [_ H]. specialize (H []). inversion H; subst. cbn. eexists. do 2 (split; [reflexivity|]). unfold ReqBody in *. destruct (bytes_eqb _ _); [destruct H5 as (_ & _ & _ & F); eauto|exists forced; eapply Body_framing; eassumption].
Qed.
Section Sent.
Variables (t : list xev) (b : cconn * sconn) (y : qinst).
Hypothesis R : Links t b.
Hypothesis I : In y (begun t).
Theorem one_framing : ~ (coded (qi_req y) <> [] /\ lengths (qi_req y) <> []).
Proof.
  destruct (begun_strict _ _ _ R I) as (cl & U). destruct (strict_framing _ _ _ U) as (m & _ & _ & f & F). intros [C L]. unfold coded, lengths in *.
  destruct F as [? ? ? ? K|? E|E]; [discriminate (K L)|exact (C E)|exact (C E)].
Qed.
Theorem one_length : coded (qi_req y) = [] -> len (cl_pieces (lengths (qi_req y))) <= 1.
Proof.
  destruct (begun_strict _ _ _ R I) as (cl & U). destruct (strict_framing _ _ _ U) as (m & _ & _ & f & F). intros C. unfold coded, lengths in *.
  destruct F as [N|? ? ? ? ? K|? E]; [now destruct N| |rewrite E; cbn; lia]. destruct (Nat.le_gt_cases (len (cl_pieces (field_values s_content_length (req_fields (qi_req y))))) 1) as [L|L]; [exact L|discriminate (K L)].
Qed.
Theorem no_coding_10 : snd (req_version (qi_req y)) = 0 -> coded (qi_req y) = [].
Proof.
  destruct (begun_strict _ _ _ R I) as (cl & U). destruct (strict_framing _ _ _ U) as (m & _ & E & f & F). intros V. rewrite V in E. subst m. unfold coded.
  destruct F as [? ? ? ? ? K|? E|E]; [discriminate (K eq_refl)|exact E|exact E].
Qed.
(** Any reader, [p], who finds one message at the beginning of that text
    has all of it ... *)
Theorem no_reader_differs p u1 u2 q1 c1 : ReqOctets p u1 q1 c1 -> qi_text y = u1 ++ u2 -> u2 = [].
Proof. destruct (begun_strict _ _ _ R I) as (cl & U). intros U1 E. rewrite E in U. exact (req_not_early _ _ _ _ _ _ _ _ U1 U). Qed.
(** ... and does not need more. *)
Theorem no_reader_waits p v q1 c1 : ReqOctets p (qi_text y ++ v) q1 c1 -> v = [].
Proof. destruct (begun_strict _ _ _ R I) as (cl & U). intros U1. exact (req_not_early _ _ _ _ _ _ _ _ U U1). Qed.
End Sent.
(** Of what is begun, everything is written or about to be. *)
Lemma begun_out t b : Links t b -> c_out (fst b) = outs ToServer t /\ forall y, In y (begun t) -> past y <= len (c_out (fst b)) + len (c_left (fst b)).
Proof.
  induction 1 as [|t [k s] e _ [O P] F]; [split; [reflexivity|intros y []]|]. unfold outs, begun in *. rewrite !flat_map_app. cbn [flat_map]. rewrite !app_nil_r. cbn [fst xapply] in *.
  destruct e; cbn [kapply c_out c_left with_mode ev_begun] in *; rewrite ?app_nil_r; try (split; [try exact O; rewrite O; reflexivity|exact P]).
  - cbn in F. destruct F as (_ & A & L & _). split; [exact O|]. intros y J. apply in_app_or in J as [J|[<-|[]]]; [specialize (P _ J); rewrite L in P; cbn in P; lia|]. unfold past. cbn. lia.
  - cbn in F. destruct F as (u & L). split; [rewrite O; reflexivity|]. intros y J. specialize (P _ J). rewrite L in P |- *. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn. rewrite !length_app in *. lia.
Qed.
Theorem none_abandoned t1 i q u a t2 b y : Links (t1 ++ XcStart i q u a :: t2) b -> In y (begun t1) -> past y <= len (outs ToServer t1) /\ past y <= a.
Proof.
  intros R J. destruct (links_at _ _ _ _ R) as (b0 & R0 & F). destruct (begun_out _ _ R0) as [O P]. cbn in F. destruct F as (_ & A & L & _). specialize (P _ J). rewrite L in P. cbn in P. rewrite <- O. lia.
Qed.

(** ** Responses *)
Lemma cut_each m gs : Cut m (map ri_rsp gs) (map ri_text gs) -> forall g, In g gs -> (exists k, RspOctets rstrict m (ri_text g) (ri_rsp g) k) \/ ByClose rstrict m (ri_text g) (ri_rsp g).
Proof.
  induction gs as [|g gs IH]; [intros _ ? []|]. cbn [map]. intros C h. inversion C as [|r u Cl E1 E2|r u k ws us U C' E1 E2]; subst.
  - symmetry in H0. apply map_eq_nil in H0. subst gs. intros [<-|[]]. now right.
  - intros [<-|J]; [left; eauto|exact (IH C' _ J)].
Qed.
Theorem given_strict t b g : Links t b -> In g (gens t) -> exists m, (exists k, RspOctets rstrict m (ri_text g) (ri_rsp g) k) \/ ByClose rstrict m (ri_text g) (ri_rsp g).
Proof.
  intros R I. unfold gens in I. apply in_flat_map in I as (e & I & J). apply in_split in I as (t1 & t2 & ->). destruct (links_at _ _ _ _ R) as ([k s] & _ & F).
  destruct e; cbn in J; try contradiction; cbn [xfacts snd] in F.
  - destruct F as (_ & _ & _ & en & _ & C). exists (amethod en). exact (cut_each _ _ C _ J).
  - destruct F as (_ & _ & _ & en & _ & C). exists (amethod en). exact (cut_each _ _ C _ J).
  - destruct J as [<-|[]]. destruct F as (_ & _ & _ & _ & _ & q & _ & C). exists (req_method q). exact (cut_each _ [g0] C _ (or_introl eq_refl)).
Qed.
Definition rcoded (r : response) : list bytes := field_values s_transfer_encoding (rsp_fields r).
(** Not both a coding and a length, where there is content at all. *)
Theorem given_one_framing t b g : Links t b -> In g (gens t) -> rcoded (ri_rsp g) <> [] -> rlengths (ri_rsp g) <> [] -> exists m, no_body m (rsp_status (ri_rsp g)) = true \/ tunnel m (rsp_status (ri_rsp g)) = true.
Proof.
  intros R I C L. destruct (given_strict _ _ _ R I) as (m & H). exists m. unfold rcoded, rlengths in *.
  assert (T : TeClose strict (snd (rsp_version (ri_rsp g))) (rsp_fields (ri_rsp g)) -> False) by (intros (_ & _ & _ & _ & K & _); discriminate (K L)).
  destruct H as [(k & H)|(mi & st & rs & fs & h & _ & _ & _ & E & _ & _ & D)].
  - destruct (H true) as [_ X]. specialize (X []). inversion X as [x maj minor st rs fs x1 bd tr x2 c0 c1 Hh V B K]; subst. match goal with H : _ = ri_rsp g |- _ => rewrite <- H in * end. cbn [rsp_fields rsp_status rsp_version snd] in *.
    inversion B; subst; auto; exfalso; try (apply T; assumption); try congruence. match goal with H : Body _ _ _ _ _ _ _ _ |- _ => apply Body_framing in H; destruct H as [? ? ? ? K1|? E|E]; [discriminate (K1 L)|exact (C E)|exact (C E)] end.
  - exfalso. rewrite E in *. cbn [rsp_fields rsp_version snd] in *. destruct D as [D|[D _]]; [exact (T D)|exact (C D)].
Qed.
(** Whoever finds one response at the beginning of the text, as an answer
    to the same method, has all of it. *)
Theorem given_whole t b g : Links t b -> In g (gens t) -> exists m, forall p u1 u2 r1 c1, RspOctets p m u1 r1 c1 -> ri_text g = u1 ++ u2 -> u2 = [].
Proof.
  intros R I. destruct (given_strict _ _ _ R I) as (m & [(k & H)|H]); exists m; intros p u1 u2 r1 c1 U E; rewrite E in H; [exact (rsp_not_early _ _ _ _ _ _ _ _ _ U H)|].
  pose proof (proj2 (rsp_octets_or_close rstrict m (u1 ++ u2) (ri_rsp g) [] CClose) (or_intror (conj H (conj eq_refl eq_refl)))) as X. destruct (U true) as [_ Y]. exact (proj1 (rsp_one_cut _ _ _ _ _ _ _ _ _ _ _ (Y u2) X)).
Qed.

(** ** Whose turn it is *)
Definition answers_ (e : xev) : option nat := match e with XsAnswer i _ _ | XsSwitch i _ => Some i | _ => None end.
Lemma links_state t b : Links t b -> b = fold_left (fun b e => xapply e b) t jfresh.
Proof. induction 1 as [|t b e R IH F]; [reflexivity|]. rewrite fold_left_app. cbn [fold_left]. now rewrite <- IH. Qed.
Lemma done_more t t' b b' : Links t b -> Links (t ++ t') b' -> s_done (snd b) <= s_done (snd b').
Proof.
  intros R. revert b'. induction t' as [|e t' IH] using rev_ind; intros b' R'.
  - rewrite app_nil_r in R'. rewrite (links_state _ _ R), (links_state _ _ R'). lia.
  - rewrite app_assoc in R'. inversion R' as [E|t0 b0 e0 R0 _ E]; [destruct (t ++ t'); discriminate E|]. apply app_inj_tail in E as [-> ->]. refine (Nat.le_trans _ _ _ (IH _ R0) _). destruct b0 as [k s]. destruct e; cbn; lia.
Qed.
Theorem answers_in_turn t1 e t2 e' t3 b i j : Links (t1 ++ e :: t2 ++ e' :: t3) b -> answers_ e = Some i -> answers_ e' = Some j -> i < j.
Proof.
  intros R A A'. destruct (links_at _ _ _ _ R) as (b0 & R0 & F). assert (E : t1 ++ e :: t2 ++ e' :: t3 = ((t1 ++ [e]) ++ t2) ++ e' :: t3) by (rewrite <- !app_assoc; reflexivity). rewrite E in R. destruct (links_at _ _ _ _ R) as (b1 & R1 & F').
  pose proof (done_more _ _ _ _ (Ln_step _ _ _ R0 F) R1) as D. destruct b0 as [k s], b1 as [k' s'].
  assert (X : i = s_done s /\ s_done (snd (xapply e (k, s))) = S i) by (destruct e; try discriminate A; injection A as <-; cbn in F; destruct F as (_ & -> & _); split; reflexivity). destruct X as [_ X]. rewrite X in D.
  assert (Y : j = s_done s') by (destruct e'; try discriminate A'; injection A' as <-; cbn in F'; exact (proj1 (proj2 F'))). cbn in D. lia.
Qed.
Theorem interim_goes_on t1 i r a z fin m t2 b : Links (t1 ++ XcRead i r a z fin m :: t2) b -> rsp_status r = 100 -> fin = false.
Proof. intros R E. destruct (links_at _ _ _ _ R) as (b0 & _ & F). cbn in F. destruct F as (_ & _ & _ & q & os & _ & ->). unfold is_final, interim_up. rewrite E. reflexivity. Qed.
