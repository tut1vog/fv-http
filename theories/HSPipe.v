(** * HS-IV-L A: the group's reading with other requests still waiting,
      and what the run cannot do to it (HS225 to HS231)

    HS-IV-K read a completed response group's octets with exactly one
    request outstanding ([c_wait k = [q]]).  That is narrower than a real
    pipeline, and HS-F104 asked for the limit to be stated rather than
    papered over.  This file removes it: the same group reads back with a
    tail [os] of requests still waiting, and the client's run records it
    with the tail untouched.

    It also fixes two things a run cannot do at the front of a group the
    server actually wrote: it cannot read some other response there
    ([group_first]), and it cannot refuse and skip it ([group_no_skip],
    which is what rules out [HFClientConn.K_skip] inside a group).  Those
    are the two ways a run could fail to be an [HFAssoc.Answers]
    derivation; HS-O50 itself is not closed here. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS228: the group reads back with a pipeline behind it

    [HFDuplex.wrote_all] is [wrote_all] for a single waiting request.  The
    same induction carries any tail [os]: a completed group answers its own
    request and leaves the tail waiting, one place further on. *)
Theorem wrote_all_wait ro e kk q os ws w d h z : Wrote (req_method q) (offers_upgrade q) ws w d h ->
  (d = true -> z = [] /\ e = EFin) ->
  Answers ro e kk (q :: os) (w ++ z) (map (pair kk) ws) (os, after z h).
Proof.
  intros W D. induction W as [r u c U I0 J|r u C|r u k0 ws w d c U I0 NC W IH]; cbn [map].
  - pose proof (CS_read ro e _ _ _ _ _ (proj2 (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) U (finished e)) z)) as R.
    pose proof (final_interim q r I0 J) as F. destruct c; [eapply A_final; [exact R|exact F|apply A_here]|eapply A_last; [exact R|exact F|discriminate|constructor]..].
  - destruct (D eq_refl) as [-> ->]. rewrite app_nil_r. destruct (byclose_final _ _ _ C) as [I1 N].
    eapply A_last; [apply CS_read, rsp_octets_or_close; right; split; [exact (byclose_mono _ _ _ C)|split; reflexivity]| |discriminate|constructor].
    apply final_interim; [exact I1|contradiction].
  - rewrite <- app_assoc. eapply A_interim; [apply CS_read; exact (proj2 (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) U (finished e)) (w ++ z))|exact (interim_not_final q r I0)|exact NC|exact (IH D)].
Qed.

Corollary span_answers_wait ro e kk q os ws w h z : Wrote (req_method q) (offers_upgrade q) ws w false h ->
  Answers ro e kk (q :: os) (w ++ z) (map (pair kk) ws) (os, after z h).
Proof. intros W. exact (wrote_all_wait ro e kk q os ws w false h z W ltac:(discriminate)). Qed.

(** The run of HS220, with the tail of the pipeline left as it was. *)
Theorem span_records_wait c k q os ws w h z : KRun c cfresh k -> reads k -> c_wait k = q :: os -> c_in k = w ++ z ->
  Wrote (req_method q) (offers_upgrade q) ws w false h ->
  exists k', KRun c k k' /\ c_sent k' = c_sent k /\ c_wait k' = os /\
    c_got k' = c_got k ++ map (pair (c_owner k)) ws /\
    c_all k' = c_all k /\ c_out k' = c_out k /\
    (h = CKeep -> c_in k' = z) /\ (h = CClose -> c_mode k' = MClosed) /\
    (h = CTunnel -> c_in k' = z /\ c_mode k' = MSwitched).
Proof.
  intros R Rd Ew Ex W.
  pose proof (span_answers_wait (c_role c) (c_end k) (c_owner k) q os ws w h z W) as A.
  rewrite <- Ex in A. rewrite <- Ew in A.
  destruct (answers_run c k (c_wait k) (c_in k) _ _ R Rd eq_refl eq_refl A) as (k' & R' & E1 & E2 & E3 & (E4 & E5 & _) & E6).
  exists k'. split; [exact R'|]. split; [exact E1|]. split; [cbn in E2; exact E2|]. split; [exact E3|].
  split; [exact E4|]. split; [exact E5|]. cbn [snd] in E6. destruct h; cbn [after] in E6.
  - split; [intros _; exact (proj1 E6)|]. split; [discriminate|discriminate].
  - split; [discriminate|]. split; [intros _; exact E6|discriminate].
  - split; [discriminate|]. split; [discriminate|intros _; exact (conj (proj1 E6) (proj2 E6))].
Qed.

Corollary span_got_exact_wait c k q os ws w h z : KRun c cfresh k -> reads k -> c_wait k = q :: os -> c_in k = w ++ z ->
  Wrote (req_method q) (offers_upgrade q) ws w false h -> got_of (c_owner k) (c_got k) = [] ->
  exists k', KRun c k k' /\ got_of (c_owner k) (c_got k') = ws /\ c_wait k' = os /\ c_sent k' = c_sent k.
Proof.
  intros R Rd Ew Ex W G0.
  destruct (span_records_wait c k q os ws w h z R Rd Ew Ex W) as (k' & R' & E1 & E2 & E3 & _).
  exists k'. split; [exact R'|]. split; [|split; [exact E2|exact E1]].
  rewrite E3, got_of_app, G0, got_of_pairs. reflexivity.
Qed.

(** ** HS227: the three ends of a group, apart

    What the client is left with depends only on how the group ended. *)
Theorem span_end_cases c k q os ws w h z : KRun c cfresh k -> reads k -> c_wait k = q :: os -> c_in k = w ++ z ->
  Wrote (req_method q) (offers_upgrade q) ws w false h ->
  exists k', KRun c k k' /\ c_wait k' = os /\ c_got k' = c_got k ++ map (pair (c_owner k)) ws /\
    match h with
    | CKeep => c_in k' = z
    | CClose => c_mode k' = MClosed
    | CTunnel => c_in k' = z /\ c_mode k' = MSwitched
    end.
Proof.
  intros R Rd Ew Ex W.
  destruct (span_records_wait c k q os ws w h z R Rd Ew Ex W) as (k' & R' & _ & E2 & E3 & _ & _ & Hk & Hc & Ht).
  exists k'. split; [exact R'|]. split; [exact E2|]. split; [exact E3|].
  destruct h; [exact (Hk eq_refl)|exact (Hc eq_refl)|exact (Ht eq_refl)].
Qed.

(** ** HS229 to HS231: what a run cannot do at the front of a group

    A step that reads at the front of a group the server wrote reads that
    group's first response, up to runs of spaces — not some other
    response. *)
Lemma group_no_refuse ro e m u r k rest : RspOctets rstrict m u r k -> ~ ClientSays ro e m (u ++ rest) CRefuse.
Proof.
  intros U H. inversion H as [|A _| | | |]; subst.
  apply A. exists [], false, r, rest, k. split; [|discriminate].
  rewrite app_nil_r. exact (proj2 (rsp_octets_mono _ (rfloor ro) _ _ _ _ (rprofile_le_strict_floor ro) U false) rest).
Qed.

Theorem group_first ro e q ws w h z r' x' k' : Wrote (req_method q) (offers_upgrade q) ws w false h ->
  ClientSays ro e (req_method q) (w ++ z) (CRead r' x' k') ->
  exists r ws0, ws = r :: ws0 /\ rsp_sim r r'.
Proof.
  intros W. remember false as d eqn:Ed. revert z r' x' k'. destruct W as [r u c U I0 J|r u C|r u k0 ws w d c U I0 NC W]; intros z r2 x2 k2 H.
  - exists r, []. split; [reflexivity|].
    exact (proj1 (front_read ro e _ u r c z (u ++ z) [] r2 x2 k2 U (eq_sym (app_nil_r _)) H)).
  - discriminate Ed.
  - exists r, ws. split; [reflexivity|].
    refine (proj1 (front_read ro e _ u r k0 (w ++ z) ((u ++ w) ++ z) [] r2 x2 k2 U _ H)).
    rewrite app_nil_r, app_assoc. reflexivity.
Qed.

(** And a step at the front of such a group cannot refuse it, so it cannot
    skip it either: [HFClientConn.K_skip] needs a [CRefuse]. *)
Theorem group_no_skip ro e q ws w h z : Wrote (req_method q) (offers_upgrade q) ws w false h ->
  ~ ClientSays ro e (req_method q) (w ++ z) CRefuse.
Proof.
  intros W. remember false as d eqn:Ed. revert z. destruct W as [r u c U I0 J|r u C|r u k0 ws w d c U I0 NC W]; intros z H.
  - exact (group_no_refuse ro e _ u r c z U H).
  - discriminate Ed.
  - refine (group_no_refuse ro e _ u r k0 (w ++ z) U _). rewrite app_assoc. exact H.
Qed.

(** A step that records a response while the client stands at the front of
    such a group records that group's first response, up to runs of
    spaces.  Together with [group_no_skip] this closes the two ways a
    reading step could fail to be a step of an [Answers] derivation. *)
Theorem group_step_first c k q os ws w h z k2 r : reads k -> c_wait k = q :: os -> c_in k = w ++ z ->
  Wrote (req_method q) (offers_upgrade q) ws w false h ->
  KStep c k k2 -> c_got k2 = c_got k ++ [(c_owner k, r)] ->
  exists r0 ws0, ws = r0 :: ws0 /\ rsp_sim r0 r.
Proof.
  intros Rd Ew Ex W S0 Eg.
  assert (N : forall p : nat * response, c_got k ++ [p] <> c_got k).
  { intros p E. assert (L : length (c_got k ++ [p]) = length (c_got k)) by (rewrite E; reflexivity).
    rewrite length_app in L. cbn [length] in L. lia. }
  destruct S0 as [y ? ?|e0 ? ?|q0 u cl ? ? ? ? ? J|v u ? ?|q0 os0 r0 x0 k0 ? Ew0 Cs Ff|q0 os0 r0 x0 k0 ? Ew0 Cs Ff|q0 os0 st x0 ? ? ? ?|n0 ? ? ? ?|?|];
    cbn [c_got] in Eg; try (destruct (N _ (eq_sym Eg))).
  - (* K_interim *) rewrite Ew in Ew0. apply app_inv_head in Eg.
    assert (Eq : q0 = q) by congruence. assert (Er : r0 = r) by congruence. subst q0 r0.
    rewrite Ex in Cs. exact (group_first _ _ _ _ _ _ _ _ _ _ W Cs).
  - (* K_final *) rewrite Ew in Ew0. apply app_inv_head in Eg.
    assert (Eq : q0 = q) by congruence. assert (Er : r0 = r) by congruence. subst q0 r0.
    rewrite Ex in Cs. exact (group_first _ _ _ _ _ _ _ _ _ _ W Cs).
  - (* K_skip: the record list does not grow *)
    destruct (interim_up (offers_upgrade q0) st); cbn [c_got] in Eg; destruct (N _ (eq_sym Eg)).
Qed.

(** ** Towards HS-O50: two lemmas about [Answers] derivations themselves

    More octets arriving, and the end of the input being learnt, do not
    undo a reading: a derivation over [x] is one over [x ++ y], under any
    ending, as long as the one it was made under was not [EFin] already
    (after [EFin] nothing more arrives anyway). *)
Definition lift_next (y : bytes) (n : cnext) : cnext :=
  match n with CNext x => CNext (x ++ y) | CSwitched x => CSwitched (x ++ y) | CStop => CStop | CAdrift => CAdrift end.

Lemma answers_keeps ro e e' kk os x l n y : e <> EFin -> Answers ro e kk os x l n ->
  Answers ro e' kk os (x ++ y) l (fst n, lift_next y (snd n)).
Proof.
  intros Ne A. induction A as [kk os x|kk q os x r x1 c l n H Ff NC A IH|kk q os x r x1 c H Ff Cl|kk q os x r x1 l n H Ff A IH|kk q os x r x1 c n H Ff Ck T]; cbn [fst snd lift_next].
  - apply A_here.
  - exact (A_interim ro e' kk q os (x ++ y) r (x1 ++ y) c l _ (client_keeps _ _ _ _ _ _ _ _ _ H Ne) Ff NC IH).
  - exact (A_told ro e' kk q os (x ++ y) r (x1 ++ y) c (client_keeps _ _ _ _ _ _ _ _ _ H Ne) Ff Cl).
  - exact (A_final ro e' kk q os (x ++ y) r (x1 ++ y) l _ (client_keeps _ _ _ _ _ _ _ _ _ H Ne) Ff IH).
  - assert (En : n = match c with CKeep => CNext x1 | CClose => CStop | CTunnel => CSwitched x1 end)
      by (inversion T; subst; try reflexivity;
          match goal with X : _ \/ _ |- _ => destruct X as [E|[E|E]]; discriminate E end).
    subst n. destruct c; [contradiction| |]; cbn [lift_next];
      refine (A_last ro e' kk q os (x ++ y) r (x1 ++ y) _ _ (client_keeps _ _ _ _ _ _ _ _ _ H Ne) Ff ltac:(discriminate) _); constructor.
Qed.

(** And one derivation continues another: what the client reads next, from
    where the first left off, extends it. *)
Lemma answers_compose ro e kk os x l os1 x1 l1 n : Answers ro e kk os x l (os1, CNext x1) ->
  Answers ro e (kk + (length os - length os1)) os1 x1 l1 n -> Answers ro e kk os x (l ++ l1) n.
Proof.
  intros A. remember (os1, CNext x1) as st eqn:Es. revert os1 x1 Es l1 n.
  induction A as [kk os x|kk q os x r x2 c l n0 H Ff NC A IH|kk q os x r x2 c H Ff Cl|kk q os x r x2 l n0 H Ff A IH|kk q os x r x2 c n0 H Ff Ck T];
    intros os1 x3 Es l1 n2 A2.
  - injection Es as <- <-. rewrite Nat.sub_diag, Nat.add_0_r in A2. exact A2.
  - cbn [app]. exact (A_interim ro e kk q os x r x2 c (l ++ l1) n2 H Ff NC (IH _ _ Es _ _ A2)).
  - discriminate Es.
  - cbn [app]. rewrite Es in A. refine (A_final ro e kk q os x r x2 (l ++ l1) n2 H Ff (IH _ _ Es _ _ _)).
    destruct (answers_left _ _ _ _ _ _ _ _ A) as (done & Ed).
    assert (Le : length os1 <= length os) by (rewrite Ed, length_app; lia).
    replace (S kk + (length os - length os1)) with (kk + (length (q :: os) - length os1)) by (cbn [length]; lia). exact A2.
  - exfalso. inversion T as [? ?|? ?|? ?|v Cv|?|?|]; subst; [contradiction|discriminate Es..].
Qed.
