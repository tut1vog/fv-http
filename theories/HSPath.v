(** * HS-V-C, HS551-HS555 (file HSPath): the second route, plugged in

    [HSBrief] gives two ways to the pair of invariants [HSBrief.Attrib]:
    [HFMulti.Framings] with [HFMulti.Steady], and [RefRefusals.plainly]
    with [HFMulti.NoIdled] and [HFMulti.Steady].  The review of #821
    (HS-F238) is right that this is not enough to put the second route
    into the attribution theorems that exist: they are stated with
    [HFMulti.Framings], and their proofs do not use it only at the end
    state.  [SOResp.recs_p] walks the run backwards with
    [HFMulti.framings_back] and then takes [HFMulti.MInv] and
    [HFMulti.XInv] at both ends of the step.  Knowing [HSBrief.Attrib]
    at the last state alone would not feed that induction.

    So the premise to abstract is not the pair of invariants but what the
    induction carries: a condition that steps backwards and gives the
    pair at every steady state it holds at.  [recs_p_src] takes that
    condition as a parameter, and its proof is [SOResp.recs_p]'s (the
    SD-II-O line's, #713) with the three uses of
    [HFMulti.framings_back], [HFMulti.steady_minv] and
    [HFMulti.steady_xinv] replaced by the parameter's two laws.  Nothing
    else in it changes, which is itself the finding: [HFMulti.Framings]
    enters that proof only as a backwards-closed source of the pair.

    Both routes are such a source ([framings_src], [brief_src]), so
    [recs_p_framings] reproves [SOResp.recs_p] and [recs_p_brief] gives
    the same conclusion with no agreement between the two sides on how a
    response is framed.  [idle_prefix_recs] is the payoff on the runs
    this line cares about: before the server's own 408, the records of a
    run whose refusals are plain are placed by the second route.

    What this does not do: [SORead.inst_source], [SOResp.inst_piece] and
    [SOResp.inst_attrib_r] are in the SD-II-O line's files and are still
    stated with [HFMulti.Framings].  The abstraction here is what each of
    them would need; this file does not edit another line's theorems. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response Server HFContext HFOctets HFSeq HFServerConn HFClientRead HFClientConn HFConn HFDuplex HFMulti HFDuplexEx HFMultiEx HSRefuse HSIdle SORead HFServerRead H1Ser HFExpectEx HFExpectConnEx SOResp RefRefusals HSBrief.
Import ListNotations.

(** ** A backwards-closed source of the pair of invariants *)

Section Src.

Variable P : cconn -> sconn -> Prop.
(** It steps backwards. *)
Hypothesis Pback : forall c d b b', JStep c d b b' -> P (fst b') (snd b') -> P (fst b) (snd b).
(** Where it holds on a steady state, the pair of invariants holds. *)
Hypothesis Pattrib : forall c d b, Steady c d b -> P (fst b) (snd b) -> Attrib (fst b) (snd b).

(** [SOResp.recs_p] with [HFMulti.Framings] replaced by the parameter:
    the [n]-th record under request [i] is placed in the group of [i]. *)
Theorem recs_p_src c d l b : STRun c d l b -> P (fst b) (snd b) -> reads (fst b) ->
  forall i n a e, nth_error (recs_at i l) n = Some (a, e) -> RecP (fst b) (snd b) i n a e.
Proof.
  induction 1 as [|l b b' T IH H Dn]; intros F Rk i n a e I; [destruct n; discriminate I|].
  pose proof (strun_steady _ _ _ _ T) as Sy. pose proof (SY_step _ _ _ _ Sy H Dn) as Sy'.
  pose proof (Pback _ _ _ _ H F) as F0.
  destruct (jstep_kept _ _ _ _ H) as (_ & _ & Gs & Ow & _). destruct (jstep_streams _ _ _ _ H) as (Ga & _ & _).
  destruct b as [k s], b' as [k' s']. cbn [fst snd] in *.
  pose proof (steady_run _ _ _ Sy) as R. destruct (conn_ends _ _ _ _ R) as (Rk0 & Rs0 & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Rk0) as KI.
  rewrite recs_at_snoc in I.
  inversion H as [k0 k1 s0 S1 B1 F1|k0 s0 s1 S1 B1 F1]; subst.
  - (* a client step *)
    pose proof (reads_back _ _ _ S1 Rk) as Rk'. pose proof (kstep_got _ _ _ KI S1) as Kg.
    assert (Gg : forall j, length (got_of j (c_got k)) <= length (got_of j (c_got k'))).
    { intros j. destruct Kg as [(Eg & _)|(r & q & os & x' & ck & _ & _ & _ & _ & _ & _ & Eg & _)]; rewrite Eg; [lia|rewrite got_of_app', length_app; lia]. }
    assert (Keep : forall i n a e, RecP k s' i n a e -> RecP k' s' i n a e).
    { intros i0 n0 a0 e0 (Lo & q & V0 & l0 & pn & ro & e1 & xs & r' & x' & ck & u & Nq & G & It & Ln & Lg & Wz & Cs & Ex & B & Ea & Ee).
      split; [lia|]. exists q, V0, l0, pn, ro, e1, xs, r', x', ck, u.
      assert (Li : i0 < length (c_sent k)) by (apply nth_error_Some; rewrite Nq; discriminate).
      split; [destruct Gs as (t & Et); rewrite Et, nth_error_app1 by exact Li; exact Nq|].
      split; [rewrite (firstn_grows i0 (c_sent k) (c_sent k') ltac:(lia) Gs); exact G|]. split; [exact It|]. split; [exact Ln|].
      split; [specialize (Gg i0); lia|]. split; [exact Wz|]. split; [exact Cs|]. split; [exact Ex|].
      split; [exact (begins_grows _ _ _ B Ga)|]. split; [exact Ea|exact Ee]. }
    destruct (Nat.lt_ge_cases n (length (recs_at i l))) as [Lt|Ge].
    { rewrite nth_error_app1 in I by exact Lt. exact (Keep _ _ _ _ (IH F0 Rk' _ _ _ _ I)). }
    rewrite nth_error_app2 in I by exact Ge.
    destruct Kg as [(Eg & _)|(r & q & os & x' & ck & _ & Ew & Cs & Ei & Ea & Es & Eg & Ow1)].
    + rewrite (jlab_same (k, s') (k', s') Eg) in I. destruct (n - length (recs_at i l)); discriminate I.
    + unfold jlab in I. cbn [fst] in I. rewrite Eg, nth_error_app2, Nat.sub_diag in I by lia. cbn in I.
      destruct (Nat.eqb (c_owner k) i) eqn:Ei0; [|destruct (n - length (recs_at i l)); discriminate I].
      apply Nat.eqb_eq in Ei0. subst i.
      destruct (n - length (recs_at (c_owner k) l)) as [|n1] eqn:En; [|destruct n1; discriminate I].
      cbn in I. injection I as <- <-.
      assert (Enl : n = length (recs_at (c_owner k) l)) by lia.
      rewrite (recs_at_count _ _ _ _ _ _ T) in Enl.
      destruct (proj2 (Pattrib c d (k, s') Sy F0) Rk') as (V0 & pre & E0 & G0 & _ & It). cbn [fst snd] in *.
      destruct (says_cut _ _ _ _ _ _ _ Cs) as (u & Eu & _).
      destruct (proj1 (Pattrib c d (k', s') Sy' F)) as [GI0 _]. unfold GotInv, GI in GI0. cbn [fst snd] in GI0.
      assert (Eo : got_of (c_owner k) (c_got k') = got_of (c_owner k) (c_got k) ++ [r]) by (rewrite Eg, got_of_snoc, Nat.eqb_refl; reflexivity).
      assert (Ng : got_of (c_owner k) (c_got k') <> []) by (rewrite Eo; intros Z; apply app_eq_nil in Z as [_ Z]; discriminate Z).
      destruct (GI0 (c_owner k) (or_introl Ng)) as (ws & Nw & Fa & _).
      destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eow.
      assert (Nq : nth_error (c_sent k) (c_owner k) = Some q) by (rewrite Wd, Ew, Eow, nth_error_app2, Nat.sub_diag by lia; reflexivity).
      assert (Ln : S n <= length ws).
      { apply Forall2_length in Fa. rewrite length_firstn, Eo, length_app in Fa. cbn [length] in Fa. lia. }
      split; [lia|]. exists q, V0, (firstn n ws), pre, (c_role c), (c_end k), (c_in k), r, x', ck, u.
      split; [rewrite Es; exact Nq|]. split; [rewrite Es; exact G0|]. split; [rewrite Enl; exact (It ws q Nw Nq)|].
      split; [rewrite length_firstn; lia|].
      split; [rewrite Eo, length_app; cbn [length]; lia|].
      split; [exists ws, (skipn n ws); split; [exact Nw|symmetry; apply firstn_skipn]|].
      split; [exact Cs|]. split; [exact Eu|]. split; [rewrite Ea, E0; exists []; rewrite !app_nil_r; reflexivity|].
      assert (Ek : c_all k = (V0 ++ pre) ++ c_in k) by (rewrite <- app_assoc; exact E0).
      split; [rewrite (cpos_app _ _ Ek), length_app; reflexivity|].
      unfold cpos. rewrite Ea, Ei, E0, Eu, !length_app. lia.
  - (* a server step *)
    rewrite jlab_same in I by reflexivity. rewrite app_nil_r in I.
    destruct (IH F0 Rk _ _ _ _ I) as (Lo & q & V0 & l0 & pn & ro & e1 & xs & r' & x' & ck & u & Nq & G & It & Ln & Lg & (ws & z & Nw & Ez) & Cs & Ex & B & Ea & Ee).
    pose proof (sstep_vext _ _ _ _ _ R S1 (proj1 (Pattrib c d (k', s) Sy F0))) as Vx.
    destruct (vext_grows _ _ _ _ _ Vx Nw) as (z' & Nw').
    split; [exact Lo|]. exists q, V0, l0, pn, ro, e1, xs, r', x', ck, u.
    split; [exact Nq|]. split; [rewrite (vext_firstn _ _ _ _ Vx Lo); exact G|]. split; [exact It|]. split; [exact Ln|]. split; [exact Lg|].
    split; [exists (ws ++ z'), (z ++ z'); split; [exact Nw'|rewrite Ez, app_assoc; reflexivity]|].
    auto.
Qed.

End Src.

(** ** Both routes are such a source *)

(** The first route: this is [SOResp.recs_p]'s own premise. *)
Corollary framings_src c d b : Steady c d b -> Framings (fst b) (snd b) -> Attrib (fst b) (snd b).
Proof. exact (framings_attrib c d b). Qed.

Definition Brief (k : cconn) (s : sconn) : Prop := plainly s /\ NoIdled (s_log s).

Lemma noidled_jstep c d b b' : JStep c d b b' -> NoIdled (s_log (snd b')) -> NoIdled (s_log (snd b)).
Proof.
  intros H N. destruct H as [k k' s S1 _|k s s' S1 _]; cbn [snd] in *; [exact N|exact (noidled_back d s s' S1 N)].
Qed.

Lemma brief_jstep c d b b' : JStep c d b b' -> Brief (fst b') (snd b') -> Brief (fst b) (snd b).
Proof.
  intros H [Pl N]. split; [exact (plainly_jstep c d b b' H Pl)|exact (noidled_jstep c d b b' H N)].
Qed.

Corollary brief_src c d b : Steady c d b -> Brief (fst b) (snd b) -> Attrib (fst b) (snd b).
Proof. intros Sy [Pl N]. exact (brief_attrib c d b Sy Pl N). Qed.

(** ** The same attribution theorem by each route *)

(** The first route reproves [SOResp.recs_p]. *)
Theorem recs_p_framings c d l b : STRun c d l b -> Framings (fst b) (snd b) -> reads (fst b) ->
  forall i n a e, nth_error (recs_at i l) n = Some (a, e) -> RecP (fst b) (snd b) i n a e.
Proof. exact (recs_p_src Framings framings_back framings_src c d l b). Qed.

(** The second route: no agreement between the two sides on framing. *)
Theorem recs_p_brief c d l b : STRun c d l b -> plainly (snd b) -> NoIdled (s_log (snd b)) -> reads (fst b) ->
  forall i n a e, nth_error (recs_at i l) n = Some (a, e) -> RecP (fst b) (snd b) i n a e.
Proof.
  intros T Pl N. exact (recs_p_src Brief brief_jstep brief_src c d l b T (conj Pl N)).
Qed.

(** ** On the prefix before the server's own 408 *)

(** The runs this line cares about end with the connection's own 408, so
    [HFMulti.NoIdled] fails at the last state.  On the prefix the server
    had before it wrote that response, the second route places the
    records, with no [HFMulti.Framings] in the premises. *)
Corollary idle_prefix_recs c d l b (lg : list entry) (m : bytes) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled m] -> plainly (snd b) -> NoIdled lg ->
  exists l0 b0, STRun c d l0 b0 /\ s_log (snd b0) = lg /\ JRun c d b0 b /\
    (reads (fst b0) -> forall i n a e, nth_error (recs_at i l0) n = Some (a, e) -> RecP (fst b0) (snd b0) i n a e).
Proof.
  intros T E Pl N. destruct (run_split_before_idle c d l b lg m T E) as (l0 & b0 & T0 & E0 & R0).
  exists l0, b0. split; [exact T0|]. split; [exact E0|]. split; [exact R0|].
  intros Rk. apply (recs_p_brief c d l0 b0 T0 (plainly_run c d b0 b R0 Pl)); [rewrite E0; exact N|exact Rk].
Qed.
