(** * HS485: the client's own records are a well-formed table

    [RHccI.ObsWF] asks the reader's spans to be a [RHccI.Seq]: non-empty
    and never overlapping, in the order the table lists them.  HS463 got
    that for free, because its [ic] was built from the writer's table.
    With the reader's side taken from the reader ([HSProjRead.ic_ev]) it
    has to be proved, and it is proved here from the run itself: a record
    is appended with the client's consumed position before and after the
    step that made it ([SORead.jlab]), and that position never goes back
    ([SORead.kstep_cpos]), so a record begins at or after the end of
    every record before it.  Non-emptiness is the [a < e] of
    [SORead.RecOK].

    This is the first of the two conditions F208 needs at the level of a
    whole connection; the other is the writer's table, which HS471–HS472
    built from the groups. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  H1Joint SORead SOResp
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSProjResp HSProjIg HSProjRead HSProjMeet HSProjJoin HSFixed HSHccFix HSProjReq HSProjWf HSProjNone HSProjConn.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Import RHccI.

Lemma map_snd_ic_ev l : map snd (ic_ev l) = map (fun x => (snd (fst x), snd x)) (recs l).
Proof. unfold ic_ev. rewrite map_map. reflexivity. Qed.

(** Every record of a run ends at or before the client's consumed
    position, and the records never overlap. *)
Theorem ic_ev_excl c d l k s : STRun c d l (k, s) ->
  H1Joint.Excl (map snd (ic_ev l)) /\ (forall i a e, In (i, a, e) (recs l) -> e <= cpos k).
Proof.
  intros T. remember (k, s) as b eqn:Eb. revert k s Eb.
  induction T as [|l b b' T IH H Dn]; intros k s Eb.
  - split; [intros i j L1 L2; cbn in L2; lia|intros i a e []].
  - subst b'. destruct b as [k0 s0].
    destruct (IH k0 s0 eq_refl) as (Ex & Bd).
    pose proof (strun_steady _ _ _ _ T) as Sy.
    pose proof (steady_run _ _ _ Sy) as R.
    destruct (conn_ends _ _ _ _ R) as (Rk0 & _ & _).
    pose proof (krun_inv _ _ _ (cfresh_inv c) Rk0) as KI.
    assert (Cp : cpos k0 <= cpos k /\ (c_got k = c_got k0 \/ cpos k0 <= cpos k)).
    { inversion H as [k1 k2 s1 S1 B1 F1|k1 s1 s2 S1 B1 F1]; subst.
      - cbn [fst] in KI. split; [exact (kstep_cpos _ _ _ KI S1)|right; exact (kstep_cpos _ _ _ KI S1)].
      - split; [lia|left; reflexivity]. }
    destruct Cp as (Cmono & _).
    assert (Enew : forall i a e, In (i, a, e) (match jlab (k0, s0) (k, s) with JRec i a e => [(i, a, e)] | JNone => [] end) -> a = cpos k0 /\ e = cpos k).
    { unfold jlab. cbn [fst]. destruct (nth_error (c_got k) (length (c_got k0))) as [(i0, r0)|].
      - intros i a e [E|[]]. injection E as <- <- <-. split; reflexivity.
      - intros i a e []. }
    split.
    + rewrite map_snd_ic_ev, recs_snoc, map_app. apply excl_app.
      * rewrite <- map_snd_ic_ev. exact Ex.
      * intros i j L1 L2. rewrite length_map in L2.
        destruct (jlab (k0, s0) (k, s)) as [i0 a0 e0|]; cbn in L2; lia.
      * intros s1 s2 I1 I2. apply in_map_iff in I1 as (((i1 & a1) & e1) & <- & I1).
        apply in_map_iff in I2 as (((i2 & a2) & e2) & <- & I2). cbn [fst snd].
        destruct (Enew _ _ _ I2) as (-> & _). exact (Bd _ _ _ I1).
    + rewrite recs_snoc. intros i a e I. apply in_app_or in I as [I|I].
      * pose proof (Bd _ _ _ I). lia.
      * destruct (Enew _ _ _ I) as (_ & ->). lia.
Qed.

Theorem ic_ev_nonempty c d l k s : STRun c d l (k, s) -> Framings k s -> reads k ->
  SMCore.NonEmptyReads (map snd (ic_ev l)).
Proof.
  intros T F Rk j L. rewrite map_snd_ic_ev in L |- *. rewrite length_map in L.
  destruct (nth_error (recs l) j) as [((i0, a0), e0)|] eqn:N; [|apply nth_error_None in N; lia].
  rewrite (nth_indep _ _ (let x := (0, 0, 0) in (snd (fst x), snd x))) by (rewrite length_map; lia).
  rewrite (map_nth (fun x => (snd (fst x), snd x))).
  rewrite (nth_error_nth _ _ (0, 0, 0) N). cbn [fst snd].
  pose proof (recs_ok c d l (k, s) T F Rk i0 a0 e0 (nth_error_In _ _ N)) as (_ & _ & _ & _ & Lt & _).
  exact Lt.
Qed.

(** The reader's table is well formed in the sense [RHccI.ObsWF] asks. *)
Theorem ic_ev_seq c d l k s : STRun c d l (k, s) -> Framings k s -> reads k ->
  RHccI.Seq (map snd (ic_ev l)).
Proof.
  intros T F Rk. split; [exact (proj1 (ic_ev_excl c d l k s T))|exact (ic_ev_nonempty c d l k s T F Rk)].
Qed.

(** ** HS486: the writer's table is well formed too

    [ig_of] lays the groups out one after another, so its spans are
    ordered and non-empty once each group starts where the one before
    ended ([chained]) and no response has empty text. *)

Fixpoint chained (gs : list (nat * list bytes)) (lo : nat) : Prop :=
  match gs with [] => True | (a, us) :: t => a = lo /\ chained t (a + list_sum (ilens us)) end.

Fixpoint gend (gs : list (nat * list bytes)) (lo : nat) : nat :=
  match gs with [] => lo | (a, us) :: t => gend t (a + list_sum (ilens us)) end.

Lemma gend_app : forall gs x lo, gend (gs ++ [x]) lo = gend [x] (gend gs lo).
Proof.
  induction gs as [|(a, us) gs IH]; intros x lo; [reflexivity|cbn [app gend]; apply IH].
Qed.

Lemma chained_app : forall gs x lo, chained gs lo -> chained [x] (gend gs lo) -> chained (gs ++ [x]) lo.
Proof.
  induction gs as [|(a, us) gs IH]; intros x lo C C'; [exact C'|].
  destruct C as (<- & C). split; [reflexivity|exact (IH x _ C C')].
Qed.

Lemma map_fst_tagged i sps : map fst (tagged i sps) = sps.
Proof. unfold tagged. rewrite map_map. cbn [fst]. apply map_id. Qed.

Lemma spans_of_le : forall ls off sp, In sp (H1Joint.spans_of off ls) -> snd sp <= off + list_sum ls.
Proof.
  induction ls as [|l ls IH]; intros off sp I; [destruct I|].
  cbn [H1Joint.spans_of] in I.
  replace (list_sum (l :: ls)) with (l + list_sum ls) by reflexivity.
  destruct I as [<-|I]; cbn [snd]; [lia|].
  pose proof (IH (off + l) sp I). lia.
Qed.

Lemma spans_of_pos : forall ls off sp, Forall (fun l => 0 < l) ls -> In sp (H1Joint.spans_of off ls) -> fst sp < snd sp.
Proof.
  induction ls as [|l ls IH]; intros off sp Fa I; [destruct I|].
  inversion Fa as [|l0 ls0 Pl Fa0]; subst.
  cbn [H1Joint.spans_of] in I. destruct I as [<-|I]; cbn [fst snd]; [lia|exact (IH (off + l) sp Fa0 I)].
Qed.

Lemma nonempty_in (l : list (nat * nat)) : (forall sp, In sp l -> fst sp < snd sp) -> SMCore.NonEmptyReads l.
Proof. intros H j L. exact (H _ (nth_In l (0, 0) L)). Qed.

Lemma in_tagged i sps sp t : In (sp, t) (tagged i sps) -> In sp sps /\ t = Some i.
Proof.
  unfold tagged. intros I. apply in_map_iff in I as (sp0 & E & I0).
  injection E as <- <-. split; [exact I0|reflexivity].
Qed.

(** Every span of the table lies between the first group's start and the
    last group's end. *)
Lemma gend_ge : forall gs y, chained gs y -> y <= gend gs y.
Proof.
  induction gs as [|(a, us) gs IH]; intros y C; cbn [gend]; [lia|].
  destruct C as (<- & C). pose proof (IH _ C). lia.
Qed.

Lemma ig_of_within : forall gs i lo sp t, chained gs lo -> In (sp, t) (ig_of gs i) ->
  lo <= fst sp /\ snd sp <= gend gs lo.
Proof.
  induction gs as [|(a, us) gs IH]; intros i lo sp t C I; [destruct I|].
  destruct C as (<- & C). cbn [ig_of gend] in I |- *.
  apply in_app_or in I as [I|I].
  - destruct (in_tagged _ _ _ _ I) as (I0 & _).
    pose proof (H1Joint.spans_of_ge _ _ _ I0). pose proof (spans_of_le _ _ _ I0).
    split; [lia|].
    pose proof (gend_ge gs (a + list_sum (ilens us)) C). lia.
  - destruct (IH (S i) _ _ _ C I) as (L1 & L2). split; [lia|exact L2].
Qed.

Lemma ig_of_excl : forall gs i lo, chained gs lo -> H1Joint.Excl (map fst (ig_of gs i)).
Proof.
  induction gs as [|(a, us) gs IH]; intros i lo C; [intros x y L1 L2; cbn in L2; lia|].
  destruct C as (<- & C). cbn [ig_of]. rewrite map_app, map_fst_tagged.
  apply excl_app; [apply H1Joint.spans_of_excl|exact (IH (S i) _ C)|].
  intros s1 s2 I1 I2. pose proof (spans_of_le _ _ _ I1) as L1.
  apply in_map_iff in I2 as ((sp2 & t2) & <- & I2). cbn [fst] in *.
  destruct (ig_of_within gs (S i) _ _ _ C I2) as (L2 & _). lia.
Qed.

Lemma ig_of_nonempty : forall gs i, (forall a us, In (a, us) gs -> Forall (fun u => 0 < length u) us) ->
  SMCore.NonEmptyReads (map fst (ig_of gs i)).
Proof.
  induction gs as [|(a, us) gs IH]; intros i Pa; [intros x L; cbn in L; lia|].
  cbn [ig_of]. rewrite map_app, map_fst_tagged. apply nonempty_app.
  - apply nonempty_in. intros sp I. apply (spans_of_pos (ilens us) a sp); [|exact I].
    unfold ilens. apply Forall_map. exact (Pa a us (or_introl eq_refl)).
  - exact (IH (S i) (fun a0 us0 I => Pa a0 us0 (or_intror I))).
Qed.

Lemma ig_tags : forall gs i sp j, In (sp, Some j) (ig_of gs i) -> i <= j /\ j < i + length gs.
Proof.
  induction gs as [|(a, us) gs IH]; intros i sp j I; [destruct I|].
  cbn [ig_of length] in I |- *. apply in_app_or in I as [I|I].
  - destruct (in_tagged _ _ _ _ I) as (_ & E). injection E as <-. lia.
  - destruct (IH (S i) sp j I) as (L1 & L2). lia.
Qed.

Lemma ig_no_none : forall gs i sp, ~ In (sp, None) (ig_of gs i).
Proof.
  induction gs as [|(a, us) gs IH]; intros i sp I; [destruct I|].
  cbn [ig_of] in I. apply in_app_or in I as [I|I].
  - destruct (in_tagged _ _ _ _ I) as (_ & E). discriminate E.
  - exact (IH (S i) sp I).
Qed.

Lemma chunks_positive m : forall us ws w, GroupChunks m ws w us -> Forall (fun u => 0 < length u) us.
Proof.
  induction us as [|u us IH]; intros ws w (Ec & Lu & Ht); [constructor|].
  destruct ws as [|r ws]; [discriminate Lu|].
  constructor.
  - exact (rsptext_nonempty _ _ _ (Ht 0 r u eq_refl eq_refl)).
  - apply (IH ws (concat us)).
    split; [reflexivity|split; [cbn in Lu; lia|intros j r0 u0 N1 N2; exact (Ht (S j) r0 u0 N1 N2)]].
Qed.

Lemma firstn_s_nth {T} : forall (l : list T) j w, nth_error l j = Some w -> firstn (S j) l = firstn j l ++ [w].
Proof.
  induction l as [|x l IH]; intros [|j] w N; cbn in N; try discriminate N.
  - injection N as <-. cbn. reflexivity.
  - rewrite !firstn_cons. cbn [app]. rewrite (IH j w N). reflexivity.
Qed.

Lemma respspan_zero k s a b : RespSpan k s 0 a b -> a = 0.
Proof.
  intros (v0 & w & t & t' & q & ent & ws & h & h' & _ & _ & Gt & _ & _ & _ & _ & _ & _ & Ea & _).
  cbn [firstn] in Gt.
  assert (E0 : v0 = []) by (inversion Gt as [E|qs' rs' v1 q' ws' w' h'' G1 W1 Eq]; [congruence|destruct qs'; discriminate Eq]).
  rewrite Ea, E0. reflexivity.
Qed.

(** One group ends where the next begins. *)
Theorem respspan_chain k s i a b a' b' : RespSpan k s i a b -> RespSpan k s (S i) a' b' -> a' = b.
Proof.
  intros (v0 & w & t & t' & q & ent & ws & h & h' & Ec & Eo & Gt & Rp & Nq & Ne & Nw & Wr & Rd & Ea & Eb).
  intros (v1 & w1 & t1 & t1' & q1 & ent1 & ws1 & h1 & h1' & Ec1 & Eo1 & Gt1 & _ & _ & _ & _ & _ & _ & Ea1 & _).
  assert (G2 : GTexts (firstn (S i) (c_sent k)) (firstn (S i) (s_said s)) (v0 ++ w))
    by (rewrite (firstn_s_nth _ _ _ Nq), (firstn_s_nth _ _ _ Nw); exact (GT_snoc _ _ _ _ _ _ _ Gt Wr)).
  assert (E : v1 = v0 ++ w).
  { apply (gtexts_unique _ _ _ _ (w1 ++ t1') t' Gt1 G2).
    rewrite <- !app_assoc, <- Eo1, Eo, !app_assoc. reflexivity. }
  rewrite Ea1, E, length_app, Eb. reflexivity.
Qed.

(** ** The groups of a run, laid out end to end *)

Theorem gs_build c d l k s : STRun c d l (k, s) -> Framings k s -> reads k ->
  forall n, n <= c_owner k -> n <= s_done s ->
  exists gs, length gs = n /\ chained gs 0 /\
    (forall j a us, nth_error gs j = Some (a, us) -> RHccI.recs_at (ic_ev l) j = H1Joint.spans_of a (ilens us)) /\
    (forall a us, In (a, us) gs -> Forall (fun u => 0 < length u) us) /\
    (forall a b, RespSpan k s n a b -> gend gs 0 = a).
Proof.
  intros T F Rk. induction n as [|n IH]; intros Lo Ld.
  - exists []. split; [reflexivity|]. split; [exact I|].
    split; [intros j a us N; destruct j; discriminate N|].
    split; [intros a us []|].
    intros a b RS. cbn [gend]. symmetry. exact (respspan_zero k s a b RS).
  - destruct (IH ltac:(lia) ltac:(lia)) as (gs & Lg & C & Hd & Hp & Hg).
    destruct (resp_group_span _ _ _ _ n (strun_steady _ _ _ _ T) F Rk ltac:(lia) ltac:(lia)) as (a & b & RS & _).
    destruct (ic_meets_group c d l k s n a b T F Rk ltac:(lia) ltac:(lia) RS)
      as (q & ws & w & h & us & _ & _ & _ & Gc & Eic & Etot).
    exists (gs ++ [(a, us)]).
    split; [rewrite length_app, Lg; cbn [length]; lia|].
    split; [apply chained_app; [exact C|cbn [chained]; split; [symmetry; exact (Hg a b RS)|exact I]]|].
    split.
    + intros j a0 us0 N. destruct (lt_dec j (length gs)) as [Lt|Lt].
      * rewrite nth_error_app1 in N by lia. exact (Hd j a0 us0 N).
      * rewrite nth_error_app2 in N by lia.
        assert (Ej : j = n) by (rewrite Lg in Lt; pose proof (nth_error_Some (gs ++ [(a, us)]) j) as Hs;
          rewrite length_app, Lg in Hs; cbn [length] in Hs;
          assert (Nn : nth_error (gs ++ [(a, us)]) j <> None) by (rewrite nth_error_app2 by lia; rewrite N; discriminate);
          pose proof (proj1 Hs Nn); lia).
        rewrite Lg, Ej, Nat.sub_diag in N. cbn [nth_error] in N. injection N as <- <-.
        rewrite Ej. exact Eic.
    + split.
      * intros a0 us0 I. apply in_app_or in I as [I|[E|[]]]; [exact (Hp a0 us0 I)|].
        injection E as <- <-. exact (chunks_positive _ _ _ _ Gc).
      * intros a' b' RS'. rewrite gend_app. cbn [gend]. rewrite Etot.
        symmetry. exact (respspan_chain k s n a b a' b' RS RS').
Qed.

(** The two tables of one connection: the writer's from its groups, the
    reader's from its reads, each well formed in the sense
    [RHccI.ObsWF] asks, and equal on every instance. *)
Theorem tables_of_run c d l k s n : STRun c d l (k, s) -> Framings k s -> reads k ->
  n <= c_owner k -> n <= s_done s ->
  (forall j sp, In (j, sp) (ic_ev l) -> j < n) ->
  exists gs, length gs = n /\
    RHccI.Seq (map fst (ig_of gs 0)) /\ RHccI.Seq (map snd (ic_ev l)) /\
    (forall sp i, In (sp, Some i) (ig_of gs 0) -> i < n) /\ (forall sp, ~ In (sp, None) (ig_of gs 0)) /\
    (forall j, RHccI.recs_at (ic_ev l) j = RHccI.inst_at (ig_of gs 0) j).
Proof.
  intros T F Rk Lo Ld Hb.
  destruct (gs_build c d l k s T F Rk n Lo Ld) as (gs & Lg & C & Hd & Hp & _).
  exists gs. split; [exact Lg|].
  split; [split; [exact (ig_of_excl gs 0 0 C)|exact (ig_of_nonempty gs 0 Hp)]|].
  split; [exact (ic_ev_seq c d l k s T F Rk)|].
  split; [intros sp i I; destruct (ig_tags gs 0 sp i I) as (_ & L); lia|].
  split; [exact (ig_no_none gs 0)|].
  intros j. destruct (nth_error gs j) as [(a, us)|] eqn:N.
  - rewrite (Hd j a us N), <- (inst_at_ig_of gs 0 j a us N). reflexivity.
  - apply nth_error_None in N.
    rewrite (inst_at_ig_of_ge gs 0 j ltac:(lia)).
    exact (RHccI.recs_at_out (ic_ev l) n j Hb ltac:(lia)).
Qed.

(** ** F208 at the level of a whole connection

    The same statement HS463 proved, with the reader's table taken from
    the reader's own reads instead of built from the writer's table.  The
    two sides are now produced independently and shown to agree, which is
    what F208 asked for. *)
Theorem conn_projection_ev c d l k s n a b : STRun c d l (k, s) -> JRun c d jfresh (k, s) ->
  HeadKnown k s -> Framings k s -> reads k -> NoPartial s -> RespSpan k s n a b ->
  S n = s_done s -> S n <= c_owner k ->
  (forall j sp, In (j, sp) (ic_ev l) -> j <= n) ->
  exists gs o, iw o = Some (iw_of k) /\ ir o = ir_of k s /\ ip o = None /\
    ig o = ig_of gs 0 /\ ic o = ic_ev l /\
    ObsWF o /\ Known o (iw_of k) /\
    (forall i, recs_at (ic o) i = inst_at (ig o) i) /\ HCCI hok o.
Proof.
  intros T R Hk F Rk Np RS Edone Lown Hb.
  destruct (tables_of_run c d l k s (S n) T F Rk Lown ltac:(lia)
              (fun j sp I => proj2 (Nat.lt_succ_r j n) (Hb j sp I)))
    as (gs & Lg & Sg & Sc & Tg & Nn & Eq).
  pose (o := @IObs request (Some (iw_of k)) (ir_of k s) None (ig_of gs 0) (ic_ev l)).
  assert (Llen : S n <= length (iw_of k)) by (rewrite iw_of_length; pose proof (owner_le k); lia).
  assert (Wf : ObsWF o).
  { unfold ObsWF, o; cbn [iw ir ig ic].
    split; [intros w E; injection E as <-; exact (iw_of_seq c d k s R)|].
    split; [exact (ir_of_seq c d k s R)|split; [exact Sg|exact Sc]]. }
  assert (Kn : Known o (iw_of k)).
  { unfold Known, o; cbn [ig ic]. split.
    - intros sp j I. pose proof (Tg sp j I). lia.
    - intros i sp I. pose proof (Hb i sp I). lia. }
  assert (Pr : ReqProj k s o).
  { unfold ReqProj, o; cbn [iw ir ip]. split; [exact Np|].
    split; [reflexivity|split; reflexivity]. }
  exists gs, o.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact Wf|]. split; [exact Kn|].
  split; [intros i; unfold o; cbn [ig ic]; exact (Eq i)|].
  apply (proj2 (hcci_parts o (iw_of k) ltac:(reflexivity) Wf Kn)).
  split; [exact (proj_align c d k s o R Pr)|].
  split; [exact (proj_sem c d k s o R Pr)|].
  intros i Li. unfold o; cbn [ig ic]. rewrite (Eq i).
  split; [exact (prefix_refl _)|intros j sp _ _; reflexivity].
Qed.

(** The candidate's verdict on that observation, both sides independent. *)
Corollary conn_projection_ev_safe c d l k s n a b : STRun c d l (k, s) -> JRun c d jfresh (k, s) ->
  HeadKnown k s -> Framings k s -> reads k -> NoPartial s -> RespSpan k s n a b ->
  S n = s_done s -> S n <= c_owner k ->
  (forall j sp, In (j, sp) (ic_ev l) -> j <= n) ->
  exists gs o, iw o = Some (iw_of k) /\ ir o = ir_of k s /\ ig o = ig_of gs 0 /\ ic o = ic_ev l /\ HSafe o.
Proof.
  intros T R Hk F Rk Np RS Ed Lo Hb.
  destruct (conn_projection_ev c d l k s n a b T R Hk F Rk Np RS Ed Lo Hb)
    as (gs & o & Ew & Eir & _ & Eig & Eic & Wf & _ & _ & Hc).
  exists gs, o. split; [exact Ew|]. split; [exact Eir|]. split; [exact Eig|]. split; [exact Eic|].
  unfold HSafe, ISafe. split; [exact Wf|]. split; [exists (iw_of k); exact Ew|exact Hc].
Qed.
