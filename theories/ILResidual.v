(** * Residual equivalence and minimal online decoders (IL41–IL50)

    Abstract, as [ILCode], [ILOnline] and [ILFinite]; nothing about
    HTTP.

    - IL41–IL43: live prefixes ([Live]: empty, or a proper prefix of a
      codeword), observable residuals ([Res]), residual equivalence
      ([REq]), an equivalence relation.
    - IL44: congruence: on the language ([req_congr]); on a realizing
      decoder, equivalent prefixes agree on completing suffixes
      ([trans_complete]) and on proper extensions ([trans_extend]);
      nothing is claimed on suffixes no codeword continues
      ([reject_free]).
    - IL45: prefixes reaching the same running state are equivalent
      ([same_state_req]); the residual is read off the state
      ([state_res]).
    - IL46: pairwise inequivalent live prefixes reach pairwise distinct
      reachable running states, for every realizing decoder
      ([state_lower_bound], [state_count_bound], [unbounded_not_finite]).
    - IL47: a residual table ([rtab], [RtabOk]) gives a finite-state
      realizing decoder ([rt_realizes], [rt_finite]).
    - IL48: a reduced table is minimal ([rt_minimal]).
    - IL49: IL39 again, from the lower bound ([l1_not_finite_res],
      [l3_not_finite_res], [l2_minimal]); state compression on [{00, 10}]
      ([compress_const], [compress_view]).
    - IL50: necessary and sufficient conditions ([finite_state_char]). *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import ILCode ILOnline ILFinite.
Import ListNotations.

Section Residual.
  Variables (A V W : Type) (enc : W -> list A) (view : W -> V) (L : W -> Prop).

  Notation odc := (odec A V).
  Notation OR := (OnlineRealizes A V W enc view).

  (** ** IL41: live prefixes *)

  (** The observable residual of [p]: [z] completes [p] to a codeword
      observed as [v] (IL42). *)
  Definition Res (p z : list A) (v : V) : Prop := exists w, L w /\ enc w = p ++ z /\ view w = v.

  (** [p] is a proper prefix of a codeword. *)
  Definition Ext (p : list A) : Prop := exists z v, z <> [] /\ Res p z v.

  Definition Live (p : list A) : Prop := p = [] \/ Ext p.

  (** ** IL43: residual equivalence *)

  Definition REq (p q : list A) : Prop := forall z v, Res p z v <-> Res q z v.

  Lemma req_refl p : REq p p.
  Proof. intros z v. tauto. Qed.

  Lemma req_sym p q : REq p q -> REq q p.
  Proof. intros H z v. specialize (H z v). tauto. Qed.

  Lemma req_trans p q r : REq p q -> REq q r -> REq p r.
  Proof. intros H1 H2 z v. specialize (H1 z v). specialize (H2 z v). tauto. Qed.

  (** ** IL44: congruence, on the language *)

  Lemma res_app p y z v : Res (p ++ y) z v <-> Res p (y ++ z) v.
  Proof.
    split; intros (w & H1 & H2 & H3); exists w; (split; [exact H1|split; [|exact H3]]);
      rewrite H2; [symmetry|]; apply app_assoc.
  Qed.

  Theorem req_congr p q y : REq p q -> REq (p ++ y) (q ++ y).
  Proof.
    intros H z v. pose proof (res_app p y z v). pose proof (res_app q y z v).
    specialize (H (y ++ z) v). tauto.
  Qed.

  Theorem req_ext p q : REq p q -> Ext p -> Ext q.
  Proof. intros H (z & v & Hz & R). exists z, v. split; [exact Hz|apply H, R]. Qed.

  (** ** Runs of a realizing decoder on live prefixes *)

  Lemma run_after (D : odc) s0 p t s : run D s0 p = ([], SRun s) -> run D s0 (p ++ t) = run D s t.
  Proof. intros H. rewrite run_app, H. cbn. destruct (run D s t). reflexivity. Qed.

  Lemma fc_end_after (D : odc) : forall p s0 s z, run D s0 p = ([], SRun s) -> fc_end A V D s0 (p ++ z) = fc_end A V D s z.
  Proof.
    induction p as [|a p IH]; intros s0 s z H; [injection H as ->; reflexivity|].
    cbn in H |- *. destruct (ostep D s0 a) as [s'|v s'|] eqn:E.
    - apply IH, H.
    - destruct (run D s' p). discriminate H.
    - discriminate H.
  Qed.

  Lemma running_of_ext (D : odc) p : OR D L -> Ext p -> exists s, run D (oinit D) p = ([], SRun s).
  Proof.
    intros (Hc & Hn & _) (z & v & Hz & w & Hw & E & _).
    pose proof (Hn w p z Hw E Hz) as Hp.
    destruct (run D (oinit D) p) as [o [s|]] eqn:R; cbn in Hp; subst o; [exists s; reflexivity|].
    exfalso. pose proof (Hc w Hw) as Hf. rewrite E, run_app, R in Hf. discriminate Hf.
  Qed.

  Lemma running_of_live (D : odc) p : OR D L -> Live p -> exists s, run D (oinit D) p = ([], SRun s).
  Proof. intros H [->|Hp]; [exists (oinit D); reflexivity|exact (running_of_ext D p H Hp)]. Qed.

  (** The residual of a prefix is read off the state it reaches. *)
  Theorem state_res (D : odc) p s : OR D L -> run D (oinit D) p = ([], SRun s) ->
    forall z v, Res p z v <-> fc_end A V D s z = Some v.
  Proof.
    intros H R z v. pose proof (online_exact_table A V W enc view D L H (p ++ z) v) as T.
    unfold tbl_of in T. rewrite (fc_end_after D p _ s z R) in T. unfold Res. rewrite T. tauto.
  Qed.

  (** ** IL45: one state, one residual class *)

  Theorem same_state_req (D : odc) p q s : OR D L ->
    run D (oinit D) p = ([], SRun s) -> run D (oinit D) q = ([], SRun s) -> REq p q.
  Proof.
    intros H Rp Rq z v. rewrite (state_res D p s H Rp), (state_res D q s H Rq). tauto.
  Qed.

  (** ** IL44: congruence, on a realizing decoder.  On a completing
      suffix, two equivalent prefixes commit the same observation and
      return to the initial state; on a proper extension, both keep
      running with nothing committed and stay equivalent.  Nothing is
      claimed on a suffix that cannot be extended to a codeword. *)

  Theorem trans_complete (D : odc) p q sp sq z v : OR D L -> REq p q ->
    run D (oinit D) p = ([], SRun sp) -> run D (oinit D) q = ([], SRun sq) -> Res p z v ->
    run D sp z = ([v], SRun (oinit D)) /\ run D sq z = ([v], SRun (oinit D)).
  Proof.
    intros H Hpq Rp Rq Rz. pose proof H as (Hc & _).
    assert (K : forall r sr, run D (oinit D) r = ([], SRun sr) -> Res r z v -> run D sr z = ([v], SRun (oinit D))).
    { intros r sr Rr (w & Hw & E & <-). rewrite <- (run_after D _ r z sr Rr), <- E. apply Hc, Hw. }
    split; [apply (K p); auto|apply (K q); [exact Rq|apply Hpq, Rz]].
  Qed.

  Theorem trans_extend (D : odc) p q sp sq y z v : OR D L -> REq p q ->
    run D (oinit D) p = ([], SRun sp) -> run D (oinit D) q = ([], SRun sq) ->
    z <> [] -> Res p (y ++ z) v ->
    exists s1 s2, run D sp y = ([], SRun s1) /\ run D sq y = ([], SRun s2) /\ REq (p ++ y) (q ++ y).
  Proof.
    intros H Hpq Rp Rq Hz Ry.
    assert (Ep : Ext (p ++ y)) by (exists z, v; split; [exact Hz|apply res_app, Ry]).
    assert (Eq : Ext (q ++ y)) by (apply (req_ext (p ++ y)); [apply req_congr, Hpq|exact Ep]).
    destruct (running_of_ext D _ H Ep) as (s1 & R1). destruct (running_of_ext D _ H Eq) as (s2 & R2).
    rewrite (run_after D _ p y sp Rp) in R1. rewrite (run_after D _ q y sq Rq) in R2.
    exists s1, s2. split; [exact R1|split; [exact R2|apply req_congr, Hpq]].
  Qed.

  (** ** IL46: a lower bound on reachable states *)

  Definition stat (D : odc) (p : list A) : status (ost D) := snd (run D (oinit D) p).

  Theorem state_lower_bound (D : odc) ps : OR D L -> Forall Live ps ->
    ForallOrdPairs (fun p q => ~ REq p q) ps ->
    NoDup (map (stat D) ps) /\ Forall (fun st => exists s, st = SRun s /\ Reach A V D s) (map (stat D) ps).
  Proof.
    intros H. induction ps as [|p ps IH]; intros FL FP; [split; constructor|].
    pose proof (Forall_inv FL) as Lp. pose proof (Forall_inv_tail FL) as FL'.
    inversion FP as [|? ? Fp FP']; subst.
    destruct (IH FL' FP') as [ND FR].
    destruct (running_of_live D p H Lp) as (s & Rp).
    split.
    - cbn. constructor; [|exact ND]. intros Hin. apply in_map_iff in Hin as (q & Eq & Hq).
      rewrite Forall_forall in Fp, FL'. apply (Fp q Hq).
      destruct (running_of_live D q H (FL' q Hq)) as (s' & Rq).
      unfold stat in Eq. rewrite Rp, Rq in Eq. cbn in Eq. injection Eq as Es. rewrite Es in Rq.
      exact (same_state_req D p q s H Rp Rq).
    - cbn. constructor; [|exact FR]. exists s. unfold stat. rewrite Rp. split; [reflexivity|].
      exists p, []. exact Rp.
  Qed.

  Lemma nodup_map_on {X Y} (g : X -> Y) : forall l, NoDup l ->
    (forall x y, In x l -> In y l -> g x = g y -> x = y) -> NoDup (map g l).
  Proof.
    induction l as [|x l IH]; intros ND Hi; [constructor|]. inversion ND as [|? ? Hx ND']; subst.
    cbn. constructor.
    - intros Hin. apply in_map_iff in Hin as (y & E & Hy). apply Hx.
      rewrite (Hi x y (or_introl eq_refl) (or_intror Hy) (eq_sym E)). exact Hy.
    - apply IH; [exact ND'|]. intros a b Ha Hb. apply Hi; right; assumption.
  Qed.

  Lemma nodup_bound l N : NoDup l -> (forall n, In n l -> n < N) -> length l <= N.
  Proof.
    intros ND Hb. rewrite <- (length_seq N 0). apply NoDup_incl_length; [exact ND|].
    intros n Hn. apply in_seq. specialize (Hb n Hn). lia.
  Qed.

  Theorem state_count_bound (D : odc) ps N (idx : ost D -> nat) : OR D L ->
    (forall s, Reach A V D s -> idx s < N) ->
    (forall s1 s2, Reach A V D s1 -> Reach A V D s2 -> idx s1 = idx s2 -> s1 = s2) ->
    Forall Live ps -> ForallOrdPairs (fun p q => ~ REq p q) ps -> length ps <= N.
  Proof.
    intros H Hb Hi FL FP. destruct (state_lower_bound D ps H FL FP) as [ND FR].
    set (g := fun st : status (ost D) => match st with SRun s => idx s | SRej => 0 end).
    rewrite <- (length_map (stat D)). rewrite <- (length_map g).
    rewrite Forall_forall in FR. apply nodup_bound.
    - apply nodup_map_on; [exact ND|]. intros x y Hx Hy E.
      destruct (FR x Hx) as (s1 & -> & R1). destruct (FR y Hy) as (s2 & -> & R2).
      cbn in E. f_equal. exact (Hi s1 s2 R1 R2 E).
    - intros n Hn. apply in_map_iff in Hn as (st & <- & Hst). destruct (FR st Hst) as (s & -> & R). apply Hb, R.
  Qed.

  (** Unboundedly many pairwise inequivalent live prefixes: no
      finite-state decoder. *)
  Theorem unbounded_not_finite (D : odc) : OR D L ->
    (forall k, exists ps, k <= length ps /\ Forall Live ps /\ ForallOrdPairs (fun p q => ~ REq p q) ps) ->
    ~ FiniteState A V D.
  Proof.
    intros H Hk (N & idx & Hb & Hi). destruct (Hk (S N)) as (ps & Hl & FL & FP).
    pose proof (state_count_bound D ps N idx H Hb Hi FL FP). lia.
  Qed.

  (** ** IL47: decoders from residual tables *)

  (** A residual table: states [0 .. nst - 1], state [i] standing for the
      residual class of [rrep i]. *)
  Record rtab := mkRtab { nst : nat; rstep : nat -> A -> ores V nat; rrep : nat -> list A }.

  Definition RtabOk (t : rtab) : Prop :=
    0 < nst t /\ rrep t 0 = [] /\
    forall i a, i < nst t ->
      match rstep t i a with
      | RNeed j => j < nst t /\ (forall v, ~ Res (rrep t i) [a] v) /\
                   (forall z v, Res (rrep t i) (a :: z) v <-> Res (rrep t j) z v)
      | RCommit v j => j = 0 /\ Res (rrep t i) [a] v
      | RReject => forall z v, ~ Res (rrep t i) (a :: z) v
      end.

  Definition rdec (t : rtab) : odc := mkOdec nat 0 (rstep t).

  Section Table.
    Variable t : rtab.
    Hypothesis Hok : RtabOk t.

    Notation n := (nst t).
    Notation rep := (rrep t).
    Notation dt := (rdec t).

    Lemma rt_step i a : ostep dt i a = rstep t i a.
    Proof. reflexivity. Qed.

    Lemma rt_pf : PrefixFree enc L -> forall i a v z v', Res (rep i) [a] v -> Res (rep i) (a :: z) v' -> z = [].
    Proof.
      intros PF i a v z v' (w1 & H1 & E1 & _) (w2 & H2 & E2 & _). apply (PF w1 w2 z H1 H2).
      rewrite E1, E2, <- app_assoc. reflexivity.
    Qed.

    Lemma rt_path : PrefixFree enc L -> forall p i z v, i < n -> Res (rep i) (p ++ z) v -> z <> [] ->
      exists j, run dt i p = ([], SRun j) /\ j < n /\ forall z' v', Res (rep i) (p ++ z') v' <-> Res (rep j) z' v'.
    Proof.
      intros PF. destruct Hok as (_ & _ & Hs).
      induction p as [|a p IH]; intros i z v Hi R Hz; [exists i; split; [reflexivity|split; [exact Hi|tauto]]|].
      cbn [run]. rewrite rt_step. specialize (Hs i a Hi). destruct (rstep t i a) as [j|v' j|] eqn:E.
      - destruct Hs as (Hj & _ & Eq). apply Eq in R.
        destruct (IH j z v Hj R Hz) as (j' & Rj & Hj' & Eq'). exists j'. split; [exact Rj|split; [exact Hj'|]].
        intros z' v'. specialize (Eq (p ++ z') v'). specialize (Eq' z' v'). cbn. tauto.
      - destruct Hs as (_ & Hc). exfalso. apply Hz. cbn in R.
        pose proof (rt_pf PF i a v' (p ++ z) v Hc R) as E0. apply app_eq_nil in E0. apply E0.
      - exfalso. exact (Hs _ _ R).
    Qed.

    Lemma rt_complete : PrefixFree enc L -> Coherent enc view L ->
      forall x i v, i < n -> Res (rep i) x v -> x <> [] -> run dt i x = ([v], SRun 0).
    Proof.
      intros PF Coh. destruct Hok as (_ & _ & Hs).
      induction x as [|a x IH]; intros i v Hi R Hx; [exfalso; apply Hx; reflexivity|].
      cbn [run]. rewrite rt_step. specialize (Hs i a Hi). destruct (rstep t i a) as [j|v' j|] eqn:E.
      - destruct Hs as (Hj & Hn & Eq). destruct x as [|b x].
        + exfalso. exact (Hn v R).
        + apply IH; [exact Hj|apply Eq, R|discriminate].
      - destruct Hs as (-> & Hc). pose proof (rt_pf PF i a v' x v Hc R) as ->.
        destruct Hc as (w1 & H1 & E1 & <-). destruct R as (w2 & H2 & E2 & <-).
        rewrite (Coh w1 w2 H1 H2 (eq_trans E1 (eq_sym E2))). reflexivity.
      - exfalso. exact (Hs _ _ R).
    Qed.

    Lemma rt_sound : forall x i, i < n -> exists ws z, Forall L ws /\ map view ws = fst (run dt i x) /\
      (ws = [] \/ exists w ws' y, ws = w :: ws' /\ enc w = rep i ++ y /\ x = y ++ encs enc ws' ++ z).
    Proof.
      destruct Hok as (H0 & Hr0 & Hs).
      induction x as [|a x IH]; intros i Hi; [exists [], []; split; [constructor|split; [reflexivity|left; reflexivity]]|].
      cbn [run]. rewrite rt_step. specialize (Hs i a Hi). destruct (rstep t i a) as [j|v' j|] eqn:E.
      - destruct Hs as (Hj & _ & Eq). destruct (IH j Hj) as (ws & z & F & Ev & [->|(w & ws' & y & -> & Ew & Ex)]).
        + exists [], z. split; [constructor|split; [exact Ev|left; reflexivity]].
        + assert (R : Res (rep j) y (view w)) by (exists w; split; [exact (Forall_inv F)|split; [exact Ew|reflexivity]]).
          apply Eq in R as (w' & Hw' & Ew' & Ev').
          exists (w' :: ws'), z. split; [constructor; [exact Hw'|exact (Forall_inv_tail F)]|].
          split; [cbn; rewrite Ev'; exact Ev|right]. exists w', ws', (a :: y). split; [reflexivity|].
          split; [exact Ew'|cbn; f_equal; exact Ex].
      - destruct Hs as (-> & (w0 & Hw0 & Ew0 & <-)).
        destruct (IH 0 H0) as (ws & z & F & Ev & Ex). destruct (run dt 0 x) as [o st] eqn:R. cbn in Ev |- *.
        destruct Ex as [->|(w & ws' & y & -> & Ew & Ex)].
        + exists [w0], x. split; [constructor; [exact Hw0|constructor]|]. split; [cbn; f_equal; exact Ev|right].
          exists w0, [], [a]. split; [reflexivity|]. split; [exact Ew0|reflexivity].
        + exists (w0 :: w :: ws'), z. split; [constructor; assumption|]. split; [cbn; f_equal; exact Ev|right].
          exists w0, (w :: ws'), [a]. split; [reflexivity|]. split; [exact Ew0|].
          rewrite Hr0 in Ew. cbn in Ew. cbn [app]. f_equal. unfold encs in *. cbn [flat_map].
          rewrite Ex, Ew, <- app_assoc. reflexivity.
      - exists [], []. cbn. split; [constructor|split; [reflexivity|left; reflexivity]].
    Qed.

    Lemma rt_bound : forall x i o s, i < n -> run dt i x = (o, SRun s) -> s < n.
    Proof.
      destruct Hok as (H0 & _ & Hs).
      induction x as [|a x IH]; intros i o s Hi R; [cbn in R; injection R as _ <-; exact Hi|].
      cbn [run] in R. rewrite rt_step in R. specialize (Hs i a Hi). destruct (rstep t i a) as [j|v j|] eqn:E.
      - exact (IH j o s (proj1 Hs) R).
      - destruct Hs as (-> & _). destruct (run dt 0 x) as [o' st] eqn:R'. injection R as _ ->. exact (IH 0 o' s H0 R').
      - discriminate R.
    Qed.

    Theorem rt_realizes : NonEmpty enc L -> PrefixFree enc L -> Coherent enc view L -> OR dt L.
    Proof.
      intros NE PF Coh. pose proof Hok as (H0 & Hr0 & _). split; [|split].
      - intros w Hw. apply (rt_complete PF Coh (enc w) 0 (view w) H0); [|exact (NE w Hw)].
        exists w. rewrite Hr0. auto.
      - intros w p q Hw E Hq. assert (R : Res (rep 0) (p ++ q) (view w)) by (exists w; rewrite Hr0; auto).
        destruct (rt_path PF p 0 q (view w) H0 R Hq) as (j & Rj & _). cbn. rewrite Rj. reflexivity.
      - intros x. destruct (rt_sound x 0 H0) as (ws & z & F & Ev & [->|(w & ws' & y & -> & Ew & Ex)]).
        + exists [], x. split; [constructor|split; [exact Ev|reflexivity]].
        + exists (w :: ws'), z. split; [exact F|split; [exact Ev|]].
          rewrite Hr0 in Ew. cbn in Ew. unfold encs in *. cbn [flat_map]. rewrite Ex, Ew, <- app_assoc. reflexivity.
    Qed.

    Theorem rt_finite : FiniteState A V dt.
    Proof.
      pose proof Hok as (H0 & _ & _). exists n, (fun i => i). split; [|intros s1 s2 _ _ E; exact E].
      intros s (x & o & R). exact (rt_bound x 0 o s H0 R).
    Qed.

    (** Every live prefix reaches the state of its residual class. *)
    Theorem rt_covers : PrefixFree enc L -> forall p, Live p ->
      exists j, j < n /\ run dt 0 p = ([], SRun j) /\ REq p (rep j).
    Proof.
      intros PF p Lp. pose proof Hok as (H0 & Hr0 & _). destruct Lp as [->|(z & v & Hz & R)].
      - exists 0. split; [exact H0|split; [reflexivity|rewrite Hr0; apply req_refl]].
      - assert (R0 : Res (rep 0) (p ++ z) v) by (rewrite Hr0; exact R).
        destruct (rt_path PF p 0 z v H0 R0 Hz) as (j & Rj & Hj & Eq). exists j.
        split; [exact Hj|split; [exact Rj|]]. intros z' v'. rewrite <- Eq, Hr0. tauto.
    Qed.

    (** ** IL48: minimality *)

    (** The table is reduced: its representatives are live and pairwise
        inequivalent. *)
    Definition Reduced : Prop :=
      (forall i, i < n -> Live (rep i)) /\
      (forall i j, i < n -> j < n -> REq (rep i) (rep j) -> i = j).

    Lemma rt_reach_all : PrefixFree enc L -> Reduced -> forall i, i < n -> run dt 0 (rep i) = ([], SRun i).
    Proof.
      intros PF (Hl & Hd) i Hi. destruct (rt_covers PF (rep i) (Hl i Hi)) as (j & Hj & Rj & Eq).
      rewrite (Hd i j Hi Hj Eq). rewrite (Hd i j Hi Hj Eq) in Rj. exact Rj.
    Qed.

    Lemma rt_pairs : Reduced -> forall k m, k + m <= n ->
      ForallOrdPairs (fun p q => ~ REq p q) (map rep (seq k m)).
    Proof.
      intros (_ & Hd). intros k m. revert k. induction m as [|m IH]; intros k Hkm; [constructor|].
      cbn. constructor; [|apply IH; lia]. apply Forall_forall. intros q Hq E.
      apply in_map_iff in Hq as (i & <- & Hi). apply in_seq in Hi.
      pose proof (Hd k i ltac:(lia) ltac:(lia) E). lia.
    Qed.

    Theorem rt_minimal : NonEmpty enc L -> PrefixFree enc L -> Coherent enc view L -> Reduced ->
      (* the table decoder realizes [L] with exactly [n] reachable running states *)
      OR dt L /\ FiniteState A V dt /\ (forall s, Reach A V dt s <-> s < n) /\
      (* every live prefix is equivalent to exactly one representative *)
      (forall p, Live p -> exists j, j < n /\ REq p (rep j) /\ forall j', j' < n -> REq p (rep j') -> j' = j) /\
      (* every realizing decoder has at least [n] distinct reachable running states *)
      (forall D : odc, OR D L -> exists sts, length sts = n /\ NoDup sts /\
          Forall (fun st => exists s, st = SRun s /\ Reach A V D s) sts) /\
      (forall (D : odc) N idx, OR D L ->
          (forall s, Reach A V D s -> idx s < N) ->
          (forall s1 s2, Reach A V D s1 -> Reach A V D s2 -> idx s1 = idx s2 -> s1 = s2) -> n <= N).
    Proof.
      intros NE PF Coh Hr. pose proof Hok as (H0 & Hr0 & _). pose proof Hr as (Hl & Hd).
      assert (FL : Forall Live (map rep (seq 0 n))).
      { apply Forall_forall. intros p Hp. apply in_map_iff in Hp as (i & <- & Hi). apply in_seq in Hi. apply Hl. lia. }
      assert (FP := rt_pairs Hr 0 n ltac:(lia)).
      split; [exact (rt_realizes NE PF Coh)|]. split; [exact rt_finite|]. split.
      { intros s. split; [intros (x & o & R); exact (rt_bound x 0 o s H0 R)|].
        intros Hs. exists (rep s), []. exact (rt_reach_all PF Hr s Hs). }
      split.
      { intros p Lp. destruct (rt_covers PF p Lp) as (j & Hj & _ & Eq). exists j. split; [exact Hj|split; [exact Eq|]].
        intros j' Hj' Eq'. apply (Hd j' j Hj' Hj). apply (req_trans _ p); [apply req_sym, Eq'|exact Eq]. }
      split.
      { intros D HD. destruct (state_lower_bound D _ HD FL FP) as [ND FR].
        exists (map (stat D) (map rep (seq 0 n))). split; [rewrite !length_map, length_seq; reflexivity|auto]. }
      intros D N idx HD Hb Hi. pose proof (state_count_bound D _ N idx HD Hb Hi FL FP) as B.
      rewrite length_map, length_seq in B. exact B.
    Qed.
  End Table.

  (** ** IL50: finite-state realizability *)

  Theorem finite_state_char :
    (* necessary: the code conditions, an exact table, and a bound on
       pairwise inequivalent live prefixes *)
    (forall D : odc, OR D L -> FiniteState A V D ->
       NonEmpty enc L /\ PrefixFree enc L /\ Coherent enc view L /\
       (exists tbl, ExactTable A V W enc view L tbl) /\
       exists N, forall ps, Forall Live ps -> ForallOrdPairs (fun p q => ~ REq p q) ps -> length ps <= N) /\
    (* sufficient: the code conditions and a residual table *)
    (forall t, NonEmpty enc L -> PrefixFree enc L -> Coherent enc view L -> RtabOk t ->
       OR (rdec t) L /\ FiniteState A V (rdec t)).
  Proof.
    split.
    - intros D H (N & idx & Hb & Hi).
      destruct (proj1 (online_char A V W enc view L) (ex_intro _ D H)) as (H1 & H2 & H3 & H4).
      repeat split; auto. exists N. intros ps FL FP. exact (state_count_bound D ps N idx H Hb Hi FL FP).
    - intros t NE PF Coh Hok. split; [exact (rt_realizes t Hok NE PF Coh)|exact (rt_finite t Hok)].
  Qed.
End Residual.

(** ** IL49: examples *)

Section Examples.

  Lemma seq_pairs {X} (R : X -> X -> Prop) (f : nat -> X) :
    (forall i j, i < j -> R (f i) (f j)) -> forall m k, ForallOrdPairs R (map f (seq k m)).
  Proof.
    intros H. induction m as [|m IH]; intros k; [constructor|]. cbn. constructor; [|apply IH].
    apply Forall_forall. intros q Hq. apply in_map_iff in Hq as (i & <- & Hi). apply in_seq in Hi. apply H. lia.
  Qed.

  (** *** Recognition: [{0^n 1^n 2 | n >= 1}], constant observation *)

  Theorem l1_unbounded : forall k, exists ps, k <= length ps /\ Forall (Live nat unit nat enc1 view1 L1) ps /\
    ForallOrdPairs (fun p q => ~ REq nat unit nat enc1 view1 L1 p q) ps.
  Proof.
    intros k. exists (map (fun i => repeat 0 (S i)) (seq 0 k)). split; [rewrite length_map, length_seq; lia|split].
    - apply Forall_forall. intros p Hp. apply in_map_iff in Hp as (i & <- & _). right.
      exists (repeat 1 (S i) ++ [2]), tt. split; [discriminate|]. exists (S i). split; [unfold L1; lia|split; reflexivity].
    - apply seq_pairs. intros i j Hij H.
      destruct (proj1 (H (repeat 1 (S i) ++ [2]) tt)) as (w & Hw & E & _).
      { exists (S i). split; [unfold L1; lia|split; reflexivity]. }
      unfold enc1, L1 in *. destruct w as [|w]; [lia|].
      change (repeat 0 (S w) ++ 1 :: repeat 1 w ++ [2] = repeat 0 (S j) ++ 1 :: repeat 1 i ++ [2]) in E.
      destruct (rep_eq 0 1 ltac:(discriminate) _ _ _ _ E) as [Ej E'].
      destruct (rep_eq 1 2 ltac:(discriminate) _ _ [] [] E') as [Ei _]. lia.
  Qed.

  (** IL39's [l1_not_finite], again, from the lower bound. *)
  Corollary l1_not_finite_res D : OnlineRealizes nat unit nat enc1 view1 D L1 -> ~ FiniteState nat unit D.
  Proof. intros H. exact (unbounded_not_finite nat unit nat enc1 view1 L1 D H l1_unbounded). Qed.

  (** *** Observation: [{0^n 1}] observed as [n] *)

  Theorem l3_unbounded : forall k, exists ps, k <= length ps /\ Forall (Live nat nat nat enc2 view3 L2) ps /\
    ForallOrdPairs (fun p q => ~ REq nat nat nat enc2 view3 L2 p q) ps.
  Proof.
    intros k. exists (map (fun i => repeat 0 i) (seq 0 k)). split; [rewrite length_map, length_seq; lia|split].
    - apply Forall_forall. intros p Hp. apply in_map_iff in Hp as (i & <- & _). right.
      exists [1], i. split; [discriminate|]. exists i. split; [exact I|split; reflexivity].
    - apply seq_pairs. intros i j Hij H.
      destruct (proj1 (H [1] i)) as (w & _ & E & Ev). { exists i. split; [exact I|split; reflexivity]. }
      unfold view3 in Ev. subst w. unfold enc2 in E. apply app_inj_tail in E as [E _].
      apply (f_equal (@length nat)) in E. rewrite !repeat_length in E. lia.
  Qed.

  Corollary l3_not_finite_res D : OnlineRealizes nat nat nat enc2 view3 D L2 -> ~ FiniteState nat nat D.
  Proof. intros H. exact (unbounded_not_finite nat nat nat enc2 view3 L2 D H l3_unbounded). Qed.

  (** *** Framing: [{0^n 1}], constant observation: one state, minimal *)

  Definition t2 : rtab nat unit :=
    mkRtab nat unit 1 (fun _ a => match a with 0 => RNeed 0 | 1 => RCommit tt 0 | _ => RReject end) (fun _ => []).

  Lemma enc2_cons n z : enc2 n = 0 :: z <-> exists m, n = S m /\ z = enc2 m.
  Proof.
    split.
    - destruct n as [|m]; [discriminate|]. intros E. injection E as <-. exists m. auto.
    - intros (m & -> & ->). reflexivity.
  Qed.

  Lemma t2_ok : RtabOk nat unit nat enc2 view2 L2 t2.
  Proof.
    split; [cbn; lia|split; [reflexivity|]]. intros i a Hi. destruct a as [|[|a]]; cbn.
    - split; [lia|split].
      + intros v (n & _ & E & _). destruct n as [|[|n]]; discriminate.
      + intros z v. split.
        * intros (n & _ & E & Ev). apply enc2_cons in E as (m & -> & ->). exists m. split; [exact I|split; [reflexivity|exact Ev]].
        * intros (m & _ & E & Ev). exists (S m). split; [exact I|split; [cbn in E |- *; rewrite <- E; reflexivity|exact Ev]].
    - split; [reflexivity|]. exists 0. split; [exact I|split; reflexivity].
    - intros z v (n & _ & E & _). destruct n; discriminate.
  Qed.

  Theorem l2_minimal :
    OnlineRealizes nat unit nat enc2 view2 (rdec nat unit t2) L2 /\
    (forall s, Reach nat unit (rdec nat unit t2) s <-> s < 1) /\
    forall (D : odec nat unit) N idx, OnlineRealizes nat unit nat enc2 view2 D L2 ->
      (forall s, Reach nat unit D s -> idx s < N) ->
      (forall s1 s2, Reach nat unit D s1 -> Reach nat unit D s2 -> idx s1 = idx s2 -> s1 = s2) -> 1 <= N.
  Proof.
    destruct l3_code as (NE & PF & _).
    assert (Coh : Coherent enc2 view2 L2) by (intros ? ? _ _ _; reflexivity).
    assert (Hr : Reduced nat unit nat enc2 view2 L2 t2).
    { split; [intros i _; left; reflexivity|intros i j Hi Hj _; cbn in Hi, Hj; lia]. }
    destruct (rt_minimal nat unit nat enc2 view2 L2 t2 t2_ok NE PF Coh Hr) as (H1 & _ & H3 & _ & _ & H6).
    split; [exact H1|split; [exact H3|exact H6]].
  Qed.

  (** *** State compression: [{00, 10}] *)

  Definition encb (b : bool) : list nat := if b then [0; 0] else [1; 0].
  Definition Lb (_ : bool) : Prop := True.
  Definition viewc (_ : bool) : unit := tt.
  Definition viewb (b : bool) : bool := b.

  Lemma res_bool {V} (view : bool -> V) p z v :
    Res nat V bool encb view Lb p z v <-> (encb true = p ++ z /\ view true = v) \/ (encb false = p ++ z /\ view false = v).
  Proof.
    split.
    - intros ([|] & _ & E & Ev); [left|right]; auto.
    - intros [[E Ev]|[E Ev]]; [exists true|exists false]; repeat split; assumption.
  Qed.

  Ltac res_iff :=
    let z := fresh "z" in let v := fresh "v" in
    intros z v; rewrite !res_bool; cbn;
    split; intros [[E Ev]|[E Ev]]; inversion E; subst;
    first [left; split; reflexivity | right; split; reflexivity].

  Ltac res_none :=
    let v := fresh "v" in intros v; rewrite res_bool; cbn; intros [[E _]|[E _]]; inversion E.

  Ltac res_rej :=
    let z := fresh "z" in let v := fresh "v" in
    intros z v; rewrite res_bool; cbn; intros [[E _]|[E _]]; inversion E.

  Ltac res_yes := rewrite res_bool; cbn; first [left; split; reflexivity | right; split; reflexivity].

  Ltac sep_one K :=
    destruct K as [K1 K2];
    first [ (destruct (K1 ltac:(left; split; reflexivity)) as [[E Ev]|[E Ev]]; first [discriminate E|discriminate Ev])
          | (destruct (K1 ltac:(right; split; reflexivity)) as [[E Ev]|[E Ev]]; first [discriminate E|discriminate Ev])
          | (destruct (K2 ltac:(left; split; reflexivity)) as [[E Ev]|[E Ev]]; first [discriminate E|discriminate Ev])
          | (destruct (K2 ltac:(right; split; reflexivity)) as [[E Ev]|[E Ev]]; first [discriminate E|discriminate Ev]) ].

  Ltac sep_at H z :=
    first [ (let K := fresh "K" in pose proof (H z true) as K; rewrite !res_bool in K; cbn in K; sep_one K)
          | (let K := fresh "K" in pose proof (H z false) as K; rewrite !res_bool in K; cbn in K; sep_one K)
          | (let K := fresh "K" in pose proof (H z tt) as K; rewrite !res_bool in K; cbn in K; sep_one K) ].

  Ltac sep H := first [sep_at H [0] | sep_at H [0; 0] | sep_at H [1; 0]].

  (** Constant observation: [0] and [1] share a state; two states. *)
  Definition tc : rtab nat unit :=
    mkRtab nat unit 2
      (fun i a => match i, a with 0, 0 => RNeed 1 | 0, 1 => RNeed 1 | 1, 0 => RCommit tt 0 | _, _ => RReject end)
      (fun i => match i with 0 => [] | _ => [0] end).

  Lemma tc_ok : RtabOk nat unit bool encb viewc Lb tc.
  Proof.
    split; [cbn; lia|split; [reflexivity|]]. intros i a Hi.
    destruct i as [|[|i]]; [| |cbn in Hi; lia]; destruct a as [|[|a]]; cbn.
    - split; [lia|split; [res_none|res_iff]].
    - split; [lia|split; [res_none|res_iff]].
    - res_rej.
    - split; [reflexivity|res_yes].
    - res_rej.
    - res_rej.
  Qed.

  (** A table that never rejects: a dead state [2] for inputs no
      codeword continues. *)
  Definition tcn : rtab nat unit :=
    mkRtab nat unit 3
      (fun i a => match i, a with 0, 0 => RNeed 1 | 0, 1 => RNeed 1 | 1, 0 => RCommit tt 0 | _, _ => RNeed 2 end)
      (fun i => match i with 0 => [] | 1 => [0] | _ => [2] end).

  Lemma tcn_ok : RtabOk nat unit bool encb viewc Lb tcn.
  Proof.
    split; [cbn; lia|split; [reflexivity|]]. intros i a Hi.
    destruct i as [|[|[|i]]]; [| | |cbn in Hi; lia]; destruct a as [|[|a]]; cbn;
      first [split; [reflexivity|res_yes] | split; [lia|split; [res_none|res_iff]]].
  Qed.

  Lemma b_code {V} (view : bool -> V) : NonEmpty encb Lb /\ PrefixFree encb Lb.
  Proof.
    split; [intros [|] _; discriminate|].
    intros [|] [|] s _ _ E; cbn in E; inversion E; reflexivity.
  Qed.

  Theorem compress_const :
    OnlineRealizes nat unit bool encb viewc (rdec nat unit tc) Lb /\
    (forall s, Reach nat unit (rdec nat unit tc) s <-> s < 2) /\
    (forall (D : odec nat unit) N idx, OnlineRealizes nat unit bool encb viewc D Lb ->
      (forall s, Reach nat unit D s -> idx s < N) ->
      (forall s1 s2, Reach nat unit D s1 -> Reach nat unit D s2 -> idx s1 = idx s2 -> s1 = s2) -> 2 <= N) /\
    (* the prefix construction of IL36 has [1 + |P| = 3] states here *)
    length (P nat bool encb Nat.eq_dec [true; false]) = 2.
  Proof.
    destruct (b_code viewc) as (NE & PF).
    assert (Coh : Coherent encb viewc Lb) by (intros ? ? _ _ _; reflexivity).
    assert (Hr : Reduced nat unit bool encb viewc Lb tc).
    { split.
      - intros [|[|i]] Hi; [left; reflexivity|right; exists [0], tt; split; [discriminate|res_yes]|cbn in Hi; lia].
      - intros [|[|i]] [|[|j]] Hi Hj H; cbn in Hi, Hj; try lia; try reflexivity; exfalso; sep H. }
    destruct (rt_minimal nat unit bool encb viewc Lb tc tc_ok NE PF Coh Hr) as (H1 & _ & H3 & _ & _ & H6).
    split; [exact H1|split; [exact H3|split; [exact H6|reflexivity]]].
  Qed.

  (** Distinct observations: [0] and [1] must be told apart; three
      states, matching the prefix construction. *)
  Definition tb : rtab nat bool :=
    mkRtab nat bool 3
      (fun i a => match i, a with
                  | 0, 0 => RNeed 1 | 0, 1 => RNeed 2
                  | 1, 0 => RCommit true 0 | 2, 0 => RCommit false 0
                  | _, _ => RReject end)
      (fun i => match i with 0 => [] | 1 => [0] | _ => [1] end).

  Lemma tb_ok : RtabOk nat bool bool encb viewb Lb tb.
  Proof.
    split; [cbn; lia|split; [reflexivity|]]. intros i a Hi.
    destruct i as [|[|[|i]]]; [| | |cbn in Hi; lia]; destruct a as [|[|a]]; cbn;
      first [res_rej | split; [reflexivity|res_yes] | split; [lia|split; [res_none|res_iff]]].
  Qed.

  Theorem compress_view :
    OnlineRealizes nat bool bool encb viewb (rdec nat bool tb) Lb /\
    (forall s, Reach nat bool (rdec nat bool tb) s <-> s < 3) /\
    (forall (D : odec nat bool) N idx, OnlineRealizes nat bool bool encb viewb D Lb ->
      (forall s, Reach nat bool D s -> idx s < N) ->
      (forall s1 s2, Reach nat bool D s1 -> Reach nat bool D s2 -> idx s1 = idx s2 -> s1 = s2) -> 3 <= N).
  Proof.
    destruct (b_code viewb) as (NE & PF).
    assert (Coh : Coherent encb viewb Lb) by (intros [|] [|] _ _ E; cbn in E; inversion E; reflexivity).
    assert (Hr : Reduced nat bool bool encb viewb Lb tb).
    { split.
      - intros [|[|[|i]]] Hi; [left; reflexivity
          |right; exists [0], true; split; [discriminate|res_yes]
          |right; exists [0], false; split; [discriminate|res_yes]
          |cbn in Hi; lia].
      - intros [|[|[|i]]] [|[|[|j]]] Hi Hj H; cbn in Hi, Hj; try lia; try reflexivity; exfalso; sep H. }
    destruct (rt_minimal nat bool bool encb viewb Lb tb tb_ok NE PF Coh Hr) as (H1 & _ & H3 & _ & _ & H6).
    split; [exact H1|split; [exact H3|exact H6]].
  Qed.

  (** IL44: on an input no codeword continues, two realizing decoders
      may differ: one rejects, the other keeps reading. *)
  Theorem reject_free :
    OnlineRealizes nat unit bool encb viewc (rdec nat unit tc) Lb /\
    OnlineRealizes nat unit bool encb viewc (rdec nat unit tcn) Lb /\
    run (rdec nat unit tc) 0 [2] = ([], SRej) /\ run (rdec nat unit tcn) 0 [2] = ([], SRun 2).
  Proof.
    destruct (b_code viewc) as (NE & PF).
    assert (Coh : Coherent encb viewc Lb) by (intros ? ? _ _ _; reflexivity).
    split; [exact (rt_realizes nat unit bool encb viewc Lb tc tc_ok NE PF Coh)|].
    split; [exact (rt_realizes nat unit bool encb viewc Lb tcn tcn_ok NE PF Coh)|].
    split; reflexivity.
  Qed.

End Examples.
