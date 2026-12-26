(** * SD-II-R-I review fixes (F152–F157, R26–R30): the single-connection candidate by response instance

    The review of #747 (F152) showed that [RHcc.LResp] only asks each
    response record to lie inside the group answering its request: it does
    not fix how the group divides into responses, nor their number or
    order.  [HCCI] is the candidate with response instances:

    - [ig]: the responses the reader wrote, one entry per response, in the
      order written, each with the request it answers ([None]: a
      connection-level response);
    - [ic]: the writer's response records, one entry per response it took,
      in the order it took them;
    - a logical transaction carries the list of response intervals that
      answer it.

    The writer's records of a request are a prefix of the responses the
    history gives it, and the whole list once the writer has taken a
    response of a later request (it moved on).  The reader's responses of a
    request are exactly the history's.

    Observation well-formedness [ObsWF] is kept apart from the candidate
    (F152, F154): each component's own record is a sequential use of the
    connection (intervals in order, disjoint, not empty).  A record that
    no sequential reader or writer can produce (a duplicate, a reversal, an
    overlap, an empty message) is an ill-formed observation, verdict [IIll],
    not a violation.  Under [ObsWF], merging two responses into one is a
    violation of the candidate ([v_merged]).

    [hcci_local]: with the writer's messages known, [HCCI] is equivalent to
    request alignment, semantic agreement and [LRespI]; [resp_conflict]
    turns a failure of [LRespI] into a concrete conflicting request (F154).
    Other components' divisions enter the same verdict only when they are a
    protocol or security decision on the same bytes ([XViol], F155). *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require H1Joint SMCore SLHist RHcc.
Import ListNotations.

Notation span := (nat * nat)%type.

Definition Seq (l : list span) : Prop := H1Joint.Excl l /\ SMCore.NonEmptyReads l.

Definition inst_at (g : list (span * option nat)) (j : nat) : list span :=
  map fst (filter (fun x => match snd x with Some j' => Nat.eqb j' j | None => false end) g).
Definition recs_at (c : list (nat * span)) (i : nat) : list span :=
  map snd (filter (fun x => Nat.eqb (fst x) i) c).

(** [a] is a prefix of [b]. *)
Definition Prefix (a b : list span) : Prop := firstn (length a) b = a.

Lemma prefix_dec a b : {Prefix a b} + {~ Prefix a b}.
Proof. unfold Prefix. apply list_eq_dec. decide equality; apply Nat.eq_dec. Qed.

Lemma prefix_refl a : Prefix a a.
Proof. unfold Prefix. apply firstn_all. Qed.

Lemma prefix_nil b : Prefix [] b.
Proof. reflexivity. Qed.

Lemma inst_at_out g n j : (forall s k, In (s, Some k) g -> k < n) -> n <= j -> inst_at g j = [].
Proof.
  intros B L. unfold inst_at. induction g as [|(s, a) g IH]; [reflexivity|]. cbn.
  destruct a as [k|]; cbn; [|apply IH; intros s' k' I; exact (B s' k' (or_intror I))].
  destruct (Nat.eqb k j) eqn:E; [apply Nat.eqb_eq in E; subst k; pose proof (B s j (or_introl eq_refl)); lia|].
  apply IH. intros s' k' I. exact (B s' k' (or_intror I)).
Qed.

Lemma recs_at_out c n i : (forall k s, In (k, s) c -> k < n) -> n <= i -> recs_at c i = [].
Proof.
  intros B L. unfold recs_at. induction c as [|(k, s) c IH]; [reflexivity|]. cbn.
  destruct (Nat.eqb k i) eqn:E; [apply Nat.eqb_eq in E; subst k; pose proof (B i s (or_introl eq_refl)); lia|].
  apply IH. intros k' s' I. exact (B k' s' (or_intror I)).
Qed.

Section HccI.
  Context {V : Type} (ok : V -> V -> Prop).

  Record iobs := IObs {
    iw : option (list (span * V)); ir : list (span * V); ip : option span;
    ig : list (span * option nat); ic : list (nat * span) }.

  Definition itx : Type := (span * V * list span)%type.
  Definition isp (x : itx) : span := fst (fst x).
  Definition ival (x : itx) : V := snd (fst x).
  Definition iresp (x : itx) : list span := snd x.

  Definition ValidI (H : list itx) : Prop := Seq (map isp H).

  Definition resp_of (H : list itx) (j : nat) : list span :=
    match nth_error H j with Some x => iresp x | None => [] end.

  (** The writer wrote exactly the logical requests; the responses it took
      for request [i] are the first responses of [i] in the history, all of
      them once it took a response of a later request. *)
  Definition CompatWI (o : iobs) (H : list itx) : Prop :=
    (forall w, iw o = Some w -> map fst w = map isp H /\ map snd w = map ival H) /\
    (forall i, recs_at (ic o) i <> [] -> i < length H /\ Prefix (recs_at (ic o) i) (resp_of H i)) /\
    (forall i k s, In (k, s) (ic o) -> i < k -> recs_at (ic o) i = resp_of H i).

  (** The reader read the logical requests in order, its interpretation
      allowed; its last read may stop early; the responses it wrote for
      each request are the history's, one by one. *)
  Definition CompatRI (o : iobs) (H : list itx) : Prop :=
    (forall j sp v, nth_error (ir o) j = Some (sp, v) -> exists v0 g, nth_error H j = Some (sp, v0, g) /\ ok v0 v) /\
    (forall sp, ip o = Some sp -> exists sp0 v0 g, nth_error H (length (ir o)) = Some (sp0, v0, g) /\ fst sp = fst sp0 /\ snd sp <= snd sp0) /\
    (forall j, inst_at (ig o) j = resp_of H j).

  Definition HCCI (o : iobs) : Prop := exists H, ValidI H /\ CompatWI o H /\ CompatRI o H.

  (** ** Observation well-formedness and four verdicts *)
  Definition ObsWF (o : iobs) : Prop :=
    (forall w, iw o = Some w -> Seq (map fst w)) /\ Seq (map fst (ir o)) /\
    Seq (map fst (ig o)) /\ Seq (map snd (ic o)).

  Definition ISafe (o : iobs) : Prop := ObsWF o /\ (exists w, iw o = Some w) /\ HCCI o.
  Definition IViol (o : iobs) : Prop := ObsWF o /\ ~ HCCI o.
  Definition IGap (o : iobs) : Prop := ObsWF o /\ iw o = None /\ HCCI o.
  Definition IIll (o : iobs) : Prop := ~ ObsWF o.

  Theorem iverdicts_disjoint o :
    ~ (ISafe o /\ IViol o) /\ ~ (IGap o /\ IViol o) /\ ~ (ISafe o /\ IGap o) /\
    ~ (IIll o /\ (ISafe o \/ IViol o \/ IGap o)).
  Proof.
    split; [intros ((_ & _ & S) & (_ & N)); exact (N S)|].
    split; [intros ((_ & _ & S) & (_ & N)); exact (N S)|].
    split; [intros ((_ & (w & E) & _) & (_ & N & _)); rewrite N in E; discriminate E|].
    intros (I & [(W & _)|[(W & _)|(W & _)]]); exact (I W).
  Qed.

  (** ** The local properties *)
  Definition ILAlign (o : iobs) (w : list (span * V)) : Prop :=
    (forall j sp v, nth_error (ir o) j = Some (sp, v) -> exists v0, nth_error w j = Some (sp, v0)) /\
    (forall sp, ip o = Some sp -> exists sp0 v0, nth_error w (length (ir o)) = Some (sp0, v0) /\ fst sp = fst sp0 /\ snd sp <= snd sp0).
  Definition ILSem (o : iobs) (w : list (span * V)) : Prop :=
    forall j sp v sp0 v0, nth_error (ir o) j = Some (sp, v) -> nth_error w j = Some (sp0, v0) -> ok v0 v.
  (** Response attribution by instance: for each request the writer wrote,
      the responses the writer took are the first responses the reader
      wrote for it, all of them once it moved on. *)
  Definition LRespI (o : iobs) (w : list (span * V)) : Prop :=
    forall i, i < length w -> Prefix (recs_at (ic o) i) (inst_at (ig o) i) /\
      (forall k s, In (k, s) (ic o) -> i < k -> recs_at (ic o) i = inst_at (ig o) i).

  (** Only requests the writer wrote are answered or recorded. *)
  Definition Known (o : iobs) (w : list (span * V)) : Prop :=
    (forall s j, In (s, Some j) (ig o) -> j < length w) /\ (forall i s, In (i, s) (ic o) -> i < length w).

  Fixpoint mkHI_from (o : iobs) (j : nat) (w : list (span * V)) : list itx :=
    match w with [] => [] | (sp, v) :: w' => (sp, v, inst_at (ig o) j) :: mkHI_from o (S j) w' end.
  Definition mkHI (o : iobs) (w : list (span * V)) : list itx := mkHI_from o 0 w.

  Lemma mkHI_from_nth o w : forall j i, nth_error (mkHI_from o j w) i = option_map (fun x => (fst x, snd x, inst_at (ig o) (j + i))) (nth_error w i).
  Proof.
    induction w as [|(sp, v) w IH]; intros j [|i]; cbn; [reflexivity|reflexivity|rewrite Nat.add_0_r; reflexivity|].
    rewrite IH. replace (S j + i) with (j + S i) by lia. reflexivity.
  Qed.
  Lemma mkHI_nth o w j : nth_error (mkHI o w) j = option_map (fun x => (fst x, snd x, inst_at (ig o) j)) (nth_error w j).
  Proof. apply mkHI_from_nth. Qed.
  Lemma mkHI_len o w : length (mkHI o w) = length w.
  Proof. unfold mkHI. generalize 0. induction w as [|(sp, v) w IH]; intros j; [reflexivity|cbn; f_equal; apply IH]. Qed.

  Lemma mkHI_sp o w : map isp (mkHI o w) = map fst w.
  Proof.
    apply nth_error_ext. intros j. rewrite !nth_error_map, mkHI_nth. destruct (nth_error w j); reflexivity.
  Qed.
  Lemma mkHI_val o w : map ival (mkHI o w) = map snd w.
  Proof.
    apply nth_error_ext. intros j. rewrite !nth_error_map, mkHI_nth. destruct (nth_error w j); reflexivity.
  Qed.

  Lemma mkHI_resp o w j : Known o w -> resp_of (mkHI o w) j = inst_at (ig o) j.
  Proof.
    intros (Kg & _). unfold resp_of. rewrite mkHI_nth. destruct (nth_error w j) eqn:N; [reflexivity|].
    apply nth_error_None in N. cbn. symmetry. exact (inst_at_out _ _ _ Kg N).
  Qed.

  Lemma hw_nth (w : list (span * V)) (H : list itx) : map fst w = map isp H -> map snd w = map ival H ->
    forall j x, nth_error H j = Some x -> nth_error w j = Some (isp x, ival x).
  Proof.
    intros Sp Vl j x N. assert (N1 : nth_error (map isp H) j = Some (isp x)) by (rewrite nth_error_map, N; reflexivity).
    assert (N2 : nth_error (map ival H) j = Some (ival x)) by (rewrite nth_error_map, N; reflexivity).
    rewrite <- Sp, nth_error_map in N1. rewrite <- Vl, nth_error_map in N2.
    destruct (nth_error w j) as [(s, v)|]; [|discriminate]. cbn in N1, N2. injection N1 as ->. injection N2 as ->. reflexivity.
  Qed.

  (** With the writer's messages known, the history is [mkHI]. *)
  Lemma local_mkHI o w : iw o = Some w -> ObsWF o -> Known o w -> ILAlign o w /\ ILSem o w /\ LRespI o w ->
    ValidI (mkHI o w) /\ CompatWI o (mkHI o w) /\ CompatRI o (mkHI o w).
  Proof.
    intros Ew Wf Kn.
    intros ((Al & Pa) & Sm & Rs). split; [|split; [split; [|split]|split; [|split]]].
    + unfold ValidI. rewrite mkHI_sp. exact (proj1 Wf w Ew).
    + intros w' E. rewrite Ew in E. injection E as <-. split; symmetry; [apply mkHI_sp|apply mkHI_val].
    + intros i Ne. destruct (recs_at (ic o) i) as [|r rs] eqn:Er; [contradiction|].
      assert (Li : i < length w).
      { destruct (Nat.lt_ge_cases i (length w)) as [Li|Li]; [exact Li|].
        rewrite (recs_at_out _ _ _ (proj2 Kn) Li) in Er. discriminate. }
      rewrite mkHI_len, mkHI_resp by exact Kn. rewrite <- Er. split; [exact Li|exact (proj1 (Rs i Li))].
    + intros i k s I Lk. rewrite mkHI_resp by exact Kn. pose proof (proj2 Kn k s I).
      exact (proj2 (Rs i ltac:(lia)) k s I Lk).
    + intros j sp v N. destruct (Al j sp v N) as (v0 & Nw). exists v0, (inst_at (ig o) j).
      split; [rewrite mkHI_nth, Nw; reflexivity|exact (Sm j sp v sp v0 N Nw)].
    + intros sp Ps. destruct (Pa sp Ps) as (sp0 & v0 & Nw & A & B). exists sp0, v0, (inst_at (ig o) (length (ir o))).
      split; [rewrite mkHI_nth, Nw; reflexivity|split; assumption].
    + intros j. symmetry. exact (mkHI_resp o w j Kn).
  Qed.

  Theorem hcci_local o w : iw o = Some w -> ObsWF o -> Known o w -> (HCCI o <-> ILAlign o w /\ ILSem o w /\ LRespI o w).
  Proof.
    intros Ew Wf Kn. split.
    - intros (H & _ & (W & Cp & Cm) & (R & P & G)). destruct (W w Ew) as (Sp & Vl).
      pose proof (hw_nth w H Sp Vl) as Hw.
      assert (Lh : length H = length w) by (rewrite <- (length_map isp H), <- Sp, length_map; reflexivity).
      split; [split|split].
      + intros j sp v N. destruct (R j sp v N) as (v0 & g & Nh & _). exists v0. exact (Hw j _ Nh).
      + intros sp Ps. destruct (P sp Ps) as (sp0 & v0 & g & Nh & A & B). exists sp0, v0. split; [exact (Hw _ _ Nh)|split; assumption].
      + intros j sp v sp0 v0 N Nw. destruct (R j sp v N) as (v1 & g & Nh & O). pose proof (Hw j _ Nh) as Nw'.
        rewrite Nw in Nw'. injection Nw' as _ E. unfold ival in E. cbn in E. subst v0. exact O.
      + intros i L. rewrite (G i). split.
        * destruct (recs_at (ic o) i) as [|r rs] eqn:Er; [apply prefix_nil|].
          rewrite <- Er. apply Cp. rewrite Er. discriminate.
        * intros k s I Lk. exact (Cm i k s I Lk).
    - intros L. exists (mkHI o w). exact (local_mkHI o w Ew Wf Kn L).
  Qed.

  Corollary hcci_mkHI o w : iw o = Some w -> ObsWF o -> Known o w -> HCCI o ->
    ValidI (mkHI o w) /\ CompatWI o (mkHI o w) /\ CompatRI o (mkHI o w).
  Proof. intros Ew Wf Kn S. exact (local_mkHI o w Ew Wf Kn (proj1 (hcci_local o w Ew Wf Kn) S)). Qed.

  (** ** From a violation to a concrete response conflict (F154)

      A response record that is not one of the responses the reader wrote
      for that request, in order, is a violation whatever is known of the
      writer's messages. *)
  Theorem mismatch_not_hcci o i : recs_at (ic o) i <> [] -> ~ Prefix (recs_at (ic o) i) (inst_at (ig o) i) -> ~ HCCI o.
  Proof. intros Ne Np (H & _ & (_ & Cp & _) & (_ & _ & G)). apply Np. rewrite (G i). exact (proj2 (Cp i Ne)). Qed.

  Theorem skipped_not_hcci o i k s : In (k, s) (ic o) -> i < k -> recs_at (ic o) i <> inst_at (ig o) i -> ~ HCCI o.
  Proof. intros I L Ne (H & _ & (_ & _ & Cm) & (_ & _ & G)). apply Ne. rewrite (G i). exact (Cm i k s I L). Qed.

  Definition RespConflict (o : iobs) (w : list (span * V)) : Prop :=
    exists i, i < length w /\
      (~ Prefix (recs_at (ic o) i) (inst_at (ig o) i) \/
       exists k s, In (k, s) (ic o) /\ i < k /\ recs_at (ic o) i <> inst_at (ig o) i).

  Lemma span_list_dec (a b : list span) : {a = b} + {a <> b}.
  Proof. apply list_eq_dec. decide equality; apply Nat.eq_dec. Qed.

  Lemma resp_at_dec o i : (Prefix (recs_at (ic o) i) (inst_at (ig o) i) /\
      (forall k s, In (k, s) (ic o) -> i < k -> recs_at (ic o) i = inst_at (ig o) i)) \/
    (~ Prefix (recs_at (ic o) i) (inst_at (ig o) i) \/
     exists k s, In (k, s) (ic o) /\ i < k /\ recs_at (ic o) i <> inst_at (ig o) i).
  Proof.
    destruct (prefix_dec (recs_at (ic o) i) (inst_at (ig o) i)) as [P|P]; [|right; left; exact P].
    destruct (span_list_dec (recs_at (ic o) i) (inst_at (ig o) i)) as [E|E]; [left; split; [exact P|intros; exact E]|].
    destruct (existsb (fun x => Nat.ltb i (fst x)) (ic o)) eqn:B.
    - apply existsb_exists in B as ((k, s) & I & L). apply Nat.ltb_lt in L. right. right. exists k, s. auto.
    - left. split; [exact P|]. intros k s I L. exfalso.
      assert (T : existsb (fun x => Nat.ltb i (fst x)) (ic o) = true) by (apply existsb_exists; exists (k, s); split; [exact I|apply Nat.ltb_lt; exact L]).
      rewrite B in T. discriminate T.
  Qed.

  (** With requests aligned and interpreted as allowed, a violation is a
      response conflict on a request the writer wrote: the writer took, as
      responses of that request, something other than the responses the
      reader wrote for it, or moved on before taking them all.  Both
      records being sequential ([ObsWF]), this is a disagreement of the two
      components about the response instances, not a defect of either
      record. *)
  Theorem resp_conflict o w : iw o = Some w -> ObsWF o -> Known o w -> ILAlign o w -> ILSem o w -> ~ HCCI o -> RespConflict o w.
  Proof.
    intros Ew Wf Kn Al Sm N.
    assert (D : forall n, (forall i, i < n -> Prefix (recs_at (ic o) i) (inst_at (ig o) i) /\
        (forall k s, In (k, s) (ic o) -> i < k -> recs_at (ic o) i = inst_at (ig o) i)) \/
      exists i, i < n /\ (~ Prefix (recs_at (ic o) i) (inst_at (ig o) i) \/
        exists k s, In (k, s) (ic o) /\ i < k /\ recs_at (ic o) i <> inst_at (ig o) i)).
    { induction n as [|n IH]; [left; intros; lia|].
      destruct IH as [A|(i & L & C)]; [|right; exists i; split; [lia|exact C]].
      destruct (resp_at_dec o n) as [B|C]; [left; intros i L; destruct (Nat.eq_dec i n) as [->|Ne]; [exact B|apply A; lia]|].
      right. exists n. split; [lia|exact C]. }
    destruct (D (length w)) as [A|C]; [|exact C].
    exfalso. apply N. apply (hcci_local o w Ew Wf Kn). split; [exact Al|split; [exact Sm|exact A]].
  Qed.

  (** ** Other components' divisions in the same verdict (F155)

      A component that is neither the writer nor the reader enters the
      verdict only when its division is a protocol or security decision
      ([cduty]) on the bytes of this connection ([csame]).  A division of
      converted bytes (another hop) or a bystander's parse does not. *)
  Record cobs := CObs { cdiv : list span; cduty : bool; csame : bool }.
  Definition Relevant (c : cobs) : Prop := cduty c = true /\ csame c = true.

  Definition HCCIx (o : iobs) (xs : list cobs) : Prop :=
    exists H, ValidI H /\ CompatWI o H /\ CompatRI o H /\ Forall (fun c => Relevant c -> RHcc.Aligned (cdiv c) (map isp H)) xs.

  Definition XObsWF (o : iobs) (xs : list cobs) : Prop := ObsWF o /\ Forall (fun c => Relevant c -> Seq (cdiv c)) xs.
  Definition XSafe o xs : Prop := XObsWF o xs /\ (exists w, iw o = Some w) /\ HCCIx o xs.
  Definition XViol o xs : Prop := XObsWF o xs /\ ~ HCCIx o xs.
  Definition XGap o xs : Prop := XObsWF o xs /\ iw o = None /\ HCCIx o xs.
  Definition XIll o xs : Prop := ~ XObsWF o xs.

  Theorem hccix_nil o : HCCIx o [] <-> HCCI o.
  Proof.
    split; [intros (H & V0 & W & R & _); exists H; auto|].
    intros (H & V0 & W & R). exists H. split; [exact V0|split; [exact W|split; [exact R|constructor]]].
  Qed.

  Theorem hccix_irrelevant o c xs : ~ Relevant c -> (HCCIx o (c :: xs) <-> HCCIx o xs).
  Proof.
    intros N. split; [intros (H & V0 & W & R & F); apply Forall_cons_iff in F as (_ & F); exists H; auto|].
    intros (H & V0 & W & R & F). exists H. split; [exact V0|split; [exact W|split; [exact R|constructor; [intros Rc; contradiction|exact F]]]].
  Qed.

  (** More component observations only refine the verdict: a violation of
      the base observation stays one. *)
  Theorem hccix_mono o c xs : HCCIx o (c :: xs) -> HCCIx o xs.
  Proof. intros (H & V0 & W & R & F). apply Forall_cons_iff in F as (_ & F). exists H. auto. Qed.

  Theorem xviol_base o xs : IViol o -> XObsWF o xs -> XViol o xs.
  Proof.
    intros (_ & N) X. split; [exact X|]. intros S. apply N.
    apply hccix_nil. clear X. induction xs as [|c xs IH]; [exact S|]. exact (IH (hccix_mono o c xs S)).
  Qed.

  Lemma readsI_aligned o H : CompatRI o H -> RHcc.Aligned (map fst (ir o)) (map isp H).
  Proof.
    intros (R & _) j L. rewrite length_map in L. destruct (nth_error (ir o) j) as [(sp, v)|] eqn:N; [|apply nth_error_None in N; lia].
    destruct (R j sp v N) as (v0 & g & Nh & _).
    assert (Nl : nth_error (map isp H) j = Some sp) by (rewrite nth_error_map, Nh; reflexivity).
    split; [apply nth_error_Some; rewrite Nl; discriminate|].
    rewrite (nth_error_nth _ _ _ Nl). apply nth_error_nth. rewrite nth_error_map, N. reflexivity.
  Qed.

  (** PH-03, PH-07 in the unified verdict: a relevant division that
      conflicts with the reader's reads is a violation. *)
  Theorem xparse_start_inside o c : Relevant c -> SLHist.StartInside (cdiv c) (map fst (ir o)) -> ~ HCCIx o [c].
  Proof.
    intros Rc S (H & (Ex & Ne) & _ & R & F). apply Forall_cons_iff in F as (Ac & _).
    exact (RHcc.aligned_no_start_inside _ _ _ Ex Ne (Ac Rc) (readsI_aligned o H R) S).
  Qed.

  Theorem xparse_two_in_one o c : Relevant c -> SLHist.TwoInOne (cdiv c) (map fst (ir o)) -> ~ HCCIx o [c].
  Proof.
    intros Rc S (H & (Ex & Ne) & _ & R & F). apply Forall_cons_iff in F as (Ac & _).
    exact (RHcc.aligned_no_two_in_one _ _ _ Ex Ne (Ac Rc) (readsI_aligned o H R) S).
  Qed.
End HccI.
