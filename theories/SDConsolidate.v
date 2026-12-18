(** * SD161-SD167 (file SDConsolidate): consolidation of the core definitions

    SD161 (SD-R62), [h1_exclusive]: on a well-formed HTTP/1.1 reader
    ([DWF]) the reader messages of [h1_r] start at strictly increasing
    offsets, so no two of them share an anchor ([Exclusive]).

    SD162, [h1_msg_boundary]: under [UWF], [DWF], [InRange] the frozen K3
    violation [MsgViolation] is exactly [BoundaryViolation] of the hop
    (both disjuncts, not only [~ HopSI]).  [bv_excl]: on any hop whose
    readers are exclusive, [BoundaryViolation] is [~ HopSI]; the H2/H3
    hops of the joint runs are covered in [SDChainInt].

    SD163-SD164 (SD-R63), [corruption_strict]: one two-message hop used
    both as source hop and as last hop, a source map defined exactly on
    the writer ids and inside the source range, the policy
    [Preserve Kreq] (and content equality) met by a commit map [cf_good]
    on the same structure; [cf_bad] changes only the method of commit 1.
    Everything structural holds ([HopSI], [Exclusive], [WellAnchored],
    [TransSource], [TransInj], [E2EOrigin], [E2EExclusive]), only
    [CommitSemIntegrity] fails.

    SD165 (SD-R64), [integrity_exclusive]: [CommitSemIntegrity],
    [E2EExclusive] and [WellAnchored] writes give [Exclusive].
    [exclusive_needs_anchored]: without [WellAnchored] they do not
    ([Hx], two writers on one anchor).

    SD166, minimal sets.  [ri_general]: [RequestIntegrity] is
    [Exclusive /\ E2EExclusive /\ CommitSemIntegrity] ([HopSI] follows,
    [SDAudit.integrity_si]); [ri_anchored]: with [WellAnchored] writes it
    is [E2EExclusive /\ CommitSemIntegrity].  Independence of the members:
    [indep_integrity], [indep_e2e], [exclusive_needs_anchored].

    SD167 (SD-R65), three strengths of field equivalence.  [PreserveSem I]
    compares field values through an interpretation [I] of each field.
    [sem_id_raw]: [I] the identity is [PreserveRaw]; [sem_fnorm]: [I]
    [fnorm] is [Preserve].  [raw_sem]: raw implies every [PreserveSem];
    [norm_sem]: [Preserve] implies [PreserveSem I] for every [I] that
    factors through [fnorm].  [norm_not_sem]: not for an [I] that keeps
    the inside of quoted strings (RFC 9110 §5.6.4); [sem_not_norm]: a
    case-insensitive [I] (content codings, RFC 9110 §8.4.1) identifies
    values [Preserve] separates. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDSyntax SDControls SDCorrespondence SDAudit.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg H2Run H3Run SDSpec.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** SD161 *)
Lemma h1_r_nth ce me j m : nth_error (h1_r ce me) j = Some m -> j < length me /\ r_anchor _ m = ms ce j.
Proof.
  unfold h1_r. rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec j (length me)); [|discriminate].
  intros E. injection E as <-. auto.
Qed.

Theorem h1_exclusive ce me gs : DWF ce me gs -> Exclusive (h1_r ce me).
Proof.
  intros D. pose proof (dwf_incr _ _ _ D) as I. destruct D as (L & _ & _).
  intros j k a b Ej Ek E. apply h1_r_nth in Ej as (Lj & Aj). apply h1_r_nth in Ek as (Lk & Ak).
  rewrite Aj, Ak in E. unfold ms in E.
  destruct (lt_eq_lt_dec j k) as [[H|H]|H]; [|exact H|].
  - pose proof (prev_lt ce j k I H ltac:(lia)). lia.
  - pose proof (prev_lt ce k j I H ltac:(lia)). lia.
Qed.

(** ** SD162 *)
Theorem h1_msg_boundary cs hs ce me gs : UWF cs hs -> DWF ce me gs -> InRange cs me ->
  (MsgViolation cs ce me <-> BoundaryViolation (Hop (h1_w cs) (h1_r ce me))).
Proof.
  intros U D R. rewrite (h1_smuggling_boundary cs hs ce me gs U D R). unfold BoundaryViolation. cbn [hr].
  pose proof (h1_exclusive _ _ _ D). tauto.
Qed.

Corollary h1_free_boundary cs hs ce me gs : UWF cs hs -> DWF ce me gs -> InRange cs me ->
  (HopSI (Hop (h1_w cs) (h1_r ce me)) /\ Exclusive (h1_r ce me) -> ~ MsgViolation cs ce me).
Proof.
  intros U D R (S & X). rewrite (h1_msg_boundary cs hs ce me gs U D R). intros [N|N]; contradiction.
Qed.

Lemma bv_excl {U} (H : hop U) : Exclusive (hr H) -> (BoundaryViolation H <-> ~ HopSI H).
Proof. intros X. unfold BoundaryViolation. tauto. Qed.

(** ** SD163-SD164 *)
Definition s2 (j : nat) : option nat := if j <? 2 then Some j else None.
Definition c0r (i : nat) : option request := match i with 0 => Some r_get | 1 => Some r_post | _ => None end.
Definition cf_good : nat -> option request := c0r.
Definition cf_bad (p : nat) : option request := match p with 0 => Some r_get | 1 => Some r_get | _ => None end.

Lemma hna_si : HopSI Hna.
Proof. exact (proj1 si_not_integrity). Qed.

Lemma hna_excl : Exclusive (hr Hna).
Proof.
  intros j k a b Ej Ek E. destruct j as [|[|j]], k as [|[|k]]; cbn in Ej, Ek; try discriminate;
    try (destruct j; discriminate); try (destruct k; discriminate);
    injection Ej as <-; injection Ek as <-; cbn in E; first [reflexivity|discriminate E].
Qed.

Lemma hna_wa : WellAnchored _ (hw Hna).
Proof. intros w w' [<-|[<-|[]]] [<-|[<-|[]]] E; cbn in E; congruence. Qed.

Lemma hna_ts : TransSource Hna Hna s2.
Proof. intros w [<-|[<-|[]]]; cbn; eexists; split; [reflexivity|lia|reflexivity|lia]. Qed.

Lemma hna_ti : TransInj Hna s2.
Proof. intros w w' i [<-|[<-|[]]] [<-|[<-|[]]] E E'; cbn in E, E'; congruence. Qed.

Lemma two_integrity (H : hop nat) (cf : nat -> option request) Pol :
  (forall p j, Own H p j <-> p = j /\ p < 2) -> length (hr H) = 2 ->
  (forall p, p < 2 -> exists a c, c0r p = Some a /\ cf p = Some c /\ Pol a c) ->
  CommitSemIntegrity _ _ _ Hna H s2 c0r cf Pol.
Proof.
  intros OH LH G p Lp. rewrite LH in Lp. destruct (G p Lp) as (a & c & Ea & Ec & Pa).
  exists p, p, a, c. split; [apply OH; auto|]. split; [unfold s2; destruct (Nat.ltb_spec p 2); [reflexivity|lia]|].
  split; [cbn; lia|]. split; [exact Ea|]. split; [exact Ec|]. split; [exact Pa|].
  intros j' i' O E. apply OH in O as (<- & _). unfold s2 in E. destruct (Nat.ltb_spec p 2); [|discriminate].
  injection E as <-. auto.
Qed.

Lemma hna_integrity (cf : nat -> option request) Pol :
  (forall p, p < 2 -> exists a c, c0r p = Some a /\ cf p = Some c /\ Pol a c) ->
  CommitSemIntegrity _ _ _ Hna Hna s2 c0r cf Pol.
Proof. apply two_integrity; [exact own_hna|reflexivity]. Qed.

Lemma post_not_get k : ~ Preserve k r_post r_get.
Proof. intros (M & _). vm_compute in M. discriminate M. Qed.

Theorem corruption_strict :
  HopSI Hna /\ Exclusive (hr Hna) /\ WellAnchored _ (hw Hna) /\ ~ BoundaryViolation Hna /\
  TransSource Hna Hna s2 /\ TransInj Hna s2 /\ E2EOrigin Hna Hna s2 /\ E2EExclusive Hna s2 /\
  CommitSemIntegrity _ _ _ Hna Hna s2 c0r cf_good eq /\
  CommitSemIntegrity _ _ _ Hna Hna s2 c0r cf_good (Preserve Kreq) /\
  RequestIntegrity Hna Hna s2 c0r cf_good (Preserve Kreq) /\
  cf_bad 0 = cf_good 0 /\ (forall p, p <> 1 -> cf_bad p = cf_good p) /\
  ~ CommitSemIntegrity _ _ _ Hna Hna s2 c0r cf_bad (Preserve Kreq) /\
  ~ CommitSemIntegrity _ _ _ Hna Hna s2 c0r cf_bad eq /\
  ~ RequestIntegrity Hna Hna s2 c0r cf_bad (Preserve Kreq).
Proof.
  assert (G : CommitSemIntegrity _ _ _ Hna Hna s2 c0r cf_good eq).
  { apply hna_integrity. intros p Lp. destruct p as [|[|p]]; [| |lia]; eexists _, _; repeat split. }
  assert (GP : CommitSemIntegrity _ _ _ Hna Hna s2 c0r cf_good (Preserve Kreq))
    by (apply (integrity_mono _ _ _ _ _ _ _ _ eq _); [intros a c <-; apply preserve_refl|exact G]).
  assert (EX : E2EExclusive Hna s2) by (apply e2e_exclusive; [exact hna_ti|exact hna_excl]).
  assert (NB : ~ CommitSemIntegrity _ _ _ Hna Hna s2 c0r cf_bad (Preserve Kreq)).
  { intros I. destruct (I 1 ltac:(cbn; lia)) as (j & i & a & c & O & S & _ & Ea & Ec & P & _).
    apply own_hna in O as (<- & _). cbn in S. injection S as <-. cbn in Ea, Ec. injection Ea as <-. injection Ec as <-.
    exact (post_not_get _ P). }
  split; [exact hna_si|]. split; [exact hna_excl|]. split; [exact hna_wa|].
  split; [intros [N|N]; [exact (N hna_si)|exact (N hna_excl)]|].
  split; [exact hna_ts|]. split; [exact hna_ti|].
  split; [apply e2e_origin; [exact hna_si|exact hna_si|exact hna_ts]|]. split; [exact EX|].
  split; [exact G|]. split; [exact GP|]. split; [repeat split; first [exact hna_si|exact hna_excl|exact EX|exact GP]|].
  split; [reflexivity|]. split; [intros [|[|[|p]]] N; reflexivity || lia|].
  split; [exact NB|]. split.
  - intros I. apply NB. apply (integrity_mono _ _ _ _ _ _ _ _ eq _); [intros a c <-; apply preserve_refl|exact I].
  - intros (_ & _ & _ & I). exact (NB I).
Qed.

(** ** SD165 *)
Theorem integrity_exclusive {UA CA CF} (H0 : hop UA) (Hn : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF) Pol :
  CommitSemIntegrity _ _ _ H0 Hn s c0 cf Pol -> E2EExclusive Hn s -> WellAnchored _ (hw Hn) -> Exclusive (hr Hn).
Proof.
  intros I X WA j k a b Ej Ek E.
  assert (Lj : j < length (hr Hn)) by (apply nth_error_Some; congruence).
  assert (Lk : k < length (hr Hn)) by (apply nth_error_Some; congruence).
  destruct (I j Lj) as (j1 & i1 & _ & _ & (m & w & Em & Iw & <- & Ow) & S1 & _).
  destruct (I k Lk) as (j2 & i2 & _ & _ & (m' & w' & Em' & Iw' & <- & Ow') & S2 & _).
  rewrite Ej in Em. injection Em as <-. rewrite Ek in Em'. injection Em' as <-.
  assert (w = w') as <- by (apply WA; auto; destruct Ow as [A _], Ow' as [A' _]; congruence).
  rewrite S1 in S2. injection S2 as <-.
  apply (X j k a b i1 Ej Ek); [exists w|exists w]; auto.
Qed.

Definition Hx : hop nat := Hop [WM 0 0 (fu 0); WM 1 0 (fu 1)] [RM 0 (fu 0); RM 0 (fu 1)].

Lemma own_hx p j : Own Hx p j <-> p = j /\ p < 2.
Proof.
  split.
  - intros (m & w & E & Iw & <- & [A F]). destruct p as [|[|p]]; cbn in E; [| |destruct p; discriminate E];
      injection E as <-; destruct Iw as [<-|[<-|[]]]; cbn in A, F; auto;
      specialize (F _ eq_refl); unfold fu in F; discriminate F.
  - intros (<- & L). destruct p as [|[|p]]; [| |lia].
    + exists (RM 0 (fu 0)), (WM 0 0 (fu 0)). repeat split; cbn; auto.
    + exists (RM 0 (fu 1)), (WM 1 0 (fu 1)). repeat split; cbn; auto.
Qed.

Theorem exclusive_needs_anchored :
  HopSI Hx /\ CommitSemIntegrity _ _ _ Hna Hx s2 c0r cf_good eq /\ E2EExclusive Hx s2 /\
  ~ WellAnchored _ (hw Hx) /\ ~ Exclusive (hr Hx).
Proof.
  assert (I : CommitSemIntegrity _ _ _ Hna Hx s2 c0r cf_good eq).
  { apply two_integrity; [exact own_hx|reflexivity|]. intros p Lp. destruct p as [|[|p]]; [| |lia]; eexists _, _; repeat split. }
  split; [exact (integrity_si _ _ _ _ _ _ I)|]. split; [exact I|]. split.
  - intros k k' m m' i Ek Ek' (w & Iw & Ow & S) (w' & Iw' & Ow' & S').
    destruct k as [|[|k]], k' as [|[|k']]; cbn in Ek, Ek'; try discriminate; try (destruct k; discriminate);
      try (destruct k'; discriminate); injection Ek as <-; injection Ek' as <-; try reflexivity;
      destruct Ow as [_ F], Ow' as [_ F']; specialize (F _ eq_refl); specialize (F' _ eq_refl);
      destruct Iw as [<-|[<-|[]]], Iw' as [<-|[<-|[]]]; cbn in F, F', S, S'; unfold fu in F, F';
      try discriminate F; try discriminate F'; congruence.
  - split.
    + intros WA. pose proof (WA (WM 0 0 (fu 0)) (WM 1 0 (fu 1)) ltac:(cbn; auto) ltac:(cbn; auto) eq_refl) as E.
      injection E. discriminate.
    + intros X. pose proof (X 0 1 _ _ eq_refl eq_refl eq_refl). discriminate.
Qed.

(** ** SD166 *)
Theorem ri_general {UA CA CF} (H0 : hop UA) (Hn : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF) Pol :
  RequestIntegrity H0 Hn s c0 cf Pol <->
  Exclusive (hr Hn) /\ E2EExclusive Hn s /\ CommitSemIntegrity _ _ _ H0 Hn s c0 cf Pol.
Proof.
  split; [intros (_ & X & E & I); auto|]. intros (X & E & I). repeat split; auto. exact (integrity_si _ _ _ _ _ _ I).
Qed.

Theorem ri_anchored {UA CA CF} (H0 : hop UA) (Hn : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF) Pol :
  WellAnchored _ (hw Hn) ->
  (RequestIntegrity H0 Hn s c0 cf Pol <-> E2EExclusive Hn s /\ CommitSemIntegrity _ _ _ H0 Hn s c0 cf Pol).
Proof.
  intros WA. rewrite ri_general. split; [tauto|]. intros (E & I). repeat split; auto.
  exact (integrity_exclusive _ _ _ _ _ _ I E WA).
Qed.

(** [CommitSemIntegrity] is not implied by the other two (on a well-anchored hop). *)
Theorem indep_integrity :
  WellAnchored _ (hw Hna) /\ Exclusive (hr Hna) /\ E2EExclusive Hna (fun _ => None) /\
  ~ CommitSemIntegrity _ _ _ H0a Hna (fun _ => None) (fun _ => Some tt) (fun _ => Some tt) (fun _ _ => True).
Proof.
  split; [exact hna_wa|]. split; [exact hna_excl|]. split; [|exact (proj2 si_not_integrity)].
  intros k k' m m' i _ _ (w & _ & _ & S). discriminate S.
Qed.

(** [E2EExclusive] is not implied by the other two (on a well-anchored hop). *)
Theorem indep_e2e :
  WellAnchored _ (hw Hna) /\ Exclusive (hr Hna) /\
  CommitSemIntegrity _ _ _ H0a Hna (fun _ => Some 0) (fun _ => Some tt) (fun _ => Some tt) (fun _ _ => True) /\
  ~ E2EExclusive Hna (fun _ => Some 0).
Proof. split; [exact hna_wa|]. split; [exact hna_excl|]. exact integrity_not_exclusive. Qed.

(** ** SD167 *)
Definition PreserveSem {V} (I : bytes -> list bytes -> V) (keep : bytes -> bool) (a c : request) : Prop :=
  req_method c = req_method a /\ req_target c = req_target a /\ req_body c = req_body a /\
  forall nm, keep nm = true -> I nm (field_values nm (req_fields c)) = I nm (field_values nm (req_fields a)).

Theorem sem_id_raw k a c : PreserveSem (fun _ vs => vs) k a c <-> PreserveRaw k a c.
Proof. reflexivity. Qed.

Theorem sem_fnorm k a c : PreserveSem (fun _ => fnorm) k a c <-> Preserve k a c.
Proof. reflexivity. Qed.

Theorem raw_sem {V} (I : bytes -> list bytes -> V) k a c : PreserveRaw k a c -> PreserveSem I k a c.
Proof. intros (M & T & B & F). repeat split; try assumption. intros nm Hk. rewrite (F nm Hk). reflexivity. Qed.

Theorem norm_sem {V} (I : bytes -> list bytes -> V) k a c :
  (forall nm vs vs', fnorm vs = fnorm vs' -> I nm vs = I nm vs') -> Preserve k a c -> PreserveSem I k a c.
Proof. intros R (M & T & B & F). repeat split; try assumption. intros nm Hk. apply R, F, Hk. Qed.

(** Trimming OWS around a value is meaning-preserving (RFC 9110 §5.5); the inside of a quoted string is not. *)
Definition Itrim (_ : bytes) (vs : list bytes) : list bytes := map trim vs.

Theorem norm_not_sem : Preserve (fun _ => true) q2 q1 /\ ~ PreserveSem Itrim (fun _ => true) q2 q1.
Proof.
  split; [exact (proj1 (proj2 sim_not_raw))|].
  intros (_ & _ & _ & F). specialize (F (String.list_byte_of_string "x") eq_refl). vm_compute in F. discriminate F.
Qed.

(** Content codings are case-insensitive (RFC 9110 §8.4.1). *)
Definition Ilower (_ : bytes) (vs : list bytes) : list bytes := map lower (map trim vs).

Definition g1 : request := mkRequest (String.list_byte_of_string "GET") (String.list_byte_of_string "/") (1, 1)
  [(String.list_byte_of_string "content-encoding", String.list_byte_of_string "Gzip")] [] [].
Definition g2 : request := mkRequest (String.list_byte_of_string "GET") (String.list_byte_of_string "/") (1, 1)
  [(String.list_byte_of_string "content-encoding", String.list_byte_of_string "gzip")] [] [].

Theorem sem_not_norm : PreserveSem Ilower (fun _ => true) g1 g2 /\ ~ Preserve (fun _ => true) g1 g2.
Proof.
  split.
  - repeat split. intros nm _. unfold Ilower, field_values, g1, g2. cbn [req_fields filter fst].
    match goal with |- context [bytes_eqb ?x nm] => destruct (bytes_eqb x nm) end; [vm_compute; reflexivity|reflexivity].
  - intros (_ & _ & _ & F). specialize (F (String.list_byte_of_string "content-encoding") eq_refl).
    vm_compute in F. discriminate F.
Qed.
