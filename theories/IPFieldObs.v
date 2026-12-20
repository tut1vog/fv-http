(** * IP101-IP103, IP105 (part), IP109 (part) (file IPFieldObs): the HTTP request components as IP observers

    Intent Preservation (IP), phase V-B.  A bridge: it imports the frozen
    definitions [Spec.request], [SDSemPolicy.Preserve], [SDSemPolicy.fnorm],
    [SpRun.req_sim] and [SDAudit.PreserveRaw] and changes nothing in them.

    IP101, what the objects can express.  A [request] has six components
    (method, target, version, the ordered field list, the content, the
    ordered trailer list); there is no slot for a pseudo-header, for the
    framing as received, or for a raw field line.  [Preserve k a c] looks
    at method, target, content and, for each name [nm] with [k nm =
    true], at [fobs_fv nm] = [fnorm] of the values of the fields whose
    lower-cased name is [nm], in order.

    IP102, the observers: [obs_method], [obs_target], [obs_body],
    [obs_version], [obs_trailers], [obs_fields] (raw ordered list),
    [obs_fname nm] (normalised values of one name), [obs_fraw nm] (raw
    values of one name), [obs_trl] (trailers up to SP runs).  Each is the
    kernel ([IPIntent.obs_ker]) of one projection; none is defined from
    [Preserve].

    IP103, Goal A.  The field-name space is [bytes], infinite, so the
    field part is an indexed meet [obs_imeet] (pointwise: [forall nm, k nm
    = true -> ...]), not a finite [IPFamily.obs_meets].
    - [fobs_preserve_split]: [Preserve k a b] iff method, target, content
      and every [obs_fname nm] with [k nm = true] agree.
    - [fobs_preserve_iff]: = [oeq (obs_O k)] with [obs_O k] the meet of
      the four; [fobs_same]: [obs_O k] and IPBridge.obs_preserve k refine
      each other; [fobs_ieq]: = IP intent equivalence of the canonical
      interpretation.  The proofs are an unfolding plus symmetry: the
      content is that [Preserve] is exactly this meet of projections and
      sees nothing else.
    - [fobs_raw_split]: the same for [PreserveRaw] with [obs_fraw].
    - [fobs_finite_meets]: when the kept names are a finite list the
      indexed meet is the finite family [map obs_fname L];
      [fobs_not_finite]: for [kall] no finite list of names suffices;
      [fobs_upper_degenerate]: a kept name with an upper-case letter
      contributes nothing (its observer is total).

    IP109 (what [Preserve] does not see), witnesses with [kall], the
    finest [Preserve]: [fobs_blind_version], [fobs_blind_trailers],
    [fobs_blind_order] (order across names), [fobs_blind_case] (name
    case), [fobs_blind_ows] (OWS around a value, also not [req_sim]);
    [SDAudit.sim_not_raw] covers SP runs inside a value.  In the other
    direction [fobs_lines_seen]: [Preserve] separates one field line "1, 2"
    from two lines "1", "2", which list semantics identifies.

    IP105 ([req_sim]).  [fobs_fs_sim_nview], [fobs_sim_ker]: [req_sim] is
    exactly the kernel of the projection [sview] (method, target, version,
    the field list with names as received and values up to SP runs, the
    content, the same for trailers): an ordered, name-exact view.
    [fobs_sim_finer]: [req_sim] refines [obs_O kall], [obs_version] and
    [obs_trl]; [fobs_sim_strict]: not conversely ([fobs_blind_order]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun SDSemPolicy SDAudit.
From FvHttp Require Import IPIntent IPRefine IPFamily IPBridge.
Import ListNotations.

(** ** IP102: one observer per component *)
Definition fobs_fv (nm : bytes) (r : request) : list bytes := fnorm (field_values nm (req_fields r)).

Definition obs_method : Observer request := obs_ker req_method.
Definition obs_target : Observer request := obs_ker req_target.
Definition obs_body : Observer request := obs_ker req_body.
Definition obs_version : Observer request := obs_ker req_version.
Definition obs_trailers : Observer request := obs_ker req_trailers.
Definition obs_fields : Observer request := obs_ker req_fields.
Definition obs_fname (nm : bytes) : Observer request := obs_ker (fobs_fv nm).
Definition obs_fraw (nm : bytes) : Observer request := obs_ker (fun r => field_values nm (req_fields r)).

(** Field lists up to SP runs in the values, names as received. *)
Definition nview (fs : list field) : list (bytes * bytes) := map (fun f => (fst f, sq (snd f))) fs.
Definition obs_trl : Observer request := obs_ker (fun r => nview (req_trailers r)).

(** The indexed meet: [P j] selects the members. *)
Definition obs_imeet {I J : Type} (P : J -> Prop) (O : J -> Observer I) : Observer I.
Proof.
  refine {| oeq := fun a b => forall j, P j -> oeq (O j) a b |}.
  - intros a j _. apply o_refl.
  - intros a b H j Pj. exact (o_sym _ _ _ (H j Pj)).
  - intros a b c H1 H2 j Pj. exact (o_trans _ _ _ _ (H1 j Pj) (H2 j Pj)).
Defined.

Lemma imeet_oeq {I J} (P : J -> Prop) (O : J -> Observer I) a b :
  oeq (obs_imeet P O) a b <-> forall j, P j -> oeq (O j) a b.
Proof. reflexivity. Qed.

Definition obs_kfields (k : bytes -> bool) : Observer request := obs_imeet (fun nm => k nm = true) obs_fname.

(** O_k = (Method, Target, Body, NormalizedFields_k). *)
Definition obs_O (k : bytes -> bool) : Observer request := obs_meets [obs_method; obs_target; obs_body; obs_kfields k].

Lemma obs_O_oeq k a b :
  oeq (obs_O k) a b <->
  oeq obs_method a b /\ oeq obs_target a b /\ oeq obs_body a b /\ forall nm, k nm = true -> oeq (obs_fname nm) a b.
Proof. cbn. tauto. Qed.

(** ** IP103: Goal A *)
Theorem fobs_preserve_split k a b :
  Preserve k a b <->
  oeq obs_method a b /\ oeq obs_target a b /\ oeq obs_body a b /\ forall nm, k nm = true -> oeq (obs_fname nm) a b.
Proof.
  unfold Preserve. cbn. unfold fobs_fv. split.
  - intros (M & T & B & F). split; [congruence|]. split; [congruence|]. split; [congruence|].
    intros nm K. symmetry. exact (F nm K).
  - intros (M & T & B & F). split; [congruence|]. split; [congruence|]. split; [congruence|].
    intros nm K. symmetry. exact (F nm K).
Qed.

Theorem fobs_preserve_iff k a b : Preserve k a b <-> oeq (obs_O k) a b.
Proof. rewrite obs_O_oeq. apply fobs_preserve_split. Qed.

Theorem fobs_same k : Finer (obs_O k) (obs_preserve k) /\ Finer (obs_preserve k) (obs_O k).
Proof. split; intros a b E; cbn [oeq obs_preserve] in *; apply fobs_preserve_iff; assumption. Qed.

Theorem fobs_ieq k a c : Preserve k a c <-> IEq sreq sreq (obs_O k) a c.
Proof. unfold sreq. rewrite ieq_self. apply fobs_preserve_iff. Qed.

Theorem fobs_raw_split k a b :
  PreserveRaw k a b <->
  oeq obs_method a b /\ oeq obs_target a b /\ oeq obs_body a b /\ forall nm, k nm = true -> oeq (obs_fraw nm) a b.
Proof.
  unfold PreserveRaw. cbn. split.
  - intros (M & T & B & F). split; [congruence|]. split; [congruence|]. split; [congruence|].
    intros nm K. symmetry. exact (F nm K).
  - intros (M & T & B & F). split; [congruence|]. split; [congruence|]. split; [congruence|].
    intros nm K. symmetry. exact (F nm K).
Qed.

(** Raw per-name agreement refines normalised per-name agreement. *)
Lemma fobs_fraw_fname nm : Finer (obs_fraw nm) (obs_fname nm).
Proof. intros a b E. cbn in *. unfold fobs_fv. rewrite E. reflexivity. Qed.

(** Finitely many kept names: the indexed meet is a finite family (IP-II). *)
Theorem fobs_finite_meets (k : bytes -> bool) (L : list bytes) :
  (forall nm, k nm = true <-> In nm L) ->
  forall a b, oeq (obs_kfields k) a b <-> oeq (obs_meets (map obs_fname L)) a b.
Proof.
  intros HL a b. rewrite meets_oeq. unfold obs_kfields. rewrite imeet_oeq. split.
  - intros H O I. apply in_map_iff in I as (nm & <- & I). apply H, HL, I.
  - intros H nm K. apply H, in_map, HL, K.
Qed.

Lemma lower_a n : lower (repeat x61 n) = repeat x61 n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [repeat lower map]. unfold lower in IH. rewrite IH. reflexivity. Qed.

Lemma bytes_eqb_len u v : length u <> length v -> bytes_eqb u v = false.
Proof. intros N. destruct (bytes_eqb u v) eqn:E; [apply bytes_eqb_eq in E; subst; contradiction|reflexivity]. Qed.

(** No finite list of names gives [obs_kfields kall]. *)
Theorem fobs_not_finite (L : list bytes) :
  exists a b, (forall nm, In nm L -> oeq (obs_fname nm) a b) /\ ~ oeq (obs_kfields kall) a b /\ ~ Preserve kall a b.
Proof.
  set (n := S (list_max (map (@length byte) L))). set (nm0 := repeat x61 n).
  set (a := mkRequest [] [] (1, 1) [(nm0, [x31])] [] []). set (b := mkRequest [] [] (1, 1) [] [] []).
  assert (NF : ~ oeq (obs_kfields kall) a b).
  { intros H. specialize (H nm0 eq_refl). change (fobs_fv nm0 a = fobs_fv nm0 b) in H. unfold fobs_fv, field_values in H. unfold a, b in H. cbn [req_fields filter fst] in H.
    unfold nm0 in H. rewrite lower_a, (proj2 (bytes_eqb_eq _ _) eq_refl) in H. cbn in H. discriminate H. }
  exists a, b. split; [|split; [exact NF|]].
  - intros nm I. change (fobs_fv nm a = fobs_fv nm b). unfold fobs_fv, field_values. unfold a, b. cbn [req_fields filter fst]. unfold nm0. rewrite lower_a.
    rewrite bytes_eqb_len; [reflexivity|]. rewrite repeat_length.
    assert (length nm <= list_max (map (@length byte) L)).
    { pose proof (proj1 (list_max_le (map (@length byte) L) _) (le_n _)) as F. rewrite Forall_forall in F.
      apply F, in_map, I. }
    unfold n. lia.
  - intros P. apply NF. apply fobs_preserve_iff in P. apply obs_O_oeq in P as (_ & _ & _ & F). intros nm K. exact (F nm K).
Qed.

(** Degenerate members: [field_values] compares lower-cased names, so a
    name with an upper-case letter selects nothing and its observer is total. *)
Lemma lower_byte_not_X b : lower_byte b <> x58.
Proof. destruct b; cbv; discriminate. Qed.

Theorem fobs_upper_degenerate a b : oeq (obs_fname [x58]) a b.
Proof.
  assert (Z : forall r, fobs_fv [x58] r = []).
  { intros r. unfold fobs_fv, field_values. induction (req_fields r) as [|f fs IH]; [reflexivity|]. cbn [filter].
    destruct (bytes_eqb (lower (fst f)) [x58]) eqn:E; [|exact IH].
    apply bytes_eqb_eq in E. destruct (fst f) as [|y [|z u]]; cbn in E; try discriminate E.
    injection E as E. exfalso. exact (lower_byte_not_X y E). }
  cbn. rewrite !Z. reflexivity.
Qed.

(** ** IP109: what [Preserve] does not see *)
Definition xn : bytes := [x78].
Definition yn : bytes := [x79].
Definition v1 : bytes := [x31].
Definition v2 : bytes := [x32].
Definition rq (v : nat * nat) (fs tr : list field) : request := mkRequest [x47; x45; x54] [x2f] v fs [] tr.

(** [field_values] reads a field list through its lower-cased names only. *)
Definition lowerf (f : field) : field := (lower (fst f), snd f).

Lemma fv_lowerf nm fs : field_values nm fs = map snd (filter (fun p => bytes_eqb (fst p) nm) (map lowerf fs)).
Proof.
  unfold field_values in *. induction fs as [|f fs IH]; [reflexivity|]. cbn [filter map lowerf fst].
  destruct (bytes_eqb (lower (fst f)) nm); cbn [map]; rewrite IH; reflexivity.
Qed.

Lemma fv_same_lower nm fs fs' : map lowerf fs = map lowerf fs' -> field_values nm fs = field_values nm fs'.
Proof. intros E. rewrite !fv_lowerf, E. reflexivity. Qed.

Theorem fobs_blind_version :
  Preserve kall (rq (2, 0) [] []) (rq (1, 1) [] []) /\ ~ oeq obs_version (rq (2, 0) [] []) (rq (1, 1) [] []).
Proof. split; [repeat split; intros; reflexivity|intros H; vm_compute in H; discriminate H]. Qed.

Theorem fobs_blind_trailers :
  Preserve kall (rq (1, 1) [] [(xn, v1)]) (rq (1, 1) [] []) /\
  ~ oeq obs_trailers (rq (1, 1) [] [(xn, v1)]) (rq (1, 1) [] []) /\ ~ oeq obs_trl (rq (1, 1) [] [(xn, v1)]) (rq (1, 1) [] []).
Proof. split; [repeat split; intros; reflexivity|split; intros H; vm_compute in H; discriminate H]. Qed.

Theorem fobs_blind_order :
  Preserve kall (rq (1, 1) [(xn, v1); (yn, v2)] []) (rq (1, 1) [(yn, v2); (xn, v1)] []) /\
  ~ oeq obs_fields (rq (1, 1) [(xn, v1); (yn, v2)] []) (rq (1, 1) [(yn, v2); (xn, v1)] []) /\
  ~ req_sim (rq (1, 1) [(xn, v1); (yn, v2)] []) (rq (1, 1) [(yn, v2); (xn, v1)] []).
Proof.
  split; [|split].
  - repeat split. intros nm _. cbn [req_fields rq]. unfold field_values. cbn [filter fst].
    change (lower xn) with xn. change (lower yn) with yn.
    destruct (bytes_eqb xn nm) eqn:Ex, (bytes_eqb yn nm) eqn:Ey; try reflexivity.
    apply bytes_eqb_eq in Ex, Ey. rewrite <- Ey in Ex. discriminate Ex.
  - intros H. vm_compute in H. discriminate H.
  - intros (_ & _ & _ & F & _). cbn in F. inversion F as [|f g l l' [E _] _]. discriminate E.
Qed.

Theorem fobs_blind_case :
  Preserve kall (rq (1, 1) [([x58], v1)] []) (rq (1, 1) [(xn, v1)] []) /\
  ~ oeq obs_fields (rq (1, 1) [([x58], v1)] []) (rq (1, 1) [(xn, v1)] []) /\
  ~ req_sim (rq (1, 1) [([x58], v1)] []) (rq (1, 1) [(xn, v1)] []).
Proof.
  split; [|split].
  - repeat split. intros nm _. cbn [req_fields rq]. rewrite (fv_same_lower nm [(xn, v1)] [([x58], v1)]); reflexivity.
  - intros H. vm_compute in H. discriminate H.
  - intros (_ & _ & _ & F & _). cbn in F. inversion F as [|f g l l' [E _] _]. discriminate E.
Qed.

Theorem fobs_blind_ows :
  Preserve kall (rq (1, 1) [(xn, [x20; x31])] []) (rq (1, 1) [(xn, v1)] []) /\
  ~ PreserveRaw kall (rq (1, 1) [(xn, [x20; x31])] []) (rq (1, 1) [(xn, v1)] []) /\
  ~ req_sim (rq (1, 1) [(xn, [x20; x31])] []) (rq (1, 1) [(xn, v1)] []).
Proof.
  split; [|split].
  - repeat split. intros nm _. cbn [req_fields rq]. unfold field_values. cbn [filter fst].
    destruct (bytes_eqb (lower xn) nm); reflexivity.
  - intros (_ & _ & _ & F). specialize (F xn eq_refl). vm_compute in F. discriminate F.
  - intros (_ & _ & _ & F & _). cbn in F. inversion F as [|f g l l' [_ E] _]. vm_compute in E. discriminate E.
Qed.

(** [Preserve] over-observes list syntax: one line "1, 2" and two lines "1", "2" have the same list elements. *)
Theorem fobs_lines_seen :
  list_elems (field_values xn [(xn, [x31; x2c; x20; x32])]) = list_elems (field_values xn [(xn, v1); (xn, v2)]) /\
  ~ Preserve kall (rq (1, 1) [(xn, [x31; x2c; x20; x32])] []) (rq (1, 1) [(xn, v1); (xn, v2)] []).
Proof.
  split; [vm_compute; reflexivity|].
  intros (_ & _ & _ & F). specialize (F xn eq_refl). vm_compute in F. discriminate F.
Qed.

(** ** IP105: [req_sim] is the kernel of an ordered, name-exact view *)
Theorem fobs_fs_sim_nview fs fs' : fs_sim fs fs' <-> nview fs = nview fs'.
Proof.
  revert fs'. induction fs as [|f fs IH]; intros [|g fs']; unfold nview in *; cbn [map].
  - split; [reflexivity|constructor].
  - split; [intros H; inversion H|discriminate].
  - split; [intros H; inversion H|discriminate].
  - split.
    + intros H. inversion H as [|? ? ? ? [E1 E2] H']; subst. rewrite E1, E2, (proj1 (IH fs') H'). reflexivity.
    + intros E. injection E as E1 E2 E3. constructor; [split; assumption|apply IH, E3].
Qed.

Definition sview (r : request) := (req_method r, req_target r, req_version r, nview (req_fields r), req_body r, nview (req_trailers r)).
Definition obs_sim : Observer request := obs_ker sview.

Theorem fobs_sim_ker a c : req_sim a c <-> sview a = sview c.
Proof.
  unfold req_sim, sview. rewrite !fobs_fs_sim_nview. split.
  - intros (M & T & V & F & B & R). rewrite M, T, V, F, B, R. reflexivity.
  - intros E. injection E. tauto.
Qed.

Theorem fobs_sim_finer : Finer obs_sim (obs_O kall) /\ Finer obs_sim obs_version /\ Finer obs_sim obs_trl.
Proof.
  split; [|split]; intros a c E; apply (fobs_sim_ker a c) in E.
  - apply fobs_preserve_iff, sim_preserve, E.
  - destruct E as (_ & _ & V & _). exact V.
  - destruct E as (_ & _ & _ & _ & _ & R). cbn. apply fobs_fs_sim_nview, R.
Qed.

Theorem fobs_sim_strict : ~ Finer (obs_O kall) obs_sim.
Proof.
  intros F. destruct fobs_blind_order as (P & _ & N). apply N, fobs_sim_ker, F, fobs_preserve_iff, P.
Qed.
