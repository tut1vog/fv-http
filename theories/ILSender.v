(** * IL-IV-B: the sender specification against the persistent IL (IL71–IL80)

    [qw_ok] is the writer's condition: valid chunk-size writer, canonical
    head ([qser_ok]) and consistent framing ([qfr_ok]).  [ok_pers_spec]
    says it is sufficient for the persistent IL of all RFC profiles.  This
    file asks how far it is from necessary.

    The question has two layers.

    - Object level.  A [qwrite] carries internal representation that no
      receiver sees: the chunk-size writer [qw_hx] at lengths that are not
      used, the way header bytes are cut into fields.  Two writes with the
      same bytes and the same observation are indistinguishable for every
      receiver ([ilp_closed], [ils_closed], [ilw_closed]).
    - Byte level.  After quotienting by that indistinguishability
      ([Sat]), what is left is a question about byte strings alone
      ([sat_ilp_iff]).

    Results.

    - IL71: projections [proj_bo] (bytes and observation) and [proj_b]
      (bytes only, [ILCode.blang]).
    - IL72: observational equivalence [oeq].
    - IL73: ILp / ILs / ILw are closed under [oeq], for any family.
    - IL74: [Sat], the least [oeq]-closed superset;
      [sat_ok_ilp] : Sat qw_ok ⊆ ILp fam_spec.
    - IL75: object-level strictness [repr_strict]: qw_ok ⊊ Sat qw_ok,
      while the byte and byte+observation projections coincide.
    - IL76: the local writer condition [qw_ok_loc] (chunk sizes only at the
      lengths a write uses); qw_ok ⊆ qw_ok_loc ⊆ Sat qw_ok, the second
      strict by field segmentation ([loc_strict]).
    - IL77: [proj_bridge] (inside one ILp, byte inclusion = byte+observation
      inclusion) and [sat_ilp_iff].
    - Byte-level strictness: three persistent writes outside Sat qw_ok
      ([ows_not_sat], [conn_not_sat], [tec_not_sat]).
    - IL78: canonical QLen fragment, exact characterization [qlen_char].
    - IL79: canonical chunked fragment, exact characterization
      [chunk_char].
    - IL80: [sender_il_char].

    No axioms; no [qw_ok] premise on the writes characterized, only the
    fragment premises stated at IL78 and IL79. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Spec Exec Grammar Main SpRun Complete Ambiguity H1Ser FwdSer ReqFwd
  ILCore ILCode ILByte ILProfile.
Import ListNotations.

(** ** IL71: projections of a language *)

Definition obs := (bytes * bytes * bytes)%type.

(** Bytes together with the observation. *)
Definition proj_bo (L : lang) (p : bytes * obs) : Prop :=
  exists w, L w /\ qw_bytes w = fst p /\ qw_view w = snd p.

(** Bytes alone: the byte language of IL-II. *)
Definition proj_b (L : lang) : bytes -> Prop := blang qw_bytes L.

Lemma proj_b_bo L x : proj_b L x <-> exists v, proj_bo L (x, v).
Proof.
  split.
  - intros (w & Hw & E). exists (qw_view w). exists w. auto.
  - intros (v & w & Hw & E & _). exists w. auto.
Qed.

Lemma proj_bo_mono L1 L2 p : sub L1 L2 -> proj_bo L1 p -> proj_bo L2 p.
Proof. intros H (w & Hw & E). exists w. auto. Qed.

Lemma proj_b_mono L1 L2 x : sub L1 L2 -> proj_b L1 x -> proj_b L2 x.
Proof. intros H (w & Hw & E). exists w. auto. Qed.

(** [BLp] of IL-II is the byte projection of [ILp]. *)
Lemma blp_proj B x : BLp B x <-> proj_b (ILp B) x.
Proof. reflexivity. Qed.

(** ** IL72: observational equivalence *)

Definition oeq (w1 w2 : qwrite) : Prop :=
  qw_bytes w1 = qw_bytes w2 /\ qw_view w1 = qw_view w2.

Lemma oeq_refl w : oeq w w.
Proof. split; reflexivity. Qed.

Lemma oeq_sym w1 w2 : oeq w1 w2 -> oeq w2 w1.
Proof. intros [E V]. split; symmetry; assumption. Qed.

Lemma oeq_trans w1 w2 w3 : oeq w1 w2 -> oeq w2 w3 -> oeq w1 w3.
Proof. intros [E1 V1] [E2 V2]. split; congruence. Qed.

Lemma oeq_parts w1 w2 : oeq w1 w2 ->
  qw_bytes w1 = qw_bytes w2 /\ qw_m w1 = qw_m w2 /\ qw_t w1 = qw_t w2 /\ qw_body w1 = qw_body w2.
Proof. intros [E V]. unfold qw_view in V. injection V as Hm Ht Hb. auto. Qed.

(** ** IL73: the ILs do not see the representation *)

Definition Closed (L : lang) : Prop := forall w1 w2, oeq w1 w2 -> L w1 -> L w2.

Lemma pers_at_oeq be w1 w2 : oeq w1 w2 -> pers_at be w1 -> pers_at be w2.
Proof.
  intros Ho H y. destruct (oeq_parts _ _ Ho) as (Eb & Em & Et & Ebd).
  rewrite <- Eb, <- Em, <- Et, <- Ebd. apply H.
Qed.

Lemma weak_at_oeq be w1 w2 : oeq w1 w2 -> weak_at be w1 -> weak_at be w2.
Proof.
  intros Ho H y. destruct (oeq_parts _ _ Ho) as (Eb & Em & Et & Ebd).
  rewrite <- Eb, <- Em, <- Et, <- Ebd. apply H.
Qed.

Lemma strong_at_oeq be w1 w2 : oeq w1 w2 -> strong_at be w1 -> strong_at be w2.
Proof.
  intros Ho [Hw Hn]. split; [exact (weak_at_oeq be _ _ Ho Hw)|].
  intros y. destruct (oeq_parts _ _ Ho) as (Eb & _). rewrite <- Eb. apply Hn.
Qed.

Theorem ilp_closed B : Closed (ILp B).
Proof. intros w1 w2 Ho H i. exact (pers_at_oeq _ _ _ Ho (H i)). Qed.

Theorem ils_closed B : Closed (ILs B).
Proof. intros w1 w2 Ho H i. exact (strong_at_oeq _ _ _ Ho (H i)). Qed.

Theorem ilw_closed B : Closed (ILw B).
Proof. intros w1 w2 Ho H i. exact (weak_at_oeq _ _ _ Ho (H i)). Qed.

(** ** IL74: sender saturation *)

Definition Sat (L : lang) : lang := fun w => exists w', L w' /\ oeq w w'.

Lemma sat_ext L : sub L (Sat L).
Proof. intros w H. exists w. split; [exact H|apply oeq_refl]. Qed.

Lemma sat_closed L : Closed (Sat L).
Proof.
  intros w1 w2 Ho (w' & H & Ho'). exists w'. split; [exact H|].
  exact (oeq_trans _ _ _ (oeq_sym _ _ Ho) Ho').
Qed.

(** [Sat L] is the least [oeq]-closed language containing [L]. *)
Theorem sat_least L M : Closed M -> sub L M -> sub (Sat L) M.
Proof. intros Hc Hs w (w' & H & Ho). exact (Hc w' w (oeq_sym _ _ Ho) (Hs w' H)). Qed.

Lemma sat_idem L : lequiv (Sat (Sat L)) (Sat L).
Proof. split; [apply sat_least; [apply sat_closed|intros w H; exact H]|apply sat_ext]. Qed.

(** Saturation changes neither projection. *)
Lemma proj_bo_sat L p : proj_bo (Sat L) p <-> proj_bo L p.
Proof.
  split; [|apply proj_bo_mono, sat_ext].
  intros (w & (w' & H & Eb & Ev) & E1 & E2). exists w'. split; [exact H|]. rewrite <- Eb, <- Ev. auto.
Qed.

Lemma proj_b_sat L x : proj_b (Sat L) x <-> proj_b L x.
Proof. rewrite !proj_b_bo. split; intros (v & H); exists v; apply proj_bo_sat; exact H. Qed.

(** Saturations are compared by their byte+observation projections. *)
Theorem sat_sub_iff L1 L2 :
  sub (Sat L1) (Sat L2) <-> forall p, proj_bo L1 p -> proj_bo L2 p.
Proof.
  split.
  - intros H p Hp. apply proj_bo_sat. apply (proj_bo_mono (Sat L1)); [exact H|]. apply proj_bo_sat, Hp.
  - intros H w (w1 & H1 & Ho).
    destruct (H (qw_bytes w1, qw_view w1)) as (w2 & H2 & E2 & V2); [exists w1; auto|].
    exists w2. split; [exact H2|]. destruct Ho as [Eb Ev]. split; cbn in E2, V2; congruence.
Qed.

Theorem sat_ok_ilp : sub (Sat qw_ok) (ILp fam_spec).
Proof. apply sat_least; [apply ilp_closed|apply ok_pers_spec]. Qed.

(** ** IL75: object-level strictness *)

Definition set_hx (h : nat -> bytes) (w : qwrite) : qwrite :=
  mkQw h (qw_m w) (qw_t w) (qw_fs w) (qw_fr w) (qw_body w).

(** A Content-Length write never calls its chunk-size writer. *)
Lemma qlen_hx_free w h : qw_fr w = QLen -> oeq w (set_hx h w).
Proof.
  destruct w as [hx m t fs fr body]. cbn. intros ->. split; reflexivity.
Qed.

Definition s_GET : bytes := [x47; x45; x54].
Definition w_good : qwrite := mkQw hex s_GET [x2f] [(s_host, [x61])] QLen [].
Definition w_bad : qwrite := set_hx (fun _ => []) w_good.

Lemma w_good_ok : qw_ok w_good.
Proof. split; [apply hex_hx_ok|]. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

Lemma w_bad_not_ok : ~ qw_ok w_bad.
Proof. intros [Hx _]. destruct (Hx 1) as [_ E]; [lia|]. discriminate E. Qed.

Theorem repr_strict :
  sub qw_ok (Sat qw_ok) /\ Sat qw_ok w_bad /\ ~ qw_ok w_bad /\
  (forall x, proj_b (Sat qw_ok) x <-> proj_b qw_ok x) /\
  (forall p, proj_bo (Sat qw_ok) p <-> proj_bo qw_ok p).
Proof.
  split; [apply sat_ext|]. split; [|split; [exact w_bad_not_ok|split; [apply proj_b_sat|apply proj_bo_sat]]].
  exists w_good. split; [exact w_good_ok|]. apply oeq_sym, qlen_hx_free. reflexivity.
Qed.

(** ** IL76: what a write actually uses of its chunk-size writer *)

(** Only the lengths of the non-empty chunks are written. *)
Definition hx_loc (hx : nat -> bytes) (fr : qfr) : Prop :=
  match fr with
  | QLen => True
  | QChunk cs _ =>
      Forall (fun d => d = [] \/ (matches chunk_size (hx (length d)) /\ hex_value (hx (length d)) = length d)) cs
  end.

Definition qw_ok_loc (w : qwrite) : Prop :=
  hx_loc (qw_hx w) (qw_fr w) /\ qser_ok (qw_m w) (qw_t w) (qw_fs w) = true /\
  qfr_ok (qw_fs w) (qw_fr w) (qw_body w).

Theorem ok_loc : sub qw_ok qw_ok_loc.
Proof.
  intros [hx m t fs fr body] (Hx & Hq & Hf). cbn in *. split; [|auto].
  destruct fr as [|cs tr]; [exact I|]. cbn. apply Forall_forall. intros d _.
  destruct d as [|b d]; [left; reflexivity|right]. apply Hx. cbn. lia.
Qed.

Definition used (cs : list bytes) (n : nat) : bool :=
  existsb (fun d => negb (is_nil d) && (length d =? n)) cs.

Definition patch (hx : nat -> bytes) (cs : list bytes) : nat -> bytes :=
  fun n => if used cs n then hx n else hex n.

Lemma patch_ok hx cs tr : hx_loc hx (QChunk cs tr) -> hx_ok (patch hx cs).
Proof.
  intros H n Hn. unfold patch. destruct (used cs n) eqn:E; [|apply hex_hx_ok; exact Hn].
  unfold used in E. apply existsb_exists in E as (d & Hd & E).
  apply andb_true_iff in E as [Hne E]. apply Nat.eqb_eq in E. subst n.
  cbn in H. rewrite Forall_forall in H. destruct (H d Hd) as [->|Hok]; [discriminate|exact Hok].
Qed.

(** The chunk bytes depend on [hx] only through the chunks themselves. *)
Lemma chunks_ext h1 h2 cs :
  (forall d, In d cs -> d <> [] -> h1 (length d) = h2 (length d)) ->
  flat_map (chunk1 h1) cs = flat_map (chunk1 h2) cs.
Proof.
  induction cs as [|d cs IH]; intros H; [reflexivity|]. cbn [flat_map]. f_equal.
  - destruct d as [|b d]; [reflexivity|]. unfold chunk1. rewrite (H (b :: d)); [reflexivity|left; reflexivity|discriminate].
  - apply IH. intros e He. apply H. right. exact He.
Qed.

Lemma patch_bytes hx cs tr : chunk_enc (patch hx cs) cs tr = chunk_enc hx cs tr.
Proof.
  unfold chunk_enc. f_equal. apply chunks_ext. intros [|b d] Hd Hne; [congruence|].
  unfold patch. replace (used cs (length (b :: d))) with true; [reflexivity|].
  symmetry. apply existsb_exists. exists (b :: d). split; [exact Hd|]. rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem loc_sat : sub qw_ok_loc (Sat qw_ok).
Proof.
  intros [hx m t fs fr body] (Hx & Hq & Hf). cbn in *. destruct fr as [|cs tr].
  - exists (mkQw hex m t fs QLen body). split; [split; [apply hex_hx_ok|auto]|split; reflexivity].
  - exists (mkQw (patch hx cs) m t fs (QChunk cs tr) body).
    split; [split; [exact (patch_ok hx cs tr Hx)|auto]|].
    split; [|reflexivity]. unfold qw_bytes, qser, qpayload. cbn. rewrite patch_bytes. reflexivity.
Qed.

(** Field segmentation: one field line whose value carries a CRLF and a
    second field line is a different write with the same bytes. *)
Definition w_two : qwrite := mkQw hex s_GET [x2f] [(s_host, [x61]); ([x78], [x62])] QLen [].
Definition w_split : qwrite := mkQw hex s_GET [x2f] [(s_host, [x61; CR; LF; x78; COLON; x62])] QLen [].

Theorem loc_strict : Sat qw_ok w_split /\ ~ qw_ok_loc w_split.
Proof.
  split.
  - exists w_two. split; [|split; reflexivity].
    split; [apply hex_hx_ok|]. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
  - intros (_ & Hq & _). vm_compute in Hq. discriminate Hq.
Qed.

(** ** IL77: the projection bridge *)

Theorem proj_bridge B (i : ix B) L1 L2 :
  sub L1 (ILp B) -> sub L2 (ILp B) ->
  (forall x, proj_b L1 x -> proj_b L2 x) <-> (forall p, proj_bo L1 p -> proj_bo L2 p).
Proof.
  intros H1 H2. split.
  - intros H [x v] (w1 & Hw1 & E1 & V1). cbn in E1, V1.
    destruct (H x) as (w2 & Hw2 & E2); [exists w1; auto|].
    exists w2. split; [exact Hw2|]. cbn. split; [exact E2|].
    rewrite <- V1. symmetry. apply (ilp_coherent B i); [exact (H1 _ Hw1)|exact (H2 _ Hw2)|congruence].
  - intros H x Hx. apply proj_b_bo. apply proj_b_bo in Hx as (v & Hv). exists v. apply H, Hv.
Qed.

(** For [L] inside [ILp B]: [Sat L] exhausts [ILp B] exactly when every
    persistent byte string is written by [L].  A byte-level question. *)
Theorem sat_ilp_iff B (i : ix B) L :
  sub L (ILp B) ->
  (lequiv (Sat L) (ILp B) <-> forall x, proj_b (ILp B) x -> proj_b L x).
Proof.
  intros HL. split.
  - intros [_ H] x Hx. apply proj_b_sat. exact (proj_b_mono _ _ x H Hx).
  - intros H. split; [apply sat_least; [apply ilp_closed|exact HL]|].
    intros w Hw. destruct (H (qw_bytes w)) as (w' & Hw' & E); [exists w; auto|].
    exists w'. split; [exact Hw'|]. split; [congruence|].
    apply (ilp_coherent B i); [exact Hw|exact (HL _ Hw')|congruence].
Qed.

(** ** Parsing facts used at IL78 and IL79 *)

Lemma head_det2 p x rl1 fs1 x1 rl2 fs2 x2 :
  Head p x rl1 fs1 x1 -> Head p x rl2 fs2 x2 -> rl1 = rl2 /\ fs_sim fs1 fs2 /\ x1 = x2.
Proof.
  intros H1 H2.
  destruct (head_loop_complete p _ _ _ _ H1 (S (length x))) as (f1 & E1 & S1); [lia|].
  destruct (head_loop_complete p _ _ _ _ H2 (S (length x))) as (f2 & E2 & S2); [lia|].
  rewrite E1 in E2. injection E2 as Er Ef Ex. subst.
  split; [reflexivity|]. split; [exact (fs_sim_trans _ _ _ S1 (fs_sim_sym _ _ S2))|reflexivity].
Qed.

Lemma head_canon m t fs z :
  matchb method_r m = true -> matchb request_target t = true -> forallb field_ok fs = true ->
  Head strict (m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field fs ++ CRLF_b ++ z)
       (m, t, (1, 1)) fs z.
Proof.
  intros Hm Ht Hfs. apply matchb_spec in Hm, Ht.
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  replace (m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field fs ++ CRLF_b ++ z)
    with ((m ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF :: (flat_map ser_field fs ++ CRLF_b ++ z))
    by (repeat (cbn [app]; repeat rewrite <- app_assoc); reflexivity).
  eapply H_start.
  - apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|].
    constructor; [reflexivity|]. apply Forall_app.
    split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|].
    constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
  - exact (RL_strict strict m t s_HTTP11 Hm Ht Hv).
  - exact (ser_fields_ok fs None [] true z eq_refl Hfs).
Qed.

Lemma host_ok_sim minor fs fs' : fs_sim fs fs' -> host_ok minor fs = host_ok minor fs'.
Proof.
  intros Hs. unfold host_ok. pose proof (field_values_sim s_host _ _ Hs) as V.
  rewrite <- (map_sq_length _ _ V), <- (map_sq_forallb _ _ _ (Cl_spfree _ nsp_host_value) V). reflexivity.
Qed.

Lemma fv_nil_sim nm fs fs' : fs_sim fs fs' -> field_values nm fs' = [] -> field_values nm fs = [].
Proof. intros Hs E. apply (map_sq_nil _ _ (field_values_sim nm _ _ Hs)). exact E. Qed.

Lemma chunked_shrink p x d tr x' : Chunked p x d tr x' -> length d + length x' < length x.
Proof.
  induction 1 as [x x1 zs ext tr x' E _ _ HF|x x1 hs ext d x2 data tr x' E _ _ _ _ Hx1 _ IH].
  - llen E. pose proof (Fields_length _ _ _ _ _ _ _ HF). cbn. lia.
  - llen E. subst x1. rewrite length_app in *. cbn in *. lia.
Qed.

Lemma fv_trim nm fs : forallb field_ok fs = true -> Forall (fun v => trim v = v) (field_values nm fs).
Proof.
  induction fs as [|[n v] fs IH]; intros H; [constructor|].
  cbn [forallb] in H. apply andb_true_iff in H as [Hf H].
  unfold field_values in *. cbn [filter]. destruct (bytes_eqb (lower (fst (n, v))) nm); cbn [map]; auto.
  constructor; [|auto]. unfold field_ok in Hf. cbn [fst snd] in Hf.
  apply andb_true_iff in Hf as [_ Ht]. apply bytes_eqb_eq in Ht. exact Ht.
Qed.

Lemma split_on_ne sep v : split_on sep v <> [].
Proof.
  destruct v as [|b v]; cbn; [discriminate|]. destruct (byte_eqb b sep); [discriminate|].
  destruct (split_on sep v); discriminate.
Qed.

Lemma split_on_one sep v u : split_on sep v = [u] -> u = v.
Proof.
  revert u. induction v as [|b v IH]; intros u H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (byte_eqb b sep).
    + injection H as _ H. exfalso. exact (split_on_ne _ _ H).
    + destruct (split_on sep v) as [|w ws] eqn:E; [exfalso; exact (split_on_ne _ _ E)|].
      injection H as <- ->. rewrite (IH w eq_refl). reflexivity.
Qed.

(** A Content-Length that the strict reader accepted, read back on the
    canonical (trimmed) field list. *)
Lemma cl_ok_of_length fs fs0 body n :
  forallb field_ok fs = true -> fs_sim fs fs0 ->
  cl_elems (field_values s_content_length fs0) <> [] ->
  Forall (matches content_length) (cl_elems (field_values s_content_length fs0)) ->
  Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length fs0)) ->
  (1 < length (cl_pieces (field_values s_content_length fs0)) -> cl_duplicates strict = true) ->
  length body = n -> cl_ok fs body = true.
Proof.
  intros Hok Hs Hne Hm Hd Hdup Hn.
  pose proof (field_values_sim s_content_length _ _ Hs) as HV.
  pose proof (fv_trim s_content_length fs Hok) as Ht.
  unfold cl_ok. remember (field_values s_content_length fs) as V eqn:EV.
  remember (field_values s_content_length fs0) as V0 eqn:EV0.
  assert (Hp : map sq (cl_pieces V) = map sq (cl_pieces V0)) by (rewrite <- !cl_pieces_sq, HV; reflexivity).
  assert (Hl0 : length (cl_pieces V0) <= 1).
  { destruct (Nat.lt_ge_cases 1 (length (cl_pieces V0))) as [H|H]; [|exact H].
    specialize (Hdup H). discriminate Hdup. }
  pose proof (map_sq_length _ _ Hp) as Hl. unfold cl_elems in Hne, Hm, Hd.
  destruct V as [|v [|v' V']].
  - exfalso. destruct (cl_pieces V0); [apply Hne; reflexivity|cbn in Hl; discriminate Hl].
  - assert (Hv : cl_pieces [v] = [v]).
    { assert (Hsl : length (cl_pieces [v]) <= 1) by lia.
      unfold cl_pieces in Hsl |- *. cbn [flat_map] in Hsl |- *. rewrite app_nil_r in Hsl |- *.
      rewrite length_map in Hsl.
      destruct (split_on COMMA v) as [|u [|u' us]] eqn:Es; cbn in Hsl; [exfalso; exact (split_on_ne _ _ Es)| |lia].
      apply split_on_one in Es. subst u. inversion Ht as [|? ? Htv]; subst. cbn. rewrite Htv. reflexivity. }
    rewrite Hv in Hp. destruct (cl_pieces V0) as [|e0 [|e1 es]]; cbn in Hp; try discriminate Hp.
    injection Hp as Hsq. cbn [filter] in Hne, Hm, Hd. destruct (negb (is_nil e0)) eqn:Ee; [|congruence].
    inversion Hm as [|? ? Hm0]; subst. inversion Hd as [|? ? Hd0]; subst.
    assert (Hnsp : ~ In SP e0) by (apply nsp_not_In; exact (alpha_ok_sound _ _ _ nsp_content_length Hm0)).
    try (assert (Ev : v = e0) by exact (sq_eq_nosp e0 e0 v Hnsp (eq_sym Hsq) eq_refl); subst v).
    apply andb_true_iff. split; [apply matchb_spec; exact Hm0|apply Nat.eqb_eq; exact Hd0].
  - exfalso. rewrite <- Hl in Hl0. clear Hl. rename Hl0 into Hl.
    unfold cl_pieces in Hl. cbn [flat_map] in Hl. rewrite !length_map, !length_app in Hl.
    pose proof (split_on_ne COMMA v) as N1. pose proof (split_on_ne COMMA v') as N2.
    destruct (split_on COMMA v); [congruence|]. destruct (split_on COMMA v'); [congruence|].
    cbn in Hl. lia.
Qed.

(** The canonical head: request-line components in their grammars,
    fields valid and trimmed, not CONNECT. *)
Definition CanonHead (w : qwrite) : Prop :=
  matchb method_r (qw_m w) = true /\ matchb request_target (qw_t w) = true /\
  forallb field_ok (qw_fs w) = true /\ bytes_eqb (qw_m w) s_CONNECT = false.

(** What a persistent canonical-head write tells about itself: the
    semantic head conditions, and a strict body reading of its payload. *)
Lemma ilp_head w : CanonHead w -> ILp fam_spec w ->
  target_ok strict (qw_m w) (qw_t w) = true /\ host_ok 1 (qw_fs w) = true /\
  exists fs0 tr0 forced, fs_sim (qw_fs w) fs0 /\
    Body strict 1 fs0 (qpayload (qw_hx w) (qw_fr w) (qw_body w)) (qw_body w) tr0 [] forced.
Proof.
  destruct w as [hx m t fs fr body]. unfold CanonHead. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  intros (Hm & Ht & Hfs & Hc) H.
  apply ilp_spec_char in H. unfold be_spec, qw_bytes in H. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in H.
  destruct (spec strict (qser hx m t fs fr body)) as [r rest c| |] eqn:E; try discriminate H.
  injection H as Em Et Eb Er. subst rest. apply spec_accept in E.
  pose proof (head_canon m t fs (qpayload hx fr body) Hm Ht Hfs) as Hh2. unfold qser in E.
  inversion E as [x0 m0 t0 maj minor fs0 x1 body0 tr0 x' forced close Hh Hmaj Htg Hho Hcn Hrb Hcl Ex Er Ex' Ec].
  subst r. cbn in Em, Et, Eb. subst m0 t0 body0.
  destruct (head_det2 _ _ _ _ _ _ _ _ Hh Hh2) as (Erl & Hs & Ex1). injection Erl as -> ->. subst x1.
  split; [exact Htg|]. split; [rewrite (host_ok_sim 1 fs fs0 (fs_sim_sym _ _ Hs)); exact Hho|].
  exists fs0, tr0, forced. split; [exact (fs_sim_sym _ _ Hs)|].
  unfold ReqBody in Hrb. rewrite Hc in Hrb. exact Hrb.
Qed.

(** ** IL78: the canonical Content-Length fragment

    Premises, and what each is for:
    - [qw_fr w = QLen]: the payload is the body verbatim, and the
      chunk-size writer is never called (so no condition on [qw_hx]);
    - [matchb method_r], [matchb request_target]: the request line splits
      at the writer's SPs, so the strict reader's method and target are
      the write's;
    - [forallb field_ok]: the field lines are the write's fields (up to SP
      runs), and values are trimmed — dropping it admits [w_ows];
    - not CONNECT: the payload is content, not tunnel data — dropping it
      admits [w_conn].

    Derived, not assumed: the chunk-size writer, [target_ok], [host_ok],
    the absence of Transfer-Encoding, and Content-Length agreement. *)

Definition QLenFrag (w : qwrite) : Prop := qw_fr w = QLen /\ CanonHead w.

Definition len_ok (w : qwrite) : Prop :=
  target_ok strict (qw_m w) (qw_t w) = true /\ host_ok 1 (qw_fs w) = true /\
  field_values s_transfer_encoding (qw_fs w) = [] /\ cl_ok (qw_fs w) (qw_body w) = true.

Lemma len_ok_hex w : QLenFrag w -> len_ok w -> qw_ok (set_hx hex w).
Proof.
  intros (Hq & Hm & Ht & Hfs & Hc) (Htg & Hho & Hte & Hcl).
  split; [apply hex_hx_ok|]. cbn. split.
  - unfold qser_ok. rewrite Hm, Ht, Htg, Hfs, Hho, Hc. reflexivity.
  - rewrite Hq. split; assumption.
Qed.

Lemma ilp_len_ok w : QLenFrag w -> ILp fam_spec w -> len_ok w.
Proof.
  intros [Hq Hh] H. pose proof Hh as (_ & _ & Hfs & _).
  destruct (ilp_head w Hh H) as (Htg & Hho & fs0 & tr0 & forced & Hs & Hb).
  split; [exact Htg|]. split; [exact Hho|]. rewrite Hq in Hb. cbn [qpayload] in Hb.
  inversion Hb; subst.
  - exfalso. match goal with HC : Chunked _ _ _ _ _ |- _ => pose proof (chunked_shrink _ _ _ _ _ HC) end.
    cbn in *. lia.
  - split; [eapply fv_nil_sim; eauto|]. eapply cl_ok_of_length; eauto.
  - split; [eapply fv_nil_sim; eauto|]. unfold cl_ok.
    erewrite (fv_nil_sim s_content_length); [reflexivity|eauto|eauto].
Qed.

Theorem qlen_char w : QLenFrag w ->
  (ILp fam_spec w <-> len_ok w) /\ (ILp fam_spec w <-> Sat qw_ok w) /\
  (ILp fam_spec w <-> qw_ok (set_hx hex w)).
Proof.
  intros Hf.
  assert (A : len_ok w -> qw_ok (set_hx hex w)) by exact (len_ok_hex w Hf).
  assert (B : qw_ok (set_hx hex w) -> Sat qw_ok w)
    by (intros H; exists (set_hx hex w); split; [exact H|apply qlen_hx_free, (proj1 Hf)]).
  assert (C : ILp fam_spec w -> len_ok w) by exact (ilp_len_ok w Hf).
  pose proof (sat_ok_ilp w) as D. tauto.
Qed.

(** ** IL79: the canonical chunked fragment

    Premises, and what each is for:
    - [qw_fr w = QChunk cs tr], [forallb field_ok tr]: the payload is the
      chunk encoding of [cs] with trailers [tr];
    - [CanonHead w]: as at IL78;
    - [hx_loc]: the chunk sizes the write uses are valid (IL76 — only those
      lengths; other values of [qw_hx] are free);
    - canonical framing fields, Transfer-Encoding exactly [chunked] and no
      Content-Length — dropping the first admits [w_tec].

    Derived, not assumed: [target_ok], [host_ok], and that the body is
    the concatenation of the chunks. *)

Definition ChunkFrag (w : qwrite) (cs : list bytes) (tr : list field) : Prop :=
  qw_fr w = QChunk cs tr /\ CanonHead w /\ forallb field_ok tr = true /\
  hx_loc (qw_hx w) (qw_fr w) /\
  field_values s_transfer_encoding (qw_fs w) = [s_chunked] /\
  field_values s_content_length (qw_fs w) = [].

Definition chunk_ok (w : qwrite) (cs : list bytes) : Prop :=
  target_ok strict (qw_m w) (qw_t w) = true /\ host_ok 1 (qw_fs w) = true /\ concat cs = qw_body w.

Lemma chunk_ok_loc w cs tr b : ChunkFrag w cs tr ->
  target_ok strict (qw_m w) (qw_t w) = true -> host_ok 1 (qw_fs w) = true -> concat cs = b ->
  qw_ok_loc (mkQw (qw_hx w) (qw_m w) (qw_t w) (qw_fs w) (qw_fr w) b).
Proof.
  intros (Hq & (Hm & Ht & Hfs & Hc) & Htr & Hx & Hte & Hcl) Htg Hho Hb.
  unfold qw_ok_loc. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  split; [exact Hx|]. split.
  - unfold qser_ok. rewrite Hm, Ht, Htg, Hfs, Hho, Hc. reflexivity.
  - rewrite Hq. cbn [qfr_ok]. auto.
Qed.

Theorem chunk_char w cs tr : ChunkFrag w cs tr ->
  (ILp fam_spec w <-> chunk_ok w cs) /\ (ILp fam_spec w <-> Sat qw_ok w) /\ (ILp fam_spec w <-> qw_ok_loc w).
Proof.
  intros Hf. pose proof Hf as (Hq & Hh & Htr & Hx & Hte & Hcl).
  assert (A : chunk_ok w cs -> qw_ok_loc w).
  { intros (Htg & Hho & Hb). pose proof (chunk_ok_loc w cs tr _ Hf Htg Hho Hb) as H.
    destruct w; exact H. }
  assert (C : ILp fam_spec w -> chunk_ok w cs).
  { intros H. destruct (ilp_head w Hh H) as (Htg & Hho & _).
    split; [exact Htg|]. split; [exact Hho|].
    set (w2 := mkQw (qw_hx w) (qw_m w) (qw_t w) (qw_fs w) (qw_fr w) (concat cs)).
    assert (H2 : ILp fam_spec w2) by exact (sat_ok_ilp _ (loc_sat _ (chunk_ok_loc w cs tr _ Hf Htg Hho eq_refl))).
    assert (Eb : qw_bytes w2 = qw_bytes w) by (unfold w2, qw_bytes; cbn; rewrite Hq; reflexivity).
    pose proof (ilp_coherent fam_spec strict w2 w H2 H Eb) as V.
    unfold qw_view in V. cbn in V. injection V as Vb. exact Vb. }
  pose proof (loc_sat w) as B. pose proof (sat_ok_ilp w) as D. tauto.
Qed.

(** ** Byte-level strictness: persistent writes no [qw_ok] write produces *)

(** What the strict reader reads off the bytes of a [qw_ok] write. *)
Lemma ok_read w r0 c0 : qw_ok w -> spec strict (qw_bytes w) = OAccept r0 [] c0 ->
  req_method r0 = qw_m w /\ req_target r0 = qw_t w /\ fs_sim (qw_fs w) (req_fields r0) /\
  req_body r0 = qw_body w.
Proof.
  destruct w as [hx m t fs fr body]. intros (Hx & Hq & Hf) E. cbn in *.
  pose proof (qser_roundtrip hx m t fs fr body [] Hx Hq Hf) as R. rewrite app_nil_r in R.
  apply spec_accept in E. destruct (req_unique _ _ _ _ _ _ _ _ _ R E) as ((Hm & Ht & _ & Hs & Hb & _) & _).
  cbn in Hm, Ht, Hs, Hb. auto.
Qed.

(** OWS before a field value: RFC-legal, read by every profile, never
    written by [field_ok]. *)
Definition w_ows : qwrite := mkQw hex s_GET [x2f] [(s_host, [SP; x61])] QLen [].

Definition r_ows : request := mkRequest s_GET [x2f] (1, 1) [(s_host, [x61])] [] [].

Lemma w_ows_ilp : ILp fam_spec w_ows.
Proof. apply ilp_dec_ok. vm_compute. reflexivity. Qed.

Lemma spec_ows : spec strict (qw_bytes w_ows) = OAccept r_ows [] false.
Proof. vm_compute. reflexivity. Qed.

Theorem ows_not_sat : ~ Sat qw_ok w_ows.
Proof.
  intros (w' & Hok & Hb & _). pose proof spec_ows as E. rewrite Hb in E.
  destruct (ok_read w' _ _ Hok E) as (Hm & Ht & Hs & Hbd).
  destruct w' as [hx m t fs fr body]. destruct Hok as (_ & _ & Hf). cbn in *. subst m t body.
  inversion Hs as [|[n v] f1 fs1 l1 [Hn Hv] Hnil]; subst. inversion Hnil; subst. cbn in Hn, Hv. subst n.
  assert (Hn : ~ In SP [x61]) by (cbn; intuition discriminate).
  assert (Ev : v = [x61]) by exact (sq_eq_nosp [x61] [x61] v Hn (eq_sym Hv) eq_refl).
  subst v. destruct fr as [|cs tr].
  - vm_compute in Hb. discriminate Hb.
  - destruct Hf as (Hte & _). vm_compute in Hte. discriminate Hte.
Qed.

(** CONNECT with no content: persistent for every profile, excluded by
    [qser_ok]. *)
Definition w_conn : qwrite := mkQw hex s_CONNECT [x61; COLON; x31] [(s_host, [x61; COLON; x31])] QLen [].

Definition r_conn : request :=
  mkRequest s_CONNECT [x61; COLON; x31] (1, 1) [(s_host, [x61; COLON; x31])] [] [].

Lemma w_conn_ilp : ILp fam_spec w_conn.
Proof. apply ilp_dec_ok. vm_compute. reflexivity. Qed.

Lemma spec_conn : spec strict (qw_bytes w_conn) = OAccept r_conn [] false.
Proof. vm_compute. reflexivity. Qed.

Theorem conn_not_sat : ~ Sat qw_ok w_conn.
Proof.
  intros (w' & Hok & Hb & _). pose proof spec_conn as E. rewrite Hb in E.
  destruct (ok_read w' _ _ Hok E) as (Hm & _).
  destruct w' as [hx m t fs fr body]. destruct Hok as (_ & Hq & _). cbn in *. subst m.
  unfold qser_ok in Hq. rewrite andb_true_iff in Hq. destruct Hq as [_ Hq]. vm_compute in Hq. discriminate Hq.
Qed.

(** Transfer-Encoding "CHUNKED": coding names are case-insensitive for
    every profile, [qfr_ok] asks for the lower-case value. *)
Definition s_CHUNKED : bytes := [x43; x48; x55; x4e; x4b; x45; x44].
Definition s_POST : bytes := [x50; x4f; x53; x54].

Definition w_tec : qwrite :=
  mkQw hex s_POST [x2f] [(s_host, [x61]); (s_transfer_encoding, s_CHUNKED)] (QChunk [[x58]] []) [x58].

Definition r_tec : request :=
  mkRequest s_POST [x2f] (1, 1) [(s_host, [x61]); (s_transfer_encoding, s_CHUNKED)] [x58] [].

Lemma w_tec_ilp : ILp fam_spec w_tec.
Proof. apply ilp_dec_ok. vm_compute. reflexivity. Qed.

Lemma spec_tec : spec strict (qw_bytes w_tec) = OAccept r_tec [] false.
Proof. vm_compute. reflexivity. Qed.

Theorem tec_not_sat : ~ Sat qw_ok w_tec.
Proof.
  intros (w' & Hok & Hb & _). pose proof spec_tec as E. rewrite Hb in E.
  destruct (ok_read w' _ _ Hok E) as (_ & _ & Hs & _).
  destruct w' as [hx m t fs fr body]. destruct Hok as (_ & _ & Hf). cbn in *.
  inversion Hs as [|[n1 v1] f1 fs1 l1 [Hn1 Hv1] Hs2]; subst.
  inversion Hs2 as [|[n2 v2] f2 fs2 l2 [Hn2 Hv2] Hnil]; subst. inversion Hnil; subst.
  cbn in Hn1, Hv1, Hn2, Hv2. subst n1 n2.
  assert (Ev : v2 = s_CHUNKED).
  { apply (sq_eq_nosp s_CHUNKED s_CHUNKED v2); [|exact (eq_sym Hv2)|reflexivity].
    cbn. intuition discriminate. }
  subst v2. destruct fr as [|cs tr].
  - destruct Hf as (Hte & _). vm_compute in Hte. discriminate Hte.
  - destruct Hf as (Hte & _). vm_compute in Hte. discriminate Hte.
Qed.

(** A chunk extension written by the chunk-size writer: persistent for
    every profile; the writer is not [hx_ok] and not [hx_loc].  Whether
    another [qw_ok] write has the same bytes is not settled here. *)
Definition w_ext : qwrite :=
  mkQw (fun _ => [x31; x3b; x61]) s_POST [x2f] [(s_host, [x61]); (s_transfer_encoding, s_chunked)]
       (QChunk [[x58]] []) [x58].

Lemma w_ext_ilp : ILp fam_spec w_ext /\ ~ qw_ok_loc w_ext.
Proof.
  split; [apply ilp_dec_ok; vm_compute; reflexivity|].
  intros (Hx & _). cbn in Hx. inversion Hx as [|? ? [E|[_ E]] _]; [discriminate E|discriminate E].
Qed.

Theorem sat_ok_strict :
  ILp fam_spec w_ows /\ ~ Sat qw_ok w_ows /\
  ILp fam_spec w_conn /\ ~ Sat qw_ok w_conn /\
  ILp fam_spec w_tec /\ ~ Sat qw_ok w_tec /\
  ~ (forall x, proj_b (ILp fam_spec) x -> proj_b qw_ok x).
Proof.
  repeat split; try exact w_ows_ilp; try exact w_conn_ilp; try exact w_tec_ilp;
    try exact ows_not_sat; try exact conn_not_sat; try exact tec_not_sat.
  intros H. apply ows_not_sat.
  apply (proj2 (proj2 (sat_ilp_iff fam_spec strict qw_ok ok_pers_spec) H)). exact w_ows_ilp.
Qed.

(** Each witness violates exactly one fragment premise: the others hold. *)
Theorem gap_premises :
  (qw_fr w_ows = QLen /\ matchb method_r (qw_m w_ows) = true /\ matchb request_target (qw_t w_ows) = true /\
   forallb field_ok (qw_fs w_ows) = false /\ bytes_eqb (qw_m w_ows) s_CONNECT = false) /\
  (qw_fr w_conn = QLen /\ matchb method_r (qw_m w_conn) = true /\ matchb request_target (qw_t w_conn) = true /\
   forallb field_ok (qw_fs w_conn) = true /\ bytes_eqb (qw_m w_conn) s_CONNECT = true) /\
  (CanonHead w_tec /\ hx_loc (qw_hx w_tec) (qw_fr w_tec) /\
   field_values s_transfer_encoding (qw_fs w_tec) <> [s_chunked] /\
   field_values s_content_length (qw_fs w_tec) = []) /\
  (CanonHead w_ext /\ ~ hx_loc (qw_hx w_ext) (qw_fr w_ext) /\
   field_values s_transfer_encoding (qw_fs w_ext) = [s_chunked] /\
   field_values s_content_length (qw_fs w_ext) = []).
Proof.
  split; [vm_compute; repeat split; reflexivity|].
  split; [vm_compute; repeat split; reflexivity|].
  split.
  - split; [unfold CanonHead; vm_compute; repeat split; reflexivity|].
    split; [cbn; constructor; [right; split; [apply matchb_spec|]; vm_compute; reflexivity|constructor]|].
    split; [vm_compute; discriminate|vm_compute; reflexivity].
  - split; [unfold CanonHead; vm_compute; repeat split; reflexivity|].
    split; [|split; vm_compute; reflexivity].
    intros Hx. cbn in Hx. inversion Hx as [|? ? [E|[_ E]] _]; [discriminate E|discriminate E].
Qed.

(** ** IL80: the sender specification against the persistent IL *)

Theorem sender_il_char :
  (* object level: qw_ok is strict inside its saturation ... *)
  (sub qw_ok (Sat qw_ok) /\ Sat qw_ok w_bad /\ ~ qw_ok w_bad) /\
  (sub qw_ok qw_ok_loc /\ sub qw_ok_loc (Sat qw_ok) /\ Sat qw_ok w_split /\ ~ qw_ok_loc w_split) /\
  (* ... with the same bytes and observations *)
  (forall p, proj_bo (Sat qw_ok) p <-> proj_bo qw_ok p) /\
  (* byte level: the saturation is persistent, strictly *)
  sub (Sat qw_ok) (ILp fam_spec) /\
  (lequiv (Sat qw_ok) (ILp fam_spec) <-> forall x, proj_b (ILp fam_spec) x -> proj_b qw_ok x) /\
  ~ lequiv (Sat qw_ok) (ILp fam_spec) /\
  (* on the canonical fragments: exact *)
  (forall w, QLenFrag w -> (ILp fam_spec w <-> Sat qw_ok w)) /\
  (forall w cs tr, ChunkFrag w cs tr -> (ILp fam_spec w <-> Sat qw_ok w)).
Proof.
  destruct repr_strict as (H1 & H2 & H3 & _ & H5).
  split; [auto|]. split; [split; [exact ok_loc|split; [exact loc_sat|exact loc_strict]]|].
  split; [exact H5|]. split; [exact sat_ok_ilp|].
  split; [exact (sat_ilp_iff fam_spec strict qw_ok ok_pers_spec)|].
  split; [intros [_ H]; exact (ows_not_sat (H w_ows w_ows_ilp))|].
  split; [intros w Hw; exact (proj1 (proj2 (qlen_char w Hw)))|].
  intros w cs tr Hw. exact (proj1 (proj2 (chunk_char w cs tr Hw))).
Qed.
