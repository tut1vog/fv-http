(** * IL-IV-D3: deciding representability, and the persistent language
    online (IL121–IL130)

    [ILSyntax.Repr x v] says some [qwrite] has bytes [x] and observation
    [v].  A [qwrite] carries a function [qw_hx : nat -> bytes], so the
    writes cannot be enumerated.  Here:

    - IL121 (audit): the infinite or unbounded parts of a [qwrite] are
      [qw_hx] (used only at the lengths of non-empty chunks: [chunk1]
      writes nothing for an empty chunk), the list of header fields, the
      list of chunks and the trailer list.  No condition ([hx_ok],
      [qser_ok], [qfr_ok]) is imposed by [Repr].
    - IL122: [frep], a finite representation: at most one header field,
      at most one chunk with its size line, at most one trailer field;
      [fr_write] turns it into a [qwrite].
    - IL123 [frepr_repr]: soundness.
    - IL124 [repr_frepr]: completeness: field lists collapse into one field
      ([fields_collapse]), chunk lists into one chunk ([chunks_collapse]),
      with the same bytes.  So [Repr <-> FRepr] ([repr_iff_frepr]).
    - IL125 [frep_bound]: the components of a representation are no
      longer than the bytes.
    - IL126 [repr_b_spec], [repr_dec]: a decision procedure by search over
      the splits of the input (exhaustive, not efficient).
    - IL127 [ilp_tbl_exact]: an exact table for [ILp fam_spec].
    - IL128 [ilp_online], [ilp_online_not_finite].
    - IL129 [x_inc_repr]: the open case of IL-IV-C1/C2 is representable,
      so the size class has a persistent witness outside the sender
      language ([x_inc_ilp_gap]); every class except the version class
      is reached by [ILp fam_spec] ([repr_classes]).
    - IL130 [repr_closure]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Spec Exec Grammar Main Sound Dead SpRun Complete H1Ser FwdSer ReqFwd
  ILCore ILCode ILOnline ILFinite ILResidual ILByte ILProfile ILSender ILSyntax ILRecv ILDecode ILResource.
Import ListNotations.

(** ** IL122: finite representations *)

Definition rl (m t : bytes) : bytes := m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b.

Definition opt_list {A} (o : option A) : list A := match o with None => [] | Some a => [a] end.
Definition opt_fields (fo : option field) : bytes := match fo with None => [] | Some f => ser_field f end.
Definition chunks_of (ch : option (bytes * bytes)) : bytes :=
  match ch with None => [] | Some (h, d) => chunk1 (fun _ => h) d end.

Inductive fpay := FLen | FChunk (ch : option (bytes * bytes)) (tr : option field).

(** Method, target, at most one header field, the payload form, and the
    observed body. *)
Record frep := mkFR { fr_m : bytes; fr_t : bytes; fr_fd : option field; fr_p : fpay; fr_b : bytes }.

Definition fr_hx (p : fpay) : nat -> bytes :=
  match p with FChunk (Some (h, _)) _ => fun _ => h | _ => fun _ => [] end.
Definition fr_fr (p : fpay) : qfr :=
  match p with
  | FLen => QLen
  | FChunk ch tr => QChunk (match ch with Some (_, d) => [d] | None => [] end) (opt_list tr)
  end.

Definition fr_write (F : frep) : qwrite :=
  mkQw (fr_hx (fr_p F)) (fr_m F) (fr_t F) (opt_list (fr_fd F)) (fr_fr (fr_p F)) (fr_b F).

Definition FRepr (x : bytes) (v : obs) : Prop := exists F, qw_bytes (fr_write F) = x /\ qw_view (fr_write F) = v.

Definition pay_of (p : fpay) (b : bytes) : bytes :=
  match p with
  | FLen => b
  | FChunk ch tr => chunks_of ch ++ x30 :: CRLF_b ++ opt_fields tr ++ CRLF_b
  end.

Lemma opt_fields_ok fo : flat_map ser_field (opt_list fo) = opt_fields fo.
Proof. destruct fo; cbn; [apply app_nil_r|reflexivity]. Qed.

Lemma qw_bytes_split w :
  qw_bytes w = rl (qw_m w) (qw_t w) ++ flat_map ser_field (qw_fs w) ++ CRLF_b ++ qpayload (qw_hx w) (qw_fr w) (qw_body w).
Proof. destruct w. unfold qw_bytes, qser, rl. cbn. rewrite <- ?app_assoc. cbn [app]. rewrite <- ?app_assoc. reflexivity. Qed.

Lemma fr_bytes F : qw_bytes (fr_write F) = rl (fr_m F) (fr_t F) ++ opt_fields (fr_fd F) ++ CRLF_b ++ pay_of (fr_p F) (fr_b F).
Proof.
  rewrite qw_bytes_split. unfold fr_write. cbn [qw_m qw_t qw_fs qw_hx qw_fr qw_body]. rewrite opt_fields_ok.
  do 3 f_equal. destruct (fr_p F) as [|[[h d]|] tr]; cbn [qpayload fr_fr fr_hx pay_of chunk_enc chunks_of]; [reflexivity| |];
    rewrite ?opt_fields_ok; cbn [flat_map opt_list opt_fields]; rewrite ?app_nil_r; unfold chunk_enc; rewrite ?opt_fields_ok; cbn [flat_map app]; rewrite ?app_nil_r; reflexivity.
Qed.

Lemma fr_view F : qw_view (fr_write F) = (fr_m F, fr_t F, fr_b F).
Proof. reflexivity. Qed.

(** ** IL123: soundness *)

Theorem frepr_repr x v : FRepr x v -> Repr x v.
Proof. intros (F & E & V). exists (fr_write F). auto. Qed.

(** ** IL124: completeness *)

Lemma fields_nonempty_crlf fs : fs <> [] -> exists s, flat_map ser_field fs = s ++ CRLF_b.
Proof.
  induction fs as [|[n r] fs IH]; intros H; [congruence|].
  change (flat_map ser_field ((n, r) :: fs)) with (ser_field (n, r) ++ flat_map ser_field fs).
  destruct fs as [|f fs'].
  - exists (n ++ COLON :: r). cbn [flat_map]. rewrite app_nil_r. unfold ser_field. cbn [fst snd].
    rewrite <- app_assoc. reflexivity.
  - destruct (IH ltac:(discriminate)) as (s & Es). rewrite Es.
    exists (n ++ COLON :: r ++ CRLF_b ++ s). unfold ser_field. cbn [fst snd]. rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity.
Qed.

Theorem fields_collapse fs : exists fo, flat_map ser_field fs = opt_fields fo.
Proof.
  destruct fs as [|[n r] fs]; [exists None; reflexivity|].
  destruct fs as [|f fs'].
  - exists (Some (n, r)). cbn. apply app_nil_r.
  - destruct (fields_nonempty_crlf (f :: fs') ltac:(discriminate)) as (s & Es).
    exists (Some (n, r ++ CRLF_b ++ s)).
    change (flat_map ser_field ((n, r) :: f :: fs')) with (ser_field (n, r) ++ flat_map ser_field (f :: fs')). rewrite Es. unfold opt_fields, ser_field. cbn [fst snd].
    rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity.
Qed.

Theorem chunks_collapse hx cs : exists ch, flat_map (chunk1 hx) cs = chunks_of ch.
Proof.
  induction cs as [|c cs (ch & IH)]; [exists None; reflexivity|]. cbn [flat_map]. rewrite IH.
  destruct c as [|a c']; [exists ch; reflexivity|].
  destruct ch as [[h d]|].
  - destruct d as [|e d'].
    + exists (Some (hx (length (a :: c')), a :: c')). cbn [chunks_of chunk1]. rewrite app_nil_r. reflexivity.
    + exists (Some (hx (length (a :: c')) ++ CRLF_b ++ (a :: c') ++ CRLF_b ++ h, e :: d')).
      cbn [chunks_of chunk1]. rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity.
  - exists (Some (hx (length (a :: c')), a :: c')). cbn [chunks_of chunk1]. rewrite app_nil_r. reflexivity.
Qed.

Theorem repr_frepr x v : Repr x v -> FRepr x v.
Proof.
  intros (w & Ex & Ev). destruct (fields_collapse (qw_fs w)) as (fo & Ef).
  destruct w as [hx m t fs fr b]. cbn [qw_fs] in Ef.
  destruct fr as [|cs tr].
  - exists (mkFR m t fo FLen b). rewrite fr_bytes, fr_view. split; [|exact Ev].
    rewrite <- Ex, qw_bytes_split. cbn [qw_m qw_t qw_fs qw_hx qw_fr qw_body fr_m fr_t fr_fd fr_p fr_b pay_of qpayload].
    rewrite Ef. reflexivity.
  - destruct (chunks_collapse hx cs) as (ch & Ec). destruct (fields_collapse tr) as (to & Et).
    exists (mkFR m t fo (FChunk ch to) b). rewrite fr_bytes, fr_view. split; [|exact Ev].
    rewrite <- Ex, qw_bytes_split. cbn [qw_m qw_t qw_fs qw_hx qw_fr qw_body fr_m fr_t fr_fd fr_p fr_b pay_of qpayload chunk_enc].
    unfold chunk_enc. rewrite Ef, Ec, Et. reflexivity.
Qed.

Theorem repr_iff_frepr x v : Repr x v <-> FRepr x v.
Proof. split; [apply repr_frepr|apply frepr_repr]. Qed.

(** ** IL125: bounds *)

Definition opt_size (fo : option field) : nat := match fo with None => 0 | Some (n, r) => length n + length r end.

(** Everything in a representation except the observed body. *)
Definition fr_size (F : frep) : nat :=
  length (fr_m F) + length (fr_t F) + opt_size (fr_fd F) +
  match fr_p F with
  | FLen => 0
  | FChunk ch tr => match ch with Some (h, d) => if is_nil d then 0 else length h + length d | None => 0 end + opt_size tr
  end.

Lemma opt_size_le fo : opt_size fo <= length (opt_fields fo).
Proof. destruct fo as [[n r]|]; cbn; [|lia]. unfold ser_field. cbn. rewrite !length_app. cbn [length]. rewrite length_app. cbn [length]. lia. Qed.

Theorem frep_bound F : fr_size F <= length (qw_bytes (fr_write F)).
Proof.
  rewrite fr_bytes. unfold fr_size, rl. rewrite !length_app. cbn [length]. rewrite !length_app.
  pose proof (opt_size_le (fr_fd F)) as H1.
  destruct (fr_p F) as [|ch tr]; cbn [pay_of]; [lia|]. rewrite !length_app. cbn [length]. rewrite length_app.
  pose proof (opt_size_le tr) as H2.
  destruct ch as [[h d]|]; cbn [chunks_of chunk1]; [|cbn [length]; rewrite ?length_app; cbn [length]; rewrite ?length_app; lia].
  destruct d as [|e d']; cbn [is_nil chunk1]; [cbn [length]; rewrite ?length_app; cbn [length]; rewrite ?length_app; lia|]. rewrite ?length_app; cbn [length]; rewrite ?length_app; cbn [length]; rewrite ?length_app; lia.
Qed.

(** Hence: a representable pair has a representation of size at most the
    length of its bytes. *)
Corollary repr_bounded x v : Repr x v -> exists F, qw_bytes (fr_write F) = x /\ qw_view (fr_write F) = v /\ fr_size F <= length x.
Proof.
  intros H. apply repr_frepr in H as (F & E & V). exists F. split; [exact E|]. split; [exact V|]. rewrite <- E. apply frep_bound.
Qed.

(** ** IL126: deciding representability *)

Fixpoint splits (l : bytes) : list (bytes * bytes) :=
  match l with
  | [] => [([], [])]
  | a :: l' => ([], l) :: map (fun p => (a :: fst p, snd p)) (splits l')
  end.

Lemma splits_spec l a b : In (a, b) (splits l) <-> a ++ b = l.
Proof.
  revert a b. induction l as [|c l IH]; intros a b; cbn.
  - split; [intros [E|[]]; injection E as <- <-; reflexivity|].
    intros E. apply app_eq_nil in E as [-> ->]. left. reflexivity.
  - split.
    + intros [E|H]; [injection E as <- <-; reflexivity|].
      apply in_map_iff in H as ([a' b'] & E & H). cbn in E. injection E as <- <-. apply IH in H. cbn. congruence.
    + intros E. destruct a as [|a0 a]; [left; cbn in E; subst; reflexivity|]. right.
      cbn in E. injection E as -> E. apply in_map_iff. exists (a, b). split; [reflexivity|]. apply IH, E.
Qed.

Lemma ex_split (P : bytes -> bytes -> bool) l :
  existsb (fun p => P (fst p) (snd p)) (splits l) = true <-> exists a b, a ++ b = l /\ P a b = true.
Proof.
  rewrite existsb_exists. split.
  - intros ([a b] & H & E). apply splits_spec in H. exists a, b. auto.
  - intros (a & b & E & H). exists (a, b). split; [apply splits_spec, E|exact H].
Qed.

Definition crlf_rest (k : bytes -> bool) (u : bytes) : bool :=
  match u with c1 :: c2 :: r => byte_eqb c1 CR && byte_eqb c2 LF && k r | _ => false end.

Lemma crlf_rest_spec k u : crlf_rest k u = true <-> exists r, u = CRLF_b ++ r /\ k r = true.
Proof.
  unfold crlf_rest, CRLF_b. cbn [app]. split.
  - destruct u as [|c1 [|c2 r]]; try discriminate. intros H. repeat rewrite andb_true_iff in H.
    destruct H as [[H1 H2] H3]. apply byte_eqb_eq in H1, H2. subst. exists r. auto.
  - intros (r & -> & H). rewrite (proj2 (byte_eqb_eq CR CR) eq_refl), (proj2 (byte_eqb_eq LF LF) eq_refl). exact H.
Qed.

(** One field line, or nothing. *)
Definition fields_b (u : bytes) : bool :=
  is_nil u || existsb (fun p => match snd p with
                                | c :: rr => byte_eqb c COLON && existsb (fun q => bytes_eqb (snd q) CRLF_b) (splits rr)
                                | [] => false
                                end) (splits u).

Lemma fields_b_spec u : fields_b u = true <-> exists fo, u = opt_fields fo.
Proof.
  unfold fields_b. rewrite orb_true_iff. split.
  - intros [H|H]; [apply is_nil_true in H; subst; exists None; reflexivity|].
    apply (ex_split (fun _ s => match s with c :: rr => byte_eqb c COLON && existsb (fun q => bytes_eqb (snd q) CRLF_b) (splits rr) | [] => false end)) in H as (n & s & E & H).
    destruct s as [|c rr]; [discriminate|]. apply andb_true_iff in H as [Hc H]. apply byte_eqb_eq in Hc. subst c.
    apply (ex_split (fun _ e => bytes_eqb e CRLF_b)) in H as (r & e & Er & He). apply bytes_eqb_eq in He. subst.
    exists (Some (n, r)). reflexivity.
  - intros ([[n r]|] & ->); [right|left; reflexivity].
    apply (ex_split (fun _ s => match s with c :: rr => byte_eqb c COLON && existsb (fun q => bytes_eqb (snd q) CRLF_b) (splits rr) | [] => false end)).
    exists n, (COLON :: r ++ CRLF_b). split; [reflexivity|].
    rewrite (proj2 (byte_eqb_eq COLON COLON) eq_refl). cbn [andb].
    apply (ex_split (fun _ e => bytes_eqb e CRLF_b)). exists r, CRLF_b. split; [reflexivity|].
    apply bytes_eqb_eq. reflexivity.
Qed.

(** One non-empty chunk with its size line, or nothing. *)
Definition chunks_b (u : bytes) : bool :=
  is_nil u || existsb (fun p => crlf_rest (fun r => existsb (fun q => negb (is_nil (fst q)) && bytes_eqb (snd q) CRLF_b) (splits r)) (snd p)) (splits u).

Lemma chunks_b_spec u : chunks_b u = true <-> exists ch, u = chunks_of ch.
Proof.
  unfold chunks_b. rewrite orb_true_iff. split.
  - intros [H|H]; [apply is_nil_true in H; subst; exists None; reflexivity|].
    apply (ex_split (fun _ s => crlf_rest (fun r => existsb (fun q => negb (is_nil (fst q)) && bytes_eqb (snd q) CRLF_b) (splits r)) s)) in H as (h & s & E & H).
    apply crlf_rest_spec in H as (r & -> & H).
    apply (ex_split (fun d e => negb (is_nil d) && bytes_eqb e CRLF_b)) in H as (d & e & Ed & H).
    apply andb_true_iff in H as [Hd He]. apply bytes_eqb_eq in He. subst.
    exists (Some (h, d)). destruct d as [|c d']; [discriminate|]. reflexivity.
  - intros ([[h d]|] & ->); [|left; reflexivity]. destruct d as [|c d']; [left; reflexivity|]. right.
    apply (ex_split (fun _ s => crlf_rest (fun r => existsb (fun q => negb (is_nil (fst q)) && bytes_eqb (snd q) CRLF_b) (splits r)) s)).
    exists h, (CRLF_b ++ (c :: d') ++ CRLF_b). split; [reflexivity|].
    apply crlf_rest_spec. exists ((c :: d') ++ CRLF_b). split; [reflexivity|].
    apply (ex_split (fun d e => negb (is_nil d) && bytes_eqb e CRLF_b)). exists (c :: d'), CRLF_b.
    split; [reflexivity|]. apply andb_true_iff. split; [reflexivity|apply bytes_eqb_eq; reflexivity].
Qed.

Definition last_b (u : bytes) : bool :=
  match u with
  | z :: r => byte_eqb z x30 && crlf_rest (fun r' => existsb (fun q => fields_b (fst q) && bytes_eqb (snd q) CRLF_b) (splits r')) r
  | [] => false
  end.

(** A chunked payload: chunks, the last chunk "0", trailers. *)
Definition chunkpay_b (u : bytes) : bool :=
  existsb (fun p => chunks_b (fst p) && last_b (snd p)) (splits u).

Lemma chunkpay_b_spec u : chunkpay_b u = true <->
  exists ch tr, u = chunks_of ch ++ x30 :: CRLF_b ++ opt_fields tr ++ CRLF_b.
Proof.
  unfold chunkpay_b. rewrite (ex_split (fun a b => chunks_b a && last_b b)). split.
  - intros (k & s & E & H). apply andb_true_iff in H as [Hk Hs]. apply chunks_b_spec in Hk as (ch & ->).
    destruct s as [|z r]; [discriminate|]. cbn [last_b] in Hs. apply andb_true_iff in Hs as [Hz Hs].
    apply byte_eqb_eq in Hz. subst z. apply crlf_rest_spec in Hs as (r' & -> & H).
    apply (ex_split (fun a b => fields_b a && bytes_eqb b CRLF_b)) in H as (tt & e & Et & H).
    apply andb_true_iff in H as [Ht He]. apply fields_b_spec in Ht as (tr & ->). apply bytes_eqb_eq in He. subst.
    exists ch, tr. reflexivity.
  - intros (ch & tr & ->). exists (chunks_of ch), (x30 :: CRLF_b ++ opt_fields tr ++ CRLF_b). split; [reflexivity|].
    apply andb_true_iff. split; [apply chunks_b_spec; exists ch; reflexivity|].
    cbn [last_b]. rewrite (proj2 (byte_eqb_eq x30 x30) eq_refl). cbn [andb]. apply crlf_rest_spec.
    exists (opt_fields tr ++ CRLF_b). split; [reflexivity|].
    apply (ex_split (fun a b => fields_b a && bytes_eqb b CRLF_b)). exists (opt_fields tr), CRLF_b.
    split; [reflexivity|]. apply andb_true_iff. split; [apply fields_b_spec; exists tr; reflexivity|apply bytes_eqb_eq; reflexivity].
Qed.

Definition repr_b (x : bytes) (v : obs) : bool :=
  let '(m, t, b) := v in
  existsb (fun p => bytes_eqb (fst p) (rl m t) &&
             existsb (fun q => fields_b (fst q) && crlf_rest (fun P => bytes_eqb P b || chunkpay_b P) (snd q))
                     (splits (snd p)))
          (splits x).

(** The shape of a representable pair. *)
Lemma frepr_shape x m t b : FRepr x (m, t, b) <->
  exists fo P, x = rl m t ++ opt_fields fo ++ CRLF_b ++ P /\
    (P = b \/ exists ch tr, P = chunks_of ch ++ x30 :: CRLF_b ++ opt_fields tr ++ CRLF_b).
Proof.
  split.
  - intros (F & E & V). rewrite fr_view in V. injection V as Em Et Eb. rewrite fr_bytes in E.
    exists (fr_fd F), (pay_of (fr_p F) (fr_b F)). rewrite <- Em, <- Et. split; [symmetry; exact E|].
    destruct (fr_p F) as [|ch tr]; cbn [pay_of]; [left; exact Eb|right; exists ch, tr; reflexivity].
  - intros (fo & P & -> & [->|(ch & tr & ->)]).
    + exists (mkFR m t fo FLen b). rewrite fr_bytes. split; reflexivity.
    + exists (mkFR m t fo (FChunk ch tr) b). rewrite fr_bytes. split; reflexivity.
Qed.

Theorem repr_b_spec x v : repr_b x v = true <-> Repr x v.
Proof.
  destruct v as [[m t] b]. rewrite repr_iff_frepr, frepr_shape. unfold repr_b.
  rewrite (ex_split (fun a c => bytes_eqb a (rl m t) &&
             existsb (fun q => fields_b (fst q) && crlf_rest (fun P => bytes_eqb P b || chunkpay_b P) (snd q)) (splits c))).
  split.
  - intros (a & c & E & H). apply andb_true_iff in H as [Ha H]. apply bytes_eqb_eq in Ha. subst a.
    apply (ex_split (fun f s => fields_b f && crlf_rest (fun P => bytes_eqb P b || chunkpay_b P) s)) in H as (f & s & Es & H).
    apply andb_true_iff in H as [Hf Hs]. apply fields_b_spec in Hf as (fo & ->).
    apply crlf_rest_spec in Hs as (P & -> & HP). exists fo, P. split; [subst; reflexivity|].
    apply orb_true_iff in HP as [HP|HP]; [left; apply bytes_eqb_eq, HP|right; apply chunkpay_b_spec, HP].
  - intros (fo & P & -> & HP). exists (rl m t), (opt_fields fo ++ CRLF_b ++ P). split; [reflexivity|].
    apply andb_true_iff. split; [apply bytes_eqb_eq; reflexivity|].
    apply (ex_split (fun f s => fields_b f && crlf_rest (fun P => bytes_eqb P b || chunkpay_b P) s)).
    exists (opt_fields fo), (CRLF_b ++ P). split; [reflexivity|]. apply andb_true_iff.
    split; [apply fields_b_spec; exists fo; reflexivity|]. apply crlf_rest_spec. exists P. split; [reflexivity|].
    apply orb_true_iff. destruct HP as [->|HP]; [left; apply bytes_eqb_eq; reflexivity|right; apply chunkpay_b_spec, HP].
Qed.

Corollary repr_dec x v : {Repr x v} + {~ Repr x v}.
Proof.
  destruct (repr_b x v) eqn:E; [left; apply repr_b_spec, E|right; intros H; apply repr_b_spec in H; congruence].
Qed.

(** ** IL127: an exact table for the persistent language *)

Definition ilp_tbl (x : bytes) : option obs :=
  match recv_tbl x with Some v => if repr_b x v then Some v else None | None => None end.

Theorem ilp_tbl_exact x v : ilp_tbl x = Some v <-> Repr x v /\ RecvBO x v.
Proof.
  unfold ilp_tbl. split.
  - destruct (recv_tbl x) as [v'|] eqn:E; [|discriminate]. destruct (repr_b x v') eqn:R; [|discriminate].
    intros H. injection H as <-. split; [apply repr_b_spec, R|apply recv_tbl_exact, E].
  - intros [Hr Hv]. apply recv_tbl_exact in Hv. rewrite Hv. apply repr_b_spec in Hr. rewrite Hr. reflexivity.
Qed.

Theorem ilp_exact_table : ExactTable byte obs qwrite qw_bytes qw_view (ILp fam_spec) ilp_tbl.
Proof.
  intros x v. rewrite ilp_tbl_exact. change (Repr x v /\ RecvBO x v <-> proj_bo (ILp fam_spec) (x, v)).
  rewrite ilp_proj_char, recv_obs. reflexivity.
Qed.

(** ** IL128: the persistent language online, and not finite-state *)

Theorem ilp_online : exists D, OnlineRealizes byte obs qwrite qw_bytes qw_view D (ILp fam_spec).
Proof. apply ilp_online_iff. exists ilp_tbl. exact ilp_exact_table. Qed.

Theorem ilp_online_not_finite :
  (exists D, OnlineRealizes byte obs qwrite qw_bytes qw_view D (ILp fam_spec)) /\
  (forall D, OnlineRealizes byte obs qwrite qw_bytes qw_view D (ILp fam_spec) -> ~ FiniteState byte obs D).
Proof.
  split; [exact ilp_online|]. exact (proj1 (frame_bound qw_bytes (ILp fam_spec) qw_view (proj1 ilp_seps))).
Qed.

(** ** IL129: the size class is reached by the persistent language *)

(** The open case of IL-IV-C1: [x_inc] is representable.  One chunk
    whose size line is the bytes "1 CRLF A CRLF 01" carries the two
    chunks of [x_inc]; the observed body is not tied to the chunk data. *)
Definition w_inc : qwrite :=
  mkQw (fun _ => [x31; CR; LF; x41; CR; LF; x30; x31]) s_POST' [x2f] fs_inc (QChunk [[x42]] []) [x41; x42].

Lemma w_inc_bytes : qw_bytes w_inc = x_inc /\ qw_view w_inc = v_inc.
Proof. split; reflexivity. Qed.

Theorem x_inc_repr : Repr x_inc v_inc.
Proof. exists w_inc. exact w_inc_bytes. Qed.

Theorem x_inc_ilp_gap : ILp fam_spec w_inc /\ ~ Sat qw_ok w_inc /\ ~ SendBO x_inc v_inc.
Proof.
  destruct class_status as [_ [Hr Hn]]. destruct w_inc_bytes as [Eb Ev].
  split; [apply ilp_recv; rewrite Eb, Ev; exact Hr|]. split; [|exact Hn].
  intros H. apply sat_send in H. rewrite Eb, Ev in H. exact (Hn H).
Qed.

(** Every class except the version class contains a persistent write;
    the version class contains none. *)
Theorem repr_classes :
  (forall c, c <> GVersion ->
     exists w T, ILp fam_spec w /\ ~ SendBO (qw_bytes w) (qw_view w) /\
                 Isolates c T /\ ryield T = qw_bytes w /\ rview T = qw_view w) /\
  (forall w T, ILp fam_spec w -> RValid T -> ryield T = qw_bytes w -> rview T = qw_view w -> k_version T = true).
Proof.
  split.
  - intros [] Hc; [congruence| | | | | |].
    + exists w_ows, t_trim. split; [exact (proj1 w_ows_gap)|]. split; [exact (proj2 w_ows_gap)|].
      split; [exact t_trim_iso|split; vm_compute; reflexivity].
    + exists w_conn, t_connect. split; [exact (proj1 w_conn_gap)|]. split; [exact (proj2 w_conn_gap)|].
      split; [exact t_connect_iso|split; vm_compute; reflexivity].
    + exists w_tec, t_te. split; [exact (proj1 w_tec_gap)|]. split; [exact (proj2 w_tec_gap)|].
      split; [exact t_te_iso|split; vm_compute; reflexivity].
    + exists w_ext, t_lines. split; [exact (proj1 w_ext_gap)|]. split; [exact (proj2 w_ext_gap)|].
      split; [exact t_lines_iso|split; vm_compute; reflexivity].
    + exists w_inc, t_size. destruct x_inc_ilp_gap as (H1 & _ & H3). destruct w_inc_bytes as [Eb Ev].
      split; [exact H1|]. rewrite Eb, Ev. split; [exact H3|].
      split; [exact t_size_iso|exact t_size_yield].
    + exists w_trl, t_trailer. split; [exact (proj1 w_trl_gap)|]. split; [exact (proj2 w_trl_gap)|].
      split; [exact t_trailer_iso|split; vm_compute; reflexivity].
  - intros w T Hw HT Ey Ev. apply (repr_version (qw_bytes w) (qw_view w) T); auto. exists w. auto.
Qed.

(** ** IL130: consolidation *)

Theorem repr_closure :
  (forall x v, Repr x v <-> FRepr x v) /\
  (forall x v, repr_b x v = true <-> Repr x v) /\
  (forall x v, ilp_tbl x = Some v <-> Repr x v /\ RecvBO x v) /\
  ExactTable byte obs qwrite qw_bytes qw_view (ILp fam_spec) ilp_tbl /\
  (exists D, OnlineRealizes byte obs qwrite qw_bytes qw_view D (ILp fam_spec)) /\
  (forall D, OnlineRealizes byte obs qwrite qw_bytes qw_view D (ILp fam_spec) -> ~ FiniteState byte obs D) /\
  (exists D, OnlineRealizes byte obs qwrite qw_bytes qw_view D qw_ok) /\
  (forall D, OnlineRealizes byte obs qwrite qw_bytes qw_view D qw_ok -> ~ FiniteState byte obs D) /\
  (exists D, OnlineRealizes byte obs rtree ryield rview D RValid) /\
  (forall D, OnlineRealizes byte obs rtree ryield rview D RValid -> ~ FiniteState byte obs D) /\
  (exists D, OnlineRealizes byte obs rtree ryield rview D SendTree) /\
  (forall D, OnlineRealizes byte obs rtree ryield rview D SendTree -> ~ FiniteState byte obs D) /\
  Repr x_inc v_inc.
Proof.
  split; [exact repr_iff_frepr|]. split; [exact repr_b_spec|]. split; [exact ilp_tbl_exact|].
  split; [exact ilp_exact_table|]. split; [exact ilp_online|].
  split; [exact (proj2 ilp_online_not_finite)|].
  split; [exact qw_ok_online|].
  split; [exact (proj1 (frame_bound qw_bytes qw_ok qw_view (proj1 qw_ok_seps)))|].
  split; [exact recv_online|].
  split; [exact (proj1 (frame_bound ryield RValid rview (proj1 recv_seps)))|].
  split; [exact send_online|].
  split; [exact (proj1 (frame_bound ryield SendTree rview (proj1 send_seps)))|].
  exact x_inc_repr.
Qed.
