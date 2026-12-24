(** * HF-III-B, content that has arrived in part: the chunked coding (HF101, HF102; RFC 9112 §7.1)

    [Decodes x d]: when the octets [x] are what has arrived of a chunked
    content, a recipient may already know that its data begins with [d].
    It may know less than it could: a recipient that waits for whole
    chunks, or for the whole content, is one of them ([DC_none]).

    [decodes_bound]: whatever else arrives, what was decoded is the
    beginning of the data.  [decoded_iff]: [decoded] computes the most
    that may be known, and what may be known is any beginning of it.

    [Chunks u d]: [u] is some text of whole chunks that carry [d], with
    any extensions and any spelling of the sizes.  A sender writes such
    texts one after the other ([chunks_app]) without knowing how much
    will follow, and closes with the last chunk ([chunks_close]); before
    that nothing it wrote is a complete content ([chunks_open]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Dead Response H1Ser RSer FwdSer HFOctets HFWaits.
Import ListNotations.

Inductive Decodes : bytes -> bytes -> Prop :=
| DC_none x : Decodes x []
| DC_part x x1 hs ext d z : line false true x = LOk (hs ++ ext) x1 -> matches chunk_size hs -> matches chunk_ext ext -> 0 < hex_value hs ->
    x1 = d ++ z -> length d <= hex_value hs -> Decodes x d
| DC_chunk x x1 hs ext d x2 e : line false true x = LOk (hs ++ ext) x1 -> matches chunk_size hs -> matches chunk_ext ext -> 0 < hex_value hs ->
    length d = hex_value hs -> x1 = d ++ CR :: LF :: x2 -> Decodes x2 e -> Decodes x (d ++ e).

(** ** The size and the extensions are told apart in one way *)
Lemma size_ext hs ext : matches chunk_size hs \/ matches zeros hs -> matches chunk_ext ext -> span is_hexdig (hs ++ ext) = (hs, ext).
Proof.
  intros H X. apply span_take.
  - destruct H as [H|H]; [exact (proj2 (plus_charclass _ _ hexdig_cc H))|exact (alpha_ok_sound _ _ _ zeros_hexdig H)].
  - destruct ext as [|b ext]; [exact I|]. pose proof (first_ok_sound _ _ _ _ chunk_ext_first X) as F. unfold not_hexdig in F. apply negb_true_iff. exact F.
Qed.
Lemma zeros_value zs : matches zeros zs -> hex_value zs = 0.
Proof. intros H. apply hex_value_zeros. eapply Forall_impl; [|exact (alpha_ok_sound _ _ _ zeros_zero H)]. intros b. apply byte_eqb_eq. Qed.
Lemma size_one hs ext hs' ext' : matches chunk_size hs \/ matches zeros hs -> matches chunk_ext ext -> matches chunk_size hs' \/ matches zeros hs' -> matches chunk_ext ext' ->
  hs ++ ext = hs' ++ ext' -> hs = hs' /\ ext = ext'.
Proof. intros H X H' X' E. pose proof (size_ext _ _ H X) as A. rewrite E, (size_ext _ _ H' X') in A. injection A as -> ->. auto. Qed.

Lemma app_le_prefix (d e z w : bytes) : d ++ z = e ++ w -> length d <= length e -> exists t, e = d ++ t.
Proof.
  revert e. induction d as [|b d IH]; intros e E L; [exists e; reflexivity|]. destruct e as [|c e]; [cbn in L; lia|]. cbn in E, L. injection E as -> E.
  destruct (IH e E ltac:(lia)) as (t & ->). exists t. reflexivity.
Qed.
Lemma app_same_len (d e z w : bytes) : d ++ z = e ++ w -> length d = length e -> d = e /\ z = w.
Proof.
  intros E L. destruct (app_le_prefix d e z w E ltac:(lia)) as (t & ->). rewrite length_app in L. destruct t; [|cbn in L; lia]. rewrite app_nil_r in *.
  split; [reflexivity|]. exact (app_inv_head _ _ _ E).
Qed.

(** ** What was decoded stays so *)
Theorem decodes_more x d y : Decodes x d -> Decodes (x ++ y) d.
Proof.
  induction 1 as [x|x x1 hs ext d z E H X P Ex L|x x1 hs ext d x2 e E H X P L Ex _ IH]; [constructor| |].
  - apply (DC_part _ (x1 ++ y) hs ext d (z ++ y)); auto; [exact (Prefix.line_app_ok _ _ _ _ _ _ E)|rewrite Ex; symmetry; apply app_assoc].
  - apply (DC_chunk _ (x1 ++ y) hs ext d (x2 ++ y) e); auto; [exact (Prefix.line_app_ok _ _ _ _ _ _ E)|rewrite Ex, <- app_assoc; reflexivity].
Qed.

(** A recipient may know less. *)
Theorem decodes_less x d e : Decodes x (d ++ e) -> Decodes x d.
Proof.
  intros H. remember (d ++ e) as f eqn:Ef. revert d e Ef. induction H as [x|x x1 hs ext f z E H X P Ex L|x x1 hs ext f x2 g E H X P L Ex _ IH]; intros d e Ef.
  - symmetry in Ef. apply app_eq_nil in Ef as [-> _]. constructor.
  - subst f. rewrite length_app in L. apply (DC_part _ x1 hs ext d (e ++ z)); auto; [rewrite Ex; symmetry; apply app_assoc|lia].
  - destruct (Nat.le_gt_cases (length d) (length f)) as [C|C].
    + destruct (app_le_prefix d f e g (eq_sym Ef) C) as (t & ->). apply (DC_part _ x1 hs ext d (t ++ CR :: LF :: x2)); auto; [rewrite Ex; symmetry; apply app_assoc|].
      rewrite length_app in L. lia.
    + destruct (app_le_prefix f d g e Ef ltac:(lia)) as (t & ->). rewrite <- app_assoc in Ef. apply app_inv_head in Ef.
      apply (DC_chunk _ x1 hs ext f x2 t); auto. exact (IH t e Ef).
Qed.

(** ** It is the beginning of the data *)
Theorem decodes_bound p x d b tr x' : Decodes x d -> Chunked p x b tr x' -> exists t, b = d ++ t.
Proof.
  intros H C. assert (C' : Chunked lenient x b tr x') by (exact (Chunked_mono p lenient (profile_le_lenient p) _ _ _ _ C)). clear C.
  revert b C'. induction H as [x|x x1 hs ext d z E H X P Ex L|x x1 hs ext d x2 e E H X P L Ex _ IH]; intros b C; [exists b; reflexivity| |];
    inversion C as [? x1' zs ext' ? ? E' Z' X' F|? x1' hs' ext' d' x2' data ? ? E' H' X' P' L' Ex' C2]; subst;
    change (bare_cr_chunk lenient) with true in E'; rewrite E in E'; injection E' as E1 E2.
  - destruct (size_one _ _ _ _ (or_introl H) X (or_intror Z') X' E1) as [-> _]. rewrite (zeros_value _ Z') in P. lia.
  - destruct (size_one _ _ _ _ (or_introl H) X (or_introl H') X' E1) as [-> _]. destruct (app_le_prefix d d' _ _ E2 ltac:(lia)) as (t & ->).
    exists (t ++ data). symmetry. apply app_assoc.
  - destruct (size_one _ _ _ _ (or_introl H) X (or_intror Z') X' E1) as [-> _]. rewrite (zeros_value _ Z') in P. lia.
  - destruct (size_one _ _ _ _ (or_introl H) X (or_introl H') X' E1) as [-> _]. destruct (app_same_len d d' _ _ E2 ltac:(lia)) as [-> E3]. injection E3 as ->.
    destruct (IH _ C2) as (t & ->). exists t. apply app_assoc.
Qed.
Corollary decodes_final p x d y b tr x' : Decodes x d -> Chunked p (x ++ y) b tr x' -> exists t, b = d ++ t.
Proof. intros H. exact (decodes_bound p _ d b tr x' (decodes_more _ _ y H)). Qed.

(** Once the content is complete all of it may be known. *)
Theorem decodes_whole p x b tr x' : Chunked p x b tr x' -> Decodes x b.
Proof.
  intros C. apply (Chunked_mono p lenient (profile_le_lenient p)) in C. induction C as [|x x1 hs ext d x2 data tr x' E H X P L Ex _ IH]; [constructor|].
  exact (DC_chunk x x1 hs ext d x2 data E H X P L Ex IH).
Qed.

(** ** The most that may be known *)
Fixpoint decoding (n : nat) (x : bytes) : bytes :=
  match n with
  | 0 => []
  | S n =>
    match line false true x with
    | LOk c x1 =>
      let (hs, ext) := span is_hexdig c in
      if matchb chunk_size hs && matchb chunk_ext ext && (0 <? hex_value hs) then
        firstn (hex_value hs) x1 ++
        match skipn (hex_value hs) x1 with
        | c1 :: c2 :: x2 => if byte_eqb c1 CR && byte_eqb c2 LF then decoding n x2 else []
        | _ => []
        end
      else []
    | _ => []
    end
  end.
Definition decoded (x : bytes) : bytes := decoding (S (length x)) x.

Lemma decoding_ok n x : Decodes x (decoding n x).
Proof.
  revert x. induction n as [|n IH]; intros x; [constructor|]. cbn [decoding]. destruct (line false true x) as [c x1| |] eqn:E; try constructor.
  destruct (span is_hexdig c) as [hs ext] eqn:Sp. destruct (matchb chunk_size hs && matchb chunk_ext ext && (0 <? hex_value hs)) eqn:K; [|constructor].
  rewrite !andb_true_iff in K. destruct K as [[H X] P]. apply matchb_spec in H, X. apply Nat.ltb_lt in P. rewrite (Bytes.span_spec _ _ _ _ Sp) in E.
  assert (D : Decodes x (firstn (hex_value hs) x1 ++ [])).
  { rewrite app_nil_r. apply (DC_part x x1 hs ext _ (skipn (hex_value hs) x1)); auto; [symmetry; apply firstn_skipn|rewrite length_firstn; lia]. }
  destruct (skipn (hex_value hs) x1) as [|c1 [|c2 x2]] eqn:Sk; try exact D. destruct (byte_eqb c1 CR && byte_eqb c2 LF) eqn:CL; [|exact D].
  apply andb_true_iff in CL as [C1 C2]. apply byte_eqb_eq in C1, C2. subst c1 c2.
  apply (DC_chunk x x1 hs ext _ x2); auto; [|rewrite <- Sk; symmetry; apply firstn_skipn].
  apply firstn_length_le. pose proof (length_skipn (hex_value hs) x1) as Q. rewrite Sk in Q. cbn in Q. lia.
Qed.

Lemma decoding_most x d : Decodes x d -> forall n, length x < n -> exists t, decoding n x = d ++ t.
Proof.
  induction 1 as [x|x x1 hs ext d z E H X P Ex L|x x1 hs ext d x2 e E H X P L Ex _ IH]; intros n Hn; [eexists; reflexivity| |];
    (destruct n as [|n]; [lia|]); cbn [decoding]; pose proof (line_length _ _ _ _ _ E) as Le; rewrite E, (size_ext _ _ (or_introl H) X);
    pose proof H as H0; pose proof X as X0; apply matchb_spec in H0, X0; rewrite H0, X0, (proj2 (Nat.ltb_lt _ _) P); cbn [andb].
  - subst x1. rewrite firstn_app, (firstn_all2 d L), <- !app_assoc. eexists. reflexivity.
  - subst x1. rewrite <- L, firstn_app, firstn_all, Nat.sub_diag, skipn_app, skipn_all, Nat.sub_diag. cbn [firstn skipn List.app]. rewrite app_nil_r, !byte_eqb_refl. cbn [andb].
    destruct (IH n) as (t & ->); [rewrite length_app in Le; cbn in Le; lia|]. exists t. apply app_assoc.
Qed.

Theorem decoded_iff x d : Decodes x d <-> exists t, decoded x = d ++ t.
Proof.
  split; [intros H; exact (decoding_most x d H _ (Nat.lt_succ_diag_r _))|]. intros (t & E). apply (decodes_less x d t). rewrite <- E. apply decoding_ok.
Qed.
Corollary decoded_grows x y : exists t, decoded (x ++ y) = decoded x ++ t.
Proof. apply decoded_iff, decodes_more, decoded_iff. exists []. symmetry. apply app_nil_r. Qed.

(** ** Written a chunk at a time *)
Inductive Chunks : bytes -> bytes -> Prop :=
| CK_none : Chunks [] []
| CK_chunk hs ext d u e : matches chunk_size hs -> matches chunk_ext ext -> length d = hex_value hs -> 0 < length d -> Chunks u e ->
    Chunks ((hs ++ ext) ++ CR :: LF :: d ++ CR :: LF :: u) (d ++ e).

Lemma lff_ext : alpha_ok lff chunk_ext = true. Proof. vm_compute. reflexivity. Qed.
Lemma strict_line hs ext z : matches chunk_size hs -> matches chunk_ext ext -> line false false ((hs ++ ext) ++ CR :: LF :: z) = LOk (hs ++ ext) z.
Proof.
  intros H X. apply line_strict_chunk, Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_chunk_size H)|exact (alpha_ok_sound _ _ _ lff_ext X)].
Qed.

Theorem chunks_app u d v e : Chunks u d -> Chunks v e -> Chunks (u ++ v) (d ++ e).
Proof.
  intros H K. induction H as [|hs ext d u f H X L P _ IH]; [exact K|]. rewrite <- (app_assoc d f e).
  replace (((hs ++ ext) ++ CR :: LF :: d ++ CR :: LF :: u) ++ v) with ((hs ++ ext) ++ CR :: LF :: d ++ CR :: LF :: (u ++ v)) by (rewrite <- !app_assoc; cbn [List.app]; rewrite <- !app_assoc; reflexivity).
  exact (CK_chunk hs ext d (u ++ v) (f ++ e) H X L P IH).
Qed.
(** The rest of a content after these chunks is the rest of the content. *)
Theorem chunks_then u d z b tr x' : Chunks u d -> Chunked strict z b tr x' -> Chunked strict (u ++ z) (d ++ b) tr x'.
Proof.
  intros H K. induction H as [|hs ext d u e H X L P _ IH]; [exact K|]. rewrite <- (app_assoc d e b).
  replace (((hs ++ ext) ++ CR :: LF :: d ++ CR :: LF :: u) ++ z) with ((hs ++ ext) ++ CR :: LF :: d ++ CR :: LF :: (u ++ z)) by (rewrite <- !app_assoc; cbn [List.app]; rewrite <- !app_assoc; reflexivity).
  apply (C_chunk strict _ (d ++ CR :: LF :: (u ++ z)) hs ext d (u ++ z)); auto; [exact (strict_line _ _ _ H X)|lia].
Qed.
Lemma no_chunks_close tr y : forallb field_ok tr = true -> Chunked strict (chunk_enc hex [] tr ++ y) [] tr y.
Proof. exact (chunk_roundtrip hex [] tr y hex_hx_ok). Qed.
Corollary chunks_close u d tr y : Chunks u d -> forallb field_ok tr = true -> Chunked strict (u ++ chunk_enc hex [] tr ++ y) d tr y.
Proof. intros H T. rewrite <- (app_nil_r d) at 1. exact (chunks_then _ _ _ _ _ _ H (no_chunks_close tr y T)). Qed.

(** What was written can be read at once. *)
Theorem chunks_decode u d : Chunks u d -> Decodes u d.
Proof.
  induction 1 as [|hs ext d u e H X L P _ IH]; [constructor|]. apply (DC_chunk _ (d ++ CR :: LF :: u) hs ext d u e); auto; [|lia].
  unfold line at 1. pose proof (strict_line hs ext (d ++ CR :: LF :: u) H X) as E. unfold line in E.
  destruct (next_line false ((hs ++ ext) ++ CR :: LF :: d ++ CR :: LF :: u)) as [c y| |]; [|discriminate|discriminate]. injection E as -> ->. f_equal.
  apply map_sub_id, Forall_app. split; [exact (alpha_ok_sound _ _ _ crf_chunk_size H)|exact (alpha_ok_sound _ _ _ crf_chunk_ext X)].
Qed.

(** Before the last chunk is out, nothing that was written, nor any
    beginning of it, is a complete content. *)
Lemma chunks_not_whole p u d b tr x' : Chunks u d -> ~ Chunked p u b tr x'.
Proof.
  intros H C. apply (Chunked_mono p lenient (profile_le_lenient p)) in C. revert b C. induction H as [|hs ext d u e H X L P _ IH]; intros b C.
  - inversion C; discriminate.
  - assert (E : line false true ((hs ++ ext) ++ CR :: LF :: d ++ CR :: LF :: u) = LOk (hs ++ ext) (d ++ CR :: LF :: u)).
    { pose proof (strict_line hs ext (d ++ CR :: LF :: u) H X) as E. unfold line in *.
      destruct (next_line false ((hs ++ ext) ++ CR :: LF :: d ++ CR :: LF :: u)) as [c y| |]; [|discriminate|discriminate]. injection E as -> ->. f_equal.
      apply map_sub_id, Forall_app. split; [exact (alpha_ok_sound _ _ _ crf_chunk_size H)|exact (alpha_ok_sound _ _ _ crf_chunk_ext X)]. }
    inversion C as [? x1' zs ext' ? ? E' Z' X' F|? x1' hs' ext' d' x2' data ? ? E' H' X' P' L' Ex' C2]; subst;
      change (bare_cr_chunk lenient) with true in E'; rewrite E in E'; injection E' as E1 E2.
    + destruct (size_one _ _ _ _ (or_introl H) X (or_intror Z') X' E1) as [-> _]. rewrite (zeros_value _ Z') in L. lia.
    + destruct (size_one _ _ _ _ (or_introl H) X (or_introl H') X' E1) as [-> _]. destruct (app_same_len d d' _ _ E2 ltac:(lia)) as [_ E3]. injection E3 as ->. exact (IH _ C2).
Qed.
Theorem chunks_open p u d v w b tr x' : Chunks u d -> u = v ++ w -> ~ Chunked p v b tr x'.
Proof.
  intros H E C. destruct (chunked_cut _ _ _ _ _ C) as (v0 & Ev & _ & G). apply (chunks_not_whole p u d b tr (x' ++ w) H). rewrite E, Ev, <- app_assoc. apply G.
Qed.
