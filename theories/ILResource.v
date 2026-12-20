(** * IL-IV-D2: state lower bounds for the HTTP languages (IL111–IL120)

    IL-IV-D1 made the HTTP languages online realizable with unbounded
    buffers.  Here: how many states must every correct online decoder
    have?  The tool is [ILResidual]: prefixes reaching the same running
    state are residually equivalent ([ILResidual.same_state_req]), so
    pairwise inequivalent live prefixes need pairwise distinct reachable
    states ([ILResidual.state_count_bound]).

    - IL111: two resource models on the same writes: the boundary model
      (any observation, in particular a constant one: only the message
      boundary is committed) and the full model ([qw_view], the body is
      committed at once).
    - IL112: the family [wl b] of canonical Content-Length writes, one
      for every body ([wl_ok], [wl_bytes]).
    - IL113: [frame_sep]: after the header for length [N], different
      numbers of body bytes read are inequivalent, in any prefix-free
      language containing the write of length [N].
    - IL114: [frame_states]: at least [N] reachable states; in bits,
      [frame_bits].
    - IL115: [frame_not_finite]: with no bound on the length, no
      finite-state decoder, even with a constant observation.
    - IL116: [obs_sep]: same length, different body prefixes are
      inequivalent in any coherent language containing the writes of
      that length with their full observation.
    - IL117: [obs_states]: for bodies of length [S n], at least [256^n]
      reachable states.
    - IL118: [obs_bits]: [8 n] bits.
    - IL119: instances for [qw_ok], [Sat qw_ok], [ILp fam_spec], the
      receiver tree language and the canonical tree language; the
      separating property is proved in each target language (prefix-free
      or coherent there), not inherited from a sublanguage.
    - IL120: [resource_closure].

    A state of an [odec] is everything a decoder keeps between bytes
    (control and working storage together); committed observations are
    output, not state.  The bounds hold for every realizing decoder,
    whatever its buffer.  They are about the unbounded mathematical
    model: an implementation with a length limit [N] is covered by the
    bounded statements ([frame_upto]), not by [frame_not_finite]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Spec Exec Grammar Main Sound Dead SpRun Complete H1Ser FwdSer ReqFwd
  ILCore ILCode ILOnline ILFinite ILResidual ILByte ILProfile ILSender ILSyntax ILRecv ILDecode.
From FvHttp Require Pair.
Import ListNotations.

(** ** IL112: a family of canonical writes, one per body *)

Definition fs_n (n : nat) : list field := [(s_host, [x61]); Pair.cl_hdr n].

Definition wl (b : bytes) : qwrite := mkQw hex s_POST [x2f] (fs_n (length b)) QLen b.

(** The header for content length [n]. *)
Definition hdr (n : nat) : bytes :=
  s_POST ++ SP :: [x2f] ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field (fs_n n) ++ CRLF_b.

Lemma wl_bytes b : qw_bytes (wl b) = hdr (length b) ++ b.
Proof. unfold qw_bytes, qser, hdr, wl. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body qpayload]. rewrite <- ?app_assoc. cbn [app]. rewrite <- ?app_assoc. cbn [app]. rewrite <- ?app_assoc. reflexivity. Qed.

Lemma wl_view b : qw_view (wl b) = (s_POST, [x2f], b).
Proof. reflexivity. Qed.

Lemma wl_ok b : qw_ok (wl b).
Proof.
  unfold qw_ok, wl. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body]. split; [exact hex_hx_ok|]. split.
  - unfold qser_ok, fs_n. cbn [forallb]. rewrite Pair.cl_hdr_ok. reflexivity.
  - cbn [qfr_ok]. split; [reflexivity|]. unfold cl_ok, fs_n.
    change (field_values s_content_length [(s_host, [x61]); Pair.cl_hdr (length b)]) with [snd (Pair.cl_hdr (length b))].
    rewrite Pair.cl_hdr_snd. destruct (dec_ok (length b)) as [Hd Hv]. apply matchb_spec in Hd.
    rewrite Hd, Hv, Nat.eqb_refl. reflexivity.
Qed.

(** ** Lists of pairwise different prefixes *)

Lemma fop_seq {X} (R : X -> X -> Prop) (f : nat -> X) : forall k a,
  (forall i j, a <= i -> i < j -> j < a + k -> R (f i) (f j)) -> ForallOrdPairs R (map f (seq a k)).
Proof.
  induction k as [|k IH]; intros a H; [constructor|]. cbn [seq map]. constructor.
  - apply Forall_map, Forall_forall. intros j Hj. apply in_seq in Hj. apply H; lia.
  - apply IH. intros i j Hi Hij Hj. apply H; lia.
Qed.

Lemma fop_nodup {X Y} (R : Y -> Y -> Prop) (f : X -> Y) : forall l,
  NoDup l -> (forall x y, In x l -> In y l -> x <> y -> R (f x) (f y)) -> ForallOrdPairs R (map f l).
Proof.
  induction l as [|x l IH]; intros ND H; [constructor|]. inversion ND as [|? ? Hx ND']; subst. cbn. constructor.
  - apply Forall_map, Forall_forall. intros y Hy. apply H; [left; reflexivity|right; exact Hy|].
    intros ->. exact (Hx Hy).
  - apply IH; [exact ND'|]. intros a b Ha Hb. apply H; right; assumption.
Qed.

(** All words of length [k] over [al]. *)
Fixpoint words (al : list byte) (k : nat) : list bytes :=
  match k with
  | 0 => [[]]
  | S k => flat_map (fun a => map (cons a) (words al k)) al
  end.

Lemma fm_length (al : list byte) (W : list bytes) :
  length (flat_map (fun a => map (cons a) W) al) = length al * length W.
Proof. induction al as [|a al IH]; [reflexivity|]. cbn [flat_map length]. rewrite length_app, length_map, IH. cbn [Nat.mul]. reflexivity. Qed.

Lemma words_length al k : length (words al k) = length al ^ k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [words Nat.pow]. rewrite fm_length, IH. reflexivity. Qed.

Lemma words_len al k c : In c (words al k) -> length c = k.
Proof.
  revert c. induction k as [|k IH]; intros c H; cbn [words] in H.
  - destruct H as [<-|[]]. reflexivity.
  - apply in_flat_map in H as (a & _ & H). apply in_map_iff in H as (c' & <- & H). cbn. f_equal. apply IH, H.
Qed.

Lemma nodup_cons_map (a : byte) (W : list bytes) : NoDup W -> NoDup (map (cons a) W).
Proof.
  induction W as [|c W IH]; intros N; [constructor|]. inversion N as [|? ? Hc N']; subst. cbn. constructor.
  - intros H. apply in_map_iff in H as (c' & E & H). injection E as ->. exact (Hc H).
  - apply IH, N'.
Qed.

Lemma nodup_fm (al : list byte) (W : list bytes) : NoDup al -> NoDup W ->
  NoDup (flat_map (fun a => map (cons a) W) al).
Proof.
  intros Na Nw. induction al as [|a al IH]; [constructor|]. inversion Na as [|? ? Ha Na']; subst.
  cbn [flat_map]. apply NoDup_app; [apply nodup_cons_map, Nw|apply IH, Na'|].
  intros c H1 H2. apply in_map_iff in H1 as (c1 & <- & _). apply in_flat_map in H2 as (b & Hb & H2).
  apply in_map_iff in H2 as (c2 & E & _). injection E as -> _. exact (Ha Hb).
Qed.

Lemma words_nodup al k : NoDup al -> NoDup (words al k).
Proof.
  intros Na. induction k as [|k IH]; cbn [words]; [repeat constructor; intros []|]. apply nodup_fm; assumption.
Qed.

(** The 256 bytes. *)
Definition all_bytes : list byte := [Byte.x00; Byte.x01; Byte.x02; Byte.x03; Byte.x04; Byte.x05; Byte.x06; Byte.x07; Byte.x08; Byte.x09; Byte.x0a; Byte.x0b; Byte.x0c; Byte.x0d; Byte.x0e; Byte.x0f; Byte.x10; Byte.x11; Byte.x12; Byte.x13; Byte.x14; Byte.x15; Byte.x16; Byte.x17; Byte.x18; Byte.x19; Byte.x1a; Byte.x1b; Byte.x1c; Byte.x1d; Byte.x1e; Byte.x1f; Byte.x20; Byte.x21; Byte.x22; Byte.x23; Byte.x24; Byte.x25; Byte.x26; Byte.x27; Byte.x28; Byte.x29; Byte.x2a; Byte.x2b; Byte.x2c; Byte.x2d; Byte.x2e; Byte.x2f; Byte.x30; Byte.x31; Byte.x32; Byte.x33; Byte.x34; Byte.x35; Byte.x36; Byte.x37; Byte.x38; Byte.x39; Byte.x3a; Byte.x3b; Byte.x3c; Byte.x3d; Byte.x3e; Byte.x3f; Byte.x40; Byte.x41; Byte.x42; Byte.x43; Byte.x44; Byte.x45; Byte.x46; Byte.x47; Byte.x48; Byte.x49; Byte.x4a; Byte.x4b; Byte.x4c; Byte.x4d; Byte.x4e; Byte.x4f; Byte.x50; Byte.x51; Byte.x52; Byte.x53; Byte.x54; Byte.x55; Byte.x56; Byte.x57; Byte.x58; Byte.x59; Byte.x5a; Byte.x5b; Byte.x5c; Byte.x5d; Byte.x5e; Byte.x5f; Byte.x60; Byte.x61; Byte.x62; Byte.x63; Byte.x64; Byte.x65; Byte.x66; Byte.x67; Byte.x68; Byte.x69; Byte.x6a; Byte.x6b; Byte.x6c; Byte.x6d; Byte.x6e; Byte.x6f; Byte.x70; Byte.x71; Byte.x72; Byte.x73; Byte.x74; Byte.x75; Byte.x76; Byte.x77; Byte.x78; Byte.x79; Byte.x7a; Byte.x7b; Byte.x7c; Byte.x7d; Byte.x7e; Byte.x7f; Byte.x80; Byte.x81; Byte.x82; Byte.x83; Byte.x84; Byte.x85; Byte.x86; Byte.x87; Byte.x88; Byte.x89; Byte.x8a; Byte.x8b; Byte.x8c; Byte.x8d; Byte.x8e; Byte.x8f; Byte.x90; Byte.x91; Byte.x92; Byte.x93; Byte.x94; Byte.x95; Byte.x96; Byte.x97; Byte.x98; Byte.x99; Byte.x9a; Byte.x9b; Byte.x9c; Byte.x9d; Byte.x9e; Byte.x9f; Byte.xa0; Byte.xa1; Byte.xa2; Byte.xa3; Byte.xa4; Byte.xa5; Byte.xa6; Byte.xa7; Byte.xa8; Byte.xa9; Byte.xaa; Byte.xab; Byte.xac; Byte.xad; Byte.xae; Byte.xaf; Byte.xb0; Byte.xb1; Byte.xb2; Byte.xb3; Byte.xb4; Byte.xb5; Byte.xb6; Byte.xb7; Byte.xb8; Byte.xb9; Byte.xba; Byte.xbb; Byte.xbc; Byte.xbd; Byte.xbe; Byte.xbf; Byte.xc0; Byte.xc1; Byte.xc2; Byte.xc3; Byte.xc4; Byte.xc5; Byte.xc6; Byte.xc7; Byte.xc8; Byte.xc9; Byte.xca; Byte.xcb; Byte.xcc; Byte.xcd; Byte.xce; Byte.xcf; Byte.xd0; Byte.xd1; Byte.xd2; Byte.xd3; Byte.xd4; Byte.xd5; Byte.xd6; Byte.xd7; Byte.xd8; Byte.xd9; Byte.xda; Byte.xdb; Byte.xdc; Byte.xdd; Byte.xde; Byte.xdf; Byte.xe0; Byte.xe1; Byte.xe2; Byte.xe3; Byte.xe4; Byte.xe5; Byte.xe6; Byte.xe7; Byte.xe8; Byte.xe9; Byte.xea; Byte.xeb; Byte.xec; Byte.xed; Byte.xee; Byte.xef; Byte.xf0; Byte.xf1; Byte.xf2; Byte.xf3; Byte.xf4; Byte.xf5; Byte.xf6; Byte.xf7; Byte.xf8; Byte.xf9; Byte.xfa; Byte.xfb; Byte.xfc; Byte.xfd; Byte.xfe; Byte.xff].

Fixpoint nodupb (l : list byte) : bool :=
  match l with [] => true | b :: l => negb (existsb (byte_eqb b) l) && nodupb l end.

Lemma nodupb_ok l : nodupb l = true -> NoDup l.
Proof.
  induction l as [|b l IH]; intros H; [constructor|]. cbn in H. apply andb_true_iff in H as [H1 H2].
  constructor; [|apply IH, H2]. intros Hin. apply negb_true_iff in H1.
  assert (E : existsb (byte_eqb b) l = true) by (apply existsb_exists; exists b; split; [exact Hin|apply byte_eqb_eq; reflexivity]).
  congruence.
Qed.

Lemma all_bytes_nodup : NoDup all_bytes.
Proof. apply nodupb_ok. vm_compute. reflexivity. Qed.

Lemma all_bytes_length : length all_bytes = 256.
Proof. reflexivity. Qed.

(** ** IL113–IL115: the boundary model *)

Section Bounds.
  Variables (V W : Type) (enc : W -> bytes) (view : W -> V) (L : W -> Prop).

  Notation Res := (Res byte V W enc view L).
  Notation REq := (REq byte V W enc view L).
  Notation Live := (Live byte V W enc view L).
  Notation OR := (OnlineRealizes byte V W enc view).

  (** After the header for length [N], [i] body bytes read. *)
  Definition pfx_at (N i : nat) : bytes := hdr N ++ repeat x61 i.

  (** [L] contains a write with the bytes of [wl (a^N)]. *)
  Definition HasLen (N : nat) : Prop := exists w, L w /\ enc w = hdr N ++ repeat x61 N.

  Lemma pfx_split N i : i <= N -> hdr N ++ repeat x61 N = pfx_at N i ++ repeat x61 (N - i).
  Proof.
    intros H. unfold pfx_at. rewrite <- app_assoc, <- repeat_app. f_equal. f_equal. lia.
  Qed.

  Lemma frame_live N i : HasLen N -> i < N -> Live (pfx_at N i).
  Proof.
    intros (w & Hw & E) H. right. exists (repeat x61 (N - i)), (view w). split.
    - destruct (N - i) eqn:D; [lia|discriminate].
    - exists w. split; [exact Hw|]. split; [rewrite E; apply pfx_split; lia|reflexivity].
  Qed.

  (** IL113: different remaining lengths, different residuals. *)
  Theorem frame_sep N i j : PrefixFree enc L -> HasLen N -> i < j -> j <= N ->
    ~ REq (pfx_at N i) (pfx_at N j).
  Proof.
    intros Hpf (w & Hw & E) Hij Hj H.
    assert (R : Res (pfx_at N i) (repeat x61 (N - i)) (view w)).
    { exists w. split; [exact Hw|]. split; [rewrite E; apply pfx_split; lia|reflexivity]. }
    apply H in R as (w' & Hw' & E' & _).
    assert (C : enc w ++ repeat x61 (j - i) = enc w').
    { rewrite E, E'. unfold pfx_at. rewrite <- !app_assoc, <- !repeat_app. f_equal. f_equal. lia. }
    pose proof (Hpf w w' _ Hw Hw' C) as Z. destruct (j - i) eqn:D; [lia|discriminate].
  Qed.

  Definition frame_ps (N : nat) : list bytes := map (pfx_at N) (seq 0 N).

  Lemma frame_ps_ok N : PrefixFree enc L -> HasLen N ->
    length (frame_ps N) = N /\ Forall Live (frame_ps N) /\ ForallOrdPairs (fun p q => ~ REq p q) (frame_ps N).
  Proof.
    intros Hpf Hn. unfold frame_ps. split; [rewrite length_map, length_seq; reflexivity|]. split.
    - apply Forall_map, Forall_forall. intros i Hi. apply in_seq in Hi. apply frame_live; [exact Hn|lia].
    - apply fop_seq. intros i j _ Hij Hj. apply frame_sep; auto; lia.
  Qed.

  (** IL114: [N] pairwise distinct reachable running states. *)
  Theorem frame_distinct N D : PrefixFree enc L -> HasLen N -> OR D L ->
    exists sts, length sts = N /\ NoDup sts /\ Forall (fun st => exists s, st = SRun s /\ Reach byte V D s) sts.
  Proof.
    intros Hpf Hn H. destruct (frame_ps_ok N Hpf Hn) as (Hl & FL & FP).
    destruct (state_lower_bound byte V W enc view L D _ H FL FP) as [ND FR].
    exists (map (stat byte V D) (frame_ps N)). rewrite length_map. auto.
  Qed.

  Theorem frame_states N D M (idx : ost D -> nat) : PrefixFree enc L -> HasLen N -> OR D L ->
    (forall s, Reach byte V D s -> idx s < M) ->
    (forall s1 s2, Reach byte V D s1 -> Reach byte V D s2 -> idx s1 = idx s2 -> s1 = s2) -> N <= M.
  Proof.
    intros Hpf Hn H Hb Hi. destruct (frame_ps_ok N Hpf Hn) as (Hl & FL & FP). rewrite <- Hl.
    exact (state_count_bound byte V W enc view L D _ M idx H Hb Hi FL FP).
  Qed.

  (** In bits: an injective code of the reachable states into [k] bits
      needs [k >= log2_up N]. *)
  Theorem frame_bits N D k (idx : ost D -> nat) : 0 < N -> PrefixFree enc L -> HasLen N -> OR D L ->
    (forall s, Reach byte V D s -> idx s < 2 ^ k) ->
    (forall s1 s2, Reach byte V D s1 -> Reach byte V D s2 -> idx s1 = idx s2 -> s1 = s2) ->
    Nat.log2_up N <= k.
  Proof.
    intros HN Hpf Hn H Hb Hi. apply Nat.log2_up_le_pow2; [exact HN|].
    exact (frame_states N D (2 ^ k) idx Hpf Hn H Hb Hi).
  Qed.

  (** IL115: no length bound, no finite-state decoder. *)
  Theorem frame_not_finite D : PrefixFree enc L -> (forall N, HasLen N) -> OR D L -> ~ FiniteState byte V D.
  Proof.
    intros Hpf Hn H. apply (unbounded_not_finite byte V W enc view L D H). intros k.
    destruct (frame_ps_ok k Hpf (Hn k)) as (Hl & FL & FP). exists (frame_ps k). split; [unfold frame_ps; rewrite length_map, length_seq; apply le_n|auto].
  Qed.
End Bounds.

(** ** IL116–IL118: the full model *)

Section ObsBounds.
  Variables (W : Type) (enc : W -> bytes) (view : W -> obs) (L : W -> Prop).

  Notation Res := (Res byte obs W enc view L).
  Notation REq := (REq byte obs W enc view L).
  Notation Live := (Live byte obs W enc view L).
  Notation OR := (OnlineRealizes byte obs W enc view).

  (** [L] contains, for every body of length [m], a write with the bytes
      and the observation of [wl b]. *)
  Definition HasBodies (m : nat) : Prop :=
    forall b, length b = m -> exists w, L w /\ enc w = hdr m ++ b /\ view w = (s_POST, [x2f], b).

  Lemma obs_live n c : HasBodies (S n) -> length c = n -> Live (hdr (S n) ++ c).
  Proof.
    intros Hb Hc. right. destruct (Hb (c ++ [x61])) as (w & Hw & E & Ev); [rewrite length_app; cbn; lia|].
    exists [x61], (view w). split; [discriminate|]. exists w. split; [exact Hw|]. split; [|reflexivity].
    rewrite E, app_assoc. reflexivity.
  Qed.

  (** IL116: same length, different body prefixes, different residuals. *)
  Theorem obs_sep n c c' : Coherent enc view L -> HasBodies (S n) -> length c = n -> length c' = n ->
    c <> c' -> ~ REq (hdr (S n) ++ c) (hdr (S n) ++ c').
  Proof.
    intros Hco Hb Hc Hc' Ne H.
    destruct (Hb (c ++ [x61])) as (w & Hw & E & Ev); [rewrite length_app; cbn; lia|].
    destruct (Hb (c' ++ [x61])) as (w2 & Hw2 & E2 & Ev2); [rewrite length_app; cbn; lia|].
    assert (R : Res (hdr (S n) ++ c) [x61] (s_POST, [x2f], c ++ [x61])).
    { exists w. split; [exact Hw|]. split; [rewrite E, app_assoc; reflexivity|exact Ev]. }
    apply H in R as (w' & Hw' & E' & Ev').
    assert (Eb : enc w' = enc w2) by (rewrite E', E2, app_assoc; reflexivity).
    pose proof (Hco w' w2 Hw' Hw2 Eb) as V. rewrite Ev', Ev2 in V. injection V as V.
    apply app_inv_tail in V. exact (Ne V).
  Qed.

  Definition obs_ps (n : nat) : list bytes := map (fun c => hdr (S n) ++ c) (words all_bytes n).

  Lemma obs_ps_ok n : Coherent enc view L -> HasBodies (S n) ->
    length (obs_ps n) = 256 ^ n /\ Forall Live (obs_ps n) /\ ForallOrdPairs (fun p q => ~ REq p q) (obs_ps n).
  Proof.
    intros Hco Hb. unfold obs_ps. split; [rewrite length_map, words_length, all_bytes_length; reflexivity|].
    split.
    - apply Forall_map, Forall_forall. intros c Hc. apply obs_live; [exact Hb|apply (words_len all_bytes), Hc].
    - apply fop_nodup; [apply words_nodup, all_bytes_nodup|]. intros c c' Hc Hc' Ne.
      apply obs_sep; auto; apply (words_len all_bytes); assumption.
  Qed.

  (** IL117: bodies of length [S n] force [256^n] reachable states. *)
  Theorem obs_states n D M (idx : ost D -> nat) : Coherent enc view L -> HasBodies (S n) -> OR D L ->
    (forall s, Reach byte obs D s -> idx s < M) ->
    (forall s1 s2, Reach byte obs D s1 -> Reach byte obs D s2 -> idx s1 = idx s2 -> s1 = s2) -> 256 ^ n <= M.
  Proof.
    intros Hco Hb H Hbd Hi. destruct (obs_ps_ok n Hco Hb) as (Hl & FL & FP). rewrite <- Hl.
    exact (state_count_bound byte obs W enc view L D _ M idx H Hbd Hi FL FP).
  Qed.

  Theorem obs_distinct n D : Coherent enc view L -> HasBodies (S n) -> OR D L ->
    exists sts, length sts = 256 ^ n /\ NoDup sts /\ Forall (fun st => exists s, st = SRun s /\ Reach byte obs D s) sts.
  Proof.
    intros Hco Hb H. destruct (obs_ps_ok n Hco Hb) as (Hl & FL & FP).
    destruct (state_lower_bound byte obs W enc view L D _ H FL FP) as [ND FR].
    exists (map (stat byte obs D) (obs_ps n)). rewrite length_map. auto.
  Qed.

  (** IL118: in bits, [8 n]. *)
  Theorem obs_bits n D k (idx : ost D -> nat) : Coherent enc view L -> HasBodies (S n) -> OR D L ->
    (forall s, Reach byte obs D s -> idx s < 2 ^ k) ->
    (forall s1 s2, Reach byte obs D s1 -> Reach byte obs D s2 -> idx s1 = idx s2 -> s1 = s2) -> 8 * n <= k.
  Proof.
    intros Hco Hb H Hbd Hi. pose proof (obs_states n D (2 ^ k) idx Hco Hb H Hbd Hi) as B.
    replace 256 with (2 ^ 8) in B by reflexivity. rewrite <- Nat.pow_mul_r in B.
    apply (Nat.pow_le_mono_r_iff 2); [lia|exact B].
  Qed.
End ObsBounds.
(** ** IL119: the bounds in each HTTP language

    For each language the separating property is proved in that
    language: prefix-freeness ([ILDecode.recv_code_of]) for the boundary
    model and coherence for the full model, with the writes [wl b] (or
    their trees) as members. *)

Lemma len_body N : length (repeat x61 N) = N.
Proof. apply repeat_length. Qed.

(** The writes [wl b] as members of a language, given their bytes and
    observation. *)
Lemma bodies_of {W : Type} (enc : W -> bytes) (view : W -> obs) (L : W -> Prop) :
  (forall b, exists w, L w /\ enc w = qw_bytes (wl b) /\ view w = qw_view (wl b)) ->
  forall m, HasBodies W enc view L m.
Proof.
  intros H m b Hb. destruct (H b) as (w & Hw & E & Ev). exists w. split; [exact Hw|].
  rewrite E, Ev, wl_bytes, Hb. split; reflexivity.
Qed.

Lemma lens_of {W : Type} (enc : W -> bytes) (view : W -> obs) (L : W -> Prop) :
  (forall b, exists w, L w /\ enc w = qw_bytes (wl b) /\ view w = qw_view (wl b)) ->
  forall N, HasLen W enc L N.
Proof.
  intros H N. destruct (H (repeat x61 N)) as (w & Hw & E & _). exists w. split; [exact Hw|].
  rewrite E, wl_bytes, len_body. reflexivity.
Qed.

Lemma qw_ok_members b : exists w, qw_ok w /\ qw_bytes w = qw_bytes (wl b) /\ qw_view w = qw_view (wl b).
Proof. exists (wl b). split; [apply wl_ok|auto]. Qed.

Lemma sat_members b : exists w, Sat qw_ok w /\ qw_bytes w = qw_bytes (wl b) /\ qw_view w = qw_view (wl b).
Proof. exists (wl b). split; [apply sat_ext, wl_ok|auto]. Qed.

Lemma ilp_members b : exists w, ILp fam_spec w /\ qw_bytes w = qw_bytes (wl b) /\ qw_view w = qw_view (wl b).
Proof. exists (wl b). split; [apply ok_pers_spec, wl_ok|auto]. Qed.

Lemma recv_members b : exists T, RValid T /\ ryield T = qw_bytes (wl b) /\ rview T = qw_view (wl b).
Proof.
  destruct (tree_of_send _ _ (send_sound _ (wl_ok b))) as (T & HT & Ex & Ev & _). exists T. auto.
Qed.

Lemma send_members b : exists T, SendTree T /\ ryield T = qw_bytes (wl b) /\ rview T = qw_view (wl b).
Proof.
  destruct (tree_of_send _ _ (send_sound _ (wl_ok b))) as (T & HT & Ex & Ev & Hc). exists T.
  split; [split; assumption|auto].
Qed.

(** The two separating properties in each language. *)
Definition FrameSep {W : Type} (enc : W -> bytes) (L : W -> Prop) : Prop :=
  PrefixFree enc L /\ forall N, HasLen W enc L N.
Definition ObsSep {W : Type} (enc : W -> bytes) (view : W -> obs) (L : W -> Prop) : Prop :=
  Coherent enc view L /\ forall m, HasBodies W enc view L m.

Lemma seps {W : Type} (enc : W -> bytes) (view : W -> obs) (L : W -> Prop) :
  NonEmpty enc L /\ PrefixFree enc L /\ Coherent enc view L ->
  (forall b, exists w, L w /\ enc w = qw_bytes (wl b) /\ view w = qw_view (wl b)) ->
  FrameSep enc L /\ ObsSep enc view L.
Proof.
  intros (_ & Hpf & Hco) Hm. split; split; auto; [apply (lens_of enc view)|apply bodies_of]; exact Hm.
Qed.

Theorem qw_ok_seps : FrameSep qw_bytes qw_ok /\ ObsSep qw_bytes qw_view qw_ok.
Proof. apply seps; [exact qw_ok_recv_code|exact qw_ok_members]. Qed.

Theorem sat_seps : FrameSep qw_bytes (Sat qw_ok) /\ ObsSep qw_bytes qw_view (Sat qw_ok).
Proof. apply seps; [exact sat_code|exact sat_members]. Qed.

Theorem ilp_seps : FrameSep qw_bytes (ILp fam_spec) /\ ObsSep qw_bytes qw_view (ILp fam_spec).
Proof. apply seps; [exact ilp_code|exact ilp_members]. Qed.

Theorem recv_seps : FrameSep ryield RValid /\ ObsSep ryield rview RValid.
Proof. apply seps; [exact recv_code|exact recv_members]. Qed.

Theorem send_seps : FrameSep ryield SendTree /\ ObsSep ryield rview SendTree.
Proof. apply seps; [exact send_code|exact send_members]. Qed.

(** The bounds, for any language with the two properties, with any
    observation in the boundary model. *)
Theorem frame_bound {W V : Type} (enc : W -> bytes) (L : W -> Prop) (view : W -> V) :
  FrameSep enc L ->
  (forall D, OnlineRealizes byte V W enc view D L -> ~ FiniteState byte V D) /\
  (forall N D k (idx : ost D -> nat), 0 < N -> OnlineRealizes byte V W enc view D L ->
     (forall s, Reach byte V D s -> idx s < 2 ^ k) ->
     (forall s1 s2, Reach byte V D s1 -> Reach byte V D s2 -> idx s1 = idx s2 -> s1 = s2) ->
     N <= 2 ^ k /\ Nat.log2_up N <= k).
Proof.
  intros [Hpf Hn]. split.
  - intros D H. exact (frame_not_finite V W enc view L D Hpf Hn H).
  - intros N D k idx HN H Hb Hi. split.
    + exact (frame_states V W enc view L N D (2 ^ k) idx Hpf (Hn N) H Hb Hi).
    + exact (frame_bits V W enc view L N D k idx HN Hpf (Hn N) H Hb Hi).
Qed.

Theorem obs_bound {W : Type} (enc : W -> bytes) (view : W -> obs) (L : W -> Prop) :
  ObsSep enc view L ->
  forall n D k (idx : ost D -> nat), OnlineRealizes byte obs W enc view D L ->
    (forall s, Reach byte obs D s -> idx s < 2 ^ k) ->
    (forall s1 s2, Reach byte obs D s1 -> Reach byte obs D s2 -> idx s1 = idx s2 -> s1 = s2) ->
    256 ^ n <= 2 ^ k /\ 8 * n <= k.
Proof.
  intros [Hco Hb] n D k idx H Hbd Hi. split.
  - exact (obs_states W enc view L n D (2 ^ k) idx Hco (Hb (S n)) H Hbd Hi).
  - exact (obs_bits W enc view L n D k idx Hco (Hb (S n)) H Hbd Hi).
Qed.

(** The boundary model is not vacuous: with a constant observation the
    canonical language is online realizable. *)
Theorem boundary_online : exists D, OnlineRealizes byte unit qwrite qw_bytes (fun _ => tt) D qw_ok.
Proof.
  apply online_char. destruct qw_ok_recv_code as (H1 & H2 & _). split; [exact H1|]. split; [exact H2|].
  split; [intros w1 w2 _ _ _; reflexivity|].
  exists (fun x => option_map (fun _ => tt) (send_tbl x)). intros x v. destruct v.
  pose proof (qw_ok_table x) as T. destruct (send_tbl x) as [o|] eqn:E; cbn.
  - split; [intros _|intros _; reflexivity]. destruct (proj1 (T o) eq_refl) as (w & Hw & Ex & _).
    exists w. auto.
  - split; [discriminate|]. intros (w & Hw & Ex & _).
    assert (C : exists w', qw_ok w' /\ qw_bytes w' = x /\ qw_view w' = qw_view w) by (exists w; auto).
    apply T in C. discriminate C.
Qed.

(** IL114 for an implementation limit: the canonical writes with bodies of
    at most [N] bytes already need [N] states. *)
Definition qw_upto (N : nat) : qwrite -> Prop := fun w => qw_ok w /\ length (qw_body w) <= N.

Theorem frame_upto {V : Type} (view : qwrite -> V) N D M (idx : ost D -> nat) :
  OnlineRealizes byte V qwrite qw_bytes view D (qw_upto N) ->
  (forall s, Reach byte V D s -> idx s < M) ->
  (forall s1 s2, Reach byte V D s1 -> Reach byte V D s2 -> idx s1 = idx s2 -> s1 = s2) -> N <= M.
Proof.
  intros H Hb Hi. apply (frame_states V qwrite qw_bytes view (qw_upto N) N D M idx); auto.
  - intros w1 w2 s [H1 _] [H2 _]. exact (proj1 (proj2 qw_ok_recv_code) w1 w2 s H1 H2).
  - exists (wl (repeat x61 N)). split; [split; [apply wl_ok|cbn; rewrite len_body; lia]|].
    rewrite wl_bytes, len_body. reflexivity.
Qed.

(** ** IL120: closure *)

Theorem resource_closure :
  (FrameSep qw_bytes qw_ok /\ ObsSep qw_bytes qw_view qw_ok) /\
  (FrameSep qw_bytes (Sat qw_ok) /\ ObsSep qw_bytes qw_view (Sat qw_ok)) /\
  (FrameSep qw_bytes (ILp fam_spec) /\ ObsSep qw_bytes qw_view (ILp fam_spec)) /\
  (FrameSep ryield RValid /\ ObsSep ryield rview RValid) /\
  (FrameSep ryield SendTree /\ ObsSep ryield rview SendTree) /\
  (exists D, OnlineRealizes byte unit qwrite qw_bytes (fun _ => tt) D qw_ok) /\
  (forall D, OnlineRealizes byte unit qwrite qw_bytes (fun _ => tt) D qw_ok -> ~ FiniteState byte unit D) /\
  (forall D, OnlineRealizes byte obs qwrite qw_bytes qw_view D qw_ok -> ~ FiniteState byte obs D) /\
  (forall n D k (idx : ost D -> nat), OnlineRealizes byte obs qwrite qw_bytes qw_view D qw_ok ->
     (forall s, Reach byte obs D s -> idx s < 2 ^ k) ->
     (forall s1 s2, Reach byte obs D s1 -> Reach byte obs D s2 -> idx s1 = idx s2 -> s1 = s2) ->
     8 * n <= k).
Proof.
  split; [exact qw_ok_seps|]. split; [exact sat_seps|]. split; [exact ilp_seps|].
  split; [exact recv_seps|]. split; [exact send_seps|]. split; [exact boundary_online|].
  split; [exact (proj1 (frame_bound qw_bytes qw_ok (fun _ => tt) (proj1 qw_ok_seps)))|].
  split; [exact (proj1 (frame_bound qw_bytes qw_ok qw_view (proj1 qw_ok_seps)))|].
  intros n D k idx H Hb Hi. exact (proj2 (obs_bound qw_bytes qw_view qw_ok (proj2 qw_ok_seps) n D k idx H Hb Hi)).
Qed.
