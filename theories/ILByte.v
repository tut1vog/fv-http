(** * Byte languages of the interoperability layers (IL11–IL20, HTTP part)

    [ILCode] with [qw_bytes] as the encoding and [qw_view] as the
    observation.  A back end is a decoder ([dec_of]); [ILCore.pers_at] is
    [ILCode.dpers] ([pers_at_dpers]).

    - IL11: [BLp B], the bytes of the persistent language.
    - IL12–IL14: for a non-empty family, [ILp B] is coherent
      ([ilp_coherent]) and prefix-free ([ilp_prefix_free],
      [blp_prefix_free] on bytes); with [WF B] its codewords are non-empty
      ([ilp_nonempty]).  Only one member is used in each proof.
    - IL15–IL16: unique decodability, twice: through the code properties
      ([ilp_ud_code], via [ILCode.code_ud]) and through the stream
      theorem of IL-I ([ilp_ud_exact], via [ILCore.ilp_exact]).
    - Uniqueness is of observations, not of writes: two different writes
      with the same bytes and observation lie in one [ILp]
      ([ilp_writes_not_unique]).
    - IL17: [ILs B] is coherent and has non-empty codewords
      ([ils_coherent], [ils_nonempty]) but need not be prefix-free
      ([ils_not_prefix_free]); [ILw B] need not be coherent or prefix-free
      ([ilw_not_coherent], [ilw_not_prefix_free]).
    - Instance: the writer's own writes [qw_ok] form a non-empty coherent
      prefix code that is uniquely decodable ([qw_ok_code]), read off
      [ILCore.ok_pers_spec]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd ReqFwdDev Refine ILCore ILWitness ILCode.
Import ListNotations.

Definition obs3 := (bytes * bytes * bytes)%type.

(** A back end as a decoder. *)
Definition dec_of (be : backend) : dec byte obs3 := fun x =>
  match be x with Some (m, t, b, r) => Some ((m, t, b), r) | None => None end.

Lemma pers_at_dpers be w : pers_at be w <-> dpers qw_bytes qw_view (dec_of be) w.
Proof.
  unfold pers_at, dpers, dec_of, qw_view. split.
  - intros H y. rewrite H. reflexivity.
  - intros H y. specialize (H y). destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|]; [|discriminate].
    injection H as -> -> -> ->. reflexivity.
Qed.

Lemma strong_at_dstrong be w : strong_at be w -> dstrong qw_bytes qw_view (dec_of be) w.
Proof.
  intros [Hw Ha] y. specialize (Hw y). specialize (Ha y). unfold dec_of.
  destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|]; [|congruence].
  destruct Hw as (-> & -> & -> & Hr). exists r. auto.
Qed.

(** A member of the family realizes the persistent language. *)
Lemma ilp_realizes B i : rcv B i [] = None -> Realizes qw_bytes qw_view (dec_of (rcv B i)) (ILp B).
Proof.
  intros Hn. split; [unfold dec_of; rewrite Hn; reflexivity|].
  intros w Hw. apply (proj1 (pers_at_dpers (rcv B i) w)), Hw.
Qed.

(** The member need not be well-formed for the relational form without
    the empty-input clause: prefix freedom and coherence use only the
    persistent reading. *)
Lemma ilp_rel B i : forall x o1 o2, dec_of (rcv B i) x = o1 -> dec_of (rcv B i) x = o2 -> o1 = o2.
Proof. intros x o1 o2 E1 E2. congruence. Qed.

(** ** IL11 *)

Definition BLp (B : family) : bytes -> Prop := blang qw_bytes (ILp B).

(** ** IL12–IL14 *)

Theorem ilp_coherent B (i : ix B) : Coherent qw_bytes qw_view (ILp B).
Proof.
  intros w1 w2 H1 H2 E. pose proof (H1 i []) as E1. pose proof (H2 i []) as E2.
  rewrite E in E1. rewrite E1 in E2. injection E2. intros. unfold qw_view. congruence.
Qed.

Theorem ilp_nonempty B (i : ix B) : WF B -> NonEmpty qw_bytes (ILp B).
Proof.
  intros Hn w Hw E. pose proof (Hw i []) as E1. rewrite E in E1. cbn in E1.
  rewrite (Hn i) in E1. discriminate.
Qed.

Theorem ilp_prefix_free B (i : ix B) : PrefixFree qw_bytes (ILp B).
Proof.
  intros w1 w2 s H1 H2 E. pose proof (H1 i s) as E1. pose proof (H2 i []) as E2.
  rewrite <- E, app_nil_r in E2. rewrite E1 in E2. congruence.
Qed.

Corollary blp_prefix_free B (i : ix B) : BPrefixFree (BLp B).
Proof. apply (proj1 (prefix_free_blang _ _ qw_bytes (ILp B))), (ilp_prefix_free B i). Qed.

(** The conjecture as stated: a codeword followed by [s] is a codeword
    only if [s] is empty, and then the observations agree. *)
Corollary ilp_prefix_view B (i : ix B) w1 w2 s :
  ILp B w1 -> ILp B w2 -> qw_bytes w1 ++ s = qw_bytes w2 -> s = [] /\ qw_view w1 = qw_view w2.
Proof.
  intros H1 H2 E. assert (Hs : s = []) by exact (ilp_prefix_free B i w1 w2 s H1 H2 E). split; [exact Hs|].
  subst s. rewrite app_nil_r in E. exact (ilp_coherent B i w1 w2 H1 H2 E).
Qed.

(** ** IL15–IL16: unique decodability, two proofs *)

(** Through the code properties. *)
Theorem ilp_ud_code B (i : ix B) : WF B -> UD qw_bytes qw_view (ILp B).
Proof.
  intros Hn. apply code_ud; [apply (ilp_nonempty B i Hn)|apply (ilp_prefix_free B i)|apply (ilp_coherent B i)].
Qed.

(** Through [ILCore.ilp_exact]: the member reads both sequences in full,
    from the same bytes. *)
Theorem ilp_ud_exact B (i : ix B) : WF B -> UD qw_bytes qw_view (ILp B).
Proof.
  intros Hn ws1 ws2 F1 F2 E. set (n := length ws1 + length ws2).
  pose proof (ilp_exact B i n ws1 Hn F1 ltac:(unfold n; lia)) as X1.
  pose proof (ilp_exact B i n ws2 Hn F2 ltac:(unfold n; lia)) as X2.
  unfold observed, forwarded in X1, X2. change (encs qw_bytes ws1 = encs qw_bytes ws2) in E.
  unfold encs in E. change (flat_map qw_bytes ws1) with (qstream ws1) in E.
  change (flat_map qw_bytes ws2) with (qstream ws2) in E. rewrite E in X1. congruence.
Qed.

(** Unique decodability is of observations: two different writes, same
    bytes and observation, both persistent for [be_keep]. *)
Definition w0h : qwrite := mkQw (fun _ => [x41]) [x47] [x2f] [] QLen [].

Theorem ilp_writes_not_unique :
  ILp (fone be_keep) w0 /\ ILp (fone be_keep) w0h /\
  qw_bytes w0 = qw_bytes w0h /\ qw_view w0 = qw_view w0h /\ w0 <> w0h.
Proof.
  assert (Eb : qw_bytes w0h = qw_bytes w0) by reflexivity.
  split; [intros i; apply keep_pers|]. split.
  - intros i y. change (rcv (fone be_keep) i) with be_keep. rewrite Eb. exact (keep_pers y).
  - split; [symmetry; exact Eb|split; [reflexivity|]].
    intros H. apply (f_equal (fun w => qw_hx w 0)) in H. discriminate H.
Qed.

(** ** IL17: the weaker layers *)

Theorem ils_coherent B (i : ix B) : Coherent qw_bytes qw_view (ILs B).
Proof. apply (strong_coherent byte obs3 qwrite qw_bytes qw_view (dec_of (rcv B i))). intros w H. apply strong_at_dstrong, H. Qed.

Theorem ils_nonempty B (i : ix B) : WF B -> NonEmpty qw_bytes (ILs B).
Proof.
  intros Hn. apply (strong_nonempty byte obs3 qwrite qw_bytes qw_view (dec_of (rcv B i))).
  - unfold dec_of. rewrite (Hn i). reflexivity.
  - intros w H. apply strong_at_dstrong, H.
Qed.

(** [w0] followed by an empty chunked body: same observation, and its
    bytes extend those of [w0]. *)
Definition w0c : qwrite := mkQw (fun _ => []) [x47] [x2f] [] (QChunk [] []) [].

Lemma w0c_ext : exists s, s <> [] /\ qw_bytes w0c = qw_bytes w0 ++ s.
Proof. eexists. split; [|vm_compute; reflexivity]. discriminate. Qed.

(** A member that reads [w0] and closes accepts both; the strong
    language is not prefix-free. *)
Theorem ils_not_prefix_free :
  WF (fone be_cut) /\ ILs (fone be_cut) w0 /\ ILs (fone be_cut) w0c /\ ~ PrefixFree qw_bytes (ILs (fone be_cut)).
Proof.
  destruct w0c_ext as (s & Hs & E).
  assert (H0 : ILs (fone be_cut) w0) by (intros i; apply cut_strong).
  assert (Hc : ILs (fone be_cut) w0c).
  { intros i. split.
    - intros y. change (rcv (fone be_cut) i) with be_cut. rewrite E, <- app_assoc. unfold be_cut. rewrite strip_app. auto.
    - intros y. change (rcv (fone be_cut) i) with be_cut. rewrite E, <- app_assoc. unfold be_cut. rewrite strip_app. discriminate. }
  split; [apply WF_one, cut_nil|]. split; [exact H0|split; [exact Hc|]].
  intros H. apply Hs, (H w0 w0c s H0 Hc (eq_sym E)).
Qed.

(** Same bytes, different content: a chunked write carries its content
    in [qw_body], which [qw_bytes] does not read when the framing is
    chunked; the writer's [qw_ok] excludes this, the weak language of a
    member that refuses everything does not. *)
Definition wc1 : qwrite := mkQw (fun _ => []) [x47] [x2f] [] (QChunk [] []) [].
Definition wc2 : qwrite := mkQw (fun _ => []) [x47] [x2f] [] (QChunk [] []) [x41].

Theorem ilw_not_coherent :
  WF (fone be_rej) /\ ~ Coherent qw_bytes qw_view (ILw (fone be_rej)).
Proof.
  split; [apply WF_one; reflexivity|]. intros H.
  assert (E : qw_view wc1 = qw_view wc2) by (apply H; [intros i y; exact I|intros i y; exact I|reflexivity]).
  discriminate E.
Qed.

(** [w0] with one more content byte: its bytes extend those of [w0]. *)
Definition w0b : qwrite := mkQw (fun _ => []) [x47] [x2f] [] QLen [x41].

Theorem ilw_not_prefix_free : ~ PrefixFree qw_bytes (ILw (fone be_rej)).
Proof.
  intros H. assert (E : [x41] = []).
  { apply (H w0 w0b); [intros i y; exact I|intros i y; exact I|vm_compute; reflexivity]. }
  discriminate E.
Qed.

(** ** Instance: the writer's writes *)

Theorem qw_ok_code :
  NonEmpty qw_bytes qw_ok /\ PrefixFree qw_bytes qw_ok /\ Coherent qw_bytes qw_view qw_ok /\
  UD qw_bytes qw_view qw_ok.
Proof.
  pose (i := strict : ix fam_spec).
  assert (S : forall w, qw_ok w -> ILp fam_spec w) by exact ok_pers_spec.
  assert (Hne := ilp_nonempty fam_spec i WF_spec).
  assert (Hpf := ilp_prefix_free fam_spec i).
  assert (Hco := ilp_coherent fam_spec i).
  split; [|split; [|split]].
  - intros w Hw. apply Hne, S, Hw.
  - intros w1 w2 s H1 H2. apply Hpf; apply S; assumption.
  - intros w1 w2 H1 H2. apply Hco; apply S; assumption.
  - apply code_ud.
    + intros w Hw. apply Hne, S, Hw.
    + intros w1 w2 s H1 H2. apply Hpf; apply S; assumption.
    + intros w1 w2 H1 H2. apply Hco; apply S; assumption.
Qed.
