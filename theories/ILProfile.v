(** * RFC profile reduction and quantifier elimination (IL61–IL70)

    [fam_spec] has one member [be_spec q] for each of the [2^24]
    profiles, and the three layers quantify over every suffix.  Both
    quantifiers go away on the current observation (method, target,
    content):

    - IL61–IL62: an accepting profile is followed by every larger one,
      with the same method, target, content and remainder
      ([be_spec_accept], [be_spec_mono]; from [Main.spec_accept],
      [Mono.Req_mono], [Main.spec_complete]).
    - IL63: [pers_at] and [strong_at] go up the profile order,
      [weak_at] goes down ([pers_up], [strong_up], [weak_down]).
    - IL64: [ILp fam_spec] is the persistent language of [strict] alone
      ([ilp_strict]).
    - IL65: the same for [ILs]; moreover strong and persistent coincide
      on every profile ([strong_pers_spec], [ils_strict], [ils_ilp_spec]).
    - IL66: [ILw fam_spec] is the weak language of [lenient] alone
      ([ilw_lenient]); neither reduction holds the other way round
      ([weak_strict_not_all], [pers_lenient_not_all]).
    - IL67: every profile is suffix-stable on acceptance
      ([be_spec_suffix]).
    - IL68: membership in [ILp fam_spec] is one strict parse of the
      write alone ([ilp_spec_char]); for an arbitrary back end the
      single parse is weaker ([once_not_pers]).
    - IL69: a boolean decision procedure ([ilp_dec], [ilp_dec_ok]).
    - IL70: [rfc_reduction].

    Arbitrary writes: no [qw_ok] premise anywhere. *)

From Stdlib Require Import List Bool Arith Lia Strings.Byte.
From FvHttp Require Import Bytes Spec Exec Grammar Mono SpRun Main Prefix ReqFwd ILCore.
Import ListNotations.

(** ** IL61: what [be_spec] reports *)

Lemma be_spec_accept p x m t b r : be_spec p x = Some (m, t, b, r) ->
  exists rq c, spec p x = OAccept rq r c /\ req_method rq = m /\ req_target rq = t /\ req_body rq = b.
Proof.
  unfold be_spec. destruct (spec p x) as [rq rest c|s|] eqn:E; intros H; try discriminate H.
  injection H as <- <- <- <-. exists rq, c. auto.
Qed.

(** ** IL62: acceptance is monotone in the profile *)

Theorem be_spec_mono p q x v : profile_le p q -> be_spec p x = Some v -> be_spec q x = Some v.
Proof.
  destruct v as [[[m t] b] r]. intros Hle H.
  apply be_spec_accept in H as (rq & c & E & <- & <- & <-).
  apply spec_accept in E. apply (Req_mono p q Hle) in E.
  destruct (spec_complete q _ _ _ _ E) as (rq' & c' & E' & (Hm & Ht & _ & _ & Hb & _)).
  unfold be_spec. rewrite E', Hm, Ht, Hb. reflexivity.
Qed.

(** ** IL67: suffix stability *)

Theorem be_spec_suffix p x y m t b r : be_spec p x = Some (m, t, b, r) -> be_spec p (x ++ y) = Some (m, t, b, r ++ y).
Proof.
  intros H. apply be_spec_accept in H as (rq & c & E & <- & <- & <-).
  unfold be_spec. rewrite (spec_prefix_accept p x y rq r c E). reflexivity.
Qed.

Theorem be_spec_reject p x y : (exists s, spec p x = OReject s) -> be_spec p (x ++ y) = None.
Proof. intros (s & E). unfold be_spec. rewrite (spec_prefix_reject p x y s E). reflexivity. Qed.

(** A back end is suffix-stable when an accepted input stays accepted,
    the same way, under any suffix. *)
Definition SuffixStable (be : backend) : Prop :=
  forall x y m t b r, be x = Some (m, t, b, r) -> be (x ++ y) = Some (m, t, b, r ++ y).

Lemma spec_suffix_stable p : SuffixStable (be_spec p).
Proof. intros x y m t b r. apply be_spec_suffix. Qed.

(** ** IL68: one complete parse instead of every suffix *)

Theorem pers_once be w : SuffixStable be ->
  pers_at be w <-> be (qw_bytes w) = Some (qw_m w, qw_t w, qw_body w, []).
Proof.
  intros Hs. split.
  - intros H. specialize (H []). rewrite app_nil_r in H. exact H.
  - intros H y. exact (Hs _ y _ _ _ _ H).
Qed.

(** Always [pers_at be w] implies the single parse; the converse needs
    suffix stability: a back end that reads the whole input as one
    request satisfies the single parse but is not persistent. *)
Definition be_all : backend := fun x => match x with [] => None | _ => Some ([], [], [], []) end.
Definition w_empty : qwrite := mkQw (fun _ => []) [] [] [] QLen [].

Theorem once_not_pers :
  be_all (qw_bytes w_empty) = Some (qw_m w_empty, qw_t w_empty, qw_body w_empty, []) /\ ~ pers_at be_all w_empty.
Proof.
  split; [reflexivity|]. intros H. specialize (H [x00]). discriminate H.
Qed.

(** ** IL63: direction of each layer along the profile order *)

Theorem pers_up p q w : profile_le p q -> pers_at (be_spec p) w -> pers_at (be_spec q) w.
Proof. intros Hle H y. exact (be_spec_mono p q _ _ Hle (H y)). Qed.

Theorem strong_up p q w : profile_le p q -> strong_at (be_spec p) w -> strong_at (be_spec q) w.
Proof.
  intros Hle [Hw Ha]. split.
  - intros y. specialize (Hw y). specialize (Ha y).
    destruct (be_spec p (qw_bytes w ++ y)) as [v|] eqn:E; [|contradiction].
    rewrite (be_spec_mono p q _ _ Hle E). exact Hw.
  - intros y. specialize (Ha y). destruct (be_spec p (qw_bytes w ++ y)) as [v|] eqn:E; [|contradiction].
    rewrite (be_spec_mono p q _ _ Hle E). discriminate.
Qed.

Theorem weak_down p q w : profile_le p q -> weak_at (be_spec q) w -> weak_at (be_spec p) w.
Proof.
  intros Hle H y. specialize (H y).
  destruct (be_spec p (qw_bytes w ++ y)) as [v|] eqn:E; [|exact I].
  rewrite (be_spec_mono p q _ _ Hle E) in H. exact H.
Qed.

(** ** IL64: persistent, all profiles = [strict] *)

Theorem ilp_strict w : ILp fam_spec w <-> pers_at (be_spec strict) w.
Proof.
  split; [intros H; exact (H strict)|]. intros H q. exact (pers_up strict q w (profile_le_strict q) H).
Qed.

(** ** IL65: strong, all profiles = [strict]; and strong = persistent *)

Theorem strong_pers_spec p w : strong_at (be_spec p) w <-> pers_at (be_spec p) w.
Proof.
  split.
  - intros [Hw Ha]. apply (pers_once _ w (spec_suffix_stable p)).
    specialize (Hw []). specialize (Ha []). rewrite app_nil_r in Hw, Ha.
    destruct (be_spec p (qw_bytes w)) as [[[[m t] b] r]|]; [|contradiction].
    destruct Hw as (-> & -> & -> & [->| ->]); reflexivity.
  - intros H. split; intros y; rewrite (H y); [repeat split; auto|discriminate].
Qed.

Theorem ils_strict w : ILs fam_spec w <-> strong_at (be_spec strict) w.
Proof.
  split; [intros H; exact (H strict)|]. intros H q. exact (strong_up strict q w (profile_le_strict q) H).
Qed.

Theorem ils_ilp_spec w : ILs fam_spec w <-> ILp fam_spec w.
Proof. rewrite ils_strict, ilp_strict. apply strong_pers_spec. Qed.

(** ** IL66: weak, all profiles = [lenient] *)

Theorem ilw_lenient w : ILw fam_spec w <-> weak_at (be_spec lenient) w.
Proof.
  split; [intros H; exact (H lenient)|]. intros H q. exact (weak_down q lenient w (profile_le_lenient q) H).
Qed.

(** Neither reduction can be swapped.  [w_lf]: a method field that
    contains a whole request line ending in bare LF.  [strict] rejects
    it, so it is weak for [strict], but [lenient] reads method [GET]. *)
Definition m_lf : bytes := [x47; x45; x54; x20; x2f; x20; x48; x54; x54; x50; x2f; x31; x2e; x30; x0a; x0a].
Definition w_lf : qwrite := mkQw (fun _ => []) m_lf [x2f] [] QLen [].

Theorem weak_strict_not_all : weak_at (be_spec strict) w_lf /\ ~ ILw fam_spec w_lf.
Proof.
  split.
  - intros y. rewrite be_spec_reject; [exact I|]. exists 400. vm_compute. reflexivity.
  - intros H. specialize (H lenient []). change (rcv fam_spec lenient) with (be_spec lenient) in H.
    rewrite app_nil_r in H.
    assert (E : exists r, be_spec lenient (qw_bytes w_lf) = Some ([x47; x45; x54], [x2f], [], r))
      by (eexists; vm_compute; reflexivity).
    destruct E as (r & E). rewrite E in H. destruct H as (Hm & _). discriminate Hm.
Qed.

(** [w_ctl]: a field value with a CTL octet.  [lenient] reads it
    persistently, [strict] rejects it. *)
Definition w_ctl : qwrite :=
  mkQw (fun _ => []) [x47; x45; x54] [x2f] [(s_host, [x61]); ([x78], [x61; x01])] QLen [].

Theorem pers_lenient_not_all : pers_at (be_spec lenient) w_ctl /\ ~ ILp fam_spec w_ctl.
Proof.
  split.
  - apply (pers_once _ _ (spec_suffix_stable lenient)). vm_compute. reflexivity.
  - intros H. pose proof (proj1 (ilp_strict w_ctl) H) as H1. specialize (H1 []). rewrite app_nil_r in H1.
    assert (E : be_spec strict (qw_bytes w_ctl) = None) by (vm_compute; reflexivity). congruence.
Qed.

(** ** IL68: quantifier elimination *)

Theorem ilp_spec_char w :
  ILp fam_spec w <-> be_spec strict (qw_bytes w) = Some (qw_m w, qw_t w, qw_body w, []).
Proof. rewrite ilp_strict. apply pers_once, spec_suffix_stable. Qed.

Theorem ils_spec_char w :
  ILs fam_spec w <-> be_spec strict (qw_bytes w) = Some (qw_m w, qw_t w, qw_body w, []).
Proof. rewrite ils_ilp_spec. apply ilp_spec_char. Qed.

(** The weak layer keeps one quantifier: on the write alone, [lenient]
    either accepts (then exactly, with nothing left), rejects (then
    every extension is rejected), or waits for more input, and only in
    the last case does the suffix matter. *)
Theorem ilw_spec_cases w :
  ILw fam_spec w <->
  match spec lenient (qw_bytes w) with
  | OAccept rq r _ => req_method rq = qw_m w /\ req_target rq = qw_t w /\ req_body rq = qw_body w /\ r = []
  | OReject _ => True
  | ONeedMore => weak_at (be_spec lenient) w
  end.
Proof.
  rewrite ilw_lenient. destruct (spec lenient (qw_bytes w)) as [rq r c|s|] eqn:E.
  - assert (B : be_spec lenient (qw_bytes w) = Some (req_method rq, req_target rq, req_body rq, r))
      by (unfold be_spec; rewrite E; reflexivity).
    split.
    + intros H. pose proof (H [x00]) as H0. rewrite (be_spec_suffix _ _ _ _ _ _ _ B) in H0.
      destruct H0 as (Hm & Ht & Hb & [Hr|Hr]).
      * repeat split; auto. destruct r; [reflexivity|]. apply (f_equal (@length byte)) in Hr.
        rewrite length_app in Hr. cbn in Hr. lia.
      * destruct r; discriminate Hr.
    + intros (Hm & Ht & Hb & ->) y. rewrite (be_spec_suffix _ _ _ _ _ _ _ B). auto.
  - split; [intros _; exact I|]. intros _ y. rewrite be_spec_reject; [exact I|]. exists s. exact E.
  - tauto.
Qed.

(** ** IL69: deciding membership *)

Definition ilp_dec (w : qwrite) : bool :=
  match be_spec strict (qw_bytes w) with
  | Some (m, t, b, r) =>
      bytes_eqb m (qw_m w) && bytes_eqb t (qw_t w) && bytes_eqb b (qw_body w) &&
      match r with [] => true | _ => false end
  | None => false
  end.

Theorem ilp_dec_ok w : ilp_dec w = true <-> ILp fam_spec w.
Proof.
  rewrite ilp_spec_char. unfold ilp_dec. destruct (be_spec strict (qw_bytes w)) as [[[[m t] b] r]|].
  - rewrite !andb_true_iff, !bytes_eqb_eq. split.
    + intros (((-> & ->) & ->) & Hr). destruct r; [reflexivity|discriminate Hr].
    + intros H. injection H as -> -> -> ->. auto.
  - split; discriminate.
Qed.

Corollary ils_dec_ok w : ilp_dec w = true <-> ILs fam_spec w.
Proof. rewrite ils_ilp_spec. apply ilp_dec_ok. Qed.

Lemma ilp_dec_ctl : ilp_dec w_ctl = false.
Proof. vm_compute. reflexivity. Qed.

(** ** IL70: summary *)

Theorem rfc_reduction :
  (* persistent and strong: [strict] alone, one parse, decidable *)
  (forall w, ILp fam_spec w <-> pers_at (be_spec strict) w) /\
  (forall w, ILs fam_spec w <-> strong_at (be_spec strict) w) /\
  (forall w, ILs fam_spec w <-> ILp fam_spec w) /\
  (forall w, ILp fam_spec w <-> be_spec strict (qw_bytes w) = Some (qw_m w, qw_t w, qw_body w, [])) /\
  (forall w, ilp_dec w = true <-> ILp fam_spec w) /\
  (* weak: [lenient] alone *)
  (forall w, ILw fam_spec w <-> weak_at (be_spec lenient) w) /\
  (* the representatives cannot be exchanged *)
  (weak_at (be_spec strict) w_lf /\ ~ ILw fam_spec w_lf) /\
  (pers_at (be_spec lenient) w_ctl /\ ~ ILp fam_spec w_ctl) /\
  (* the single parse needs suffix stability *)
  (forall be w, SuffixStable be -> (pers_at be w <-> be (qw_bytes w) = Some (qw_m w, qw_t w, qw_body w, []))) /\
  (forall p, SuffixStable (be_spec p)).
Proof.
  split; [exact ilp_strict|]. split; [exact ils_strict|]. split; [exact ils_ilp_spec|].
  split; [exact ilp_spec_char|]. split; [exact ilp_dec_ok|]. split; [exact ilw_lenient|].
  split; [exact weak_strict_not_all|]. split; [exact pers_lenient_not_all|].
  split; [exact pers_once|exact spec_suffix_stable].
Qed.
