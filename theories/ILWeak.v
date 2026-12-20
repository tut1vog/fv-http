(** * The weak language as a language of prefixes (IL131–IL140)

    [ILProfile.ilw_spec_cases] left one branch open: when [lenient]
    waits for more input on the write alone, membership in
    [ILw fam_spec] still quantifies over every suffix.  This file says
    what that quantifier means.

    The theory is first stated for an abstract three-valued decoder
    [f : list A -> tri A V] ([TAcc v r]: accepted, read [v], [r] left;
    [TRej]: rejected; [TMore]: needs more input), with four properties,
    each one a lemma about [spec] already in the development:

    - [AccStable]: acceptance survives any suffix, which is appended to
      the remainder ([Prefix.spec_prefix_accept]);
    - [RejStable]: rejection survives any suffix ([Prefix.spec_prefix_reject]);
    - [Sfx]: the remainder is a suffix of the input ([SpecStructure.spec_suffix]);
    - [Trim]: the consumed prefix alone is accepted with nothing left
      ([SpecStructure.spec_cps]).

    Three notions are kept apart:

    - [Pending x]: the decoder has no final result on [x] ([TMore]);
    - [Ext x]: some extension of [x] is accepted with nothing left
      ([Full]); [Dead x] is its negation;
    - [Doomed x]: no extension of [x] is accepted at all.

    - IL131 (audit): under [AccStable] the close disjunct of [weak_at]
      never helps: weak means every accepting extension reads the view
      and stops exactly at the boundary ([weak_exact], [weak_close_redundant]).
    - IL132: prefix closure [PrefL] of a language: inclusion, closure,
      idempotence ([pref_incl], [pref_closed], [pref_idem]); [Ext] is the
      prefix closure of [Full], and the IL-III residual [ILResidual.Ext]
      of [Full] is its proper part ([ext_residual]).
    - IL133: [Full], [Ext], [Dead], [Doomed]; [Dead] and [Doomed] are
      closed under extension; [Doomed] implies [Dead] ([doomed_dead]).
    - IL134: an accepted input is extendable iff nothing is left
      ([acc_ext]); an accepted message with bytes left is dead but not
      doomed ([leftover_dead]); an extendable input that is not complete
      is pending ([ext_pending]).
    - IL135: rejection implies doomed ([rej_doomed]); doomed is exactly
      dead and not accepted ([doomed_iff]); dead does not imply rejected
      ([http_leftover]).
    - IL136: on a pending input, dead and doomed coincide
      ([pending_dead_doomed]); pending does not imply extendable
      ([sep_live]); [Live] names the missing property.
    - IL137: [weak_char]: weak iff (accepted exactly, with the view) or
      doomed; [weak_cases]: the three-way form, whose pending branch is
      [Dead]; [weak_live]: under [Live] one parse decides.  For HTTP:
      [ilw_char], [ilw_pers_or_doomed], [ilw_cases].
    - IL138: weak membership is decidable iff deadness of pending inputs
      is ([weak_dec_of], [dead_dec_of]); weak is a universal statement
      over a decidable matrix ([weak_pi1], [wok_dec]); for HTTP a
      decision procedure parameterised by a deadness oracle ([ilw_b],
      [ilw_b_ok]) and, under [Live], with none ([ilw_live_dec]).
    - IL139: each of the four properties is needed: one decoder per
      property, satisfying the other three, on which a characterization
      fails ([sep_acc], [sep_trim], [sep_rej], [sep_sfx]); [sep_live].
    - IL140: [weak_closure].

    Open: whether [spec lenient] satisfies [Live], and, failing that,
    whether [Dead] is decidable on its pending inputs.  Nothing here
    assumes either.  No axioms, no [qw_ok] premise, SD untouched. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpecStructure ReqFwd ILCore ILProfile.
From FvHttp Require Prefix ILResidual.
Import ListNotations.

(** ** Abstract three-valued decoders *)

Inductive tri (A V : Type) : Type :=
| TAcc (v : V) (r : list A)
| TRej
| TMore.
Arguments TAcc {A V}.
Arguments TRej {A V}.
Arguments TMore {A V}.

(** ** IL132: prefix closure of a language of strings *)

Section Pref.
  Context {A : Type}.

  Definition PrefL (L : list A -> Prop) (x : list A) : Prop := exists y, L (x ++ y).

  Lemma pref_incl L x : L x -> PrefL L x.
  Proof. intros H. exists []. rewrite app_nil_r. exact H. Qed.

  Lemma pref_closed L x y : PrefL L (x ++ y) -> PrefL L x.
  Proof. intros (z & H). exists (y ++ z). rewrite app_assoc. exact H. Qed.

  Lemma pref_idem L x : PrefL (PrefL L) x <-> PrefL L x.
  Proof.
    split.
    - intros (y & z & H). exists (y ++ z). rewrite app_assoc. exact H.
    - apply pref_incl.
  Qed.

  Lemma pref_nil L : PrefL L [] <-> exists x, L x.
  Proof. split; intros (x & H); exists x; exact H. Qed.
End Pref.

Section Abstract.
  Context {A V : Type}.
  Variable f : list A -> tri A V.

  Definition AccStable : Prop := forall x y v r, f x = TAcc v r -> f (x ++ y) = TAcc v (r ++ y).
  Definition RejStable : Prop := forall x y, f x = TRej -> f (x ++ y) = TRej.
  Definition Sfx : Prop := forall z v r, f z = TAcc v r -> exists u, z = u ++ r.
  Definition Trim : Prop := forall z v r u, f z = TAcc v r -> z = u ++ r -> f u = TAcc v [].

  (** [weak_at] for one decoder and one (input, view) pair. *)
  Definition Weak (x : list A) (v : V) : Prop :=
    forall y, match f (x ++ y) with
              | TAcc v' r => v' = v /\ (r = y \/ r = [])
              | _ => True
              end.

  (** ** IL133: the notions *)

  Definition Pending (x : list A) : Prop := f x = TMore.
  Definition Full (x : list A) : Prop := exists v, f x = TAcc v [].
  Definition Ext (x : list A) : Prop := PrefL Full x.
  Definition Dead (x : list A) : Prop := ~ Ext x.
  Definition Doomed (x : list A) : Prop := forall y v r, f (x ++ y) <> TAcc v r.
  (** Every pending input can still be completed. *)
  Definition Live : Prop := forall x, Pending x -> Ext x.

  Lemma full_ext x : Full x -> Ext x.
  Proof. apply pref_incl. Qed.

  Lemma ext_closed x y : Ext (x ++ y) -> Ext x.
  Proof. apply pref_closed. Qed.

  Lemma dead_closed x y : Dead x -> Dead (x ++ y).
  Proof. intros H E. exact (H (ext_closed _ _ E)). Qed.

  Lemma doomed_closed x y : Doomed x -> Doomed (x ++ y).
  Proof. intros H z v r E. apply (H (y ++ z) v r). rewrite app_assoc. exact E. Qed.

  Theorem doomed_dead x : Doomed x -> Dead x.
  Proof. intros H (y & v & E). exact (H y v [] E). Qed.

  (** The IL-III residual of [Full] (with the identity encoding) is the
      part of [Ext] reached by a non-empty extension. *)
  Theorem ext_residual x :
    Ext x <-> Full x \/ ILResidual.Ext A unit (list A) (fun z => z) (fun _ => tt) Full x.
  Proof.
    split.
    - intros ([|b y] & v & E).
      + left. exists v. rewrite app_nil_r in E. exact E.
      + right. exists (b :: y), tt. split; [discriminate|]. exists (x ++ b :: y).
        split; [exists v; exact E|split; reflexivity].
    - intros [H|(z & u & _ & w & Hw & Ew & _)].
      + apply full_ext, H.
      + exists z. cbn in Ew. rewrite <- Ew. exact Hw.
  Qed.

  (** ** IL131: the close disjunct is redundant *)

  Theorem weak_exact (a : A) : AccStable -> forall x v,
    Weak x v <-> forall y v' r, f (x ++ y) = TAcc v' r -> v' = v /\ r = y.
  Proof.
    intros HA x v. split.
    - intros H y v' r E. pose proof (H (y ++ [a])) as H1.
      rewrite app_assoc, (HA _ [a] _ _ E) in H1. destruct H1 as (-> & [Hr|Hr]); split; auto.
      + apply app_inv_tail in Hr. exact Hr.
      + apply app_eq_nil in Hr as [_ Hr]. discriminate Hr.
    - intros H y. destruct (f (x ++ y)) as [v' r| |] eqn:E; auto.
      destruct (H y v' r E) as (-> & ->). auto.
  Qed.

  (** ** IL134: acceptance, remainder and extension *)

  Theorem acc_ext : AccStable -> forall x v r, f x = TAcc v r -> (Ext x <-> r = []).
  Proof.
    intros HA x v r E. split.
    - intros (y & v' & E'). rewrite (HA _ y _ _ E) in E'. injection E' as _ Hr.
      apply app_eq_nil in Hr as [-> _]. reflexivity.
    - intros ->. exists [], v. rewrite app_nil_r. exact E.
  Qed.

  Theorem acc_not_doomed x v r : f x = TAcc v r -> ~ Doomed x.
  Proof. intros E H. apply (H [] v r). rewrite app_nil_r. exact E. Qed.

  (** A complete message followed by more bytes: no extension is
      complete, yet the decoder accepts. *)
  Theorem leftover_dead : AccStable -> forall x v b r, f x = TAcc v (b :: r) -> Dead x /\ ~ Doomed x.
  Proof.
    intros HA x v b r E. split.
    - intros H. apply (proj1 (acc_ext HA x v _ E)) in H. discriminate H.
    - exact (acc_not_doomed x v _ E).
  Qed.

  Theorem ext_pending : AccStable -> RejStable -> forall x, Ext x -> ~ Full x -> Pending x.
  Proof.
    intros HA HR x (y & v & E) Hn. unfold Pending. destruct (f x) as [v' r| |] eqn:F.
    - rewrite (HA _ y _ _ F) in E. injection E as _ Hr. apply app_eq_nil in Hr as [-> _].
      exfalso. apply Hn. exists v'. exact F.
    - rewrite (HR _ y F) in E. discriminate E.
    - reflexivity.
  Qed.

  Theorem acc_boundary : Trim -> forall x y v, f (x ++ y) = TAcc v y -> f x = TAcc v [].
  Proof. intros HT x y v E. exact (HT _ _ _ x E eq_refl). Qed.

  (** ** IL135: rejection and the absence of extensions *)

  Theorem rej_doomed : RejStable -> forall x, f x = TRej -> Doomed x.
  Proof. intros HR x E y v r E'. rewrite (HR _ y E) in E'. discriminate E'. Qed.

  Corollary rej_dead : RejStable -> forall x, f x = TRej -> Dead x.
  Proof. intros HR x E. exact (doomed_dead _ (rej_doomed HR x E)). Qed.

  Theorem doomed_iff : AccStable -> Sfx -> Trim -> forall x,
    Doomed x <-> Dead x /\ forall v r, f x <> TAcc v r.
  Proof.
    intros HA HS HT x. split.
    - intros H. split; [exact (doomed_dead _ H)|]. intros v r E. apply (H [] v r). rewrite app_nil_r. exact E.
    - intros (Hd & Hn) y v r E. destruct (HS _ _ _ E) as (u & Eu).
      pose proof (HT _ _ _ u E Eu) as Fu.
      destruct (app_eq_app _ _ _ _ Eu) as (l & [(E1 & _)|(E1 & _)]).
      + (* [x ++ y = (u ++ l) ++ ...]: [x] is a prefix of the consumed part... *)
        (* [E1 : x = u ++ l] *)
        apply (Hn v l). rewrite E1. rewrite (HA _ l _ _ Fu). reflexivity.
      + (* [E1 : u = x ++ l] *)
        apply Hd. exists l, v. rewrite <- E1. exact Fu.
  Qed.

  (** ** IL136: what [TMore] means *)

  Theorem pending_dead_doomed : AccStable -> Sfx -> Trim -> forall x, Pending x -> (Dead x <-> Doomed x).
  Proof.
    intros HA HS HT x P. rewrite (doomed_iff HA HS HT x). split.
    - intros H. split; [exact H|]. intros v r E. unfold Pending in P. congruence.
    - intros [H _]. exact H.
  Qed.

  Theorem pending_ext_not_doomed x : Ext x -> ~ Doomed x.
  Proof. intros H D. exact (doomed_dead _ D H). Qed.

  (** ** IL137: the characterization *)

  Theorem weak_char (a : A) : AccStable -> Trim -> forall x v,
    Weak x v <-> f x = TAcc v [] \/ Doomed x.
  Proof.
    intros HA HT x v. rewrite (weak_exact a HA). split.
    - intros H. destruct (f x) as [v' r| |] eqn:F.
      + left. pose proof (H [] v' r) as H0. rewrite app_nil_r in H0. destruct (H0 F) as (-> & ->). reflexivity.
      + right. intros y v' r E. destruct (H y v' r E) as (-> & ->).
        rewrite (HT _ _ _ x E eq_refl) in F. discriminate F.
      + right. intros y v' r E. destruct (H y v' r E) as (-> & ->).
        rewrite (HT _ _ _ x E eq_refl) in F. discriminate F.
    - intros [F|D] y v' r E.
      + rewrite (HA _ y _ _ F) in E. injection E as <- <-. auto.
      + destruct (D y v' r E).
  Qed.

  Theorem weak_cases (a : A) : AccStable -> RejStable -> Sfx -> Trim -> forall x v,
    Weak x v <->
    match f x with
    | TAcc v' r => v' = v /\ r = []
    | TRej => True
    | TMore => Dead x
    end.
  Proof.
    intros HA HR HS HT x v. rewrite (weak_char a HA HT). destruct (f x) as [v' r| |] eqn:F.
    - split.
      + intros [E|D]; [injection E as -> ->; auto|destruct (acc_not_doomed x v' r F D)].
      + intros (-> & ->). left. reflexivity.
    - split; [intros _; exact I|]. intros _. right. exact (rej_doomed HR x F).
    - split.
      + intros [E|D]; [discriminate E|exact (doomed_dead _ D)].
      + intros D. right. exact (proj1 (pending_dead_doomed HA HS HT x F) D).
  Qed.

  Theorem weak_pending (a : A) : AccStable -> RejStable -> Sfx -> Trim -> forall x v,
    Pending x -> (Weak x v <-> Dead x).
  Proof. intros HA HR HS HT x v P. rewrite (weak_cases a HA HR HS HT x v), P. reflexivity. Qed.

  Theorem weak_live (a : A) : AccStable -> RejStable -> Sfx -> Trim -> Live -> forall x v,
    Weak x v <-> f x = TAcc v [] \/ f x = TRej.
  Proof.
    intros HA HR HS HT HL x v. rewrite (weak_cases a HA HR HS HT x v). destruct (f x) as [v' r| |] eqn:F.
    - split; [intros (-> & ->); left; reflexivity|intros [E|E]; [injection E as -> ->; auto|discriminate E]].
    - split; [intros _; right; reflexivity|intros _; exact I].
    - split; [intros D; destruct (D (HL x F))|intros [E|E]; discriminate E].
  Qed.

  (** ** IL138: decidability *)

  (** Weak is a universal statement whose matrix is decidable as soon as
      views and symbols have decidable equality: a non-member has a
      finite certificate, a member in general has none. *)
  Definition WOk (v : V) (y : list A) (t : tri A V) : Prop :=
    match t with TAcc v' r => v' = v /\ r = y | _ => True end.

  Theorem weak_pi1 (a : A) : AccStable -> forall x v, Weak x v <-> forall y, WOk v y (f (x ++ y)).
  Proof.
    intros HA x v. rewrite (weak_exact a HA). split.
    - intros H y. unfold WOk. destruct (f (x ++ y)) as [v' r| |] eqn:E; auto.
    - intros H y v' r E. specialize (H y). rewrite E in H. exact H.
  Qed.

  Theorem wok_dec (eqV : forall a b : V, {a = b} + {a <> b}) (eqA : forall a b : A, {a = b} + {a <> b}) v y t :
    {WOk v y t} + {~ WOk v y t}.
  Proof.
    destruct t as [v' r| |]; cbn; [|left; exact I|left; exact I].
    destruct (eqV v' v) as [Hv|Hv]; [|right; intros (H & _); exact (Hv H)].
    destruct (list_eq_dec eqA r y) as [Hr|Hr]; [left; auto|right; intros (_ & H); exact (Hr H)].
  Qed.

  Theorem full_dec x : {Full x} + {~ Full x}.
  Proof.
    unfold Full. destruct (f x) as [v [|b r]| |].
    - left. exists v. reflexivity.
    - right. intros (v' & E). discriminate E.
    - right. intros (v' & E). discriminate E.
    - right. intros (v' & E). discriminate E.
  Qed.

  Theorem weak_dec_of (a : A) (eqV : forall a b : V, {a = b} + {a <> b}) :
    AccStable -> RejStable -> Sfx -> Trim ->
    (forall x, Pending x -> {Dead x} + {~ Dead x}) ->
    forall x v, {Weak x v} + {~ Weak x v}.
  Proof.
    intros HA HR HS HT dd x v. pose proof (weak_cases a HA HR HS HT x v) as H.
    destruct (f x) as [v' r| |] eqn:F.
    - destruct (eqV v' v) as [Hv|Hv]; [destruct r as [|b r]|].
      + left. apply H. auto.
      + right. intros W. apply H in W as (_ & W). discriminate W.
      + right. intros W. apply H in W as (W & _). exact (Hv W).
    - left. apply H. exact I.
    - destruct (dd x F) as [D|D]; [left; apply H; exact D|right; intros W; exact (D (proj1 H W))].
  Qed.

  Theorem dead_dec_of (a : A) (v0 : V) : AccStable -> RejStable -> Sfx -> Trim ->
    (forall x v, {Weak x v} + {~ Weak x v}) ->
    forall x, Pending x -> {Dead x} + {~ Dead x}.
  Proof.
    intros HA HR HS HT wd x P. pose proof (weak_pending a HA HR HS HT x v0 P) as H.
    destruct (wd x v0) as [W|W]; [left; exact (proj1 H W)|right; intros D; exact (W (proj2 H D))].
  Qed.
End Abstract.

(** ** HTTP: [spec lenient] as a three-valued decoder *)

Definition tri_of (o : outcome) : tri byte (bytes * bytes * bytes) :=
  match o with
  | OAccept rq r _ => TAcc (req_method rq, req_target rq, req_body rq) r
  | OReject _ => TRej
  | ONeedMore => TMore
  end.

Definition f_spec (p : Profile) (x : bytes) : tri byte (bytes * bytes * bytes) := tri_of (spec p x).

Lemma f_spec_acc p : AccStable (f_spec p).
Proof.
  intros x y v r. unfold f_spec, tri_of. destruct (spec p x) as [rq r0 c| |] eqn:E; try discriminate.
  intros H. injection H as <- <-. rewrite (Prefix.spec_prefix_accept _ _ y _ _ _ E). reflexivity.
Qed.

Lemma f_spec_rej p : RejStable (f_spec p).
Proof.
  intros x y. unfold f_spec, tri_of. destruct (spec p x) as [| s|] eqn:E; try discriminate.
  intros _. rewrite (Prefix.spec_prefix_reject _ _ y _ E). reflexivity.
Qed.

Lemma f_spec_sfx p : Sfx (f_spec p).
Proof.
  intros z v r. unfold f_spec, tri_of. destruct (spec p z) as [rq r0 c| |] eqn:E; try discriminate.
  intros H. injection H as _ <-. exact (spec_suffix _ _ _ _ _ E).
Qed.

Lemma f_spec_trim p : Trim (f_spec p).
Proof.
  intros z v r u. unfold f_spec, tri_of. destruct (spec p z) as [rq r0 c| |] eqn:E; try discriminate.
  intros H Hz. injection H as <- <-. rewrite (spec_cps _ _ _ _ _ _ E Hz). reflexivity.
Qed.

(** The user-facing notion: some extension is accepted with nothing left. *)
Definition Extendable (p : Profile) (x : bytes) : Prop :=
  exists y rq c, spec p (x ++ y) = OAccept rq [] c.

Lemma extendable_ext p x : Extendable p x <-> Ext (f_spec p) x.
Proof.
  unfold Extendable, Ext, PrefL, Full, f_spec, tri_of. split.
  - intros (y & rq & c & E). exists y. rewrite E. eexists. reflexivity.
  - intros (y & v & E). exists y. destruct (spec p (x ++ y)) as [rq r c| |]; try discriminate.
    injection E as _ ->. eauto.
Qed.

Lemma doomed_be p x : Doomed (f_spec p) x <-> forall y, be_spec p (x ++ y) = None.
Proof.
  unfold Doomed, f_spec, tri_of, be_spec. split.
  - intros H y. specialize (H y). destruct (spec p (x ++ y)) as [rq r c| |]; auto.
    destruct (H _ r eq_refl).
  - intros H y v r E. specialize (H y). destruct (spec p (x ++ y)); discriminate.
Qed.

Lemma weak_at_spec p w : weak_at (be_spec p) w <-> Weak (f_spec p) (qw_bytes w) (qw_view w).
Proof.
  unfold weak_at, Weak, be_spec, f_spec, tri_of, qw_view. split; intros H y; specialize (H y);
    destruct (spec p (qw_bytes w ++ y)) as [rq r c| |]; auto.
  - destruct H as (-> & -> & -> & H). auto.
  - destruct H as (E & H). injection E as -> -> ->. auto.
Qed.

(** ** IL131: audit of [weak_at] *)

Theorem weak_close_redundant be w : SuffixStable be ->
  weak_at be w <-> forall y m t b r, be (qw_bytes w ++ y) = Some (m, t, b, r) ->
                   m = qw_m w /\ t = qw_t w /\ b = qw_body w /\ r = y.
Proof.
  intros HS. split.
  - intros H y m t b r E. pose proof (H (y ++ [x00])) as H1.
    rewrite app_assoc, (HS _ [x00] _ _ _ _ E) in H1. destruct H1 as (-> & -> & -> & [Hr|Hr]); repeat split.
    + apply app_inv_tail in Hr. exact Hr.
    + apply app_eq_nil in Hr as [_ Hr]. discriminate Hr.
  - intros H y. destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|] eqn:E; auto.
    destruct (H y m t b r E) as (-> & -> & -> & ->). auto.
Qed.

(** ** IL137 for HTTP *)

Theorem ilw_char w :
  ILw fam_spec w <->
  be_spec lenient (qw_bytes w) = Some (qw_m w, qw_t w, qw_body w, []) \/
  forall y, be_spec lenient (qw_bytes w ++ y) = None.
Proof.
  rewrite ilw_lenient, weak_at_spec, (weak_char _ x00 (f_spec_acc _) (f_spec_trim _)), doomed_be.
  unfold f_spec, tri_of, be_spec, qw_view. destruct (spec lenient (qw_bytes w)) as [rq r c| |].
  - split; intros [E|E]; auto; left; [injection E as -> -> -> ->|injection E as E1 E2 E3 E4; rewrite E1, E2, E3, E4]; reflexivity.
  - split; intros [E|E]; auto; discriminate E.
  - split; intros [E|E]; auto; discriminate E.
Qed.

(** Weak = persistent for [lenient] alone, or refused on every
    extension: the view only enters through one parse. *)
Theorem ilw_pers_or_doomed w :
  ILw fam_spec w <-> pers_at (be_spec lenient) w \/ forall y, be_spec lenient (qw_bytes w ++ y) = None.
Proof. rewrite ilw_char, (pers_once _ _ (spec_suffix_stable lenient)). reflexivity. Qed.

Theorem ilw_cases w :
  ILw fam_spec w <->
  match spec lenient (qw_bytes w) with
  | OAccept rq r _ => req_method rq = qw_m w /\ req_target rq = qw_t w /\ req_body rq = qw_body w /\ r = []
  | OReject _ => True
  | ONeedMore => ~ Extendable lenient (qw_bytes w)
  end.
Proof.
  rewrite ilw_lenient, weak_at_spec,
    (weak_cases _ x00 (f_spec_acc _) (f_spec_rej _) (f_spec_sfx _) (f_spec_trim _)).
  unfold f_spec at 1, tri_of, qw_view.
  destruct (spec lenient (qw_bytes w)) as [rq r c| |]; [|reflexivity|unfold Dead; rewrite extendable_ext; reflexivity].
  split.
  - intros (E & ->). injection E as -> -> ->. auto.
  - intros (-> & -> & -> & ->). auto.
Qed.

(** ** IL138 for HTTP: a decision procedure relative to a deadness test *)

Definition ilw_b (dd : bytes -> bool) (w : qwrite) : bool :=
  match spec lenient (qw_bytes w) with
  | OAccept rq r _ =>
      bytes_eqb (req_method rq) (qw_m w) && bytes_eqb (req_target rq) (qw_t w) &&
      bytes_eqb (req_body rq) (qw_body w) && match r with [] => true | _ => false end
  | OReject _ => true
  | ONeedMore => dd (qw_bytes w)
  end.

Theorem ilw_b_ok dd :
  (forall x, spec lenient x = ONeedMore -> (dd x = true <-> ~ Extendable lenient x)) ->
  forall w, ilw_b dd w = true <-> ILw fam_spec w.
Proof.
  intros Hd w. rewrite ilw_cases. unfold ilw_b. destruct (spec lenient (qw_bytes w)) as [rq r c| |] eqn:E.
  - rewrite !andb_true_iff, !bytes_eqb_eq. split.
    + intros (((-> & ->) & ->) & Hr). destruct r; [auto|discriminate Hr].
    + intros (-> & -> & -> & ->). auto.
  - split; auto.
  - exact (Hd _ E).
Qed.

Definition LiveP (p : Profile) : Prop := forall x, spec p x = ONeedMore -> Extendable p x.

Theorem livep_live p : LiveP p <-> Live (f_spec p).
Proof.
  unfold LiveP, Live, Pending. split.
  - intros H x P. apply extendable_ext, H. unfold f_spec, tri_of in P. destruct (spec p x); congruence.
  - intros H x P. apply extendable_ext, H. unfold f_spec, tri_of. rewrite P. reflexivity.
Qed.

(** Under liveness the weak language is one [lenient] parse of the
    write alone, and [ilw_b] needs no oracle. *)
Theorem ilw_live w : LiveP lenient ->
  (ILw fam_spec w <->
   match spec lenient (qw_bytes w) with
   | OAccept rq r _ => req_method rq = qw_m w /\ req_target rq = qw_t w /\ req_body rq = qw_body w /\ r = []
   | OReject _ => True
   | ONeedMore => False
   end).
Proof.
  intros HL. rewrite ilw_cases. destruct (spec lenient (qw_bytes w)) eqn:E; try reflexivity.
  split; [intros D; exact (D (HL _ E))|intros []].
Qed.

Theorem ilw_live_dec : LiveP lenient -> forall w, ilw_b (fun _ => false) w = true <-> ILw fam_spec w.
Proof.
  intros HL. apply ilw_b_ok. intros x E. split; [discriminate|intros D; destruct (D (HL x E))].
Qed.

(** ** IL134–IL136 witnesses on [spec lenient] *)

(** [GET / HTTP/1.0 CR LF]: pending and extendable. *)
Definition x_pend : bytes := [x47; x45; x54; x20; x2f; x20; x48; x54; x54; x50; x2f; x31; x2e; x30; CR; LF].

Theorem http_pending_ext : spec lenient x_pend = ONeedMore /\ Extendable lenient x_pend /\ ~ Full (f_spec lenient) x_pend.
Proof.
  assert (P : spec lenient x_pend = ONeedMore) by (vm_compute; reflexivity).
  split; [exact P|split].
  - exists [CR; LF]. assert (E : exists rq c, spec lenient (x_pend ++ [CR; LF]) = OAccept rq [] c)
      by (do 2 eexists; vm_compute; reflexivity). exact E.
  - intros (v & E). unfold f_spec, tri_of in E. rewrite P in E. discriminate E.
Qed.

(** A complete request followed by one more byte: accepted, dead, not
    rejected and not doomed. *)
Definition x_left : bytes := x_pend ++ [CR; LF; x41].

Theorem http_leftover :
  (exists rq c, spec lenient x_left = OAccept rq [x41] c) /\
  Dead (f_spec lenient) x_left /\ ~ Doomed (f_spec lenient) x_left /\
  forall s, spec lenient x_left <> OReject s.
Proof.
  assert (E : exists rq c, spec lenient x_left = OAccept rq [x41] c) by (do 2 eexists; vm_compute; reflexivity).
  destruct E as (rq & c & E). split; [eauto|].
  assert (F : f_spec lenient x_left = TAcc (req_method rq, req_target rq, req_body rq) [x41])
    by (unfold f_spec, tri_of; rewrite E; reflexivity).
  destruct (leftover_dead _ (f_spec_acc lenient) _ _ _ _ F) as (D & N).
  split; [exact D|split; [exact N|]]. intros s E'. congruence.
Qed.

(** ** IL139: each property is needed *)

Section Separation.
  Definition f_more : list bool -> tri bool bool := fun _ => TMore.

  (** All four properties, yet pending does not imply extendable. *)
  Theorem sep_live :
    AccStable f_more /\ RejStable f_more /\ Sfx f_more /\ Trim f_more /\
    Pending f_more [] /\ Dead f_more [] /\ ~ Live f_more.
  Proof.
    unfold AccStable, RejStable, Sfx, Trim, Pending, Dead, Live, Ext, PrefL, Full, f_more.
    repeat split; try discriminate.
    - intros (y & v & E). discriminate E.
    - intros H. destruct (H [] eq_refl) as (y & v & E). discriminate E.
  Qed.

  (** Without [AccStable]: accepts exactly the inputs of length two. *)
  Definition f_noacc : list bool -> tri bool bool := fun x => if length x =? 2 then TAcc true [] else TMore.

  Theorem sep_acc :
    RejStable f_noacc /\ Sfx f_noacc /\ Trim f_noacc /\ ~ AccStable f_noacc /\
    Weak f_noacc [false] true /\ ~ (f_noacc [false] = TAcc true [] \/ Doomed f_noacc [false]).
  Proof.
    unfold RejStable, Sfx, Trim, AccStable, f_noacc. split; [|split; [|split; [|split; [|split]]]].
    - intros x y. destruct (length x =? 2); discriminate.
    - intros z v r. destruct (length z =? 2); [|discriminate]. intros H. injection H as _ <-.
      exists z. rewrite app_nil_r. reflexivity.
    - intros z v r u. destruct (length z =? 2) eqn:L; [|discriminate]. intros H Hz. injection H as <- <-.
      rewrite app_nil_r in Hz. subst u. rewrite L. reflexivity.
    - intros H. discriminate (H [false; false] [false] true [] eq_refl).
    - intros [|c [|d y]]; cbn; auto.
    - intros [E|D]; [discriminate E|]. exact (D [false] true [] eq_refl).
  Qed.

  (** Without [Trim]: accepts as soon as two symbols are in, consuming
      one (one symbol of lookahead). *)
  Definition f_look : list bool -> tri bool bool := fun x =>
    match x with a :: b :: z => TAcc true (b :: z) | _ => TMore end.

  Theorem sep_trim :
    AccStable f_look /\ RejStable f_look /\ Sfx f_look /\ ~ Trim f_look /\
    (Weak f_look [true] true /\ ~ (f_look [true] = TAcc true [] \/ Doomed f_look [true])) /\
    (Pending f_look [true] /\ Dead f_look [true] /\ ~ Weak f_look [true] false).
  Proof.
    unfold AccStable, RejStable, Sfx, Trim, Pending, Dead, Ext, PrefL, Full, f_look.
    split; [|split; [|split; [|split; [|split; [split|split; [|split]]]]]].
    - intros [|a [|b z]] y v r H; try discriminate H. injection H as <- <-. reflexivity.
    - intros [|a [|b z]] y H; discriminate H.
    - intros [|a [|b z]] v r H; try discriminate H. injection H as _ <-. exists [a]. reflexivity.
    - intros H. discriminate (H [true; true] true [true] [true] eq_refl eq_refl).
    - intros [|b y]; cbn; auto.
    - intros [E|D]; [discriminate E|]. exact (D [true] true [true] eq_refl).
    - reflexivity.
    - intros ([|b y] & v & E); discriminate E.
    - intros W. specialize (W [true]). cbn in W. destruct W as (W & _). discriminate W.
  Qed.

  (** Without [RejStable]: rejects the empty input, accepts every other
      one after its first symbol. *)
  Definition f_rej : list bool -> tri bool bool := fun x =>
    match x with [] => TRej | _ :: z => TAcc true z end.

  Theorem sep_rej :
    AccStable f_rej /\ Sfx f_rej /\ Trim f_rej /\ ~ RejStable f_rej /\
    f_rej [] = TRej /\ ~ Weak f_rej [] false.
  Proof.
    unfold AccStable, RejStable, Sfx, Trim, f_rej. split; [|split; [|split; [|split; [|split]]]].
    - intros [|a z] y v r H; try discriminate H. injection H as <- <-. reflexivity.
    - intros [|a z] v r H; try discriminate H. injection H as _ <-. exists [a]. reflexivity.
    - intros [|a z] v r u H Hz; try discriminate H. injection H as <- <-.
      change (a :: z) with ([a] ++ z) in Hz. apply app_inv_tail in Hz. subst u. reflexivity.
    - intros H. discriminate (H [] [true] eq_refl).
    - reflexivity.
    - intros W. specialize (W [true]). cbn in W. destruct W as (W & _). discriminate W.
  Qed.

  (** Without [Sfx]: the remainder is longer than the input. *)
  Definition f_grow : list bool -> tri bool bool := fun x =>
    match x with _ :: _ :: z => TAcc true (true :: true :: true :: z) | _ => TMore end.

  Theorem sep_sfx :
    AccStable f_grow /\ RejStable f_grow /\ Trim f_grow /\ ~ Sfx f_grow /\
    Pending f_grow [true] /\ Dead f_grow [true] /\ ~ Weak f_grow [true] true.
  Proof.
    unfold AccStable, RejStable, Sfx, Trim, Pending, Dead, Ext, PrefL, Full, f_grow.
    split; [|split; [|split; [|split; [|split; [|split]]]]].
    - intros [|a [|b z]] y v r H; try discriminate H. injection H as <- <-. reflexivity.
    - intros [|a [|b z]] y H; discriminate H.
    - intros [|a [|b z]] v r u H Hz; try discriminate H. injection H as <- <-.
      apply (f_equal (@length bool)) in Hz. rewrite length_app in Hz. cbn in Hz. lia.
    - intros H. destruct (H [true; true] true [true; true; true] eq_refl) as (u & Hu).
      apply (f_equal (@length bool)) in Hu. rewrite length_app in Hu. cbn in Hu. lia.
    - reflexivity.
    - intros ([|b y] & v & E); discriminate E.
    - intros W. specialize (W [true]). cbn in W. destruct W as (_ & [W|W]); discriminate W.
  Qed.
End Separation.

(** ** IL140: summary *)

Theorem weak_closure :
  (* [spec] has the four properties on every profile *)
  (forall p, AccStable (f_spec p) /\ RejStable (f_spec p) /\ Sfx (f_spec p) /\ Trim (f_spec p)) /\
  (* audit: the close disjunct is redundant *)
  (forall be w, SuffixStable be -> (weak_at be w <-> forall y m t b r, be (qw_bytes w ++ y) = Some (m, t, b, r) ->
                                    m = qw_m w /\ t = qw_t w /\ b = qw_body w /\ r = y)) /\
  (* characterization *)
  (forall w, ILw fam_spec w <-> pers_at (be_spec lenient) w \/ forall y, be_spec lenient (qw_bytes w ++ y) = None) /\
  (forall w, ILw fam_spec w <->
     match spec lenient (qw_bytes w) with
     | OAccept rq r _ => req_method rq = qw_m w /\ req_target rq = qw_t w /\ req_body rq = qw_body w /\ r = []
     | OReject _ => True
     | ONeedMore => ~ Extendable lenient (qw_bytes w)
     end) /\
  (* decidability reduces to deadness of pending inputs *)
  (forall dd, (forall x, spec lenient x = ONeedMore -> (dd x = true <-> ~ Extendable lenient x)) ->
     forall w, ilw_b dd w = true <-> ILw fam_spec w) /\
  (LiveP lenient -> forall w, ilw_b (fun _ => false) w = true <-> ILw fam_spec w) /\
  (* the three notions differ *)
  (spec lenient x_pend = ONeedMore /\ Extendable lenient x_pend) /\
  (Dead (f_spec lenient) x_left /\ ~ Doomed (f_spec lenient) x_left) /\
  (Pending f_more [] /\ Dead f_more [] /\ ~ Live f_more) /\
  (* each property is needed *)
  ~ AccStable f_noacc /\ ~ Trim f_look /\ ~ RejStable f_rej /\ ~ Sfx f_grow.
Proof.
  split; [intros p; exact (conj (f_spec_acc p) (conj (f_spec_rej p) (conj (f_spec_sfx p) (f_spec_trim p))))|].
  split; [exact weak_close_redundant|].
  split; [exact ilw_pers_or_doomed|].
  split; [exact ilw_cases|].
  split; [exact ilw_b_ok|].
  split; [exact ilw_live_dec|].
  split; [destruct http_pending_ext as (A & B & _); auto|].
  split; [destruct http_leftover as (_ & A & B & _); auto|].
  split; [destruct sep_live as (_ & _ & _ & _ & A & B & C); auto|].
  split; [apply sep_acc|]. split; [apply sep_trim|]. split; [apply sep_rej|]. apply sep_sfx.
Qed.
