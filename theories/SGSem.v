(** * SD261-SD275 (file SGSem): semantic disagreement, checked inputs and authorization

    SD-II-G (docs/sd-ii-g-v1.md).  R3's first clause, [HISem.R3sem], asks
    that each view be the declared result of the previous one, on every
    aspect.  First round: does [~ R3sem] imply a violation of an
    independent semantic standard?  Second round (after the review of
    ab3e882, SDII-F38 to F43): does a violation of that standard imply that
    a decision no longer holds?

    SD261, [DecPreserve] (checked-input preservation): every view
    downstream of a check that is relied on agrees with the checked view on
    the aspects the check declares ([p_dom], a set sufficient to decide the
    guard), unless the check was made again on the way ([Superseded]).
    SD262, [sem_not_needed]: [~ R3sem] does not imply [~ DecPreserve]; this
    is about the modelled checks only.  SD263, [relevant_violation]: a
    direct consequence of the definition, with no security consequence of
    its own.  SD264, [sem_dec_preserve]: with [Authorized] and [R3sem],
    [HISem.Untouched] from the check to the descendant gives [DecPreserve].

    SD268, [AuthOK]: stated from the security policy ([Need], [Allow]) and
    the objects acted on, with no check.  SD270: [live_backed],
    [backed_auth], and on SD-II-D's joint run [live_authsafe].  SD266 and
    SD269: [http_pct_kept] and [rewrite_kept] fail [DecPreserve] and keep
    [AuthOK].  SD271: for a guard that pins what it reads ([Pinned]),
    [pinned_live_dec] and [pinned_auth_violation].  SD267: [reads_mono],
    [reads_underreport], [dom_redundant].

    After the review of 52833c6 (SDII-F44 to F47): [AuthOK], [Covered]
    and [Backed] bind only [Live] objects ([authok_ext], [oob_ignored]);
    [backed_nontrivial] separates [Backed] from [R3dec_live] with an
    obligation; [Pinned] is a pinned-identity guard condition.

    The HTTP instances are view witnesses: their views are built directly,
    and that an HTTP execution produces them is not shown.  No new axioms. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import HISem.
Import ListNotations.

Section Dec.
  Context {V A N Q : Type}.
  Variables (P : @policy V A N Q) (e : @exec V Q).

  Definition DecPreserve : Prop :=
    forall k i v q, chk e k i v q -> forall m j, anc P e k i m j -> relied P e m j ->
      (forall x, p_dom P q k x -> p_nf P x (view e m j) = p_nf P x v) \/ Superseded P e k i q m j.

  (** SD263 *)
  Theorem relevant_violation k i v q m j x : chk e k i v q -> anc P e k i m j -> relied P e m j ->
    ~ Superseded P e k i q m j -> p_dom P q k x -> p_nf P x (view e m j) <> p_nf P x v -> ~ DecPreserve.
  Proof. intros C H R S D Ne Dp. destruct (Dp k i v q C m j H R) as [E|E]; [exact (Ne (E x D))|exact (S E)]. Qed.

  (** SD264, revised for SDII-F42: the premise is [HISem.Untouched] from the
      check to the descendant studied, the same condition [HISem.r3_transport]
      uses; steps outside [k .. m-1] are not constrained. *)
  Theorem sem_dec_preserve : Authorized P -> R3sem P e -> R3int P e ->
    (forall k i v q, chk e k i v q -> forall m j, anc P e k i m j -> Untouched P q k m) -> DecPreserve.
  Proof.
    intros Au S I U k i v q C m j H _. left. intros x D.
    destruct (I k i v q C) as (_ & _ & Ev). rewrite (Ev x D).
    apply (sem_keeps P e k i m j x Au S H). intros m' L1 L2. exact (U k i v q C m j H m' L1 L2 x D).
  Qed.

  Theorem sem_dec_preserve_live : Authorized P -> R3sem P e -> R3int P e ->
    (forall k i v q, chk e k i v q -> forall m j, anc P e k i m j -> relied P e m j ->
      Untouched P q k m \/ Superseded P e k i q m j) -> DecPreserve.
  Proof.
    intros Au S I U k i v q C m j H R. destruct (U k i v q C m j H R) as [T|T]; [left|right; exact T].
    intros x D. destruct (I k i v q C) as (_ & _ & Ev). rewrite (Ev x D).
    apply (sem_keeps P e k i m j x Au S H). intros m' L1 L2. exact (T m' L1 L2 x D).
  Qed.

  Theorem dec_preserve_live : R3int P e -> DecPreserve -> R3dec_live P e.
  Proof.
    intros I Dp k i v q C m j H R. destruct (Dp k i v q C m j H R) as [E|E]; [left|right; exact E].
    destruct (I k i v q C) as (G & Rd & _). apply (Rd v (view e m j)); [|exact G]. intros x D. symmetry. exact (E x D).
  Qed.

  (** SD271: a guard that pins the aspects it reads.  Two views that both
      pass it agree on those aspects: the guard accepts one object up to its
      read aspects, as an identity requirement does. *)
  Definition Pinned : Prop :=
    forall q k a b, p_guard P q k a -> p_guard P q k b -> forall x, p_dom P q k x -> p_nf P x a = p_nf P x b.

  Theorem pinned_live_dec : R3int P e -> Pinned -> R3dec_live P e -> DecPreserve.
  Proof.
    intros I Pn L k i v q C m j H R. destruct (L k i v q C m j H R) as [G|S]; [left|right; exact S].
    intros x D. destruct (I k i v q C) as (Gv & _ & _). exact (Pn q k _ _ G Gv x D).
  Qed.

  (** ** SD268: an authorization guarantee stated on the objects acted on

      [Need q m j]: the security policy applies purpose [q] to message [j]
      of component [m]; [Allow q]: the objects it authorizes for [q].  Both
      are given with the policy, not read from the check records.
      [Live m j]: [m] is a component of the policy and [j] one of its
      messages (SDII-F45: no obligation on indices the execution does not
      have).  [AuthOK]: every live object a component acts on ([used]) is authorized for
      every purpose that applies to it.  It mentions no check, no [p_dom]
      and no step. *)
  Variables (Need : Q -> nat -> nat -> Prop) (Allow : Q -> V -> Prop).

  Definition Live (m j : nat) : Prop := m <= p_last P /\ j < msgs e m.
  Definition AuthOK : Prop := forall m j q, Live m j -> used e m j -> Need q m j -> Allow q (view e m j).
  (** A check of every applicable purpose was made on the way. *)
  Definition Covered : Prop := forall m j q, Live m j -> used e m j -> Need q m j -> exists k i v, anc P e k i m j /\ chk e k i v q.
  (** Some such check's guard holds on the object acted on (the shape of [SFAuth.AuthSafe]). *)
  Definition Backed : Prop :=
    forall m j q, Live m j -> used e m j -> Need q m j -> exists k i v, anc P e k i m j /\ chk e k i v q /\ p_guard P q k (view e m j).
  (** Passing a guard of [q] means being authorized for [q]. *)
  Definition GuardSound : Prop := forall q k w, p_guard P q k w -> Allow q w.

  (** SD270 *)
  Theorem live_backed : R3dec_live P e -> Covered -> Backed.
  Proof.
    intros L Cv m j q Lv U Nd. destruct (Cv m j q Lv U Nd) as (k & i & v & H & C).
    destruct (live_effective P e L k i v q m j C H (or_introl U)) as (k' & i' & v' & _ & H' & C' & G).
    exists k', i', v'. split; [exact H'|]. split; [exact C'|exact G].
  Qed.

  Theorem backed_auth : GuardSound -> Backed -> AuthOK.
  Proof. intros Sd B m j q Lv U Nd. destruct (B m j q Lv U Nd) as (k & i & v & _ & _ & G). exact (Sd q k _ G). Qed.

  (** SD269, identity policies: when the guard of a check pins what it reads
      and accepts every authorized object, an object acted on that differs
      from the checked view on a read aspect is not authorized. *)
  Theorem pinned_auth_violation k i v q m j x : R3int P e -> Pinned -> (forall w, Allow q w -> p_guard P q k w) ->
    chk e k i v q -> Live m j -> used e m j -> Need q m j -> p_dom P q k x -> p_nf P x (view e m j) <> p_nf P x v -> ~ AuthOK.
  Proof.
    intros I Pn Cm C Lv U Nd D Ne Ok. destruct (I k i v q C) as (Gv & _ & _).
    exact (Ne (Pn q k _ _ (Cm _ (Ok m j q Lv U Nd)) Gv x D)).
  Qed.
End Dec.

(** SDII-F41: [Reads] asks that the declared aspects suffice to decide the
    guard, not that each of them is needed, so a larger declared set still
    meets it. *)
Theorem reads_mono {V A N} (nf : A -> V -> N) (G : V -> Prop) (D D' : A -> Prop) :
  Reads nf G D -> (forall x, D x -> D' x) -> Reads nf G D'.
Proof. intros R S a b E. apply R. intros x Dx. exact (E x (S x Dx)). Qed.

(** One message at component 0, its copy at component 1. *)
Lemma anc1 {V A N Q} (Pp : @policy V A N Q) (E : @exec V Q) m j : p_last Pp = 1 -> msgs E 1 = 1 ->
  anc Pp E 0 0 m j -> (m = 0 /\ j = 0) \/ (m = 1 /\ j = 0).
Proof.
  intros Hp Hm H. induction H as [|m j j' H IH Lm Lj Sr]; [left; split; reflexivity|].
  rewrite Hp in Lm. assert (m = 0) as -> by lia. rewrite Hm in Lj. right. split; lia.
Qed.

Lemma anc1_01 {V A N Q} (Pp : @policy V A N Q) (E : @exec V Q) : p_last Pp = 1 -> msgs E 1 = 1 -> src E 0 0 0 ->
  anc Pp E 0 0 1 0.
Proof. intros Hp Hm Sr. apply (anc_step _ _ 0 0 0 0 0); [constructor|lia|lia|exact Sr]. Qed.

(** ** Witnesses: a target and a field; the check reads the target. *)
Definition nf2 (x : bool) (v : nat * nat) : nat := if x then fst v else snd v.
Definition id2 : @step (nat * nat) bool := Step (fun v => v) (fun _ => False).
Definition g2 (_ : unit) (_ : nat) (v : nat * nat) : Prop := fst v <> 9.
Definition d2 (_ : unit) (_ : nat) (x : bool) : Prop := x = true.
Definition P2 : @policy (nat * nat) bool nat unit := Policy 1 nf2 (fun _ => id2) g2 d2 (fun _ k => k = 1).
(** One message, seen as [a] by component 0 and [b] by component 1; component 0 checks it on [a]. *)
Definition ex2 (a b : nat * nat) : @exec (nat * nat) unit :=
  Exec (fun _ => 1) (fun _ j i => j = i) (fun k _ => match k with 0 => a | _ => b end) (fun k j => k = 1 /\ j = 0)
    (fun k i v _ => k = 0 /\ i = 0 /\ v = a).

Lemma anc2 a b m j : anc P2 (ex2 a b) 0 0 m j -> (m = 0 /\ j = 0) \/ (m = 1 /\ j = 0).
Proof.
  intros H. induction H as [|m j j' H IH Lm Lj Sr]; [left; split; reflexivity|].
  cbn in Lm, Lj. right. split; lia.
Qed.

Lemma anc2_01 a b : anc P2 (ex2 a b) 0 0 1 0.
Proof. apply (anc_step _ _ 0 0 0 0 0); [constructor|cbn; lia|cbn; lia|reflexivity]. Qed.

Lemma reads2 : Reads nf2 (g2 tt 0) (d2 tt 0).
Proof. intros a b E G. unfold g2 in *. specialize (E true eq_refl). cbn in E. lia. Qed.

(** SD262 *)
Theorem sem_not_needed : let e := ex2 (1, 0) (1, 5) in
  ~ R3sem P2 e /\ DecPreserve P2 e /\ R3int P2 e /\ R3dec_strict P2 e.
Proof.
  intros e. split; [|split; [|split]].
  - intros S. destruct (S 0 0) as (_ & Al); [cbn; lia|cbn; lia|]. specialize (Al 0 eq_refl false). cbn in Al. discriminate Al.
  - intros k i v q (-> & -> & ->) m j H _. left. intros x ->. destruct (anc2 _ _ _ _ H) as [(-> & ->)|(-> & ->)]; reflexivity.
  - intros k i v [] (-> & -> & ->). split; [cbv; discriminate|]. split; [exact reads2|]. intros x _. reflexivity.
  - intros k i v [] (-> & -> & ->) m j H. destruct (anc2 _ _ _ _ H) as [(-> & ->)|(-> & ->)]; cbv; discriminate.
Qed.

(** SD263, a witness: the target differs, and that is what the check read. *)
Theorem target_differs : let e := ex2 (1, 0) (9, 0) in
  ~ R3sem P2 e /\ ~ DecPreserve P2 e /\ R3int P2 e /\ ~ R3dec_strict P2 e.
Proof.
  intros e. split; [|split; [|split]].
  - intros S. destruct (S 0 0) as (_ & Al); [cbn; lia|cbn; lia|]. specialize (Al 0 eq_refl true). cbn in Al. discriminate Al.
  - apply (relevant_violation P2 e 0 0 (1, 0) tt 1 0 true); [repeat split|apply anc2_01|left; split; reflexivity| |reflexivity|cbn; discriminate].
    intros (k' & i' & v' & L & H1 & _ & _ & (Ek & _)). lia.
  - intros k i v [] (-> & -> & ->). split; [cbv; discriminate|]. split; [exact reads2|]. intros x _. reflexivity.
  - intros D. specialize (D 0 0 (1, 0) tt ltac:(repeat split) 1 0 (anc2_01 _ _)). apply D. reflexivity.
Qed.

(** ** SD265: HTTP instances

    On SD-II-B's HTTP views ([HIHttp.fview], normal form [HIHttp.hnf]), two
    components, the identity step granted nothing, and a path
    authorization at the front (the guard reads [HPath], as in
    [SFAuth.auth_control]).  [http_field_only]: the back sees a field the
    front did not; [R3sem] fails, [DecPreserve] holds.  [http_pct_path]:
    the front sees "/a%3Fb", the back "/a?b" (HIHttp's [pct_q_differs]):
    the paths' normal forms differ, and that is what the check read, so
    [DecPreserve] fails.  [http_bytes_only]: "/%7Ea" and "/~a" differ as
    bytes and agree on every aspect: [R3sem] and [DecPreserve] hold. *)
From FvHttp Require Import Bytes ReqFwd TwoHop HIHttp.
From FvHttp Require NgxReq.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope string_scope.

Definition s_get : bytes := NgxReq.s2b "GET".
Definition gp (_ : unit) (_ : nat) (v : fview) : Prop := hnf HPath v <> [pnorm (NgxReq.s2b "/admin")].
Definition dp (_ : unit) (_ : nat) (x : ha) : Prop := x = HPath.
Definition Ph : @policy fview ha (list bytes) unit := hpol hid gp dp (fun _ k => k = 1).
Definition exh (a b : fview) : @exec fview unit :=
  Exec (fun _ => 1) (fun _ j i => j = i) (fun k _ => match k with 0 => a | _ => b end) (fun k j => k = 1 /\ j = 0)
    (fun k i v _ => k = 0 /\ i = 0 /\ v = a).

Lemma anch a b m j : anc Ph (exh a b) 0 0 m j -> (m = 0 /\ j = 0) \/ (m = 1 /\ j = 0).
Proof. intros H. induction H as [|m j j' H IH Lm Lj Sr]; [left; split; reflexivity|]. cbn in Lm, Lj. right. split; lia. Qed.

Lemma anch_01 a b : anc Ph (exh a b) 0 0 1 0.
Proof. apply (anc_step _ _ 0 0 0 0 0); [constructor|cbn; lia|cbn; lia|reflexivity]. Qed.

Lemma readsh : Reads hnf (gp tt 0) (dp tt 0).
Proof. intros a b E G. unfold gp in *. rewrite <- (E HPath eq_refl). exact G. Qed.

Lemma semh a b : R3sem Ph (exh a b) <-> forall x, hnf x b = hnf x a.
Proof.
  split.
  - intros S x. destruct (S 0 0) as (_ & Al); [cbn; lia|cbn; lia|]. exact (Al 0 eq_refl x).
  - intros H k j Lk Lj. cbn in Lk, Lj. assert (k = 0) as -> by lia. assert (j = 0) as -> by lia.
    split; [exists 0; split; [cbn; lia|reflexivity]|]. intros i E x. cbn in E. subst i. cbn. exact (H x).
Qed.

Lemma inth a b : gp tt 0 a -> R3int Ph (exh a b).
Proof. intros G k i v [] (-> & -> & ->). split; [exact G|]. split; [exact readsh|]. intros x _. reflexivity. Qed.

Lemma dech a b : hnf HPath b = hnf HPath a -> DecPreserve Ph (exh a b).
Proof.
  intros E k i v [] (-> & -> & ->) m j H _. left. intros x ->.
  destruct (anch _ _ _ _ H) as [(-> & ->)|(-> & ->)]; [reflexivity|exact E].
Qed.

Definition h_plain : fview := (s_get, NgxReq.s2b "/a", [], []).
Definition h_field : fview := (s_get, NgxReq.s2b "/a", [(NgxReq.s2b "x-user", NgxReq.s2b "admin")], []).

Theorem http_field_only : let e := exh h_plain h_field in
  ~ R3sem Ph e /\ DecPreserve Ph e /\ R3int Ph e.
Proof.
  intros e. subst e. split; [|split].
  - intros S. pose proof (proj1 (semh h_plain h_field) S) as S1. specialize (S1 (HField (NgxReq.s2b "x-user"))). vm_compute in S1. discriminate S1.
  - apply dech. reflexivity.
  - apply inth. unfold gp. vm_compute. discriminate.
Qed.

Definition h_pct : fview := (s_get, NgxReq.s2b "/a%3Fb", [], []).
Definition h_q : fview := (s_get, NgxReq.s2b "/a?b", [], []).

Theorem http_pct_path : let e := exh h_pct h_q in
  ~ R3sem Ph e /\ ~ DecPreserve Ph e /\ R3int Ph e.
Proof.
  intros e. assert (N : hnf HPath h_q <> hnf HPath h_pct) by (vm_compute; discriminate).
  split; [|split].
  - intros S. pose proof (proj1 (semh h_pct h_q) S) as S1. exact (N (S1 HPath)).
  - apply (relevant_violation Ph e 0 0 h_pct tt 1 0 HPath); [repeat split|apply anch_01|left; split; reflexivity| |reflexivity|exact N].
    intros (k' & i' & v' & L & H1 & _ & _ & (Ek & _)). lia.
  - apply inth. unfold gp. vm_compute. discriminate.
Qed.

Definition h_tilde_pct : fview := (s_get, NgxReq.s2b "/%7Ea", [], []).
Definition h_tilde : fview := (s_get, NgxReq.s2b "/~a", [], []).

Theorem http_bytes_only : let e := exh h_tilde_pct h_tilde in
  h_tilde <> h_tilde_pct /\ R3sem Ph e /\ DecPreserve Ph e /\ R3int Ph e.
Proof.
  intros e. assert (A : forall x, hnf x h_tilde = hnf x h_tilde_pct) by (intros [| | | |nm|]; vm_compute; reflexivity).
  split; [vm_compute; discriminate|]. split; [apply (proj2 (semh _ _)), A|]. split; [apply dech, A|].
  apply inth. unfold gp. vm_compute. discriminate.
Qed.

(** ** SD266-SD273: decision validity on the HTTP views

    The policy's authorization: purpose [tt] applies to what component 1
    acts on ([needh]), and authorizes every view whose normalised path is
    not "/admin" ([allowh]: the guard [gp] itself, so [GuardSound] holds
    with equality).  All the executions below are pairs of views built
    directly ([exh], [HIHttp.gw]): they are view witnesses.  That such a
    pair arises from an HTTP write, a read and a conforming translation
    (SD-II-C) is not shown; [Ph] declares the identity step, so a pair
    whose views differ is outside SD-II-C's conforming executions. *)
Definition needh (_ : unit) (m _ : nat) : Prop := m = 1.
Definition allowh (_ : unit) (v : fview) : Prop := gp tt 0 v.

Lemma soundh : GuardSound Ph allowh.
Proof. intros [] k w G. exact G. Qed.

Lemma authh a b : gp tt 0 b -> AuthOK Ph (exh a b) needh allowh.
Proof. intros G m j [] _ (U & _) _. subst m. exact G. Qed.

Lemma strict_h a b : gp tt 0 a -> gp tt 0 b -> R3dec_strict Ph (exh a b).
Proof. intros Ga Gb k i v [] (-> & -> & ->) m j H. destruct (anch _ _ _ _ H) as [(-> & ->)|(-> & ->)]; [exact Ga|exact Gb]. Qed.

Lemma strict_live_dec {V A N Q} (Pp : @policy V A N Q) E : R3dec_strict Pp E -> R3dec_live Pp E.
Proof. intros D k i v q C m j H _. left. exact (D k i v q C m j H). Qed.

(** SD266 (SDII-F40, case B): on [http_pct_path]'s execution the check's
    input differs downstream and its result does not: "/a" is not "/admin"
    either.  [DecPreserve] fails; [R3dec_strict], [R3dec_live] and the
    authorization guarantee hold. *)
Theorem http_pct_kept : let e := exh h_pct h_q in
  hnf HPath h_q = [NgxReq.s2b "/a"] /\ ~ R3sem Ph e /\ ~ DecPreserve Ph e /\ R3int Ph e /\
  R3dec_strict Ph e /\ R3dec_live Ph e /\ AuthOK Ph e needh allowh.
Proof.
  intros e. destruct (http_pct_path) as (S & D & I).
  assert (G : gp tt 0 h_q) by (unfold gp; vm_compute; discriminate).
  assert (St : R3dec_strict Ph e) by (apply strict_h; [unfold gp; vm_compute; discriminate|exact G]).
  split; [vm_compute; reflexivity|]. split; [exact S|]. split; [exact D|]. split; [exact I|].
  split; [exact St|]. split; [apply strict_live_dec, St|]. apply authh, G.
Qed.

(** Case C: "/admin%3Fx" at the front, "/admin?x" behind it: the input and
    the result both change, and the object acted on is not authorized. *)
Definition h_adm_pct : fview := (s_get, NgxReq.s2b "/admin%3Fx", [], []).
Definition h_adm_q : fview := (s_get, NgxReq.s2b "/admin?x", [], []).

Theorem http_pct_admin : let e := exh h_adm_pct h_adm_q in
  ~ DecPreserve Ph e /\ R3int Ph e /\ ~ R3dec_strict Ph e /\ ~ R3dec_live Ph e /\ ~ AuthOK Ph e needh allowh.
Proof.
  intros e. assert (N : ~ gp tt 0 h_adm_q) by (unfold gp; vm_compute; intros F; exact (F eq_refl)).
  assert (C : chk e 0 0 h_adm_pct tt) by (repeat split).
  split; [|split; [|split; [|split]]].
  - apply (relevant_violation Ph e 0 0 h_adm_pct tt 1 0 HPath); [exact C|apply anch_01|left; split; reflexivity| |reflexivity|].
    + intros (k' & i' & v' & L & H1 & _ & _ & (Ek & _)). lia.
    + intros E. apply N. unfold gp. change (hnf HPath h_adm_q = hnf HPath h_adm_pct) in E. rewrite E. vm_compute. discriminate.
  - apply inth. unfold gp. vm_compute. discriminate.
  - intros D. exact (N (D 0 0 h_adm_pct tt C 1 0 (anch_01 _ _))).
  - intros D. destruct (D 0 0 h_adm_pct tt C 1 0 (anch_01 _ _) (or_introl (conj eq_refl eq_refl))) as [G|(k' & i' & v' & L & _ & _ & _ & (Ek & _))];
      [exact (N G)|lia].
  - intros A. exact (N (A 1 0 tt ltac:(split; cbn; lia) (conj eq_refl eq_refl) eq_refl)).
Qed.

(** SD271: an identity policy.  The guard admits the one path the front end
    checked ([gi]); it pins [HPath].  On the same execution as
    [http_pct_kept], [DecPreserve] and [R3dec_live] both fail, and so does
    the authorization guarantee for [gi]. *)
Definition gi (_ : unit) (_ : nat) (v : fview) : Prop := hnf HPath v = hnf HPath h_pct.
Definition Pi : @policy fview ha (list bytes) unit := hpol hid gi dp (fun _ k => k = 1).

Lemma pinned_i : Pinned Pi.
Proof.
  intros [] k a b Ga Gb x ->. change (hnf HPath a = hnf HPath b).
  change (hnf HPath a = hnf HPath h_pct) in Ga. change (hnf HPath b = hnf HPath h_pct) in Gb. rewrite Ga, Gb. reflexivity.
Qed.

Theorem http_pct_pinned : let e := exh h_pct h_q in
  Pinned Pi /\ R3int Pi e /\ ~ DecPreserve Pi e /\ ~ R3dec_live Pi e /\ ~ AuthOK Pi e needh (fun _ v => gi tt 0 v).
Proof.
  intros e. assert (N : hnf HPath h_q <> hnf HPath h_pct) by (vm_compute; discriminate).
  assert (C : chk e 0 0 h_pct tt) by (repeat split).
  assert (A01 : anc Pi e 0 0 1 0) by (apply anc1_01; reflexivity).
  assert (I : R3int Pi e).
  { intros k i v [] (-> & -> & ->). split; [reflexivity|]. split; [|intros x _; reflexivity].
    intros a b E G. pose proof (E HPath eq_refl) as Ex. change (hnf HPath a = hnf HPath b) in Ex.
    change (hnf HPath a = hnf HPath h_pct) in G. change (hnf HPath b = hnf HPath h_pct). rewrite <- Ex. exact G. }
  split; [exact pinned_i|]. split; [exact I|]. split; [|split].
  - apply (relevant_violation Pi e 0 0 h_pct tt 1 0 HPath); [exact C|exact A01|left; split; reflexivity| |reflexivity|exact N].
    intros (k' & i' & v' & L & H1 & _ & _ & (Ek & _)). lia.
  - intros D. destruct (D 0 0 h_pct tt C 1 0 A01 (or_introl (conj eq_refl eq_refl))) as [G|(k' & i' & v' & L & _ & _ & _ & (Ek & _))];
      [exact (N G)|lia].
  - apply (pinned_auth_violation Pi e needh (fun _ v => gi tt 0 v) 0 0 h_pct tt 1 0 HPath I pinned_i);
      [intros w G; exact G|exact C|split; cbn; lia|split; reflexivity|reflexivity|reflexivity|exact N].
Qed.

(** SD267 (SDII-F41): the same guard [gp], the same execution as
    [http_field_only], and a second declared domain [dp2] that adds the
    [x-user] field.  Both domains suffice for [gp] ([Reads]), so [R3int]
    holds under both; [DecPreserve] holds under [dp] and fails under [dp2].
    An empty domain does not suffice ([reads_underreport]): [R3int] rules
    out declaring too little, not declaring too much. *)
Definition s_xuser : bytes := NgxReq.s2b "x-user".
Definition dp2 (_ : unit) (_ : nat) (x : ha) : Prop := x = HPath \/ x = HField s_xuser.
Definition Ph2 : @policy fview ha (list bytes) unit := hpol hid gp dp2 (fun _ k => k = 1).
Definition h_admin : fview := (s_get, NgxReq.s2b "/admin", [], []).

Theorem reads_underreport : ~ Reads hnf (gp tt 0) (fun _ => False).
Proof.
  intros R. apply (R h_plain h_admin (fun x F => match F with end)); [unfold gp; vm_compute; discriminate|].
  vm_compute. reflexivity.
Qed.

Theorem dom_redundant : let e := exh h_plain h_field in
  R3int Ph e /\ DecPreserve Ph e /\ R3int Ph2 e /\ ~ DecPreserve Ph2 e.
Proof.
  intros e. destruct http_field_only as (_ & D & I).
  assert (C : chk e 0 0 h_plain tt) by (repeat split).
  split; [exact I|]. split; [exact D|]. split.
  - intros k i v [] (-> & -> & ->). split; [unfold gp; vm_compute; discriminate|].
    split; [apply (reads_mono hnf _ (dp tt 0)); [exact readsh|intros x Dx; left; exact Dx]|]. intros x _. reflexivity.
  - apply (relevant_violation Ph2 e 0 0 h_plain tt 1 0 (HField s_xuser)); [exact C|apply anc1_01; reflexivity|left; split; reflexivity| |right; reflexivity|].
    + intros (k' & i' & v' & L & H1 & _ & _ & (Ek & _)). lia.
    + vm_compute. discriminate.
Qed.

(** SD272: a legal rewrite of the resource without a second check.  The
    gateway of [HIHttp.recheck_safe] maps "/app/x" to "/x" (it is granted
    [HPath]); the front end checks [gp] only.  The path the check read
    changes, so [DecPreserve] fails, while every step is authorized,
    [R3sem] holds, and the object acted on is still authorized.  With the
    identity requirement of the front end of [HIHttp.recheck_safe] the same
    rewrite needs the back end's check again ([HIHttp.recheck_needed]). *)
Definition Pr : @policy fview ha (list bytes) unit := hpol prefix_step gp dp (fun _ k => k = 1).
Definition c_front (k i : nat) (v : fview) (_ : unit) : Prop := k = 0 /\ i = 0 /\ v = gw_in.

Theorem rewrite_kept : let e := gw True c_front in
  Authorized Pr /\ R3sem Pr e /\ R3int Pr e /\ ~ DecPreserve Pr e /\ R3dec_strict Pr e /\ AuthOK Pr e needh allowh.
Proof.
  intros e. assert (G0 : gp tt 0 gw_in) by (unfold gp; vm_compute; discriminate).
  assert (G1 : gp tt 0 gw_out) by (unfold gp; vm_compute; discriminate).
  assert (C : chk e 0 0 gw_in tt) by (repeat split).
  split; [intros k _; exact prefix_framed|]. split; [|split; [|split; [|split]]].
  - intros k j Lk Lj. cbn in Lk, Lj. assert (k = 0) as -> by lia. assert (j = 0) as -> by lia.
    split; [exists 0; split; [cbn; lia|reflexivity]|]. intros i _ x. reflexivity.
  - intros k i v [] (-> & -> & ->). split; [exact G0|]. split; [exact readsh|]. intros x _. reflexivity.
  - apply (relevant_violation Pr e 0 0 gw_in tt 1 0 HPath); [exact C|apply anc1_01; reflexivity|left; split; reflexivity| |reflexivity|].
    + intros (k' & i' & v' & L & H1 & _ & _ & (Ek & _)). lia.
    + vm_compute. discriminate.
  - intros k i v [] (-> & -> & ->) m j H. destruct (anc1 Pr e m j eq_refl eq_refl H) as [(-> & ->)|(-> & ->)]; [exact G0|exact G1].
  - intros m j [] _ (U & _) _. cbn in U. subst m. exact G1.
Qed.

(** ** SD270: [R3dec_live] and SD-II-F's [SFAuth.AuthSafe]

    On SD-II-D's joint run: when every purpose the policy requires of what
    the back end reads was checked by the front end on that request, and
    the back end makes no checks, [R3dec_live] gives [AuthSafe].
    [backed_not_live]: the converse fails; [R3dec_live] also counts checks
    that no purpose requires ([Backed] with an empty [Need]). *)
From FvHttp Require H1Joint SFAuth.

Theorem live_authsafe {Q} (g : Q -> nat -> fview -> Prop) d rn Req u chk :
  let bk := back (H1Joint.h_q u) (H1Joint.h_fuel u) (H1Joint.h_ws u) in
  R3dec_live (H1Joint.P1 g d rn) (H1Joint.hxe u chk) ->
  (forall i q, i < length bk -> Req q (nth i bk fv0) -> exists v, chk 0 i v q) ->
  (forall i v q, ~ chk 1 i v q) -> SFAuth.AuthSafe g d rn Req u chk.
Proof.
  intros bk L Cv Nb i q Li Rq. destruct (Cv i q Li Rq) as (v & C).
  pose proof (SFAuth.anc_read g d rn u chk i Li) as A.
  destruct (live_effective _ _ L 0 i v q 1 i C A (or_introl eq_refl)) as (k' & i' & v' & _ & A' & C' & G).
  pose proof (anc_le _ _ _ _ _ _ A') as Le.
  assert (k' <> 1) by (intros ->; exact (Nb i' v' q C')).
  exists k', i', v'. split; [exact A'|]. split; [lia|]. split; [exact C'|exact G].
Qed.

Theorem backed_not_live : let e := ex2 (1, 0) (9, 0) in
  Backed P2 e (fun _ _ _ => False) /\ ~ R3dec_live P2 e.
Proof.
  intros e. split; [intros m j q _ _ []|].
  intros D. destruct (D 0 0 (1, 0) tt ltac:(repeat split) 1 0 (anc2_01 _ _) (or_introl (conj eq_refl eq_refl))) as [G|(k' & i' & v' & L & _ & _ & _ & (Ek & _))];
    [exact (G eq_refl)|lia].
Qed.

(** ** SDII-F45: the authorization guarantee reads only live objects *)
Theorem authok_ext {V A N Q} (P : @policy V A N Q) (e e' : @exec V Q) Need Allow :
  (forall m, msgs e' m = msgs e m) -> (forall m j, used e' m j -> used e m j) ->
  (forall m j, m <= p_last P -> j < msgs e m -> view e' m j = view e m j) ->
  AuthOK P e Need Allow -> AuthOK P e' Need Allow.
Proof.
  intros Ms U Vw Ok m j q (Lm & Lj) Ue Nd. rewrite Ms in Lj. rewrite (Vw m j Lm Lj).
  exact (Ok m j q (conj Lm Lj) (U m j Ue) Nd).
Qed.

(** One request behind the front end; component 1's view at index 1, which
    the execution does not have, is "/admin", and every index of component
    1 is marked used.  [AuthOK] holds: no obligation falls on index 1. *)
Definition exo (b c : fview) : @exec fview unit :=
  Exec (fun _ => 1) (fun _ j i => j = i)
    (fun k j => match k, j with 0, _ => h_pct | _, 0 => b | _, _ => c end) (fun k _ => k = 1)
    (fun k i v _ => k = 0 /\ i = 0 /\ v = h_pct).

Theorem oob_ignored : let e := exo h_q h_admin in
  AuthOK Ph e needh allowh /\ used e 1 1 /\ ~ allowh tt (view e 1 1).
Proof.
  intros e. split; [|split; [reflexivity|unfold allowh, gp; vm_compute; intros F; exact (F eq_refl)]].
  intros m j [] (Lm & Lj) U _. cbn in U, Lj. subst m. assert (j = 0) as -> by lia.
  unfold allowh, gp. vm_compute. discriminate.
Qed.

(** ** SDII-F46: [Backed] without [R3dec_live], with an obligation

    Purpose [tt] applies to what the back end acts on ([needh]) and
    authorizes paths other than "/admin" ([allowh]).  The front end checks
    that the path is "/a%3Fb" ([gi]); the back end checks [gp] on its own
    view "/a?b"; no component may renew a decision.  The front end's
    decision does not hold behind it, so [R3dec_live] fails; the back end's
    check backs the object acted on, and [Covered], [GuardSound] and
    [AuthOK] hold.  This is on [exh]-style views, not on SD-II-D's joint
    run: whether [SFAuth.AuthSafe] implies [R3dec_live] there is open. *)
Definition gb (q : unit) (k : nat) (v : fview) : Prop := match k with 0 => gi q k v | _ => gp q k v end.
Definition Pb : @policy fview ha (list bytes) unit := hpol hid gb dp (fun _ _ => False).
Definition exb : @exec fview unit :=
  Exec (fun _ => 1) (fun _ j i => j = i) (fun k _ => match k with 0 => h_pct | _ => h_q end) (fun k j => k = 1 /\ j = 0)
    (fun k i v _ => i = 0 /\ ((k = 0 /\ v = h_pct) \/ (k = 1 /\ v = h_q))).

Theorem backed_nontrivial :
  (exists m j q, Live Pb exb m j /\ used exb m j /\ needh q m j) /\
  Covered Pb exb needh /\ Backed Pb exb needh /\ GuardSound Pb allowh /\ AuthOK Pb exb needh allowh /\
  R3int Pb exb /\ ~ R3dec_live Pb exb.
Proof.
  assert (Gq : gp tt 1 h_q) by (unfold gp; vm_compute; discriminate).
  assert (B : Backed Pb exb needh).
  { intros m j [] _ (-> & ->) _. exists 1, 0, h_q. split; [constructor|]. split; [split; [reflexivity|right; split; reflexivity]|exact Gq]. }
  assert (S : GuardSound Pb allowh).
  { intros [] [|k] w G; unfold allowh, gp; [|exact G]. change (hnf HPath w = hnf HPath h_pct) in G. rewrite G. vm_compute. discriminate. }
  split; [exists 1, 0, tt; split; [split; cbn; lia|split; [split; reflexivity|reflexivity]]|].
  split; [|split; [exact B|split; [exact S|split; [exact (backed_auth Pb exb needh allowh S B)|split]]]].
  - intros m j [] _ (-> & ->) _. exists 1, 0, h_q. split; [constructor|split; [reflexivity|right; split; reflexivity]].
  - intros k i v [] (-> & [(-> & ->)|(-> & ->)]).
    + split; [reflexivity|]. split; [|intros x _; reflexivity].
      intros a b E G. pose proof (E HPath eq_refl) as Ex. change (hnf HPath a = hnf HPath b) in Ex.
      change (hnf HPath a = hnf HPath h_pct) in G. change (hnf HPath b = hnf HPath h_pct). rewrite <- Ex. exact G.
    + split; [exact Gq|]. split; [|intros x _; reflexivity].
      intros a b E G. pose proof (E HPath eq_refl) as Ex. change (hnf HPath a = hnf HPath b) in Ex.
      change (hnf HPath a <> [pnorm (NgxReq.s2b "/admin")]) in G. change (hnf HPath b <> [pnorm (NgxReq.s2b "/admin")]). rewrite <- Ex. exact G.
  - intros D. assert (A01 : anc Pb exb 0 0 1 0) by (apply anc1_01; reflexivity).
    destruct (D 0 0 h_pct tt (conj eq_refl (or_introl (conj eq_refl eq_refl))) 1 0 A01 (or_introl (conj eq_refl eq_refl)))
      as [G|(k' & i' & v' & L & _ & _ & R & _)]; [|exact R].
    change (hnf HPath h_q = hnf HPath h_pct) in G. vm_compute in G. discriminate G.
Qed.
