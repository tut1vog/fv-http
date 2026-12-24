(** * SD261-SD265 (file SGSem): is a semantic disagreement a security violation?

    SD-II-G (docs/sd-ii-g-v1.md).  R3's first clause, [HISem.R3sem], asks
    that each view be the declared result of the previous one, on every
    aspect.  The question of this round: does [~ R3sem] imply a violation
    of an independent semantic security standard?

    SD261, [DecPreserve]: for every check made on a message, every view
    downstream of it that is relied on agrees with the checked view on
    the aspects that check reads ([p_dom]), unless a later component
    entitled to it checked the same purpose again on the way
    ([HISem.Superseded]).  It speaks of the aspects decisions are made on,
    not of every aspect, and does not mention [R3sem], [allowed] or the
    policy's steps.

    SD262, [sem_not_needed]: [~ R3sem] does not imply [~ DecPreserve].  Two
    aspects (target and a field); the second component sees a field value
    no step declared, the check reads the target only: [R3sem] fails and
    [DecPreserve], [R3int], [R3dec_strict] hold.

    SD263, [relevant_violation]: a disagreement on an aspect a check read,
    on a relied view, not superseded, violates [DecPreserve] (general);
    [target_differs] is a witness.

    SD264, [sem_dec_preserve]: under [Authorized] and [R3sem], an aspect no
    step on the way is granted is preserved ([HISem.sem_keeps]), so
    [DecPreserve] holds when no step after a check is granted an aspect
    the check read.  [dec_preserve_live]: with [R3int], [DecPreserve] gives
    [R3dec_live].

    No new axioms. *)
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

  (** SD264 *)
  Theorem sem_dec_preserve : Authorized P -> R3sem P e -> R3int P e ->
    (forall k i v q m', chk e k i v q -> k <= m' -> forall x, p_dom P q k x -> ~ granted (p_st P m') x) ->
    DecPreserve.
  Proof.
    intros Au S I G k i v q C m j H _. left. intros x D.
    destruct (I k i v q C) as (_ & _ & Ev). rewrite (Ev x D).
    apply (sem_keeps P e k i m j x Au S H). intros m' L1 _. exact (G k i v q m' C L1 x D).
  Qed.

  Theorem dec_preserve_live : R3int P e -> DecPreserve -> R3dec_live P e.
  Proof.
    intros I Dp k i v q C m j H R. destruct (Dp k i v q C m j H R) as [E|E]; [left|right; exact E].
    destruct (I k i v q C) as (G & Rd & _). apply (Rd v (view e m j)); [|exact G]. intros x D. symmetry. exact (E x D).
  Qed.
End Dec.

(** ** Witnesses: a target and a field; the check reads the target. *)
Definition nf2 (x : bool) (v : nat * nat) : nat := if x then fst v else snd v.
Definition id2 : @step (nat * nat) bool := Step (fun v => v) (fun _ => False).
Definition g2 (_ : unit) (_ : nat) (v : nat * nat) : Prop := fst v <> 9.
Definition d2 (_ : unit) (_ : nat) (x : bool) : Prop := x = true.
Definition P2 : @policy (nat * nat) bool nat unit := Policy 1 nf2 (fun _ => id2) g2 d2 (fun _ k => k = 1).
(** One message, seen as [a] by component 0 and [b] by component 1; component 0 checks it on [a]. *)
Definition ex2 (a b : nat * nat) : @exec (nat * nat) unit :=
  Exec (fun _ => 1) (fun _ j i => j = i) (fun k _ => match k with 0 => a | _ => b end) (fun k _ => k = 1)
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
  - apply (relevant_violation P2 e 0 0 (1, 0) tt 1 0 true); [repeat split|apply anc2_01|left; reflexivity| |reflexivity|cbn; discriminate].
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
  Exec (fun _ => 1) (fun _ j i => j = i) (fun k _ => match k with 0 => a | _ => b end) (fun k _ => k = 1)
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
  - apply (relevant_violation Ph e 0 0 h_pct tt 1 0 HPath); [repeat split|apply anch_01|left; reflexivity| |reflexivity|exact N].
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
