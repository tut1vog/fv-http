(** * SD344-SD347 (file SNTarget): what [R3keep] guarantees for the request target

    SD-II-N (docs/sd-ii-n-v1.md), first round.  Question: does a failure of
    [SMCore.R3keep] mean an HTTP semantic violation of its own, and does
    [R3keep] give a guarantee that can be stated without it?  This file
    answers for the request target only.

    SD344, the guarantee stated on its own.  [tid sc v] is the identity of
    the resource that a request view names, built from RFC 9110 §4.2.3 and
    RFC 3986 §6 alone, not from [HIHttp.hnf]:
    - the scheme: that of an http(s) absolute-form target, lower-cased;
      otherwise [sc], the scheme the deployment gives the effective request
      URI of an origin-form request at this component (RFC 9112 §3.3);
    - the authority, as [HIHttp.auth_of] takes it (target wins over Host,
      RFC 9112 §3.2.2; lower-cased), with the default port of the scheme
      and an empty port left out (RFC 9110 §4.2.3, RFC 3986 §6.2.3);
    - the path: percent-encoding normalized ([HIHttp.pnorm], RFC 3986
      §6.2.2.1, §6.2.2.2), an empty path read as "/" (RFC 9110 §4.2.3),
      dot segments removed (RFC 3986 §5.2.4, §6.2.2.3);
    - the query: percent-encoding normalized.
    RFC 9110 §4.2.3: URIs equivalent after normalization "can be assumed to
    identify the same resource"; §4.2.2: "https" resources "have no shared
    identity" with "http" ones.  [TKept sa sb a b]: [b] names the resource
    [a] names.  Scope: GET-like targets; OPTIONS "*" and CONNECT are left
    out ([tid] is not their identity).

    SD345, concrete HTTP messages, on a wire hop (no aspect granted, so
    [R3keep] is [R3sem], [SMCore.r3keep_wire]):
    - [scheme_missed]: "http://a/x" read as "https://a/x" meets [R3keep]
      and [R3sem] and names another resource;
    - [empty_path_misjudged]: "http://a" forwarded as "/" with Host a (RFC
      9112 §3.2.1 requires "/" for an empty path) fails [R3keep] and names
      the same resource; likewise [port_misjudged] (Host "a:80" to "a"),
      [dot_misjudged] ("/a/../b" to "/b"), [query_misjudged] ("?a=%7E" to
      "?a=~");
    - [absolute_kept]: "http://A/x" forwarded as "/x" with Host a meets both.

    SD347, the answer.  Neither direction holds as stated:
    [r3keep_not_violation] (a failure of [R3keep] on the target need not be
    a semantic violation) and [r3keep_not_guarantee] ([R3keep] does not
    guarantee the identity).  What does hold, [keep_target_sound]: if the
    three target aspects of [hnf] agree and the scheme agrees, [tid]
    agrees; so on a hop that grants no target aspect the only identity
    change [R3keep] misses is the scheme ([keep_target_scheme]).

    SD346, normalization and granted rewrites.  The target aspects [tgt]
    are [HAuth], [HPath], [HQuery] and the Host field (its only meaning is
    the authority, RFC 9110 §7.2).  [R3t sc P e]: [R3keep] with the target
    aspects replaced by [tid] when the step grants none of them, and by
    nothing when it grants one; [r3t_fixes]: the four legitimate
    normalizations above meet it, the scheme change fails it; [R3tdecl sc P e]: a step that
    grants a target aspect changes the identity exactly to that of its
    declared edit.  [r3keep_r3t]: [R3keep] and kept schemes give [R3t];
    [r3t_target]: on a policy that grants no target aspect, [R3t] says
    [TKept] at every hop; [r3t_differs]: a hop whose views differ on a
    non-target aspect fails [R3t], as it fails [R3sem]
    ([HIAdmit.wire_differs]); the four units on [R3keep] keep their basis.
    [gw_tdecl]: the path rewrite of [SMCore.gw_misdeclared] meets [R3t]
    and fails [R3tdecl]; [app_tdecl]: the "/app/" gateway of
    [HIHttp.prefix_step] meets it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec TwoHop HIHttp HISem SMCore.
From FvHttp Require NgxReq.
From Stdlib Require String.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Definition s2b := NgxReq.s2b.

(** ** SD344: the identity of the target resource *)

Definition scheme_of (sc t : bytes) : bytes :=
  match http_scheme t, split_first COLON t with
  | Some _, Some (s, _) => lower s
  | _, _ => sc
  end.

Fixpoint is_suffix (s u : bytes) : bool :=
  if Nat.eqb (length s) (length u) then bytes_eqb s u
  else match u with [] => false | _ :: u' => is_suffix s u' end.

Definition dport (sc : bytes) : bytes := if bytes_eqb sc s_https then s2b ":443" else s2b ":80".

(** The default port and an empty port are left out. *)
Definition drop_port (sc a : bytes) : bytes :=
  if is_suffix (dport sc) a then firstn (length a - length (dport sc)) a
  else if is_suffix [COLON] a then firstn (length a - 1) a else a.

Fixpoint split_on (c : byte) (u : bytes) : list bytes :=
  match u with
  | [] => [[]]
  | b :: u' => if byte_eqb b c then [] :: split_on c u'
               else match split_on c u' with s :: r => (b :: s) :: r | [] => [[b]] end
  end.

Definition s_dot : bytes := [x2e].
Definition s_dd : bytes := [x2e; x2e].

(** RFC 3986 §5.2.4 on the segments after the first "/"; [st] is the
    output, last segment first. *)
Fixpoint rds_go (st ss : list bytes) : list bytes :=
  match ss with
  | [] => st
  | s :: r =>
      if bytes_eqb s s_dot then rds_go (match r with [] => [] :: st | _ => st end) r
      else if bytes_eqb s s_dd then rds_go (match r with [] => [] :: tl st | _ => tl st end) r
      else rds_go (s :: st) r
  end.

Fixpoint join (ss : list bytes) : bytes :=
  match ss with [] => [] | [s] => s | s :: r => s ++ x2f :: join r end.

Definition rds (p : bytes) : bytes :=
  match p with
  | [] => [x2f]
  | b :: p' => if byte_eqb b x2f then x2f :: join (rev (rds_go [] (split_on x2f p'))) else p
  end.

Definition tid (sc : bytes) (v : fview) : bytes * list bytes * bytes * list bytes :=
  match v with
  | (m, t, fs, b) =>
      let s := scheme_of sc t in
      (s, map (drop_port s) (auth_of t fs), rds (pnorm (raw_path t)), map pnorm (raw_query t))
  end.

Definition TKept (sa sb : bytes) (a b : fview) : Prop := tid sa a = tid sb b.

(** The target aspects: the three parts of the target and the Host field,
    whose only meaning is the authority (RFC 9110 §7.2). *)
Definition tgt (x : ha) : Prop := x = HAuth \/ x = HPath \/ x = HQuery \/ x = HField s_host.

Definition tschem (sc : bytes) (v : fview) : bytes := match v with (_, t, _, _) => scheme_of sc t end.

(** [R3keep] on the target aspects and the scheme give the identity. *)
Theorem keep_target_sound sa sb a b : tschem sa a = tschem sb b ->
  hnf HAuth a = hnf HAuth b -> hnf HPath a = hnf HPath b -> hnf HQuery a = hnf HQuery b -> TKept sa sb a b.
Proof.
  destruct a as [[[m t] fs] c], b as [[[m' t'] fs'] c']. cbn [tschem hnf]. intros Sc Au Pa Qu.
  unfold TKept, tid. rewrite Sc, Au, Qu. injection Pa as Pa. rewrite Pa. reflexivity.
Qed.

(** ** SD345: concrete messages on a wire hop *)

Definition e2 (a b : fview) : @exec fview bool :=
  Exec (fun _ => 1) (fun _ j i => j = i) (fun k _ => match k with 0 => a | _ => b end) (fun k _ => k = 1) (fun _ _ _ _ => False).

Section Wire.
  Variables (g : bool -> nat -> fview -> Prop) (d : bool -> nat -> ha -> Prop) (rn : bool -> nat -> Prop).
  Let W := hpol hid g d rn.

  Lemma keep2 a b : (forall x, hnf x b = hnf x a) -> R3keep W (e2 a b).
  Proof.
    intros H [|k] j Lk Lj; cbn in Lk; [|lia]. destruct j as [|j]; [|cbn in Lj; lia].
    split; [exists 0; cbn; split; [lia|reflexivity]|]. intros i x _ _. exact (H x).
  Qed.

  Lemma nkeep2 a b x : hnf x b <> hnf x a -> ~ R3keep W (e2 a b).
  Proof. intros N K. destruct (K 0 0 ltac:(cbn; lia) ltac:(cbn; lia)) as [_ T]. exact (N (T 0 x eq_refl (fun f => f))). Qed.

  Lemma sem2 a b : R3keep W (e2 a b) <-> R3sem W (e2 a b).
  Proof.
    rewrite (r3sem_char W (e2 a b) (fun _ _ x _ _ => eq_refl) (fun _ _ _ => or_intror (fun f => f))).
    split; [intros K; split; [exact K|]; intros ? ? ? ? ? ? ? []|tauto].
  Qed.

  Definition v_get (t : bytes) (h : bytes) : fview := (s2b "GET", t, [(s_host, h)], []).

  Lemma same_fields t t' h x : (forall y, x <> HAuth -> x <> HPath -> x <> HQuery -> y = x -> hnf y (v_get t h) = hnf y (v_get t' h)).
  Proof. intros y A P Q E. subst y. destruct x; try reflexivity; congruence. Qed.

  Theorem scheme_missed :
    let a := v_get (s2b "http://a/x") (s2b "a") in let b := v_get (s2b "https://a/x") (s2b "a") in
    R3keep W (e2 a b) /\ R3sem W (e2 a b) /\ forall sc, ~ TKept sc sc a b.
  Proof.
    intros a b. assert (K : R3keep W (e2 a b)) by (apply keep2; intros []; reflexivity).
    split; [exact K|split; [exact (proj1 (sem2 a b) K)|]]. intros sc T. vm_compute in T. discriminate T.
  Qed.

  Theorem empty_path_misjudged :
    let a := v_get (s2b "http://a") (s2b "a") in let b := v_get (s2b "/") (s2b "a") in
    ~ R3keep W (e2 a b) /\ ~ R3sem W (e2 a b) /\ TKept (s2b "http") (s2b "http") a b.
  Proof.
    intros a b. assert (N : ~ R3keep W (e2 a b)) by (apply (nkeep2 _ _ HPath); vm_compute; discriminate).
    split; [exact N|split; [rewrite <- sem2; exact N|vm_compute; reflexivity]].
  Qed.

  Theorem port_misjudged :
    let a := v_get (s2b "/x") (s2b "a:80") in let b := v_get (s2b "/x") (s2b "a") in
    ~ R3keep W (e2 a b) /\ hnf HAuth a <> hnf HAuth b /\ TKept (s2b "http") (s2b "http") a b.
  Proof.
    intros a b. split; [apply (nkeep2 _ _ HAuth); vm_compute; discriminate|].
    split; [vm_compute; discriminate|vm_compute; reflexivity].
  Qed.

  Theorem dot_misjudged :
    let a := v_get (s2b "/a/../b") (s2b "a") in let b := v_get (s2b "/b") (s2b "a") in
    ~ R3keep W (e2 a b) /\ forall sc, TKept sc sc a b.
  Proof. intros a b. split; [apply (nkeep2 _ _ HPath); vm_compute; discriminate|intros sc; vm_compute; reflexivity]. Qed.

  Theorem query_misjudged :
    let a := v_get (s2b "/x?a=%7E") (s2b "a") in let b := v_get (s2b "/x?a=~") (s2b "a") in
    ~ R3keep W (e2 a b) /\ forall sc, TKept sc sc a b.
  Proof. intros a b. split; [apply (nkeep2 _ _ HQuery); vm_compute; discriminate|intros sc; vm_compute; reflexivity]. Qed.

  Theorem absolute_kept :
    let a := v_get (s2b "http://A/x") (s2b "a") in let b := v_get (s2b "/x") (s2b "a") in
    R3keep W (e2 a b) /\ TKept (s2b "http") (s2b "http") a b.
  Proof.
    intros a b. split; [apply keep2; intros []; try reflexivity; vm_compute; reflexivity|vm_compute; reflexivity].
  Qed.

  (** ** SD347 *)
  Theorem r3keep_not_violation : exists a b, ~ R3keep W (e2 a b) /\ ~ R3sem W (e2 a b) /\ forall sc, TKept sc sc a b.
  Proof.
    exists (v_get (s2b "/a/../b") (s2b "a")), (v_get (s2b "/b") (s2b "a")).
    destruct dot_misjudged as [N T]. split; [exact N|split; [rewrite <- sem2; exact N|exact T]].
  Qed.

  Theorem r3keep_not_guarantee : exists a b, R3keep W (e2 a b) /\ R3sem W (e2 a b) /\ forall sc, ~ TKept sc sc a b.
  Proof. eexists _, _. exact scheme_missed. Qed.
End Wire.

(** On a hop that grants no target aspect, [R3keep] keeps the identity
    whenever the scheme is kept. *)
Theorem keep_target_scheme {Q} (P : @policy fview ha (list bytes) Q) (e : @exec fview Q) (sc : nat -> bytes) k j i :
  p_nf P = hnf -> R3keep P e -> k < p_last P -> j < msgs e (S k) -> src e k j i ->
  (forall x, tgt x -> ~ granted (p_st P k) x) ->
  tschem (sc (S k)) (view e (S k) j) = tschem (sc k) (view e k i) -> TKept (sc (S k)) (sc k) (view e (S k) j) (view e k i).
Proof.
  intros Nf K Lk Lj Si G Sc. destruct (K k j Lk Lj) as [_ T]. rewrite Nf in T.
  apply keep_target_sound; [exact Sc|..]; apply T; [exact Si|apply G; left; reflexivity|exact Si|apply G; right; left; reflexivity|exact Si|apply G; right; right; left; reflexivity].
Qed.

(** ** SD346: the target clause on its own *)
Section R3t.
  Context {Q : Type}.
  Variables (sc : nat -> bytes) (P : @policy fview ha (list bytes) Q).

  Definition tgranted (k : nat) : Prop := exists x, tgt x /\ granted (p_st P k) x.

  Definition R3t (e : @exec fview Q) : Prop :=
    forall k j, k < p_last P -> j < msgs e (S k) ->
      (exists i, i < msgs e k /\ src e k j i) /\
      forall i, src e k j i ->
        (forall x, ~ tgt x -> ~ granted (p_st P k) x -> p_nf P x (view e (S k) j) = p_nf P x (view e k i)) /\
        (~ tgranted k -> TKept (sc (S k)) (sc k) (view e (S k) j) (view e k i)).

  Definition R3tdecl (e : @exec fview Q) : Prop :=
    forall k j i, k < p_last P -> j < msgs e (S k) -> src e k j i -> tgranted k ->
      TKept (sc (S k)) (sc k) (view e (S k) j) (edit (p_st P k) (view e k i)).

  Theorem r3keep_r3t e : p_nf P = hnf -> R3keep P e ->
    (forall k j i, k < p_last P -> j < msgs e (S k) -> src e k j i -> tschem (sc (S k)) (view e (S k) j) = tschem (sc k) (view e k i)) ->
    R3t e.
  Proof.
    intros Nf K Sc k j Lk Lj. destruct (K k j Lk Lj) as [Ex T]. split; [exact Ex|]. intros i Si. split.
    - intros x _ G. exact (T i x Si G).
    - intros NG. apply (keep_target_scheme P e sc k j i Nf K Lk Lj Si); [|exact (Sc k j i Lk Lj Si)].
      intros x X G. exact (NG (ex_intro _ x (conj X G))).
  Qed.

  Theorem r3t_target e : (forall k, k < p_last P -> ~ tgranted k) -> R3t e ->
    forall k j i, k < p_last P -> j < msgs e (S k) -> src e k j i -> TKept (sc (S k)) (sc k) (view e (S k) j) (view e k i).
  Proof. intros NG R k j i Lk Lj Si. destruct (R k j Lk Lj) as [_ T]. exact (proj2 (T i Si) (NG k Lk)). Qed.

  Theorem r3t_differs e x : 0 < p_last P -> 0 < msgs e 1 -> ~ tgt x -> ~ granted (p_st P 0) x ->
    (forall i, src e 0 0 i -> p_nf P x (view e 1 0) <> p_nf P x (view e 0 i)) -> ~ R3t e.
  Proof.
    intros L M X G D R. destruct (R 0 0 L M) as ((i & _ & Si) & T). exact (D i Si (proj1 (T i Si) x X G)).
  Qed.
End R3t.

(** ** SD346: [R3t] on the wire witnesses *)
Section WireT.
  Variables (g : bool -> nat -> fview -> Prop) (d : bool -> nat -> ha -> Prop) (rn : bool -> nat -> Prop).
  Let W := hpol hid g d rn.

  Lemma t2 sc a b : (forall x, ~ tgt x -> hnf x b = hnf x a) -> TKept sc sc a b -> R3t (fun _ => sc) W (e2 a b).
  Proof.
    intros H T [|k] j Lk Lj; cbn in Lk; [|lia]. destruct j as [|j]; [|cbn in Lj; lia].
    split; [exists 0; cbn; split; [lia|reflexivity]|]. intros i Si. cbn in Si. subst i. split.
    - intros x X _. exact (H x X).
    - intros _. symmetry. exact T.
  Qed.

  Lemma nt2 sc a b : ~ TKept sc sc a b -> ~ R3t (fun _ => sc) W (e2 a b).
  Proof.
    intros N R. destruct (R 0 0 ltac:(cbn; lia) ltac:(cbn; lia)) as [_ T].
    apply N. symmetry. apply (proj2 (T 0 eq_refl)). intros (x & _ & G). exact G.
  Qed.

  Lemma vget_nt t t' h h' x : ~ tgt x -> hnf x (v_get t' h') = hnf x (v_get t h).
  Proof.
    intros X. destruct x as [| | | |nm|]; try reflexivity; try (exfalso; apply X; unfold tgt; auto; fail).
    cbn [hnf v_get]. unfold field_values. cbn [filter fst].
    destruct (bytes_eqb (lower s_host) nm) eqn:E; [|reflexivity].
    exfalso. apply X. right; right; right. apply bytes_eqb_eq in E. rewrite <- E. reflexivity.
  Qed.

  (** The four legitimate normalizations meet [R3t]; the scheme change fails it. *)
  Definition H : nat -> bytes := fun _ => s2b "http".

  Theorem r3t_fixes :
    (R3t H W (e2 (v_get (s2b "http://a") (s2b "a")) (v_get (s2b "/") (s2b "a")))) /\
    (R3t H W (e2 (v_get (s2b "/x") (s2b "a:80")) (v_get (s2b "/x") (s2b "a")))) /\
    (R3t H W (e2 (v_get (s2b "/a/../b") (s2b "a")) (v_get (s2b "/b") (s2b "a")))) /\
    (R3t H W (e2 (v_get (s2b "/x?a=%7E") (s2b "a")) (v_get (s2b "/x?a=~") (s2b "a")))) /\
    ~ (R3t H W (e2 (v_get (s2b "http://a/x") (s2b "a")) (v_get (s2b "https://a/x") (s2b "a")))).
  Proof.
    refine (conj _ (conj _ (conj _ (conj _ _))));
      [..|apply nt2; vm_compute; discriminate];
      (apply t2; [intros x X; apply vget_nt; exact X|vm_compute; reflexivity]).
  Qed.
End WireT.

(** The gateway of [SMCore.gw_misdeclared] and the "/app/" gateway. *)
Theorem gw_tdecl g d rn :
  R3t (fun _ => s2b "http") (hpol t_path g d rn) e_gw /\ ~ R3tdecl (fun _ => s2b "http") (hpol t_path g d rn) e_gw.
Proof.
  split.
  - intros [|k] j Lk Lj; cbn in Lk; [|lia]. destruct j as [|j]; [|cbn in Lj; lia].
    split; [exists 0; cbn; split; [lia|reflexivity]|]. intros i _. split.
    + intros x X G. destruct x; cbn in G; try reflexivity; exfalso; apply X; unfold tgt; auto.
    + intros NG. exfalso. apply NG. exists HPath. split; [right; left|]; reflexivity.
  - intros D. specialize (D 0 0 0 ltac:(cbn; lia) ltac:(cbn; lia) eq_refl (ex_intro _ HPath (conj (or_intror (or_introl eq_refl)) eq_refl))).
    vm_compute in D. discriminate D.
Qed.

Definition e_app : @exec fview unit :=
  Exec (fun _ => 1) (fun _ j i => j = i) (fun k _ => match k with 0 => gw_in | _ => gw_out end) (fun k _ => k = 1) (fun _ _ _ _ => False).

Theorem app_tdecl : R3tdecl (fun _ => s2b "http") gw_pol e_app /\ R3t (fun _ => s2b "http") gw_pol e_app.
Proof.
  split.
  - intros [|k] j i Lk Lj Si _; cbn in Lk; [|lia]. destruct j as [|j]; [|cbn in Lj; lia]. cbn in Si. subst i. reflexivity.
  - intros [|k] j Lk Lj; cbn in Lk; [|lia]. destruct j as [|j]; [|cbn in Lj; lia].
    split; [exists 0; cbn; split; [lia|reflexivity]|]. intros i Si. cbn in Si. subst i. split.
    + intros x X G. pose proof (prefix_framed x gw_in G) as F. exact F.
    + intros NG. exfalso. apply NG. exists HPath. split; [right; left|]; reflexivity.
Qed.
