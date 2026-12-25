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
      9112 §3.2.1 requires "/" for an empty path when a GET is sent in
      origin-form to the origin server) fails [R3keep] and names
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
    nothing when it grants one (too wide: [tgranted_too_wide] below);
    [r3t_fixes]: the four URI-equivalent changes above meet it, the scheme
    change fails it; [R3tdecl sc P e]: a step that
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
From FvHttp Require NgxReq HFTargetUri HFOrigin HFUri.
From FvHttp Require Import Abnf.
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

(** * SDII-F84–F88: target identity by component, on HF's target URI

    [hident cx v]: the identity HF gives the target of [v] at a component
    whose inbound connection is [cx] ([HFTargetUri.target_of], then
    [HFOrigin.ident_of]: origin, normalized path, normalized query).  It
    replaces [tid] for the revised clause; [tid] stays for the first-round
    theorems above.

    SDII-F86, SDII-F89, SDII-F90, the domain.  [tclass_of cx v]:
    [TUnsupported] (CONNECT, authority- or asterisk-form, OPTIONS for the
    server as a whole; ordinary OPTIONS is supported), [TNoAuth] (HF gives
    no target URI or no origin: no single Host and no default authority),
    [TIdent] (the model can make the identity).  [IdentT] is [TIdent]; it
    is not HTTP/1.1 compliance, which is [Compliant] (the target grammar
    and the Host rules); [host_cases] keeps them apart (missing, repeated
    and invalid Host, a default authority, absolute-form).  No result
    needs [Compliant]; non-compliant requests stay in the domain.
    [TargetJudged]: every hop has a source with an identity; without it
    [TargetIntegrity] holds vacuously ([unjudged]).  [noauth_collide]: two
    requests without an authority have the same [tid] and no identity.
    Equal [hident] means equivalent after the RFC 9110 §4.2.3
    normalization HF chose; different [hident] does not by itself mean
    different resources, except across schemes (RFC 9110 §4.2.2,
    [HFOrigin.scheme_separates]).

    SDII-F85, grants by component.  [tcomp]: scheme [CS], authority [CA]
    (host and port), path [CP], query [CQ].  [gT P k d]: the scheme is
    granted by no aspect; the authority by [HAuth] (a grant of the Host
    field alone, as [HIHttp.host_step], must keep the authority); the path
    by [HPath]; the query by [HQuery].  [tgranted_too_wide]: a step
    granted only the path changes "http://a/x" into "https://b/y" and
    meets [R3t]; it fails [R3tc].  [app_r3tc]: the "/app/" gateway,
    granted the path, meets [R3tc].  [r3tc_chain]: a component that no
    step on the way is granted is the same at both ends of every chain.
    [r3tc_fixes]: the five first-round witnesses, again.

    SDII-F88, three parts.  [R3tc] = [SourceExists] /\ [NonTargetKept] /\
    [TargetIntegrity]; each has a meaning of its own: every read message
    has a source; no ungranted aspect outside the target changes; a valid
    target stays valid and keeps every ungranted component.

    SDII-F84, SDII-F91, forwarding.  [fwd_ok dir]: what RFC 9110 §7.7 lets
    a proxy do to the path and the query, by where the request goes next
    ([ToProxy]: as received, absolute-form; [ToOrigin]: origin-form, an
    empty path becoming "/", RFC 9112 §3.2.1).  [fwd_cases]: an empty path
    kept to a proxy and turned into "/" to the origin are accepted, a
    changed path is rejected either way; the port witness is accepted, the
    dot-segment and query witnesses are not.  So
    [R3tc] (identity) accepts all four, and the conformance of a proxy is
    a separate requirement of the protocol (HF, HS), not of [R3tc].  The
    executions [e2] give the two views directly; they are not shown to
    come from one HF execution.

    SDII-F92: [host_variants]: a second Host line at the reader, with an
    origin-form target, loses the identity without a default authority,
    keeps it with the writer's authority as default and changes it with
    another; with an absolute-form target the identity is the target's.
    The Host error itself is [Compliant], not identity.  SDII-F93:
    [keep_tc_apart]: [R3keep] and [R3tc] imply each other in neither
    direction. *)

Definition hreq (v : fview) : request := match v with (m, t, fs, b) => mkRequest m t (1, 1) fs b [] end.

Definition hident (cx : HFTargetUri.inbound) (v : fview) : option HFOrigin.ident :=
  match HFTargetUri.target_of cx (hreq v) with Some u => HFOrigin.ident_of u | None => None end.

Inductive tclass := TIdent | TNoAuth | TUnsupported.

(** CONNECT, the asterisk form, and OPTIONS for the server as a whole (an
    absolute-form target with an empty path, RFC 9110 §4.2.3, RFC 9112
    §3.2.4) are not supported; OPTIONS with any other target is. *)
Definition supported (v : fview) : bool :=
  match v with (m, t, _, _) =>
    negb (bytes_eqb m s_CONNECT) &&
    match HFTargetUri.form_of m t with HFTargetUri.FOrigin | HFTargetUri.FAbsolute => true | _ => false end &&
    negb (HFTargetUri.server_wide m (HFUri.parse_ref t))
  end.

(** [TIdent]: the model can make the identity of the target.  It says
    nothing of whether the request meets HTTP/1.1; that is [Compliant]. *)
Definition tclass_of (cx : HFTargetUri.inbound) (v : fview) : tclass :=
  if negb (supported v) then TUnsupported
  else match hident cx v with Some _ => TIdent | None => TNoAuth end.

Definition IdentT (cx : HFTargetUri.inbound) (v : fview) : Prop := tclass_of cx v = TIdent.

(** The request-target grammar of the profile and the Host rules (RFC 9112
    §3.2: one Host field with a valid value). *)
Definition Compliant (p : Profile) (v : fview) : Prop :=
  match v with (m, t, fs, _) => target_ok p m t && host_ok 1 fs = true end.

Lemma identt_some cx v : IdentT cx v -> exists i, hident cx v = Some i.
Proof.
  unfold IdentT, tclass_of. destruct (negb (supported v)); [discriminate|].
  destruct (hident cx v) as [i|]; [intros _; exists i; reflexivity|discriminate].
Qed.

Definition cxh : HFTargetUri.inbound := HFTargetUri.mkIn None false None.

Theorem noauth_collide :
  let a := (s2b "GET", s2b "/x", [], []) : fview in
  let b := (s2b "GET", s2b "/x", [(s_host, s2b "a"); (s_host, s2b "b")], []) : fview in
  TKept (s2b "http") (s2b "http") a b /\ tclass_of cxh a = TNoAuth /\ tclass_of cxh b = TNoAuth.
Proof. intros a b. split; [|split]; vm_compute; reflexivity. Qed.

Definition cxd (a : bytes) : HFTargetUri.inbound := HFTargetUri.mkIn None false (Some a).
Definition v_fs (t : bytes) (fs : list field) : fview := (s2b "GET", t, fs, []).

Theorem tclass_cases :
  tclass_of cxh (s2b "OPTIONS", s2b "*", [(s_host, s2b "a")], []) = TUnsupported /\
  tclass_of cxh (s2b "OPTIONS", s2b "http://a", [(s_host, s2b "a")], []) = TUnsupported /\
  tclass_of cxh (s2b "OPTIONS", s2b "/x", [(s_host, s2b "a")], []) = TIdent /\
  tclass_of cxh (s2b "CONNECT", s2b "a:443", [(s_host, s2b "a:443")], []) = TUnsupported /\
  tclass_of cxh (v_get (s2b "/x") (s2b "a")) = TIdent.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** SDII-F89: identity and compliance apart. *)
Theorem host_cases :
  (tclass_of cxh (v_fs (s2b "/x") []) = TNoAuth /\ ~ Compliant strict (v_fs (s2b "/x") [])) /\
  (tclass_of (cxd (s2b "d")) (v_fs (s2b "/x") []) = TIdent /\ ~ Compliant strict (v_fs (s2b "/x") [])) /\
  (tclass_of cxh (v_fs (s2b "/x") [(s_host, s2b "a"); (s_host, s2b "b")]) = TNoAuth /\
     ~ Compliant strict (v_fs (s2b "/x") [(s_host, s2b "a"); (s_host, s2b "b")])) /\
  (tclass_of cxh (v_fs (s2b "/x") [(s_host, s2b "a b")]) = TIdent /\ ~ Compliant strict (v_fs (s2b "/x") [(s_host, s2b "a b")])) /\
  (tclass_of cxh (v_fs (s2b "http://a/x") [(s_host, s2b "a"); (s_host, s2b "b")]) = TIdent /\
     ~ Compliant strict (v_fs (s2b "http://a/x") [(s_host, s2b "a"); (s_host, s2b "b")])) /\
  (tclass_of cxh (v_get (s2b "/x") (s2b "a")) = TIdent /\ Compliant strict (v_get (s2b "/x") (s2b "a"))).
Proof. unfold Compliant. repeat split; vm_compute; first [reflexivity|discriminate]. Qed.

Inductive tcomp := CS | CA | CP | CQ.

Definition CompEq (d : tcomp) (a b : HFOrigin.ident) : Prop :=
  match d with
  | CS => HFOrigin.o_scheme (HFOrigin.i_origin a) = HFOrigin.o_scheme (HFOrigin.i_origin b)
  | CA => HFOrigin.o_host (HFOrigin.i_origin a) = HFOrigin.o_host (HFOrigin.i_origin b) /\
          HFOrigin.o_port (HFOrigin.i_origin a) = HFOrigin.o_port (HFOrigin.i_origin b)
  | CP => HFOrigin.i_path a = HFOrigin.i_path b
  | CQ => HFOrigin.i_query a = HFOrigin.i_query b
  end.

Lemma compeq_refl d a : CompEq d a a.
Proof. destruct d; cbn; auto. Qed.
Lemma compeq_trans d a b c : CompEq d a b -> CompEq d b c -> CompEq d a c.
Proof. destruct d; cbn; intuition congruence. Qed.

(** All four components agree exactly when the identities do. *)
Theorem comps_ident a b : (forall d, CompEq d a b) <-> a = b.
Proof.
  split; [|intros <- d; apply compeq_refl]. intros H.
  destruct a as [[s1 h1 p1] q1 r1], b as [[s2 h2 p2] q2 r2].
  pose proof (H CS) as E1; pose proof (H CA) as [E2 E3]; pose proof (H CP) as E4; pose proof (H CQ) as E5.
  cbn in E1, E2, E3, E4, E5. subst. reflexivity.
Qed.

Section R3tc.
  Context {Q : Type}.
  Variables (cx : nat -> HFTargetUri.inbound) (P : @policy fview ha (list bytes) Q).

  Definition gT (k : nat) (d : tcomp) : Prop :=
    match d with
    | CS => False
    | CA => granted (p_st P k) HAuth
    | CP => granted (p_st P k) HPath
    | CQ => granted (p_st P k) HQuery
    end.

  Definition SourceExists (e : @exec fview Q) : Prop :=
    forall k j, k < p_last P -> j < msgs e (S k) -> exists i, i < msgs e k /\ src e k j i.
  Definition NonTargetKept (e : @exec fview Q) : Prop :=
    forall k j i x, k < p_last P -> j < msgs e (S k) -> src e k j i -> ~ tgt x -> ~ granted (p_st P k) x ->
      p_nf P x (view e (S k) j) = p_nf P x (view e k i).
  Definition TargetIntegrity (e : @exec fview Q) : Prop :=
    forall k j i, k < p_last P -> j < msgs e (S k) -> src e k j i -> IdentT (cx k) (view e k i) ->
      IdentT (cx (S k)) (view e (S k) j) /\
      forall a b, hident (cx k) (view e k i) = Some a -> hident (cx (S k)) (view e (S k) j) = Some b ->
        forall d, ~ gT k d -> CompEq d a b.

  Definition R3tc (e : @exec fview Q) : Prop := SourceExists e /\ NonTargetKept e /\ TargetIntegrity e.

  (** SDII-F90: [TargetIntegrity] judges a hop only if its source has an
      identity; [TargetJudged]: every hop is judged.  [R3tc] without it
      means "not violated where the model can tell", not "kept". *)
  Definition TargetJudged (e : @exec fview Q) : Prop :=
    forall k j i, k < p_last P -> j < msgs e (S k) -> src e k j i -> IdentT (cx k) (view e k i).

  Lemma anc_le e k i m j : anc P e k i m j -> k <= m.
  Proof. induction 1; lia. Qed.

  (** No step on the way is granted [d]: [d] is the same at both ends. *)
  Theorem r3tc_chain e d k i m j : R3tc e -> anc P e k i m j -> IdentT (cx k) (view e k i) ->
    (forall m', k <= m' -> m' < m -> ~ gT m' d) ->
    IdentT (cx m) (view e m j) /\
    forall a b, hident (cx k) (view e k i) = Some a -> hident (cx m) (view e m j) = Some b -> CompEq d a b.
  Proof.
    intros (_ & _ & T) H V. induction H as [|m j j' H IH Lm Lj Sj]; intros G.
    - split; [exact V|]. intros a b A B. rewrite A in B. injection B as <-. apply compeq_refl.
    - pose proof (anc_le _ _ _ _ _ H) as Le.
      destruct (IH (fun m' L1 L2 => G m' L1 ltac:(lia))) as [Vm Cm].
      destruct (T m j' j Lm Lj Sj Vm) as [Vs Cs]. split; [exact Vs|].
      intros a b A B. destruct (identt_some _ _ Vm) as (c & C).
      exact (compeq_trans d a c b (Cm a c A C) (Cs c b C B d (G m Le ltac:(lia)))).
  Qed.

  Theorem r3tc_differs e x : 0 < p_last P -> 0 < msgs e 1 -> ~ tgt x -> ~ granted (p_st P 0) x ->
    (forall i, src e 0 0 i -> p_nf P x (view e 1 0) <> p_nf P x (view e 0 i)) -> ~ R3tc e.
  Proof.
    intros L M X G D (Se & N & _). destruct (Se 0 0 L M) as (i & _ & Si). exact (D i Si (N 0 0 i x L M Si X G)).
  Qed.
End R3tc.

(** ** The witnesses, on HF's identity *)
Section WireTc.
  Variables (g : bool -> nat -> fview -> Prop) (d : bool -> nat -> ha -> Prop) (rn : bool -> nat -> Prop).

  Lemma tc2 cx (t : @step fview ha) a b : (forall x, ~ tgt x -> hnf x b = hnf x a) -> IdentT cx b -> hident cx a = hident cx b ->
    R3tc (fun _ => cx) (hpol t g d rn) (e2 a b).
  Proof.
    intros H V E. split; [|split].
    - intros [|k] j Lk Lj; cbn in Lk; [|lia]. destruct j as [|j]; [|cbn in Lj; lia]. exists 0; cbn; split; [lia|reflexivity].
    - intros [|k] j i x Lk Lj Si X _; cbn in Lk; [|lia]. cbn in Si. subst i. destruct j; [exact (H x X)|cbn in Lj; lia].
    - intros [|k] j i Lk Lj Si _; cbn in Lk; [|lia]. destruct j as [|j]; [|cbn in Lj; lia]. cbn in Si. subst i.
      split; [exact V|]. intros a' b' A B dd _. cbn in A, B. rewrite E, B in A. injection A as <-. apply compeq_refl.
  Qed.

  Lemma ntc2 cx (t : @step fview ha) a b dd ia ib : IdentT cx a -> hident cx a = Some ia -> hident cx b = Some ib ->
    ~ gT (hpol t g d rn) 0 dd -> ~ CompEq dd ia ib -> ~ R3tc (fun _ => cx) (hpol t g d rn) (e2 a b).
  Proof.
    intros V A B G N (_ & _ & T). destruct (T 0 0 0 ltac:(cbn; lia) ltac:(cbn; lia) eq_refl V) as [_ C].
    exact (N (C ia ib A B dd G)).
  Qed.

  Theorem r3tc_fixes :
    (R3tc (fun _ => cxh) (hpol hid g d rn) (e2 (v_get (s2b "http://a") (s2b "a")) (v_get (s2b "/") (s2b "a")))) /\
    (R3tc (fun _ => cxh) (hpol hid g d rn) (e2 (v_get (s2b "/x") (s2b "a:80")) (v_get (s2b "/x") (s2b "a")))) /\
    (R3tc (fun _ => cxh) (hpol hid g d rn) (e2 (v_get (s2b "/a/../b") (s2b "a")) (v_get (s2b "/b") (s2b "a")))) /\
    (R3tc (fun _ => cxh) (hpol hid g d rn) (e2 (v_get (s2b "/x?a=%7E") (s2b "a")) (v_get (s2b "/x?a=~") (s2b "a")))) /\
    (R3tc (fun _ => cxh) (hpol hid g d rn) (e2 (v_get (s2b "http://A/x") (s2b "a")) (v_get (s2b "/x") (s2b "a")))) /\
    ~ (R3tc (fun _ => cxh) (hpol hid g d rn) (e2 (v_get (s2b "http://a/x") (s2b "a")) (v_get (s2b "https://a/x") (s2b "a")))).
  Proof.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _)))));
      [..|refine (ntc2 cxh hid _ _ CS _ _ _ _ _ (fun f => f) _); [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; discriminate]];
      (apply tc2; [intros x X; apply vget_nt; exact X|vm_compute; reflexivity|vm_compute; reflexivity]).
  Qed.

  (** A grant of the path alone does not let the scheme or the authority change. *)
  Theorem tgranted_too_wide :
    let a := v_get (s2b "http://a/x") (s2b "a") in let b := v_get (s2b "https://b/y") (s2b "a") in
    R3t (fun _ => s2b "http") (hpol t_path g d rn) (e2 a b) /\ ~ R3tc (fun _ => cxh) (hpol t_path g d rn) (e2 a b).
  Proof.
    intros a b. split.
    - intros [|k] j Lk Lj; cbn in Lk; [|lia]. destruct j as [|j]; [|cbn in Lj; lia].
      split; [exists 0; cbn; split; [lia|reflexivity]|]. intros i Si. cbn in Si. subst i. split.
      + intros x X _. apply vget_nt. exact X.
      + intros NG. exfalso. apply NG. exists HPath. split; [right; left|]; reflexivity.
    - refine (ntc2 cxh t_path _ _ CS _ _ _ _ _ (fun f => f) _); [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; discriminate].
  Qed.
End WireTc.

(** The "/app/" gateway, granted the path, keeps scheme, authority and query. *)
Theorem app_r3tc : R3tc (fun _ => cxh) gw_pol e_app.
Proof.
  split; [|split].
  - intros [|k] j Lk Lj; cbn in Lk; [|lia]. destruct j as [|j]; [|cbn in Lj; lia]. exists 0; cbn; split; [lia|reflexivity].
  - intros [|k] j i x Lk Lj Si X G; cbn in Lk; [|lia]. cbn in Si. subst i. destruct j; [|cbn in Lj; lia].
    exact (prefix_framed x gw_in G).
  - intros [|k] j i Lk Lj Si _; cbn in Lk; [|lia]. destruct j as [|j]; [|cbn in Lj; lia]. cbn in Si. subst i.
    split; [vm_compute; reflexivity|]. intros a b A B dd G. cbn in A, B. vm_compute in A, B. injection A as <-. injection B as <-.
    destruct dd; [vm_compute; reflexivity|vm_compute; split; reflexivity|exfalso; apply G; reflexivity|vm_compute; reflexivity].
Qed.

(** ** SDII-F84, SDII-F91: what a proxy may do to the path and the query

    [fdir]: where the request goes next.  To a proxy it goes in
    absolute-form with the path and the query as received; to the origin
    server in origin-form, an empty path becoming "/" (RFC 9112 §3.2.1,
    §3.2.2; RFC 9110 §7.7).  OPTIONS with an empty path is out of scope
    ([supported]). *)
Inductive fdir := ToProxy | ToOrigin.

Definition fwd_okb (dir : fdir) (cx : HFTargetUri.inbound) (a b : fview) : bool :=
  let '(_, tb, _, _) := b in
  match HFTargetUri.target_of cx (hreq a), HFTargetUri.target_of cx (hreq b) with
  | Some u, Some w =>
      let pa := HFUri.u_path u in
      match dir, HFTargetUri.form_of (s2b "GET") tb with
      | ToProxy, HFTargetUri.FAbsolute => bytes_eqb (HFUri.u_path w) pa
      | ToOrigin, HFTargetUri.FOrigin => bytes_eqb (HFUri.u_path w) (if is_nil pa then [x2f] else pa)
      | _, _ => false
      end &&
      match HFUri.u_qry u, HFUri.u_qry w with Some q, Some r => bytes_eqb q r | None, None => true | _, _ => false end
  | _, _ => false
  end.
Definition fwd_ok dir cx a b : Prop := fwd_okb dir cx a b = true.

Theorem fwd_cases :
  fwd_ok ToProxy cxh (v_get (s2b "http://a") (s2b "a")) (v_get (s2b "http://a") (s2b "a")) /\
  fwd_ok ToOrigin cxh (v_get (s2b "http://a") (s2b "a")) (v_get (s2b "/") (s2b "a")) /\
  ~ fwd_ok ToOrigin cxh (v_get (s2b "/x") (s2b "a")) (v_get (s2b "/y") (s2b "a")) /\
  ~ fwd_ok ToProxy cxh (v_get (s2b "http://a/x") (s2b "a")) (v_get (s2b "http://a/y") (s2b "a")) /\
  fwd_ok ToOrigin cxh (v_get (s2b "/x") (s2b "a:80")) (v_get (s2b "/x") (s2b "a")) /\
  ~ fwd_ok ToOrigin cxh (v_get (s2b "/a/../b") (s2b "a")) (v_get (s2b "/b") (s2b "a")) /\
  ~ fwd_ok ToOrigin cxh (v_get (s2b "/x?a=%7E") (s2b "a")) (v_get (s2b "/x?a=~") (s2b "a")).
Proof. unfold fwd_ok. repeat split; vm_compute; first [reflexivity|discriminate]. Qed.

(** ** SDII-F90, SDII-F92, SDII-F93 *)
Lemma hosts_only fs : Forall (fun f => fst f = s_host) fs -> forall nm, nm <> s_host -> field_values nm fs = [].
Proof.
  intros F nm N. induction F as [|[n v] fs E F IH]; [reflexivity|]. cbn in E. subst n.
  unfold field_values in *. cbn [filter fst]. assert (L : lower s_host = s_host) by reflexivity. rewrite L.
  destruct (bytes_eqb s_host nm) eqn:B; [apply bytes_eqb_eq in B; congruence|exact IH].
Qed.

Lemma hosts_nt t fs fs' x : Forall (fun f => fst f = s_host) fs -> Forall (fun f => fst f = s_host) fs' -> ~ tgt x ->
  hnf x (v_fs t fs') = hnf x (v_fs t fs).
Proof.
  intros F F' X. destruct x as [| | | |nm|]; try reflexivity; try (exfalso; apply X; unfold tgt; auto; fail).
  cbn [hnf v_fs]. assert (N : nm <> s_host) by (intros ->; apply X; right; right; right; reflexivity).
  rewrite (hosts_only fs F nm N), (hosts_only fs' F' nm N). reflexivity.
Qed.

Section Host.
  Variables (g : bool -> nat -> fview -> Prop) (d : bool -> nat -> ha -> Prop) (rn : bool -> nat -> Prop).
  Let W := hpol hid g d rn.

  Lemma lost_ident cx a b : IdentT cx a -> ~ IdentT cx b -> ~ R3tc (fun _ => cx) W (e2 a b).
  Proof. intros A B (_ & _ & T). exact (B (proj1 (T 0 0 0 ltac:(cbn; lia) ltac:(cbn; lia) eq_refl A))). Qed.

  (** A second Host line reaches the reader: what it does to the target
      depends on the form of the target and on the default authority. *)
  Theorem host_variants :
    let h1 := [(s_host, s2b "a")] in let h2 := [(s_host, s2b "a"); (s_host, s2b "b")] in
    ~ R3tc (fun _ => cxh) W (e2 (v_fs (s2b "/x") h1) (v_fs (s2b "/x") h2)) /\
    R3tc (fun _ => cxd (s2b "a")) W (e2 (v_fs (s2b "/x") h1) (v_fs (s2b "/x") h2)) /\
    ~ R3tc (fun _ => cxd (s2b "b")) W (e2 (v_fs (s2b "/x") h1) (v_fs (s2b "/x") h2)) /\
    R3tc (fun _ => cxh) W (e2 (v_fs (s2b "http://a/x") h1) (v_fs (s2b "http://a/x") h2)) /\
    ~ Compliant strict (v_fs (s2b "/x") h2) /\ ~ Compliant strict (v_fs (s2b "http://a/x") h2).
  Proof.
    intros h1 h2. assert (F1 : Forall (fun f => fst f = s_host) h1) by (repeat constructor).
    assert (F2 : Forall (fun f => fst f = s_host) h2) by (repeat constructor).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - apply lost_ident; vm_compute; [reflexivity|discriminate].
    - apply tc2; [intros x X; apply hosts_nt; assumption|vm_compute; reflexivity|vm_compute; reflexivity].
    - refine (ntc2 g d rn (cxd (s2b "b")) hid _ _ CA _ _ _ _ _ (fun f => f) _); [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; intros [H _]; discriminate H].
    - apply tc2; [intros x X; apply hosts_nt; assumption|vm_compute; reflexivity|vm_compute; reflexivity].
    - unfold Compliant; vm_compute; discriminate.
    - unfold Compliant; vm_compute; discriminate.
  Qed.

  (** An unsupported source, or one with no authority: [TargetIntegrity]
      holds whatever the reader gets, and the hop is not judged. *)
  Theorem unjudged :
    let o := (s2b "OPTIONS", s2b "*", [(s_host, s2b "a")], []) : fview in
    let n := v_fs (s2b "/x") [] in let z := v_get (s2b "/evil") (s2b "b") in
    (TargetIntegrity (fun _ => cxh) W (e2 o z) /\ ~ TargetJudged (fun _ => cxh) W (e2 o z)) /\
    (TargetIntegrity (fun _ => cxh) W (e2 n z) /\ ~ TargetJudged (fun _ => cxh) W (e2 n z)).
  Proof.
    intros o n z. split; split.
    - intros [|k] j i Lk _ Si I; cbn in Lk; [|lia]. cbn in Si. subst i. exfalso. vm_compute in I. discriminate I.
    - intros J. specialize (J 0 0 0 ltac:(cbn; lia) ltac:(cbn; lia) eq_refl). vm_compute in J. discriminate J.
    - intros [|k] j i Lk _ Si I; cbn in Lk; [|lia]. cbn in Si. subst i. exfalso. vm_compute in I. discriminate I.
    - intros J. specialize (J 0 0 0 ltac:(cbn; lia) ltac:(cbn; lia) eq_refl). vm_compute in J. discriminate J.
  Qed.

  (** SDII-F93: neither of [R3keep] and [R3tc] implies the other. *)
  Theorem keep_tc_apart :
    (exists a b, R3keep W (e2 a b) /\ ~ R3tc (fun _ => cxh) W (e2 a b)) /\
    (exists a b, R3tc (fun _ => cxh) W (e2 a b) /\ ~ R3keep W (e2 a b)).
  Proof.
    destruct (r3tc_fixes g d rn) as (_ & _ & D & _ & _ & Sc). split.
    - eexists _, _. split; [exact (proj1 (scheme_missed g d rn))|exact Sc].
    - eexists _, _. split; [exact D|exact (proj1 (dot_misjudged g d rn))].
  Qed.
End Host.
