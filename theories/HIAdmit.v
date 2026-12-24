(** * SDII-F11, SDII-F12 (file HIAdmit): where an authorization comes from, and which
    semantics a decision on the target must use

    SD-II-C, after the review of PR #625 (docs/sd-ii-c-v1.md §9).

    SDII-F12.  [HISem.policy] fixes one policy for all executions; whether
    HTTP lets a component declare that policy is a second question.
    [HISem.Framed] (and so [HIHttp.drop_framed]) only says that a step
    keeps what it declares it keeps.  Here every granted aspect needs a
    [basis] given by the role of the component:
    - [RfcRequired n], [RfcPermitted n]: a norm of evidence/sd-ii-b/norms.json
      that requires or allows the change;
    - [Deployment d]: a transformation the deployment declares (RFC 9110
      §7.7, a transforming proxy or a gateway, NB-02);
    - [NoBasis]: no ground is known, the grant is not admissible.
    [role_basis]: a [Wire] (writer and reader of the same bytes) is granted
    nothing; a [Proxy] the connection-specific fields (NF-05) and Host
    (NT-03); a [Gateway dep] also what its deployment declares.
    [Admissible roles P]: [Authorized P] and every grant has a basis
    ([AdmissibleHTTPPolicy] of the review); [AdmissibleRFC]: every basis is
    an RFC norm.  RFC norms are not formalized: the table is the
    registered reading of them, and it is not complete.
    - [drop_admissible]: dropping connection-specific fields is admissible
      for a proxy; [framed_not_admissible]: dropping Authorization is
      [Framed] and still has no basis;
    - [host_admissible], [prefix_needs_deployment]: the Host rewrite is
      RFC-required, the "/app/" rewrite needs a deployment declaration;
    - [admissible_keeps], [proxy_keeps_target]: an aspect no role on the
      way has a basis to change is the same at both ends;
    - [wire_allowed], [wire_differs]: on a wire hop R3sem means the two
      views agree in every aspect, so a writer and a reader that read the
      same bytes differently violate R3sem under every admissible policy.

    SDII-F11.  [HIHttp.hnf] has both the field observation [HField s_host]
    and the request target [HAuth]; [R3int] lets a decision read either.
    - [ph13_r3plus]: a cache key taken from the first of two Host lines,
      declared to read [HField s_host], meets [R3plus] on a request with
      two Host lines: R3 as it stands does not identify PH-13;
    - [R3canon tq P]: a purpose [tq q] that identifies the target resource
      (a cache key, a route, an access rule on the target) reads only the
      target aspects; [ph13_canon]: then no such check passes R3int on a
      request with two Host lines and the first-Host key;
    - [CanonInterp I]: an interpretation of the target a component uses
      (to key, route or resolve) identifies exactly what [hnf] identifies;
      [canon_reads], [canon_same_resource]: two such interpretations agree
      across an admissible proxy; [conflate_not_canon], [ph14_key]: a key
      that decodes "%3F" is not one (PH-14).
    [R3canon] and [CanonInterp] are candidates of this round, not part of
    R3 as approved. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec TwoHop HIHttp.
From FvHttp Require HISem NgxReq.
From Stdlib Require String.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** SDII-F12: the basis of a grant *)
Inductive basis := RfcRequired (n : String.string) | RfcPermitted (n : String.string) | Deployment (d : String.string) | NoBasis.

Definition rfc_basis (b : basis) : bool := match b with RfcRequired _ | RfcPermitted _ => true | _ => false end.

(** Connection-specific fields (RFC 9110 §7.6.1, NF-05). *)
Definition hop_by_hop : list bytes :=
  map NgxReq.s2b ["connection"; "proxy-connection"; "keep-alive"; "te"; "transfer-encoding"; "upgrade"].

Inductive role := Wire | Proxy | Gateway (dep : ha -> bool).

Definition ha_eqb (x y : ha) : bool :=
  match x, y with
  | HMethod, HMethod | HAuth, HAuth | HPath, HPath | HQuery, HQuery | HContent, HContent => true
  | HField a, HField b => bytes_eqb a b
  | _, _ => false
  end.

Definition proxy_basis (x : ha) : basis :=
  match x with
  | HField nm =>
      if existsb (bytes_eqb nm) hop_by_hop then RfcPermitted "NF-05"
      else if bytes_eqb nm s_host then RfcRequired "NT-03" else NoBasis
  | _ => NoBasis
  end.

Definition role_basis (r : role) (x : ha) : basis :=
  match r with
  | Wire => NoBasis
  | Proxy => proxy_basis x
  | Gateway dep => if dep x then Deployment "NB-02" else proxy_basis x
  end.

Lemma hop_basis nm : In nm hop_by_hop -> proxy_basis (HField nm) = RfcPermitted "NF-05".
Proof.
  intros I. cbn [proxy_basis]. replace (existsb (bytes_eqb nm) hop_by_hop) with true; [reflexivity|].
  symmetry. apply existsb_exists. exists nm. split; [exact I|]. apply bytes_eqb_eq. reflexivity.
Qed.

Lemma host_not_hop : ~ In s_host hop_by_hop.
Proof. cbv. intros H. repeat (destruct H as [H|H]; [discriminate H|]). exact H. Qed.

Section Adm.
  Context {Q : Type}.

  Definition Admissible (roles : nat -> role) (P : @HISem.policy fview ha (list bytes) Q) : Prop :=
    HISem.Authorized P /\
    forall k x, k < HISem.p_last P -> HISem.granted (HISem.p_st P k) x -> role_basis (roles k) x <> NoBasis.
  Definition AdmissibleRFC (roles : nat -> role) (P : @HISem.policy fview ha (list bytes) Q) : Prop :=
    Admissible roles P /\
    forall k x, k < HISem.p_last P -> HISem.granted (HISem.p_st P k) x -> rfc_basis (role_basis (roles k) x) = true.

  Lemma not_granted roles P k x : Admissible roles P -> k < HISem.p_last P ->
    role_basis (roles k) x = NoBasis -> ~ HISem.granted (HISem.p_st P k) x.
  Proof. intros (_ & B) L N G. exact (B k x L G N). Qed.

  Lemma anc_bound (P : @HISem.policy fview ha (list bytes) Q) (e : @HISem.exec fview Q) k i m j : HISem.anc P e k i m j -> m = k \/ m <= HISem.p_last P.
  Proof. induction 1; [left; reflexivity|right; lia]. Qed.

  Theorem admissible_keeps roles P e k i m j x : Admissible roles P -> HISem.R3sem P e -> HISem.anc P e k i m j ->
    (forall m', k <= m' -> m' < m -> role_basis (roles m') x = NoBasis) ->
    HISem.p_nf P x (HISem.view e m j) = HISem.p_nf P x (HISem.view e k i).
  Proof.
    intros A S H N. apply (HISem.sem_keeps P e k i m j x (proj1 A) S H).
    intros m' L1 L2. destruct (anc_bound _ _ _ _ _ _ H) as [->|Lm]; [lia|].
    apply (not_granted roles P m' x A); [lia|exact (N m' L1 L2)].
  Qed.

  (** A proxy has no basis to change the method, the target or the content. *)
  Theorem proxy_keeps_target P e k i m j x : Admissible (fun _ => Proxy) P -> HISem.R3sem P e -> HISem.anc P e k i m j ->
    In x [HMethod; HAuth; HPath; HQuery; HContent] -> HISem.p_nf P x (HISem.view e m j) = HISem.p_nf P x (HISem.view e k i).
  Proof.
    intros A S H I. apply (admissible_keeps _ P e k i m j x A S H). intros m' _ _.
    destruct I as [ <- | [ <- | [ <- | [ <- | [ <- | [] ] ] ] ] ]; reflexivity.
  Qed.

  (** On a wire hop the step relates exactly the views that agree in every aspect. *)
  Theorem wire_allowed roles P k a b : Admissible roles P -> k < HISem.p_last P -> roles k = Wire ->
    HISem.allowed (HISem.p_nf P) (HISem.p_st P k) a b <-> forall x, HISem.p_nf P x b = HISem.p_nf P x a.
  Proof.
    intros A L W. assert (N : forall x, ~ HISem.granted (HISem.p_st P k) x).
    { intros x. apply (not_granted roles P k x A L). rewrite W. reflexivity. }
    split; intros H x; rewrite (H x); [|symmetry]; exact (proj1 A k L x a (N x)).
  Qed.

  (** A writer and a reader of the same bytes that differ in one aspect. *)
  Theorem wire_differs roles P e x : Admissible roles P -> 0 < HISem.p_last P -> roles 0 = Wire -> 0 < HISem.msgs e 1 ->
    (forall i, HISem.src e 0 0 i -> HISem.p_nf P x (HISem.view e 1 0) <> HISem.p_nf P x (HISem.view e 0 i)) ->
    ~ HISem.R3sem P e.
  Proof.
    intros A L W M D S. destruct (S 0 0 L M) as ((i & _ & Si) & T).
    apply (D i Si). exact (proj1 (wire_allowed roles P 0 _ _ A L W) (T i Si) x).
  Qed.
End Adm.

(** ** The steps of SD-II-C, with their basis *)
Theorem drop_admissible {Q} L g d (rn : Q -> nat -> Prop) : (forall nm, In nm L -> In nm hop_by_hop) ->
  AdmissibleRFC (fun _ => Proxy) (hpol (drop_step L) g d rn).
Proof.
  intros H. assert (Nh : ~ In s_host L) by (intros I; exact (host_not_hop (H _ I))).
  split; [split; [intros k _; exact (drop_framed L Nh)|]|];
    intros k x _ (nm & -> & I); cbn [role_basis]; rewrite (hop_basis nm (H nm I)); first [discriminate|reflexivity].
Qed.

Definition s_authorization : bytes := NgxReq.s2b "authorization".

(** Declared and kept, with no ground: the step is [Framed] and not admissible. *)
Theorem framed_not_admissible {Q} g d (rn : Q -> nat -> Prop) :
  HISem.Framed hnf (drop_step [s_authorization]) /\ ~ Admissible (fun _ => Proxy) (hpol (drop_step [s_authorization]) g d rn).
Proof.
  split; [apply drop_framed; cbv; intros [H|[]]; discriminate H|].
  intros (_ & B). exact (B 0 (HField s_authorization) ltac:(cbn; lia) (ex_intro _ s_authorization (conj eq_refl (or_introl eq_refl)))
    ltac:(vm_compute; reflexivity)).
Qed.

Theorem host_admissible {Q} g d (rn : Q -> nat -> Prop) : AdmissibleRFC (fun _ => Proxy) (hpol host_step g d rn).
Proof.
  split; [split; [intros k _; exact host_framed|]|]; intros k x _ G; cbn in G; subst x; vm_compute; first [discriminate|reflexivity].
Qed.

Definition path_dep (x : ha) : bool := ha_eqb x HPath.

Theorem prefix_needs_deployment {Q} g d (rn : Q -> nat -> Prop) :
  ~ Admissible (fun _ => Proxy) (hpol prefix_step g d rn) /\
  Admissible (fun _ => Gateway path_dep) (hpol prefix_step g d rn) /\
  ~ AdmissibleRFC (fun _ => Gateway path_dep) (hpol prefix_step g d rn).
Proof.
  split; [|split].
  - intros (_ & B). exact (B 0 HPath ltac:(cbn; lia) eq_refl eq_refl).
  - split; [intros k _; exact prefix_framed|]. intros k x _ G E. cbn in G. subst x. vm_compute in E. discriminate E.
  - intros (_ & B). specialize (B 0 HPath ltac:(cbn; lia) eq_refl). vm_compute in B. discriminate B.
Qed.

(** ** SDII-F11: the field observation and the canonical target *)
Definition target_aspect (x : ha) : Prop := x = HAuth \/ x = HPath \/ x = HQuery.

(** [tq q]: the purpose identifies the target resource. *)
Definition R3canon {Q} (tq : Q -> Prop) (P : @HISem.policy fview ha (list bytes) Q) : Prop :=
  forall q k x, tq q -> HISem.p_dom P q k x -> target_aspect x.

(** An interpretation of the target that identifies exactly what the policy identifies. *)
Definition CanonInterp {K} (I : fview -> K) : Prop :=
  forall a b, I a = I b <-> forall x, target_aspect x -> hnf x a = hnf x b.

Lemma canon_reads {K} (I : fview -> K) c : CanonInterp I -> HISem.Reads hnf (fun v => I v = c) target_aspect.
Proof. intros C a b E H. rewrite <- H. symmetry. apply (proj2 (C a b)). exact E. Qed.

Theorem conflate_not_canon {K} (I : fview -> K) a b x : I a = I b -> target_aspect x -> hnf x a <> hnf x b -> ~ CanonInterp I.
Proof. intros E T D C. exact (D (proj1 (C a b) E x T)). Qed.

(** Two components that both use a canonical interpretation, across admissible proxies: the same resource. *)
Theorem canon_same_resource {Q K} (P : @HISem.policy fview ha (list bytes) Q) e (I : fview -> K) k i m j :
  HISem.p_nf P = hnf -> Admissible (fun _ => Proxy) P -> HISem.R3sem P e -> HISem.anc P e k i m j -> CanonInterp I ->
  I (HISem.view e m j) = I (HISem.view e k i).
Proof.
  intros N A S H C. apply (proj2 (C _ _)). intros x T. rewrite <- N.
  apply (proxy_keeps_target P e k i m j x A S H). destruct T as [ -> | [ -> | -> ] ]; cbn; auto 6.
Qed.

(** PH-13: a request with two Host lines, a cache key from the first one. *)
Definition s_a : bytes := NgxReq.s2b "a".
Definition s_b : bytes := NgxReq.s2b "b".
Definition s_c : bytes := NgxReq.s2b "c".
Definition dup (h1 h2 : bytes) : fview := (NgxReq.s2b "GET", NgxReq.s2b "/", [(s_host, h1); (s_host, h2)], []).
Definition first_host (v : fview) : bytes := hd [] (hnf (HField s_host) v).
Definition key_first (h : bytes) (v : fview) : Prop := first_host v = h.

Theorem dup_no_authority :
  hnf HAuth (dup s_a s_b) = [] /\ hnf HAuth (dup s_c s_b) = [] /\ first_host (dup s_a s_b) <> first_host (dup s_c s_b).
Proof. split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|vm_compute; discriminate]]. Qed.

Lemma field_key_reads h : HISem.Reads hnf (key_first h) (fun x => x = HField s_host).
Proof. intros a b E H. unfold key_first, first_host in *. rewrite <- (E _ eq_refl). exact H. Qed.

Definition d_host (_ : unit) (_ : nat) (x : ha) : Prop := x = HField s_host.
Definition p13 : @HISem.policy fview ha (list bytes) unit := hpol hid (fun _ _ => key_first s_a) d_host (fun _ _ => False).
Definition e13 : @HISem.exec fview unit :=
  HISem.Exec (fun _ => 1) (fun _ j i => j = i) (fun _ _ => dup s_a s_b) (fun k _ => k = 1)
    (fun k i v _ => k = 0 /\ i = 0 /\ v = dup s_a s_b).

Theorem ph13_r3plus : HISem.R3plus p13 e13 /\ HISem.R3plus_live p13 e13.
Proof.
  assert (H : HISem.R3plus p13 e13).
  { apply HISem.r3_transport; [intros k _ x a _; reflexivity| | |intros k i v q _ m j _ m' _ _ x _ F; exact F].
    - intros k j Lk Lj. split; [exists j; split; [exact Lj|reflexivity]|]. intros i _ x. reflexivity.
    - intros k i v [] (-> & -> & ->). split; [vm_compute; reflexivity|]. split; [apply field_key_reads|].
      intros x _. reflexivity. }
  split; [exact H|]. destruct H as (F & R). split; [exact F|exact (HISem.strict_live _ _ R)].
Qed.

Theorem ph13_canon (P : @HISem.policy fview ha (list bytes) unit) e :
  HISem.p_nf P = hnf -> R3canon (fun _ => True) P -> (forall k, HISem.p_guard P tt k = key_first s_a) ->
  HISem.chk e 0 0 (dup s_a s_b) tt -> ~ HISem.R3int P e.
Proof.
  intros N C G K Hi. destruct (Hi _ _ _ _ K) as (_ & R & _). rewrite (G 0), N in R.
  assert (F : key_first s_a (dup s_c s_b)).
  { apply (R (dup s_a s_b)); [|vm_compute; reflexivity].
    intros x D. destruct (C tt 0 x I D) as [ -> | [ -> | -> ] ]; vm_compute; reflexivity. }
  vm_compute in F. discriminate F.
Qed.

(** PH-14: a key that decodes "%3F" conflates two targets the policy keeps apart. *)
Fixpoint dec3f (u : bytes) : bytes :=
  match u with
  | b :: (h1 :: h2 :: r) as t =>
      if byte_eqb b x25 && byte_eqb h1 x33 && (byte_eqb h2 x46 || byte_eqb h2 x66) then x3f :: dec3f r else b :: dec3f t
  | _ => u
  end.
Definition key_dec (v : fview) : bytes := match v with (_, t, _, _) => dec3f t end.

Theorem ph14_key : ~ CanonInterp key_dec.
Proof.
  apply (conflate_not_canon key_dec (NgxReq.s2b "GET", NgxReq.s2b "/a%3Fb", [], []) (NgxReq.s2b "GET", NgxReq.s2b "/a?b", [], []) HPath).
  - vm_compute. reflexivity.
  - right. left. reflexivity.
  - exact (proj1 pct_q_differs).
Qed.
