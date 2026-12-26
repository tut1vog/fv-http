(** RFC 9112 §§9,11 and Appendix C. Optional private policy is kept
    distinct from mandatory framing. No fixed connection count. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFContext HFUri HFResource
  HFPersist HFH1CoverageSyntax HFH1DetailEnvelope HFH1CoverageLifecycle.
Import ListNotations String.StringSyntax.

(** Identifiers refer to a single connection lifetime. The delivery
    contract concerns application octets, independent of segmentation. *)
Record binding := Binding {
  http_id : nat;
  transport_id : nat;
  peer : nat
}.
Definition established (live : list binding) :=
  forall a b, In a live -> In b live -> http_id a = http_id b ->
    transport_id a = transport_id b /\ peer a = peer b.
Definition delivery (sent received : list bytes) (completed : bool) :=
  exists rest, concat sent = concat received ++ rest /\
    (completed = true -> rest = []).
Definition duplex sent received response reply done_out done_in :=
  delivery sent received done_out /\ delivery response reply done_in.
Theorem in_order sent received :
  delivery sent received true -> concat sent = concat received.
Proof. intros [rest [E D]]. rewrite E,(D eq_refl),app_nil_r. reflexivity. Qed.
Theorem failure_prefix sent received :
  delivery sent received false -> length (concat received) <= length (concat sent).
Proof. intros [r [E _]]. rewrite E,length_app. lia. Qed.
Theorem one_transport live a b :
  established live -> In a live -> In b live -> http_id a = http_id b ->
  transport_id a = transport_id b.
Proof. intros E A B I. exact (proj1 (E _ _ A B I)). Qed.
Definition connections_to remote live :=
  filter (fun c => peer c =? remote) live.
Definition within (limit : nat -> nat) live :=
  forall remote, length (connections_to remote live) <= limit remote.
Theorem no_fixed_limit live : exists limit, within limit live.
Proof. exists (fun remote => length (connections_to remote live)). intros r. lia. Qed.
Definition can_open limit live c :=
  established (c :: live) /\ within limit (c :: live).
Theorem at_capacity limit live c :
  length (connections_to (peer c) live) = limit (peer c) -> ~ can_open limit live c.
Proof.
  intros L [_ B]. specialize (B (peer c)). unfold connections_to in *.
  cbn [filter] in B. rewrite Nat.eqb_refl in B. cbn [length] in B. lia.
Qed.

(** A hop can supply stronger guarantees via transport configuration.
    Merely parsing a complete message does not establish any of them. *)
Record assurances := Assurances {
  confidential : Prop;
  integral : Prop;
  authenticated : Prop
}.
Definition protected_hop sc a :=
  sc = Https -> confidential a /\ integral a /\ authenticated a.
Theorem https_protected a :
  protected_hop Https a -> confidential a /\ integral a.
Proof. intros P. specialize (P eq_refl). tauto. Qed.
Example plain_transport :
  protected_hop Http (Assurances False False False).
Proof. discriminate. Qed.
Definition safe_delivery (sensitive incomplete expired corrupt : bool)
    (displayed warned : bool) :=
  sensitive = true -> incomplete = true \/ expired = true \/ corrupt = true ->
  displayed = true -> warned = true.
Theorem no_silent_partial expired corrupt :
  ~ safe_delivery true true expired corrupt true false.
Proof. intros H. specialize (H eq_refl (or_introl eq_refl) eq_refl). discriminate. Qed.

(** Defensive generation check before delimiting a line. *)
Definition emit_line raw out := Clean raw /\ out = raw ++ [CR;LF].
Theorem line_control raw out :
  emit_line raw out -> ~ In CR raw /\ ~ In LF raw.
Proof. intros [C _]. exact C. Qed.
Definition historical (name_based allow09 : bool) :=
  name_based = true -> allow09 = false.
Theorem no_name_selection : ~ historical true true.
Proof. intros H. specialize (H eq_refl). discriminate. Qed.

Local Open Scope string_scope.
Definition legacy_advice (proxy monitored hung : bool) fs :=
  field_values (B "proxy-connection") fs = [] /\
  (keeps_alive fs = true -> proxy = false /\ monitored = true /\ hung = false).
Theorem no_proxy_keep monitored hung fs :
  legacy_advice true monitored hung fs -> keeps_alive fs = false.
Proof. intros [_ A]. destruct (keeps_alive fs); [destruct (A eq_refl); discriminate|reflexivity]. Qed.
Theorem stop_after_hang proxy monitored fs :
  legacy_advice proxy monitored true fs -> keeps_alive fs = false.
Proof. intros [_ A]. destruct (keeps_alive fs); [destruct (A eq_refl) as [_ [_ K]]; discriminate|reflexivity]. Qed.

Theorem field_without_breaks f w :
  line_of f w -> exists raw, emit_line raw w.
Proof.
  intros (v & N & V & _ & ->). exists (fst f ++ COLON :: v). split.
  - unfold Clean. rewrite !in_app_iff. cbn [In].
    assert (A : ~ In CR (fst f)) by (apply (no_char CR field_name); [reflexivity|exact N]).
    assert (B : ~ In LF (fst f)) by (apply (no_char LF field_name); [reflexivity|exact N]).
    assert (C : ~ In CR v) by (apply (no_char CR field_line_rest); [reflexivity|exact V]).
    assert (D : ~ In LF v) by (apply (no_char LF field_line_rest); [reflexivity|exact V]).
    intuition discriminate.
  - now rewrite <- app_assoc.
Qed.
Definition links n := map (fun i => Binding i i 0) (seq 0 n).
Theorem arbitrary_parallelism n :
  established (links n) /\ length (connections_to 0 (links n)) = n.
Proof.
  split.
  - intros a b A B. apply in_map_iff in A as [i [<- _]].
    apply in_map_iff in B as [j [<- _]]. cbn. auto.
  - unfold connections_to,links. generalize 0 at 3.
    intros start. revert start. induction n; intros; [reflexivity|].
    cbn [seq map filter]. cbn. now rewrite IHn.
Qed.
