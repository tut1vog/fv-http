(** RFC 9204 §§7 and 8. Optional defensive policies are separate from
    the QPACK decoder's normative acceptance relation. No assumption
    that encryption hides lengths or that a shared context is private. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFUri HFHpackWire HFQpackTable HFQpackSection
  HFQpackState HFQpackDecode HFQpackBridge.
From FvHttp Require HFH3Control HFH3ControlSettings.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** §7.1. Provenance is associated with an absolute index at insertion
    time, not with a relative slot that might later change. The user
    of a field is the entity constructing the message, not necessarily
    the network endpoint that sent it. *)
Section Isolation.
Context {Entity : Type}.
Variable owner : nat -> Entity.
Variable public : nat -> Prop.
Definition isolated (actor : Entity) (s : section) :=
  forall i, In i (refs s) -> owner i = actor \/ public i.
Definition shared_use (a b : Entity) s t :=
  a <> b /\ exists i, In i (refs s) /\ In i (refs t) /\ ~ public i.
Theorem private_separation a b s t :
  isolated a s -> isolated b t -> ~ shared_use a b s t.
Proof.
  intros A B [N [i [S [T P]]]]. specialize (A i S). specialize (B i T).
  intuition congruence.
Qed.
Theorem public_share a s :
  (forall i, In i (refs s) -> public i) -> isolated a s.
Proof. intros H i I. right. exact (H i I). Qed.
End Isolation.

Theorem whole_index t b r f :
  materialize t b (Indexed r) = Some f -> fetch t b r = Some f.
Proof. exact (fun H => H). Qed.
Theorem literal_independent t u b c n f :
  materialize t b (Literal n f) = materialize u c (Literal n f).
Proof. reflexivity. Qed.
Definition static_decode (_ : table) x := huffman x.
Theorem static_context t u x : static_decode t x = static_decode u x.
Proof. reflexivity. Qed.

(** §7.3. Only table accounting and the number of blocked streams are
    bounded by these settings. Queue bytes, cost per stream and the
    encoder's outstanding references require separate accounting. *)
Definition retained_references e := length (flat_map refs (outstanding e)).
Definition local_limits e refs_limit unsent byte_limit :=
  retained_references e <= refs_limit /\ length (unsent : bytes) <= byte_limit.
Definition tracked d (per_stream : nat) :=
  used (entries (resident_table d)) + per_stream * blocked_count (actual d) (pending d).
Theorem accounting d per_stream :
  sound d ->
  tracked d per_stream <= maximum (resident_table d) + per_stream * allowance d.
Proof.
  intros [[C U] [_ B]]. unfold decoder_bound, within_limit in B.
  unfold tracked. apply Nat.add_le_mono; [lia|apply Nat.mul_le_mono_l; exact B].
Qed.
Theorem outstanding_unbounded n :
  exists (unsent : bytes), sound (init_decoder 0 0) /\ n < length unsent.
Proof.
  exists (repeat x00 (S n)). split.
  - apply (decoder_invariant 0 0). constructor.
  - rewrite repeat_length. lia.
Qed.
Inductive relief := RestrictNew | ReadEncoderOnly | Close | OtherPolicy.
Definition backpressure (pending_bytes limit : nat) (choice : option relief) :=
  limit < pending_bytes -> choice <> None.
Example pressure_choices :
  backpressure 12 10 (Some RestrictNew) /\
  backpressure 12 10 (Some ReadEncoderOnly) /\ backpressure 12 10 (Some Close).
Proof. unfold backpressure. intuition discriminate. Qed.

(** §8. Three distinct registries. These facts can be checked without
    assuming that an encoder or decoder stream has to be opened. *)
Record registration := Registration {
  permanent : bool; controller : bytes; contact : bytes
}.
Definition qpack := Registration true (B "IETF") (B "ietf-http-wg@w3.org").
Definition settings := [(1,0);(7,0)].
Definition streams := [(2,HFH3Control.Encoder);(3,HFH3Control.Decoder)].
Definition errors := [(512,DecompressionFailed);(513,EncoderStreamError);(514,DecoderStreamError)].
Theorem registered_default code n :
  In (code,n) settings -> HFH3ControlSettings.default_value code = Some n.
Proof. intros [H|[H|[]]]; injection H as <- <-; reflexivity. Qed.
Theorem both_senders code k supports who :
  In (code,k) streams ->
  HFH3Control.classify supports code = k /\ HFH3Control.admission who k [].
Proof.
  intros [H|[H|[]]]; injection H as <- <-; split; [reflexivity| |reflexivity|];
    intro; unfold HFH3Control.occupied; simpl; tauto.
Qed.
Theorem registered_error code err :
  In (code,err) errors -> error_code err = code.
Proof. intros [H|[H|[H|[]]]]; injection H as <- <-; reflexivity. Qed.
