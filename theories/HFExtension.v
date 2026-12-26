(** RFC 9110 §§16, 18. Distinguish recommendations on specification
    authors from the predicates tested on each message. *)
From Stdlib Require Import List Bool Arith.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFContext HFUri HFRegistry HFMethod.
Import ListNotations String.StringSyntax.

Definition available_method n := n <> B "*" /\ ~ In n standard_methods.
Definition method_design n (facts : props) (generic body_rules cache_rules
    preconditions partial_responses : Prop) :=
  available_method n /\ generic /\ body_rules /\ preconditions /\ partial_responses /\
  (c_safe facts = true -> c_idempotent facts = true) /\
  (c_cacheable facts = true -> cache_rules).
Theorem wildcard_reserved facts a b c d e :
  ~ method_design (B "*") facts a b c d e.
Proof. intros [[N _] _]. apply N. reflexivity. Qed.

Definition code_design r (generic association caching : Prop) :=
  status_ok r /\ generic /\ association /\ caching.
Definition field_design {Meaning : Type} (syntax : bytes -> Prop)
    (read : list bytes -> option Meaning) (encode : Meaning -> bytes)
    (join : list bytes -> bytes) (list_valued : bool) :=
  (forall v, syntax (encode v) /\ read [encode v] = Some v) /\
  (list_valued = true -> forall xs, xs <> [] -> read xs = read [join xs]).
Theorem multiple {Meaning} syntax (read : list bytes -> option Meaning) encode join x y :
  field_design syntax read encode join true -> read [x;y] = read [join [x;y]].
Proof. intros [_ J]. apply J; [reflexivity|discriminate]. Qed.

Definition compatible_units (positions : bytes -> list nat)
    (forward : bytes -> bytes) :=
  forall coded, positions (forward coded) = positions coded.
Definition self_describing {Parameters : Type} (discover : bytes -> option Parameters)
    (encode : Parameters -> bytes -> bytes) :=
  forall p raw, discover (encode p raw) = Some p.
Inductive registration := Standard | Reserved | Alias (preferred : bytes).
Definition coding_table : list (bytes * registration) :=
  [(B "compress", Standard); (B "deflate", Standard); (B "gzip", Standard);
   (B "identity",Reserved); (B "x-compress",Alias (B "compress"));
   (B "x-gzip",Alias (B "gzip"))].
Definition ranges : list (bytes * registration) :=
  [(B "bytes",Standard);(B "none",Reserved)].
Definition scheme_ports := [(B "http",80);(B "https",443)].
Definition registered_upgrade (n v : bytes) :=
  lower n = B "http" /\ exists a b,
  is_digit_s a = true /\ is_digit_s b = true /\ v = [a;x2e;b].
