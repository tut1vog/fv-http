(** RFC 9111 §§5.2, 5.4, 5.5, 8 and Appendix A. Preserve the spelling of
    each argument until its sender obligations have been checked. *)
From Stdlib Require Import List Bool Arith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Server Conditional Cache
  HFUri HFSyntax HFProxy.
Import ListNotations String.StringSyntax.

Inductive direction := ToOrigin | ToUser.
Definition requests :=
  [d_max_age; d_max_stale; d_min_fresh; d_no_cache; d_no_store;
   s_no_transform; d_only_if_cached].
Definition responses :=
  [d_max_age; d_must_reval; d_must_understand; d_no_cache; d_no_store;
   s_no_transform; d_private; d_proxy_reval; d_public; d_s_maxage].
Definition builtins side :=
  match side with ToOrigin => requests | ToUser => responses end.
Definition registry := s_no_transform :: known_directives.

Inductive argument := Bare | Atom (v : bytes) | QuotedArg (v : bytes).
Definition decoded a :=
  match a with Bare => None | Atom v | QuotedArg v => Some v end.
Definition surface n a w :=
  matches token n /\
  match a with
  | Bare => w = n
  | Atom v => matches token v /\ w = n ++ EQ :: v
  | QuotedArg v => exists x, Quoted v x /\ w = n ++ EQ :: x
  end.
Definition element w := exists n a, surface n a w.
Definition receive items wire :=
  Recv COMMA element items wire.
Definition meaning n a := mkDir (lower n) (decoded a).

Inductive shape := Flag | Seconds | OptionalSeconds | FieldNames | External.
Definition syntax side n :=
  if mem n (builtins side) then
    if mem n [d_max_age; d_min_fresh; d_s_maxage] then Seconds
    else if bytes_eqb n d_max_stale then OptionalSeconds
    else match side with
         | ToUser => if mem n [d_private; d_no_cache] then FieldNames else Flag
         | ToOrigin => Flag
         end
  else External.

(** Recipient interoperability accepts either spelling for a defined
    argument. List bounds are supplied by RFC 9110's field layer. *)
Definition accepts form a :=
  match form, decoded a with
  | External, _ => True
  | Seconds, Some v | OptionalSeconds, Some v => matches content_length v
  | FieldNames, Some v => exists ns, Recv COMMA Token ns v
  | Flag, None | OptionalSeconds, None | FieldNames, None => True
  | _, _ => False
  end.
Definition generates form a (reason : Prop) :=
  accepts form a /\
  match form, a with
  | Seconds, QuotedArg _ | OptionalSeconds, QuotedArg _ => False
  | FieldNames, Atom v => reason /\ exists ns, Send COMMA Token ns v
  | FieldNames, QuotedArg v => exists ns, Send COMMA Token ns v
  | _, _ => True
  end.
Definition outgoing side (exception : bytes -> Prop) (extension : directive -> Prop) w :=
  exists n a, surface n a w /\
    generates (syntax side (lower n)) a (exception w) /\
    (syntax side (lower n) = External -> extension (meaning n a)).
Definition send side exception extension items wire :=
  Send COMMA (outgoing side exception extension) items wire.

Theorem both_spellings form v :
  accepts form (Atom v) <-> accepts form (QuotedArg v).
Proof. destruct form; reflexivity. Qed.
Theorem forbid_quoted side n v reason :
  syntax side n = Seconds \/ syntax side n = OptionalSeconds ->
  ~ generates (syntax side n) (QuotedArg v) reason.
Proof. intros [E|E]; rewrite E; intros [_ F]; exact F. Qed.
Theorem prefer_quoted side n v reason :
  syntax side n = FieldNames ->
  generates (syntax side n) (Atom v) reason -> reason.
Proof. intros E. rewrite E. intros [_ [H _]]. exact H. Qed.
Theorem flag_bare a reason :
  generates Flag a reason -> a = Bare.
Proof. destruct a; intros [A _]; try contradiction; reflexivity. Qed.

(** Preserve multiplicity, order and all arguments. The new proxy may
    add directives in the same direction, without interpreting old ones. *)
Inductive carries : list directive -> list directive -> Prop :=
| EndPass ys : carries [] ys
| Pass d xs ys : carries xs ys -> carries (d :: xs) (d :: ys)
| Add d xs ys : carries xs ys -> carries xs (d :: ys).
Definition forwards incoming outgoing_fields :=
  carries (cc incoming) (cc outgoing_fields).
Theorem retained xs ys : carries xs ys -> incl xs ys.
Proof.
  intros H. induction H; intros a I; simpl in *; firstorder congruence.
Qed.
Theorem forward_all xs : carries xs xs.
Proof. induction xs; constructor; auto. Qed.

Definition recognized side (knows : bytes -> bool) d :=
  mem (d_name d) (builtins side) || knows (d_name d).
Definition local side knows := filter (recognized side knows).
Theorem ignore_unknown side knows d ds :
  mem (d_name d) (builtins side) = false -> knows (d_name d) = false ->
  local side knows (d :: ds) = local side knows ds.
Proof. intros M K. unfold local. simpl. unfold recognized. rewrite M,K. reflexivity. Qed.
Theorem applies_response knows ds d :
  In d ds -> mem (d_name d) responses = true ->
  In d (local ToUser knows ds).
Proof. intros I M. apply filter_In. split; auto. unfold recognized. cbn [builtins]. rewrite M. reflexivity. Qed.

(** Content is compared after undoing transfer codings. *)
Definition content_policy side (honor_request : bool) fs (before after : bytes) :=
  Cache.has s_no_transform (cc fs) = true ->
  side = ToUser \/ honor_request = true -> before = after.
Theorem any_intermediary honor fs b b' :
  content_policy ToUser honor fs b b' -> Cache.has s_no_transform (cc fs) = true -> b = b'.
Proof. unfold content_policy. auto. Qed.

Inductive standing := Permanent | Deprecated | Obsoleted.
Local Open Scope string_scope.
Definition field_registry :=
  [(s_age,Permanent);(s_cache_control,Permanent);(s_expires,Permanent);
   (B "pragma",Deprecated);(B "warning",Obsoleted)].
Definition warn_code_registry := Obsoleted.
Definition controller := B "IETF".
Record proposal := Proposal { proposed_name : option bytes; reference : option bytes }.
Definition registration (points_to_spec : bytes -> Prop) (ietf_review : proposal -> Prop) p :=
  (exists n, proposed_name p = Some n /\ matches token n) /\
  (exists r, reference p = Some r /\ r <> [] /\ points_to_spec r) /\
  ietf_review p.
Theorem requires_both spec review p :
  registration spec review p -> proposed_name p <> None /\ reference p <> None.
Proof. intros [[n [N _]] [[r [R _]] _]]. split; congruence. Qed.
