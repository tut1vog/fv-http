(** RFC 9110 §§5, 6. Size, occurrence and list checks from HFField
    apply in addition to the following syntax-specific conditions. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFContext HFField HFSyntax.
Import ListNotations.

Definition UnknownHeader (configured : bytes -> bool) (fs out : list field) (n : bytes) :=
  ~ In n (conn_options fs) -> configured n = false ->
  field_values n out = field_values n fs.
Definition HeaderGate (applied complete : bool) := applied = true -> complete = true.
Definition FieldAlphabet (lv : level) (allowed : byte -> Prop) :=
  lv = Should -> forall b, allowed b -> matches (RAlts [VCHAR; SP_r; HTAB_r]) [b].
Definition SafeTake (safe : bool) (raw : bytes) (out : option bytes) :=
  Takes raw out /\ (forall y, out = Some y -> forall b, In b y -> is_ctl b = true -> safe = true).
Lemma no_unsafe_ctl raw y b :
  SafeTake false raw (Some y) -> In b y -> is_ctl b = false.
Proof. intros [_ S] I. destruct (is_ctl b) eqn:C; auto. discriminate (S y eq_refl b I C). Qed.

(** A single combined line for all values of one name, in order.
    The caller checks field-specific semantic equivalence. *)
Inductive JoinValues : list bytes -> bytes -> Prop :=
| SingleValue v : JoinValues [v] v
| MoreValues v vs w joined : matches OWS w -> JoinValues vs joined ->
    JoinValues (v::vs) (v ++ COMMA :: w ++ joined).
Definition CombineLine (same : list bytes -> bytes -> Prop) (vs : list bytes) (v : bytes) :=
  JoinValues vs v /\ same vs v.
Example combine_without_space : JoinValues [[x61];[x62]] [x61;COMMA;x62].
Proof. exact (MoreValues [x61] [[x62]] [] [x62] (MStarNil _) (SingleValue _)). Qed.
Definition ValueOrder (n : bytes) (fs forwarded : list field) :=
  field_values n forwarded = field_values n fs.
Lemma cannot_reverse a b n fs gs :
  field_values n fs = [a;b] -> field_values n gs = [b;a] ->
  ValueOrder n fs gs -> a = b.
Proof. unfold ValueOrder. intros E F. rewrite E,F. congruence. Qed.

Inductive spacing := Optional | Required | Historical.
Definition grammar (k : spacing) :=
  match k with Optional => OWS | Required => RWS | Historical => BWS end.
Definition SpaceSent (lv : level) (k : spacing) (readable overwrite : bool) (w : bytes) :=
  matches (grammar k) w /\
  match k with
  | Optional => lv = Should -> if readable then w = [SP] else overwrite = true \/ w = []
  | Required => lv = Should -> w = [SP]
  | Historical => w = []
  end.
Definition SpaceRead (k : spacing) (interpreting : bool) (w y : bytes) :=
  matches (grammar k) w /\
  match k with
  | Historical => y = [] \/ (interpreting = false /\ y = w)
  | _ => y = w \/ y = [SP]
  end.
Lemma remove_bws w y : SpaceRead Historical true w y -> y = [].
Proof. intros [_ [H|[E _]]]; [assumption|discriminate]. Qed.
Lemma no_bws lv r o w : SpaceSent lv Historical r o w -> w = [].
Proof. intros [_ H]. exact H. Qed.
Inductive context := QuotedString | InComment.
Definition Escaped (lv : level) (where_ : context) (b : byte) :=
  matches quoted_pair [x5c;b] /\
  (lv = Should -> match where_ with
  | QuotedString => b = x22 \/ b = x5c
  | InComment => b = x28 \/ b = x29 \/ b = x5c
  end).
Definition PairValue (raw : bytes) (b : byte) :=
  raw = [x5c;b] /\ matches quoted_pair raw.
Lemma quoted_pair_unique raw a b : PairValue raw a -> PairValue raw b -> a = b.
Proof. intros [A _] [B _]. congruence. Qed.
Lemma comment_no_quote b : Escaped Should InComment b -> b <> x22.
Proof. intros [_ E]. specialize (E eq_refl). simpl in E. intuition congruence. Qed.

Definition TrailerDefinition (repeatsAcrossMessage listBased : bool) :=
  repeatsAcrossMessage = true -> listBased = true.
Definition SeparateTrailers (hd tr : list field) := (hd,tr).
Definition Retained {Q R A B C : Type} (history : list Q)
    (parse : Q -> R -> A) (interpret : Q -> R -> B) (cache : Q -> R -> C) (q : Q) (r : R) (results : A * B * C) :=
  In q history /\ results = (parse q r,interpret q r,cache q r).
