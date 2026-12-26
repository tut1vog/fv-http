(** RFC 9112 Appendix B and C.2.3. HTTP payloads on their own have
    no MIME line limit. Only normalize text when crossing a MIME gateway. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache Origin HFUri
  HFH1CoverageTransfer.
Import ListNotations String.StringSyntax.

(** On a decoded text alphabet with the HTTP CR and LF octets. A charset
    with different line separators first needs a charset-specific map. *)
Fixpoint canonical (s : bytes) : bytes :=
  match s with
  | [] => []
  | b :: tail =>
      if byte_eqb b CR then
        CR :: LF :: match tail with
                   | [] => []
                   | c :: rest => if byte_eqb c LF then canonical rest else canonical tail
                   end
      else if byte_eqb b LF then CR :: LF :: canonical tail else b :: canonical tail
  end.
Inductive canonical_text : bytes -> Prop :=
| Stop : canonical_text []
| Plain b tail : b <> CR -> b <> LF -> canonical_text tail -> canonical_text (b :: tail)
| Newline tail : canonical_text tail -> canonical_text (CR :: LF :: tail).
Lemma unequal a b : byte_eqb a b = false -> a <> b.
Proof. intros E X. subst. pose proof (proj2 (byte_eqb_eq b b) eq_refl). congruence. Qed.
Theorem normalizes s : canonical_text (canonical s).
Proof.
  induction s as [b IH] using (well_founded_induction
    (well_founded_ltof _ (@length byte))).
  destruct b as [|b tail]; [constructor|]. cbn [canonical].
  destruct (byte_eqb b CR) eqn:C.
  - apply Newline. destruct tail as [|c rest]; [constructor|].
    destruct (byte_eqb c LF); apply IH; unfold ltof; cbn; lia.
  - destruct (byte_eqb b LF) eqn:L.
    + apply Newline. apply IH. unfold ltof. cbn. lia.
    + apply Plain; [now apply unequal|now apply unequal|].
      apply IH. unfold ltof. cbn. lia.
Qed.
Theorem canonical_id s : canonical_text s -> canonical s = s.
Proof.
  induction 1; [reflexivity| |].
  - cbn [canonical]. destruct (byte_eqb b CR) eqn:C; [apply byte_eqb_eq in C; contradiction|].
    destruct (byte_eqb b LF) eqn:L; [apply byte_eqb_eq in L; contradiction|].
    now rewrite IHcanonical_text.
  - change (CR :: LF :: canonical tail = CR :: LF :: tail). now rewrite IHcanonical_text.
Qed.
Theorem idempotent s : canonical (canonical s) = canonical s.
Proof. apply canonical_id. apply normalizes. Qed.
Example mixed_breaks :
  canonical [x61;CR;LF;x62;LF;CR;x63] = [x61;CR;LF;x62;CR;LF;CR;LF;x63].
Proof. reflexivity. Qed.

Local Open Scope string_scope.
Definition mime_version := B "mime-version".
Definition transfer := B "content-transfer-encoding".
Definition encoding := B "content-encoding".
Definition claimed (conforms : bytes -> list field -> bytes -> Prop) fs body :=
  field_values mime_version fs = [] \/
  exists v, field_values mime_version fs = [v] /\ conforms v fs body.
Theorem single_version conforms fs body v w tail :
  claimed conforms fs body -> field_values mime_version fs <> v :: w :: tail.
Proof. intros [E|[u [E _]]] H; congruence. Qed.

(** The transfer codec is total on supported, correctly encoded data.
    The renderer preserves the represented instant when a date is
    supplied. It also covers dates that were not HTTP dates on input. *)
Definition incoming year (mime_decode : list bytes -> bytes -> bytes -> Prop)
    (date_of : list bytes -> option nat) source input target data (reason : Prop) :=
  field_values transfer target = [] /\
  mime_decode (field_values transfer source) input data /\
  (field_values s_date source <> [] ->
    (exists v t, field_values s_date target = [v] /\
                 date_of (field_values s_date source) = Some t /\ http_date year v = Some t)
    \/ reason).
Theorem stripped y codec date src input target data reason :
  incoming y codec date src input target data reason -> field_values transfer target = [].
Proof. intros [S _]. exact S. Qed.

(** Content-Encoding can be reflected in a different media type, or
    undone. Charset conversion acts on text after recovering its meaning.
    [protect] includes any required MIME transfer encoding and labeling. *)
Record gateway := Gateway {
  hop : Codec;
  content_decode : list bytes -> bytes -> bytes -> Prop;
  retype : list field -> list field -> Prop;
  convert_charset : list field -> bytes -> bytes -> Prop;
  strict_text : list field -> bool;
  protect : list bytes -> bytes -> bytes -> Prop;
  benefits : bytes -> Prop;
  safe_transport : list field -> bytes -> Prop
}.
Definition outgoing g source wire target output (reason : Prop) :=
  exists representation clear decoded text,
    hop g (Entries source) representation wire /\
    field_values s_transfer_encoding target = [] /\
    (field_values encoding source = [] /\ clear = representation \/
      content_decode g (field_values encoding source) representation clear \/
      (retype g source target /\ field_values s_content_type source <> field_values s_content_type target /\
        clear = representation) \/ (reason /\ clear = representation)) /\
    (if strict_text g target
     then convert_charset g target clear decoded /\
       (text = canonical decoded \/ (reason /\ text = decoded))
     else text = clear) /\
    (benefits g text -> field_values transfer target <> [] \/ reason) /\
    protect g (field_values transfer target) text output /\ safe_transport g target output.
Theorem transport_removed g source wire target output why :
  outgoing g source wire target output why ->
  field_values s_transfer_encoding target = [] /\ safe_transport g target output.
Proof. intros (rep & clear & decoded & text & _ & T & _ & _ & _ & _ & S). auto. Qed.
Definition mhtml (mime_rules : bytes -> Prop) content received :=
  mime_rules content /\ received = content.
Theorem mhtml_transparent mime content received :
  mhtml mime content received -> mime received.
Proof. intros [M ->]. exact M. Qed.
