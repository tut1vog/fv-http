(** * DELTA-I: the text of an HTTP/1.1 response that a program writes

    "HTTP/1.1", the code, the reason, "name: value" lines, an empty line and
    the content.  This is a serialization, shared by the role models; which
    codes, fields and contents a program writes is said by each model.

    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition field_line (f : field) : bytes := fst f ++ COLON :: SP :: snd f ++ CRLF_b.
Definition head_text (code : nat) (why : bytes) (fs : list field) : bytes :=
  s_HTTP11 ++ SP :: st_bytes code ++ SP :: why ++ CRLF_b ++ flat_map field_line fs ++ CRLF_b.
Definition msg_text (code : nat) (why : bytes) (fs : list field) (b : bytes) : bytes :=
  s_HTTP11 ++ SP :: st_bytes code ++ SP :: why ++ CRLF_b ++ flat_map field_line fs ++ CRLF_b ++ b.
Lemma text_head code why fs b : msg_text code why fs b = head_text code why fs ++ b.
Proof. unfold msg_text, head_text. repeat (cbn [app]; rewrite <- ?app_assoc). reflexivity. Qed.
Lemma head_some code why fs : head_text code why fs <> [].
Proof. discriminate. Qed.

(** A reason that is read back as it is. *)
Definition reason_good (why : bytes) : bool := matchb reason_phrase why && bytes_eqb (trim_lws (SP :: why)) why.
