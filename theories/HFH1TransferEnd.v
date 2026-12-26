(** RFC 9112 §§6-7. The sender's view at the end of the message.
    Extension transforms operate on whole entries, including parameters. *)
From Stdlib Require Import List Arith Bool Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser FwdSer RSer
  HFUri HFContext HFOctets HFGiven HFSend HFDecode HFH1CoverageTransfer HFH1TransferReview.
Import ListNotations String.StringSyntax.

Definition single_length fs n :=
  exists v, field_values s_content_length fs = [v] /\
            matches content_length v /\ decimal_value v = n.
Definition prefer_count lv (has_content known : bool) fs (body : bytes) :=
  obeys lv Should -> has_content = true -> known = true ->
  Forall (fun c => c = s_chunked) (codings fs) ->
  field_values s_transfer_encoding fs = [] /\ single_length fs (length body).
Theorem counted_request fs body :
  prefer_count Should true true fs body ->
  Forall (fun c => c = s_chunked) (codings fs) ->
  coded_kind fs KFault KEmpty = KCount /\ single_length fs (length body).
Proof.
  intros H F. destruct (H I eq_refl eq_refl F) as [E L].
  split; [|exact L]. destruct L as [v [V _]]. unfold coded_kind. now rewrite E,V.
Qed.

Definition metadata m st :=
  no_cl m st = false /\ (m = s_HEAD \/ (m = B "GET" /\ st = 304)).
(** [get] is the same selected resource's unconditional GET response. *)
Definition like_get m st fs get (representation_size : nat) :=
  metadata m st ->
  (field_values s_transfer_encoding fs = [] \/ Entries fs = Entries get) /\
  (field_values s_content_length fs = [] \/ single_length fs representation_size).
Theorem metadata_transfer m st fs get n :
  like_get m st fs get n -> metadata m st ->
  MetadataCoding (codings get) fs.
Proof.
  intros H M. destruct (proj1 (H M)) as [N|E]; [now left|].
  right. unfold codings. unfold Entries in E. now rewrite E.
Qed.
Theorem no_metadata_body m st fs :
  metadata m st -> rsp_kind m st fs = KEmpty.
Proof.
  intros [N M]. unfold no_cl in N. apply orb_false_iff in N as [N _].
  apply orb_false_iff in N as [T _]. unfold rsp_kind. rewrite T.
  destruct M as [->|[-> ->]]; reflexivity.
Qed.

Definition unsupported (understands : bytes -> Prop) fs :=
  exists e, In e (Entries fs) /\ ~ understands (coding_name e).
Definition request_advice lv understands fs st :=
  unsupported understands fs -> UnknownCoding lv st.
Theorem unfamiliar understands fs st e :
  request_advice Should understands fs st ->
  In e (Entries fs) -> ~ understands (coding_name e) -> st = 501.
Proof. intros H I N. exact (H (ex_intro _ e (conj I N)) eq_refl). Qed.

Definition mixed lv fs (error : Prop) :=
  field_values s_transfer_encoding fs <> [] ->
  field_values s_content_length fs <> [] -> obeys lv Should -> error.
Theorem both_fields fs err other none :
  field_values s_transfer_encoding fs <> [] ->
  field_values s_content_length fs <> [] -> mixed Should fs err ->
  err /\ coded_kind fs other none =
    if bytes_eqb (last_coding fs) s_chunked then KChunks else other.
Proof. intros T C H. split; [exact (H T C I)|now apply te_first]. Qed.

Inductive transforms (codec : bytes -> bytes -> bytes -> Prop) :
    list bytes -> bytes -> bytes -> Prop :=
| unchanged x : transforms codec [] x x
| encode_one entry es x y z :
    matches transfer_coding entry -> codec entry x y ->
    transforms codec es y z -> transforms codec (entry::es) x z.

(** A response with transfer coding and actual content has two endings.
    A non-final chunked coding is itself a transform in [transforms].
    Sender constraints such as [once] still apply. *)
Inductive terminated codec fs body : bytes -> list field -> bool -> Prop :=
| chunk_end prior last cs tr closed :
    Entries fs = prior ++ [last] -> matches transfer_coding last -> coding_name last = s_chunked ->
    transforms codec prior body (concat cs) -> forallb field_ok tr = true ->
    terminated codec fs body (chunk_enc hex cs tr) tr closed
| close_end wire :
    last_coding fs <> s_chunked -> transforms codec (Entries fs) body wire ->
    terminated codec fs body wire [] true.

Theorem chunk_or_close codec fs body wire tr closed :
  terminated codec fs body wire tr closed ->
  last_coding fs = s_chunked \/ closed = true.
Proof.
  inversion 1; subst; [|auto]. left. unfold last_coding.
  change (List.last (map coding_name (Entries fs)) [] = s_chunked).
  rewrite H0,map_app. cbn [map]. now rewrite last_last.
Qed.
Theorem sender_chunks cs tr rest :
  forallb field_ok tr = true ->
  Chunked strict (chunk_enc hex cs tr ++ rest) (concat cs) tr rest.
Proof. apply chunk_roundtrip, hex_hx_ok. Qed.
Theorem decoded_all p x b tr rest :
  Chunked p x b tr rest -> decoded x = b.
Proof.
  intros C. destruct (proj1 (decoded_iff _ _) (decodes_whole _ _ _ _ _ C)) as [a A].
  assert (D : Decodes x (decoded x)) by (unfold decoded; apply decoding_ok).
  destruct (decodes_bound _ _ _ _ _ _ D C) as [z Z].
  assert (L : length b = length (decoded x)).
  { pose proof (f_equal (@length byte) A) as U.
    pose proof (f_equal (@length byte) Z) as V. rewrite length_app in U,V. lia. }
  rewrite A,length_app in L. destruct a; [now rewrite A,app_nil_r|cbn in L; lia].
Qed.

(** The measured prefix includes extensions on all complete size lines,
    even if the corresponding data or trailer section has not arrived. *)
Definition prefix_limit limit p x (reply : option nat) :=
  limit < total p x -> exists st, reply = Some st /\ 400 <= st < 500.
Theorem earlier_limit limit p x reply :
  prefix_limit limit p x reply -> limit < total p x -> reply <> None.
Proof. intros H L. destruct (H L) as [s [-> _]]. discriminate. Qed.

Theorem complete_line_limit reasonable appropriate limit p x reply :
  ExtensionPolicy Should reasonable appropriate limit p x reply ->
  prefix_limit limit p x reply.
Proof.
  intros H L. destruct (proj2 (H eq_refl) L) as [s [S [R _]]]. exists s. auto.
Qed.
Example before_payload :
  total strict (B "a;x=y" ++ [CR;LF]) = 4.
Proof. reflexivity. Qed.
Example before_last_blank :
  total strict (B "0;x=y" ++ [CR;LF]) = 4.
Proof. reflexivity. Qed.
