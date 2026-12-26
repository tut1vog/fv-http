(** RFC 9112 §§7.1.3 and 12. Internal dechunking result. Re-emission
    is a distinct framing decision, especially if codings remain. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer
  HFUri HFField HFTrailer HFDecode HFH1CoverageTransfer.
Import ListNotations String.StringSyntax.

Record decoded := Result {
  ordinary : list field;
  codings : list bytes;
  count : nat;
  content : bytes;
  trailers : list field
}.
Definition without_framing (fs : list field) :=
  filter (fun f => negb (bytes_eqb (lower (fst f)) s_transfer_encoding ||
                          bytes_eqb (lower (fst f)) s_content_length)) fs.
Definition dechunk p dictionary fs input out rest :=
  exists prior last_entry tr after,
    Entries fs = prior ++ [last_entry] /\ Spec.coding_name last_entry = s_chunked /\
    Chunked p input (content out) tr rest /\
    TrailerUse dictionary fs tr after (trailers out) /\
    ordinary out = without_framing after /\ codings out = prior /\
    count out = length (content out).

Theorem lengths_match p d fs input out rest :
  dechunk p d fs input out rest ->
  count out = length (content out) /\
  exists last_entry, Entries fs = codings out ++ [last_entry] /\
    Spec.coding_name last_entry = s_chunked.
Proof.
  intros (prior & last & tr & hd & E & C & _ & _ & _ & K & L).
  split; [exact L|]. exists last. now rewrite K.
Qed.

Theorem no_framing_fields fs n :
  n = s_transfer_encoding \/ n = s_content_length ->
  field_values n (without_framing fs) = [].
Proof.
  intros H. unfold field_values, without_framing.
  induction fs as [|[a b] fs IH]; [reflexivity|].
  cbn [filter fst]. destruct (negb _) eqn:E; [|assumption].
  apply negb_true_iff in E. apply orb_false_iff in E as [T C].
  cbn [filter fst]. destruct H as [->| ->]; [now rewrite T|now rewrite C].
Qed.
Theorem order_preserved p d fs input out rest n :
  dechunk p d fs input out rest ->
  exists tr, Chunked p input (content out) tr rest /\
    Sub (field_values n (trailers out)) (field_values n tr).
Proof.
  intros (prior & last & tr & hd & _ & _ & C & U & _).
  exists tr. split; [assumption|]. eapply kept_order; eassumption.
Qed.
Theorem roundtrip d fs prior final chunks tr suffix :
  Entries fs = prior ++ [final] -> Spec.coding_name final = s_chunked ->
  forallb field_ok tr = true ->
  dechunk strict d fs (chunk_enc hex chunks tr ++ suffix)
    (Result (without_framing fs) prior (length (concat chunks)) (concat chunks) tr) suffix.
Proof.
  intros E L T. exists prior,final,tr,fs. split; [exact E|]. split; [exact L|].
  split; [apply chunk_roundtrip; auto using hex_hx_ok|].
  split; [apply use_keep|]. repeat split; reflexivity.
Qed.

(** Registered names are lowercase keys. Aliases are deprecated, not
    new formats. The trailers negotiation keyword cannot name a coding. *)
Local Open Scope string_scope.
Inductive format := Chunks | Compress | DeflateZlib | Gzip.
Inductive coding_registration := Current (f : format) | Alias (f : format) | Reserved.
Definition coding_table :=
  [(s_chunked,Current Chunks);(B "compress",Current Compress);
   (B "deflate",Current DeflateZlib);(B "gzip",Current Gzip);
   (B "trailers",Reserved);(B "x-compress",Alias Compress);(B "x-gzip",Alias Gzip)].
Definition lookup n := option_map snd
  (find (fun item => bytes_eqb (fst item) (lower n)) coding_table).
Definition coding_allowed n := lookup n <> Some Reserved.
Example excluded_keyword : ~ coding_allowed (B "Trailers").
Proof. intros H. apply H. reflexivity. Qed.
Example alias_gzip : lookup (B "X-GZIP") = Some (Alias Gzip).
Proof. reflexivity. Qed.

Inductive entry := Permanent | PermanentReserved.
Definition fields := [(B "close",PermanentReserved);(B "mime-version",Permanent);
  (s_transfer_encoding,Permanent)].
Definition media_types := [B "message/http";B "application/http"].
Definition alpn := B "http/1.1".
Example alpn_id : alpn = [x68;x74;x74;x70;x2f;x31;x2e;x31].
Proof. reflexivity. Qed.
