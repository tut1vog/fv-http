(** RFC 9112 §§2, 6-8 and appendix A. Projection of a complete
    message onto the header boundary, content and following octets. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response H1Ser FwdSer HFContext
  HFOctets HFGiven HFSend HFClient HFH1Detail HFH1CoverageTransfer HFH1TransferEnd
  HFH1FieldTiming HFH1Receive HFH1CodingRegistry.
Import ListNotations.

Theorem request_boundary p x q rest close :
  FramedRequest p x q rest close ->
  exists data, Head p x (req_method q,req_target q,req_version q) (req_fields q) data /\
    ReadsAs p (request_kind (req_fields q)) (req_fields q) data (req_body q) (req_trailers q) rest.
Proof.
  destruct 1 as [x m t a b fs data body tr r f c H _ _ _ _ B _].
  exists data. split; [exact H|exact (method_independent _ _ _ _ _ _ _ _ B)].
Qed.
Theorem response_boundary rp eof m x r rest conn :
  Resp rp eof m x r rest conn ->
  exists data, RHead rp x (rsp_version r) (rsp_status r) (rsp_reason r) (rsp_fields r) data /\
    ReadsAs (rp_base rp) (rsp_kind m (rsp_status r) (rsp_fields r))
      (rsp_fields r) data (rsp_body r) (rsp_trailers r) rest /\
    (rsp_kind m (rsp_status r) (rsp_fields r) = KClosing -> eof = true).
Proof.
  destruct 1 as [x a b st rs fs data body tr r c d H _ B _].
  destruct (rsp_kind_reads _ _ _ _ _ _ _ _ _ _ _ B) as [A [E _]].
  exists data. split; [exact H|]. split; assumption.
Qed.

Definition after_line k fs data content trailers rest wire :=
  forallb field_ok fs = true /\ wire = flat_map ser_field fs ++ CRLF_b ++ data /\
  ReadsAs strict k fs data content trailers rest.
Theorem fields_then_body k fs data content trailers rest wire :
  after_line k fs data content trailers rest wire ->
  Fields strict PFields None true wire fs data /\ ReadsAs strict k fs data content trailers rest.
Proof.
  intros [F [-> R]]. split; [exact (ser_fields_pos PFields fs None [] true data eq_refl F)|exact R].
Qed.
Theorem trailer_lines tr rest :
  forallb field_ok tr = true ->
  Fields strict PTrailer None false (flat_map ser_field tr ++ CRLF_b ++ rest) tr rest.
Proof. intros F. exact (ser_fields_pos PTrailer tr None [] false rest eq_refl F). Qed.
Theorem terminated_line f :
  ser_field f = (fst f ++ COLON :: snd f) ++ [CR;LF].
Proof. unfold ser_field. rewrite <- app_assoc. reflexivity. Qed.

Theorem count_received p fs data b tr rest n :
  Announces fs n -> ReadsAs p KCount fs data b tr rest -> length b = n.
Proof.
  intros A [_ [_ [N D]]]. eapply announces_one; [|exact A].
  exact (conj N (conj (proj1 (proj2 A)) D)).
Qed.
Theorem crlf_received p fs data b tr rest n :
  Announces fs n -> ReadsAs p KCount fs data (b ++ [CR;LF]) tr rest ->
  n = length b + 2.
Proof. intros A R. rewrite <- (count_received _ _ _ _ _ _ _ A R),length_app. reflexivity. Qed.
Theorem crlf_chunks cs tr rest :
  forallb field_ok tr = true ->
  Chunked strict (chunk_enc hex (cs ++ [[CR;LF]]) tr ++ rest)
    (concat cs ++ [CR;LF]) tr rest.
Proof.
  intros F. pose proof (sender_chunks (cs ++ [[CR;LF]]) tr rest F) as C.
  now rewrite concat_app in C.
Qed.

(** Unknown extensions disappear at the consumer boundary, including
    on the last chunk. Recognized extensions may still have effects. *)
Definition observe {A : Type} (known : bytes -> bool)
    (consume : list bytes -> bytes -> list field -> A) exts body tr :=
  consume (filter known exts) body tr.
Theorem ignore_unknown {A} known (consume : list bytes -> bytes -> list field -> A)
    left ext right body tr :
  known ext = false ->
  observe known consume (left ++ ext::right) body tr =
  observe known consume (left ++ right) body tr.
Proof. intros E. unfold observe. rewrite !filter_app. cbn [filter]. now rewrite E. Qed.

Definition premature lv reg role knowledge again q x dependent (complete retry : bool) :=
  missing_head x -> dependent = true ->
    complete = false /\ (retry = true -> MayRetry lv reg role knowledge again q).
Theorem lost_semantics lv reg role knowledge again q x complete retry :
  missing_head x -> premature lv reg role knowledge again q x true complete retry ->
  complete = false /\ (retry = true -> MayRetry lv reg role knowledge again q).
Proof. intros H P. exact (P H eq_refl). Qed.

Definition transfer_only (framing transport : registration -> Prop) r :=
  framing r \/ transport r.
Theorem registration_use lv a r framing transport :
  (forall s, transfer_purpose a s -> transfer_only framing transport s) ->
  registered lv a r -> framing r \/ transport r.
Proof. intros P [[_ [T _]] _]. exact (P r T). Qed.

(** A transfer coding may change the wire but not the representation.
    The objective (e.g., suitability for a transport) and decoder are
    supplied by the registration. *)
Definition transport_contract r (objective : bytes -> bytes -> Prop)
    (decode : bytes -> option bytes) :=
  forall content wire, transformation r content wire ->
    objective content wire /\ decode wire = Some content.
Theorem representation_preserved r goal decode x y wire :
  transport_contract r goal decode ->
  transformation r x wire -> transformation r y wire -> x = y.
Proof. intros H X Y. destruct (H _ _ X), (H _ _ Y). congruence. Qed.

From FvHttp Require Import HFH1CoverageSyntax HFWaits.

(** A recognizer on a mixed port may also recognize a damaged request
    line. Its scope is an endpoint decision. Reject a completed invalid
    chunk sequence only after accounting for permitted robustness. *)
Definition bad_chunk_grammar x :=
  exists rl fs data, Head lenient_req x rl fs data /\
    HFOctets.coded_kind fs HFOctets.KFault HFOctets.KEmpty = HFOctets.KChunks /\ ChunksOver data /\
    ~ exists b tr rest, Chunked lenient_req data b tr rest.
Definition grammar_duty lv (http_only : bool) (looks : bytes -> Prop) x reply closed :=
  (http_only = true \/ looks x \/ appears x) ->
  (bad_syntax x \/ bad_chunk_grammar x) -> BadGrammar lv reply closed.
Theorem mixed_listener looks x reply closed :
  grammar_duty Should false looks x reply closed ->
  looks x -> bad_syntax x \/ bad_chunk_grammar x ->
  reply = Some 400 /\ closed = true.
Proof. intros H R B. apply H; auto. Qed.
Theorem chunk_listener looks x reply closed :
  grammar_duty Should true looks x reply closed ->
  bad_chunk_grammar x -> reply = Some 400 /\ closed = true.
Proof. intros H B. apply H; auto. Qed.

(** Each hop supplies a transport safety criterion. Transfer decoding
    recovers the exact representation and its metadata is invariant. *)
Definition transfer_registration lv a r (safe : bytes -> Prop) decode :=
  registered lv a r /\ transport_contract r (fun _ wire => safe wire) decode.
Definition hop_image r (metadata : list field) content wire result :=
  transformation r content wire /\ result = metadata.
Theorem safe_roundtrip lv a r safe decode meta content wire result :
  transfer_registration lv a r safe decode ->
  hop_image r meta content wire result ->
  safe wire /\ decode wire = Some content /\ result = meta.
Proof. intros [_ D] [T ->]. destruct (D _ _ T). auto. Qed.
