(** * HF-III-D, on concrete octets (HF121 to HF128) *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole H1Ser RSer Server HFContext HFUri HFOctets HFServerRead HFClientRead HFAssoc
  HFDuplex HFDuplexEx HFMethod HFClient HFSeq HFClientConn HFMulti HFPipe.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** A refusal framed for the wrong method (HF-Q62)

    A server that refuses before it has read the method frames its answer
    as for any method but HEAD ([HFDuplex.AnswersFor]).  When the request
    was a HEAD and the answer has content and keeps the connection, a
    client that pipelines reads that content as the response to its next
    request.  [conn_responses] assumes this does not happen
    ([HFMulti.Framings]). *)
Definition inner : bytes := lines [B "HTTP/1.1 200 OK"; B "Content-Length: 0"; []].
Definition blind : bytes := lines [B "HTTP/1.1 414 URI Too Long"; B "Content-Length: 38"; []] ++ inner.
Example blind_lengths : length inner = 38.
Proof. vm_compute. reflexivity. Qed.
Example blind_head ro :
  client_says ro EOpen (B "HEAD") blind = CRead (mkResponse (1, 1) 414 (B "URI Too Long") [(B "Content-Length", B "38")] [] []) inner CKeep /\
  client_says ro EOpen (B "GET") inner = CRead (mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "0")] [] []) [] CKeep.
Proof. split; vm_compute; reflexivity. Qed.
(** Read for GET, as the server framed it, nothing is left over. *)
Example blind_get ro : client_says ro EOpen (B "GET") blind = CRead (mkResponse (1, 1) 414 (B "URI Too Long") [(B "Content-Length", B "38")] inner []) [] CKeep.
Proof. vm_compute. reflexivity. Qed.
(** With "close", as the SHOULD of §9.6 asks of a server that stops, the
    client stops too and reads nothing more. *)
Definition blind_close : bytes := lines [B "HTTP/1.1 414 URI Too Long"; B "Content-Length: 38"; B "Connection: close"; []] ++ inner.
Example blind_close_stops ro r x' c : client_says ro EOpen (B "HEAD") blind_close = CRead r x' c -> c = CClose.
Proof. vm_compute. intros H. injection H as _ _ <-. reflexivity. Qed.

(** ** Processing in parallel (item 104) *)
Definition q_get : request := mkRequest (B "GET") (B "/") (1, 1) [(B "Host", B "a")] [] [].
Definition q_post : request := mkRequest s_POST_h (B "/") (1, 1) [(B "Host", B "a")] [] [].
Definition no_ext : bytes -> option props := fun _ => None.

Example gets_any_order : MayProcess no_ext [q_get; q_get] [Start 1; Start 0; Finish 1; Finish 0].
Proof.
  apply safe_may; [|intros q [<-|[<-|[]]]; reflexivity]. split; [repeat constructor; cbn; intuition discriminate|split].
  - intros i [I|I]; cbn in I; intuition (try discriminate); match goal with H : _ = _ |- _ => injection H as <-; cbn; lia end.
  - intros [|[|i]] L; [exists [Start 1], [Finish 1], []; reflexivity|exists [], [Start 0], [Finish 0]; reflexivity|cbn in L; lia].
Qed.
Example post_in_order : ~ MayProcess no_ext [q_post; q_get] [Start 1; Start 0; Finish 0; Finish 1].
Proof.
  intros [_ P]. destruct (P 0 1 q_post q_get ltac:(lia) eq_refl eq_refl) as [B|[X _]]; [|vm_compute in X; discriminate X].
  destruct (before_index _ _ _ B) as (i & j & L & _ & J). destruct j as [|[|[|[|j]]]]; cbn in J; try discriminate J; [lia|destruct j; discriminate J].
Qed.

(** ** Pacing (items 106, 107) *)
Definition waiting (qs : list request) : cconn := mkCconn [] [] EOpen qs qs [] [] [] MSend.
Example no_pipe_after_post : ~ Pace Should no_ext false false (waiting [q_post]).
Proof. intros [_ P]. specialize (P I eq_refl q_post (or_introl eq_refl)). vm_compute in P. discriminate P. Qed.
Example pipe_after_get : Pace Should no_ext false false (waiting [q_get]).
Proof. apply idempotent_pace. intros q [<-|[]]. reflexivity. Qed.
Example retried_waits : ~ Pace Lax no_ext true true (waiting [q_get]).
Proof. intros [P _]. specialize (P eq_refl eq_refl). discriminate P. Qed.
Example post_recovers : Pace Should no_ext false true (waiting [q_post]).
Proof. split; [discriminate|intros _ X; discriminate X]. Qed.
