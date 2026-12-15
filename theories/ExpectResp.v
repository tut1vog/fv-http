(** * Expect: 100-continue in the response direction

    [Expect.v] has the request direction: what the back end reads when
    it answers early, and what the front end may do with the content
    it has not sent.  This file has the other half: the front end reads
    the back end's responses on the same connection and has to pair each
    forwarded request with its *final* response.  An [Expect:
    100-continue] request is answered by a 100 and then the final
    response, or by the final response alone (RFC 9110 §10.1.1); and "A
    client MUST be able to parse one or more 1xx responses received prior
    to a final response, even if the client does not expect one"
    (§15.2).

    - [fe_rstream]: the front end reads one exchange (interim responses,
      then a final one: [Response.spec_exchange]) per forwarded request.
    - [resp_pair]: if the back end answers every request conformingly
      ([Server.server_ok]: interim responses, then exactly one final
      response, each written by [RSer.rser]), every front end profile
      reads, request by request, exactly the responses the back end
      sent for that request.  In particular the k-th request is paired
      with the k-th final response, whether or not a 100 came first and
      whether or not it was solicited.
    - [early_final_pairs]: the early answer case: a 417 without a 100,
      followed by the answer to the next request, pairs the same way
      (the back end's request-direction reading is [Expect.pair_ngx_rfc]
      or [Expect.pair_ngx_eclose]).
    - [naive_100_poisons]: a front end that takes the first response as
      the final one (one response per request) pairs the 100 with the
      Expect request and the Expect request's final response with the
      next request: response queue poisoning.  [rfc_reads_witness] is
      the RFC reading of the same bytes.

    Node.js (measured on v22.23.5, see [docs/node-profile.md]): with
    [Expect: foo] it answers 417, keeps the connection, reads and
    discards the declared content, and answers the request after it;
    so its request direction is the [be_spec] reading of
    [Expect.pair_ngx_rfc], not the CL.0 deviation. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Response RSer Server.
From FvHttp Require Pair.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Notation s2b := Pair.s2b.

(** ** The front end's reading *)

Fixpoint fe_rstream (rp : RProfile) (eof : bool) (qs : list request) (x : bytes)
  : list (list response) :=
  match qs with
  | [] => []
  | q :: qs' =>
      match spec_exchange rp eof (offers_upgrade q) (req_method q) x with
      | Ok (rs, _) x' => rs :: fe_rstream rp eof qs' x'
      | _ => []
      end
  end.

(** What the back end writes: each request's responses, in order. *)
Definition wire (ans : list (list response)) : bytes :=
  concat (map (fun rs => concat (map rser rs)) ans).

Theorem resp_pair rp eof qs ans :
  Forall2 (fun q rs => server_ok q rs = true) qs ans ->
  Forall2 (Forall2 rsp_sim) ans (fe_rstream rp eof qs (wire ans)).
Proof.
  induction 1 as [|q rs qs ans Hok _ IH]; [constructor|].
  cbn [fe_rstream wire map concat]. fold (wire ans).
  destruct (server_exchange_roundtrip rp eof q rs (wire ans) Hok) as (rs' & c & E & Hs).
  rewrite E. constructor; [exact Hs|exact IH].
Qed.

Definition r_none : response := mkResponse (0, 0) 0 [] [] [] [].

Lemma last_sim : forall l l', Forall2 rsp_sim l l' -> rsp_sim (last l r_none) (last l' r_none).
Proof.
  fix IH 3. intros l l' H. destruct H as [|a b l1 l1' Hab Hl].
  - repeat split; constructor.
  - destruct l1 as [|a2 l1].
    + inversion Hl; subst. exact Hab.
    + destruct l1' as [|b2 l1']; [inversion Hl|].
      change (rsp_sim (last (a2 :: l1) r_none) (last (b2 :: l1') r_none)). exact (IH _ _ Hl).
Qed.

(** The final responses line up with the requests. *)
Corollary final_pair rp eof qs ans :
  Forall2 (fun q rs => server_ok q rs = true) qs ans ->
  Forall2 (fun rs rs' => rsp_sim (last rs r_none) (last rs' r_none))
          ans (fe_rstream rp eof qs (wire ans)).
Proof.
  intros H. eapply Forall2_impl; [|exact (resp_pair rp eof qs ans H)]. exact last_sim.
Qed.

(** ** A witness *)

Definition fCL1 : field := (s2b "Content-Length", s2b "1").
Definition fHost : field := (s2b "Host", s2b "a").

Definition q_expect : request :=
  mkRequest (s2b "POST") (s2b "/x") (1, 1)
    [fHost; (s2b "Expect", s2b "100-continue"); fCL1] (s2b "Z") [].
Definition q_next : request := mkRequest (s2b "GET") (s2b "/evil") (1, 1) [fHost] [] [].

Definition r100 : response := mkResponse (1, 1) 100 (s2b "Continue") [] [] [].
Definition r417 : response := mkResponse (1, 1) 417 (s2b "Expectation Failed") [(s2b "Content-Length", s2b "0")] [] [].
Definition rA : response := mkResponse (1, 1) 200 (s2b "OK") [fCL1] (s2b "A") [].
Definition rB : response := mkResponse (1, 1) 200 (s2b "OK") [fCL1] (s2b "B") [].

Lemma witness_ok :
  server_ok q_expect [r100; rA] = true /\ server_ok q_next [rB] = true /\
  server_ok q_expect [r417] = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem rfc_reads_witness rp eof :
  Forall2 (Forall2 rsp_sim) [[r100; rA]; [rB]]
          (fe_rstream rp eof [q_expect; q_next] (wire [[r100; rA]; [rB]])).
Proof.
  destruct witness_ok as (H1 & H2 & _).
  apply resp_pair. repeat constructor; assumption.
Qed.

Theorem early_final_pairs rp eof :
  Forall2 (Forall2 rsp_sim) [[r417]; [rB]]
          (fe_rstream rp eof [q_expect; q_next] (wire [[r417]; [rB]])).
Proof.
  destruct witness_ok as (_ & H2 & H3).
  apply resp_pair. repeat constructor; assumption.
Qed.

(** The deviation: one response per request, 1xx or not. *)
Fixpoint fe_rstream1 (rp : RProfile) (eof : bool) (qs : list request) (x : bytes)
  : list response :=
  match qs with
  | [] => []
  | q :: qs' =>
      match spec_resp rp eof (req_method q) x with
      | RAccept r x' _ => r :: fe_rstream1 rp eof qs' x'
      | _ => []
      end
  end.

Theorem naive_100_poisons :
  map rsp_status (fe_rstream1 rstrict true [q_expect; q_next] (wire [[r100; rA]; [rB]])) = [100; 200] /\
  map rsp_body (fe_rstream1 rstrict true [q_expect; q_next] (wire [[r100; rA]; [rB]])) = [[]; s2b "A"].
Proof. split; vm_compute; reflexivity. Qed.
