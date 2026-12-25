(** * IV259: the bytes of one buffer, for the witnesses of two toolchains

    A buffer in which the request before has been read; then a request with
    a body of three bytes, [abc]; then the start of a third.

    - [w_used]: the request before, as nginx leaves it in the buffer: the
      colon behind each field name and the CR behind each value are
      overwritten with NUL ([PrhModel.nul_bufs]);
    - [w_head], [w_body], [w_rest]: the request's head, its body, and [GET /];
    - [w_mem]: the whole buffer when the request's head has been parsed, its
      two header lines treated in the same way;
    - [w_kept]: the body in place, from [w_mem] to what keepalive hands on;
      [w_next]: the buffer that the next request begins in, 128 bytes long.

    proofs/ngx_http_create_request-proof has runs of the C functions with
    these bytes ([BodyWit.kept_run], [BodyWit.buf_run]);
    implementations/lifecycle/ExitWit.v has the run of the caller on
    [w_used ++ w_head ++ w_body ++ w_rest] from [length w_used]. *)

From Stdlib Require Import String Ascii ZArith List.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecNextBuf.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.

Definition codes (s : string) : list Z := map (fun a => Z.of_nat (nat_of_ascii a)) (list_ascii_of_string s).
Definition line (s : string) : list Z := codes s ++ [13; 10].
(** A header line, before and after. *)
Definition field (n v : string) : list Z := line (n ++ ": " ++ v).
Definition field_nul (n v : string) : list Z := codes n ++ [0] ++ codes (" " ++ v) ++ [0; 10].

Definition w_used : list Z := Eval vm_compute in line "GET / HTTP/1.1" ++ field_nul "Host" "a" ++ [13; 10].
Definition w_head : list Z := Eval vm_compute in line "POST / HTTP/1.1" ++ field "Host" "a" ++ field "Content-Length" "3" ++ [13; 10].
Definition w_body : list Z := Eval vm_compute in codes "abc".
Definition w_rest : list Z := Eval vm_compute in codes "GET /".
Definition w_mem : list Z := Eval vm_compute in
  w_used ++ line "POST / HTTP/1.1" ++ field_nul "Host" "a" ++ field_nul "Content-Length" "3" ++ [13; 10] ++ w_body ++ w_rest.

Definition w_hand : SpecHandoff.handoff := SpecHandoff.mkHand w_mem 77 w_rest SpecRequestInit.new_request.
Definition w_kept : SpecBodyEnd.kept := SpecBodyEnd.mkKept w_mem 74 3 w_hand.
Definition w_next : SpecNextBuf.nextbuf := SpecNextBuf.mkNextBuf w_hand 128.

Lemma w_sizes : length w_used = 27%nat /\ length (w_used ++ w_head)%list = 74%nat /\ length (w_used ++ w_head ++ w_body)%list = 77%nat /\ length w_mem = 82%nat /\
  skipn 74 w_mem = (w_body ++ w_rest)%list.
Proof. repeat split; vm_compute; reflexivity. Qed.
