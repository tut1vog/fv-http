(** * Reads: the connection as a list of reads

    [Req], [stream] and [rstream] take the whole connection as one string
    of bytes.  An implementation sees it as a list of reads, and some
    implementations behave differently depending on where a read ends
    (curl G9: what follows the end of a chunked body in the same read is
    dropped; Node D16: what follows an upgrade in the same read is
    dropped).  This file makes the read the unit.

    - [rd_stream]: a receiver that buffers: on each read it appends to its
      buffer and takes as many requests as the buffer holds.
    - [rd_stream_concat]: it takes exactly the requests [stream_fuel]
      takes from the concatenation, so the reading does not depend on
      how the bytes were split into reads ([rd_split_invariant]).
    - [rd_drop]: the deviation, a receiver that drops the rest of the
      read in which a request ended.  [rd_drop_split_matters]: on the
      same bytes it takes two requests or one, depending on the split. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete
  Prefix Main Stream NgxReq Kettle.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** [fuel] bounds the number of requests; reads are consumed
    structurally. *)
Fixpoint rd_stream (p : Profile) (fuel : nat) (buf : bytes) (reads : list bytes) {struct fuel}
  : list request :=
  match fuel with
  | 0 => []
  | S fuel' =>
      (fix feed (buf : bytes) (reads : list bytes) {struct reads} : list request :=
         match spec p buf with
         | OAccept r rest close => if close then [r] else r :: rd_stream p fuel' rest reads
         | OReject _ => []
         | ONeedMore =>
             match reads with
             | [] => []
             | x :: reads' => feed (buf ++ x) reads'
             end
         end) buf reads
  end.

Lemma stream_fuel_fst p fuel x :
  fst (stream_fuel p (S fuel) x) =
  match spec p x with
  | OAccept r rest close => if close then [r] else r :: fst (stream_fuel p fuel rest)
  | _ => []
  end.
Proof.
  cbn [stream_fuel]. destruct (spec p x) as [r rest [|]| |]; try reflexivity.
  destruct (stream_fuel p fuel rest). reflexivity.
Qed.

Theorem rd_stream_concat p fuel : forall buf reads,
  rd_stream p fuel buf reads = fst (stream_fuel p fuel (buf ++ concat reads)).
Proof.
  induction fuel as [|fuel IH]; intros buf reads; [reflexivity|].
  rewrite stream_fuel_fst. cbn [rd_stream].
  revert buf. induction reads as [|x reads IHr]; intros buf.
  - cbn [concat]. rewrite app_nil_r.
    destruct (spec p buf) as [r rest [|]| |]; try reflexivity.
    rewrite IH. cbn [concat]. rewrite app_nil_r. reflexivity.
  - destruct (spec p buf) as [r rest c|s|] eqn:E.
    + rewrite (spec_prefix_accept p buf (concat (x :: reads)) r rest c E).
      destruct c; [reflexivity|]. rewrite IH. reflexivity.
    + rewrite (spec_prefix_reject p buf (concat (x :: reads)) s E). reflexivity.
    + rewrite IHr. cbn [concat]. rewrite app_assoc. reflexivity.
Qed.

(** Two ways of splitting the same bytes into reads give the same
    requests. *)
Corollary rd_split_invariant p fuel reads1 reads2 :
  concat reads1 = concat reads2 -> rd_stream p fuel [] reads1 = rd_stream p fuel [] reads2.
Proof. intros H. rewrite !rd_stream_concat. cbn. rewrite H. reflexivity. Qed.

(** ** The deviation *)

(** After a request ends, the rest of the buffer -- what came in the same
    read -- is dropped. *)
Fixpoint rd_drop (p : Profile) (fuel : nat) (buf : bytes) (reads : list bytes) {struct fuel}
  : list request :=
  match fuel with
  | 0 => []
  | S fuel' =>
      (fix feed (buf : bytes) (reads : list bytes) {struct reads} : list request :=
         match spec p buf with
         | OAccept r rest close => if close then [r] else r :: rd_drop p fuel' [] reads
         | OReject _ => []
         | ONeedMore =>
             match reads with
             | [] => []
             | x :: reads' => feed (buf ++ x) reads'
             end
         end) buf reads
  end.

Definition w_two : bytes := w_prefix ++ w_prefix.

Theorem rd_drop_split_matters :
  map req_target (rd_drop strict 3 [] [w_prefix; w_prefix]) = [s2b "/evil"; s2b "/evil"] /\
  map req_target (rd_drop strict 3 [] [w_two]) = [s2b "/evil"] /\
  map req_target (rd_stream strict 3 [] [w_two]) = [s2b "/evil"; s2b "/evil"].
Proof. split; [|split]; vm_compute; reflexivity. Qed.
