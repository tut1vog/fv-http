(** * ES219: frame-level instances

    Runs of [ESFrame] with requests as [nat], concurrency limit 3, one
    connection slot, a toy decoder state [nat] (the number of blocks
    decoded) and a toy decoder [tdec]: a non-empty block decodes to one
    field whose name is its first octet; an empty block is a decoding
    error.  [tinfo] calls a block interim when its first octet is "1"
    (standing for a 1xx status).  [pre] submits two requests, opens the
    connection, starts streams 1 and 3 and ends both requests.

    [fx_multi]: two responses on streams 1 and 3, framed as HEADERS +
    CONTINUATION (stream 1), HEADERS (stream 3), padded DATA (stream 1),
    DATA with END_STREAM (stream 3), trailers with END_STREAM (stream 1).
    While stream 1's block is open, a HEADERS frame of stream 3 is
    refused.  The receiver delivers stream 3's message, then stream 1's
    with the CONTINUATION fragment joined to the HEADERS fragment, the
    padding removed from the body and the trailers attached.  The padded
    DATA frame has payload length 5, flow-controlled length 5 and content
    length 2.

    [fx_split]: an interim block, then a HEADERS frame with END_STREAM and
    without END_HEADERS.  The sender's stream is inside a field block
    that will end the stream ([SPBlk true]): DATA is refused, the
    CONTINUATION is accepted and ends the stream.  The sender's lifecycle
    is then [SPEnd] while the receiver has received nothing.  The message
    is delivered when the CONTINUATION arrives.

    [fx_malformed]: DATA before any field block.  The receiver resets the
    stream (malformed), the DATA still consumes the receiver's windows,
    and the HEADERS frame that follows is decoded, keeping the decoder in
    step, but not delivered.  The receiver's stream lifecycle is complete
    ([SPEnd]) while no message is: stream completion does not imply
    message completion.

    [fx_decode_error]: an empty field block fails to decode and drops the
    connection. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxWitness ESMuxTerm INVMuxTerm ESMuxTermWitness
  ESFlow INVFlow ESFrame INVFrame ESFrameMain.
Import ListNotations.

Definition tdec (d : nat) (raw : bytes) : option (nat * list field) :=
  match raw with [] => None | b :: _ => Some (S d, [([b], raw)]) end.

Definition tinfo (fs : list field) : bool :=
  match fs with ((b :: _), _) :: _ => Byte.eqb b Byte.x31 | _ => false end.

Definition x0 : xstate nat nat := mkXst (mkFS t0 [fresh] []) [xc0 0] [].

Lemma x0_init : XInit 0 x0.
Proof. split; [split; [exact t0_init|split; reflexivity]|split; reflexivity]. Qed.

Definition run (es : list (xev nat)) := xrun 3 0 tdec tinfo x0 es.

Lemma fx_inv es s ls : run es = Some (s, ls) -> XInv 3 s.
Proof. intros H. exact (xinv_reach 3 0 tdec tinfo x0 es s ls x0_init H). Qed.

Definition sv (s : xstate nat nat) (x : key) : option (sph * rph * nat * nat) :=
  option_map (fun y => (ssp y, rp y, length (sent y), length (got y))) (xfind (xss s) x).
Definition rview (s : xstate nat nat) (x : key) : option (option sph) :=
  option_map (fun y => sfold SP0 (got y)) (xfind (xss s) x).
Definition dels (ls : list (xlbl nat)) : list (key * xmsg) :=
  flat_map (fun l => match xdel l with Some d => [d] | None => [] end) ls.
Definition cv (s : xstate nat nat) (k : nat) : option (Z * Z) := option_map (fun c => (scw c, rcw c)) (fc_at (fl s) k).

Definition pre : list (xev nat) :=
  map XLift [FT (TCore (MSubmit 7 70)); FT (TCore (MSubmit 8 80)); FT (TCore (MOpen 0));
             FT (TCore (MStart 0 0)); FT (TCore (MStart 1 0)); FT (TCore (MEnd 0 1)); FT (TCore (MEnd 0 3))].

(** ** Two streams, a split field block, padding, trailers *)

Definition h1 := mkXF 1 (XHead [Byte.x41] false false None).
Definition c1 := mkXF 1 (XCont [Byte.x42] true).
Definition h3 := mkXF 3 (XHead [Byte.x43] true false None).
Definition d1 := mkXF 1 (XData [Byte.x68; Byte.x69] false (Some Byte.x02)).
Definition d3 := mkXF 3 (XData [Byte.x78] true None).
Definition t1 := mkXF 1 (XHead [Byte.x54] true true None).

Definition ev_multi : list (xev nat) :=
  pre ++ map (XSend 0) [h1; c1; h3; d1; d3; t1] ++ repeat (XRecv 0) 6.

Theorem fx_multi : exists s ls s1 ls1, run ev_multi = Some (s, ls) /\ XInv 3 s /\
  run (pre ++ [XSend 0 h1]) = Some (s1, ls1) /\ xstep 3 0 tdec tinfo s1 (XSend 0 h3) = None /\
  dels ls = [((0, 1, 3), mkXM [] [([Byte.x43], [Byte.x43])] [Byte.x78] []);
             ((0, 1, 1), mkXM [] [([Byte.x41], [Byte.x41; Byte.x42])] [Byte.x68; Byte.x69] [([Byte.x54], [Byte.x54])])] /\
  plen d1 = 5 /\ fclen d1 = 5 /\ clen d1 = 2 /\ fpad d1 = 3 /\
  sv s (0, 1, 1) = Some (SPEnd, RDone, 4, 4) /\ sv s (0, 1, 3) = Some (SPEnd, RDone, 2, 2) /\
  cv s 0 = Some (65529%Z, 65529%Z).
Proof.
  do 4 eexists. split; [vm_compute; reflexivity|]. split; [eapply (fx_inv ev_multi); vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. vm_compute. repeat split.
Qed.

(** ** END_STREAM on a HEADERS frame without END_HEADERS *)

Definition i1 := mkXF 1 (XHead [Byte.x31] true false None).
Definition hf := mkXF 1 (XHead [Byte.x46] false true None).
Definition df := mkXF 1 (XData [Byte.x78] false None).
Definition cf := mkXF 1 (XCont [Byte.x47] true).

Definition ev_split1 : list (xev nat) := pre ++ [XSend 0 i1; XSend 0 hf].
Definition ev_split2 : list (xev nat) := ev_split1 ++ [XSend 0 cf].
Definition ev_split3 : list (xev nat) := ev_split2 ++ repeat (XRecv 0) 3.

Theorem fx_split : exists s1 ls1 s2 ls2 s3 ls3, run ev_split1 = Some (s1, ls1) /\ run ev_split2 = Some (s2, ls2) /\
  run ev_split3 = Some (s3, ls3) /\ XInv 3 s3 /\
  sv s1 (0, 1, 1) = Some (SPBlk true, RHead, 2, 0) /\
  xstep 3 0 tdec tinfo s1 (XSend 0 df) = None /\
  xstep 3 0 tdec tinfo s1 (XSend 0 (mkXF 3 (XHead [Byte.x43] true false None))) = None /\
  sv s2 (0, 1, 1) = Some (SPEnd, RHead, 3, 0) /\ rview s2 (0, 1, 1) = Some (Some SP0) /\
  map xblk (skipn 10 ls3) = [Some [Byte.x31]; None; Some [Byte.x46; Byte.x47]] /\
  dels ls3 = [((0, 1, 1), mkXM [[([Byte.x31], [Byte.x31])]] [([Byte.x46], [Byte.x46; Byte.x47])] [] [])].
Proof.
  do 6 eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [eapply (fx_inv ev_split3); vm_compute; reflexivity|]. vm_compute. repeat split.
Qed.

(** ** Malformed order: DATA first *)

Definition dm := mkXF 1 (XData [Byte.x78] false None).
Definition hm := mkXF 1 (XHead [Byte.x41] true true None).

Definition ev_mal : list (xev nat) := pre ++ [XSend 0 dm; XSend 0 hm; XRecv 0; XRecv 0].

Theorem fx_malformed : exists s ls, run ev_mal = Some (s, ls) /\ XInv 3 s /\
  map xmal (skipn 9 ls) = [true; false] /\ dels ls = [] /\
  why_of (base (fl s)) (0, 1, 1) = Some RLocal /\
  sv s (0, 1, 1) = Some (SPEnd, RBad, 2, 2) /\ rview s (0, 1, 1) = Some (Some SPEnd) /\
  map xblk (skipn 9 ls) = [None; Some [Byte.x41]] /\ option_map rdec (nth_error (xcs s) 0) = Some 1 /\
  cv s 0 = Some (65534%Z, 65534%Z).
Proof.
  do 2 eexists. split; [vm_compute; reflexivity|]. split; [eapply (fx_inv ev_mal); vm_compute; reflexivity|].
  vm_compute. repeat split.
Qed.

(** ** A field block that fails to decode *)

Definition ev_err : list (xev nat) := pre ++ [XSend 0 (mkXF 1 (XHead [] true false None)); XRecv 0].

Theorem fx_decode_error : exists s ls, run ev_err = Some (s, ls) /\ XInv 3 s /\
  map xcerr (skipn 8 ls) = [true] /\ option_map slive (slot_at (fl s) 0) = Some false /\
  nth_error (xcs s) 0 = Some (xc0 0).
Proof.
  do 2 eexists. split; [vm_compute; reflexivity|]. split; [eapply (fx_inv ev_err); vm_compute; reflexivity|].
  vm_compute. repeat split.
Qed.
