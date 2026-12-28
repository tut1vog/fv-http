(** One HTTP/3 connection as a controller over QUIC.

    The transport names streams and delivers octets in order, and says when
    a stream or the connection ends and how.  What each stream is for, what
    the octets mean, what is answered, and what every ending means is
    decided here.

    The state holds two readings of the request streams ([RefH3Mind.mind]):
    [c_in], what the peer has sent, and [c_out], what this side has sent, as
    a prompt peer reads it.  Both are states of HF's own audit.  Each event
    changes them in steps that keep the audit; an event that has no such
    step ends the connection with its reason ([why3]). *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Response HFUri H3Stream2 HFH3ControlWire HFH3Control HFH3Message HFH3Frames
  HFH3Transport HFH3Audit HFH3Session HFH3SessionPolicy RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say.
From FvHttp Require RefServer RefH2App.
Import ListNotations String.StringSyntax.

(** [H3Reset]: the peer ends a stream without the rest of its octets
    (RESET_STREAM). [H3Stopped]: it no longer reads one of ours
    (STOP_SENDING). [H3Leave]: the operator wants the server to take no
    more requests. [H3Ends]: the connection is over. *)
Inductive event3 := H3Begin (protocol : bytes) | H3Came (d : ref3_delivery) | H3Reset (id code : nat) | H3Stopped (id code : nat) | H3Leave | H3Ends.
Inductive outcome3 :=
| Answered3 (status : nat) (b : bytes)
| WasReset3 (code : nat)         (* the server gave up its response *)
| Unprocessed3                   (* a GOAWAY says that it was not looked at *)
| Malformed3                     (* a response that HTTP/3 calls malformed *)
| Lost3.                         (* the connection ended before the response *)
(** [H3Drop]: this side ends its part of a stream without the rest
    (RESET_STREAM). [H3Quit]: it reads no more of the peer's part
    (STOP_SENDING). [H3Give]: the outcome of every request of the user. *)
Inductive action3 := H3Send (id : nat) (b : bytes) (fin : bool) | H3Drop (id code : nat) | H3Quit (id code : nat) | H3Give (rs : list (nat * outcome3)) | H3Close (code : nat).

(** ** Why a connection is given up *)
Inductive why3 :=
| Breach (id : nat) (b : breach)     (* on a unidirectional stream, or its frames *)
| BadInstruction                     (* no encoder instruction, or one that the table does not allow *)
| LongInstruction                    (* an encoder instruction past the bounds [lim] *)
| BadFeedback                        (* a decoder instruction about something that this side never sent *)
| Flawed (id : nat) (f : flaw3)      (* on a request stream *)
| Choked (id : nat)                  (* the peer stops reading a critical stream *)
| Theirs (id : nat)                  (* a bidirectional stream opened by the server *)
| Misused                            (* what the transport never reports *)
| Stuck.                             (* this side has written what it cannot read: never, see [RefH3Safe] *)
Definition flaw_code f :=
  match f with
  | Torn => wire_code FrameFault | Misplaced => wire_code UnexpectedFrame | Promised => wire_code StreamType
  | Disordered => wire_code UnexpectedFrame
  | Unreadable _ | Crowded | Undecodable => HFQpackBridge.error_code DecompressionFailed end.
