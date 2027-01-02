(** * SK-Q7-E4-B (file SKEarlyHF): in HF, what came is named from the
      beginning of what was written (T164 to T167)

    [SKEarly] asks of an execution that the octets that come to the server
    are the first ones that the client wrote, in order ([came_written]).
    That is how HF names them, in each version:
    - HTTP/1.1: what came to the server begins what the client wrote
      ([HFConn.conn_ends]);
    - HTTP/2: what the server has read begins what the client said on the
      connection, the preface first ([HFXH2Free.read_octets]);
    - HTTP/3: on each lane, what the server has read begins what the client
      said on it ([HFXH3Free.read_octets]).

    So when the client's record goes on with octets [w0] that the transport
    turned away ([one_named], [two_named], [three_named]): what the record
    says the server has, up to the length of [w0], is [w0] itself.  If the
    server reads a request there, the record says that it read the one that
    was turned away; the server has in truth the octets that came after.
    That is [SKEarly.carry_names_rejected] in HF.

    When the early data is taken, the octets are the same, in the same
    order (RFC 8470 §2), and nothing is to be changed: the record is an
    execution of HF as it is.  When it is turned away and the client starts
    again (RFC 8470 §4, RFC 9001 §4.6.2), the record after begins at the
    start of HF ([HFConn.jfresh], [HFXH2Free.ist0], [HFXH3Free.ist0]): a new
    preface, and in HTTP/3 the lanes from the first again.  No axiom. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes HFServerConn HFClientConn HFConn.
From FvHttp Require HFH2Control HFH3Control HFXH2Free HFXH3Free.
Import ListNotations.
Set Default Goal Selector "!".

(** If [p] begins [w0 ++ w1], as much of [p] as [w0] is long is [w0]. *)
Lemma named_first {X} (w0 w1 p z : list X) : w0 ++ w1 = p ++ z -> firstn (length w0) p = firstn (length p) w0.
Proof.
  revert p. induction w0 as [|x w0 IH]; intros p E; [destruct p; reflexivity|]. destruct p as [|y p]; [reflexivity|].
  cbn in E |- *. injection E as -> E. f_equal. exact (IH p E).
Qed.
Corollary named_all {X} (w0 w1 p z : list X) : w0 ++ w1 = p ++ z -> length w0 <= length p -> firstn (length w0) p = w0.
Proof. intros E L. rewrite (named_first _ _ _ _ E). apply firstn_all2. exact L. Qed.

(** ** HTTP/1.1 *)
Theorem one_named c d k s w0 w1 : JRun c d jfresh (k, s) -> c_out k = w0 ++ w1 -> firstn (length w0) (s_all s) = firstn (length (s_all s)) w0.
Proof. intros R O. destruct (conn_ends _ _ _ _ R) as (_ & _ & (b & B) & _). rewrite O in B. exact (named_first _ _ _ _ B). Qed.

(** ** HTTP/2 *)
Theorem two_named t s w0 w1 : HFXH2Free.IRun t s -> HFXH2Free.octets (HFXH2Free.isaid HFH2Control.Client t) = w0 ++ w1 ->
  let p := HFXH2Free.octets (HFXH2Free.iread HFH2Control.Server t) in firstn (length w0) p = firstn (length p) w0.
Proof. intros R O p. destruct (HFXH2Free.read_octets t s HFH2Control.Server R) as (z & E). cbn in E. rewrite O in E. exact (named_first _ _ _ _ E). Qed.

(** ** HTTP/3, lane by lane *)
Theorem three_named t s sid w0 w1 : HFXH3Free.XRun t s -> HFXH3Free.octets (HFXH3Free.said HFH3Control.AtClient sid t) = w0 ++ w1 ->
  let p := HFXH3Free.octets (HFXH3Free.heard HFH3Control.AtServer sid t) in firstn (length w0) p = firstn (length p) w0.
Proof. intros R O p. destruct (HFXH3Free.read_octets t s HFH3Control.AtClient sid R) as (z & E). cbn in E. rewrite O in E. exact (named_first _ _ _ _ E). Qed.
