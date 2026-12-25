(** * What HAProxy forwards: the message in HTX, and the decision D

    HAProxy 3.5.0, one HTTP/1.1 request, no rule that rewrites it
    (docs/iv-viii-a.md, the configuration phi).  Three steps of the code,
    written as functions by reading it; that the C code computes them is
    IV-O381 and is not proved:

    - [post_hdrs], [post_flags]: [h1_postparse_req_hdrs] (src/h1_htx.c 175)
      takes "upgrade" out of Connection when there is no Upgrade field, and
      Upgrade out when Connection does not name it;
    - [sl_of]: [h1m_htx_sl_flags] (src/h1_htx.c 139);
    - [lower_hdr] and the order of the blocks: [htx_add_all_headers]
      (include/haproxy/htx.h), and [http_wait_for_request]
      (src/http_ana.c), which refuses two kinds of request.

    [D] starts from what the front connection holds when the request is
    complete ([HapDemux.dst], [rec_of]): the start line, the header list
    [hdr[]] in order, the flags word, the body length and the body.  It
    does not start from an abstract request, and nothing here mentions the
    grammar, a serialisation, or that the result is a request.

    The message is complete: the body is one DATA block and HTX_FL_EOM is
    set.  DATA blocks that arrive while the message is being written, and
    their being merged or cut again, are not modelled (IV-O384).

    [body_whole_b] in [in_dom] is a test of this model, which keeps
    records out of its domain; HAProxy makes no such test. *)
From Stdlib Require Import List Bool NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec HapReqLine HapHeaders HapReq.
From HapFV Require Import HapOct HapState HapDemux.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The record (IV364) *)

(** H1_MF_* (include/haproxy/h1.h 83 to 101); [F_CLEN], [F_CHNK] are in
    [HapState]. *)
Definition F_VER_11 : N := 16.
Definition F_CONN_UPG : N := 128.
Definition F_XFER_ENC : N := 512.
Definition F_UPG_HDR : N := 262144.

Record hrec := HRec {
  hr_line : hline;            (* h1sl: method, target, version *)
  hr_hdrs : list field;      (* hdr[], in order *)
  hr_flags : N;               (* h1m->flags, before h1_postparse_req_hdrs *)
  hr_len : N;                 (* h1m->body_len *)
  hr_data : bytes              (* the body *)
}.

(** From the demultiplexer, once the request is complete. *)
Definition rec_of (K : Type) (w : dst K) : option hrec :=
  match d_st K w, d_line K w with
  | MDone, Some l => Some (HRec l (d_hdrs K w) (d_flags K w) (d_body K w) (d_data K w))
  | _, _ => None
  end.

(** ** HTX (IV365) *)

(** HTX_SL_F_* (include/haproxy/htx-t.h 128 to 144), as far as a request
    in this domain has them. *)
Record slf := SlF { sl_ver11 : bool; sl_clen : bool; sl_chnk : bool; sl_xenc : bool; sl_bodyless : bool; sl_cupg : bool; sl_uhdr : bool }.

Inductive hblk :=
| BSl (m u v : bytes) (f : slf)     (* HTX_BLK_REQ_SL *)
| BHdr (n v : bytes)                (* HTX_BLK_HDR *)
| BEoh                             (* HTX_BLK_EOH *)
| BData (x : bytes).                (* HTX_BLK_DATA *)

(** [hx_eom]: HTX_FL_EOM, the last block ends the message. *)
Record htx := Htx { hx_blks : list hblk; hx_eom : bool }.

(** ** [h1_postparse_req_hdrs] *)

(** [http_remove_header_value] (include/haproxy/http.h 422): the same walk
    as [h1_parse_connection_header] with another test. *)
Definition cut_value (t v : bytes) : bytes := list_rw (fun w => negb (ieq w t)) v (S (length v)) 0 0 [] v.

Definition drop_upgrade (hs : list field) : list field := filter (fun f => negb (ieq (fst f) s_upgrade)) hs.
Definition cut_upgrade (hs : list field) : list field :=
  flat_map (fun f => if ieq (fst f) s_connection
                     then let v := cut_value s_upgrade (snd f) in if is_nil v then [] else [(fst f, v)]
                     else [f]) hs.

Definition post_hdrs (fl : N) (hs : list field) : list field :=
  match hflag F_CONN_UPG fl, hflag F_UPG_HDR fl with
  | false, true => drop_upgrade hs
  | true, false => cut_upgrade hs
  | _, _ => hs
  end.

Definition sl_of (fl len : N) : slf :=
  let cu := hflag F_CONN_UPG fl && hflag F_UPG_HDR fl in
  let clen := hflag F_CLEN fl in
  let chnk := hflag F_CHNK fl in
  SlF (hflag F_VER_11 fl) (negb chnk && clen) chnk (hflag F_XFER_ENC fl) (negb chnk && (negb clen || (len =? 0)%N)) cu cu.

Definition lower_hdr (f : field) : field := (lower (fst f), snd f).

(** ** The decision (IV367 to IV369) *)

Inductive dres :=
| DFwd (h : htx)       (* handed to the back connection *)
| DRefuse              (* answered with 400, nothing is sent on *)
| DOutside.            (* not in the domain of this model *)

(** The domain: HTTP/1.1, origin-form or "*" (an absolute-form target goes
    through [http_scheme_based_normalize], which is not modelled), not
    CONNECT, no Transfer-Encoding, no protocol switch, and a body that is
    there as announced. *)
Definition plain_target (u : bytes) : bool := match u with c :: _ => byte_eqb c x2f || byte_eqb c x2a | [] => false end.
Definition body_whole_b (r : hrec) : bool :=
  if hflag F_CLEN (hr_flags r) then (hr_len r =? N.of_nat (length (hr_data r)))%N else is_nil (hr_data r).
Definition in_dom (r : hrec) : bool :=
  hflag F_VER_11 (hr_flags r) && negb (hflag F_CHNK (hr_flags r)) && negb (hflag F_XFER_ENC (hr_flags r)) &&
  negb (hflag F_CONN_UPG (hr_flags r) && hflag F_UPG_HDR (hr_flags r)) &&
  negb (is_connect (find_meth (hl_m (hr_line r)))) && plain_target (hl_u (hr_line r)) && body_whole_b r.

(** [http_wait_for_request]: TRACE with content, and the method of the
    HTTP/2 preface. *)
Definition refused (r : hrec) : bool :=
  match find_meth (hl_m (hr_line r)) with
  | MTrace => negb (sl_bodyless (sl_of (hr_flags r) (hr_len r)))
  | MOther => ieq (hl_m (hr_line r)) (s2b "pri")
  | _ => false
  end.

Definition d_hdrs_out (r : hrec) : list field := map lower_hdr (post_hdrs (hr_flags r) (hr_hdrs r)).

Definition D (r : hrec) : dres :=
  if negb (in_dom r) then DOutside
  else if refused r then DRefuse
  else let l := hr_line r in
    DFwd (Htx (BSl (hl_m l) (hl_u l) (hl_v l) (sl_of (hr_flags r) (hr_len r)) ::
               map (fun f => BHdr (fst f) (snd f)) (d_hdrs_out r) ++ BEoh ::
               (if is_nil (hr_data r) then [] else [BData (hr_data r)])) true).
