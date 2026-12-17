(** Extraction for the independent-source checks in validation/xcheck/
    (h2spec, gRPC's own protocol documents, RFC 9204 Appendix B).  Only
    the model's own functions are extracted; how they are chained into a
    connection is the driver's business (xcheck.ml) and is listed in
    README.md as harness code.  Not part of the spec. *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlChar ExtrOcamlZBigInt Arith ZArith.
From FvHttp Require Import H3Msg QpackH3 H3Wire Locality H2Wire H2Frame H2State H2Flow H2Settings Hpack H2Msg H2Resp H2Enc Grpc Qpack H2ClosedSignal.

Extract Inductive nat => "Zt.t" ["Zt.zero" "Zt.succ"]
  "(fun fO fS n -> if Zt.sign n <= 0 then fO () else fS (Zt.pred n))".
Extract Constant Init.Nat.add => "Zt.add".
Extract Constant Init.Nat.mul => "Zt.mul".
Extract Constant Init.Nat.sub => "(fun a b -> Zt.max Zt.zero (Zt.sub a b))".
Extract Constant Init.Nat.div => "(fun a b -> if Zt.equal b Zt.zero then Zt.zero else Zt.div a b)".
Extract Constant Init.Nat.modulo => "(fun a b -> if Zt.equal b Zt.zero then a else Zt.rem a b)".
Extract Constant Init.Nat.eqb => "Zt.equal".
Extract Constant Init.Nat.leb => "Zt.leq".
Extract Constant Init.Nat.ltb => "Zt.lt".
Extract Constant Init.Nat.pow => "(fun a b -> Zt.pow a (Zt.to_int b))".
Extract Constant PeanoNat.Nat.add => "Zt.add".
Extract Constant PeanoNat.Nat.mul => "Zt.mul".
Extract Constant PeanoNat.Nat.sub => "(fun a b -> Zt.max Zt.zero (Zt.sub a b))".
Extract Constant PeanoNat.Nat.div => "(fun a b -> if Zt.equal b Zt.zero then Zt.zero else Zt.div a b)".
Extract Constant PeanoNat.Nat.modulo => "(fun a b -> if Zt.equal b Zt.zero then a else Zt.rem a b)".
Extract Constant PeanoNat.Nat.eqb => "Zt.equal".
Extract Constant PeanoNat.Nat.leb => "Zt.leq".
Extract Constant PeanoNat.Nat.ltb => "Zt.lt".
Extract Constant PeanoNat.Nat.pow => "(fun a b -> Zt.pow a (Zt.to_int b))".
Extract Inlined Constant Byte.to_nat => "(fun c -> Zt.of_int (Char.code c))".
Extract Inlined Constant Byte.of_nat =>
  "(fun n -> if Zt.lt n (Zt.of_int 256) then Some (Char.chr (Zt.to_int n)) else None)".
(* nat goes to zarith's Z.t under the alias Zt (zt.ml), because the
   extracted file defines its own module Z for Coq's Z, which
   ExtrOcamlZBigInt maps to Big_int_Z.big_int (the same type).  The
   operations below are realized so that 2^31-sized windows do not go
   through unary conversions. *)
Extract Constant BinInt.Z.add => "Zt.add".
Extract Constant BinInt.Z.sub => "Zt.sub".
Extract Constant BinInt.Z.mul => "Zt.mul".
Extract Constant BinInt.Z.opp => "Zt.neg".
Extract Constant BinInt.Z.compare => "(fun a b -> let c = Zt.compare a b in if c = 0 then Eq else if c < 0 then Lt else Gt)".
Extract Constant BinInt.Z.leb => "Zt.leq".
Extract Constant BinInt.Z.ltb => "Zt.lt".
Extract Constant BinInt.Z.eqb => "Zt.equal".
Extract Constant BinInt.Z.of_nat => "(fun n -> n)".
Extraction Language OCaml.
Set Warnings "-extraction-default-directory".
Extraction "Xcheck_dump.ml"
  (* HTTP/2 frame, state, flow, settings layers *)
  H2Wire.frames H2Wire.strip_pad H2Wire.strip_headers H2Frame.frame_check H2Frame.cont_step H2Frame.preface
  H2Frame.err_nat
  H2State.conn_recv H2State.send_step H2State.set_state H2State.conn0 H2State.lookup_state H2State.p_strict H2State.p_lenient H2ClosedSignal.recv_step_closed_by
  H2Flow.flow_step H2Flow.credit H2Flow.set_initial H2Flow.flow0 H2Flow.win_of H2Flow.fp_default H2Flow.fp_tight
  H2Settings.recv_settings H2Settings.ping_reaction H2Settings.s_default
  (* HPACK and the message layer *)
  Hpack.hdecode_block Hpack.huff Hpack.hint Hpack.p_std
  H2Msg.accept H3Msg.h3_accept H2Resp.req_headers H2Enc.mp_strictest
  (* gRPC *)
  Grpc.grpc_read_req Grpc.grpc_read_resp Grpc.grpc_client Grpc.grpc_h2_profile Grpc.grpc_message_text H2Frame.err_of_nat Grpc.http_to_grpc Grpc.gdecode
  (* QPACK *)
  Qpack.set_capacity_verdict Qpack.insert_verdict Qpack.do_insert Qpack.dq0
  Qpack.decode_insert_count Qpack.base_of Qpack.ric_verdict Qpack.q_impatient Qpack.q_tolerant
  Qpack.qsection_verdict Qpack.dynamic_ref_verdict Qpack.field_ref_verdict Qpack.field_ref_abs Qpack.encoder_ref_verdict Qpack.static_ref_verdict Qpack.section_ack_verdict
  (* HTTP/3 over a QPACK connection (QpackH3, fifth review) *)
  QpackH3.qc_step QpackH3.qc0 QpackH3.dq_conn QpackH3.dq_get QpackH3.do_set_capacity H3Msg.h3_outcome_q H3Wire.h3_frames
  Qpack.increment_verdict Qpack.qs_run Qpack.decode_section Qpack.blocked_verdict Qpack.block_section Qpack.unblock Qpack.qsch_step Qpack.qsc0
  Grpc.grpc_server H2Wire.front Locality.decode_all Hpack.hdecode H2Wire.glue H2Wire.assemble.
