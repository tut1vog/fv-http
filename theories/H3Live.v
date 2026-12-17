(** * R06: a live HTTP/3 run with the bytes and the sections tied

    [InstIdent.h3x_live] commits a stream whose request-stream bytes and
    whose registered QPACK section are built apart: its HEADERS frame is
    empty.  Here the HEADERS frame carries the encoded field section,
    and the section the decoder connection registered is the one a
    parser of those bytes gives against the table at its arrival
    ([InstQpack.ArrivalCorrespondence]), on a history-recording run
    ([InstQpack.HRun]) of the very events of the [H3X] run.

    The parser [qprefix_parse] is a concrete, partial reading of RFC 9204
    §4.5: the field section prefix (§4.5.1, Encoded Required Insert Count
    with an 8-bit prefix, sign and Delta Base with a 7-bit prefix) and
    Indexed Field Lines (§4.5.2, pattern 1 T index), each integer in its
    single-byte form.  Anything else it does not read ([None]).  It is
    defined here, not assumed, so the correspondence below is between
    real bytes and the registered section; the general parser of the
    validation driver stays an external assumption (X6).

    [h3x_live_corresp] (CorrespondenceLive): a store-and-forward run that
    commits stream 0, whose QPACK events form an [HRun], whose stream
    bytes parse (as frames) to a message with header block [y], with
    [ArrivalCorrespondence (secof_at rawof)] for [y], and the request
    accepted at the commit state.  [InstIdent.h3x_live] remains the
    abstract witness (AbstractLive). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Qpack QpackH3 InstQpack InstIdent.
From FvHttp Require H3Msg H3Wire H2Msg.
Import ListNotations.

(** One Indexed Field Line, single-byte index (RFC 9204 §4.5.2). *)
Definition qline_parse (b : byte) : option qfline :=
  let n := Byte.to_nat b in
  if (192 <=? n) && (n - 192 <? 63) then Some (FStatic (n - 192) None)
  else if (128 <=? n) && (n - 128 <? 63) then Some (FDynamic false (n - 128) None)
  else None.

Fixpoint qlines_parse (y : bytes) : option (list qfline) :=
  match y with
  | [] => Some []
  | b :: y' => match qline_parse b, qlines_parse y' with
               | Some l, Some ls => Some (l :: ls)
               | _, _ => None end
  end.

(** The prefix (RFC 9204 §4.5.1), single-byte integers. *)
Definition qprefix_parse (y : bytes) : option qraw :=
  match y with
  | e :: d :: rest =>
      let en := Byte.to_nat e in let dn := Byte.to_nat d in
      if (en <? 255) && (dn mod 128 <? 127) then
        option_map (mkQRaw en (128 <=? dn) (dn mod 128)) (qlines_parse rest)
      else None
  | _ => None
  end.

Definition rawof (y : bytes) (r : qraw) : Prop := qprefix_parse y = Some r.

(** The field section of [InstIdent.ex_qsec], encoded: Required Insert
    Count 0, Delta Base 0, then static indices 0, 1, 2, 3. *)
Definition ex_block : bytes := [x00; x00; xc0; xc1; xc2; xc3].
(** One HEADERS frame (type 0x01, length 6) carrying it. *)
Definition ex_h3_full : bytes := [x01; x06] ++ ex_block.

Definition ex_ev : qcev := CSection 0 0 ex_qsec.

Theorem h3x_live_corresp :
  exists c rb H A m,
    H3X 100 false (fun _ => false) H3Msg.p_h3 Qpack.q_impatient ex_sget 1
        1 [0] [0] [0] c rb [(0, c, ex_h3_full)] /\
    rb 0 = ex_h3_full /\
    HRun Qpack.q_impatient ex_sget 1 QpackH3.ex_t0 [ex_ev] c H A /\
    H3Wire.h3_front (fun _ => false) true (rb 0) = H3Wire.NOk m /\
    H3Wire.n_header m = ex_block /\
    ArrivalCorrespondence (secof_at rawof) A c 0 0 (H3Wire.n_header m) /\
    RequestAccepted (fun _ => false) H3Msg.p_h3 c 0 (rb 0).
Proof.
  destruct (QpackH3.qc_step Qpack.q_impatient ex_sget 1 (QpackH3.qc0 QpackH3.ex_t0) ex_ev) as [c|] eqn:S;
    [|vm_compute in S; discriminate S].
  pose proof (X0 100 false (fun _ => false) H3Msg.p_h3 Qpack.q_impatient ex_sget 1 QpackH3.ex_t0) as R1.
  pose proof (XFrame 100 false (fun _ => false) H3Msg.p_h3 Qpack.q_impatient ex_sget 1 _ _ _ _ _ _ _ 0 ex_h3_full true R1
                eq_refl ltac:(cbn; lia) ltac:(cbn; tauto)) as R2. cbn in R2.
  pose proof (XAll 100 false (fun _ => false) H3Msg.p_h3 Qpack.q_impatient ex_sget 1 _ _ _ _ _ _ _ 0 R2
                ltac:(cbn; tauto) ltac:(cbn; tauto)) as R3. cbn in R3.
  pose proof (XQpack 100 false (fun _ => false) H3Msg.p_h3 Qpack.q_impatient ex_sget 1 _ _ _ _ _ _ _ _ _ R3 S) as R4.
  set (rb := upd (fun _ => []) 0 ([] ++ ex_h3_full)).
  assert (Acc : RequestAccepted (fun _ => false) H3Msg.p_h3 c 0 (rb 0)).
  { vm_compute in S. injection S as <-. eexists. vm_compute. reflexivity. }
  assert (Ok : commit_ok false (fun _ => false) H3Msg.p_h3 c [0] rb 0) by (split; [left; reflexivity|exact Acc]).
  pose proof (XCommit 100 false (fun _ => false) H3Msg.p_h3 Qpack.q_impatient ex_sget 1 _ _ _ _ _ _ _ 0 R4
                ltac:(cbn; tauto) ltac:(cbn; tauto) Ok) as R5.
  pose proof (HS Qpack.q_impatient ex_sget 1 QpackH3.ex_t0 _ _ _ _ ex_ev c
                (H0 Qpack.q_impatient ex_sget 1 QpackH3.ex_t0) S) as Hr. cbn in Hr.
  exists c, rb, [QpackH3.ex_t0; QpackH3.ex_t0; qc_tbl c], [(0, QpackH3.ex_t0)], (H3Wire.mkH3Msg ex_block [] None).
  split; [exact R5|]. split; [reflexivity|]. split; [exact Hr|].
  split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [|exact Acc].
  vm_compute in S. injection S as <-.
  eexists _, ex_qsec, _. split; [vm_compute; reflexivity|]. split; [left; reflexivity|].
  eexists. split; [vm_compute; reflexivity|]. vm_compute. reflexivity.
Qed.
