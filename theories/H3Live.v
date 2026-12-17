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
    abstract witness (AbstractLive).

    Both use the four-entry static table [InstIdent.ex_sget], not the
    RFC's (review S01).  [h3x_live_rfc] (RFCReferenceLive) is the same
    witness against the RFC 9204 Appendix A table [QpackStatic.rfc_sget]:
    :method GET (17), :scheme https (23), :authority with the literal
    value "a" by name reference (0), :path / (1).  [h3x_error_rfc] is the
    decoding-error counterpart (review S03): a stream whose HEADERS bytes
    parse to a section with a dynamic reference that no table can
    satisfy (Required Insert Count 0, relative index 0), registered and
    in correspondence with those bytes; it decodes to [QdErr] and is
    never committed. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Qpack QpackH3 InstQpack InstIdent QpackStatic.
From FvHttp Require H3Msg H3Wire H2Msg.
Import ListNotations.

(** Field lines, single-byte integers: an Indexed Field Line (RFC 9204
    §4.5.2, pattern 1 T index) or a Literal Field Line with Name
    Reference (§4.5.4, pattern 01 N T index, then a value that is not
    Huffman-coded, H = 0).  [fuel] bounds the number of lines. *)
Fixpoint qlines_parse_f (fuel : nat) (y : bytes) : option (list qfline) :=
  match fuel, y with
  | _, [] => Some []
  | 0, _ :: _ => None
  | S fuel', b :: y' =>
      let n := Byte.to_nat b in
      let rest l y'' := option_map (cons l) (qlines_parse_f fuel' y'') in
      if (192 <=? n) && (n - 192 <? 63) then rest (FStatic (n - 192) None) y'
      else if (128 <=? n) && (n - 128 <? 63) then rest (FDynamic false (n - 128) None) y'
      else if (64 <=? n) && (n - 64 <? 32) && (Nat.modulo (n - 64) 16 <? 15) then
        let t := 16 <=? (n - 64) in let i := Nat.modulo (n - 64) 16 in
        match y' with
        | lb :: y'' =>
            let len := Byte.to_nat lb in
            if (len <? 127) && (len <=? length y'') then
              let v := firstn len y'' in
              rest (if t then FStatic i (Some v) else FDynamic false i (Some v)) (skipn len y'')
            else None
        | [] => None
        end
      else None
  end.

Definition qlines_parse (y : bytes) : option (list qfline) := qlines_parse_f (length y) y.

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

(** ** Against the RFC 9204 static table *)
Definition rfc_qsec : qsec :=
  mkQSec 0 0 [FStatic 17 None; FStatic 23 None; FStatic 0 (Some [x61]); FStatic 1 None].
(** Required Insert Count 0, Delta Base 0; 0xd1 = indexed static 17,
    0xd7 = indexed static 23, 0x50 0x01 'a' = literal with static name
    reference 0, value "a"; 0xc1 = indexed static 1. *)
Definition rfc_block : bytes := [x00; x00; xd1; xd7; x50; x01; x61; xc1].
Definition rfc_h3 : bytes := [x01; x08] ++ rfc_block.
Definition rfc_ev : qcev := CSection 0 0 rfc_qsec.

Theorem h3x_live_rfc :
  exists c rb H A m q,
    H3X 100 false (fun _ => false) H3Msg.p_h3 Qpack.q_impatient rfc_sget 1
        1 [0] [0] [0] c rb [(0, c, rfc_h3)] /\
    rb 0 = rfc_h3 /\
    HRun Qpack.q_impatient rfc_sget 1 QpackH3.ex_t0 [rfc_ev] c H A /\
    H3Wire.h3_front (fun _ => false) true (rb 0) = H3Wire.NOk m /\
    H3Wire.n_header m = rfc_block /\
    ArrivalCorrespondence (secof_at rawof) A c 0 0 (H3Wire.n_header m) /\
    H3Msg.h3_outcome_q (fun _ => false) (dq_conn 0 c) H3Msg.p_h3 true (rb 0) = H3Msg.OAccept q /\
    q = H2Msg.mkH2Req [x47; x45; x54] H3Msg.https_scheme (Some [x61]) [x2f] [] [] [].
Proof.
  destruct (QpackH3.qc_step Qpack.q_impatient rfc_sget 1 (QpackH3.qc0 QpackH3.ex_t0) rfc_ev) as [c|] eqn:S;
    [|vm_compute in S; discriminate S].
  pose proof (X0 100 false (fun _ => false) H3Msg.p_h3 Qpack.q_impatient rfc_sget 1 QpackH3.ex_t0) as R1.
  pose proof (XFrame 100 false (fun _ => false) H3Msg.p_h3 Qpack.q_impatient rfc_sget 1 _ _ _ _ _ _ _ 0 rfc_h3 true R1
                eq_refl ltac:(cbn; lia) ltac:(cbn; tauto)) as R2. cbn in R2.
  pose proof (XAll 100 false (fun _ => false) H3Msg.p_h3 Qpack.q_impatient rfc_sget 1 _ _ _ _ _ _ _ 0 R2
                ltac:(cbn; tauto) ltac:(cbn; tauto)) as R3. cbn in R3.
  pose proof (XQpack 100 false (fun _ => false) H3Msg.p_h3 Qpack.q_impatient rfc_sget 1 _ _ _ _ _ _ _ _ _ R3 S) as R4.
  set (rb := upd (fun _ => []) 0 ([] ++ rfc_h3)).
  assert (Out : H3Msg.h3_outcome_q (fun _ => false) (dq_conn 0 c) H3Msg.p_h3 true (rb 0) =
                H3Msg.OAccept (H2Msg.mkH2Req [x47; x45; x54] H3Msg.https_scheme (Some [x61]) [x2f] [] [] [])).
  { vm_compute in S. injection S as <-. vm_compute. reflexivity. }
  assert (Ok : commit_ok false (fun _ => false) H3Msg.p_h3 c [0] rb 0)
    by (split; [left; reflexivity|eexists; exact Out]).
  pose proof (XCommit 100 false (fun _ => false) H3Msg.p_h3 Qpack.q_impatient rfc_sget 1 _ _ _ _ _ _ _ 0 R4
                ltac:(cbn; tauto) ltac:(cbn; tauto) Ok) as R5.
  pose proof (HS Qpack.q_impatient rfc_sget 1 QpackH3.ex_t0 _ _ _ _ rfc_ev c
                (H0 Qpack.q_impatient rfc_sget 1 QpackH3.ex_t0) S) as Hr. cbn in Hr.
  exists c, rb, [QpackH3.ex_t0; QpackH3.ex_t0; qc_tbl c], [(0, QpackH3.ex_t0)], (H3Wire.mkH3Msg rfc_block [] None), (H2Msg.mkH2Req [x47; x45; x54] H3Msg.https_scheme (Some [x61]) [x2f] [] [] []).
  split; [exact R5|]. split; [reflexivity|]. split; [exact Hr|].
  split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [|split; [exact Out|reflexivity]].
  vm_compute in S. injection S as <-.
  eexists _, rfc_qsec, _. split; [vm_compute; reflexivity|]. split; [left; reflexivity|].
  eexists. split; [vm_compute; reflexivity|]. vm_compute. reflexivity.
Qed.

(** ** A decoding error, with its bytes *)
Definition err_qsec : qsec := mkQSec 0 0 [FDynamic false 0 None].
(** Required Insert Count 0, Delta Base 0, 0x80 = indexed dynamic,
    relative index 0: with Base 0 it names no entry (RFC 9204 §3.2.5). *)
Definition err_block : bytes := [x00; x00; x80].
Definition err_h3 : bytes := [x01; x03] ++ err_block.
Definition err_ev : qcev := CSection 4 0 err_qsec.

Theorem h3x_error_rfc early :
  exists c rb H A m,
    H3X 100 early (fun _ => false) H3Msg.p_h3 Qpack.q_impatient rfc_sget 1 2 [4] [4] [] c rb [] /\
    rb 4 = err_h3 /\ In 4 (h3_opened 2) /\
    HRun Qpack.q_impatient rfc_sget 1 QpackH3.ex_t0 [err_ev] c H A /\
    H3Wire.h3_front (fun _ => false) true (rb 4) = H3Wire.NOk m /\
    H3Wire.n_header m = err_block /\
    ArrivalCorrespondence (secof_at rawof) A c 4 0 (H3Wire.n_header m) /\
    dq_conn 4 c 0 (H3Wire.n_header m) = H3Msg.QdErr /\
    forall n sk dr cm c' rb' log,
      H3X 100 early (fun _ => false) H3Msg.p_h3 Qpack.q_impatient rfc_sget 1 n sk dr cm c' rb' log ->
      c' = c -> ~ In 4 cm.
Proof.
  destruct (QpackH3.qc_step Qpack.q_impatient rfc_sget 1 (QpackH3.qc0 QpackH3.ex_t0) err_ev) as [c|] eqn:S;
    [|vm_compute in S; discriminate S].
  pose proof (X0 100 early (fun _ => false) H3Msg.p_h3 Qpack.q_impatient rfc_sget 1 QpackH3.ex_t0) as R1.
  pose proof (XQpack 100 early (fun _ => false) H3Msg.p_h3 Qpack.q_impatient rfc_sget 1 _ _ _ _ _ _ _ _ _ R1 S) as R2.
  pose proof (XFrame 100 early (fun _ => false) H3Msg.p_h3 Qpack.q_impatient rfc_sget 1 _ _ _ _ _ _ _ 4 err_h3 true R2
                eq_refl ltac:(cbn; lia) ltac:(cbn; tauto)) as R3. cbn in R3.
  pose proof (XAll 100 early (fun _ => false) H3Msg.p_h3 Qpack.q_impatient rfc_sget 1 _ _ _ _ _ _ _ 4 R3
                ltac:(cbn; tauto) ltac:(cbn; tauto)) as R4. cbn in R4.
  pose proof (HS Qpack.q_impatient rfc_sget 1 QpackH3.ex_t0 _ _ _ _ err_ev c
                (H0 Qpack.q_impatient rfc_sget 1 QpackH3.ex_t0) S) as Hr. cbn in Hr.
  assert (E : dq_conn 4 c 0 err_block = H3Msg.QdErr) by (vm_compute in S; injection S as <-; vm_compute; reflexivity).
  exists c, (upd (fun _ => []) 4 ([] ++ err_h3)), [QpackH3.ex_t0; QpackH3.ex_t0; qc_tbl c], [(0, QpackH3.ex_t0)],
    (H3Wire.mkH3Msg err_block [] None).
  split; [exact R4|]. split; [reflexivity|]. split; [cbn; tauto|]. split; [exact Hr|].
  split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [|split; [exact E|]].
  - vm_compute in S. injection S as <-.
    eexists _, err_qsec, _. split; [vm_compute; reflexivity|]. split; [left; reflexivity|].
    eexists. split; [vm_compute; reflexivity|]. vm_compute. reflexivity.
  - intros n sk dr cm c' rb' log R ->.
    exact (h3x_decode_error_never_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ 4 err_block R E).
Qed.
