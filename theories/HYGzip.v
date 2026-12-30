(** RFC 1951 stored final block, one octet of LEN, no optional
    gzip header fields. This sublanguage has a concrete transform. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Exec HFUri HFCoreCompletion HSSend HYSend.
Import ListNotations.
Definition plain := [x61;x62].
Definition hdr := [x00;x00;x00;x00;x00;x00;xff].
Definition raw := [x01;x02;x00;xfd;xff] ++ plain.
Definition file := [x1f;x8b;x08] ++ hdr ++ raw ++ [x6d;x48;x83;x9e;x02;x00;x00;x00].
Definition stored w tokens :=
  exists n inv d, w = [x01;n;x00;inv;xff] ++ d /\ bnat n = length d /\
    bnat n + bnat inv = 255 /\ tokens = map Literal d.
Definition valid d w := members (fun h => h = hdr) stored d w.
Theorem genuine : valid plain file.
Proof.
  apply Single. exists hdr,raw,(map Literal plain),x6d,x48,x83,x9e,x02,x00,x00,x00.
  split; [reflexivity|]. split; [exists x02,xfd,plain;repeat split|].
  split; [repeat constructor|]. split; [vm_compute;split;reflexivity|reflexivity].
Qed.
Theorem necessary d w : valid d w -> gzip_magic w.
Proof.
  intros V. inversion V as [a b M|a b c e M _];subst;
    destruct M as (h & r & t & i & j & k & l & m & n & o & p & _ & _ & _ & _ & ->);
    eexists;reflexivity.
Qed.
Definition encoded := mkXw (xw_m xw_ext) (xw_t xw_ext) (xw_fs xw_ext)
  (XChunk [([x31;x39],[],file)] [x30] [] []) file.
Lemma sends : RfcSends encoded.
Proof.
  destruct xw_ext_ok as (H & A & B & _).
  split; [exact H|]. split; [exact A|]. split;[exact B|]. vm_compute;repeat split.
Qed.
Theorem separation :
  (forall d, ~valid d (xw_body xw_ext)) /\
  RfcSends encoded /\ valid plain (xw_body encoded) /\
  ~startable (xw_bytes encoded) /\
  (forall y, Req p_tc (xw_bytes encoded ++ y) (rs_req encoded) y false).
Proof.
  split;[intros d H;exact (proj2 framing_only (necessary _ _ H))|].
  split;[exact sends|]. split;[exact genuine|]. split.
  - rewrite character. assert (R : spec strict (xw_bytes encoded) = OReject 501)
      by (vm_compute;reflexivity). rewrite R. intros (q & c & E);discriminate.
  - intros y. exact (rfc_sends_roundtrip _ _ sends).
Qed.
