(** * SD104, SD107 (file SDTransInst): the translation interface against the existing models

    [trans_inj_of_id]: [SDTrans.TransInj] is [CompSpec.IdPreserving] of
    [src] on the identities of the output writes, when distinct writes
    have distinct identities; [CrossId.h2_downgrade_id] and
    [CrossId.h3x_downgrade_id] are of that form for the downgrading
    front end.

    [h2_headers_not_unit_local]: the decoded header fields of an HTTP/2
    stream are not a function of the stream's own frames
    ([SDTrans.UnitLocal] fails), from [SDObsH23.h2_header_nonlocal]: a
    translation's header contract must take the connection's HPACK state
    as input ([SDTrans.SharedCtx]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec CompSpec H2Chain SDGeneric SDGenericH2 SDObsH23 SDTrans.
From FvHttp Require H2Wire Hpack.
Import ListNotations.

Theorem trans_inj_of_id {UB} (B : hop UB) (src : nat -> option nat) :
  (forall w w', In w (hw B) -> In w' (hw B) -> w_id _ w = w_id _ w' -> w = w') ->
  IdPreserving (fun j => exists w, In w (hw B) /\ w_id _ w = j) src -> TransInj B src.
Proof.
  intros D Ip w w' i Iw Iw' Ew Ew'. apply D; [exact Iw|exact Iw'|].
  apply Ip; [exists w; auto|exists w'; auto|congruence].
Qed.

Theorem h2_headers_not_unit_local :
  ~ (forall fr1 fr2 : frs,
       filter (fun e => Nat.eqb (H2Wire.f_sid (fst e)) 3) fr1 = filter (fun e => Nat.eqb (H2Wire.f_sid (fst e)) 3) fr2 ->
       option_map (fun I => i_fs (I 3)) (inp (in0 Hpack.p_std) (ngx_step Hpack.p_std) snd fr1 2) =
       option_map (fun I => i_fs (I 3)) (inp (in0 Hpack.p_std) (ngx_step Hpack.p_std) snd fr2 2)).
Proof.
  intros H. destruct h2_header_nonlocal as (F & E1 & E2). specialize (H _ _ F). rewrite E1, E2 in H. discriminate H.
Qed.
