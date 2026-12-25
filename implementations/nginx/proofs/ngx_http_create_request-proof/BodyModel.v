(** * The end of the body as relations of the model (IV249)

    [KeptRun], [CopiedRun]: in one program, the call that ended the body
    returned, the places of [BodyEnd.reads] are then unchanged
    ([BodyEnd.Held]), and
    [ngx_http_set_keepalive] returned and is no [Handoff.Closes]
    ([Handoff.HandRun]).  [kept_model], [copied_model]: such a run is a
    [kept_ok], a [copied_ok] of [SpecBodyEnd]. *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_create_request_extract RunTo ReqMem InitRun CreateRun Cells KeepRun Handoff Walk BodyRun CopyRun BodyEnd.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd.
Import ListNotations.
Local Open Scope Z_scope.
Module SE := NginxFV.SpecBodyEnd.

(** From [m] on: [ngx_http_set_keepalive(r)] is called with what [h]
    records, and returns, not through [ngx_http_close_connection]. *)
Definition Hands (ge : genv) (create palloc pcalloc close : fundef) (A : Alloc ge create palloc pcalloc) (m : mem) (r : val) (h : SH.handoff) : Prop :=
  exists c rev l v m', KeepEntry ge (ready _ _ _ _ A) (own _ _ _ _ A) m r c rev (SH.hd_before h) (SH.hd_used h) /\
    execution ge (Internal f_ngx_http_set_keepalive) [r] m l v m' /\ ~ Closes ge close c l m' /\ NextEntry ge m' rev (SH.hd_next h) (SH.hd_init h).

Definition KeptRun (ge : genv) (x : SE.kept) : Prop :=
  exists create palloc pcalloc destroy freq rdev dtimer close (A : Alloc ge create palloc pcalloc) m0 r v m1 m2,
    Unit ge create palloc pcalloc destroy /\ Callees ge (ready _ _ _ _ A) (own _ _ _ _ A) freq rdev dtimer close /\ BodyFns ge (own _ _ _ _ A) dtimer /\
    BodyEntry (own _ _ _ _ A) m0 r (SE.kp_parsed x) (SE.kp_head x) (SE.kp_body x) /\
    returns ge (Internal f_ngx_http_discard_request_body) [r] m0 v m1 /\ Held ge r m1 m2 /\ Hands ge create palloc pcalloc close A m2 r (SE.kp_hand x).

Definition CopiedRun (ge : genv) (x : SE.copied) : Prop :=
  exists create palloc pcalloc destroy freq rdev dtimer close memcpy (A : Alloc ge create palloc pcalloc) m0 r buf m1 m2,
    Unit ge create palloc pcalloc destroy /\ Callees ge (ready _ _ _ _ A) (own _ _ _ _ A) freq rdev dtimer close /\ CopyFns ge (own _ _ _ _ A) memcpy /\
    CopyEntry ge create palloc pcalloc A m0 r buf (SE.cp_unread x) (SE.cp_extra x) /\ Forall (fun z => 0 <= z < 256) (SE.cp_unread x ++ SE.cp_extra x) /\
    returns ge (Internal f_ngx_http_copy_pipelined_header) [r; buf] m0 (Vlong Int64.zero) m1 /\ Held ge r m1 m2 /\ Hands ge create palloc pcalloc close A m2 r (SE.cp_hand x).

Theorem kept_model ge x : KeptRun ge x -> SE.kept_ok x.
Proof.
  intros (cr & pa & pc & de & fr & rd & ti & cl & A & m0 & r & v & m1 & m2 & U & Ce & Bf & En & R & Un & c & rev & l & v3 & m3 & Ke & X & N & Nx).
  split; [exact (body_handoff _ _ _ _ _ U A _ Bf _ _ _ _ _ _ _ _ _ _ _ _ En R Un Ke)|].
  apply (hand_model ge). exists cr, pa, pc, de, fr, rd, ti, cl, A, m2, r, c, rev, l, v3, m3. auto 10.
Qed.

(** What the entry of the body needs is part of the record: the body lies in
    the buffer. *)
Theorem kept_inside ge x : KeptRun ge x -> SE.kept_in x.
Proof.
  intros (cr & pa & pc & de & fr & rd & ti & cl & A & m0 & r & v & m1 & m2 & _ & _ & _ & En & _). pose proof (be_body _ _ _ _ _ _ En) as [_ [B _]].
  unfold SE.kept_in. lia.
Qed.

Theorem copied_model ge x : CopiedRun ge x -> SE.copied_ok x.
Proof.
  intros (cr & pa & pc & de & fr & rd & ti & cl & mc & A & m0 & r & buf & m1 & m2 & U & Ce & Cf & En & Hb & R & Un & c & rev & l & v3 & m3 & Ke & X & N & Nx).
  split; [exact (copy_handoff _ _ _ _ _ U A _ Cf _ _ _ _ _ _ _ _ _ _ _ En Hb R Un Ke)|].
  apply (hand_model ge). exists cr, pa, pc, de, fr, rd, ti, cl, A, m2, r, c, rev, l, v3, m3. auto 10.
Qed.
