(** * PS-IV-E (PS141–PS150): the HTTP/2+ claims K13–K15

    Protocol Security branch, phase PS-IV-E ([docs/ps-v15.md]).  This
    phase evaluates existing evidence; it adds only the two logical
    bridges the evaluation needs.

    - PS-F33 [h3_h1_nonempty]: the HTTP/3 to HTTP/1.1 translation
      guarantee of [PSTrans.h3_h1_guar] has a non-empty domain.  It is
      proved on its own HTTP/3 input ([PSCross.h3_get_ok]); the inclusion
      [PSCross.h3_sub_h2] goes the wrong way for this.
    - PS143 [frames_not_content]: frame-level agreement does not give
      content agreement by itself.  With the same frames, the same
      single-stream message and the same message profile, two field-section
      decoders give two accepted requests with different common
      observations.  [PSFrame.h2_full_coagree] needs the decoder fixed;
      that premise is not implied by the frame layer.

    No axioms, no funext. *)

From Stdlib Require Import List.
From FvHttp Require Import Bytes Spec SpRun H2Msg.
From FvHttp Require H2Trans H2Wire PSCross PSFrame PSTrans.
Import ListNotations.

(** ** PS-F33 *)

Theorem h3_h1_nonempty b :
  exists q r, PSCross.h3_read p_strict (fl_get, [], []) = Some q /\ PSTrans.FwdW H2Trans.t_base q /\
    PSTrans.rd_h1 b (H2Trans.serialize H2Trans.t_base q) = Some (r, []) /\
    PSTrans.RelH2 H2Trans.t_base q r.
Proof.
  destruct (PSCross.h3_read p_strict (fl_get, [], [])) as [q|] eqn:E; [|vm_compute in E; discriminate].
  assert (D : PSTrans.FwdW H2Trans.t_base q) by (vm_compute in E; injection E as <-; vm_compute; reflexivity).
  destruct (PSTrans.rd_h1_spec b H2Trans.t_base q [] eq_refl (proj1 (andb_prop _ _ D))) as (r & Er & S).
  rewrite app_nil_r in Er. exists q, r. auto.
Qed.

(** ** PS143 *)

Definition dec_sp : bytes -> option (list field) := fun _ => Some fl_sp_path.

Theorem frames_not_content :
  let prm := (H2Wire.no_limit, false, p_loose) in
  let i := (1, H2Wire.demo_get) in
  exists q1 q2, PSFrame.h2_stream_read (H2Wire.no_limit, false) i <> None /\
    PSFrame.h2_full PSFrame.dec_get prm i = Some q1 /\ PSFrame.h2_full dec_sp prm i = Some q2 /\
    PSCross.cobs_h2 q1 <> PSCross.cobs_h2 q2.
Proof.
  cbv zeta.
  destruct (PSFrame.h2_full PSFrame.dec_get (H2Wire.no_limit, false, p_loose) (1, H2Wire.demo_get)) as [q1|] eqn:E1;
    [|vm_compute in E1; discriminate].
  destruct (PSFrame.h2_full dec_sp (H2Wire.no_limit, false, p_loose) (1, H2Wire.demo_get)) as [q2|] eqn:E2;
    [|vm_compute in E2; discriminate].
  exists q1, q2. split; [vm_compute; discriminate|]. split; [reflexivity|]. split; [reflexivity|].
  vm_compute in E1, E2. injection E1 as <-. injection E2 as <-. vm_compute. discriminate.
Qed.
