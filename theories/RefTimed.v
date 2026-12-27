From Stdlib Require Import Strings.String List Bool Arith.
From FvHttp Require Import Conditional Cache HFGenerate RefCalendar RefJoint RefLife RefAdequacy.
Import ListNotations.

Definition timestamp (d : option civil) : renderer :=
  Build_renderer (dated d) (dated_wire d) (dated_octets d) (dated_close d)
    (dated_status d) (dated_noop d)
    (fun r => conj (dated_other d r s_content_length ltac:(discriminate)) (dated_other d r s_transfer_encoding ltac:(discriminate))).
Definition run_server d := drive_with (timestamp d).

Theorem timed_execution d k a e o x p w n : Duplex k a e o (Await x p) ->
  run_server d e x p = Output w n -> Duplex k a e o (Writing w n).
Proof. intros H D. exact (EmitWith (timestamp d) _ _ _ _ _ _ _ _ H D). Qed.
Theorem timed_end d e x p : run_server d e x p = Pull -> e = EOpen.
Proof. intros H. apply (no_wait_after_end e x p). now apply (pull_independent (timestamp d)). Qed.
Theorem timed_progress d m t h b z e : domain m t h b ->
  let r := echo false (echo_body (fixed m t h b)) in
  run_server d e (ser (fixed m t h b) ++ z) None =
    Output (dated_wire d r (rser r)) (Again z None) /\
  OriginDate Should (date_clock d) 200 (rsp_fields (dated d r)).
Proof.
  intros D r. pose proof (ordinary_policy _ _ _ _ D) as A. split.
  - destruct D as (O & C & H & T & U & M).
    unfold run_server,drive_with,server,server_says. rewrite (persistent_read _ _ O C eq_refl).
    unfold dispatch,reply,connection_close,connect_payload. rewrite A.
    cbn [fixed req_method req_target]. rewrite C,H,T. reflexivity.
  - exact (dated_origin d r eq_refl).
Qed.

Theorem final_date d q cl r w k : reply q cl = (r,w,k) ->
  OriginDate Should (date_clock d) (rsp_status r) (rsp_fields (dated d r)).
Proof.
  intros D. apply dated_origin. unfold reply in D.
  destruct (policy q) as [f|]; [injection D as <- _ _; destruct f,cl; reflexivity|].
  destruct (bytes_eqb (req_method q) s_CONNECT), (can_upgrade q), (bytes_eqb (req_method q) s_HEAD), (bytes_eqb (req_target q) (String.list_byte_of_string "/chunk") && (1 <=? snd (req_version q))) in D;
    injection D as <- _ _; destruct cl; try reflexivity; destruct (says_close (req_fields q)); reflexivity.
Qed.
