(** One in-flight GET. The origin has a clock, knows the error type,
    and uses HFAgent's one-byte representation of a temporary error. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound
 Response RRole H1Ser RSer Conditional Origin HFUri HFContext HFOctets
 HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq
 HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXPairEx
 HFGenerate HFMedia HFStatus HFAgent HFRequestFields.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Definition instant := mkCivil 2026 12 30 0 0 0.
Definition now := Clock instant instant.
Definition format := mkMedia (B "application") (B "octet-stream") [].
Definition agent := Product (B "fv") None.
Definition query := mkRequest (B "GET") (B "/a") (1,1)
  [(B "Host",B "a"); (B "User-Agent",B "fv")] [] [].
Definition base_fields := [(B "Connection",B "close"); (B "Content-Length",B "1")].
Definition timeout := mkResponse (1,1) 408 (B "Request Timeout")
  (ctype_field (Some format) ++ base_fields ++ [(s_Date,B "Wed, 30 Dec 2026 00:00:00 GMT")]) (exp_body true) [].
Definition text := lines [B "HTTP/1.1 408 Request Timeout"; B "Content-Type: application/octet-stream"; B "Connection: close"; B "Content-Length: 1"; B "Date: Wed, 30 Dec 2026 00:00:00 GMT"; []] ++ [x74].
Definition packet := mkRinst 0 0 timeout text 0.
Definition fields_ok lv clk known silent q r :=
  OriginDate lv clk (rsp_status r) (rsp_fields r) /\
  CtypeSent lv std_ci known True (rsp_fields r) /\
  UserAgentOk lv silent (fun _ => False) (fun p => p = agent) q /\
  Explains exp_reads lv true q (to_resp r).
Lemma revised_fields : fields_ok Should now (Some format) false query timeout.
Proof.
  split.
  - replace (rsp_fields timeout) with (stamp now 408 (ctype_field (Some format) ++ base_fields)) by (vm_compute; reflexivity). apply stamp_ok; [split; [vm_compute; reflexivity|apply Nat.le_refl]|reflexivity].
  - split.
    + apply (ctype_sent std_ci (Some format) True
        (base_fields ++ [(s_Date,B "Wed, 30 Dec 2026 00:00:00 GMT")])); [reflexivity|].
      intros m [= <-]. split; [apply matchb_spec; reflexivity|].
      split; [apply matchb_spec; reflexivity|constructor].
    + split.
      * split; [right|intros _ _; discriminate]. exists (B "fv"), [agent].
        split; [reflexivity|]. split.
        -- apply (software_written (B "fv") None []). constructor; [|constructor].
           split; [apply matchb_spec; reflexivity|exact I].
        -- split; [constructor; [auto|constructor]|]. intros _. repeat constructor.
      * exact (explains_nonempty Should true query 408 (rsp_fields timeout)).
Qed.

Lemma timeout_text : RspOctets rstrict (B "GET") text timeout CClose.
Proof.
  pose proof (resp_exec_sound rstrict false 300 (B "GET") text timeout [] CClose
    ltac:(vm_compute; reflexivity)) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W).
  rewrite app_nil_r in E. subst u. exact W.
Qed.
