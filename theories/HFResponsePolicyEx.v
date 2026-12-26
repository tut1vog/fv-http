(** Witnesses for conditional handling, byte ranges and status policy. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Conditional Range Origin
  HFUri HFContext HFStatus HFConditional HFProcessing HFPartial
  HFResponsePolicy HFResponsePolicyRange HFResponsePolicyStatus.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.

Example already_applied :
  schedule Should (ex_ctx true true) q_put (OAlready (mkResp 204 [] []))
    [Checked 200;Evaluated (VFail true);Stop].
Proof.
  assert (A : Admit (ex_ctx true true) q_put) by (apply admitb_spec; reflexivity).
  assert (P : Prec Should (ex_ctx true true) q_put S1 (VFail true))
    by (apply prec_should_iff; reflexivity).
  split.
  - apply AP_already; auto; [discriminate|apply framed_bare; reflexivity].
  - exists (VFail true). split; [exact P|]. split; [exact I|reflexivity].
Qed.
Definition missing := mkResp 404 [] note.
Definition early_ctx := origin_ctx 2020 404 (ex_rep true) false false missing [].
Example early_error :
  schedule Should early_ctx q_put (OPerform missing) [Checked 404;BareResult].
Proof.
  split; [apply AP_plain; [intros [_ [H _]]; discriminate|reflexivity]|reflexivity].
Qed.
Example failed_precondition :
  ~ schedule Should early_ctx q_put (OPerform missing) [Checked 404;Evaluated (VFail true);Stop].
Proof. intros [_ H]. discriminate. Qed.

Example position_over_64_bits :
  convert 18446744073709551615%N (B "18446744073709551616") =
    NeedsWider 18446744073709551616%N.
Proof. vm_compute. reflexivity. Qed.
Example positive_suffix_zero_length :
  SpecSat 0 (SSuffix 10) /\ forall i, ~ SelByte 0 (SSuffix 10) i.
Proof. unfold SpecSat,SelByte. split; [lia|intros i [H _]; lia]. Qed.
Definition bytes_only := Receiver (fun _ => False) (fun _ _ => False) (fun _ => False).
Example reversed :
  ~ valid_content bytes_only s_bytes (B "bytes 12-4/16").
Proof. intros [c [E V]]. vm_compute in E. discriminate. Qed.
Example unrecognized :
  on_content bytes_only 206 (B "rows") (B "rows 3-4/10") true false true False.
Proof. split; [exists (B "rows"), (B "3-4/10"); split; reflexivity|].
  split; [discriminate|intros; left; reflexivity]. Qed.
Example advice_only :
  read_reply [s_bytes] ok_abc [(0,abc)].
Proof. apply no_promise. reflexivity. Qed.

Example informational_choice :
  let info := mkResp 103 [] [] in
  let expected := fun _ : resp => false in
  report expected [info;ok_abc] [info;ok_abc] /\
  report expected [info;ok_abc] [ok_abc].
Proof.
  cbv zeta. split; [repeat constructor|].
  apply Ignore; [cbn; lia|discriminate|reflexivity|repeat constructor].
Qed.
Example unknown_status :
  handle (fun _ => false) 499 False 400 /\ handle (fun _ => false) 700 False 500.
Proof. split; [reflexivity|left; reflexivity]. Qed.
Example proxy_rejected lv f q r :
  f_kind f = KProxy -> status r = 421 -> ~ ErrorOk lv f q r.
Proof. intros F S H. exact (misdirected_not_proxy _ _ _ _ H S F). Qed.
