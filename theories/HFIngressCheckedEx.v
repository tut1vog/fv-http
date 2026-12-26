From Stdlib Require Import List.
From FvHttp Require Import Bytes Spec Response HFContext HFServerRead HFRequestFields
 HFIngressRun HFIngressDecisionEx HFIngressReview HFIngressReviewEx HFIngressChecked.
Import ListNotations.

Example chosen_grammar :
  detect lenient_req missing = true /\ detect strict missing = false.
Proof. vm_compute. split; reflexivity. Qed.

Example first_refusal declines by_head a :
  first_action declines no_limits Should None false by_head EFin missing a ->
  exists m, a = Verdict (SRefuse (Some 400)) m.
Proof. apply mandatory. exact (proj1 chosen_grammar). Qed.

Example respond_before_wait declines by_head m :
  first_action declines no_limits Should None false by_head EOpen lines
    (Respond message Continue) /\
  ~ first_action declines no_limits Should None false by_head EOpen lines
    (Verdict SWait m).
Proof.
  split; [|eapply no_delay; exact owing].
  split; [reflexivity|]. split; [exact owing|apply act_now].
Qed.
