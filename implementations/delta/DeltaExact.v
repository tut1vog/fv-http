From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Mono Sound Prefix SpRun Exec Response H1Ser RSer Ambiguity HFExact HFOctets.
Import ListNotations.

Theorem req_text_exact p x q y c q' y' c' : Req strict x q y c -> Req p x q' y' c' -> req_trailers q = [] -> q' = q /\ y' = y.
Proof.
  intros A B T. destruct (req_unique _ _ _ _ _ _ _ _ _ A B) as ((M & Tg & V & _ & Bo & Tr) & <-). split; [|reflexivity].
  assert (F : req_fields q' = req_fields q) by (inversion A; inversion B; subst; cbn [req_fields]; eapply head_exact; eassumption).
  rewrite T in Tr. apply sim_nil in Tr. destruct q, q'; cbn in *; congruence.
Qed.

Theorem rsp_text_exact rp eof m x r y c r' y' c' : Resp rstrict eof m x r y c -> Resp rp eof m x r' y' c' -> rsp_trailers r = [] -> r' = r /\ y' = y.
Proof.
  intros A B T. destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ A B) as ((V & S & Rs & _ & Bo & Tr) & <-). split; [|reflexivity].
  assert (F : rsp_fields r' = rsp_fields r).
  { inversion A as [? ? ? ? ? ? ? ? ? ? ? ? HA]; inversion B as [? ? ? ? ? ? ? ? ? ? ? ? HB]; subst; cbn [rsp_fields].
    inversion HA as [? l1 z ? ? ? ? ? E L1 F1]; inversion HB as [? l2 z2 ? ? ? ? ? E2 L2 F2]; subst. cbn [rp_base rstrict] in *.
    pose proof (pline_mono _ _ (profile_le_strict (rp_base rp)) _ _ _ _ E) as E'. rewrite E' in E2. injection E2 as _ <-. exact (proj1 (fields_exact _ _ _ _ _ _ F1 _ _ _ F2)). }
  rewrite T in Tr. apply sim_nil in Tr. destruct r, r'; cbn in *; congruence.
Qed.
