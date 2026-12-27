(** This endpoint exposes no clock to the HTTP/2 core. Date generation
    is checked on the regular fields of the emitted response. *)
From Stdlib Require Import List.
From FvHttp Require Import HFContext HFGenerate H2Msg H2Enc H2Resp RefH2 RefH2Proof.
Import ListNotations.

Theorem h2_no_clock i q w : h2_reply (i,q) = Some w ->
  let '(st,b) := h2_result q in
  exists r n, accept_resp mp_strictest (q_method q) [st_ st] (h2_data b) [] = Some r /\
    status_code (p_status r) = Some n /\ OriginDate Should NoClock n (p_fields r).
Proof.
  intros H. pose proof (reply_checked _ _ H) as A.
  unfold answered in A. destruct (h2_result q) as [st b]. destruct A as [_ [[r E] _]].
  exists r. assert (G : project_resp [st_ st] (h2_data b) [] =
    match status_code st with
    | Some n => Some (n,mkH2Resp st [] (List.concat (h2_data b)) [])
    | None => None end) by reflexivity.
  pose proof E as F. unfold accept_resp in F. rewrite G in F.
  destruct (status_code st) as [n|] eqn:N; [|discriminate].
  destruct (andb _ _) in F; [|discriminate]. injection F as <-.
  exists n. split; [exact E|]. split; [exact N|]. exact (stamp_ok NoClock n [] I eq_refl).
Qed.
