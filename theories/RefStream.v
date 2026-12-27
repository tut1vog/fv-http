(** Prefixes exposed to a streaming application are provisional until
    completion. In particular, a later transport failure is still reported. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Abnf RefCore HFDecode HFGiven.
Import ListNotations.

Definition available k fs (x : bytes) :=
  match k with
  | KChunks => Some (decoded x)
  | KCount =>
    let es := cl_elems (field_values s_content_length fs) in
    let n := decimal_value (hd [] es) in
    if negb (is_nil_list es) &&
       forallb (fun v => matchb content_length v && (decimal_value v =? n)) es
    then Some (firstn n x) else None
  | KClosing => Some x
  | _ => None
  end.
Lemma available_ok k fs x d : available k fs x = Some d -> Gives k fs x d.
Proof.
  destruct k; cbn [available Gives]; try discriminate.
  - intros [= <-]. apply decoding_ok.
  - remember (cl_elems _) as es eqn:E. destruct (_ && _) eqn:T; try discriminate.
    intros [= <-]. split; [eexists; symmetry; apply firstn_skipn|].
    exists (decimal_value (hd [] es)). split; [|apply firstn_le_length].
    unfold Announces. rewrite <- E. apply andb_true_iff in T as [N V].
    split; [intros ->; discriminate|]. rewrite forallb_forall in V.
    split; apply Forall_forall; intros a A; specialize (V a A);
      apply andb_true_iff in V as [M D]; [apply matchb_spec|apply Nat.eqb_eq]; assumption.
  - intros [= <-]. exists []. now rewrite app_nil_r.
Qed.

Definition partial_q x :=
  match head_loop lenient_req (S (length x)) x with
  | Ok ((m,t,(1,v)),fs) z =>
    if target_ok lenient_req m t && host_ok v fs && conn_noctl fs then
      match framing_exec lenient_req v fs z with
      | Ok _ _ => available (req_kind m fs) fs z
      | _ => None end
    else None
  | _ => None end.
Definition partial_r m x :=
  match rhead_exec rlenient (S (length x)) x with
  | Ok ((1,v),st,_,fs) z =>
    match framing_exec (rp_base rlenient) v fs z with
    | Ok _ _ => available (rsp_kind m st fs) fs z
    | _ => None end
  | _ => None end.

Lemma q_part x d : partial_q x = Some d -> exists h, ReqPart x h d.
Proof.
  unfold partial_q. destruct (head_loop _ _ _) as [[[[m t] [a v]] fs] z| | |] eqn:A; try discriminate.
  destruct a as [|[|a]]; try discriminate. destruct (_ && _) eqn:T; try discriminate.
  destruct (framing_exec _ _ _ _) as [[[b tr] f] r| | |] eqn:F; try discriminate.
  intros U. apply head_loop_sound in A. apply framing_exec_sound in F as (_ & _ & _ & K).
  rewrite !andb_true_iff in T. destruct T as [[L M] N].
  exists (m,t,v,fs),z,f. repeat split; try assumption. now apply available_ok.
Qed.
Lemma r_part m x d : partial_r m x = Some d -> exists h, RspPart m x h d.
Proof.
  unfold partial_r. destruct (rhead_exec _ _ _) as [[[[[a v] st] rs] fs] z| | |] eqn:A; try discriminate.
  destruct a as [|[|a]]; try discriminate.
  destruct (framing_exec _ _ _ _) as [[[b tr] f] r| | |] eqn:F; try discriminate.
  intros U. apply rhead_exec_sound in A. apply framing_exec_sound in F as (_ & _ & _ & K).
  exists (v,st,rs,fs),z. split; [exact A|]. split; [unfold RspFramed; eauto 6|now apply available_ok].
Qed.

Theorem q_stream x d y q z c : partial_q x = Some d ->
  Req lenient_req (x ++ y) q z c -> Starts d (req_body q).
Proof.
  intros A R. destruct (q_part _ _ A) as ([[[m t] v] fs] & P).
  destruct (req_part_final _ _ _ _ _ _ _ _ _ _ P R) as (_ & _ & _ & _ & S). exact S.
Qed.
Theorem r_stream eof m x d y r z k : partial_r m x = Some d ->
  Resp rlenient eof m (x ++ y) r z k -> Starts d (rsp_body r).
Proof.
  intros A R. destruct (r_part _ _ _ A) as ([[[v st] rs] fs] & P).
  destruct (rsp_part_final _ _ _ _ _ _ _ _ _ _ _ _ P R) as (_ & _ & _ & _ & S). exact S.
Qed.
