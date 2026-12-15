(** * Main results of M1.

    - [spec_sound]: for every profile [p] and input [x], the executable
      outcome [spec p x] is allowed by the RFC-level relation [Allowed].
    - [spec_prefix_accept], [spec_prefix_reject] (in Prefix.v): verdicts are
      stable under more input.
    - [spec_complete]: every request [Req p] relates is accepted by [p]'s
      parser with the same boundary, up to SP runs in field values. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete Prefix Wait Dead Early.
Import ListNotations.

Definition good_status (s : nat) : Prop := s = 400 \/ s = 501 \/ s = 505.

Lemma res_map_err {A B} (f : A -> B) r s : res_map f r = Err s -> r = Err s.
Proof. destruct r; simpl; congruence. Qed.

Ltac status_crush IH :=
  repeat match goal with
  | H : Err _ = Err _ |- _ => inversion H; subst; clear H
  | H : Ok _ _ = Err _ |- _ => discriminate H
  | H : More = Err _ |- _ => discriminate H
  | H : OutOfFuel = Err _ |- _ => discriminate H
  | H : res_map _ _ = Err _ |- _ => apply res_map_err in H
  | H : (if ?b then _ else _) = Err _ |- _ => destruct b
  | H : (match ?t with _ => _ end) = Err _ |- _ => destruct t eqn:?
  end; eauto.

Section Status.
  Variable p : Profile.

  Lemma fields_loop_status pos n :
    forall cur first x s, fields_loop p pos n cur first x = Err s -> s = 400.
  Proof.
    induction n as [|n IH]; intros cur first x s H; cbn [fields_loop] in H; [discriminate|].
    status_crush IH.
  Qed.

  Lemma head_loop_status n : forall x s, head_loop p n x = Err s -> s = 400.
  Proof.
    induction n as [|n IH]; intros x s H; cbn [head_loop] in H; [discriminate|].
    status_crush IH; eapply fields_loop_status; eauto.
  Qed.

  Lemma chunk_loop_status n : forall x s, chunk_loop p n x = Err s -> s = 400.
  Proof.
    induction n as [|n IH]; intros x s H; cbn [chunk_loop] in H; [discriminate|].
    status_crush IH; eapply fields_loop_status; eauto.
  Qed.

  Lemma early_status n x s : early p n x = Some s -> s = 400 \/ s = 505.
  Proof.
    unfold early. destruct (head_pre p n x) as [[[[m t] [maj minor]] fs]|]; [|discriminate].
    destruct (negb (maj =? 1)); [intros H; injection H as <-; auto|].
    destruct (_ || _ || _); [intros H; injection H as <-; auto|discriminate].
  Qed.

  Lemma exec_fuel_status n x s : exec_fuel p n x = Err s -> good_status s.
  Proof.
    unfold exec_fuel. destruct (early p n x) as [s0|] eqn:Ee.
    { intros H. injection H as <-. unfold good_status. destruct (early_status _ _ _ Ee); auto. }
    unfold exec_core, req_body_exec, body_exec, framing_exec, good_status. intros H.
    status_crush IH;
      try (left; eapply head_loop_status; eassumption);
      try (left; eapply chunk_loop_status; eassumption).
  Qed.

  Lemma req_body_no_te_status n m minor fs x s :
    field_values s_transfer_encoding fs = [] -> req_body_exec p n m minor fs x = Err s -> s = 400.
  Proof.
    intros Hte. unfold req_body_exec, body_exec, framing_exec. cbv zeta. rewrite Hte.
    intros H. status_crush IH.
  Qed.

  Lemma req_body_te_not_final_status n m minor fs x s :
    TeNotFinal fs -> req_body_exec p n m minor fs x = Err s -> s = 400.
  Proof.
    intros [Hne Hl]. unfold req_body_exec, body_exec, framing_exec. cbv zeta.
    destruct (field_values s_transfer_encoding fs) as [|e te]; [congruence|].
    assert (B : bytes_eqb (last (map coding_name (list_elems (e :: te))) []) s_chunked = false).
    { apply not_true_iff_false. intros E. apply bytes_eqb_eq in E. contradiction. }
    rewrite B. cbn [negb]. intros H.
    repeat match goal with H : (if ?b then _ else _) = _ |- _ => destruct b end; congruence.
  Qed.

  Ltac err_cases :=
    repeat match goal with
    | H : (if ?b then _ else _) = Err _ |- _ => destruct b eqn:?
    | H : Err _ = Err _ |- _ => inversion H; subst; clear H
    | H : Ok _ _ = Err _ |- _ => discriminate H
    | H : More = Err _ |- _ => discriminate H
    | H : res_map _ _ = Err _ |- _ => apply res_map_err in H
    end.

  Definition coding_501 (fs : list field) : Prop :=
    field_values s_transfer_encoding fs <> [] /\
    last (map coding_name (list_elems (field_values s_transfer_encoding fs))) [] = s_chunked /\
    map coding_name (list_elems (field_values s_transfer_encoding fs)) <> [s_chunked].

  Lemma coding_501_of fs e te :
    field_values s_transfer_encoding fs = e :: te ->
    negb (bytes_eqb (last (map coding_name (list_elems (e :: te))) []) s_chunked) = false ->
    negb (bytes_list_eqb (map coding_name (list_elems (e :: te))) [s_chunked]) && negb (other_codings p) = true ->
    coding_501 fs.
  Proof.
    intros Ete Hl Hn. unfold coding_501. rewrite Ete.
    apply negb_false_iff, bytes_eqb_eq in Hl.
    apply andb_true_iff in Hn as [Hn _]. apply negb_true_iff in Hn.
    split; [discriminate|]. split; [exact Hl|].
    intros E. rewrite <- bytes_list_eqb_eq in E. congruence.
  Qed.

  (** The executable layer answers 501 only for a coding sequence it does
      not implement. *)
  Lemma body_exec_err fuel minor fs x s :
    body_exec p fuel minor fs x = Err s -> s = 400 \/ (s = 501 /\ coding_501 fs).
  Proof.
    unfold body_exec. cbv zeta.
    destruct (field_values s_transfer_encoding fs) as [|e te] eqn:Ete.
    - destruct (field_values s_content_length fs); intros H; [discriminate|]. err_cases; auto.
    - intros H. err_cases; auto.
      all: try (left; eapply chunk_loop_status; eassumption).
      all: right; split; [reflexivity|]; eapply coding_501_of; eassumption.
  Qed.

  Lemma framing_exec_err minor fs x s :
    framing_exec p minor fs x = Err s -> s = 400 \/ (s = 501 /\ coding_501 fs).
  Proof.
    unfold framing_exec. cbv zeta.
    destruct (field_values s_transfer_encoding fs) as [|e te] eqn:Ete.
    - destruct (field_values s_content_length fs); intros H; [discriminate|]. err_cases; auto.
    - intros H. err_cases; auto.
      right. split; [reflexivity|]. eapply coding_501_of; eassumption.
  Qed.

  (** A rejection is 400, a 505 on a head whose major version is not 1,
      or a 501 on a coding sequence the parser does not implement. *)
  Lemma exec_fuel_err n x s : exec_fuel p n x = Err s ->
    s = 400 \/
    (s = 505 /\ exists m t maj minor x1, ReqStart p x (m, t, (maj, minor)) x1 /\ maj <> 1) \/
    (s = 501 /\ exists rl fs x1, Head p x rl fs x1 /\ coding_501 fs).
  Proof.
    unfold exec_fuel. destruct (early p n x) as [s0|] eqn:Ee.
    { intros H. injection H as <-. unfold early in Ee.
      destruct (head_pre p n x) as [[[[m t] [maj minor]] fs]|] eqn:Hp; [|discriminate].
      destruct (negb (maj =? 1)) eqn:Ev.
      - injection Ee as <-. right. left. split; [reflexivity|].
        destruct (head_pre_sound p _ _ _ _ Hp) as [x1 Hs].
        exists m, t, maj, minor, x1. split; [exact Hs|]. apply negb_true_iff, Nat.eqb_neq in Ev. exact Ev.
      - destruct (_ || _ || _); [injection Ee as <-; auto|discriminate]. }
    unfold exec_core.
    destruct (head_loop p n x) as [[[[m t] [maj minor]] fs] x1|s0| |] eqn:Eh; intros H; try discriminate.
    - apply head_loop_sound in Eh.
      destruct (negb (maj =? 1)) eqn:Ev.
      { inversion H; subst. right. left. split; [reflexivity|].
        destruct (Head_start p _ _ _ _ Eh) as [x2 Hs].
        exists m, t, maj, minor, x2. split; [exact Hs|].
        apply negb_true_iff, Nat.eqb_neq in Ev. exact Ev. }
      destruct (negb (target_ok p m t)); [inversion H; auto|].
      destruct (negb (host_ok minor fs)); [inversion H; auto|].
      destruct (negb (conn_noctl fs)); [inversion H; auto|].
      apply res_map_err in H. unfold req_body_exec in H.
      destruct (bytes_eqb m s_CONNECT).
      + destruct (framing_exec_err _ _ _ _ H) as [->|[-> Hc]]; [auto|].
        right. right. split; [reflexivity|]. eauto.
      + destruct (body_exec_err _ _ _ _ _ H) as [->|[-> Hc]]; [auto|].
        right. right. split; [reflexivity|]. eauto.
    - inversion H; subst. left. eapply head_loop_status; eassumption.
  Qed.

  (** RFC 9112 §3.2, §6.3: the requests [Must400] names get 400. *)
  Lemma must400_status x s : Must400 x -> exec_fuel p (S (length x)) x = Err s -> s = 400.
  Proof.
    intros (m & t & minor & fs & x1 & Hh & Htg & Hc) E.
    apply (Head_mono strict p (profile_le_strict p)) in Hh.
    destruct (head_loop_complete p _ _ _ _ Hh (S (length x))) as (fs' & Eh & Hs); [lia|].
    unfold exec_fuel in E. destruct (early p (S (length x)) x) as [s0|] eqn:Ee.
    { injection E as <-. destruct (early_status _ _ _ Ee) as [->|E5]; [reflexivity|exfalso].
      subst s0. unfold early in Ee. destruct (head_pre_ok p _ _ _ _ _ Eh) as (fs0 & z & Hp & _).
      rewrite Hp in Ee. cbn [negb Nat.eqb] in Ee. destruct (_ || _ || _); discriminate. }
    unfold exec_core in E. rewrite Eh in E. cbn [negb Nat.eqb] in E.
    destruct (target_ok p m t); cbn [negb] in E; [|congruence].
    assert (Hho : host_ok minor fs' = host_ok minor fs).
    { unfold host_ok. pose proof (field_values_sim s_host _ _ Hs) as V.
      rewrite <- (map_sq_length _ _ V), <- (map_sq_forallb _ _ _ (Cl_spfree _ nsp_host_value) V). reflexivity. }
    rewrite Hho in E.
    destruct (negb (conn_noctl fs')). { destruct (negb (host_ok minor fs)); congruence. }
    destruct Hc as [Hc|[Hc [Hte|Hcl]]]; rewrite Hc in E; cbn [negb] in E; [congruence| |].
    - apply res_map_err in E. eapply req_body_te_not_final_status; [|exact E].
      destruct Hte as [Hne Hl].
      pose proof (field_values_sim s_transfer_encoding _ _ Hs) as Vte.
      assert (Els : map sq (list_elems (field_values s_transfer_encoding fs)) =
                    map sq (list_elems (field_values s_transfer_encoding fs'))).
      { rewrite <- (list_elems_sq (field_values s_transfer_encoding fs)),
                <- (list_elems_sq (field_values s_transfer_encoding fs')), Vte. reflexivity. }
      split.
      + intros E'. apply Hne. apply (map_sq_nil _ _ Vte). exact E'.
      + rewrite <- (map_sq_coding _ _ Els). exact Hl.
    - destruct Hcl as [Hte _].
      apply res_map_err in E. eapply req_body_no_te_status; [|exact E].
      pose proof (field_values_sim s_transfer_encoding _ _ Hs) as V. rewrite Hte in V.
      destruct (field_values s_transfer_encoding fs'); [reflexivity|discriminate V].
  Qed.
End Status.

(** An accepted request is one that [Req p] relates. *)
Theorem spec_accept (p : Profile) x r rest close :
  spec p x = OAccept r rest close -> Req p x r rest close.
Proof.
  unfold spec. destruct (exec_fuel p (S (length x)) x) as [[r0 c0] rest0| | |] eqn:E; try discriminate.
  intros H. injection H as <- <- <-. eapply exec_fuel_sound; eauto.
Qed.

(** A request parser never takes the [ws_colon] choice: RFC 9112 §5.1
    requires a server to reject whitespace before a field colon. *)
Theorem spec_sound (p : Profile) (x : bytes) : ws_colon p = false -> Allowed x (spec p x).
Proof.
  intros Hw.
  unfold spec. destruct (exec_fuel p (S (length x)) x) as [[r close] rest|s| |] eqn:E; simpl.
  - eapply Req_mono; [apply profile_le_lenient_req, Hw|]. eapply exec_fuel_sound; eauto.
  - left. split; [|split].
    + pose proof (Head_mono p lenient_req (profile_le_lenient_req p Hw)) as Hm.
      destruct (exec_fuel_err _ _ _ _ E) as [->|[[-> Hv]|[-> Hc]]]; [left; reflexivity| |].
      * right. left. split; [reflexivity|].
        destruct Hv as (m & t & maj & minor & x1 & Hh & Hmaj).
        exists m, t, maj, minor, x1.
        split; [exact (ReqStart_mono p lenient_req (profile_le_lenient_req p Hw) _ _ _ Hh)|exact Hmaj].
      * right. right. split; [reflexivity|].
        destruct Hc as (rl & fs & x1 & Hh & Hc).
        exists rl, fs, x1. split; [exact (Hm _ _ _ _ Hh)|exact Hc].
    + intros [y [r [rest [close HR]]]].
      apply (Req_mono strict p (profile_le_strict p)) in HR.
      destruct (exec_fuel_complete p _ _ _ _ HR (S (length (x ++ y)))) as (r' & c' & Hc & _); [lia|].
      rewrite (exec_fuel_prefix p (S (length x)) (S (length (x ++ y))) x y) in Hc;
        [|rewrite length_app; lia|rewrite E; exact I].
      rewrite E in Hc. discriminate.
    + intros Hi. exact (must400_status p _ _ Hi E).
  - split; [|split; [exact (exec_wait_head p x Hw (or_introl E))|]].
    2: { destruct (exec_wait_not_dead p x E) as [D1 D2]. split; [exact D1|split; [exact D2|]].
         exact (exec_wait_not_early p x Hw E). }
    intros [r [rest [close HR]]].
    apply (Req_mono strict p (profile_le_strict p)) in HR.
    destruct (exec_fuel_complete p _ _ _ _ HR (S (length x))) as (r' & c' & Hc & _); [lia|].
    congruence.
  - exfalso. exact (exec_fuel_no_oof p x E).
Qed.

(** Every profile accepts what [Req p] relates, with the same boundary and
    the same request up to the length of SP runs in field values (where an
    obs-fold was replaced by more than one SP). *)
Theorem spec_complete (p : Profile) x r rest close :
  Req p x r rest close -> exists r' close', spec p x = OAccept r' rest close' /\ req_sim r r'.
Proof.
  intros H. destruct (exec_fuel_complete p _ _ _ _ H (S (length x))) as (r' & c' & Hc & Hs); [lia|].
  exists r', c'. unfold spec. rewrite Hc. auto.
Qed.

