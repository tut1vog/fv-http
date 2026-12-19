(** * ngx_http_process_request_headers: [hinv] across the steps

    [hinv] (PrhModel.v): the header pointer fields of [r->headers_in]
    head lists of stored elements, and the keys and values of the
    elements lie in the header buffers.  It depends only on the elements,
    the handlers' fields and where the buffers are and how many bytes they
    hold. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel.
Local Open Scope Z_scope.

Lemma in_buf_mono B B' p n :
  b_base B' = b_base B -> b_last B <= b_last B' -> in_buf B p n -> in_buf B' p n.
Proof. intros E L (a & A1 & A2 & A3 & A4). exists a. rewrite E. repeat split; auto; lia. Qed.

Lemma loc_mono Bs Bs' els :
  (forall B, In B Bs -> exists B', In B' Bs' /\ b_base B' = b_base B /\ b_last B <= b_last B') ->
  loc_ok Bs els -> loc_ok Bs' els.
Proof.
  intros H L. unfold loc_ok in *. eapply Forall_impl; [| exact L].
  intros E (B & Hin & K & V). destruct (H B Hin) as (B' & Hin' & Eb & Lb).
  exists B'. split; [auto|]. split; eapply in_buf_mono; eauto.
Qed.

(** The same elements and fields; the header buffer at the same place, as
    long or longer; the same earlier buffers. *)
Lemma hinv_buf S S' :
  s_els S' = s_els S -> s_h S' = s_h S -> s_ob S' = s_ob S ->
  b_base (s_buf S') = b_base (s_buf S) -> b_last (s_buf S) <= b_last (s_buf S') ->
  hinv S -> hinv S'.
Proof.
  intros E1 E2 E3 Eb Lb (C & L & F & N & V). unfold hinv, hinv_els.
  rewrite E1, E2, E3. split; [auto|]. split; [| auto].
  eapply loc_mono; [| exact L].
  intros B [<- | Hin]; [exists (s_buf S'); simpl; auto|].
  exists B. split; [right; auto | split; [auto | lia]].
Qed.

(** ngx_http_alloc_large_header_buffer: the old buffer joins the earlier ones. *)
Lemma hinv_alloc S S' :
  s_els S' = s_els S -> s_h S' = s_h S -> s_ob S' = s_ob S ++ [s_buf S] -> hinv S -> hinv S'.
Proof.
  intros E1 E2 E3 (C & L & F & N & V). unfold hinv, hinv_els.
  rewrite E1, E2, E3. split; [auto|]. split; [| auto].
  eapply loc_mono; [| exact L].
  intros B Hin. exists B. split; [| split; [auto | lia]].
  right. apply in_or_app. destruct Hin as [<- | Hin]; [right; left; auto | left; auto].
Qed.

Lemma chain_at_app els X v js : chain_at els v js -> chain_at (els ++ X) v js.
Proof.
  revert v. induction js as [|j js IH]; simpl; auto.
  intros v (J & P & C). rewrite Znth_app1 by lia. rewrite Zlength_app.
  split; [pose proof (Zlength_nonneg X); lia|]. split; auto.
Qed.

Lemma chains_ok_app els X sl : chains_ok els sl -> chains_ok (els ++ X) sl.
Proof.
  intros (L & jss & Lj & C & N). split; auto. exists jss. split; auto. split; auto.
  intros i Hi. apply chain_at_app; auto.
Qed.

(** The elements [els] (not [s_els S]: before the store) extended by [E]
    whose key and value lie in the header buffer. *)
Lemma hinv_els_app S els E :
  hinv_els S els ->
  in_buf (s_buf S) (e_kp E) (e_klen E) -> in_buf (s_buf S) (e_vp E) (e_vlen E) ->
  hinv_els S (els ++ [E]).
Proof.
  intros (C & L & F & N & V) K Vb. split; [apply chains_ok_app; auto|].
  split; [| auto]. unfold loc_ok. apply Forall_app. split; auto.
  constructor; [| constructor]. exists (s_buf S). simpl. auto.
Qed.

(** [hinv_els] of a state and its elements, after the buffer grew in place. *)
Lemma hinv_els_buf S S' els :
  s_h S' = s_h S -> s_ob S' = s_ob S ->
  b_base (s_buf S') = b_base (s_buf S) -> b_last (s_buf S) <= b_last (s_buf S') ->
  hinv_els S els -> hinv_els S' els.
Proof.
  intros E2 E3 Eb Lb (C & L & F & N & V). unfold hinv_els.
  rewrite E2, E3. split; [auto|]. split; [| auto].
  eapply loc_mono; [| exact L].
  intros B [<- | Hin]; [exists (s_buf S'); simpl; auto|].
  exists B. split; [right; auto | split; [auto | lia]].
Qed.

(** ngx_http_read_request_header: the buffer grows in place. *)
Lemma hinv_read S n nb S' :
  read_ok S n nb S' -> n <> NGX_ERROR -> s_h S' = s_h S -> s_ob S' = s_ob S -> hinv S -> hinv S'.
Proof.
  intros R Ne Eh Eo Hh.
  destruct R as (_ & Eb & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ee & Hif).
  apply (hinv_buf S S'); auto.
  destruct (_ <? _) in Hif.
  - destruct Hif as (_ & _ & ->). lia.
  - destruct Hif as [(_ & _ & E) | [E | (_ & _ & E)]]; [unfold b_last; rewrite E; lia | contradiction |].
    unfold b_last. rewrite E, Zlength_app. pose proof (Zlength_nonneg nb). lia.
Qed.

Lemma hinv_done S k m1 : hinv S -> hinv (done_state S k m1).
Proof. apply hinv_buf; reflexivity || (unfold b_last; simpl; lia). Qed.

Lemma hinv_again S m1 : hinv S -> hinv (again_state S m1).
Proof. apply hinv_buf; reflexivity || (unfold b_last; simpl; lia). Qed.

(** The element stored: its key and value lie in the header buffer. *)
Lemma hinv_stored S m1 lv E :
  hinv S -> Zlength (nul_bufs S m1) = b_last (s_buf S) ->
  in_buf (s_buf S) (e_kp E) (e_klen E) -> in_buf (s_buf S) (e_vp E) (e_vlen E) ->
  hinv (stored_state S m1 lv E).
Proof.
  intros Hh L K V.
  assert (H1 : hinv_els S (s_els S ++ [E])) by (apply hinv_els_app; auto).
  unfold hinv. cbn [stored_state s_els set_els set_lv set_cnt set_buf].
  eapply hinv_els_buf; [| | | | exact H1]; try reflexivity.
  change (b_last (s_buf S) <= Zlength (nul_bufs S m1)). rewrite L. lia.
Qed.
