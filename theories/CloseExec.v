(** * The executable close flag is a function of the accepted request

    [Spec.Req] leaves the close flag open where RFC 9112 §9.3 allows it:
    a connection may always be closed, and may stay open only when
    persistence applies and nothing forces a close.  [Exec.spec] makes
    the one choice that closes only when it must:

      close = forced || negb (persistent minor fs)

    where [forced] is the framing rule of [Spec.Body] / [Spec.Framing]
    (chunked with Content-Length, or chunked in HTTP/1.0).  This file
    shows that this choice depends on nothing but the request read, up to
    [req_sim], and draws the consequences.

    - [close_of r]: the canonical close of a request.  [Req_close_of]:
      any close flag [Req p] allows is [true] whenever [close_of r] is
      ([close_of] is the least one).  [spec_close_canon]: the parser's
      flag is exactly [close_of r], at every profile.  [close_of_sim]:
      [req_sim] keeps it (with [Client.persistent_sim]).
    - [exec_fuel_complete_close], [spec_complete_close] (T02, T03): the
      completeness theorems [Complete.exec_fuel_complete] and
      [Main.spec_complete] with the close flag kept: the parser closes
      only where the relational close flag does.
    - [spec_close_agree] (T05): two profiles that both accept an input
      give the same close flag (and, by [rfc_choice_agree], the same
      remainder and a [req_sim] request).  No [profile_le] needed.
    - [stricter_refines_close] (T04's core): for [profile_le p q] the
      readers of [p] and [q] with their close flags,
      [Stream.spec_mr p] and [Stream.spec_mr q], are related by
      [ProfileRefine.RefinesBy req_sim], which keeps the close flag
      equal.  [TraceRefine.profile_trace_refines_close] reads it as trace
      refinement. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Facts Mono Sound SpRun Complete Main ProfileRefine.
From FvHttp Require Client Stream CompStream.
Import ListNotations.

(** ** The canonical close flag *)

(** The framing rule's forced close: [Body]'s chunked case and
    [Framing]'s chunked case force a close exactly when Content-Length is
    present too or the request is HTTP/1.0; the other cases never do. *)
Definition forced_of (minor : nat) (fs : list field) : bool :=
  match field_values s_transfer_encoding fs with
  | [] => false
  | _ :: _ => negb (is_nil_list (field_values s_content_length fs)) || (minor =? 0)
  end.

Definition close_of (r : request) : bool :=
  forced_of (snd (req_version r)) (req_fields r) ||
  negb (persistent (snd (req_version r)) (req_fields r)).

Lemma Body_forced p minor fs x b tr x' f : Body p minor fs x b tr x' f -> f = forced_of minor fs.
Proof.
  unfold forced_of. intros H; inversion H; subst.
  - destruct (field_values s_transfer_encoding fs); [congruence|reflexivity].
  - match goal with Ht : field_values s_transfer_encoding fs = [] |- _ => rewrite Ht end. reflexivity.
  - match goal with Ht : field_values s_transfer_encoding fs = [] |- _ => rewrite Ht end. reflexivity.
Qed.

Lemma Framing_forced p minor fs f : Framing p minor fs f -> f = forced_of minor fs.
Proof.
  unfold forced_of. intros H; inversion H; subst.
  - destruct (field_values s_transfer_encoding fs); [congruence|reflexivity].
  - match goal with Ht : field_values s_transfer_encoding fs = [] |- _ => rewrite Ht end. reflexivity.
  - match goal with Ht : field_values s_transfer_encoding fs = [] |- _ => rewrite Ht end. reflexivity.
Qed.

Lemma ReqBody_forced p m minor fs x b tr x' f : ReqBody p m minor fs x b tr x' f -> f = forced_of minor fs.
Proof.
  unfold ReqBody. destruct (bytes_eqb m s_CONNECT).
  - intros (_ & _ & _ & H). exact (Framing_forced _ _ _ _ H).
  - apply Body_forced.
Qed.

(** [close_of] is the least close flag [Req] allows: whatever flag [Req]
    relates is [true] where [close_of] is. *)
Lemma Req_close_of p x r x' c : Req p x r x' c -> close_of r = true -> c = true.
Proof.
  intros H. inversion H as [x0 m t maj minor fs x1 body tr x0' forced c0 _ _ _ _ _ Hb Hc]; subst.
  unfold close_of. cbn [req_version req_fields snd]. rewrite <- (ReqBody_forced _ _ _ _ _ _ _ _ _ Hb).
  intros Hcl. destruct c; [reflexivity|]. destruct (Hc eq_refl) as [Hf Hp]. rewrite Hf, Hp in Hcl. discriminate Hcl.
Qed.

(** And [close_of] itself is allowed. *)
Lemma Req_close_of_allowed p x r x' c : Req p x r x' c -> Req p x r x' (close_of r).
Proof.
  intros H. inversion H as [x0 m t maj minor fs x1 body tr x0' forced c0 Hh Hm Ht Hho Hco Hb Hc]; subst.
  econstructor; eauto. unfold close_of. cbn [req_version req_fields snd].
  rewrite <- (ReqBody_forced _ _ _ _ _ _ _ _ _ Hb).
  intros E. apply orb_false_iff in E as [-> E]. split; [reflexivity|]. apply negb_false_iff, E.
Qed.

Lemma forced_of_sim minor fs fs' : fs_sim fs fs' -> forced_of minor fs = forced_of minor fs'.
Proof.
  intros Hs. unfold forced_of.
  pose proof (field_values_sim s_transfer_encoding _ _ Hs) as Vte.
  pose proof (field_values_sim s_content_length _ _ Hs) as Vcl.
  destruct (field_values s_transfer_encoding fs), (field_values s_transfer_encoding fs'); try discriminate Vte;
    [reflexivity|].
  destruct (field_values s_content_length fs), (field_values s_content_length fs'); try discriminate Vcl; reflexivity.
Qed.

Lemma close_of_sim r r' : req_sim r r' -> close_of r = close_of r'.
Proof.
  intros (_ & _ & Hv & Hf & _). unfold close_of. rewrite Hv, (forced_of_sim _ _ _ Hf), (Client.persistent_sim _ _ _ Hf).
  reflexivity.
Qed.

(** ** The parser's flag is the canonical one *)

Lemma exec_fuel_close p n x r c x' : exec_fuel p n x = Ok (r, c) x' -> c = close_of r.
Proof.
  unfold exec_fuel. destruct (early p n x); [discriminate|]. unfold exec_core.
  destruct (head_loop p n x) as [[[[m t] [maj minor]] fs] x1| | |]; try discriminate.
  destruct (negb (maj =? 1)); [discriminate|].
  destruct (negb (target_ok p m t)); [discriminate|].
  destruct (negb (host_ok minor fs)); [discriminate|].
  destruct (negb (conn_noctl fs)); [discriminate|].
  intros H. apply res_map_ok in H as [[[b tr] f] [Hb Heq]]. inversion Heq; subst.
  unfold close_of. cbn [req_version req_fields snd].
  rewrite <- (ReqBody_forced _ _ _ _ _ _ _ _ _ (req_body_exec_sound _ _ _ _ _ _ _ _ _ _ Hb)). reflexivity.
Qed.

Theorem spec_close_canon p x r rest c : spec p x = OAccept r rest c -> c = close_of r.
Proof.
  unfold spec. destruct (exec_fuel p (S (length x)) x) as [[r0 c0] rest0| | |] eqn:E; try discriminate.
  intros H. injection H as <- <- <-. exact (exec_fuel_close _ _ _ _ _ _ E).
Qed.

(** ** Completeness with the close flag (T02, T03) *)

Theorem exec_fuel_complete_close p x r x' c :
  Req p x r x' c -> forall n, length x < n ->
  exists r' c', exec_fuel p n x = Ok (r', c') x' /\ req_sim r r' /\ (c' = true -> c = true).
Proof.
  intros H n Hlt. destruct (exec_fuel_complete p _ _ _ _ H n Hlt) as (r' & c' & E & Hs).
  exists r', c'. split; [exact E|]. split; [exact Hs|].
  rewrite (exec_fuel_close _ _ _ _ _ _ E), <- (close_of_sim _ _ Hs). exact (Req_close_of _ _ _ _ _ H).
Qed.

Theorem spec_complete_close p x r rest c :
  Req p x r rest c -> exists r' c', spec p x = OAccept r' rest c' /\ req_sim r r' /\ (c' = true -> c = true).
Proof.
  intros H. destruct (exec_fuel_complete_close p _ _ _ _ H (S (length x))) as (r' & c' & E & Hs & Hc); [lia|].
  exists r', c'. unfold spec. rewrite E. auto.
Qed.

(** ** Two profiles that accept agree on the close flag (T05) *)

Theorem spec_close_agree p q x r1 rest1 c1 r2 rest2 c2 :
  spec p x = OAccept r1 rest1 c1 -> spec q x = OAccept r2 rest2 c2 ->
  c1 = c2 /\ rest1 = rest2 /\ req_sim r1 r2.
Proof.
  intros H1 H2. destruct (rfc_choice_agree p q x _ _ _ _ _ _ H1 H2) as [Hs Hr].
  rewrite (spec_close_canon _ _ _ _ _ H1), (spec_close_canon _ _ _ _ _ H2), (close_of_sim _ _ Hs). auto.
Qed.

(** ** Stricter profiles refine, close flag kept (T04's core) *)

Theorem stricter_close_eq p q x r rest c :
  profile_le p q -> spec p x = OAccept r rest c ->
  exists r', spec q x = OAccept r' rest c /\ req_sim r r'.
Proof.
  intros Hle E.
  destruct (spec_complete q _ _ _ _ (Req_mono p q Hle _ _ _ _ (spec_accept _ _ _ _ _ E))) as (r' & c' & Eq & Hs).
  destruct (spec_close_agree p q x _ _ _ _ _ _ E Eq) as (<- & _ & _). eauto.
Qed.

Theorem stricter_refines_close p q :
  profile_le p q -> RefinesBy req_sim (Stream.spec_mr p) (Stream.spec_mr q).
Proof.
  intros Hle x r rest c E. unfold Stream.spec_mr in *.
  destruct (spec p x) as [r0 rest0 c0| |] eqn:Ep; try discriminate E. injection E as <- <- <-.
  destruct (stricter_close_eq p q x _ _ _ Hle Ep) as (r' & Eq & Hs). rewrite Eq. eauto.
Qed.

(** ** Policy close stays allowed

    The relational semantics still lets any accepted request close the
    connection (RFC 9112 §9.3): the parser's flag is the mandatory close,
    a stricter deployment policy may add closes on top, and the trace
    model adds external closes ([CompTrace.SBClose]). *)
Lemma Req_policy_close p x r x' c : Req p x r x' c -> Req p x r x' true.
Proof.
  intros H. inversion H as [x0 m t maj minor fs x1 body tr x0' forced c0 Hh Hm Ht Hho Hco Hb Hc]; subst.
  econstructor; eauto. discriminate.
Qed.
