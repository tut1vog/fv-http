(** RFC 9110 §7.8, one connection at a time. Distinct from forwarding
    a field received on another connection, even for equal values. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Grammar Spec Response H1Ser Server HFContext
  HFSyntax HFProxy HFAssoc HFDuplex HFClientConn HFServerConn HFSwitch.
Import ListNotations.

Definition named fs := In s_upgrade (conn_options fs).
Definition present fs := field_values s_upgrade fs <> [].
Definition offered q :=
  if snd (req_version q) =? 0 then [] else protos (req_fields q).

Lemma old_ignored q : snd (req_version q) = 0 -> offered q = [].
Proof. intros O. unfold offered. rewrite O. reflexivity. Qed.

(** A name comparison algorithm is supplied by a recipient. A departure
    from the recommended comparison requires independent justification.
    This says nothing about case folding protocol versions. *)
Definition comparison (eqname : bytes -> bytes -> Prop) (reason : Prop) :=
  (forall a b, eqname a b <-> lower a = lower b) \/ reason.

Definition preference := bytes -> bytes -> Prop.
Definition ordered (better : preference) (xs : list bytes) :=
  forall i j a b, i < j -> nth_error xs i = Some a ->
    nth_error xs j = Some b -> ~ better b a.

(** Sender grammar applies per field line. The ordered concatenation
    supplies the preference order or the selected stack, as appropriate. *)
Definition header (fs : list field) :=
  present fs -> named fs /\ protos fs <> [] /\
    forall w, In w (field_values s_upgrade fs) ->
      exists xs, xs <> [] /\ Send COMMA ProtoOk xs w.

Definition invitation pref q :=
  header (req_fields q) /\ ordered pref (protos (req_fields q)).

Definition continuation (p : proto) q := req_method q = s_OPTIONS \/ p_honor p q.

Record accepted (p : proto) q (before : list response) r : Prop := {
  switching : rsp_status r = 101;
  actual_header : header (rsp_fields r);
  stack_nonempty : protos (rsp_fields r) <> [];
  stack_order : ordered (p_below p) (protos (rsp_fields r));
  stack_offered : forall u, In u (protos (rsp_fields r)) ->
      ProtoOk u /\ exists v, In v (offered q) /\ SameProto u v;
  stack_honors : continuation p q;
  continue_first : expects_continue q = true ->
      exists u, In u before /\ rsp_status u = 100
}.

(** [before] is the preceding informational sequence. A successful
    101 leaves the original request pending in the new protocol. *)
Inductive outcome (p : proto) (pref : preference) q before r : option request -> Prop :=
| changed : accepted p q before r -> outcome p pref q before r (Some q)
| unchanged : rsp_status r <> 101 ->
    (rsp_status r = 426 -> present (rsp_fields r)) ->
    header (rsp_fields r) -> ordered pref (protos (rsp_fields r)) ->
    outcome p pref q before r None.

Theorem ignore_allowed p pref q before r :
  rsp_status r <> 101 -> rsp_status r <> 426 ->
  field_values s_upgrade (rsp_fields r) = [] ->
  outcome p pref q before r None.
Proof.
  intros S N E. constructor; [exact S|contradiction| |].
  - unfold header, present. contradiction.
  - unfold ordered, protos. rewrite E. intros [|i]; discriminate.
Qed.

Theorem required_advertised p pref q before r pending :
  outcome p pref q before r pending -> rsp_status r = 426 ->
  present (rsp_fields r) /\ named (rsp_fields r) /\
  ordered pref (protos (rsp_fields r)).
Proof.
  intros O S. inversion O; subst.
  - match goal with H : accepted _ _ _ _ |- _ => pose proof (switching _ _ _ _ H); congruence end.
  - unfold header in *. firstorder.
Qed.

Lemma nonempty_present fs : protos fs <> [] -> present fs.
Proof. unfold protos, present. intros H E. rewrite E in H. contradiction. Qed.

Theorem new_enough p q before r :
  accepted p q before r -> 1 <= snd (req_version q).
Proof.
  intros H. pose proof (stack_nonempty _ _ _ _ H) as N.
  destruct (protos (rsp_fields r)) as [|u us] eqn:E; [contradiction|].
  assert (I : In u (protos (rsp_fields r))) by (rewrite E; left; reflexivity).
  destruct (stack_offered _ _ _ _ H u I) as [_ [v [V _]]].
  destruct (snd (req_version q)) eqn:K; [rewrite (old_ignored _ K) in V; contradiction|lia].
Qed.

Theorem upgrade_switch p q before r :
  accepted p q before r ->
  (forall x, In x (before ++ [r]) -> field_values s_content_length (rsp_fields x) = [] /\
       field_values s_transfer_encoding (rsp_fields x) = []) ->
  SwitchOk q (before ++ [r]) /\ Layered p (before ++ [r]).
Proof.
  intros H F. pose proof (new_enough _ _ _ _ H) as K.
  unfold SwitchOk, Layered. rewrite last_last.
  split; [|exact (stack_order _ _ _ _ H)].
  split; [exact F|]. intros _. split; [exact K|].
  pose proof (stack_nonempty _ _ _ _ H) as N. split; [exact N|].
  split.
  - intros u U. pose proof (stack_offered _ _ _ _ H u U) as A.
    unfold offered in A. rewrite (proj2 (Nat.eqb_neq (snd (req_version q)) 0) ltac:(lia)) in A. exact A.
  - split; [exact (proj1 (actual_header _ _ _ _ H (nonempty_present _ N)))|].
    intros X. destruct (continue_first _ _ _ _ H X) as [v [I S]].
    exists v. split; [apply in_or_app; auto|assumption].
Qed.

(** The identity of the transport is fixed across the transition.
    [answers] is the new protocol's own response relation. *)
Definition resumed {transport : Type} (answers : request -> bytes -> Prop)
    (old new : transport) pending wire :=
  old = new /\ exists q, pending = Some q /\ answers q wire.

Theorem same_request {T} answers (old new : T) p pref q before r pending wire :
  outcome p pref q before r pending -> resumed answers old new pending wire ->
  old = new /\ answers q wire.
Proof.
  intros O [E [u [P A]]]. inversion O; subst; split; congruence.
Qed.

Theorem client_finished p g : EarlyOk p g -> c_left (g_k g) = [].
Proof. intros [E _]. exact E. Qed.

(** Connection-specific regeneration. Even at Must level, a received
    Connection option rules out passing the named field through. *)
Theorem regenerated lv px remade fs fs' :
  HopOk lv px remade fs fs' ->
  ~ In s_upgrade remade -> named fs -> present fs' ->
  field_values s_upgrade fs' = px_gen px s_upgrade /\
  named fs' /\ px_own px s_upgrade = true.
Proof.
  intros [A [B _]] N I P. destruct (B _ I N) as [E|[E J]].
  - contradiction.
  - destruct J as [J|[D _]]; [exact (conj E (conj J (A _ J)))|discriminate].
Qed.

Theorem upstream_own lv px q u :
  FwdReq lv px q u -> named (req_fields q) -> present (req_fields u) ->
  Own px (req_fields u) s_upgrade.
Proof.
  intros F N P. destruct (regenerated _ _ _ _ _ (fq_hop _ _ _ _ F)
    ltac:(cbn; intuition discriminate) N P) as [E [J _]]. exact (conj E (or_introl J)).
Qed.

Theorem downstream_own lv px m r s :
  FwdResp lv px m r s -> named (rsp_fields r) -> present (rsp_fields s) ->
  Own px (rsp_fields s) s_upgrade.
Proof.
  intros F N P. destruct (regenerated _ _ _ _ _ (fr_hop _ _ _ _ _ F)
    ltac:(cbn; intuition discriminate) N P) as [E [J _]]. exact (conj E (or_introl J)).
Qed.
