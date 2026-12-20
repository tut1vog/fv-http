(** * PS-III-B (PS51–PS59): the composition theorems of [PSCompose] on
      HTTP/1.1 message types, through intermediaries

    Protocol Security branch, phase PS-III-B ([docs/ps-v6.md]).  The HTTP
    instance of [PSH1Compose] had type [qwrite -> fview]: what a back end
    reads.  A chain needs the intermediary's second half: how it turns a
    request it has read back into a write.  Here an intermediary is a
    reader ([ReqFwd.backend]) followed by a writer [rw : view -> qwrite],
    where [view] is what [ReqFwd.be_stream] returns (method, target,
    content); the chain is a list of such relays followed by a final
    reader.

    No new protocol behaviour.  The readers are the existing [be_spec q],
    [be_ngx lim], [be_hap] with their faithfulness lemmas
    ([ReqFwd.faithful_spec], [faithful_ngx], [faithful_hap]); the writers
    are the existing nginx and HAProxy function-model writers
    ([Pair.ngx_fwd], [Pair.hap_fwd_req]) with their correctness lemmas
    ([Pair.ngx_fwd_is_qser], [Pair.hap_fwd_is_qser]), applied to a view
    with no passed-through client fields.

    - PS52 [relay], [wire]: the intermediary as read-then-write; the
      final component as read only.
    - PS53 [RwOk]: the interface obligation of a writer: a view read from
      a [qw_ok] write is written back as a [qw_ok] write.  [relay_outputs]:
      this gives [PSCompose.Outputs qw_ok qw_ok] for a faithful reader.
    - PS54 [RwPres], [ViewEq]: the request attributes kept across the
      re-encoding are the view (method, target, content); [relay_integ]:
      a certified relay has [Integ qw_ok ViewEq].
    - PS55–PS57 [canon_relay], [ngx_relay], [hap_relay]: certified relays
      whose readers are the RFC profiles and the two implementation
      models; [chain_nonempty]: a three-relay run that delivers the
      forwarded request.
    - PS58 [http_two_hop]; PS59 [http_chain_integrity]: under
      [HopCertified] and [InterfaceOK] for every relay and a faithful final
      reader, the final reader observes a prefix of what the client side
      forwarded, view by view.
    - [rwok_independent], [rwpres_independent]: neither premise implies
      the other, so neither is redundant.

    The end-to-end relation is equality of views: other fields (Host
    included) are not carried by these relays and are not covered. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser FwdSer ReqFwd Pair.
From FvHttp Require PSCompose PSH1Compose NgxReq.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition view : Type := (bytes * bytes * bytes)%type.

(** ** PS52: the intermediary as read-then-write *)

Definition wire (be : backend) (fuel : nat) : PSCompose.hop qwrite view :=
  fun ws => be_stream be fuel (qstream ws).

Record relay_t := mkRelay { r_be : backend; r_fuel : nat; r_rw : view -> qwrite }.

Definition relay (r : relay_t) : PSCompose.hop qwrite qwrite :=
  fun ws => map (r_rw r) (wire (r_be r) (r_fuel r) ws).

Definition run_http (chain : list relay_t) (be : backend) (fuel : nat) : PSCompose.hop qwrite view :=
  fun ws => wire be fuel (PSCompose.run (map relay chain) ws).

(** ** PS53, PS54: the two obligations of a relay *)

(** Interface: output class inclusion. *)
Definition RwOk (rw : view -> qwrite) : Prop := forall w, qw_ok w -> qw_ok (rw (qw_view w)).

(** Semantic preservation: the view survives the re-encoding. *)
Definition RwPres (rw : view -> qwrite) : Prop := forall w, qw_ok w -> qw_view (rw (qw_view w)) = qw_view w.

Definition ViewEq (w' w : qwrite) : Prop := qw_view w' = qw_view w.

(** Local correctness of a relay, and its interface obligation; neither
    mentions the chain or the end-to-end property. *)
Definition HopCertified (r : relay_t) : Prop := faithful (r_be r) /\ RwPres (r_rw r).
Definition InterfaceOK (r : relay_t) : Prop := RwOk (r_rw r).

(** ** Single hops *)

Theorem wire_integ be fuel :
  faithful be -> PSCompose.Integ qw_ok (fun o w => o = qw_view w) (wire be fuel).
Proof.
  intros F ws H. destruct (be_stream_prefix be fuel ws F H) as (k & Hk & E).
  exists k. split; [exact Hk|]. unfold wire. rewrite E. apply PSH1Compose.forall2_view.
Qed.

Lemma relay_prefix r ws :
  faithful (r_be r) -> Forall qw_ok ws ->
  exists k, k <= length ws /\ relay r ws = map (fun w => r_rw r (qw_view w)) (firstn k ws).
Proof.
  intros F H. destruct (be_stream_prefix _ (r_fuel r) ws F H) as (k & Hk & E).
  exists k. split; [exact Hk|]. unfold relay, wire. rewrite E, map_map. reflexivity.
Qed.

Theorem relay_integ_exact r :
  faithful (r_be r) -> PSCompose.Integ qw_ok (fun w' w => w' = r_rw r (qw_view w)) (relay r).
Proof.
  intros F ws H. destruct (relay_prefix r ws F H) as (k & Hk & E).
  exists k. split; [exact Hk|]. rewrite E. apply PSH1Compose.forall2_view.
Qed.

Lemma forall_firstn_in {A} (P : A -> Prop) k l : Forall P l -> Forall P (firstn k l).
Proof. apply PSCompose.forall_firstn. Qed.

Theorem relay_integ r : HopCertified r -> PSCompose.Integ qw_ok ViewEq (relay r).
Proof.
  intros [F P] ws H. destruct (relay_prefix r ws F H) as (k & Hk & E).
  exists k. split; [exact Hk|]. rewrite E.
  assert (Hf := forall_firstn_in qw_ok k ws H). clear E H.
  induction Hf; constructor; auto. apply P. assumption.
Qed.

(** PS57: [RwOk] gives [Outputs] for a relay with a faithful reader. *)
Theorem relay_outputs r :
  faithful (r_be r) -> InterfaceOK r -> PSCompose.Outputs qw_ok qw_ok (relay r).
Proof.
  intros F O ws H. destruct (relay_prefix r ws F H) as (k & _ & E). rewrite E.
  assert (Hf := forall_firstn_in qw_ok k ws H). clear E H.
  induction Hf; constructor; auto.
Qed.

(** ** PS58: two hops *)

Lemma view_comp o w :
  (exists w', o = qw_view w' /\ ViewEq w' w) -> o = qw_view w.
Proof. intros (w' & -> & E). exact E. Qed.

Theorem http_two_hop r be fuel :
  HopCertified r -> InterfaceOK r -> faithful be ->
  PSCompose.Integ qw_ok (fun o w => o = qw_view w) (fun ws => wire be fuel (relay r ws)).
Proof.
  intros C O F.
  assert (I := PSCompose.integ_comp qw_ok qw_ok ViewEq (fun o w => o = qw_view w) (relay r) (wire be fuel)
                 (relay_integ r C) (relay_outputs r (proj1 C) O) (wire_integ be fuel F)).
  apply (PSCompose.integ_rel_mono _ _ _ _ _ _ view_comp I).
Qed.

(** ** PS59: a finite chain *)

Theorem http_chain_integrity (chain : list relay_t) be fuel :
  Forall HopCertified chain -> Forall InterfaceOK chain -> faithful be ->
  PSCompose.Integ qw_ok (fun o w => o = qw_view w) (run_http chain be fuel).
Proof.
  intros C O F.
  assert (H : Forall (fun h => PSCompose.Integ qw_ok ViewEq h /\ PSCompose.Outputs qw_ok qw_ok h) (map relay chain)).
  { induction chain as [|r chain IH]; [constructor|].
    inversion C; inversion O; subst. cbn. constructor; [|apply IH; assumption].
    split; [apply relay_integ; assumption|apply relay_outputs; [apply (proj1 H1)|assumption]]. }
  assert (Ic := PSCompose.integ_chain qw_ok ViewEq (map relay chain)
                  (fun w => eq_refl) (fun a b c E1 E2 => eq_trans E1 E2) H).
  assert (Oc : PSCompose.Outputs qw_ok qw_ok (PSCompose.run (map relay chain))).
  { apply PSCompose.outputs_chain. clear Ic. induction H as [|h hs [_ Oh] _ IH]; constructor; auto. }
  assert (I := PSCompose.integ_comp qw_ok qw_ok ViewEq (fun o w => o = qw_view w) _ (wire be fuel) Ic Oc (wire_integ be fuel F)).
  apply (PSCompose.integ_rel_mono _ _ _ _ _ _ view_comp I).
Qed.

(** Policy corollary: a policy on the view, checked on every forwarded
    request, holds for every request the final reader observes. *)
Theorem http_chain_policy (chain : list relay_t) be fuel (P : view -> Prop) ws :
  Forall HopCertified chain -> Forall InterfaceOK chain -> faithful be ->
  Forall qw_ok ws -> Forall (fun w => P (qw_view w)) ws -> Forall P (run_http chain be fuel ws).
Proof.
  intros C O F H Hp.
  refine (PSCompose.integ_policy _ _ _ _ _ _ _ (http_chain_integrity chain be fuel C O F) _ ws H Hp).
  intros o w -> Pw. exact Pw.
Qed.

(** ** PS55–PS57: certified relays from existing correctness lemmas *)

(** The nginx function-model writer with no passed-through client
    fields, content by Content-Length ([buffering] on). *)
Definition rw_ngx (hostv : bytes) : view -> qwrite :=
  fun '(m, t, b) => ngx_fwd hostv true (fun b => [b]) m t [] false b.

Definition hap_host (hostv : bytes) : list field := [host_hdr hostv].

(** The HAProxy function-model writer, with the relay's own Host field. *)
Definition rw_hap (hostv : bytes) : view -> qwrite :=
  fun '(m, t, b) => hap_fwd_req (fun b => [b]) m t (hap_host hostv) false b [].

Lemma qser_ok_parts m t fs :
  qser_ok m t fs = true ->
  matchb method_r m = true /\ matchb request_target t = true /\ target_ok strict m t = true /\
  negb (bytes_eqb m s_CONNECT) = true.
Proof.
  unfold qser_ok. intros H. rewrite !andb_true_iff in H. tauto.
Qed.

Definition NgxHostOk (hostv : bytes) : Prop :=
  field_ok (host_hdr hostv) = true /\ matchb host_value hostv = true.

Definition HapHostOk (hostv : bytes) : Prop :=
  forallb field_ok (drop_names hap_req_hidden (hap_host hostv)) = true /\
  host_ok 1 (drop_names hap_req_hidden (hap_host hostv)) = true.

Theorem rw_ngx_ok hostv : NgxHostOk hostv -> RwOk (rw_ngx hostv) /\ RwPres (rw_ngx hostv).
Proof.
  intros [Hf Hv].
  assert (K : forall w, qw_ok w ->
    qw_ok (rw_ngx hostv (qw_view w)) /\ qw_m (rw_ngx hostv (qw_view w)) = qw_m w /\
    qw_t (rw_ngx hostv (qw_view w)) = qw_t w /\ qw_body (rw_ngx hostv (qw_view w)) = qw_body w).
  { intros w (_ & Hq & _). destruct (qser_ok_parts _ _ _ Hq) as (H1 & H2 & H3 & H4).
    unfold rw_ngx, qw_view. apply ngx_fwd_is_qser; [|discriminate].
    unfold ngx_fwd_ok. rewrite H1, H2, H3, H4, Hf, Hv. reflexivity. }
  split; intros w H; destruct (K w H) as (A & B & C & D); [exact A|].
  unfold qw_view at 1. rewrite B, C, D. reflexivity.
Qed.

Theorem rw_hap_ok hostv : HapHostOk hostv -> RwOk (rw_hap hostv) /\ RwPres (rw_hap hostv).
Proof.
  intros [Hf Hh].
  assert (K : forall w, qw_ok w ->
    qw_ok (rw_hap hostv (qw_view w)) /\ qw_m (rw_hap hostv (qw_view w)) = qw_m w /\
    qw_t (rw_hap hostv (qw_view w)) = qw_t w /\ qw_body (rw_hap hostv (qw_view w)) = qw_body w).
  { intros w (_ & Hq & _). destruct (qser_ok_parts _ _ _ Hq) as (H1 & H2 & H3 & H4).
    unfold rw_hap, qw_view. apply hap_fwd_is_qser; [|discriminate].
    unfold hap_fwd_ok. rewrite H1, H2, H3, H4, Hf, Hh. reflexivity. }
  split; intros w H; destruct (K w H) as (A & B & C & D); [exact A|].
  unfold qw_view at 1. rewrite B, C, D. reflexivity.
Qed.

(** PS55: the RFC reference relay: an RFC profile reads, the canonical
    Content-Length writer ([rw_ngx]'s shape) writes. *)
Definition canon_relay (q : Profile) (hostv : bytes) (fuel : nat) : relay_t := mkRelay (be_spec q) fuel (rw_ngx hostv).
(** PS56: nginx and HAProxy as relays (function models). *)
Definition ngx_relay (lim : nat) (hostv : bytes) (fuel : nat) : relay_t := mkRelay (be_ngx lim) fuel (rw_ngx hostv).
Definition hap_relay (hostv : bytes) (fuel : nat) : relay_t := mkRelay be_hap fuel (rw_hap hostv).

Theorem canon_relay_ok q hostv fuel : NgxHostOk hostv ->
  HopCertified (canon_relay q hostv fuel) /\ InterfaceOK (canon_relay q hostv fuel).
Proof. intros H. destruct (rw_ngx_ok hostv H). split; [split; [apply faithful_spec|]|]; assumption. Qed.

Theorem ngx_relay_ok lim hostv fuel : NgxHostOk hostv ->
  HopCertified (ngx_relay lim hostv fuel) /\ InterfaceOK (ngx_relay lim hostv fuel).
Proof. intros H. destruct (rw_ngx_ok hostv H). split; [split; [apply faithful_ngx|]|]; assumption. Qed.

Theorem hap_relay_ok hostv fuel : HapHostOk hostv ->
  HopCertified (hap_relay hostv fuel) /\ InterfaceOK (hap_relay hostv fuel).
Proof. intros H. destruct (rw_hap_ok hostv H). split; [split; [apply faithful_hap|]|]; assumption. Qed.

(** ** A non-empty instance *)

Definition s2b (s : String.string) : bytes := NgxReq.s2b s.
Definition h_a : bytes := s2b "a".

Lemma ngx_host_a : NgxHostOk h_a.
Proof. split; vm_compute; reflexivity. Qed.

Lemma hap_host_a : HapHostOk h_a.
Proof. split; vm_compute; reflexivity. Qed.

Definition w0 : qwrite := mkQw hex (s2b "GET") (s2b "/") [host_hdr h_a] QLen [].

Lemma w0_ok : qw_ok w0.
Proof. split; [exact hex_hx_ok|]. split; [vm_compute; reflexivity|]. vm_compute. split; reflexivity. Qed.

Definition chain3 : list relay_t := [canon_relay strict h_a 2; ngx_relay 4096 h_a 2; hap_relay h_a 2].

(** The premises of [http_chain_integrity] hold for [chain3], and the
    final reader observes the forwarded request: the theorem is not
    vacuous. *)
Theorem chain_nonempty :
  Forall HopCertified chain3 /\ Forall InterfaceOK chain3 /\ qw_ok w0 /\
  run_http chain3 (be_spec strict) 2 [w0] = [qw_view w0].
Proof.
  destruct (canon_relay_ok strict h_a 2 ngx_host_a) as [C1 O1].
  destruct (ngx_relay_ok 4096 h_a 2 ngx_host_a) as [C2 O2].
  destruct (hap_relay_ok h_a 2 hap_host_a) as [C3 O3].
  split; [unfold chain3; repeat (constructor; [assumption|]); constructor|].
  split; [unfold chain3; repeat (constructor; [assumption|]); constructor|].
  split; [exact w0_ok|]. vm_compute. reflexivity.
Qed.

(** ** The two premises are independent *)

(** A writer that keeps the view but drops the Host field: [RwPres]
    holds, [RwOk] fails (the write leaves [qw_ok]). *)
Definition rw_nohost : view -> qwrite := fun '(m, t, b) => mkQw hex m t [] QLen b.

Theorem rwok_independent : RwPres rw_nohost /\ ~ RwOk rw_nohost.
Proof.
  split.
  - intros w _. destruct w; reflexivity.
  - intros H. destruct (H w0 w0_ok) as (_ & Hq & _). vm_compute in Hq. discriminate.
Qed.

(** A writer that stays in [qw_ok] but drops the content: [RwOk] holds,
    [RwPres] fails. *)
Definition rw_nobody (hostv : bytes) : view -> qwrite := fun '(m, t, _) => ngx_fwd hostv true (fun b => [b]) m t [] false [].

Definition w1 : qwrite := mkQw hex (s2b "POST") (s2b "/") [host_hdr h_a; cl_hdr 1] QLen (s2b "x").

Lemma w1_ok : qw_ok w1.
Proof. split; [exact hex_hx_ok|]. split; [vm_compute; reflexivity|]. vm_compute. split; reflexivity. Qed.

Theorem rwpres_independent : RwOk (rw_nobody h_a) /\ ~ RwPres (rw_nobody h_a).
Proof.
  split.
  - intros w (_ & Hq & _). destruct (qser_ok_parts _ _ _ Hq) as (H1 & H2 & H3 & H4).
    destruct ngx_host_a as [Hf Hv]. unfold rw_nobody, qw_view.
    apply (ngx_fwd_is_qser h_a true (fun b => [b]) (qw_m w) (qw_t w) [] false []); [|discriminate].
    unfold ngx_fwd_ok. rewrite H1, H2, H3, H4, Hf, Hv. reflexivity.
  - intros H. specialize (H w1 w1_ok). vm_compute in H. discriminate.
Qed.
