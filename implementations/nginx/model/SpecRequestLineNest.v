(** * ngx_http_parse_request_line: what ngx_http_alloc_large_header_buffer
    needs from the parser's saved state

    ngx_http_alloc_large_header_buffer relocates [r->schema_end] only inside
    [if (r->schema_start)] and [r->host_end] only inside
    [if (r->host_start)], and moves every field by [new - old] with [old =
    r->request_start].  It relocates every field correctly when the saved
    state is [nest]ed: schema_end set only with schema_start, host_end only
    with host_start, and no field before request_start.

    This file proves, over the model of [SpecRequestLine.v], that the
    parser never leaves any other state: [nest] holds for a new request
    ([nest_fresh]), is kept by every call that returns NGX_AGAIN
    ([parse_nest]), and by the relocation itself ([nest_shift]: every offset
    moved by the same amount). *)

From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require Import SpecRequestLine.
Import ListNotations.
Open Scope Z_scope.

(** A field is NULL or at or after request_start. *)
Definition ge_rs (s : st) (p : pv) : Prop :=
  p = PNull \/ exists a z, s_rs s = PAt a /\ p = PAt z /\ a <= z.

(** The pointer fields other than request_start. *)
Definition others (s : st) : list pv :=
  [s_me s; s_ss s; s_se s; s_hs s; s_he s; s_us s; s_ue s; s_ux s; s_as s; s_re s; s_hp s].

Definition hoststate (q : sst) : bool :=
  match q with QHost | QHostEnd | QIpLit | QPortStart | QPort => true | _ => false end.

(** [nest k s]: the state saved with [b->pos] at offset [k]. *)
Definition nest (k : Z) (s : st) : Prop :=
  (s_q s = QStart -> Forall (fun p => p = PNull) (others s)) /\
  (s_q s <> QStart -> exists a, s_rs s = PAt a /\ a < k) /\
  Forall (ge_rs s) (others s) /\
  (s_se s <> PNull -> s_ss s <> PNull) /\
  (s_he s <> PNull -> s_hs s <> PNull) /\
  (s_q s = QSchema -> s_ss s <> PNull) /\
  (hoststate (s_q s) = true -> s_hs s <> PNull).

Lemma nest_fresh k : nest k fresh.
Proof.
  unfold nest, fresh, others. cbn.
  repeat split; try (intro; discriminate); try congruence.
  - intros _. repeat constructor.
  - repeat constructor; left; reflexivity.
Qed.

Lemma ge_rs_null s : ge_rs s PNull.
Proof. left. reflexivity. Qed.

Lemma ge_rs_at s a z : s_rs s = PAt a -> a <= z -> ge_rs s (PAt z).
Proof. intros. right. eauto. Qed.

Local Ltac unfold_step :=
  unfold step, port_start, port, uri_end, host_start, host, host_end, after_host.

Local Ltac fa :=
  repeat match goal with
  | H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H
  | H : Forall _ [] |- _ => clear H
  end.

(** [padd] keeps [ge_rs]. *)
Lemma ge_rs_padd s p d : 0 <= d -> ge_rs s p -> ge_rs s (padd p d).
Proof.
  intros D [->|(a & z & R & -> & L)]; [left; reflexivity|].
  right. exists a, (z + d). simpl. repeat split; auto; lia.
Qed.

Lemma step_nest bs k s c s' :
  nest k s -> step bs k s c = RCont s' -> nest (k + 1) s'.
Proof.
  intros (Hst & Hrs & Hge & Hse & Hhe & Hsch & Hhost) S.
  unfold others in *.
  assert (Ge : forall p, ge_rs s p -> forall s1, s_rs s1 = s_rs s -> ge_rs s1 p).
  { intros p [->|(a & z & R & E & L)] s1 E1; [left; reflexivity|].
    right. exists a, z. rewrite E1. auto. }
  fa.
  revert S. unfold_step.
  destruct (s_q s) eqn:Q.
  (* sw_start: the other fields are NULL *)
  1: { specialize (Hst eq_refl). fa. intro S. step_cases S; try discriminate S; injection S as <-;
       unfold nest, others; st_simpl; rewrite ?Q in *;
       repeat match goal with H : ?x = PNull |- _ => rewrite H end;
       refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))));
       try (intros; repeat constructor; fail);
       try (intros; discriminate); try (intros; congruence);
       try (intros _; exists k; split; [reflexivity|lia]);
       repeat constructor; left; reflexivity. }
  all: destruct (Hrs ltac:(discriminate)) as (a & Ra & La); clear Hst Hrs.
  all: intro S; step_cases S; try discriminate S; injection S as <-;
       unfold nest, others; st_simpl; rewrite ?Q in *;
       refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  (* 1: not in sw_start *)
  all: try (intro HH; discriminate HH).
  (* 2: request_start *)
  all: try (intros _; exists a; split; [assumption|lia]).
  (* 3: the fields are after request_start *)
  all: try (repeat (apply Forall_cons;
            [first [ left; reflexivity
                   | eapply Ge; [eassumption|reflexivity]
                   | eapply ge_rs_at; [st_simpl; eassumption|lia]
                   | apply ge_rs_padd; [lia|eapply Ge; [eassumption|reflexivity]] ] |]);
            apply Forall_nil).
  (* 4-7: schema and host *)
  all: try assumption.
  all: try (intros _; discriminate).
  all: try (intros _; apply Hsch; reflexivity).
  all: try (intros _; apply Hhost; reflexivity).
  all: try (intro HH; discriminate HH).
Qed.

Lemma run_nest bs k l s k' s' :
  nest k s -> run bs k l s = OAgain k' s' -> nest k' s'.
Proof.
  revert k s. induction l as [|c l IH]; intros k s N; simpl.
  - intro E. injection E as <- <-. exact N.
  - destruct (step bs k s c) eqn:S; try discriminate.
    apply IH. eapply step_nest; eauto.
Qed.

(** Every call that returns NGX_AGAIN leaves a [nest]ed state, with
    [b->pos] at the end of the buffer. *)
Theorem parse_nest bs pos s0 :
  0 <= pos <= Z.of_nat (length bs) -> nest pos s0 -> r_rc (parse bs pos s0) = NGX_AGAIN ->
  nest (Z.of_nat (length bs)) (r_st (parse bs pos s0)).
Proof.
  intros H N R. unfold parse in *. destruct (rc_again _ _ _ _ R) as (k' & s' & E).
  rewrite E. simpl.
  pose proof (run_pos bs pos (skipn (Z.to_nat pos) bs) s0) as RP. rewrite E, length_skipn in RP.
  replace (Z.of_nat (length bs)) with k' by lia.
  eapply run_nest; eauto.
Qed.

(** The relocation: every offset moved by [-d]. *)
Definition pshift (d : Z) (p : pv) : pv :=
  match p with PAt z => PAt (z - d) | x => x end.

Definition shift (d : Z) (s : st) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (pshift d (s_rs s)) (pshift d (s_me s))
     (pshift d (s_ss s)) (pshift d (s_se s)) (pshift d (s_hs s)) (pshift d (s_he s))
     (pshift d (s_us s)) (pshift d (s_ue s)) (pshift d (s_ux s)) (pshift d (s_as s))
     (pshift d (s_re s)) (pshift d (s_hp s)) (s_cx s) (s_qu s) (s_pl s) (s_em s).

Lemma pshift_null d p : pshift d p = PNull <-> p = PNull.
Proof. destruct p; simpl; split; congruence. Qed.

Lemma nest_shift d k s : nest k s -> nest (k - d) (shift d s).
Proof.
  intros (Hst & Hrs & Hge & Hse & Hhe & Hsch & Hhost).
  unfold nest, others in *. cbn [shift s_q s_rs s_me s_ss s_se s_hs s_he s_us s_ue s_ux s_as s_re s_hp].
  assert (G : forall p, ge_rs s p -> ge_rs (shift d s) (pshift d p)).
  { intros p [->|(a & z & R & -> & L)]; [left; reflexivity|].
    right. exists (a - d), (z - d). cbn [shift s_rs]. rewrite R. simpl. split; auto; split; auto; lia. }
  repeat split.
  - intro Q. specialize (Hst Q). fa. repeat constructor;
      match goal with H : ?p = PNull |- pshift _ ?p = PNull => rewrite H; reflexivity end.
  - intro Q. destruct (Hrs Q) as (a & R & L). exists (a - d). rewrite R. split; [reflexivity|lia].
  - fa. repeat (apply Forall_cons; [apply G; assumption|]). apply Forall_nil.
  - rewrite !pshift_null. exact Hse.
  - rewrite !pshift_null. exact Hhe.
  - rewrite !pshift_null. exact Hsch.
  - rewrite !pshift_null. exact Hhost.
Qed.
