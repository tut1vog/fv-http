(** Forwarded output additions have nonempty source lists in the existing domain. *)
From Stdlib Require Import ZArith List Arith Lia.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyLife.
From DMNgxProxy Require NgxProxyWide.
From DMJoint Require Import RespAgree PassOn.
From IVPair Require Import ConnDrawn.
Import ListNotations.
Local Open Scope nat_scope.

Lemma sized_body cd host p E k x u f c cl :
  prun cd (zs host) p -> AllPassed host p E ->
  p_tx p = Some x -> t_ph x = TBody k f c cl ->
  nth_error (p_cs p) k = Some u -> exists n, f = FLen n.
Proof.
  intros R A T Ph U.
  destruct (flowing _ _ _ _ u _ _ _ (NgxProxyWide.wide_good _ _ _ (NgxProxyWide.old_is_wide _ _ _ R)) T Ph U) as (i & e & l & r & L & I & _).
  destruct (A _ _ _ I) as (-> & q & w & w' & e' & t & P).
  destruct (p_cs p) as [|v cs] eqn:C; [discriminate|]. injection U as ->.
  destruct (pa_stands _ _ _ _ _ _ _ _ _ _ P u cs x f c cl C T Ph) as (_ & _ & F).
  - rewrite L, length_app. cbn. lia.
  - eauto.
Qed.

Lemma old_text cd host p p' E i e e' :
  prun cd (zs host) p -> AllPassed host p E -> pstep cd (zs host) p p' ->
  nth_error (s_resp (p_n p)) i = Some e ->
  nth_error (s_resp (p_n p')) i = Some e' ->
  e_text e <> e_text e' -> drawn p p' <> [].
Proof.
  intros R A S B C N. assert (L : i < length (s_resp (p_n p))) by
    (apply nth_error_Some; congruence).
  destruct S; cbn [p_n] in B,C,L; try congruence.
  - destruct H; cbn [s_resp] in B,C,L; try congruence;
      rewrite nth_error_app1 in C by exact L; congruence.
  - destruct (own_at _ _ H) as [z Q]. rewrite Q, nth_error_app1 in C by exact L. congruence.
  - match goal with F : answer _ _ _ _ _ |- _ =>
      destruct (answer_at _ _ _ _ _ F) as [z Q] end.
    rewrite Q, nth_error_app1 in C by exact L. congruence.
  - destruct (sized_body _ _ _ _ _ _ u _ _ _ R A eq_refl eq_refl H) as [v ->].
    assert (M : 0 < m) by (inversion H0; subst; match goal with X : ?a <> [] |- _ => destruct a; [congruence|cbn; lia] end).
    assert (I : In (k,(tt,u_used u)) (drawn (P n cs (Some (Tx no x p (TBody k (FLen v) c cl))) sr)
      (P n' (setn k (reads u m (if over f' then fin_at (u_rd u) (u_used u + m) else u_rd u)) cs)
      (Some (Tx no x p (if over f' then TDone k cl else TBody k f' c cl))) sr))).
    { apply in_drawn. cbn [p_cs]. rewrite (used_set _ _ _ _ _ H), Nat.eqb_refl, (used_is _ _ _ H). cbn [reads u_used]. lia. }
    intro D. rewrite D in I. exact I.
  - destruct (sized_body _ _ _ _ _ _ u _ _ _ R A eq_refl eq_refl H) as [v V]. discriminate.
  - match goal with F : piece [] Cut _ _ |- _ => destruct F end.
    cbn [s_resp] in B,C. rewrite app_nil_r in C.
    destruct (lt_dec i (length E0)).
    + rewrite nth_error_app1 in B,C by auto. congruence.
    + cbn [s_resp] in L. rewrite length_app in L. cbn in L.
      replace i with (length E0) in B,C by lia.
      rewrite nth_error_app2, Nat.sub_diag in B,C by lia. cbn in B,C. injection B as <-. injection C as <-. contradiction.
  - match goal with F : own _ _ |- _ => destruct (own_at _ _ F) as [z Q] end.
    rewrite Q, nth_error_app1 in C by exact L. congruence.
  - match goal with F : own _ _ |- _ => destruct (own_at _ _ F) as [z Q] end.
    rewrite Q, nth_error_app1 in C by exact L. congruence.
Qed.

(** q is a new offset within the forwarded response, including its body. *)
Theorem forwarded_nonempty cd host p p' E i e' k m q :
  prun cd (zs host) p -> AllPassed host p E -> pstep cd (zs host) p p' ->
  In (i, Some (k,m)) (p_src p') ->
  nth_error (s_resp (p_n p')) i = Some e' ->
  q < length (e_text e') ->
  (forall e, nth_error (s_resp (p_n p)) i = Some e -> length (e_text e) <= q) ->
  drawn p p' <> [].
Proof.
  intros R A S I C L O.
  destruct (nth_error (s_resp (p_n p)) i) as [e|] eqn:B.
  - apply (old_text _ _ _ _ _ _ _ _ R A S B C).
    specialize (O e eq_refl). intros F. rewrite F in O. lia.
  - destruct (head_taken _ _ _ _ _ _ _ _ R S B C I) as [a G].
    intro D. rewrite D in G. exact G.
Qed.
Print Assumptions forwarded_nonempty.

From DMCommon Require Import Compose.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree ReuseAgree.
Section InDomain.
Variables (cd1 cd2 : D.code) (host : Bytes.bytes)
          (Cl : Bytes.bytes -> Bytes.bytes -> Bytes.bytes -> Prop) (B : Bytes.bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2)
           (Nh : host <> []) (Ex : Expecting cd2).
Theorem domain_nonempty j p' i e' k m q :
  Domain cd1 cd2 host Cl B j ->
  pstep cd1 (zs host) (jo_px j) p' ->
  In (i, Some (k,m)) (p_src p') ->
  nth_error (s_resp (p_n p')) i = Some e' ->
  q < length (e_text e') ->
  (forall e, nth_error (s_resp (p_n (jo_px j))) i = Some e -> length (e_text e) <= q) ->
  drawn (jo_px j) p' <> [].
Proof.
  intros Do S I C L O.
  exact (forwarded_nonempty _ _ _ _ _ _ _ _ _ _ (px_of _ _ _ _ _ _ (proj1 Do))
    (all_passed _ _ _ _ _ Ct1 Ct2 Nh Ex _ Do) S I C L O).
Qed.
End InDomain.
Print Assumptions domain_nonempty.

(** Server: A. Both alternatives of relayed hold on exactly the same input.
    This concerns the relation, not reachability of two executions of nginx. *)
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser.
Definition server_line : zline := ([83;101;114;118;101;114], [65])%Z.
Definition server_field : field := (zoct (fst server_line), zoct (snd server_line)).
Lemma relayed_overlap :
  (exists u, In u [server_line] /\ server_field = (zoct (fst u), zoct (snd u)) /\
    ~ In (lower (fst server_field)) hidden_names) /\
  (In (lower (fst server_field)) own_names /\ field_ok server_field = true).
Proof.
  split.
  - exists server_line. split; [now left|]. split; [reflexivity|].
    vm_compute. intuition discriminate.
  - split; [left; reflexivity|reflexivity].
Qed.
Print Assumptions relayed_overlap.
