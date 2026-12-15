(** * nginx and Node.js as a pair

    Results and their scope: docs/pair-nginx-node.md. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts SpRun Exec Mono Complete Main Deviation
  H1Ser FwdSer HapReqLine Llhttp LlhttpHeaders LlhttpReq ReqFwd ReqFwdDev.
From FvHttp Require NodeReq Pair.

Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** Part A. The early upgrade exit agrees when there is no Transfer-Encoding

    [LlhttpReq.node_req_agree] leaves out the early exit of an Upgrade
    request ([MUpgrade] with no body by llhttp's count), because of D18:
    a Transfer-Encoding that llhttp does not count as chunked but an RFC
    profile does.  Here the gap is narrowed to exactly that: when the
    Transfer-Encoding values are none, or the single value "chunked",
    the early exit reads the same (empty) body and stops at the same
    byte as every RFC profile. *)

Lemma lindex_resp s f s1 : lindex s f = Some s1 -> lx_resp s1 = lx_resp s.
Proof. destruct f as [n v]. intros H. unfold lindex in H. lcases H; reflexivity. Qed.

Lemma lindex_all_resp fs : forall s s', lindex_all s fs = Some s' -> lx_resp s' = lx_resp s.
Proof.
  induction fs as [|f fs IH]; intros s s' H; cbn [lindex_all] in H.
  - injection H as <-. reflexivity.
  - destruct (lindex s f) as [s1|] eqn:E; [|discriminate].
    rewrite (IH _ _ H). exact (lindex_resp _ _ _ E).
Qed.

Lemma lindex_keep_chunked s f s1 : lindex s f = Some s1 ->
  lx_resp s = false -> lx_chunked s = true -> lx_chunked s1 = true.
Proof.
  destruct f as [n v]. intros H Hr Hc. unfold lindex in H. rewrite Hr, Hc in H.
  cbn [andb negb] in H. lcases H; auto.
Qed.

Lemma lindex_all_keep_chunked fs : forall s s', lindex_all s fs = Some s' ->
  lx_resp s = false -> lx_chunked s = true -> lx_chunked s' = true.
Proof.
  induction fs as [|f fs IH]; intros s s' H Hr Hc; cbn [lindex_all] in H.
  - injection H as <-. exact Hc.
  - destruct (lindex s f) as [s1|] eqn:E; [|discriminate].
    apply (IH _ _ H); [rewrite (lindex_resp _ _ _ E); exact Hr|exact (lindex_keep_chunked _ _ _ E Hr Hc)].
Qed.

Lemma te_scan_chunked : te_scan false s_chunked = Some true.
Proof. vm_compute. reflexivity. Qed.

Lemma lindex_te_chunked s n s1 : bytes_eqb (lower n) s_transfer_encoding = true ->
  lindex s (n, s_chunked) = Some s1 -> lx_resp s = false -> lx_chunked s1 = true.
Proof.
  intros Hn H Hr. rewrite <- te_name in Hn. unfold lindex in H.
  rewrite Hn in H.
  destruct (bytes_eqb (lower n) s_content_length_l) eqn:Ec; [exfalso; exact (te_cl_names n Hn Ec)|].
  rewrite Hr in H. change (is_nil s_chunked) with false in H. rewrite te_scan_chunked in H.
  lcases H. reflexivity.
Qed.

Lemma lindex_all_te_chunked fs : forall s s', lindex_all s fs = Some s' ->
  lx_resp s = false -> field_values s_transfer_encoding fs = [s_chunked] -> lx_chunked s' = true.
Proof.
  induction fs as [|[n v] fs IH]; intros s s' H Hr Hv; cbn [lindex_all] in H; [discriminate|].
  destruct (lindex s (n, v)) as [s1|] eqn:E; [|discriminate].
  unfold field_values in Hv. cbn [filter fst] in Hv.
  destruct (bytes_eqb (lower n) s_transfer_encoding) eqn:En.
  - cbn [map snd] in Hv. injection Hv as -> Hnil.
    apply (lindex_all_keep_chunked _ _ _ H); [rewrite (lindex_resp _ _ _ E); exact Hr|].
    exact (lindex_te_chunked _ _ _ En E Hr).
  - apply (IH _ _ H); [rewrite (lindex_resp _ _ _ E); exact Hr|exact Hv].
Qed.

(** When llhttp accepts a request and an RFC profile accepts the same
    bytes, they agree on everything, the early upgrade exit included,
    unless the request carries a Transfer-Encoding other than the single
    value "chunked" (the shape of D18). *)
Theorem node_req_agree_te q x m u v fs s b tr r e rq r' c' :
  ll_req x = LAccept m u v fs s b tr r e -> Req q x rq r' c' ->
  req_method rq = m /\ req_target rq = u /\ v = Some (s_HTTP, fst (req_version rq), snd (req_version rq)) /\
  req_fields rq = fs /\
  (e <> MUpgrade \/ m = s_CONNECT \/ field_values s_transfer_encoding fs = [] \/
   field_values s_transfer_encoding fs = [s_chunked] ->
   req_body rq = b /\ req_trailers rq = tr /\ r' = r).
Proof.
  intros H HR. unfold ll_req in H.
  destruct (ll_reqline x) as [m0 u0 v0 x1| |] eqn:Erl; try discriminate.
  destruct (ll_headers lx0 x1) as [s0 fs0 x2| |] eqn:Eh; try discriminate.
  apply ll_reqline_back in Erl as (lead & w1 & t & -> & Hp & Hu & Hv).
  inversion HR as [x0 mq tq maj minor fsq x1q body trq x' forced close Hhead Hmaj Ht Hh _ Hb0 Hcl]; subst.
  destruct Hp as (Hl & Hm & Hw). apply mem_meth in Hm.
  assert (HL : all nocrlf (m0 ++ w1 ++ u0 ++ t)).
  { repeat (apply all_app; split).
    - eapply all_impl; [exact tch_nocrlf|exact (proj2 Hm)].
    - eapply all_impl; [exact sp_nocrlf|exact (proj2 Hw)].
    - eapply all_impl; [exact url_nocrlf|exact Hu].
    - destruct Hv as [[_ ->]|(w2 & p & d1 & d2 & _ & -> & _ & Hw2 & Hpr & H1 & H2)]; [constructor|].
      apply all_app. split; [eapply all_impl; [exact sp_nocrlf|exact (proj2 Hw2)]|].
      eapply all_impl; [exact url_nocrlf|exact (proj2 (ver_url p d1 d2 Hpr H1 H2))]. }
  assert (HL0 : m0 ++ w1 ++ u0 ++ t <> []) by (destruct Hm as [Hm0 _]; destruct m0; [congruence|discriminate]).
  replace (lead ++ m0 ++ w1 ++ u0 ++ t ++ [CR; LF] ++ x1) with (lead ++ (m0 ++ w1 ++ u0 ++ t) ++ CR :: LF :: x1) in Hhead
    by (rewrite <- !app_assoc; reflexivity).
  destruct (head_node q (S (length lead)) lead _ x1 _ _ _ (Nat.lt_succ_diag_r _) Hl HL HL0 Hhead) as (w0 & Hw0 & Hr & HF).
  apply (ReqLine_mono q lenient (profile_le_lenient q)) in Hr. apply reqline_exec_complete in Hr.
  destruct Hv as [[-> ->]|(w2 & p & d1 & d2 & -> & -> & Hu0 & Hw2 & Hpr & H1 & H2)].
  { rewrite app_nil_r, rl_exec_none in Hr by assumption. discriminate. }
  rewrite rl_exec_some in Hr by first [assumption | split; assumption | exact (ver_url p d1 d2 Hpr H1 H2)].
  destruct (matchb request_target u0 && matchb HTTP_version (p ++ [x2f; d1; x2e; d2])) eqn:Em; [|discriminate].
  apply andb_true_iff in Em as [_ Em].
  destruct (version_node p d1 d2 Hpr H1 H2 Em) as [Ep Ev']. rewrite Ev' in Hr. subst p.
  injection Hr as <- <- Emaj <-. rewrite Emaj in H.
  unfold ll_headers in Eh. destruct (ll_fields_back false _ _ _ _ _ _ _ Eh) as (fs1 & HX & Hi & Efs).
  cbn [rev app] in Efs. subst fs0.
  rewrite <- lpos_fields in HF.
  destruct (node_det q false _ _ _ HX _ _ _ _ HF) as (o & Ho & -> & ->). cbn in Ho. injection Ho as <-.
  change ([] ++ fs1) with fs1 in *.
  cbn [app req_method req_target req_version req_fields req_body req_trailers fst snd].
  pose proof (lindex_all_te _ _ _ Hi) as Ete. cbn [lx_te lx0 orb] in Ete.
  pose proof (lindex_all_cl _ _ _ Hi) as Ecl. cbn [lx_cl lx0] in Ecl.
  pose proof (lindex_all_chunked _ _ _ Hi (fun E => E)) as Ech.
  unfold ReqBody in Hb0. rewrite <- connect_name in Hb0.
  destruct (bytes_eqb m0 s_CONNECT_m) eqn:Ecn.
  - (* CONNECT: no content on both sides *)
    destruct Hb0 as (-> & -> & -> & _).
    replace ((lx_upg s0 && lx_cupg s0) || true) with true in H by (rewrite orb_true_r; reflexivity).
    cbn [andb orb] in H. injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
    repeat split; auto.
  - rename Hb0 into Hb. cbv zeta in H.
    rewrite orb_false_r in H.
    destruct (lx_upg s0 && lx_cupg s0) eqn:Eup.
    + (* an Upgrade request *)
      cbn [andb orb negb] in H.
      destruct (lx_chunked s0 || (0 <? match lx_cl s0 with Some n => n | None => 0 end)%N) eqn:Ehb.
      2: { injection H as <- <- <- <- <- <- <- <- <-.
           split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
           intros [C|[C|Cte]]; [congruence|subst m0; vm_compute in Ecn; discriminate|].
           assert (Hte : field_values s_transfer_encoding fs1 = []).
           { destruct Cte as [Cte|Cte]; [exact Cte|].
             rewrite (lindex_all_te_chunked _ _ _ Hi eq_refl Cte) in Ehb. discriminate. }
           apply orb_false_iff in Ehb as [_ Ehb].
           destruct (lx_cl s0) as [k|] eqn:Ek.
           - destruct Ecl as [[_ E]|(v1 & k' & Hcv & Hne & Hk & E)]; [discriminate|]. injection E as <-.
             assert (Hk0 : k = 0%N) by (apply N.ltb_ge in Ehb; lia). subst k.
             destruct (cl_scan_spec _ _ _ Hk) as [Hd Hv1].
             inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 _ Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst.
             + congruence.
             + rewrite Hcv, (cl_elems_digits v1 Hne Hd) in Hdec. inversion Hdec as [|? ? He1 _]; subst.
               unfold decimal_value in He1. change (N.to_nat 0) with 0 in Hv1. rewrite <- Hv1 in He1.
               destruct body; [auto|discriminate].
             + rewrite Hcv in Hcl1. discriminate.
           - destruct Ecl as [[Hcv _]|(v1 & k' & _ & _ & _ & E)]; [|discriminate].
             inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 | ? Hte1 Hcl1]; subst.
             + congruence.
             + rewrite Hcv in Hcl1. exfalso. apply Hcl1. reflexivity.
             + auto. }
      cbn [negb andb] in H.
      destruct (lx_chunked s0) eqn:Ec.
      * destruct (ll_chunked s0 x2) as [s1 b1 tr1 r1| |] eqn:Ec2; try discriminate.
        injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
        inversion Hb as [? ? ? ? Hte1 _ _ _ _ _ _ _ _ Hch | ? ? ? ? Hte1 | ? Hte1 _]; subst.
        -- destruct (ll_chunked_agree q _ _ _ _ _ _ _ _ _ _ Ec2 Hch) as (-> & -> & ->). auto.
        -- rewrite Hte1, (Ech eq_refl) in Ete. discriminate.
        -- rewrite Hte1, (Ech eq_refl) in Ete. discriminate.
      * destruct (lx_te s0) eqn:Et; [discriminate|].
        assert (Hte : field_values s_transfer_encoding fs1 = []) by
          (destruct (field_values s_transfer_encoding fs1); [reflexivity|discriminate]).
        clear Ehb.
        destruct (lx_cl s0) as [k|] eqn:Ek.
        -- destruct Ecl as [[_ E]|(v1 & k' & Hcv & Hne & Hk & E)]; [discriminate|]. injection E as <-.
           destruct ((k =? 0)%N) eqn:Ek0.
           { apply N.eqb_eq in Ek0. subst k. injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
             destruct (cl_scan_spec _ _ _ Hk) as [Hd Hv1].
             inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 _ Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst.
             - congruence.
             - rewrite Hcv, (cl_elems_digits v1 Hne Hd) in Hdec. inversion Hdec as [|? ? He1 _]; subst.
               unfold decimal_value in He1. change (N.to_nat 0) with 0 in Hv1. rewrite <- Hv1 in He1.
               destruct body; [auto|discriminate].
             - rewrite Hcv in Hcl1. discriminate. }
           destruct (length x2 <? N.to_nat k) eqn:Elen; [discriminate|].
           injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
           destruct (cl_scan_spec _ _ _ Hk) as [Hd Hv1].
           inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 _ Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst.
           ++ congruence.
           ++ rewrite Hcv, (cl_elems_digits v1 Hne Hd) in Hdec. inversion Hdec as [|? ? He1 _]; subst.
              unfold decimal_value in He1. change (N.to_nat 0) with 0 in Hv1. rewrite <- Hv1 in He1.
              rewrite He1, firstn_app_len, skipn_app_len. auto.
           ++ rewrite Hcv in Hcl1. discriminate.
        -- destruct Ecl as [[Hcv _]|(v1 & k' & _ & _ & _ & E)]; [|discriminate].
           replace ((0 =? 0)%N) with true in H by reflexivity.
           injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
           inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 | ? Hte1 Hcl1]; subst.
           ++ congruence.
           ++ rewrite Hcv in Hcl1. exfalso. apply Hcl1. reflexivity.
           ++ auto.
    + (* no Upgrade *)
      cbn [andb orb negb] in H.
      destruct (lx_chunked s0) eqn:Ec.
      * destruct (ll_chunked s0 x2) as [s1 b1 tr1 r1| |] eqn:Ec2; try discriminate.
        injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
        inversion Hb as [? ? ? ? Hte1 _ _ _ _ _ _ _ _ Hch | ? ? ? ? Hte1 | ? Hte1 _]; subst.
        -- destruct (ll_chunked_agree q _ _ _ _ _ _ _ _ _ _ Ec2 Hch) as (-> & -> & ->). auto.
        -- rewrite Hte1, (Ech eq_refl) in Ete. discriminate.
        -- rewrite Hte1, (Ech eq_refl) in Ete. discriminate.
      * destruct (lx_te s0) eqn:Et; [discriminate|].
        assert (Hte : field_values s_transfer_encoding fs1 = []) by
          (destruct (field_values s_transfer_encoding fs1); [reflexivity|discriminate]).
        destruct (lx_cl s0) as [k|] eqn:Ek.
        -- destruct Ecl as [[_ E]|(v1 & k' & Hcv & Hne & Hk & E)]; [discriminate|]. injection E as <-.
           destruct (cl_scan_spec _ _ _ Hk) as [Hd Hv1].
           destruct ((k =? 0)%N) eqn:Ek0.
           { apply N.eqb_eq in Ek0. subst k. injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
             inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 _ Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst.
             - congruence.
             - rewrite Hcv, (cl_elems_digits v1 Hne Hd) in Hdec. inversion Hdec as [|? ? He1 _]; subst.
               unfold decimal_value in He1. change (N.to_nat 0) with 0 in Hv1. rewrite <- Hv1 in He1.
               destruct body; [auto|discriminate].
             - rewrite Hcv in Hcl1. discriminate. }
           destruct (length x2 <? N.to_nat k) eqn:Elen; [discriminate|].
           injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
           inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 _ Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst.
           ++ congruence.
           ++ rewrite Hcv, (cl_elems_digits v1 Hne Hd) in Hdec. inversion Hdec as [|? ? He1 _]; subst.
              unfold decimal_value in He1. change (N.to_nat 0) with 0 in Hv1. rewrite <- Hv1 in He1.
              rewrite He1, firstn_app_len, skipn_app_len. auto.
           ++ rewrite Hcv in Hcl1. discriminate.
        -- destruct Ecl as [[Hcv _]|(v1 & k' & _ & _ & _ & E)]; [|discriminate].
           replace ((0 =? 0)%N) with true in H by reflexivity.
           injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
           inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 | ? Hte1 Hcl1]; subst.
           ++ congruence.
           ++ rewrite Hcv in Hcl1. exfalso. apply Hcl1. reflexivity.
           ++ auto.
Qed.

(** ** Part B. llhttp reads a message without looking past it

    Node.js hands llhttp one buffer per read ([NodeReq.node_feed]).  The
    model is a function of the whole input, so whether a split into reads
    matters is a property to prove: each run below, once it has stopped
    with a rest [r], stops in the same way on the bytes it consumed
    followed by anything ([*_indep]).  So a message that llhttp accepts
    from a longer input it also accepts from exactly its own bytes, and
    from its bytes followed by anything else. *)

Lemma rrun_indep f : forall st x m u v r, rrun f st x = QDone m u v r ->
  exists p, x = p ++ r /\ forall f' z, length p < f' -> rrun f' st (p ++ z) = QDone m u v z.
Proof.
  induction f as [|g IH]; intros st x m u v r H; [discriminate|].
  destruct x as [|c x']; [discriminate|]. cbn [rrun] in H.
  destruct (rstep st c) as [st'|m0 u0 v0|] eqn:Es; [|injection H as <- <- <- <-|discriminate].
  - destruct (IH _ _ _ _ _ _ H) as (p & -> & Hp). exists (c :: p). split; [reflexivity|].
    intros [|g'] z Hl; [cbn in Hl; lia|]. cbn [app rrun]. rewrite Es. apply Hp. cbn in Hl. lia.
  - exists [c]. split; [reflexivity|]. intros [|g'] z Hl; [cbn in Hl; lia|]. cbn [app rrun]. rewrite Es. reflexivity.
Qed.

Lemma ll_reqline_indep x m u v r : ll_reqline x = QDone m u v r ->
  exists p, x = p ++ r /\ forall z, ll_reqline (p ++ z) = QDone m u v z.
Proof.
  intros H. destruct (rrun_indep _ _ _ _ _ _ _ H) as (p & -> & Hp). exists p. split; [reflexivity|].
  intros z. apply Hp. rewrite length_app. lia.
Qed.

Lemma csrun_indep f : forall st x n r, csrun f st x = LnOk n r ->
  exists p, x = p ++ r /\ forall f' z, length p < f' -> csrun f' st (p ++ z) = LnOk n z.
Proof.
  induction f as [|g IH]; intros st x n r H; [discriminate|].
  destruct x as [|c x']; [discriminate|]. cbn [csrun] in H.
  destruct (cstep st c) as [st'|n0|] eqn:Es; [|injection H as <- <-|discriminate].
  - destruct (IH _ _ _ _ H) as (p & -> & Hp). exists (c :: p). split; [reflexivity|].
    intros [|g'] z Hl; [cbn in Hl; lia|]. cbn [app csrun]. rewrite Es. apply Hp. cbn in Hl. lia.
  - exists [c]. split; [reflexivity|]. intros [|g'] z Hl; [cbn in Hl; lia|]. cbn [app csrun]. rewrite Es. reflexivity.
Qed.

Lemma chunk_line_indep x n r : chunk_line x = LnOk n r ->
  exists p, x = p ++ r /\ forall z, chunk_line (p ++ z) = LnOk n z.
Proof.
  intros H. destruct (csrun_indep _ _ _ _ _ H) as (p & -> & Hp). exists p. split; [reflexivity|].
  intros z. apply Hp. rewrite length_app. lia.
Qed.

Lemma lrun_indep f : forall st s acc x s' fs r, lrun f st s acc x = HDone s' fs r ->
  exists p, x = p ++ r /\ forall f' z, length p < f' -> lrun f' st s acc (p ++ z) = HDone s' fs z.
Proof.
  induction f as [|g IH]; intros st s acc x s' fs r H; [discriminate|].
  destruct x as [|c x']; [discriminate|]. rewrite lrun_cons in H.
  enough (G : forall k s0 acc0, lgo g x' k s0 acc0 = HDone s' fs r ->
    exists p, x' = p ++ r /\ forall g' z, length p < g' -> lgo g' (p ++ z) k s0 acc0 = HDone s' fs z).
  { destruct (G _ _ _ H) as (p & -> & Hp). exists (c :: p). split; [reflexivity|].
    intros [|g'] z Hl; [cbn in Hl; lia|]. cbn [app]. rewrite lrun_cons. apply Hp. cbn in Hl. lia. }
  intros k. induction k as [st'| | |fl k IHk]; intros s0 acc0 Hk; cbn [lgo] in Hk |- *.
  - destruct (IH _ _ _ _ _ _ _ Hk) as (p & -> & Hp). exists p. split; [reflexivity|].
    intros g' z Hl. apply Hp. exact Hl.
  - injection Hk as <- <- <-. exists []. split; [reflexivity|]. intros g' z _. reflexivity.
  - discriminate.
  - destruct (lindex s0 fl) as [s1|]; [|discriminate].
    destruct (IHk _ _ Hk) as (p & -> & Hp). exists p. split; [reflexivity|]. exact Hp.
Qed.

Lemma ll_headers_indep s x s' fs r : ll_headers s x = HDone s' fs r ->
  exists p, x = p ++ r /\ forall z, ll_headers s (p ++ z) = HDone s' fs z.
Proof.
  intros H. destruct (lrun_indep _ _ _ _ _ _ _ _ H) as (p & -> & Hp). exists p. split; [reflexivity|].
  intros z. apply Hp. rewrite length_app. lia.
Qed.

Lemma is_prefix_app u v z : is_prefix u v = true -> is_prefix u (v ++ z) = true.
Proof.
  revert v. induction u as [|a u IH]; intros [|b v] H; cbn in H |- *; try reflexivity; try discriminate.
  apply andb_true_iff in H as [H1 H2]. rewrite H1. cbn. apply IH, H2.
Qed.

Lemma is_prefix_app_inv u v z : is_prefix u (v ++ z) = true -> length u <= length v -> is_prefix u v = true.
Proof.
  revert v. induction u as [|a u IH]; intros [|b v] H Hl; cbn in H, Hl |- *; try reflexivity; try lia.
  apply andb_true_iff in H as [H1 H2]. rewrite H1. cbn. apply IH; [exact H2|lia].
Qed.

Lemma skipn_app_le' {A} n (l1 l2 : list A) : n <= length l1 -> skipn n (l1 ++ l2) = skipn n l1 ++ l2.
Proof. intros H. rewrite skipn_app. replace (n - length l1) with 0 by lia. reflexivity. Qed.

Lemma firstn_app_le' {A} n (l1 l2 : list A) : n <= length l1 -> firstn n (l1 ++ l2) = firstn n l1.
Proof. intros H. rewrite firstn_app. replace (n - length l1) with 0 by lia. apply app_nil_r. Qed.

Lemma crun_indep f : forall s x s' b tr r, crun f s x = CDone s' b tr r ->
  exists p, x = p ++ r /\ forall f' z, length p < f' -> crun f' s (p ++ z) = CDone s' b tr z.
Proof.
  induction f as [|g IH]; intros s x s' b tr r H; [discriminate|].
  cbn [crun] in H.
  destruct (chunk_line x) as [n x1| |] eqn:Ec; try discriminate.
  destruct (chunk_line_indep _ _ _ Ec) as (p1 & -> & Hp1).
  destruct ((n =? 0)%N) eqn:En0.
  - destruct (ll_headers s x1) as [s2 tr2 r2| |] eqn:Eh; try discriminate.
    injection H as <- <- <- <-.
    destruct (ll_headers_indep _ _ _ _ _ Eh) as (p2 & -> & Hp2).
    exists (p1 ++ p2). split; [rewrite app_assoc; reflexivity|].
    intros [|g'] z Hl; [cbn in Hl; lia|]. cbn [crun].
    rewrite <- app_assoc, Hp1, En0, Hp2. reflexivity.
  - set (k := N.to_nat n) in *.
    destruct (length x1 <? k + 2) eqn:El.
    { destruct (is_prefix (skipn k x1) [CR; LF]); discriminate. }
    destruct (is_prefix [CR; LF] (skipn k x1)) eqn:Ep; [|discriminate].
    destruct (crun g s (skipn (k + 2) x1)) as [s3 b3 tr3 r3| |] eqn:Er; try discriminate.
    injection H as <- <- <- <-.
    destruct (IH _ _ _ _ _ _ Er) as (p3 & Ex3 & Hp3).
    apply Nat.ltb_ge in El.
    set (d := firstn (k + 2) x1).
    assert (Ex1 : x1 = d ++ p3 ++ r3).
    { rewrite <- Ex3. unfold d. symmetry. apply firstn_skipn. }
    assert (Hd : length d = k + 2) by (unfold d; rewrite length_firstn; lia).
    exists (p1 ++ d ++ p3). split; [rewrite Ex1, <- !app_assoc; reflexivity|].
    intros [|g'] z Hl; [cbn in Hl; lia|]. cbn [crun].
    rewrite <- app_assoc, Hp1, En0. fold k.
    rewrite <- (app_assoc d p3 z).
    assert (L : (length (d ++ p3 ++ z) <? k + 2) = false) by (apply Nat.ltb_ge; rewrite length_app; lia).
    rewrite L.
    assert (Sk : skipn k (d ++ p3 ++ z) = skipn k d ++ p3 ++ z) by (apply skipn_app_le'; lia).
    assert (Sk' : skipn k x1 = skipn k d ++ p3 ++ r3) by (rewrite Ex1; apply skipn_app_le'; lia).
    assert (Ld : length (skipn k d) = 2) by (rewrite length_skipn; lia).
    assert (Ep' : is_prefix [CR; LF] (skipn k d) = true).
    { rewrite Sk' in Ep. apply (is_prefix_app_inv _ _ _ Ep). cbn. lia. }
    rewrite Sk, (is_prefix_app _ _ _ Ep').
    assert (S2 : skipn (k + 2) (d ++ p3 ++ z) = p3 ++ z).
    { rewrite <- Hd. rewrite skipn_app_len. reflexivity. }
    rewrite S2, (Hp3 g' z) by (rewrite !length_app in Hl; lia).
    f_equal. rewrite Ex1. rewrite !firstn_app_le' by lia. reflexivity.
Qed.

Lemma ll_chunked_indep s x s' b tr r : ll_chunked s x = CDone s' b tr r ->
  exists p, x = p ++ r /\ forall z, ll_chunked s (p ++ z) = CDone s' b tr z.
Proof.
  intros H. destruct (crun_indep _ _ _ _ _ _ _ H) as (p & -> & Hp). exists p. split; [reflexivity|].
  intros z. apply Hp. rewrite length_app. lia.
Qed.

Theorem ll_req_indep x m u v fs s b tr r e : ll_req x = LAccept m u v fs s b tr r e ->
  exists p, x = p ++ r /\ forall z, ll_req (p ++ z) = LAccept m u v fs s b tr z e.
Proof.
  unfold ll_req. intros H.
  destruct (ll_reqline x) as [m0 u0 v0 x1| |] eqn:Erl; try discriminate.
  destruct (ll_reqline_indep _ _ _ _ _ Erl) as (p1 & -> & Hp1).
  destruct (ll_headers lx0 x1) as [s0 fs0 x2| |] eqn:Eh; try discriminate.
  destruct (ll_headers_indep _ _ _ _ _ Eh) as (p2 & -> & Hp2).
  cbv zeta in H |- *.
  enough (G : exists p3, x2 = p3 ++ r /\ forall z,
    (if ((lx_upg s0 && lx_cupg s0) || bytes_eqb m0 s_CONNECT_m) &&
        (bytes_eqb m0 s_CONNECT_m ||
         negb (lx_chunked s0 || (0 <? match lx_cl s0 with Some n => n | None => 0%N end)%N))
     then LAccept m0 u0 v0 fs0 s0 [] [] (p3 ++ z) MUpgrade
     else if lx_chunked s0 then
       match ll_chunked s0 (p3 ++ z) with
       | CDone s' b tr r => LAccept m0 u0 v0 fs0 s' b tr r
           (fin s' v0 ((lx_upg s0 && lx_cupg s0) || bytes_eqb m0 s_CONNECT_m))
       | CErr => LErr
       | CMore => LMore
       end
     else if lx_te s0 then LErr
     else if (match lx_cl s0 with Some n => n | None => 0%N end =? 0)%N
     then LAccept m0 u0 v0 fs0 s0 [] [] (p3 ++ z) (fin s0 v0 false)
     else if length (p3 ++ z) <? N.to_nat (match lx_cl s0 with Some n => n | None => 0%N end) then LMore
     else LAccept m0 u0 v0 fs0 s0 (firstn (N.to_nat (match lx_cl s0 with Some n => n | None => 0%N end)) (p3 ++ z)) []
            (skipn (N.to_nat (match lx_cl s0 with Some n => n | None => 0%N end)) (p3 ++ z))
            (fin s0 v0 ((lx_upg s0 && lx_cupg s0) || bytes_eqb m0 s_CONNECT_m))) =
    LAccept m u v fs s b tr z e).
  { destruct G as (p3 & -> & G). exists (p1 ++ p2 ++ p3). split; [rewrite !app_assoc; reflexivity|].
    intros z. rewrite <- !app_assoc, Hp1, Hp2. exact (G z). }
  destruct (((lx_upg s0 && lx_cupg s0) || bytes_eqb m0 s_CONNECT_m) &&
            (bytes_eqb m0 s_CONNECT_m ||
             negb (lx_chunked s0 || (0 <? match lx_cl s0 with Some n => n | None => 0%N end)%N))).
  { injection H as <- <- <- <- <- <- <- <- <-. exists []. split; [reflexivity|]. intros z. reflexivity. }
  destruct (lx_chunked s0).
  { destruct (ll_chunked s0 x2) as [s1 b1 tr1 r1| |] eqn:Ec; try discriminate.
    injection H as <- <- <- <- <- <- <- <- <-.
    destruct (ll_chunked_indep _ _ _ _ _ _ Ec) as (p3 & -> & Hp3).
    exists p3. split; [reflexivity|]. intros z. rewrite Hp3. reflexivity. }
  destruct (lx_te s0); [discriminate|].
  set (k := match lx_cl s0 with Some n => n | None => 0%N end) in *.
  destruct ((k =? 0)%N).
  { injection H as <- <- <- <- <- <- <- <- <-. exists []. split; [reflexivity|]. intros z. reflexivity. }
  destruct (length x2 <? N.to_nat k) eqn:El; [discriminate|].
  injection H as <- <- <- <- <- <- <- <- <-.
  apply Nat.ltb_ge in El.
  exists (firstn (N.to_nat k) x2). split; [symmetry; apply firstn_skipn|]. intros z.
  assert (Lf : length (firstn (N.to_nat k) x2) = N.to_nat k) by (rewrite length_firstn; lia).
  assert (L : (length (firstn (N.to_nat k) x2 ++ z) <? N.to_nat k) = false)
    by (apply Nat.ltb_ge; rewrite length_app; lia).
  rewrite L, firstn_app_le' by lia. rewrite firstn_firstn, Nat.min_id.
  rewrite <- Lf at 2. rewrite skipn_app_len. reflexivity.
Qed.


(** ** Part C. Node.js on the bytes a front end writes

    [upg_flag w]: the write carries an Upgrade field.  It is the only way
    a non-CONNECT write can make llhttp pause for upgrade. *)

Definition upg_flag (w : qwrite) : bool :=
  negb (is_nil_list (field_values s_upgrade_h (qw_fs w))).

Lemma lindex_upg_same s n v s1 : bytes_eqb (lower n) s_upgrade_h = false ->
  lindex s (n, v) = Some s1 -> lx_upg s1 = lx_upg s.
Proof. intros Hn H. unfold lindex in H. rewrite Hn in H. lcases H; reflexivity. Qed.

Lemma lindex_all_upg fs : forall s s', field_values s_upgrade_h fs = [] ->
  lindex_all s fs = Some s' -> lx_upg s' = lx_upg s.
Proof.
  induction fs as [|[n v] fs IH]; intros s s' Hv H; cbn [lindex_all] in H.
  - injection H as <-. reflexivity.
  - destruct (lindex s (n, v)) as [s1|] eqn:E; [|discriminate].
    unfold field_values in Hv. cbn [filter fst] in Hv.
    destruct (bytes_eqb (lower n) s_upgrade_h) eqn:En; [discriminate|].
    rewrite (IH _ _ Hv H). exact (lindex_upg_same _ _ _ _ En E).
Qed.

(** Where llhttp pauses for upgrade: CONNECT, or an Upgrade field. *)
Lemma ll_req_upgrade x m u v fs s b tr r :
  ll_req x = LAccept m u v fs s b tr r MUpgrade ->
  bytes_eqb m s_CONNECT_m = true \/ field_values s_upgrade_h fs <> [].
Proof.
  unfold ll_req. intros H.
  destruct (ll_reqline x) as [m0 u0 v0 x1| |]; try discriminate.
  destruct (ll_headers lx0 x1) as [s0 fs0 x2| |] eqn:Eh; try discriminate.
  destruct (proj1 (ll_headers_refines false lx0 x1 s0 fs0 x2 true) Eh) as [_ Hi].
  cbv zeta in H.
  assert (Emf : m0 = m /\ fs0 = fs).
  { destruct (_ && _); [injection H; auto|].
    destruct (lx_chunked s0); [destruct (ll_chunked s0 x2); try discriminate; injection H; auto|].
    destruct (lx_te s0); [discriminate|]. destruct (_ =? _)%N; [injection H; auto|].
    destruct (_ <? _); [discriminate|injection H; auto]. }
  destruct Emf as [<- <-].
  destruct (bytes_eqb m0 s_CONNECT_m) eqn:Ec; [left; reflexivity|].
  right. intros Hnil.
  pose proof (lindex_all_upg _ _ _ Hnil Hi) as Hu. cbn [lx_upg lx0] in Hu. rewrite Hu in H.
  cbn [andb orb] in H.
  destruct (lx_chunked s0); [destruct (ll_chunked s0 x2); try discriminate|].
  - unfold fin in H. destruct (keep _ _); discriminate.
  - destruct (lx_te s0); [discriminate|]. destruct (_ =? _)%N.
    + unfold fin in H. destruct (keep _ _); discriminate.
    + destruct (_ <? _); [discriminate|].
      unfold fin in H. destruct (keep _ _); discriminate.
Qed.

(** llhttp on one forwarded write followed by anything: if it accepts,
    it reads that write and stops at its end, and it pauses for upgrade
    only on a write with an Upgrade field.  Field values may hold CTL
    octets (llhttp rejects them, which is fine). *)
Definition node_ok (P : qwrite -> Prop) : Prop :=
  forall w y, P w ->
    match ll_req (qw_bytes w ++ y) with
    | LAccept m u _ _ _ b _ r e =>
        m = qw_m w /\ u = qw_t w /\ b = qw_body w /\ r = y /\ (e = MUpgrade -> upg_flag w = true)
    | _ => True
    end.

Lemma qfr_te fs fr body : qfr_ok fs fr body ->
  field_values s_transfer_encoding fs = [] \/ field_values s_transfer_encoding fs = [s_chunked].
Proof. destruct fr; cbn; intros H; [left; apply H|right; apply H]. Qed.

Theorem node_ok_ctl : node_ok qw_ok_ctl.
Proof.
  intros [hx m t fs fr body] y (Hx & Hok & Hfr). unfold qw_bytes.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (ll_req (qser hx m t fs fr body ++ y)) as [m' u' v' fs' s' b' tr' r' e| |] eqn:E; try exact I.
  pose proof (qser_roundtrip_ctl hx m t fs fr body y Hx Hok Hfr) as HR.
  destruct (node_req_agree_te _ _ _ _ _ _ _ _ _ _ _ _ _ _ E HR) as (Hm & Ht & _ & Hfs & Hb).
  cbn [req_method req_target req_fields req_body] in Hm, Ht, Hfs. subst m' u' fs'.
  destruct (Hb (or_intror (or_intror (qfr_te _ _ _ Hfr)))) as (Hb' & _ & Hr). cbn in Hb'.
  repeat split; auto.
  intros ->. unfold upg_flag. cbn [qw_fs].
  destruct (ll_req_upgrade _ _ _ _ _ _ _ _ _ E) as [Hc|Hu].
  - unfold qser_ok_ctl in Hok. rewrite connect_name in Hc. rewrite Hc in Hok.
    rewrite andb_false_r in Hok. discriminate.
  - destruct (field_values s_upgrade_h fs); [congruence|reflexivity].
Qed.

(** ** Part D. The Node.js read loop on a forwarded stream *)

Definition lview (msg : lmsg) : bytes * bytes * bytes :=
  let '(m, u, _, _, b) := msg in (m, u, b).

(** End offset of the [i]-th write in the stream. *)
Definition wend (ws : list qwrite) (i : nat) : nat := length (qstream (firstn (S i) ws)).

(** A write starts with a byte that is not CR or LF (its method). *)
Definition starts_ok (P : qwrite -> Prop) : Prop :=
  forall w, P w -> exists c q, qw_bytes w = c :: q /\ (byte_eqb c CR || byte_eqb c LF) = false.

Lemma starts_ok_ctl : starts_ok qw_ok_ctl.
Proof.
  intros [hx m t fs fr body] (_ & Hok & _). unfold qser_ok_ctl in Hok. cbn [qw_m qw_t qw_fs] in Hok.
  rewrite !andb_true_iff in Hok. destruct Hok as [[[[[Hm _] _] _] _] _].
  apply matchb_spec in Hm. destruct (method_nosep m Hm) as [Hne Hns].
  destruct m as [|c m']; [congruence|]. inversion Hns as [|? ? Hc _]; subst.
  exists c. eexists. split; [reflexivity|]. exact (nosep_crlf c Hc).
Qed.

Lemma ll_req_nil : ll_req [] = LMore.
Proof. reflexivity. Qed.

Lemma qstream_cons w ws : qstream (w :: ws) = qw_bytes w ++ qstream ws.
Proof. reflexivity. Qed.

Lemma qstream_app ws1 ws2 : qstream (ws1 ++ ws2) = qstream ws1 ++ qstream ws2.
Proof. unfold qstream. apply flat_map_app. Qed.

Lemma firstn_add {A} k n (l : list A) : firstn (k + n) l = firstn k l ++ firstn n (skipn k l).
Proof.
  revert l. induction k as [|k IH]; intros l; [reflexivity|].
  destruct l as [|a l]; [destruct n; reflexivity|]. cbn [Nat.add firstn skipn app]. rewrite IH. reflexivity.
Qed.

Lemma nth_error_skipn' {A} k i (l : list A) : nth_error (skipn k l) i = nth_error l (k + i).
Proof.
  revert l. induction k as [|k IH]; intros l; [reflexivity|].
  destruct l as [|a l]; [destruct i; reflexivity|]. cbn. apply IH.
Qed.

Lemma only_crlf_head c q z : (byte_eqb c CR || byte_eqb c LF) = false -> only_crlf (c :: q ++ z) = false.
Proof. intros H. cbn. rewrite H. reflexivity. Qed.

Section Loop.
  Variable P : qwrite -> Prop.
  Hypothesis HP : node_ok P.
  Hypothesis HS : starts_ok P.

  Lemma nloop_ok upg fuel : forall pend y z ws,
    Forall P ws -> (pend ++ y) ++ z = qstream ws -> length (pend ++ y) < fuel ->
    (pend = [] \/ ll_req pend = LMore) ->
    (upg = false -> forall i w, nth_error ws i = Some w -> upg_flag w = true ->
       length pend < wend ws i -> wend ws i <= length (pend ++ y) -> wend ws i = length (pend ++ y)) ->
    let '(ms, t, st) := NodeReq.nloop fuel upg (pend ++ y) in
    exists k, k <= length ws /\ map lview ms = map qw_view (firstn k ws) /\
      (st = None -> exists t', t = Some t' /\ t' ++ z = qstream (skipn k ws) /\ (t' = [] \/ ll_req t' = LMore)).
  Proof.
    induction fuel as [|f IH]; intros pend y z ws Hws Hx Hf Hp Hc; [cbn in Hf; lia|].
    set (x := pend ++ y) in *. cbn [NodeReq.nloop].
    destruct (only_crlf x) eqn:Ecr.
    { exists 0. split; [lia|]. split; [reflexivity|]. intros _. exists []. split; [reflexivity|].
      destruct x as [|c x']; [split; [exact Hx|left; reflexivity]|exfalso].
      destruct ws as [|w ws']; [discriminate|].
      inversion Hws as [|? ? Hw _]; subst. destruct (HS w Hw) as (c0 & q & Eq & Hc0).
      rewrite qstream_cons, Eq in Hx. cbn [app] in Hx. injection Hx as <- _.
      cbn in Ecr. rewrite Hc0 in Ecr. discriminate. }
    destruct (ll_req x) as [m u v fs s b tr r e| |] eqn:E.
    3: { exists 0. split; [lia|]. split; [reflexivity|]. intros _. eexists. split; [reflexivity|].
         split; [exact Hx|right; exact E]. }
    2: { exists 0. split; [lia|]. split; [reflexivity|]. intros H; discriminate. }
    destruct (ll_req_indep _ _ _ _ _ _ _ _ _ _ E) as (p & Ex & Hp').
    destruct ws as [|w ws']; [exfalso; destruct x; [rewrite ll_req_nil in E; discriminate|discriminate]|].
    inversion Hws as [|? ? Hw Hws']; subst.
    pose proof (HP w (qstream ws') Hw) as Hn.
    rewrite qstream_cons in Hx. rewrite Ex, <- app_assoc in Hx. rewrite <- Hx in Hn.
    rewrite (Hp' (r ++ z)) in Hn. destruct Hn as (-> & -> & -> & Hrz & Hup).
    assert (Ep : p = qw_bytes w).
    { rewrite <- Hrz in Hx. apply app_inv_tail in Hx. exact Hx. }
    subst p.
    assert (Hne : qw_bytes w <> []) by (destruct (HS w Hw) as (c0 & q & -> & _); discriminate).
    assert (Hlen : length pend < length (qw_bytes w)).
    { destruct Hp as [->|Hp]; [destruct (qw_bytes w); [congruence|cbn; lia]|].
      destruct (Nat.lt_ge_cases (length pend) (length (qw_bytes w))) as [L|L]; [exact L|exfalso].
      assert (Hpre : exists q, pend = qw_bytes w ++ q).
      { exists (firstn (length pend - length (qw_bytes w)) r).
        assert (Ex' : x = qw_bytes w ++ r) by exact Ex. unfold x in Ex'.
        apply (f_equal (firstn (length pend))) in Ex'.
        rewrite firstn_app_le' in Ex' by lia. rewrite firstn_all in Ex'.
        rewrite firstn_app in Ex'. rewrite firstn_all2 in Ex' by lia. exact Ex'. }
      destruct Hpre as (q & ->). rewrite Hp' in Hp. discriminate. }
    assert (Hw0 : wend (w :: ws') 0 = length (qw_bytes w)).
    { unfold wend. cbn [firstn qstream flat_map]. rewrite app_nil_r. reflexivity. }
    assert (Hlx : length x = length (qw_bytes w) + length r) by (rewrite Ex, length_app; reflexivity).
    destruct e.
    - (* the connection goes on: the next message starts at [r] *)
      specialize (IH [] r z ws' Hws' Hrz ltac:(cbn [app]; lia) (or_introl eq_refl)).
      assert (Hc' : upg = false -> forall i w', nth_error ws' i = Some w' -> upg_flag w' = true ->
                length (@nil byte) < wend ws' i -> wend ws' i <= length ([] ++ r) -> wend ws' i = length ([] ++ r)).
      { intros Hu i w' Hi Hf' Hl1 Hl2. cbn [app length] in *.
        assert (Ew : wend (w :: ws') (S i) = length (qw_bytes w) + wend ws' i).
        { unfold wend. cbn [firstn]. rewrite qstream_cons, length_app. reflexivity. }
        specialize (Hc Hu (S i) w' Hi Hf'). rewrite Ew in Hc. fold x in Hc. lia. }
      specialize (IH Hc'). cbn [app] in IH.
      destruct (NodeReq.nloop f upg r) as [[ms t] st].
      destruct IH as (k & Hk & Hv & Ht).
      exists (S k). split; [cbn; lia|]. split; [cbn [map firstn]; rewrite Hv; reflexivity|].
      intros Hs. destruct (Ht Hs) as (t' & -> & Ht' & Hl). exists t'. split; [reflexivity|].
      split; [exact Ht'|exact Hl].
    - exists 1. split; [cbn; lia|]. split; [reflexivity|]. intros H; discriminate.
    - destruct upg.
      + exists 1. split; [cbn; lia|]. split; [reflexivity|]. intros H; discriminate.
      + exists 1. split; [cbn; lia|]. split; [reflexivity|]. intros _. exists []. split; [reflexivity|].
        split; [|left; reflexivity].
        specialize (Hc eq_refl 0 w eq_refl (Hup eq_refl)). rewrite Hw0 in Hc. fold x in Hc.
        assert (Hr : r = []) by (destruct r; [reflexivity|cbn in Hlx; lia]).
        subst r. exact Hrz.
  Qed.

  (** No upgrade write ends strictly inside a read.  [base] is the
      length of what was kept from earlier reads. *)
  Definition cuts_ok (ws : list qwrite) (base : nat) (reads : list bytes) : Prop :=
    forall i w, nth_error ws i = Some w -> upg_flag w = true ->
    forall j, base + length (concat (firstn j reads)) < wend ws i ->
              wend ws i <= base + length (concat (firstn (S j) reads)) ->
              wend ws i = base + length (concat (firstn (S j) reads)).

  Lemma wend_skipn ws k i : k <= length ws ->
    wend ws (k + i) = length (qstream (firstn k ws)) + wend (skipn k ws) i.
  Proof.
    intros Hk. unfold wend. replace (S (k + i)) with (k + S i) by lia.
    rewrite firstn_add, qstream_app, length_app. reflexivity.
  Qed.

  Lemma feed_ok upg reads : forall pend z ws,
    Forall P ws -> pend ++ concat reads ++ z = qstream ws ->
    (pend = [] \/ ll_req pend = LMore) ->
    (upg = false -> cuts_ok ws (length pend) reads) ->
    exists k, k <= length ws /\ map lview (fst (NodeReq.node_feed upg pend reads)) = map qw_view (firstn k ws).
  Proof.
    induction reads as [|y ys IH]; intros pend z ws Hws Hx Hp Hc.
    { exists 0. split; [lia|]. reflexivity. }
    cbn [NodeReq.node_feed].
    pose proof (nloop_ok upg (S (length (pend ++ y))) pend y (concat ys ++ z) ws Hws
                  ltac:(rewrite <- app_assoc; cbn [concat] in Hx; rewrite <- app_assoc in Hx; exact Hx) ltac:(lia) Hp) as L.
    assert (Hc0 : upg = false -> forall i w, nth_error ws i = Some w -> upg_flag w = true ->
       length pend < wend ws i -> wend ws i <= length (pend ++ y) -> wend ws i = length (pend ++ y)).
    { intros Hu i w Hi Hf L1 L2. specialize (Hc Hu i w Hi Hf 0).
      cbn [firstn concat app length] in Hc. rewrite app_nil_r in Hc. rewrite length_app in *. apply Hc; lia. }
    specialize (L Hc0).
    destruct (NodeReq.nloop _ upg (pend ++ y)) as [[ms t] st].
    destruct L as (k & Hk & Hv & Ht).
    destruct st as [st|].
    { exists k. split; [exact Hk|exact Hv]. }
    destruct (Ht eq_refl) as (t' & -> & Ht' & Hl).
    assert (Hsplit : qstream ws = qstream (firstn k ws) ++ qstream (skipn k ws))
      by (rewrite <- qstream_app, firstn_skipn; reflexivity).
    assert (Hlen : length pend + length y = length (qstream (firstn k ws)) + length t').
    { pose proof (f_equal (@length byte) Hx) as E1. rewrite Hsplit, <- Ht' in E1.
      rewrite !length_app in E1. cbn [concat] in E1. rewrite length_app in E1. lia. }
    assert (Hc' : upg = false -> cuts_ok (skipn k ws) (length t') ys).
    { intros Hu i w Hi Hf j L1 L2.
      rewrite nth_error_skipn' in Hi.
      pose proof (wend_skipn ws k i Hk) as Ew.
      specialize (Hc Hu (k + i) w Hi Hf (S j)).
      change (concat (firstn (S j) (y :: ys))) with (y ++ concat (firstn j ys)) in Hc.
      change (concat (firstn (S (S j)) (y :: ys))) with (y ++ concat (firstn (S j) ys)) in Hc.
      rewrite !length_app in Hc. rewrite Ew in Hc. set (c := length (qstream (firstn k ws))) in *. set (e := wend (skipn k ws) i) in *. set (a := length (concat (firstn j ys))) in *. set (a2 := length (concat (firstn (S j) ys))) in *. unfold bytes in *. specialize (Hc ltac:(lia) ltac:(lia)). lia. }
    destruct (IH t' z (skipn k ws) ltac:(rewrite <- (firstn_skipn k ws) in Hws; apply Forall_app in Hws; exact (proj2 Hws)) Ht' Hl Hc') as (k' & Hk' & Hv').
    destruct (NodeReq.node_feed upg t' ys) as [ms' st'] eqn:Ef. cbn [fst] in Hv' |- *.
    exists (k + k'). split; [rewrite length_skipn in Hk'; lia|].
    rewrite map_app, Hv, Hv', firstn_add, map_app. reflexivity.
  Qed.

  (** The Node.js read loop on a stream of forwarded writes, cut into
      reads in any way: the requests it hands the application are a
      prefix of the forwarded ones.  With an [upgrade] listener
      ([upg = true]) this holds for every split; without one it holds
      when no write with an Upgrade field ends strictly inside a read. *)
  Theorem node_reads_prefix upg ws reads z :
    Forall P ws -> concat reads ++ z = qstream ws ->
    (upg = false -> cuts_ok ws 0 reads) ->
    exists k, k <= length ws /\ map lview (NodeReq.node_msgs upg reads) = map qw_view (firstn k ws).
  Proof.
    intros Hws Hx Hc. unfold NodeReq.node_msgs.
    exact (feed_ok upg reads [] z ws Hws Hx (or_introl eq_refl) Hc).
  Qed.

  (** When no forwarded write carries an Upgrade field, every split. *)
  Corollary node_reads_prefix_noupg upg ws reads z :
    Forall P ws -> Forall (fun w => upg_flag w = false) ws -> concat reads ++ z = qstream ws ->
    exists k, k <= length ws /\ map lview (NodeReq.node_msgs upg reads) = map qw_view (firstn k ws).
  Proof.
    intros Hws Hn Hx. apply (node_reads_prefix upg ws reads z Hws Hx).
    intros _ i w Hi Hf. exfalso.
    apply nth_error_In in Hi. rewrite Forall_forall in Hn. rewrite (Hn w Hi) in Hf. discriminate.
  Qed.
End Loop.

Lemma node_ok_mono (P Q : qwrite -> Prop) : (forall w, P w -> Q w) -> node_ok Q -> node_ok P.
Proof. intros H HQ w y Hw. exact (HQ w y (H w Hw)). Qed.

Lemma starts_ok_mono (P Q : qwrite -> Prop) : (forall w, P w -> Q w) -> starts_ok Q -> starts_ok P.
Proof. intros H HQ w Hw. exact (HQ w (H w Hw)). Qed.

(** ** Part E. nginx in front of Node.js *)

Lemma field_values_app nm a b : field_values nm (a ++ b) = field_values nm a ++ field_values nm b.
Proof. unfold field_values. rewrite filter_app, map_app. reflexivity. Qed.

Lemma qser_ok_dev_strict m t fs : qser_ok_dev m t fs = true ->
  matchb request_target t = true -> target_ok strict m t = true -> qser_ok_ctl m t fs = true.
Proof.
  unfold qser_ok_dev, qser_ok_ctl. rewrite !andb_true_iff, orb_true_iff, !andb_true_iff.
  intros [[[[Hm _] Hfs] Hho] Hcn] Ht Htg. repeat split; assumption.
Qed.

(** *** The default configuration, and the keep-alive one

    [Pair.ngx_fwd] is [ngx_http_proxy_create_request] with the client's
    Connection, Upgrade and the other hop-by-hop fields dropped.  nginx's
    own default adds "Connection: close"; the usual upstream keep-alive
    configuration ([proxy_set_header Connection ""]) adds nothing.  Both
    are covered by [ngx_fwd_x] below; here the field values may hold the
    CTL octets nginx passes on ([Pair.ngx_ctl_value_uncovered]). *)
Definition ngx_front_ctl (w : qwrite) : Prop :=
  exists hostv buffering part m t fs chunked body,
    w = Pair.ngx_fwd hostv buffering part m t fs chunked body /\
    ngx_fwd_ok_dev hostv m t fs = true /\
    matchb request_target t = true /\ target_ok strict m t = true /\
    (chunked && negb buffering = true -> concat (part body) = body).

Lemma ngx_front_ctl_ok w : ngx_front_ctl w -> qw_ok_ctl w.
Proof.
  intros (hostv & buffering & part & m & t & fs & chunked & body & -> & Hok & Ht & Htg & Hp).
  destruct (ngx_fwd_dev_is_qser hostv buffering part m t fs chunked body Hok Hp) as ((Hx & Hq & Hfr) & Hm & Ht' & _).
  split; [exact Hx|split; [|exact Hfr]].
  apply qser_ok_dev_strict; [exact Hq|rewrite Ht'; exact Ht|rewrite Hm, Ht'; exact Htg].
Qed.

Lemma ngx_front_ctl_wider w : Pair.ngx_front w -> ngx_front_ctl w.
Proof.
  intros (hostv & buffering & part & m & t & fs & chunked & body & -> & Hok & Hp).
  exists hostv, buffering, part, m, t, fs, chunked, body. split; [reflexivity|].
  split; [apply ngx_fwd_ok_dev_wider; exact Hok|].
  unfold Pair.ngx_fwd_ok in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[[_ Ht] Htg] _] _] _] _]. auto.
Qed.

Lemma ngx_fwd_noupg hostv buffering part m t fs chunked body :
  upg_flag (Pair.ngx_fwd hostv buffering part m t fs chunked body) = false.
Proof.
  assert (H : field_values s_upgrade_h (Pair.drop_names Pair.ngx_req_hidden fs) = []).
  { apply Pair.drop_names_values. reflexivity. }
  unfold upg_flag, Pair.ngx_fwd. destruct (chunked && negb buffering); cbn [qw_fs];
    rewrite !(Pair.fv_cons_other s_upgrade_h) by reflexivity; rewrite H; reflexivity.
Qed.

Lemma ngx_front_ctl_noupg w : ngx_front_ctl w -> upg_flag w = false.
Proof. intros (? & ? & ? & ? & ? & ? & ? & ? & -> & _). apply ngx_fwd_noupg. Qed.

(** nginx in front, Node.js behind, every split of the forwarded bytes
    into reads, with or without an [upgrade] listener: the requests the
    Node.js application gets are a prefix of the ones nginx forwarded.
    D16 and D18 cannot arise: nginx drops the client's Upgrade and
    Connection, and writes Transfer-Encoding only as the single value
    "chunked". *)
Theorem pair_ngx_node_reads upg ws reads z :
  Forall ngx_front_ctl ws -> concat reads ++ z = qstream ws ->
  exists k, k <= length ws /\ map lview (NodeReq.node_msgs upg reads) = map qw_view (firstn k ws).
Proof.
  intros Hws Hx.
  apply (node_reads_prefix_noupg ngx_front_ctl
           (node_ok_mono _ _ ngx_front_ctl_ok node_ok_ctl)
           (starts_ok_mono _ _ ngx_front_ctl_ok starts_ok_ctl) upg ws reads z Hws); [|exact Hx].
  eapply Forall_impl; [|exact Hws]. exact ngx_front_ctl_noupg.
Qed.

(** *** The WebSocket configuration

    nginx's documented WebSocket set-up passes the client's Upgrade on and
    sets Connection:
      [proxy_set_header Upgrade $http_upgrade;]
      [proxy_set_header Connection "upgrade";] (or [$connection_upgrade]
      from a [map], which gives "close" when there is no Upgrade).
    A header whose value is empty is not sent.  [ngx_fwd_x cv uv] adds
    "Connection: cv" and "Upgrade: uv" to [Pair.ngx_fwd]; [cv = Some
    "close"], [uv = None] is nginx's default configuration. *)
Definition conn_hdr (v : bytes) : field := (Llhttp.s2b "Connection", v).
Definition upg_hdr (v : bytes) : field := (Llhttp.s2b "Upgrade", v).
Definition opt_f (f : bytes -> field) (o : option bytes) : list field :=
  match o with Some v => [f v] | None => [] end.
Definition ngx_extra (cv uv : option bytes) : list field := opt_f conn_hdr cv ++ opt_f upg_hdr uv.

Definition ngx_fwd_x (cv uv : option bytes) hostv buffering part m t fs chunked body : qwrite :=
  let w := Pair.ngx_fwd hostv buffering part m t fs chunked body in
  mkQw (qw_hx w) (qw_m w) (qw_t w) (ngx_extra cv uv ++ qw_fs w) (qw_fr w) (qw_body w).

Definition ngx_front_x (w : qwrite) : Prop :=
  exists cv uv hostv buffering part m t fs chunked body,
    w = ngx_fwd_x cv uv hostv buffering part m t fs chunked body /\
    forallb field_ok_ctl (ngx_extra cv uv) = true /\
    ngx_front_ctl (Pair.ngx_fwd hostv buffering part m t fs chunked body).

Lemma ngx_extra_values cv uv nm :
  nm = s_host \/ nm = s_content_length \/ nm = s_transfer_encoding -> field_values nm (ngx_extra cv uv) = [].
Proof. intros [ H | [ H | H ] ]; subst nm; destruct cv, uv; reflexivity. Qed.

Lemma qw_ok_ctl_extra hx m t ex fs fr body :
  qw_ok_ctl (mkQw hx m t fs fr body) -> forallb field_ok_ctl ex = true ->
  (forall nm, nm = s_host \/ nm = s_content_length \/ nm = s_transfer_encoding -> field_values nm ex = []) ->
  qw_ok_ctl (mkQw hx m t (ex ++ fs) fr body).
Proof.
  unfold qw_ok_ctl. intros (Hx & Hq & Hfr) Hex Hv. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  split; [exact Hx|split].
  - unfold qser_ok_ctl in *. rewrite forallb_app, Hex. cbn [andb].
    unfold host_ok in *. rewrite field_values_app, (Hv s_host (or_introl eq_refl)). cbn [app]. exact Hq.
  - destruct fr as [|cs tr]; cbn [qfr_ok] in *.
    + rewrite !field_values_app, (Hv s_transfer_encoding (or_intror (or_intror eq_refl))).
      destruct Hfr as [Hte Hcl]. split; [exact Hte|].
      unfold cl_ok in *. rewrite field_values_app, (Hv s_content_length (or_intror (or_introl eq_refl))). exact Hcl.
    + rewrite !field_values_app, (Hv s_transfer_encoding (or_intror (or_intror eq_refl))),
              (Hv s_content_length (or_intror (or_introl eq_refl))). exact Hfr.
Qed.

Lemma ngx_front_x_ok w : ngx_front_x w -> qw_ok_ctl w.
Proof.
  intros (cv & uv & hostv & buffering & part & m & t & fs & chunked & body & -> & Hex & Hc).
  pose proof (ngx_front_ctl_ok _ Hc) as H. unfold ngx_fwd_x.
  destruct (Pair.ngx_fwd hostv buffering part m t fs chunked body) as [hx m' t' fs' fr body'].
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  apply qw_ok_ctl_extra; [exact H|exact Hex|apply ngx_extra_values].
Qed.

Lemma ngx_front_ctl_x w : ngx_front_ctl w -> ngx_front_x w.
Proof.
  intros Hc. pose proof Hc as (hostv & buffering & part & m & t & fs & chunked & body & -> & _).
  exists None, None, hostv, buffering, part, m, t, fs, chunked, body. split; [|split; [reflexivity|exact Hc]].
  unfold ngx_fwd_x. destruct (Pair.ngx_fwd _ _ _ _ _ _ _ _). reflexivity.
Qed.

(** With an [upgrade] listener on the Node.js side (a WebSocket server):
    every split.  Node.js stops reading HTTP at the first Upgrade request
    and hands the rest to the listener; everything before is what nginx
    forwarded. *)
Theorem pair_ngx_ws_node_listener ws reads z :
  Forall ngx_front_x ws -> concat reads ++ z = qstream ws ->
  exists k, k <= length ws /\ map lview (NodeReq.node_msgs true reads) = map qw_view (firstn k ws).
Proof.
  intros Hws Hx.
  apply (node_reads_prefix ngx_front_x
           (node_ok_mono _ _ ngx_front_x_ok node_ok_ctl)
           (starts_ok_mono _ _ ngx_front_x_ok starts_ok_ctl) true ws reads z Hws Hx).
  discriminate.
Qed.

(** Without a listener (a plain [http.Server] behind a location that has
    the WebSocket headers): when no forwarded Upgrade request ends
    strictly inside a read.  [ngx_ws_split_smuggles] shows the condition
    cannot be dropped. *)
Theorem pair_ngx_ws_node_cuts ws reads z :
  Forall ngx_front_x ws -> concat reads ++ z = qstream ws -> cuts_ok ws 0 reads ->
  exists k, k <= length ws /\ map lview (NodeReq.node_msgs false reads) = map qw_view (firstn k ws).
Proof.
  intros Hws Hx Hc.
  exact (node_reads_prefix ngx_front_x
           (node_ok_mono _ _ ngx_front_x_ok node_ok_ctl)
           (starts_ok_mono _ _ ngx_front_x_ok starts_ok_ctl) false ws reads z Hws Hx (fun _ => Hc)).
Qed.

(** *** The condition of [pair_ngx_ws_node_cuts] is needed

    nginx with the WebSocket headers forwards an Upgrade request that
    has a body, then (on the same kept-alive upstream connection) another
    client's POST whose body is an HTTP request.  Node.js without an
    upgrade listener answers the first request as soon as its header
    section is parsed (the 'request' event comes before the body), so
    nginx may send the second request before Node.js has read the end of
    the first body.  Then one read holds the end of the first body and
    the header section of the second request: Node.js drops the rest of
    that read after the Upgrade request (D16) and parses the next read,
    the second body, as a request of its own. *)

Definition ws_hostv : bytes := Llhttp.s2b "b".
Definition ws_body1 : bytes := Llhttp.s2b "hello".
Definition ws_smuggled : bytes := Llhttp.req_of ["GET /admin HTTP/1.1"; "Host: a"] [].

Definition ws_w1 : qwrite :=
  ngx_fwd_x (Some (Llhttp.s2b "upgrade")) (Some (Llhttp.s2b "websocket")) ws_hostv true (fun b => [b])
    (Llhttp.s2b "POST") (Llhttp.s2b "/u")
    [(Llhttp.s2b "Host", Llhttp.s2b "a"); (Llhttp.s2b "Upgrade", Llhttp.s2b "websocket")] false ws_body1.

Definition ws_w2 : qwrite :=
  ngx_fwd_x (Some (Llhttp.s2b "upgrade")) None ws_hostv true (fun b => [b])
    (Llhttp.s2b "POST") (Llhttp.s2b "/p") [(Llhttp.s2b "Host", Llhttp.s2b "a")] false ws_smuggled.

Definition ws_cut1 : nat := length (qw_bytes ws_w1) - 3.
Definition ws_head2 : bytes := firstn (length (qw_bytes ws_w2) - length ws_smuggled) (qw_bytes ws_w2).
Definition ws_reads : list bytes :=
  [firstn ws_cut1 (qw_bytes ws_w1); skipn ws_cut1 (qw_bytes ws_w1) ++ ws_head2; ws_smuggled].

Lemma ws_front : Forall ngx_front_x [ws_w1; ws_w2].
Proof.
  repeat constructor.
  - eexists _, _, ws_hostv, true, (fun b => [b]), _, _, _, false, _. split; [reflexivity|].
    split; [vm_compute; reflexivity|].
    eexists ws_hostv, true, (fun b => [b]), _, _, _, false, _. split; [reflexivity|].
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    discriminate.
  - eexists _, _, ws_hostv, true, (fun b => [b]), _, _, _, false, _. split; [reflexivity|].
    split; [vm_compute; reflexivity|].
    eexists ws_hostv, true, (fun b => [b]), _, _, _, false, _. split; [reflexivity|].
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    discriminate.
Qed.

Lemma ws_reads_stream : concat ws_reads = qstream [ws_w1; ws_w2].
Proof. vm_compute. reflexivity. Qed.

Theorem ngx_ws_split_smuggles :
  Forall ngx_front_x [ws_w1; ws_w2] /\ concat ws_reads = qstream [ws_w1; ws_w2] /\
  map lview (NodeReq.node_msgs false ws_reads) =
    [(Llhttp.s2b "POST", Llhttp.s2b "/u", ws_body1); (Llhttp.s2b "GET", Llhttp.s2b "/admin", [])] /\
  ~ (exists k, map lview (NodeReq.node_msgs false ws_reads) = map qw_view (firstn k [ws_w1; ws_w2])).
Proof.
  split; [exact ws_front|]. split; [exact ws_reads_stream|].
  assert (E : map lview (NodeReq.node_msgs false ws_reads) =
    [(Llhttp.s2b "POST", Llhttp.s2b "/u", ws_body1); (Llhttp.s2b "GET", Llhttp.s2b "/admin", [])])
    by (vm_compute; reflexivity).
  split; [exact E|]. rewrite E. intros [k Hk].
  destruct k as [|[|[|k]]]; vm_compute in Hk; discriminate.
Qed.

(** The same reads with an [upgrade] listener: Node.js stops at the first
    request (as [pair_ngx_ws_node_listener] says it must). *)
Example ngx_ws_split_listener :
  map lview (NodeReq.node_msgs true ws_reads) = [(Llhttp.s2b "POST", Llhttp.s2b "/u", ws_body1)].
Proof. vm_compute. reflexivity. Qed.

(** And the same two writes, each read on its own (the end of the
    Upgrade request is a read boundary): both requests, as forwarded. *)
Example ngx_ws_aligned :
  map lview (NodeReq.node_msgs false [qw_bytes ws_w1; qw_bytes ws_w2]) = map qw_view [ws_w1; ws_w2].
Proof. vm_compute. reflexivity. Qed.

(** ** Part F. Node.js in front of nginx

    Node.js is not a proxy by itself: an application reads the request
    with llhttp and writes a new one with [http.request].  Node's
    [OutgoingMessage] writes the header list it is given and the body it
    is piped: chunked when the given Transfer-Encoding says chunked,
    otherwise raw, and it does not check the body against a given
    Content-Length ([strictContentLength] is off by default).  So the
    framing nginx sees is whatever the application put in the header
    list.  When that list frames the piped body (a Content-Length equal to
    the body length, or "Transfer-Encoding: chunked" alone), the write is
    a [qser] in the class [qw_ok_ctl], and nginx as a back end reads
    exactly the forwarded requests. *)
Theorem pair_node_ngx lim fuel ws :
  Forall qw_ok_ctl ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on qw_ok_ctl); [|exact H].
  apply (faithful_on_mono _ qw_ok_dev); [exact qw_ok_ctl_dev|apply faithful_dev_ngx].
Qed.

(** The side condition is the application's: a header list whose
    Content-Length is not the length of the body Node.js pipes is not a
    [qser], and nginx frames by the header, not by what the application
    meant.  [node_cl_mismatch]: Content-Length 0 with a non-empty piped
    body; nginx reads the body as the next request. *)
Definition nm_w : bytes :=
  Llhttp.req_of ["DELETE /x HTTP/1.1"; "Host: a"; "Content-Length: 0"] [] ++ ws_smuggled.

Example node_cl_mismatch :
  be_stream (be_ngx 100) 3 nm_w =
    [(Llhttp.s2b "DELETE", Llhttp.s2b "/x", []); (Llhttp.s2b "GET", Llhttp.s2b "/admin", [])].
Proof. vm_compute. reflexivity. Qed.
