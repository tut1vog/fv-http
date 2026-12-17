(** * W07: HAProxy as the back end of the composed execution

    [ChainTrace] and [ChainBatch] take any back end that is
    [faithful_tr] and [accept_stable].  [HapFull.hap_full_mr] was known
    faithful on whole carriers ([hap_full_exact_sp]); trace safety needs
    in addition that a request HAProxy takes from the bytes delivered so
    far it takes from any extension of them.  This file proves that
    ([hap_req_app], [hap_full_stable]) from the HAProxy model's own
    refinement theorems ([hap_reqline_refines], [hap_headers_refines],
    [hap_chunked_refines]): each relational form is closed under
    appending bytes after the part it consumed.

    Then the HAProxy instances: one hop ([hap_trace_safe]), and the chain
    front end -> nginx -> HAProxy as one execution ([ngx_hap_chain_trace],
    [ngx_hap_chain_semantic] over [W_e2e hostv] /
    [N_chain keep_hap], [ngx_hap_chain_batch]).  That the real HAProxy
    parses as [hap_req] does stays an external assumption (X7). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd Pair ReqFwdSp Prefix
  CompSpec CompStream CompRefine CompTrace Middle RelayClose InstH1 SpFull NgxFull NgxPolicy NgxE2E
  ScopeCompose ClosePolicy ChainTrace ChainBatch.
From FvHttp Require Import HapReqLine HapHeaders HapChunked HapReq HapFull.
Import ListNotations.

(** ** Appending after what was consumed *)

Lemma pline_app p pos x y c x1 : pline p pos x = LOk c x1 -> pline p pos (x ++ y) = LOk c (x1 ++ y).
Proof. unfold pline. apply line_app_ok. Qed.

Lemma fields_app p pos cur first x fs x' y :
  Fields p pos cur first x fs x' -> Fields p pos cur first (x ++ y) fs (x' ++ y).
Proof.
  induction 1.
  - eapply F_end; [apply pline_app|]; eassumption.
  - eapply F_field; [apply pline_app; eassumption|eassumption|eassumption|exact IHFields].
  - eapply F_field_ws; [eassumption|apply pline_app; eassumption|eassumption|eassumption|eassumption|eassumption|exact IHFields].
  - eapply F_ws_line; [eassumption|apply pline_app; eassumption|eassumption|exact IHFields].
  - eapply F_obs_fold; [eassumption|apply pline_app; eassumption|eassumption|exact IHFields].
Qed.

Lemma hap_reqline_app x rl x1 y : hap_reqline x = QDone rl x1 -> hap_reqline (x ++ y) = QDone rl (x1 ++ y).
Proof.
  intros H. apply hap_reqline_refines in H. apply hap_reqline_refines.
  destruct H as (lead & m & w1 & u & w2 & v & eol & -> & H).
  exists lead, m, w1, u, w2, v, eol. split; [|exact H]. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma hap_headers_app tlr s x s' fs r y :
  hap_headers tlr s x = HDone s' fs r -> hap_headers tlr s (x ++ y) = HDone s' fs (r ++ y).
Proof.
  intros H. apply (hap_headers_refines tlr s x s' fs r false) in H. destruct H as (fs0 & HF & Hi).
  apply (hap_headers_refines tlr s (x ++ y) s' fs (r ++ y) false). exists fs0. split; [|exact Hi].
  apply fields_app, HF.
Qed.

Lemma cline_app x hs ext z y : CLine x hs ext z -> CLine (x ++ y) hs ext (z ++ y).
Proof. intros (E & H). split; [apply line_app_ok, E|exact H]. Qed.

Lemma hapchunked_app x b tr r y : HapChunked x b tr r -> HapChunked (x ++ y) b tr (r ++ y).
Proof.
  induction 1.
  - eapply HC_last; [apply cline_app; eassumption|eassumption|apply fields_app; eassumption|eassumption|eassumption].
  - eapply HC_chunk; [apply cline_app; eassumption|eassumption|eassumption| |exact IHHapChunked].
    subst x1. rewrite <- app_assoc. reflexivity.
Qed.

Lemma hap_chunked_app x b tr r y : hap_chunked x = CDone b tr r -> hap_chunked (x ++ y) = CDone b tr (r ++ y).
Proof. intros H. apply hap_chunked_refines in H. apply hap_chunked_refines, hapchunked_app, H. Qed.

Theorem hap_req_app x m u v fs b tr r c y :
  hap_req x = RAccept m u v fs b tr r c -> hap_req (x ++ y) = RAccept m u v fs b tr (r ++ y) c.
Proof.
  unfold hap_req.
  destruct (hap_reqline x) as [[[m0 u0] v0] x1| |] eqn:L; try discriminate.
  rewrite (hap_reqline_app _ _ _ y L).
  destruct (hap_headers false ix0 x1) as [s fs0 x2| |] eqn:Hh; try discriminate.
  rewrite (hap_headers_app _ _ _ _ _ _ y Hh).
  destruct (uri_check _ _ _); [|discriminate].
  destruct (_ && _); [discriminate|]. destruct (_ && _); [discriminate|].
  destruct (negb _); [discriminate|]. destruct (negb _); [discriminate|].
  destruct (is_connect _); [intros H; injection H; intros; subst; reflexivity|].
  destruct (ix_te s).
  - destruct (hap_chunked x2) as [b0 tr0 r0| |] eqn:C; try discriminate.
    rewrite (hap_chunked_app _ _ _ _ y C). intros H; injection H; intros; subst; reflexivity.
  - destruct (ix_clen s) as [n|]; [|intros H; injection H; intros; subst; reflexivity].
    destruct (length x2 <? N.to_nat n) eqn:Lt; [discriminate|].
    apply Nat.ltb_ge in Lt.
    replace (length (x2 ++ y) <? N.to_nat n) with false
      by (symmetry; apply Nat.ltb_ge; rewrite length_app; lia).
    intros H; injection H; intros; subst.
    rewrite firstn_app, skipn_app. replace (N.to_nat n - length x2) with 0 by lia.
    rewrite firstn_O, skipn_O, app_nil_r. reflexivity.
Qed.

Lemma hap_full_stable : accept_stable hap_full_mr.
Proof.
  intros x z q r c E. unfold hap_full_mr in *.
  destruct (hap_req x) as [m u v fs b tr r0 c0| |] eqn:H; try discriminate E.
  rewrite (hap_req_app _ _ _ _ _ _ _ _ _ z H). injection E as <- <- <-. reflexivity.
Qed.

Lemma hap_full_tr_sp : faithful_tr qw_bytes_sp qw_full R_hap qw_ok hap_full_mr.
Proof.
  destruct hap_full_exact_sp as [Hn Hf]. split; [exact Hn|].
  intros w y v r c Hw E. destruct (Hf w y v r c Hw E) as [H1 H2]. auto.
Qed.

(** ** One hop *)
Theorem hap_trace_safe s :
  Reach byte qwrite request qw_bytes_sp qw_ok hap_full_mr s ->
  Inv byte qwrite request request qw_bytes_sp qw_full R_hap qw_ok s.
Proof. apply trace_safe; [exact hap_full_tr_sp|exact hap_full_stable]. Qed.

(** ** front end -> nginx -> HAProxy, one execution *)
Corollary ngx_hap_chain_trace lim early hostv buffering part S :
  JReach lim early hostv buffering part hap_full_mr S ->
  JInv hostv R_hap S /\
  prefix_by (R_chain R_hap hostv) (s_got _ _ _ (j2 S)) (map qw_full (s_fwd _ _ _ (j1 S))).
Proof. apply chain_trace_safe; [exact hap_full_tr_sp|exact hap_full_stable]. Qed.

Corollary ngx_hap_chain_semantic O conn orgs lim early hostv buffering part S :
  JReach lim early hostv buffering part hap_full_mr S ->
  Semantic _ _ _ _ _ _ (W_e2e hostv) (N_chain (fun nm => keep_hap nm = true))
    (j_got O conn orgs S) (j_fwd O conn orgs S).
Proof.
  apply (chain_trace_semantic lim early hostv buffering part hap_full_mr R_hap hap_full_tr_sp hap_full_stable
           (fun nm => keep_hap nm = true) hap_back).
Qed.

Corollary ngx_hap_chain_batch lim early hostv buffering part S N1 N2 :
  JReach lim early hostv buffering part hap_full_mr S ->
  length (s_got _ _ _ (j1 S)) <= N1 -> length (s_got _ _ _ (j2 S)) <= N2 ->
  s_got _ _ _ (j2 S) = firstn (length (s_got _ _ _ (j2 S)))
    (chain_batch lim early hostv buffering part hap_full_mr N1 N2 (length (s_fwd _ _ _ (j2 S)))
       (wire _ _ _ qw_bytes (j1 S))).
Proof.
  intros H L1 L2.
  exact (proj2 (proj2 (chain_trace_batch lim early hostv buffering part hap_full_mr R_hap
    hap_full_tr_sp hap_full_stable S N1 N2 H L1 L2))).
Qed.
