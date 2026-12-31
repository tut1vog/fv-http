(** * DELTA (question 1): Node.js behind nginx, what is left as a condition

    [NodeCause] says exactly when Node.js, by default, is right about the
    owner of a response behind a proxy that uses connections again: when for
    no request with a response one of two things happens to its rest,
    - the parser refuses it, or
    - it is not wholly read within requestTimeout.
    Here the first is taken from the model of the parser instead of being
    named, and shown not to happen for what nginx writes:

    - [Refused]: a part of the text that has the whole head is refused by
      llhttp ([Llhttp.ll_req]);
    - [Sized]: a text with a right Content-Length, no Transfer-Encoding and no
      Upgrade; [sized_fine]: no such text is [Refused];
    - [nginx_sized]: what the model of the nginx proxy writes is [Sized]
      (request buffering is on in it, so a chunked body is sent with a length);
    - [node_sized]: with such texts, right in every run exactly when no
      request is late.
    - [node_whole]: for a proxy that writes in another way (chunked), the same
      if llhttp accepts each text as a whole.

    That the steps of [NodeCause] are those of server.js is read, not proved;
    so is the rule by which nginx keeps the connection
    (ngx_http_upstream_free_keepalive_peer).  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer ReqFwd Pair ReqFwdSp Llhttp LlhttpHeaders LlhttpReq NgxNode LlhttpSent.
From DMSource Require Import EarlyConn EarlySafe EarlyExact EarlyPool NodeSource NodeCause.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCallerRun.
From DMNgxProxy Require NgxProxy.
From DMJoint Require Import NgxCorr ReqMade.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module X := DMNgxProxy.NgxProxy.
Set Default Goal Selector "!".

Definition Refused (x : bytes) : Prop := exists p q, x = p ++ q /\ LlhttpSent.headed p /\ ll_req p = LErr.
Definition Sized (x : bytes) : Prop := exists hx m t fs b, x = qser_sp hx m t fs QLen b /\ Plain_line m t /\ Forall Plain_field fs /\ Length_says fs b /\ field_values s_upgrade_h fs = [].
Theorem sized_fine x : Sized x -> ~ Refused x.
Proof. intros (hx & m & t & fs & b & E & L & F & S & U) (p & q & E' & H & R). exact (no_refusal hx m t fs b p q L F S U (eq_trans (eq_sym E) E') H R). Qed.

Section BEHIND.
(** The text of request n, and the requests that come late. *)
Variable txt : nat -> bytes.
Variable late : nat -> Prop.
Definition Bad (n : nat) : Prop := Refused (txt n) \/ late n.
Theorem node_sized P : (forall n, Sized (txt n)) -> orderly P -> (forall h, settled_pool h -> P h) ->
  (forall ph sh, joint P (node_by Bad) ph sh -> right ph sh) <-> forall n, ~ late n.
Proof.
  intros S O W. rewrite (node_exact_in Bad P O W). split; intros H n.
  - intros L. exact (H n (or_intror L)).
  - intros [R|L]; [exact (sized_fine _ (S n) R)|exact (H n L)].
Qed.
Theorem node_whole P : (forall n, exists m u v fs s b tr r e, ll_req (txt n) = LAccept m u v fs s b tr r e) -> orderly P -> (forall h, settled_pool h -> P h) ->
  (forall ph sh, joint P (node_by Bad) ph sh -> right ph sh) <-> forall n, ~ late n.
Proof.
  intros A O W. rewrite (node_exact_in Bad P O W). split; intros H n.
  - intros L. exact (H n (or_intror L)).
  - intros [(p & q & E & _ & R)|L]; [|exact (H n L)]. destruct (A n) as (m & u & v & fs & s & b & tr & r & e & Ac). exact (ll_req_part _ _ _ _ _ _ _ _ _ _ Ac p q E R).
Qed.
(** And with one request whose text is refused in its rest there is a wrong run. *)
Theorem node_refused n : Refused (txt n) -> exists ph sh, joint settled_pool (node_by Bad) ph sh /\ ~ right ph sh.
Proof. intros R. exact (cause_wrong Bad n (or_introl R)). Qed.
End BEHIND.

(** ** What nginx writes *)
Lemma no_end b : ReqFwdDev.nosep b = true -> is_end b = false. Proof. destruct b; vm_compute; intros H; first [discriminate H|reflexivity]. Qed.
Definition name_oct (b : byte) : bool := negb (byte_eqb b COLON || byte_eqb b CR || HapReqLine.hap_spht b).
Lemma name_octs n : matches field_name n -> Forall (fun b => name_oct b = true) n.
Proof. apply alpha_ok_sound. vm_compute. reflexivity. Qed.
Lemma value_octs v : matches field_line_rest v -> Forall (fun b => (ReqFwdDev.nosep b || HapReqLine.hap_spht b) = true) v.
Proof. apply alpha_ok_sound. vm_compute. reflexivity. Qed.
Lemma field_plain f : field_ok f = true -> Plain_field f.
Proof.
  unfold field_ok. rewrite !andb_true_iff. intros ((N & V) & _). apply matchb_spec in N, V. pose proof (name_octs _ N) as Hn. pose proof (value_octs _ V) as Hv. split.
  - intros E. rewrite E in N. apply matchb_spec in N. vm_compute in N. discriminate N.
  - eapply Forall_impl; [|exact Hn]. intros b B. split; intros Q; subst b; discriminate B.
  - eapply Forall_impl; [|exact Hn]. intros b B. destruct b; vm_compute in B |- *; first [discriminate B|reflexivity].
  - eapply Forall_impl; [|exact Hv]. intros b B Q. subst b. discriminate B.
Qed.
Theorem nginx_sized hostv m t fs c b : ngx_fwd_ok hostv m t fs = true -> (exists u, t = x2f :: u) -> ((c < 0)%Z -> b = []) ->
  Sized (qser_sp hex m t (made_fs hostv (of_len c b) fs) QLen b).
Proof.
  intros Ok (u & Et) B. unfold ngx_fwd_ok in Ok. rewrite !andb_true_iff in Ok. destruct Ok as [[[[[[M T] _] Nc] H] _] Fs]. apply matchb_spec in M, T. apply negb_true_iff in Nc.
  exists hex, m, t, (made_fs hostv (of_len c b) fs), b. split; [reflexivity|]. split; [|split; [|split]].
  - destruct (ReqFwdDev.method_nosep m M) as (N & Hm). split; [split; [exact N|]|exact Nc|].
    + eapply Forall_impl; [|exact Hm]. exact no_end.
    + exists u. split; [exact Et|]. pose proof (alpha_ok_sound _ _ _ NgxTomcat.nosep_target T) as Ht. rewrite Et in Ht. inversion Ht; subst. eapply Forall_impl; [|eassumption]. exact no_end.
  - unfold made_fs. constructor; [exact (field_plain _ H)|]. apply Forall_app. split.
    + destruct (of_len c b); constructor; [exact (field_plain _ (cl_hdr_ok _))|constructor].
    + apply Forall_forall. intros f I. apply field_plain. exact (proj1 (forallb_forall _ _) Fs f I).
  - unfold made_fs, of_len. destruct (c <? 0)%Z eqn:E; cbn [app].
    + apply Z.ltb_lt in E. split; [rewrite fv_cons_other by reflexivity; exact (drop_names_values _ _ _ ngx_hidden_te)|left; split; [rewrite fv_cons_other by reflexivity; exact (drop_names_values _ _ _ ngx_hidden_cl)|auto]].
    + split; [rewrite !fv_cons_other by reflexivity; exact (drop_names_values _ _ _ ngx_hidden_te)|right].
      rewrite fv_cons_other, fv_cons_same by reflexivity. rewrite cl_hdr_snd, (drop_names_values _ _ _ ngx_hidden_cl). reflexivity.
  - unfold made_fs. rewrite fv_cons_other by reflexivity. assert (Z : field_values s_upgrade_h (drop_names ngx_req_hidden fs) = []) by (apply drop_names_values; reflexivity).
    destruct (of_len c b); cbn [app]; [rewrite fv_cons_other by reflexivity|]; exact Z.
Qed.
(** The text that the model of the proxy makes from the request that it read. *)
Theorem nginx_writes_sized hostv o x : hostv <> [] -> InDomain hostv (D.o_c o) -> X.up_text (ReqLineStep.zs hostv) o x ->
  (forall l, LineShown (IVNgxCaller.c_rq (D.o_c o)) l -> exists u, lo_uri l = ReqLineStep.zs (x2f :: u)) ->
  (X.up_len o < 2 ^ 63)%Z -> Z.of_nat (length (X.body_octs o)) = Z.max 0 (X.up_len o) -> Sized x.
Proof.
  intros Nh Dm Tx Sl Bx Lb. destruct (made_whole hostv o x Nh Dm Tx Bx Lb) as (m & t & fs & l & Ln & _ & Lu & _ & Ok & Ex & _). cbv zeta in Ex. rewrite Ex.
  destruct (Sl l Ln) as (u & Eu). rewrite Lu in Eu. apply ReqLineStep.zs_inj in Eu. apply (nginx_sized hostv m t fs _ _ Ok); [eauto|].
  intros Ng. apply length_zero_iff_nil. unfold D.zoct. rewrite length_map. lia.
Qed.
