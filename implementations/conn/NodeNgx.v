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
      request is late.  This is about all runs together: of one run in which
      a request is late, it does not say that an owner is wrong.
    - [node_whole]: for a proxy that writes in another way (chunked), the same
      if llhttp accepts each text as a whole.

    That the steps of [NodeCause] are those of server.js is read, not proved;
    so is the rule by which nginx keeps the connection
    (ngx_http_upstream_free_keepalive_peer).  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require NgxReqLine.
From FvHttp Require Import NgxPassed Bytes Abnf Grammar Spec H1Ser FwdSer ReqFwd Pair ReqFwdSp Llhttp LlhttpHeaders LlhttpReq NgxNode LlhttpSent.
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
Lemma target_oct b : NgxReqLine.uri_byte b = true -> is_end b = false. Proof. destruct b; vm_compute; intros H; first [discriminate H|reflexivity]. Qed.
Lemma method_oct b : NgxReqLine.method_char b = true -> is_end b = false. Proof. destruct b; vm_compute; intros H; first [discriminate H|reflexivity]. Qed.
Lemma field_plain f : Passed_field f -> Plain_field f.
Proof.
  intros [N A V _]. rewrite forallb_forall in A. split; [exact N| | |].
  - apply Forall_forall. intros b I. specialize (A b I). split; intros Q; subst b; discriminate A.
  - apply Forall_forall. intros b I. specialize (A b I). destruct b; vm_compute in A |- *; first [discriminate A|reflexivity].
  - eapply Forall_impl; [|exact V]. intros b (_ & B & _). exact B.
Qed.
Lemma passable_sized hx m t fs b : Passable m t fs -> Lengthed fs b -> field_values s_upgrade_h fs = [] -> Sized (qser_sp hx m t fs QLen b).
Proof.
  intros [(N & M) C (u & Et & U) F] L G. exists hx, m, t, fs, b. split; [reflexivity|]. split; [|split; [|split; [exact L|exact G]]].
  - split; [split; [exact N|]|exact C|].
    + eapply Forall_impl; [|exact M]. exact method_oct.
    + exists u. split; [exact Et|]. eapply Forall_impl; [|exact U]. exact target_oct.
  - eapply Forall_impl; [|exact F]. exact field_plain.
Qed.
Theorem nginx_sized hostv m t fs c b : HostOk hostv -> Passable m t fs -> ((c < 0)%Z -> b = []) ->
  Sized (qser_sp hex m t (made_fs hostv (of_len c b) fs) QLen b).
Proof.
  intros Ho P B. destruct (made_passed hostv (of_len c b) m t fs b Ho P) as (P' & L).
  - unfold of_len. destruct (c <? 0)%Z eqn:E; [apply Z.ltb_lt in E; auto|reflexivity].
  - apply passable_sized; [exact P'|exact L|]. unfold made_fs. rewrite fv_cons_other by reflexivity.
    assert (Z : field_values s_upgrade_h (drop_names ngx_req_hidden fs) = []) by (apply drop_names_values; reflexivity).
    destruct (of_len c b); cbn [app]; [rewrite fv_cons_other by reflexivity|]; exact Z.
Qed.
(** The text that the model of the proxy makes from the request that it read. *)
Theorem nginx_writes_sized hostv o x : hostv <> [] -> InDomain hostv (D.o_c o) -> X.up_text (ReqLineStep.zs hostv) o x ->
  (X.up_len o < 2 ^ 63)%Z -> Z.of_nat (length (X.body_octs o)) = Z.max 0 (X.up_len o) -> Sized x.
Proof.
  intros Nh Dm Tx Bx Lb. destruct (made_whole hostv o x Nh Dm Tx Bx Lb) as (m & t & fs & l & _ & _ & _ & _ & Ok & Ex & _). cbv zeta in Ex. rewrite Ex.
  destruct Dm as (_ & _ & _ & _ & _ & Ho & _). apply (nginx_sized hostv m t fs _ _ Ho Ok).
  intros Ng. apply length_zero_iff_nil. unfold D.zoct. rewrite length_map. lia.
Qed.
