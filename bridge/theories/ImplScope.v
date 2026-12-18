(** * AD1, AD3: what [Fwdable] asks, and which of it nginx already guarantees

    [ImplConn.creach_jreach] and [ImplSecure.impl_chain_secure] carry the
    run premise [AllFwdable]: every request nginx committed passes
    [ok_of hostv] (= [Pair.ngx_fwd_ok]) and has a body shorter than 10^64
    bytes.  This file takes it apart.

    - [ok_of_split]: [ok_of hostv q] is a configuration part, [HostCfg
      hostv] (the [proxy_pass] host makes a valid Host field; fixed per
      deployment, not per request), and a request part, [TargetFieldsOk]:
      the target is an RFC [request-target] of the right form and the
      forwarded fields are [field_ok].
    - Discharged from nginx's own decision ([c_req]): every request it
      accepts has a method that is a [token] and is not CONNECT
      ([c_req_method_token], through [ngx_req_method]), which is the rest
      of [ok_of]; its body and the bytes left over fit in the bytes it
      parsed ([c_req_body_le], through [ngx_req_len]).
    - Not dischargeable, with witnesses evaluated on the C side: nginx
      accepts a request whose target holds a byte outside RFC 3986
      ([c_req_accepts_bad_target]) and one whose field value holds a CTL
      octet ([c_req_accepts_ctl_value]); neither passes [TargetFieldsOk].
      Those executions are outside the theorems ([docs/input-domains.md]).
    - The length bound becomes a bound on the connection
      ([conn_body_le]): no committed body is longer than the bytes the
      client sent, so a connection that carries fewer than 10^64 bytes
      meets it ([fwdable_of_parts], [impl_chain_secure_scoped]). *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace ChainSecure
  InstH1 SpFull ClosePolicy.
From FvHttp Require NgxReqLine NgxHeaders NgxChunked NgxReq NgxPolicy.
From FvNgxBridge Require ReqLineStep ImplDecide ImplConn ImplSecure.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module N := FvHttp.NgxReqLine.
Module R := FvHttp.NgxReq.
Module NC := FvHttp.NgxChunked.
Module NH := FvHttp.NgxHeaders.

(** ** AD3: lengths *)

Lemma ngx_run_len lim f : forall st s x b r, NC.ngx_run lim f st s x = NC.NDone b r -> length b + length r <= length x.
Proof.
  induction f as [|f IH]; intros st s x b r H; cbn [NC.ngx_run] in H; [discriminate|].
  destruct st;
    try (destruct x as [|ch x']; [destruct (_ <? _); discriminate|];
         destruct (NC.ngx_step lim _ s ch) as [st' s'| |];
         [apply IH in H; cbn [length]; lia | injection H as <- <-; cbn [length]; lia | discriminate]).
  destruct (length x <? s) eqn:E; [discriminate|].
  destruct (NC.ngx_run lim f NC.StAfterData 0 (skipn s x)) as [b0 r0| |] eqn:E2; try discriminate.
  injection H as <- <-. apply IH in E2. apply Nat.ltb_ge in E.
  rewrite length_app, length_firstn, length_skipn in *. lia.
Qed.

Lemma hrun_len f : forall st x fs r, NH.hrun f st x = NH.HDone fs r -> length r <= length x.
Proof.
  induction f as [|f IH]; intros st x fs r H; cbn [NH.hrun] in H; [discriminate|].
  destruct x as [|ch x]; [discriminate|].
  destruct (NH.hstep st ch) as [st'|n inv v| |].
  - apply IH in H. cbn [length]. lia.
  - unfold NH.emit in H. destruct inv; [apply IH in H; cbn [length]; lia|].
    destruct (NH.hrun f NH.HStart x) as [fs0 r0| |] eqn:E; try discriminate.
    injection H as _ <-. apply IH in E. cbn [length]. lia.
  - injection H as _ <-. cbn [length]. lia.
  - discriminate.
Qed.

Theorem ngx_req_len lim x m t v fs b r c :
  R.ngx_req lim x = R.NAccept m t v fs b r c -> length b + length r <= length x.
Proof.
  unfold R.ngx_req. destruct (N.ngx_reqline x) as [[[m0 t0] v0] x1| |] eqn:E1; try discriminate.
  destruct v0 as [maj mi]. destruct (D.rl_done_shape _ _ _ _ _ _ E1) as ([p Ep] & _ & _).
  assert (L1 : length x1 <= length x) by (rewrite Ep, length_app; lia).
  repeat (match goal with
          | |- context [match ?e with _ => _ end] => let E := fresh "E" in destruct e eqn:E
          | |- context [if ?e then _ else _] => let E := fresh "E" in destruct e eqn:E
          end); intros H; try discriminate; injection H; intros; subst; cbn [length]; try lia.
  all: repeat match goal with
       | Hh : NH.ngx_headers _ = NH.HDone _ _ |- _ => apply hrun_len in Hh
       | Hc : NC.ngx_chunked _ _ = NC.NDone _ _ |- _ => apply ngx_run_len in Hc
       | Hl : (length _ <? _) = false |- _ => apply Nat.ltb_ge in Hl
       end.
  all: rewrite ?length_firstn, ?length_skipn; lia.
Qed.

(** The body nginx commits, and what it leaves, fit in the buffer. *)
Theorem c_req_body_le early x q r c :
  D.c_req early (ReqLineStep.zs x) = D.CAcc q r c -> length (D.c_body q) + length r <= length x.
Proof.
  rewrite D.c_req_enc. unfold NgxPolicy.ngx_full_mr_close.
  destruct (R.ngx_req D.lim x) as [m t v fs b r0 c0| |] eqn:E; try discriminate.
  cbn [D.cenc]. intros H. injection H as <- <- _. cbn [D.c_body].
  rewrite !I.length_zs. exact (ngx_req_len _ _ _ _ _ _ _ _ _ E).
Qed.

(** ** AD1: the method *)

Lemma tchar_mc b : N.method_char b = true -> matchb tchar [b] = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma s_connect_eq : s_CONNECT = R.s2b "CONNECT".
Proof. vm_compute. reflexivity. Qed.

Theorem ngx_req_method lim x m t v fs b r c :
  R.ngx_req lim x = R.NAccept m t v fs b r c -> matchb method_r m = true /\ bytes_eqb m s_CONNECT = false.
Proof.
  intros H. destruct (D.ngx_req_line _ _ _ _ _ _ _ _ _ H) as [x1 E1].
  pose proof E1 as E1'. apply N.ngx_reqline_refines in E1' as (lead & cc & eol & _ & _ & HL & _).
  inversion HL as [m0 w1 t0 ue w2 mi w3 Hne Hmc | w1 t0 ue w3]; subst.
  - (* HTTP/1.x *)
    split.
    + apply matchb_spec. apply plus_of; [exact Hne|].
      eapply Forall_impl; [|exact Hmc]. intros a Ha. exact (tchar_mc a Ha).
    + revert H. unfold R.ngx_req. rewrite E1. cbn [fst Nat.eqb].
      rewrite s_connect_eq.
      repeat (match goal with
              | |- context [match ?e with _ => _ end] => let E := fresh "E" in destruct e eqn:E
              | |- context [if ?e then _ else _] => let E := fresh "E" in destruct e eqn:E
              end); intros Hq; try discriminate; injection Hq; intros; subst.
      all: match goal with Ho : (bytes_eqb ?m0 _ || _) = false |- _ =>
             apply orb_false_iff in Ho; exact (proj1 Ho) end.
  - (* HTTP/0.9: GET *)
    split; vm_compute; reflexivity.
Qed.

Corollary c_req_method_token early x q r c :
  D.c_req early (ReqLineStep.zs x) = D.CAcc q r c ->
  matchb method_r (D.bs (D.c_m q)) = true /\ bytes_eqb (D.bs (D.c_m q)) s_CONNECT = false.
Proof.
  rewrite D.c_req_enc. unfold NgxPolicy.ngx_full_mr_close.
  destruct (R.ngx_req D.lim x) as [m t v fs b r0 c0| |] eqn:E; try discriminate.
  cbn [D.cenc]. intros H. injection H as <- _ _. cbn [D.c_m]. rewrite D.bs_zs.
  exact (ngx_req_method _ _ _ _ _ _ _ _ _ E).
Qed.

(** ** AD1: splitting [ok_of] *)

(** The deployment part: the host [proxy_pass] names. *)
Definition HostCfg (hostv : bytes) : Prop :=
  hostv <> [] /\ H1Ser.field_ok (host_hdr hostv) && matchb host_value hostv = true.

(** The part of [ngx_fwd_ok] nginx does not decide: the target and the
    fields it passes on. *)
Definition TargetFieldsOk (q : D.creq) : bool :=
  let rq := D.areq q in
  matchb request_target (req_target rq) && target_ok strict (req_method rq) (req_target rq) &&
  forallb H1Ser.field_ok (drop_names ngx_req_hidden (req_fields rq)).

Theorem ok_of_split hostv q : hostv <> [] ->
  matchb method_r (req_method (D.areq q)) = true -> bytes_eqb (req_method (D.areq q)) s_CONNECT = false ->
  ok_of hostv (D.areq q) = true <-> HostCfg hostv /\ TargetFieldsOk q = true.
Proof.
  intros Hn Hm Hc. unfold ok_of, ngx_fwd_ok, HostCfg, TargetFieldsOk. rewrite Hm, Hc. cbn [andb negb].
  destruct (matchb request_target _), (target_ok _ _ _), (H1Ser.field_ok _), (matchb host_value _),
    (forallb _ _); cbn; intuition discriminate.
Qed.

(** ** AD1: what nginx accepts and [TargetFieldsOk] refuses *)

Definition ex_bad_target : bytes :=
  R.s2b "GET /a{b} HTTP/1.1" ++ [CR; LF] ++ R.s2b "Host: a" ++ [CR; LF; CR; LF].

Definition ex_ctl_value : bytes :=
  R.s2b "GET / HTTP/1.1" ++ [CR; LF] ++ R.s2b "Host: a" ++ [CR; LF] ++
  R.s2b "X-A: a" ++ [x01] ++ R.s2b "b" ++ [CR; LF; CR; LF].

Definition acc_q (o : D.cout) : option D.creq := match o with D.CAcc q _ _ => Some q | _ => None end.

Theorem c_req_accepts_bad_target :
  exists q r c, D.c_req never (ReqLineStep.zs ex_bad_target) = D.CAcc q r c /\ TargetFieldsOk q = false.
Proof.
  destruct (D.c_req never (ReqLineStep.zs ex_bad_target)) as [q r c| |] eqn:E;
    [|vm_compute in E; discriminate|vm_compute in E; discriminate].
  exists q, r, c. split; [reflexivity|].
  assert (Eq : acc_q (D.c_req never (ReqLineStep.zs ex_bad_target)) = Some q) by (rewrite E; reflexivity).
  vm_compute in Eq. injection Eq as <-. vm_compute. reflexivity.
Qed.

Theorem c_req_accepts_ctl_value :
  exists q r c, D.c_req never (ReqLineStep.zs ex_ctl_value) = D.CAcc q r c /\ TargetFieldsOk q = false.
Proof.
  destruct (D.c_req never (ReqLineStep.zs ex_ctl_value)) as [q r c| |] eqn:E;
    [|vm_compute in E; discriminate|vm_compute in E; discriminate].
  exists q, r, c. split; [reflexivity|].
  assert (Eq : acc_q (D.c_req never (ReqLineStep.zs ex_ctl_value)) = Some q) by (rewrite E; reflexivity).
  vm_compute in Eq. injection Eq as <-. vm_compute. reflexivity.
Qed.

(** ** On a connection: the premise from its parts *)

Section Conn.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.

  Abbreviation CReachI := (I.CReach early hostv mr2).

  (** Each committed request is nginx's decision on a stretch of the
      client's bytes. *)
  Definition FromWire (k : I.kst) (q : D.creq) : Prop :=
    exists x r cl, D.c_req early (ReqLineStep.zs x) = D.CAcc q r cl /\ length x <= length (I.cwire k).

  Definition BufInv (c : I.cst) : Prop :=
    I.n_in (I.cn c) = ReqLineStep.zs (firstn (length (I.n_in (I.cn c))) (I.cwire (I.ck c))) /\
    length (I.n_in (I.cn c)) <= I.k_net (I.ck c) /\ I.k_net (I.ck c) <= length (I.cwire (I.ck c)) /\
    (I.k_tail (I.ck c) = [] \/ I.k_fclosed (I.ck c) = true) /\
    (forall q, In q (I.n_reqs (I.cn c)) -> FromWire (I.ck c) q).

  Lemma from_wire_mono k k' q : length (I.cwire k) <= length (I.cwire k') -> FromWire k q -> FromWire k' q.
  Proof. intros L (x & r & cl & E & Lx). exists x, r, cl. split; [exact E|lia]. Qed.

  Theorem buf_inv c : CReachI c -> BufInv c.
  Proof.
    induction 1 as [|c c' _ IH St].
    - unfold BufInv, I.cinit, I.cwire. cbn. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [left; reflexivity|]. intros q [].
    - destruct IH as (Hin & H1 & H2 & Ht & Hf).
      destruct St as [fw0 tl net n u w Pw|fw0 tl net n u w j Pw Lj|k n u d L1 L2|k n u d Cl L1 L2
                     |k n u q r cl Cl E|k n u Cl E|k n u|k n u d L1 L2|k n u q r cl B E|k n u B E|k n u];
        cbn [I.ck I.cn I.cu I.k_fwd I.k_tail I.k_fclosed I.k_net I.n_in I.n_pos I.n_reqs I.n_closed
             I.n_fq I.n_out] in *; unfold BufInv;
        cbn [I.ck I.cn I.cu I.k_fwd I.k_tail I.k_fclosed I.k_net I.n_in I.n_pos I.n_reqs I.n_closed I.n_fq I.n_out].
      + destruct Ht as [-> | Hc]; [|discriminate].
        assert (Ew : I.cwire (I.K (fw0 ++ [w]) [] false net) = I.cwire (I.K fw0 [] false net) ++ qw_bytes w)
          by (unfold I.cwire; cbn; rewrite flat_map_app; cbn; rewrite !app_nil_r; reflexivity).
        rewrite Ew, I.firstn_ext_app by lia.
        split; [exact Hin|]. split; [lia|]. split; [rewrite length_app; lia|]. split; [left; reflexivity|].
        intros q Hq. apply (from_wire_mono (I.K fw0 [] false net)); [rewrite Ew, length_app; lia|exact (Hf q Hq)].
      + destruct Ht as [-> | Hc]; [|discriminate].
        assert (Ew : I.cwire (I.K fw0 (firstn j (qw_bytes w)) true net) = I.cwire (I.K fw0 [] false net) ++ firstn j (qw_bytes w))
          by (unfold I.cwire; cbn; rewrite app_nil_r; reflexivity).
        rewrite Ew, I.firstn_ext_app by lia.
        split; [exact Hin|]. split; [lia|]. split; [rewrite length_app; lia|]. split; [right; reflexivity|].
        intros q Hq. apply (from_wire_mono (I.K fw0 [] false net)); [rewrite Ew, length_app; lia|exact (Hf q Hq)].
      + assert (Ew : I.cwire (I.K (I.k_fwd k) (I.k_tail k) (I.k_fclosed k) d) = I.cwire k) by reflexivity.
        rewrite Ew. split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Ht|].
        intros q Hq. apply (from_wire_mono k); [rewrite Ew; lia|exact (Hf q Hq)].
      + destruct (I.recv_any_split (I.n_in n) (I.cwire k) d Hin L1 ltac:(lia)) as [E1 E2].
        rewrite E2. split; [exact E1|]. split; [lia|]. split; [lia|]. split; [exact Ht|]. exact Hf.
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Ht|].
        intros q' Hq'. apply in_app_or in Hq' as [Hq'|[<-|[]]]; [exact (Hf q' Hq')|].
        exists (skipn (I.n_pos n) (firstn (length (I.n_in n)) (I.cwire k))), r, cl. split.
        * unfold I.cbuf in E. rewrite Hin in E at 1. unfold ReqLineStep.zs in E |- *. rewrite <- skipn_map. exact E.
        * rewrite length_skipn, length_firstn. lia.
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Ht|]. exact Hf.
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Ht|]. exact Hf.
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Ht|]. exact Hf.
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Ht|]. exact Hf.
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Ht|]. exact Hf.
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Ht|]. exact Hf.
  Qed.

  (** AD3: no committed body is longer than what the client sent. *)
  Corollary conn_body_le c q : CReachI c -> In q (I.n_reqs (I.cn c)) ->
    length (D.c_body q) <= length (I.cwire (I.ck c)).
  Proof.
    intros R Hq. destruct (buf_inv c R) as (_ & _ & _ & _ & Hf).
    destruct (Hf q Hq) as (x & r & cl & E & Lx). pose proof (c_req_body_le _ _ _ _ _ E). lia.
  Qed.

  Lemma host_cfg_nonnil : HostCfg hostv -> hostv <> [].
  Proof. intros H. exact (proj1 H). Qed.

  (** [AllFwdable], from a deployment premise, a bound on the connection
      and the one request condition nginx does not decide. *)
  Theorem fwdable_of_parts c : CReachI c -> HostCfg hostv ->
    (Z.of_nat (length (I.cwire (I.ck c))) < 10 ^ 64)%Z ->
    (forall q, In q (I.n_reqs (I.cn c)) -> TargetFieldsOk q = true) ->
    ImplSecure.AllFwdable hostv c.
  Proof.
    intros R Hc Lw Ht q Hq. destruct (buf_inv c R) as (_ & _ & _ & _ & Hf).
    destruct (Hf q Hq) as (x & r & cl & E & Lx).
    destruct (c_req_method_token _ _ _ _ _ E) as [Hm Hn].
    split.
    - apply (ok_of_split hostv q (proj1 Hc) Hm Hn). split; [exact Hc|exact (Ht q Hq)].
    - pose proof (conn_body_le c q R Hq). lia.
  Qed.
End Conn.

(** ** The scoped theorem *)

(** [impl_chain_secure] with its premise split: a valid [proxy_pass]
    host, a connection shorter than 10^64 bytes, and the targets and
    forwarded fields of the committed requests in the RFC's syntax. *)
Theorem impl_chain_secure_scoped (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes)
    (q : Profile) (O : Type) (orgsB orgsF : nat -> O) c :
  HostCfg hostv -> (forall b, concat (part b) = b) ->
  I.CReach early hostv (spec_full_mr q) c ->
  (Z.of_nat (length (I.cwire (I.ck c))) < 10 ^ 64)%Z ->
  (forall r, In r (I.n_reqs (I.cn c)) -> TargetFieldsOk r = true) ->
  ChainSecure1 D.lim early hostv true part q O orgsB orgsF (I.alpha hostv part c) /\
  D.bs (I.n_out (I.cn c)) = flat_map qw_bytes_sp (map (I.fw hostv part) (I.n_fq (I.cn c))).
Proof.
  intros Hc Hp R Lw Ht.
  apply (ImplSecure.impl_chain_secure early hostv part q O orgsB orgsF (host_cfg_nonnil hostv Hc) Hp c R).
  exact (fwdable_of_parts early hostv (spec_full_mr q) c R Hc Lw Ht).
Qed.
