(** * DELTA14: what the nginx proxy writes for a request

    From the run of the proxy alone.  Each request text that it made is one
    message in the form of [SentText.Text], and what this message is follows
    from the request object that it was made from: the method as it was read,
    the target of [NgxProxy.up_uri], the fields that are not hidden, a Host, a
    Content-Length if the request had a body, and the body that was read
    ([made_whole]).  It need not be a message of the strict grammar.

    [InDomain]: what nginx's own parser gives of any request, whoever sent it
    ([FvHttp.NgxPassed.Passable]), and a [proxy_set_header Host] value (or
    the name in [proxy_pass]) that can stand in a field line ([HostOk]).  Up
    to DELTA92 it asked that a strict sender could write what is passed on
    (DELTA-O14); that every request read whole meets it now is
    [WidePass.run_passed].  No origin is named here.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets NgxPassed.
From FvHttp Require NgxFwd NgxReq.
From NginxFV Require SpecRequestInit SpecTarget.
From FvNgxBridge Require BridgeProxyRequest ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts.
From IVLife Require Import NgxLife SentText.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module XF := DMNgxProxy.NgxProxyFacts.
Module BP := FvNgxBridge.BridgeProxyRequest.
Local Abbreviation zs := ReqLineStep.zs.

Abbreviation zoct := D.zoct.
Lemma zoct_app a b : zoct (a ++ b) = zoct a ++ zoct b. Proof. apply map_app. Qed.
Lemma zoct_zs x : zoct (zs x) = x. Proof. unfold D.zoct, ReqLineStep.zs. rewrite map_map. rewrite <- (map_id x) at 2. apply map_ext. intros b. destruct b; reflexivity. Qed.
Definition zf (f : field) : list Z * list Z := (zs (fst f), zs (snd f)).
(** The Host that is configured can stand in a field line. *)
Definition HostOk (hostv : bytes) : Prop := Passed_field (host_hdr hostv).
Definition InDomain (hostv : bytes) (c : cst) : Prop := exists m t fs, (exists l, LineShown (c_rq c) l /\ lo_method l = zs m /\ X.up_uri (lo_uri l) = zs t) /\ c_ls c = map zf fs /\ HostOk hostv /\ Passable m t fs.
Lemma shown_one q l l' : LineShown q l -> LineShown q l' -> l' = l.
Proof. intros (f & a & e & S1 & ->) (f' & a' & e' & S2 & ->). destruct (SpecTarget.span_det _ _ _ _ _ _ _ S1 S2) as (_ & -> & ->). reflexivity. Qed.

(** The message: [n] is None if no length was held.  A reader drops the
    blanks (SP and HTAB) at the ends of a value (RFC 9112, 5.1). *)
Definition made_fs (hostv : bytes) (n : option nat) (fs : list field) : list field := host_hdr hostv :: match n with Some n => [cl_hdr n] | None => [] end ++ drop_names ngx_req_hidden fs.
Definition made (hostv : bytes) (n : option nat) (m t : bytes) (fs : list field) (b : bytes) : request := mkRequest m t (1, 1) (map NgxReq.tp (made_fs hostv n fs)) b [].
Definition of_len (c : Z) (b : bytes) : option nat := if (c <? 0)%Z then None else Some (length b).

Lemma key_low f : X.HI.key (zf f) = zs (lower (fst f)).
Proof. unfold X.HI.key, zf. cbn [fst]. unfold zs, X.HH.lower, lower. rewrite !map_map. apply map_ext. intros b. destruct b; reflexivity. Qed.
Lemma hdrs_same fs : map (fun f => X.PR.Hdr (fst f) (snd f) (X.HI.key f)) (map zf fs) = map BP.c_hdr fs.
Proof. rewrite map_map. apply map_ext. intros f. rewrite key_low. reflexivity. Qed.

Lemma made_passed hostv n m t fs b : HostOk hostv -> Passable m t fs -> match n with Some n => n = length b | None => b = [] end -> Passable m t (made_fs hostv n fs) /\ Lengthed (made_fs hostv n fs) b.
Proof.
  intros Ho [P1 P2 P3 P4] Hn. split.
  - split; [exact P1|exact P2|exact P3|]. constructor; [exact Ho|]. apply Forall_app. split; [destruct n; [constructor; [apply length_passed|constructor]|constructor]|exact (drop_passed _ _ P4)].
  - unfold made_fs. split; [|destruct n as [n|]; [right|left; split; [|exact Hn]]]; cbn [app]; first [rewrite (fv_cons_other s_transfer_encoding (host_hdr hostv) _ eq_refl)|rewrite (fv_cons_other s_content_length (host_hdr hostv) _ eq_refl)].
    + destruct n as [n|]; cbn [app]; [rewrite (fv_cons_other s_transfer_encoding (cl_hdr n) _ eq_refl)|]; exact (drop_names_values _ _ _ ngx_hidden_te).
    + subst n. unfold field_values. cbn [filter]. change (bytes_eqb (lower (fst (cl_hdr (length b)))) s_content_length) with true. cbv iota. cbn [map]. rewrite cl_hdr_snd. f_equal. exact (drop_names_values _ _ _ ngx_hidden_cl).
    + exact (drop_names_values _ _ _ ngx_hidden_cl).
Qed.
Lemma none_text hostv m t fs c : hostv <> [] -> (c < 0)%Z ->
  X.PR.request (X.PR.proxy_vf 0 1 c false) X.PR.default_hidden (zs m) (zs t) (zs hostv) (X.PR.default_entries 0 1) (map BP.c_hdr fs) = zs (qser_sp hex m t (made_fs hostv None fs) QLen []).
Proof.
  intros Hh Hc. unfold X.PR.request. rewrite BP.hdr_lines_drop. cbn [flat_map X.PR.default_entries]. unfold X.PR.ent_line at 1 2, X.PR.vval, X.PR.proxy_vf. cbn [X.PR.eidx X.PR.ekey Z.eqb Pos.eqb]. apply Z.ltb_lt in Hc. rewrite Hc.
  unfold X.PR.host_line. destruct hostv as [|h hv]; [congruence|]. unfold qser_sp, made_fs. cbn [app flat_map qpayload]. unfold ReqLineStep.zs, ser_field_sp, host_hdr. cbn [flat_map fst snd].
  repeat (first [rewrite map_app | rewrite map_cons]). unfold X.PR.s_http11, X.PR.s_host, X.PR.crlf. repeat (rewrite <- !app_assoc; cbn [app]). reflexivity.
Qed.

Lemma text_some hx m t fs fr b : qser_sp hx m t fs fr b <> [].
Proof. unfold qser_sp. destruct m; discriminate. Qed.

Theorem made_whole hostv o x : hostv <> [] -> InDomain hostv (D.o_c o) -> X.up_text (zs hostv) o x -> let c := X.up_len o in (c < 2 ^ 63)%Z -> Z.of_nat (length (X.body_octs o)) = Z.max 0 c ->
  exists m t fs l, LineShown (c_rq (D.o_c o)) l /\ lo_method l = zs m /\ X.up_uri (lo_uri l) = zs t /\ c_ls (D.o_c o) = map zf fs /\ Passable m t fs /\
    let b := zoct (X.body_octs o) in x = qser_sp hex m t (made_fs hostv (of_len c b) fs) QLen b /\ exists cl, Text x (made hostv (of_len c b) m t fs b) cl.
Proof.
  intros Nh (m & t & fs & (l & Ln & Lm & Lu) & Ls & Ho & Ok) (l' & Ln' & Ex) c Bx Lb. subst c. rewrite (shown_one _ _ _ Ln Ln') in Ex. exists m, t, fs, l. do 5 (split; [assumption|]). cbv zeta.
  unfold X.up_head in Ex. rewrite Lm, Lu, Ls, hdrs_same in Ex. rewrite zoct_app in Ex. set (b := zoct (X.body_octs o)) in *. assert (Lz : length b = length (X.body_octs o)) by apply length_map.
  assert (Tx : x = qser_sp hex m t (made_fs hostv (of_len (X.up_len o) b) fs) QLen b /\ match of_len (X.up_len o) b with Some n => n = length b | None => b = [] end).
  { unfold of_len. destruct (X.up_len o <? 0)%Z eqn:N0.
    - apply Z.ltb_lt in N0. assert (b = []) as Eb by (destruct b; [reflexivity|cbn in Lz; lia]). split; [|exact Eb]. rewrite Eb in *. rewrite none_text, zoct_zs, app_nil_r in Ex by assumption. exact Ex.
    - split; [|reflexivity]. apply Z.ltb_ge in N0. replace (X.up_len o) with (Z.of_nat (length b)) in Ex by lia.
      assert (Bb : (Z.of_nat (length b) < 10 ^ 64)%Z) by lia.
      pose proof (BP.create_request_bridge 0 1 hostv (fun x => [x]) m t fs false b ltac:(discriminate) Nh Bb) as Br. apply (f_equal zoct) in Br. rewrite zoct_app, !zoct_zs in Br.
      assert (Ex' : x = qw_bytes_sp (ngx_fwd hostv true (fun x => [x]) m t fs false b)) by (rewrite <- Br; exact Ex).
      unfold ngx_fwd in Ex'. cbn [andb negb] in Ex'. unfold qw_bytes_sp in Ex'. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in Ex'. exact Ex'. }
  destruct Tx as (Tx & Hn). split; [exact Tx|]. destruct (made_passed hostv _ m t fs b Ho Ok Hn) as (P & L). eexists. exact (TxPassed _ _ _ m t _ b P L Tx eq_refl eq_refl).
Qed.
