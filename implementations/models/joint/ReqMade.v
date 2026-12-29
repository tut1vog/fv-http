(** * DELTA14: what the nginx proxy writes for a request

    From the run of the proxy alone.  Each request text that it made is one
    whole message of the strict grammar, and what this message is follows
    from the request object that it was made from: method and target as they
    were read, the fields that are not hidden, a Host, a Content-Length if
    the request had a body, and the body that was read ([made_whole]).

    [InDomain]: a condition on the request that the *client* sent, as nginx
    holds it: what is passed on can be written by a strict sender.  nginx
    does not check all of it ([ImplScope.ex_bad_target] and others).  It
    speaks of characters of the target and of field lines.  It does not
    speak of where a message ends, of a second reader, or of a server.
    No origin is named here.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require NgxFwd.
From NginxFV Require SpecRequestInit SpecTarget.
From FvNgxBridge Require BridgeProxyRequest ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts.
From IVLife Require Import NgxLife.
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
Definition InDomain (hostv : bytes) (c : cst) : Prop := exists m t fs, (exists l, LineShown (c_rq c) l /\ lo_method l = zs m /\ lo_uri l = zs t) /\ c_ls c = map zf fs /\ ngx_fwd_ok hostv m t fs = true.
Lemma shown_one q l l' : LineShown q l -> LineShown q l' -> l' = l.
Proof. intros (f & a & e & S1 & ->) (f' & a' & e' & S2 & ->). destruct (SpecTarget.span_det _ _ _ _ _ _ _ S1 S2) as (_ & -> & ->). reflexivity. Qed.

(** The message: [n] is None if no length was held. *)
Definition made_fs (hostv : bytes) (n : option nat) (fs : list field) : list field := host_hdr hostv :: match n with Some n => [cl_hdr n] | None => [] end ++ drop_names ngx_req_hidden fs.
Definition made (hostv : bytes) (n : option nat) (m t : bytes) (fs : list field) (b : bytes) : request := mkRequest m t (1, 1) (made_fs hostv n fs) b [].
Definition of_len (c : Z) (b : bytes) : option nat := if (c <? 0)%Z then None else Some (length b).

Lemma key_low f : X.HI.key (zf f) = zs (lower (fst f)).
Proof. unfold X.HI.key, zf. cbn [fst]. unfold zs, X.HH.lower, lower. rewrite !map_map. apply map_ext. intros b. destruct b; reflexivity. Qed.
Lemma hdrs_same fs : map (fun f => X.PR.Hdr (fst f) (snd f) (X.HI.key f)) (map zf fs) = map BP.c_hdr fs.
Proof. rewrite map_map. apply map_ext. intros f. rewrite key_low. reflexivity. Qed.

Lemma none_ok hostv m t fs y : ngx_fwd_ok hostv m t fs = true -> Req strict (qser_sp hex m t (made_fs hostv None fs) QLen [] ++ y) (made hostv None m t fs []) y (negb (persistent 1 (made_fs hostv None fs))).
Proof.
  intros H. apply qser_sp_roundtrip; [apply hex_hx_ok| |]; unfold ngx_fwd_ok in H; rewrite !andb_true_iff in H; destruct H as [[[[[[Hm Ht] Htg] Hcn] Hho] Hhv] Hfs]; unfold made_fs; cbn [app].
  - unfold qser_ok. rewrite Hm, Ht, Htg, Hcn. cbn [forallb]. rewrite Hho, Hfs, (host_ok_cons hostv _ Hhv (drop_names_values _ _ _ ngx_hidden_host)). reflexivity.
  - cbn [qfr_ok]. split; [rewrite (fv_cons_other s_transfer_encoding (host_hdr hostv) _ eq_refl); exact (drop_names_values _ _ _ ngx_hidden_te)|].
    unfold cl_ok. rewrite (fv_cons_other s_content_length (host_hdr hostv) _ eq_refl), (drop_names_values _ _ _ ngx_hidden_cl). reflexivity.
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

Theorem made_whole hostv o x : hostv <> [] -> InDomain hostv (D.o_c o) -> X.up_text (zs hostv) o x -> (Z.of_nat (length x) < 10 ^ 64)%Z -> let c := Q.rq_cl (c_rq (D.o_c o)) in Z.of_nat (length (X.body_octs o)) = Z.max 0 c ->
  exists m t fs l, LineShown (c_rq (D.o_c o)) l /\ lo_method l = zs m /\ lo_uri l = zs t /\ c_ls (D.o_c o) = map zf fs /\ ngx_fwd_ok hostv m t fs = true /\
    let b := zoct (X.body_octs o) in x = qser_sp hex m t (made_fs hostv (of_len c b) fs) QLen b /\ exists cl, ReqOctets strict x (made hostv (of_len c b) m t fs b) cl.
Proof.
  intros Nh (m & t & fs & (l & Ln & Lm & Lu) & Ls & Ok) (l' & Ln' & Ex) Bx c Lb. subst c. rewrite (shown_one _ _ _ Ln Ln') in Ex. exists m, t, fs, l. do 5 (split; [assumption|]). cbv zeta.
  unfold X.up_head in Ex. rewrite Lm, Lu, Ls, hdrs_same in Ex. rewrite zoct_app in Ex. set (b := zoct (X.body_octs o)) in *. assert (Lz : length b = length (X.body_octs o)) by apply length_map. unfold of_len.
  destruct (Q.rq_cl (c_rq (D.o_c o)) <? 0)%Z eqn:N0.
  - apply Z.ltb_lt in N0. assert (b = []) as Eb by (destruct b; [reflexivity|cbn in Lz; lia]). rewrite Eb in *. rewrite none_text, zoct_zs, app_nil_r in Ex by assumption. split; [exact Ex|]. eexists. split; [rewrite Ex; apply text_some|]. intros y. rewrite Ex. exact (none_ok hostv m t fs y Ok).
  - apply Z.ltb_ge in N0. replace (Q.rq_cl (c_rq (D.o_c o))) with (Z.of_nat (length b)) in Ex by lia.
    assert (Bb : (Z.of_nat (length b) < 10 ^ 64)%Z) by (rewrite Ex, length_app in Bx; lia).
    pose proof (BP.create_request_bridge 0 1 hostv (fun x => [x]) m t fs false b ltac:(discriminate) Nh Bb) as Br. apply (f_equal zoct) in Br. rewrite zoct_app, !zoct_zs in Br.
    assert (Ex' : x = qw_bytes_sp (ngx_fwd hostv true (fun x => [x]) m t fs false b)) by (rewrite <- Br; exact Ex). destruct (ngx_fwd_is_qser hostv true (fun x => [x]) m t fs false b Ok ltac:(discriminate)) as ((Hx & Hq & Hf) & _).
    unfold ngx_fwd in *. cbn [andb negb qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *. unfold qw_bytes_sp in Ex'. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in Ex'. split; [exact Ex'|]. eexists. split; [rewrite Ex'; apply text_some|].
    intros y. rewrite Ex'. exact (qser_sp_roundtrip _ _ _ _ _ _ y Hx Hq Hf).
Qed.
