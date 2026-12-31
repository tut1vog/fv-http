(** * IV1293 (file RefusedFrontWit): a client that reads the page of a refusal

    [RefusedRun.refused_history] is an execution in which the origin refuses
    what the proxy sends, for the line is too long for it, and the proxy
    passes the page on.  Here the client of RFC 9112 is before it: it writes
    the request, reads the page as a response, and counts it for its request.

    - [refused_front] (IV1293): the execution is in the domain, the client
      took the whole page for its request 0, the page came from the response 0
      of the origin, which was made for the request 0 that the proxy sent; and
      the origin read no request whole and closed; and there is no desync.  Had
      the client used the first octet of the page for a second request, there
      would be one.

    So [RefusedWhole.front_safe] is not said of nothing.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main H1Ser Response RRole HFContext HFOctets HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvHttp Require DowngradeAgree TRCommon TRDesync TRUnits.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyVersions.
From DMJoint Require PairRun RefusedLong RefusedRun.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqAgree RespAgree PairFacts PairSD Refused RefusedReads.
From IVPair Require Import PairLined ClientRun ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed RefusedWhole.
From IVPair Require WholeWit RefusedWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import RefusedLong RefusedRun.
Local Abbreviation cdw := DMNginx.NgxNormal.cdw.
Local Abbreviation hostb := PairRun.hostb.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).
Local Abbreviation Ct := PairRun.cdw_contracts.
Local Abbreviation Ex := RefusedWit.cdw_expecting.
Local Abbreviation Nh := RefusedWit.host_there.
Local Abbreviation Ps := (nginx_steps cdw hostb).
Local Abbreviation Os := (refusing_steps cdw).
Local Abbreviation PX := (proxy_by Ps).
Local Abbreviation OX := (origin_by Os).
Local Abbreviation seen := (seen Ps Os).

(** ** The request, whatever its long field holds *)
Definition gline_b : bytes := [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31].
Definition nhost : bytes := [x48; x6f; x73; x74].
Definition vhost : bytes := [x62; x61; x63; x6b; x65; x6e; x64].
Definition getl (v : bytes) : bytes := gline_b ++ CR :: LF :: (nhost ++ COLON :: SP :: vhost) ++ CR :: LF :: flat_map ser_field [([x78], v)] ++ CRLF_b.
Definition getq (v : bytes) : request := mkRequest DMNgxProxy.NgxProxyVersions.get [x2f] (1, 1) [(nhost, vhost); ([x78], v)] [] [].
Lemma get_reads v : field_ok ([x78], v) = true -> ReqOctets strict (getl v) (getq v) false.
Proof.
  intros F. split; [discriminate|]. intros z. assert (Fh : field_ok (nhost, vhost) = true) by (vm_compute; reflexivity). assert (Fs : forallb field_ok [(nhost, vhost); ([x78], v)] = true) by (cbn [forallb]; rewrite Fh, F; reflexivity).
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity). assert (Hm : matches method_r DMNgxProxy.NgxProxyVersions.get) by (apply matchb_spec; reflexivity). assert (Ht : matches request_target [x2f]) by (apply matchb_spec; reflexivity).
  assert (E : getl v ++ z = (DMNgxProxy.NgxProxyVersions.get ++ SP :: [x2f] ++ SP :: s_HTTP11) ++ CR :: LF :: ((nhost ++ COLON :: SP :: vhost) ++ CR :: LF :: (flat_map ser_field [([x78], v)] ++ CRLF_b ++ z))).
  { unfold getl. change gline_b with (DMNgxProxy.NgxProxyVersions.get ++ SP :: [x2f] ++ SP :: s_HTTP11). repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. eapply R_intro.
  - eapply H_start.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|]. constructor; [reflexivity|]. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|]. constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
    + exact (RL_strict strict _ _ s_HTTP11 Hm Ht Hv).
    + pose proof Fh as Fh'. unfold field_ok in Fh'. cbn [fst snd] in Fh'. rewrite !andb_true_iff in Fh'. destruct Fh' as [[Hn Hw] _]. apply matchb_spec in Hn, Hw. change ([(nhost, vhost); ([x78], v)]) with ([] ++ ([(nhost, vhost)] ++ [([x78], v)])). eapply F_field.
      * apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_name Hn)|]. constructor; [reflexivity|]. exact (alpha_ok_sound _ _ _ lff_flr (DowngradeAgree.flr_sp _ Hw)).
      * exact Hn.
      * reflexivity.
      * refine (ser_fields_ok [([x78], v)] _ _ false z (DowngradeAgree.flush_strict_field_sp _ _ Fh) _). cbn [forallb]. rewrite F. reflexivity.
  - reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exact (conn_noctl_fields _ Fs).
  - unfold ReqBody. change (bytes_eqb DMNgxProxy.NgxProxyVersions.get s_CONNECT) with false. cbv iota. apply B_none; reflexivity.
  - intros _. split; [reflexivity|vm_compute; reflexivity].
Qed.
Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cw := (WholeWit.cw ro lv).
Local Abbreviation kof := WholeWit.kof.
Local Abbreviation fstep := (front_step cw Ps Os).
Local Abbreviation fhist := (front_hist cw Ps Os).

(** ** What the client writes and reads *)
Definition long : bytes := repeat x76 fill.
Definition cbytes : bytes := getl long.
Definition rqc : request := getq long.
Lemma cbytes_is : D.zoct creq = cbytes. Proof. vm_compute. reflexivity. Qed.
Definition rsc : response := Eval vm_compute in match resp_exec rlenient false 200 (req_method rqc) ptext with Exec.Ok (r, _) _ => r | _ => WholeWit.no_rsp end.
Lemma fill_ok n : field_ok ([x78], repeat x76 n) = true.
Proof.
  destruct (HFMethod.visible_value (repeat x76 n)) as (A & T); [apply Forall_forall; intros b I; apply repeat_spec in I as ->; vm_compute; reflexivity|]. unfold field_ok. cbn [fst snd]. rewrite A, T, (proj2 (bytes_eqb_eq _ _) eq_refl). vm_compute. reflexivity.
Qed.
Lemma textc : exists cl, ReqOctets strict cbytes rqc cl. Proof. exists false. apply get_reads. exact (fill_ok fill). Qed.
Lemma readsc : ClientSays ro EOpen (req_method rqc) ptext (CRead rsc [] CKeep).
Proof. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. Qed.
Definition u1 : list xev := [XcStart 0 rqc cbytes 0; XcWrite cbytes].
Definition u2 : list xev := u1 ++ [XcArrive ptext; XcRead 0 rsc 0 (len ptext) true MSend].
Inductive Go (w : seen) : seen -> Prop := G0 : Go w w | GS a b : Go w a -> fstep a b -> Go w b.
Lemma go_app a b d : Go a b -> Go b d -> Go a d. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma client_does t e out out' p r o : c_out (kof (t ++ [e])) = out' -> Kstep cw e (kof t) -> HFConn.Begins (c_all (kof (t ++ [e]))) (D.s_wire (X.p_n p)) -> c_end (kof (t ++ [e])) = EOpen ->
  Go (mkSeen t (kof t) (@Joint PX OX out p r o)) (mkSeen (t ++ [e]) (kof (t ++ [e])) (@Joint PX OX out' p r o)).
Proof.
  assert (E : kof (t ++ [e]) = kapply e (kof t)) by (unfold WholeWit.kof; rewrite fold_left_app; reflexivity). rewrite E. intros <- K B Op. eapply GS; [apply G0|]. apply (FClient cw Ps Os (mkSeen t (kof t) (@Joint PX OX out p r o)) e K B). intros _ Q. cbn [f_k] in Q. congruence.
Qed.
Lemma first_out (p : X.pst) r o : Go (mkSeen [] (kof []) (@Joint PX OX [] p r o)) (mkSeen u1 (kof u1) (@Joint PX OX cbytes p r o)).
Proof.
  eapply go_app; [apply (client_does [] (XcStart 0 rqc cbytes 0)); [reflexivity| |eexists; reflexivity|reflexivity]|].
  { apply WholeWit.ks; [reflexivity|cbn; repeat split; auto using WholeWit.always; exact textc|cbn; repeat split; exact textc]. }
  apply (client_does [XcStart 0 rqc cbytes 0] (XcWrite cbytes)); [reflexivity| |eexists; reflexivity|reflexivity].
  apply WholeWit.ks; [reflexivity|split; [left; reflexivity|exists []; vm_compute; reflexivity]|exists []; vm_compute; reflexivity].
Qed.
Lemma page_read (p : X.pst) r o : D.s_wire (X.p_n p) = ptext -> Go (mkSeen u1 (kof u1) (@Joint PX OX cbytes p r o)) (mkSeen u2 (kof u2) (@Joint PX OX cbytes p r o)).
Proof.
  intros W. assert (B : HFConn.Begins ptext (D.s_wire (X.p_n p))) by (exists []; rewrite app_nil_r; exact W).
  eapply go_app; [apply (client_does u1 (XcArrive ptext)); [reflexivity| |exact B|reflexivity]|].
  { apply WholeWit.ks; [reflexivity|split; [reflexivity|discriminate]|exact Logic.I]. }
  apply (client_does (u1 ++ [XcArrive ptext]) (XcRead 0 rsc 0 (len ptext) true MSend)); [reflexivity| |exact B|reflexivity].
  apply WholeWit.ks; [reflexivity| |].
  - split; [left; reflexivity|]. exists rqc, [], CKeep. split; [reflexivity|]. split; [exact readsc|]. split; vm_compute; reflexivity.
  - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists rqc, []. split; [reflexivity|vm_compute; reflexivity].
Qed.
(** The history of [RefusedRun], with the client in front. *)
Definition At (w : seen) : Prop := f_k w = kof (f_t w) /\ ((jo_client (f_j w) = [] /\ f_t w = []) \/ (jo_client (f_j w) = cbytes /\ f_t w = u1)).
Lemma with_client (g : nat -> joint (X.nginx_proxy cdw (ReqLineStep.zs hostb)) (refusing_origin cdw)) M : jo_hist _ _ once [] g M -> exists w0, front_start Ps Os w0 /\ forall k, k <= M -> exists w, Go w0 w /\ f_j w = g k /\ At w.
Proof.
  intros [I S]. pose proof I as (p & o & _ & _ & _ & E). exists (mkSeen [] cfresh (g 0)). split; [split; [reflexivity|split; [reflexivity|exact I]]|]. induction k as [|k IH]; intros K.
  - eexists. split; [apply G0|]. split; [reflexivity|]. split; [reflexivity|left]. cbn [f_j f_t]. rewrite E. auto.
  - destruct (IH ltac:(lia)) as ([t kk j] & Gv & Vj & Vk & Va). cbn [f_j f_k f_t] in *. subst j kk. specialize (S k K). destruct S as [out p1 r1 o1 x T|out p1 r1 o1 p' H1 H2 H3|out p1 r1 o1 x H1|out p1 r1 o1 o' H1 H2].
    + destruct T as (-> & ->). rewrite cbytes_is. destruct Va as [(_ & ->)|(Q & _)]; [|discriminate Q]. eexists. split; [exact (go_app _ _ _ Gv (first_out p1 r1 o1))|]. split; [reflexivity|]. split; [reflexivity|]. right. split; reflexivity.
    + eexists. split; [eapply GS; [exact Gv|]; exact (FServer cw Ps Os (mkSeen t (kof t) (@Joint PX OX out p1 r1 o1)) (@Joint PX OX out p' r1 o1) (JoProxy PX OX Nobody out p1 r1 o1 p' H1 H2 H3))|]. split; [reflexivity|]. split; [reflexivity|exact Va].
    + eexists. split; [eapply GS; [exact Gv|]; exact (FServer cw Ps Os (mkSeen t (kof t) (@Joint PX OX out p1 r1 o1)) (@Joint PX OX out p1 (r1 ++ x) o1) (JoNet PX OX Nobody out p1 r1 o1 x H1))|]. split; [reflexivity|]. split; [reflexivity|exact Va].
    + eexists. split; [eapply GS; [exact Gv|]; exact (FServer cw Ps Os (mkSeen t (kof t) (@Joint PX OX out p1 r1 o1)) (@Joint PX OX out p1 r1 o') (JoOrigin PX OX Nobody out p1 r1 o1 o' H1 H2))|]. split; [reflexivity|]. split; [reflexivity|exact Va].
Qed.
Lemma go_hist a b : Go a b -> front_start Ps Os a -> exists h M, fhist h M /\ h M = b.
Proof.
  intros R I. induction R as [|x y _ (h & M & H & <-) S]; [exists (fun _ => a), 0; split; [split; [exact I|intros k K; lia]|reflexivity]|]. exists (goes_on h M y), (Datatypes.S M). split; [exact (hist_on _ _ _ _ _ H S)|apply goes_last].
Qed.
Theorem page_history : exists h M, fhist h M /\ FDom cdw cdw hostb (h M) /\ f_t (h M) = u2 /\ f_k (h M) = kof u2 /\ Relayed (f_j (h M)).
Proof.
  destruct refused_history as (g & k & M & H & Lk & Rk & RM & Rc). destruct (with_client g M H) as (w0 & I & W). destruct (W M (le_n M)) as ([t kk j] & Gw & Wj & Wk & A). cbn [f_j f_k f_t] in *. subst j kk.
  pose proof (proj1 (proj2 (re_down _ RM))) as Wd. destruct A as [(Q & ->)|(Oc & ->)].
  { exfalso. pose proof (RefusedWit.wit_dom g M H Rc) as Do. pose proof (r_dom_at cdw cdw hostb once [] g M H Do k Lk) as Dk. destruct (r_sent cdw cdw hostb once [] _ Dk) as (_ & _ & _ & _ & S).
    assert (Wk : rsays cdw cdw hostb (g k) (Written from_client 1)) by (unfold rsays; cbn [says wrote]; pose proof (f_equal (@List.length Z) (proj1 (ry_read _ Rk))) as Gk; assert (C1 : 1 <= len creq) by (vm_compute; lia); exact (Nat.le_trans _ _ _ (eq_ind_r (fun n => 1 <= n) C1 Gk) S)).
    apply (r_last_so cdw cdw hostb once [] Ct Ct Nh Ex g M H Do k _ Lk) in Wk; [|reflexivity]. unfold rsays in Wk. cbn [says wrote] in Wk. exact (Nat.nle_succ_0 _ (eq_ind _ (fun b : bytes => 1 <= len b) Wk _ Q)). }
  assert (Gl : Go w0 (mkSeen u2 (kof u2) (g M))) by (destruct (g M) as [out p r o]; cbn [jo_client jo_px] in Oc, Wd; subst out; exact (go_app _ _ _ Gw (page_read p r o Wd))).
  destruct (go_hist _ _ Gl I) as (h & N & Hh & E). exists h, N. split; [exact Hh|]. rewrite E. split; [|auto].
  pose proof (hist_run _ _ _ _ _ _ (front_joint cw Ps Os h N Hh) N (le_n N)) as Rn. cbv beta in Rn. rewrite E in Rn. split; [exact Rn|exact Rc].
Qed.
Lemma one_put n (x : bytes) : D.s_resp n = [D.OutEv 0 true x D.Whole] -> resp_at n 0 = Some (0, len x, Complete, true).
Proof. intros E. unfold resp_at. rewrite E. unfold upto, NgxFacts.texts. cbn. rewrite ?app_nil_r. reflexivity. Qed.
(** IV1293 *)
Theorem refused_front : exists h M, fhist h M /\ FDom cdw cdw hostb (h M) /\ let G := Front_all cw cdw cdw hostb h M in
  (G M (Got to_client 0 0 (len ptext) Complete true) /\ G M (Paired Down 0 0) /\ G M (Source 0 0 0)) /\
  (G M (Put (Line (Up 0) ToClient) 0 0 (len epage) Complete true) /\ G M (Answer (Up 0) 0 0) /\ G M (Behalf 0 0 0) /\ G M (Shuts (Line (Up 0) ToClient))) /\
  (forall k i a z fin, ~ G k (Got (Line (Up 0) ToServer) i a z Complete fin)) /\ TRCommon.Core (Said G) /\ ~ TRUnits.Desync_u (Did G) (Took_all G) (Unsent_all G) /\
  TRDesync.Desync (fun d => Did G d \/ d = TRDesync.Used (to_client, 0) (xid Down 1)).
Proof.
  destruct page_history as (h & M & H & Do & Et & Ek & RM). exists h, M. split; [exact H|]. split; [exact Do|]. cbv zeta. pose proof RM as [(_ & _ & Lv & Sh) (P1 & _) (u & U1 & U2 & _) (D1 & D2 & D3)].
  set (G := Front_all cw cdw cdw hostb h M). assert (Uc : forall f, client_facts cw u2 (kof u2) f -> G M f) by (intros f X; left; split; [apply le_n|right; rewrite Et, Ek; exact X]).
  assert (Us : forall k f, k <= M -> rsays cdw cdw hostb (f_j (h k)) f -> RUpto cdw cdw hostb (fun k => f_j (h k)) M k f) by (intros k f K X; split; [exact K|exact X]).
  assert (Lf : forall k f, RUpto cdw cdw hostb (fun k => f_j (h k)) M k f -> G k f) by (intros k f X; left; exact (f_lift cw cdw cdw hostb h M H k f X)).
  assert (T : client_facts cw u2 (kof u2) (Got to_client 0 0 (len ptext) Complete true)) by (left; split; [reflexivity|exists 0; reflexivity]).
  assert (Src : RUpto cdw cdw hostb (fun k => f_j (h k)) M M (Source 0 0 0)) by (apply Us; [apply le_n|]; exact (eq_ind_r (fun l => In (0, Some (0, 0)) l) (in_eq (0, Some (0, 0)) []) D3)).
  assert (T' : client_facts cw (f_t (h M)) (f_k (h M)) (Got to_client 0 0 (len ptext) Complete true)) by (rewrite Et, Ek; exact T).
  destruct (front_right cw cdw cdw hostb Ct Ct Nh Ex h M H Do M _ _ _ _ _ (le_n M) T') as (j & x & Pr & Ei & An & (z' & g' & Gr & Lz) & Sr).
  assert (j = 0) as ->. { rewrite Et, Ek in Pr. destruct Pr as [(a & z & fin & Q)|(Q & _)]; [injection Q as <- _ _ _; reflexivity|discriminate Q]. }
  assert (Sx : x = (rqc, cbytes, 0)) by (rewrite Et in Ei; injection Ei as <-; reflexivity). subst x. cbn [snd] in *. destruct (Sr _ _ Src) as (_ & Bh & Au & _).
  split; [split; [exact (Uc _ T)|split; [apply Uc; left; exists 0, (len ptext), true; reflexivity|exact (Lf _ _ Src)]]|]. split; [split; [|split; [exact (Lf _ _ Au)|split; [exact (Lf _ _ Bh)|]]]|].
  - apply Lf, Us; [apply le_n|]. exact (one_put _ epage P1).
  - apply Lf, Us; [apply le_n|]. exact Sh.
  - split; [|split; [exact (front_core cw cdw cdw hostb Ct Ct Nh Ex h M H Do)|split; [exact (front_safe cw cdw cdw hostb Ct Ct Nh Ex h M H Do)|]]].
    + intros k i a z fin [X|(_ & X & _)]; [|discriminate X]. destruct X as (K & [X|[]]). assert (Y : rsays cdw cdw hostb (f_j (h k)) (Got (Line (Up 0) ToServer) i a z Complete fin)) by exact X.
      pose proof (front_joint cw Ps Os h M H : jo_hist (X.nginx_proxy cdw (ReqLineStep.zs hostb)) (refusing_origin cdw) Free [] (fun k => f_j (h k)) M) as Hj. pose proof (r_last_so cdw cdw hostb Free [] Ct Ct Nh Ex _ M Hj Do k _ K Y eq_refl) as Z. exact (RefusedWit.none_whole _ _ _ _ _ Lv Z).
    + pose proof (ow_text _ _ (fo_own _ _ _ (front_owns cw Ps Os h M M H (le_n M)))) as Tx.
      assert (P0 : RUpto cdw cdw hostb (fun k => f_j (h k)) M M (Put to_client 0 0 (len ptext) Complete true)) by (apply Us; [apply le_n|]; exact (one_put _ ptext D1)).
      assert (W0 : RUpto cdw cdw hostb (fun k => f_j (h k)) M M (Written to_client (len ptext))) by (apply Us; [apply le_n|]; exact (eq_ind_r (fun w : bytes => len ptext <= len w) (le_n _) D2)).
      assert (Pc : G M (Put from_client 0 0 (0 + len cbytes) Complete true)) by (apply Uc; split; [reflexivity|]; split; [reflexivity|]; exists (rqc, cbytes, 0); repeat split).
      assert (Wc : G M (Written from_client 1)) by (apply Uc; cbn [client_facts]; vm_compute; lia).
      exact (front_checked cw cdw cdw hostb Ct Ct Nh Ex h M H Do M Down 0 0 0 (len ptext) true 0 1 M 0 _ 1 P0 W0 An ltac:(vm_compute; lia) ltac:(discriminate) Pc Wc ltac:(lia)).
Qed.
End WIT.
