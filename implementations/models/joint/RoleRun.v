(** * DELTA08, DELTA09: two compositions of independent roles

    The three roles have the ports of [Compose], so any of the two proxies
    may stand before the origin, and no role is changed for it.

    - [fit_haproxy], [fit_nginx_proxy], [fit_nginx_origin]: the ports are fit
      for a connection;
    - [haproxy_nginx], [nginx_nginx]: at each moment of either composition
      each program has read a front part of what the other wrote.  These are
      two uses of one theorem, [Compose.joint_order].  They do not say that
      the two agree on where a message ends;
    - [normal_run]: HAProxy before the nginx origin has an execution in which
      a POST with a body of five octets goes through, an interim and a final
      response come back, and nginx keeps the connection.  It is IV's run
      ([HccEarlyWit]) taken over by [JointCorr.iv_there].
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia NArith.
From FvHttp Require Import Bytes H1Ser.
From NginxFV Require SpecRequestInit.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxCaller.
From HapFV Require HapInc.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMHaproxy Require HapProxy HapFacts.
From DMNgxProxy Require NgxProxy NgxProxyFacts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module MH := DMHaproxy.HapProxy.
Module MX := DMNgxProxy.NgxProxy.

Lemma covers_wider s c x : covers_down s c -> covers_down s (c ++ x).
Proof. intros ((z & E) & L). split; [exists (z ++ octz x); unfold octz in *; rewrite map_app, E, app_assoc; reflexivity|rewrite length_app; lia]. Qed.
Theorem fit_nginx_origin cd : Fit_origin (nginx_origin cd).
Proof.
  split.
  - intros s s' [S|h b m r S _ _ _]; [exact (on_wire _ _ (side_onward _ _ _ S))|exact (on_wire _ _ (answer_onward _ _ _ _ _ S))].
  - intros s c x. apply covers_wider.
  - intros s ->. split; [exists []; reflexivity|cbn; lia].
Qed.
Theorem fit_haproxy K Sg kf cap : Fit_proxy (MH.haproxy K Sg kf cap).
Proof.
  split.
  - intros s s' S. exact (HapFacts.on_sent _ _ _ (HapFacts.hstep_onward _ _ _ _ _ _ S)).
  - intros s c x. apply starts_app.
  - intros s c x. apply starts_app.
  - intros s (B & ->). apply starts_refl.
Qed.
Theorem fit_nginx_proxy cd host : Fit_proxy (MX.nginx_proxy cd host).
Proof.
  split.
  - intros s s' S. destruct (NgxProxyFacts.pstep_onward _ _ _ _ S) as (_ & O & _). cbn. unfold MX.up_gives. destruct (MX.p_cs s) as [|u cs] eqn:E; [eexists; reflexivity|].
    destruct (O 0 u) as (u' & E' & On); [first [reflexivity|exact (f_equal (fun l => nth_error l 0) E)]|]. destruct (MX.p_cs s') as [|v cs']; [discriminate E'|]. injection E' as ->. exact (NgxProxyFacts.uo_wire _ _ On).
  - intros s c x. cbn. unfold MX.up_covers. destruct (MX.p_cs s) as [|u cs]; [auto|]. intros ((z & E) & F). split; [|exact F]. exists (z ++ octz x). unfold octz in *. rewrite map_app, E, app_assoc. reflexivity.
  - intros s c x. apply covers_wider.
  - intros s ->. exact I.
Qed.

(** One theorem for both. *)
Theorem haproxy_nginx K Sg kf cap cd Cl B j : jo_run (MH.haproxy K Sg kf cap) (nginx_origin cd) Cl B j ->
  starts (MH.c_had (MH.h_c (jo_px j))) (jo_client j) /\ starts (MH.p_in (MH.h_p (jo_px j))) (s_wire (jo_or j)) /\ starts (jo_net j) (MH.h_sent K (jo_px j)) /\ covers_down (jo_or j) (jo_net j).
Proof. exact (joint_order _ _ _ _ _ (fit_haproxy K Sg kf cap) (fit_nginx_origin cd)). Qed.
Theorem nginx_nginx cd host cd' Cl B j : jo_run (MX.nginx_proxy cd host) (nginx_origin cd') Cl B j ->
  covers_down (MX.p_n (jo_px j)) (jo_client j) /\ MX.up_covers (jo_px j) (s_wire (jo_or j)) /\ starts (jo_net j) (MX.up_gives (jo_px j)) /\ covers_down (jo_or j) (jo_net j).
Proof. exact (joint_order _ _ _ _ _ (fit_nginx_proxy cd host) (fit_nginx_origin cd')). Qed.

(** ** A run of HAProxy and nginx together *)
From IVLife Require Import HccInterimWit HccFeedWit HccLateWit HccEarlyWit.
From IVLife Require HccEarly HapInterim HapFeed NgxInterim NgxFate NgxJoint.
From DMJoint Require JointCorr RespHead.
(** The length that IV's nginx says is in what it wrote: it can be read there. *)
Lemma len_there m r u : NgxRespText.nresp_ok r -> MX.read_head (octz (NgxRespText.ngx_text m r)) = Some u -> In (RespHead.zfl (n_length, dec (length (NgxRespText.nr_body r)))) (MX.uh_fs u).
Proof.
  intros Ok E. rewrite (NgxCorr.same_text m r Ok) in E. pose proof (RespHead.head_read m _ [] (NgxCorr.ok_other _ Ok)) as H. rewrite app_nil_r, E in H. injection H as ->. unfold RespHead.seen. cbn [MX.uh_fs].
  unfold resp_fields, len_field. cbn [r_code r_body r_pre]. destruct Ok as [_ N _ _ _ _ _]. rewrite (NgxCorr.some_body _ N). apply in_map, in_or_app. right. left. reflexivity.
Qed.
Lemma fin1_short m r : NgxRespText.nresp_ok r -> fin1 = NgxRespText.ngx_text m r -> length (NgxRespText.nr_body r) = 2.
Proof.
  intros Ok E. destruct (MX.read_head (octz fin1)) as [u|] eqn:Eu; [|vm_compute in Eu; discriminate Eu]. pose proof Eu as I. rewrite E in I. apply (len_there _ _ _ Ok) in I.
  assert (K : forall f, In f (MX.uh_fs u) -> fst f = octz n_length -> snd f = octz (dec 2)).
  { vm_compute in Eu. injection Eu as <-. cbn [MX.uh_fs In]. intros f H. repeat (destruct H as [<-|H]; [vm_compute; intros Q; first [reflexivity|discriminate Q]|]). destruct H. }
  specialize (K _ I eq_refl). cbn [RespHead.zfl snd] in K. apply RespHead.octz_inj in K. rewrite <- (proj2 (dec_ok (length (NgxRespText.nr_body r)))), K. apply dec_ok.
Qed.
Lemma never_long n : s_resp n = map NgxCorr.me EA -> ~ NgxCorr.Long n.
Proof.
  intros E (x & m & r & I & Fx & Ok & T & L). rewrite E in I. destruct I as [<-|[<-|[]]]; [discriminate Fx|]. cbn in T. rewrite (fin1_short m r Ok T) in L. vm_compute in L. apply L. reflexivity.
Qed.
Theorem normal_run : exists K Sg kf cap cd Cl B, let Run := jo_run (MH.haproxy K Sg kf cap) (nginx_origin cd) Cl B in
  (* all is through, and nginx read the body *)
  (exists j, Run j /\ jo_client j = hd2 ++ bd /\ MH.h_out K (jo_px j) = s100 ++ out1 /\ jo_net j = th ++ bd /\ length (s_lives (jo_or j)) = 1 /\ map (fun e => (e_no e, e_final e)) (s_resp (jo_or j)) = [(0, false); (0, true)] /\
    exists a b, In (Took 0 Discarded a b) (s_octs (jo_or j))) /\
  (* and then the connection goes on *)
  (exists j, Run j /\ s_cur (jo_or j) = None /\ In (Kept 0) (s_octs (jo_or j)) /\ length (s_lives (jo_or j)) = 1).
Proof.
  destruct early_runs as (a & b & c & c' & d & l & Ra & Gb & Gc & _ & _ & _ & (B1 & B2 & B3 & _ & B5 & B6 & _ & B8 & _) & (C1 & C2 & C3 & C4 & _) & _).
  pose proof (egoes_run _ _ Ra Gb) as Rb. pose proof (egoes_run _ _ Rb Gc) as Rc.
  destruct (JointCorr.iv_there _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rb) as (cb & hb & rb & nb & Vb & Jb0). destruct (JointCorr.iv_there _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rc) as (cc & hc & rc & nc & Vc & Jc0).
  pose proof (JointCorr.same_view _ _ _ _ _ _ _ Vb) as (V1 & V2 & _ & V4 & _ & _ & _ & V8 & V9 & V10). pose proof (JointCorr.same_view _ _ _ _ _ _ _ Vc) as (_ & _ & _ & _ & _ & _ & _ & W8 & W9 & W10).
  destruct Jb0 as [Jb|Lo]; [|exfalso; refine (never_long nb _ Lo); rewrite V8; f_equal; exact B5]. destruct Jc0 as [Jc|Lo]; [|exfalso; refine (never_long nc _ Lo); rewrite W8; f_equal; exact C4].
  pose proof (NgxCorr.nr_cur _ _ (JointCorr.jr_ngx _ _ _ _ _ _ _ Vc)) as Wc.
  do 7 eexists. cbv zeta. split.
  - eexists. split; [exact Jb|]. cbn [jo_client jo_px jo_net jo_or]. split; [congruence|]. split; [rewrite V2; exact B3|]. split; [congruence|]. split; [rewrite V9, B6; reflexivity|]. split; [rewrite V8, B5; reflexivity|].
    destruct (B8 (Z.of_nat (length th)) ltac:(vm_compute; split; congruence)) as (p & p' & I0 & _). exists p, p'. rewrite V10. exact (in_map NgxCorr.mf _ _ I0).
  - eexists. split; [exact Jc|]. cbn [jo_or]. split; [rewrite Wc, C1; reflexivity|]. split; [rewrite W10, C2, map_app; apply in_or_app; right; left; reflexivity|rewrite W9, C3; reflexivity].
Qed.
