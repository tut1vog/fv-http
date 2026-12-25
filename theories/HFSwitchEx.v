(** * HF-III-G, on concrete octets

    Two runs of [HFSwitch.GStep] in which the octets do not belong where
    their sender meant them.  Both are runs that the RFCs allow: neither
    end breaks a MUST.

    - [early_read_as_http]: the client asks to upgrade, and once the
      request is out it begins the new protocol (§7.8 allows that once
      the request is completely sent).  The server does not switch, as it
      may (§7.8: "MAY ignore"), and reads those octets as a second HTTP
      request, one the client never sent as HTTP.
    - [pipelined_into]: the client pipelines a GET behind its upgrade
      request; the server switches with a 101 and reads the GET's text as
      the new protocol; the client switches too, and its GET is never
      answered in HTTP.

    HF only shows the runs.  Whether and when they are a security problem
    is for HS and SD. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole H1Ser RSer Server HFContext HFUri HFOctets HFServerRead HFClientRead HFAssoc
  HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFSwitch.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition q_up : request := mkRequest (B "GET") (B "/") (1, 1) [(B "Host", B "a"); (B "Connection", B "upgrade"); (B "Upgrade", B "websocket")] [] [].
Definition uu : bytes := ser q_up.
Definition origin_up : scfg := mkScfg false true no_limits Should (fun _ => False).

Lemma up_offers : offers_upgrade q_up = true.
Proof. vm_compute. reflexivity. Qed.
Lemma uu_octets : ReqOctets strict uu q_up false.
Proof. split; [vm_compute; discriminate|]. intros z. exact (ser_roundtrip q_up z ltac:(vm_compute; reflexivity)). Qed.
Lemma gu_octets : ReqOctets strict gu gq false.
Proof. split; [vm_compute; discriminate|]. intros z. exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity)). Qed.

Lemma begins_refl x : Begins x x.
Proof. exists []. symmetry. apply app_nil_r. Qed.
Lemma begins_nil x : Begins [] x.
Proof. exists x. reflexivity. Qed.

(** The client's first two steps: the upgrade request, written out. *)
Definition k_up1 : cconn := mkCconn [] [] EOpen [q_up] [q_up] [] [] uu MSend.
Definition k_up2 : cconn := mkCconn [] [] EOpen [q_up] [q_up] [] uu [] MSend.
Lemma up_written : GRun cl2 origin_up gfresh (mkGst k_up2 sfresh [] [] false).
Proof.
  eapply GR_step; [eapply GR_step; [apply GR_here|]|].
  - apply (G_client cl2 origin_up gfresh k_up1); [exact (K_start cl2 cfresh q_up uu false eq_refl eq_refl eq_refl uu_octets ltac:(discriminate) ltac:(reflexivity))|intros X; destruct (X eq_refl)|apply begins_nil|apply fin_same].
  - apply (G_client cl2 origin_up (mkGst k_up1 sfresh [] [] false) k_up2); [exact (K_write cl2 k_up1 uu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))|intros X; destruct (X eq_refl)|apply begins_nil|apply fin_same].
Qed.

(** HF157: early new-protocol octets read as HTTP. *)
Theorem early_read_as_http : exists g, GRun cl2 origin_up gfresh g /\
  c_sent (g_k g) = [q_up] /\ offers_upgrade q_up = true /\ g_cu g = gu /\ s_log (g_s g) = [Took q_up; Took gq] /\ s_write (g_s g) = WOpen.
Proof.
  assert (Ru : forall z, Req lenient_req (uu ++ z) q_up z false) by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ uu_octets) z)).
  assert (Rg : forall z, Req lenient_req (gu ++ z) gq z false) by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ gu_octets) z)).
  assert (Gu : MayGoOn false q_up false) by (split; [reflexivity|exact (kept_req _ _ _ (Ru []))]).
  assert (Gg : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rg []))]).
  set (g3 := mkGst k_up2 sfresh gu [] false).
  set (s1 := mkSconn (uu ++ gu) (uu ++ gu) EOpen [] Reading false 0 [] [] [] WOpen).
  set (s2 := mkSconn (uu ++ gu) gu EOpen [Took q_up] Reading false 0 [] [] [] WOpen).
  set (s3 := mkSconn (uu ++ gu) [] EOpen [Took q_up; Took gq] Reading false 0 [] [] [] WOpen).
  assert (R3 : GRun cl2 origin_up gfresh g3).
  { eapply GR_step; [exact up_written|]. apply (G_cu cl2 origin_up (mkGst k_up2 sfresh [] [] false) gu).
    split; [exists [], q_up; split; [reflexivity|left; exact up_offers]|]. cbn. split; [reflexivity|]. split; [discriminate|]. auto. }
  assert (R4 : GRun cl2 origin_up gfresh (mkGst k_up2 s1 gu [] false)).
  { eapply GR_step; [exact R3|]. apply (G_server cl2 origin_up g3 s1); [exact (W_arrive origin_up sfresh (uu ++ gu) eq_refl ltac:(discriminate))|apply begins_refl|apply fin_same]. }
  assert (R5 : GRun cl2 origin_up gfresh (mkGst k_up2 s2 gu [] false)).
  { eapply GR_step; [exact R4|]. apply (G_server cl2 origin_up (mkGst k_up2 s1 gu [] false) s2); [|apply begins_refl|apply fin_same].
    apply (W_take origin_up s1 (Took q_up) Reading gu false eq_refl (R1_take _ _ _ _ _ _ _ _ (Ru gu) (or_intror (conj eq_refl Gu)))).
    apply E_took; [intros N; destruct (N (proj2 Gu))|discriminate]. }
  assert (R6 : GRun cl2 origin_up gfresh (mkGst k_up2 s3 gu [] false)).
  { eapply GR_step; [exact R5|]. apply (G_server cl2 origin_up (mkGst k_up2 s2 gu [] false) s3); [|apply begins_refl|apply fin_same].
    pose proof (Rg []) as R0. rewrite app_nil_r in R0.
    apply (W_take origin_up s2 (Took gq) Reading [] false eq_refl (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl Gg)))).
    apply E_took; [intros N; destruct (N (proj2 Gg))|discriminate]. }
  exists (mkGst k_up2 s3 gu [] false). split; [exact R6|]. cbn. split; [reflexivity|]. split; [exact up_offers|]. auto.
Qed.

(** ** An HTTP request read as the new protocol *)
Definition r101 : response := mkResponse (1, 1) 101 (B "Switching Protocols") [(B "Connection", B "upgrade"); (B "Upgrade", B "websocket")] [] [].
Definition t101 : bytes := rser r101.

Lemma t101_octets : RspOctets rstrict (B "GET") t101 r101 CTunnel.
Proof.
  pose proof (resp_exec_sound rstrict false 200 (B "GET") t101 r101 [] CTunnel ltac:(vm_compute; reflexivity)) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W.
Qed.
Lemma r101_ok : SwitchOk q_up [r101].
Proof.
  split.
  - intros _. split; [cbn; lia|]. split; [vm_compute; discriminate|]. split; [intros u I; vm_compute in I |- *; exact I|].
    split; [vm_compute; auto|intros X; vm_compute in X; discriminate X].
  - intros X. destruct (X eq_refl).
Qed.

(** HF158: the client pipelines a GET behind its upgrade request; the
    server switches on the upgrade request, and the GET's text is what it
    reads as the new protocol ([HFSwitch.pipelined_cut]).  The client
    reads the 101 and switches too: its GET is still waiting, and no HTTP
    answer to it can come ([HFSwitch.client_over]). *)
Theorem pipelined_into : exists g, GRun cl2 origin_up gfresh g /\
  c_sent (g_k g) = [q_up; gq] /\ c_wait (g_k g) = [gq] /\ c_mode (g_k g) = MSwitched /\
  s_log (g_s g) = [Took q_up] /\ s_write (g_s g) = WSwitched /\ s_in (g_s g) = gu /\ ReqOctets strict gu gq false /\
  SwitchedOn (g_s g) /\ CSwitchedOn (g_k g).
Proof.
  assert (Ru : forall z, Req lenient_req (uu ++ z) q_up z false) by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ uu_octets) z)).
  assert (Gu : ReqPersists false q_up) by exact (kept_req _ _ _ (Ru [])).
  set (k3 := mkCconn [] [] EOpen [q_up; gq] [q_up; gq] [] uu gu MSend).
  set (k4 := mkCconn [] [] EOpen [q_up; gq] [q_up; gq] [] (uu ++ gu) [] MSend).
  set (s1 := mkSconn (uu ++ gu) (uu ++ gu) EOpen [] Reading false 0 [] [] [] WOpen).
  set (s2 := mkSconn (uu ++ gu) gu EOpen [Took q_up] Halted false 0 [] [] [] WOpen).
  set (s3 := mkSconn (uu ++ gu) gu EOpen [Took q_up] Halted false 1 [[r101]] [] t101 WSwitched).
  set (s4 := mkSconn (uu ++ gu) gu EOpen [Took q_up] Halted false 1 [[r101]] t101 [] WSwitched).
  set (k5 := mkCconn t101 t101 EOpen [q_up; gq] [q_up; gq] [] (uu ++ gu) [] MSend).
  set (k6 := mkCconn t101 [] EOpen [q_up; gq] [gq] [(0, r101)] (uu ++ gu) [] MSwitched).
  assert (R3 : GRun cl2 origin_up gfresh (mkGst k3 sfresh [] [] false)).
  { eapply GR_step; [exact up_written|]. apply (G_client cl2 origin_up (mkGst k_up2 sfresh [] [] false) k3);
      [exact (K_start cl2 k_up2 gq gu false eq_refl eq_refl eq_refl gu_octets ltac:(discriminate) ltac:(discriminate))|intros X; destruct (X eq_refl)|apply begins_nil|apply fin_same]. }
  assert (R4 : GRun cl2 origin_up gfresh (mkGst k4 sfresh [] [] false)).
  { eapply GR_step; [exact R3|]. apply (G_client cl2 origin_up (mkGst k3 sfresh [] [] false) k4);
      [exact (K_write cl2 k3 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))|intros X; destruct (X eq_refl)|apply begins_nil|apply fin_same]. }
  assert (R5 : GRun cl2 origin_up gfresh (mkGst k4 s1 [] [] false)).
  { eapply GR_step; [exact R4|]. apply (G_server cl2 origin_up (mkGst k4 sfresh [] [] false) s1);
      [exact (W_arrive origin_up sfresh (uu ++ gu) eq_refl ltac:(discriminate))|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same]. }
  assert (R6 : GRun cl2 origin_up gfresh (mkGst k4 s2 [] [] false)).
  { eapply GR_step; [exact R5|]. apply (G_server cl2 origin_up (mkGst k4 s1 [] [] false) s2); [|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same].
    apply (W_take origin_up s1 (Took q_up) Halted gu false eq_refl (R1_take _ _ _ _ _ _ _ _ (Ru gu) (or_introl eq_refl))).
    apply E_took; [intros N; destruct (N Gu)|discriminate]. }
  assert (Wr : Replied (Took q_up) [r101] t101 CTunnel) by (exists false; apply W_final; [exact t101_octets|reflexivity|intros _; exact up_offers]).
  assert (R7 : GRun cl2 origin_up gfresh (mkGst k4 s3 [] [] false)).
  { eapply GR_step; [exact R6|]. apply (G_server cl2 origin_up (mkGst k4 s2 [] [] false) s3); [|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same].
    refine (W_switch origin_up s2 (Took q_up) [r101] t101 eq_refl eq_refl eq_refl eq_refl Wr _ _).
    - intros X. destruct (X eq_refl).
    - intros q E. injection E as <-. exact r101_ok. }
  assert (R8 : GRun cl2 origin_up gfresh (mkGst k4 s4 [] [] false)).
  { eapply GR_step; [exact R7|]. apply (G_server cl2 origin_up (mkGst k4 s3 [] [] false) s4); [|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same].
    exact (W_write origin_up s3 t101 [] (eq_sym (app_nil_r _)) (or_intror (or_intror eq_refl))). }
  assert (R9 : GRun cl2 origin_up gfresh (mkGst k5 s4 [] [] false)).
  { eapply GR_step; [exact R8|]. apply (G_client cl2 origin_up (mkGst k4 s4 [] [] false) k5);
      [exact (K_arrive cl2 k4 t101 eq_refl ltac:(discriminate))|intros X; destruct (X eq_refl)|unfold g_sw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same]. }
  assert (Cs : ClientSays RoleUA EOpen (B "GET") t101 (CRead r101 [] CTunnel)).
  { apply CS_read. rewrite <- (app_nil_r t101). exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (t101_octets false) [])). }
  assert (R10 : GRun cl2 origin_up gfresh (mkGst k6 s4 [] [] false)).
  { eapply GR_step; [exact R9|]. apply (G_client cl2 origin_up (mkGst k5 s4 [] [] false) k6);
      [exact (K_final cl2 k5 q_up [gq] r101 [] CTunnel (or_introl eq_refl) eq_refl Cs ltac:(vm_compute; reflexivity))|intros X; destruct (X eq_refl)|unfold g_sw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same]. }
  exists (mkGst k6 s4 [] [] false). split; [exact R10|]. cbn [g_k g_s].
  destruct (grun_ends _ _ _ _ R10) as (K & S & _ & _). cbn [g_k g_s] in K, S.
  do 6 (split; [reflexivity|]). split; [exact gu_octets|]. split; [exact (server_switch _ _ S eq_refl)|exact (client_switch _ _ K eq_refl)].
Qed.

(** HF159–HF160 in concrete octets: the client sends "ab" into the tunnel
    and closes; the intermediary forwards both octets and then closes both
    sides.  Closing before the forward is not a step (HF160). *)
Definition t_fin : tun := mkTun (B "ab") [] [] [] EFin EOpen false.
Theorem tunnel_e : exists t, TRun tfresh t /\ t_shut t = true /\ t_dend t = EFin /\ t_uout t = B "ab".
Proof.
  pose proof (TR_step _ _ _ (TR_here tfresh) (T_down_in tfresh (B "ab") eq_refl eq_refl)) as R1. cbn in R1.
  pose proof (TR_step _ _ _ R1 (T_dend (mkTun (B "ab") [] [] [] EOpen EOpen false) EFin eq_refl ltac:(discriminate))) as R2. cbn in R2.
  pose proof (TR_step _ _ _ R2 (T_up t_fin (B "ab") eq_refl (begins_refl _))) as R3. cbn in R3.
  pose proof (TR_step _ _ _ R3 (T_close (mkTun (B "ab") (B "ab") [] [] EFin EOpen false) (fun _ _ => eq_refl) ltac:(cbn; intros; discriminate))) as R4.
  cbn in R4. eexists. split; [exact R4|]. cbn. auto.
Qed.
Theorem no_early_close : ~ TStep t_fin (mkTun (B "ab") [] [] [] EFin EOpen true).
Proof. intros H. destruct (tunnel_flushed _ _ H eq_refl eq_refl) as [F _]. cbn in F. discriminate (F eq_refl eq_refl). Qed.
