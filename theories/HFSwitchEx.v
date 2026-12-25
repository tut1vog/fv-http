(** * HF-III-G, on concrete octets

    Runs of [HFSwitch.GStep] at the switch.  The new protocol is an
    abstract one, "x-early", whose contract [xp] is stated here and is all
    that is assumed of it: it permits a client to begin sending before the
    answer to an Upgrade request (not on CONNECT), it allows HTTP requests
    to be pipelined behind the request that asks for it, and it can honour
    any request.  Its own syntax and semantics, and whether it reads or
    accepts the octets it is given, are not modelled.  The runs are
    compliant for that contract; for a protocol that does not permit
    early sending (such as WebSocket, RFC 6455 §4.1: the client waits for
    the server's handshake before sending data; [strict_p]) the first one
    is not a run ([strict_no_early]).

    - [early_read_as_http]: the client asks to upgrade, and once the
      request is out it begins the new protocol, as [xp] permits.  The
      server does not switch, as it may (§7.8: "MAY ignore"), and reads
      those octets as a second HTTP request, one the client never sent as
      HTTP ([grun_not_jrun]: so a run here need not be a run of HF-III-C).
    - [pipelined_into]: the client pipelines a GET behind its upgrade
      request; the server switches with a 101, and the GET's text stays
      in its input, which from then on is the new protocol's; the client
      switches too, and its GET is never answered in HTTP.  What the new
      protocol makes of that text is not modelled.
    - [connect_e], [connect_refused]: a CONNECT answered with 200 makes a
      tunnel on both sides, and the octets each side then sends are what
      the other has past the HTTP text; answered with 403 the connection
      stays in HTTP and the client may not send new-protocol octets.
    - [tunnel_e], [tunnel_fail_e], [no_early_close]: the close of a tunnel.

    HF only shows the runs.  Whether and when they are a security problem
    is for HS and SD. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole H1Ser RSer Server HFContext HFUri HFOctets HFServerRead HFClientRead HFAssoc
  HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFSwitch.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition q_up : request := mkRequest (B "GET") (B "/") (1, 1) [(B "Host", B "a"); (B "Connection", B "upgrade"); (B "Upgrade", B "x-early")] [] [].
Definition uu : bytes := ser q_up.
Definition origin_up : scfg := mkScfg false true no_limits Should (fun _ => False).

(** The contracts: "x-early", and one that permits nothing early. *)
Definition xp : proto := mkProto (fun q => offers_upgrade q = true) (fun _ => False) (fun _ => True) (fun _ => True) (fun _ _ => False).
Definition strict_p : proto := mkProto (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => True) (fun _ _ => False).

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
Lemma fits_none p s s' : s_write s' <> WSwitched -> SwitchFits p s s'.
Proof. intros N _ E. destruct (N E). Qed.
Lemma fits_xp s s' : SwitchFits xp s s'.
Proof. intros _ _. split; [intros; exact I|intros i j a b _ _ _ X; exact X]. Qed.
Lemma pipe_xp k k' : PipeOk xp k k'.
Proof. intros _ q _ _. exact I. Qed.

(** The client's first two steps: the upgrade request, written out. *)
Definition k_up1 : cconn := mkCconn [] [] EOpen [q_up] [q_up] [] [] uu MSend.
Definition k_up2 : cconn := mkCconn [] [] EOpen [q_up] [q_up] [] uu [] MSend.
Lemma up_written : GRun xp cl2 origin_up gfresh (mkGst k_up2 sfresh [] [] false).
Proof.
  eapply GR_step; [eapply GR_step; [apply GR_here|]|].
  - apply (G_client xp cl2 origin_up gfresh k_up1); [exact (K_start cl2 cfresh q_up uu false eq_refl eq_refl eq_refl uu_octets ltac:(discriminate) ltac:(reflexivity))|intros X; destruct (X eq_refl)|apply begins_nil|apply fin_same|apply pipe_xp].
  - apply (G_client xp cl2 origin_up (mkGst k_up1 sfresh [] [] false) k_up2); [exact (K_write cl2 k_up1 uu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))|intros X; destruct (X eq_refl)|apply begins_nil|apply fin_same|apply pipe_xp].
Qed.

(** HF157: early new-protocol octets read as HTTP. *)
Definition es1 : sconn := mkSconn (uu ++ gu) (uu ++ gu) EOpen [] Reading false 0 [] [] [] WOpen [].
Definition es2 : sconn := mkSconn (uu ++ gu) gu EOpen [Took q_up] Reading false 0 [] [] [] WOpen [].
Definition es3 : sconn := mkSconn (uu ++ gu) [] EOpen [Took q_up; Took gq] Reading false 0 [] [] [] WOpen [].
Lemma early_run : GRun xp cl2 origin_up gfresh (mkGst k_up2 es3 gu [] false).
Proof.
  assert (Ru : forall z, Req lenient_req (uu ++ z) q_up z false) by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ uu_octets) z)).
  assert (Rg : forall z, Req lenient_req (gu ++ z) gq z false) by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ gu_octets) z)).
  assert (Gu : MayGoOn false q_up false) by (split; [reflexivity|exact (kept_req _ _ _ (Ru []))]).
  assert (Gg : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rg []))]).
  set (g3 := mkGst k_up2 sfresh gu [] false).
  assert (R3 : GRun xp cl2 origin_up gfresh g3).
  { eapply GR_step; [exact up_written|]. apply (G_cu xp cl2 origin_up (mkGst k_up2 sfresh [] [] false) gu).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. right. exists q_up. split.
    - split; [exists []; reflexivity|]. split; [discriminate|left; reflexivity].
    - right. split; [cbn; discriminate|]. split; exact up_offers. }
  assert (R4 : GRun xp cl2 origin_up gfresh (mkGst k_up2 es1 gu [] false)).
  { eapply GR_step; [exact R3|]. apply (G_server xp cl2 origin_up g3 es1); [exact (W_arrive origin_up sfresh (uu ++ gu) eq_refl ltac:(discriminate))|apply begins_refl|apply fin_same|apply fits_none; discriminate]. }
  assert (R5 : GRun xp cl2 origin_up gfresh (mkGst k_up2 es2 gu [] false)).
  { eapply GR_step; [exact R4|]. apply (G_server xp cl2 origin_up (mkGst k_up2 es1 gu [] false) es2); [|apply begins_refl|apply fin_same|apply fits_none; discriminate].
    apply (W_take origin_up es1 (Took q_up) Reading gu false eq_refl (R1_take _ _ _ _ _ _ _ _ (Ru gu) (or_intror (conj eq_refl Gu)))).
    apply E_took; [intros N; destruct (N (proj2 Gu))|discriminate]. }
  eapply GR_step; [exact R5|]. apply (G_server xp cl2 origin_up (mkGst k_up2 es2 gu [] false) es3); [|apply begins_refl|apply fin_same|apply fits_none; discriminate].
  pose proof (Rg []) as R0. rewrite app_nil_r in R0.
  apply (W_take origin_up es2 (Took gq) Reading [] false eq_refl (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl Gg)))).
  apply E_took; [intros N; destruct (N (proj2 Gg))|discriminate].
Qed.
Theorem early_read_as_http : exists g, GRun xp cl2 origin_up gfresh g /\
  c_sent (g_k g) = [q_up] /\ offers_upgrade q_up = true /\ g_cu g = gu /\ s_log (g_s g) = [Took q_up; Took gq] /\ s_write (g_s g) = WOpen.
Proof. exists (mkGst k_up2 es3 gu [] false). split; [exact early_run|]. cbn. split; [reflexivity|]. split; [exact up_offers|]. auto. Qed.

(** HF-F91: with a protocol that does not permit it, the client may not
    begin early: the first step of that run is not one. *)
Theorem strict_no_early g : c_sent (g_k g) = [q_up] -> c_mode (g_k g) <> MSwitched -> ~ EarlyOk strict_p g.
Proof. intros E M Ok. destruct (pending_needs_permit _ _ _ [] E M Ok) as [(_ & X)|(_ & _ & X)]; exact X. Qed.

(** HF-F95: a run here whose two ends are not a run of HF-III-C.  The
    server has a request at position 1 of its log, and the client sent
    one HTTP request: HF-III-D's [HFMulti.conn_asked] fails here. *)
Theorem grun_not_jrun : exists g, GRun xp cl2 origin_up gfresh g /\
  nth_error (s_log (g_s g)) 1 = Some (Took gq) /\ asked (Took gq) = true /\ length (c_sent (g_k g)) = 1 /\
  ~ JRun cl2 origin_up jfresh (g_k g, g_s g).
Proof.
  exists (mkGst k_up2 es3 gu [] false). split; [exact early_run|]. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros J. pose proof (conn_asked _ _ _ _ 1 (Took gq) J eq_refl eq_refl) as L. cbn in L. lia.
Qed.

(** ** An HTTP request read as the new protocol *)
Definition r101 : response := mkResponse (1, 1) 101 (B "Switching Protocols") [(B "Connection", B "upgrade"); (B "Upgrade", B "x-early")] [] [].
Definition t101 : bytes := rser r101.

Lemma t101_octets : RspOctets rstrict (B "GET") t101 r101 CTunnel.
Proof.
  pose proof (resp_exec_sound rstrict false 200 (B "GET") t101 r101 [] CTunnel ltac:(vm_compute; reflexivity)) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W.
Qed.
Lemma r101_ok : SwitchOk q_up [r101].
Proof.
  split; [intros r [<-|[]]; vm_compute; split; reflexivity|].
  intros _. split; [cbn; lia|]. split; [vm_compute; discriminate|].
  split; [intros u I; vm_compute in I; destruct I as [<-|[]]; split; [vm_compute; split; [split; [discriminate|reflexivity]|exact I]|exists (B "x-early"); split; [vm_compute; left; reflexivity|split; reflexivity]]|].
  split; [vm_compute; auto|intros X; vm_compute in X; discriminate X].
Qed.

Definition pk3 : cconn := mkCconn [] [] EOpen [q_up; gq] [q_up; gq] [] uu gu MSend.
Definition pk4 : cconn := mkCconn [] [] EOpen [q_up; gq] [q_up; gq] [] (uu ++ gu) [] MSend.
Definition ps1 : sconn := mkSconn (uu ++ gu) (uu ++ gu) EOpen [] Reading false 0 [] [] [] WOpen [].
Definition ps2 : sconn := mkSconn (uu ++ gu) gu EOpen [Took q_up] Halted false 0 [] [] [] WOpen [].
Definition ps3 : sconn := mkSconn (uu ++ gu) gu EOpen [Took q_up] Halted false 1 [[r101]] [] t101 WSwitched [].
Definition ps4 : sconn := mkSconn (uu ++ gu) gu EOpen [Took q_up] Halted false 1 [[r101]] t101 [] WSwitched [].
Definition pk5 : cconn := mkCconn t101 t101 EOpen [q_up; gq] [q_up; gq] [] (uu ++ gu) [] MSend.
Definition pk6 : cconn := mkCconn t101 [] EOpen [q_up; gq] [gq] [(0, r101)] (uu ++ gu) [] MSwitched.

(** Up to the moment the server has decided to switch: its 101 is not out. *)
Lemma pipe_decided : GRun xp cl2 origin_up gfresh (mkGst pk4 ps3 [] [] false).
Proof.
  assert (Ru : forall z, Req lenient_req (uu ++ z) q_up z false) by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ uu_octets) z)).
  assert (Gu : ReqPersists false q_up) by exact (kept_req _ _ _ (Ru [])).
  assert (R3 : GRun xp cl2 origin_up gfresh (mkGst pk3 sfresh [] [] false)).
  { eapply GR_step; [exact up_written|]. apply (G_client xp cl2 origin_up (mkGst k_up2 sfresh [] [] false) pk3);
      [exact (K_start cl2 k_up2 gq gu false eq_refl eq_refl eq_refl gu_octets ltac:(discriminate) ltac:(discriminate))|intros X; destruct (X eq_refl)|apply begins_nil|apply fin_same|apply pipe_xp]. }
  assert (R4 : GRun xp cl2 origin_up gfresh (mkGst pk4 sfresh [] [] false)).
  { eapply GR_step; [exact R3|]. apply (G_client xp cl2 origin_up (mkGst pk3 sfresh [] [] false) pk4);
      [exact (K_write cl2 pk3 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))|intros X; destruct (X eq_refl)|apply begins_nil|apply fin_same|apply pipe_xp]. }
  assert (R5 : GRun xp cl2 origin_up gfresh (mkGst pk4 ps1 [] [] false)).
  { eapply GR_step; [exact R4|]. apply (G_server xp cl2 origin_up (mkGst pk4 sfresh [] [] false) ps1);
      [exact (W_arrive origin_up sfresh (uu ++ gu) eq_refl ltac:(discriminate))|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply fits_none; discriminate]. }
  assert (R6 : GRun xp cl2 origin_up gfresh (mkGst pk4 ps2 [] [] false)).
  { eapply GR_step; [exact R5|]. apply (G_server xp cl2 origin_up (mkGst pk4 ps1 [] [] false) ps2); [|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply fits_none; discriminate].
    apply (W_take origin_up ps1 (Took q_up) Halted gu false eq_refl (R1_take _ _ _ _ _ _ _ _ (Ru gu) (or_introl eq_refl))).
    apply E_took; [intros N; destruct (N Gu)|discriminate]. }
  assert (Wr : Replied (Took q_up) [r101] t101 CTunnel) by (exists false; apply W_final; [exact t101_octets|reflexivity|intros _; exact up_offers]).
  eapply GR_step; [exact R6|]. apply (G_server xp cl2 origin_up (mkGst pk4 ps2 [] [] false) ps3); [|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply fits_xp].
  refine (W_switch origin_up ps2 (Took q_up) [r101] t101 eq_refl eq_refl eq_refl eq_refl Wr _ _ eq_refl).
  - intros X. destruct (X eq_refl).
  - intros q E. injection E as <-. exact r101_ok.
Qed.

(** HF-F96, the three moments: the server has decided to switch (its log,
    group and [WSwitched] say so), but the 101 is not yet written out, and
    nothing of the new protocol has been sent ([HFSwitch.G_su] waits for
    both). *)
Theorem decided_not_written : exists g, GRun xp cl2 origin_up gfresh g /\ SwitchedOn (g_s g) /\ s_left (g_s g) <> [] /\ g_su g = [].
Proof.
  exists (mkGst pk4 ps3 [] [] false). split; [exact pipe_decided|]. destruct (grun_ends _ _ _ _ _ pipe_decided) as (_ & S & _ & _).
  cbn [g_s g_su] in *. split; [exact (server_switch _ _ S eq_refl)|]. split; [vm_compute; discriminate|reflexivity].
Qed.

(** HF158: the client pipelines a GET behind its upgrade request; the
    server switches on the upgrade request, and the GET's text stays in
    its input ([HFSwitch.pipelined_cut]).  The client reads the 101 and
    switches too: its GET is still waiting, and no HTTP answer to it can
    come ([HFSwitch.client_over]); though its last request is the GET, it
    may now send the new protocol ([HFSwitch.switched_early]). *)
Theorem pipelined_into : exists g, GRun xp cl2 origin_up gfresh g /\
  c_sent (g_k g) = [q_up; gq] /\ c_wait (g_k g) = [gq] /\ c_mode (g_k g) = MSwitched /\
  s_log (g_s g) = [Took q_up] /\ s_write (g_s g) = WSwitched /\ s_in (g_s g) = gu /\ ReqOctets strict gu gq false /\
  SwitchedOn (g_s g) /\ CSwitchedOn (g_k g) /\ EarlyOk xp g.
Proof.
  assert (R8 : GRun xp cl2 origin_up gfresh (mkGst pk4 ps4 [] [] false)).
  { eapply GR_step; [exact pipe_decided|]. apply (G_server xp cl2 origin_up (mkGst pk4 ps3 [] [] false) ps4); [|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|intros X; destruct (X eq_refl)].
    exact (W_write origin_up ps3 t101 [] (eq_sym (app_nil_r _)) (or_intror (or_intror eq_refl))). }
  assert (R9 : GRun xp cl2 origin_up gfresh (mkGst pk5 ps4 [] [] false)).
  { eapply GR_step; [exact R8|]. apply (G_client xp cl2 origin_up (mkGst pk4 ps4 [] [] false) pk5);
      [exact (K_arrive cl2 pk4 t101 eq_refl ltac:(discriminate))|intros X; destruct (X eq_refl)|unfold g_sw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply pipe_xp]. }
  assert (Cs : ClientSays RoleUA EOpen (B "GET") t101 (CRead r101 [] CTunnel)).
  { apply CS_read. rewrite <- (app_nil_r t101). exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (t101_octets false) [])). }
  assert (R10 : GRun xp cl2 origin_up gfresh (mkGst pk6 ps4 [] [] false)).
  { eapply GR_step; [exact R9|]. apply (G_client xp cl2 origin_up (mkGst pk5 ps4 [] [] false) pk6);
      [exact (K_final cl2 pk5 q_up [gq] r101 [] CTunnel (or_introl eq_refl) eq_refl Cs ltac:(vm_compute; reflexivity))|intros X; destruct (X eq_refl)|unfold g_sw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply pipe_xp]. }
  exists (mkGst pk6 ps4 [] [] false). split; [exact R10|]. cbn [g_k g_s].
  destruct (grun_ends _ _ _ _ _ R10) as (K & S & _ & _). cbn [g_k g_s] in K, S.
  do 6 (split; [reflexivity|]). split; [exact gu_octets|]. split; [exact (server_switch _ _ S eq_refl)|]. split; [exact (client_switch _ _ K eq_refl)|].
  apply switched_early; reflexivity.
Qed.

(** ** CONNECT *)
Definition q_cn : request := mkRequest (B "CONNECT") (B "a:80") (1, 1) [(B "Host", B "a:80")] [] [].
Definition cn : bytes := ser q_cn.
Lemma cn_octets : ReqOctets strict cn q_cn false.
Proof. split; [vm_compute; discriminate|]. intros z. exact (ser_roundtrip q_cn z ltac:(vm_compute; reflexivity)). Qed.
Definition r200 : response := mkResponse (1, 1) 200 (B "OK") [] [] [].
Definition t200 : bytes := rser r200.
Lemma t200_octets : RspOctets rstrict (B "CONNECT") t200 r200 CTunnel.
Proof.
  pose proof (resp_exec_sound rstrict false 200 (B "CONNECT") t200 r200 [] CTunnel ltac:(vm_compute; reflexivity)) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W.
Qed.
Lemma r200_ok : SwitchOk q_cn [r200].
Proof. split; [intros r [<-|[]]; vm_compute; split; reflexivity|intros X; vm_compute in X; discriminate X]. Qed.

Definition ck1 : cconn := mkCconn [] [] EOpen [q_cn] [q_cn] [] [] cn MSend.
Definition ck2 : cconn := mkCconn [] [] EOpen [q_cn] [q_cn] [] cn [] MSend.
Definition cs1 : sconn := mkSconn cn cn EOpen [] Reading false 0 [] [] [] WOpen [].
Definition cs2 : sconn := mkSconn cn [] EOpen [Took q_cn] Halted false 0 [] [] [] WOpen [].
Lemma cn_taken : GRun xp cl2 origin_up gfresh (mkGst ck2 cs2 [] [] false).
Proof.
  assert (Rc : forall z, Req lenient_req (cn ++ z) q_cn z false) by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ cn_octets) z)).
  assert (Gc : ReqPersists false q_cn) by exact (kept_req _ _ _ (Rc [])).
  assert (R1 : GRun xp cl2 origin_up gfresh (mkGst ck1 sfresh [] [] false)).
  { eapply GR_step; [apply GR_here|]. apply (G_client xp cl2 origin_up gfresh ck1);
      [exact (K_start cl2 cfresh q_cn cn false eq_refl eq_refl eq_refl cn_octets ltac:(discriminate) ltac:(reflexivity))|intros X; destruct (X eq_refl)|apply begins_nil|apply fin_same|apply pipe_xp]. }
  assert (R2 : GRun xp cl2 origin_up gfresh (mkGst ck2 sfresh [] [] false)).
  { eapply GR_step; [exact R1|]. apply (G_client xp cl2 origin_up (mkGst ck1 sfresh [] [] false) ck2);
      [exact (K_write cl2 ck1 cn [] (or_introl eq_refl) (eq_sym (app_nil_r _)))|intros X; destruct (X eq_refl)|apply begins_nil|apply fin_same|apply pipe_xp]. }
  assert (R3 : GRun xp cl2 origin_up gfresh (mkGst ck2 cs1 [] [] false)).
  { eapply GR_step; [exact R2|]. apply (G_server xp cl2 origin_up (mkGst ck2 sfresh [] [] false) cs1);
      [exact (W_arrive origin_up sfresh cn eq_refl ltac:(discriminate))|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply fits_none; discriminate]. }
  eapply GR_step; [exact R3|]. apply (G_server xp cl2 origin_up (mkGst ck2 cs1 [] [] false) cs2); [|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply fits_none; discriminate].
  pose proof (Rc []) as R0. rewrite app_nil_r in R0.
  apply (W_take origin_up cs1 (Took q_cn) Halted [] false eq_refl (R1_take _ _ _ _ _ _ _ _ R0 (or_introl eq_refl))).
  apply E_took; [intros N; destruct (N Gc)|discriminate].
Qed.

Definition cs3 : sconn := mkSconn cn [] EOpen [Took q_cn] Halted false 1 [[r200]] [] t200 WSwitched [].
Definition cs4 : sconn := mkSconn cn [] EOpen [Took q_cn] Halted false 1 [[r200]] t200 [] WSwitched [].
Definition ck3 : cconn := mkCconn t200 t200 EOpen [q_cn] [q_cn] [] cn [] MSend.
Definition ck4 : cconn := mkCconn t200 [] EOpen [q_cn] [] [(0, r200)] cn [] MSwitched.
Definition cs5 : sconn := mkSconn (cn ++ B "xy") (B "xy") EOpen [Took q_cn] Halted false 1 [[r200]] t200 [] WSwitched [].

(** HF-F96: a CONNECT answered with 200.  Both sides switch; the client
    sends "xy" and the server "zw" in the tunnel; what the server has past
    the HTTP text is exactly the client's tunnel octets
    ([HFSwitch.switch_boundary]). *)
Theorem connect_e : exists g, GRun xp cl2 origin_up gfresh g /\
  c_mode (g_k g) = MSwitched /\ s_write (g_s g) = WSwitched /\ g_cu g = B "xy" /\ s_in (g_s g) = B "xy" /\ g_su g = B "zw" /\
  SwitchedOn (g_s g) /\ CSwitchedOn (g_k g).
Proof.
  assert (Wr : Replied (Took q_cn) [r200] t200 CTunnel) by (exists false; apply W_final; [exact t200_octets|reflexivity|discriminate]).
  assert (R4 : GRun xp cl2 origin_up gfresh (mkGst ck2 cs3 [] [] false)).
  { eapply GR_step; [exact cn_taken|]. apply (G_server xp cl2 origin_up (mkGst ck2 cs2 [] [] false) cs3); [|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply fits_xp].
    refine (W_switch origin_up cs2 (Took q_cn) [r200] t200 eq_refl eq_refl eq_refl eq_refl Wr _ _ eq_refl).
    - intros _ X. discriminate X.
    - intros q E. injection E as <-. exact r200_ok. }
  assert (R5 : GRun xp cl2 origin_up gfresh (mkGst ck2 cs4 [] [] false)).
  { eapply GR_step; [exact R4|]. apply (G_server xp cl2 origin_up (mkGst ck2 cs3 [] [] false) cs4); [|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|intros X; destruct (X eq_refl)].
    exact (W_write origin_up cs3 t200 [] (eq_sym (app_nil_r _)) (or_intror (or_intror eq_refl))). }
  assert (R6 : GRun xp cl2 origin_up gfresh (mkGst ck3 cs4 [] [] false)).
  { eapply GR_step; [exact R5|]. apply (G_client xp cl2 origin_up (mkGst ck2 cs4 [] [] false) ck3);
      [exact (K_arrive cl2 ck2 t200 eq_refl ltac:(discriminate))|intros X; destruct (X eq_refl)|unfold g_sw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply pipe_xp]. }
  assert (Cs : ClientSays RoleUA EOpen (B "CONNECT") t200 (CRead r200 [] CTunnel)).
  { apply CS_read. rewrite <- (app_nil_r t200). exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (t200_octets false) [])). }
  assert (R7 : GRun xp cl2 origin_up gfresh (mkGst ck4 cs4 [] [] false)).
  { eapply GR_step; [exact R6|]. apply (G_client xp cl2 origin_up (mkGst ck3 cs4 [] [] false) ck4);
      [exact (K_final cl2 ck3 q_cn [] r200 [] CTunnel (or_introl eq_refl) eq_refl Cs ltac:(vm_compute; reflexivity))|intros X; destruct (X eq_refl)|unfold g_sw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply pipe_xp]. }
  assert (R8 : GRun xp cl2 origin_up gfresh (mkGst ck4 cs4 (B "xy") [] false)).
  { eapply GR_step; [exact R7|]. apply (G_cu xp cl2 origin_up (mkGst ck4 cs4 [] [] false) (B "xy")). apply switched_early; reflexivity. }
  assert (R9 : GRun xp cl2 origin_up gfresh (mkGst ck4 cs5 (B "xy") [] false)).
  { eapply GR_step; [exact R8|]. apply (G_server xp cl2 origin_up (mkGst ck4 cs4 (B "xy") [] false) cs5); [|unfold g_cw; cbn; apply begins_refl|apply fin_same|intros X; destruct (X eq_refl)].
    exact (W_arrive origin_up cs4 (B "xy") eq_refl ltac:(discriminate)). }
  assert (R10 : GRun xp cl2 origin_up gfresh (mkGst ck4 cs5 (B "xy") (B "zw") false)).
  { eapply GR_step; [exact R9|]. exact (G_su xp cl2 origin_up (mkGst ck4 cs5 (B "xy") [] false) (B "zw") eq_refl eq_refl ltac:(discriminate)). }
  exists (mkGst ck4 cs5 (B "xy") (B "zw") false). split; [exact R10|]. cbn [g_k g_s g_cu g_su].
  destruct (grun_ends _ _ _ _ _ R10) as (K & S & _ & _). cbn [g_k g_s] in K, S.
  do 5 (split; [reflexivity|]). split; [exact (server_switch _ _ S eq_refl)|exact (client_switch _ _ K eq_refl)].
Qed.

(** HF-F96: a CONNECT answered with 403 forms no tunnel: both ends stay in
    HTTP, the switch is refused, the client may not send new-protocol
    octets on it, and it may send its next HTTP request. *)
Definition r403 : response := mkResponse (1, 1) 403 (B "Forbidden") [(B "Content-Length", B "0")] [] [].
Definition t403 : bytes := rser r403.
Lemma t403_octets : RspOctets rstrict (B "CONNECT") t403 r403 CKeep.
Proof.
  pose proof (resp_exec_sound rstrict false 200 (B "CONNECT") t403 r403 [] CKeep ltac:(vm_compute; reflexivity)) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W.
Qed.
Definition ds3 : sconn := mkSconn cn [] EOpen [Took q_cn] Halted false 1 [[r403]] [] t403 WOpen [].
Definition ds4 : sconn := mkSconn cn [] EOpen [Took q_cn] Halted false 1 [[r403]] t403 [] WOpen [].
Definition dk3 : cconn := mkCconn t403 t403 EOpen [q_cn] [q_cn] [] cn [] MSend.
Definition dk4 : cconn := mkCconn t403 [] EOpen [q_cn] [] [(0, r403)] cn [] MSend.
Theorem connect_refused : exists g, GRun xp cl2 origin_up gfresh g /\
  c_mode (g_k g) = MSend /\ s_write (g_s g) = WOpen /\ SwRefused (g_k g) q_cn /\ ~ EarlyOk xp g /\
  exists k', KStep cl2 (g_k g) k' /\ c_sent k' = [q_cn; gq].
Proof.
  assert (Wr : Replied (Took q_cn) [r403] t403 CKeep) by (exists false; apply W_final; [exact t403_octets|reflexivity|discriminate]).
  assert (R4 : GRun xp cl2 origin_up gfresh (mkGst ck2 ds3 [] [] false)).
  { eapply GR_step; [exact cn_taken|]. apply (G_server xp cl2 origin_up (mkGst ck2 cs2 [] [] false) ds3); [|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply fits_none; discriminate].
    refine (W_answer origin_up cs2 (Took q_cn) [r403] t403 CKeep false eq_refl eq_refl eq_refl Wr ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate) (fun X => ltac:(discriminate X))).
    intros _ E. discriminate E. }
  assert (R5 : GRun xp cl2 origin_up gfresh (mkGst ck2 ds4 [] [] false)).
  { eapply GR_step; [exact R4|]. apply (G_server xp cl2 origin_up (mkGst ck2 ds3 [] [] false) ds4); [|unfold g_cw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply fits_none; discriminate].
    exact (W_write origin_up ds3 t403 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)). }
  assert (R6 : GRun xp cl2 origin_up gfresh (mkGst dk3 ds4 [] [] false)).
  { eapply GR_step; [exact R5|]. apply (G_client xp cl2 origin_up (mkGst ck2 ds4 [] [] false) dk3);
      [exact (K_arrive cl2 ck2 t403 eq_refl ltac:(discriminate))|intros X; destruct (X eq_refl)|unfold g_sw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply pipe_xp]. }
  assert (Cs : ClientSays RoleUA EOpen (B "CONNECT") t403 (CRead r403 [] CKeep)).
  { apply CS_read. rewrite <- (app_nil_r t403). exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (t403_octets false) [])). }
  assert (R7 : GRun xp cl2 origin_up gfresh (mkGst dk4 ds4 [] [] false)).
  { eapply GR_step; [exact R6|]. apply (G_client xp cl2 origin_up (mkGst dk3 ds4 [] [] false) dk4);
      [exact (K_final cl2 dk3 q_cn [] r403 [] CKeep (or_introl eq_refl) eq_refl Cs ltac:(vm_compute; reflexivity))|intros X; destruct (X eq_refl)|unfold g_sw; cbn; rewrite ?app_nil_r; apply begins_refl|apply fin_same|apply pipe_xp]. }
  assert (Rf : SwRefused dk4 q_cn) by (split; [exists []; reflexivity|split; [reflexivity|left; reflexivity]]).
  exists (mkGst dk4 ds4 [] [] false). split; [exact R7|]. cbn [g_k g_s]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Rf|].
  split; [exact (refused_no_early xp (mkGst dk4 ds4 [] [] false) q_cn Rf)|].
  eexists. split; [exact (K_start cl2 dk4 gq gu false eq_refl eq_refl eq_refl gu_octets ltac:(discriminate) ltac:(intros _; reflexivity))|reflexivity].
Qed.

(** ** The close of a tunnel *)
Definition t_fin : tun := mkTun (B "ab") [] [] [] EFin EOpen false false true false.

(** HF159–HF160: the client sends "ab" into the tunnel and closes; the
    intermediary detects it, forwards both octets and closes both sides. *)
Theorem tunnel_e : exists t, TRun tfresh t /\ t_shut t = true /\ t_dend t = EFin /\ t_uout t = B "ab" /\ TSettled t.
Proof.
  pose proof (TR_step _ _ _ (TR_here tfresh) (T_down_in tfresh (B "ab") eq_refl eq_refl)) as R1. cbn in R1.
  pose proof (TR_step _ _ _ R1 (T_dend (mkTun (B "ab") [] [] [] EOpen EOpen false false false false) EFin eq_refl ltac:(discriminate))) as R2. cbn in R2.
  pose proof (TR_step _ _ _ R2 (T_detect (mkTun (B "ab") [] [] [] EFin EOpen false false false false) eq_refl eq_refl ltac:(left; discriminate))) as R3. cbn in R3.
  pose proof (TR_step _ _ _ R3 (T_up t_fin (B "ab") eq_refl eq_refl (begins_refl _))) as R4. cbn in R4.
  pose proof (TR_step _ _ _ R4 (T_close (mkTun (B "ab") (B "ab") [] [] EFin EOpen false false true false) eq_refl eq_refl
    ltac:(intros _; left; reflexivity) ltac:(cbn; intros X; destruct (X eq_refl)))) as R5.
  cbn in R5. eexists. split; [exact R5|]. cbn. repeat split; auto.
Qed.
(** The attempt fails: the upstream side does not take the octets.  The
    intermediary closes both sides with "ab" undelivered, and discards
    it ([HFSwitch.tunnel_closed]). *)
Theorem tunnel_fail_e : exists t, TRun tfresh t /\ t_shut t = true /\ t_ufail t = true /\ rest_up t = B "ab".
Proof.
  pose proof (TR_step _ _ _ (TR_here tfresh) (T_down_in tfresh (B "ab") eq_refl eq_refl)) as R1. cbn in R1.
  pose proof (TR_step _ _ _ R1 (T_dend (mkTun (B "ab") [] [] [] EOpen EOpen false false false false) EFin eq_refl ltac:(discriminate))) as R2. cbn in R2.
  pose proof (TR_step _ _ _ R2 (T_detect (mkTun (B "ab") [] [] [] EFin EOpen false false false false) eq_refl eq_refl ltac:(left; discriminate))) as R3. cbn in R3.
  pose proof (TR_step _ _ _ R3 (T_ufail t_fin eq_refl eq_refl ltac:(discriminate) eq_refl ltac:(vm_compute; discriminate))) as R4. cbn in R4.
  pose proof (TR_step _ _ _ R4 (T_close (mkTun (B "ab") [] [] [] EFin EOpen true false true false) eq_refl eq_refl
    ltac:(intros _; right; reflexivity) ltac:(cbn; intros X; destruct (X eq_refl)))) as R5.
  cbn in R5. eexists. split; [exact R5|]. cbn. auto.
Qed.
(** Closing with "ab" neither forwarded nor failed is not a step. *)
Theorem no_early_close : ~ TStep t_fin (mkTun (B "ab") [] [] [] EFin EOpen false false true true).
Proof.
  intros H. destruct (tunnel_flushed _ _ H eq_refl eq_refl) as [(_ & F & _)|(X & _)]; cbn in *; [|discriminate X].
  destruct (F ltac:(discriminate)) as [X|X]; vm_compute in X; discriminate X.
Qed.
(** HF-F94-R1: a failure before the side the data came from has ended is
    not a step, so no later data can be released by it. *)
Theorem no_early_fail : ~ TStep (mkTun (B "ab") [] [] [] EOpen EOpen false false false false) (mkTun (B "ab") [] [] [] EOpen EOpen true false false false).
Proof. intros H. destruct (fail_basis _ _ H eq_refl eq_refl) as (_ & _ & X & _). discriminate X. Qed.
