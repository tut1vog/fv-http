(** * HF-III-F, on concrete octets (HF142 to HF150)

    One proxy ([px0]), a client that sends a POST to it, and the next
    server.
    - [stream_up]: the proxy writes the forwarded header section and the
      first octet of content upstream while the client has not yet sent
      the rest: it does not wait for the whole request;
    - [proxy_run_e]: the next server answers 200, the proxy forwards it
      downstream, goes on to the next request there, and the upstream
      connection is closed on both sides: the two connections end each
      in its own way ([independent_e]);
    - [fwd_all_e], [settled_e], [compliant_e]: the run is one of
      [CompliantPRun], the client got what [FwdAll] lets the proxy make
      of the server's response, and the run is settled;
    - with a request that expects 100-continue: [local_refusal_e], a 407
      of the proxy's own on the header section alone, with a challenge
      for the proxy, the upstream connection never used;
      [forward_continue_e], the header section forwarded and the next
      server's 100 with it; [local_100_open] and [mixed_e], a 100 of the
      proxy's own that leaves its duty open, then the request forwarded
      and the next server's 200. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole H1Ser RSer Server HFContext HFUri HFOctets
  HFStatus HFServerRead HFClientRead HFDuplex HFDuplexEx HFGiven HFRequestFields HFProxy HFPersist HFExpect HFExpectEx HFClient HFAuth HFAccess HFProxyRun.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.

Definition px0 : proxy := mkPx (B "p") (fun _ => false) (fun _ => false) 10 (fun _ => false) (fun _ => false) (fun _ => []) (fun _ _ => false) false None.
Definition f0 : facts := mkFacts KProxy true [] (fun _ => True) false false.
(** Downstream, the client is a user agent and the proxy a server that
    forwards; upstream, the proxy reads as a proxy (HF-F84).  Its guard
    finds the credentials of every request lacking. *)
Definition c_dn : xcfg := mkXcfg Should RoleUA (mkWaiting false false) (fun _ _ => True) true.
Definition c_up : xcfg := mkXcfg Should RoleProxy (mkWaiting false false) (fun _ _ => True) false.
Definition g0 : guard := mkGuard (fun _ => Omitted) (fun _ _ => True).
Definition kp : pcfg := mkPcfg px0 false f0 (fun _ => True) g0 c_dn c_up.

(** ** The two requests *)
Definition q1 : request := mkRequest (B "POST") (B "http://a/") (1, 1) [(B "Host", B "a"); (B "Content-Length", B "2")] (B "xy") [].
Definition hd1 : bytes := lines [B "POST http://a/ HTTP/1.1"; B "Host:a"; B "Content-Length:2"; []].
Definition p1 : xplan := mkPlan q1 hd1 (B "xy") false.
Definition q2 : request := mkRequest (B "POST") (B "/") (1, 1) [(B "Host", B "a"); (B "Via", B "1.1 p"); (B "Content-Length", B "2")] (B "xy") [].
Definition hd2 : bytes := lines [B "POST / HTTP/1.1"; B "Host:a"; B "Via:1.1 p"; B "Content-Length:2"; []].
Definition p2 : xplan := mkPlan q2 hd2 (B "xy") false.

Lemma plan_of q hd : ser q = hd ++ B "xy" -> (exists fs, head_loop strict 100 (ser q) = Ok ((req_method q, req_target q, req_version q), fs) (B "xy")) ->
  ser_ok q = true -> persistent 1 (req_fields q) = true -> PlanOk (mkPlan q hd (B "xy") false).
Proof.
  intros Es (fs & H) Ok Pe. assert (O : ReqOctets strict (ser q) q false).
  { split; [rewrite Es; destruct hd; discriminate|]. intros z. pose proof (ser_roundtrip q z Ok) as R. rewrite Pe in R. exact R. }
  split; [unfold x_all; cbn [x_hd x_bd x_q x_cl]; rewrite <- Es; exact O|split].
  - cbn [x_hd]. intros E. subst hd. apply head_loop_sound in H. destruct (head_cut _ _ _ _ _ H) as (u & E & U & _). rewrite Es in E. cbn in E.
    assert (u = []) by (apply (f_equal (@length _)) in E; rewrite length_app in E; destruct u; [reflexivity|cbn in E; lia]). contradiction.
  - apply head_loop_sound in H. destruct (head_cut _ _ _ _ _ H) as (u & E & _ & K). rewrite Es in E. apply app_inv_tail in E. subst u. exists fs. exact K.
Qed.
Theorem plan1 : PlanOk p1.
Proof. apply plan_of; [vm_compute; reflexivity|eexists; vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
Theorem plan2 : PlanOk p2.
Proof. apply plan_of; [vm_compute; reflexivity|eexists; vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
Lemma name_ok : NameOk px0.
Proof. vm_compute. reflexivity. Qed.
Theorem fwd_e : FwdReq Should px0 q1 q2.
Proof. apply relay_req_ok; [exact name_ok|vm_compute; reflexivity]. Qed.

(** ** The responses *)
Definition r2 : response := mkResponse (1, 1) 200 (B "OK") [(B "Via", B "1.1 p"); (B "Content-Length", B "3")] (B "abc") [].
Definition t2 : bytes := lines [B "HTTP/1.1 200 OK"; B "Via:1.1 p"; B "Content-Length:3"; []] ++ B "abc".
Lemma u2 : RspOctets rstrict (B "POST") t2 r2 CKeep.
Proof. apply octets_of. apply (resp_exec_sound rstrict false 200). vm_compute. reflexivity. Qed.
Lemma fwd200 : FwdResp Should px0 (B "POST") ok3_r r2.
Proof. apply relay_resp_ok; [exact name_ok|intros X; discriminate X|vm_compute; reflexivity]. Qed.

(** ** The states *)
Definition F := false.
Definition T := true.
Definition D0 := xinit c_dn.
Definition D1 := mkX hd1 F F F F [] [] [] [] F [] [] F F F.
Definition D2 := mkX hd1 F F F F [] [] [] hd1 F [] [] F F T.
Definition D3 := mkX (hd1 ++ B "x") F F F F [] [] [] hd1 F [] [] F F T.
Definition D4 := mkX (hd1 ++ B "x") F F F F [] [] [] (hd1 ++ B "x") F [] [] F F T.
Definition D5 := mkX (hd1 ++ B "xy") F F F F [] [] [] (hd1 ++ B "x") F [] [] F F T.
Definition D6 := mkX (hd1 ++ B "xy") F F F F [] [] [] (hd1 ++ B "xy") F [] [] F F T.
Definition D7 := mkX (hd1 ++ B "xy") F F F F [] [] [] (hd1 ++ B "xy") T [(r2, t2)] [] F F T.
Definition D8 := mkX (hd1 ++ B "xy") F F F F [] [] [] (hd1 ++ B "xy") T [(r2, t2)] t2 F F T.
Definition D9 := mkX (hd1 ++ B "xy") F F F F t2 [] [] (hd1 ++ B "xy") T [(r2, t2)] t2 F F T.
Definition D10 := mkX (hd1 ++ B "xy") F F F F t2 t2 [r2] (hd1 ++ B "xy") T [(r2, t2)] t2 F F T.
Definition D11 := mkX (hd1 ++ B "xy") F F F F t2 t2 [r2] (hd1 ++ B "xy") T [(r2, t2)] t2 F T T.
Definition U0 := xinit c_up.
Definition U1 := mkX hd2 F F F F [] [] [] [] F [] [] F F F.
Definition U2 := mkX hd2 F F F F [] [] [] hd2 F [] [] F F T.
Definition U3 := mkX (hd2 ++ B "x") F F F F [] [] [] hd2 F [] [] F F T.
Definition U4 := mkX (hd2 ++ B "xy") F F F F [] [] [] hd2 F [] [] F F T.
Definition U5 := mkX (hd2 ++ B "xy") F F F F [] [] [] (hd2 ++ B "xy") F [] [] F F T.
Definition U6 := mkX (hd2 ++ B "xy") F F F F [] [] [] (hd2 ++ B "xy") T [(ok3_r, ok3)] [] F F T.
Definition U7 := mkX (hd2 ++ B "xy") F F F F [] [] [] (hd2 ++ B "xy") T [(ok3_r, ok3)] ok3 F F T.
Definition U8 := mkX (hd2 ++ B "xy") F F F F ok3 [] [] (hd2 ++ B "xy") T [(ok3_r, ok3)] ok3 F F T.
Definition U9 := mkX (hd2 ++ B "xy") F F F F ok3 ok3 [ok3_r] (hd2 ++ B "xy") T [(ok3_r, ok3)] ok3 F F T.
Definition U10 := mkX (hd2 ++ B "xy") F F T T ok3 ok3 [ok3_r] (hd2 ++ B "xy") T [(ok3_r, ok3)] ok3 F F T.
Definition U11 := mkX (hd2 ++ B "xy") F F T T ok3 ok3 [ok3_r] (hd2 ++ B "xy") T [(ok3_r, ok3)] ok3 T F T.

Definition s1 := mkPS D1 U0 [] 0 0.
Definition s2 := mkPS D2 U0 [] 0 0.
Definition s3 := mkPS D2 U1 [] 0 0.
Definition s4 := mkPS D2 U2 [] 0 0.
Definition s5 := mkPS D3 U2 [] 0 0.
Definition s6 := mkPS D4 U2 [] 0 0.
Definition s7 := mkPS D4 U3 [] 0 0.
Definition s8 := mkPS D5 U3 [] 0 0.
Definition s9 := mkPS D6 U3 [] 0 0.
Definition s10 := mkPS D6 U4 [] 0 0.
Definition s11 := mkPS D6 U5 [] 0 0.
Definition s12 := mkPS D6 U6 [] 0 0.
Definition s13 := mkPS D6 U7 [] 0 0.
Definition s14 := mkPS D6 U8 [] 0 0.
Definition s15 := mkPS D6 U9 [] 0 0.
Definition s16 := mkPS D7 U9 [Some 0] 1 1.
Definition s17 := mkPS D8 U9 [Some 0] 1 1.
Definition s18 := mkPS D9 U9 [Some 0] 1 1.
Definition s19 := mkPS D10 U9 [Some 0] 1 1.
Definition s20 := mkPS D11 U9 [Some 0] 1 1.
Definition s21 := mkPS D11 U10 [Some 0] 1 1.
Definition s22 := mkPS D11 U11 [Some 0] 1 1.

Ltac same := repeat split.
Lemma reads_px t r k : RspOctets rstrict (B "POST") t r k -> ClientSays RoleProxy EOpen (B "POST") (t ++ []) (CRead r [] k).
Proof. intros U. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) [])). Qed.
Ltac nc := intros _ (r & X & _); destruct X.
Lemma persists1 : ReqPersists true q1 /\ ReqPersists false q1.
Proof. unfold ReqPersists. split; apply persists_iff; split; [vm_compute; reflexivity|left; cbn; lia|vm_compute; reflexivity|left; cbn; lia]. Qed.
Lemma persists2 : ReqPersists false q2.
Proof. unfold ReqPersists. apply persists_iff. split; [vm_compute; reflexivity|left; cbn; lia]. Qed.

Lemma st1 : PStep kp p1 p2 (pinit kp) s1.
Proof. exact (P_client kp p1 p2 (pinit kp) D1 (X_write c_dn p1 D0 hd1 eq_refl eq_refl ltac:(vm_compute; discriminate) ltac:(exists (B "xy"); reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same)). Qed.
Lemma st2 : PStep kp p1 p2 s1 s2.
Proof. exact (P_client kp p1 p2 s1 D2 (X_srecv c_dn p1 D1 hd1 ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same)). Qed.
Lemma st3 : PStep kp p1 p2 s2 s3.
Proof.
  refine (P_up kp p1 p2 s2 U1 (X_write c_up p2 U0 hd2 eq_refl eq_refl ltac:(vm_compute; discriminate) ltac:(exists (B "xy"); reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same) _).
  intros _. split; [apply starts_refl|intros _; exists (carried p1 hd1); vm_compute; reflexivity].
Qed.
Lemma st4 : PStep kp p1 p2 s3 s4.
Proof. exact (P_origin kp p1 p2 s3 U2 (X_srecv c_up p2 U1 hd2 ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same)). Qed.
Lemma st5 : PStep kp p1 p2 s4 s5.
Proof. exact (P_client kp p1 p2 s4 D3 (X_write c_dn p1 D2 (B "x") eq_refl eq_refl ltac:(discriminate) ltac:(exists (B "y"); vm_compute; reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same)). Qed.
Lemma st6 : PStep kp p1 p2 s5 s6.
Proof. exact (P_client kp p1 p2 s5 D4 (X_srecv c_dn p1 D3 (B "x") ltac:(discriminate) (starts_refl _)) ltac:(same)). Qed.
Lemma st7 : PStep kp p1 p2 s6 s7.
Proof.
  refine (P_up kp p1 p2 s6 U3 (X_write c_up p2 U2 (B "x") eq_refl eq_refl ltac:(discriminate) ltac:(exists (B "y"); vm_compute; reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same) _).
  intros _. split; [exists (B "x"); reflexivity|intros _; exists []; vm_compute; reflexivity].
Qed.
Lemma st8 : PStep kp p1 p2 s7 s8.
Proof. exact (P_client kp p1 p2 s7 D5 (X_write c_dn p1 D4 (B "y") eq_refl eq_refl ltac:(discriminate) ltac:(exists []; vm_compute; reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same)). Qed.
Lemma st9 : PStep kp p1 p2 s8 s9.
Proof. exact (P_client kp p1 p2 s8 D6 (X_srecv c_dn p1 D5 (B "y") ltac:(discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same)). Qed.
Lemma st10 : PStep kp p1 p2 s9 s10.
Proof.
  refine (P_up kp p1 p2 s9 U4 (X_write c_up p2 U3 (B "y") eq_refl eq_refl ltac:(discriminate) ltac:(exists []; vm_compute; reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same) _).
  intros _. split; [exists (B "xy"); reflexivity|intros _; exists []; vm_compute; reflexivity].
Qed.
Lemma st11 : PStep kp p1 p2 s10 s11.
Proof. exact (P_origin kp p1 p2 s10 U5 (X_srecv c_up p2 U4 (B "xy") ltac:(discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same)). Qed.
Lemma st12 : PStep kp p1 p2 s11 s12.
Proof.
  exact (P_origin kp p1 p2 s11 U6 (X_final c_up p2 U5 ok3_r ok3 CKeep ltac:(exists (B "xy"); reflexivity) eq_refl eq_refl eq_refl ltac:(discriminate) (fun _ => I) (fun _ _ _ => I) u200) ltac:(same)).
Qed.
Lemma st13 : PStep kp p1 p2 s12 s13.
Proof. exact (P_origin kp p1 p2 s12 U7 (X_swrite c_up p2 U6 ok3 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same)). Qed.
Lemma st14 : PStep kp p1 p2 s13 s14.
Proof. exact (P_origin kp p1 p2 s13 U8 (X_crecv c_up p2 U7 ok3 eq_refl ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same)). Qed.
Lemma st15 : PStep kp p1 p2 s14 s15.
Proof.
  exact (P_up kp p1 p2 s14 U9 (X_read c_up p2 U8 ok3_r ok3 [] CKeep eq_refl eq_refl ltac:(vm_compute; reflexivity) (reads_px _ _ _ u200)) ltac:(same)
    ltac:(intros X; contradiction X; reflexivity)).
Qed.
Lemma st16 : PStep kp p1 p2 s15 s16.
Proof.
  exact (P_forward kp p1 p2 s15 D7 ok3_r r2 t2 eq_refl fwd200
    (X_final c_dn p1 D6 r2 t2 CKeep ltac:(exists (B "xy"); reflexivity) eq_refl eq_refl eq_refl ltac:(discriminate) (fun _ => I) (fun _ _ _ => I) u2) eq_refl).
Qed.
Lemma st17 : PStep kp p1 p2 s16 s17.
Proof.
  exact (P_serve kp p1 p2 s16 D8 (X_swrite c_dn p1 D7 t2 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same) eq_refl
    ltac:(intros _ X; discriminate X)).
Qed.
Lemma st18 : PStep kp p1 p2 s17 s18.
Proof. exact (P_client kp p1 p2 s17 D9 (X_crecv c_dn p1 D8 t2 eq_refl ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same)). Qed.
Lemma st19 : PStep kp p1 p2 s18 s19.
Proof. exact (P_client kp p1 p2 s18 D10 (X_read c_dn p1 D9 r2 t2 [] CKeep eq_refl eq_refl ltac:(vm_compute; reflexivity) (reads_whole _ _ _ u2)) ltac:(same)). Qed.
Lemma st20 : PStep kp p1 p2 s19 s20.
Proof.
  refine (P_serve kp p1 p2 s19 D11 (X_next c_dn p1 D10 eq_refl eq_refl eq_refl ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) (proj2 persists1) _) ltac:(same) eq_refl
    (fun _ _ => proj1 persists1)).
  change (map fst (dec D10)) with [r2]. replace (texts (dec D10)) with t2 by (vm_compute; reflexivity).
  exact (W_final _ _ r2 t2 CKeep u2 eq_refl ltac:(discriminate)).
Qed.
Lemma st21 : PStep kp p1 p2 s20 s21.
Proof. exact (P_up kp p1 p2 s20 U10 (X_cshut c_up p2 U9) ltac:(same) ltac:(intros X; contradiction X; reflexivity)). Qed.
Lemma st22 : PStep kp p1 p2 s21 s22.
Proof. exact (P_origin kp p1 p2 s21 U11 (X_sshut c_up p2 U10) ltac:(same)). Qed.

Lemma run7 : PRun kp p1 p2 (pinit kp) s7.
Proof.
  exact (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _
    (prun_one _ _ _ _ _ st1) st2) st3) st4) st5) st6) st7).
Qed.
Theorem proxy_run_e : PRun kp p1 p2 (pinit kp) s22.
Proof.
  refine (prun_trans _ _ _ _ _ _ run7 _).
  exact (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _
    (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _
    (prun_one _ _ _ _ _ st8) st9) st10) st11) st12) st13) st14) st15) st16) st17) st18) st19) st20) st21) st22).
Qed.

(** HF144: upstream, the header section and the first octet of content
    are out, while downstream the client has not sent the rest. *)
Theorem stream_up : PRun kp p1 p2 (pinit kp) s7 /\ HeadSent p2 (up s7) /\ BodyBegun p2 (up s7) /\ ~ BodySent p1 (dn s7) /\ ~ BodyIn p1 (dn s7).
Proof.
  split; [exact run7|]. unfold HeadSent, BodyBegun, BodySent, BodyIn, x_all. cbn [up dn s7 D4 U3 cw sr x_hd x_bd p1 p2].
  split; [exists (B "x"); reflexivity|split; [vm_compute; lia|split; intros E; apply (f_equal (@length _)) in E; vm_compute in E; lia]].
Qed.
(** HF148: downstream the proxy goes on to the next request; upstream
    both ends closed. *)
Theorem independent_e : Ended (up s22) /\ s_next (dn s22) = true /\ s_shut (dn s22) = false /\ c_shut (dn s22) = false.
Proof. repeat split. Qed.
(** HF149: what the client got is what [FwdAll] lets the proxy make of
    the server's response. *)
Theorem fwd_all_e : FwdAll Should px0 1 (proxy_asked q1 q2) (B "POST") [ok3_r] [r2].
Proof. exact (proxy_fwd_all kp p1 p2 s22 proxy_run_e eq_refl eq_refl ltac:(intros [X|[]]; discriminate X)). Qed.
(** A client that talks to a proxy, sends no content without a purpose,
    and no TRACE, OPTIONS or Max-Forwards. *)
Definition kc : client := mkClient false (fun _ _ => true) (fun _ => false).
Lemma wait_none q : WaitOk Should q (mkWaiting false false).
Proof. split; [intros X; discriminate X|intros _; reflexivity]. Qed.
Ltac client_req := split; [vm_compute; reflexivity|split; [intros _ X _; vm_compute in X; repeat (destruct X as [X|X]; [discriminate X|]); destruct X|split; [intros E; vm_compute in E; discriminate E|split; [intros E; vm_compute in E; discriminate E|left; vm_compute; reflexivity]]]].
(** HF-F84: the run passes the entry that carries both sides' duties. *)
Theorem compliant_e : CompliantPRun kc kp p1 p2 s22.
Proof.
  split; [exact plan1|split; [client_req|split; [exact (wait_none _)|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split]]]]]]].
  - intros _. split; [exact plan2|split; [exact fwd_e|exact (wait_none _)]].
  - exact proxy_run_e.
Qed.
Theorem settled_e : PSettled kp p1 p2 s22.
Proof.
  assert (No : ~ Owed q1 (follows p1)) by (intros (E & _); vm_compute in E; discriminate E).
  split; [|split; [right; apply shut_settled; reflexivity|split; [intros (O & _); contradiction|exact (handled_kept _ _ _ _ proxy_run_e)]]].
  unfold Settled, BodySent, x_all. cbn [dn s22 D11 c_shut s_shut c_hold sw cc dec got s_next cw x_hd x_bd p1].
  split; [right; split; reflexivity|split; [right; reflexivity|split; [left; reflexivity|split; [intros _; vm_compute; reflexivity|]]]].
  split; [intros (e & [<-|[]] & X); discriminate X|split; [intros (O & _); contradiction|split; [intros _; reflexivity|]]].
  intros _ (r & [<-|[]] & _ & X). discriminate X.
Qed.

(** ** A request that expects 100-continue (HF-F83, HF-F85, HF-F86)

    The client asks for 100-continue and holds its content back.  Three
    ways for the proxy:
    - [local_refusal_e]: a 407 of its own on the header section alone,
      with a challenge for the proxy; the upstream connection never used;
    - [forward_continue_e]: it forwards the header section, and the next
      server's 100;
    - [local_100_open], [mixed_e]: believing the next server HTTP/1.0
      only, a 100 of its own, which leaves its duty open; then it forwards
      the request and the next server's 200. *)
Definition qe1 : request := mkRequest (B "POST") (B "http://a/") (1, 1) [(B "Host", B "a"); (B "Expect", B "100-continue"); (B "Content-Length", B "2")] (B "xy") [].
Definition hde1 : bytes := lines [B "POST http://a/ HTTP/1.1"; B "Host:a"; B "Expect:100-continue"; B "Content-Length:2"; []].
Definition pe1 : xplan := mkPlan qe1 hde1 (B "xy") false.
Definition qe2 : request := mkRequest (B "POST") (B "/") (1, 1) [(B "Host", B "a"); (B "Expect", B "100-continue"); (B "Via", B "1.1 p"); (B "Content-Length", B "2")] (B "xy") [].
Definition hde2 : bytes := lines [B "POST / HTTP/1.1"; B "Host:a"; B "Expect:100-continue"; B "Via:1.1 p"; B "Content-Length:2"; []].
Definition pe2 : xplan := mkPlan qe2 hde2 (B "xy") false.
Theorem plane1 : PlanOk pe1.
Proof. apply plan_of; [vm_compute; reflexivity|eexists; vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
Theorem plane2 : PlanOk pe2.
Proof. apply plan_of; [vm_compute; reflexivity|eexists; vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
Theorem fwd_ee : FwdReq Should px0 qe1 qe2.
Proof. apply relay_req_ok; [exact name_ok|vm_compute; reflexivity]. Qed.
Lemma owed_e : Owed qe1 (follows pe1).
Proof. split; [vm_compute; reflexivity|split; [cbn; lia|reflexivity]]. Qed.
(** The client waits; the proxy forwards; [kp_old]: it believes the next
    server HTTP/1.0 only. *)
Definition c_wd : xcfg := mkXcfg Should RoleUA (mkWaiting true false) (fun _ _ => True) true.
Definition kp_e : pcfg := mkPcfg px0 false f0 (fun _ => True) g0 c_wd c_up.
Definition kp_old : pcfg := mkPcfg px0 true f0 (fun _ => True) g0 c_wd c_up.
Lemma wait_e : WaitOk Should qe1 (mkWaiting true false).
Proof. split; [intros _; vm_compute; reflexivity|intros _; reflexivity]. Qed.
Ltac nc2 := intros _ (r & [<-|[]] & X & _); discriminate X.

(** The header section, written held back, and received bare: the proxy
    owes an answer. *)
Definition E1 := mkX hde1 T F F F [] [] [] [] F [] [] F F F.
Definition E2 := mkX hde1 T F F F [] [] [] hde1 F [] [] F F T.
Lemma due_e2 : Due pe1 E2.
Proof. split; [exact owed_e|reflexivity]. Qed.
Section Head.
Variable k : pcfg.
Hypothesis Dk : p_dn k = c_wd.
Lemma ste1 : PStep k pe1 pe2 (pinit k) (mkPS E1 (xinit (p_up k)) [] 0 0).
Proof.
  refine (P_client k pe1 pe2 (pinit k) E1 _ ltac:(same)). cbn [pinit dn]. rewrite Dk.
  exact (X_write c_wd pe1 (xinit c_wd) hde1 eq_refl eq_refl ltac:(vm_compute; discriminate) ltac:(exists (B "xy"); reflexivity) ltac:(intros _; cbn; lia) ltac:(nc)).
Qed.
Lemma ste2 : PStep k pe1 pe2 (mkPS E1 (xinit (p_up k)) [] 0 0) (mkPS E2 (xinit (p_up k)) [] 0 0).
Proof.
  refine (P_client k pe1 pe2 (mkPS E1 (xinit (p_up k)) [] 0 0) E2 _ ltac:(same)). cbn [dn]. rewrite Dk.
  exact (X_srecv c_wd pe1 E1 hde1 ltac:(vm_compute; discriminate) (starts_refl _)).
Qed.
Lemma run_e2 : PRun k pe1 pe2 (pinit k) (mkPS E2 (xinit (p_up k)) [] 0 0).
Proof. exact (PR_step _ _ _ _ _ _ (prun_one _ _ _ _ _ ste1) ste2). Qed.
End Head.

(** *** A 407 of the proxy's own, on the header section alone *)
Definition r407 : response := mkResponse (1, 1) 407 (B "Proxy Authentication Required")
  [(B "Proxy-Authenticate", B "Basic"); (B "Content-Length", B "1"); (B "Connection", B "close")] (B "!") [].
Definition t407 : bytes := lines [B "HTTP/1.1 407 Proxy Authentication Required"; B "Proxy-Authenticate:Basic"; B "Content-Length:1"; B "Connection:close"; []] ++ B "!".
Lemma u407 : RspOctets rstrict (B "POST") t407 r407 CClose.
Proof. apply octets_of. apply (resp_exec_sound rstrict false 200). vm_compute. reflexivity. Qed.
Definition basic : chal := mkChal (B "Basic") (IParams []).
Lemma basic_ok : Forall chal_ok [basic].
Proof. constructor; [|constructor]. split; [apply matchb_spec; vm_compute; reflexivity|split; constructor]. Qed.
Lemma challenged407 : Challenged Should at_proxy g0 qe1 (to_resp r407).
Proof.
  split.
  - exists [basic]. split; [|intros _; exists basic; split; [left; reflexivity|exact I]].
    replace (values (pl_asks at_proxy) (to_resp r407)) with [chal_text [basic]] by (vm_compute; reflexivity).
    exact (proj1 (proj2 (challenges_written _ basic_ok))).
  - intros _. left. reflexivity.
  - intros _ _. reflexivity.
  - intros _ X. discriminate X.
Qed.
Lemma local407 : LocalOk kp_e pe1 r407.
Proof.
  split; [exact I|split; [intros X; discriminate X|split; [intros _|intros _; exact challenged407]]]. split; [cbn; lia|split; [vm_compute; split; [exact I|reflexivity]|split]].
  - split; [intros n X; vm_compute in X; repeat (destruct X as [X|X]; [injection X as E; try discriminate E; subst; vm_compute; discriminate|]); destruct X|].
    split; [intros X; discriminate X|split; [intros X; discriminate X|split; [intros _; vm_compute; discriminate|split; [intros X; discriminate X|intros _ X; discriminate X]]]].
  - intros _ _. discriminate.
Qed.
Definition L3 := mkX hde1 T F F F [] [] [] hde1 T [(r407, t407)] [] F F T.
Definition L4 := mkX hde1 T F F F [] [] [] hde1 T [(r407, t407)] t407 F F T.
Definition L5 := mkX hde1 T F F F t407 [] [] hde1 T [(r407, t407)] t407 F F T.
Definition L6 := mkX hde1 T F F F t407 t407 [r407] hde1 T [(r407, t407)] t407 F F T.
Definition L7 := mkX hde1 T F T T t407 t407 [r407] hde1 T [(r407, t407)] t407 F F T.
Definition L8 := mkX hde1 T F T T t407 t407 [r407] hde1 T [(r407, t407)] t407 T F T.
Definition l8 := mkPS L8 U0 [None] 0 0.
Lemma run_l8 : PRun kp_e pe1 pe2 (pinit kp_e) l8.
Proof.
  assert (A : PStep kp_e pe1 pe2 (mkPS E2 U0 [] 0 0) (mkPS L3 U0 [None] 0 0))
    by (exact (P_local kp_e pe1 pe2 (mkPS E2 U0 [] 0 0) L3 r407 t407 local407 (X_final c_wd pe1 E2 r407 t407 CClose (starts_refl _) eq_refl eq_refl eq_refl ltac:(discriminate)
      (fun _ => I) (fun _ _ _ => I) u407) eq_refl (fun _ => I) (fun _ _ _ => I) ltac:(intros _ r0 E; discriminate E))).
  assert (B4 : PStep kp_e pe1 pe2 (mkPS L3 U0 [None] 0 0) (mkPS L4 U0 [None] 0 0))
    by (exact (P_serve kp_e pe1 pe2 (mkPS L3 U0 [None] 0 0) L4 (X_swrite c_wd pe1 L3 t407 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same) eq_refl ltac:(intros _ X; discriminate X))).
  assert (B5 : PStep kp_e pe1 pe2 (mkPS L4 U0 [None] 0 0) (mkPS L5 U0 [None] 0 0))
    by (exact (P_client kp_e pe1 pe2 (mkPS L4 U0 [None] 0 0) L5 (X_crecv c_wd pe1 L4 t407 eq_refl ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same))).
  assert (B6 : PStep kp_e pe1 pe2 (mkPS L5 U0 [None] 0 0) (mkPS L6 U0 [None] 0 0))
    by (exact (P_client kp_e pe1 pe2 (mkPS L5 U0 [None] 0 0) L6 (X_read c_wd pe1 L5 r407 t407 [] CClose eq_refl eq_refl ltac:(vm_compute; reflexivity) (reads_whole _ _ _ u407)) ltac:(same))).
  assert (B7 : PStep kp_e pe1 pe2 (mkPS L6 U0 [None] 0 0) (mkPS L7 U0 [None] 0 0)) by (exact (P_client kp_e pe1 pe2 (mkPS L6 U0 [None] 0 0) L7 (X_cshut c_wd pe1 L6) ltac:(same))).
  assert (B8 : PStep kp_e pe1 pe2 (mkPS L7 U0 [None] 0 0) l8)
    by (exact (P_serve kp_e pe1 pe2 (mkPS L7 U0 [None] 0 0) L8 (X_sshut c_wd pe1 L7) ltac:(same) eq_refl ltac:(intros _ X; discriminate X))).
  exact (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _
    (run_e2 kp_e eq_refl) A) B4) B5) B6) B7) B8).
Qed.
(** HF147, HF-F83, HF-F84, HF-F85: owing an answer, the proxy refuses on
    the header section alone, with a challenge for itself; the client
    sent no content; the upstream connection was never used, and the run
    passes the entry without a forwarded request. *)
Theorem local_refusal_e : CompliantPRun kc kp_e pe1 pe2 l8 /\ up l8 = xinit c_up /\ Due pe1 (dn l8) /\ ~ BodyBegun pe1 L8 /\ Ended L8 /\
  ProxyMet kp_e pe1 pe2 l8 /\ (exists c, In c (read_challenges (values s_proxy_auth (to_resp r407))) /\ gd_fits g0 qe1 c) /\ PSettled kp_e pe1 pe2 l8.
Proof.
  assert (M : ProxyMet kp_e pe1 pe2 l8) by (right; exists 0, (r407, t407); repeat split; exact I).
  split; [|split; [reflexivity|split; [split; [exact owed_e|reflexivity]|split; [unfold BodyBegun; cbn; lia|split; [split; reflexivity|split; [exact M|split]]]]]].
  - split; [exact plane1|split; [client_req|split; [exact wait_e|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split]]]]]]].
    + intros N. contradiction N. reflexivity.
    + exact run_l8.
  - exact (proj1 (local_407_auth _ _ _ local407 eq_refl)).
  - split; [apply shut_settled; reflexivity|split; [left; reflexivity|split; [intros _; left; exact M|exact (handled_kept _ _ _ _ run_l8)]]].
Qed.

(** *** The proxy forwards the header section, and the next server's 100 *)
Definition c100v : response := mkResponse (1, 1) 100 (B "Continue") [(B "Via", B "1.1 p")] [] [].
Definition t100v : bytes := lines [B "HTTP/1.1 100 Continue"; B "Via:1.1 p"; []].
Lemma u100v : RspOctets rstrict (B "POST") t100v c100v CKeep.
Proof. apply octets_of. apply (resp_exec_sound rstrict false 200). vm_compute. reflexivity. Qed.
Lemma fwd100 : FwdResp Should px0 (B "POST") r100 c100v.
Proof. apply relay_resp_ok; [exact name_ok|intros _; reflexivity|vm_compute; reflexivity]. Qed.
Definition V1 := mkX hde2 F F F F [] [] [] [] F [] [] F F F.
Definition Y2 := mkX hde2 F F F F [] [] [] hde2 F [] [] F F T.
Definition Y3 := mkX hde2 F F F F [] [] [] hde2 T [(r100, t100)] [] F F T.
Definition Y4 := mkX hde2 F F F F [] [] [] hde2 T [(r100, t100)] t100 F F T.
Definition Y5 := mkX hde2 F F F F t100 [] [] hde2 T [(r100, t100)] t100 F F T.
Definition Y6 := mkX hde2 F F F F t100 t100 [r100] hde2 T [(r100, t100)] t100 F F T.
Definition B3 := mkX hde1 T F F F [] [] [] hde1 T [(c100v, t100v)] [] F F T.
Definition w2 := mkPS B3 Y6 [Some 0] 1 0.
(** Writing the forwarded header section upstream, once the header
    section is in downstream. *)
Lemma head_up k d o n w : HeadIn pe1 d -> p_up k = c_up -> PStep k pe1 pe2 (mkPS d U0 o n w) (mkPS d V1 o n w).
Proof.
  intros Hi Uk. refine (P_up k pe1 pe2 (mkPS d U0 o n w) V1 _ ltac:(same) _).
  - rewrite Uk. exact (X_write c_up pe2 U0 hde2 eq_refl eq_refl ltac:(vm_compute; discriminate) ltac:(exists (B "xy"); reflexivity) ltac:(discriminate) ltac:(nc)).
  - intros _. split; [exact Hi|intros _; exists (carried pe1 (sr d)); vm_compute; reflexivity].
Qed.
Lemma run_w2 : PRun kp_e pe1 pe2 (pinit kp_e) w2.
Proof.
  assert (A1 : PStep kp_e pe1 pe2 (mkPS E2 U0 [] 0 0) (mkPS E2 V1 [] 0 0)) by (exact (head_up kp_e E2 [] 0 0 (starts_refl _) eq_refl)).
  assert (A2 : PStep kp_e pe1 pe2 (mkPS E2 V1 [] 0 0) (mkPS E2 Y2 [] 0 0))
    by (exact (P_origin kp_e pe1 pe2 (mkPS E2 V1 [] 0 0) Y2 (X_srecv c_up pe2 V1 hde2 ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same))).
  assert (A3 : PStep kp_e pe1 pe2 (mkPS E2 Y2 [] 0 0) (mkPS E2 Y3 [] 0 0))
    by (exact (P_origin kp_e pe1 pe2 (mkPS E2 Y2 [] 0 0) Y3 (X_interim c_up pe2 Y2 r100 t100 CKeep (starts_refl _) eq_refl eq_refl ltac:(cbn; lia) eq_refl eq_refl u100) ltac:(same))).
  assert (A4 : PStep kp_e pe1 pe2 (mkPS E2 Y3 [] 0 0) (mkPS E2 Y4 [] 0 0))
    by (exact (P_origin kp_e pe1 pe2 (mkPS E2 Y3 [] 0 0) Y4 (X_swrite c_up pe2 Y3 t100 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same))).
  assert (A5 : PStep kp_e pe1 pe2 (mkPS E2 Y4 [] 0 0) (mkPS E2 Y5 [] 0 0))
    by (exact (P_origin kp_e pe1 pe2 (mkPS E2 Y4 [] 0 0) Y5 (X_crecv c_up pe2 Y4 t100 eq_refl ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same))).
  assert (A6 : PStep kp_e pe1 pe2 (mkPS E2 Y5 [] 0 0) (mkPS E2 Y6 [] 0 0))
    by (exact (P_up kp_e pe1 pe2 (mkPS E2 Y5 [] 0 0) Y6 (X_read c_up pe2 Y5 r100 t100 [] CKeep eq_refl eq_refl ltac:(vm_compute; reflexivity) (reads_px _ _ _ u100)) ltac:(same)
      ltac:(intros X; contradiction X; reflexivity))).
  assert (A7 : PStep kp_e pe1 pe2 (mkPS E2 Y6 [] 0 0) w2)
    by (exact (P_forward kp_e pe1 pe2 (mkPS E2 Y6 [] 0 0) B3 r100 c100v t100v eq_refl fwd100
      (X_interim c_wd pe1 E2 c100v t100v CKeep (starts_refl _) eq_refl eq_refl ltac:(cbn; lia) eq_refl eq_refl u100v) eq_refl)).
  exact (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _
    (run_e2 kp_e eq_refl) A1) A2) A3) A4) A5) A6) A7).
Qed.
(** HF146, HF-F83: owing an answer, the proxy forwarded the header
    section, and the next server's 100 answers the client. *)
Theorem forward_continue_e : PRun kp_e pe1 pe2 (pinit kp_e) w2 /\ Due pe1 (dn w2) /\ ProxyMet kp_e pe1 pe2 w2 /\ HFExpect.Answered (dec (dn w2)) /\
  src w2 = [Some 0] /\ ~ BodyBegun pe1 (dn w2).
Proof.
  split; [exact run_w2|split; [split; [exact owed_e|reflexivity]|split; [left; apply starts_refl|split; [|split; [reflexivity|unfold BodyBegun; cbn; lia]]]]].
  exists (c100v, t100v). split; [left; reflexivity|left; reflexivity].
Qed.

(** *** A 100 of the proxy's own, then the next server's 200 *)
Definition A3 := mkX hde1 T F F F [] [] [] hde1 T [(r100, t100)] [] F F T.
Definition w1 := mkPS A3 U0 [None] 0 0.
Lemma local100 : LocalOk kp_old pe1 r100.
Proof. split; [exact I|split; [intros _; reflexivity|split; [cbn; lia|intros X; discriminate X]]]. Qed.
Lemma st_w1 : PStep kp_old pe1 pe2 (mkPS E2 U0 [] 0 0) w1.
Proof.
  exact (P_local kp_old pe1 pe2 (mkPS E2 U0 [] 0 0) A3 r100 t100 local100 (X_interim c_wd pe1 E2 r100 t100 CKeep (starts_refl _) eq_refl eq_refl ltac:(cbn; lia) eq_refl eq_refl u100) eq_refl
    ltac:(intros X; discriminate X) ltac:(intros X; discriminate X) ltac:(intros X; discriminate X)).
Qed.
Lemma run_w1 : PRun kp_old pe1 pe2 (pinit kp_old) w1.
Proof. exact (PR_step _ _ _ _ _ _ (run_e2 kp_old eq_refl) st_w1). Qed.
(** HF-F83: the 100 answers the client, as an origin server's would; the
    proxy's duty is still open: it has neither forwarded the header
    section nor given a final response. *)
Theorem local_100_open : PRun kp_old pe1 pe2 (pinit kp_old) w1 /\ Due pe1 (dn w1) /\ HFExpect.Answered (dec (dn w1)) /\ ~ ProxyMet kp_old pe1 pe2 w1.
Proof.
  split; [exact run_w1|split; [split; [exact owed_e|reflexivity]|split; [exists (r100, t100); split; [left; reflexivity|left; reflexivity]|]]].
  intros [(z & E)|(j & e & Ne & _ & If & _)]; [discriminate E|]. destruct j as [|[|j]]; cbn in Ne; try discriminate Ne. injection Ne as <-. discriminate If.
Qed.
Definition A4 := mkX hde1 T F F F [] [] [] hde1 T [(r100, t100)] t100 F F T.
Definition A5 := mkX hde1 T F F F t100 [] [] hde1 T [(r100, t100)] t100 F F T.
Definition A6 := mkX hde1 T F F F t100 t100 [r100] hde1 T [(r100, t100)] t100 F F T.
Definition A7 := mkX hde1 F F F F t100 t100 [r100] hde1 T [(r100, t100)] t100 F F T.
Definition A8 := mkX (hde1 ++ B "xy") F F F F t100 t100 [r100] hde1 T [(r100, t100)] t100 F F T.
Definition A9 := mkX (hde1 ++ B "xy") F F F F t100 t100 [r100] (hde1 ++ B "xy") T [(r100, t100)] t100 F F T.
Definition V2 := mkX (hde2 ++ B "xy") F F F F [] [] [] [] F [] [] F F F.
Definition V3 := mkX (hde2 ++ B "xy") F F F F [] [] [] (hde2 ++ B "xy") F [] [] F F F.
Definition V4 := mkX (hde2 ++ B "xy") F F F F [] [] [] (hde2 ++ B "xy") T [(ok3_r, ok3)] [] F F F.
Definition V5 := mkX (hde2 ++ B "xy") F F F F [] [] [] (hde2 ++ B "xy") T [(ok3_r, ok3)] ok3 F F F.
Definition V6 := mkX (hde2 ++ B "xy") F F F F ok3 [] [] (hde2 ++ B "xy") T [(ok3_r, ok3)] ok3 F F F.
Definition V7 := mkX (hde2 ++ B "xy") F F F F ok3 ok3 [ok3_r] (hde2 ++ B "xy") T [(ok3_r, ok3)] ok3 F F F.
Definition V8 := mkX (hde2 ++ B "xy") F F T T ok3 ok3 [ok3_r] (hde2 ++ B "xy") T [(ok3_r, ok3)] ok3 F F F.
Definition V9 := mkX (hde2 ++ B "xy") F F T T ok3 ok3 [ok3_r] (hde2 ++ B "xy") T [(ok3_r, ok3)] ok3 T F F.
Definition A10 := mkX (hde1 ++ B "xy") F F F F t100 t100 [r100] (hde1 ++ B "xy") T [(r100, t100); (r2, t2)] t100 F F T.
Definition A11 := mkX (hde1 ++ B "xy") F F F F t100 t100 [r100] (hde1 ++ B "xy") T [(r100, t100); (r2, t2)] (t100 ++ t2) F F T.
Definition A12 := mkX (hde1 ++ B "xy") F F F F (t100 ++ t2) t100 [r100] (hde1 ++ B "xy") T [(r100, t100); (r2, t2)] (t100 ++ t2) F F T.
Definition A13 := mkX (hde1 ++ B "xy") F F F F (t100 ++ t2) (t100 ++ t2) [r100; r2] (hde1 ++ B "xy") T [(r100, t100); (r2, t2)] (t100 ++ t2) F F T.
Definition A14 := mkX (hde1 ++ B "xy") F F T T (t100 ++ t2) (t100 ++ t2) [r100; r2] (hde1 ++ B "xy") T [(r100, t100); (r2, t2)] (t100 ++ t2) F F T.
Definition A15 := mkX (hde1 ++ B "xy") F F T T (t100 ++ t2) (t100 ++ t2) [r100; r2] (hde1 ++ B "xy") T [(r100, t100); (r2, t2)] (t100 ++ t2) T F T.
Definition w_end := mkPS A15 V9 [None; Some 0] 1 1.
Lemma run_end : PRun kp_old pe1 pe2 (pinit kp_old) w_end.
Proof.
  set (o := [None] : list (option nat)).
  assert (C1 : PStep kp_old pe1 pe2 w1 (mkPS A3 V1 o 0 0)) by (exact (head_up kp_old A3 o 0 0 (starts_refl _) eq_refl)).
  assert (C2 : PStep kp_old pe1 pe2 (mkPS A3 V1 o 0 0) (mkPS A4 V1 o 0 0))
    by (exact (P_serve kp_old pe1 pe2 (mkPS A3 V1 o 0 0) A4 (X_swrite c_wd pe1 A3 t100 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same) eq_refl ltac:(intros _ X; discriminate X))).
  assert (C3 : PStep kp_old pe1 pe2 (mkPS A4 V1 o 0 0) (mkPS A5 V1 o 0 0))
    by (exact (P_client kp_old pe1 pe2 (mkPS A4 V1 o 0 0) A5 (X_crecv c_wd pe1 A4 t100 eq_refl ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same))).
  assert (C4 : PStep kp_old pe1 pe2 (mkPS A5 V1 o 0 0) (mkPS A6 V1 o 0 0))
    by (exact (P_client kp_old pe1 pe2 (mkPS A5 V1 o 0 0) A6 (X_read c_wd pe1 A5 r100 t100 [] CKeep eq_refl eq_refl ltac:(vm_compute; reflexivity) (reads_whole _ _ _ u100)) ltac:(same))).
  assert (C5 : PStep kp_old pe1 pe2 (mkPS A6 V1 o 0 0) (mkPS A7 V1 o 0 0))
    by (exact (P_client kp_old pe1 pe2 (mkPS A6 V1 o 0 0) A7 (X_go c_wd pe1 A6 eq_refl ltac:(exists r100; split; [left; reflexivity|left; reflexivity])) ltac:(same))).
  assert (C6 : PStep kp_old pe1 pe2 (mkPS A7 V1 o 0 0) (mkPS A8 V1 o 0 0))
    by (exact (P_client kp_old pe1 pe2 (mkPS A7 V1 o 0 0) A8 (X_write c_wd pe1 A7 (B "xy") eq_refl eq_refl ltac:(discriminate) ltac:(exists []; vm_compute; reflexivity) ltac:(discriminate) ltac:(nc2)) ltac:(same))).
  assert (C7 : PStep kp_old pe1 pe2 (mkPS A8 V1 o 0 0) (mkPS A9 V1 o 0 0))
    by (exact (P_client kp_old pe1 pe2 (mkPS A8 V1 o 0 0) A9 (X_srecv c_wd pe1 A8 (B "xy") ltac:(discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same))).
  assert (C8 : PStep kp_old pe1 pe2 (mkPS A9 V1 o 0 0) (mkPS A9 V2 o 0 0)).
  { refine (P_up kp_old pe1 pe2 (mkPS A9 V1 o 0 0) V2 (X_write c_up pe2 V1 (B "xy") eq_refl eq_refl ltac:(discriminate) ltac:(exists []; vm_compute; reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same) _).
    intros _. split; [exists (B "xy"); reflexivity|intros _; exists []; vm_compute; reflexivity]. }
  assert (C9 : PStep kp_old pe1 pe2 (mkPS A9 V2 o 0 0) (mkPS A9 V3 o 0 0))
    by (exact (P_origin kp_old pe1 pe2 (mkPS A9 V2 o 0 0) V3 (X_srecv c_up pe2 V2 (hde2 ++ B "xy") ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same))).
  assert (C10 : PStep kp_old pe1 pe2 (mkPS A9 V3 o 0 0) (mkPS A9 V4 o 0 0))
    by (exact (P_origin kp_old pe1 pe2 (mkPS A9 V3 o 0 0) V4 (X_final c_up pe2 V3 ok3_r ok3 CKeep ltac:(exists (B "xy"); reflexivity) eq_refl eq_refl eq_refl ltac:(discriminate) (fun _ => I) (fun _ _ _ => I) u200) ltac:(same))).
  assert (C11 : PStep kp_old pe1 pe2 (mkPS A9 V4 o 0 0) (mkPS A9 V5 o 0 0))
    by (exact (P_origin kp_old pe1 pe2 (mkPS A9 V4 o 0 0) V5 (X_swrite c_up pe2 V4 ok3 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same))).
  assert (C12 : PStep kp_old pe1 pe2 (mkPS A9 V5 o 0 0) (mkPS A9 V6 o 0 0))
    by (exact (P_origin kp_old pe1 pe2 (mkPS A9 V5 o 0 0) V6 (X_crecv c_up pe2 V5 ok3 eq_refl ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same))).
  assert (C13 : PStep kp_old pe1 pe2 (mkPS A9 V6 o 0 0) (mkPS A9 V7 o 0 0))
    by (exact (P_up kp_old pe1 pe2 (mkPS A9 V6 o 0 0) V7 (X_read c_up pe2 V6 ok3_r ok3 [] CKeep eq_refl eq_refl ltac:(vm_compute; reflexivity) (reads_px _ _ _ u200)) ltac:(same)
      ltac:(intros X; contradiction X; reflexivity))).
  assert (C14 : PStep kp_old pe1 pe2 (mkPS A9 V7 o 0 0) (mkPS A10 V7 [None; Some 0] 1 1))
    by (exact (P_forward kp_old pe1 pe2 (mkPS A9 V7 o 0 0) A10 ok3_r r2 t2 eq_refl fwd200
      (X_final c_wd pe1 A9 r2 t2 CKeep ltac:(exists (B "xy"); reflexivity) eq_refl eq_refl eq_refl ltac:(discriminate) (fun _ => I) (fun _ _ _ => I) u2) eq_refl)).
  set (o2 := [None; Some 0] : list (option nat)).
  assert (C15 : PStep kp_old pe1 pe2 (mkPS A10 V7 o2 1 1) (mkPS A11 V7 o2 1 1))
    by (exact (P_serve kp_old pe1 pe2 (mkPS A10 V7 o2 1 1) A11 (X_swrite c_wd pe1 A10 t2 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same) eq_refl ltac:(intros _ X; discriminate X))).
  assert (C16 : PStep kp_old pe1 pe2 (mkPS A11 V7 o2 1 1) (mkPS A12 V7 o2 1 1))
    by (exact (P_client kp_old pe1 pe2 (mkPS A11 V7 o2 1 1) A12 (X_crecv c_wd pe1 A11 t2 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same))).
  assert (C17 : PStep kp_old pe1 pe2 (mkPS A12 V7 o2 1 1) (mkPS A13 V7 o2 1 1))
    by (exact (P_client kp_old pe1 pe2 (mkPS A12 V7 o2 1 1) A13 (X_read c_wd pe1 A12 r2 t2 [] CKeep eq_refl eq_refl ltac:(vm_compute; reflexivity) (reads_whole _ _ _ u2)) ltac:(same))).
  assert (C18 : PStep kp_old pe1 pe2 (mkPS A13 V7 o2 1 1) (mkPS A14 V7 o2 1 1)) by (exact (P_client kp_old pe1 pe2 (mkPS A13 V7 o2 1 1) A14 (X_cshut c_wd pe1 A13) ltac:(same))).
  assert (C19 : PStep kp_old pe1 pe2 (mkPS A14 V7 o2 1 1) (mkPS A15 V7 o2 1 1))
    by (exact (P_serve kp_old pe1 pe2 (mkPS A14 V7 o2 1 1) A15 (X_sshut c_wd pe1 A14) ltac:(same) eq_refl ltac:(intros _ X; discriminate X))).
  assert (C20 : PStep kp_old pe1 pe2 (mkPS A15 V7 o2 1 1) (mkPS A15 V8 o2 1 1))
    by (exact (P_up kp_old pe1 pe2 (mkPS A15 V7 o2 1 1) V8 (X_cshut c_up pe2 V7) ltac:(same) ltac:(intros X; contradiction X; reflexivity))).
  assert (C21 : PStep kp_old pe1 pe2 (mkPS A15 V8 o2 1 1) w_end) by (exact (P_origin kp_old pe1 pe2 (mkPS A15 V8 o2 1 1) V9 (X_sshut c_up pe2 V8) ltac:(same))).
  repeat (eapply PR_step; [|eassumption]). exact run_w1.
Qed.
(** HF-F86: a 100 of the proxy's own and the next server's 200 on one
    connection to the client: the forwarded one is what [FwdAll] lets
    the proxy make of the next server's, the other its own; the
    exchange is settled, closed after its final response with nothing
    read upstream left unhandled. *)
Theorem mixed_e : PRun kp_old pe1 pe2 (pinit kp_old) w_end /\ map fst (dec (dn w_end)) = [r100; r2] /\
  FwdAll Should px0 1 (proxy_asked qe1 qe2) (B "POST") [ok3_r] (forwarded (dec (dn w_end)) (src w_end)) /\ forwarded (dec (dn w_end)) (src w_end) = [r2] /\
  LocalOk kp_old pe1 r100 /\ PSettled kp_old pe1 pe2 w_end.
Proof.
  destruct (proxy_fwd_mix _ _ _ _ run_end eq_refl eq_refl) as [Fa Lo].
  split; [exact run_end|split; [reflexivity|split; [exact Fa|split; [reflexivity|split; [exact (Lo 0 (r100, t100) eq_refl eq_refl)|]]]]].
  split; [apply shut_settled; reflexivity|split; [right; apply shut_settled; reflexivity|split; [intros _; left; left; exists (B "xy"); reflexivity|exact (handled_kept _ _ _ _ run_end)]]].
Qed.

(** *** Content with the header section (HF-F83-R1)

    The client does not wait: the header section and a first octet of
    content come in one piece.  The server never had the header section
    bare, so an origin server would owe nothing ([Due] fails); the proxy
    owes all the same ([ProxyDue]), and meets it by forwarding the header
    section. *)
Definition F1 := mkX (hde1 ++ B "x") F F F F [] [] [] [] F [] [] F F F.
Definition F2 := mkX (hde1 ++ B "x") F F F F [] [] [] (hde1 ++ B "x") F [] [] F F F.
Lemma run_f2 : PRun kp pe1 pe2 (pinit kp) (mkPS F2 U0 [] 0 0).
Proof.
  assert (A1 : PStep kp pe1 pe2 (pinit kp) (mkPS F1 U0 [] 0 0))
    by (exact (P_client kp pe1 pe2 (pinit kp) F1 (X_write c_dn pe1 D0 (hde1 ++ B "x") eq_refl eq_refl ltac:(vm_compute; discriminate)
      ltac:(exists (B "y"); vm_compute; reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same))).
  assert (A2 : PStep kp pe1 pe2 (mkPS F1 U0 [] 0 0) (mkPS F2 U0 [] 0 0))
    by (exact (P_client kp pe1 pe2 (mkPS F1 U0 [] 0 0) F2 (X_srecv c_dn pe1 F1 (hde1 ++ B "x") ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same))).
  exact (PR_step _ _ _ _ _ _ (prun_one _ _ _ _ _ A1) A2).
Qed.
Theorem early_body_e : PRun kp pe1 pe2 (pinit kp) (mkPS F2 U0 [] 0 0) /\ ~ Due pe1 F2 /\ ProxyDue pe1 F2 /\ ~ ProxyMet kp pe1 pe2 (mkPS F2 U0 [] 0 0) /\
  PRun kp pe1 pe2 (pinit kp) (mkPS F2 V1 [] 0 0) /\ ProxyMet kp pe1 pe2 (mkPS F2 V1 [] 0 0).
Proof.
  assert (Hi : HeadIn pe1 F2) by (exists (B "x"); reflexivity).
  split; [exact run_f2|split; [intros (_ & B0); discriminate B0|split; [exact (conj owed_e Hi)|split]]].
  - intros [(z & E)|(j & e & Ne & _)]; [discriminate E|destruct j; discriminate Ne].
  - split; [exact (PR_step _ _ _ _ _ _ run_f2 (head_up kp F2 [] 0 0 Hi eq_refl))|left; apply starts_refl].
Qed.
(** HF-F84-R1: in the run of [compliant_e], the next server's 200 rests
    on the octets it had received, the header section at least. *)
Theorem upstream_basis_e : exists b, Starts hd2 b /\ Starts b (sr (up s22)) /\ x_by c_up b ok3_r.
Proof. exact (upstream_basis _ _ _ _ _ compliant_e (ok3_r, ok3) (or_introl eq_refl) eq_refl). Qed.
