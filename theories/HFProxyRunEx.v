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
    - [local_refusal_e]: a 407 of the proxy's own, on the header section
      alone; the upstream connection is never used. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole H1Ser RSer Server HFContext HFUri HFOctets
  HFStatus HFServerRead HFClientRead HFDuplex HFDuplexEx HFGiven HFRequestFields HFProxy HFPersist HFExpect HFExpectEx HFProxyRun.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.

Definition px0 : proxy := mkPx (B "p") (fun _ => false) (fun _ => false) 10 (fun _ => false) (fun _ => false) (fun _ => []) (fun _ _ => false) false None.
Definition f0 : facts := mkFacts KProxy true [] (fun _ => True) false false.
Definition c_any : xcfg := mkXcfg Should RoleUA (mkWaiting false false) (fun _ _ => True).
Definition kp : pcfg := mkPcfg px0 false f0 (fun _ => True) c_any c_any.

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
Definition D0 := xinit c_any.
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
Definition U0 := xinit c_any.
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

Definition s1 := mkPS D1 U0 [] 0.
Definition s2 := mkPS D2 U0 [] 0.
Definition s3 := mkPS D2 U1 [] 0.
Definition s4 := mkPS D2 U2 [] 0.
Definition s5 := mkPS D3 U2 [] 0.
Definition s6 := mkPS D4 U2 [] 0.
Definition s7 := mkPS D4 U3 [] 0.
Definition s8 := mkPS D5 U3 [] 0.
Definition s9 := mkPS D6 U3 [] 0.
Definition s10 := mkPS D6 U4 [] 0.
Definition s11 := mkPS D6 U5 [] 0.
Definition s12 := mkPS D6 U6 [] 0.
Definition s13 := mkPS D6 U7 [] 0.
Definition s14 := mkPS D6 U8 [] 0.
Definition s15 := mkPS D6 U9 [] 0.
Definition s16 := mkPS D7 U9 [Some 0] 1.
Definition s17 := mkPS D8 U9 [Some 0] 1.
Definition s18 := mkPS D9 U9 [Some 0] 1.
Definition s19 := mkPS D10 U9 [Some 0] 1.
Definition s20 := mkPS D11 U9 [Some 0] 1.
Definition s21 := mkPS D11 U10 [Some 0] 1.
Definition s22 := mkPS D11 U11 [Some 0] 1.

Ltac same := repeat split.
Ltac nc := intros _ (r & X & _); destruct X.
Lemma persists1 : ReqPersists true q1 /\ ReqPersists false q1.
Proof. unfold ReqPersists. split; apply persists_iff; split; [vm_compute; reflexivity|left; cbn; lia|vm_compute; reflexivity|left; cbn; lia]. Qed.
Lemma persists2 : ReqPersists false q2.
Proof. unfold ReqPersists. apply persists_iff. split; [vm_compute; reflexivity|left; cbn; lia]. Qed.

Lemma st1 : PStep kp p1 p2 (pinit kp) s1.
Proof. exact (P_client kp p1 p2 (pinit kp) D1 (X_write c_any p1 D0 hd1 eq_refl eq_refl ltac:(vm_compute; discriminate) ltac:(exists (B "xy"); reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same)). Qed.
Lemma st2 : PStep kp p1 p2 s1 s2.
Proof. exact (P_client kp p1 p2 s1 D2 (X_srecv c_any p1 D1 hd1 ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same)). Qed.
Lemma st3 : PStep kp p1 p2 s2 s3.
Proof.
  refine (P_up kp p1 p2 s2 U1 (X_write c_any p2 U0 hd2 eq_refl eq_refl ltac:(vm_compute; discriminate) ltac:(exists (B "xy"); reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same) _).
  intros _. split; [apply starts_refl|intros _; exists (carried p1 hd1); vm_compute; reflexivity].
Qed.
Lemma st4 : PStep kp p1 p2 s3 s4.
Proof. exact (P_origin kp p1 p2 s3 U2 (X_srecv c_any p2 U1 hd2 ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same)). Qed.
Lemma st5 : PStep kp p1 p2 s4 s5.
Proof. exact (P_client kp p1 p2 s4 D3 (X_write c_any p1 D2 (B "x") eq_refl eq_refl ltac:(discriminate) ltac:(exists (B "y"); vm_compute; reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same)). Qed.
Lemma st6 : PStep kp p1 p2 s5 s6.
Proof. exact (P_client kp p1 p2 s5 D4 (X_srecv c_any p1 D3 (B "x") ltac:(discriminate) (starts_refl _)) ltac:(same)). Qed.
Lemma st7 : PStep kp p1 p2 s6 s7.
Proof.
  refine (P_up kp p1 p2 s6 U3 (X_write c_any p2 U2 (B "x") eq_refl eq_refl ltac:(discriminate) ltac:(exists (B "y"); vm_compute; reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same) _).
  intros _. split; [exists (B "x"); reflexivity|intros _; exists []; vm_compute; reflexivity].
Qed.
Lemma st8 : PStep kp p1 p2 s7 s8.
Proof. exact (P_client kp p1 p2 s7 D5 (X_write c_any p1 D4 (B "y") eq_refl eq_refl ltac:(discriminate) ltac:(exists []; vm_compute; reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same)). Qed.
Lemma st9 : PStep kp p1 p2 s8 s9.
Proof. exact (P_client kp p1 p2 s8 D6 (X_srecv c_any p1 D5 (B "y") ltac:(discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same)). Qed.
Lemma st10 : PStep kp p1 p2 s9 s10.
Proof.
  refine (P_up kp p1 p2 s9 U4 (X_write c_any p2 U3 (B "y") eq_refl eq_refl ltac:(discriminate) ltac:(exists []; vm_compute; reflexivity) ltac:(discriminate) ltac:(nc)) ltac:(same) _).
  intros _. split; [exists (B "xy"); reflexivity|intros _; exists []; vm_compute; reflexivity].
Qed.
Lemma st11 : PStep kp p1 p2 s10 s11.
Proof. exact (P_origin kp p1 p2 s10 U5 (X_srecv c_any p2 U4 (B "xy") ltac:(discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same)). Qed.
Lemma st12 : PStep kp p1 p2 s11 s12.
Proof.
  exact (P_origin kp p1 p2 s11 U6 (X_final c_any p2 U5 ok3_r ok3 CKeep ltac:(exists (B "xy"); reflexivity) eq_refl eq_refl eq_refl ltac:(discriminate) I (fun _ _ => I) u200) ltac:(same)).
Qed.
Lemma st13 : PStep kp p1 p2 s12 s13.
Proof. exact (P_origin kp p1 p2 s12 U7 (X_swrite c_any p2 U6 ok3 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same)). Qed.
Lemma st14 : PStep kp p1 p2 s13 s14.
Proof. exact (P_origin kp p1 p2 s13 U8 (X_crecv c_any p2 U7 ok3 eq_refl ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same)). Qed.
Lemma st15 : PStep kp p1 p2 s14 s15.
Proof.
  exact (P_up kp p1 p2 s14 U9 (X_read c_any p2 U8 ok3_r ok3 [] CKeep eq_refl eq_refl ltac:(vm_compute; reflexivity) (reads_whole _ _ _ u200)) ltac:(same)
    ltac:(intros X; contradiction X; reflexivity)).
Qed.
Lemma st16 : PStep kp p1 p2 s15 s16.
Proof.
  exact (P_forward kp p1 p2 s15 D7 ok3_r r2 t2 eq_refl fwd200
    (X_final c_any p1 D6 r2 t2 CKeep ltac:(exists (B "xy"); reflexivity) eq_refl eq_refl eq_refl ltac:(discriminate) I (fun _ _ => I) u2) eq_refl).
Qed.
Lemma st17 : PStep kp p1 p2 s16 s17.
Proof.
  exact (P_serve kp p1 p2 s16 D8 (X_swrite c_any p1 D7 t2 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same) eq_refl
    ltac:(intros _ X; discriminate X)).
Qed.
Lemma st18 : PStep kp p1 p2 s17 s18.
Proof. exact (P_client kp p1 p2 s17 D9 (X_crecv c_any p1 D8 t2 eq_refl ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same)). Qed.
Lemma st19 : PStep kp p1 p2 s18 s19.
Proof. exact (P_client kp p1 p2 s18 D10 (X_read c_any p1 D9 r2 t2 [] CKeep eq_refl eq_refl ltac:(vm_compute; reflexivity) (reads_whole _ _ _ u2)) ltac:(same)). Qed.
Lemma st20 : PStep kp p1 p2 s19 s20.
Proof.
  refine (P_serve kp p1 p2 s19 D11 (X_next c_any p1 D10 eq_refl eq_refl eq_refl ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) (proj2 persists1) _) ltac:(same) eq_refl
    (fun _ _ => proj1 persists1)).
  change (map fst (dec D10)) with [r2]. replace (texts (dec D10)) with t2 by (vm_compute; reflexivity).
  exact (W_final _ _ r2 t2 CKeep u2 eq_refl ltac:(discriminate)).
Qed.
Lemma st21 : PStep kp p1 p2 s20 s21.
Proof. exact (P_up kp p1 p2 s20 U10 (X_cshut c_any p2 U9) ltac:(same) ltac:(intros X; contradiction X; reflexivity)). Qed.
Lemma st22 : PStep kp p1 p2 s21 s22.
Proof. exact (P_origin kp p1 p2 s21 U11 (X_sshut c_any p2 U10) ltac:(same)). Qed.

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
Theorem compliant_e : CompliantPRun kp p1 p2 s22.
Proof. split; [exact plan1|split; [exact plan2|split; [exact fwd_e|exact proxy_run_e]]]. Qed.
Theorem settled_e : PSettled kp p1 p2 s22.
Proof.
  assert (No : ~ Owed q1 (follows p1)) by (intros (E & _); vm_compute in E; discriminate E).
  split; [|split; [right; apply shut_settled; reflexivity|split; [intros (O & _); contradiction|intros _; reflexivity]]].
  unfold Settled, BodySent, x_all. cbn [dn s22 D11 c_shut s_shut c_hold sw cc dec got s_next cw x_hd x_bd p1].
  split; [right; split; reflexivity|split; [right; reflexivity|split; [left; reflexivity|split; [intros _; vm_compute; reflexivity|]]]].
  split; [intros (e & [<-|[]] & X); discriminate X|split; [intros (O & _); contradiction|split; [intros _; reflexivity|]]].
  intros _ (r & [<-|[]] & _ & X). discriminate X.
Qed.

(** ** A 407 of the proxy's own (HF147) *)
Definition r407 : response := mkResponse (1, 1) 407 (B "Proxy Authentication Required")
  [(B "Proxy-Authenticate", B "Basic"); (B "Content-Length", B "1"); (B "Connection", B "close")] (B "!") [].
Definition t407 : bytes := lines [B "HTTP/1.1 407 Proxy Authentication Required"; B "Proxy-Authenticate:Basic"; B "Content-Length:1"; B "Connection:close"; []] ++ B "!".
Lemma u407 : RspOctets rstrict (B "POST") t407 r407 CClose.
Proof. apply octets_of. apply (resp_exec_sound rstrict false 200). vm_compute. reflexivity. Qed.
Lemma local407 : LocalOk kp p1 r407.
Proof.
  split; [exact I|split; [intros X; discriminate X|intros _]]. split; [cbn; lia|split; [vm_compute; split; [exact I|reflexivity]|split]].
  - split; [intros n X; vm_compute in X; repeat (destruct X as [X|X]; [injection X as E; try discriminate E; subst; vm_compute; discriminate|]); destruct X|].
    split; [intros X; discriminate X|split; [intros X; discriminate X|split; [intros _; vm_compute; discriminate|split; [intros X; discriminate X|intros _ X; discriminate X]]]].
  - intros _ _. discriminate.
Qed.
Definition L3 := mkX hd1 F F F F [] [] [] hd1 T [(r407, t407)] [] F F T.
Definition L4 := mkX hd1 F F F F [] [] [] hd1 T [(r407, t407)] t407 F F T.
Definition L5 := mkX hd1 F F F F t407 [] [] hd1 T [(r407, t407)] t407 F F T.
Definition L6 := mkX hd1 F F F F t407 t407 [r407] hd1 T [(r407, t407)] t407 F F T.
Definition L7 := mkX hd1 F F T T t407 t407 [r407] hd1 T [(r407, t407)] t407 F F T.
Definition L8 := mkX hd1 F F T T t407 t407 [r407] hd1 T [(r407, t407)] t407 T F T.
Theorem local_refusal_e : PRun kp p1 p2 (pinit kp) (mkPS L8 U0 [None] 0) /\ up (mkPS L8 U0 [None] 0) = xinit c_any /\
  ~ BodyBegun p1 L8 /\ Ended L8 /\ nonempty_list s_proxy_auth (to_resp r407) /\ PSettled kp p1 p2 (mkPS L8 U0 [None] 0).
Proof.
  split; [|split; [reflexivity|split; [unfold BodyBegun; cbn; lia|split; [split; reflexivity|split; [exact (proj1 (local_407 _ _ _ local407 eq_refl))|]]]]].
  - assert (A : PStep kp p1 p2 s2 (mkPS L3 U0 [None] 0))
      by (exact (P_local kp p1 p2 s2 L3 r407 t407 local407 (X_final c_any p1 D2 r407 t407 CClose (starts_refl _) eq_refl eq_refl eq_refl ltac:(discriminate) I (fun _ _ => I) u407) eq_refl)).
    assert (B4 : PStep kp p1 p2 (mkPS L3 U0 [None] 0) (mkPS L4 U0 [None] 0))
      by (exact (P_serve kp p1 p2 (mkPS L3 U0 [None] 0) L4 (X_swrite c_any p1 L3 t407 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)) ltac:(same) eq_refl ltac:(intros _ X; discriminate X))).
    assert (B5 : PStep kp p1 p2 (mkPS L4 U0 [None] 0) (mkPS L5 U0 [None] 0))
      by (exact (P_client kp p1 p2 (mkPS L4 U0 [None] 0) L5 (X_crecv c_any p1 L4 t407 eq_refl ltac:(vm_compute; discriminate) (starts_refl _)) ltac:(same))).
    assert (B6 : PStep kp p1 p2 (mkPS L5 U0 [None] 0) (mkPS L6 U0 [None] 0))
      by (exact (P_client kp p1 p2 (mkPS L5 U0 [None] 0) L6 (X_read c_any p1 L5 r407 t407 [] CClose eq_refl eq_refl ltac:(vm_compute; reflexivity) (reads_whole _ _ _ u407)) ltac:(same))).
    assert (B7 : PStep kp p1 p2 (mkPS L6 U0 [None] 0) (mkPS L7 U0 [None] 0)) by (exact (P_client kp p1 p2 (mkPS L6 U0 [None] 0) L7 (X_cshut c_any p1 L6) ltac:(same))).
    assert (B8 : PStep kp p1 p2 (mkPS L7 U0 [None] 0) (mkPS L8 U0 [None] 0))
      by (exact (P_serve kp p1 p2 (mkPS L7 U0 [None] 0) L8 (X_sshut c_any p1 L7) ltac:(same) eq_refl ltac:(intros _ X; discriminate X))).
    exact (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _
      (PR_step _ _ _ _ _ _ (prun_one _ _ _ _ _ st1) st2) A) B4) B5) B6) B7) B8).
  - split; [apply shut_settled; reflexivity|split; [left; reflexivity|split; [intros _; left; exists (r407, t407); split; [left; reflexivity|right; reflexivity]|intros X; discriminate X]]].
Qed.
