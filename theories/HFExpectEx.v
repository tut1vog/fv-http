(** * HF-III-E, on concrete octets (HF131 to HF140)

    - [expect_timeline]: a POST that expects 100-continue, from the start:
      each of the events the review lists comes at its own step: the
      header section sent, then received; a 100 decided, written, read;
      the content begun, all sent, all received; the final response
      decided, written, read; the server done with the exchange; the
      client closing, then the server, and the connection ended;
    - [owed_no_readon]: with the header section in and no content, a
      server that owes an answer cannot go on without one;
    - [early_refusal]: a 417 decided on the header section alone, before
      any content, read by the client, which sends no content after it
      and closes;
    - [no_wait_readon]: a client that does not wait; the server, with
      content come with the header section, may go on without a 100;
    - [hints_then_continue]: a 103 to the bare header section does not
      let the server go on; a 100 after it does;
    - [refusal_no_next], [close_request_no_next]: a response or a request
      with "close": no next exchange;
    - [timeline_settled], [refusal_settled], [compliant_e]: finished
      exchanges, and one compliant run. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole H1Ser RSer Server HFContext HFUri HFOctets
  HFServerRead HFClientRead HFDuplex HFDuplexEx HFGiven HFRequestFields HFProxy HFPersist HFClient HFExpect.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.

Definition q_e : request := mkRequest (B "POST") (B "/") (1, 1) [(B "Host", B "a"); (B "Content-Length", B "2"); (B "Expect", B "100-continue")] (B "xy") [].
Definition hd_e : bytes := lines [B "POST / HTTP/1.1"; B "Host:a"; B "Content-Length:2"; B "Expect:100-continue"; []].
Definition p_e : xplan := mkPlan q_e hd_e (B "xy") false.
Lemma ser_e : ser q_e = hd_e ++ B "xy".
Proof. vm_compute. reflexivity. Qed.
Theorem plan_e : PlanOk p_e.
Proof.
  assert (O : ReqOctets strict (ser q_e) q_e false).
  { split; [vm_compute; discriminate|]. intros z. exact (ser_roundtrip q_e z ltac:(vm_compute; reflexivity)). }
  split; [change (ReqOctets strict (hd_e ++ B "xy") q_e false); rewrite <- ser_e; exact O|split; [vm_compute; discriminate|]].
  assert (H : exists fs, head_loop strict 100 (ser q_e) = Ok ((B "POST", B "/", (1, 1)), fs) (B "xy")) by (eexists; vm_compute; reflexivity).
  destruct H as (fs & H). apply head_loop_sound in H. destruct (head_cut _ _ _ _ _ H) as (u & E & _ & K). rewrite ser_e in E. apply app_inv_tail in E. subst u.
  exists fs. exact K.
Qed.

Definition t100 : bytes := lines [B "HTTP/1.1 100 Continue"; []].
Definition r100 : response := mkResponse (1, 1) 100 (B "Continue") [] [] [].
Definition t417 : bytes := lines [B "HTTP/1.1 417 Expectation Failed"; B "Content-Length: 0"; B "Connection: close"; []].
Definition r417 : response := mkResponse (1, 1) 417 (B "Expectation Failed") [(B "Content-Length", B "0"); (B "Connection", B "close")] [] [].
Lemma octets_of t r k : Resp rstrict false (B "POST") t r [] k -> RspOctets rstrict (B "POST") t r k.
Proof. intros R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & V). rewrite app_nil_r in E. subst u. exact V. Qed.
Lemma u100 : RspOctets rstrict (B "POST") t100 r100 CKeep.
Proof. apply octets_of. apply (resp_exec_sound rstrict false 200). vm_compute. reflexivity. Qed.
Lemma u200 : RspOctets rstrict (B "POST") ok3 ok3_r CKeep.
Proof. apply octets_of. apply (resp_exec_sound rstrict false 200). vm_compute. reflexivity. Qed.
Lemma u417 : RspOctets rstrict (B "POST") t417 r417 CClose.
Proof. apply octets_of. apply (resp_exec_sound rstrict false 200). vm_compute. reflexivity. Qed.
Lemma reads_whole t r k : RspOctets rstrict (B "POST") t r k -> ClientSays RoleUA EOpen (B "POST") (t ++ []) (CRead r [] k).
Proof. intros U. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) [])). Qed.

Lemma not_starts (a b : bytes) : length b < length a -> ~ Starts a b.
Proof. intros L S. pose proof (starts_len _ _ S). lia. Qed.

(** What the application may answer on what it has: a 417 on the header
    section alone, a 200 once the whole request is in. *)
Definition by_e (b : bytes) (r : response) : Prop := (rsp_status r = 417 /\ Starts hd_e b) \/ (rsp_status r = 200 /\ b = hd_e ++ B "xy").
Definition c_wait : xcfg := mkXcfg Should RoleUA (mkWaiting true false) by_e false.

(** The states of the run, one after the other. *)
Definition k1 := mkX hd_e true false false false [] [] [] [] false [] [] false false false.
Definition k2 := mkX hd_e true false false false [] [] [] hd_e false [] [] false false true.
Definition k3 := mkX hd_e true false false false [] [] [] hd_e true [(r100, t100)] [] false false true.
Definition k4 := mkX hd_e true false false false [] [] [] hd_e true [(r100, t100)] t100 false false true.
Definition k4b := mkX hd_e true false false false t100 [] [] hd_e true [(r100, t100)] t100 false false true.
Definition k5 := mkX hd_e true false false false t100 t100 [r100] hd_e true [(r100, t100)] t100 false false true.
Definition k5b := mkX hd_e false false false false t100 t100 [r100] hd_e true [(r100, t100)] t100 false false true.
Definition k6 := mkX (hd_e ++ B "x") false false false false t100 t100 [r100] hd_e true [(r100, t100)] t100 false false true.
Definition k7 := mkX ((hd_e ++ B "x") ++ B "y") false false false false t100 t100 [r100] hd_e true [(r100, t100)] t100 false false true.
Definition k8 := mkX ((hd_e ++ B "x") ++ B "y") false false false false t100 t100 [r100] (hd_e ++ B "xy") true [(r100, t100)] t100 false false true.
Definition k9 := mkX ((hd_e ++ B "x") ++ B "y") false false false false t100 t100 [r100] (hd_e ++ B "xy") true [(r100, t100); (ok3_r, ok3)] t100 false false true.
Definition k10 := mkX ((hd_e ++ B "x") ++ B "y") false false false false t100 t100 [r100] (hd_e ++ B "xy") true [(r100, t100); (ok3_r, ok3)] (t100 ++ ok3) false false true.
Definition k10b := mkX ((hd_e ++ B "x") ++ B "y") false false false false (t100 ++ ok3) t100 [r100] (hd_e ++ B "xy") true [(r100, t100); (ok3_r, ok3)] (t100 ++ ok3) false false true.
Definition k11 := mkX ((hd_e ++ B "x") ++ B "y") false false false false (t100 ++ ok3) (t100 ++ ok3) [r100; ok3_r] (hd_e ++ B "xy") true [(r100, t100); (ok3_r, ok3)] (t100 ++ ok3) false false true.
Definition k12 := mkX ((hd_e ++ B "x") ++ B "y") false false false false (t100 ++ ok3) (t100 ++ ok3) [r100; ok3_r] (hd_e ++ B "xy") true [(r100, t100); (ok3_r, ok3)] (t100 ++ ok3) false true true.
Definition k13 := mkX ((hd_e ++ B "x") ++ B "y") false false true true (t100 ++ ok3) (t100 ++ ok3) [r100; ok3_r] (hd_e ++ B "xy") true [(r100, t100); (ok3_r, ok3)] (t100 ++ ok3) false true true.
Definition k14 := mkX ((hd_e ++ B "x") ++ B "y") false false true true (t100 ++ ok3) (t100 ++ ok3) [r100; ok3_r] (hd_e ++ B "xy") true [(r100, t100); (ok3_r, ok3)] (t100 ++ ok3) true true true.

Lemma no_closing_seen l : (forall r, In r l -> says_close (rsp_fields r) = false) -> forall s, got s = l -> ~ ClosingSeen s.
Proof. intros H s E (r & I & _ & C). rewrite E in I. rewrite (H r I) in C. discriminate C. Qed.
Lemma no_close_ok l : Forall (fun r => says_close (rsp_fields r) = false) l -> forall r, In r l -> says_close (rsp_fields r) = false.
Proof. intros F r I. rewrite Forall_forall in F. exact (F r I). Qed.

Lemma Nc : forall s, got s = [] \/ got s = [r100] \/ got s = [r100; ok3_r] -> ~ ClosingSeen s.
Proof. intros s E. apply (no_closing_seen (got s)); [|reflexivity]. apply no_close_ok. destruct E as [E|[E|E]]; rewrite E; repeat constructor. Qed.
Lemma st_k0 : XStep c_wait p_e (xinit c_wait) k1.
Proof. exact (X_write c_wait p_e (xinit c_wait) hd_e eq_refl eq_refl ltac:(vm_compute; discriminate) ltac:(exists (B "xy"); reflexivity) ltac:(intros _; cbn; lia) (fun _ => Nc (xinit c_wait) ltac:(left; reflexivity))). Qed.
Lemma st_k1 : XStep c_wait p_e k1 k2.
Proof. exact (X_srecv c_wait p_e k1 hd_e ltac:(vm_compute; discriminate) (starts_refl _)). Qed.
Lemma st_k2 : XStep c_wait p_e k2 k3.
Proof. exact (X_interim c_wait p_e k2 r100 t100 CKeep (starts_refl _) eq_refl eq_refl ltac:(cbn; lia) eq_refl eq_refl u100). Qed.
Lemma st_k3 : XStep c_wait p_e k3 k4.
Proof. exact (X_swrite c_wait p_e k3 t100 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)). Qed.
Lemma st_k4 : XStep c_wait p_e k4 k4b.
Proof. exact (X_crecv c_wait p_e k4 t100 eq_refl ltac:(vm_compute; discriminate) (starts_refl _)). Qed.
Lemma st_k4b : XStep c_wait p_e k4b k5.
Proof. exact (X_read c_wait p_e k4b r100 t100 [] CKeep eq_refl eq_refl ltac:(vm_compute; reflexivity) (reads_whole _ _ _ u100)). Qed.
Lemma st_k5 : XStep c_wait p_e k5 k5b.
Proof. exact (X_go c_wait p_e k5 eq_refl ltac:(exists r100; split; [left; reflexivity|left; reflexivity])). Qed.
Lemma st_k5b : XStep c_wait p_e k5b k6.
Proof. exact (X_write c_wait p_e k5b (B "x") eq_refl eq_refl ltac:(discriminate) ltac:(exists (B "y"); vm_compute; reflexivity) ltac:(discriminate) (fun _ => Nc k5b ltac:(right; left; reflexivity))). Qed.
Lemma st_k6 : XStep c_wait p_e k6 k7.
Proof. exact (X_write c_wait p_e k6 (B "y") eq_refl eq_refl ltac:(discriminate) ltac:(exists []; vm_compute; reflexivity) ltac:(discriminate) (fun _ => Nc k6 ltac:(right; left; reflexivity))). Qed.
Lemma st_k7 : XStep c_wait p_e k7 k8.
Proof. exact (X_srecv c_wait p_e k7 (B "xy") ltac:(discriminate) ltac:(exists []; vm_compute; reflexivity)). Qed.
Lemma st_k8 : XStep c_wait p_e k8 k9.
Proof. exact (X_final c_wait p_e k8 ok3_r ok3 CKeep ltac:(exists (B "xy"); reflexivity) eq_refl eq_refl eq_refl ltac:(discriminate) ltac:(intros _; right; split; reflexivity)
    ltac:(intros _ _ N; exfalso; apply N; exists (r100, t100); split; [left; reflexivity|left; reflexivity]) u200). Qed.
Lemma st_k9 : XStep c_wait p_e k9 k10.
Proof. exact (X_swrite c_wait p_e k9 ok3 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)). Qed.
Lemma st_k10 : XStep c_wait p_e k10 k10b.
Proof. exact (X_crecv c_wait p_e k10 ok3 eq_refl ltac:(vm_compute; discriminate) (starts_refl _)). Qed.
Lemma st_k10b : XStep c_wait p_e k10b k11.
Proof. exact (X_read c_wait p_e k10b ok3_r ok3 [] CKeep eq_refl ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) (reads_whole _ _ _ u200)). Qed.
Lemma persists_e : ReqPersists false q_e.
Proof. unfold ReqPersists. apply persists_iff. split; [vm_compute; reflexivity|right; left; reflexivity]. Qed.
Lemma group_e : Wrote (B "POST") (offers_upgrade q_e) [r100; ok3_r] (t100 ++ ok3) false CKeep.
Proof. exact (W_interim _ _ r100 t100 CKeep [ok3_r] ok3 false CKeep u100 eq_refl eq_refl (W_final _ _ ok3_r ok3 CKeep u200 eq_refl ltac:(discriminate))). Qed.
Lemma st_k11 : XStep c_wait p_e k11 k12.
Proof.
  refine (X_next c_wait p_e k11 eq_refl eq_refl eq_refl ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) persists_e _).
  change (map fst (dec k11)) with [r100; ok3_r]. replace (texts (dec k11)) with (t100 ++ ok3) by (vm_compute; reflexivity). exact group_e.
Qed.
Lemma st_k12 : XStep c_wait p_e k12 k13.
Proof. exact (X_cshut c_wait p_e k12). Qed.
Lemma st_k13 : XStep c_wait p_e k13 k14.
Proof. exact (X_sshut c_wait p_e k13). Qed.


(** HF140: within one run, each event at its own step. *)
Theorem expect_timeline :
  XRun c_wait p_e (xinit c_wait) k1 /\ HeadSent p_e k1 /\ ~ HeadIn p_e k1 /\
  XRun c_wait p_e k1 k2 /\ HeadIn p_e k2 /\ ~ Decided k2 0 /\
  XRun c_wait p_e k2 k3 /\ Decided k3 0 /\ ~ Written k3 0 /\
  XRun c_wait p_e k3 k4 /\ Written k4 0 /\ ~ Received k4 0 /\
  XRun c_wait p_e k4 k5 /\ Received k5 0 /\ c_hold k5 = true /\ ~ BodyBegun p_e k5 /\
  XRun c_wait p_e k5 k6 /\ BodyBegun p_e k6 /\ ~ BodySent p_e k6 /\
  XRun c_wait p_e k6 k7 /\ BodySent p_e k7 /\ ~ BodyIn p_e k7 /\
  XRun c_wait p_e k7 k8 /\ BodyIn p_e k8 /\ ~ Decided k8 1 /\
  XRun c_wait p_e k8 k9 /\ Decided k9 1 /\ ~ Written k9 1 /\
  XRun c_wait p_e k9 k10 /\ Written k10 1 /\ ~ Received k10 1 /\
  XRun c_wait p_e k10 k11 /\ Received k11 1 /\ s_next k11 = false /\
  XRun c_wait p_e k11 k12 /\ s_next k12 = true /\ ~ Stopped k12 /\
  XRun c_wait p_e k12 k13 /\ Stopped k13 /\ ~ Ended k13 /\
  XRun c_wait p_e k13 k14 /\ Ended k14.
Proof.
  assert (Two : forall a b d, XStep c_wait p_e a b -> XStep c_wait p_e b d -> XRun c_wait p_e a d) by (intros a b d H1 H2; exact (XR_step _ _ _ _ _ (xrun_one _ _ _ _ H1) H2)).
  unfold HeadSent, HeadIn, Decided, Written, Received, BodyBegun, BodySent, BodyIn, Stopped, Ended, x_all.
  repeat split; cbn [cw sr dec sw got c_hold s_next c_stop c_shut s_shut x_hd x_bd p_e k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 firstn texts];
    try solve [apply xrun_one; first [exact st_k0|exact st_k1|exact st_k2|exact st_k3|exact st_k6|exact st_k7|exact st_k8|exact st_k9|exact st_k11|exact st_k12|exact st_k13]
      |exact (Two _ _ _ st_k4 st_k4b)|exact (Two _ _ _ st_k5 st_k5b)|exact (Two _ _ _ st_k10 st_k10b)
      |apply starts_refl|exists (B "xy"); reflexivity|reflexivity|cbn; lia|exists []; vm_compute; reflexivity|exists ok3; vm_compute; reflexivity
      |apply not_starts; vm_compute; lia|intros [X _]; cbn in X; lia|intros [X|[X|X]]; discriminate X|intros [_ X]; discriminate X|vm_compute; lia
      |intros X; apply (f_equal (@length _)) in X; vm_compute in X; lia|intros [_ X]; apply not_starts in X; [exact X|vm_compute; lia]|left; reflexivity|split; reflexivity].
Qed.

Lemma owed_e : Owed q_e (follows p_e).
Proof. split; [vm_compute; reflexivity|split; [cbn; lia|vm_compute; reflexivity]]. Qed.
(** HF133: the header section is in, no content has come, and the
    request expects 100-continue: every step by which the server goes on
    decides a response. *)
Theorem owed_no_readon s' : XStep c_wait p_e k2 s' -> s_go s' = true -> Answered (dec s').
Proof.
  intros H G. refine (owed_answered c_wait p_e s' (XR_step _ _ _ _ _ (xrun_trans _ _ _ _ _ (xrun_one _ _ _ _ st_k0) (xrun_one _ _ _ _ st_k1)) H) G _).
  split; [exact owed_e|exact (bare_step _ _ _ _ H eq_refl)].
Qed.

(** ** A final response before any content (HF137, HF138) *)
Definition e3 := mkX hd_e true false false false [] [] [] hd_e true [(r417, t417)] [] false false true.
Definition e4 := mkX hd_e true false false false [] [] [] hd_e true [(r417, t417)] t417 false false true.
Definition e5 := mkX hd_e true false false false t417 [] [] hd_e true [(r417, t417)] t417 false false true.
Definition e6 := mkX hd_e true false false false t417 t417 [r417] hd_e true [(r417, t417)] t417 false false true.
Definition e7 := mkX hd_e true false true true t417 t417 [r417] hd_e true [(r417, t417)] t417 false false true.
Definition e8 := mkX hd_e true false true true t417 t417 [r417] hd_e true [(r417, t417)] t417 true false true.
Theorem early_refusal : XRun c_wait p_e (xinit c_wait) e8 /\ Received e6 0 /\ interim (rsp_status r417) = false /\ ~ BodyBegun p_e e6 /\
  (forall s', XStep c_wait p_e e6 s' -> cw s' = cw e6) /\ Ended e8 /\ ~ BodyBegun p_e e8.
Proof.
  assert (C : ClosingSeen e6) by (exists r417; split; [left; reflexivity|split; vm_compute; reflexivity]).
  split.
  - refine (xrun_trans _ _ _ e7 _ _ (xrun_one _ _ _ _ (X_sshut c_wait p_e e7))).
    refine (xrun_trans _ _ _ e6 _ _ (xrun_one _ _ _ _ (X_cshut c_wait p_e e6))).
    refine (xrun_trans _ _ _ e5 _ _ (xrun_one _ _ _ _ (X_read c_wait p_e e5 r417 t417 [] CClose eq_refl eq_refl ltac:(vm_compute; reflexivity) (reads_whole _ _ _ u417)))).
    refine (xrun_trans _ _ _ e4 _ _ (xrun_one _ _ _ _ (X_crecv c_wait p_e e4 t417 eq_refl ltac:(vm_compute; discriminate) (starts_refl _)))).
    refine (xrun_trans _ _ _ e3 _ _ (xrun_one _ _ _ _ (X_swrite c_wait p_e e3 t417 eq_refl ltac:(vm_compute; discriminate) ltac:(exists []; vm_compute; reflexivity)))).
    refine (xrun_trans _ _ _ k2 _ _ (xrun_one _ _ _ _ (X_final c_wait p_e k2 r417 t417 CClose (starts_refl _) eq_refl eq_refl eq_refl ltac:(discriminate)
      ltac:(intros _; left; split; [reflexivity|apply starts_refl]) ltac:(intros _ _ _; left; split; [reflexivity|apply starts_refl]) u417))).
    exact (XR_step _ _ _ _ _ (xrun_one _ _ _ _ st_k0) st_k1).
  - split; [unfold Received; cbn; lia|]. split; [reflexivity|]. split; [unfold BodyBegun; cbn; lia|].
    split; [intros s' H; exact (closing_stops c_wait p_e _ _ eq_refl C H)|]. split; [split; reflexivity|unfold BodyBegun; cbn; lia].
Qed.

(** ** A client that does not wait (HF135) *)
Definition c_now : xcfg := mkXcfg Should RoleUA (mkWaiting false false) by_e false.
Definition w1 := mkX (hd_e ++ B "xy") false false false false [] [] [] [] false [] [] false false false.
Definition w2 := mkX (hd_e ++ B "xy") false false false false [] [] [] (hd_e ++ B "xy") false [] [] false false false.
Definition w3 := mkX (hd_e ++ B "xy") false false false false [] [] [] (hd_e ++ B "xy") true [] [] false false false.
Theorem no_wait_readon : XRun c_now p_e (xinit c_now) w3 /\ Owed q_e (follows p_e) /\ s_go w3 = true /\ dec w3 = [].
Proof.
  split; [|split; [exact owed_e|split; reflexivity]].
  refine (xrun_trans _ _ _ w2 _ _ (xrun_one _ _ _ _ (X_readon c_now p_e w2 ltac:(exists (B "xy"); reflexivity) eq_refl ltac:(right; split; [reflexivity|vm_compute; lia])))).
  refine (xrun_trans _ _ _ w1 _ _ (xrun_one _ _ _ _ (X_srecv c_now p_e w1 (hd_e ++ B "xy") ltac:(vm_compute; discriminate) (starts_refl _)))).
  refine (xrun_one _ _ _ _ (X_write c_now p_e (xinit c_now) (hd_e ++ B "xy") eq_refl eq_refl ltac:(vm_compute; discriminate) (starts_refl _) ltac:(discriminate) _)).
  intros _ (r & I & _). destruct I.
Qed.

(** ** Another 1xx does not answer the expectation (HF-F77)

    A 103 (Early Hints) to the bare header section leaves the server
    where it was: owing.  A 100 after it lets it go on; and on every run
    from there, going on means a 100 or a final response was decided,
    never the 103 alone, whatever content comes in the meantime. *)
Definition t103 : bytes := lines [B "HTTP/1.1 103 Early Hints"; []].
Definition r103 : response := mkResponse (1, 1) 103 (B "Early Hints") [] [] [].
Lemma u103 : RspOctets rstrict (B "POST") t103 r103 CKeep.
Proof. apply octets_of. apply (resp_exec_sound rstrict false 200). vm_compute. reflexivity. Qed.
Definition h3 := mkX hd_e true false false false [] [] [] hd_e false [(r103, t103)] [] false false true.
Definition h4 := mkX hd_e true false false false [] [] [] hd_e true [(r103, t103); (r100, t100)] [] false false true.
Lemma due_h3 : Due p_e h3.
Proof. split; [exact owed_e|reflexivity]. Qed.
Lemma run_h3 : XRun c_wait p_e (xinit c_wait) h3.
Proof.
  refine (XR_step _ _ _ _ _ (xrun_trans _ _ _ _ _ (xrun_one _ _ _ _ st_k0) (xrun_one _ _ _ _ st_k1)) _).
  exact (X_interim c_wait p_e k2 r103 t103 CKeep (starts_refl _) eq_refl eq_refl ltac:(cbn; lia) eq_refl eq_refl u103).
Qed.
Theorem hints_then_continue :
  XRun c_wait p_e (xinit c_wait) h3 /\ Due p_e h3 /\ s_go h3 = false /\
  XRun c_wait p_e h3 h4 /\ s_go h4 = true /\
  (forall s', XRun c_wait p_e h3 s' -> s_go s' = true -> exists e, In e (dec s') /\ e <> (r103, t103) /\ (is_100 (fst e) = true \/ interim (rsp_status (fst e)) = false)).
Proof.
  split; [exact run_h3|split; [exact due_h3|split; [reflexivity|split]]].
  - apply xrun_one. exact (X_interim c_wait p_e h3 r100 t100 CKeep (starts_refl _) eq_refl eq_refl ltac:(cbn; lia) eq_refl eq_refl u100).
  - split; [reflexivity|]. intros s' H G.
    destruct (owed_answered c_wait p_e s' (xrun_trans _ _ _ _ _ run_h3 H) G (due_kept _ _ _ _ H due_h3)) as (e & X & P).
    exists e. split; [exact X|split; [intros ->; destruct P as [P|P]; discriminate P|exact P]].
Qed.

(** ** The reverse cases of going on (HF-F79)

    The 417 says "close": no run in which it was decided goes on to
    another exchange.  Nor does one whose request says "close". *)
Theorem refusal_no_next s : XRun c_wait p_e (xinit c_wait) s -> In (r417, t417) (dec s) -> s_next s = false.
Proof. intros R0 X. exact (close_rsp_no_next _ _ _ R0 _ X eq_refl). Qed.
Definition q_c : request := mkRequest (B "POST") (B "/") (1, 1) [(B "Host", B "a"); (B "Connection", B "close"); (B "Content-Length", B "2"); (B "Expect", B "100-continue")] (B "xy") [].
Theorem close_request_no_next c hd bd cl s : XRun c (mkPlan q_c hd bd cl) (xinit c) s -> s_next s = false.
Proof. intros R0. exact (close_req_no_next _ _ _ R0 ltac:(vm_compute; reflexivity)). Qed.

(** ** Finished exchanges (HF-F81) and one compliant run (HF-F80)

    The run of [expect_timeline] is settled once the server went on to
    the next exchange, with both ends open: every clause of [Settled]
    holds without closing.  The early refusal is settled too, and its
    close was planned. *)
Theorem timeline_settled : Settled c_wait p_e k12.
Proof.
  unfold Settled, BodySent, x_all. cbn [c_shut s_shut c_hold sw cc dec got s_next k12 x_hd x_bd p_e].
  split; [right; split; reflexivity|split; [right; reflexivity|split; [left; reflexivity|split; [intros _; vm_compute; reflexivity|]]]].
  split; [intros _; left; reflexivity|split; [intros _; left; exists (r100, t100); split; [left; reflexivity|left; reflexivity]|split; [intros _; reflexivity|]]].
  intros _ X. exfalso. exact (Nc k12 ltac:(right; right; reflexivity) X).
Qed.
Theorem refusal_settled : Settled c_wait p_e e8 /\ Planned e8.
Proof.
  split; [|exists (r417, t417); split; [left; reflexivity|split; vm_compute; reflexivity]].
  unfold Settled. cbn [c_shut s_shut c_hold e8]. repeat split; auto; intros; try discriminate; auto.
Qed.
Definition k_e : client := mkClient true (fun _ _ => true) (fun _ => false).
Theorem compliant_e : CompliantXRun k_e c_wait p_e k12 /\ Settled c_wait p_e k12.
Proof.
  split; [|exact timeline_settled]. split; [exact plan_e|split; [|split]].
  - split; [vm_compute; reflexivity|split; [intros _ _ _; split; reflexivity|split; [intros E; vm_compute in E; discriminate E|split; [intros E; vm_compute in E; discriminate E|left; vm_compute; reflexivity]]]].
  - split; [intros _; vm_compute; reflexivity|intros _; reflexivity].
  - destruct expect_timeline as (A1 & _ & _ & A2 & _ & _ & A3 & _ & _ & A4 & _ & _ & A5 & _ & _ & _ & A6 & _ & _ & A7 & _ & _ & A8 & _ & _ & A9 & _ & _ & A10 & _ & _ & A11 & _ & _ & A12 & _).
    repeat (eapply xrun_trans; [eassumption|]). exact (XR_here _ _ _).
Qed.
(** HF-F84-R1: the same run as an origin server's, and its final
    response rests on the whole request. *)
Theorem compliant_origin_e : CompliantOriginRun k_e c_wait p_e k12.
Proof. exact (conj (proj1 compliant_e) eq_refl). Qed.
