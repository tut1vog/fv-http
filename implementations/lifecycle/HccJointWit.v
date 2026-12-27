(** * IV687: a HEAD and a POST through both programs

    One client connection carries a HEAD and then a POST; both go to nginx
    on one connection, and both are answered 200 with "Content-Length: 2".
    Behind the first header there is no body, behind the second there are
    two octets.

    - [ngx_head]: nginx's two requests, read from the octets that HAProxy
      wrote, with the record of [ngx_http_set_keepalive] in between;
    - [hap_head]: HAProxy's pointers.  The second stream is at the address
      of the first, which was freed;
    - [head_joint]: all premises of [HccJoint.Joint] hold at once;
    - [head_both]: the verdict is [HCCv1.Safe], for all that arrived or the
      first response alone; a client that knows its first request was HEAD
      finds the second response where HAProxy put it, and one that takes it
      for a POST does not.

    Runs of function models; no octet of them was sent to a real program.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RHccI RHop2 RResp5.
From FvHttp Require HCCv1 SNTarget.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdRec HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC HapReqWit HapRelay HapRespSrc HapRelayRules HapRespObs HapRespHop4.
From IVLife Require Import RespText NgxRespGen NgxRespText NgxServed NgxRespGenWit HapRespOut NgxToClient NgxToClientWit HccMap HccView HccConn HccLife HccLifeWit CloseRules NgxClose HapClose HccClose HccCloseWit NgxJoint HapPtr HccJoint.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The client connection *)
Definition q_head : request := mkRequest (String.list_byte_of_string "HEAD") (req_target q_get) (1, 1) (req_fields q_get) [] [].
Definition r_head : hreq := HapForwardWit.held q_head (req_fields q_head) 16.
Definition h_head : htx := Eval vm_compute in h_of (rec_from r_head 0).
Definition t_head : bytes := Eval vm_compute in text (phi0, h_head).
Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation from B := (LOut, begin unit Q1 false B).
Lemma head_post9 : ReadsOne q_head r_head 0 [] (firstn 9 (ser q_post)).
Proof.
  pose proof (StStart unit Q1 (no_undo unit) 1024 (from (ser q_head ++ firstn 9 (ser q_post)))) as R. calc R. enter_s R. head_s R (length (ser q_head)) MDone 16%N 0%N q_head (req_fields q_head). fin_s R. one_done R.
Qed.
Record Front2 (f : HapSafe.exec unit) : Prop := mkFront2 {
  f2_start : x_start f = begin unit Q1 false (ser q_head ++ firstn 9 (ser q_post));
  f2_count : length (x_kept f) = 1;
  f2_exe : Exe unit Q1 (no_undo unit) kf 1024 1024 f;
  f2_last : d_stat unit (snd (x_end f)) = DBlk;
  f2_wrote : Wrote unit [q_head; q_post] f [];
  f2_flags : FlagsRead unit [q_head; q_post] f;
  f2_one : Decided unit f 0 h_head;
  f2_two : Decided unit f 1 h_post }.
Lemma front_head : exists f, Front2 f.
Proof.
  destruct head_post9 as (tr1 & w1 & R1 & V1 & D1 & Rc1 & F1). destruct post_only as (tr2 & w2 & R2 & V2 & D2 & Rc2 & F2).
  assert (L : length (ser q_post) <= 1024) by (apply Nat.leb_le; vm_compute; reflexivity).
  assert (J : firstn 9 (ser q_post) ++ skipn 9 (ser q_post) = ser q_post ++ []) by (rewrite app_nil_r; apply firstn_skipn).
  pose proof (next_done _ _ _ (skipn 9 (ser q_post)) D1 ltac:(vm_compute; discriminate) ltac:(rewrite J, app_nil_r; exact L) ltac:(rewrite J, app_nil_r; intros (z & E); discriminate E)) as N1. pose proof (at_done _ _ _ D1) as A1.
  pose proof D1 as (_ & _ & _ & _ & _ & B1 & _). pose proof D2 as (_ & _ & _ & G2 & _ & B2 & _). rewrite J in N1.
  exists (HapSafe.Exec unit (begin unit Q1 false (ser q_head ++ firstn 9 (ser q_post))) [Item unit tr1 w1 [] (skipn 9 (ser q_post)) (begin unit Q1 false (ser q_post ++ []))] tr2 (LOut, w2)). split; cbn [x_start x_kept x_steps x_end].
  - reflexivity.
  - reflexivity.
  - unfold Exe. cbn [x_start x_kept x_steps x_end]. eapply LKept; [exact R1|exact I|exact A1|exact N1|exact (at_new _)|rewrite B1, J, app_nil_r; exact L|apply LLast; exact R2].
  - exact G2.
  - exists []. unfold arrived, later_got. cbn [x_start x_kept x_steps flat_map i_steps i_idle map]. rewrite V1, V2, begin_buf. vm_compute. reflexivity.
  - unfold FlagsRead, ends. cbn [x_kept x_end map app i_end snd]. constructor; [exact F1|constructor; [exact F2|constructor]].
  - exists w1, (rec_from r_head 0). split; [reflexivity|]. split; [exact Rc1|vm_compute; reflexivity].
  - exists w2, (rec_from r_post 5). split; [reflexivity|]. split; [exact Rc2|vm_compute; reflexivity].
Qed.

(** ** nginx reads the HEAD and the POST *)
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd.
From IVLife Require HapNgxWit ConnWit.
Module NW := HapNgxWit.
Definition str3 : list Z := Eval vm_compute in enc (t_head ++ t_post).
Definition n3 : nat := Eval vm_compute in length t_head.
Definition here3 : list Z := Eval vm_compute in firstn (n3 + 20) str3.
Definition mem3 : list Z := Eval vm_compute in NW.nul_at [35; 46; 54; 59]%nat here3.
Definition hand3 : SpecHandoff.handoff := Eval vm_compute in SpecHandoff.mkHand mem3 n3 (skipn n3 here3) SpecRequestInit.new_request.
Definition kept3 : SpecBodyEnd.kept := Eval vm_compute in SpecBodyEnd.mkKept mem3 n3 (-1)%Z hand3.
Definition calls3 (x : SE.kept) : Prop := x = kept3.
Lemma ok3 x : calls3 x -> SE.kept_ok x /\ SE.kept_in x.
Proof. intros ->. split; [split; [|split]; vm_compute; reflexivity|vm_compute; lia]. Qed.
Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (IVNgxCaller.St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1%Z); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1%Z); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac to_body := norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|]; norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|]; norm.
Local Ltac post_end := eapply CS1; [eapply SClose; reflexivity|]; norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 5); vm_compute; [split; [reflexivity|discriminate]|discriminate]|];
  norm; eapply CS1; [apply SLenEnd; vm_compute; reflexivity|]; norm; apply CS0.
Lemma first3 : exists s0 s1, Star (start_in [] here3 fresh0) s0 /\ ExitAt s0 kept3 /\ Star s0 s1 /\
  c_ph s1 = IVNgxCaller.PEnd (EAcc here3 (Z.of_nat n3) []) /\ Q.rq_keep (c_rq s1) <> 0%Z /\ got (c_ph s1) = got (c_ph s0).
Proof.
  do 2 eexists. split; [eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]; norm; eapply CS1; [host_ok|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; to_body; apply CS0|].
  split.
  { do 2 eexists. split; [reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; reflexivity]].
    split; [vm_compute; split; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; reflexivity]. }
  split; [eapply CS1; [eapply SClose; reflexivity|]; norm; apply CS0|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|vm_compute; reflexivity].
Qed.
Definition k33 : list Z := Eval vm_compute in firstn n3 mem3.
Definition r33 : list Z := Eval vm_compute in skipn n3 here3.
Lemma second3 : exists m s2, Star (start_in k33 r33 fresh0) m /\ (exists h k, c_ph m = IVNgxCaller.PClose h k) /\ Star m s2 /\
  c_ph s2 = IVNgxCaller.PEnd (EAcc (k33 ++ skipn n3 str3) (Z.of_nat (List.length str3)) NW.body) /\ negb (Q.rq_keep (c_rq s2) =? 0)%Z = true.
Proof.
  do 2 eexists. split.
  { eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|]. norm; eapply CS1; [apply SLine; apply (CL.LRead _ (skipn (n3 + 20) str3))|].
    norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]. norm; eapply CS1; [host_ok|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]. to_body. apply CS0. }
  split; [do 2 eexists; reflexivity|]. split; [post_end|]. split; [reflexivity|vm_compute; reflexivity].
Qed.
Theorem ngx_head : exists e, TwoExec Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep str3 e /\ TwoRepr (fun i => i = SI.new_request) calls3 kept3 e /\ Continuous e /\ e_k0 e = [] /\
  negb (Q.rq_keep (c_rq (e_s2 e)) =? 0)%Z = true /\ exists h k m, Star (start_in (e_k e) (e_r e) (e_q2 e)) m /\ c_ph m = IVNgxCaller.PClose h k /\ Star m (e_s2 e).
Proof.
  destruct first3 as (s0 & s1 & S0 & Ex & Bo & E1 & Kp & G). destruct second3 as (m & s2 & N1 & (h & k & Em) & N2 & E2 & K2).
  exists (mkExec [] here3 fresh0 s0 s1 k33 r33 fresh0 s2). split; [|split; [|split; [exact G|split; [reflexivity|split; [exact K2|exists h, k, m; auto]]]]].
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exact S0.
    + destruct Ex as (h1 & k1 & E & _). exists h1, k1. exact E.
    + exact Bo.
    + do 3 eexists. exact E1.
    + exact Kp.
    + exact (cstar_trans _ _ _ _ _ _ _ _ _ N1 N2).
    + do 3 eexists. exact E2.
    + rewrite E1. exists (skipn (n3 + 20) str3). vm_compute. reflexivity.
    + intros d E. rewrite E2 in E. change (k33 ++ skipn n3 str3 = k33 ++ r33 ++ d) in E. apply app_inv_head, (f_equal (skipn 20)) in E.
      change (skipn 20 (r33 ++ d)) with d in E. exists []. rewrite <- E, <- G, E1. vm_compute. reflexivity.
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exists SI.new_request. split; [reflexivity|]. repeat split.
    + reflexivity.
    + exact Ex.
    + vm_compute. reflexivity.
    + reflexivity.
    + repeat split.
Qed.

(** ** The responses *)
Definition nhd : bytes := ngx_text m_head (rep true).
Definition hhd : bytes := hap_text true (nr_why (rep true)) (value_of m_head (rep true)).
Definition out3 : bytes := hhd ++ ht true true.

(** ** HAProxy: computing steps on the pointers *)
Inductive pcmd := MRead (a : nat) (h : htx) | MTake | MBack (c : cmd) | MRecv (z : bytes) | MResp | MPut | MNext | MFree (a : nat).
Definition reason (x : bytes) : bytes := match HapResp.prun HapResp.PBefore x with HapResp.PDone _ _ w _ => w | _ => [] end.
Definition pdo (p : pst) (c : pcmd) : option pst :=
  let '(P hp wt fc bc fs fe kp bk rs i pos g z) := p in
  match c with
  | MRead a h => match hp a, wt, fc, fe with None, None, None, false => Some (P (upd hp a (Some (Strm_obj (Some h) None))) (Some a) (Some a) bc false false true bk rs i pos (S g) z) | _, _, _, _ => None end
  | MTake => match wt with Some a => match hp a with Some (Strm_obj (Some h) ch) => if length i =? pos then match b_ph bk, b_cur bk, b_err bk with
      | CIdle, None, false => Some (P hp None fc (Some a) fs fe kp (Bst CRun (Some (Strm phi0 h (w0, hx_blks h) [])) (b_buf bk) false (b_put bk) (b_sent bk) (b_lost bk) (b_log bk ++ [(phi0, h)])) false i (length i) g z) | _, _, _ => None end else None | _ => None end | None => None end
  | MBack c => if no_attach c then match act bk c with
      | Some (v, b') => if match v with EDetach _ => rs && (length i =? pos) | _ => true end then Some (P hp wt fc (match v with EDetach _ => None | _ => bc end) fs fe kp b' rs i pos g z) else None | None => None end else None
  | MRecv x => Some (P hp wt fc bc fs fe kp bk rs (i ++ x) pos g z)
  | MResp => match bc with Some a => match hp a, b_cur bk, rs with Some o, Some st, false => match s_put st, take1 (meth_of (s_h st)) (skipn pos i) with
      | _ :: _, Some (t, rest, r) => Some (P (upd hp a (Some (Strm_obj (so_req o) (Some (r, reason (t ++ rest)))))) wt fc (Some a) fs fe kp bk true i (pos + length t) g z) | _, _ => None end | _, _, _ => None end | None => None end
  | MPut => match fc, fs with Some a, false => match hp a with Some (Strm_obj rq (Some (r, why))) => Some (P (upd hp a (Some (Strm_obj rq None))) wt (Some a) bc true fe kp bk rs i pos g (z ++ hap_text kp why r)) | _ => None end | _, _ => None end
  | MNext => match fc, fs, kp with Some _, true, true => Some (P hp wt None bc true fe true bk rs i pos g z) | _, _, _ => None end
  | MFree a => if negb (same_obj wt (Some a)) && negb (same_obj fc (Some a)) && negb (same_obj bc (Some a)) then Some (P (upd hp a None) wt fc bc fs fe kp bk rs i pos g z) else None
  end.
Section PDO.
Variables (K : Type) (e : HapSafe.exec K).
Definition PCan (p : pst) (c : pcmd) : Prop :=
  match c with MRead _ h => Decided K e (p_got p) h | MPut => forall a rq r why, p_fcur p = Some a -> p_heap p a = Some (Strm_obj rq (Some (r, why))) -> Out_ok r | _ => True end.
Lemma not_same (x : option nat) a : negb (same_obj x (Some a)) = true -> x <> Some a.
Proof. intros E ->. cbn in E. rewrite Nat.eqb_refl in E. discriminate E. Qed.
Lemma pdo_step p c p' : pdo p c = Some p' -> PCan p c -> pstep true K e p p'.
Proof.
  destruct p as [hp wt fc bc fs fe kp bk rs i pos g z]. unfold pdo, PCan. destruct c as [a h| |c|x| | | |a]; cbn [p_got p_fcur p_heap].
  - destruct (hp a) eqn:Ea; [discriminate|]. destruct wt; [discriminate|]. destruct fc; [discriminate|]. destruct fe; [discriminate|]. intros H D. injection H as <-. exact (PRead true K e hp bc bk rs i pos kp fs g z a (Some h) true Ea (TFwd K e g h D)).
  - destruct wt as [a|]; [|discriminate]. destruct (hp a) as [[[h|] ch]|] eqn:Ea; try discriminate. destruct (Nat.eqb_spec (length i) pos) as [<-|]; [|discriminate].
    destruct (b_ph bk) eqn:E1; try discriminate. destruct (b_cur bk) eqn:E2; [discriminate|]. destruct (b_err bk) eqn:E3; [discriminate|]. intros H _. injection H as <-. eapply PTake; [exact Ea|exact (BAttach bk phi0 h E1 E2 E3)].
  - destruct (no_attach c) eqn:N; [|discriminate]. destruct (act bk c) as [[v b']|] eqn:A; [|discriminate]. intros H _. match type of H with (if ?x then _ else _) = _ => destruct x eqn:G; [|discriminate H] end. injection H as <-.
    apply PBack; [exact (act_step _ _ _ _ A)|exact (act_quiet _ _ _ _ A N)|]. destruct v; auto. apply andb_true_iff in G as (-> & G2). apply Nat.eqb_eq in G2. auto.
  - intros H _. injection H as <-. constructor.
  - destruct bc as [a|]; [|discriminate]. destruct (hp a) as [o|] eqn:Ea; [|discriminate]. destruct (b_cur bk) as [st|] eqn:Ec; [|discriminate]. destruct rs; [discriminate|]. destruct (s_put st) as [|b0 pp] eqn:Ep; [discriminate|].
    destruct (take1 _ _) as [[[t rest] r]|] eqn:T; [|discriminate]. intros H _. injection H as <-. destruct (take1_reads _ _ _ _ _ T) as (Ex & Ne & Rs). pose proof Rs as (_ & (v & why & x & Pr) & _).
    replace (reason (t ++ rest)) with why by (unfold reason; rewrite Pr; reflexivity). eapply PResp; [exact Ea|exact Ec|rewrite Ep; discriminate|exact Ex|exact Ne|exact Rs|exact Pr].
  - destruct fc as [a|]; [|discriminate]. destruct fs; [discriminate|]. destruct (hp a) as [[rq [(r & why)|]]|] eqn:Ea; try discriminate. intros H O. injection H as <-. eapply PPut; [exact Ea|exact (O _ _ _ _ eq_refl Ea)].
  - destruct fc as [a|]; [|discriminate]. destruct fs; [|discriminate]. destruct kp; [|discriminate]. intros H _. injection H as <-. constructor.
  - destruct (_ && _) eqn:G; [|discriminate]. rewrite !andb_true_iff in G. destruct G as ((G1 & G2) & G3). intros H _. injection H as <-. apply PFree. intros _. repeat split; apply not_same; assumption.
Qed.
Fixpoint pgo (p : pst) (l : list ((nat * nat) * bool)) (cs : list pcmd) : option (pst * list ((nat * nat) * bool)) :=
  match cs with [] => Some (p, l) | c :: cs' => match pdo p c with Some p' => pgo p' (l ++ wrote p p') cs' | None => None end end.
Fixpoint PCans (p : pst) (cs : list pcmd) : Prop := match cs with [] => True | c :: cs' => PCan p c /\ match pdo p c with Some p' => PCans p' cs' | None => True end end.
Lemma pgo_run cs : forall p l r, plog true K e p l -> pgo p l cs = Some r -> PCans p cs -> plog true K e (fst r) (snd r).
Proof.
  induction cs as [|c cs IH]; intros p l r R H N; cbn [pgo PCans] in *; [injection H as <-; exact R|]. destruct (pdo p c) as [p1|] eqn:E; [|discriminate H]. destruct N as (N1 & N2). exact (IH _ _ _ (PLS _ _ _ _ _ _ R (pdo_step _ _ _ E N1)) H N2).
Qed.
End PDO.
Definition write_out (n : nat) : list pcmd := map MBack (puts n ++ [KSent 200]).
Definition cmds3 : list pcmd := [MRead 3 h_head; MTake] ++ write_out 5 ++ [MRecv nhd; MResp; MPut; MBack KDetach; MNext; MFree 3; MRead 3 h_post; MTake] ++ write_out 9 ++ [MRecv (nt true); MResp; MPut].
Definition n1o : nat := Eval vm_compute in length hhd.
Definition n2o : nat := Eval vm_compute in length out3.
Definition log3 : list ((nat * nat) * bool) := [((0, n1o), true); ((n1o, n2o), true)].

(** What the commands ask of the client connection, and of the responses. *)
Definition reads_of (p : pst) (c : pcmd) : list (nat * htx) := match c with MRead _ h => [(p_got p, h)] | _ => [] end.
Definition puts_of (p : pst) (c : pcmd) : list resp := match c, p_fcur p with MPut, Some a => match p_heap p a with Some (Strm_obj _ (Some (r, _))) => [r] | _ => [] end | _, _ => [] end.
Fixpoint asks (p : pst) (cs : list pcmd) : list (nat * htx) * list resp :=
  match cs with [] => ([], []) | c :: cs' => match pdo p c with Some p' => let r := asks p' cs' in (reads_of p c ++ fst r, puts_of p c ++ snd r) | None => (reads_of p c, puts_of p c) end end.
Lemma asked K e cs : forall p, Forall (fun x => Decided K e (fst x) (snd x)) (fst (asks p cs)) -> Forall Out_ok (snd (asks p cs)) -> PCans K e p cs.
Proof.
  assert (One : forall p c, Forall (fun x => Decided K e (fst x) (snd x)) (reads_of p c) -> Forall Out_ok (puts_of p c) -> PCan K e p c).
  { intros p [] A B; cbn; auto; [inversion_clear A as [|? ? X _]; exact X|]. intros a rq r why Ea Eh. unfold puts_of in B. rewrite Ea, Eh in B. inversion_clear B as [|? ? X _]. exact X. }
  induction cs as [|c cs IH]; intros p; cbn [asks PCans]; [auto|]. destruct (pdo p c) as [p'|]; cbn [fst snd].
  - intros A B. apply Forall_app in A as (A1 & A2), B as (B1 & B2). split; [exact (One _ _ A1 B1)|exact (IH _ A2 B2)].
  - intros A B. split; [exact (One _ _ A B)|exact I].
Qed.
(** Steps, from one state to another. *)
Local Abbreviation moves f := (clos_refl_trans pst (pstep true unit f)).
Lemma pgo_moves f cs : forall p l r, pgo p l cs = Some r -> PCans unit f p cs -> moves f p (fst r).
Proof.
  induction cs as [|c cs IH]; intros p l r H N; cbn [pgo PCans] in *; [injection H as <-; apply rt_refl|]. destruct (pdo p c) as [p1|] eqn:E; [|discriminate H]. destruct N as (N1 & N2).
  exact (rt_trans _ _ _ _ _ (rt_step _ _ _ _ (pdo_step _ _ _ _ _ E N1)) (IH _ _ _ H N2)).
Qed.
(** On the way to [p], address 3 had the stream of the HEAD, then nothing,
    then the stream of the POST; the server connection pointed to it both
    times, when the message on it was that of the same request. *)
Definition one_place (f : HapSafe.exec unit) (p : pst) : Prop := exists p1 p2,
  moves f p0 p1 /\ moves f p1 p2 /\ moves f p2 p /\
  p_heap p1 3 = Some (Strm_obj (Some h_head) None) /\ p_bcur p1 = Some 3 /\ b_log (p_back p1) = [(phi0, h_head)] /\
  p_heap p2 3 = None /\ p_heap p 3 = Some (Strm_obj (Some h_post) None) /\ p_bcur p = Some 3 /\ b_log (p_back p) = [(phi0, h_head); (phi0, h_post)].
Definition cmdsA : list pcmd := firstn 2 cmds3.
Definition cmdsB : list pcmd := firstn 12 (skipn 2 cmds3).
Definition cmdsC : list pcmd := skipn 14 cmds3.
Lemma head_place f p l : Front2 f -> pgo p0 [] cmds3 = Some (p, l) -> one_place f p.
Proof.
  intros F E. destruct (pgo p0 [] cmdsA) as [(p1, l1)|] eqn:E1; [|clear F; vm_compute in E1; discriminate E1]. destruct (pgo p1 l1 cmdsB) as [(p2, l2)|] eqn:E2; [|clear F; vm_compute in E1; injection E1 as <- <-; vm_compute in E2; discriminate E2].
  assert (E3 : pgo p2 l2 cmdsC = Some (p, l)) by (rewrite <- E; clear - E1 E2; vm_compute in E1; injection E1 as <- <-; vm_compute in E2; injection E2 as <- <-; vm_compute; reflexivity).
  assert (N1 : PCans unit f p0 cmdsA).
  { apply asked; [replace (fst (asks p0 cmdsA)) with [(0, h_head)] by (clear; vm_compute; reflexivity); constructor; [exact (f2_one _ F)|constructor]|replace (snd (asks p0 cmdsA)) with (@nil resp) by (clear; vm_compute; reflexivity); constructor]. }
  assert (N2 : PCans unit f p1 cmdsB).
  { apply asked; [replace (fst (asks p1 cmdsB)) with (@nil (nat * htx)) by (clear - E1; vm_compute in E1; injection E1 as <- <-; vm_compute; reflexivity); constructor|].
    replace (snd (asks p1 cmdsB)) with [value_of m_head (rep true)] by (clear - E1; vm_compute in E1; injection E1 as <- <-; vm_compute; reflexivity). constructor; [exact (value_out _ _ (rep_ok true))|constructor]. }
  assert (N3 : PCans unit f p2 cmdsC).
  { apply asked; [replace (fst (asks p2 cmdsC)) with [(1, h_post)] by (clear - E1 E2; vm_compute in E1; injection E1 as <- <-; vm_compute in E2; injection E2 as <- <-; vm_compute; reflexivity); constructor; [exact (f2_two _ F)|constructor]|].
    replace (snd (asks p2 cmdsC)) with [value_of m_post (rep true)] by (clear - E1 E2; vm_compute in E1; injection E1 as <- <-; vm_compute in E2; injection E2 as <- <-; vm_compute; reflexivity). constructor; [exact (value_out _ _ (rep_ok true))|constructor]. }
  exists p1, p2. split; [exact (pgo_moves _ _ _ _ _ E1 N1)|]. split; [exact (pgo_moves _ _ _ _ _ E2 N2)|]. split; [exact (pgo_moves _ _ _ _ _ E3 N3)|].
  clear - E1 E2 E. vm_compute in E1. injection E1 as <- <-. vm_compute in E2. injection E2 as <- <-. vm_compute in E. injection E as <- <-. repeat split; vm_compute; reflexivity.
Qed.
Theorem hap_head f : Front2 f -> exists p, plog true unit f p log3 /\ p_out p = out3 /\ p_in p = nhd ++ nt true /\ b_sent (p_back p) = t_head ++ t_post /\ b_log (p_back p) = [(phi0, h_head); (phi0, h_post)] /\ p_fcur p = Some 3 /\ one_place f p.
Proof.
  intros F. destruct (pgo p0 [] cmds3) as [(p, l)|] eqn:E; [|exfalso; clear F; vm_compute in E; discriminate E].
  assert (R : plog true unit f p l).
  { refine (pgo_run unit f cmds3 p0 [] (p, l) (PL0 _ _ _) E (asked _ _ _ _ _ _)).
    - assert (X : fst (asks p0 cmds3) = [(0, h_head); (1, h_post)]) by (clear; vm_compute; reflexivity). rewrite X. constructor; [exact (f2_one _ F)|constructor; [exact (f2_two _ F)|constructor]].
    - assert (X : snd (asks p0 cmds3) = [value_of m_head (rep true); value_of m_post (rep true)]) by (clear; vm_compute; reflexivity). rewrite X. constructor; [exact (value_out _ _ (rep_ok true))|constructor; [exact (value_out _ _ (rep_ok true))|constructor]]. }
  exists p. pose proof (head_place f p l F E) as Pl. clear F. vm_compute in E. injection E as Ep El. split; [subst l; exact R|]. clear R. subst p. repeat (split; [vm_compute; reflexivity|]). exact Pl.
Qed.

(** ** Both hops *)
Local Abbreviation qs3 := [q_head; q_post].
Local Abbreviation B3 := (ser q_head ++ firstn 9 (ser q_post)).
Local Abbreviation JOINT := (Joint unit top CF kf 1024 (fun i => i = SI.new_request) calls3 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs3 []).
Lemma cap_ok : (Z.of_nat 1024 <= 2147483647)%Z. Proof. lia. Qed.
Lemma plain3 : Forall Plain qs3.
Proof. repeat constructor; try discriminate; vm_compute; reflexivity. Qed.
Theorem head_joint : exists f p j, JOINT B3 f p [] j (t_head ++ t_post) log3 /\ p_out p = out3 /\ j_wire j = nhd ++ nt true /\ one_place f p.
Proof.
  destruct front_head as (f & F). destruct (hap_head f F) as (p & R & Eo & Ei & Es & El & _ & Pl). pose proof F as [F1 F2 F3 F4 F5 F6 _ _]. destruct ngx_head as (e & T & Rp & Co & K0e & Kp & M).
  assert (LB : length B3 <= 1024) by (apply Nat.leb_le; vm_compute; reflexivity). assert (Sh : NgxHF.Short (concat (map HC.text [(phi0, h_head); (phi0, h_post)]) ++ probe ++ probe)) by (unfold NgxHF.Short; vm_compute; discriminate).
  destruct (simulated_log unit f p log3 R) as (y & k & a & nm & (Hr & _) & [_ _ _ _ _ _ _ _ (_ & _ & _ & Eb & _)]).
  set (t := mkHops unit f (y_x y) (t_head ++ t_post) e kept3).
  assert (Hp : Hops unit top CF kf 1024 (fun i => i = SI.new_request) calls3 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs3 [] B3 t).
  { split; cbn [t t_front t_mid t_rcv t_ngx t_kept]; auto; [exact plain3|rewrite F2; reflexivity|exact (run_x _ _ _ _ (z_run _ _ _ _ _ (hrun_z _ _ _ _ _ _ _ Hr)))|rewrite Eb, Es; exists []; rewrite app_nil_r; reflexivity|unfold sent_texts; cbn [t t_mid]; rewrite Eb, El; exact Sh]. }
  pose proof (fun x X => proj1 (ok3 x X)) as K1. pose proof (fun x X => proj2 (ok3 x X)) as K2.
  destruct (ngx_values unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls3 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs3 [] B3 t Hp) as (ds & Hd & _).
  assert (Ld : length ds = 2) by (rewrite (proj1 Hd), (proj1 (ngx_texts unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls3 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs3 [] B3 t Hp)); reflexivity).
  destruct ds as [|d1 [|d2 [|? ?]]]; try discriminate Ld.
  assert (M1 : req_method d1 = m_head).
  { destruct (log_method unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls3 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs3 [] B3 t Hp _ 0 d1 (phi0, h_head) Hd eq_refl) as (Q & _); [cbn [t t_mid]; rewrite Eb, El; reflexivity|]. rewrite <- Q. vm_compute. reflexivity. }
  assert (M2 : req_method d2 = m_post).
  { destruct (log_method unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls3 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs3 [] B3 t Hp _ 1 d2 (phi0, h_post) Hd eq_refl) as (Q & _); [cbn [t t_mid]; rewrite Eb, El; reflexivity|]. rewrite <- Q. vm_compute. reflexivity. }
  destruct (proj2 Hd 0 d1 eq_refl) as (r1 & o1 & z1 & A1 & D1). destruct (proj2 Hd 1 d2 eq_refl) as (r2 & o2 & ? & ? & z2 & z2' & _ & A2 & D2). cbn [t t_ngx] in A1, A2.
  destruct (all_lives Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (fun i => i = SI.new_request) calls3 [] 7 7 str3 kept3 e d1 d2 (rep true) (rep true) T Rp Co K0e) as (j & Rj & Lj & Wj & zj & Ej).
  { do 4 eexists. split; [exact A1|exact D1]. } { do 4 eexists. split; [exact A2|exact D2]. } { exact (rep_ok true). } { exact (rep_ok true). } { reflexivity. } { rewrite Kp. reflexivity. } { exact M. }
  rewrite M1, M2 in Wj. exists f, p, j. split; [|split; [exact Eo|split; [exact Wj|exact Pl]]]. split; auto.
  - exact plain3.
  - rewrite F2. reflexivity.
  - rewrite Es. exists []. rewrite app_nil_r. reflexivity.
  - rewrite El. exact Sh.
  - exists zj. exact Ej.
  - exists []. rewrite app_nil_r, Wj, Ei. reflexivity.
Qed.
Lemma head_dom : Dom cxh q_head. Proof. split; vm_compute; reflexivity. Qed.
(** How the client reads them: 200 to HEAD without a body, 200 to POST with
    two octets. *)
Definition v_head : rview := resp_view 200 (Some m_head) [] false.
Definition v_post : rview := resp_view 200 (Some m_post) hi false.
Lemma two_views : rbnd v_head = Some NoBody /\ rbnd v_post = Some (Len 2) /\ rmeth v_head = Some m_head /\ rmeth v_post = Some m_post.
Proof. repeat split. Qed.
Definition got3 (c : nat) : bytes := firstn (if c =? 1 then n1o else n2o) out3.
Lemma reads_head c v : c = 1 \/ c = 2 -> CliView qs3 (got3 c) 0 (0, n1o) v -> v = v_head.
Proof.
  intros Hc (q & eof & r & rest & cn & Eq & E & ->). injection Eq as <-. destruct Hc as [->| ->]; destruct eof; vm_compute in E; injection E as <- <- <-; vm_compute; reflexivity.
Qed.
Lemma reads_post v : CliView qs3 (got3 2) 1 (n1o, n2o) v -> v = v_post.
Proof. intros (q & eof & r & rest & cn & Eq & E & ->). injection Eq as <-. destruct eof; vm_compute in E; injection E as <- <- <-; vm_compute; reflexivity. Qed.
(** All that HAProxy wrote has arrived, or the first response alone.  The
    observation is of the run [f], [p], [j] itself. *)
Theorem head_both c : c = 1 \/ c = 2 -> exists f p j, JOINT B3 f p [] j (t_head ++ t_post) log3 /\ one_place f p /\ exists t y ay n an ds o e2 Wu Wc Rc,
  (Hops unit top CF kf 1024 (fun i => i = SI.new_request) calls3 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs3 [] B3 t /\ t_front unit t = f /\ t_rcv unit t = t_head ++ t_post /\ x_back (y_x y) = p_back p /\ y_in y = p_in p /\
    n_wire n = j_wire j /\ zrun code unit f y (p_out p) /\ y_x y = t_mid unit t /\ map wr_is (y_wr y) = log3) /\
  Observed unit qs3 [] t y (p_out p) n ds log3 2 [] o e2 c cxh (got3 c) (skipn (if c =? 1 then n1o else n2o) out3) Wu Wc Rc /\
  HCCv1.Safe (hcc_ctl y ay n an o e2 c cxh Wu Wc Rc) /\ (forall eof, cl_run eof (got3 c) (firstn c [m_head; m_post]) 0 = firstn c [(0, n1o); (n1o, n2o)]) /\
  ic o = firstn c [(0, (0, n1o)); (1, (n1o, n2o))] /\ Rc = firstn c [v_head; v_post].
Proof.
  intros Hc. destruct head_joint as (f & p & j & J & Eo & _ & Pl). exists f, p, j. split; [exact J|]. split; [exact Pl|]. pose proof (fun x X => proj1 (ok3 x X)) as K1. pose proof (fun x X => proj2 (ok3 x X)) as K2.
  destruct (joint_safe_bound unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls3 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs3 [] B3 f p [] j (t_head ++ t_post) log3 [] c cxh (got3 c) (skipn (if c =? 1 then n1o else n2o) out3) J)
    as (t & y & ay & n & an & ds & o & e2 & Wu & Wc & Rc & Bd & Ob & Sf & Cl).
  - repeat constructor.
  - constructor.
  - constructor.
  - constructor; [exact head_dom|constructor; [exact post_dom|constructor]].
  - rewrite Eo. symmetry. apply firstn_skipn.
  - destruct Hc as [->| ->]; cbn; lia.
  - intros i q. destruct Hc as [->| ->]; destruct i as [|[|[|i]]]; intros E; try discriminate E; injection E as <-; apply Nat.leb_le; vm_compute; reflexivity.
  - exists t, y, ay, n, an, ds, o, e2, Wu, Wc, Rc. split; [exact Bd|]. split; [exact Ob|]. split; [exact Sf|]. split; [intros eof; specialize (Cl eof); destruct Hc as [->| ->]; exact Cl|].
    destruct Bd as (_ & _ & _ & _ & _ & _ & _ & _ & Lg). pose proof (log_places _ _ Lg) as Pw. destruct Ob as (_ & Sn & _ & _ & _ & _ & _ & (Lr & Vr) & _). rewrite Pw in Lr, Vr. split.
    + rewrite (sn_took _ _ _ _ _ Sn). unfold cl_ic. rewrite Pw. destruct Hc as [->| ->]; reflexivity.
    + destruct Hc as [->| ->]; cbn in Lr.
      * destruct Rc as [|v1 [|? ?]]; try discriminate Lr. rewrite (reads_head 1 v1 ltac:(auto) (Vr 0 _ v1 eq_refl eq_refl)). reflexivity.
      * destruct Rc as [|v1 [|v2 [|? ?]]]; try discriminate Lr. rewrite (reads_head 2 v1 ltac:(auto) (Vr 0 _ v1 eq_refl eq_refl)), (reads_post v2 (Vr 1 _ v2 eq_refl eq_refl)). reflexivity.
Qed.
(** The method decides: read as the answer to a POST, the first header takes
    two octets of the second response, and nothing can be read behind it. *)
Theorem head_forgotten eof : cl_run eof out3 [m_post; m_post] 0 = [(0, n1o + 2)].
Proof. destruct eof; vm_compute; reflexivity. Qed.
