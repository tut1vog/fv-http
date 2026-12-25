(** * IV422, IV432, IV439: two requests from the client to nginx, computed

    [post_then_get]: every premise of [HapToNgx.Hops] at once.  The client
    writes a POST and a GET; the first nine octets of the GET arrive with
    the POST, the rest while HAProxy waits.  The POST's stream is attached
    to the connection to nginx, written, and gone while 60 of its octets are
    still in the output buffer; then the GET's stream is attached there.
    All that the kernel accepted arrives, and nginx reads the POST with
    twenty octets of the GET, accepts it, goes on and accepts the GET.

    [post_twice] (IV439): the same with two equal requests.  Their octets
    are equal, on the client connection and behind HAProxy, and so are the
    two messages; nginx's first request goes back to number 0 and its second
    to number 1, and to no other.

    [bound] (IV422): the client connection and its streams alone.

    These are runs of function models, for HAProxy and for nginx's caller
    with models as callees; the records of nginx's two C calls are written
    down here, as in [HapNgxWit].  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation St := (Stream unit Q1 (no_undo unit) 1024).
Local Abbreviation from B := (LOut, begin unit Q1 false B).

(** ** HAProxy reads one request (IV422) *)

(** Read whole from what is in the buffer, with [z] behind it. *)
Definition ReadsOne (q : request) (r : hreq) (len : N) (dt z : bytes) : Prop :=
  exists tr w, DStar unit Q1 (no_undo unit) 1024 (from (ser q ++ z)) tr (LOut, w) /\ d_recvd unit tr = [] /\ Done w z dt /\
    rec_of unit w = Some (rec_from r len) /\ FlagsOf q (d_flags unit w).
Ltac one_done R := do 2 eexists; split; [exact (stream_star _ _ _ _ _ _ _ _ R)|]; split; [vm_compute; reflexivity|]; split; [repeat split; vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; flags.
Ltac one_post B := let R := fresh in pose proof (StStart unit Q1 (no_undo unit) 1024 (from B)) as R; calc R; enter_s R; head_s R (length (ser q_post) - 5) MData 17%N 5%N q_post (req_fields q_post); data_s R 5; fin_s R; one_done R.
Lemma post_get9 : ReadsOne q_post r_post 5 (b "hello") (firstn 9 (ser q_get)).
Proof. one_post (ser q_post ++ firstn 9 (ser q_get)). Qed.
Lemma post_post9 : ReadsOne q_post r_post 5 (b "hello") (firstn 9 (ser q_post)).
Proof. one_post (ser q_post ++ firstn 9 (ser q_post)). Qed.
Lemma post_only : ReadsOne q_post r_post 5 (b "hello") [].
Proof. one_post (ser q_post ++ []). Qed.
Lemma get_only : ReadsOne q_get r_get 0 [] [].
Proof.
  pose proof (StStart unit Q1 (no_undo unit) 1024 (from (ser q_get ++ []))) as R. calc R. enter_s R. head_s R (length (ser q_get)) MDone 16%N 0%N q_get (req_fields q_get). fin_s R. one_done R.
Qed.

(** ** The client connection with two of them *)
Record Front (q2 : request) (h2 : htx) (f : exec unit) : Prop := mkFront {
  fr_start : x_start f = begin unit Q1 false (ser q_post ++ firstn 9 (ser q2));
  fr_count : length (x_kept f) = 1;
  fr_exe : Exe unit Q1 (no_undo unit) kf 1024 1024 f;
  fr_last : d_stat unit (snd (x_end f)) = DBlk;
  fr_wrote : Wrote unit [q_post; q2] f [];
  fr_flags : FlagsRead unit [q_post; q2] f;
  fr_one : Decided unit f 0 h_post;
  fr_two : Decided unit f 1 h2 }.

Lemma front q2 r2 len dt h2 : ReadsOne q_post r_post 5 (b "hello") (firstn 9 (ser q2)) -> ReadsOne q2 r2 len dt [] -> D (rec_from r2 len) = DFwd h2 ->
  skipn 9 (ser q2) <> [] -> length (ser q2) <= 1024 -> ~ prefaced (ser q2) -> exists f, Front q2 h2 f.
Proof.
  intros (tr1 & w1 & R1 & V1 & D1 & Rc1 & F1) (tr2 & w2 & R2 & V2 & D2 & Rc2 & F2) HD Ne L P.
  assert (J : firstn 9 (ser q2) ++ skipn 9 (ser q2) = ser q2 ++ []) by (rewrite app_nil_r; apply firstn_skipn).
  pose proof (next_done _ _ _ (skipn 9 (ser q2)) D1 Ne ltac:(rewrite J, app_nil_r; exact L) ltac:(rewrite J, app_nil_r; exact P)) as N1. pose proof (at_done _ _ _ D1) as A1.
  pose proof D1 as (_ & _ & _ & _ & _ & B1 & _). pose proof D2 as (_ & _ & _ & G2 & _ & B2 & _). rewrite J in N1.
  exists (Exec unit (begin unit Q1 false (ser q_post ++ firstn 9 (ser q2))) [Item unit tr1 w1 [] (skipn 9 (ser q2)) (begin unit Q1 false (ser q2 ++ []))] tr2 (LOut, w2)). split; cbn [x_start x_kept x_steps x_end].
  - reflexivity.
  - reflexivity.
  - unfold Exe. cbn [x_start x_kept x_steps x_end]. eapply LKept; [exact R1|exact I|exact A1|exact N1|exact (at_new _)|rewrite B1, J, app_nil_r; exact L|apply LLast; exact R2].
  - exact G2.
  - exists []. unfold arrived, later_got. cbn [x_start x_kept x_steps flat_map i_steps i_idle map]. rewrite V1, V2, begin_buf. cbn [app]. rewrite !app_nil_r, <- app_assoc, firstn_skipn. cbn. rewrite app_nil_r. reflexivity.
  - unfold FlagsRead, ends. cbn [x_kept x_end map app i_end snd]. constructor; [exact F1|constructor; [exact F2|constructor]].
  - exists w1, (rec_from r_post 5). split; [reflexivity|]. split; [exact Rc1|vm_compute; reflexivity].
  - exists w2, (rec_from r2 len). split; [reflexivity|]. split; [exact Rc2|exact HD].
Qed.
Lemma front_get : exists f, Front q_get h_get f.
Proof. apply (front q_get r_get 0 [] h_get post_get9 get_only); [vm_compute; reflexivity|vm_compute; discriminate|le_c|intros (z & E); discriminate E]. Qed.
Lemma front_post : exists f, Front q_post h_post f.
Proof. apply (front q_post r_post 5 (b "hello") h_post post_post9 post_only); [vm_compute; reflexivity|vm_compute; discriminate|le_c|intros (z & E); discriminate E]. Qed.

(** ** Its streams *)
Definition no_attach (c : cmd) : bool := match c with KAttach _ => false | _ => true end.
Lemma act_quiet a c v a' : act a c = Some (v, a') -> no_attach c = true -> ~ attaches v.
Proof.
  destruct c; intros E N; try discriminate N; unfold act in E; intros A; destruct v; try destruct A;
    repeat match type of E with match ?x with _ => _ end = _ => destruct x; try discriminate E end; discriminate E.
Qed.
Lemma play_mid e cs : forall s b', forallb no_attach cs = true -> play (x_back s) cs = Some b' -> xrun unit e s -> xrun unit e (Xst (x_got s) (x_str s) (x_who s) (x_gone s) b').
Proof.
  induction cs as [|c cs IH]; intros s b' N P R; cbn [play forallb] in *; [injection P as <-; destruct s; exact R|]. apply andb_true_iff in N as [N1 N].
  destruct (act (x_back s) c) as [[v b1]|] eqn:E; [|discriminate]. pose proof (XRS unit e _ _ R (XBack unit e s v b1 (act_step _ _ _ _ E) (act_quiet _ _ _ _ E N1))) as R1. exact (IH (Xst (x_got s) (x_str s) (x_who s) (x_gone s) b1) b' N P R1).
Qed.

Lemma play_on e s cs b' : xrun unit e s -> forallb no_attach cs = true -> play (x_back s) cs = Some b' -> xrun unit e (Xst (x_got s) (x_str s) (x_who s) (x_gone s) b').
Proof. intros R N P. exact (play_mid e cs s b' N P R). Qed.

(** The first message is written whole, 30 octets of it are sent, its stream
    goes; the second is attached, written, and all is sent. *)
Definition first_out : list cmd := puts 9 ++ [KSent 30; KDetach].
Definition second_out (n : nat) : list cmd := puts n ++ [KSent 200].

Lemma second_quiet n : forallb no_attach (second_out n) = true.
Proof. unfold second_out, puts. rewrite forallb_app, andb_true_r. induction n; [reflexivity|assumption]. Qed.

Definition taken (s : xst) (h : htx) (n : nat) : xst :=
  Xst (x_got s) None (x_who s ++ [n]) (x_gone s) (Bst CRun (Some (Strm phi0 h (w0, hx_blks h) [])) (b_buf (x_back s)) false (b_put (x_back s)) (b_sent (x_back s)) (b_lost (x_back s)) (b_log (x_back s) ++ [(phi0, h)])).
Lemma take f s h : xrun unit f s -> x_str s = None -> Decided unit f (x_got s) h -> b_ph (x_back s) = CIdle -> b_cur (x_back s) = None -> b_err (x_back s) = false ->
  xrun unit f (taken (Xst (S (x_got s)) (Some (x_got s, h)) (x_who s) (x_gone s) (x_back s)) h (x_got s)).
Proof.
  intros R N Dc P Cu Er. pose proof (XRS _ _ _ _ R (XRead unit f s h N Dc)) as R1. match type of R1 with xrun _ _ ?s1 =>
    exact (XRS _ _ _ _ R1 (XTake unit f s1 (x_got s) h phi0 _ eq_refl (BAttach (x_back s) phi0 h P Cu Er))) end.
Qed.

Lemma streams q2 h2 f n t2 : Front q2 h2 f ->
  (forall b1, play (x_back (taken xs0 h_post 0)) first_out = Some b1 -> exists b2, play (x_back (taken (Xst 1 None [0] [] b1) h2 1)) (second_out n) = Some b2 /\ b_sent b2 = t_post ++ t2 /\ b_log b2 = [(phi0, h_post); (phi0, h2)]) ->
  exists s, xrun unit f s /\ x_who s = [0; 1] /\ x_gone s = [] /\ b_sent (x_back s) = t_post ++ t2 /\ b_log (x_back s) = [(phi0, h_post); (phi0, h2)].
Proof.
  intros F P. pose proof (take f xs0 h_post (XR0 _ _) eq_refl (fr_one _ _ _ F) eq_refl eq_refl eq_refl) as R1.
  destruct (play (x_back (taken xs0 h_post 0)) first_out) as [b1|] eqn:E1; [|vm_compute in E1; discriminate E1]. destruct (P b1 eq_refl) as (b2 & E2 & Es & El).
  pose proof (play_on _ _ first_out b1 R1 eq_refl E1) as R2. cbn [taken xs0 x_got x_str x_who x_gone app] in R2.
  assert (I1 : b_ph b1 = CIdle /\ b_cur b1 = None /\ b_err b1 = false) by (vm_compute in E1; injection E1 as <-; auto). destruct I1 as (I1 & I2 & I3).
  pose proof (take f _ h2 R2 eq_refl (fr_two _ _ _ F) I1 I2 I3) as R3. cbn [x_got x_str x_who x_gone x_back] in R3.
  pose proof (second_quiet n) as Qt.
  pose proof (play_on _ _ (second_out n) b2 R3 Qt E2) as R4. eexists. split; [exact R4|]. repeat split; assumption.
Qed.

(** IV422: the evidence that the server connection needs, from the client
    connection alone; two equal requests keep two numbers. *)
Theorem bound : exists f s rs, Front q_post h_post f /\ xrun unit f s /\ x_who s = [0; 1] /\ x_gone s = [] /\ b_sent (x_back s) = t_post ++ t_post /\
  Sourced unit top CF 1024 (b_log (x_back s)) rs /\ Forall2 (fun n r => nth_error [q_post; q_post] n = Some (fst r)) (x_who s) rs.
Proof.
  destruct front_post as (f & F). destruct (streams _ _ f 9 t_post F) as (s & R & W & G & Es & El).
  { intros b1 E1. vm_compute in E1. injection E1 as <-. eexists. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. }
  pose proof F as [St Ln X Ls Wr Fl _ _].
  destruct (sourced unit top top CF kf cf_ok cf_quiet cf_init cf_reads 1024 ltac:(lia) [q_post; q_post] (ser q_post ++ firstn 9 (ser q_post)) f [] ltac:(repeat constructor; try discriminate; vm_compute; reflexivity) ltac:(rewrite Ln; reflexivity) ltac:(le_c) St Ls X Wr Fl s R) as (rs & S & N).
  exists f, s, rs. repeat (split; [assumption|]). exact N.
Qed.

(** ** nginx reads the POST twice (IV439)

    As in [HapNgxWit], with [t_post] for the second request as well. *)
From FvHttp Require Import HSExec HSRel HSKeep HSObs HFOctets.
From FvHttp Require Import SDGeneric SDTrans SDAudit SDCore.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require HapNgxWit ConnWit.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx.
Module NW := HapNgxWit.

Definition stream2 : list Z := Eval vm_compute in enc (xs [t_post; t_post]).
Definition here2 : list Z := Eval vm_compute in firstn (NW.n1 + 20) stream2.
Definition mem2 : list Z := Eval vm_compute in NW.nul_at [25; 36; 50; 62; 78; 81]%nat here2.
Definition hand2 : SpecHandoff.handoff := Eval vm_compute in SpecHandoff.mkHand mem2 NW.n1 (skipn NW.n1 here2) SpecRequestInit.new_request.
Definition kept2 : SpecBodyEnd.kept := Eval vm_compute in SpecBodyEnd.mkKept mem2 (NW.n1 - 5) 5 hand2.
Definition calls2 (x : SE.kept) : Prop := x = kept2.
Lemma ok2 x : calls2 x -> SE.kept_ok x /\ SE.kept_in x.
Proof. intros ->. split; [split; [|split]; vm_compute; reflexivity|vm_compute; lia]. Qed.

Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (IVNgxCaller.St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1%Z); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1%Z); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac post_body := norm; eapply CS1; [host_ok|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|];
  norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|]; norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|]; norm.
Local Ltac post_end := eapply CS1; [eapply SClose; reflexivity|]; norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 5); vm_compute; [split; [reflexivity|discriminate]|discriminate]|];
  norm; eapply CS1; [apply SLenEnd; vm_compute; reflexivity|]; norm; apply CS0.

Lemma first2 : exists s0 s1, Star (start_in [] here2 fresh0) s0 /\ ExitAt s0 kept2 /\ Star s0 s1 /\
  c_ph s1 = PEnd (EAcc here2 (Z.of_nat NW.n1) NW.body) /\ Q.rq_keep (c_rq s1) <> 0%Z /\ got (c_ph s1) = got (c_ph s0).
Proof.
  do 2 eexists. split; [eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]; post_body; apply CS0|].
  split.
  { do 2 eexists. split; [reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; reflexivity]].
    split; [vm_compute; split; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; reflexivity]. }
  split; [post_end|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|vm_compute; reflexivity].
Qed.
Definition k22 : list Z := Eval vm_compute in firstn NW.n1 mem2.
Definition r22 : list Z := Eval vm_compute in skipn NW.n1 here2.
Lemma second2 : exists q ls tr, Star (start_in k22 r22 fresh0) (IVNgxCaller.St (PEnd (EAcc (k22 ++ skipn NW.n1 stream2) (Z.of_nat (List.length stream2)) NW.body)) q ls tr).
Proof.
  do 3 eexists.
  eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|].
  norm; eapply CS1; [apply SLine; apply (CL.LRead _ (skipn (NW.n1 + 20) stream2))|].
  norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]. post_body. post_end.
Qed.

Lemma run2 : exists e, TwoExec Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep stream2 e /\ TwoRepr (fun i => i = SI.new_request) calls2 kept2 e /\ Continuous e.
Proof.
  destruct first2 as (s0 & s1 & S0 & Ex & Bo & E1 & Kp & G). destruct second2 as (q & ls & tr & Nx).
  match type of Nx with CStar _ _ _ _ _ _ _ ?s => set (s2 := s) in * end.
  exists (mkExec [] here2 fresh0 s0 s1 k22 r22 fresh0 s2). split; [|split; [|exact G]].
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exact S0.
    + destruct Ex as (h & k & E & _). exists h, k. exact E.
    + exact Bo.
    + do 3 eexists. exact E1.
    + exact Kp.
    + exact Nx.
    + do 3 eexists. reflexivity.
    + rewrite E1. exists (skipn (NW.n1 + 20) stream2). vm_compute. reflexivity.
    + intros d E. change (k22 ++ skipn NW.n1 stream2 = k22 ++ r22 ++ d) in E. apply app_inv_head, (f_equal (skipn 20)) in E.
      change (skipn 20 (r22 ++ d)) with d in E. exists []. rewrite <- E, <- G, E1. vm_compute. reflexivity.
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exists SI.new_request. split; [reflexivity|]. repeat split.
    + reflexivity.
    + exact Ex.
    + vm_compute. reflexivity.
    + reflexivity.
    + repeat split.
Qed.

(** ** The whole way *)
Local Abbreviation Whole BR := (Hops unit top CF kf 1024 (fun i => i = SI.new_request) BR gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation Back := (Traced unit).

Lemma whole q2 h2 f n t2 BR k e : Plain q2 -> Front q2 h2 f ->
  (forall b1, play (x_back (taken xs0 h_post 0)) first_out = Some b1 -> exists b2, play (x_back (taken (Xst 1 None [0] [] b1) h2 1)) (second_out n) = Some b2 /\ b_sent b2 = t_post ++ t2 /\ b_log b2 = [(phi0, h_post); (phi0, h2)]) ->
  NgxHF.Short (concat [text (phi0, h_post); text (phi0, h2)] ++ probe ++ probe) ->
  TwoExec Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (enc (t_post ++ t2)) e -> TwoRepr (fun i => i = SI.new_request) BR k e -> Continuous e ->
  exists s, x_who s = [0; 1] /\ x_gone s = [] /\ b_log (x_back s) = [(phi0, h_post); (phi0, h2)] /\
    Whole BR [q_post; q2] [] (ser q_post ++ firstn 9 (ser q2)) (mkHops unit f s (t_post ++ t2) e k).
Proof.
  intros P2 F P Sh T R G. destruct (streams _ _ f n t2 F P) as (s & X & W & Gn & Es & El). pose proof F as [F1 F2 F3 F4 F5 F6 _ _].
  exists s. repeat (split; [assumption|]). split; cbn [t_front t_mid t_rcv t_ngx t_kept]; try assumption.
  - constructor; [repeat split; try discriminate; vm_compute; reflexivity|constructor; [exact P2|constructor]].
  - rewrite F2. reflexivity.
  - rewrite length_app. pose proof (firstn_le_length 9 (ser q2)). assert (Lp : length (ser q_post) <= 500) by le_c. pose proof (length_firstn 9 (ser q2)). lia.
  - exists []. rewrite app_nil_r. exact Es.
  - unfold sent_texts. cbn [t_mid]. rewrite El. exact Sh.
Qed.

Lemma both_back BR q2 B t : (forall x, BR x -> SE.kept_ok x /\ SE.kept_in x) -> Whole BR [q_post; q2] [] B t -> x_gone (t_mid _ t) = [] ->
  Back [q_post; q2] t 0 0 /\ Back [q_post; q2] t 1 1 /\ exists c1 c2, Takes unit t 0 c1 /\ Same q_post c1 /\ Takes unit t 1 c2 /\ Same q2 c2.
Proof.
  intros Bk W Gn.
  destruct (origins_first unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads ltac:(lia) _ BR _ _ _ _ _ _ (fun i X => X) (fun x X => proj1 (Bk x X)) (fun x X => proj2 (Bk x X)) NgxHFWitness.calls _ _ _ _ W
    ltac:(rewrite Gn; intros []) ltac:(rewrite Gn; intros [])) as (T0 & T1). split; [exact T0|]. split; [exact T1|].
  pose proof (content unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads ltac:(lia) _ BR _ _ _ _ _ _ (fun i X => X) (fun x X => proj1 (Bk x X)) (fun x X => proj2 (Bk x X)) NgxHFWitness.calls _ _ _ _ W) as Co.
  destruct (Co _ _ T0) as (q & c1 & E & Tk1 & S1). injection E as <-. destruct (Co _ _ T1) as (q & c2 & E & Tk2 & S2). injection E as <-. exists c1, c2. auto.
Qed.

(** IV432. *)
Theorem post_then_get : exists B t, Whole NW.o_calls [q_post; q_get] [] B t /\ t_rcv _ t = t_post ++ t_get /\
  Back [q_post; q_get] t 0 0 /\ Back [q_post; q_get] t 1 1 /\ exists c1 c2, Takes unit t 0 c1 /\ Same q_post c1 /\ Takes unit t 1 c2 /\ Same q_get c2.
Proof.
  destruct front_get as (f & F). destruct NW.run as (e & T & R & G).
  destruct (whole q_get h_get f 5 t_get NW.o_calls NW.o_kept e ltac:(repeat split; try discriminate; vm_compute; reflexivity) F) as (s & _ & Gn & _ & W); try assumption.
  - intros b1 E1. vm_compute in E1. injection E1 as <-. eexists. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
  - unfold NgxHF.Short. vm_compute. discriminate.
  - eexists _, _. split; [exact W|]. split; [reflexivity|]. exact (both_back _ _ _ _ NW.o_ok W Gn).
Qed.

(** IV439.  Equal requests, equal messages, equal octets; two origins. *)
Theorem post_twice : exists B t x, Whole calls2 [q_post; q_post] [] B t /\ b_log (x_back (t_mid _ t)) = [x; x] /\ t_rcv _ t = text x ++ text x /\
  (forall m, Back [q_post; q_post] t 0 m <-> m = 0) /\ (forall m, Back [q_post; q_post] t 1 m <-> m = 1) /\
  exists c1 c2, Takes unit t 0 c1 /\ Same q_post c1 /\ Takes unit t 1 c2 /\ Same q_post c2.
Proof.
  destruct front_post as (f & F). destruct run2 as (e & T & R & G).
  destruct (whole q_post h_post f 9 t_post calls2 kept2 e ltac:(repeat split; try discriminate; vm_compute; reflexivity) F) as (s & _ & Gn & El & W); try assumption.
  - intros b1 E1. vm_compute in E1. injection E1 as <-. eexists. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
  - unfold NgxHF.Short. vm_compute. discriminate.
  - destruct (both_back _ _ _ _ ok2 W Gn) as (T0 & T1 & X). eexists _, _, (phi0, h_post). split; [exact W|]. split; [exact El|]. split; [reflexivity|].
    split; [intros m; split; [intros Tm; exact (origin_unique _ _ _ _ _ _ Tm T0)|intros ->; exact T0]|]. split; [intros m; split; [intros Tm; exact (origin_unique _ _ _ _ _ _ Tm T1)|intros ->; exact T1]|exact X].
Qed.
