(** * IV1081, HAProxy's half (file DeltaMixWitHap): responses under way and a
      refusal, behind a chunked request

    A run of [DeltaMixHap.fxstep], step by step, with the stage functions
    [DeltaAnyStage.CM] ([mix_ways]):

    - [x1], [f1]: the client's chunked request is read and sent, whole;
    - [f2]: a front part of the response has come, 64 octets of 67, and
      HAProxy has passed on its head and two octets of its content;
    - [f3]: the rest has come and was passed on; the stream ended, and both
      connections are kept.  The client wrote a second request, by length,
      and it was sent on the same server connection;
    - [f4]: its response was passed on too, and the client wrote a third
      request, which HAProxy's parser refuses: a blank before a colon.
      HAProxy answered it itself;
    - [g1], [g2], another way from [f3]: a part of the second response has
      come and was passed on; the client's side ends there ([FStop]), and
      then the rest comes from the server and is read by nobody ([FAfter]).

    Every state is in [In_dom].  Runs of function models: no octet was sent
    to a real program.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HapReqLine HapHeaders HapReq.
From FvHttp Require HapResp HapFwd PCHapStage.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapCandFns IVHapCand HapNext HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy HapFacts.
From IVDelta Require Import DeltaChunkOut DeltaChunkHead DeltaChunkRead DeltaAnyStage DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqJoint DeltaSeqTab.
From IVDelta Require DeltaPendWit DeltaChunkWit DeltaChunkWitNgx.
From DMHaproxy Require HapNormal.
From IVLife Require Import RplyPart.
From DMJoint Require HapCorr.
From IVDelta Require DeltaAnyWit.
From IVDelta Require Import DeltaMixHap DeltaSeqWitHap.
From DMNginx Require NgxNormal.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation b := String.list_byte_of_string (only parsing).
Local Abbreviation QM := (quiet_stages unit IVHF.HapHFWitness.top CM).
Local Abbreviation Fx := (fx unit).
Local Abbreviation FStep := (fxstep unit QM IVLife.HapServerWit.kf 1024).
Local Abbreviation Dom := (In_dom unit).
Local Abbreviation crlf := DeltaPendWit.crlf.
Local Abbreviation p_one := DeltaPendWit.p_one.
Local Abbreviation e_now := DeltaPendWit.e_now.
Local Abbreviation bad := DeltaAnyWit.bad.
Local Abbreviation r400 := DeltaAnyWit.r400.

Inductive FGoes (f : Fx) : Fx -> Prop := Fg0 : FGoes f f | FgS g h : FGoes f g -> FStep g h -> Dom (fx_x unit h) -> FGoes f h.
Lemma fgoes_app f g h : FGoes f g -> FGoes g h -> FGoes f h. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma goes_f x y : Goes x y -> FGoes (FX unit x TNone) (FX unit y TNone).
Proof. induction 1 as [|y z _ IH S D]; [apply Fg0|]. eapply FgS; [exact IH|apply FBase; exact S|exact D]. Qed.

(** ** The head of the response, as HAProxy reads it *)
Definition the_head : ohead := Oh (b "HTTP/1.1") 200 (b "OK") [(b "Content-Length", b "5")] 62 (BLen 5) false.
Lemma head_sendable : Sendable the_head.
Proof.
  exists 5. split; [reflexivity|]. intros x Lx. split; try reflexivity; [split; [split; apply Nat.leb_le; vm_compute; reflexivity|discriminate]|]. exists [], (b "Content-Length"), 5, []. repeat split; try (vm_compute; reflexivity). right. symmetry. exact Lx.
Qed.
Definition a_front : bytes := Eval vm_compute in firstn 64 a_one.
Definition a_rest : bytes := Eval vm_compute in skipn 64 a_one.
Definition d_front : bytes := Eval vm_compute in firstn 40 d_one.

Ltac fgo F t := let F' := fresh in eassert (F' : FGoes _ _) by (eapply FgS; [exact F|t|cbn [fx_x]; dom_]); clear F; rename F' into F;
  match type of F with FGoes ?a ?s => let s1 := eval vm_compute in s in let E := fresh in assert (E : s = s1) by (vm_compute; reflexivity); let F2 := fresh in pose proof (eq_ind s (FGoes a) F s1 E) as F2; clear F E; rename F2 into F; cbv beta in F end.
Ltac ready_ := split; [reflexivity|eexists; split; [reflexivity|split; [discriminate|reflexivity]]|reflexivity|repeat split|eexists; split; [reflexivity|split; reflexivity]].
Ltac fits_ := split; [apply Nat.leb_le; vm_compute; reflexivity|apply Nat.leb_le; vm_compute; reflexivity].
Ltac fmore F k0 := fgo F ltac:(eapply (FMore _ _ _ _ _ _ k0); [reflexivity|reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity|fits_]).
Ltac fdone F := fgo F ltac:(eapply FDone; [reflexivity|reflexivity|reflexivity]).

(** ** The run *)
Record Mix_shows (f : Fx) (had inp sent out : bytes) (t : list bytes) (nr nw : nat) : Prop := mkMixShows {
  mh_had : c_had (h_c (hx_b unit (fx_x unit f))) = had; mh_in : p_in (h_p (hx_b unit (fx_x unit f))) = inp; mh_sent : b_sent (p_back (h_p (hx_b unit (fx_x unit f)))) = sent;
  mh_out : fx_out unit f = out; mh_t : hx_t unit (fx_x unit f) = t; mh_rd : length (g_rd (h_log (hx_b unit (fx_x unit f)))) = nr; mh_wr : length (g_wr (h_log (hx_b unit (fx_x unit f)))) = nw }.
Theorem mix_ways : exists x1 f2 f3 f4, Goes start_ x1 /\ Mix_shows (FX unit x1 TNone) (p_one ++ e_now) [] u_one [] [u_one] 0 0 /\
  FGoes (FX unit x1 TNone) f2 /\ Mix_shows f2 (p_one ++ e_now) a_front u_one d_front [u_one] 0 0 /\ (exists n, fx_tail unit f2 = TNow n /\ n_t n = d_front /\ p_out (h_p (hx_b unit (fx_x unit f2))) = [] /\ n_k n = 2 /\ n_up n = false /\ n_rd n = 0 /\ n_no n = 0 /\ n_at n = 0 /\ oh_len (n_h n) = 62 /\ n_for n = 0) /\
  FGoes f2 f3 /\ Mix_shows f3 ((p_one ++ e_now) ++ p_two) a_one (u_one ++ u_two) d_one [u_one; u_two] 1 1 /\ fx_tail unit f3 = TNone /\
  FGoes f3 f4 /\ Mix_shows f4 (((p_one ++ e_now) ++ p_two) ++ bad) (a_one ++ a_one) (u_one ++ u_two) ((d_one ++ d_one) ++ r400) [u_one; u_two] 2 2 /\ fx_tail unit f4 = TOwn 2 r400 /\ p_out (h_p (hx_b unit (fx_x unit f4))) = d_one ++ d_one /\
  length (b_log (p_back (h_p (hx_b unit (fx_x unit f4))))) = 2 /\
  exists g1 g2 n, FGoes f3 g1 /\ Mix_shows g1 ((p_one ++ e_now) ++ p_two) (a_one ++ a_front) (u_one ++ u_two) (d_one ++ d_front) [u_one; u_two] 1 1 /\
    fx_tail unit g1 = TNow n /\ (n_t n = d_front /\ n_up n = false /\ n_rd n = 1 /\ n_no n = 1 /\ n_for n = 1) /\ p_out (h_p (hx_b unit (fx_x unit g1))) = d_one /\ p_fend (h_p (hx_b unit (fx_x unit g1))) = false /\
    FGoes g1 g2 /\ Mix_shows g2 ((p_one ++ e_now) ++ p_two) (a_one ++ a_one) (u_one ++ u_two) (d_one ++ d_front) [u_one; u_two] 1 1 /\
    fx_tail unit g2 = TNow (stopped n) /\ p_out (h_p (hx_b unit (fx_x unit g2))) = d_one /\ p_fend (h_p (hx_b unit (fx_x unit g2))) = true /\
    g_for (h_log (hx_b unit (fx_x unit g2))) = [0; 1] /\ map wv_src (g_wr (h_log (hx_b unit (fx_x unit g2)))) = [Some 0] /\ b_put (p_back (h_p (hx_b unit (fx_x unit g2)))) = u_one ++ u_two.
Proof.
  pose proof (Go0 start_) as R. norm_ R.
  feed_ R ltac:(apply XEnter; reflexivity).
  headF R (length DeltaPendWit.p_head) MSize W.fl_c DeltaPendWit.q_chunked.
  bodyF R ltac:(eapply HapBody.br_app; [DeltaPendWit.size_ 3%Z 5%N|eapply HapBody.br_app; [DeltaPendWit.data_ 5|DeltaPendWit.crlf_]]).
  feed_ R ltac:(eapply XLeave; discriminate).
  go R ltac:(eapply (XStream _ _ _ _ _ _ _ 0 true); [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|intros k X; discriminate X|reflexivity|vm_compute; reflexivity|vm_compute; reflexivity]).
  go R ltac:(eapply XChk; [eapply HTake with (ph := phi0); [reflexivity|reflexivity|eapply BAttach; reflexivity]|reflexivity|reflexivity|reflexivity]).
  go R ltac:(eapply (XHead0 _ _ _ _ _ _ _ u_head []); [writes_|reflexivity|vm_compute; reflexivity|discriminate]).
  piece R (C_size (b "5") 5 ltac:(discriminate) ltac:(vm_compute; repeat constructor) eq_refl ltac:(lia)).
  piece R (C_oct (b "hello") 5 ltac:(discriminate) ltac:(vm_compute; lia)).
  piece R C_cr.
  sends R (firstn 76 u_part).
  feed_ R ltac:(apply (XRecv unit QM (no_undo unit) 1024 _ e_now); [left; reflexivity|reflexivity|discriminate|vm_compute; lia]).
  feed_ R ltac:(apply XEnter; reflexivity).
  bodyF R ltac:(DeltaPendWit.size_ 3%Z 0%N).
  feed_ R ltac:(apply (HapDemux.XTlr unit QM (no_undo unit) 1024 _ _ 2 []); [reflexivity|discriminate|vm_compute; split; reflexivity]).
  feed_ R ltac:(apply HapDemux.XDone; reflexivity). feed_ R ltac:(eapply XLeave; discriminate).
  piece R C_zero.
  go R ltac:(eapply (XLast _ _ _ _ _ _ _ _ _ _ _ _ _ _ false); [writes_|exact C_over|given_]).
  sends R (skipn 76 u_one).
  match type of R with Goes _ ?s => exists s end.
  (* a part of the answer comes, and is passed on *)
  match type of R with Goes _ ?s => pose proof (Fg0 (FX unit s TNone)) as F end.
  fgo F ltac:(apply FBase; eapply XBase; [eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a_front)|reflexivity]).
  fgo F ltac:(apply (FOpen _ _ _ _ _ 0 (b "POST") the_head); [ready_|vm_compute; reflexivity|exact head_sendable]).
  fmore F 2.
  match type of F with FGoes _ ?s => pose proof (Fg0 s) as F2; exists s end.
  (* the rest *)
  fgo F2 ltac:(apply FUnder; [reflexivity|eapply XBase; [eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a_rest)|reflexivity]|ready_|split; reflexivity]).
  fmore F2 5. fdone F2.
  match type of F2 with FGoes _ (FX _ ?s _) => pose proof (Go0 s) as S end.
  base S ltac:(eapply HBack with (v := EDetach (Rsp true true)); [eapply BDetach; reflexivity|intros []|split; intros _; vm_compute; reflexivity]).
  base S ltac:(eapply HDone). base S ltac:(eapply HFree with (a := 0); discriminate).
  (* the second request on the client connection *)
  match type of S with Goes _ (HX _ (H (Client (LOut, ?w0) _ _ _ _) _ _) _ _) => set (w := w0) in S end.
  assert (N : Next 1024 (HN.c_of w) p_two false (h1s_new HN.junk (H1c p_two HapNext.CIdle false false None))).
  { eapply NextNew; [reflexivity| | | | | |]; [|reflexivity|reflexivity|reflexivity|discriminate|intros (z & E); discriminate E].
    match goal with |- Idle _ ?c _ _ _ => change c with (H1c [] HapNext.CIdle false false None) end.
    exact (IdleRecv 1024 _ [] _ p_two (Idle0 1024 (H1c [] HapNext.CIdle false false None)) eq_refl eq_refl ltac:(discriminate) ltac:(apply Nat.leb_le; vm_compute; reflexivity)). }
  base S ltac:(eapply (HReuse _ _ _ _ _ _ _ _ _ _ _ (HN.c_of w) p_two false _ (set_buf unit (dst0 unit QM) p_two)); [reflexivity|reflexivity|discriminate| |exact N| |apply Nat.leb_le; vm_compute; reflexivity];
    (constructor; [reflexivity|reflexivity|reflexivity|]; eexists; split; [reflexivity|]; split; [repeat split|split; reflexivity])).
  clear N; subst w. norm_ R.
  feed_ S ltac:(apply XEnter; reflexivity).
  headF S (length p_two) MDone (all_bits p_two) q_two.
  base S ltac:(eapply (HStream _ _ _ _ _ _ _ 0 true); [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|right; reflexivity]).
  feed_ S ltac:(apply HapDemux.XDone; reflexivity). feed_ S ltac:(eapply XLeave; discriminate).
  go S ltac:(eapply XLen; [eapply HTake with (ph := phi0); [reflexivity|reflexivity|eapply BAttach; reflexivity]|reflexivity|reflexivity|reflexivity]).
  put S ltac:(eapply SReq; [reflexivity|vm_compute; reflexivity]). put S ltac:(eapply SHdr; [reflexivity|vm_compute; reflexivity]).
  put S ltac:(eapply SMode; reflexivity). put S ltac:(eapply SConn; reflexivity). put S ltac:(eapply SEnd; reflexivity).
  sends S u_two.
  pose proof (fgoes_app _ _ _ F2 (goes_f _ _ S)) as F3. clear S F2.
  match type of F3 with FGoes _ ?s => pose proof (Fg0 s) as F4; pose proof (Fg0 s) as T1; exists s end.
  (* its answer *)
  fgo F4 ltac:(apply FBase; eapply XBase; [eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a_one)|reflexivity]).
  fgo F4 ltac:(apply (FOpen _ _ _ _ _ 0 (b "GET") the_head); [ready_|vm_compute; reflexivity|exact head_sendable]).
  fmore F4 5. fdone F4.
  match type of F4 with FGoes _ (FX _ ?s _) => pose proof (Go0 s) as S end.
  base S ltac:(eapply HBack with (v := EDetach (Rsp true true)); [eapply BDetach; reflexivity|intros []|split; intros _; vm_compute; reflexivity]).
  base S ltac:(eapply HDone). base S ltac:(eapply HFree with (a := 0); discriminate).
  match type of S with Goes _ (HX _ (H (Client (LOut, ?w0) _ _ _ _) _ _) _ _) => set (w := w0) in S end.
  assert (N : Next 1024 (HN.c_of w) bad false (h1s_new HN.junk (H1c bad HapNext.CIdle false false None))).
  { eapply NextNew; [reflexivity| | | | | |]; [|reflexivity|reflexivity|reflexivity|discriminate|intros (z & E); discriminate E].
    match goal with |- Idle _ ?c _ _ _ => change c with (H1c [] HapNext.CIdle false false None) end.
    exact (IdleRecv 1024 _ [] _ bad (Idle0 1024 (H1c [] HapNext.CIdle false false None)) eq_refl eq_refl ltac:(discriminate) ltac:(apply Nat.leb_le; vm_compute; reflexivity)). }
  base S ltac:(eapply (HReuse _ _ _ _ _ _ _ _ _ _ _ (HN.c_of w) bad false _ (set_buf unit (dst0 unit QM) bad)); [reflexivity|reflexivity|discriminate| |exact N| |apply Nat.leb_le; vm_compute; reflexivity];
    (constructor; [reflexivity|reflexivity|reflexivity|]; eexists; split; [reflexivity|]; split; [repeat split|split; reflexivity])).
  clear N; subst w. norm_ R.
  feed_ S ltac:(apply XEnter; reflexivity).
  feed_ S ltac:(eapply (XHeadErr unit QM (no_undo unit) 1024 _ 0 0 0 20); [reflexivity|discriminate|split; [change (IVHapCand.cand_head bad (HrErr 0 20)); unfold IVHapCand.cand_head; rewrite DeltaAnyWit.bad_refused; exact Logic.I|exact Logic.I]]).
  pose proof (fgoes_app _ _ _ F4 (goes_f _ _ S)) as F5. clear S F4.
  fgo F5 ltac:(eapply (FRefuse _ _ _ _ _ _ r400); [split; [reflexivity|split; [reflexivity|split; [reflexivity|left; do 2 eexists; reflexivity]]]|discriminate|eapply XBase; [eapply HEnd|reflexivity]|reflexivity]).
  (* the other way from [f3]: the client's side ends in the second answer *)
  fgo T1 ltac:(apply FBase; eapply XBase; [eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a_front)|reflexivity]).
  fgo T1 ltac:(apply (FOpen _ _ _ _ _ 0 (b "GET") the_head); [ready_|vm_compute; reflexivity|exact head_sendable]).
  fmore T1 2.
  match type of T1 with FGoes _ ?s => pose proof (Fg0 s) as T2 end.
  fgo T2 ltac:(eapply FStop; [reflexivity|eapply XBase; [eapply HEnd|reflexivity]|reflexivity]).
  fgo T2 ltac:(eapply FAfter; [reflexivity|eapply XBase; [eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a_rest)|reflexivity]]).
  match type of F5 with FGoes _ ?s => exists s end.
  do 13 (split; [first [assumption|split; vm_compute; reflexivity|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; repeat split]]|]).
  match type of T1 with FGoes _ (FX ?u ?x (TNow ?n)) => exists (FX u x (TNow n)) end. match type of T2 with FGoes _ ?s => exists s end. eexists.
  split; [exact T1|]. split; [split; vm_compute; reflexivity|]. split; [reflexivity|]. split; [vm_compute; repeat split|]. do 2 (split; [vm_compute; reflexivity|]). split; [exact T2|]. split; [split; vm_compute; reflexivity|]. repeat split; vm_compute; reflexivity.
Qed.
