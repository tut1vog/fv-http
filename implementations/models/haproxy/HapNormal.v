(** * DELTA08: HAProxy passes one request and one response on, by itself

    The client sends one GET; HAProxy reads it, takes the server connection,
    writes the request there, reads a response from the octets that come
    ([wback]), writes it to the client, and keeps both connections.

    The stage that reads the head is the one that was compared with the
    reference parser ([IVHapCand]).  No model of a server, of nginx, or of
    IV's composition is used.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HapReqLine HapHeaders HapReq.
From FvHttp Require HapResp HapFwd PCHapStage.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapCandFns IVHapCand HapNext HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy HapFacts.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation b := String.list_byte_of_string (only parsing).

(** ** The stage *)
(** The bits 4, 5 and 6 of a section: the version, and Connection. *)
Definition conn_bits (x : bytes) : N :=
  match hap_reqline x with
  | QDone (m, u, v) x1 => match hap_headers false ix0 x1 with
      | HapHeaders.HDone s _ _ => ((if ver11 v then 16 else 0) + (if ix_clo s || ix_te s && negb (ver11 v) then 32 else 0) + (if ix_kal s then 64 else 0))%N
      | _ => 0%N end
  | _ => 0%N
  end.
Definition full_head (x : octs) (r : headret) : Prop := match r with
  | HrDone n st fl len l hs => fl = N.lor (N.land fl 3) (conn_bits x) /\ cand_head x (HrDone n st (N.land fl 3) len l hs) | _ => cand_head x r end.
Definition stg : istages unit := IStages unit (ISave unit 0 0 tt)
  (fun _ x r => match r with
     | InWait _ s y => cand_head x (HrWait 0 (length x)) /\ y = x /\ s = ISave unit 0 (length x) tt
     | InErr _ k n => cand_head x (HrErr k n)
     | InDone _ n st fl len l hs y => full_head x (HrDone n st fl len l hs) /\ y = x end)
  (fun _ x r y => full_head x r /\ y = x) cand_tlr (fun _ _ => True).
Definition kfw (_ : unit) : N := INIT_FL.

Definition crlf : bytes := [CR; LF].
Definition whost : field := (b "Host", b "a").
Definition wreq : bytes := Eval vm_compute in b "GET / HTTP/1.1" ++ crlf ++ b "Host: a" ++ crlf ++ crlf.
Definition wup : bytes := Eval vm_compute in b "GET / HTTP/1.1" ++ crlf ++ b "host: a" ++ crlf ++ crlf.
Definition wdown : bytes := Eval vm_compute in b "HTTP/1.1 200 OK" ++ crlf ++ b "content-length: 5" ++ crlf ++ crlf ++ b "hello".
Definition wback : bytes := Eval vm_compute in b "HTTP/1.1 200 OK" ++ crlf ++ b "Content-Length: 5" ++ crlf ++ crlf ++ b "hello".
Local Abbreviation Run := (hrun unit stg kfw 1024).
Local Ltac go R t := let R' := fresh in eassert (R' : Run _) by (eapply HRS; [exact R|t]); clear R; rename R' into R;
  match type of R with Run ?s => let s1 := eval vm_compute in s in let E := fresh in assert (E : s = s1) by (vm_compute; reflexivity); let R2 := fresh in pose proof (eq_ind s (fun x => Run x) R s1 E) as R2; clear R E; rename R2 into R; cbv beta in R end.
(** The writer's next step. *)
Definition wresp : resp := Resp (b "HTTP/1.1") 200 [(b "Content-Length", b "5")] (b "hello") [] false.
Lemma wresp_ok : out_ok wresp.
Proof. split; try reflexivity; [split; [split; apply Nat.leb_le; vm_compute; reflexivity|discriminate]|]. exists [], (b "Content-Length"), 5, []. repeat split; try (vm_compute; reflexivity). right. reflexivity. Qed.
Local Ltac put R t := go R ltac:(eapply HBack; [eapply BPut; [reflexivity|reflexivity|discriminate|cbn [s_p s_h s_c hx_eom]; t]|intros []|exact Logic.I]).
(** What the connection's structure is when a request is done and answered. *)
Definition c_of (w : dst unit) : h1c :=
  H1c (d_buf unit w) HapNext.CRunning (d_eos unit w) false (Some (H1s (H1m (d_st unit w) (d_next unit w) (d_flags unit w) (d_curr unit w) (d_body unit w) 0 (-2)%Z 0) true true false true false
    (d_line unit w, d_hdrs unit w, d_data unit w, d_tlrs unit w))).
Definition wnext : bytes := Eval vm_compute in b "GET /".
Definition junk : h1m := H1m MTlr 9 9 9 9 9 9 9.

Theorem hap_normal : exists s, hrun unit stg kfw 1024 s /\ c_had (h_c s) = wreq ++ wnext /\ h_sent unit s = wup /\ p_in (h_p s) = wback /\ h_out unit s = wdown /\
  p_fend (h_p s) = false /\ b_ph (p_back (h_p s)) = CIdle /\ p_heap (h_p s) 0 = None /\ let says := hap_says unit s in
  says (Begins (cq 0) 0) /\ says (Ends (cq 0) (length wreq)) /\ says (MadeFrom (uq 0) (cq 0)) /\ says (Begins (uq 0) 0) /\ says (Ends (uq 0) (length wup)) /\ says (GoesOn (Up 0) 0) /\
  says (Answers (us 0) (uq 0)) /\ says (IsKind (us 0) Final) /\ says (Ends (us 0) (length wback)) /\
  says (MadeFrom (cs 0) (us 0)) /\ says (Answers (cs 0) (cq 0)) /\ says (IsKind (cs 0) Final) /\ says (Ends (cs 0) (length wdown)) /\ says (GoesOn Down 0) /\ says (Begins (cq 1) (length wreq)).
Proof.
  assert (R : Run (start unit stg wreq)) by (apply HR0; eexists; reflexivity).
  go R ltac:(eapply HFeed; [apply XEnter; reflexivity|left; reflexivity]).
  go R ltac:(eapply HFeed; [eapply (XHead unit stg (no_undo unit) 1024 _ 0 0 (length wreq) MDone 16%N 0%N (HLine (b "GET") (b "/") (b "HTTP/1.1")) [whost]); [reflexivity|discriminate|split; [split; [vm_compute; reflexivity|vm_compute; repeat split; reflexivity]|reflexivity]]|left; reflexivity]).
  go R ltac:(eapply (HStream _ _ _ _ _ _ _ 0 true); [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|right; reflexivity]).
  go R ltac:(eapply HFeed; [eapply XDone; reflexivity|right; reflexivity]).
  go R ltac:(eapply HFeed; [eapply XLeave; discriminate|right; reflexivity]).
  go R ltac:(eapply HTake with (ph := phi0); [reflexivity|reflexivity|eapply BAttach; reflexivity]).
  put R ltac:(eapply SReq; [reflexivity|vm_compute; reflexivity]). put R ltac:(eapply SHdr; [reflexivity|vm_compute; reflexivity]).
  put R ltac:(eapply SMode; reflexivity). put R ltac:(eapply SConn; reflexivity). put R ltac:(eapply SEnd; reflexivity).
  go R ltac:(eapply HBack; [eapply (BSent _ _ []); [rewrite app_nil_r; reflexivity|discriminate|reflexivity|discriminate]|intros []|exact Logic.I]).
  go R ltac:(eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wback)).
  go R ltac:(eapply HFinal with (t := wback) (rest := []) (q11 := true) (r := wresp); [reflexivity|reflexivity|discriminate|rewrite app_nil_r; reflexivity|discriminate|split; [vm_compute; reflexivity|split; [do 3 eexists; vm_compute; reflexivity|apply Nat.leb_le; vm_compute; reflexivity]]|vm_compute; reflexivity]).
  go R ltac:(eapply HPut; [reflexivity|reflexivity|reflexivity|exact wresp_ok]).
  go R ltac:(eapply HBack with (v := EDetach (Rsp true true)); [eapply BDetach; reflexivity|intros []|split; intros _; vm_compute; reflexivity]).
  go R ltac:(eapply HDone).
  go R ltac:(eapply HFree with (a := 0); discriminate).
  match type of R with Run (H (Client (LOut, ?w0) _ _ _ _) _ _) => set (w := w0) in R end.
  assert (N : Next 1024 (c_of w) wnext false (h1s_new junk (H1c wnext HapNext.CIdle false false None))).
  { eapply NextNew; [reflexivity| | | | | |]; [|reflexivity|reflexivity|reflexivity|discriminate|intros (z & E); discriminate E].
    match goal with |- Idle _ ?c _ _ _ => change c with (H1c [] HapNext.CIdle false false None) end.
    exact (IdleRecv 1024 _ [] _ wnext (Idle0 1024 (H1c [] HapNext.CIdle false false None)) eq_refl eq_refl ltac:(discriminate) ltac:(apply Nat.leb_le; vm_compute; reflexivity)). }
  eexists. split.
  { eapply HRS; [exact R|]. eapply (HReuse _ _ _ _ _ _ _ _ _ _ _ (c_of w) wnext false _ (set_buf unit (dst0 unit stg) wnext)); [reflexivity|reflexivity|discriminate| |exact N| |apply Nat.leb_le; vm_compute; reflexivity].
    - constructor; [reflexivity|reflexivity|reflexivity|]. eexists. split; [reflexivity|]. split; [repeat split|split; reflexivity].
    - constructor; [reflexivity|reflexivity|reflexivity|]. eexists. split; [reflexivity|]. split; [repeat split|split; reflexivity]. }
  do 7 (split; [vm_compute; reflexivity|]). cbv zeta. match goal with |- hap_says _ ?s _ /\ _ => set (e := s) end.
  assert (Er : nth_error (g_rd (h_log e)) 0 = Some (RdEv 0 true (0, length wback))) by (vm_compute; reflexivity). assert (Ew : nth_error (g_wr (h_log e)) 0 = Some (WrEv 0 true (0, length wdown) (Some 0))) by (vm_compute; reflexivity).
  assert (Eg : In (0, length wup) (g_whole (h_log e))) by (left; vm_compute; reflexivity).
  repeat match goal with |- _ /\ _ => split end.
  - apply HsReq. reflexivity.
  - apply HsReqEnd. left. vm_compute. reflexivity.
  - apply HsFor. reflexivity.
  - apply HsPut. reflexivity.
  - exact (HsPutEnd _ _ _ _ Eg).
  - exact (HsUpKept _ _ _ _ Eg).
  - exact (HsRdFor _ _ _ _ Er).
  - exact (HsRdKind _ _ _ _ Er).
  - exact (HsRdEnd _ _ _ _ Er).
  - exact (HsWrFrom _ _ _ _ _ Ew eq_refl).
  - exact (HsWrFor _ _ _ _ Ew).
  - exact (HsWrKind _ _ _ _ Ew).
  - exact (HsWrEnd _ _ _ _ Ew).
  - apply HsKept. vm_compute. apply le_n.
  - apply HsReq. vm_compute. reflexivity.
Qed.
