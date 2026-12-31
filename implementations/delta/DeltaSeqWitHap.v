(** * IV1071, HAProxy's half (file DeltaSeqWitHap): two requests on one server
      connection, the first in chunks

    A run of [DeltaSeqHap.hxstep], step by step, with the stage functions
    [DeltaAnyStage.CM] ([two_ways]):

    - [x1]: the client has written a part of a chunked request;
      HAProxy has made the stream, taken the connection, and sent the header
      section and a part of the chunk;
    - [x2]: the client writes the last chunk, and HAProxy sends the
      end of the message;
    - [x3], [x4]: the response is read and passed on, the stream ends, and
      both connections are kept.  The client writes a second request, by
      length; it is given the same server connection, sent, and answered as well;
    - [y1], [y2]: instead of [x2], the stream ends with the message not at
      its end.  The octets that wait are still sent, then the direction is
      closed.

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
From DMNginx Require NgxNormal.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module W := DeltaChunkWit.
Module HN := DMHaproxy.HapNormal.
Local Abbreviation b := String.list_byte_of_string (only parsing).
Local Abbreviation QM := (quiet_stages unit IVHF.HapHFWitness.top CM).
Local Abbreviation Hx := (hx unit).
Local Abbreviation Step := (hxstep unit QM IVLife.HapServerWit.kf 1024).
Local Abbreviation Dom := (In_dom unit).

(** ** Runs, each state in the domain *)
Inductive Goes (x : Hx) : Hx -> Prop := Go0 : Goes x x | GoS y z : Goes x y -> Step y z -> Dom z -> Goes x z.
Lemma goes_app x y z : Goes x y -> Goes y z -> Goes x z. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.

(** ** The octets *)
Local Abbreviation crlf := DeltaPendWit.crlf.
Local Abbreviation p_one := DeltaPendWit.p_one.
Local Abbreviation e_now := DeltaPendWit.e_now.
(** The second request, and what HAProxy writes for it. *)
Definition q_two : request := mkRequest (b "GET") (b "/") (1, 1) [(b "Host", b "a.example")] [] [].
Definition p_two : bytes := Eval vm_compute in b "GET / HTTP/1.1" ++ crlf ++ b "Host: a.example" ++ crlf ++ crlf.
Definition u_two : bytes := Eval vm_compute in b "GET / HTTP/1.1" ++ crlf ++ b "host: a.example" ++ crlf ++ crlf.
(** What HAProxy writes for the first: the header section, then this. *)
Definition u_head : bytes := Eval vm_compute in DeltaChunkWitNgx.hello_head.
Definition u_part : bytes := Eval vm_compute in u_head ++ W.o_part.
Definition u_one : bytes := Eval vm_compute in DeltaChunkWitNgx.hello_text.
(** The response: the same octets for both requests. *)
Definition a_one : bytes := DMNginx.NgxNormal.wtext.
Definition d_one : bytes := HN.wdown.

Definition start_ : Hx := HX unit (start unit QM p_one) None [].
Ltac fit_ := let l := fresh in let E := fresh in intros l E; vm_compute in E; first [discriminate E|injection E as <-; split; [|split]; vm_compute; reflexivity].
Ltac dom_ := split; [split; [intros _; fit_|first [intros X; vm_compute in X; discriminate X|intros _ X; exfalso; apply X; vm_compute; reflexivity|intros _ _; vm_compute; discriminate]]|vm_compute; discriminate].
Ltac go R t := let R' := fresh in eassert (R' : Goes _ _) by (eapply GoS; [exact R|t|dom_]); clear R; rename R' into R;
  match type of R with Goes ?a ?s => let s1 := eval vm_compute in s in let E := fresh in assert (E : s = s1) by (vm_compute; reflexivity); let R2 := fresh in pose proof (eq_ind s (Goes a) R s1 E) as R2; clear R E; rename R2 into R; cbv beta in R end.
Ltac base R t := go R ltac:(eapply XBase; [t|reflexivity]).
Ltac feed_ R t := base R ltac:(eapply HFeed; [t|first [left; reflexivity|right; reflexivity]]).
Ltac headF R n0 st fl q := feed_ R ltac:(eapply (HapDemux.XHead unit QM (no_undo unit) 1024 _ 0 0 n0 st fl 0%N (HLine (req_method q) (req_target q) (b "HTTP/1.1")) (req_fields q)); [reflexivity|discriminate|split; [split; [split; [vm_compute; reflexivity|vm_compute; repeat split; reflexivity]|reflexivity]|exact Logic.I]]).
Ltac bodyF R tac := let S := fresh in let Q := fresh in
  match type of R with Goes _ (HX _ (H (Client (LLoop ?t, ?w) _ _ _ _) _ _) _ _) =>
    eassert (Q : BodyRun (whole unit QM tt) (d_view unit w t) _ _) by tac;
    pose proof (W.body_callM w t _ _ Q eq_refl ltac:(first [left; apply HapBody.wait_empty; [reflexivity|reflexivity|left; reflexivity]|right; right; left; reflexivity]) ltac:(left; vm_compute; discriminate)) as S;
    apply (HapDemux.XBody unit QM (no_undo unit) 1024 w t) in S; [|left; reflexivity]; feed_ R ltac:(exact S); clear S Q end.

Ltac writes_ := split; [exists 0; split; reflexivity|reflexivity|reflexivity|reflexivity|discriminate|reflexivity|reflexivity].
Ltac given_ := split; [first [exists []; reflexivity|eexists; reflexivity]|split; [exists []; reflexivity|split; [intros [X|X]; first [discriminate X|split; reflexivity]|intros X; first [discriminate X|reflexivity]]]].
Ltac piece R t := go R ltac:(eapply XBody; [writes_|exact t|given_|discriminate]).
Ltac sends R x0 := base R ltac:(eapply HBack; [eapply (BSent _ x0); [reflexivity|discriminate|reflexivity|discriminate]|intros []|exact Logic.I]).
Ltac put R t := base R ltac:(eapply HBack; [eapply BPut; [reflexivity|reflexivity|discriminate|cbn [s_p s_h s_c hx_eom]; t]|intros []|exact Logic.I]).

Ltac norm_ R := match type of R with Goes ?a ?s => let s1 := eval vm_compute in s in change (Goes a s1) in R end.

(** ** The run, and its two ways *)
(** What a state shows: read from the client and from nginx, put, sent, to
    the client, the texts of the requests that are decided, and if no more
    octet can be sent. *)
Record Shows (x : Hx) (had inp pt sent out : bytes) (t : list bytes) (d : bool) : Prop := mkShows {
  sh_had : c_had (h_c (hx_b unit x)) = had; sh_in : p_in (h_p (hx_b unit x)) = inp; sh_put : b_put (p_back (h_p (hx_b unit x))) = pt; sh_sent : b_sent (p_back (h_p (hx_b unit x))) = sent;
  sh_out : h_out unit (hx_b unit x) = out; sh_t : hx_t unit x = t; sh_dead : dead (p_back (h_p (hx_b unit x))) = d }.
Definition on_way : bytes := Eval vm_compute in firstn 76 u_part.
Definition first_steps (x : Hx) : Prop := Goes start_ x /\ Shows x p_one [] u_part on_way [] [] false /\ b_cur (p_back (h_p (hx_b unit x))) <> None.
(** How the client's requests were read: one that another followed, and the
    present one, which is whole; and where the two end. *)
Definition two_read (x : Hx) : Prop := let c := h_c (hx_b unit x) in
  c_n c = 1 /\ d_st unit (snd (c_at c)) = MDone /\ map snd (c_upto c) = [List.length (p_one ++ e_now); List.length ((p_one ++ e_now) ++ p_two)] /\ d_data unit (snd (c_at c)) = [].
Theorem two_ways : exists x1 x2 x3 x4 y1 y2, first_steps x1 /\
  (* it goes on: the first request whole, then its answer, and a second one *)
  Goes x1 x2 /\ Shows x2 (p_one ++ e_now) [] u_one u_one [] [u_one] false /\
  Goes x2 x3 /\ Shows x3 ((p_one ++ e_now) ++ p_two) a_one (u_one ++ u_two) (u_one ++ u_two) d_one [u_one; u_two] false /\
  Goes x3 x4 /\ Shows x4 ((p_one ++ e_now) ++ p_two) (a_one ++ a_one) (u_one ++ u_two) (u_one ++ u_two) (d_one ++ d_one) [u_one; u_two] false /\ (List.length (b_log (p_back (h_p (hx_b unit x4)))) = 2 /\ two_read x4) /\
  (* or it is given up: what waits is still sent, then no more *)
  Goes x1 y1 /\ Shows y1 p_one [] u_part on_way [] [] false /\ b_cur (p_back (h_p (hx_b unit y1))) = None /\
  Goes y1 y2 /\ Shows y2 p_one [] u_part u_part [] [] true.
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
  match type of R with Goes _ ?s => pose proof (Go0 s) as R1; pose proof (Go0 s) as Q; exists s end.
  (* the end of the body *)
  feed_ R1 ltac:(apply (XRecv unit QM (no_undo unit) 1024 _ e_now); [left; reflexivity|reflexivity|discriminate|vm_compute; lia]).
  feed_ R1 ltac:(apply XEnter; reflexivity).
  bodyF R1 ltac:(DeltaPendWit.size_ 3%Z 0%N).
  feed_ R1 ltac:(apply (HapDemux.XTlr unit QM (no_undo unit) 1024 _ _ 2 []); [reflexivity|discriminate|vm_compute; split; reflexivity]).
  feed_ R1 ltac:(apply HapDemux.XDone; reflexivity). feed_ R1 ltac:(eapply XLeave; discriminate).
  piece R1 C_zero.
  go R1 ltac:(eapply (XLast _ _ _ _ _ _ _ _ _ _ _ _ _ _ false); [writes_|exact C_over|given_]).
  sends R1 (skipn 76 u_one).
  match type of R1 with Goes _ ?s => pose proof (Go0 s) as R2; exists s end.
  (* the answer *)
  base R2 ltac:(eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a_one)).
  base R2 ltac:(eapply HFinal with (t := a_one) (rest := []) (q11 := true) (r := HN.wresp); [reflexivity|reflexivity|discriminate|rewrite app_nil_r; reflexivity|discriminate|split; [vm_compute; reflexivity|split; [do 3 eexists; vm_compute; reflexivity|apply Nat.leb_le; vm_compute; reflexivity]]|vm_compute; reflexivity]).
  base R2 ltac:(eapply HPut; [reflexivity|reflexivity|reflexivity|exact HN.wresp_ok]).
  base R2 ltac:(eapply HBack with (v := EDetach (Rsp true true)); [eapply BDetach; reflexivity|intros []|split; intros _; vm_compute; reflexivity]).
  base R2 ltac:(eapply HDone). base R2 ltac:(eapply HFree with (a := 0); discriminate).
  (* the second request on the client connection *)
  match type of R2 with Goes _ (HX _ (H (Client (LOut, ?w0) _ _ _ _) _ _) _ _) => set (w := w0) in R2 end.
  assert (N : Next 1024 (HN.c_of w) p_two false (h1s_new HN.junk (H1c p_two HapNext.CIdle false false None))).
  { eapply NextNew; [reflexivity| | | | | |]; [|reflexivity|reflexivity|reflexivity|discriminate|intros (z & E); discriminate E].
    match goal with |- Idle _ ?c _ _ _ => change c with (H1c [] HapNext.CIdle false false None) end.
    exact (IdleRecv 1024 _ [] _ p_two (Idle0 1024 (H1c [] HapNext.CIdle false false None)) eq_refl eq_refl ltac:(discriminate) ltac:(apply Nat.leb_le; vm_compute; reflexivity)). }
  base R2 ltac:(eapply (HReuse _ _ _ _ _ _ _ _ _ _ _ (HN.c_of w) p_two false _ (set_buf unit (dst0 unit QM) p_two)); [reflexivity|reflexivity|discriminate| |exact N| |apply Nat.leb_le; vm_compute; reflexivity];
    (constructor; [reflexivity|reflexivity|reflexivity|]; eexists; split; [reflexivity|]; split; [repeat split|split; reflexivity])).
  clear N; subst w. norm_ R2.
  feed_ R2 ltac:(apply XEnter; reflexivity).
  headF R2 (length p_two) MDone (all_bits p_two) q_two.
  base R2 ltac:(eapply (HStream _ _ _ _ _ _ _ 0 true); [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|right; reflexivity]).
  feed_ R2 ltac:(apply HapDemux.XDone; reflexivity). feed_ R2 ltac:(eapply XLeave; discriminate).
  go R2 ltac:(eapply XLen; [eapply HTake with (ph := phi0); [reflexivity|reflexivity|eapply BAttach; reflexivity]|reflexivity|reflexivity|reflexivity]).
  put R2 ltac:(eapply SReq; [reflexivity|vm_compute; reflexivity]). put R2 ltac:(eapply SHdr; [reflexivity|vm_compute; reflexivity]).
  put R2 ltac:(eapply SMode; reflexivity). put R2 ltac:(eapply SConn; reflexivity). put R2 ltac:(eapply SEnd; reflexivity).
  sends R2 u_two.
  match type of R2 with Goes _ ?s => pose proof (Go0 s) as R3; exists s end.
  base R3 ltac:(eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a_one)).
  base R3 ltac:(eapply HFinal with (t := a_one) (rest := []) (q11 := true) (r := HN.wresp); [reflexivity|reflexivity|discriminate|rewrite app_nil_r; reflexivity|discriminate|split; [vm_compute; reflexivity|split; [do 3 eexists; vm_compute; reflexivity|apply Nat.leb_le; vm_compute; reflexivity]]|vm_compute; reflexivity]).
  base R3 ltac:(eapply HPut; [reflexivity|reflexivity|reflexivity|exact HN.wresp_ok]).
  base R3 ltac:(eapply HBack with (v := EDetach (Rsp true true)); [eapply BDetach; reflexivity|intros []|split; intros _; vm_compute; reflexivity]).
  base R3 ltac:(eapply HDone). base R3 ltac:(eapply HFree with (a := 0); discriminate).
  match type of R3 with Goes _ ?s => exists s end.
  (* given up *)
  base Q ltac:(eapply HBack with (v := EDetach (Rsp false false)); [eapply BDetach; reflexivity|intros []|split; intros X; discriminate X]).
  match type of Q with Goes _ ?s => pose proof (Go0 s) as Q1; exists s end.
  sends Q1 (skipn 76 u_part).
  base Q1 ltac:(eapply HBack with (v := EFin); [eapply BFin; reflexivity|intros []|exact Logic.I]).
  match type of Q1 with Goes _ ?s => exists s end.
  unfold first_steps, two_read. cbv zeta. repeat match goal with |- _ /\ _ => split end; first [assumption|split; vm_compute; reflexivity|vm_compute; reflexivity|intros X; vm_compute in X; discriminate X].
Qed.
