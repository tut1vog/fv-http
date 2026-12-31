(** * IV1099, HAProxy's half (file DeltaRespWitHap): a response in chunks is
      passed on while it comes

    A run of [DeltaMixHap.fxstep], step by step, with the stage functions
    [DeltaAnyStage.CM] ([chunk_ways]):

    - [x1]: the client's chunked request is read and sent, whole;
    - [f2]: the head of the response has come, the size 5 of its chunk, and
      two octets of that chunk.  HAProxy has passed on its head and these two
      octets, in a chunk of its own with the size 2;
    - [f3]: the rest has come; HAProxy wrote a second chunk with the size 3,
      and the last one.  The response is over;
    - [g2], another way from [f2]: the client's side ends ([FStop]), and then
      the rest comes from the server and is read by nobody ([FAfter]).

    So the chunks that HAProxy writes are not those that nginx wrote.  Every
    state is in [In_dom].  Runs of function models: no octet was sent to a
    real program.  No axiom. *)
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
From IVDelta Require Import DeltaRespText DeltaRespPart DeltaMixHap DeltaSeqWitHap DeltaMixWitHap.
From DMNginx Require NgxNormal.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation b := String.list_byte_of_string (only parsing).
Local Abbreviation QM := (quiet_stages unit IVHF.HapHFWitness.top CM).
Local Abbreviation crlf := DeltaPendWit.crlf.
Local Abbreviation p_one := DeltaPendWit.p_one.
Local Abbreviation e_now := DeltaPendWit.e_now.

(** ** The octets *)
(** What nginx writes: one chunk with the five octets, and the last chunk. *)
Definition o_five : bytes := Eval vm_compute in b "5" ++ crlf ++ b "hello" ++ crlf ++ b "0" ++ crlf ++ crlf.
Definition a_chk : bytes := Eval vm_compute in ngx_chk DMNginx.NgxNormal.wresp o_five.
Definition h_len : nat := Eval vm_compute in List.length (ngx_head DMNginx.NgxNormal.wresp).
Definition a_first : bytes := Eval vm_compute in firstn (h_len + 5) a_chk.
Definition a_later : bytes := Eval vm_compute in skipn (h_len + 5) a_chk.
Lemma five_run : crun XSize o_five (b "hello") [] XDone.
Proof.
  refine (CRS _ (b "5" ++ crlf) _ [] _ _ _ _ _ (C_size (b "5") 5 ltac:(discriminate) ltac:(vm_compute; repeat constructor) eq_refl ltac:(lia)) _).
  refine (CRS _ (b "hello") _ [] _ _ _ _ _ (C_oct (b "hello") 5 ltac:(discriminate) ltac:(vm_compute; lia)) _).
  refine (CRS _ _ [] [] _ _ _ _ _ C_cr _). refine (CRS _ _ [] [] _ _ _ _ _ C_zero _). exact (CRS _ _ [] [] _ _ _ _ _ C_over (CR0 _)).
Qed.
(** Its head, as HAProxy reads it; and what HAProxy writes. *)
Definition c_head : ohead := Eval vm_compute in match copens (b "POST") a_chk with Some h => h | None => the_head end.
Definition d_head : bytes := Eval vm_compute in chk_front true c_head.
Definition d_first : bytes := Eval vm_compute in d_head ++ b "2" ++ crlf ++ b "he" ++ crlf.
Definition d_chk : bytes := Eval vm_compute in d_first ++ b "3" ++ crlf ++ b "llo" ++ crlf ++ b "0" ++ crlf ++ crlf.
Lemma c_head_ok : chk_ok (HapCorr.mr (whole c_head [])).
Proof.
  split; try reflexivity; [split; [split; apply Nat.leb_le; vm_compute; reflexivity|split; discriminate]|]. exists [], (b "Transfer-Encoding"), (b "chunked"), []. repeat split; vm_compute; reflexivity.
Qed.

Ltac rd F w d q t := fgo F ltac:(eapply (FReadC _ _ _ _ _ _ _ w d q); [reflexivity|reflexivity|vm_compute; reflexivity|t]).
Ltac wr F t := fgo F ltac:(eapply FPutC; [reflexivity|reflexivity|exact t|eexists; vm_compute; reflexivity|first [discriminate|intros _; split; reflexivity]]).
Ltac spec_ := apply matchb_spec; vm_compute; reflexivity.

(** ** The run *)
Theorem chunk_ways : exists x1 f2 f3 g2 n, Goes start_ x1 /\ Mix_shows (FX unit x1 TNone) (p_one ++ e_now) [] u_one [] [u_one] 0 0 /\
  FGoes (FX unit x1 TNone) f2 /\ Mix_shows f2 (p_one ++ e_now) a_first u_one d_first [u_one] 0 0 /\ fx_tail unit f2 = TNow n /\ p_out (h_p (hx_b unit (fx_x unit f2))) = [] /\
    (n_c n = Some (Chp (b "he") (ROct 3) (b "2" ++ crlf ++ b "he" ++ crlf) (b "he") XSize) /\ n_k n = 5 /\ n_up n = false /\ n_rd n = 0 /\ n_no n = 0 /\ n_at n = 0 /\ oh_len (n_h n) = h_len /\ n_for n = 0) /\
  FGoes f2 f3 /\ Mix_shows f3 (p_one ++ e_now) a_chk u_one d_chk [u_one] 1 1 /\ fx_tail unit f3 = TNone /\ g_wr (h_log (hx_b unit (fx_x unit f3))) = [WrEv 0 true (0, List.length d_chk) (Some 0)] /\
  FGoes f2 g2 /\ Mix_shows g2 (p_one ++ e_now) a_chk u_one d_first [u_one] 0 0 /\ fx_tail unit g2 = TNow (stopped n) /\ p_fend (h_p (hx_b unit (fx_x unit g2))) = true.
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
  match type of R with Goes _ ?s => exists s; pose proof (Fg0 (FX unit s TNone)) as F end.
  (* the head, a size, and two octets of the chunk; written as a chunk of two *)
  fgo F ltac:(apply FBase; eapply XBase; [eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a_first)|reflexivity]).
  fgo F ltac:(apply (FOpenC _ _ _ _ _ 0 (b "POST") c_head); [ready_|vm_compute; reflexivity|exact c_head_ok]).
  rd F ((b "5" ++ []) ++ crlf) (@nil byte) (ROct 5) ltac:(apply (R_size (b "5") []); [spec_|spec_|vm_compute; reflexivity|vm_compute; lia]).
  rd F (b "he") (b "he") (ROct 3) ltac:(apply (R_oct (b "he") 5); [discriminate|vm_compute; lia]).
  wr F (C_size (b "2") 2 ltac:(discriminate) ltac:(vm_compute; repeat constructor) eq_refl ltac:(lia)).
  wr F (C_oct (b "he") 2 ltac:(discriminate) ltac:(vm_compute; lia)). wr F C_cr.
  match type of F with FGoes _ ?s => pose proof (Fg0 s) as F2; pose proof (Fg0 s) as T; exists s end.
  (* the rest *)
  fgo F2 ltac:(apply FUnder; [reflexivity|eapply XBase; [eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a_later)|reflexivity]|ready_|split; reflexivity]).
  rd F2 (b "llo") (b "llo") RCr ltac:(apply (R_oct (b "llo") 3); [discriminate|vm_compute; lia]).
  rd F2 crlf (@nil byte) RSize ltac:(exact R_cr).
  wr F2 (C_size (b "3") 3 ltac:(discriminate) ltac:(vm_compute; repeat constructor) eq_refl ltac:(lia)).
  wr F2 (C_oct (b "llo") 3 ltac:(discriminate) ltac:(vm_compute; lia)). wr F2 C_cr.
  rd F2 ((b "0" ++ []) ++ crlf) (@nil byte) RTlr ltac:(apply (R_zero (b "0") []); spec_).
  rd F2 crlf (@nil byte) RDone ltac:(exact R_end).
  wr F2 C_zero. wr F2 C_over. fdone F2.
  match type of F2 with FGoes _ ?s => exists s end.
  (* the other way: the client's side ends first *)
  fgo T ltac:(eapply FStop; [reflexivity|eapply XBase; [eapply HEnd|reflexivity]|reflexivity]).
  fgo T ltac:(eapply FAfter; [reflexivity|eapply XBase; [eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a_later)|reflexivity]]).
  match type of T with FGoes _ ?s => exists s end. eexists.
  split; [exact R|]. split; [split; vm_compute; reflexivity|]. split; [exact F|]. split; [split; vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; repeat split|].
  split; [exact F2|]. split; [split; vm_compute; reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [exact T|]. split; [split; vm_compute; reflexivity|]. split; reflexivity.
Qed.
