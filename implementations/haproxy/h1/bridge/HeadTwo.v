(** * IV299: two requests with content on one connection, on the label machine

    Two POSTs with a Content-Length each.  The header stage is HAProxy's
    label machine with the parsers and checks of [HeadWit], for which every
    premise on the stages is a theorem.  The first 9 octets of the second
    request arrive with the first; 30 more while the connection waits for
    another request; the rest, which cuts the content, to the new stream.
    Between the two runs is the path of [HapNext], and the second run
    begins where [HapNext.next_start] says.

    [lifecycle/ConnWit.v] has the same shape with the reference's header
    stage and the conclusions of [ConnHS.hap_two_next]; the two builds use
    different versions of Rocq. *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From Stdlib Require String.
Import String.StringSyntax.
From FvHttp Require Import Bytes Abnf Grammar Spec HapReqLine HapHeaders HapReq.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import MachStage MachInc MachCatch.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapBodyObs HapIncObs HapDemux HapDemuxSem.
From FvHapBridge Require Import HeadSpec HapNext.
From FvH1B Require Import HeadHd HeadMain HeadWit HeadInc.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Notation I0 := (mach_inc g_ref P_ref).
Local Notation Q0 := (quiet_stages int Kq0 I0).
Local Notation QRun := (DRun int Q0 (no_undo int) 1024).
Local Notation T0 := (whole int Q0 (sv_keep int (is_first int Q0))).

(** ** The octets *)
Definition w_next : bytes := s2b "POST /n HTTP/1.1" ++ crlf ++ s2b "Host: b" ++ crlf ++ s2b "Content-Length: 7" ++ crlf ++ crlf.
Definition l_next : hline := HLine (s2b "POST") (s2b "/n") v11.
Definition f_next : list hfield := [(s2b "Host", s2b "b"); (s2b "Content-Length", s2b "7")].
Definition x1 : bytes := w_post ++ s2b "hello".
Definition x2 : bytes := w_next ++ s2b "goodbye".
Definition more : bytes := s2b "GET ".
Definition j1 : bytes := x1 ++ firstn 9 x2.
Definition j2 : bytes := firstn 30 (skipn 9 x2).
Definition j3 : bytes := firstn (length x2 - 43) (skipn 39 x2).
Definition j4 : bytes := skipn (length x2 - 4) x2 ++ more.
Lemma stream : x1 ++ x2 ++ more = j1 ++ j2 ++ j3 ++ j4.
Proof. vm_compute. reflexivity. Qed.

(** ** Running *)

(** A body call that touches nothing but what it reads. *)
Definition body_to (w : dst int) (ev : list hapev) (q : hapreq) : dst int :=
  set_body int w (q_state q) (q_curr q) (q_body q) (d_data int w ++ b_pay ev) (d_buf int w).
Lemma body_any w t ev q : BodyRun T0 (d_view int w t) ev q -> q_err q = None -> BStop T0 q -> t <> O -> BodyCall int Q0 1024 w t (RdOk (length (b_used ev))) ev (body_to w ev q).
Proof.
  intros R E S N. exists q. split; [exact R|]. split; [reflexivity|]. split.
  { destruct R as (_ & _ & _ & Eb & _). cbn [q_buf d_view] in Eb. cbn [body_to d_buf set_body].
    rewrite Nat.add_comm, <- skipn_skipn, Eb, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  split; [exists (d_data int w ++ b_pay ev); split; reflexivity|]. split; [exact E|]. split; [reflexivity|]. split; [left; exact S|]. intros (_ & Z & _). contradiction.
Qed.
Lemma body_any0 w ev q : BodyRun T0 (d_view int w 0) ev q -> q_err q = None -> BStop T0 q -> length (b_used ev) <> O -> BodyCall int Q0 1024 w 0 (RdOk (length (b_used ev))) ev (body_to w ev q).
Proof.
  intros R E S N. exists q. split; [exact R|]. split; [reflexivity|]. split.
  { destruct R as (_ & _ & _ & Eb & _). cbn [q_buf d_view] in Eb. cbn [body_to d_buf set_body].
    rewrite Nat.add_comm, <- skipn_skipn, Eb, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  split; [exists (d_data int w ++ b_pay ev); split; reflexivity|]. split; [exact E|]. split; [reflexivity|]. split; [left; exact S|]. intros (Z & _). contradiction.
Qed.

Ltac le_c := apply Nat.leb_le; vm_compute; reflexivity.
Ltac step_with R s := let R' := fresh in pose proof (DRunS _ _ _ _ _ _ _ _ _ R s) as R'; clear R; rename R' into R;
  match type of R with DRun ?K ?C ?rk ?cap ?b ?tr (?o, ?w) =>
    let o1 := eval vm_compute in o in let w1 := eval vm_compute in w in
    let E := fresh in assert (E : (o, w) = (o1, w1)) by (vm_compute; reflexivity); let R2 := fresh in pose proof (eq_ind (o, w) (fun x => DRun K C rk cap b tr x) R (o1, w1) E) as R2; clear R E; rename R2 into R; cbv beta in R end.
Ltac enter R := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (_, ?w) => pose proof (XEnter int Q0 (no_undo int) cap w eq_refl) as S; step_with R S; clear S end.
Ltac leave R := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLeave ?t ?c, ?w) => pose proof (XLeave int Q0 (no_undo int) cap w t c ltac:(discriminate)) as S; step_with R S; clear S end.
Ltac recv R d := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (_, ?w) => pose proof (XRecv int Q0 (no_undo int) cap w d (or_introl eq_refl) eq_refl ltac:(discriminate) ltac:(le_c)) as S; step_with R S; clear S end.
Ltac head R H := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) =>
    match type of H with is_call _ _ ?sv _ (InDone _ ?n ?st ?fl ?len ?l ?hs ?b) =>
      let k := eval vm_compute in (HapInc.sv_st _ sv) in
      pose proof (XHead int Q0 (no_undo int) cap w t k n st fl len l hs b eq_refl ltac:(discriminate) H) as S; step_with R S; clear S end end.
Ltac fin R := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) => pose proof (XDone int Q0 (no_undo int) cap w t eq_refl) as S; step_with R S; clear S end; leave R.
Ltac data R k := let S := fresh in
  match type of R with DRun _ _ _ _ _ _ (LLoop ?t, ?w) =>
    pose proof (br_data T0 (d_view int w t) k eq_refl eq_refl ltac:(lia) ltac:(le_c) ltac:(vm_compute; discriminate)) as S;
    (lazymatch t with O => apply body_any0 in S | _ => apply body_any in S end); [|reflexivity|first [apply wait_data; [reflexivity|reflexivity|discriminate]|right; right; right; reflexivity]|vm_compute; discriminate];
    apply (XBody int Q0 (no_undo int) 1024 w t) in S; [|right; left; reflexivity]; step_with R S; clear S end.

(** Flags after a section with Content-Length and "HTTP/1.1". *)
Definition fl_cl : N := 5137.
Lemma call_1 : is_call int Q0 (ISave _ 0 0 FL0) j1 (InDone _ (length w_post) MData fl_cl 5 l_post f_post j1).
Proof. split; [apply CFirst; [vm_compute; lia|reflexivity|]; exists 300%nat, 300%nat; vm_compute; reflexivity|exact Logic.I]. Qed.
(** The second section is not complete when the new stream begins: the
    parser stops inside the name of the third line, and starts over from
    the buffer's head when the rest is there. *)
Definition s_next : isave int := ISave _ 17 39 (Int.repr 5136).
Lemma call_2 : is_call int Q0 (ISave _ 0 0 FL0) (firstn 9 x2 ++ j2) (InWait _ s_next (firstn 9 x2 ++ j2)).
Proof. split; [apply CFirst; [vm_compute; lia|reflexivity|]; exists 300%nat, 300%nat; vm_compute; reflexivity|split; vm_compute; reflexivity]. Qed.
Lemma call_3 : is_call int Q0 s_next (firstn 9 x2 ++ j2 ++ j3) (InDone _ (length w_next) MData fl_cl 7 l_next f_next (firstn 9 x2 ++ j2 ++ j3)).
Proof. split; [|exact Logic.I]. eapply CAgain with (n := 300%nat); [vm_compute; lia|discriminate|vm_compute; reflexivity|]. exists 300%nat, 300%nat. vm_compute. reflexivity. Qed.

(** ** The two runs *)
Lemma first_run : exists tr w, QRun j1 tr (LOut, w) /\ d_recvd int tr = [] /\ d_stat int w = DBlk /\ d_eos int w = false /\ d_sc int w = true /\ d_st int w = MDone /\ d_curr int w = 0%N /\
  d_buf int w = firstn 9 x2 /\ d_line int w = Some l_post /\ d_hdrs int w = f_post /\ d_data int w = s2b "hello".
Proof.
  pose proof (DRun0 int Q0 (no_undo int) 1024 j1 ltac:(le_c)) as R. enter R. head R call_1. data R 5%nat. fin R.
  do 2 eexists. split; [exact R|]. repeat split; vm_compute; reflexivity.
Qed.
Lemma second_run : exists tr w, QRun (firstn 9 x2 ++ j2) tr (LOut, w) /\ d_recvd int tr = j3 ++ j4 /\ d_stat int w = DBlk /\
  d_buf int w = more /\ d_line int w = Some l_next /\ d_hdrs int w = f_next /\ d_data int w = s2b "goodbye".
Proof.
  pose proof (DRun0 int Q0 (no_undo int) 1024 (firstn 9 x2 ++ j2) ltac:(le_c)) as R. enter R.
  match type of R with DRun _ _ _ ?cap _ _ (_, ?w) =>
    pose proof (XHeadWait int Q0 (no_undo int) cap w 0 0 s_next (firstn 9 x2 ++ j2) eq_refl ltac:(discriminate) call_2 ltac:(intros (_ & H); apply Nat.leb_le in H; vm_compute in H; discriminate H)) as S; step_with R S; clear S end.
  leave R. recv R j3. enter R. head R call_3. data R 3%nat. leave R. recv R j4. enter R. data R 4%nat. fin R.
  do 2 eexists. split; [exact R|]. repeat split; vm_compute; reflexivity.
Qed.

(** ** Between them *)
Definition c_of (w : dst int) : h1c :=
  H1c (d_buf int w) CRunning (d_eos int w) false (Some (H1s (H1m (d_st int w) (d_next int w) (d_flags int w) (d_curr int w) (d_body int w) 0 (-2) 0) true true false true false
    (d_line int w, d_hdrs int w, d_data int w, d_tlrs int w))).

Theorem two_on_machine : IncOk int fl_ok I0 /\ QuietOk int fl_ok I0 Kq0 /\ InitOk int I0 n_fl /\ HeadReads (whole0 int I0) /\
  exists tr1 w1 c c' w' tr2 w2, QRun j1 tr1 (LOut, w1) /\ d_recvd int tr1 = [] /\ d_stat int w1 = DBlk /\ d_buf int w1 = firstn 9 x2 /\
    d_line int w1 = Some l_post /\ d_hdrs int w1 = f_post /\ d_data int w1 = s2b "hello" /\
    At int n_fl c w1 /\ Next 1024 c j2 false c' /\ At int n_fl c' w' /\ w' = set_buf int (dst0 int I0) (d_buf int w1 ++ j2) /\
    QRun (d_buf int w1 ++ j2) tr2 (LOut, w2) /\ d_recvd int tr2 = j3 ++ j4 /\ d_stat int w2 = DBlk /\ d_buf int w2 = more /\
    d_line int w2 = Some l_next /\ d_hdrs int w2 = f_next /\ d_data int w2 = s2b "goodbye".
Proof.
  destruct (mach_premises g_ref P_ref ref_cfg ref_read ref_post) as (H1 & H2 & H3 & H4 & _). split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  destruct first_run as (tr1 & w1 & R1 & V1 & G1 & E1 & S1 & D1 & U1 & B1 & L1 & F1 & Y1). destruct second_run as (tr2 & w2 & R2 & V2 & G2 & B2 & L2 & F2 & Y2).
  assert (A : At int n_fl (c_of w1) w1).
  { constructor; cbn [c_of c_ibuf c_state c_eos c_h1s runs]; [reflexivity|reflexivity|symmetry; exact S1|]. eexists. split; [reflexivity|]. split; [|split; [exact G1|reflexivity]].
    unfold msg_at. rewrite D1. cbn [s_req m_state m_next m_curr m_body m_flags]. auto. }
  set (m0 := H1m MTlr 9 9 9 9 9 9 9). set (c2 := H1c (firstn 9 x2 ++ j2) CIdle false false None).
  assert (N : Next 1024 (c_of w1) j2 false (h1s_new m0 c2)).
  { eapply NextNew; [reflexivity| | | | | |].
    - replace c2 with (H1c (c_ibuf (H1c (d_buf int w1) CIdle false false None) ++ j2) CIdle false false None) by (cbn [c_ibuf]; rewrite B1; reflexivity).
      set (c1 := H1c (d_buf int w1) CIdle false false None).
      assert (Ed : h1s_destroy (c_of w1) (match c_h1s (c_of w1) with Some s => s | None => H1s m0 false false false false false (None, [], [], []) end) = c1).
      { unfold h1s_destroy, keeps, short_clen. cbn [c_of c_h1s c_ibuf c_eos c_err c_state s_req s_kal s_bodyless s_rdone s_rshort m_state m_curr alive]. rewrite E1, D1, U1. reflexivity. }
      cbn [c_of c_h1s] in Ed. rewrite Ed. apply (IdleRecv 1024 c1 [] c1 j2 (Idle0 1024 c1)); [reflexivity|reflexivity|discriminate|unfold c1; cbn [c_ibuf]; rewrite B1; le_c].
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - discriminate.
    - intros (z & E). discriminate E. }
  rewrite <- B1 in R2.
  exists tr1, w1, (c_of w1), (h1s_new m0 c2), (set_buf int (dst0 int I0) (d_buf int w1 ++ j2)), tr2, w2. rewrite !B1 in *.
  repeat (split; [first [assumption|reflexivity]|]). split; [|repeat (split; [first [assumption|reflexivity]|]); assumption].
  constructor; [reflexivity..|]. eexists. split; [reflexivity|]. split; [|split; reflexivity]. repeat split.
Qed.
