(** * IV140: the caller on the label machine of the header parser

    [HapDemux] over the stages [mach_inc]: the header calls are the ones of
    the machine of h1_headers_to_hdr_list, entered as the C function is
    entered ([MachInc]), so what is left as a premise is the configuration
    [mcfg_ok] and what the contracts say.
    - [mach_demux], [mach_comes_back], [mach_demux_done], [mach_demux_same]:
      the theorems of [HapDemuxSem] on these stages;
    - [call_fresh]: a call that finds the parser at its start is a parse of
      the buffer from its first octet.  Of a caller all of whose calls are
      such, the header stage rests on the theorems on one call (H8e, H8k2);
      only a call that goes on after a wait inside the section needs that
      the C function enters its machine at the saved label (H8k5).  The two
      kinds are told apart by the number in [DHead];
    - runs: a complete request that arrives in pieces and is partly handed
      on past the buffer, and one run for each other end. *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Ist Callee Mach MachH MachC HdC HdRunM MachExt MachSim MachStage MachWit MachObs MachInc MachCatch.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapBodyObs HapIncObs HapDemux HapDemuxSem.
Import ListNotations.
Local Open Scope Z_scope.

(** An output-full reset: h1m_init_req, H1_MF_NO_PHDR and
    H1_MF_CLEAN_CONN_HDR again ([FL0]), and the H1_MF_CONN_CLO and
    H1_MF_CONN_KAL of the parse that is undone. *)
Definition mrk (fl : N) : option int := Some (Int.or FL0 (Int.and (Int.repr (Z.of_N fl)) CARRY)).
Lemma mrk_ok fl k : mrk fl = Some k -> fl_ok k.
Proof.
  intros H. injection H as <-. unfold fl_ok, keep. rewrite !Int.and_or_distrib_l, !Int.and_assoc.
  change (Int.and FL0 RMASK) with FL0. change (Int.and CARRY RMASK) with CARRY. split; [reflexivity|].
  change (Int.and CARRY (Int.repr 31756)) with Int.zero. rewrite Int.and_zero, Int.or_zero. reflexivity.
Qed.

Section DEM.
Variables (g : mcfg) (P : mpost) (cap : nat).
Hypothesis OK : mcfg_ok g.
Local Notation I := (mach_inc g P).
Local Notation DRun := (DRun int I mrk cap).

Lemma inc_undo fl k b : mrk fl = Some k -> is_inv int I (ISave _ 0 0 k) b.
Proof.
  intros H. pose proof (mrk_ok _ _ H) as F. split; [exact (proj2 F)|]. split; [cbn; lia|].
  split; intros E; [split; [exact F|apply lead0]|discriminate E].
Qed.
Lemma inc_fit k : fl_ok k -> HeadFit (whole int I k).
Proof.
  intros F x n st fl len l hs (b & H). refine (mach_fit (set_fl g k) P (set_fl_ok g k OK F) x n st fl len l hs _).
  cbn [is_parse mach_inc] in H. destruct x as [|a x]; [destruct H; discriminate|]. destruct H as (n1 & n2 & H & _). exists n1, n2. exact H.
Qed.

Theorem mach_demux b tr x : DRun b tr x -> exists r, RSem int I mrk (b ++ d_recvd int tr) r /\ Agrees int x r.
Proof. exact (demux_sem int fl_ok I mrk cap (mach_inc_ok g P OK) inc_undo b tr x). Qed.

(** A call always goes on, and each step brings it closer to its return. *)
Theorem mach_comes_back b tr x : DRun b tr x -> fst x <> LOut ->
  (exists e y, DStep int I mrk cap x e y /\ dev_env int e = false /\ e <> DNoStream int /\ (forall c, e <> DRoom int c)) /\
  (forall e y, DStep int I mrk cap x e y -> (rank int y < rank int x)%nat) /\ (rank int x <= 5)%nat.
Proof.
  intros R O. split; [|split].
  - refine (call_next int fl_ok I mrk cap (mach_inc_ok g P OK) inc_undo inc_fit _ _ b tr x R O).
    + exact (mcall_total g P OK).
    + exact (proj2 (mach_total g P OK)).
  - intros e y. exact (call_decr int fl_ok I mrk cap (mach_inc_ok g P OK) inc_undo b tr x e y R O).
  - destruct x as [[|t|t c] w]; unfold rank; cbn; [lia| |lia]. destruct (d_st int w); cbn; lia.
Qed.

Theorem mach_demux_done b tr o w : DRun b tr (o, w) -> d_stat int w = DBlk -> exists k h0 b1 s m more c wb st len l,
  fl_ok k /\ b ++ d_recvd int tr = h0 ++ more /\ HPoint int I mrk h0 b1 s m /\
  ((m <= length c)%nat -> skipn (length c) (b ++ d_recvd int tr) = wb ++ skipn (offs o) (d_buf int w)) /\
  HHead (whole int I k) c st (d_flags int w) len l (d_hdrs int w) /\ d_line int w = Some l /\
  b1 ++ more = c ++ wb ++ skipn (offs o) (d_buf int w) /\ HBody (whole int I k) (d_flags int w) len st wb (d_data int w) (d_tlrs int w).
Proof. exact (demux_done int fl_ok I mrk cap (mach_inc_ok g P OK) inc_undo b tr o w). Qed.

(** Two callers that received the same octets in other pieces. *)
Theorem mach_demux_same b1 tr1 o1 w1 b2 tr2 o2 w2 z1 z2 :
  let Q := quiet_stages int Kq0 I in
  HapDemux.DRun int Q (no_undo int) cap b1 tr1 (o1, w1) -> d_stat int w1 = DBlk ->
  HapDemux.DRun int Q (no_undo int) cap b2 tr2 (o2, w2) -> d_stat int w2 = DBlk ->
  (b1 ++ d_recvd int tr1) ++ z1 = (b2 ++ d_recvd int tr2) ++ z2 ->
  d_line int w1 = d_line int w2 /\ d_hdrs int w1 = d_hdrs int w2 /\ d_flags int w1 = d_flags int w2 /\ d_data int w1 = d_data int w2 /\ d_tlrs int w1 = d_tlrs int w2.
Proof. exact (demux_same int fl_ok Kq0 I cap (mach_inc_ok g P OK) (mach_quiet_ok g P) b1 tr1 o1 w1 b2 tr2 o2 w2 z1 z2). Qed.

(** IV134: the call that finds the parser at its start: the first one, and
    the one after an undone section. *)
Theorem call_fresh fl x r : fl_ok fl -> x <> [] -> is_call int I (ISave _ 0 0 fl) x r ->
  exists n1 n2, to_in P (WBUF (set_fl g fl) (map o2b x) n1 n2) (HW (set_fl g fl) (map o2b x) n1 n2) = Some r.
Proof.
  intros F X H. assert (V : minvar g (ISave _ 0 0 fl) x).
  { split; [exact (proj2 F)|]. split; [cbn; lia|]. split; intros E; [split; [exact F|apply lead0]|discriminate E]. }
  cbn [is_call mach_inc] in H. destruct H as [H|r H Hs Hp|n t H Hs E|n t H Hs E|n t r H Hs E Hp]; try (exfalso; exact (Hs eq_refl)).
  - exfalso. destruct x; [congruence|cbn in H; lia].
  - destruct (first_begins g _ x V H Hs) as (B & _). exact (proj1 (mpass_iff g P _ _ _ _ B) Hp).
Qed.
End DEM.

(** ** Runs *)
Local Notation I0 := (mach_inc g_wit P_wit).
Local Notation l_req := (HLine (obs [80;79;83;84]%N) (obs [47;97]%N) (obs [72;84;84;80;47;49;46;49]%N)).
Local Notation x_tlr := [(obs [88]%N, obs [121]%N)].

Ltac pass := exists 300%nat, 300%nat; vm_compute; reflexivity.
Ltac sv := cbn [d_buf d_st d_next d_keep d_flags d_curr d_body d_line d_hdrs d_data d_tlrs d_sc d_eos d_stat
  set_buf set_stat set_eos set_sc set_hdr set_req set_body set_tlr dst0 is_first mach_inc sv_st sv_next sv_keep].
Ltac le_1024 := apply Nat.leb_le; vm_compute; reflexivity.

(** What the first call leaves: state 24 (a line feed ends a header line), offset 27. *)
Definition s1 : isave int := ISave _ 24 27 (Int.repr 5136).
Lemma call_1 : is_call int I0 (ISave _ 0 0 FL0) p1 (InWait _ s1 p1).
Proof. apply CFirst; [vm_compute; lia|reflexivity|]. pass. Qed.
Lemma call_2 : is_call int I0 s1 (p1 ++ p2) (InDone _ (length t_req) MSize 71186 0 l_req t_fields (p1 ++ p2)).
Proof. eapply CAgain with (n := 300%nat); [vm_compute; lia|discriminate|vm_compute; reflexivity|]. pass. Qed.
Lemma call_3 : is_tlr int I0 (t_tlr ++ [x21]) (TrDone (length t_tlr) x_tlr).
Proof. exact mach_tlr_ex. Qed.

(** The caller's state between the events: [k] is what the header parser's
    last wait left. *)
Local Notation W b st curr body ln hs d ts sc stat := (DSt int b st (length t_req) (Int.repr 5136) 71186 curr body ln hs d ts sc false stat).
Definition w_1 (b : octs) : dst int := DSt int b (MHdr 24) 27 (Int.repr 5136) 0 0 0 None [] [] [] false false DGo.
Definition w_2 (k : int) : dst int := DSt int (p1 ++ p2) MSize (length t_req) k 71186 0%N 0%N (Some l_req) t_fields [] [] false false DGo.
Definition w_3 (k : int) : dst int := DSt int (p1 ++ p2) MData (length t_req) k 71186 1%N 3%N (Some l_req) t_fields [x61; x62] [] false false DGo.
Definition r3 : octs := crlf ++ [x30] ++ crlf ++ t_tlr ++ [x21].
Definition w_4 (b : octs) : dst int := W b MCrlf 0%N 3%N (Some l_req) t_fields [x61; x62; x63] [] true DGo.
Definition w_5 : dst int := W r3 MTlr 0%N 3%N (Some l_req) t_fields [x61; x62; x63] [] true DGo.
Definition w_6 (b : octs) (s : dstat) : dst int := W b MDone 0%N 3%N (Some l_req) t_fields [x61; x62; x63] x_tlr true s.

Definition ev_1 : list hapev := [EvSize ([x33] ++ crlf) 3; EvData [x61; x62]].
Definition ev_2 : list hapev := [EvCrlf crlf; EvSize ([x30] ++ crlf) 0].

Lemma body_1 k : BodyCall int I0 1024 (w_2 k) (length t_req) (RdOk 5) ev_1 (w_3 k).
Proof.
  set (T := whole int I0 (sv_keep int (is_first int I0))).
  pose proof (br_size T (d_view int (w_2 k) (length t_req)) 3 3%N eq_refl eq_refl ltac:(vm_compute; auto) eq_refl) as R1.
  pose proof (br_data T _ 2 (eq_refl : q_err (q_set (d_view int (w_2 k) (length t_req)) MData 3 (0 + 3) None [x61; x62] []) = None) eq_refl ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)) as R2.
  eexists. split; [exact (br_app T _ _ _ _ _ R1 R2)|]. split; [reflexivity|]. split; [reflexivity|]. split; [exists [x61; x62]; split; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [left; apply wait_data; [reflexivity|reflexivity|discriminate]|]. intros (H & _). discriminate H.
Qed.
Lemma body_2 : BodyCall int I0 1024 (w_4 r3) 0 (RdOk 5) ev_2 w_5.
Proof.
  set (T := whole int I0 (sv_keep int (is_first int I0))).
  pose proof (br_crlf T (d_view int (w_4 r3) 0) 2 eq_refl eq_refl eq_refl eq_refl eq_refl) as R1.
  pose proof (br_size T (q_set (d_view int (w_4 r3) 0) MSize 0 3 None ([x30] ++ crlf ++ t_tlr ++ [x21]) [x61; x62; x63]) 3 0%N eq_refl eq_refl ltac:(vm_compute; auto) eq_refl) as R2.
  eexists. split; [exact (br_app T _ _ _ _ _ R1 R2)|]. split; [reflexivity|]. split; [reflexivity|]. split; [exists [x61; x62; x63]; split; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [left; right; right; left; reflexivity|]. intros (H & _). discriminate H.
Qed.

(** "POST /a", "Host: b" | "Transfer-Encoding: chunked", "3", "ab" | "c",
    handed on past the buffer | "0", "X: y", and one octet more. *)
Definition tr_ok : list (dev int) :=
  [DRecv _ p1; DEnter _; DHead _ 0 (InWait _ s1 p1); DReturn _;
   DRecv _ p2; DEnter _; DHead _ 24 (InDone _ (length t_req) MSize 71186 0 l_req t_fields (p1 ++ p2)); DBody _ (RdOk 5) ev_1; DReturn _;
   DFwd _ [x63] [x63];
   DRecv _ r3; DEnter _; DBody _ (RdOk 5) ev_2; DTlr _ (TrDone (length t_tlr) x_tlr); DDone _; DReturn _].

Lemma step_of cap b tr x e y y' : DRun int I0 mrk cap b tr x -> DStep int I0 mrk cap x e y -> y = y' -> DRun int I0 mrk cap b (tr ++ [e]) y'.
Proof. intros R S <-. exact (DRunS _ _ _ _ _ _ _ _ _ R S). Qed.
Ltac go R s y := let R' := fresh in pose proof (step_of _ _ _ _ _ _ y R s ltac:(vm_compute; reflexivity)) as R'; clear R; rename R' into R.

Theorem run_ok : DRun int I0 mrk 1024 [] tr_ok (LOut, w_6 [x21] DBlk).
Proof.
  pose proof (DRun0 int I0 mrk 1024 [] ltac:(cbn; lia)) as R.
  go R (XRecv int I0 mrk 1024 (set_buf int (dst0 int I0) []) p1 (or_introl eq_refl) eq_refl ltac:(discriminate) ltac:(le_1024)) (LOut, set_buf int (dst0 int I0) p1).
  go R (XEnter int I0 mrk 1024 (set_buf int (dst0 int I0) p1) eq_refl) (LLoop 0, set_buf int (dst0 int I0) p1).
  go R (XHeadWait int I0 mrk 1024 (set_buf int (dst0 int I0) p1) 0 0 s1 p1 eq_refl ltac:(discriminate) call_1 ltac:(intros (_ & H); apply Nat.leb_le in H; vm_compute in H; discriminate H)) (LLeave 0 false, w_1 p1).
  go R (XLeave int I0 mrk 1024 (w_1 p1) 0 false ltac:(discriminate)) (LOut, w_1 p1).
  go R (XRecv int I0 mrk 1024 (w_1 p1) p2 (or_introl eq_refl) eq_refl ltac:(discriminate) ltac:(le_1024)) (LOut, w_1 (p1 ++ p2)).
  go R (XEnter int I0 mrk 1024 (w_1 (p1 ++ p2)) eq_refl) (LLoop 0, w_1 (p1 ++ p2)).
  go R (XHead int I0 mrk 1024 (w_1 (p1 ++ p2)) 0 24 _ _ _ _ _ _ _ eq_refl ltac:(discriminate) call_2) (LLoop (length t_req), (w_2 (Int.repr 5136))).
  go R (XBody int I0 mrk 1024 (w_2 (Int.repr 5136)) (length t_req) 5 ev_1 (w_3 (Int.repr 5136)) (or_introl eq_refl) (body_1 _)) (LLeave (length t_req + 5) false, (w_3 (Int.repr 5136))).
  go R (XLeave int I0 mrk 1024 (w_3 (Int.repr 5136)) (length t_req + 5) false ltac:(discriminate)) (LOut, set_sc int (set_buf int (w_3 (Int.repr 5136)) [])).
  go R (XFwd int I0 mrk 1024 (set_sc int (set_buf int (w_3 (Int.repr 5136)) [])) [x63] [x63] [] eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) eq_refl (or_intror eq_refl) ltac:(cbn; lia)) (LOut, w_4 []).
  go R (XRecv int I0 mrk 1024 (w_4 []) r3 (or_introl eq_refl) eq_refl ltac:(discriminate) ltac:(le_1024)) (LOut, w_4 r3).
  go R (XEnter int I0 mrk 1024 (w_4 r3) eq_refl) (LLoop 0, w_4 r3).
  go R (XBody int I0 mrk 1024 (w_4 r3) 0 5 ev_2 w_5 (or_intror (or_intror eq_refl)) body_2) (LLoop 5, w_5).
  go R (XTlr int I0 mrk 1024 w_5 5 _ _ eq_refl ltac:(discriminate) call_3) (LLoop (5 + length t_tlr), w_6 r3 DGo).
  go R (XDone int I0 mrk 1024 (w_6 r3 DGo) (5 + length t_tlr) eq_refl) (LLeave (5 + length t_tlr) false, w_6 r3 DBlk).
  go R (XLeave int I0 mrk 1024 (w_6 r3 DBlk) (5 + length t_tlr) false ltac:(discriminate)) (LOut, w_6 [x21] DBlk).
  exact R.
Qed.
Theorem run_ok_recvd : d_recvd int tr_ok = p1 ++ p2 ++ p3.
Proof. reflexivity. Qed.

(** The other ends, each reached.  A run up to the last call, then: *)
Ltac start b := pose proof (DRun0 int I0 mrk 1024 b ltac:(le_1024)) as R; go R (XEnter int I0 mrk 1024 (set_buf int (dst0 int I0) b) eq_refl) (LLoop 0, set_buf int (dst0 int I0) b).

(** a header line that begins with a colon is refused; *)
Theorem run_refused : exists k p tr w, DRun int I0 mrk 1024 (t_line ++ [x3a]) tr (LOut, w) /\ d_stat int w = DRefuse (MHdr k) p.
Proof.
  assert (H : exists k p, is_call int I0 (ISave _ 0 0 FL0) (t_line ++ [x3a]) (InErr _ k p)).
  { do 2 eexists. apply CFirst; [vm_compute; lia|reflexivity|]. pass. }
  destruct H as (k & p & H). start (t_line ++ [x3a]). exists k, p. do 2 eexists.
  split; [eapply DRunS; [exact R|eapply XHeadErr; [reflexivity|discriminate|exact H]]|reflexivity].
Qed.

(** the same octets that wait in a larger buffer exceed one of 27; *)
Theorem run_limited : exists tr w, DRun int I0 mrk 27 p1 tr (LOut, w) /\ d_stat int w = DLimit.
Proof.
  pose proof (DRun0 int I0 mrk 27 p1 ltac:(le_1024)) as R.
  go R (XEnter int I0 mrk 27 (set_buf int (dst0 int I0) p1) eq_refl) (LLoop 0, set_buf int (dst0 int I0) p1).
  do 2 eexists. split; [eapply DRunS; [exact R|eapply XHeadLimit; [reflexivity|discriminate|exact call_1|reflexivity|le_1024]]|reflexivity].
Qed.

(** the peer closes inside the header section; *)
Theorem run_cut : exists tr w, DRun int I0 mrk 1024 p1 tr (LOut, w) /\ d_stat int w = DCut /\ d_eos int w = true.
Proof.
  pose proof (DRun0 int I0 mrk 1024 p1 ltac:(le_1024)) as R.
  go R (XEos int I0 mrk 1024 (set_buf int (dst0 int I0) p1) eq_refl) (LOut, set_eos int (set_buf int (dst0 int I0) p1)).
  go R (XEnter int I0 mrk 1024 (set_eos int (set_buf int (dst0 int I0) p1)) eq_refl) (LLoop 0, set_eos int (set_buf int (dst0 int I0) p1)).
  go R (XHeadWait int I0 mrk 1024 (set_eos int (set_buf int (dst0 int I0) p1)) 0 0 s1 p1 eq_refl ltac:(discriminate) call_1 ltac:(intros (_ & H); apply Nat.leb_le in H; vm_compute in H; discriminate H)) (LLeave 0 false, set_eos int (w_1 p1)).
  do 2 eexists. split; [eapply DRunS; [exact R|eapply XLeaveCut; [reflexivity|discriminate]]|split; reflexivity].
Qed.

(** What the call from the parser's start says of the whole section. *)
Lemma call_whole : is_call int I0 (ISave _ 0 0 FL0) (p1 ++ p2) (InDone _ (length t_req) MSize 71186 0 l_req t_fields (p1 ++ p2)).
Proof. apply CFirst; [vm_compute; lia|reflexivity|]. pass. Qed.

(** the section is read and no stream can be created. *)
Theorem run_no_stream : exists tr w, DRun int I0 mrk 1024 (p1 ++ p2) tr (LOut, w) /\ d_stat int w = DOther.
Proof.
  start (p1 ++ p2).
  go R (XHead int I0 mrk 1024 (set_buf int (dst0 int I0) (p1 ++ p2)) 0 0 _ _ _ _ _ _ _ eq_refl ltac:(discriminate) call_whole) (LLoop (length t_req), w_2 FL0).
  go R (XBody int I0 mrk 1024 (w_2 FL0) (length t_req) 5 ev_1 (w_3 FL0) (or_introl eq_refl) (body_1 _)) (LLeave (length t_req + 5) false, w_3 FL0).
  do 2 eexists. split; [eapply DRunS; [exact R|apply XNoStream; [intros k; discriminate|reflexivity]]|reflexivity].
Qed.

(** An undone section: a call finishes it, the message has no
    room, and the next call reads it again from the first octet ([DHead 0]). *)
Lemma undo_fl : mrk 71186 = Some FL0.
Proof. vm_compute. reflexivity. Qed.
Theorem run_undone : exists tr, DRun int I0 mrk 1024 (p1 ++ p2) tr (LLoop (length t_req), w_2 FL0) /\
  exists a c, tr = a ++ [DRoom _ RmUndo; DReturn _; DEnter _; DHead _ 0 c].
Proof.
  start (p1 ++ p2).
  go R (XHeadUndo int I0 mrk 1024 (set_buf int (dst0 int I0) (p1 ++ p2)) 0 0 (length t_req) MSize 71186%N 0%N l_req t_fields (p1 ++ p2) FL0 undo_fl eq_refl ltac:(discriminate) call_whole) (LLeave 0 true, set_buf int (dst0 int I0) (p1 ++ p2)).
  go R (XLeave int I0 mrk 1024 (set_buf int (dst0 int I0) (p1 ++ p2)) 0 true ltac:(discriminate)) (LOut, set_buf int (dst0 int I0) (p1 ++ p2)).
  go R (XEnter int I0 mrk 1024 (set_buf int (dst0 int I0) (p1 ++ p2)) eq_refl) (LLoop 0, set_buf int (dst0 int I0) (p1 ++ p2)).
  go R (XHead int I0 mrk 1024 (set_buf int (dst0 int I0) (p1 ++ p2)) 0 0 _ _ _ _ _ _ _ eq_refl ltac:(discriminate) call_whole) (LLoop (length t_req), w_2 FL0).
  eexists. split; [exact R|]. exists [DEnter _]. eexists. reflexivity.
Qed.

(** The abstract exits are open where a normal step is: from one state the
    section is read, or it is given up as too large, or it is not begun. *)
Theorem room_choice : exists tr x, DRun int I0 mrk 1024 (p1 ++ p2) tr x /\
  (exists y, DStep int I0 mrk 1024 x (DHead _ 0 (InDone _ (length t_req) MSize 71186 0 l_req t_fields (p1 ++ p2))) y) /\
  (exists w, DStep int I0 mrk 1024 x (DRoom _ RmHeadBig) (LOut, w) /\ d_stat int w = DLimit) /\
  (exists w, DStep int I0 mrk 1024 x (DRoom _ RmHead) (LLeave 0 false, w)).
Proof.
  start (p1 ++ p2). do 2 eexists. split; [exact R|]. split; [|split].
  - eexists. eapply XHead; [reflexivity|discriminate|exact call_whole].
  - eexists. split; [eapply XHeadBig; [reflexivity|discriminate|exact call_whole]|reflexivity].
  - eexists. eapply XHeadRoom. reflexivity.
Qed.
