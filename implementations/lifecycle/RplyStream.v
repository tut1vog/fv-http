(** * IV973, IV975 to IV978 (file RplyStream): HAProxy passes a response on
      while it comes

    In [RplyPlus.pstep] a response is read when it is whole, and only then is
    something of it written to the client.  HAProxy 3.5.0 does not wait
    (IV-O433).  [fstep] is that run with a response that is under way:

    - [st_p]: the state of [RplyPlus], in which the response under way is not
      read yet;
    - [st_c]: that response ([cur]): the method that it answers, its head,
      the mode that HAProxy wrote it with, the stream object, and how much
      of its content was passed on;
    - [text]: all that HAProxy made for the client: the output of [st_p] and
      the part of the response under way ([RplyPart.part]);
    - [st_out], [st_got]: how many octets of it the kernel took, and how many
      the client received;
    - [st_fate]: [Runs]; or what ended it: [Ended], the server closed behind
      a response that ends so; [Cut], the server closed before the end; [Lost],
      an error on the connection to the client: what was not sent is dropped;
    - [st_shut], [st_ceof]: HAProxy writes no more; the client saw the end.

    The steps, with the places in the source (src/mux_h1.c, src/http_ana.c):
    - [SWhole]: a step of [RplyPlus]; no response is under way;
    - [SOpen], [SMore]: the head is passed on ([h1_handle_headers],
      [h1_make_headers]), then content ([h1_handle_data], [h1_make_data]).
      Both take only what the parser has looked at;
    - [SUnder]: a step of the others, or of HAProxy on the request side,
      while a response is under way ([Ready]);
    - [SDone]: all of a response of a known length is passed on.  Now the
      smaller run reads and writes it whole ([Completes]);
    - [SCut], [SEnd]: the server closed, and all that came from it was passed
      on ([http_response_forward_body] stops only when the buffer is empty);
    - [SLost], [SLost0]: [h1_send] drops its buffer after an error;
    - [SSent], [SGot], [SShut], [SCEof]: octets go out and arrive; HAProxy
      closes when its output is empty ([h1_shutw_conn]); the client sees it.

    Not here: content in chunks, and the loss of the connection to nginx
    without an orderly close.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec H1Ser HFOctets.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct HapState.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require HapForward HapMany HapSafe HapOutput HapOptions HapRules HapReads.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapRelay HapRespSrc HapRespOut CloseRules HapClose HapPtr RespCut RespEvents HccExpand HapInterim NgxInterim HccInterim.
From IVLife Require Import HapFeed HapFeedOut HccFeed HapNums NgxFate HccEarly HccClient HccTwoSeen RplyLook NgxShut.
From FvHttp Require Import Response.
From IVLife Require Import RespText HapFeedSrc RplyPart RplyPlus RplyCli.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section STREAM.
Variables (K : Type) (Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z) (rp : RProfile) (qs : list request).
Hypotheses (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation prog t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wire t := (i_wire (x_i (h_n K (t_e K t)))).
Local Abbreviation shut_n t := (Closed_w (h_n K (t_e K t))).
Local Abbreviation got t := (c_got (t_k K t)).


Local Abbreviation queue t a := (q_ic (s_q K (h_s K (t_e K t))) a).
Local Abbreviation plus := (plus K).
Local Abbreviation Pstep := (pstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation PRun := (plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation nR t := (length (l_R (h_l K (t_e K t)))).
Local Abbreviation nW t := (length (l_W (h_l K (t_e K t)))).

Record cur := Cur { cu_m : bytes; cu_h : ohead; cu_ka : bool; cu_a : nat; cu_k : nat }.
Inductive fate := Runs | Ended | Cut | Lost.
Record str := Str { st_p : plus; st_c : option cur; st_out : nat; st_got : nat; st_fate : fate; st_shut : bool; st_ceof : bool }.
Definition the_part (p : plus) (c : cur) : bytes := part (cu_ka c) (cu_h c) (waits (prog (pl_t K p))) (cu_k c).
Definition text (s : str) : bytes := p_out (prog (pl_t K (st_p s))) ++ match st_c s with Some c => the_part (st_p s) c | None => [] end.
Definition Whole (p : plus) : str := Str p None (pl_out K p) (length (got (pl_t K p))) Runs (pl_shut K p) (pl_ceof K p).

(** The connection to nginx is in a response to [m] for the stream object
    [a], the connection to the client is at [a] too and has written no final
    response for it, and nothing waits to be written before it. *)
Record Ready (t : two_st K) (a : nat) (m : bytes) : Prop := mkReady {
  rd_up : reading (prog t) = Some m;
  rd_put : exists st, HapBack.b_cur (p_back (prog t)) = Some st /\ HapBack.s_put st <> [];
  rd_back : p_bcur (prog t) = Some a;
  rd_front : p_fcur (prog t) = Some a /\ p_fsent (prog t) = false /\ p_fend (prog t) = false;
  rd_obj : exists rq, p_heap (prog t) a = Some (Strm_obj rq None);
  rd_queue : queue t a = [] }.
(** The head can be written as [HapRespOut] has it. *)
Definition Writes (h : ohead) : Prop := match oh_bound h with BLen n => forall b, length b = n -> Out_ok (whole h b) | BEnd => True end.
Definition ka_of (t : two_st K) (h : ohead) : bool := match oh_bound h with BLen _ => p_keep (prog t) | BEnd => false end.
Definition moved (c : cur) (k : nat) : cur := Cur (cu_m c) (cu_h c) (cu_ka c) (cu_a c) k.
(** Nothing of the response under way was read or written meanwhile. *)
Record Under (t t' : two_st K) (c : cur) : Prop := mkUnder {
  ud_ready : Ready t' (cu_a c) (cu_m c);
  ud_pos : p_pos (prog t') = p_pos (prog t); ud_out : p_out (prog t') = p_out (prog t); ud_keep : p_keep (prog t') = p_keep (prog t) }.
Inductive under_steps : plus -> plus -> Prop :=
| US0 p : under_steps p p
| USS p p' p'' : under_steps p p' -> Pstep p' p'' -> under_steps p p''.
(** The smaller run reads and writes the response whole, and comes to where
    the octets are. *)
Record Completes (p : plus) (c : cur) (out gt : nat) (p' : plus) : Prop := mkCompletes {
  cp_steps : under_steps p p';
  cp_text : p_out (prog (pl_t K p')) = p_out (prog (pl_t K p)) ++ the_part p c;
  cp_pos : p_pos (prog (pl_t K p')) = p_pos (prog (pl_t K p)) + oh_len (cu_h c) + cu_k c;
  cp_out : pl_out K p' = out; cp_got : length (got (pl_t K p')) = gt;
  cp_read : exists e, l_R (h_l K (t_e K (pl_t K p'))) = l_R (h_l K (t_e K (pl_t K p))) ++ [e] /\ ev_fin e = true;
  cp_wrote : exists e, l_W (h_l K (t_e K (pl_t K p'))) = l_W (h_l K (t_e K (pl_t K p))) ++ [(e, Some (nR (pl_t K p)))] /\ ev_fin e = true;
  cp_ngx : h_n K (t_e K (pl_t K p')) = h_n K (t_e K (pl_t K p)) /\ p_in (prog (pl_t K p')) = p_in (prog (pl_t K p)) /\ pl_eof K p' = pl_eof K p /\ h_c K (t_e K (pl_t K p')) = h_c K (t_e K (pl_t K p)) }.

Inductive fstep : str -> str -> Prop :=
| SWhole p p' : Pstep p p' -> fstep (Whole p) (Whole p')
| SOpen p a m h : Ready (pl_t K p) a m -> opens m (waits (prog (pl_t K p))) = Some h -> oh_len h <= pl_up K p -> Writes h -> pl_shut K p = false -> pl_ceof K p = false ->
    fstep (Whole p) (Str p (Some (Cur m h (ka_of (pl_t K p) h) a 0)) (pl_out K p) (length (got (pl_t K p))) Runs false false)
| SMore p c out gt k : cu_k c < k -> fits (cu_h c) (waits (prog (pl_t K p))) k -> oh_len (cu_h c) + k <= pl_up K p ->
    fstep (Str p (Some c) out gt Runs false false) (Str p (Some (moved c k)) out gt Runs false false)
| SUnder p p' c out gt f sh ce : Pstep p p' -> Under (pl_t K p) (pl_t K p') c -> pl_out K p' <= out -> length (got (pl_t K p')) <= gt -> pl_shut K p' = false ->
    fstep (Str p (Some c) out gt f sh ce) (Str p' (Some c) out gt f sh ce)
| SDone p c out gt n p' : oh_bound (cu_h c) = BLen n -> cu_k c = n -> Completes p c out gt p' -> pl_shut K p' = false -> pl_ceof K p' = false ->
    fstep (Str p (Some c) out gt Runs false false) (Whole p')
| SCut p c out gt n : oh_bound (cu_h c) = BLen n -> cu_k c < n -> pl_eof K p = true -> oh_len (cu_h c) + cu_k c = length (waits (prog (pl_t K p))) ->
    fstep (Str p (Some c) out gt Runs false false) (Str p (Some c) out gt Cut false false)
| SEnd p c out gt : oh_bound (cu_h c) = BEnd -> pl_eof K p = true -> oh_len (cu_h c) + cu_k c = length (waits (prog (pl_t K p))) ->
    fstep (Str p (Some c) out gt Runs false false) (Str p (Some c) out gt Ended false false)
| SLost p c out gt f : f <> Lost -> fstep (Str p (Some c) out gt f false false) (Str p (Some c) out gt Lost true false)
| SLost0 p : pl_shut K p = false -> fstep (Whole p) (Str p None (pl_out K p) (length (got (pl_t K p))) Lost true false)
| SSent p c out gt f z : out < z <= length (text (Str p (Some c) out gt f false false)) -> f <> Lost -> fstep (Str p (Some c) out gt f false false) (Str p (Some c) z gt f false false)
| SGot p o out gt f sh z : f <> Runs \/ o <> None -> gt < z <= out -> fstep (Str p o out gt f sh false) (Str p o out z f sh false)
| SShut p c out gt f : f = Cut \/ f = Ended -> out = length (text (Str p (Some c) out gt f false false)) -> fstep (Str p (Some c) out gt f false false) (Str p (Some c) out gt f true false)
| SCEof p o out f : f <> Runs -> fstep (Str p o out out f true false) (Str p o out out f true true).
Inductive frun : str -> Prop :=
| SR0 : frun (Whole (plus0 K Kq C B))
| SRS s s' : frun s -> fstep s s' -> frun s'.

(** ** The run that waits is one of these, and is under each of them (IV978) *)
Theorem waits_too p : PRun p -> frun (Whole p).
Proof. induction 1 as [|p p' _ IH S]; [constructor|]. eapply SRS; [exact IH|]. constructor. exact S. Qed.
Lemma under_run p p' : PRun p -> under_steps p p' -> PRun p'.
Proof. intros R U. induction U as [p|p p' p'' _ IH S]; [exact R|]. eapply PLS; [exact (IH R)|exact S]. Qed.
Theorem under s : frun s -> PRun (st_p s).
Proof.
  induction 1 as [|s s' _ IH S]; [constructor|]. destruct S; cbn [Whole st_p] in *; auto; try (eapply PLS; eassumption). eapply under_run; [exact IH|]. eapply cp_steps; eassumption.
Qed.

(** ** What holds in each state *)
Record Cur_ok (p : plus) (c : cur) : Prop := mkCurOk {
  co_ready : Ready (pl_t K p) (cu_a c) (cu_m c);
  co_head : opens (cu_m c) (waits (prog (pl_t K p))) = Some (cu_h c);
  co_fits : fits (cu_h c) (waits (prog (pl_t K p))) (cu_k c);
  co_look : oh_len (cu_h c) + cu_k c <= pl_up K p;
  co_writes : Writes (cu_h c); co_keep : cu_ka c = ka_of (pl_t K p) (cu_h c) }.
Record SInv (s : str) : Prop := mkSInv {
  si_run : PRun (st_p s);
  si_out : pl_out K (st_p s) <= st_out s /\ length (got (pl_t K (st_p s))) <= st_got s <= st_out s /\ st_out s <= length (text s);
  si_cur : forall c, st_c s = Some c -> Cur_ok (st_p s) c /\ pl_shut K (st_p s) = false;
  si_whole : st_c s = None -> st_fate s = Runs -> s = Whole (st_p s);
  si_shut : st_shut s = true -> st_c s = None \/ st_fate s = Lost \/ ((st_fate s = Cut \/ st_fate s = Ended) /\ st_out s = length (text s));
  si_ceof : st_ceof s = true -> st_shut s = true /\ st_got s = st_out s;
  si_lost : st_fate s = Lost -> st_shut s = true;
  si_cut : st_fate s = Cut -> exists c n, st_c s = Some c /\ oh_bound (cu_h c) = BLen n /\ cu_k c < n /\ pl_eof K (st_p s) = true /\ oh_len (cu_h c) + cu_k c = length (waits (prog (pl_t K (st_p s))));
  si_end : st_fate s = Ended -> exists c, st_c s = Some c /\ oh_bound (cu_h c) = BEnd /\ pl_eof K (st_p s) = true /\ oh_len (cu_h c) + cu_k c = length (waits (prog (pl_t K (st_p s)))) }.
Lemma whole_inv p : PRun p -> SInv (Whole p).
Proof.
  intros R. assert (A : Ahead K rp qs p) by (eapply ahead; eassumption). destruct A as [_ _ _ (O1 & O2) _ _ _ _ A9]. split; cbn [Whole st_p st_c st_out st_got st_fate st_shut st_ceof]; try discriminate; auto.
  - unfold text, Whole. cbn [st_p st_c]. rewrite app_nil_r. lia.
  - intros Q. destruct (A9 Q) as (Q1 & Q2). split; [exact Q1|]. rewrite Q2. pose proof (ah_shut K rp qs p) as X. assert (A : Ahead K rp qs p) by (eapply ahead; eassumption). destruct (X A Q1) as (_ & ->). reflexivity.
Qed.

(** ** A response under way, from state to state *)
Lemma under_grows p p' c : PRun p -> Pstep p p' -> Under (pl_t K p) (pl_t K p') c ->
  (exists y, waits (prog (pl_t K p')) = waits (prog (pl_t K p)) ++ y) /\ pl_up K p <= pl_up K p' /\ (pl_eof K p = true -> pl_eof K p' = true /\ waits (prog (pl_t K p')) = waits (prog (pl_t K p))).
Proof.
  intros R S [_ U2 _ _]. assert (Rt : TRun (pl_t K p)) by (eapply forgets_run; exact R).
  assert (G : exists y, p_in (prog (pl_t K p')) = p_in (prog (pl_t K p)) ++ y).
  { destruct (forgets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as [X|E]; [|exists []; rewrite E, app_nil_r; reflexivity]. assert (M : Moves (prog (pl_t K p)) (prog (pl_t K p'))) by (eapply prog_moves; eassumption). exact (mv_in _ _ M). }
  destruct G as (y & G). assert (Le : p_pos (prog (pl_t K p)) <= length (p_in (prog (pl_t K p)))) by (eapply places; eassumption).
  split; [exists y; unfold waits; rewrite U2, G; apply skipn_less; exact Le|]. split.
  - destruct S; cbn [pl_up pl_t] in *; try lia.
  - intros Q. assert (Q' : pl_eof K p' = true) by (destruct S; cbn [pl_eof] in *; congruence). split; [exact Q'|].
    assert (E1 : Closed_w (h_n K (t_e K (pl_t K p))) /\ p_in (prog (pl_t K p)) = wire (pl_t K p)) by (eapply eof_closed; eassumption). assert (R' : PRun p') by (eapply PLS; eassumption).
    assert (E2 : Closed_w (h_n K (t_e K (pl_t K p'))) /\ p_in (prog (pl_t K p')) = wire (pl_t K p')) by (eapply eof_closed; eassumption).
    assert (W : wire (pl_t K p') = wire (pl_t K p)).
    { destruct (forgets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as [X|E]; [|rewrite E; reflexivity]. assert (M : shut_n (pl_t K p) -> shut_n (pl_t K p') /\ wire (pl_t K p') = wire (pl_t K p)) by (eapply prog_moves; eassumption). exact (proj2 (M (proj1 E1))). }
    unfold waits. rewrite U2, (proj2 E2), W, (proj2 E1). reflexivity.
Qed.
Lemma cur_under p p' c : PRun p -> Pstep p p' -> Under (pl_t K p) (pl_t K p') c -> Cur_ok p c -> Cur_ok p' c /\ the_part p' c = the_part p c.
Proof.
  intros R S U [C1 C2 C3 C4 C5 C6]. destruct (under_grows _ _ _ R S U) as ((y & E) & Lu & _). destruct U as [U1 U2 U3 U4]. destruct (opens_more _ _ _ y C2) as (O1 & O2 & _). split; [split|].
  - exact U1.
  - rewrite E. exact O1.
  - rewrite E. apply fits_more; [lia|exact C3].
  - lia.
  - exact C5.
  - rewrite C6. unfold ka_of. rewrite U4. reflexivity.
  - unfold the_part. rewrite E. apply part_more; [lia|exact (proj1 C3)].
Qed.
Lemma part_length p c : Cur_ok p c -> length (the_part p c) = length (head_text (cu_ka c) (cu_h c)) + cu_k c.
Proof. intros [_ _ (C3 & _) _ _ _]. apply part_len. exact C3. Qed.

(** ** The end of a response of a known length *)
Lemma had_same s s' : s_f K s' = s_f K s -> had K B s' = had K B s.
Proof. unfold had. intros ->. reflexivity. Qed.
Lemma pstep_at t t' up up' eof out sh cl cl' ce : TStep t t' -> p_pos (prog t') + up' = p_pos (prog t) + up -> c_pos (t_k K t') + cl' = c_pos (t_k K t) + cl -> length (got t') <= out ->
  Pstep (Pl K t up eof out sh cl ce) (Pl K t' up' eof out sh cl' ce).
Proof. intros S E1 E2 L. replace up' with (p_pos (prog t) + up - p_pos (prog t')) by lia. replace cl' with (c_pos (t_k K t) + cl - c_pos (t_k K t')) by lia. apply PStep; [exact S|lia|lia|exact L]. Qed.
Theorem completes p c out gt n : PRun p -> Cur_ok p c -> oh_bound (cu_h c) = BLen n -> cu_k c = n -> pl_shut K p = false -> pl_ceof K p = false ->
  pl_out K p <= out <= length (p_out (prog (pl_t K p)) ++ the_part p c) -> length (got (pl_t K p)) <= gt <= out ->
  exists p', Completes p c out gt p' /\ pl_shut K p' = false /\ pl_ceof K p' = false.
Proof.
  intros R [[U1 (st & U2 & U2') U3 (U4 & U5 & U6) (rq & U7) U8] C2 (C3 & _) C4 C5 C6] Eb Ek Sh Ce Lo Lg.
  assert (Rt : TRun (pl_t K p)) by (eapply forgets_run; exact R). assert (Bs : Beside K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs (pl_t K p)) by (eapply beside; exact Rt). destruct Bs as [Er _ _ _].
  assert (Od : EOrder K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0 (gof K (t_e K (pl_t K p)))) by (eapply early_order; eassumption). destruct Od as [_ _ Oc _ _ Ow].
  assert (A : Ahead K rp qs p) by (eapply ahead; eassumption). pose proof (ah_out _ _ _ _ A) as Ao.
  destruct p as [t up eof o0 sh cl ce]. cbn [pl_t pl_up pl_eof pl_out pl_shut pl_cli pl_ceof] in *. subst sh ce. destruct t as [[c0 [f [p0 ic]] l r nx] num k0]. unfold p_of, gof in *. cbn [t_e t_n t_k h_c h_s h_l h_r h_n s_f s_q q_p q_ic g_c g_s g_l g_r g_n g_e] in *.
  destruct p0 as [hp wt fc bc fs fe kp bk rs i pos g z]. unfold reading, waits in *. cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out] in *. subst bc fc fs fe. rewrite U2 in U1. destruct rs; [discriminate U1|]. injection U1 as U1.
  set (x := skipn pos i) in *. set (h := cu_h c) in *. set (a := cu_a c) in *. rewrite Ek in *. unfold content in C3.
  destruct (opens_whole _ _ _ _ C2 Eb C3) as (Rd & Lt & Tx). cbv zeta in Rd, Lt, Tx. set (t0 := firstn (oh_len h + n) x) in *. set (rst := skipn (oh_len h + n) x) in *. set (b := firstn n (content h x)) in *.
  destruct (opens_more _ _ _ [] C2) as (_ & Lh & _). assert (Ex : x = t0 ++ rst) by (symmetry; apply firstn_skipn).
  assert (Lb : length b = n) by (unfold b, content; rewrite length_firstn; lia). unfold Writes in C5. fold h in C5. rewrite Eb in C5. specialize (C5 b Lb).
  destruct (opens_cut _ _ _ C2) as (_ & _ & _ & _ & _ & _ & (v & x1 & Pr)).
  assert (Kp : cu_ka c = kp) by (rewrite C6; unfold ka_of, p_of; cbn; fold h; rewrite Eb; reflexivity). unfold the_part, p_of in *. cbn [pl_t t_e h_s s_q q_p] in *. unfold waits in *. cbn [p_in p_pos p_out p_keep] in *. fold x h in Lo |- *. rewrite Ek, Kp in *.
  (* it is read *)
  set (p1 := P (upd hp a (Some (Strm_obj rq (Some (whole h b, oh_why h))))) wt (Some a) (Some a) false false kp bk true i (pos + length t0) g z).
  assert (S1 : HapPtr.pstep true K (noreq K (HapDemuxSem.quiet_stages K Kq C)) (P hp wt (Some a) (Some a) false false kp bk false i pos g z) p1).
  { assert (Sr := PResp true K (noreq K (HapDemuxSem.quiet_stages K Kq C)) hp wt (Some a) false false kp bk i pos g z a (Strm_obj rq None) st true t0 rst (whole h b) v (oh_why h) x1 U7 U2 U2'). apply Sr; [exact Ex|intros Q; rewrite Q in Lt; cbn in Lt; lia|rewrite U1; exact Rd|rewrite <- Ex; exact Pr]. }
  (* and written *)
  set (tx := hap_text kp (oh_why h) (whole h b)) in *. assert (Et : tx = part kp h x n) by apply Tx.
  set (p2 := P (upd (upd hp a (Some (Strm_obj rq (Some (whole h b, oh_why h))))) a (Some (Strm_obj rq None))) wt (Some a) (Some a) true false kp bk true i (pos + length t0) g (z ++ tx)).
  assert (S2 : HapPtr.pstep true K (noreq K (HapDemuxSem.quiet_stages K Kq C)) p1 p2) by (apply PPut; [apply upd_at|exact C5]).
  set (l1 := base_l (P hp wt (Some a) (Some a) false false kp bk false i pos g z) p1 l). set (l2 := base_l p1 p2 l1).
  assert (Nz : tx <> []) by discriminate. assert (Lz : 0 < length t0) by lia.
  assert (El1 : l_R l1 = l_R l ++ [Ev (now_up (P hp wt (Some a) (Some a) false false kp bk false i pos g z)) true (pos, pos + length t0)] /\ l_W l1 = l_W l /\ l_fin l1 a = Some (length (l_R l))).
  { unfold l1, base_l, p1. cbn [l_R l_W l_fin p_pos p_out p_heap p_bcur]. rewrite upd_at, Nat.eqb_refl, app_nil_r. cbn [so_ch]. destruct (Nat.eqb_spec (pos + length t0) pos); [lia|]. rewrite Nat.eqb_refl. auto. }
  destruct El1 as (R1 & W1 & F1).
  assert (El2 : l_R l2 = l_R l1 /\ l_W l2 = l_W l1 ++ [(Ev (now_cl p1) true (length z, length (z ++ tx)), Some (length (l_R l)))]).
  { unfold l2, base_l. cbn [l_R l_W]. change (p_pos p2) with (p_pos p1). change (p_fcur p1) with (Some a). change (p_out p2) with (z ++ tx). change (p_out p1) with z. cbv iota. rewrite Nat.eqb_refl, app_nil_r, F1. split; [reflexivity|]. destruct (Nat.eqb_spec (length (z ++ tx)) (length z)) as [Q|Q]; [rewrite length_app in Q; destruct tx; [congruence|cbn in Q; lia]|reflexivity]. }
  destruct El2 as (R2 & W2).
  set (e1 := Est K c0 (Sst K f (Q p1 (live p1 ic))) l1 r nx). set (e2 := Est K c0 (Sst K f (Q p2 (live p2 (live p1 ic)))) l2 r nx).
  set (T0 := T2 K (Est K c0 (Sst K f (Q (P hp wt (Some a) (Some a) false false kp bk false i pos g z) ic)) l r nx) num k0) in *.
  assert (X1 : exists num1, TStep T0 (T2 K e1 num1 k0)).
  { eexists. apply TProg. apply EHap; [apply COther; [exact S1|intros _ Q; discriminate Q]|rewrite (had_same (Sst K f (Q (P hp wt (Some a) (Some a) false false kp bk false i pos g z) ic))) by reflexivity; exact Oc|exact Ow]. }
  destruct X1 as (num1 & X1).
  assert (X2 : exists num2, TStep (T2 K e1 num1 k0) (T2 K e2 num2 k0)).
  { eexists. apply TProg. apply EHap; [apply COther; [exact S2|intros _ _ a' Q; cbn in Q; injection Q as <-; unfold live, p1; cbn [p_heap]; rewrite upd_at; exact U8]|rewrite (had_same (Sst K f (Q (P hp wt (Some a) (Some a) false false kp bk false i pos g z) ic))) by reflexivity; exact Oc|exact Ow]. }
  destruct X2 as (num2 & X2).
  assert (Lo' : out <= length (z ++ tx)) by (rewrite Et; tauto).
  assert (Y1 : Pstep (Pl K T0 up eof o0 false cl false) (Pl K (T2 K e1 num1 k0) (pos + up - (pos + length t0)) eof o0 false cl false)).
  { apply pstep_at; [exact X1|unfold p_of; cbn; lia|cbn; lia|cbn; lia]. }
  set (up1 := pos + up - (pos + length t0)) in *.
  assert (Y2 : Pstep (Pl K (T2 K e1 num1 k0) up1 eof o0 false cl false) (Pl K (T2 K e2 num2 k0) up1 eof o0 false cl false)).
  { apply pstep_at; [exact X2|unfold p_of; cbn; lia|cbn; lia|cbn; lia]. }
  assert (Y3 : under_steps (Pl K T0 up eof o0 false cl false) (Pl K (T2 K e2 num2 k0) up1 eof out false cl false)).
  { pose proof (USS _ _ _ (USS _ _ _ (US0 _) Y1) Y2) as Q. destruct (Nat.eq_dec o0 out) as [<-|Ne]; [exact Q|]. eapply USS; [exact Q|]. apply PSent. change (o0 < out <= length (z ++ tx)). lia. }
  assert (Y4 : exists k1 cl1, under_steps (Pl K T0 up eof o0 false cl false) (Pl K (T2 K e2 num2 k1) up1 eof out false cl1 false) /\ length (c_got k1) = gt).
  { destruct (Nat.eq_dec (length (c_got k0)) gt) as [Eg|Ne]; [exists k0, cl; auto|].
    assert (Og : exists w, z = c_got k0 ++ w) by (assert (Q : starts (c_got k0) z) by (assert (Bs : Beside K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs T0) by (eapply beside; exact Rt); destruct Bs as [_ _ _ Q]; exact Q); exact Q). destruct Og as (w & Ez).
    set (y := firstn (gt - length (c_got k0)) (w ++ tx)). assert (Ly : length (c_got k0 ++ y) = gt) by (unfold y; rewrite length_app, length_firstn, length_app; rewrite Ez, !length_app in Lo'; lia).
    exists (Cli (c_got k0 ++ y) (c_log k0)), cl. split; [|exact Ly]. eapply USS; [exact Y3|].
    apply pstep_at; [|reflexivity|destruct k0; reflexivity|cbn [t_k c_got]; lia].
    apply TRecv. unfold HccFeed.out_of. change (starts (c_got k0 ++ y) (z ++ tx)). exists (skipn (gt - length (c_got k0)) (w ++ tx)). rewrite Ez, <- !app_assoc. unfold y. now rewrite firstn_skipn. }
  destruct Y4 as (k1 & cl1 & Y4 & Eg). exists (Pl K (T2 K e2 num2 k1) up1 eof out false cl1 false). split; [|auto].
  split; unfold p_of; cbn [pl_t pl_out pl_eof t_e t_k h_s h_l h_n h_c s_q q_p p_out p_pos p_in]; auto.
  - change (z ++ tx = z ++ part (cu_ka c) h x (cu_k c)). rewrite Ek, Kp, <- Et. reflexivity.
  - change (pos + length t0 = pos + oh_len h + cu_k c). lia.
  - change (exists e, l_R l2 = l_R l ++ [e] /\ ev_fin e = true). rewrite R2, R1. eexists. split; reflexivity.
  - change (exists e, l_W l2 = l_W l ++ [(e, Some (length (l_R l)))] /\ ev_fin e = true). rewrite W2, W1. eexists. split; reflexivity.
Qed.

(** ** Each reachable state (IV973, IV977) *)
Lemma text_with p c o g f sh ce : text (Str p (Some c) o g f sh ce) = p_out (prog (pl_t K p)) ++ the_part p c.
Proof. reflexivity. Qed.
Theorem inv s : frun s -> SInv s.
Proof.
  induction 1 as [|s s' R I S]; [apply whole_inv; constructor|]. pose proof (under s R) as Ru. destruct S.
  - apply whole_inv. eapply PLS; [exact Ru|eassumption].
  - (* the head *) destruct I as [I1 (I2 & I3 & I4) _ _ _ _ _ _ _]. unfold text in I4. cbn [Whole st_p st_c st_out st_got st_fate st_shut st_ceof] in *. rewrite app_nil_r in I4.
    split; cbn [st_p st_c st_out st_got st_fate st_shut st_ceof]; try discriminate; auto.
    + rewrite text_with, length_app. lia.
    + intros c [= <-]. split; [|assumption]. split; cbn [cu_m cu_h cu_ka cu_a cu_k]; auto; [|rewrite Nat.add_0_r; assumption]. split; [lia|]. destruct (oh_bound h); [lia|exact Logic.I].
  - (* more content *) destruct I as [I1 (I2 & I3 & I4) I5 _ _ _ _ _ _]. cbn [st_p st_c st_out st_got st_fate st_shut st_ceof] in *. destruct (I5 c eq_refl) as ([C1 C2 C3 C4 C5 C6] & Sh).
    assert (Cn : Cur_ok p (moved c k)) by (split; cbn [moved cu_m cu_h cu_ka cu_a cu_k]; auto).
    split; cbn [st_p st_c st_out st_got st_fate st_shut st_ceof]; try discriminate; auto.
    + rewrite text_with, length_app in *. rewrite (part_length p c) in I4 by (split; assumption). rewrite (part_length p _ Cn). cbn [moved cu_ka cu_h cu_k]. lia.
    + intros c' [= <-]. auto.
  - (* the others *) destruct I as [I1 (I2 & I3 & I4) I5 I6 I7 I8 I9 I10 I11]. cbn [st_p st_c st_out st_got st_fate st_shut st_ceof] in *. destruct (I5 c eq_refl) as (Oc & Sh). destruct (cur_under p p' c Ru H H0 Oc) as (Oc' & Ep). destruct (under_grows p p' c Ru H H0) as (_ & _ & Eo).
    assert (Et : text (Str p' (Some c) out gt f sh ce) = text (Str p (Some c) out gt f sh ce)) by (rewrite !text_with, Ep, (ud_out _ _ _ H0); reflexivity).
    split; cbn [st_p st_c st_out st_got st_fate st_shut st_ceof]; auto.
    + eapply PLS; eassumption.
    + rewrite Et. lia.
    + intros c' [= <-]. auto.
    + discriminate.
    + rewrite Et. exact I7.
    + intros Q. destruct (I10 Q) as (c' & n & [= <-] & Q2 & Q3 & Q4 & Q5). destruct (Eo Q4) as (Q6 & ->). exists c, n. auto.
    + intros Q. destruct (I11 Q) as (c' & [= <-] & Q2 & Q4 & Q5). destruct (Eo Q4) as (Q6 & ->). exists c. auto.
  - (* whole *) apply whole_inv. eapply under_run; [exact Ru|]. eapply cp_steps; eassumption.
  - destruct I as [I1 I2 I5 _ _ _ _ _ _]. split; cbn [st_p st_c st_out st_got st_fate st_shut st_ceof] in *; try discriminate; auto. intros _. exists c, n. auto.
  - destruct I as [I1 I2 I5 _ _ _ _ _ _]. split; cbn [st_p st_c st_out st_got st_fate st_shut st_ceof] in *; try discriminate; auto. intros _. exists c. auto.
  - destruct I as [I1 I2 I5 _ _ _ _ _ _]. split; cbn [st_p st_c st_out st_got st_fate st_shut st_ceof] in *; try discriminate; auto.
  - destruct I as [I1 I2 _ _ _ _ _ _ _]. split; cbn [Whole st_p st_c st_out st_got st_fate st_shut st_ceof] in *; try discriminate; auto.
  - destruct I as [I1 (I2 & I3 & I4) I5 _ _ _ _ I10 I11]. split; cbn [st_p st_c st_out st_got st_fate st_shut st_ceof] in *; try discriminate; auto. rewrite text_with in *. lia.
  - destruct I as [I1 (I2 & I3 & I4) I5 I6 I7 I8 I9 I10 I11]. split; cbn [st_p st_c st_out st_got st_fate st_shut st_ceof] in *; try discriminate; auto.
    + change (text (Str p o out z f sh false)) with (text (Str p o out gt f sh false)). lia.
    + intros -> ->. exfalso. destruct H as [Q|Q]; apply Q; reflexivity.
  - destruct I as [I1 I2 I5 _ _ _ _ I10 I11]. split; cbn [st_p st_c st_out st_got st_fate st_shut st_ceof] in *; try discriminate; auto.
  - destruct I as [I1 I2 I5 _ I7 _ I9 I10 I11]. split; cbn [st_p st_c st_out st_got st_fate st_shut st_ceof] in *; auto. intros _ Q. contradiction.
Qed.

(** ** Nothing that happened is undone (IV975, IV977)

    [Later s s']: what [s] had made, sent and delivered, [s'] has, at the
    same places. *)
Record Later (s s' : str) : Prop := mkLater {
  lt_text : exists y, text s' = text s ++ y /\ (st_fate s <> Runs -> y = []);
  lt_out : st_out s <= st_out s' /\ (st_shut s = true -> st_out s' = st_out s);
  lt_got : st_got s <= st_got s' /\ (st_ceof s = true -> st_got s' = st_got s);
  lt_fate : (st_fate s <> Runs -> st_fate s' = st_fate s \/ st_fate s' = Lost) /\ (st_fate s = Lost -> st_fate s' = Lost);
  lt_ends : (st_shut s = true -> st_shut s' = true) /\ (st_ceof s = true -> st_ceof s' = true) }.
Lemma later_refl s : Later s s.
Proof. split; auto. exists []. rewrite app_nil_r. auto. Qed.
Lemma later_trans s s1 s2 : Later s s1 -> Later s1 s2 -> Later s s2.
Proof.
  intros [(y & E1 & Y1) (A1 & A2) (A3 & A4) (A5 & A6) (A7 & A8)] [(z & E2 & Z1) (D1 & D2) (D3 & D4) (D5 & D6) (D7 & D8)].
  assert (Fr : st_fate s <> Runs -> st_fate s1 <> Runs) by (intros Q; destruct (A5 Q) as [X|X]; rewrite X; [exact Q|discriminate]).
  split.
  - exists (y ++ z). rewrite E2, E1, app_assoc. split; [reflexivity|]. intros Q. rewrite (Y1 Q), (Z1 (Fr Q)). reflexivity.
  - split; [lia|]. intros Q. rewrite (D2 (A7 Q)). auto.
  - split; [lia|]. intros Q. rewrite (D4 (A8 Q)). auto.
  - split; [|auto]. intros Q. destruct (D5 (Fr Q)) as [X|X]; [|auto]. destruct (A5 Q) as [X'|X']; [left; congruence|right; auto].
  - auto.
Qed.
Theorem step_later s s' : frun s -> fstep s s' -> Later s s'.
Proof.
  intros R S. pose proof (inv s R) as I. pose proof (under s R) as Ru. pose proof (inv s' (SRS _ _ R S)) as I'. destruct S; cbn [Whole st_p] in Ru.
  - (* a step of the smaller run *) assert (Rt : TRun (pl_t K p)) by (eapply forgets_run; exact Ru).
    assert (G : (exists y, p_out (prog (pl_t K p')) = p_out (prog (pl_t K p)) ++ y) /\ exists y, got (pl_t K p') = got (pl_t K p) ++ y).
    { destruct (forgets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [X|E]; [|rewrite E; split; exists []; rewrite app_nil_r; reflexivity]. split.
      - assert (M : Moves (prog (pl_t K p)) (prog (pl_t K p'))) by (eapply prog_moves; eassumption). destruct M as [_ (b & Eb & _) _]. eauto.
      - destruct X; cbn [t_k]; [exists []; rewrite app_nil_r; reflexivity|eexists; reflexivity|]. destruct H0. exists []. cbn. rewrite app_nil_r. reflexivity. }
    destruct G as ((y & Ey) & (z & Ez)). assert (Lo : pl_out K p <= pl_out K p') by (destruct H; cbn [pl_out]; lia).
    split; cbn [Whole st_out st_got st_fate st_shut st_ceof].
    + exists y. unfold text, Whole. cbn [st_p st_c]. rewrite !app_nil_r. split; [exact Ey|intros Q; exfalso; apply Q; reflexivity].
    + split; [exact Lo|]. intros Q. assert (X : pl_shut K p' = true /\ p_out (prog (pl_t K p')) = p_out (prog (pl_t K p)) /\ pl_out K p' = pl_out K p) by (eapply shut_stays; eassumption). exact (proj2 (proj2 X)).
    + rewrite Ez, length_app. split; [lia|]. intros Q. assert (Q' : pl_ceof K p' = true) by (destruct H; cbn [pl_ceof] in *; congruence).
      assert (A : Ahead K rp qs p) by (eapply ahead; eassumption). assert (A' : Ahead K rp qs p') by (eapply ahead; [..|eapply PLS; eassumption]; eassumption). destruct (ah_ceof _ _ _ _ A Q) as (Qs & E1), (ah_ceof _ _ _ _ A' Q') as (_ & E2).
      assert (X : pl_shut K p' = true /\ p_out (prog (pl_t K p')) = p_out (prog (pl_t K p)) /\ pl_out K p' = pl_out K p) by (eapply shut_stays; eassumption). rewrite Ez, (proj1 (proj2 X)), <- E1 in E2. apply (f_equal (@length _)) in E2. rewrite length_app in E2. lia.
    + split; [intros Q; exfalso; apply Q; reflexivity|discriminate].
    + split; [intros Q; assert (X : pl_shut K p' = true /\ p_out (prog (pl_t K p')) = p_out (prog (pl_t K p)) /\ pl_out K p' = pl_out K p) by (eapply shut_stays; eassumption); exact (proj1 X)|intros Q; destruct H; cbn [pl_ceof] in *; congruence].
  - split; cbn [Whole st_out st_got st_fate st_shut st_ceof]; auto; [|split; intros Q; congruence]. unfold text, Whole. cbn [st_p st_c]. rewrite (app_nil_r (p_out (prog (pl_t K p)))). eexists. split; [reflexivity|intros Q; exfalso; apply Q; reflexivity].
  - split; cbn [st_out st_got st_fate st_shut st_ceof]; auto. rewrite !text_with. unfold the_part. cbn [moved cu_ka cu_h cu_k]. rewrite (part_on (cu_ka c) (cu_h c) (waits (prog (pl_t K p))) (cu_k c) k) by lia. rewrite app_assoc. eexists. split; [reflexivity|intros Q; exfalso; apply Q; reflexivity].
  - split; cbn [st_out st_got st_fate st_shut st_ceof]; auto. destruct (si_cur _ I c eq_refl) as (Oc & _). cbn [st_p] in Oc. destruct (cur_under p p' c Ru H H0 Oc) as (_ & Ep). exists []. rewrite app_nil_r, !text_with, Ep, (ud_out _ _ _ H0). auto.
  - destruct H1 as [_ X _ Eo Eg _ _ _]. split; cbn [Whole st_out st_got st_fate st_shut st_ceof]; [|split; [lia|discriminate]|split; [lia|discriminate]|split; [intros Q; exfalso; apply Q; reflexivity|discriminate]|split; discriminate].
    exists []. unfold text at 1, Whole. cbn [st_p st_c]. rewrite text_with, !app_nil_r. auto.
  - split; cbn [st_out st_got st_fate st_shut st_ceof]; auto; [exists []; rewrite app_nil_r; auto|split; [intros Q; exfalso; apply Q; reflexivity|discriminate]].
  - split; cbn [st_out st_got st_fate st_shut st_ceof]; auto; [exists []; rewrite app_nil_r; auto|split; [intros Q; exfalso; apply Q; reflexivity|discriminate]].
  - split; cbn [st_out st_got st_fate st_shut st_ceof]; auto. exists []. rewrite app_nil_r. auto.
  - split; cbn [Whole st_out st_got st_fate st_shut st_ceof]; [exists []; rewrite app_nil_r; auto|auto|auto|split; [intros Q; exfalso; apply Q; reflexivity|discriminate]|split; [auto|]]. intros Q. destruct (si_ceof _ I Q) as (X & _). cbn [Whole st_shut] in X. congruence.
  - split; cbn [st_out st_got st_fate st_shut st_ceof]; auto; [exists []; rewrite app_nil_r; auto|split; [lia|discriminate]].
  - split; cbn [st_out st_got st_fate st_shut st_ceof]; auto; [exists []; rewrite app_nil_r; auto|split; [lia|discriminate]].
  - split; cbn [st_out st_got st_fate st_shut st_ceof]; auto. exists []. rewrite app_nil_r. auto.
  - split; cbn [st_out st_got st_fate st_shut st_ceof]; auto. exists []. rewrite app_nil_r. auto.
Qed.
Inductive fsteps : str -> str -> Prop :=
| FS0 s : fsteps s s
| FSS s s' s'' : fsteps s s' -> fstep s' s'' -> fsteps s s''.
Lemma fsteps_run s s' : frun s -> fsteps s s' -> frun s'.
Proof. intros R F. induction F as [s|s s' s'' _ IH S]; [exact R|]. eapply SRS; [exact (IH R)|exact S]. Qed.
Theorem delivered_stays s s' : frun s -> fsteps s s' -> Later s s'.
Proof.
  intros R F. induction F as [s|s s' s'' F IH S]; [apply later_refl|]. eapply later_trans; [exact (IH R)|]. apply step_later; [exact (fsteps_run _ _ R F)|exact S].
Qed.

(** ** Where an octet was made, and what was there then (IV974)

    [Made s0 s1 z o]: the step from [s0] to [s1] made the octet [o] at the
    place [z] of the output: in the run that waits; as the head, when that
    of the server was read; or as content, copied from a place of what came
    from the server that the parser had looked at before the step. *)
Inductive Made : str -> str -> nat -> Byte.byte -> Prop :=
| MWhole p p' z o : Pstep p p' -> Made (Whole p) (Whole p') z o
| MHead p a m h out gt z o : Ready (pl_t K p) a m -> opens m (waits (prog (pl_t K p))) = Some h -> oh_len h <= pl_up K p ->
    nth_error (head_text (ka_of (pl_t K p) h) h) z = Some o ->
    Made (Whole p) (Str p (Some (Cur m h (ka_of (pl_t K p) h) a 0)) out gt Runs false false) (length (p_out (prog (pl_t K p))) + z) o
| MCopy p c k out gt i o : cu_k c <= i < k -> oh_len (cu_h c) + i < pl_up K p ->
    nth_error (p_in (prog (pl_t K p))) (p_pos (prog (pl_t K p)) + oh_len (cu_h c) + i) = Some o ->
    nth_error (wire (pl_t K p)) (p_pos (prog (pl_t K p)) + oh_len (cu_h c) + i) = Some o ->
    Made (Str p (Some c) out gt Runs false false) (Str p (Some (moved c k)) out gt Runs false false)
      (length (p_out (prog (pl_t K p))) + length (head_text (cu_ka c) (cu_h c)) + i) o.
Lemma nth_more {T} (x y : list T) z o : nth_error (x ++ y) z = Some o -> nth_error x z = Some o \/ length x <= z.
Proof. intros H. destruct (Nat.lt_ge_cases z (length x)); [left; now rewrite nth_error_app1 in H|right; assumption]. Qed.
Lemma in_wire p : PRun p -> starts (p_in (prog (pl_t K p))) (wire (pl_t K p)).
Proof.
  intros R. assert (Rt : TRun (pl_t K p)) by (eapply forgets_run; exact R).
  assert (Bs : Beside K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs (pl_t K p)) by (eapply beside; exact Rt). destruct Bs as [Er _ _ _].
  assert (Od : EOrder K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0 (gof K (t_e K (pl_t K p)))) by (eapply early_order; eassumption). destruct Od as [_ _ _ _ _ Ow]. exact Ow.
Qed.
Theorem step_makes s s' z o : frun s -> fstep s s' -> nth_error (text s') z = Some o -> nth_error (text s) z = Some o \/ (length (text s) <= z /\ Made s s' z o).
Proof.
  intros R S H. pose proof (step_later s s' R S) as [(y & E & _) _ _ _ _]. pose proof H as H'. rewrite E in H'. destruct (nth_more _ _ _ _ H') as [G|L]; [left; exact G|]. right. split; [exact L|].
  pose proof (inv s R) as I. pose proof (under s R) as Ru. assert (Lt : z < length (text s')) by (apply nth_error_Some; congruence). destruct S; try (exfalso; exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ L Lt))).
  - constructor. assumption.
  - rewrite text_with in H. unfold the_part, part in H. cbn [cu_ka cu_h cu_k firstn] in H. rewrite app_nil_r in H. unfold text, Whole in L. cbn [st_p st_c] in L. rewrite app_nil_r in L. rewrite nth_error_app2 in H by exact L.
    replace z with (length (p_out (prog (pl_t K p))) + (z - length (p_out (prog (pl_t K p))))) by lia. econstructor; eassumption.
  - destruct (si_cur _ I c eq_refl) as (Oc & _). cbn [st_p] in Oc. rewrite text_with, length_app, (part_length p c Oc) in L. rewrite text_with, nth_error_app2 in H by lia. unfold the_part in H. cbn [moved cu_ka cu_h cu_k] in H.
    destruct (part_at _ _ _ _ _ _ H) as [(Q & _)|(i & Ei & Li & Hi)]; [lia|].
    replace z with (length (p_out (prog (pl_t K p))) + length (head_text (cu_ka c) (cu_h c)) + i) by lia.
    assert (Hin : nth_error (p_in (prog (pl_t K p))) (p_pos (prog (pl_t K p)) + oh_len (cu_h c) + i) = Some o) by (unfold waits in Hi; rewrite nth_error_skipn in Hi; rewrite <- Hi; f_equal; lia).
    constructor; [lia|lia|exact Hin|]. destruct (in_wire p Ru) as (w & Ew). rewrite Ew, nth_error_app1; [exact Hin|]. apply nth_error_Some. congruence.
  - exfalso. destruct (si_cur _ I c eq_refl) as (Oc & _). cbn [st_p] in Oc. destruct (cur_under p p' c Ru H0 H1 Oc) as (_ & Ep). rewrite text_with, Ep, (ud_out _ _ _ H1) in H. rewrite text_with in L. assert (Q : z < length (p_out (prog (pl_t K p)) ++ the_part p c)) by (apply nth_error_Some; congruence). lia.
  - exfalso. destruct H2 as [_ X _ _ _ _ _ _]. unfold text, Whole in H. cbn [st_p st_c] in H. rewrite app_nil_r, X in H. rewrite text_with in L. assert (Q : z < length (p_out (prog (pl_t K p)) ++ the_part p c)) by (apply nth_error_Some; congruence). lia.
Qed.
(** For each octet of the output of a reachable state there is a run to that
    state with a step that made it, and what it is made of was there before
    that step.  Not shown: that each given run to the state has one such
    step only.  [MWhole] says only which step of the smaller run it was. *)
Theorem made_at s z o : frun s -> nth_error (text s) z = Some o -> exists s0 s1, frun s0 /\ fstep s0 s1 /\ fsteps s1 s /\ length (text s0) <= z /\ nth_error (text s1) z = Some o /\ Made s0 s1 z o.
Proof.
  intros R. induction R as [|s s' R IH S]; intros H; [destruct z; discriminate H|].
  destruct (step_makes s s' z o R S H) as [G|(L & M)].
  - destruct (IH G) as (s0 & s1 & R0 & S0 & F & L & H1 & M). exists s0, s1. repeat (split; [assumption|]). split; [eapply FSS; eassumption|]. auto.
  - exists s, s'. repeat (split; [assumption|]). split; [constructor|]. auto.
Qed.
(** So for each octet that the client has. *)
Theorem got_from s z o : frun s -> z < st_got s -> nth_error (text s) z = Some o -> z < st_out s /\ exists s0 s1, frun s0 /\ fstep s0 s1 /\ fsteps s1 s /\ Made s0 s1 z o.
Proof. intros R L H. destruct (si_out _ (inv s R)) as (_ & Lg & _). split; [lia|]. destruct (made_at s z o R H) as (s0 & s1 & R0 & S0 & F & _ & _ & M). exists s0, s1. auto. Qed.

(** ** What was decided at the head stays (IV974, IV975)

    [SOpen] is the moment at which HAProxy decides whose response it is and
    how it is delimited.  While the response is under way nothing of that
    changes; when it is complete, the log of the smaller run has it with the
    number that the read response had then. *)
Definition same_src (c c' : cur) : Prop := cu_m c' = cu_m c /\ cu_h c' = cu_h c /\ cu_ka c' = cu_ka c /\ cu_a c' = cu_a c /\ cu_k c <= cu_k c'.
Theorem decided_stays s s' c : frun s -> fstep s s' -> st_c s = Some c ->
  (exists c', st_c s' = Some c' /\ same_src c c' /\ p_pos (prog (pl_t K (st_p s'))) = p_pos (prog (pl_t K (st_p s))) /\ p_out (prog (pl_t K (st_p s'))) = p_out (prog (pl_t K (st_p s)))) \/
  (st_c s' = None /\ st_fate s' = Runs /\ exists out gt, Completes (st_p s) c out gt (st_p s')).
Proof.
  assert (Sm : forall x, same_src x x) by (intros x; unfold same_src; repeat (split; [reflexivity|]); lia).
  intros R S E. destruct S; cbn [Whole st_c st_p st_fate] in *; try discriminate E;
    try (left; exists c; split; [exact E|]; split; [apply Sm|]; split; reflexivity).
  - left. injection E as <-. exists (moved c0 k). split; [reflexivity|]. split; [|split; reflexivity]. unfold same_src. cbn [moved cu_m cu_h cu_ka cu_a cu_k]. repeat (split; [reflexivity|]). lia.
  - left. injection E as <-. exists c0. split; [reflexivity|]. split; [apply Sm|]. split; [exact (ud_pos _ _ _ H0)|exact (ud_out _ _ _ H0)].
  - right. injection E as <-. split; [reflexivity|]. split; [reflexivity|]. exists out, gt. assumption.
Qed.

(** ** What the client can tell (IV976, IV977) *)
Definition from_start (s : str) : bytes := skipn (length (p_out (prog (pl_t K (st_p s))))) (firstn (st_got s) (text s)).
Definition Head_ok (m : bytes) (h : ohead) : Prop :=
  200 <= oh_code h < 600 /\ reason_ok (put_reason (oh_code h) (oh_why h)) = true /\ tunnel m (oh_code h) = false /\ (forall ka, forallb field_ok (put_fields ka (whole h [])) = true) /\
  match oh_bound h with
  | BLen n => forall ka b, length b = n -> if no_body m (oh_code h) then b = [] else field_values s_content_length (put_fields ka (whole h [])) <> [] /\ cl_ok (put_fields ka (whole h [])) b = true
  | BEnd => no_body m (oh_code h) = false /\ field_values s_content_length (put_fields false (whole h [])) = [] end.
Lemma part_text ka h b : head_text ka h ++ b = resp_text (oh_code h) (put_reason (oh_code h) (oh_why h)) (put_fields ka (whole h [])) b.
Proof. rewrite <- text_split. reflexivity. Qed.
Lemma start_is s c : frun s -> st_c s = Some c -> from_start s = firstn (st_got s - length (p_out (prog (pl_t K (st_p s))))) (the_part (st_p s) c).
Proof.
  intros R E. unfold from_start, text. rewrite E, firstn_app. set (a := p_out (prog (pl_t K (st_p s)))). destruct (Nat.le_gt_cases (length a) (st_got s)) as [L|L].
  - rewrite firstn_all2 by exact L. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  - replace (st_got s - length a) with 0 by lia. cbn [firstn]. rewrite app_nil_r. apply skipn_all2. rewrite length_firstn. lia.
Qed.
(** A response that ends with the connection: what the client has of it
    reads, after the close, as a whole response, however much is missing;
    before the close it has no end.  When it was [Ended] and the client saw
    the close, nothing of what nginx sent is missing. *)
Theorem until_reads s c : frun s -> st_c s = Some c -> oh_bound (cu_h c) = BEnd -> Head_ok (cu_m c) (cu_h c) ->
  length (p_out (prog (pl_t K (st_p s)))) + length (head_text (cu_ka c) (cu_h c)) <= st_got s ->
  exists j, j <= cu_k c /\ st_got s = length (p_out (prog (pl_t K (st_p s)))) + length (head_text (cu_ka c) (cu_h c)) + j /\
    (exists r, Response.Resp rstrict true (cu_m c) (from_start s) r [] CClose /\ rsp_status r = oh_code (cu_h c) /\ rsp_body r = firstn j (content (cu_h c) (waits (prog (pl_t K (st_p s)))))) /\
    (forall rp0 v rest k, ~ Response.Resp rp0 false (cu_m c) (from_start s) v rest k) /\
    (st_fate s = Ended -> st_ceof s = true -> firstn j (content (cu_h c) (waits (prog (pl_t K (st_p s))))) = content (cu_h c) (waits (prog (pl_t K (st_p s))))).
Proof.
  intros R E Eb (H1 & H2 & H3 & H4 & H5) Lg. rewrite Eb in H5. destruct H5 as (H5 & H6). pose proof (inv s R) as I. destruct (si_cur _ I c E) as (Oc & _). destruct (si_out _ I) as (_ & (_ & Lo) & Lt).
  assert (Ek : cu_ka c = false) by (rewrite (co_keep _ _ Oc); unfold ka_of; rewrite Eb; reflexivity). pose proof (part_length _ _ Oc) as Pl. unfold text in Lt. rewrite E, length_app, Pl in Lt.
  set (a := length (p_out (prog (pl_t K (st_p s))))) in *. set (hl := length (head_text (cu_ka c) (cu_h c))) in *. set (x := waits (prog (pl_t K (st_p s)))) in *. pose (j := st_got s - (a + hl)). exists j.
  assert (Ef : from_start s = resp_text (oh_code (cu_h c)) (put_reason (oh_code (cu_h c)) (oh_why (cu_h c))) (put_fields false (whole (cu_h c) [])) (firstn j (content (cu_h c) x))).
  { rewrite (start_is s c R E). fold a. unfold the_part, part. fold x. rewrite firstn_app. fold hl. rewrite firstn_all2 by (fold hl; lia). rewrite firstn_firstn, <- part_text, <- Ek. do 2 f_equal. unfold j. lia. }
  split; [unfold j; lia|]. split; [unfold j; lia|]. rewrite Ef. split; [|split].
  - eexists. split; [apply until_closed; auto|]. { apply HapRespOut.put_no_te. } split; reflexivity.
  - intros rp0 v rest k. apply until_open; auto. apply HapRespOut.put_no_te.
  - intros Q1 Q2. destruct (si_ceof _ I Q2) as (Q3 & Q4). destruct (si_end _ I Q1) as (c' & Ec & _ & _ & Q5). rewrite E in Ec. injection Ec as <-. fold x in Q5.
    destruct (si_shut _ I Q3) as [Q|[Q|(_ & Q)]]; [congruence|congruence|]. unfold text in Q. rewrite E, length_app, Pl in Q. fold a in Q. apply firstn_all2. unfold content. rewrite length_skipn. unfold j. lia.
Qed.
(** A response with a length, of which something is missing: nothing that
    the client has of it reads as a response, before or after the close. *)
Theorem missing_told s c n : frun s -> st_c s = Some c -> oh_bound (cu_h c) = BLen n -> Head_ok (cu_m c) (cu_h c) ->
  st_got s < length (p_out (prog (pl_t K (st_p s)))) + length (head_text (cu_ka c) (cu_h c)) + n ->
  forall rp0 eof v rest k, ~ Response.Resp rp0 eof (cu_m c) (from_start s) v rest k.
Proof.
  intros R E Eb (H1 & H2 & H3 & H4 & H5) Lg rp0 eof v rest k. rewrite Eb in H5. pose proof (inv s R) as I. destruct (si_cur _ I c E) as (Oc & _). pose proof (part_length _ _ Oc) as Pl. pose proof (co_fits _ _ Oc) as (F1 & F2). rewrite Eb in F2.
  rewrite (start_is s c R E). set (a := length (p_out (prog (pl_t K (st_p s))))) in *. unfold the_part, part. set (x := waits (prog (pl_t K (st_p s)))) in *.
  set (b := firstn (cu_k c) (content (cu_h c) x)). set (pad := repeat Byte.x00 (n - cu_k c)). assert (Lb : length (b ++ pad) = n) by (unfold b, pad; rewrite length_app, length_firstn, repeat_length; lia).
  assert (Lh : length (head_text (cu_ka c) (cu_h c) ++ b) = length (head_text (cu_ka c) (cu_h c)) + cu_k c) by (unfold b; rewrite length_app, length_firstn; lia).
  assert (X : exists d, firstn (st_got s - a) (head_text (cu_ka c) (cu_h c) ++ b) = firstn d (head_text (cu_ka c) (cu_h c) ++ b ++ pad) /\ d < length (head_text (cu_ka c) (cu_h c)) + n).
  { destruct (Nat.le_gt_cases (st_got s - a) (length (head_text (cu_ka c) (cu_h c) ++ b))) as [Q|Q].
    - exists (st_got s - a). split; [|destruct (Nat.le_gt_cases a (st_got s)); [lia|]; assert (0 < length (head_text (cu_ka c) (cu_h c))) by (unfold head_text, hap_text, resp_text; cbn; lia); lia]. rewrite app_assoc, (firstn_app _ (_ ++ b)). replace (_ - length (_ ++ b)) with 0 by lia. now rewrite app_nil_r.
    - exists (length (head_text (cu_ka c) (cu_h c) ++ b)). split; [|lia]. rewrite app_assoc, firstn_all2 by lia. rewrite firstn_app, Nat.sub_diag, firstn_all. now rewrite app_nil_r. }
  destruct X as (d & -> & Ld). rewrite part_text. apply short_no_end; auto.
  - apply HapRespOut.put_no_te.
  - exact (H5 _ _ Lb).
  - rewrite <- part_text, length_app, Lb. exact Ld.
Qed.
(** So after an abort by the server ([Cut]) what the client has never reads
    as a response, before or after the close.  Not shown: that the client
    sees the close ([st_ceof]); until then it can only wait. *)
Theorem cut_told s c : frun s -> st_fate s = Cut -> st_c s = Some c -> Head_ok (cu_m c) (cu_h c) -> forall rp0 eof v rest k, ~ Response.Resp rp0 eof (cu_m c) (from_start s) v rest k.
Proof.
  intros R F E Ho. pose proof (inv s R) as I. destruct (si_cut _ I F) as (c' & n & Ec & Eb & Lk & _). rewrite E in Ec. injection Ec as <-. apply (missing_told s c n R E Eb Ho).
  destruct (si_cur _ I c E) as (Oc & _). destruct (si_out _ I) as (_ & (_ & Lo) & Lt). unfold text in Lt. rewrite E, length_app, (part_length _ _ Oc) in Lt. lia.
Qed.

(** ** The two runs (IV978)

    Between two responses the run is that of [RplyPlus], with nothing of its
    own ([between]; the other direction is [waits_too]).  While a response is
    under way and has not all come, that run can do nothing with it: its
    reader finds no end ([not_yet]), and no step of it consumes any octet of
    the response ([old_waits]).  What HAProxy made of it all the same, and the
    client may have, is in no field of the smaller state. *)
Theorem between s : frun s -> st_c s = None -> st_fate s = Runs -> PRun (st_p s) /\ s = Whole (st_p s).
Proof. intros R E F. split; [exact (under s R)|exact (si_whole _ (inv s R) E F)]. Qed.
Theorem not_yet s c : frun s -> st_c s = Some c -> match oh_bound (cu_h c) with BLen n => length (waits (prog (pl_t K (st_p s)))) < oh_len (cu_h c) + n | BEnd => True end ->
  reading (prog (pl_t K (st_p s))) = Some (cu_m c) /\ done (cu_m c) (waits (prog (pl_t K (st_p s)))) = None /\ text s = p_out (prog (pl_t K (st_p s))) ++ the_part (st_p s) c /\ length (p_out (prog (pl_t K (st_p s)))) < length (text s).
Proof.
  intros R E L. pose proof (inv s R) as I. destruct (si_cur _ I c E) as (Oc & _). split; [exact (rd_up _ _ _ (co_ready _ _ Oc))|]. pose proof (co_head _ _ Oc) as Ho. destruct (opens_more _ _ _ [] Ho) as (_ & Lh & _). destruct (opens_done _ _ _ Ho) as (D & _). split; [|split].
  - rewrite D. destruct (oh_bound (cu_h c)) as [n|]; [|reflexivity]. destruct (Nat.leb_spec n (length (content (cu_h c) (waits (prog (pl_t K (st_p s))))))) as [Q|Q]; [|reflexivity]. unfold content in Q. rewrite length_skipn in Q. lia.
  - unfold text. rewrite E. reflexivity.
  - unfold text. rewrite E, length_app, (part_length _ _ Oc). assert (0 < length (head_text (cu_ka c) (cu_h c))) by (unfold head_text, hap_text, resp_text; cbn; lia). lia.
Qed.
Theorem old_waits p p' m : PRun p -> Pstep p p' -> reading (prog (pl_t K p)) = Some m -> done m (waits (prog (pl_t K p))) = None -> p_pos (prog (pl_t K p')) = p_pos (prog (pl_t K p)).
Proof.
  intros R S Rd D. assert (Rt : TRun (pl_t K p)) by (eapply forgets_run; exact R).
  destruct (forgets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as [X|E]; [|rewrite E; reflexivity]. assert (M : Moves (prog (pl_t K p)) (prog (pl_t K p'))) by (eapply prog_moves; eassumption).
  destruct (mv_pos _ _ M) as [(Q & _)|(m' & t & rest & Rd' & Ew & Dn & _)]; [exact Q|]. rewrite Rd in Rd'. injection Rd' as <-. destruct (done_more _ _ _ rest Dn) as (Q & _). rewrite <- Ew, D in Q. discriminate Q.
Qed.

(** ** The moment of the decision, and that of the log

    In the smaller run a response is in the log of what was read, and its
    copy in the log of what was written, only when all of it is passed on.
    HAProxy decided long before, at [SOpen].  What is shown here is that the
    log says then what was decided: the number of the response that was read
    does not move in between ([whose_stays]), and it is the source that the
    log gives to what was written ([told_late]).  A statement about the
    grounds of the decision has to take the moment of [SOpen]. *)
Lemma same_reads p p' : PRun p -> Pstep p p' -> p_pos (prog (pl_t K p')) = p_pos (prog (pl_t K p)) -> l_R (h_l K (t_e K (pl_t K p'))) = l_R (h_l K (t_e K (pl_t K p))).
Proof.
  intros R S E. destruct (forgets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as [X|Q]; [|rewrite Q; reflexivity]. revert E X. generalize (pl_t K p) (pl_t K p'). clear. intros t t' E X.
  destruct X as [e e' n k X|e n k x X|e n k k' X]; cbn [t_e] in *; try reflexivity. destruct X as [ | c s l r n0 s' l' X _ _| | ]; cbn [h_l h_s] in *; try reflexivity.
  destruct X; try reflexivity; unfold p_of in E; cbn [s_q q_p] in E; try (unfold base_l; cbn [l_R]; rewrite E, Nat.eqb_refl; apply app_nil_r).
  exfalso. match goal with H : Reads100 _ _ _ |- _ => destruct (done_reads100 [] _ _ _ H) as (Dn & _) end. destruct (done_more _ _ _ [] Dn) as (_ & L). cbn in E. lia.
Qed.
Lemma under_steps_app p p' p'' : under_steps p p' -> under_steps p' p'' -> under_steps p p''.
Proof. intros A D. induction D as [|p' q r _ IH S]; [exact A|]. eapply USS; [exact (IH A)|exact S]. Qed.
(** Each step of the streaming run is some steps of the smaller one. *)
Theorem step_down s s' : fstep s s' -> under_steps (st_p s) (st_p s').
Proof. intros S. destruct S; cbn [Whole st_p]; try constructor; try (eapply USS; [apply US0|eassumption]). eapply cp_steps; eassumption. Qed.
Theorem steps_down s s' : fsteps s s' -> under_steps (st_p s) (st_p s').
Proof. induction 1 as [s|s s' s'' _ IH S]; [constructor|]. eapply under_steps_app; [exact IH|exact (step_down _ _ S)]. Qed.
Inductive under_way : str -> str -> Prop :=
| UW0 s : st_c s <> None -> under_way s s
| UWS s s' s'' : under_way s s' -> fstep s' s'' -> st_c s'' <> None -> under_way s s''.
Lemma under_way_steps s s' : under_way s s' -> fsteps s s'.
Proof. induction 1 as [s _|s s' s'' _ IH S _]; [constructor|eapply FSS; [exact IH|exact S]]. Qed.
Theorem whose_stays s s' c : frun s -> under_way s s' -> st_c s = Some c ->
  exists c', st_c s' = Some c' /\ same_src c c' /\ l_R (h_l K (t_e K (pl_t K (st_p s')))) = l_R (h_l K (t_e K (pl_t K (st_p s)))) /\ p_pos (prog (pl_t K (st_p s'))) = p_pos (prog (pl_t K (st_p s))) /\ p_out (prog (pl_t K (st_p s'))) = p_out (prog (pl_t K (st_p s))).
Proof.
  intros R W E. induction W as [s _|s s' s'' W IH S N]; [exists c; split; [exact E|]; unfold same_src; repeat (split; [reflexivity|]); repeat split; lia|].
  destruct (IH R E) as (c1 & E1 & (A1 & A2 & A3 & A4 & A5) & A6 & A7 & A8). pose proof (fsteps_run _ _ R (under_way_steps _ _ W)) as R1. destruct (decided_stays s' s'' c1 R1 S E1) as [(c2 & E2 & (B1 & B2 & B3 & B4 & B5) & B6 & B7)|(Q & _)]; [|destruct (N Q)].
  exists c2. split; [exact E2|]. split; [unfold same_src; repeat split; try congruence; lia|]. split; [|split; congruence]. rewrite <- A6. pose proof (under s' R1) as Ru.
  destruct S; cbn [Whole st_p st_c] in *; try reflexivity; try discriminate. exact (same_reads _ _ Ru H B6).
Qed.
Theorem told_late s s' s'' c : frun s -> under_way s s' -> st_c s = Some c -> fstep s' s'' -> st_c s'' = None ->
  exists er ew, l_R (h_l K (t_e K (pl_t K (st_p s'')))) = l_R (h_l K (t_e K (pl_t K (st_p s)))) ++ [er] /\ ev_fin er = true /\
    l_W (h_l K (t_e K (pl_t K (st_p s'')))) = l_W (h_l K (t_e K (pl_t K (st_p s')))) ++ [(ew, Some (length (l_R (h_l K (t_e K (pl_t K (st_p s)))))))] /\ ev_fin ew = true.
Proof.
  intros R W E S N. destruct (whose_stays s s' c R W E) as (c1 & E1 & _ & A6 & _). pose proof (fsteps_run _ _ R (under_way_steps _ _ W)) as R1. destruct (decided_stays s' s'' c1 R1 S E1) as [(c2 & E2 & _)|(_ & _ & out & gt & [_ _ _ _ _ (er & C1 & C2) (ew & D1 & D2) _])]; [congruence|].
  exists er, ew. rewrite <- A6. auto.
Qed.
End STREAM.
