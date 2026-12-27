(** * IV742 to IV748, IV757, IV758: a request is written on while it arrives

    In [HapPtr] and [HapInterim] a message goes to the server connection
    whole: [HapHtx.D] speaks of a complete record (IV-O384).  In HAProxy
    3.5.0 it does not wait for the body.  Read in the source, with the
    configuration of IV-O383:

    - src/mux_h1.c, [h1_process_demux]: the stream is created when the
      header section is parsed (state above H1_MSG_LAST_LF), whether or not
      the body is there ([XLeave] in [HapDemux]);
    - src/http_ana.c: no analyser waits for the body
      ([http_wait_for_request_body] is set only by "option
      http-buffer-request" and by rules that name the body), and
      [http_request_forward_body] forwards what is in the channel at each
      call;
    - src/h1_htx.c, [h1_parse_msg_data]: what is there of the body becomes a
      DATA block behind the blocks before it; the end of the message is
      noted with the last octet, never before;
    - src/mux_h1.c, [h1_process_mux]: the server connection's side takes the
      blocks that are there.  Without the end of the message it stays in
      H1_MSG_DATA and goes on when there are more.

    The state [sst] is both sides at one time: [s_f], the client connection
    with the requests it has read and the one it is reading, and [s_q], the
    streams and the server connection as in [HapInterim].  Steps ([slog],
    with the events beside it):
    - [CQuiet]: a step of the client connection that does not change what
      the stream has of its message, or before there is a stream;
    - [CRead]: the stream is made, from the header section and what is there
      of the body ([so_far]);
    - [CWait], [CMore]: more octets of the body, for a stream that waits for
      a server connection, and for one that has it.  They stand behind the
      blocks that were not written yet ([more]);
    - [COther]: any other step of [HapInterim], on what is there now.  The
      exec [noreq] has no request, so no step of it reads one;
    - [CNext]: the next request, after a whole one.

    Nothing here says that the octets are those of the request, or in what
    order they stand on the server connection: these are results.

    [projection]: when the current request is complete, the run is one of
    [HapInterim] for the same client connection, with the same events, the
    same messages and the same octets.  [embedding]: every run of
    [HapInterim] is one here, in which each request is read whole first.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec HapReqLine HapHeaders HapReq.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HapNext HapHtx HapEmit HapBack.
From IVLife Require Import HapReuse HapMany HapSafe HapOrigin HapFwdRec HapFwdObs HapRelay HapRespSrc HapRespObs RespText HapRespOut CloseRules HapClose HapPtr RespCut RespEvents HapInterim.
From FvHttp Require HapReq.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The message, as far as it is there *)

(** [HapHtx.in_dom] without the test of the body. *)
Definition head_dom (r : hrec) : bool :=
  hflag F_VER_11 (hr_flags r) && negb (hflag F_CHNK (hr_flags r)) && negb (hflag F_XFER_ENC (hr_flags r)) &&
  negb (hflag F_CONN_UPG (hr_flags r) && hflag F_UPG_HDR (hr_flags r)) &&
  negb (is_connect (find_meth (hl_m (hr_line r)))) && plain_target (hl_u (hr_line r)).
Lemma dom_split r : in_dom r = head_dom r && body_whole_b r. Proof. reflexivity. Qed.

(** Start line and fields; the block that ends them; the body, if any. *)
Definition front_of (r : hrec) : list hblk :=
  BSl (hl_m (hr_line r)) (hl_u (hr_line r)) (hl_v (hr_line r)) (sl_of (hr_flags r) (hr_len r)) :: map (fun f => BHdr (fst f) (snd f)) (d_hdrs_out r).
Definition dat (x : bytes) : list hblk := if is_nil x then [] else [BData x].
Definition shape (pre : list hblk) (d : bytes) (e : bool) : htx := Htx (pre ++ BEoh :: dat d) e.
Lemma d_shape r h : D r = DFwd h -> h = shape (front_of r) (hr_data r) true.
Proof. unfold D. destruct (in_dom r); [|discriminate]. cbn [negb]. destruct (refused r); [discriminate|]. intros [= <-]. reflexivity. Qed.

Section CHANNEL.
Variable K : Type.
Definition rec_now (w : dst K) (l : hline) : hrec := HRec l (d_hdrs K w) (d_flags K w) (d_body K w) (d_data K w).
Definition so_far (w : dst K) : option htx :=
  match d_line K w, d_st K w with
  | Some l, MData => let r := rec_now w l in if head_dom r && negb (refused r) then Some (shape (front_of r) (hr_data r) false) else None
  | Some l, MDone => match D (rec_now w l) with DFwd h => Some h | _ => None end
  | _, _ => None
  end.
End CHANNEL.

(** More of the body behind the blocks that wait. *)
Definition more (h : htx) (x : bytes) (s : strm) : strm := Strm (s_p s) h (fst (s_c s), snd (s_c s) ++ [BData x]) (s_put s).
Definition last_msg (h : htx) (l : list (phi * htx)) : list (phi * htx) :=
  match rev l with (p, _) :: t => rev t ++ [(p, h)] | [] => [] end.
Definition more_back (h : htx) (x : bytes) (b : bst) : bst :=
  Bst (b_ph b) (option_map (more h x) (b_cur b)) (b_buf b) (b_err b) (b_put b) (b_sent b) (b_lost b) (last_msg h (b_log b)).

(** ** The client connection *)
Section RUN.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat).
Local Abbreviation Ds := (DStep K Sg (no_undo K) cap).
Record front := Fr { f_from : dst K; f_kept : list (item K); f_now : dst K; f_tr : list (dev K); f_at : dloc * dst K }.
Definition cur (f : front) : dst K := snd (f_at f).
Definition move (f : front) (v : dev K) (y : dloc * dst K) : front := Fr (f_from f) (f_kept f) (f_now f) (f_tr f ++ [v]) y.
Definition front0 (x : dst K) : front := Fr x [] x [] (LOut, x).
Definition to_exec (f : front) : exec K := Exec K (f_from f) (f_kept f) (f_tr f) (f_at f).
Definition nreq (f : front) : nat := length (f_kept f).

(** ** Both sides *)
Record sst := Sst { s_f : front; s_q : qst }.
Definition p_of (s : sst) : pst := q_p (s_q s).
(** No request: the steps of [HapInterim] for it are all but [PRead]. *)
Definition noreq : exec K := Exec K (dst0 K Sg) [] [] (LOut, dst0 K Sg).
Definition with_stream (p : pst) (a : nat) (rq : option htx) (kp : bool) : pst :=
  P (upd (p_heap p) a (Some (Strm_obj rq None))) (match rq with Some _ => Some a | None => None end) (Some a) (p_bcur p) false false kp (p_back p) (p_res p) (p_in p) (p_pos p) (S (p_got p)) (p_out p).
Definition with_heap (p : pst) (hp : nat -> option strm_obj) (b : bst) : pst :=
  P hp (p_wait p) (p_fcur p) (p_bcur p) (p_fsent p) (p_fend p) (p_keep p) b (p_res p) (p_in p) (p_pos p) (p_got p) (p_out p).

Inductive sstep : sst -> lst -> sst -> lst -> Prop :=
| CQuiet f q l v y : Ds (f_at f) v y -> (p_got (q_p q) = nreq f \/ so_far K (snd y) = so_far K (cur f)) -> sstep (Sst f q) l (Sst (move f v y) q) l
| CRead f p ic l a kp : p_got p = nreq f -> p_wait p = None -> p_fcur p = None -> p_fend p = false -> p_heap p a = None ->
    d_st K (cur f) = MData \/ d_st K (cur f) = MDone ->
    let p' := with_stream p a (so_far K (cur f)) kp in sstep (Sst f (Q p ic)) l (Sst f (Q p' (live p' ic))) (base_l p p' l)
| CWait f p ic l v y h h' z a ch : p_got p = S (nreq f) -> Ds (f_at f) v y ->
    so_far K (cur f) = Some h -> so_far K (snd y) = Some h' -> d_data K (snd y) = d_data K (cur f) ++ z -> z <> [] ->
    p_wait p = Some a -> p_fcur p = Some a -> p_heap p a = Some (Strm_obj (Some h) ch) ->
    sstep (Sst f (Q p ic)) l (Sst (move f v y) (Q (with_heap p (upd (p_heap p) a (Some (Strm_obj (Some h') ch))) (p_back p)) ic)) l
| CMore f p ic l v y h h' z a : p_got p = S (nreq f) -> Ds (f_at f) v y ->
    so_far K (cur f) = Some h -> so_far K (snd y) = Some h' -> d_data K (snd y) = d_data K (cur f) ++ z -> z <> [] ->
    p_bcur p = Some a -> p_fcur p = Some a -> b_cur (p_back p) <> None ->
    sstep (Sst f (Q p ic)) l (Sst (move f v y) (Q (with_heap p (p_heap p) (more_back h' z (p_back p))) ic)) l
| COther f p ic l p' : pstep true K noreq p p' -> (p_fsent p = false -> p_fsent p' = true -> forall a, p_fcur p = Some a -> ic a = []) ->
    sstep (Sst f (Q p ic)) l (Sst f (Q p' (live p' ic))) (base_l p p' l)
| CRead100 f p ic l a st t rest why : p_bcur p = Some a -> p_heap p a <> None -> b_cur (p_back p) = Some st -> s_put st <> [] -> HapReq.ver11 (ver_of (s_h st)) = true -> p_res p = false ->
    skipn (p_pos p) (p_in p) = t ++ rest -> Reads100 t rest why -> sstep (Sst f (Q p ic)) l (Sst f (Q (took p (length t)) (upd ic a (ic a ++ [why])))) (read_l p a (length t) l)
| CWrite100 f p ic l a why r : p_fcur p = Some a -> p_heap p a <> None -> p_fsent p = false -> ic a = why :: r ->
    sstep (Sst f (Q p ic)) l (Sst f (Q (gave p (text100 why)) (upd ic a r))) (write_l p a (length (text100 why)) l)
| CNext f q l m c d e c' w' : p_got (q_p q) = S (nreq f) -> p_fcur (q_p q) = None -> rec_of K (cur f) <> None -> fst (f_at f) = LOut ->
    At K kf c (cur f) -> Next cap c d e c' -> At K kf c' w' -> length (d_buf K (cur f) ++ d) <= cap ->
    sstep (Sst f q) l (Sst (Fr (f_from f) (f_kept f ++ [Item K (f_tr f) (cur f) m d w']) w' [] (LOut, w')) q) l.
(** A run, from the client connection's first state [x]. *)
Inductive slog (x : dst K) : sst -> lst -> Prop :=
| SL0 : slog x (Sst (front0 x) q0) l0
| SLS s l s' l' : slog x s l -> sstep s l s' l' -> slog x s' l'.
End RUN.

(** ** The writer, with a part of the body and with all of it

    [z]: what is to come.  With the same state [w] both sides write the same
    octets; only the blocks that wait differ. *)
Definition head_blk (b : hblk) : Prop := match b with BSl _ _ _ _ | BHdr _ _ => True | _ => False end.
Definition some (x : bytes) : Prop := x <> [].
Inductive Cfg (z : bytes) : wcfg -> wcfg -> Prop :=
| CHead w pre ds : Forall head_blk pre -> Forall some ds -> Cfg z (w, pre ++ BEoh :: map BData ds) (w, pre ++ BEoh :: dat (concat ds ++ z))
| CData w ds : w_ph w = PData -> w_less w = false -> Forall some ds -> concat ds ++ z <> [] -> Cfg z (w, map BData ds) (w, [BData (concat ds ++ z)])
| CLess w ds r : w_ph w = PData -> w_less w = true -> Forall some ds -> (z = [] -> ds <> []) -> Cfg z (w, map BData ds) (w, [BData r])
| CErr w bs bs' : w_ph w = PErr -> Cfg z (w, bs) (w, bs')
| CDone w : z = [] -> Cfg z (w, []) (w, []).
Lemma dat_some x : some x -> dat x = [BData x]. Proof. destruct x; [intros H; destruct (H eq_refl)|reflexivity]. Qed.
Lemma none_all ds z : Forall some ds -> concat ds ++ z = [] <-> ds = [] /\ z = [].
Proof.
  intros F. split; [|intros (-> & ->); reflexivity]. intros E. apply app_eq_nil in E as (E & ->). split; [|reflexivity]. destruct F as [|x ds N _]; [reflexivity|]. cbn in E. apply app_eq_nil in E as (E & _). destruct (N E).
Qed.
Lemma last_same ds z : Forall some ds -> no_more (map BData ds) && is_nil z = no_more (dat (concat ds ++ z)) && true.
Proof.
  intros F. destruct ds as [|x ds]; [cbn; destruct z; reflexivity|]. rewrite dat_some; [reflexivity|]. intros E. apply (none_all _ _ F) in E as (E & _). discriminate E.
Qed.
Lemma set_ph_same w : w_ph w = PData -> set_ph w PData = w. Proof. destruct w. cbn. intros ->. reflexivity. Qed.
Lemma cfg_step p z c o c' cs : wstep p (is_nil z) c o c' -> Cfg z c cs -> (exists cs', wstep p true cs o cs' /\ Cfg z c' cs') \/ (o = [] /\ Cfg z c' cs).
Proof.
  intros S R. destruct R as [w pre ds Fp Fd|w ds Ph Ls Fd Ne|w ds r Ph Ls Fd Nz|w bs bs' Ph|w Ez].
  - left. destruct Fp as [|b pre Hb Fp].
    + cbn [app] in *. inversion S; subst; rewrite ?(last_same ds z Fd) in *.
      * eexists. split; [apply SLen; assumption|exact (CHead z _ [] ds (Forall_nil _) Fd)].
      * eexists. split; [apply SMode; assumption|exact (CHead z _ [] ds (Forall_nil _) Fd)].
      * eexists. split; [apply SConn; assumption|exact (CHead z _ [] ds (Forall_nil _) Fd)].
      * eexists. split; [apply SEnd; assumption|]. destruct (concat ds ++ z) as [|c0 r0] eqn:E.
        -- apply (none_all _ _ Fd) in E as (-> & ->). cbn. exact (CDone [] _ eq_refl).
        -- cbn [dat is_nil no_more andb after]. rewrite <- E. destruct (w_less w) eqn:Ls; [apply CLess; auto|apply CData; auto]; [|congruence]. intros -> ->. discriminate E.
      * exfalso. match goal with H : _ \/ _ |- _ => destruct H as [(n & v & H & _)|(x & H & _)]; discriminate H end.
    + cbn [app] in *. inversion S; subst; try (destruct Hb; fail).
      * eexists. split; [apply SReq; eassumption|exact (CHead z _ pre ds Fp Fd)].
      * eexists. split; [apply SHdr; eassumption|exact (CHead z _ pre ds Fp Fd)].
      * eexists. split; [apply SSkip; eassumption|exact (CHead z _ pre ds Fp Fd)].
      * eexists. split; [apply SErr; eassumption|apply CErr; reflexivity].
  - left. destruct Fd as [|x ds Nx Fd]; [inversion S|]. cbn [map concat] in *. inversion S as [| | | | | | |s0 x1 x2 bs0 P1 P2 P3 P4 P5 E1 E2 E3|s0 x0 bs0 o0 s1 P1 P2 E1 E2 E3|s0 b0 bs0 P1 P2 E1 E2 E3]; subst.
    + exists (take_len w (length o) PData, [BData (x2 ++ concat ds ++ z)]). split.
      * rewrite <- !app_assoc. apply SData; auto. destruct x2; [congruence|discriminate].
      * pose proof (CData z (take_len w (length o) PData) (x2 :: ds) eq_refl Ls ltac:(constructor; assumption)) as X. cbn [map concat] in X. rewrite <- app_assoc in X. apply X. destruct x2; [congruence|discriminate].
    + unfold make_data in P2. rewrite Ls in P2. destruct (N.of_nat (length x) <=? w_curr w)%N eqn:Lx; [|discriminate P2]. injection P2 as <- <-.
      destruct (concat ds ++ z) as [|c0 r0] eqn:E.
      * pose proof (proj1 (none_all _ _ Fd) E) as (-> & ->). cbn [map concat app no_more is_nil andb]. rewrite !app_nil_r. eexists. split; [apply SDataAll; [exact Ph|]; unfold make_data; rewrite Ls, Lx; reflexivity|]. exact (CDone [] _ eq_refl).
      * assert (A : no_more (map BData ds) && is_nil z = false) by (rewrite (last_same _ _ Fd), E; reflexivity). rewrite A. rewrite <- app_assoc, E. eexists. split; [apply SData; try assumption; [discriminate|apply N.leb_le; exact Lx]|]. rewrite <- E. apply CData; auto. congruence.
    + exists (set_ph w PErr, [BData ((x ++ concat ds) ++ z)]). split; [|apply CErr; reflexivity]. apply SErr; [assumption|]. right. destruct P2 as [(n & v & H & _)|(y & H & _ & L)]; [discriminate H|injection H as <-].
      eexists. split; [reflexivity|]. split; [exact Ls|]. rewrite !length_app. lia.
  - destruct Fd as [|x ds Nx Fd]; [inversion S|]. cbn [map] in *. inversion S; subst; try congruence.
    + unfold make_data in *. rewrite Ls in *. match goal with H : Some _ = Some _ |- _ => injection H as <- <- end. destruct (no_more (map BData ds) && is_nil z) eqn:A.
      * left. apply andb_true_iff in A as (A1 & A2). destruct ds; [|discriminate A1]. destruct z; [|discriminate A2]. eexists. split; [apply SDataAll; [exact Ph|]; unfold make_data; rewrite Ls; reflexivity|]. exact (CDone [] _ eq_refl).
      * right. split; [reflexivity|]. cbn [after]. rewrite (set_ph_same _ Ph). apply CLess; auto. intros -> ->. discriminate A.
    + match goal with H : _ \/ _ |- _ => destruct H as [(n & v & H & _)|(y & H & H' & _)]; [discriminate H|congruence] end.
  - inversion S; subst; congruence.
  - inversion S.
Qed.
Lemma cfg_more x z w bs cs : some x -> Cfg (x ++ z) (w, bs) cs -> Cfg z (w, bs ++ [BData x]) cs.
Proof.
  intros N R. inversion R; subst.
  - replace ((pre ++ BEoh :: map BData ds) ++ [BData x]) with (pre ++ BEoh :: map BData (ds ++ [x])) by (rewrite map_app, <- app_assoc; reflexivity).
    replace (concat ds ++ x ++ z) with (concat (ds ++ [x]) ++ z) by (rewrite concat_app; cbn; rewrite app_nil_r, <- app_assoc; reflexivity). apply CHead; [assumption|apply Forall_app; auto].
  - change [BData x] with (map BData [x]). rewrite <- map_app. replace (concat ds ++ x ++ z) with (concat (ds ++ [x]) ++ z) in * by (rewrite concat_app; cbn; rewrite app_nil_r, <- app_assoc; reflexivity). apply CData; auto. apply Forall_app; auto.
  - change [BData x] with (map BData [x]). rewrite <- map_app. apply CLess; auto; [apply Forall_app; auto|]. intros _ E. destruct ds; discriminate E.
  - apply CErr. assumption.
  - destruct x; [destruct (N eq_refl)|]. match goal with H : _ = [] |- _ => discriminate H end.
Qed.
Lemma cfg_start z w pre d : Forall head_blk pre -> Cfg z (w, pre ++ BEoh :: dat d) (w, pre ++ BEoh :: dat (d ++ z)).
Proof.
  intros F. destruct d as [|c d]; [exact (CHead z w pre [] F (Forall_nil _))|]. pose proof (CHead z w pre [c :: d] F ltac:(constructor; [discriminate|constructor])) as X. cbn [concat] in X. rewrite app_nil_r in X. exact X.
Qed.
Lemma cfg_state z c cs : Cfg z c cs -> fst c = fst cs. Proof. destruct 1; reflexivity. Qed.

(** ** A message and what it will be *)
Definition Headed (pre : list hblk) : Prop := Forall head_blk pre /\ exists m u v f t, pre = BSl m u v f :: t.
Definition Upto (h hs : htx) (z : bytes) : Prop := exists pre d, Headed pre /\ h = shape pre d (is_nil z) /\ hs = shape pre (d ++ z) true.
Lemma front_headed r : Headed (front_of r).
Proof. split; [|do 5 eexists; reflexivity]. constructor; [exact I|]. rewrite Forall_map. apply Forall_forall. intros x _. exact I. Qed.
Lemma upto_whole r h : D r = DFwd h -> Upto h h [].
Proof. intros E. exists (front_of r), (hr_data r). rewrite app_nil_r. split; [apply front_headed|]. rewrite (d_shape _ _ E). auto. Qed.
Lemma upto_nil h hs : Upto h hs [] -> hs = h.
Proof. intros (pre & d & _ & -> & ->). rewrite app_nil_r. reflexivity. Qed.
Lemma head_cut pre pre' t t' : Forall head_blk pre -> Forall head_blk pre' -> pre ++ BEoh :: t = pre' ++ BEoh :: t' -> pre = pre' /\ t = t'.
Proof.
  intros F. revert pre'. induction F as [|b pre Hb F IH]; intros [|b' pre'] F' E; cbn in E.
  - injection E as ->. auto.
  - injection E as <- _. inversion_clear F' as [|? ? H _]. destruct H.
  - injection E as -> _. destruct Hb.
  - injection E as <- E. inversion_clear F' as [|? ? _ F1]. destruct (IH _ F1 E) as (-> & ->). auto.
Qed.
Lemma dat_same x y : dat x = dat y -> x = y. Proof. destruct x, y; cbn; intros E; try discriminate E; [reflexivity|injection E as -> ->; reflexivity]. Qed.
Lemma upto_same h hs z : Upto h hs z -> meth_of hs = meth_of h /\ ver_of hs = ver_of h /\ hx_eom h = is_nil z /\ hx_eom hs = true.
Proof. intros (pre & d & (_ & m & u & v & f & t & ->) & -> & ->). auto. Qed.

(** ** The run, and the one with the whole message

    [h]: the message of the last request that got a stream, as far as it is
    there; [hs]: the whole; [att]: it is attached.  Every other message is
    whole on both sides. *)
Record BRel (h hs : htx) (z : bytes) (att : bool) (b bs : bst) : Prop := mkBRel {
  br_same : b_ph bs = b_ph b /\ b_buf bs = b_buf b /\ b_err bs = b_err b /\ b_put bs = b_put b /\ b_sent bs = b_sent b /\ b_lost bs = b_lost b;
  br_log : if att then exists l p, b_log b = l ++ [(p, h)] /\ b_log bs = l ++ [(p, hs)] else b_log bs = b_log b;
  br_cur : match b_cur b, b_cur bs with
    | None, None => True
    | Some s, Some ss => s_p ss = s_p s /\ s_put ss = s_put s /\ (if att then s_h s = h /\ s_h ss = hs else s_h ss = s_h s /\ hx_eom (s_h s) = true) /\ Cfg (if att then z else []) (s_c s) (s_c ss)
    | _, _ => False end }.
Lemma brel_len h hs z att b bs : BRel h hs z att b bs -> length (b_log bs) = length (b_log b).
Proof. intros [_ L _]. destruct att; [destruct L as (l & p & -> & ->); rewrite !length_app; reflexivity|rewrite L; reflexivity]. Qed.
Local Ltac bfl := cbn [b_ph b_cur b_buf b_err b_put b_sent b_lost b_log s_p s_h s_c s_put] in *.
Lemma back_step h hs z att b bs v b' : Upto h hs z -> BRel h hs z att b bs -> bstep b v b' -> ~ attaches v ->
  (exists bs', bstep bs v bs' /\ BRel h hs z att b' bs') \/ (v = EPut [] /\ BRel h hs z att b' bs).
Proof.
  intros U [(E1 & E2 & E3 & E4 & E5 & E6) L Cu] S N. destruct bs as [ph1 cu1 bu1 er1 pu1 se1 lo1 lg1]. destruct S; bfl; subst; try (exfalso; exact (N I)).
  - (* a piece *) rewrite H in Cu. destruct cu1 as [ss|]; [|destruct Cu]. destruct Cu as (Q1 & Q2 & Q3 & Q4). destruct ss as [p1 h1 c1 u1]. bfl. subst p1 u1.
    assert (Em : hx_eom (s_h s) = is_nil (if att then z else []) /\ hx_eom h1 = true). { destruct att; destruct Q3 as (X & Y); [rewrite X, Y; exact (proj2 (proj2 (upto_same _ _ _ U)))|rewrite X; auto]. }
    destruct Em as (M1 & M2). rewrite M1 in H2. destruct (cfg_step _ _ _ _ _ _ H2 Q4) as [(cs' & S' & R')|(-> & R')].
    + left. rewrite H0. eexists. split; [apply (BPut (Bst (b_ph b) (Some (Strm (s_p s) h1 c1 (s_put s))) (b_buf b) false (b_put b) (b_sent b) (b_lost b) lg1) (Strm (s_p s) h1 c1 (s_put s)) o cs' eq_refl eq_refl H1); bfl; rewrite M2; exact S'|]. split; bfl; auto 10.
    + right. split; [reflexivity|]. split; bfl; rewrite ?app_nil_r; auto 10.
  - left. eexists. split; [apply (BSent (Bst (b_ph b) cu1 (b_buf b) (b_err b) (b_put b) (b_sent b) (b_lost b) lg1) x y); assumption|]. split; bfl; auto 10.
  - left. eexists. split; [apply BErr|]. split; bfl; auto 10.
  - left. eexists. split; [apply (BDrop (Bst (b_ph b) cu1 (b_buf b) (b_err b) (b_put b) (b_sent b) (b_lost b) lg1)); assumption|]. split; bfl; auto 10.
  - left. rewrite H in Cu. destruct cu1 as [ss|] eqn:Ec; [|destruct Cu]. eexists. split; [eapply BShut; reflexivity|]. split; bfl; rewrite ?H; auto 10.
  - left. rewrite H in Cu. destruct cu1 as [ss|] eqn:Ec; [|destruct Cu]. destruct Cu as (Q1 & Q2 & Q3 & Q4). eexists. split; [eapply BDetach; reflexivity|].
    assert (Kp : keeps (Bst (b_ph b) (Some ss) (b_buf b) (b_err b) (b_put b) (b_sent b) (b_lost b) lg1) ss r = keeps b s r) by (unfold keeps; bfl; rewrite (cfg_state _ _ _ Q4); reflexivity).
    split; bfl; rewrite ?Kp; auto 10.
  - left. eexists. split; [apply BClose; assumption|]. split; bfl; auto 10.
  - left. eexists. split; [apply (BFin (Bst (b_ph b) cu1 (b_buf b) (b_err b) (b_put b) (b_sent b) (b_lost b) lg1)); assumption|]. split; bfl; auto 10.
Qed.

Record PRel (h hs : htx) (z : bytes) (att : bool) (p ps : pst) : Prop := mkPRel {
  pr_up : Upto h hs z;
  pr_same : p_wait ps = p_wait p /\ p_fcur ps = p_fcur p /\ p_bcur ps = p_bcur p /\ p_fsent ps = p_fsent p /\ p_fend ps = p_fend p /\ p_keep ps = p_keep p /\
    p_res ps = p_res p /\ p_in ps = p_in p /\ p_pos ps = p_pos p /\ p_got ps = p_got p /\ p_out ps = p_out p;
  pr_heap : forall b, match p_heap p b, p_heap ps b with
    | None, None => True
    | Some o, Some os => so_ch os = so_ch o /\ (p_wait p = Some b -> so_req o = Some h /\ so_req os = Some hs)
    | _, _ => False end;
  pr_wait : forall a, p_wait p = Some a -> att = false;
  pr_back : BRel h hs z att (p_back p) (p_back ps);
  pr_here : forall a, p_bcur p = Some a -> p_heap p a <> None;
  pr_both : forall a, p_fcur p = Some a -> p_bcur p = Some a -> att = true }.
Record LRel (l ls : lst) : Prop := mkLRel { lr_lab : forall a, l_lab ls a = l_lab l a; lr_fin : forall a, l_fin ls a = l_fin l a; lr_R : l_R ls = l_R l; lr_W : l_W ls = l_W l }.
Lemma heap_same h hs z att p ps b : PRel h hs z att p ps -> (p_heap ps b = None <-> p_heap p b = None).
Proof. intros R. pose proof (pr_heap _ _ _ _ _ _ R b) as H. destruct (p_heap p b), (p_heap ps b); try destruct H; split; intros E; try reflexivity; discriminate E. Qed.
Lemma live_same {T : Type} h hs z att p ps (f g : nat -> list T) : PRel h hs z att p ps -> (forall a, g a = f a) -> forall a, live ps g a = live p f a.
Proof. intros R E a. pose proof (pr_heap _ _ _ _ _ _ R a) as H. unfold live. destruct (p_heap p a), (p_heap ps a); try destruct H; auto. Qed.
Lemma base_same h hs z att h1 hs1 z1 att1 p ps p' ps' l ls : PRel h hs z att p ps -> PRel h1 hs1 z1 att1 p' ps' -> LRel l ls -> LRel (base_l p p' l) (base_l ps ps' ls).
Proof.
  intros R R' [A B Cr D]. pose proof (pr_same _ _ _ _ _ _ R) as (_ & F1 & F2 & _ & _ & _ & _ & _ & F3 & F4 & F5). pose proof (pr_same _ _ _ _ _ _ R') as (_ & _ & _ & _ & _ & _ & _ & _ & G3 & _ & G5).
  unfold base_l. split; cbn [l_lab l_fin l_R l_W].
  - intros a. exact (live_same _ _ _ _ _ _ _ _ R' A a).
  - intros a. pose proof (pr_heap _ _ _ _ _ _ R' a) as H. destruct (p_heap p' a) as [o|], (p_heap ps' a) as [os|]; try destruct H; [|reflexivity]. rewrite H, G3, F3, F2, Cr. destruct (so_ch o); [|reflexivity]. destruct (_ =? _); [apply B|]. destruct (p_bcur p) as [b|]; [|apply B]. destruct (b =? a); [reflexivity|apply B].
  - rewrite Cr, G3, F3. unfold now_up. rewrite (brel_len _ _ _ _ _ _ (pr_back _ _ _ _ _ _ R)). reflexivity.
  - rewrite D, G5, F5, F1. unfold now_cl. rewrite F4. destruct (p_fcur p) as [a|]; [rewrite B|]; reflexivity.
Qed.

(** ** One step of the program *)
Section SIM.
Variables (K : Type) (Sg : istages K) (F : exec K).
Local Abbreviation none := (noreq K Sg).
Lemma none_decided n h : ~ Decided K none n h.
Proof. intros (w & c & E & R & _). unfold ends, noreq in E. cbn in E. destruct n as [|n]; [injection E as <-; discriminate R|destruct n; discriminate E]. Qed.
Local Ltac flat := cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out so_ch so_req] in *.
Lemma heap_put h hs (hp hps : nat -> option strm_obj) wt a o o1 c : 
  (forall b, match hp b, hps b with None, None => True | Some o, Some os => so_ch os = so_ch o /\ (wt = Some b -> so_req o = Some h /\ so_req os = Some hs) | _, _ => False end) ->
  hp a = Some o -> hps a = Some o1 ->
  forall b, match upd hp a (Some (Strm_obj (so_req o) c)) b, upd hps a (Some (Strm_obj (so_req o1) c)) b with None, None => True | Some o, Some os => so_ch os = so_ch o /\ (wt = Some b -> so_req o = Some h /\ so_req os = Some hs) | _, _ => False end.
Proof.
  intros H E E1 b. destruct (Nat.eq_dec b a) as [->|Q]; [|rewrite !upd_off by exact Q; exact (H b)]. rewrite !upd_at. cbn [so_ch so_req]. split; [reflexivity|]. specialize (H a). rewrite E, E1 in H. exact (proj2 H).
Qed.
Lemma prog_step h hs z att p ps p' : PRel h hs z att p ps -> pstep true K none p p' -> exists ps' att', pstep true K F ps ps' /\ PRel h hs z att' p' ps'.
Proof.
  intros [U (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11) Hp Wt Bk He Bo] S. destruct ps as [hps w1 f1 b1 fs1 fe1 k1 bks r1 i1 po1 g1 z1]. destruct S; flat; subst.
  - (* a request: there is none *) exfalso. destruct H0 as [h1 D|w c En Er _]; [exact (none_decided _ _ D)|]. unfold ends, noreq in En. cbn in En. destruct g as [|g]; [injection En as <-; discriminate Er|destruct g; discriminate En].
  - (* a server connection *) pose proof (Hp a) as Ha. rewrite H in Ha. destruct (hps a) as [[rq1 ch1]|] eqn:Ea; [|destruct Ha]. flat. destruct Ha as (-> & Ha). destruct (Ha eq_refl) as (Hh & ->). injection Hh as ->.
    pose proof (Wt a eq_refl) as ->. destruct Bk as [(Q1 & Q2 & Q3 & Q4 & Q5 & Q6) Lg Cu]. inversion H0 as [b0 p0 h0 A1 A2 A3 X1 X2 X3| | | | | | | |]; subst. bfl. rewrite A2 in Cu. destruct (b_cur bks) eqn:Cb; [destruct Cu|].
    eexists _, true. split; [eapply PTake; [exact Ea|apply (BAttach bks p hs); congruence]|]. split; flat; auto; try (intros; congruence).
    + repeat split; auto.
    + intros b. pose proof (Hp b) as Hb. destruct (hp b), (hps b); try destruct Hb; auto. split; [assumption|discriminate].
    + split; bfl; [repeat split; assumption|exists (b_log bk), p; rewrite Lg; auto|]. repeat split. destruct U as (pre & d & (Fp & _) & -> & ->). apply cfg_start. exact Fp.
  - (* it goes another way *) eexists _, att. split; [apply PAway|]. split; flat; auto; [repeat split; auto|intros b; pose proof (Hp b) as Hb; destruct (hp b), (hps b); try destruct Hb; auto; split; [assumption|discriminate]|discriminate].
  - (* the server connection's own steps *) destruct (back_step _ _ _ _ _ _ _ _ U Bk H H0) as [(bs' & S' & R')|(-> & R')].
    + eexists _, att. split; [eapply PBack; [exact S'|exact H0|exact H1]|]. split; flat; auto; [destruct v; repeat split; auto|destruct v; auto; discriminate|destruct v; auto; intros ? _ X; discriminate X].
    + eexists _, att. split; [exact (PRecv true K F _ _ _ _ _ _ _ _ _ _ _ _ _ [])|]. rewrite app_nil_r. split; flat; auto. repeat split; auto.
  - eexists _, att. split; [apply PRecv|]. split; flat; auto. repeat split; auto.
  - (* a response *) pose proof (Hp a) as Ha. rewrite H in Ha. destruct (hps a) as [o1|] eqn:Ea; [|destruct Ha]. pose proof Bk as [_ _ Cu]. rewrite H0 in Cu. destruct (b_cur bks) as [ss|] eqn:Cb; [|destruct Cu]. destruct Cu as (_ & Q2 & Q3 & _).
    assert (Me : meth_of (s_h ss) = meth_of (s_h st)) by (destruct att; destruct Q3 as (X & Y); [rewrite X, Y; exact (proj1 (upto_same _ _ _ U))|rewrite X; reflexivity]).
    eexists _, att. split; [eapply PResp; [exact Ea|exact Cb|rewrite Q2; exact H1|exact H2|exact H3|rewrite Me; exact H4|exact H5]|]. split; flat; auto; [repeat split; auto|exact (heap_put _ _ _ _ _ _ _ _ _ Hp H Ea)|intros c Ec; apply put_live; exact (He c Ec)].
  - (* to the client *) pose proof (Hp a) as Ha. rewrite H in Ha. destruct (hps a) as [[rq1 ch1]|] eqn:Ea; [|destruct Ha]. flat. destruct Ha as (-> & Ha).
    eexists _, att. split; [eapply PPut; [exact Ea|exact H0]|]. split; flat; auto; [repeat split; auto| |intros c Ec; apply put_live; exact (He c Ec)]. exact (heap_put _ _ _ _ _ _ _ _ None Hp H Ea).
  - pose proof (Hp a) as Ha. rewrite H in Ha. destruct (hps a) as [[rq1 ch1]|] eqn:Ea; [|destruct Ha]. flat. destruct Ha as (-> & Ha). eexists _, att. split; [eapply POwn; [exact Ea|exact H0]|]. split; flat; auto. repeat split; auto.
  - eexists _, att. split; [apply PNext|]. split; flat; auto; [repeat split; auto|discriminate].
  - eexists _, att. split; [apply PEnd|]. split; flat; auto; [repeat split; auto|discriminate].
  - eexists _, att. split; [apply PDown|]. split; flat; auto. repeat split; auto.
  - (* a stream is freed *) destruct (H eq_refl) as (N1 & N2 & N3). eexists _, att. split; [apply PFree; exact H|]. split; flat; auto; [repeat split; auto| |].
    + intros b. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite !upd_at; exact I|rewrite !upd_off by exact Q; exact (Hp b)].
    + intros b Eb. rewrite upd_off by congruence. exact (He b Eb).
Qed.

(** ** The client connection: a step that brings octets of the body *)
Lemma body_kept T q evs q' : HapRun T q evs q' -> q_state q = MData -> hflag F_CHNK (q_flags q) = false ->
  q_body q' = q_body q /\ q_flags q' = q_flags q /\ (q_state q' = MData \/ q_state q' = MDone).
Proof.
  intros R Sq Fq. induction R as [q0|q0 h q1 e q2 R IH S]; [auto|]. destruct (IH Sq Fq) as (A1 & A2 & A3). rewrite <- A2 in Fq.
  assert (Nm : forall k, q_state q1 <> MHdr k) by (intros k; destruct A3 as [A3|A3]; rewrite A3; discriminate).
  destruct S; try (exfalso; eapply Nm; eassumption); try (exfalso; destruct A3 as [A3|A3]; congruence); cbn [q_body q_flags q_state q_eat]; auto.
  rewrite Fq. split; [exact A1|]. split; [exact A2|]. destruct (_ =? _)%N; auto.
Qed.
Lemma so_some w h : so_far K w = Some h -> exists l, d_line K w = Some l /\ ((d_st K w = MData /\ h = shape (front_of (rec_now K w l)) (d_data K w) false /\ hflag F_CHNK (d_flags K w) = false) \/ (d_st K w = MDone /\ D (rec_now K w l) = DFwd h)).
Proof.
  unfold so_far. destruct (d_line K w) as [l|]; [|discriminate]. exists l. split; [reflexivity|]. destruct (d_st K w); try discriminate.
  - left. destruct (head_dom _ && _) eqn:E; [|discriminate]. injection H as <-. split; [reflexivity|]. split; [reflexivity|]. apply andb_true_iff in E as (E & _). unfold head_dom in E. cbn [rec_now hr_flags] in E.
    rewrite !andb_true_iff, !negb_true_iff in E. tauto.
  - right. split; [reflexivity|]. destruct (D _); try discriminate. injection H as <-. reflexivity.
Qed.
Lemma long_self (d x : bytes) : d = d ++ x -> x = []. Proof. intros E. apply (app_inv_head d). rewrite app_nil_r. symmetry. exact E. Qed.
Theorem body_step cap y v y' h h' x : DStep K Sg (no_undo K) cap y v y' -> so_far K (snd y) = Some h -> so_far K (snd y') = Some h' -> d_data K (snd y') = d_data K (snd y) ++ x -> x <> [] ->
  exists pre d e, Headed pre /\ h = shape pre d false /\ h' = shape pre (d ++ x) e.
Proof.
  intros S H H' E N. destruct (so_some _ _ H) as (l & El & A). destruct (so_some _ _ H') as (l' & El' & A').
  assert (Go : d_st K (snd y) = MData -> d_line K (snd y') = d_line K (snd y) -> d_hdrs K (snd y') = d_hdrs K (snd y) -> d_flags K (snd y') = d_flags K (snd y) -> d_body K (snd y') = d_body K (snd y) -> exists pre d e, Headed pre /\ h = shape pre d false /\ h' = shape pre (d ++ x) e).
  { intros G1 G2 G3 G4 G5. destruct A as [(_ & -> & _)|(X & _)]; [|congruence]. rewrite G2, El in El'. injection El' as <-.
    assert (Ef : front_of (rec_now K (snd y') l) = front_of (rec_now K (snd y) l)) by (unfold rec_now, front_of, d_hdrs_out; cbn; rewrite G3, G4, G5; reflexivity).
    exists (front_of (rec_now K (snd y) l)), (d_data K (snd y)). destruct A' as [(_ & -> & _)|(_ & D')]; [exists false|exists true]; (split; [apply front_headed|]); (split; [reflexivity|]); [|rewrite (d_shape _ _ D')]; rewrite Ef; cbn [rec_now hr_data]; rewrite E; reflexivity. }
  assert (Md : inbody (d_st K (snd y)) -> d_st K (snd y) = MData) by (intros [X|[X|X]]; [|exact X|]; exfalso; destruct A as [(Y & _)|(Y & _)]; congruence).
  assert (Bd : forall w t r ev w', snd y = w -> snd y' = w' \/ (exists s, snd y' = set_stat K w' s) -> inbody (d_st K w) -> BodyCall K Sg cap w t r ev w' -> exists pre d e, Headed pre /\ h = shape pre d false /\ h' = shape pre (d ++ x) e).
  { intros w t r ev w' Ew Ew' In0 (q' & (R & _) & _ & _ & (d & Es & _) & _). rewrite Ew in *. specialize (Md In0). assert (Fl : hflag F_CHNK (d_flags K w) = false) by (destruct A as [(_ & _ & X)|(X & _)]; [exact X|congruence]).
    destruct (body_kept _ _ _ _ R Md Fl) as (B1 & _). cbn [d_view q_body] in B1. apply Go; [exact Md|..]; (destruct Ew' as [->|(s & ->)]; rewrite Es; cbn; [first [reflexivity|exact B1]|first [reflexivity|exact B1]]). }
  destruct S; cbn [snd] in *; try (exfalso; cbn in E; exact (N (long_self _ _ E))); try (exfalso; destruct A as [(Y & _)|(Y & _)]; congruence).
  - (* payload that is handed on *) apply Go; [assumption|reflexivity..].
  - eapply Bd; [reflexivity|left; reflexivity|eassumption|eassumption].
  - eapply Bd; [reflexivity|right; eexists; reflexivity|eassumption|eassumption].
  - eapply Bd; [reflexivity|right; eexists; reflexivity|eassumption|eassumption].
  - exfalso. destruct (d_st K w); cbn in E; exact (N (long_self _ _ E)).
Qed.
Lemma upto_back h h' hs x z pre d e : Headed pre -> h = shape pre d false -> h' = shape pre (d ++ x) e -> x <> [] -> Upto h' hs z -> Upto h hs (x ++ z).
Proof.
  intros Hp -> -> N (pre1 & d1 & Hp1 & E1 & ->). unfold shape in E1. injection E1 as E1 Ee. destruct (head_cut _ _ _ _ (proj1 Hp) (proj1 Hp1) E1) as (<- & E2). apply dat_same in E2. subst d1. subst e.
  exists pre, d. split; [exact Hp|]. split; [destruct x; [destruct (N eq_refl)|reflexivity]|rewrite <- app_assoc; reflexivity].
Qed.
End SIM.

(** ** A run with everything read, for a client connection that goes on *)
Section ALL.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (x : dst K).
Local Abbreviation Slog := (slog K Sg kf cap x).
Local Abbreviation Sf := (so_far K).
Local Abbreviation ds := (map i_end).
Lemma log_move M y v y' : DStep K Sg (no_undo K) cap y v y' -> forall x0 g tr, Log K Sg (no_undo K) kf cap M cap x0 g tr y -> Log K Sg (no_undo K) kf cap M cap x0 g (tr ++ [v]) y'.
Proof.
  intros S x0 g tr L. remember cap as cap1 eqn:Ec in L at 2 |- * at 2. induction L as [cap' x0 tr y St|cap' x0 tr w m c d e c' w' g tr2 y St Me A N A' Lc L IH]; [subst cap'; apply LLast; eapply DStarS; eassumption|].
  eapply LKept; try eassumption. exact (IH S eq_refl).
Qed.
Lemma log_next w m c d e c' w' : At K kf c w -> Next cap c d e c' -> At K kf c' w' -> length (d_buf K w ++ d) <= cap ->
  forall x0 g tr, Log K Sg (no_undo K) kf cap (nothing K) cap x0 g tr (LOut, w) -> Log K Sg (no_undo K) kf cap (nothing K) cap x0 (g ++ [Item K tr w m d w']) [] (LOut, w').
Proof.
  intros A N A' Lc x0 g tr L. remember cap as cap1 eqn:Ec in L at 2 |- * at 2. remember (LOut, w) as y eqn:Ey. induction L as [cap' x0 tr y St|cap' x0 tr w1 m1 c1 d1 e1 c1' w1' g tr2 y St Me B N1 B' Lc1 L IH]; subst.
  - eapply LKept; try eassumption; [exact I|]. apply LLast. constructor.
  - cbn [app]. eapply LKept; try eassumption. exact (IH eq_refl eq_refl).
Qed.
(** What was read is an execution of the client connection's side. *)
Theorem front_exe s l : Slog s l -> f_from K (s_f K s) = x /\ Exe K Sg (no_undo K) kf cap cap (to_exec K (s_f K s)).
Proof.
  unfold Exe. induction 1 as [|s l s' l' R IHslog St]; [|destruct St]; cbn [s_f to_exec x_start x_kept x_steps x_end f_from f_kept f_now f_tr f_at move front0] in *; try exact IHslog; try (destruct IHslog as (E & L); split; [exact E|]).
  - split; [reflexivity|]. apply LLast. constructor.
  - eapply log_move; eassumption.
  - eapply log_move; eassumption.
  - eapply log_move; eassumption.
  - destruct (f_at K f) as [o w] eqn:Ea. unfold cur in *. rewrite Ea in *. cbn [fst snd] in *. subst o. eapply log_next; eassumption.
Qed.
Lemma none_step p p' : pstep true K (noreq K Sg) p p' -> p_got p' = p_got p.
Proof. intros S. destruct S; try reflexivity. exfalso. destruct H0 as [h D|w c En Er _]; [exact (none_decided _ _ _ _ D)|]. unfold ends, noreq in En. cbn in En. destruct g as [|g]; [injection En as <-; discriminate Er|destruct g; discriminate En]. Qed.
Lemma got_is s l : Slog s l -> p_got (p_of K s) = nreq K (s_f K s) \/ p_got (p_of K s) = S (nreq K (s_f K s)).
Proof.
  induction 1 as [|s l s' l' R IH St]; [|destruct St]; unfold p_of, nreq in *; cbn [s_f s_q q_p f_kept move front0 with_heap took gave p_got] in *; auto.
  - right. subst p'. cbn. congruence.
  - rewrite (none_step _ _ H). auto.
  - left. rewrite length_app. cbn. lia.
Qed.

(** [e] is what the client connection comes to: the requests that were read
    are the same, and the one that is being read is complete there. *)
Definition Ext (s : sst K) (e : exec K) (hs : htx) (z : bytes) : Prop := exists rest, ends K e = ds (f_kept K (s_f K s)) ++ rest /\
  (p_got (p_of K s) = nreq K (s_f K s) /\ z = [] \/ p_got (p_of K s) = S (nreq K (s_f K s)) /\ exists wf r c, rest = wf :: r /\ rec_of K wf = Some c /\
    match Sf (cur K (s_f K s)) with Some h => D c = DFwd hs /\ Upto h hs z | None => (forall h, D c <> DFwd h) /\ z = [] end).
Definition Whole (s : sst K) (l : lst) : Prop := forall e hs z, Ext s e hs z -> exists qs ls h hs' att, qlog K e qs ls /\ LRel l ls /\ PRel h hs' z att (p_of K s) (q_p qs) /\ (forall a, q_ic qs a = q_ic (s_q K s) a) /\
  (p_got (p_of K s) = S (nreq K (s_f K s)) -> forall h0, Sf (cur K (s_f K s)) = Some h0 -> h = h0 /\ hs' = hs).
Lemma last_put h' (l : list (phi * htx)) p h : last_msg h' (l ++ [(p, h)]) = l ++ [(p, h')].
Proof. unfold last_msg. rewrite rev_app_distr. cbn. rewrite rev_involutive. reflexivity. Qed.
Lemma more_rel h h' hs z y b bs : some y -> is_nil z = hx_eom h' -> b_cur b <> None -> BRel h hs (y ++ z) true b bs -> BRel h' hs z true (more_back h' y b) bs.
Proof.
  intros N Eh Cn [Sm (l & p & L1 & L2) Cu]. split; cbn [more_back b_ph b_cur b_buf b_err b_put b_sent b_lost b_log].
  - exact Sm.
  - exists l, p. rewrite L1, last_put. auto.
  - destruct (b_cur b) as [st|]; [|congruence]. destruct (b_cur bs) as [ss|]; [|destruct Cu]. cbn [option_map more s_p s_h s_c s_put]. destruct Cu as (C1 & C2 & (_ & C3) & C4). destruct (s_c st) as [w bk]. repeat split; auto. exact (cfg_more _ _ _ _ _ N C4).
Qed.
Lemma whole_now w h : Sf w = Some h -> d_st K w = MDone -> exists c, rec_of K w = Some c /\ D c = DFwd h.
Proof. intros E S. destruct (so_some K _ _ E) as (l & El & [(X & _)|(_ & D0)]); [congruence|]. unfold rec_of. rewrite S, El. eauto. Qed.
Lemma none_now w c : Sf w = None -> rec_of K w = Some c -> forall h, D c <> DFwd h.
Proof. unfold so_far, rec_of. destruct (d_st K w); try discriminate. destruct (d_line K w); [|discriminate]. intros E [= <-] h1 E'. unfold rec_now in E. rewrite E' in E. discriminate E. Qed.
Theorem whole_run s l : Slog s l -> Whole s l.
Proof.
  induction 1 as [|s1 l1 s2 l2 R IH St1]; [|destruct St1 as [f q l v y St Sm|f p ic l a kp G W Fc Fe Ha Dn p'|f p ic l v y h h' z0 a ch G St H1 H2 Dx Nz W Fc Ha|f p ic l v y h h' z0 a G St H1 H2 Dx Nz Bc Fc Cn|f p ic l p' St Ex|f p ic l a st t rest why Bc Hl Bk Pn V11 Rs Ei Rd|f p ic l a why r Fc Hl Fs Ei|f q l m c d e c' w' G Fc Rc Lo A N A' Lc]]; intros e0 hs z X; unfold p_of in *; cbn [s_f s_q q_p q_ic] in *.
  - (* the start *) destruct X as (rest & _ & [(_ & ->)|(X & _)]); [|discriminate X]. set (h1 := shape [BSl [] [] [] (SlF false false false false false false false)] [] true).
    exists q0, l0, h1, h1, false. split; [constructor|]. split; [split; reflexivity|]. split; [|split; [reflexivity|discriminate]]. split; cbn; try discriminate; auto 20.
    + exists [BSl [] [] [] (SlF false false false false false false false)], []. split; [split; [constructor; [exact I|constructor]|do 5 eexists; reflexivity]|]. split; reflexivity.
    + split; cbn; auto 10.
  - (* the client connection moves *)
    assert (X0 : Ext (Sst K f q) e0 hs z).
    { destruct X as (rest & E & X). exists rest. split; [exact E|]. unfold p_of, nreq in *. cbn [s_f s_q move f_kept] in *. destruct X as [X|(X1 & X2)]; [left; exact X|]. destruct Sm as [Sm|Sm]; [exfalso; lia|]. right. split; [exact X1|]. change (cur K (move K f v y)) with (snd y) in X2. rewrite Sm in X2. exact X2. }
    destruct (IH _ _ _ X0) as (qs & ls & h & hs' & att & Q1 & Q2 & Q3 & Q4 & Q5). exists qs, ls, h, hs', att. repeat (split; [assumption|]). unfold nreq in *. cbn [move f_kept] in *. intros Gs h0 Eh. apply (Q5 Gs h0). destruct Sm as [Sm|Sm]; [exfalso; lia|]. change (Sf (cur K f) = Some h0). rewrite <- Sm. exact Eh.
  - (* a stream is made *)
    destruct X as (rest & E & X). unfold p_of, nreq in *. cbn [s_f s_q q_p] in *. change (p_got p') with (S (p_got p)) in X. destruct X as [(X & _)|(_ & wf & r & c & -> & Rc & X)]; [exfalso; lia|].
    assert (X0 : Ext (Sst K f (Q p ic)) e0 hs []) by (exists (wf :: r); split; [exact E|left; auto]).
    destruct (IH _ _ _ X0) as ([ps ics] & ls & h & hs' & att & Q1 & Q2 & Q3 & Q4 & _). unfold p_of, nreq in *; cbn [s_f s_q q_p q_ic] in *. pose proof (upto_nil _ _ (pr_up _ _ _ _ _ _ Q3)) as Eh. subst hs'.
    pose proof (pr_same _ _ _ _ _ _ Q3) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11). assert (Ha' : p_heap ps a = None) by (apply (heap_same _ _ _ _ _ _ a Q3); exact Ha).
    set (rq := match Sf (cur K f) with Some _ => Some hs | None => None end). set (ps' := with_stream ps a rq kp).
    assert (Nt : nth_error (ends K e0) (p_got ps) = Some wf) by (rewrite E10, G, E, nth_error_app2; rewrite length_map; [rewrite Nat.sub_diag; reflexivity|lia]).
    assert (S1 : pstep true K e0 ps ps').
    { unfold ps', with_stream. destruct ps as [hp0 w0 f0 bc0 fs0 fe0 kp0 bk0 rs0 i0 pos0 g0 z1]. cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out] in *. rewrite E1, E2, E5, W, Fc, Fe. apply PRead; [exact Ha'|].
      unfold rq. destruct (Sf (cur K f)) as [h0|]; [destruct X as (X & _); apply TFwd; exists wf, c; auto|destruct X as (X & _); eapply TNot; eassumption]. }
    set (h1 := match Sf (cur K f) with Some h0 => h0 | None => h end). set (hs1 := match Sf (cur K f) with Some _ => hs | None => h end).
    assert (Rl : PRel h1 hs1 z false p' ps').
    { pose proof Q3 as [U _ Hp _ [Bs Bl Bc] He _]. unfold p', ps', with_stream. split; cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out].
      - unfold h1, hs1. destruct (Sf (cur K f)); [exact (proj2 X)|destruct X as (_ & ->); exact U].
      - rewrite E10. repeat split; auto. unfold rq. destruct (Sf (cur K f)); reflexivity.
      - intros b. destruct (Nat.eq_dec b a) as [->|Qb]; [rewrite !upd_at; split; [reflexivity|]; cbn [so_req]; unfold rq, h1, hs1; destruct (Sf (cur K f)); [auto|discriminate]|]. rewrite !upd_off by exact Qb. pose proof (Hp b) as Hb. destruct (p_heap p b), (p_heap ps b); try destruct Hb; auto. split; [assumption|]. intros Y. exfalso. destruct (Sf (cur K f)); [injection Y as ->; exact (Qb eq_refl)|discriminate Y].
      - reflexivity.
      - split; [exact Bs|destruct att; [destruct Bl as (l1 & p1 & -> & ->); reflexivity|exact Bl]|]. destruct (b_cur (p_back p)) as [s1|], (b_cur (p_back ps)) as [s2|]; try exact Bc. destruct Bc as (C1 & C2 & C3 & C4). repeat (split; [assumption|]). destruct att; [|auto]. destruct C3 as (-> & ->). split; [|exact C4]. split; [reflexivity|]. rewrite (proj1 (proj2 (proj2 (upto_same _ _ _ U)))). reflexivity.
      - intros b Eb. destruct (Nat.eq_dec b a) as [->|Qb]; [rewrite upd_at; discriminate|rewrite upd_off by exact Qb; exact (He b Eb)].
      - intros b Eb Eb'. injection Eb as ->. exfalso. exact (He b Eb' Ha). }
    exists (Q ps' (live ps' ics)), (base_l ps ps' ls), h1, hs1, false. split; [apply QLBase; [exact Q1|exact S1|]|].
    { intros _ X1. discriminate X1. }
    split; [exact (base_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q3 Rl Q2)|]. split; [exact Rl|]. split; [exact (live_same _ _ _ _ _ _ _ _ Rl Q4)|]. intros _ h0 Eh0. unfold h1, hs1. rewrite Eh0. auto.
  - (* the stream waits for a connection *)
    destruct (body_step K Sg cap _ _ _ _ _ _ St H1 H2 Dx Nz) as (pre & d0 & e1 & Hh & Eh & Eh').
    destruct X as (rest & E & X). unfold p_of, nreq in *. cbn [s_f s_q q_p with_heap p_got move f_kept] in *. destruct X as [(X & _)|(_ & wf & r & c & -> & Rc & X)]; [exfalso; lia|]. change (cur K (move K f v y)) with (snd y) in X. rewrite H2 in X. destruct X as (Dc & U).
    pose proof (upto_back _ _ _ _ _ _ _ _ Hh Eh Eh' Nz U) as U0. assert (X0 : Ext (Sst K f (Q p ic)) e0 hs (z0 ++ z)) by (exists (wf :: r); split; [exact E|right; split; [exact G|]; exists wf, r, c; cbn [s_f]; rewrite H1; auto]).
    destruct (IH _ _ _ X0) as (qs & ls & h1 & hs1 & att & Q1 & Q2 & Q3 & Q4 & Q5). unfold p_of, nreq in *; cbn [s_f s_q q_p q_ic] in *. destruct (Q5 G h H1) as (-> & ->). exists qs, ls, h', hs, att. split; [exact Q1|]. split; [exact Q2|].
    pose proof Q3 as [_ Es Hp Wt Bk He Bo]. pose proof (Wt a W) as ->. split; [|split; [exact Q4|]].
    + split; cbn [with_heap p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out]; auto.
      * intros b. pose proof (Hp b) as Hb. destruct (Nat.eq_dec b a) as [->|Qb]; [|rewrite upd_off by exact Qb; destruct (p_heap p b), (p_heap (q_p qs) b); try destruct Hb; auto; split; [assumption|]; intros Y; congruence].
        rewrite upd_at. rewrite Ha in Hb. destruct (p_heap (q_p qs) a); [|exact Hb]. cbn [so_ch so_req] in *. destruct Hb as (Hb1 & Hb2). split; [exact Hb1|]. intros Y. split; [reflexivity|exact (proj2 (Hb2 Y))].
      * destruct Bk as [B1 B2 B3]. split; assumption.
      * intros b Eb. apply put_live. exact (He b Eb).
    + intros _ h0 Eh0. change (cur K (move K f v y)) with (snd y) in Eh0. rewrite H2 in Eh0. injection Eh0 as <-. auto.
  - (* and the one that has it *)
    destruct (body_step K Sg cap _ _ _ _ _ _ St H1 H2 Dx Nz) as (pre & d0 & e1 & Hh & Eh & Eh').
    destruct X as (rest & E & X). unfold p_of, nreq in *. cbn [s_f s_q q_p with_heap p_got move f_kept] in *. destruct X as [(X & _)|(_ & wf & r & c & -> & Rc & X)]; [exfalso; lia|]. change (cur K (move K f v y)) with (snd y) in X. rewrite H2 in X. destruct X as (Dc & U).
    pose proof (upto_back _ _ _ _ _ _ _ _ Hh Eh Eh' Nz U) as U0. assert (X0 : Ext (Sst K f (Q p ic)) e0 hs (z0 ++ z)) by (exists (wf :: r); split; [exact E|right; split; [exact G|]; exists wf, r, c; cbn [s_f]; rewrite H1; auto]).
    destruct (IH _ _ _ X0) as (qs & ls & h1 & hs1 & att & Q1 & Q2 & Q3 & Q4 & Q5). unfold p_of, nreq in *; cbn [s_f s_q q_p q_ic] in *. destruct (Q5 G h H1) as (-> & ->). exists qs, ls, h', hs, att. split; [exact Q1|]. split; [exact Q2|].
    pose proof Q3 as [_ Es Hp Wt Bk He Bo]. pose proof (Bo a Fc Bc) as ->. split; [|split; [exact Q4|]].
    + split; cbn [with_heap p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out]; auto.
      * intros b. pose proof (Hp b) as Hb. destruct (p_heap p b), (p_heap (q_p qs) b); try destruct Hb; auto. split; [assumption|]. intros Y. discriminate (Wt b Y).
      * apply (more_rel h); auto. symmetry. exact (proj1 (proj2 (proj2 (upto_same _ _ _ U)))).
    + intros _ h0 Eh0. change (cur K (move K f v y)) with (snd y) in Eh0. rewrite H2 in Eh0. injection Eh0 as <-. auto.
  - (* the program's other steps *)
    pose proof (none_step _ _ St) as Gg. assert (X0 : Ext (Sst K f (Q p ic)) e0 hs z) by (unfold Ext, p_of in *; cbn [s_f s_q q_p] in *; rewrite Gg in X; exact X).
    destruct (IH _ _ _ X0) as ([ps ics] & ls & h & hs' & att & Q1 & Q2 & Q3 & Q4 & Q5). unfold p_of, nreq in *; cbn [s_f s_q q_p q_ic] in *. destruct (prog_step K Sg e0 _ _ _ _ _ _ _ Q3 St) as (ps' & att' & S1 & Rl).
    exists (Q ps' (live ps' ics)), (base_l ps ps' ls), h, hs', att'. pose proof (pr_same _ _ _ _ _ _ Q3) as (_ & E2 & _ & E4 & _). pose proof (pr_same _ _ _ _ _ _ Rl) as (_ & _ & _ & E4' & _).
    split; [apply QLBase; [exact Q1|exact S1|]|]. { rewrite E4, E4', E2. intros Y1 Y2 a Ea. rewrite Q4. exact (Ex Y1 Y2 a Ea). }
    split; [exact (base_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q3 Rl Q2)|]. split; [exact Rl|]. split; [exact (live_same _ _ _ _ _ _ _ _ Rl Q4)|]. rewrite Gg. exact Q5.
  - (* a 100 is read *)
    destruct (IH _ _ _ X) as ([ps ics] & ls & h & hs' & att & Q1 & Q2 & Q3 & Q4 & Q5). unfold p_of, nreq in *. cbn [s_f s_q q_p q_ic] in *. pose proof Q3 as [U (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11) Hp Wt Rb He Bo]. pose proof Q2 as [La Lf Lr Lw].
    pose proof (br_cur _ _ _ _ _ _ Rb) as Cu. rewrite Bk in Cu. destruct (b_cur (p_back ps)) as [ss|] eqn:Cs; [|destruct Cu]. destruct Cu as (_ & C2 & C3 & _).
    assert (Ve : ver_of (s_h ss) = ver_of (s_h st)) by (destruct att; destruct C3 as (Y & Y'); [rewrite Y, Y'; exact (proj1 (proj2 (upto_same _ _ _ U)))|rewrite Y; reflexivity]).
    exists (Q (took ps (length t)) (upd ics a (ics a ++ [why]))), (read_l ps a (length t) ls), h, hs', att. split; [|split; [|split; [|split; [|exact Q5]]]].
    + eapply (QLRead K e0 ps ics ls a ss t rest why); [exact Q1|congruence|intros Y; apply Hl; apply (heap_same _ _ _ _ _ _ a Q3); exact Y|exact Cs|congruence|congruence|congruence|congruence|exact Rd].
    + unfold read_l. split; cbn [l_lab l_fin l_R l_W]; auto.
      * intros b. destruct (Nat.eq_dec b a) as [->|Qb]; [rewrite !upd_at, La, Lr; reflexivity|rewrite !upd_off by exact Qb; apply La].
      * unfold now_up. rewrite Lr, E9, (brel_len _ _ _ _ _ _ Rb). reflexivity.
    + split; cbn [q_p took p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out]; auto. repeat split; try assumption. congruence.
    + intros b. cbn [q_ic]. destruct (Nat.eq_dec b a) as [->|Qb]; [rewrite !upd_at, Q4; reflexivity|rewrite !upd_off by exact Qb; apply Q4].
  - (* and written *)
    destruct (IH _ _ _ X) as ([ps ics] & ls & h & hs' & att & Q1 & Q2 & Q3 & Q4 & Q5). unfold p_of, nreq in *. cbn [s_f s_q q_p q_ic] in *. pose proof Q3 as [U (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11) Hp Wt Rb He Bo]. pose proof Q2 as [La Lf Lr Lw].
    exists (Q (gave ps (text100 why)) (upd ics a r)), (write_l ps a (length (text100 why)) ls), h, hs', att. split; [|split; [|split; [|split; [|exact Q5]]]].
    + eapply (QLWrite K e0 ps ics ls a why r); [exact Q1|congruence|intros Y; apply Hl; apply (heap_same _ _ _ _ _ _ a Q3); exact Y|congruence|congruence].
    + unfold write_l, now_cl. split; cbn [l_lab l_fin l_R l_W]; auto.
      * intros b. destruct (Nat.eq_dec b a) as [->|Qb]; [rewrite !upd_at, La; reflexivity|rewrite !upd_off by exact Qb; apply La].
      * rewrite Lw, E10, E11, La. reflexivity.
    + split; cbn [q_p gave p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out]; auto. repeat split; try assumption. congruence.
    + intros b. cbn [q_ic]. destruct (Nat.eq_dec b a) as [->|Qb]; [rewrite !upd_at; reflexivity|rewrite !upd_off by exact Qb; apply Q4].
  - (* the next request *)
    destruct X as (rest & E & X). unfold p_of, nreq in *. cbn [s_f s_q f_kept] in *. rewrite length_app in *. cbn [length] in *. destruct X as [(_ & ->)|(X & _)]; [|exfalso; lia].
    destruct (rec_of K (cur K f)) as [c0|] eqn:Rf; [|congruence]. assert (Sd : d_st K (cur K f) = MDone) by (unfold rec_of in Rf; destruct (d_st K (cur K f)); try discriminate Rf; reflexivity).
    set (h1 := match Sf (cur K f) with Some h0 => h0 | None => hs end).
    assert (X0 : Ext (Sst K f q) e0 h1 []).
    { exists (cur K f :: rest). cbn [s_f s_q]. split; [rewrite E, map_app, <- app_assoc; reflexivity|]. right. split; [exact G|]. exists (cur K f), rest, c0. split; [reflexivity|]. split; [exact Rf|]. unfold h1. destruct (Sf (cur K f)) as [h0|] eqn:Es; [|split; [exact (none_now _ _ Es Rf)|reflexivity]].
      destruct (whole_now _ _ Es Sd) as (c1 & Y1 & Y2). rewrite Rf in Y1. injection Y1 as <-. split; [exact Y2|exact (upto_whole _ _ Y2)]. }
    destruct (IH _ _ _ X0) as (qs & ls & h & hs' & att & Q1 & Q2 & Q3 & Q4 & Q5). exists qs, ls, h, hs', att. repeat (split; [assumption|]). intros Y. exfalso. unfold p_of, nreq in *. cbn [s_f s_q] in *. lia.
Qed.
End ALL.

(** ** IV758: with the current request complete, a run of [HapInterim] *)
Section RESULTS.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (x : dst K).
Local Abbreviation Slog := (slog K Sg kf cap x).
(** The same program state, but for how the blocks that wait are cut. *)
Record Alike (p ps : pst) : Prop := mkAlike {
  al_prog : p_wait ps = p_wait p /\ p_fcur ps = p_fcur p /\ p_bcur ps = p_bcur p /\ p_fsent ps = p_fsent p /\ p_fend ps = p_fend p /\ p_keep ps = p_keep p /\
    p_res ps = p_res p /\ p_in ps = p_in p /\ p_pos ps = p_pos p /\ p_got ps = p_got p /\ p_out ps = p_out p;
  al_heap : forall b, match p_heap p b, p_heap ps b with None, None => True | Some o, Some os => so_ch os = so_ch o | _, _ => False end;
  al_back : b_ph (p_back ps) = b_ph (p_back p) /\ b_buf (p_back ps) = b_buf (p_back p) /\ b_err (p_back ps) = b_err (p_back p) /\ b_put (p_back ps) = b_put (p_back p) /\ b_sent (p_back ps) = b_sent (p_back p) /\ b_lost (p_back ps) = b_lost (p_back p) /\ b_log (p_back ps) = b_log (p_back p);
  al_cur : match b_cur (p_back p), b_cur (p_back ps) with None, None => True | Some s, Some ss => s_p ss = s_p s /\ s_h ss = s_h s /\ s_put ss = s_put s /\ fst (s_c ss) = fst (s_c s) | _, _ => False end }.
Lemma rel_alike h att p ps : PRel h h [] att p ps -> Alike p ps.
Proof.
  intros [_ E Hp _ [(B1 & B2 & B3 & B4 & B5 & B6) L Cu] _ _]. split; [exact E|intros b; pose proof (Hp b) as Hb; destruct (p_heap p b), (p_heap ps b); try exact Hb; exact (proj1 Hb)| |].
  - repeat (split; [assumption|]). destruct att; [destruct L as (l & p0 & -> & ->); reflexivity|exact L].
  - destruct (b_cur (p_back p)), (b_cur (p_back ps)); try exact Cu. destruct Cu as (C1 & C2 & C3 & C4). split; [exact C1|]. split; [destruct att; destruct C3; congruence|]. split; [exact C2|]. symmetry. exact (cfg_state _ _ _ C4).
Qed.
Theorem projection s l : Slog s l -> p_got (p_of K s) = nreq K (s_f K s) \/ rec_of K (cur K (s_f K s)) <> None ->
  exists qs ls, qlog K (to_exec K (s_f K s)) qs ls /\ Alike (p_of K s) (q_p qs) /\ (forall a, q_ic qs a = q_ic (s_q K s) a) /\ LRel l ls.
Proof.
  intros R D. assert (X : exists hs, Ext K s (to_exec K (s_f K s)) hs []).
  { destruct (got_is _ _ _ _ _ _ _ R) as [G|G]; [exists (Htx [] true); exists [cur K (s_f K s)]; split; [reflexivity|left; auto]|].
    destruct D as [D|D]; [lia|]. destruct (rec_of K (cur K (s_f K s))) as [c|] eqn:Rc; [|congruence]. assert (Sd : d_st K (cur K (s_f K s)) = MDone) by (unfold rec_of in Rc; destruct (d_st K (cur K (s_f K s))); try discriminate Rc; reflexivity).
    destruct (so_far K (cur K (s_f K s))) as [h|] eqn:Es.
    - exists h, [cur K (s_f K s)]. split; [reflexivity|]. right. split; [exact G|]. exists (cur K (s_f K s)), [], c. rewrite Es. destruct (whole_now _ _ _ Es Sd) as (c1 & Y1 & Y2). rewrite Rc in Y1. injection Y1 as <-. split; [reflexivity|]. split; [exact Rc|]. split; [exact Y2|exact (upto_whole _ _ Y2)].
    - exists (Htx [] true), [cur K (s_f K s)]. split; [reflexivity|]. right. split; [exact G|]. exists (cur K (s_f K s)), [], c. rewrite Es. split; [reflexivity|]. split; [exact Rc|]. split; [exact (none_now _ _ _ Es Rc)|reflexivity]. }
  destruct X as (hs & X). destruct (whole_run _ _ _ _ _ _ _ R _ _ _ X) as (qs & ls & h & hs' & att & Q1 & Q2 & Q3 & Q4 & _). exists qs, ls. split; [exact Q1|]. split; [|auto].
  pose proof (upto_nil _ _ (pr_up _ _ _ _ _ _ Q3)) as ->. exact (rel_alike _ _ _ _ Q3).
Qed.

(** ** IV758: every run of [HapInterim] is one here *)
Lemma quiet_star f q l tr y : Slog (Sst K f q) l -> p_got (q_p q) = nreq K f -> DStar K Sg (no_undo K) cap (f_at K f) tr y -> Slog (Sst K (Fr K (f_from K f) (f_kept K f) (f_now K f) (f_tr K f ++ tr) y) q) l.
Proof.
  intros R G S. induction S as [|tr y e z S IH St]; [rewrite app_nil_r; destruct f; exact R|]. rewrite app_assoc.
  exact (SLS K Sg kf cap x _ _ _ _ IH (CQuiet K Sg kf cap (Fr K (f_from K f) (f_kept K f) (f_now K f) (f_tr K f ++ tr) y) q l e z St (or_introl G))).
Qed.
(** The client connection of [e], when number [n] has just been read. *)
Definition At_n (e : exec K) (n : nat) (f : front K) : Prop := f_from K f = x_start e /\ nreq K f = n /\ exists g, x_kept e = f_kept K f ++ g /\
  match g with
  | [] => f_at K f = x_end e
  | i :: g' => f_tr K f = i_steps K i /\ f_at K f = (LOut, i_end i) /\ exists c d e1 c', At K kf c (i_end i) /\ Next cap c d e1 c' /\ At K kf c' (i_next K i) /\ d = i_idle K i /\ length (d_buf K (i_end i) ++ d) <= cap /\
      Log K Sg (no_undo K) kf cap (nothing K) cap (i_next K i) g' (x_steps e) (x_end e)
  end.
Lemma at_end e n f : At_n e n f -> nth_error (ends K e) n = Some (cur K f).
Proof.
  intros (_ & <- & g & E & H). unfold ends, nreq. rewrite E, map_app, <- app_assoc, nth_error_app2; rewrite length_map; [|lia]. rewrite Nat.sub_diag. unfold cur. destruct g as [|i g]; [rewrite H; reflexivity|destruct H as (_ & -> & _); reflexivity].
Qed.
Lemma go_full e f q l g : Slog (Sst K f q) l -> p_got (q_p q) = nreq K f -> f_tr K f = [] -> f_at K f = (LOut, f_now K f) -> f_from K f = x_start e -> x_kept e = f_kept K f ++ g ->
  Log K Sg (no_undo K) kf cap (nothing K) cap (f_now K f) g (x_steps e) (x_end e) -> exists f', Slog (Sst K f' q) l /\ At_n e (nreq K f) f'.
Proof.
  intros R G T0 A0 F0 Eg L. inversion L as [tr y S|tr w m c d e1 c' w' g' tr2 y S _ A N A' Lc L']; subst.
  - rewrite <- A0 in S. eexists. split; [exact (quiet_star _ _ _ _ _ R G S)|]. split; [exact F0|]. split; [reflexivity|]. exists []. split; [exact Eg|reflexivity].
  - rewrite <- A0 in S. eexists. split; [exact (quiet_star _ _ _ _ _ R G S)|]. split; [exact F0|]. split; [reflexivity|]. eexists. split; [exact Eg|]. cbn [f_tr f_at i_steps i_end i_idle i_next]. rewrite T0. split; [reflexivity|]. split; [reflexivity|]. exists c, d, e1, c'. auto 10.
Qed.
Lemma go_next e n f q l w : Slog (Sst K f q) l -> At_n e n f -> p_got (q_p q) = S n -> p_fcur (q_p q) = None -> rec_of K (cur K f) <> None -> nth_error (ends K e) (S n) = Some w -> exists f', Slog (Sst K f' q) l /\ At_n e (S n) f'.
Proof.
  intros R (F0 & Nf & g & Eg & H) G Fc Rc En. destruct g as [|i g].
  { exfalso. rewrite app_nil_r in Eg. assert (S n < length (ends K e)) by (apply nth_error_Some; congruence). unfold ends, nreq in *. rewrite length_app, length_map, Eg in H0. cbn in H0. lia. }
  destruct H as (Tr & Fa & c & d & e1 & c' & A & N & A' & -> & Lc & L). assert (Cu : cur K f = i_end i) by (unfold cur; rewrite Fa; reflexivity).
  assert (R1 : Slog (Sst K (Fr K (f_from K f) (f_kept K f ++ [Item K (f_tr K f) (cur K f) (i_modes i) (i_idle K i) (i_next K i)]) (i_next K i) [] (LOut, i_next K i)) q) l).
  { eapply SLS; [exact R|]. eapply CNext; [rewrite Nf; exact G|exact Fc|exact Rc|rewrite Fa; reflexivity|rewrite Cu; exact A|exact N|exact A'|rewrite Cu; exact Lc]. }
  rewrite Cu, Tr in R1. replace (Item K (i_steps K i) (i_end i) (i_modes i) (i_idle K i) (i_next K i)) with i in R1 by (destruct i; reflexivity).
  destruct (go_full e _ q l g R1) as (f' & R2 & A2); cbn [f_tr f_at f_now f_from f_kept nreq]; auto.
  - unfold nreq in *. cbn [f_kept]. rewrite length_app. cbn. lia.
  - rewrite Eg, <- app_assoc. reflexivity.
  - exists f'. split; [exact R2|]. replace (S n) with (nreq K (Fr K (f_from K f) (f_kept K f ++ [i]) (i_next K i) [] (LOut, i_next K i))); [exact A2|]. unfold nreq in *. cbn [f_kept]. rewrite length_app. cbn. lia.
Qed.
Lemma other_step e p p' : pstep true K e p p' -> pstep true K (noreq K Sg) p p' \/
  (p_wait p = None /\ p_fcur p = None /\ p_fend p = false /\ exists a kp rq, p_heap p a = None /\ Taken_in K e (p_got p) rq /\ p' = with_stream p a rq kp).
Proof. intros S. destruct S; try (left; econstructor; eassumption). right. cbn. repeat (split; [reflexivity|]). exists a, kp', rq. auto. Qed.
Theorem embedding e q l : qlog K e q l -> Exe K Sg (no_undo K) kf cap cap e -> x_start e = x ->
  exists f, Slog (Sst K f q) l /\ (p_got (q_p q) = 0 /\ f = front0 K x \/ exists n, p_got (q_p q) = S n /\ At_n e n f /\ rec_of K (cur K f) <> None).
Proof.
  intros R X E0. induction R as [|p p' ic l R IH S Ex|p ic l a st t rest why R IH Bc Hl Bk Pn V11 Rs Ei Rd|p ic l a why r R IH Fc Hl Fs Ei].
  - exists (front0 K x). split; [constructor|left; auto].
  - destruct IH as (f & Rf & Po). destruct (other_step _ _ _ S) as [S'|(W & Fc & Fe & a & kp & rq & Ha & Tk & ->)].
    + exists f. split; [exact (SLS K Sg kf cap x _ _ _ _ Rf (COther K Sg kf cap _ _ _ _ _ S' Ex))|]. cbn [q_p] in *. rewrite (none_step K Sg _ _ S'). exact Po.
    + cbn [q_p] in *. assert (Nt : exists w, nth_error (ends K e) (p_got p) = Some w) by (destruct Tk as [h (w & c & En & _)|w c En _ _]; eauto). destruct Nt as (w & Nt).
      assert (A : exists f', Slog (Sst K f' (Q p ic)) l /\ At_n e (p_got p) f').
      { destruct Po as [(G & ->)|(n & G & A & Rc)].
        - rewrite G. apply (go_full e (front0 K x) _ _ (x_kept e) Rf G eq_refl eq_refl (eq_sym E0) eq_refl). unfold Exe in X. rewrite E0 in X. exact X.
        - rewrite G in *. exact (go_next _ _ _ _ _ _ Rf A G Fc Rc Nt). }
      destruct A as (f' & R1 & A1). pose proof (at_end _ _ _ A1) as Nc. rewrite Nt in Nc. injection Nc as ->.
      assert (Q0 : rec_of K (cur K f') <> None /\ so_far K (cur K f') = rq).
      { destruct Tk as [h (w & c & En & Rc & Dc)|w c En Rc Dc]; rewrite Nt in En; injection En as <-; (split; [congruence|]); unfold rec_of in Rc; unfold so_far, rec_now; destruct (d_st K (cur K f')); try discriminate Rc; destruct (d_line K (cur K f')); try discriminate Rc; injection Rc as <-; [rewrite Dc; reflexivity|].
        destruct (D _) eqn:Q; try reflexivity. destruct (Dc _ eq_refl). }
      destruct Q0 as (Rc & <-). exists f'. split; [|right; exists (p_got p); auto].
      refine (SLS K Sg kf cap x _ _ _ _ R1 (CRead K Sg kf cap f' p ic l a kp _ W Fc Fe Ha _)); [symmetry; exact (proj1 (proj2 A1))|]. right. unfold rec_of in Rc. destruct (d_st K (cur K f')); congruence.
  - destruct IH as (f & Rf & Po). exists f. split; [eapply SLS; [exact Rf|eapply CRead100; eassumption]|exact Po].
  - destruct IH as (f & Rf & Po). exists f. split; [eapply SLS; [exact Rf|eapply CWrite100; eassumption]|exact Po].
Qed.
End RESULTS.
