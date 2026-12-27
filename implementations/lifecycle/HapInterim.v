(** * IV725, IV727, IV728, IV734: HAProxy, with informational responses

    [HapPtr.pst] is HAProxy 3.5.0 with its pointers; its step [PResp] takes
    one final response from the server connection.  Here the same program
    also takes "100 Continue" responses and writes them on, read in the
    source (IV-O412):

    - [http_wait_for_response]: a response with a code below 200, not 101,
      if both messages are HTTP/1.1, is forwarded, [rsp->msg_state] goes
      back to HTTP_MSG_RPBEFORE and the next response is waited for; in
      mux_h1.c [h1m_init_res] resets the parser alone.  The stream, its two
      connections and [h1s] stay;
    - it stands in the response channel [s->res] of its stream, in the order
      of arrival, before the final response;
    - [h1_process_mux] writes it, with no "Connection" field, and does not
      set the end of the response.

    The state [qst] is [pst] with a list of the reason texts that wait in
    each stream's channel, and three steps:
    - [QBase]: a step of [pst], on the same fields.  A final response is
      written only when nothing waits before it;
    - [QRead]: the stream that the server connection points to takes a 100;
    - [QWrite]: the stream that the client connection points to writes the
      first that waits.
    No step names a request number or a response number, and none says that
    the two streams are the same.  Outside: a 100 with fields, other codes
    below 200, a 100 that HAProxy makes itself (see the report).

    [qlog] puts the two lists of events and, for each stream, the positions
    of those that wait beside a run.  It adds nothing: [qlog_any].

    Results:
    - [forget] (IV732): without its informational responses a run is one of
      [HapPtr.plog]; the final responses keep their octets and origin;
    - [plain_run] (IV732): and each run of [HapPtr] is one here;
    - [stays] (IV727): a step for a 100 changes neither the stream of either
      connection, nor the count of requests, nor the server connection's
      state, nor whether a final response was read or written;
    - [taken] (IV728): the events of either connection are [Counted]: each
      belongs to one request, and the final one is the last of it;
    - [owner] (IV734): an event written for request [i] is a relay of one
      that was read for the message that was forwarded for [i];
    - [ordered], [none_lost]: relays keep the order, and what was read
      before a relayed event of the same message was relayed.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Grammar Spec HSExec HapHeaders.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapSafe HapRelay HapRespSrc HapRespObs RespText HapRespOut CloseRules HapClose HapPtr RespCut RespEvents HccExpand.
From FvHttp Require HapResp HapReq HapTrace.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** A 100 on the wire *)
Definition ver_of (h : htx) : bytes := match hx_blks h with BSl _ _ v _ :: _ => v | _ => [] end.
Definition Reads100 (t rest why : bytes) : Prop :=
  exists v x s, HapResp.prun HapResp.PBefore (t ++ rest) = HapResp.PDone v 100 why x /\ hap_headers false ix0r x = HDone s [] rest /\ HapResp.head_ok 100 v s [] = true /\ HapReq.ver11 v = true.
Definition text100 (why : bytes) : bytes := resp_text 100 (put_reason 100 why) [] [].
Lemma reads100_any t rest why rest' : Reads100 t rest why -> Reads100 t rest' why.
Proof.
  intros (v & x & s & P & H & O & V). destruct (prun_cut _ _ _ _ _ _ P) as (a & Ea & A). destruct (headers_cut _ _ _ _ _ _ H) as (b & -> & B). assert (t = a ++ b) as -> by (apply (app_inv_tail rest); rewrite Ea, app_assoc; reflexivity).
  exists v, (b ++ rest'), s. rewrite <- app_assoc. split; [apply A|]. split; [apply B|]. auto.
Qed.
Lemma reads100_same t rest why t' rest' why' : Reads100 t rest why -> Reads100 t' rest' why' -> t ++ rest = t' ++ rest' -> t = t' /\ rest = rest' /\ why = why'.
Proof.
  intros (v & x & s & P & H & _) (v' & x' & s' & P' & H' & _) E. rewrite E, P' in P. injection P as -> -> ->. rewrite H' in H. injection H as _ ->. split; [exact (app_inv_tail _ _ _ E)|auto].
Qed.
(** No reader takes one for the other. *)
Lemma reads100_not t rest why q m t' rest' r : Reads100 t rest why -> Reads1 q m t' rest' r -> t ++ rest = t' ++ rest' -> False.
Proof. intros (v & x & s & P & _) (_ & (v' & w' & x' & P') & L) E. rewrite E, P' in P. injection P as _ E' _ _. lia. Qed.
Lemma reads100_some t rest why : Reads100 t rest why -> t <> [].
Proof.
  intros (v & x & s & P & H & _) ->. cbn [app] in P. destruct (prun_cut _ _ _ _ _ _ P) as (a & Ea & A). destruct (headers_cut _ _ _ _ _ _ H) as (b & -> & _).
  assert (a = []) as ->. { apply (f_equal (@length _)) in Ea. rewrite !length_app in Ea. destruct a; [reflexivity|cbn in Ea; lia]. } specialize (A []). discriminate A.
Qed.

(** ** The program *)
Record qst := Q { q_p : pst; q_ic : nat -> list bytes }.
Definition q0 : qst := Q p0 (fun _ => []).
Definition took (p : pst) (n : nat) : pst := P (p_heap p) (p_wait p) (p_fcur p) (p_bcur p) (p_fsent p) (p_fend p) (p_keep p) (p_back p) (p_res p) (p_in p) (p_pos p + n) (p_got p) (p_out p).
Definition gave (p : pst) (t : bytes) : pst := P (p_heap p) (p_wait p) (p_fcur p) (p_bcur p) (p_fsent p) (p_fend p) (p_keep p) (p_back p) (p_res p) (p_in p) (p_pos p) (p_got p) (p_out p ++ t).
(** A stream that is freed takes its channel with it. *)
Definition live {T : Type} (p : pst) (f : nat -> list T) : nat -> list T := fun a => match p_heap p a with None => [] | Some _ => f a end.

(** ** The events beside it *)
Record lst := L { l_lab : nat -> list nat; l_fin : nat -> option nat; l_R : list ev; l_W : list wev }.
Definition l0 : lst := L (fun _ => []) (fun _ => None) [] [].
Definition now_up (p : pst) : nat := pred (length (b_log (p_back p))).
Definition now_cl (p : pst) : nat := pred (p_got p).
Definition base_l (p p' : pst) (l : lst) : lst :=
  L (live p' (l_lab l))
    (fun a => match p_heap p' a with
      | Some o => match so_ch o with None => None | Some _ => if p_pos p' =? p_pos p then l_fin l a else match p_bcur p with Some b => if b =? a then Some (length (l_R l)) else l_fin l a | None => l_fin l a end end
      | None => None end)
    (l_R l ++ if p_pos p' =? p_pos p then [] else [Ev (now_up p) true (p_pos p, p_pos p')])
    (l_W l ++ if length (p_out p') =? length (p_out p) then [] else [(Ev (now_cl p) true (length (p_out p), length (p_out p')), match p_fcur p with Some a => l_fin l a | None => None end)]).
Definition read_l (p : pst) (a n : nat) (l : lst) : lst := L (upd (l_lab l) a (l_lab l a ++ [length (l_R l)])) (l_fin l) (l_R l ++ [Ev (now_up p) false (p_pos p, p_pos p + n)]) (l_W l).
Definition write_l (p : pst) (a n : nat) (l : lst) : lst := L (upd (l_lab l) a (tl (l_lab l a))) (l_fin l) (l_R l) (l_W l ++ [(Ev (now_cl p) false (length (p_out p), length (p_out p) + n), hd_error (l_lab l a))]).

Section RUN.
Variables (K : Type) (e : exec K).
Inductive qstep : qst -> qst -> Prop :=
| QBase p p' ic : pstep true K e p p' -> (p_fsent p = false -> p_fsent p' = true -> forall a, p_fcur p = Some a -> ic a = []) -> qstep (Q p ic) (Q p' (live p' ic))
| QRead p ic a st t rest why : p_bcur p = Some a -> p_heap p a <> None -> b_cur (p_back p) = Some st -> s_put st <> [] -> HapReq.ver11 (ver_of (s_h st)) = true -> p_res p = false ->
    skipn (p_pos p) (p_in p) = t ++ rest -> Reads100 t rest why -> qstep (Q p ic) (Q (took p (length t)) (upd ic a (ic a ++ [why])))
| QWrite p ic a why l : p_fcur p = Some a -> p_heap p a <> None -> p_fsent p = false -> ic a = why :: l -> qstep (Q p ic) (Q (gave p (text100 why)) (upd ic a l)).
Inductive qrun : qst -> Prop :=
| QR0 : qrun q0
| QRS q q' : qrun q -> qstep q q' -> qrun q'.

Inductive qlog : qst -> lst -> Prop :=
| QL0 : qlog q0 l0
| QLBase p p' ic l : qlog (Q p ic) l -> pstep true K e p p' -> (p_fsent p = false -> p_fsent p' = true -> forall a, p_fcur p = Some a -> ic a = []) -> qlog (Q p' (live p' ic)) (base_l p p' l)
| QLRead p ic l a st t rest why : qlog (Q p ic) l -> p_bcur p = Some a -> p_heap p a <> None -> b_cur (p_back p) = Some st -> s_put st <> [] -> HapReq.ver11 (ver_of (s_h st)) = true -> p_res p = false ->
    skipn (p_pos p) (p_in p) = t ++ rest -> Reads100 t rest why -> qlog (Q (took p (length t)) (upd ic a (ic a ++ [why]))) (read_l p a (length t) l)
| QLWrite p ic l a why r : qlog (Q p ic) l -> p_fcur p = Some a -> p_heap p a <> None -> p_fsent p = false -> ic a = why :: r -> qlog (Q (gave p (text100 why)) (upd ic a r)) (write_l p a (length (text100 why)) l).
Theorem qlog_any q : qrun q <-> exists l, qlog q l.
Proof.
  split.
  - induction 1 as [|q q' _ (l & IH) S]; [exists l0; exact QL0|]. destruct S; eexists; [eapply QLBase|eapply QLRead|eapply QLWrite]; eassumption.
  - intros (l & R). induction R; [exact QR0| | |]; (eapply QRS; [eassumption|]); [apply QBase|eapply QRead|eapply QWrite]; eassumption.
Qed.

(** *** IV727: the transaction goes on *)
Theorem stays q q' : qstep q q' -> pstep true K e (q_p q) (q_p q') \/
  p_fcur (q_p q') = p_fcur (q_p q) /\ p_bcur (q_p q') = p_bcur (q_p q) /\ p_wait (q_p q') = p_wait (q_p q) /\ p_heap (q_p q') = p_heap (q_p q) /\ p_got (q_p q') = p_got (q_p q) /\ p_back (q_p q') = p_back (q_p q) /\
  p_fsent (q_p q') = p_fsent (q_p q) /\ p_fend (q_p q') = p_fend (q_p q) /\ p_keep (q_p q') = p_keep (q_p q) /\ p_res (q_p q') = p_res (q_p q).
Proof. intros [p p' ic S _|p ic a st t rest why _ _ _ _ _ _ _ _|p ic a why l _ _ _ _]; [left; exact S|right..]; cbn; repeat split. Qed.
End RUN.

(** ** Without its informational responses (IV732)

    [ph] has the same streams, pointers and flags; of the octets it has only
    those of the final responses.  It takes octets from the server when it
    reads them, not before. *)
Section SIM.
Variables (K : Type) (e : exec K).
Local Ltac flat := cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out] in *.
Record Same (p ph : pst) : Prop := mkSame {
  sa_heap : p_heap ph = p_heap p; sa_wait : p_wait ph = p_wait p; sa_fcur : p_fcur ph = p_fcur p; sa_bcur : p_bcur ph = p_bcur p;
  sa_fsent : p_fsent ph = p_fsent p; sa_fend : p_fend ph = p_fend p; sa_keep : p_keep ph = p_keep p; sa_back : p_back ph = p_back p; sa_res : p_res ph = p_res p; sa_got : p_got ph = p_got p;
  sa_pos : p_pos ph = length (p_in ph) }.
Definition Num (ph : pst) (lg : list ((nat * nat) * bool)) (y : yst) (a : list bool) (nm : nat -> nat) : Prop :=
  plog true K e ph lg /\ exists k, (hrun as_read K e y (p_out ph) k a /\ map wr_is (y_wr y) = lg) /\ Rel ph y k nm.
Record Moved (p p' ph ph' : pst) (lg lg' : list ((nat * nat) * bool)) (y y' : yst) (a a' : list bool) (nm nm' : nat -> nat) : Prop := mkMoved {
  mv_same : Same p' ph';
  mv_num : Num ph' lg' y' a' nm';
  mv_name : forall b, p_heap p b <> None -> nm' b = nm b;
  mv_att : exists l, y_att y' = y_att y ++ l;
  mv_rd : map rd_at (y_rd y') = map rd_at (y_rd y) ++ (if p_pos p' =? p_pos p then [] else [(length (p_in ph), length (p_in ph'))]);
  mv_mode : exists x, a' = a ++ x;
  mv_in : p_in ph' = p_in ph ++ at_place (p_in p') (p_pos p, p_pos p');
  mv_out : p_out ph' = p_out ph ++ skipn (length (p_out p)) (p_out p');
  mv_lg : lg' = lg ++ if length (p_out p') =? length (p_out p) then [] else [((length (p_out ph), length (p_out ph')), answers p)];
  mv_pos : p_pos p' <= length (p_in p') }.
Lemma place_none z n : at_place z (n, n) = []. Proof. unfold at_place. cbn. rewrite Nat.sub_diag. reflexivity. Qed.
Lemma num_step ph ph' lg y a nm : Num ph lg y a nm -> pstep true K e ph ph' -> exists y' a' nm', Num ph' (lg ++ wrote ph ph') y' a' nm' /\ Keeps ph ph' y a nm y' a' nm'.
Proof.
  intros (R & k & H & Re) S. destruct (sim_step K e _ _ _ _ _ _ _ H Re S) as (y' & k' & a' & nm' & (H' & Re') & Kp). exists y', a', nm'. split; [|exact Kp]. split; [exact (PLS _ _ _ _ _ _ R S)|]. exists k'. auto.
Qed.
Lemma one_step p p' ph ph' lg y a nm : Num ph lg y a nm -> pstep true K e ph ph' -> Same p ph -> Same p' ph' -> p_in ph' = p_in ph -> p_pos p' = p_pos p -> p_pos ph' = p_pos ph -> p_pos p' <= length (p_in p') ->
  p_out ph' = p_out ph ++ skipn (length (p_out p)) (p_out p') -> (exists t, p_out p' = p_out p ++ t) -> exists ph' lg' y' a' nm', Moved p p' ph ph' lg lg' y y' a a' nm nm'.
Proof.
  intros N S A B Ei Ep Eph Lp Eo (t & Et). destruct (num_step _ _ _ _ _ _ N S) as (y' & a' & nm' & N' & [K1 K2 K3 K4]). exists ph', (lg ++ wrote ph ph'), y', a', nm'. split; auto.
  - intros b. rewrite <- (sa_heap _ _ A). apply K1.
  - rewrite K3, Ep, Eph, !Nat.eqb_refl. reflexivity.
  - rewrite Ei, Ep, place_none, app_nil_r. reflexivity.
  - f_equal. unfold wrote. rewrite Eo, Et, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. rewrite !length_app. destruct t as [|x t]; [cbn; rewrite !Nat.add_0_r, !Nat.eqb_refl; reflexivity|].
    replace (length (p_out ph) + length (x :: t) =? length (p_out ph)) with false by (symmetry; apply Nat.eqb_neq; cbn; lia). replace (length (p_out p) + length (x :: t) =? length (p_out p)) with false by (symmetry; apply Nat.eqb_neq; cbn; lia).
    do 2 f_equal. unfold answers. rewrite (sa_heap _ _ A), (sa_fcur _ _ A). reflexivity.
Qed.
Local Ltac quiet := first [reflexivity|split; reflexivity|assumption|flat; rewrite skipn_all, app_nil_r; reflexivity|flat; rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity|exists []; symmetry; apply app_nil_r|eexists; reflexivity|idtac].
Theorem moved p p' ph lg y av nm : Num ph lg y av nm -> Same p ph -> p_pos p <= length (p_in p) -> pstep true K e p p' -> exists ph' lg' y' a' nm', Moved p p' ph ph' lg lg' y y' av a' nm nm'.
Proof.
  intros N A L S. pose proof A as [E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11]. destruct ph as [hp0 w0 f0 bc0 fs0 fe0 kp0 bk0 rs0 i0 pos0 g0 z0]. destruct S; flat; subst.
  - eapply (one_step _ _ _ _ _ _ _ _ N (PRead true K e _ _ _ _ _ _ _ _ _ _ _ _ kp' H H0) A); quiet.
  - eapply (one_step _ _ _ _ _ _ _ _ N (PTake true K e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H0) A); quiet.
  - eapply (one_step _ _ _ _ _ _ _ _ N (PAway true K e _ _ _ _ _ _ _ _ _ _ _ _ _) A); quiet.
  - eapply (one_step _ _ _ _ _ _ _ _ N (PBack true K e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H0 _) A); quiet.
    Unshelve. destruct v; auto. destruct H1. auto.
  - (* octets that nobody read yet *) exists (P hp wt fc bc fs fe kp bk rs i0 (length i0) g z0), lg, y, av, nm. split; flat; auto.
    + split; reflexivity.
    + exists []. symmetry. apply app_nil_r.
    + rewrite Nat.eqb_refl, app_nil_r. reflexivity.
    + exists []. symmetry. apply app_nil_r.
    + rewrite place_none, app_nil_r. reflexivity.
    + rewrite skipn_all, app_nil_r. reflexivity.
    + rewrite Nat.eqb_refl, app_nil_r. reflexivity.
    + rewrite length_app. lia.
  - (* the octets, and then the response *)
    destruct (num_step _ _ _ _ _ _ N (PRecv true K e hp wt fc (Some a) fs fe kp bk false i0 (length i0) g z0 t)) as (y1 & a1 & nm1 & N1 & [K1 (l1 & K2) K3 (m1 & K7)]).
    pose proof (reads1_cut _ _ _ _ _ [] H4) as Rd. destruct (why_cut _ _ _ _ _ _ _ _ [] H4 H5) as (x' & Wy).
    destruct (num_step _ _ _ _ _ _ N1 (PResp true K e hp wt fc fs fe kp bk (i0 ++ t) (length i0) g z0 a o st q11 t [] r v why x' H H0 H1 ltac:(rewrite skipn_app, skipn_all, Nat.sub_diag, app_nil_r; reflexivity) H3 Rd Wy)) as (y2 & a2 & nm2 & N2 & [K4 (l2 & K5) K6 (m2 & K8)]).
    assert (Lt : 0 < length t) by (destruct t; [congruence|cbn; lia]). unfold wrote in N2. flat. rewrite !Nat.eqb_refl, !app_nil_r in N2.
    exists (P (upd hp a (Some (Strm_obj (so_req o) (Some (r, why))))) wt fc (Some a) fs fe kp bk true (i0 ++ t) (length i0 + length t) g z0), lg, y2, a2, nm2. split; flat; auto.
    + split; flat; try reflexivity. rewrite length_app. reflexivity.
    + intros b Hb. rewrite K4, K1 by exact Hb. reflexivity.
    + exists (l1 ++ l2). rewrite K5, K2, app_assoc. reflexivity.
    + rewrite K6, K3, Nat.eqb_refl, app_nil_r. replace (length i0 + length t =? length i0) with false by (symmetry; apply Nat.eqb_neq; lia). replace (pos + length t =? pos) with false by (symmetry; apply Nat.eqb_neq; lia). rewrite length_app. reflexivity.
    + exists (m1 ++ m2). rewrite K8, K7, app_assoc. reflexivity.
    + f_equal. unfold at_place. cbn [fst snd]. rewrite H2. replace (pos + length t - pos) with (length t) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. symmetry. apply app_nil_r.
    + rewrite skipn_all, app_nil_r. reflexivity.
    + rewrite Nat.eqb_refl, app_nil_r. reflexivity.
    + apply (f_equal (@length _)) in H2. rewrite length_skipn, length_app in H2. lia.
  - eapply (one_step _ _ _ _ _ _ _ _ N (PPut true K e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H0) A); quiet.
  - eapply (one_step _ _ _ _ _ _ _ _ N (POwn true K e _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H0) A); quiet.
  - eapply (one_step _ _ _ _ _ _ _ _ N (PNext true K e _ _ _ _ _ _ _ _ _ _ _) A); quiet.
  - eapply (one_step _ _ _ _ _ _ _ _ N (PEnd true K e _ _ _ _ _ _ _ _ _ _ _ _ _) A); quiet.
  - eapply (one_step _ _ _ _ _ _ _ _ N (PDown true K e _ _ _ _ _ _ _ _ _ _ _ _ _) A); quiet.
  - eapply (one_step _ _ _ _ _ _ _ _ N (PFree true K e _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) A); quiet.
Qed.
End SIM.

(** ** Origins, without the program

    [att]: the stream of each message on the server connection; [al]: the
    streams that are there; [pd]: for each, the events that wait in its
    channel. *)
Lemma sorted_two (l t : list nat) x y : StronglySorted lt (l ++ t) -> In x l -> In y t -> x < y.
Proof.
  induction l as [|z l IH]; intros S I J; [destruct I|]. cbn [app] in S. apply StronglySorted_inv in S as (S & F). destruct I as [->|I]; [|exact (IH S I J)]. rewrite Forall_forall in F. apply F. apply in_or_app. auto.
Qed.
Definition hasno (R : list ev) (k m : nat) : bool := match nth_error R m with Some x => isno k x | None => false end.
Definition sources (W : list wev) : list nat := flat_map (fun x => one (snd x)) W.
Definition srcs (R : list ev) (W : list wev) (k : nat) : list nat := filter (hasno R k) (sources W).
Lemma source_in W s : In s (sources W) <-> exists p e, nth_error W p = Some (e, Some s).
Proof.
  unfold sources. rewrite in_flat_map. split.
  - intros ((e, x) & I & J). apply In_nth_error in I as (p & Ep). cbn [snd] in J. destruct x as [s'|]; [|destruct J]. destruct J as [->|[]]. eauto.
  - intros (p & e & E). exists (e, Some s). split; [exact (nth_error_In _ _ E)|left; reflexivity].
Qed.
Lemma hasno_idx R k m : hasno R k m = true <-> In m (idx R k).
Proof. rewrite idx_in. unfold hasno, isno. destruct (nth_error R m) as [x|]; [rewrite Nat.eqb_eq|]; split; [eauto|intros (y & E & N); injection E as <-; exact N|discriminate|intros (y & E & _); discriminate E]. Qed.
Lemma srcs_in R W k m : In m (srcs R W k) <-> In m (sources W) /\ In m (idx R k).
Proof. unfold srcs. rewrite filter_In, hasno_idx. reflexivity. Qed.
Record Core (R : list ev) (W : list wev) (att : list nat) (al : nat -> Prop) (nm : nat -> nat) (pd : nat -> list nat) : Prop := mkCore {
  co_R : Counted R; co_W : Counted (evs W);
  co_att : forall r, In r R -> ev_no r < length att; co_nd : NoDup att;
  co_off : forall a, al a -> ~ In (nm a) att -> pd a = [];
  co_all : forall k s, nth_error att k = Some s -> exists rest, idx R k = srcs R W k ++ rest /\ forall a, al a -> nm a = s -> rest = pd a;
  co_src : forall p e s, nth_error W p = Some (e, Some s) -> exists r, nth_error R s = Some r /\ ev_fin r = ev_fin e /\ nth_error att (ev_no r) = Some (ev_no e) }.
Lemma core0 al nm : Core [] [] [] al nm (fun _ => []).
Proof. split; auto using counted_nil; try (intros [|k]; discriminate); try apply NoDup_nil. intros r []. Qed.
Lemma src_new R W r k : (forall s, In s (sources W) -> s < length R) -> srcs (R ++ [r]) W k = srcs R W k.
Proof. intros B. unfold srcs. apply filter_ext_in. intros m I. unfold hasno. rewrite nth_error_app1 by exact (B m I). reflexivity. Qed.
Lemma src_snoc R W e s k : srcs R (W ++ [(e, s)]) k = srcs R W k ++ filter (hasno R k) (one s).
Proof. unfold srcs, sources. rewrite flat_map_app, filter_app. cbn [flat_map snd]. rewrite app_nil_r. reflexivity. Qed.
Lemma core_low R W att al nm pd : Core R W att al nm pd -> forall s, In s (sources W) -> s < length R.
Proof. intros C s I. apply source_in in I as (p & e & E). destruct (co_src _ _ _ _ _ _ C _ _ _ E) as (r & Er & _). exact (nth_lt _ _ _ Er). Qed.
Section CORE.
Variables (R : list ev) (W : list wev) (att : list nat) (al : nat -> Prop) (nm : nat -> nat) (pd : nat -> list nat).
Hypothesis C : Core R W att al nm pd.
Lemma pend_no a m : al a -> In m (pd a) -> exists k, nth_error att k = Some (nm a) /\ In m (idx R k).
Proof.
  intros A I. destruct (in_dec Nat.eq_dec (nm a) att) as [J|J]; [|rewrite (co_off _ _ _ _ _ _ C a A J) in I; destruct I]. apply In_nth_error in J as (k & Ek). exists k. split; [exact Ek|].
  destruct (co_all _ _ _ _ _ _ C k _ Ek) as (rest & E & P). rewrite E, (P a A eq_refl). apply in_or_app. auto.
Qed.
(** Streams come and go, and one may be given to the server connection. *)
Lemma core_quiet att' al' nm' pd' : NoDup att' -> (exists x, att' = att ++ x) ->
  (forall a, al' a -> (al a /\ nm' a = nm a /\ pd' a = pd a) \/ (pd' a = [] /\ ~ In (nm' a) att')) -> Core R W att' al' nm' pd'.
Proof using C.
  intros N (x & ->) L. pose proof C as [C1 C2 C3 C4 C5 C6 C7]. split; auto.
  - intros r I. rewrite length_app. specialize (C3 r I). lia.
  - intros a A J. destruct (L a A) as [(A' & E & ->)|(E & _)]; [|exact E]. apply (C5 a A'). intros I. apply J. rewrite E. apply in_or_app. auto.
  - intros k s E. destruct (Nat.lt_ge_cases k (length att)) as [Lk|Lk].
    + rewrite nth_error_app1 in E by exact Lk. destruct (C6 k s E) as (rest & Q & P). exists rest. split; [exact Q|]. intros a A <-. destruct (L a A) as [(A' & E' & ->)|(_ & J)]; [exact (P a A' (eq_sym E'))|]. destruct J. apply in_or_app. left. exact (nth_error_In _ _ E).
    + exists []. assert (Z : idx R k = []). { destruct (idx R k) as [|m t] eqn:Q; [reflexivity|exfalso]. assert (I : In m (idx R k)) by (rewrite Q; left; reflexivity). apply idx_in in I as (r & Er & Nr). specialize (C3 r (nth_error_In _ _ Er)). lia. }
      split. { rewrite app_nil_r. destruct (srcs R W k) as [|m t] eqn:Q; [exact Z|exfalso]. assert (I : In m (srcs R W k)) by (rewrite Q; left; reflexivity). apply srcs_in in I as (_ & I). rewrite Z in I. destruct I. }
      intros a A <-. destruct (L a A) as [(A' & E' & ->)|(-> & _)]; [|reflexivity]. symmetry. apply (C5 a A'). rewrite <- E'. intros I. apply In_nth_error in I as (k' & Ek'). pose proof (nth_lt _ _ _ Ek') as L'.
      pose proof (proj1 (NoDup_nth_error _) N k' k ltac:(rewrite length_app; lia) ltac:(rewrite E, nth_error_app1 by exact L'; exact Ek')). lia.
  - intros p e s E. destruct (C7 p e s E) as (r & A & B & D). exists r. split; [exact A|]. split; [exact B|exact (nth_old _ _ _ _ D)].
Qed.
(** The stream at the server connection takes a response. *)
Lemma core_push a r pd' : al a -> (forall b, al b -> nm b = nm a -> b = a) -> nth_error att (ev_no r) = Some (nm a) -> ev_no r = length (finals R) ->
  pd' a = pd a ++ [length R] -> (forall b, b <> a -> pd' b = pd b) -> Core (R ++ [r]) W att al nm pd'.
Proof using C.
  intros A One E0 Nr Pa Pb. pose proof C as [C1 C2 C3 C4 C5 C6 C7]. pose proof (core_low _ _ _ _ _ _ C) as Low. split; auto.
  - apply counted_snoc; assumption.
  - intros x I. apply in_app_iff in I as [I|[<-|[]]]; [exact (C3 x I)|exact (nth_lt _ _ _ E0)].
  - intros b B J. destruct (Nat.eq_dec b a) as [->|Q]; [destruct J; exact (nth_error_In _ _ E0)|]. rewrite (Pb b Q). exact (C5 b B J).
  - intros k s E. destruct (C6 k s E) as (rest & Q & P). rewrite idx_snoc, (src_new _ _ _ _ Low), Q. destruct (Nat.eqb_spec (ev_no r) k) as [<-|Nk].
    + exists (rest ++ [length R]). split; [symmetry; apply app_assoc|]. intros b B Eb. rewrite E0 in E. injection E as <-. rewrite (One b B Eb), Pa. f_equal. apply P; auto.
    + exists rest. split; [apply app_nil_r|]. intros b B Eb. rewrite (P b B Eb). symmetry. apply Pb. intros ->. apply Nk. apply (proj1 (NoDup_nth_error _) C4); [exact (nth_lt _ _ _ E0)|congruence].
  - intros p e s E. destruct (C7 p e s E) as (x & X & Y). exists x. split; [exact (nth_old _ _ _ _ X)|exact Y].
Qed.
(** The stream at the client connection gives the first that waits, or one
    of its own if none does. *)
Lemma core_pop a e so pd' : al a -> (forall b, al b -> nm b = nm a -> b = a) -> ev_no e = nm a -> ev_no e = length (finals (evs W)) ->
  pd a = one so ++ pd' a -> (forall b, b <> a -> pd' b = pd b) -> (forall s, so = Some s -> exists r, nth_error R s = Some r /\ ev_fin r = ev_fin e) -> Core R (W ++ [(e, so)]) att al nm pd'.
Proof using C.
  intros A One Ne Nc Pa Pb Fi. pose proof C as [C1 C2 C3 C4 C5 C6 C7]. split; auto.
  - unfold evs. rewrite map_app. apply counted_snoc; assumption.
  - intros b B J. destruct (Nat.eq_dec b a) as [->|Q]; [|rewrite (Pb b Q); exact (C5 b B J)]. rewrite (C5 a A J) in Pa. destruct so; [discriminate Pa|exact (eq_sym Pa)].
  - intros k s E. destruct (C6 k s E) as (rest & Q & P). rewrite src_snoc, Q. destruct (Nat.eq_dec s (nm a)) as [->|Ns].
    + exists (pd' a). assert (Er : rest = pd a) by (apply P; auto). split.
      * rewrite Er, Pa, app_assoc. do 2 f_equal. destruct so as [s|]; [|reflexivity]. cbn [one filter]. assert (I : In s (idx R k)) by (rewrite Q, Er, Pa; apply in_or_app; right; left; reflexivity). apply hasno_idx in I. rewrite I. reflexivity.
      * intros b B Eb. rewrite (One b B Eb). reflexivity.
    + exists rest. split.
      * destruct so as [s0|]; [|cbn; rewrite app_nil_r; reflexivity]. cbn [one filter]. destruct (hasno R k s0) eqn:H; [exfalso|rewrite app_nil_r; reflexivity]. apply hasno_idx in H.
        destruct (pend_no a s0 A ltac:(rewrite Pa; left; reflexivity)) as (k' & Ek' & I'). apply idx_in in H as (r & Er & <-), I' as (r' & Er' & <-). rewrite Er in Er'. injection Er' as <-. congruence.
      * intros b B Eb. rewrite (P b B Eb). symmetry. apply Pb. congruence.
  - intros p e' s E. apply nth_snoc in E as [E|(_ & E)]; [exact (C7 p e' s E)|]. injection E as -> <-. destruct (Fi s eq_refl) as (r & Er & Fr). exists r. split; [exact Er|]. split; [exact Fr|].
    destruct (pend_no a s A ltac:(rewrite Pa; left; reflexivity)) as (k & Ek & I). apply idx_in in I as (r' & Er' & <-). rewrite Er in Er'. injection Er' as <-. congruence.
Qed.

(** *** What HCC v1 is given *)
Hypothesis So : StronglySorted lt att.
Lemma att_order k k' i i' : nth_error att k = Some i -> nth_error att k' = Some i' -> i < i' -> k < k'.
Proof using So. intros E E' L. exact (proj2 (sorted_at att So k k' i i' E E') L). Qed.
Theorem core_inc p p' e e' s s' : nth_error W p = Some (e, Some s) -> nth_error W p' = Some (e', Some s') -> p < p' -> s < s'.
Proof using C So.
  intros E E' L. pose proof C as [C1 C2 C3 C4 C5 C6 C7]. destruct (C7 _ _ _ E) as (r & Er & _ & Ar), (C7 _ _ _ E') as (r' & Er' & _ & Ar').
  pose proof (counted_mono _ C2 p p' e e' ltac:(apply evs_nth; eauto) ltac:(apply evs_nth; eauto) ltac:(lia)) as Mo. destruct (Nat.eq_dec (ev_no e) (ev_no e')) as [Q|Q].
  - assert (K : ev_no r = ev_no r') by (apply (proj1 (NoDup_nth_error _) C4); [exact (nth_lt _ _ _ Ar)|congruence]). destruct (C6 _ _ Ar) as (rest & Qi & _). pose proof (idx_sorted R (ev_no r)) as Ss. rewrite Qi in Ss.
    assert (Sp : W = firstn p' W ++ (e', Some s') :: skipn (S p') W). { rewrite <- (firstn_skipn p' W) at 1. f_equal. clear - E'. revert W E'. induction p' as [|p' IH]; intros [|x l] E; try discriminate E; cbn in *; [injection E as ->; reflexivity|exact (IH l E)]. }
    rewrite Sp in Ss. unfold srcs, sources in Ss. rewrite flat_map_app, filter_app, <- app_assoc in Ss. cbn [flat_map snd one app filter] in Ss.
    assert (H' : hasno R (ev_no r) s' = true) by (unfold hasno, isno; rewrite Er', K; apply Nat.eqb_refl). rewrite H' in Ss. cbn [app] in Ss.
    assert (I : In s (filter (hasno R (ev_no r)) (flat_map (fun x => one (snd x)) (firstn p' W)))).
    { apply filter_In. split; [|unfold hasno, isno; rewrite Er; apply Nat.eqb_refl]. apply (source_in (firstn p' W) s). exists p, e. rewrite nth_error_firstn. apply Nat.ltb_lt in L. rewrite L. exact E. }
    exact (sorted_two _ _ s s' Ss I (or_introl eq_refl)).
  - assert (Lk : ev_no r < ev_no r') by (apply (att_order _ _ _ _ Ar Ar'); lia). destruct (Nat.lt_ge_cases s s') as [X|X]; [exact X|]. pose proof (counted_mono _ C1 s' s r' r Er' Er X). lia.
Qed.
Theorem core_skip p e s s' r r' : nth_error W p = Some (e, Some s) -> nth_error R s = Some r -> nth_error R s' = Some r' -> ev_no r' = ev_no r -> s' < s -> exists p' e', nth_error W p' = Some (e', Some s').
Proof using C.
  intros E Er Er' N L. pose proof C as [C1 C2 C3 C4 C5 C6 C7]. destruct (C7 _ _ _ E) as (r0 & Er0 & _ & Ar). rewrite Er in Er0. injection Er0 as <-. destruct (C6 _ _ Ar) as (rest & Q & _). apply source_in.
  assert (I : In s' (idx R (ev_no r))) by (apply idx_in; eauto). assert (Is : In s (srcs R W (ev_no r))) by (apply srcs_in; split; [apply source_in; eauto|apply idx_in; eauto]). pose proof (idx_sorted R (ev_no r)) as Ss. rewrite Q in I, Ss. apply in_app_iff in I as [I|I]; [apply srcs_in in I; tauto|].
  pose proof (sorted_two _ _ s s' Ss Is I). lia.
Qed.
End CORE.

Section INV.
Variables (K : Type) (e : exec K).
Local Ltac flat := cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out] in *.
Record Facts (p ph : pst) (lg : list ((nat * nat) * bool)) (y : yst) (av : list bool) (nm : nat -> nat) : Prop := mkFacts {
  fa_nd : NoDup (y_att y); fa_up : StronglySorted lt (y_att y); fa_lt : forall s, In s (y_att y) -> s < p_got p;
  fa_len : length (y_att y) = length (b_log (p_back p));
  fa_front : forall a, p_fcur p = Some a -> p_heap p a <> None /\ p_got p = S (nm a) /\ (p_fsent p = false -> length lg = nm a);
  fa_back : forall a, p_bcur p = Some a -> p_heap p a <> None /\ nth_error (y_att y) (now_up p) = Some (nm a) /\ (p_res p = false -> length (y_rd y) = now_up p);
  fa_one : forall a b, p_heap p a <> None -> p_heap p b <> None -> nm a = nm b -> a = b;
  fa_who : y_att y = x_who (y_x y);
  fa_rd : length (y_rd y) <= length (y_att y);
  fa_mode : forall i, nth_error av i = Some false -> S i = length av /\ (p_fsent p = true \/ p_fcur p = None);
  fa_cur : forall st, b_cur (p_back p) = Some st -> nth_error (b_log (p_back p)) (now_up p) = Some (s_p st, s_h st);
  fa_mlen : length av = length lg;
  fa_run : Run 0 (map rd_at (y_rd y)) (length (p_in ph)) }.
Lemma last_at {T : Type} (l : list T) x n : n = length (l ++ [x]) -> nth_error (l ++ [x]) (pred n) = Some x.
Proof. intros ->. rewrite length_app. cbn. rewrite Nat.add_1_r. cbn. apply nth_new. Qed.
Theorem facts p ph lg y av nm : Num K e ph lg y av nm -> Same p ph -> Facts p ph lg y av nm.
Proof.
  intros (_ & k & (H & Hl) & [Ow Nw On _ _ _ (F1 & F2) (B1 & B2) (E1 & _ & _ & E4 & E5 & _ & E7 & E8)]) [S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11].
  pose proof (z_run _ _ _ _ _ (hrun_z _ _ _ _ _ _ _ H)) as Y. pose proof (names code K e y Y) as [_ Ln _ At Fr Bk]. pose proof (writes code K e y eq_refl Y) as [_ Wo _ _]. pose proof (reads code K e y eq_refl Y) as [_ _ Ro _ Rl]. pose proof (att_log code K e y Y) as Al.
  assert (Aw : y_att y = x_who (y_x y)).
  { clear - At Ow. rewrite Ow in At. induction At as [|s n l l' E _ IH]; [reflexivity|]. f_equal; [|exact IH]. rewrite nth_seq in E. destruct (n <? _); [injection E as <-; reflexivity|discriminate E]. }
  assert (Ls : forall l s, y_own y = l ++ [s] -> S s = length (y_own y)).
  { intros l s E. pose proof (nth_new l s) as N. rewrite <- E, Ow, nth_seq in N. rewrite E, length_app. cbn. destruct (length l <? _); [injection N as <-; lia|discriminate N]. }
  destruct (counts K e _ (run_x code K e y Y)) as [Up Got _ _]. rewrite Forall_forall in Got.
  split.
  - apply sorted_nodup. rewrite Aw. exact Up.
  - rewrite Aw. exact Up.
  - intros s I. rewrite Aw in I. rewrite <- S10, <- E8. exact (Got s I).
  - rewrite Al, E4, S8. reflexivity.
  - intros b Eb. rewrite <- S3 in Eb. split; [rewrite <- S1; exact (F2 b Eb)|]. rewrite Eb in F1. cbn in F1. destruct (Fr _ F1) as (l & El). pose proof (Ls _ _ El) as Q. rewrite Ln, E8, S10 in Q. split; [auto|].
    intros Fs. specialize (Wo ltac:(congruence)). rewrite E1, S5, Fs in Wo. rewrite <- Hl, length_map. rewrite Ln, E8, S10 in Wo. lia.
  - intros b Eb. rewrite <- S4 in Eb. split; [rewrite <- S1; exact (B2 b Eb)|]. rewrite Eb in B1. cbn in B1. destruct (Bk _ B1) as (l & El). unfold now_up. rewrite <- S8, <- E4, <- Al. split; [rewrite El; apply last_at; reflexivity|].
    intros Rs. specialize (Ro ltac:(congruence)). rewrite E5, S9, Rs in Ro. lia.
  - intros b c Hb Hc. rewrite <- S1 in Hb, Hc. exact (On b c Hb Hc).
  - exact Aw.
  - exact Rl.
  - intros i Ei. destruct (last_mode as_read K e _ _ _ _ i eq_refl eq_refl H Ei) as (L & [(_ & Q & _)|(Q & _)]); (split; [exact L|]); [left; congruence|right]. rewrite F1, S3 in Q. destruct (p_fcur p); [discriminate Q|reflexivity].
  - intros st Es. destruct (run_back K e _ (run_x code K e y Y)) as (es & Rb). rewrite E4, S8 in Rb. destruct (cur_log es _ Rb st Es) as (l & El). unfold now_up. rewrite El. apply last_at. reflexivity.
  - rewrite (mode_len _ _ _ _ _ _ _ H), <- Hl, length_map. reflexivity.
  - rewrite <- S11, <- E7. exact (pl_in _ (places_ok code K e y Y)).
Qed.

(** What a step of [HapPtr] does to the two octet streams and the channels. *)
Inductive Kind (p p' : pst) : Prop :=
| KQuiet : p_pos p' = p_pos p -> p_out p' = p_out p -> (exists z, p_in p' = p_in p ++ z) ->
    (forall a o', p_heap p' a = Some o' -> (exists o, p_heap p a = Some o /\ (so_ch o' = None <-> so_ch o = None)) \/ (p_heap p a = None /\ so_ch o' = None /\ p_fcur p' = Some a /\ p_got p' = S (p_got p) /\ p_back p' = p_back p)) -> Kind p p'
| KTook (a : nat) (o o' : strm_obj) (t : bytes) : p_bcur p = Some a -> p_res p = false -> p_heap p a = Some o -> p_heap p' a = Some o' -> (forall b, b <> a -> p_heap p' b = p_heap p b) -> so_ch o' <> None ->
    p_pos p' = p_pos p + length t -> t <> [] -> p_in p' = p_in p -> p_out p' = p_out p -> p_back p' = p_back p ->
    (exists st q11 rest r, b_cur (p_back p) = Some st /\ skipn (p_pos p) (p_in p) = t ++ rest /\ Reads1 q11 (meth_of (s_h st)) t [] r) -> Kind p p'
| KGave (a : nat) (o o' : strm_obj) (t : bytes) : p_fcur p = Some a -> p_fsent p = false -> p_fsent p' = true -> p_heap p a = Some o -> p_heap p' a = Some o' -> (forall b, b <> a -> p_heap p' b = p_heap p b) -> so_ch o' = None ->
    p_out p' = p_out p ++ t -> t <> [] -> p_pos p' = p_pos p -> p_in p' = p_in p -> p_back p' = p_back p -> Kind p p'.
Lemma kind p p' : pstep true K e p p' -> Kind p p'.
Proof.
  assert (Nz : forall z : bytes, exists x, z = z ++ x) by (intros z; exists []; symmetry; apply app_nil_r).
  intros S. destruct S; try (apply KQuiet; flat; [reflexivity|reflexivity|first [apply Nz|eexists; reflexivity]|intros b o' E; left; exists o'; split; [exact E|reflexivity]]).
  - apply KQuiet; flat; [reflexivity|reflexivity|apply Nz|]. intros b o' E. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in E; injection E as <-; right; auto|rewrite upd_off in E by exact Q; left; exists o'; split; [exact E|reflexivity]].
  - eapply (KTook _ _ a o _ t); flat; try reflexivity; [exact H|apply upd_at|intros b Q; apply upd_off; exact Q|discriminate|exact H3|]. exists st, q11, rest, r. split; [exact H0|]. split; [exact H2|exact (reads1_cut _ _ _ _ _ [] H4)].
  - eapply (KGave _ _ a _ _ (hap_text kp why r)); flat; try reflexivity; [exact H|apply upd_at|intros b Q; apply upd_off; exact Q|reflexivity|apply text_some].
  - eapply (KGave _ _ a _ _ t); flat; try reflexivity; [exact H|exact H|reflexivity|exact H0].
  - apply KQuiet; flat; [reflexivity|reflexivity|apply Nz|]. intros b o' E. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in E; discriminate E|rewrite upd_off in E by exact Q; left; exists o'; split; [exact E|reflexivity]].
Qed.

Definition Taken_by (p : pst) (r : ev) : Prop :=
  if ev_fin r then exists q11 x v, nth_error (b_log (p_back p)) (ev_no r) = Some x /\ Reads1 q11 (meth_of (snd x)) (at_place (p_in p) (ev_at r)) [] v else exists why, Reads100 (at_place (p_in p) (ev_at r)) [] why.
Record Txt (p : pst) (ic : nat -> list bytes) (l : lst) (ph : pst) (lg : list ((nat * nat) * bool)) (y : yst) : Prop := mkTxt {
  tx_runR : Run 0 (map ev_at (l_R l)) (p_pos p); tx_pos : p_pos p <= length (p_in p);
  tx_runW : Run 0 (map ev_at (evs (l_W l))) (length (p_out p));
  tx_nR : length (finals (l_R l)) = length (y_rd y); tx_nW : length (finals (evs (l_W l))) = length lg;
  tx_dead : forall a, p_heap p a = None -> ic a = [] /\ l_lab l a = [] /\ l_fin l a = None;
  tx_lab : forall a, Forall2 (fun m why => exists r, nth_error (l_R l) m = Some r /\ ev_fin r = false /\ Reads100 (at_place (p_in p) (ev_at r)) [] why) (l_lab l a) (ic a);
  tx_fin : forall a m, l_fin l a = Some m -> exists r, nth_error (l_R l) m = Some r /\ ev_fin r = true;
  tx_ch : forall a o, p_heap p a = Some o -> (so_ch o = None <-> l_fin l a = None);
  tx_in : p_in ph = concat (map (at_place (p_in p)) (map ev_at (finals (l_R l))));
  tx_out : p_out ph = concat (map (at_place (p_out p)) (map ev_at (finals (evs (l_W l)))));
  tx_lg : Forall2 (fun (x : wev) (b : (nat * nat) * bool) => at_place (p_out p) (ev_at (fst x)) = at_place (p_out ph) (fst b) /\ (snd b = true <-> snd x <> None)) (filter (fun x => ev_fin (fst x)) (l_W l)) lg;
  tx_src : forall r, In r (l_R l) -> Taken_by p r;
  tx_rd : map (at_place (p_in p)) (map ev_at (finals (l_R l))) = map (at_place (p_in ph)) (map rd_at (y_rd y));
  tx_100 : forall q x s, nth_error (l_W l) q = Some (x, s) -> ev_fin x = false -> exists m r why, s = Some m /\ nth_error (l_R l) m = Some r /\ ev_fin r = false /\ Reads100 (at_place (p_in p) (ev_at r)) [] why /\ at_place (p_out p) (ev_at x) = text100 why }.
Definition pend (l : lst) (a : nat) : list nat := l_lab l a ++ one (l_fin l a).
(** Behind a response after which HAProxy decided to close there is none,
    of either kind. *)
Definition Shut (W : list wev) (av : list bool) : Prop := forall i, nth_error av i = Some false -> exists W0 x, W = W0 ++ [x] /\ ev_fin (fst x) = true.
Definition Inv (q : qst) (l : lst) (ph : pst) (lg : list ((nat * nat) * bool)) (y : yst) (av : list bool) (nm : nat -> nat) : Prop :=
  Num K e ph lg y av nm /\ Same (q_p q) ph /\ Core (l_R l) (l_W l) (y_att y) (fun a => p_heap (q_p q) a <> None) nm (pend l) /\ Txt (q_p q) (q_ic q) l ph lg y /\ Shut (l_W l) av.

Lemma finals_in R q : In q (map ev_at (finals R)) -> In q (map ev_at R).
Proof. intros I. apply in_map_iff in I as (x & <- & I). apply in_map. apply filter_In in I. tauto. Qed.
Lemma run_le l : forall a z, Run a l z -> forall q, In q l -> a <= fst q /\ fst q < snd q /\ snd q <= z.
Proof.
  induction l as [|(b, c) l IH]; intros a z R q I; [destruct I|]. destruct R as (-> & L & R). assert (Z : c <= z). { clear - R. revert c R. induction l as [|(x, w) l IH]; intros c R; cbn in R; [lia|]. destruct R as (-> & L & R). specialize (IH _ R). lia. }
  destruct I as [<-|I]; [cbn; lia|]. specialize (IH _ _ R q I). lia.
Qed.
Lemma run_end l : forall a z, Run a l z -> a <= z.
Proof. induction l as [|(b, c) l IH]; intros a z R; cbn in R; [lia|]. destruct R as (-> & L & R). specialize (IH _ _ R). lia. Qed.
Lemma run_more l q : forall a z, Run a l z -> z < snd q -> fst q = z -> Run a (l ++ [q]) (snd q).
Proof. induction l as [|(b, c) l IH]; intros a z R L E; cbn in R |- *. - subst. destruct q as (u, v). cbn in *. repeat split; lia. - destruct R as (-> & L' & R). split; [reflexivity|]. split; [exact L'|]. exact (IH _ _ R L E). Qed.
Lemma at_new z t : at_place (z ++ t) (length z, length z + length t) = t.
Proof. unfold at_place. cbn [fst snd]. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. replace (length z + length t - length z) with (length t) by lia. apply firstn_all. Qed.
Lemma log_run p lg : plog true K e p lg -> Run 0 (map fst lg) (length (p_out p)).
Proof.
  induction 1 as [|p p' l _ IH S]; [reflexivity|]. assert (E : exists t, p_out p' = p_out p ++ t) by (destruct (kind _ _ S) as [_ E _ _|? ? ? ? _ _ _ _ _ _ _ _ _ E _|? ? ? t _ _ _ _ _ _ _ E _ _ _ _]; [exists []; rewrite app_nil_r; exact E|exists []; rewrite app_nil_r; exact E|exists t; exact E]).
  destruct E as (t & E). unfold wrote. destruct (Nat.eqb_spec (length (p_out p')) (length (p_out p))) as [Q|Q]; [rewrite app_nil_r, Q; exact IH|]. rewrite map_app. apply (run_more _ (length (p_out p), length (p_out p')) _ _ IH); [|reflexivity]. cbn. rewrite E, length_app in *. lia.
Qed.
Lemma evs_app a b : evs (a ++ b) = evs a ++ evs b. Proof. apply map_app. Qed.
Lemma back_grows p p' : pstep true K e p p' -> exists l0, b_log (p_back p') = b_log (p_back p) ++ l0.
Proof. intros S. destruct S; cbn [p_back]; try (exists []; symmetry; apply app_nil_r); eexists; eapply log_step; eassumption. Qed.
(** One step of the texts, for all three kinds of steps. *)
Lemma txt_step p ic l ph lg y p' ic' l' ph' lg' y' z t t' Rx Wx lx rx (T : Txt p ic l ph lg y) (Lg : Run 0 (map fst lg) (length (p_out ph))) (Lr : Run 0 (map rd_at (y_rd y)) (length (p_in ph))) :
  p_in p' = p_in p ++ z -> p_out p' = p_out p ++ t -> p_out ph' = p_out ph ++ t' -> l_R l' = l_R l ++ Rx -> l_W l' = l_W l ++ Wx -> lg' = lg ++ lx -> p_pos p' <= length (p_in p') ->
  (Rx = [] /\ p_pos p' = p_pos p \/ exists r, Rx = [r] /\ ev_at r = (p_pos p, p_pos p') /\ p_pos p < p_pos p') ->
  (Wx = [] /\ t = [] \/ exists x, Wx = [x] /\ ev_at (fst x) = (length (p_out p), length (p_out p')) /\ t <> []) ->
  (exists l0, b_log (p_back p') = b_log (p_back p) ++ l0) -> (forall r, In r Rx -> Taken_by p' r) -> map rd_at (y_rd y') = map rd_at (y_rd y) ++ rx -> map (at_place (p_in p')) (map ev_at (finals Rx)) = map (at_place (p_in ph')) rx -> length (finals (evs Wx)) = length lx ->
  (forall a, p_heap p' a = None -> ic' a = [] /\ l_lab l' a = [] /\ l_fin l' a = None) ->
  (forall a, (l_lab l' a = l_lab l a /\ ic' a = ic a) \/ (l_lab l' a = [] /\ ic' a = []) \/ (l_lab l' a = tl (l_lab l a) /\ ic' a = tl (ic a)) \/
     (exists why r, l_lab l' a = l_lab l a ++ [length (l_R l)] /\ ic' a = ic a ++ [why] /\ Rx = [r] /\ ev_fin r = false /\ Reads100 (at_place (p_in p') (ev_at r)) [] why)) ->
  (forall a m, l_fin l' a = Some m -> l_fin l a = Some m \/ m = length (l_R l) /\ exists r, Rx = [r] /\ ev_fin r = true) ->
  (forall a o, p_heap p' a = Some o -> (so_ch o = None <-> l_fin l' a = None)) ->
  p_in ph' = p_in ph ++ concat (map (at_place (p_in p')) (map ev_at (finals Rx))) ->
  t' = concat (map (at_place (p_out p')) (map ev_at (finals (evs Wx)))) ->
  Forall2 (fun x b => at_place (p_out p') (ev_at (fst x)) = at_place (p_out ph') (fst b) /\ (snd b = true <-> snd x <> None)) (filter (fun x => ev_fin (fst x)) Wx) lx ->
  (forall x s, In (x, s) Wx -> ev_fin x = false -> exists m r why, s = Some m /\ nth_error (l_R l) m = Some r /\ ev_fin r = false /\ Reads100 (at_place (p_in p) (ev_at r)) [] why /\ at_place (p_out p') (ev_at x) = text100 why) ->
  Txt p' ic' l' ph' lg' y'.
Proof.
  destruct T as [T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T15 T14 T13]. intros Ei Eo Eh ER EW El Lp HR HW (l0 & Bl) Ns NR NQ NW Dd Lb Fn Ch In_ Ou Lx W1.
  assert (AR : forall q, In q (map ev_at (l_R l)) -> at_place (p_in p') q = at_place (p_in p) q). { intros q I. rewrite Ei. apply place_app. pose proof (run_le _ _ _ T1 q I). lia. }
  assert (AW : forall q, In q (map ev_at (evs (l_W l))) -> at_place (p_out p') q = at_place (p_out p) q). { intros q I. rewrite Eo. apply place_app. pose proof (run_le _ _ _ T3 q I). lia. }
  assert (AL : forall q, In q (map fst lg) -> at_place (p_out ph') q = at_place (p_out ph) q). { intros q I. rewrite Eh. apply place_app. pose proof (run_le _ _ _ Lg q I). lia. }
  assert (IR : forall m r, nth_error (l_R l) m = Some r -> at_place (p_in p') (ev_at r) = at_place (p_in p) (ev_at r)) by (intros m r E; apply AR, in_map, (nth_error_In _ _ E)).
  split.
  - rewrite ER, map_app. destruct HR as [(-> & ->)|(r & -> & Er & Lr0)]; [cbn; rewrite app_nil_r; exact T1|]. cbn [map]. rewrite Er. apply (run_more _ (p_pos p, p_pos p') _ _ T1); [exact Lr0|reflexivity].
  - exact Lp.
  - rewrite EW, evs_app, map_app. destruct HW as [(-> & ->)|(x & -> & Er & Lr1)]; [cbn; rewrite app_nil_r; rewrite Eo, app_nil_r; exact T3|]. change (map ev_at (evs [x])) with [ev_at (fst x)]. rewrite Er. apply (run_more _ (length (p_out p), length (p_out p')) _ _ T3); [|reflexivity]. cbn. rewrite Eo, length_app. destruct t; [congruence|cbn; lia].
  - rewrite ER, finals_app, length_app, T4. apply (f_equal (@length _)) in NR, NQ. rewrite length_app, !length_map in NR. rewrite !length_map in NQ. lia.
  - rewrite EW, El. rewrite evs_app, finals_app, !length_app, T5. lia.
  - exact Dd.
  - intros a. assert (Old : Forall2 (fun m why => exists r, nth_error (l_R l') m = Some r /\ ev_fin r = false /\ Reads100 (at_place (p_in p') (ev_at r)) [] why) (l_lab l a) (ic a)).
    { eapply Forall2_impl; [|exact (T7 a)]. intros m why (r & E & F & Rd). exists r. split; [rewrite ER; exact (nth_old _ _ _ _ E)|]. split; [exact F|]. rewrite (IR _ _ E). exact Rd. }
    destruct (Lb a) as [(-> & ->)|[(-> & ->)|[(-> & ->)|(why & r & -> & -> & Q & F & Rd)]]]; [exact Old|constructor|destruct Old; [constructor|assumption]|]. apply Forall2_app; [exact Old|]. constructor; [|constructor]. exists r. split; [rewrite ER, Q; apply nth_new|auto].
  - intros a m E. destruct (Fn a m E) as [E'|(-> & r & Q & F)]; [destruct (T8 a m E') as (r & Er & F); exists r; split; [rewrite ER; exact (nth_old _ _ _ _ Er)|exact F]|]. exists r. split; [rewrite ER, Q; apply nth_new|exact F].
  - exact Ch.
  - rewrite In_, ER, finals_app, !map_app, concat_app, T10. f_equal. f_equal. apply map_ext_in. intros q I. symmetry. apply AR, finals_in, I.
  - rewrite Eh, EW, Ou. rewrite evs_app, finals_app, !map_app, concat_app, T11. f_equal. f_equal. apply map_ext_in. intros q I. symmetry. apply AW, finals_in, I.
  - rewrite EW, El, filter_app. apply Forall2_app; [|exact Lx].
    assert (Z : forall (L : list wev) (G : list ((nat * nat) * bool)), (forall x, In x L -> In (ev_at (fst x)) (map ev_at (evs (l_W l)))) -> (forall b, In b G -> In (fst b) (map fst lg)) -> Forall2 (fun (x : wev) (b : (nat * nat) * bool) => at_place (p_out p) (ev_at (fst x)) = at_place (p_out ph) (fst b) /\ (snd b = true <-> snd x <> None)) L G -> Forall2 (fun (x : wev) (b : (nat * nat) * bool) => at_place (p_out p') (ev_at (fst x)) = at_place (p_out ph') (fst b) /\ (snd b = true <-> snd x <> None)) L G).
    { intros L G A B F. induction F as [|x b L G (F1 & F2) F IH]; constructor; [|apply IH; intros; [apply A|apply B]; right; assumption]. rewrite (AW _ (A x (or_introl eq_refl))), (AL _ (B b (or_introl eq_refl))). auto. }
    apply Z; [|intros b I; exact (in_map fst _ _ I)|exact T12]. intros x I. apply filter_In in I as (I & _). apply in_map. unfold evs. apply in_map. exact I.
  - intros r I. rewrite ER in I. apply in_app_iff in I as [I|I]; [|exact (Ns r I)]. pose proof (T15 r I) as X. apply In_nth_error in I as (m & Em). unfold Taken_by in *. rewrite (IR m r Em), Bl. destruct (ev_fin r); [|exact X].
    destruct X as (q11 & x & v & E & Rd). exists q11, x, v. split; [exact (nth_old _ _ _ _ E)|exact Rd].
  - rewrite ER, finals_app, !map_app, NR, map_app, NQ. f_equal. rewrite In_. transitivity (map (at_place (p_in p)) (map ev_at (finals (l_R l)))); [apply map_ext_in; intros q I; apply AR, finals_in, I|]. rewrite T14. apply map_ext_in. intros q I. symmetry. apply place_app. pose proof (run_le _ _ _ Lr q I). lia.
  - intros q x s E F. rewrite EW in E. destruct (Nat.lt_ge_cases q (length (l_W l))) as [L|L].
    + rewrite nth_error_app1 in E by exact L. destruct (T13 q x s E F) as (m & r & why & -> & Er & Fr & Rd & Tx). exists m, r, why. split; [reflexivity|]. split; [rewrite ER; exact (nth_old _ _ _ _ Er)|]. split; [exact Fr|]. rewrite (IR _ _ Er). split; [exact Rd|]. rewrite AW; [exact Tx|]. apply in_map. unfold evs. apply in_map_iff. exists (x, Some m). split; [reflexivity|exact (nth_error_In _ _ E)].
    + rewrite nth_error_app2 in E by exact L. destruct (W1 x s (nth_error_In _ _ E) F) as (m & r & why & -> & Er & Fr & Rd & Tx). exists m, r, why. split; [reflexivity|]. split; [rewrite ER; exact (nth_old _ _ _ _ Er)|]. split; [exact Fr|]. rewrite (IR _ _ Er). auto.
Qed.
End INV.

(** ** The invariant holds of every run *)
Section MAIN.
Variables (K : Type) (e : exec K).
Local Ltac flat := cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out] in *.
Lemma att_same {T : Type} (l l' x : list T) : l' = l ++ x -> length l' = length l -> l' = l.
Proof. intros -> E. rewrite length_app in E. destruct x; [apply app_nil_r|cbn in E; lia]. Qed.
Lemma dead_l {T : Type} p (f : nat -> list T) a : p_heap p a = None -> live p f a = []. Proof. intros E. unfold live. rewrite E. reflexivity. Qed.
Lemma live_l {T : Type} p (f : nat -> list T) a : p_heap p a <> None -> live p f a = f a. Proof. intros E. unfold live. destruct (p_heap p a); [reflexivity|congruence]. Qed.
Lemma live_or {T : Type} p (f : nat -> list T) a : live p f a = f a \/ live p f a = []. Proof. unfold live. destruct (p_heap p a); auto. Qed.
Lemma skip_at (z x : bytes) : skipn (length z) (z ++ x) = x. Proof. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.
Lemma lab_nil p ic l ph lg y a : Txt p ic l ph lg y -> ic a = [] <-> l_lab l a = [].
Proof. intros T. pose proof (tx_lab _ _ _ _ _ _ T a) as F. destruct F; split; congruence. Qed.
(** Nothing final waits for a stream whose response was not read. *)
Lemma fin_open p ic l ph lg y av nm a : Inv K e (Q p ic) l ph lg y av nm -> p_bcur p = Some a -> p_res p = false -> l_fin l a = None.
Proof.
  intros (N & S & C & T & _) B R. cbn [q_p q_ic] in *. pose proof (facts K e p ph lg y av nm N S) as F. destruct (fa_back _ _ _ _ _ _ F a B) as (A & At & Rd). specialize (Rd R).
  destruct (l_fin l a) as [m|] eqn:Fm; [exfalso|reflexivity]. destruct (tx_fin _ _ _ _ _ _ T a m Fm) as (r & Er & Fr).
  destruct (pend_no _ _ _ _ _ _ C a m A) as (k & Ek & I); [unfold pend; rewrite Fm; apply in_or_app; right; left; reflexivity|]. apply idx_in in I as (r' & Er' & <-). rewrite Er in Er'. injection Er' as <-.
  pose proof (proj2 (counted_below _ (co_R _ _ _ _ _ _ C) m r Er) Fr) as L. rewrite (tx_nR _ _ _ _ _ _ T), Rd in L.
  assert (ev_no r = now_up p); [|lia]. apply (proj1 (NoDup_nth_error _) (co_nd _ _ _ _ _ _ C)); [exact (nth_lt _ _ _ Ek)|congruence].
Qed.
Lemma up_len p ph lg y av nm a : Facts p ph lg y av nm -> p_bcur p = Some a -> now_up p < length (y_att y).
Proof. intros F B. destruct (fa_back _ _ _ _ _ _ F a B) as (_ & E & _). exact (nth_lt _ _ _ E). Qed.

Lemma inv0 : exists ph lg y av nm, Inv K e q0 l0 ph lg y av nm.
Proof.
  exists p0, [], ys0, [], (fun _ => 0). split; [|split; [|split; [|split]]].
  - split; [constructor|]. exists false. split; [split; constructor|]. split; cbn; try congruence; try (repeat split; congruence); auto. all: try (intros; congruence). all: repeat split; discriminate.
  - split; reflexivity.
  - split; cbn; auto using counted_nil; try (intros [|k]; discriminate); try constructor. intros r [].
  - split; cbn; auto; try discriminate; try reflexivity; try constructor. { intros r []. } intros [|q]; discriminate.
  - intros [|i] E; discriminate E.
Qed.

Lemma inv_base p p' ic l ph lg y av nm : Inv K e (Q p ic) l ph lg y av nm -> pstep true K e p p' -> (p_fsent p = false -> p_fsent p' = true -> forall a, p_fcur p = Some a -> ic a = []) ->
  exists ph' lg' y' av' nm', Inv K e (Q p' (live p' ic)) (base_l p p' l) ph' lg' y' av' nm'.
Proof.
  intros I S Sil. pose proof I as (N & Sa & C & T & Sh). cbn [q_p q_ic] in *. pose proof T as [T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T15 T14 T13].
  pose proof (back_grows K e p p' S) as Bg. destruct (moved K e p p' ph lg y av nm N Sa T2 S) as (ph' & lg' & y' & av' & nm' & [M1 M2 M3 M4 M5 M0 M6 M7 M8 M9]).
  pose proof (facts K e p ph lg y av nm N Sa) as F. pose proof (facts K e p' ph' lg' y' av' nm' M2 M1) as F'. pose proof (log_run K e _ _ (proj1 N)) as Lg. pose proof (fa_run _ _ _ _ _ _ F) as Lr.
  exists ph', lg', y', av', nm'. split; [exact M2|]. split; [exact M1|]. cbn [q_p q_ic].
  destruct (kind K e p p' S) as [Kp Ko (z & Ki) Kh|a o o' t Ba Rs Ho Ho' Oth Hc Kp Nt Ki Ko Kb (st & q11 & rst & v0 & Kc & Ks & Kr)|a o o' t Fa Fs Fs' Ho Ho' Oth Hc Ko Nt Kp Ki Kb].
  - (* no octets *)
    assert (ER : l_R (base_l p p' l) = l_R l ++ []) by (cbn; rewrite Kp, Nat.eqb_refl; reflexivity). assert (EW : l_W (base_l p p' l) = l_W l ++ []) by (cbn; rewrite Ko, Nat.eqb_refl; reflexivity).
    split; [|split].
    + rewrite ER, EW, !app_nil_r. apply (core_quiet _ _ _ _ _ _ C); [exact (fa_nd _ _ _ _ _ _ F')|exact M4|]. intros a A. destruct (p_heap p' a) as [o'|] eqn:Ea; [|congruence]. destruct (Kh a o' Ea) as [(o & Eo & Q)|(E0 & Q & Fc & Go & Bk)].
      * left. assert (A0 : p_heap p a <> None) by congruence. split; [exact A0|]. split; [exact (M3 a A0)|]. unfold pend. cbn. rewrite live_l by congruence. rewrite Ea, Kp, Nat.eqb_refl. f_equal.
        destruct (so_ch o') eqn:Eo'; [reflexivity|]. rewrite (proj1 (T9 a o Eo) (proj1 Q eq_refl)). reflexivity.
      * right. split; [unfold pend; cbn; rewrite live_l, Ea, Q by congruence; destruct (T6 a E0) as (_ & -> & _); reflexivity|]. destruct M4 as (x & M4). rewrite (att_same _ _ _ M4) by (rewrite (fa_len _ _ _ _ _ _ F'), (fa_len _ _ _ _ _ _ F), Bk; reflexivity).
        intros J. pose proof (fa_lt _ _ _ _ _ _ F _ J). destruct (fa_front _ _ _ _ _ _ F' a Fc) as (_ & G & _). lia.
    + eapply (txt_step p ic l ph lg y p' _ _ ph' lg' y' z [] [] [] [] [] [] T Lg Lr); auto; try solve [intros ? []].
      * rewrite Ko, app_nil_r. reflexivity.
      * rewrite M7, Ko, skipn_all. reflexivity.
      * rewrite M8, Ko, Nat.eqb_refl. reflexivity.
      * rewrite M5, Kp, Nat.eqb_refl. reflexivity.
      * intros a E. cbn. rewrite !dead_l, E by exact E. auto.
      * intros a. cbn. unfold live. destruct (p_heap p' a); auto.
      * intros a m. cbn. destruct (p_heap p' a) as [o|]; [|discriminate]. destruct (so_ch o); [|discriminate]. rewrite Kp, Nat.eqb_refl. auto.
      * intros a o' Ea. cbn. rewrite Ea, Kp, Nat.eqb_refl. destruct (Kh a o' Ea) as [(o & Eo & Q)|(E0 & Q & _)]; [|rewrite Q; tauto]. rewrite Q, (T9 a o Eo). destruct (so_ch o') eqn:Eo'; [tauto|]. rewrite (proj1 (T9 a o Eo) (proj1 Q eq_refl)). tauto.
      * rewrite M6, Kp, place_none. reflexivity.
      * intros x s [].
    + rewrite EW, app_nil_r. destruct M0 as (e0 & M0). rewrite (att_same _ _ _ M0); [exact Sh|]. rewrite (fa_mlen _ _ _ _ _ _ F'), (fa_mlen _ _ _ _ _ _ F), M8, Ko, Nat.eqb_refl, app_nil_r. reflexivity.
  - (* a final response is read *)
    assert (Lt : 0 < length t) by (destruct t; [congruence|cbn; lia]). assert (Ne : (p_pos p' =? p_pos p) = false) by (apply Nat.eqb_neq; lia).
    set (r := Ev (now_up p) true (p_pos p, p_pos p')). assert (ER : l_R (base_l p p' l) = l_R l ++ [r]) by (cbn; rewrite Ne; reflexivity). assert (EW : l_W (base_l p p' l) = l_W l ++ []) by (cbn; rewrite Ko, Nat.eqb_refl; reflexivity).
    assert (Pt : at_place (p_in p') (ev_at r) = t). { unfold at_place. cbn [fst snd ev_at r]. rewrite Ki, Ks, Kp. replace (p_pos p + length t - p_pos p) with (length t) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. apply app_nil_r. }
    destruct (fa_back _ _ _ _ _ _ F a Ba) as (A & At & Rd). specialize (Rd Rs). pose proof (fin_open p ic l ph lg y av nm a I Ba Rs) as Fo.
    assert (Al : forall b, p_heap p' b <> None <-> p_heap p b <> None). { intros b. destruct (Nat.eq_dec b a) as [->|Q]; [split; congruence|rewrite (Oth b Q); tauto]. }
    assert (Pb : forall b, p_heap p b <> None -> pend (base_l p p' l) b = if b =? a then pend l a ++ [length (l_R l)] else pend l b).
    { intros b Hb. unfold pend. cbn. rewrite live_l by (apply Al; exact Hb). rewrite Ne, Ba. destruct (Nat.eqb_spec b a) as [->|Q].
      - rewrite Ho'. destruct (so_ch o'); [|congruence]. rewrite Nat.eqb_refl, Fo. cbn. rewrite app_nil_r. reflexivity.
      - rewrite (Oth b Q). destruct (p_heap p b) as [ob|] eqn:Eb; [|congruence]. destruct (Nat.eqb_spec a b) as [Q'|_]; [congruence|]. destruct (so_ch ob) eqn:Ec; [reflexivity|]. rewrite (proj1 (T9 b ob Eb) Ec). reflexivity. }
    split; [|split].
    + rewrite ER, EW, app_nil_r. set (pd := fun b => if b =? a then pend l a ++ [length (l_R l)] else pend l b).
      assert (C' : Core (l_R l ++ [r]) (l_W l) (y_att y) (fun b => p_heap p b <> None) nm pd).
      { apply (core_push _ _ _ _ _ _ C a r); [exact A|intros b Hb Q; exact (fa_one _ _ _ _ _ _ F b a Hb A Q)|exact At|cbn; rewrite T4; symmetry; exact Rd|unfold pd; rewrite Nat.eqb_refl; reflexivity|intros b Q; unfold pd; apply Nat.eqb_neq in Q; rewrite Q; reflexivity]. }
      apply (core_quiet _ _ _ _ _ _ C'); [exact (fa_nd _ _ _ _ _ _ F')|exact M4|]. intros b Hb. apply Al in Hb. left. split; [exact Hb|]. split; [exact (M3 b Hb)|]. exact (Pb b Hb).
    + eapply (txt_step p ic l ph lg y p' _ _ ph' lg' y' [] [] [] [r] [] [] [(length (p_in ph), length (p_in ph'))] T Lg Lr); auto; try solve [intros ? []].
      * rewrite Ki, app_nil_r. reflexivity.
      * rewrite Ko, app_nil_r. reflexivity.
      * rewrite M7, Ko, skipn_all. reflexivity.
      * rewrite M8, Ko, Nat.eqb_refl. reflexivity.
      * right. exists r. split; [reflexivity|]. split; [reflexivity|lia].
      * intros r1 [<-|[]]. unfold Taken_by. rewrite Pt. cbn [ev_fin ev_no r]. rewrite Kb. exists q11, (s_p st, s_h st), v0. split; [exact (fa_cur _ _ _ _ _ _ F st Kc)|exact Kr].
      * rewrite M5, Ne. reflexivity.
      * cbn [finals filter ev_fin r map]. rewrite M6, length_app, at_new. reflexivity.
      * intros b E. cbn. rewrite !dead_l, E by exact E. auto.
      * intros b. cbn. unfold live. destruct (p_heap p' b); auto.
      * intros b m. cbn. destruct (p_heap p' b) as [ob|]; [|discriminate]. destruct (so_ch ob); [|discriminate]. rewrite Ne, Ba. destruct (a =? b); [|auto]. intros Q. injection Q as <-. right. split; [reflexivity|]. exists r. auto.
      * intros b ob Eb. cbn. rewrite Eb, Ne, Ba. destruct (so_ch ob) eqn:Ec; [|tauto]. destruct (Nat.eqb_spec a b) as [<-|Q]; [split; discriminate|]. rewrite (Oth b) in Eb by congruence. rewrite <- (T9 b ob Eb), Ec. tauto.
      * rewrite M6. cbn. rewrite app_nil_r. reflexivity.
      * intros x s [].
    + rewrite EW, app_nil_r. destruct M0 as (e0 & M0). rewrite (att_same _ _ _ M0); [exact Sh|]. rewrite (fa_mlen _ _ _ _ _ _ F'), (fa_mlen _ _ _ _ _ _ F), M8, Ko, Nat.eqb_refl, app_nil_r. reflexivity.
  - (* a final response is written *)
    assert (Lt : 0 < length t) by (destruct t; [congruence|cbn; lia]). assert (Ne : (length (p_out p') =? length (p_out p)) = false) by (apply Nat.eqb_neq; rewrite Ko, length_app; lia).
    set (x := Ev (now_cl p) true (length (p_out p), length (p_out p'))). assert (ER : l_R (base_l p p' l) = l_R l ++ []) by (cbn; rewrite Kp, Nat.eqb_refl; reflexivity). assert (EW : l_W (base_l p p' l) = l_W l ++ [(x, l_fin l a)]) by (cbn; rewrite Ne, Fa; reflexivity).
    destruct (fa_front _ _ _ _ _ _ F a Fa) as (A & Go & Wr). specialize (Wr Fs). assert (Nc : now_cl p = nm a) by (unfold now_cl; rewrite Go; reflexivity). pose proof (proj1 (lab_nil _ _ _ _ _ _ a T) (Sil Fs Fs' a Fa)) as La.
    assert (Al : forall b, p_heap p' b <> None <-> p_heap p b <> None). { intros b. destruct (Nat.eq_dec b a) as [->|Q]; [split; congruence|rewrite (Oth b Q); tauto]. }
    assert (Pb : forall b, p_heap p b <> None -> pend (base_l p p' l) b = if b =? a then [] else pend l b).
    { intros b Hb. unfold pend. cbn. rewrite live_l by (apply Al; exact Hb). rewrite Kp, Nat.eqb_refl. destruct (Nat.eqb_spec b a) as [->|Q].
      - rewrite Ho', Hc, La. reflexivity.
      - rewrite (Oth b Q). destruct (p_heap p b) as [ob|] eqn:Eb; [|congruence]. destruct (so_ch ob) eqn:Ec; [reflexivity|]. rewrite (proj1 (T9 b ob Eb) Ec). reflexivity. }
    assert (Pt : at_place (p_out p') (ev_at x) = t) by (cbn [ev_at x]; rewrite Ko, length_app; apply at_new).
    split; [|split].
    + rewrite ER, EW, app_nil_r. set (pd := fun b => if b =? a then [] else pend l b).
      assert (C' : Core (l_R l) (l_W l ++ [(x, l_fin l a)]) (y_att y) (fun b => p_heap p b <> None) nm pd).
      { apply (core_pop _ _ _ _ _ _ C a x); [exact A|intros b Hb Q; exact (fa_one _ _ _ _ _ _ F b a Hb A Q)|exact Nc|cbn; rewrite T5, Nc; symmetry; exact Wr|unfold pd, pend; rewrite Nat.eqb_refl, La, app_nil_r; reflexivity|intros b Q; unfold pd; apply Nat.eqb_neq in Q; rewrite Q; reflexivity|exact (T8 a)]. }
      apply (core_quiet _ _ _ _ _ _ C'); [exact (fa_nd _ _ _ _ _ _ F')|exact M4|]. intros b Hb. apply Al in Hb. left. split; [exact Hb|]. split; [exact (M3 b Hb)|]. exact (Pb b Hb).
    + eapply (txt_step p ic l ph lg y p' _ _ ph' lg' y' [] t t [] [(x, l_fin l a)] _ [] T Lg Lr); auto; try solve [intros ? []].
      * rewrite Ki, app_nil_r. reflexivity.
      * rewrite M7, Ko, skip_at. reflexivity.
      * rewrite M8, Ne. reflexivity.
      * right. exists (x, l_fin l a). split; [reflexivity|]. split; [reflexivity|exact Nt].
      * rewrite M5, Kp, Nat.eqb_refl. reflexivity.
      * reflexivity.
      * intros b E. cbn. rewrite !dead_l, E by exact E. auto.
      * intros b. cbn. unfold live. destruct (p_heap p' b); auto.
      * intros b m. cbn. destruct (p_heap p' b) as [ob|]; [|discriminate]. destruct (so_ch ob); [|discriminate]. rewrite Kp, Nat.eqb_refl. auto.
      * intros b ob Eb. cbn. rewrite Eb, Kp, Nat.eqb_refl. destruct (so_ch ob) eqn:Ec; [|tauto]. destruct (Nat.eq_dec b a) as [->|Q]; [congruence|]. rewrite (Oth b Q) in Eb. rewrite <- (T9 b ob Eb), Ec. tauto.
      * rewrite M6, Kp, place_none. reflexivity.
      * cbn [evs map fst finals filter ev_fin x concat]. fold x. rewrite Pt, app_nil_r. reflexivity.
      * constructor; [|constructor]. cbn [fst snd]. split; [rewrite Pt, M7, Ko, skip_at, length_app; symmetry; apply at_new|]. unfold answers. rewrite Fa, Ho. pose proof (T9 a o Ho) as Q. destruct (so_ch o); destruct (l_fin l a); split; try congruence; intros; try discriminate; exfalso; destruct Q as (Q1 & Q2); try specialize (Q1 eq_refl); try specialize (Q2 eq_refl); congruence.
      * intros y0 s [Q|[]] Fl. injection Q as <- <-. discriminate Fl.
    + intros i _. rewrite EW. eexists _, _. split; [reflexivity|reflexivity].
Qed.

Lemma inv_read p ic l ph lg y av nm a st t rest why : Inv K e (Q p ic) l ph lg y av nm -> p_bcur p = Some a -> p_heap p a <> None -> b_cur (p_back p) = Some st -> p_res p = false -> skipn (p_pos p) (p_in p) = t ++ rest -> Reads100 t rest why ->
  Inv K e (Q (took p (length t)) (upd ic a (ic a ++ [why]))) (read_l p a (length t) l) ph lg y av nm.
Proof.
  intros I Ba A _ Rs Sk Rd. pose proof I as (N & Sa & C & T & Sh). cbn [q_p q_ic] in *. pose proof (facts K e p ph lg y av nm N Sa) as F. pose proof (log_run K e _ _ (proj1 N)) as Lg. pose proof (fa_run _ _ _ _ _ _ F) as Lr. pose proof T as [T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T15 T14 T13].
  destruct (fa_back _ _ _ _ _ _ F a Ba) as (_ & At & Rx). specialize (Rx Rs). pose proof (fin_open p ic l ph lg y av nm a I Ba Rs) as Fo. set (r := Ev (now_up p) false (p_pos p, p_pos p + length t)).
  assert (Lt : 0 < length t) by (pose proof (reads100_some _ _ _ Rd); destruct t; [congruence|cbn; lia]).
  assert (Pt : at_place (p_in p) (ev_at r) = t). { unfold at_place. cbn [fst snd ev_at r]. rewrite Sk. replace (p_pos p + length t - p_pos p) with (length t) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. apply app_nil_r. }
  split; [exact N|]. split; [destruct Sa; split; assumption|]. cbn [q_p q_ic]. split; [|split; [|cbn; rewrite app_nil_r || idtac; exact Sh]].
  - apply (core_push _ _ _ _ _ _ C a r); [exact A|intros b Hb Q; exact (fa_one _ _ _ _ _ _ F b a Hb A Q)|exact At|cbn; rewrite T4; symmetry; exact Rx| |].
    + unfold pend. cbn. rewrite upd_at, Fo. cbn. rewrite !app_nil_r. reflexivity.
    + intros b Q. unfold pend. cbn. rewrite upd_off by exact Q. reflexivity.
  - eapply (txt_step p ic l ph lg y (took p (length t)) _ _ ph lg y [] [] [] [r] [] [] [] T Lg Lr); auto; try solve [intros ? []]; try (cbn; rewrite app_nil_r; reflexivity).
    + cbn. apply (f_equal (@length _)) in Sk. rewrite length_skipn, length_app in Sk. lia.
    + right. exists r. split; [reflexivity|]. split; [reflexivity|cbn; lia].
    + exists []. symmetry. apply app_nil_r.
    + intros r1 [<-|[]]. unfold Taken_by. cbn [ev_fin r]. exists why. cbn [took p_in]. fold r. rewrite Pt. exact (reads100_any _ _ _ _ Rd).
    + intros b Eb. cbn in *. assert (Q : b <> a) by congruence. rewrite !upd_off by exact Q. exact (T6 b Eb).
    + intros b. cbn. destruct (Nat.eq_dec b a) as [->|Q]; [|rewrite !upd_off by exact Q; auto]. rewrite !upd_at. right. right. right. exists why, r. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. rewrite Pt. exact (reads100_any _ _ _ _ Rd).
    + intros x s [].
Qed.
Lemma inv_write p ic l ph lg y av nm a why r : Inv K e (Q p ic) l ph lg y av nm -> p_fcur p = Some a -> p_heap p a <> None -> p_fsent p = false -> ic a = why :: r ->
  Inv K e (Q (gave p (text100 why)) (upd ic a r)) (write_l p a (length (text100 why)) l) ph lg y av nm.
Proof.
  intros I Fa A Fs Ic. pose proof I as (N & Sa & C & T & Sh). cbn [q_p q_ic] in *. pose proof (facts K e p ph lg y av nm N Sa) as F. pose proof (log_run K e _ _ (proj1 N)) as Lg. pose proof (fa_run _ _ _ _ _ _ F) as Lr. pose proof T as [T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T15 T14 T13].
  destruct (fa_front _ _ _ _ _ _ F a Fa) as (_ & Go & Wr). specialize (Wr Fs). assert (Nc : now_cl p = nm a) by (unfold now_cl; rewrite Go; reflexivity).
  pose proof (T7 a) as La. rewrite Ic in La. destruct (l_lab l a) as [|m ms] eqn:El; [inversion La|]. inversion La as [|? ? ? ? (r0 & Er0 & Fr0 & Rd0) La']; subst. clear La'.
  set (x := Ev (now_cl p) false (length (p_out p), length (p_out p) + length (text100 why))). assert (Pt : at_place (p_out p ++ text100 why) (ev_at x) = text100 why) by apply at_new.
  assert (Nt : text100 why <> []) by discriminate.
  split; [exact N|]. split; [destruct Sa; split; assumption|]. cbn [q_p q_ic]. unfold write_l. rewrite El. cbn [hd_error tl]. split; [|split].
  - apply (core_pop _ _ _ _ _ _ C a x (Some m)); [exact A|intros b Hb Q; exact (fa_one _ _ _ _ _ _ F b a Hb A Q)|exact Nc|cbn; rewrite T5, Nc; symmetry; exact Wr| | |].
    + unfold pend. cbn. rewrite upd_at, El. reflexivity.
    + intros b Q. unfold pend. cbn. rewrite upd_off by exact Q. reflexivity.
    + intros s Q. injection Q as <-. exists r0. auto.
  - eapply (txt_step p ic l ph lg y (gave p (text100 why)) _ _ ph lg y [] (text100 why) [] [] [(x, Some m)] [] [] T Lg Lr); auto; try solve [intros ? []]; try (cbn; rewrite app_nil_r; reflexivity).
    + right. exists (x, Some m). split; [reflexivity|]. split; [cbn [fst ev_at x gave p_out]; rewrite length_app; reflexivity|exact Nt].
    + exists []. symmetry. apply app_nil_r.
    + intros b Eb. cbn in *. assert (Q : b <> a) by congruence. rewrite !upd_off by exact Q. exact (T6 b Eb).
    + intros b. cbn. destruct (Nat.eq_dec b a) as [->|Q]; [|rewrite !upd_off by exact Q; auto]. rewrite !upd_at, El, Ic. auto.
    + intros x0 s [Q|[]] Fl. injection Q as <- <-. exists m, r0, why. auto.
  - intros i Ei. destruct (fa_mode _ _ _ _ _ _ F i Ei) as (_ & [Q|Q]); congruence.
Qed.
Theorem inv q l : qlog K e q l -> exists ph lg y av nm, Inv K e q l ph lg y av nm.
Proof.
  induction 1 as [|p p' ic l _ (ph & lg & y & av & nm & I) S Si|p ic l a st t rest why _ (ph & lg & y & av & nm & I) Ba A Cu _ _ Rs Sk Rd|p ic l a why r _ (ph & lg & y & av & nm & I) Fa A Fs Ic].
  - exact inv0.
  - exact (inv_base _ _ _ _ _ _ _ _ _ I S Si).
  - exists ph, lg, y, av, nm. exact (inv_read _ _ _ _ _ _ _ _ _ _ _ _ _ I Ba A Cu Rs Sk Rd).
  - exists ph, lg, y, av, nm. exact (inv_write _ _ _ _ _ _ _ _ _ _ _ I Fa A Fs Ic).
Qed.

(** *** IV732: with and without informational responses *)
Theorem forget q l : qlog K e q l -> exists ph lg, plog true K e ph lg /\ Same (q_p q) ph /\
  p_in ph = concat (map (at_place (p_in (q_p q))) (map ev_at (finals (l_R l)))) /\ p_out ph = concat (map (at_place (p_out (q_p q))) (map ev_at (finals (evs (l_W l))))) /\
  Forall2 (fun x b => at_place (p_out (q_p q)) (ev_at (fst x)) = at_place (p_out ph) (fst b) /\ (snd b = true <-> snd x <> None)) (filter (fun x => ev_fin (fst x)) (l_W l)) lg.
Proof.
  intros R. destruct (inv q l R) as (ph & lg & y & av & nm & N & Sa & _ & T & _). exists ph, lg. split; [exact (proj1 N)|]. split; [exact Sa|]. destruct T as [_ _ _ _ _ _ _ _ _ T10 T11 T12 _ _ _]. auto.
Qed.
Theorem plain_run p : prun true K e p -> exists ic, (forall a, ic a = []) /\ qrun K e (Q p ic).
Proof.
  induction 1 as [|p p' _ (ic & E & R) S]; [exists (fun _ => []); split; [reflexivity|constructor]|]. exists (live p' ic). split; [intros a; destruct (live_or p' ic a) as [->| ->]; auto|]. apply (QRS K e _ _ R). constructor; auto.
Qed.

(** *** IV728: one final response for a request, the last of its events *)
Theorem taken q l : qlog K e q l -> Counted (l_R l) /\ Counted (evs (l_W l)) /\ Run 0 (map ev_at (l_R l)) (p_pos (q_p q)) /\ Run 0 (map ev_at (evs (l_W l))) (length (p_out (q_p q))).
Proof. intros R. destruct (inv q l R) as (ph & lg & y & av & nm & _ & _ & C & T & _). split; [apply C|]. split; [apply C|]. split; apply T. Qed.

(** *** IV726, IV734: whom a relayed event belongs to *)
Theorem owner q l : qlog K e q l -> exists ns, Forall2 (fun n x => Decided K e n (snd x)) ns (b_log (p_back (q_p q))) /\ StronglySorted lt ns /\ Forall (fun n => n < p_got (q_p q)) ns /\
  forall p x s, nth_error (l_W l) p = Some (x, Some s) -> exists r, nth_error (l_R l) s = Some r /\ ev_fin r = ev_fin x /\ nth_error ns (ev_no r) = Some (ev_no x).
Proof.
  intros R. destruct (inv q l R) as (ph & lg & y & av & nm & N & Sa & C & T & _). pose proof (facts K e _ ph lg y av nm N Sa) as F. exists (y_att y). destruct N as (_ & k & (H & _) & [_ _ _ _ _ _ _ _ (_ & _ & _ & E & _)]).
  destruct (run_who K e _ (run_x _ _ _ _ (z_run _ _ _ _ _ (hrun_z _ _ _ _ _ _ _ H)))) as (W & _). rewrite E, (sa_back _ _ Sa) in W. split; [rewrite (fa_who _ _ _ _ _ _ F); exact W|]. split; [exact (fa_up _ _ _ _ _ _ F)|]. split; [apply Forall_forall; exact (fa_lt _ _ _ _ _ _ F)|exact (co_src _ _ _ _ _ _ C)].
Qed.
Theorem ordered q l p p' x x' s s' : qlog K e q l -> nth_error (l_W l) p = Some (x, Some s) -> nth_error (l_W l) p' = Some (x', Some s') -> p < p' -> s < s'.
Proof. intros R. destruct (inv q l R) as (ph & lg & y & av & nm & N & Sa & C & T & _). apply (core_inc _ _ _ _ _ _ C). exact (fa_up _ _ _ _ _ _ (facts K e _ ph lg y av nm N Sa)). Qed.
Theorem none_lost q l p x s s' r r' : qlog K e q l -> nth_error (l_W l) p = Some (x, Some s) -> nth_error (l_R l) s = Some r -> nth_error (l_R l) s' = Some r' -> ev_no r' = ev_no r -> s' < s -> exists p' x', nth_error (l_W l) p' = Some (x', Some s').
Proof. intros R. destruct (inv q l R) as (ph & lg & y & av & nm & N & Sa & C & T & _). apply (core_skip _ _ _ _ _ _ C). Qed.
(** The octets: a relayed 100 has the reason text of its source and nothing
    else of it; it is never HAProxy's own. *)
Theorem text_of q l p x s : qlog K e q l -> nth_error (l_W l) p = Some (x, s) -> ev_fin x = false ->
  exists m r why, s = Some m /\ nth_error (l_R l) m = Some r /\ ev_fin r = false /\ Reads100 (at_place (p_in (q_p q)) (ev_at r)) [] why /\ at_place (p_out (q_p q)) (ev_at x) = text100 why.
Proof. intros R. destruct (inv q l R) as (ph & lg & y & av & nm & _ & _ & _ & T & _). exact (tx_100 _ _ _ _ _ _ T p x s). Qed.
End MAIN.
