(** * HF-X-II, HFX19 (file HXRt): the executions of the round trip H2 to H1

    [RTSys.Exec] is an HTTP/2 client, a gateway and an HTTP/1.1 origin as
    one execution, with events of its own for what the gateway does
    between its two sides.  [exec_history]: every one of them has its
    history in [HFXProxy], with the HTTP/2 connection taken as a [front],
    and its list of events is that history's, to the event and in the
    order ([told]): what is left out are the octets that move, and the
    acts of taking in hand.

        EFwd i j a b      request [j] begun upstream, of the request in
                          hand that was stream [i]'s
        ETake, ESaid      the origin's XsTake and XsAnswer
        EGot n a b        the client's XcRead, the [n]-th
        ERelay i n        an answer of stream [i] made of the response in
                          hand that was read as the [n]-th
        EReplace i n      one put in its place
        EOwn i            one made of nothing received

    So the events of [RTSys] are not a second notion of what happened; and
    what [RTGen] proves on them is a statement on histories:
    [exec_mispaired] is [RTGen.mispaired] in those terms: the response
    that stream [i] was answered with had been generated for request [n]
    of the shared connection, and that request was not made of stream
    [i]'s.  [exec_generated]: that generated instance is always there. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Spec Response RRole HFGiven HFOctets HFClientRead HFServerRead HFAssoc HFSeq HFClientConn HFServerConn HFConn RefH2Run RefClient RefServer RefLife RTSys RTObs RTGen HFXRun HFXInst HFXProxy.
From FvHttp Require RefRelay RefLife RefH2App RefServer RefH2Duo.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The HTTP/2 side *)
Definition answer := (list field * bytes)%type.
(** The client's program, the gateway's end, the answers settled. *)
Definition dstate := (mux * link * list (nat * answer))%type.
Definition dn_of (y : core) : dstate := (y_c y, g_dn (y_g y), g_ans (y_g y)).
Definition with_up (d : dstate) (k : cconn) (o : sconn) : core := let '(c, l, a) := d in Core c (Gate l k a) o.
Inductive dev := DMove (m : move) | DSettle (i : nat) (a : answer).
Definition dn_move (m : move) : bool := match m with CliWrite _ | CliRead _ | CliShow | GWrite _ | GRead _ | GSay | GHear => true | _ => false end.
(** The moves of [RTSys] that are all on this side; and an answer is
    settled where there is none. *)
Definition dstep (d : dstate) (e : dev) (d' : dstate) : Prop :=
  match e with
  | DMove m => dn_move m = true /\ forall k o, step m (with_up d k o) = Some (with_up d' k o, [])
  | DSettle i a => slot (Gate (snd (fst d)) cfresh (snd d)) i = None /\ d' = (fst d, snd d ++ [(i, a)])
  end.
Definition h2_front : front := mkFront dstate dev answer (nat * answer) dstep (fun d i v => whole (Gate (snd (fst d)) cfresh (snd d)) i = Some v)
  (fun e => match e with DSettle i a => [(i, a)] | DMove _ => [] end) (fun x => (fst x, 0)).
Local Abbreviation F := h2_front.

(** What the gateway makes of what. *)
Definition rt_program : program F := mkProgram F
  (fun v q => exists u, up_of (fst v) (snd v) = Some (u, q))
  (fun _ => False)
  (fun h x => exists n r, h_view h = Read n r /\ down_of (req_method (h_req h)) r = Some (snd x))
  (fun h x => exists n r st, h_view h = Read n r /\ down_of (req_method (h_req h)) r = None /\ snd x = own_of (req_method (h_req h)) st)
  (fun x => exists fs b st, up_of fs b = None /\ snd x = own_of (RefH2App.the (HFUri.B ":method") fs) st).

(** ** The events of [RTSys], off the history *)
Definition ev_told (h : list (pev F)) (e : pev F) : list event :=
  match e with
  | PSend _ (XcStart j _ u a) (Some k) => match nth_error (holds h) k with Some (i, _) => [EFwd i j a (a + length u)] | None => [] end
  | PUp _ (XsTake j _ a b _ _) => [ETake j a b]
  | PUp _ (XsAnswer j gs _) => map (fun g => ESaid j (ri_at g) (ri_at g + length (ri_text g))) gs
  | PUp _ (XcRead _ _ a b _ _) => [EGot (length (reads_in (up_ev 0 h))) a b]
  | PGive (DSettle i _) [Own] => [EOwn i]
  | PGive (DSettle i _) [OfHand k] => match nth_error (picks h) k with Some (mkHand _ _ _ _ (Read n _)) => [ERelay i n] | _ => [] end
  | PGive (DSettle i _) [InPlace k] => match nth_error (picks h) k with Some (mkHand _ _ _ _ (Read n _)) => [EReplace i n] | _ => [] end
  | _ => []
  end.
Fixpoint told (h0 h : list (pev F)) : list event := match h with [] => [] | e :: h' => ev_told h0 e ++ told (h0 ++ [e]) h' end.
Lemma told_app h0 h h' : told h0 (h ++ h') = told h0 h ++ told (h0 ++ h) h'.
Proof. revert h0. induction h as [|e h IH]; intros h0; cbn [app told]; [rewrite app_nil_r; reflexivity|]. rewrite IH, <- !app_assoc. reflexivity. Qed.
Lemma told_in h ev : In ev (told [] h) <-> exists h1 e h2, h = h1 ++ e :: h2 /\ In ev (ev_told h1 e).
Proof.
  split.
  - assert (G : forall h h0, In ev (told h0 h) -> exists h1 e h2, h = h1 ++ e :: h2 /\ In ev (ev_told (h0 ++ h1) e)).
    { clear h. induction h as [|e h IH]; intros h0 I; [destruct I|]. cbn [told] in I. apply in_app_or in I as [I|I]; [exists [], e, h; rewrite app_nil_r; auto|].
      destruct (IH _ I) as (h1 & e1 & h2 & -> & I1). exists (e :: h1), e1, h2. rewrite <- app_assoc in I1. auto. }
    intros I. destruct (G _ _ I) as (h1 & e & h2 & E & I1). eauto.
  - intros (h1 & e & h2 & -> & I). rewrite told_app. apply in_or_app. right. cbn [told app]. apply in_or_app. left. exact I.
Qed.

(** ** Which event a step of the HTTP/1.1 connection was *)
Local Abbreviation cu := RefRelay.upc.
Local Abbreviation su := RefLife.origin.
(** Nothing begun, read, taken or answered. *)
Definition Plain (b b' : cconn * sconn) : Prop :=
  length (c_sent (fst b')) = length (c_sent (fst b)) /\ length (c_got (fst b')) = length (c_got (fst b)) /\ length (s_log (snd b')) = length (s_log (snd b)) /\ s_done (snd b') = s_done (snd b).
Lemma plain_event c d b e b' h : XStep c d b e b' -> Plain b b' -> ev_begun e = [] /\ ev_told h (PUp 0 e) = [].
Proof.
  intros (_ & -> & _) (A & B & C & D). destruct b as [k s]. destruct e; cbn in *; rewrite ?length_app in *; cbn in *; try lia; auto.
Qed.
Lemma start_event c d k s e k' q u : XStep c d (k, s) e (k', s) -> c_sent k' = c_sent k ++ [q] -> c_left k' = u -> e = XcStart (length (c_sent k)) q u (length (c_out k)).
Proof.
  intros (_ & Eb & Fa) Es El. injection Eb as Ek _. subst k'. assert (N : forall l : list request, l <> l ++ [q]) by (intros l X; apply (f_equal (@length _)) in X; rewrite length_app in X; cbn in X; lia).
  destruct e; cbn in *; try (destruct (N _ Es)). destruct Fa as (-> & -> & _). apply app_inj_tail in Es as [_ ->]. subst u. reflexivity.
Qed.
Lemma skip_len (a e : nat) (x z : bytes) : skipn (e - a) x = z -> e - a <= length x -> e - a = length x - length z.
Proof. intros <- L. rewrite length_skipn. lia. Qed.
Lemma read_event c d k s e k' j r : XRun c d e (k, s) -> forall ev, XStep c d (k, s) ev (k', s) -> c_got k' = c_got k ++ [(j, r)] ->
  exists fin m, ev = XcRead j r (length (c_all k) - length (c_in k)) (length (c_all k') - length (c_in k')) fin m.
Proof.
  intros R ev (_ & Eb & Fa) Eg. injection Eb as Ek _. subst k'. assert (N : forall l : list (nat * response), l <> l ++ [(j, r)]) by (intros l X; apply (f_equal (@length _)) in X; rewrite length_app in X; cbn in X; lia).
  destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (Rk & _). destruct (ki_suffix _ _ (krun_inv _ _ _ (cfresh_inv c) Rk)) as (v & Ev). apply (f_equal (@length _)) in Ev. rewrite length_app in Ev.
  destruct ev; cbn in *; try (destruct (N _ Eg)). destruct Fa as (_ & -> & Le & _). apply app_inj_tail in Eg as [_ Eg]. injection Eg as -> ->. exists fin, m. unfold kpos in *. f_equal. rewrite length_skipn. lia.
Qed.
Lemma take_event c d k s e s' q : XRun c d e (k, s) -> forall ev, XStep c d (k, s) ev (k, s') -> s_log s' = s_log s ++ [HFSeq.Took q] ->
  exists m due, ev = XsTake (length (s_log s)) (HFSeq.Took q) (length (s_all s) - length (s_in s)) (length (s_all s') - length (s_in s')) m due.
Proof.
  intros R ev (_ & Eb & Fa) Eg. injection Eb as _ Es. subst s'. assert (N : forall l : list entry, l <> l ++ [HFSeq.Took q]) by (intros l X; apply (f_equal (@length _)) in X; rewrite length_app in X; cbn in X; lia).
  assert (Ev : length (s_in s) <= length (s_all s)).
  { destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & Rs & _). clear -Rs. destruct (srun_suffix _ _ Rs) as (v & ->). rewrite length_app. lia. }
  destruct ev; cbn in *; try (destruct (N _ Eg)). destruct Fa as (-> & -> & Le). apply app_inj_tail in Eg as [_ ->]. eexists _, _. unfold spos in *. f_equal. rewrite length_skipn. lia.
Qed.

(** ** One move of the round trip *)
Definition st_of (y : core) : pst F := mkPst (F := F) (dn_of y) [(g_up (y_g y), y_o y)].
Local Abbreviation Run := (PRun rt_program cu su).

(** What the origin does in one move: it takes, then it answers. *)
Lemma serve_two s s' q w : serve s = Some (s', q, w) -> exists s1 r, SStep su s s1 /\ SStep su s1 s' /\ s_log s1 = s_log s ++ [HFSeq.Took q] /\ s_in s1 = s_in s' /\ s_all s1 = s_all s /\ s_all s' = s_all s /\
  s_end s1 = s_end s /\ s_end s' = s_end s /\ s_done s1 = length (s_log s) /\ s_done s' = S (s_done s1) /\ s_said s' = s_said s1 ++ [[r]] /\ s_pre s1 = [] /\ s_out s1 = s_out s /\ s_left s' = w /\ s_write s' = WOpen /\ s_log s' = s_log s1.
Proof.
  destruct s as [a x e l m d n g o v wm p]. unfold serve. cbn [s_write s_left s_mode s_due s_pre s_done s_log s_end s_in s_all s_said s_out].
  destruct wm; try discriminate. destruct v; [|discriminate]. destruct m; try discriminate. destruct d; [discriminate|]. destruct p; [|discriminate].
  destruct (Nat.eqb_spec n (length l)) as [->|]; [|discriminate]. destruct (HFServerRead.server_says _ _ _) as [q0 z c| | |] eqn:E; try discriminate.
  destruct (RefPolicy.connection_close q0 c) eqn:C; [discriminate|]. destruct (RefServer.reply q0 false) as [[r w0] k0] eqn:A. destruct k0; try discriminate. intros [= <- <- <-].
  pose proof (RefServer.reply_good _ _ _ _ _ A) as [W G].
  assert (R : Req lenient_req x q0 z false).
  { pose proof (HFServerRead.server_says_ok no_limits RefCore.reader e x eq_refl eq_refl) as H. rewrite E in H. apply RefServer.safer_read in H. rewrite C in H. inversion H; assumption. }
  eexists _, r. split; [exact (RefLife.take_step a x e l g o None q0 z false (or_introl eq_refl) R)|]. split.
  - exact (W_answer su (RefLife.taken a z e l g o None q0 false) (HFSeq.Took q0) [r] w0 CKeep false eq_refl eq_refl (RefLife.idx l _) (RefLife.group_ok None _ _ _ _ W)
      ltac:(discriminate) ltac:(discriminate) (fun D _ => D) ltac:(intros _ X; discriminate X) ltac:(discriminate) ltac:(discriminate)).
  - cbn. auto 20.
Qed.

Section Go.
Variable d0 : dstate.
Local Abbreviation Hrun := (PRun (F := F) rt_program cu su d0).
Definition Goes (h : list (pev F)) (y' : core) (es : list event) : Prop := exists h', Hrun (h ++ h') (st_of y') /\ told h h' = es.
Lemma goes_one h y e y' es : Hrun h (st_of y) -> PStep (F := F) rt_program cu su h (st_of y) e (st_of y') -> ev_told h e = es -> Goes h y' es.
Proof. intros R S E. exists [e]. split; [exact (PR_step _ _ _ _ _ _ _ _ _ R S)|]. cbn. rewrite app_nil_r. exact E. Qed.
Lemma goes_two h y1 y2 es1 es2 : Goes h y1 es1 -> (forall h', Hrun (h ++ h') (st_of y1) -> Goes (h ++ h') y2 es2) -> Goes h y2 (es1 ++ es2).
Proof. intros (h1 & R1 & E1) H. destruct (H h1 R1) as (h2 & R2 & E2). exists (h1 ++ h2). rewrite app_assoc. split; [exact R2|]. rewrite told_app, E1, E2. reflexivity. Qed.
Lemma up_run h y : Hrun h (st_of y) -> XRun cu su (up_ev 0 h) (g_up (y_g y), y_o y).
Proof. intros R. exact (proj1 (up_proj _ _ _ _ _ _ _ R) 0 _ eq_refl). Qed.
Lemma goes_up h y e y' : Hrun h (st_of y) -> XStep cu su (g_up (y_g y), y_o y) e (g_up (y_g y'), y_o y') -> dn_of y' = dn_of y -> ev_begun e = [] -> Goes h y' (ev_told h (PUp 0 e)).
Proof.
  intros R X D B. apply (goes_one h y (PUp 0 e) y'); [exact R| |reflexivity]. unfold st_of. rewrite D. exact (PS_up F rt_program cu su h (dn_of y) [] _ e _ [] X B).
Qed.
Lemma goes_plain h y y' : Hrun h (st_of y) -> JStep cu su (g_up (y_g y), y_o y) (g_up (y_g y'), y_o y') -> dn_of y' = dn_of y -> Plain (g_up (y_g y), y_o y) (g_up (y_g y'), y_o y') -> Goes h y' [].
Proof.
  intros R J D P. destruct (xstep_lift _ _ _ _ (xrun_jrun _ _ _ _ (up_run _ _ R)) J) as (e & X). destruct (plain_event _ _ _ _ _ h X P) as [B <-]. exact (goes_up _ _ _ _ R X D B).
Qed.
Lemma goes_settle h y i a src hd ev : Hrun h (st_of y) -> slot (y_g y) i = None ->
  match src with Own => hd = None /\ g_own rt_program (i, a) /\ ev = EOwn i
  | OfHand k => exists h1 n r, hd = Some h1 /\ k = length (picks h) /\ h_view h1 = Read n r /\ PickOk (F := F) h [(g_up (y_g y), y_o y)] h1 /\ g_pass rt_program h1 (i, a) /\ ev = ERelay i n
  | InPlace k => exists h1 n r, hd = Some h1 /\ k = length (picks h) /\ h_view h1 = Read n r /\ PickOk (F := F) h [(g_up (y_g y), y_o y)] h1 /\ g_instead rt_program h1 (i, a) /\ ev = EReplace i n end ->
  Goes h (settle_with y i a) [ev].
Proof.
  intros R Sl H. assert (D : forall h', PStep (F := F) rt_program cu su h' (st_of y) (PGive (F := F) (DSettle i a) [src]) (st_of (settle_with y i a)) <-> GivenOf rt_program h' (i, a) src).
  { intros h'. split.
    - intros S. inversion S; subst. match goal with X : Forall2 _ _ _ |- _ => cbn in X; inversion X; subst; assumption end.
    - intros Gv. unfold st_of, dn_of, settle_with. cbn [y_c y_g y_o g_dn g_up g_ans]. apply (PS_give F); [split; [exact Sl|reflexivity]|discriminate|constructor; [exact Gv|constructor]]. }
  assert (Two : forall h1 n r k, src <> Own -> named src = Some k -> k = length (picks h) -> h_view h1 = Read n r -> PickOk (F := F) h [(g_up (y_g y), y_o y)] h1 ->
    (nth_error (picks (h ++ [PPick (F := F) h1])) k = Some h1 -> GivenOf rt_program (h ++ [PPick (F := F) h1]) (i, a) src /\ ev_told (h ++ [PPick (F := F) h1]) (PGive (F := F) (DSettle i a) [src]) = [ev]) -> Goes h (settle_with y i a) [ev]).
  { intros h1 n r k _ _ -> _ Pk K. assert (N : nth_error (picks (h ++ [PPick (F := F) h1])) (length (picks h)) = Some h1).
    { destruct (records_kept F h [PPick (F := F) h1]) as (_ & E & _). rewrite E, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    destruct (K N) as [Gv Te]. exists [PPick (F := F) h1; PGive (F := F) (DSettle i a) [src]]. split.
    - change [PPick (F := F) h1; PGive (F := F) (DSettle i a) [src]] with ([PPick (F := F) h1] ++ [PGive (F := F) (DSettle i a) [src]]). rewrite app_assoc.
      eapply PR_step; [eapply PR_step; [exact R|apply PS_pick; exact Pk]|]. apply D. exact Gv.
    - cbn [told]. rewrite Te. cbn. reflexivity. }
  destruct src as [|k|k].
  - destruct H as (_ & O & ->). apply (goes_one h y (PGive (F := F) (DSettle i a) [Own])); [exact R|apply D; exact O|reflexivity].
  - destruct H as (h1 & n & r & _ & Ek & V & Pk & C & ->). apply (Two h1 n r k ltac:(discriminate) eq_refl Ek V Pk). intros N. split; [exists h1; auto|]. cbn. rewrite N. destruct h1 as [c1 f1 a1 q1 v1]. cbn in V. rewrite V. reflexivity.
  - destruct H as (h1 & n & r & _ & Ek & V & Pk & C & ->). apply (Two h1 n r k ltac:(discriminate) eq_refl Ek V Pk). intros N. split; [exists h1; auto|]. cbn. rewrite N. destruct h1 as [c1 f1 a1 q1 v1]. cbn in V. rewrite V. reflexivity.
Qed.
(** The [n]-th response read can be taken in hand. *)
Lemma fetched_hand h y n q r : Hrun h (st_of y) -> fetched (g_up (y_g y)) n = Some (q, r) -> exists h1, h_req h1 = q /\ h_view h1 = Read n r /\ PickOk (F := F) h [(g_up (y_g y), y_o y)] h1.
Proof.
  intros R E. unfold fetched in E. destruct (nth_error (c_got _) n) as [[j r0]|] eqn:Ng; [|discriminate]. destruct (nth_error (c_sent _) j) as [q0|] eqn:Nq; [|discriminate]. destruct (200 <=? _); [|discriminate]. injection E as -> ->.
  destruct (reads_got _ _ _ _ _ (up_run _ _ R)) as (Eg & _). rewrite <- Eg, nth_error_map in Ng. destruct (nth_error (reads_in (up_ev 0 h)) n) as [x|] eqn:Nx; [|discriminate Ng]. injection Ng as Ej Er.
  exists (mkHand 0 j (rd_from x) q (Read n r)). split; [reflexivity|]. split; [reflexivity|]. exists (g_up (y_g y)), (y_o y). split; [reflexivity|]. split; [exact Nq|]. cbn. exists (rd_to x), (rd_final x). rewrite Nx. destruct x. cbn in *. congruence.
Qed.

Lemma dn_step m c l u a o y' es : dn_move m = true -> step m (Core c (Gate l u a) o) = Some (y', es) -> es = [] /\ g_up (y_g y') = u /\ y_o y' = o /\
  forall k o', step m (Core c (Gate l k a) o') = Some (with_up (dn_of y') k o', []).
Proof.
  intros D H. assert (E : forall k o', step m (Core c (Gate l k a) o') = match step m (Core c (Gate l u a) o) with Some (y, es) => Some (with_up (dn_of y) k o', es) | None => None end).
  { intros k o'. destruct m; try discriminate D; unfold step, quiet; cbn [y_c y_g y_o g_dn g_up g_ans]; try change (g_out (Gate l k a)) with (g_out (Gate l u a));
      repeat match goal with |- context [match ?x with _ => _ end] => match x with context [match _ with _ => _ end] => fail 1 | _ => destruct x end end; reflexivity. }
  assert (Q : es = [] /\ g_up (y_g y') = u /\ y_o y' = o) by (clear E; destruct m; try discriminate D; stepped H; auto).
  destruct Q as (-> & Eu & Eo). split; [reflexivity|]. split; [exact Eu|]. split; [exact Eo|]. intros k o'. rewrite E, H. reflexivity.
Qed.

Theorem step_history h m y y' es : Hrun h (st_of y) -> step m y = Some (y', es) -> Goes h y' es.
Proof.
  intros R H. pose proof (up_run _ _ R) as Xu. pose proof (xrun_jrun _ _ _ _ Xu) as J. pose proof (conn_ends _ _ _ _ J) as (_ & _ & Bu & Bd).
  destruct (dn_move m) eqn:Dm.
  - destruct y as [c [l u a] o]. destruct (dn_step _ _ _ _ _ _ _ _ Dm H) as (-> & Eu & Eo & E). apply (goes_one h (Core c (Gate l u a) o) (PDown (F := F) (DMove m))); [exact R| |reflexivity].
    unfold st_of. rewrite Eu, Eo. apply (PS_down F); [|reflexivity]. split; [exact Dm|exact E].
  - pose proof (step_h1 _ _ _ _ H J) as J'.
    destruct m as [n|n| |n|n| | |i|n|n| |i n|i st|i n st| |n|n]; try discriminate Dm; clear Dm.
    + (* a request sent *)
      assert (S : exists fs b u q, whole (y_g y) i = Some (fs, b) /\ up_of fs b = Some (u, q) /\ ready (g_up (y_g y)) = true /\ y' = set_up y (enqueue (g_up (y_g y)) u q) /\
        es = [EFwd i (length (c_sent (g_up (y_g y)))) (length (c_out (g_up (y_g y)) ++ c_left (g_up (y_g y)))) (length (c_out (g_up (y_g y)) ++ c_left (g_up (y_g y))) + length u)]) by (stepped H; eauto 12).
      destruct S as (fs & b & u & q & Wh & Up & Rd & -> & ->). set (v := (fs, b)).
      set (h1 := h ++ [PHold (F := F) i v]). assert (R1 : Hrun h1 (st_of y)) by (eapply PR_step; [exact R|apply PS_hold; exact Wh]).
      assert (N : nth_error (holds h1) (length (holds h)) = Some (i, v)) by (unfold h1; rewrite (proj1 (records_kept F h _)), nth_error_app2, Nat.sub_diag by lia; reflexivity).
      pose proof (ready_left _ Rd) as Lf. assert (Js : JStep cu su (g_up (y_g y), y_o y) (enqueue (g_up (y_g y)) u q, y_o y)).
      { apply J_client; [|exact Bd|apply fin_same]. destruct (up_of_ok _ _ _ _ Up) as (cl & Rq). revert Rd. unfold ready, enqueue.
        destruct (c_mode _) eqn:M; try discriminate. destruct (c_left _) eqn:L; [|discriminate]. destruct (c_end _) eqn:Q; try discriminate. intros V.
        rewrite <- Q. eapply HFClientConn.K_start; [exact M|exact L|exact Q|exact Rq|intros X; discriminate X|]. intros W. rewrite W in V. destruct (c_in _); [reflexivity|discriminate]. }
      destruct (xstep_lift _ _ _ _ J Js) as (e & X). pose proof (start_event _ _ _ _ _ _ q u X eq_refl eq_refl) as ->.
      exists [PHold (F := F) i v; PSend 0 (XcStart (length (c_sent (g_up (y_g y)))) q u (length (c_out (g_up (y_g y))))) (Some (length (holds h)))]. split.
      * change [PHold (F := F) i v; ?x] with ([PHold (F := F) i v] ++ [x]). rewrite app_assoc. fold h1. eapply PR_step; [exact R1|]. refine (PS_send F _ _ _ h1 (dn_of y) [] _ _ _ [] _ _ X eq_refl _). exists i, v. split; [exact N|exists u; exact Up].
      * cbn [told app ev_told]. fold h1. rewrite N, Lf, !app_nil_r. reflexivity.
    + (* octets written *)
      assert (S : reads (g_up (y_g y)) /\ y' = set_up y (up_wrote n (g_up (y_g y))) /\ es = []) by (stepped H; unfold reads; auto). destruct S as (Rd & -> & ->).
      apply (goes_plain h y); [exact R| |reflexivity|repeat split]. cbn [set_up y_g y_o g_up]. apply J_client; [|exact Bd|apply fin_same]. unfold up_wrote. apply K_write; [exact Rd|symmetry; apply firstn_skipn].
    + (* octets come *)
      assert (S : exists x, reads (g_up (y_g y)) /\ c_end (g_up (y_g y)) = EOpen /\ part n (c_all (g_up (y_g y))) (s_out (y_o y)) = Some x /\ y' = set_up y (up_came x (g_up (y_g y))) /\ es = [])
        by (stepped H; unfold reads; eauto 9).
      destruct S as (x & Rd & Q & S & -> & ->). apply part_ok in S as [S _]; [|exact Bd].
      apply (goes_plain h y); [exact R| |reflexivity|repeat split]. cbn [set_up y_g y_o g_up]. apply J_client; [|exact S|cbn; rewrite Q; apply fin_same]. unfold up_came. apply K_arrive; [exact Q|]. destruct Rd as [Rd|Rd]; rewrite Rd; discriminate.
    + (* a response read *)
      stepped H. match goal with E : up_poll _ = Some ?k |- _ => rename k into k1; pose proof (up_poll_step _ _ E) as (S & r & Eg & _ & A & _); pose proof (up_poll_end _ _ E) as Ce end.
      assert (Js : JStep cu su (g_up (y_g y), y_o y) (k1, y_o y)) by (apply J_client; [exact S|rewrite A; exact Bd|rewrite Ce; apply fin_same]).
      destruct (xstep_lift _ _ _ _ J Js) as (e & X). destruct (read_event _ _ _ _ _ _ _ _ Xu _ X Eg) as (fin & m & ->).
      pose proof (goes_up h y _ (set_up y k1) R X eq_refl eq_refl) as Gg. cbn [ev_told] in Gg. destruct (reads_got _ _ _ _ _ Xu) as (Er & _). apply (f_equal (@length _)) in Er. rewrite length_map in Er. rewrite Er in Gg. exact Gg.
    + (* a relay *)
      stepped H. match goal with E1 : slot _ _ = None, E2 : fetched _ _ = Some (?q, ?r), E3 : down_of _ _ = Some ?a |- _ => destruct (fetched_hand _ _ _ _ _ R E2) as (hd & Eq & Ev & Pk);
        apply (goes_settle h y i a (OfHand (length (picks h))) (Some hd)); [exact R|exact E1|]; exists hd, n, r; repeat (split; [first [reflexivity|assumption]|]); split; [exists n, r; rewrite Eq; auto|reflexivity] end.
    + (* its own *)
      stepped H. match goal with E1 : slot _ _ = None, E3 : up_of ?fs ?b = None |- _ => apply (goes_settle h y i _ Own None); [exact R|exact E1|]; split; [reflexivity|]; split; [exists fs, b, st; auto|reflexivity] end.
    + (* one in the place of another *)
      stepped H. match goal with E1 : slot _ _ = None, E2 : fetched _ _ = Some (?q, ?r), E3 : down_of _ _ = None |- _ => destruct (fetched_hand _ _ _ _ _ R E2) as (hd & Eq & Ev & Pk);
        apply (goes_settle h y i _ (InPlace (length (picks h))) (Some hd)); [exact R|exact E1|]; exists hd, n, r; repeat (split; [first [reflexivity|assumption]|]); split; [exists n, r, st; rewrite Eq; auto|reflexivity] end.
    + (* the origin takes a request, and answers *)
      assert (S : exists s3 q w, serve (y_o y) = Some (s3, q, w) /\ y' = set_o y s3 /\ es = [ETake (length (s_log (y_o y))) (length (s_all (y_o y)) - length (s_in (y_o y))) (length (s_all s3) - length (s_in s3)); ESaid (length (s_log (y_o y))) (length (s_out (y_o y))) (length (s_out (y_o y)) + length w)])
        by (stepped H; eauto 8).
      destruct S as (s3 & q & w & E & -> & ->). destruct (serve_two _ _ _ _ E) as (s1 & r & S1 & S2 & L1 & I1 & A1 & A2 & F1 & F2 & D1 & D2 & Sd & Pr & O1 & Lf & Wo & L2).
      assert (J1 : JStep cu su (g_up (y_g y), y_o y) (g_up (y_g y), s1)) by (apply J_server; [exact S1|rewrite A1; exact Bu|rewrite F1; apply fin_same]).
      destruct (xstep_lift _ _ _ _ J J1) as (e1 & X1). destruct (take_event _ _ _ _ _ _ _ Xu _ X1 L1) as (m & due & ->). rewrite A1 in X1. rewrite A2, <- I1.
      apply (goes_two h (set_o y s1) _ [_] [_]); [exact (goes_up h y _ (set_o y s1) R X1 eq_refl eq_refl)|]. intros h' R1. pose proof (up_run _ _ R1) as Xu1. cbn [set_o y_g y_o] in Xu1.
      assert (J2 : JStep cu su (g_up (y_g y), s1) (g_up (y_g y), s3)) by (apply J_server; [exact S2|rewrite A2; exact Bu|rewrite F1, F2; apply fin_same]).
      destruct (xstep_lift _ _ _ _ (xrun_jrun _ _ _ _ Xu1) J2) as (e2 & X2). pose proof (goes_up (h ++ h') (set_o y s1) e2 (set_o y s3) R1 X2 eq_refl) as Gg.
      destruct (xstep_parts _ _ _ _ _ X2) as (_ & Eb & Fa). injection Eb as Ek Es. cbn [fst snd] in Es.
      assert (Ea : exists gs cl, e2 = XsAnswer (s_done s1) gs cl /\ gs = [mkRinst (s_done s1) 0 r w (length (s_out s1))]).
      { destruct e2; cbn in Es; try (rewrite Es in D2; cbn in D2; lia).
        - destruct Fa as (_ & -> & Eg & _). cbn [snd] in *. rewrite Es in Sd, Lf. cbn in Sd, Lf. rewrite Pr in *. cbn in Sd, Eg. apply app_inj_tail in Sd as [_ Sd]. exists gs, cl. split; [reflexivity|].
          destruct gs as [|g [|? ?]]; try discriminate Sd. injection Sd as Sd. cbn in Eg, Lf. rewrite app_nil_r in Lf. rewrite Eg, Sd, Lf. reflexivity.
        - rewrite Es in Wo. discriminate Wo. }
      destruct Ea as (gs & cl & -> & ->). specialize (Gg eq_refl). cbn [ev_told map ri_at ri_text] in Gg. rewrite D1, O1 in Gg. exact Gg.
    + (* octets written *)
      stepped H. apply (goes_plain h y); [exact R| |reflexivity|repeat split]. cbn [set_o y_g y_o]. apply J_server; [|exact Bu|apply fin_same]. unfold o_wrote. apply W_write; [symmetry; apply firstn_skipn|auto].
    + (* octets come *)
      stepped H. match goal with E : part _ _ _ = Some _, Q : s_end _ = EOpen |- _ => apply part_ok in E as [B _]; [|exact Bu]; apply (goes_plain h y); [exact R| |reflexivity|repeat split]; cbn [set_o y_g y_o];
        apply J_server; [|exact B|cbn; rewrite Q; apply fin_same] end. unfold o_came. apply W_arrive; [assumption|congruence].
Qed.
End Go.

(** ** Every execution of the round trip *)
Theorem exec_history jobs t y : Exec jobs t y -> exists c0 l0 h, start jobs = Some (Core c0 (Gate l0 cfresh []) sfresh) /\ PRun (F := F) rt_program cu su (c0, l0, []) h (st_of y) /\ told [] h = t.
Proof.
  induction 1 as [y S|t y m y' es _ (c0 & l0 & h & S0 & R & E) S].
  - assert (X : exists c0 l0, y = Core c0 (Gate l0 cfresh []) sfresh) by (unfold start in S; destruct (mux_client jobs); [|discriminate]; destruct gate_link; [|discriminate]; injection S as <-; eauto).
    destruct X as (c0 & l0 & ->). exists c0, l0, [POpen (F := F)]. split; [exact S|]. split; [|reflexivity].
    exact (PR_step F rt_program cu su (c0, l0, []) [] _ _ _ (PR_here _ _ _ _ _) (PS_open F rt_program cu su [] (c0, l0, []) [])).
  - destruct (step_history _ _ _ _ _ _ R S) as (h' & R' & E'). exists c0, l0, (h ++ h'). split; [exact S0|]. split; [exact R'|]. rewrite told_app, E. cbn [app]. rewrite E'. reflexivity.
Qed.

(** ** The three relations, on the round trip *)
Section Three.
Variables (d0 : dstate) (h : list (pev F)) (y : core).
Hypothesis R : PRun (F := F) rt_program cu su d0 h (st_of y).
Lemma at_event h1 e h2 : h = h1 ++ e :: h2 -> exists s0 s1, PRun (F := F) rt_program cu su d0 h1 s0 /\ PStep (F := F) rt_program cu su h1 s0 e s1.
Proof. intros E. rewrite E in R. exact (prun_at _ _ _ _ _ _ _ _ _ R). Qed.

(** [ERelay i n]: stream [i] was answered with the response taken in hand
    that was read as the [n]-th. *)
Theorem relay_record i n : In (ERelay i n) (told [] h) <-> exists a k hd r, In ((i, a), OfHand k) (gives h) /\ nth_error (picks h) k = Some hd /\ h_view hd = Read n r.
Proof.
  split.
  - intros (h1 & e & h2 & E & I)%told_in. destruct e as [| |  |c e|c e src| |]; cbn [ev_told] in I; try contradiction I.
    + destruct e as [m|i0 a]; [contradiction I|]. destruct srcs as [|[|k|k] [|? ?]]; try contradiction I; [destruct I as [I|[]]; discriminate I|..]; destruct (nth_error (picks h1) k) as [[c1 f1 a1 q1 [n1 r1|]]|] eqn:N; try contradiction I; destruct I as [I|[]]; try discriminate I.
      injection I as -> ->. exists a, k, (mkHand c1 f1 a1 q1 (Read n r1)), r1. subst h. destruct (records_kept F h1 (PGive (F := F) (DSettle i a) [OfHand k] :: h2)) as (_ & E2 & _ & E4 & _). rewrite E2, E4.
      split; [apply in_or_app; right; left; reflexivity|]. split; [exact (nth_kept _ _ _ _ N)|reflexivity].
    + destruct e; try contradiction I; cbn in I; [destruct I as [I|[]]; discriminate I|destruct I as [I|[]]; discriminate I|apply in_map_iff in I as (? & I & _); discriminate I].
    + destruct e; try contradiction I. destruct src as [k|]; [|contradiction I]. destruct (nth_error (holds h1) k) as [[? ?]|]; [destruct I as [I|[]]; discriminate I|contradiction I].
  - intros (a & k & hd & r & I & N & V). apply In_nth_error in I as (j & Nj). destruct (give_cause _ _ _ _ _ _ _ _ _ _ R Nj) as (h1 & e & srcs & h2 & E & Ic & (hd1 & N1 & _)).
    destruct e as [m|i0 a0]; [destruct Ic|]. destruct (at_event _ _ _ E) as (s0 & s1 & _ & S). inversion S; subst. match goal with X : Forall2 _ _ _ |- _ => cbn in X; inversion X as [|? s2 ? l2 Gv Rest]; subst; inversion Rest; subst end.
    destruct Ic as [Ic|[]]. injection Ic as -> -> ->. apply told_in. exists h1, (PGive (F := F) (DSettle i a) [OfHand k]), h2. split; [reflexivity|]. cbn [ev_told].
    destruct (records_kept F h1 (PGive (F := F) (DSettle i a) [OfHand k] :: h2)) as (_ & E2 & _). rewrite E2 in N. rewrite (nth_kept _ _ _ _ N1) in N. injection N as <-. rewrite N1. destruct hd1. cbn in V. rewrite V. left. reflexivity.
Qed.
(** [EFwd i j a b]: request [j] was made of stream [i]'s request. *)
Theorem fwd_record i j : (exists a b, In (EFwd i j a b) (told [] h)) <-> exists (x : sending) k v, In x (sends h) /\ qi_num (sd_inst x) = j /\ sd_src x = Some k /\ nth_error (holds h) k = Some (i, v).
Proof.
  split.
  - intros (a & b & (h1 & e & h2 & E & I)%told_in). destruct e as [|e srcs| |c e|c e src| |]; cbn [ev_told] in I; try contradiction I.
    + destruct e as [m|i0 a0]; [contradiction I|]. destruct srcs as [|[|k|k] [|? ?]]; try contradiction I; [destruct I as [I|[]]; discriminate I|..]; destruct (nth_error (picks h1) k) as [[c1 f1 a1 q1 [n1 r1|]]|]; try contradiction I; destruct I as [I|[]]; discriminate I.
    + destruct e; try contradiction I; cbn in I; [destruct I as [I|[]]; discriminate I|destruct I as [I|[]]; discriminate I|apply in_map_iff in I as (? & I & _); discriminate I].
    + destruct e as [| |j0 q u a0| | | | | | | | | | | | | | | | | |]; try contradiction I. destruct src as [k|]; [|contradiction I]. destruct (nth_error (holds h1) k) as [[i0 v]|] eqn:N; [|contradiction I]. destruct I as [I|[]]. injection I as -> -> _ _.
      exists (mkSending c (mkQinst j q u a0) (Some k)), k, v. subst h. destruct (records_kept F h1 (PSend c (XcStart j q u a0) (Some k) :: h2)) as (E1 & _ & E3 & _). rewrite E1, E3.
      split; [apply in_or_app; right; left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact (nth_kept _ _ _ _ N)].
  - intros (x & k & v & I & Ej & Es & N). apply In_nth_error in I as (m & Nm). destruct (send_cause _ _ _ _ _ _ _ _ _ R Nm) as (h1 & e & h2 & E & _ & B & Mo). rewrite Es in Mo, E. destruct Mo as (i1 & v1 & N1 & _).
    destruct e as [| |j0 q u a0| | | | | | | | | | | | | | | | | |]; try discriminate B. injection B as B. rewrite <- B in Ej. cbn in Ej. subst j0. exists a0, (a0 + length u). apply told_in. exists h1, (PSend (sd_conn x) (XcStart j q u a0) (Some k)), h2. split; [exact E|]. cbn [ev_told]. rewrite N1.
    rewrite E in N. destruct (records_kept F h1 (PSend (F := F) (sd_conn x) (XcStart j q u a0) (Some k) :: h2)) as (E1 & _). rewrite E1, (nth_kept _ _ _ _ N1) in N. injection N as -> _. left. reflexivity.
Qed.
End Three.

Lemma got_told d0 h s : PRun (F := F) rt_program cu su d0 h s -> forall n x, nth_error (reads_in (up_ev 0 h)) n = Some x -> In (EGot n (rd_from x) (rd_to x)) (told [] h).
Proof.
  induction 1 as [|h s e s' R IH S]; intros n x N; [destruct n; discriminate N|]. rewrite told_app. cbn [app told]. rewrite app_nil_r. apply in_or_app.
  unfold up_ev, reads_in in *. rewrite flat_one, flat_map_app in N. destruct (Nat.lt_ge_cases n (length (flat_map ev_reads (flat_map (ev_up F 0) h)))) as [L|L]; [left; rewrite nth_error_app1 in N by exact L; exact (IH _ _ N)|right].
  rewrite nth_error_app2 in N by exact L. destruct S as [| | |d l b e b' m _ B|d l b e b' m q src _ B _| |]; cbn [ev_up] in N; try (destruct (n - _); discriminate N).
  - destruct (length l =? 0); [|destruct (n - _); discriminate N]. cbn [flat_map] in N. rewrite app_nil_r in N.
    destruct e; cbn [ev_reads] in N; try (destruct (n - _); discriminate N). destruct (n - _) as [|[|?]] eqn:Z in N; try discriminate N. injection N as <-. cbn [ev_told rd_from rd_to]. left. unfold reads_in, up_ev. f_equal. lia.
  - destruct (length l =? 0); [|destruct (n - _); discriminate N]. cbn [flat_map] in N. rewrite app_nil_r in N. destruct e; try discriminate B. destruct (n - _); discriminate N.
Qed.
Lemma said_told d0 h s : PRun (F := F) rt_program cu su d0 h s -> length (p_up s) <= 1 -> forall j a b, In (ESaid j a b) (told [] h) -> exists g, In g (gens (up_ev 0 h)) /\ ri_group g = j /\ ri_at g = a.
Proof.
  induction 1 as [|h s e s' R IH S]; intros Lu j a b I; [destruct I|]. rewrite told_app in I. cbn [app told] in I. rewrite app_nil_r in I. unfold up_ev, gens in *. rewrite flat_one, flat_map_app.
  assert (Lu' : length (p_up s) <= 1) by (destruct S; cbn [p_up] in *; rewrite ?length_app in *; cbn in *; lia).
  apply in_app_or in I as [I|I]; [destruct (IH Lu' _ _ _ I) as (g & Ig & X); exists g; split; [apply in_or_app; left; exact Ig|exact X]|].
  destruct S as [|d ups e d' srcs _ _ _| |d l b0 e b' m X B|d l b0 e b' m q src _ B _| |]; cbn [ev_told] in I; try contradiction I.
  - destruct e as [m|i0 a0]; [contradiction I|]. destruct srcs as [|[|k|k] [|? ?]]; try contradiction I; [destruct I as [I|[]]; discriminate I|..]; destruct (nth_error (picks h) k) as [[c1 f1 a1 q1 [n1 r1|]]|]; try contradiction I; destruct I as [I|[]]; discriminate I.
  - destruct l; [|cbn in Lu; rewrite length_app in Lu; cbn in Lu; lia]. destruct e as [| | | | | | | | | | | | | | |i0 gs cl| | | | |]; try contradiction I; try (destruct I as [I|[]]; discriminate I).
    apply in_map_iff in I as (g & E & Ig). injection E as <- <- _. exists g. cbn [length ev_up Nat.eqb flat_map ev_gens]. split; [apply in_or_app; right; rewrite app_nil_r; exact Ig|]. split; [|reflexivity].
    destruct (xstep_parts _ _ _ _ _ X) as (_ & _ & Fa). destruct Fa as (_ & _ & Eg & _). rewrite Eg in Ig. exact (insts_group _ _ _ _ _ _ Ig).
  - destruct e as [| |j0 q0 u a0| | | | | | | | | | | | | | | | | |]; try contradiction I. destruct src as [k|]; [|contradiction I]. destruct (nth_error (holds h) k) as [[? ?]|]; [destruct I as [I|[]]; discriminate I|contradiction I].
Qed.

Lemma one_up d0 h y k hd : PRun (F := F) rt_program cu su d0 h (st_of y) -> nth_error (picks h) k = Some hd -> h_conn hd = 0.
Proof.
  intros R N. destruct (h_conn hd) as [|c] eqn:C; [reflexivity|]. exfalso. destruct (pick_cause _ _ _ _ _ _ _ _ _ R N) as (h1 & h2 & s1 & E & _ & R1 & (k1 & o1 & Nc & Nq & _)). rewrite C in Nc.
  pose proof (proj1 (up_proj _ _ _ _ _ _ _ R1) _ _ Nc) as X. pose proof (proj2 (up_proj _ _ _ _ _ _ _ R) (S c) ltac:(cbn; lia)) as Z. rewrite E in Z. unfold up_ev in Z, X. rewrite flat_map_app in Z. apply app_eq_nil in Z as [Z _]. rewrite Z in X.
  apply xrun_state in X. injection X as -> _. destruct (h_for hd); discriminate Nq.
Qed.
(** The response in hand has its generated instance, at the octets where
    it was read, in answer to the request of the same number. *)
Theorem exec_generated jobs t y d0 h k n r hd : Exec jobs t y -> PRun (F := F) rt_program cu su d0 h (st_of y) -> told [] h = t -> nth_error (picks h) k = Some hd -> h_view hd = Read n r ->
  h_for hd = n /\ exists g, In g (gens (up_ev 0 h)) /\ ri_group g = n /\ ri_at g = h_at hd.
Proof.
  intros X R Et N V. pose proof (one_up _ _ _ _ _ R N) as C. destruct (pick_read _ _ _ _ _ _ _ _ _ _ _ R N V) as (e & fin & Nr). rewrite C in Nr. pose proof (got_told _ _ _ R _ _ Nr) as G. cbn [rd_from rd_to] in G. rewrite Et in G. split.
  - destruct (reads_got _ _ _ _ _ (up_run _ _ _ R)) as (Eg & _). apply (f_equal (fun l => nth_error l n)) in Eg. rewrite nth_error_map, Nr in Eg. exact (proj1 (proj2 (source_found _ _ _ _ _ _ X (eq_sym Eg)))).
  - assert (G' : In (n, (h_at hd, e)) (gots t)) by (unfold gots; apply in_flat_map; eexists; split; [exact G|left; reflexivity]).
    pose proof (said_event _ _ _ (got_said _ _ _ _ (same_places _ _ _ X) G')) as Sd. cbn [fst snd] in Sd. rewrite <- Et in Sd. exact (said_told _ _ _ R (le_n 1) _ _ _ Sd).
Qed.
(** [RTGen.mispaired] says: selected for stream [i], and not made of its
    request. *)
Theorem exec_mispaired t y d0 h i n : PRun (F := F) rt_program cu su d0 h (st_of y) -> told [] h = t ->
  mispaired t i n <-> (exists a k hd r, In ((i, a), OfHand k) (gives h) /\ nth_error (picks h) k = Some hd /\ h_view hd = Read n r) /\
    ~ exists (x : sending) k v, In x (sends h) /\ qi_num (sd_inst x) = n /\ sd_src x = Some k /\ nth_error (holds h) k = Some (i, v).
Proof. intros R <-. unfold mispaired, RTGen.relays. rewrite (relay_record _ _ _ R), fwd_pair_in, (fwd_record _ _ _ R). reflexivity. Qed.
