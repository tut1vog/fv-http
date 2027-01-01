(** * SK-Q7-T54 to T57: HTTP/2 connections on which the server pushes

    [HFXH2Into.Behaves] is HF's machine for one end of a connection, and a
    completed PUSH_PROMISE is nothing that it says or reads: its item has
    no operation on a stream ([HFXH2Unit.op_of]).  The frames, the field
    block and the octets are there all the same ([HFXH2Free.IRun]), and so
    are the rules ([HFH2State.Reserve], [HFH2Push.send_promise],
    [HFH2Push.receive_slot]).  Here they are put together.  No definition
    of HF, of FS or of SD is changed.

    - [PBehaves]: the same machine, and a promise moves the promised
      stream: to reserved (local) where it is said, to reserved (remote)
      where it is read (RFC 9113 §§5.1, 6.6, 8.4.1);
    - [pflow_of], [pctl_of]: flow control, and SETTINGS, with the streams
      that the server opens by a promise (§§5.1.2, 6.5.2, 6.9, 8.4.2);
    - [PConf]: a connection whose two ends conform in this sense.

    Conservative over the old (T56):
    - [pconf_old]: with no PUSH_PROMISE said and no promise read, [PConf]
      and [FSH2Conf.Conf] are the same; [conf_no_promise]: a connection of
      the old domain has no completed promise.

    What the protocol gives of a promise (T54, T57):
    - [said_standing]: the server says a frame of a response on stream [i]
      only once it has read something of the request on [i], or has said
      the promise of [i];
    - [promise_parent]: a promise is said on a stream of which the server
      has read the client's request;
    - [promise_once]: a stream is promised once;
    - [promise_apart]: and the client has no request of its own on a
      promised stream.  So the identifier of a stream is of one request:
      the client's, or the promised one.

    Wider than RFC 9113, so that what is proved here holds of more: the
    message rules of §8.4 are kept apart ([Promises], [Push_answers]), and
    a server that has read GOAWAY may still promise.  That a client refuse
    a promise after its ENABLE_PUSH=0 was acknowledged makes it no wider:
    that rule is never broken in [PConf] ([FSH2Push.never_off]).  No
    axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2DebtHistory HFH2FlowHistory HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Accept HFXH2Into TRFreeTwo TRFreeRun TRTurn2 TRMade2 FSH2Local FSH2Conf.
From FvHttp Require HFH2Frames HFH2Envelope HFHpack HFH2Fields HFH2Message FSH2Msg.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation ownt := FSH2Local.own.
Local Abbreviation Promise_ q fs := (HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Promise q) fs)).

(** ** Promises *)
Definition is_promise (x : item) : bool := match x with Promise_ _ _ => true | _ => false end.
Definition promises (x : meaning) : bool := match x with Some (_, y) => is_promise y | None => false end.
Definition promise_ev (e : iev) : bool := match e with ISay _ _ x | IRead _ _ x _ => promises x | _ => false end.
(** PUSH_PROMISE, whether or not its field block ends with it. *)
Definition opens_promise (e : iev) : bool := match frame_ev e with Some (Out, h, _) => (HFH2Envelope.kind h =? 5)%Z | _ => false end.
Definition Pushless (t : list iev) : Prop := forall e, In e t -> promise_ev e = false /\ opens_promise e = false.
(** The server has said the promise of stream [q], on stream [i]. *)
Definition Promised_on (i q : nat) (c : list iev) : Prop := exists txt fs, In (ISay Server txt (Some (i, Promise_ q fs))) c.
Definition Promised (q : nat) (c : list iev) : Prop := exists i, Promised_on i q c.
(** The client has read it. *)
Definition Told (q : nat) (c : list iev) : Prop := exists i txt fs kept, In (IRead Client txt (Some (i, Promise_ q fs)) kept) c.
Lemma promised_more q a b : Promised q a -> Promised q (a ++ b).
Proof. intros (i & txt & fs & I). exists i, txt, fs. apply in_or_app. now left. Qed.
Lemma promise_kind i q fs : kind_of (Some (i, Promise_ q fs)) = None. Proof. reflexivity. Qed.

(** The rules of §8.4 for the two messages: what is promised is a request
    that may be promised ([HFH2Push.promised]), and a finished response on
    the promised stream is a response to it. *)
Definition Promises (c : HFH2Fields.policy) (f : facts) (l : list iev) : Prop := forall i q txt fs, In (ISay Server txt (Some (i, Promise_ q fs))) l -> promised c f fs.
Definition Push_answers (c : HFH2Fields.policy) (l : list iev) : Prop := forall i q txt fs m, In (ISay Server txt (Some (i, Promise_ q fs))) l -> FSH2Msg.finished (FSH2Msg.said_on Server q l) = true ->
  FSH2Msg.method_of [HFH2Frames.Head true fs] = Some m -> exists st hs, HFH2Message.response c m st hs (FSH2Msg.said_on Server q l).

(** ** One end *)
(** The promised stream, which is idle, is reserved by the server. *)
Definition Reserves who (d : direction) (b : book) (q : nat) (t : state) : Prop := advance who (view b q) d Reserve = Some t /\ identifier who d b q t.
Inductive PSpeaks who (p : peer) (i : nat) (x : item) : peer -> Prop :=
| PS_old q : Speaks who p i x q -> PSpeaks who p i x q
| PS_promise q fs : who = Server -> x = Promise_ q fs -> Nat.Odd i -> view (p_book p) i = Open \/ view (p_book p) i = HalfRemote ->
    Reserves Server Local (p_book p) q ReservedLocal -> PSpeaks who p i x (moved p q ReservedLocal (p_rst p)).
Inductive PLearns who (p : peer) (i : nat) (x : item) : bool -> peer -> Prop :=
| PL_old kept q : is_promise x = false -> Learns who p i x kept q -> PLearns who p i x kept q
| PL_promise q fs : who = Client -> x = Promise_ q fs -> Nat.Odd i ->
    view (p_book p) i = Open \/ view (p_book p) i = HalfLocal \/ view (p_book p) i = Closed /\ In i (p_rst p) ->
    Reserves Client Remote (p_book p) q ReservedRemote -> PLearns who p i x true (moved p q ReservedRemote (p_rst p)).
Definition PSpeaksM who p (x : meaning) q : Prop := p_says p = true /\ match x with Some (i, y) => PSpeaks who p i y q | None => q = p end.
Definition PLearnsM who p (x : meaning) kept q : Prop := p_hears p = true /\ match x with Some (i, y) => PLearns who p i y kept q | None => q = p /\ kept = true end.
(** These are the slots of [HFH2Push]. *)
Theorem reserve_sent b i q : Nat.Odd i -> view b i = Open \/ view b i = HalfRemote -> Reserves Server Local b q ReservedLocal ->
  forall c f fs (enabled : Prop), enabled -> promised c f fs -> Forall HFH2Fields.generic fs -> send_promise c f HFH2Push.Server enabled i (view b i) q (view b q) fs.
Proof.
  intros O P (A & (Rg & Al)) c f fs en E Pr G. assert (V : view b q = Idle) by (destruct (view b q); try discriminate A; reflexivity).
  split; [reflexivity|]. split; [exact E|]. split; [exact O|]. split; [exact P|]. split; [|split; [exact Pr|exact G]].
  rewrite V in *. destruct (Al eq_refl) as [Pp _]. split; [unfold in_range in Rg; lia|]. split; [exact (even_server _ Pp)|reflexivity].
Qed.
Theorem reserve_read b rst i q : view b i = Open \/ view b i = HalfLocal \/ view b i = Closed /\ In i rst -> Reserves Client Remote b q ReservedRemote ->
  receive_slot HFH2Push.Client False (view b i = Closed /\ In i rst) (view b i) q (view b q).
Proof.
  intros P (A & (Rg & Al)). assert (V : view b q = Idle) by (destruct (view b q); try discriminate A; reflexivity).
  split; [reflexivity|]. split; [tauto|]. split; [exact P|]. rewrite V in *. destruct (Al eq_refl) as [Pp _]. split; [unfold in_range in Rg; lia|]. split; [exact (even_server _ Pp)|reflexivity].
Qed.

Section End_.
Variables (pol : HFHpack.policy) (limit : Z) (who : endpoint).
Inductive PBehaves : list iev -> loc -> Prop :=
| PB_here : PBehaves [] (Loc peer0 dec0 dec0)
| PB_say t l pc k c x q : PBehaves t l -> framed limit pc -> sized k -> understand pol pc k (l_out l) = Some (c, x) -> PSpeaksM who (l_peer l) x q ->
    PBehaves (t ++ [ISay who (pc_text pc) x]) (Loc q c (l_in l))
| PB_read t l pc k c x kept q : PBehaves t l -> framed limit pc -> sized k -> understand pol pc k (l_in l) = Some (c, x) -> PLearnsM who (l_peer l) x kept q ->
    PBehaves (t ++ [IRead who (pc_text pc) x kept]) (Loc q (l_out l) c)
| PB_stop t l : PBehaves t l -> PBehaves (t ++ [IStop who]) (Loc (with_flags (l_peer l) false (p_hears (l_peer l))) (l_out l) (l_in l))
| PB_leave t l : PBehaves t l -> PBehaves (t ++ [ILeave who]) (Loc (with_flags (l_peer l) false false) (l_out l) (l_in l))
| PB_else t l e : PBehaves t l -> HFXH2Into.by_ who e = false -> PBehaves (t ++ [e]) l.
Theorem pbehaves_conforms t l : PBehaves t l -> SenderConforms who t /\ ReceiverConforms who t.
Proof.
  intros B. enough (H : (exists r, Follows_ pol limit r (isaid who t) (l_out l)) /\ (exists r, Follows_ pol limit r (iread who t) (l_in l))) by (destruct H as [(r & H) (r' & H')]; split; [exists pol, limit, r, (l_out l); exact H|exists pol, limit, r', (l_in l); exact H']).
  induction B as [|t l pc k c x q B [(r & H) (r' & H')] F K U S|t l pc k c x kept q B [(r & H) (r' & H')] F K U S|t l B IH|t l B IH|t l e B IH N].
  - split; exists []; (constructor; [reflexivity|constructor|constructor]).
  - rewrite isaid_app, iread_app. cbn. rewrite is_end_same, !app_nil_r. split; [|exists r'; exact H']. exists (r ++ [(pc, k, x)]). destruct H as [H1 H2 H3]. constructor; [rewrite map_app, H1; reflexivity|rewrite map_app; apply Forall_app; split; [exact H2|constructor; [exact F|constructor]]|econstructor; eassumption].
  - rewrite isaid_app, iread_app. cbn. rewrite is_end_same, !app_nil_r. split; [exists r; exact H|]. exists (r' ++ [(pc, k, x)]). destruct H' as [H1 H2 H3]. constructor; [rewrite map_app, H1; reflexivity|rewrite map_app; apply Forall_app; split; [exact H2|constructor; [exact F|constructor]]|econstructor; eassumption].
  - rewrite isaid_app, iread_app. cbn. rewrite !app_nil_r. exact IH.
  - rewrite isaid_app, iread_app. cbn. rewrite !app_nil_r. exact IH.
  - rewrite isaid_app, iread_app. destruct e; cbn in *; try rewrite N; cbn; rewrite !app_nil_r; exact IH.
Qed.
Definition PDid (e : iev) (l l' : loc) : Prop :=
  match e with
  | ISay w txt x => if is_end w who then exists c q, PSpeaksM who (l_peer l) x q /\ l' = Loc q c (l_in l) /\ txt <> [] else l' = l
  | IRead w txt x kept => if is_end w who then exists c q, PLearnsM who (l_peer l) x kept q /\ l' = Loc q (l_out l) c /\ txt <> [] else l' = l
  | IStop w => l' = if is_end w who then Loc (with_flags (l_peer l) false (p_hears (l_peer l))) (l_out l) (l_in l) else l
  | ILeave w => l' = if is_end w who then Loc (with_flags (l_peer l) false false) (l_out l) (l_in l) else l
  | _ => l' = l end.
Lemma pbehaves_last t e l' : PBehaves (t ++ [e]) l' -> exists l, PBehaves t l /\ PDid e l l'.
Proof.
  intros B. inversion B as [E|t0 l pc k c x q B0 F K U S E|t0 l pc k c x kept q B0 F K U S E|t0 l B0 E|t0 l B0 E|t0 l e0 B0 N E]; [destruct t; discriminate E|..];
    apply app_inj_tail in E as [-> <-]; eexists; (split; [exact B0|]); cbn [PDid]; rewrite ?is_end_same; try reflexivity.
  - exists c, q. split; [exact S|]. split; [reflexivity|exact (framed_some _ _ F)].
  - exists c, q. split; [exact S|]. split; [reflexivity|exact (framed_some _ _ F)].
  - destruct e0 as [w tx x|w m|w m|w tx x kp|w y|w|w b|w]; cbn in N |- *; rewrite ?N; reflexivity.
Qed.
Lemma pbehaves_front a b l : PBehaves (a ++ b) l -> exists l0, PBehaves a l0.
Proof. revert l. induction b as [|e b IH] using rev_ind; intros l B; [rewrite app_nil_r in B; eauto|]. rewrite app_assoc in B. apply pbehaves_last in B as (l0 & B & _). eauto. Qed.
Theorem pbehaves_own t : forall l, PBehaves (ownt who t) l <-> PBehaves t l.
Proof.
  unfold FSH2Local.own. induction t as [|e t IH] using rev_ind; intros l; [reflexivity|]. rewrite filter_app. cbn [filter]. destruct (HFXH2Into.by_ who e) eqn:N.
  - split; intros B;
      (inversion B as [E|t0 l0 pc k c x q B0 F K U S E|t0 l0 pc k c x kept q B0 F K U S E|t0 l0 B0 E|t0 l0 B0 E|t0 l0 e0 B0 N0 E]; [first [destruct (filter (HFXH2Into.by_ who) t); discriminate E|destruct t; discriminate E]|..];
        apply app_inj_tail in E as [-> <-]; apply IH in B0; econstructor; eassumption).
  - rewrite app_nil_r, IH. split; intros B; [exact (PB_else _ _ _ B N)|].
    inversion B as [E|t0 l0 pc k c x q B0 F K U S E|t0 l0 pc k c x kept q B0 F K U S E|t0 l0 B0 E|t0 l0 B0 E|t0 l0 e0 B0 N0 E]; [destruct t; discriminate E|..];
      apply app_inj_tail in E as [-> <-]; try exact B0; cbn in N; rewrite is_end_same in N; discriminate N.
Qed.
(** Without promises it is [Behaves]. *)
Lemma speaks_old p i x q : Speaks who p i x q -> is_promise x = false.
Proof. intros [t (op & Op & _) _|g _ ->]; [|reflexivity]. destruct x as [[[f|pr] fs|f d z|]| |g]; try reflexivity. discriminate Op. Qed.
Theorem pbehaves_old t : (forall e, In e t -> promise_ev e = false) -> forall l, PBehaves t l <-> Behaves pol limit who t l.
Proof.
  induction t as [|e t IH] using rev_ind; intros Q l; [split; intros B; inversion B as [|? ? ? ? ? ? ? ? ? ? ? ? E|? ? ? ? ? ? ? ? ? ? ? ? ? E|? ? ? E|? ? ? E|? ? ? ? ? E]; try constructor; destruct (app_cons_not_nil _ _ _ (eq_sym E))|].
  pose proof (Q e ltac:(apply in_or_app; right; now left)) as Qe. specialize (IH (fun e' I => Q e' (in_or_app _ _ _ (or_introl I)))).
  split; intros B; (inversion B as [E|t0 l0 pc k c x q B0 F K U S E|t0 l0 pc k c x kept q B0 F K U S E|t0 l0 B0 E|t0 l0 B0 E|t0 l0 e0 B0 N0 E]; [destruct t; discriminate E|..];
    apply app_inj_tail in E as [-> <-]; apply IH in B0; econstructor; try eassumption); destruct S as [S0 S]; (split; [exact S0|]); destruct x as [[i y]|]; try exact S; cbn in Qe.
  - destruct S as [q S|q' fs _ -> _ _ _]; [exact S|discriminate Qe].
  - inversion S as [k0 q0 _ S1|q0 fs _ Ex]; [exact S1|rewrite Ex in Qe; discriminate Qe].
  - now constructor.
  - now constructor.
Qed.
End End_.

(** ** Flow control and SETTINGS, with the streams that are promised *)
(** The stream that this end has just promised: it may send there from now
    on, once it has said HEADERS, and WINDOW_UPDATE may come for it. *)
Definition pushed_by who (e : iev) : option nat := match who, e with Server, ISay Server _ (Some (_, Promise_ q _)) => Some q | _, _ => None end.
Fixpoint pflow_run r who (s : sender) (l : list iev) : outcome := match l with [] => Fine s
  | e :: l => match (match frame_ev e with Some f => fstep r who s f | None => Fine s end) with
              | Fine u => pflow_run r who (match pushed_by who e with Some q => opened_at u q | None => u end) l
              | o => o end end.
Definition pflow_of r who (l : list iev) : bool := match pflow_run r who fresh l with Fine _ => true | _ => false end.
(** PUSH_PROMISE may go out: a server's, with ENABLE_PUSH as the client
    has last set it (RFC 9113 §6.5.2). *)
Definition may_push who (c : ctl) : bool := match who with Server => (push (HFH2ControlSettings.peer (c_theirs c)) =? 1)%Z | Client => false end.
Lemma may_push_is who c : may_push who c = true <-> push_allowed who (HFH2ControlSettings.peer (c_theirs c)).
Proof. unfold may_push, push_allowed. destruct who; [split; [discriminate|intros [E _]; discriminate E]|]. rewrite Z.eqb_eq. tauto. Qed.
(** The first HEADERS on a reserved stream makes it count (§8.4.2). *)
Definition starts_push (w : way) (h : HFH2Envelope.header) (res : list nat) : bool := match w with Out => (HFH2Envelope.kind h =? 1)%Z && existsb (Nat.eqb (Z.to_nat (HFH2Envelope.sid h))) res | In_ => false end.
Definition entered (c : ctl) i : ctl := Ctl (c_theirs c) (c_mine c) (c_began c) (c_heard c) (c_owed c) ((i, (false, true)) :: c_live c).
Definition pcstep who seen res (c : ctl) (e : iev) (f : way * HFH2Envelope.header * bytes) : option ctl :=
  let '(w, h, _) := f in
  if opens_promise e && negb (may_push who c) then None
  else if starts_push w h res then if room (c_theirs c) (len (c_live c)) then cstep who seen (entered c (Z.to_nat (HFH2Envelope.sid h))) f else None
  else cstep who seen c f.
Fixpoint pctl_run who (seen res : list nat) (c : ctl) (l : list iev) : option ctl := match l with [] => Some c
  | e :: l => let res' := match pushed_by who e with Some q => q :: res | None => res end in
    match frame_ev e with
    | None => pctl_run who seen res' c l
    | Some f => match pcstep who seen res c e f with
      | Some d => let '(w, h, _) := f in pctl_run who (if opener who w h then Z.to_nat (HFH2Envelope.sid h) :: seen else seen)
                    (if starts_push w h res then filter (fun j => negb (Nat.eqb j (Z.to_nat (HFH2Envelope.sid h)))) res' else res') d l
      | None => None end end end.
Definition pctl_of who (l : list iev) : bool := match pctl_run who [] [] ctl0 l with Some _ => true | None => false end.

Lemma pushed_none who e : promise_ev e = false -> pushed_by who e = None.
Proof. destruct who; [reflexivity|]. destruct e as [w tx [[i y]|]| | | | | | |]; try reflexivity; destruct w; try reflexivity. destruct y as [[[f|pr] fs|f d z|]| |g]; try reflexivity. discriminate. Qed.
Theorem pflow_old r who l : (forall e, In e l -> promise_ev e = false) -> forall s, pflow_run r who s l = frun r who s (FSH2Local.frames l).
Proof.
  induction l as [|e l IH]; intros Q s; [reflexivity|]. specialize (IH (fun e' I => Q e' (or_intror I))). cbn [pflow_run FSH2Local.frames flat_map]. rewrite (pushed_none _ _ (Q e (or_introl eq_refl))).
  destruct (frame_ev e) as [f|]; cbn [app frun]; [destruct (fstep r who s f); auto|apply IH].
Qed.
Theorem pctl_old who l : Pushless l -> forall seen c, pctl_run who seen [] c l = crun who seen c (FSH2Local.frames l).
Proof.
  induction l as [|e l IH]; intros Q seen c; [reflexivity|]. specialize (IH (fun e' I => Q e' (or_intror I))). destruct (Q e (or_introl eq_refl)) as [Q1 Q2].
  cbn [pctl_run FSH2Local.frames flat_map]. rewrite (pushed_none _ _ Q1). destruct (frame_ev e) as [[[w h] pl]|]; cbn [app crun fst snd]; [|apply IH].
  assert (St : starts_push w h [] = false) by (destruct w; cbn; [apply andb_false_r|reflexivity]). unfold pcstep. rewrite Q2, St. cbn [andb]. destruct (cstep who seen c (w, h, pl)); [apply IH|reflexivity].
Qed.

(** ** Both ends *)
Definition PEndConf v r pol limit who (l : list iev) : Prop := (exists q, PBehaves pol limit who l q) /\ pflow_of r who l = true /\ pctl_of who l = true /\ level_of v l = true.
Definition PConf (v : endpoint -> level) (r : endpoint -> reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> Z) (t : list iev) : Prop :=
  (exists s, IRun t s) /\ forall who, PEndConf (v who) (r who) (pol who) (limit who) who (ownt who t).
Lemma pushless_own who t : Pushless t -> Pushless (ownt who t).
Proof. intros Q e I. apply filter_In in I as [I _]. exact (Q e I). Qed.
Theorem pconf_old v r pol limit t : Pushless t -> (PConf v r pol limit t <-> Conf v r pol limit t).
Proof.
  intros Q. unfold PConf, Conf, PEndConf, EndConf. split; intros (R & C); (split; [exact R|]); intros who; destruct (C who) as ((q & B) & F & D & L); pose proof (pushless_own who t Q) as Qo;
    assert (Q1 : forall e, In e (ownt who t) -> promise_ev e = false) by (intros e I; exact (proj1 (Qo e I))); (split; [exists q; now apply (pbehaves_old _ _ _ _ Q1)|]); unfold pflow_of, pctl_of, flow_of, ctl_of in *; rewrite (pflow_old _ _ _ Q1), (pctl_old _ _ Qo) in *; auto.
Qed.
(** The old domain has no promise whose field block is complete. *)
Theorem conf_no_promise v r pol limit t : Conf v r pol limit t -> forall e, In e t -> promise_ev e = false.
Proof.
  intros C. pose proof (conf_consistent _ _ _ _ _ C) as Co. destruct (conf_normal _ _ _ _ _ C) as (s & L & _ & B).
  assert (Sy : forall w txt x, In (ISay w txt x) t -> promises x = false).
  { intros w txt x I. apply in_split in I as (a & b & ->). pose proof (B w) as Bw. change (ISay w txt x :: b) with ([ISay w txt x] ++ b) in Bw. rewrite app_assoc in Bw. apply TRTurn2.behaves_front in Bw as (l1 & Bw). apply behaves_last in Bw as (l0 & _ & D).
    cbn [Did] in D. rewrite is_end_same in D. destruct D as (pc & k & c & q & _ & _ & _ & _ & [_ Sp] & _). destruct x as [[i y]|]; [exact (speaks_old _ _ _ _ _ Sp)|reflexivity]. }
  intros e I. destruct e as [w txt x|w m|w m|w txt x kp|w y|w|w b|w]; try reflexivity; [exact (Sy _ _ _ I)|]. cbn [promise_ev].
  assert (J : In (txt, x) (iread w t)) by (apply in_flat_map; exists (IRead w txt x kp); split; [exact I|]; rewrite is_end_same; now left).
  rewrite (Co w) in J. assert (K : In (txt, x) (isaid (other w) t)) by (rewrite <- (firstn_skipn (len (iread w t))); apply in_or_app; now left).
  apply in_flat_map in K as (e & K & H). destruct e as [w' tx y|w' m|w' m|w' tx y b|w' y|w'|w' b|w']; try destruct H. destruct (is_end w' (other w)); [|destruct H]. destruct H as [H|[]]. injection H as -> ->. exact (Sy _ _ _ K).
Qed.

(** *** Beginnings *)
Lemma pflow_app r who a b : forall s, pflow_run r who s (a ++ b) = match pflow_run r who s a with Fine u => pflow_run r who u b | o => o end.
Proof. induction a as [|e a IH]; intros s; [reflexivity|]. cbn [app pflow_run]. destruct (match frame_ev e with Some f => fstep r who s f | None => Fine s end); auto. Qed.
Lemma pctl_app who a b : forall seen res c d, pctl_run who seen res c (a ++ b) = Some d -> exists d0, pctl_run who seen res c a = Some d0.
Proof.
  induction a as [|e a IH]; intros seen res c d E; [cbn; eauto|]. cbn [app pctl_run] in *. destruct (frame_ev e) as [[[w h] pl]|]; [|exact (IH _ _ _ _ E)]. destruct (pcstep who seen res c e (w, h, pl)) as [c1|]; [exact (IH _ _ _ _ E)|discriminate E].
Qed.
Theorem pconf_front v r pol limit t t' : PConf v r pol limit (t ++ t') -> PConf v r pol limit t.
Proof.
  intros ((s & R) & C). split; [exact (irun_prefix _ _ _ R)|]. intros who. destruct (C who) as ((q & B) & F & D & L). rewrite FSH2Local.own_app in B, F, D, L. split; [exact (pbehaves_front _ _ _ _ _ _ B)|].
  split; [|split; [|exact (level_front _ _ _ L)]].
  - unfold pflow_of in *. rewrite pflow_app in F. destruct (pflow_run (r who) who fresh (ownt who t)); auto.
  - unfold pctl_of in *. destruct (pctl_run who [] [] ctl0 (ownt who t ++ ownt who t')) as [d|] eqn:E; [|discriminate D]. apply pctl_app in E as (d0 & ->). reflexivity.
Qed.
Theorem pconf_behaves v r pol limit t : PConf v r pol limit t -> forall who, exists l, PBehaves (pol who) (limit who) who t l.
Proof. intros (_ & C) who. destruct (C who) as ((q & B) & _). exists q. now apply pbehaves_own. Qed.
Theorem pconf_consistent v r pol limit t : PConf v r pol limit t -> forall who, Consistent who t.
Proof.
  intros C who. destruct (pconf_behaves _ _ _ _ _ C who) as (l & B), (pconf_behaves _ _ _ _ _ C (other who)) as (l' & B'). destruct C as ((s & R) & _).
  exact (consistent _ _ _ R (proj1 (pbehaves_conforms _ _ _ _ _ B')) (proj2 (pbehaves_conforms _ _ _ _ _ B))).
Qed.

(** ** What the protocol gives of a promise *)
Lemma moves_state who d b i x t : Moves who d b i x t -> view b i <> Closed /\ t <> Idle.
Proof.
  intros (op & Op & A & _). destruct x as [[[f|pr] fs|f dd z|]| |g]; cbn in Op; try discriminate Op; injection Op as <-; destruct (view b i), d; cbn in A; try discriminate A; destruct who; cbn in A; try discriminate A; injection A as <-;
    try (destruct f); split; discriminate.
Qed.
Lemma write_far b i t j : t <> Idle -> view b j <> Idle -> view (write b i t) j <> Idle.
Proof. intros T N. destruct (Nat.eq_dec j i) as [->|Ne]; [now rewrite write_here|]. destruct (TRTurn2.view_other b i t j Ne) as [->| ->]; [exact N|discriminate]. Qed.
Lemma write_near b i t j : view (write b i t) j = Idle -> j <> i -> view b j = Idle.
Proof. intros E N. destruct (TRTurn2.view_other b i t j N) as [Q|Q]; rewrite Q in E; [exact E|discriminate E]. Qed.

(** *** Of the server alone *)
Section Server_.
Variables (pol : HFHpack.policy) (limit : Z).
Local Abbreviation PB := (PBehaves pol limit Server).
(** Where the server may say something, it has read the request or has
    said the promise. *)
Definition Stands_on (t : list iev) (i : nat) (st : state) : Prop := Read_on t i st \/ Promised i t.
Lemma stands_other t e j st st' : Stands_on t j st -> TRFreeTwo.own j (took2 (t ++ [e]) true) = TRFreeTwo.own j (took2 t true) -> st' = st \/ st' = Closed -> Stands_on (t ++ [e]) j st'.
Proof. intros [H|H] O S; [left; exact (turn_other _ _ _ _ _ H O S)|right; now apply promised_more]. Qed.
Theorem pbehaves_reads t l : PB t l -> forall i, Stands_on t i (view (p_book (l_peer l)) i).
Proof.
  assert (Quiet : forall t e, iread Server [e] = [] -> forall j, TRFreeTwo.own j (took2 (t ++ [e]) true) = TRFreeTwo.own j (took2 t true)) by (intros; now apply quiet_own).
  induction 1 as [|t l pc k c x q B IH F Sz U Sp|t l pc k c x kept q B IH F Sz U Le|t l B IH|t l B IH|t l e B IH N]; intros j.
  - left. left. split; reflexivity.
  - assert (O : TRFreeTwo.own j (took2 (t ++ [ISay Server (pc_text pc) x]) true) = TRFreeTwo.own j (took2 t true)) by (apply Quiet; reflexivity). cbn [l_peer]. destruct Sp as [_ Sp]. destruct x as [[i y]|]; [|subst q; exact (stands_other _ _ _ _ _ (IH j) O (or_introl eq_refl))].
    destruct Sp as [q [st (op & Op & A & _) _|g _ _]|q fs _ -> _ _ _]; [|exact (stands_other _ _ _ _ _ (IH j) O (or_introl eq_refl))|].
    + cbn [moved p_book]. destruct (Nat.eq_dec j i) as [->|N]; [|exact (stands_other _ _ _ _ _ (IH j) O (TRTurn2.view_other _ _ _ _ N))].
      destruct (TRTurn2.say_open _ _ _ _ Op A) as [N1 N2]. destruct (IH i) as [[[E _]|[E|H]]|H]; [now destruct N1|now destruct N2|left; right; right; now apply had_more|right; now apply promised_more].
    + cbn [moved p_book]. destruct (Nat.eq_dec j q) as [->|N]; [|exact (stands_other _ _ _ _ _ (IH j) O (TRTurn2.view_other _ _ _ _ N))]. right. exists i, (pc_text pc), fs. apply in_or_app. right. now left.
  - cbn [l_peer]. destruct Le as [_ Le]. pose proof (framed_some _ _ F) as Ne.
    assert (Off_ : (forall a z kd, ~ In (a, z, j, kd) (frames_of (len (octets (iread Server t))) [(pc_text pc, x)])) -> TRFreeTwo.own j (took2 (t ++ [IRead Server (pc_text pc) x kept]) true) = TRFreeTwo.own j (took2 t true)).
    { intros H. rewrite took_snoc, TRFreeTwo.own_app. change (iread Server [IRead Server (pc_text pc) x kept]) with [(pc_text pc, x)]. rewrite (own_not _ _ H). apply app_nil_r. }
    destruct x as [[i y]|].
    2: { destruct Le as [-> _]. refine (stands_other _ _ _ _ _ (IH j) (Off_ _) (or_introl eq_refl)). intros a z kd I. cbn in I. destruct (pc_text pc); exact I. }
    assert (Els : j <> i -> forall a z kd, ~ In (a, z, j, kd) (frames_of (len (octets (iread Server t))) [(pc_text pc, Some (i, y))])).
    { intros N a z kd I. cbn [frames_of] in I. destruct (pc_text pc) as [|b bs]; [exact I|]. destruct (kind_of (Some (i, y))) as [[i' k']|] eqn:K; [|exact I]. destruct I as [I|[]]. injection I as _ _ E _. subst i'. apply N.
      cbn in K. destruct y as [[[? | ?] ?|? ? ?|]| |]; try discriminate K; now injection K. }
    destruct Le as [kept q _ [st (op & Op & A & _)|Cl _|g E Ey _]|q fs Bad _ _ _ _]; [| | |discriminate Bad].
    + cbn [moved p_book]. destruct (Nat.eq_dec j i) as [->|N]; [|exact (stands_other _ _ _ _ _ (IH j) (Off_ (Els N)) (TRTurn2.view_other _ _ _ _ N))]. rewrite write_here.
      destruct (IH i) as [[[E Z]|[E|H]]|H]; [| |left; right; right; now apply had_more|right; now apply promised_more].
      * left. right. right. rewrite E in A. unfold had2. rewrite took_snoc, TRFreeTwo.own_app, Z. cbn [app]. match goal with |- context [IRead Server _ _ ?kp] => change (iread Server [IRead Server (pc_text pc) (Some (i, y)) kp]) with [(pc_text pc, Some (i, y))] end. cbn [frames_of].
        destruct (pc_text pc) as [|b bs]; [now destruct Ne|]. destruct y as [[[f|pr] fs|f d z0|]| |g]; cbn in Op; try discriminate Op; injection Op as <-; cbn in A; try discriminate A.
        cbn [kind_of]. unfold TRFreeTwo.own. cbn [flat_map]. rewrite Nat.eqb_refl. cbn. destruct f; discriminate.
      * exfalso. rewrite E in A. destruct y as [[[f|pr] fs|f d z0|]| |g]; cbn in Op; try discriminate Op; injection Op as <-; cbn in A; discriminate A.
    + destruct (Nat.eq_dec j i) as [->|N]; [left; right; now left|exact (stands_other _ _ _ _ _ (IH j) (Off_ (Els N)) (or_introl eq_refl))].
    + refine (stands_other _ _ _ _ _ (IH j) (Off_ _) (or_introl eq_refl)). intros a z kd I. subst y. cbn in I. destruct (pc_text pc); exact I.
  - refine (stands_other _ _ _ _ _ (IH j) (Quiet _ _ _ _) (or_introl eq_refl)). reflexivity.
  - refine (stands_other _ _ _ _ _ (IH j) (Quiet _ _ _ _) (or_introl eq_refl)). reflexivity.
  - refine (stands_other _ _ _ _ _ (IH j) (Quiet _ _ _ _) (or_introl eq_refl)). destruct e as [| | |w tx x kp| | | |]; try reflexivity. cbn in N |- *. now rewrite N.
Qed.
Lemma pbehaves_at a e b l : PB (a ++ e :: b) l -> exists l0 l1, PB a l0 /\ PDid Server e l0 l1.
Proof. intros B. change (e :: b) with ([e] ++ b) in B. rewrite app_assoc in B. apply pbehaves_front in B as (l1 & B). apply pbehaves_last in B as (l0 & B & D). eauto. Qed.
Theorem said_stands a txt x b l i kd : PB (a ++ ISay Server txt x :: b) l -> kind_of x = Some (i, kd) -> had2 a i <> [] \/ Promised i a.
Proof.
  intros B K. apply pbehaves_at in B as (l0 & l1 & B & D). cbn [PDid] in D. rewrite is_end_same in D. destruct D as (c & q & [_ Sp] & _).
  assert (Kx : exists y op, x = Some (i, y) /\ op_of y = Some op) by (destruct x as [[i' [[[f|pr] fs|f d z|]| |g]]|]; cbn in K; try discriminate K; injection K as <- _; eexists _, _; split; reflexivity). destruct Kx as (y & op & -> & Op).
  destruct Sp as [q [st (op' & Op' & A & _) _|g _ E]|q' fs _ -> _ _ _]; [|subst y; discriminate Op|discriminate Op].
  destruct (TRTurn2.say_open _ _ _ _ Op' A) as [N1 N2]. destruct (pbehaves_reads _ _ B i) as [[[E _]|[E|Q]]|Q]; [now destruct N1|now destruct N2|now left|now right].
Qed.
Lemma promised_even t l q : PB t l -> Promised q t -> owner q = Server.
Proof.
  intros B (i & txt & fs & I). apply in_split in I as (a & b & ->). apply pbehaves_at in B as (l0 & l1 & _ & D). cbn [PDid] in D. rewrite is_end_same in D. destruct D as (c & p & [_ Sp] & _).
  destruct Sp as [p Sp|q' fs' _ E _ _ (A & _ & Al)]; [pose proof (speaks_old _ _ _ _ _ Sp) as X; discriminate X|]. injection E as <- _.
  assert (V : view (p_book (l_peer l0)) q = Idle) by (destruct (view (p_book (l_peer l0)) q); try discriminate A; reflexivity). rewrite V in Al. exact (proj2 (proj1 (Al eq_refl))).
Qed.
Lemma promise_rises t l : PB t l -> forall q, Promised q t -> view (p_book (l_peer l)) q <> Idle.
Proof.
  assert (Old : forall t e q, Promised q (t ++ [e]) -> (forall i txt fs, e <> ISay Server txt (Some (i, Promise_ q fs))) -> Promised q t).
  { intros t0 e q (i & txt & fs & I) N. apply in_app_or in I as [I|[I|[]]]; [now exists i, txt, fs|destruct (N _ _ _ I)]. }
  induction 1 as [|t l pc k c x q B IH F Sz U Sp|t l pc k c x kept q B IH F Sz U Le|t l B IH|t l B IH|t l e B IH N]; intros j P.
  - destruct P as (i & txt & fs & []).
  - cbn [l_peer]. destruct Sp as [_ Sp]. destruct x as [[i y]|]; [|subst q; exact (IH _ (Old _ _ _ P ltac:(discriminate)))].
    destruct Sp as [q Sp|q fs _ -> _ _ _].
    + pose proof (speaks_old _ _ _ _ _ Sp) as X. assert (P' : Promised j t) by (apply (Old _ _ _ P); intros i' txt fs [= _ _ ->]; discriminate X).
      destruct Sp as [st M _|g _ _]; [|exact (IH _ P')]. cbn [moved p_book]. exact (write_far _ _ _ _ (proj2 (moves_state _ _ _ _ _ _ M)) (IH _ P')).
    + cbn [moved p_book]. destruct (Nat.eq_dec j q) as [->|N]; [rewrite write_here; discriminate|]. apply write_far; [discriminate|]. apply IH. apply (Old _ _ _ P). intros i' txt fs' [= _ _ E _]. now destruct N.
  - assert (P' : Promised j t) by (apply (Old _ _ _ P); discriminate). cbn [l_peer]. destruct Le as [_ Le]. destruct x as [[i y]|]; [|destruct Le as [-> _]; exact (IH _ P')].
    destruct Le as [kept q _ [st M|_ _|g _ _ _]|q fs Bad _ _ _ _]; [|exact (IH _ P')|exact (IH _ P')|discriminate Bad]. cbn [moved p_book]. exact (write_far _ _ _ _ (proj2 (moves_state _ _ _ _ _ _ M)) (IH _ P')).
  - apply (IH j). apply (Old _ _ _ P). discriminate.
  - apply (IH j). apply (Old _ _ _ P). discriminate.
  - apply (IH j). apply (Old _ _ _ P). intros i txt fs ->. discriminate N.
Qed.
Theorem promise_new a txt i q fs b l : PB (a ++ ISay Server txt (Some (i, Promise_ q fs)) :: b) l -> ~ Promised q a /\ Nat.Odd i /\ (had2 a i <> [] \/ Promised i a).
Proof.
  intros B. apply pbehaves_at in B as (l0 & l1 & B & D). cbn [PDid] in D. rewrite is_end_same in D. destruct D as (c & p & [_ Sp] & _).
  destruct Sp as [p Sp|q' fs' _ E Od Pa (A & _)]; [pose proof (speaks_old _ _ _ _ _ Sp) as X; discriminate X|]. injection E as <- _. split; [|split; [exact Od|]].
  - intros P. apply (promise_rises _ _ B _ P). destruct (view (p_book (l_peer l0)) q); try discriminate A; reflexivity.
  - destruct (pbehaves_reads _ _ B i) as [[[E _]|[E|Q]]|Q]; [rewrite E in Pa; destruct Pa; discriminate|rewrite E in Pa; destruct Pa; discriminate|now left|now right].
Qed.
End Server_.

(** *** Of the client alone: nothing of a request on a stream of the server *)
Definition mute (st : state) : bool := match st with Idle | ReservedRemote | HalfLocal | Closed => true | _ => false end.
Lemma mute_write b i t j : mute t = true -> mute (view b j) = true -> mute (view (write b i t) j) = true.
Proof. intros T M. destruct (Nat.eq_dec j i) as [->|N]; [now rewrite write_here|]. destruct (TRTurn2.view_other b i t j N) as [->| ->]; [exact M|reflexivity]. Qed.
Lemma mute_moves who d b i x t : who = Client -> Moves who d b i x t -> owner i = Server -> mute (view b i) = true -> mute t = true /\ (d = Local -> x = Rst).
Proof.
  intros -> (op & Op & A & (_ & Al)) O M. destruct x as [[[f|pr] fs|f dd z|]| |g]; cbn in Op; try discriminate Op; injection Op as <-; destruct (view b i) eqn:V; try discriminate M; destruct d; cbn in A; try discriminate A; injection A as <-;
    try (destruct (Al ltac:(destruct f; reflexivity)) as [[_ W] _]; cbn in W; congruence); try (destruct f); (split; [reflexivity|intros D; first [discriminate D|reflexivity]]).
Qed.
Lemma client_mute pol limit t l : PBehaves pol limit Client t l -> forall i, owner i = Server -> mute (view (p_book (l_peer l)) i) = true /\ forall txt x im f, In (ISay Client txt x) t -> kind_of x <> Some (i, KMsg im f).
Proof.
  assert (Old : forall t e i, (forall txt x im f, In (ISay Client txt x) t -> kind_of x <> Some (i, KMsg im f)) -> (forall txt x im f, e = ISay Client txt x -> kind_of x <> Some (i, KMsg im f)) -> forall txt x im f, In (ISay Client txt x) (t ++ [e]) -> kind_of x <> Some (i, KMsg im f)).
  { intros t0 e i H N txt x im f I. apply in_app_or in I as [I|[I|[]]]; eauto. }
  induction 1 as [|t l pc k c x q B IH F Sz U Sp|t l pc k c x kept q B IH F Sz U Le|t l B IH|t l B IH|t l e B IH N]; intros j O; try destruct (IH j O) as [M Q].
  - split; [reflexivity|intros txt x im f []].
  - cbn [l_peer]. destruct Sp as [_ Sp]. destruct x as [[i y]|]; [|subst q; split; [exact M|apply Old; [exact Q|intros txt x im f [= _ <-]; discriminate]]].
    destruct Sp as [q [st Mo _|g _ ->]|q fs Bad _ _ _ _]; [| |discriminate Bad].
    + cbn [moved p_book]. destruct (Nat.eq_dec j i) as [->|N].
      * destruct (mute_moves _ _ _ _ _ _ eq_refl Mo O M) as [Mt R]. split; [now rewrite write_here|]. apply Old; [exact Q|]. intros txt x im f [= _ <-]. rewrite (R eq_refl). discriminate.
      * split; [destruct (TRTurn2.view_other (p_book (l_peer l)) i st j N) as [->| ->]; [exact M|reflexivity]|]. apply Old; [exact Q|]. intros txt x im f [= _ <-] K.
        destruct y as [[[? | ?] ?|? ? ?|]| |]; cbn in K; try discriminate K; injection K as K _; now destruct N.
    + split; [exact M|]. apply Old; [exact Q|]. intros txt x im f [= _ <-]. discriminate.
  - cbn [l_peer]. assert (Q' : forall txt x0 im f, In (ISay Client txt x0) (t ++ [IRead Client (pc_text pc) x kept]) -> kind_of x0 <> Some (j, KMsg im f)) by (apply Old; [exact Q|discriminate]).
    destruct Le as [_ Le]. destruct x as [[i y]|]; [|destruct Le as [-> _]; auto]. destruct Le as [kept q _ [st Mo|_ _|g _ _ _]|q fs _ _ _ _ (A & _)]; [|auto|auto|].
    + split; [|exact Q']. cbn [moved p_book]. destruct (Nat.eq_dec j i) as [->|N]; [rewrite write_here; exact (proj1 (mute_moves _ _ _ _ _ _ eq_refl Mo O M))|]. destruct (TRTurn2.view_other (p_book (l_peer l)) i st j N) as [->| ->]; [exact M|reflexivity].
    + split; [|exact Q']. cbn [moved p_book]. now apply mute_write.
  - split; [exact M|]. apply Old; [exact Q|discriminate].
  - split; [exact M|]. apply Old; [exact Q|discriminate].
  - split; [exact M|]. apply Old; [exact Q|]. intros txt x im f ->. discriminate N.
Qed.

(** *** On the connection *)
Section Conn.
Variables (v : endpoint -> level) (r : endpoint -> reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> Z).
Theorem said_standing a txt x b i kd : PConf v r pol limit (a ++ ISay Server txt x :: b) -> kind_of x = Some (i, kd) -> had2 a i <> [] \/ Promised i a.
Proof. intros C. destruct (pconf_behaves _ _ _ _ _ C Server) as (l & B). exact (said_stands _ _ _ _ _ _ _ _ _ B). Qed.
Theorem promise_once a txt i q fs b : PConf v r pol limit (a ++ ISay Server txt (Some (i, Promise_ q fs)) :: b) -> ~ Promised q a.
Proof. intros C. destruct (pconf_behaves _ _ _ _ _ C Server) as (l & B). exact (proj1 (promise_new _ _ _ _ _ _ _ _ _ B)). Qed.
(** The explicit request that a promise goes with (RFC 9113 §8.4.1). *)
Theorem promise_parent a txt i q fs b : PConf v r pol limit (a ++ ISay Server txt (Some (i, Promise_ q fs)) :: b) -> Nat.Odd i /\ had2 a i <> [] /\ i <> q.
Proof.
  intros C. destruct (pconf_behaves _ _ _ _ _ C Server) as (l & B). destruct (promise_new _ _ _ _ _ _ _ _ _ B) as (_ & O & [H|H]); (split; [exact O|]).
  - split; [exact H|]. intros ->. assert (P : Promised q (a ++ ISay Server txt (Some (q, Promise_ q fs)) :: b)) by (exists q, txt, fs; apply in_or_app; right; now left).
    pose proof (promised_even _ _ _ _ _ B P) as E. unfold owner in E. apply Nat.odd_spec in O. rewrite O in E. discriminate E.
  - exfalso. apply (promised_more _ _ (ISay Server txt (Some (i, Promise_ q fs)) :: b)) in H. pose proof (promised_even _ _ _ _ _ B H) as E. unfold owner in E. apply Nat.odd_spec in O. rewrite O in E. discriminate E.
Qed.
Lemma no_ask t q : PConf v r pol limit t -> owner q = Server -> ~ Begun2 q t.
Proof.
  intros C O (m & I). destruct (pconf_behaves _ _ _ _ _ C Client) as (l & B). destruct (client_mute _ _ _ _ B q O) as [_ N].
  assert (F : Fits m) by (rewrite <- sent_is in I; exact (sent_fits (wrote2 t) (fun up => frames_rows _ 0 0 (le_n 0)) _ _ _ I)). destruct (fits_start _ F) as (z & Z & _). destruct (mess_kind _ _ _ I _ _ Z) as (im & f & K). apply own_in in K. apply frame_there in K as (l1 & txt & x & l2 & E & K & _ & _).
  apply said_at in E as (c1 & c2 & E & _). refine (N txt x im f _ K). rewrite E. apply in_or_app. right. now left.
Qed.
Theorem promise_apart t q : PConf v r pol limit t -> Promised q t -> ~ Begun2 q t /\ had2 t q = [].
Proof.
  intros C P. destruct (pconf_behaves _ _ _ _ _ C Server) as (l & B). pose proof (no_ask _ _ C (promised_even _ _ _ _ _ B P)) as N. split; [exact N|].
  destruct (had2 t q) as [|m h] eqn:E; [reflexivity|]. destruct N. pose proof (pconf_consistent _ _ _ _ _ C Server) as Co. pose proof C as ((s & R) & _).
  refine (had_begun t [] s q _ _ _); rewrite ?app_nil_r; [exact R|exact Co|now rewrite E].
Qed.
(** What the client was told, the server has said. *)
Lemma read_in who t txt x kp : In (IRead who txt x kp) t -> Consistent who t -> exists txt', In (ISay (other who) txt' x) t.
Proof.
  intros I C. assert (J : In (txt, x) (iread who t)) by (apply in_flat_map; exists (IRead who txt x kp); split; [exact I|]; rewrite is_end_same; now left).
  unfold Consistent in C. rewrite C in J. assert (K : In (txt, x) (isaid (other who) t)) by (rewrite <- (firstn_skipn (len (iread who t))); apply in_or_app; now left).
  apply in_flat_map in K as (e & K & H). destruct e as [w tx y|w m|w m|w tx y b|w y|w|w b|w]; try destruct H. destruct (is_end w (other who)) eqn:W; [|destruct H]. destruct H as [H|[]]. injection H as -> ->. apply is_end_eq in W as ->. eauto.
Qed.
Theorem told_promised t q : PConf v r pol limit t -> Told q t -> Promised q t.
Proof. intros C (i & txt & fs & kp & I). destruct (read_in _ _ _ _ _ I (pconf_consistent _ _ _ _ _ C Client)) as (txt' & J). now exists i, txt', fs. Qed.
End Conn.
