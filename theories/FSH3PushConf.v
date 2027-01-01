(** * FS-VI-B, FS107, FS109 and FS110 (file FSH3PushConf): HTTP/3
      connections with pushes that conform

    [FSH3Conf.Conf] has the connections without pushes: [no_push] and
    [unit_ok] leave out every frame and stream that is of a push.  Here
    they are let in, and everything else is asked as it was.

    What is asked of an end, of its own events only ([PushEnd]):
    - the old rules ([FSH3Local.step_ok_]) of what is left when the events
      of pushes are taken out ([strip]);
    - [push_ok], the rules of pushes, each with its place in RFC 9114:
      + a server promises on a request stream that has come, a Push ID
        within the limit that it has read (§7.2.5, §7.2.7), and after a
        GOAWAY of the client only one that it had promised already (§5.2:
        "MUST NOT ... promise new pushes on the connection after receipt of
        a GOAWAY frame");
      + a push stream is the type 1, a Push ID within the limit that is on
        no other push stream, and then frames of a message (§4.6, §6.2.2);
      + only a client sends MAX_PUSH_ID, on its control stream after
        SETTINGS, and never a lower one (§7.2.7);
      + CANCEL_PUSH is on a control stream after SETTINGS; a server sends it
        for what it has promised, a client for what it has been promised
        (§7.2.3: otherwise "a connection error of type H3_ID_ERROR");
      + what is read is held to the same;
    - [One_request]: two promises of one Push ID have the same fields
      (§4.6: "the same fields in the same order");
    - [Whole_units]: what is written and read is whole units, also on push
      streams, which [HFXH3Units.read_unit] does not read;
    - the field sections of promises and of push streams are of the one
      QPACK context of each direction.  [hat] says so: it writes a promise as
      a HEADERS frame on its request stream, and a push stream as a
      bidirectional one whose two first units are frames of a reserved
      type; then [HFXH3Plays.Out] and [In_] are asked as they are.
      RFC 9204 §4.4.1 counts a section by the stream that it is on, and that
      is kept.

    The order of a promise and its push stream ([order]).  RFC 9114 has no
    "MUST" on it.  §4.6: a server "SHOULD send PUSH_PROMISE frames prior to
    sending HEADERS or DATA frames that reference the promised responses",
    which is about the response that refers to the pushed one; and the
    client has to be ready for push streams that come before their promise.
    [PromiseFirst] asks for the promise first, [AnyOrder] does not.  That no
    "MUST" was found is not that the RFC allows the other order: §4.6 also
    has the Push ID "then included with the push stream that ultimately
    fulfills those promises".  Which of the two is the RFC's is left open
    (F-H3-5), and what is proved here is proved of both.

    - [push_front]: every beginning conforms;
    - [units_alike]: in every execution the client reads the units that the
      server wrote, promises and push streams too, and the server those of
      the client;
    - [sections_alike]: what is decoded, of a message, a promise or a push
      stream, is what its writer meant, in whatever order the streams have
      come and with a dynamic table;
    - [one_stream]: a Push ID is on one push stream; [told_same_]: and two
      promises of it that were decoded, on any request streams, have the
      same fields, which are those of the server;
    - [told_promised]: a promise that was read was written;
      [first_promised]: under [PromiseFirst], so was that of every push
      stream that has its Push ID;
    - [frame_after_id]: no frame of a push stream is before its Push ID;
      [promise_rules]: and a promise is within the limit, on a request
      stream that has come, and not a new one after a GOAWAY;

    - [conf_push], [push_conf]: with no push stream and no frame of a push,
      a connection conforms here exactly if it does in [FSH3Conf.Conf].

    No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia ZifyNat.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3ControlSettings HFH3Transport HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFQpackWire HFQpackAudit HFXH3Free HFXH3Units HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap HFXH3Static HFXConform HFXBudget HFXH3End HFXBackH3 HXMade3 TRConn3 FSH3Local FSH3Conf FSH3Stage RefH3Wire FSH3Push.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Two ends that play their parts, on units that agree
    [HFXH3Joint.consistent_independent] is of an execution of the transport.
    After the renaming of [hat] there is none at hand, and what it takes
    from it is only that units are read as they were written. *)
Definition loud (w : side) (e : xev) : bool := negb (quiet w e).
Definition louds (w : side) (t : list xev) : list xev := filter (loud w) t.
Lemma loud_cases w e : loud w e = true \/ quiet w e = true.
Proof. unfold loud. destruct (quiet w e); auto. Qed.
Lemma louds_heard w i t : heard w i (louds w t) = heard w i t.
Proof. induction t as [|e t IH]; [reflexivity|]. unfold louds in *. cbn [filter]. change (e :: t) with ([e] ++ t). rewrite heard_app, <- IH. unfold loud at 1. destruct (quiet w e) eqn:B; cbn [negb]; [now rewrite (heard_quiet _ _ _ B)|exact (heard_app w i [e] _)]. Qed.
Lemma out_louds p q m b w t : forall o, Out p q m b w (louds w t) o <-> Out p q m b w t o.
Proof.
  unfold louds. induction t as [|e t IH] using rev_ind; intros o; [reflexivity|]. rewrite filter_app. cbn [filter]. destruct (loud_cases w e) as [B|B].
  - rewrite B. split; intros H; apply out_snoc in H as (o0 & H & S); apply IH in H; destruct S; econstructor; eassumption.
  - unfold loud at 2. rewrite B. cbn [negb]. rewrite app_nil_r, IH. split; intros H; [exact (Ou_else _ _ _ _ _ _ _ _ H B)|]. apply out_snoc in H as (o0 & H & S). destruct S; cbn in B; rewrite ?same_side_refl in B; try discriminate B. exact H.
Qed.
Lemma in_louds p q m b w t : forall i, In_ p q m b w (louds w t) i <-> In_ p q m b w t i.
Proof.
  unfold louds. induction t as [|e t IH] using rev_ind; intros i; [reflexivity|]. rewrite filter_app. cbn [filter]. destruct (loud_cases w e) as [B|B].
  - rewrite B. split; intros H; apply in_snoc in H as (i0 & H & S); apply IH in H; destruct S; try (econstructor; eassumption).
    + change (filter (loud w) t) with (louds w t). rewrite louds_heard. econstructor; eassumption.
    + rewrite <- (louds_heard w sid t). econstructor; eassumption.
  - unfold loud at 2. rewrite B. cbn [negb]. rewrite app_nil_r, IH. split; intros H; [exact (In_else _ _ _ _ _ _ _ _ H B)|]. apply in_snoc in H as (i0 & H & S). destruct S; cbn in B; rewrite ?same_side_refl in B; try discriminate B. exact H.
Qed.
(** The same units, each of which comes as soon as it is written, and
    nothing else. *)
Definition plain_of (e : xev) : list xev := match e with XSay w i txt _ _ => [e; XArrive w i (len txt)] | XRead _ _ _ _ | XDec _ _ _ => [e] | _ => [] end.
Definition smooth (t : list xev) : list xev := flat_map plain_of t.
Lemma smooth_app a b : smooth (a ++ b) = smooth a ++ smooth b. Proof. apply flat_map_app. Qed.
Lemma smooth_louds w t : louds w (smooth t) = louds w t.
Proof. unfold louds. induction t as [|e t IH]; [reflexivity|]. change (smooth (e :: t)) with (plain_of e ++ smooth t). rewrite filter_app, IH. cbn [filter]. destruct e; try reflexivity; cbn [plain_of filter]; unfold loud; cbn [quiet negb]; match goal with |- context [same_side ?a ?b] => destruct (same_side a b) end; reflexivity. Qed.
Lemma smooth_sayings w i t : sayings w i (smooth t) = sayings w i t.
Proof. induction t as [|e t IH]; [reflexivity|]. change (smooth (e :: t)) with (plain_of e ++ smooth t). unfold sayings in *. rewrite flat_map_app, IH. destruct e; cbn; rewrite ?app_nil_r; reflexivity. Qed.
Lemma smooth_said w i t : said w i (smooth t) = said w i t. Proof. now rewrite !said_sayings, smooth_sayings. Qed.
Lemma smooth_heard w i t : heard w i (smooth t) = heard w i t. Proof. now rewrite <- louds_heard, smooth_louds, louds_heard. Qed.
Lemma smooth_in w i txt u t : In (XRead w i txt u) (smooth t) <-> In (XRead w i txt u) t.
Proof. rewrite <- !heard_in, smooth_heard. reflexivity. Qed.
Definition Alike_ (t : list xev) : Prop := forall a b, t = a ++ b -> forall w i, heard (opposite w) i a = firstn (len (heard (opposite w) i a)) (said w i a).
Lemma smooth_run t : Alike_ t -> (forall w i x, In x (said w i t) -> fst x <> []) ->
  exists s, XRun (smooth t) s /\ (forall w, x_live s w = true) /\ (forall w i, x_fin s w i = false /\ x_reset s w i = false /\ x_stop s w i = false /\ x_come s w i = len (x_txt s w i)).
Proof.
  induction t as [|e t IH] using rev_ind; intros A F; [exists ist0; split; [constructor|]; split; [reflexivity|]; intros; repeat split|].
  destruct IH as (s & R & L & Z). { intros a b E. apply (A a (b ++ [e])). now rewrite E, app_assoc. } { intros w i x I. apply (F w i). rewrite said_app. apply in_or_app. now left. }
  assert (K : exists s, XRun (smooth t) s /\ (forall w, x_live s w = true) /\ (forall w i, x_fin s w i = false /\ x_reset s w i = false /\ x_stop s w i = false /\ x_come s w i = len (x_txt s w i))) by eauto.
  rewrite smooth_app. destruct e as [w i txt u fs|w i m|w i txt u|w op j|w i|w i|w i|w y|w]; cbn [smooth flat_map plain_of app]; rewrite ?app_nil_r; try exact K.
  - destruct (Z w i) as (Z1 & Z2 & Z3 & Z4). change [XSay w i txt u fs; XArrive w i (len txt)] with ([XSay w i txt u fs] ++ [XArrive w i (len txt)]). rewrite app_assoc.
    assert (N : 0 < len txt). { destruct txt as [|y txt]; [|cbn; lia]. exfalso. apply (F w i ([], u)); [|reflexivity]. rewrite said_app, said_one, same_side_refl, Nat.eqb_refl. apply in_or_app. right. now left. }
    eexists. split; [eapply XR_step; [eapply XR_step; [exact R|exact (XS_say _ _ _ _ _ fs (L w) Z1 Z2)]|]|].
    + apply XS_arrive; cbn [x_reset x_come x_txt]; [exact Z2|exact N|]. rewrite at_lane_here, length_app, Z4. lia.
    + cbn [x_live x_fin x_reset x_stop x_come x_txt]. split; [exact L|]. intros w' i'. destruct (Z w' i') as (Y1 & Y2 & Y3 & Y4). repeat split; try assumption.
      destruct (lane_cases w' w i' i) as [[_ [-> ->]]|[_ Q]]; [now rewrite !at_lane_here, length_app, Z4|]. now rewrite !at_lane_there by congruence.
  - assert (Hw : opposite (opposite w) = w) by apply opposite_twice. destruct (Z (opposite w) i) as (Z1 & Z2 & Z3 & Z4). pose proof (A (t ++ [XRead w i txt u]) [] (eq_sym (app_nil_r _)) (opposite w) i) as E. rewrite Hw in E.
    rewrite heard_app, heard_one, same_side_refl, Nat.eqb_refl, said_app in E. change (said (opposite w) i [XRead w i txt u]) with (@nil (bytes * unit3)) in E. rewrite app_nil_r in E. cbn [andb] in E.
    pose proof (carried _ _ R (opposite w) i) as [C1 C2 _ _]. rewrite Hw, smooth_heard in C2. rewrite smooth_said in C1.
    assert (Q : exists z, x_txt s (opposite w) i = octets (heard w i t) ++ txt ++ z). { rewrite C1. exists (octets (skipn (len (heard w i t ++ [(txt, u)])) (said (opposite w) i t))). rewrite <- (firstn_skipn (len (heard w i t ++ [(txt, u)])) (said (opposite w) i t)) at 1. rewrite <- E, !octets_app. cbn [octets flat_map fst]. now rewrite app_nil_r, <- app_assoc. }
    destruct Q as [z Q]. eexists. split; [eapply XR_step; [exact R|]; apply XS_read; [apply L|exact Z3|rewrite Z4, Q, C2, !length_app; lia|]|].
    + rewrite C2, Q, skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app]. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O. apply app_nil_r.
    + cbn [x_live x_fin x_reset x_stop x_come x_txt]. split; [exact L|exact Z].
  - exists s. split; [eapply XR_step; [exact R|constructor; apply L]|auto].
Qed.
Lemma smooth_back t w : Alike_ t -> Consistent3 w (smooth t) -> Consistent3 w t.
Proof.
  intros A [_ C]. split; [intros sid; exact (A t [] (eq_sym (app_nil_r _)) w sid)|]. intros t1 t2 s0 fs f j ->. rewrite smooth_app in C. change (smooth (XDec (opposite w) (Deliver s0 fs f) j :: t2)) with (XDec (opposite w) (Deliver s0 fs f) j :: smooth t2) in C.
  destruct (C _ _ _ _ _ _ eq_refl) as (txt & blk & H). exists txt, blk. rewrite <- H. f_equal. rewrite <- (smooth_sayings _ _ (t1 ++ _)), smooth_app. reflexivity.
Qed.
Theorem parts_consistent t w p q m b o p2 q2 b2 i : Alike_ t -> (forall w i x, In x (said w i t) -> fst x <> []) -> Out p q m b w t o -> In_ p2 q2 m b2 (opposite w) t i ->
  SenderConforms (opposite w) t -> ReceiverConforms w t -> Final (opposite w) t -> Consistent3 w t.
Proof.
  intros A F O I (p' & q' & m' & b' & o' & O') (p'' & q'' & m'' & b'' & i'' & I'') N. destruct (smooth_run t A F) as (s & R & _).
  rewrite <- out_louds, <- smooth_louds, out_louds in O, O'. rewrite <- in_louds, <- smooth_louds, in_louds in I, I''.
  assert (C : Consistent3 w (smooth t)). 2: exact (smooth_back _ _ A C). apply (consistent_independent _ _ _ _ _ _ _ _ _ _ _ _ R O I); [do 5 eexists; exact O'|do 5 eexists; exact I''|].
  intros t1 t2 id f j txt blk E J. assert (K : exists a b, t = a ++ XDec (opposite w) (Abandon id f) j :: b /\ smooth b = t2).
    { clear -E. revert t1 E. induction t as [|e t IH]; intros t1 E; [destruct t1; discriminate E|]. change (smooth (e :: t)) with (plain_of e ++ smooth t) in E.
      assert (W : (exists x, plain_of e = [XDec (opposite w) (Abandon id f) j] /\ smooth t = t2 /\ x = tt) \/ exists t1', smooth t = t1' ++ XDec (opposite w) (Abandon id f) j :: t2).
      { destruct e; cbn [plain_of app] in E; destruct t1 as [|y t1]; try discriminate E; try (injection E as -> -> -> <-; left; exists tt; now repeat split); try (right; now (exists (y :: t1))); try (right; exists []; exact E).
        all: injection E as _ E; try (right; exists t1; exact E). destruct t1 as [|y' t1]; [discriminate E|]. injection E as _ E. right. exists t1. exact E. }
      destruct W as [(_ & W & <- & _)|(t1' & W)]; [|destruct (IH _ W) as (a & b & -> & <-); exists (e :: a), b; auto]. exists [], t. split; [|reflexivity]. destruct e; try discriminate W. cbn in W. injection W as -> -> ->. reflexivity. }
  destruct K as (a & b0 & Ea & <-). apply (proj1 (smooth_in _ _ _ _ _)) in J. exact (N _ _ _ _ _ _ _ Ea J).
Qed.
Theorem parts_static t w p1 q1 b1 o p2 q2 m2 b2 i : Alike_ t -> (forall w i x, In x (said w i t) -> fst x <> []) -> Out p1 q1 0 b1 w t o -> In_ p2 q2 m2 b2 (opposite w) t i -> Consistent3 w t.
Proof.
  intros A F O I. destruct (smooth_run t A F) as (s & R & _). rewrite <- out_louds, <- smooth_louds, out_louds in O. rewrite <- in_louds, <- smooth_louds, in_louds in I.
  exact (smooth_back _ _ A (static_consistent _ _ _ _ _ _ _ _ _ _ _ _ R O I)).
Qed.

(** ** Renaming *)
Section Lanes.
(** Which of the server's own streams are push streams.  The rules below
    hold each end to it, by the type of the stream. *)
Variable P : nat -> bool.
Definition pushes (i : nat) : bool := own_uni i && P i.
Definition hl (i : nat) : nat := if pushes i then i - 2 else if (i mod 4 =? 1) && P (i + 2) then i + 2 else i.
Local Ltac arith := PreOmega.zify; PreOmega.Z.to_euclidean_division_equations; lia.
Lemma hl_twice i : hl (hl i) = i.
Proof.
  unfold hl, pushes, own_uni. destruct (Nat.eqb_spec (i mod 4) 3) as [A|A]; cbn [andb].
  - destruct (P i) eqn:Q; cbn [andb].
    + destruct (Nat.eqb_spec ((i - 2) mod 4) 3) as [B|B]; [exfalso; arith|]. cbn [andb]. destruct (Nat.eqb_spec ((i - 2) mod 4) 1) as [C|C]; [|exfalso; arith]. assert (E : i - 2 + 2 = i) by arith. now rewrite E, Q.
    + destruct (Nat.eqb_spec (i mod 4) 1) as [B|B]; [exfalso; lia|]. cbn [andb]. rewrite (proj2 (Nat.eqb_eq _ _) A), Q. cbn [andb]. destruct (Nat.eqb_spec (i mod 4) 1); [lia|reflexivity].
  - destruct (Nat.eqb_spec (i mod 4) 1) as [B|B]; cbn [andb].
    + destruct (P (i + 2)) eqn:Q.
      * destruct (Nat.eqb_spec ((i + 2) mod 4) 3) as [C|C]; [|exfalso; arith]. rewrite Q. cbn [andb]. lia.
      * destruct (Nat.eqb_spec (i mod 4) 3); [lia|]. cbn [andb]. rewrite (proj2 (Nat.eqb_eq _ _) B), Q. reflexivity.
    + destruct (Nat.eqb_spec (i mod 4) 3); [lia|]. cbn [andb]. destruct (Nat.eqb_spec (i mod 4) 1); [lia|reflexivity].
Qed.
Lemma hl_inj i j : hl i = hl j -> i = j.
Proof. intros E. rewrite <- (hl_twice i), E. apply hl_twice. Qed.
Lemma hl_eqb i j : (hl i =? hl j) = (i =? j).
Proof. destruct (Nat.eqb_spec i j) as [->|N]; [apply Nat.eqb_refl|]. apply Nat.eqb_neq. intros E. exact (N (hl_inj _ _ E)). Qed.

Definition hfeed (f : feedback) : feedback := match f with Ack id => Ack (hl id) | Cancel id => Cancel (hl id) | Increment n => Increment n end.
Definition put_feed (f : feedback) : bytes := match f with Ack id => prefixed 128 7 (N.of_nat id) | Cancel id => prefixed 64 6 (N.of_nat id) | Increment n => prefixed 0 6 (N.of_nat n) end.
Definition same_feed (f : feedback) : bool := match f with Ack id | Cancel id => hl id =? id | Increment _ => true end.
Definition hunit (i : nat) (x : bytes * unit3) : bytes * unit3 := match snd x with
  | UType ty => if pushes i then ([x21; x00], UFrame (FUnknown 33 [])) else x
  | UFrame (FPromise q blk) => (vint 1 ++ vint62 (len blk) ++ blk, UFrame (FHeaders blk))
  | UFeed f => if same_feed f then x else (put_feed (hfeed f), UFeed (hfeed f))
  | _ => x end.
Definition hsec (s : section) : section := SectionData (hl (stream s)) (ric s) (base s) (lines s).
Definition hop (op : operation) : operation := match op with
  | Begin s => Begin (hsec s) | Deliver s fs f => Deliver (hsec s) fs (option_map hfeed f) | Abandon id f => Abandon (hl id) (option_map hfeed f) | _ => op end.
Definition he (e : xev) : xev := match e with
  | XSay w i txt u fs => let x := hunit i (txt, u) in XSay w (hl i) (fst x) (snd x) fs
  | XRead w i txt u => let x := hunit i (txt, u) in XRead w (hl i) (fst x) (snd x)
  | XArrive w i m => XArrive w (hl i) m | XDec w op j => XDec w (hop op) j
  | XFin w i => XFin w (hl i) | XReset w i => XReset w (hl i) | XStop w i => XStop w (hl i) | _ => e end.
Definition hat (t : list xev) : list xev := map he t.

(** ** The units of a push stream *)
Inductive Push_units : nat -> list (bytes * unit3) -> Prop :=
| PU_none n : Push_units n []
| PU_one n txt u l : read_unit unlimited (if n <? 2 then Untyped else Typed Requested) txt = Some (u, []) -> Push_units (S n) l -> Push_units n ((txt, u) :: l).
Definition Lane_units (i : nat) (l : list (bytes * unit3)) : Prop := if pushes i then Push_units 0 l else Units unlimited (kind0 i) l.
Definition Whole_units (w : side) (t : list xev) : Prop := forall i, Lane_units i (said w i t) /\ Lane_units i (heard w i t).

(** ** The events that are of no push *)
Definition push_unit (u : unit3) : bool := match u with UFrame f => negb (no_push f) | _ => false end.
Definition push_event (e : cev) : bool := match e with
  | CX (XSay _ i _ u _) | CX (XRead _ i _ u) => pushes i || push_unit u
  | CX (XArrive _ i _) | CX (XFin _ i) | CX (XReset _ i) | CX (XStop _ i) | CEnd _ i | CDone _ i => pushes i | _ => false end.
Definition strip (c : list cev) : list cev := filter (fun e => negb (push_event e)) c.

(** ** The rules of pushes *)
Inductive order := PromiseFirst | AnyOrder.
Definition frames_said (w : side) (t : list xev) : list frame := flat_map (fun e => match e with XSay v _ _ (UFrame f) _ => if same_side v w then [f] else [] | _ => [] end) t.
Definition frames_heard (w : side) (t : list xev) : list frame := flat_map (fun e => match e with XRead v _ _ (UFrame f) => if same_side v w then [f] else [] | _ => [] end) t.
Definition is_promise (q : nat) (f : frame) : bool := match f with FPromise q' _ => q' =? q | _ => false end.
Definition allows (q : nat) (f : frame) : bool := match f with FMaxPush m => q <=? m | _ => false end.
Definition is_bye (f : frame) : bool := match f with FGoaway _ => true | _ => false end.
Definition cancels (q : nat) (f : frame) : bool := match f with FCancel q' => q' =? q | _ => false end.
Definition at_most (m : nat) (f : frame) : bool := match f with FMaxPush m' => m' <=? m | _ => true end.
Definition head_is (q : nat) (l : list (bytes * unit3)) : bool := match l with (_, UType 1) :: (_, UType q') :: _ => q' =? q | _ => false end.
(** Push ID [q] is on a push stream already. *)
Definition used_said (q : nat) (t : list xev) : bool := existsb (fun e => match e with XSay AtServer j _ _ _ => pushes j && head_is q (said AtServer j t) | _ => false end) t.
Definition used_heard (q : nat) (t : list xev) : bool := existsb (fun e => match e with XRead AtClient j _ _ => pushes j && head_is q (heard AtClient j t) | _ => false end) t.
Definition on_control_ (w : side) (i : nat) (t : list xev) : bool := is_ctl (said_kind w i t) && set_said w t.
Definition from_control (w : side) (i : nat) (t : list xev) : bool := is_ctl (heard_kind w i t) && set_said (opposite w) t.
Definition read_control (w : side) (i : nat) (t : list xev) : bool := is_ctl (heard_kind w i t) && existsb (fun f => match f with FSettings _ => true | _ => false end) (frames_heard w t).
(** Only a stream that is one of pushes has the type 1. *)
Definition type_ok (i : nat) (u : unit3) : bool := match u with UType ty => negb (own_uni i) || negb (ty =? 1) | _ => true end.
Definition say_push (o : order) (v : level) (w : side) (past : list cev) (i : nat) (u : unit3) (fs : option (list field)) : bool := let t := xs past in
  if pushes i then match w, u with
    | AtServer, UType ty => match len (said w i t) with
        | 0 => ty =? 1
        | 1 => existsb (allows ty) (frames_heard w t) && negb (used_said ty t) && (match o with PromiseFirst => existsb (is_promise ty) (frames_said w t) | AnyOrder => true end) &&
               (negb (existsb is_bye (frames_heard w t)) || existsb (is_promise ty) (frames_said w t)) && (match v with LShould => negb (existsb (cancels ty) (frames_heard w t)) | LMust => true end)
        | _ => false end
    | AtServer, UFrame f => (2 <=? len (said w i t)) && placement AtClient Pushed f && set_said w t
    | _, _ => false end
  else match u with
    | UFrame (FPromise q _) => match w with AtServer => on_request i && opened i past && set_said w t && existsb (allows q) (frames_heard w t) && (negb (existsb is_bye (frames_heard w t)) || existsb (is_promise q) (frames_said w t)) && (match fs with Some _ => true | None => false end) | AtClient => false end
    | UFrame (FMaxPush m) => match w with AtClient => on_control_ w i t && forallb (at_most m) (frames_said w t) | AtServer => false end
    | UFrame (FCancel q) => on_control_ w i t && existsb (is_promise q) (match w with AtServer => frames_said w t | AtClient => frames_heard w t end)
    | _ => match w with AtServer => type_ok i u | AtClient => true end end.
Definition read_push (w : side) (past : list cev) (i : nat) (u : unit3) : bool := let t := xs past in
  if pushes i then match w, u with
    | AtClient, UType ty => match len (heard w i t) with 0 => ty =? 1 | 1 => existsb (allows ty) (frames_said w t) && negb (used_heard ty t) | _ => false end
    | AtClient, UFrame f => (2 <=? len (heard w i t)) && placement AtClient Pushed f
    | _, _ => false end
  else match u with
    | UFrame (FPromise q _) => match w with AtClient => on_request i && existsb (allows q) (frames_said w t) | AtServer => false end
    | UFrame (FMaxPush m) => match w with AtServer => read_control w i t && forallb (at_most m) (frames_heard w t) | AtClient => false end
    | UFrame (FCancel q) => read_control w i t && match w with AtServer => existsb (is_promise q) (frames_said w t) | AtClient => existsb (allows q) (frames_said w t) end
    | _ => match w with AtClient => type_ok i u | AtServer => true end end.
Definition push_ok (o : order) (v : level) (w : side) (past : list cev) (e : cev) : bool := match e with
  | CX (XSay _ i _ u fs) => say_push o v w past i u fs | CX (XRead _ i _ u) => read_push w past i u
  | CX (XFin _ i) | CX (XReset _ i) => negb (pushes i) || match w with AtServer => true | AtClient => false end
  | CX (XStop _ i) | CEnd _ i => negb (pushes i) || match w with AtClient => true | AtServer => false end
  | _ => true end.
(** One Push ID is for one request. *)
Definition One_request (c : list cev) : Prop := forall q i txt blk fs i' txt' blk' fs',
  In (CX (XSay AtServer i txt (UFrame (FPromise q blk)) fs)) c -> In (CX (XSay AtServer i' txt' (UFrame (FPromise q blk')) fs')) c -> fs = fs'.
Definition PushEnd (o : order) (v : level) (r : timing) (cfg : config) (w : side) (l : list cev) : Prop := let (d, e) := cfg w in
  (exists m b, (exists p q z, Out p q m b w (hat (xs l)) z) /\ (exists p q z, In_ p q d e w (hat (xs l)) z) /\ Final w (hat (xs l)) /\ EarlyStatic w (hat (xs l)) /\ each (step_ok_ true v r m b d e w) [] (strip l) = true) /\
  each (push_ok o v w) [] l = true /\ One_request l /\ Whole_units w (xs l).
Definition PushConf (o : order) (v : side -> level) (r : timing) (cfg : config) (c : list cev) : Prop := (exists s, CRun c s) /\ forall w, PushEnd o (v w) r cfg w (own w c).

(** ** Beginnings *)
Lemma strip_app a b : strip (a ++ b) = strip a ++ strip b. Proof. apply filter_app. Qed.
Lemma hat_app a b : hat (a ++ b) = hat a ++ hat b. Proof. apply map_app. Qed.
Lemma units_cut p l l' : forall k, Units p k (l ++ l') -> Units p k l.
Proof using. induction l as [|[x u] l IH]; intros k U; [constructor|]. inversion U; subst. constructor; [assumption|eauto]. Qed.
Lemma push_cut l l' : forall n, Push_units n (l ++ l') -> Push_units n l.
Proof using. induction l as [|[x u] l IH]; intros n U; [constructor|]. inversion U; subst. constructor; [assumption|eauto]. Qed.
Lemma lane_cut i l l' : Lane_units i (l ++ l') -> Lane_units i l.
Proof. unfold Lane_units. destruct (pushes i); [apply push_cut|apply units_cut]. Qed.
Theorem push_end_front o v r cfg w a b : PushEnd o v r cfg w (a ++ b) -> PushEnd o v r cfg w a.
Proof.
  unfold PushEnd. destruct (cfg w) as [d e]. rewrite xs_app, hat_app, strip_app, each_app, andb_true_iff.
  intros ((m & n & (p & q & z & O) & (p' & q' & z' & I) & F & E & S) & (K & _) & R & U). rewrite each_app in S. apply andb_true_iff in S as [S _]. split; [|split; [exact K|split]].
  - exists m, n. destruct (out_prefix _ _ _ _ _ _ _ _ O) as (z0 & O0). destruct (in_prefix _ _ _ _ _ _ _ _ I) as (z1 & I1). split; [eauto|]. split; [eauto|]. split; [exact (final_front _ _ _ F)|]. split; [exact (early_front _ _ _ E)|exact S].
  - intros q0 i txt blk fs i' txt' blk' fs' H H'. apply (R q0 i txt blk fs i' txt' blk' fs'); apply in_or_app; now left.
  - intros i. destruct (U i) as [A B]. rewrite said_app in A. rewrite heard_app in B. split; [exact (lane_cut _ _ _ A)|exact (lane_cut _ _ _ B)].
Qed.
Theorem push_front o v r cfg a b : PushConf o v r cfg (a ++ b) -> PushConf o v r cfg a.
Proof. intros ((s & R) & C). split; [exact (crun_split _ _ _ R)|]. intros w. specialize (C w). rewrite own_app in C. exact (push_end_front _ _ _ _ _ _ _ C). Qed.

(** ** What is read is what was written *)
Lemma same_push : forall l2 l1 n z, Push_units n l1 -> Push_units n l2 -> octets l1 = octets l2 ++ z -> l2 = firstn (len l2) l1.
Proof using.
  induction l2 as [|[x' u'] l2 IH]; intros l1 n z A B E; [reflexivity|]. inversion B as [|n0 x0 u0 l0 R2 B2]; subst. destruct l1 as [|[x u] l1].
  - cbn in E. destruct x'; [exact (False_ind _ (unit_nonempty _ _ _ _ R2))|discriminate].
  - inversion A as [|n1 x1 u1 l1' R1 A1]; subst. cbn [octets flat_map fst] in E. fold (octets l1) (octets l2) in E. rewrite <- app_assoc in E. destruct (one_cut _ _ _ _ _ _ _ _ _ R1 R2 E) as [-> [-> Ez]]. cbn [List.length firstn]. f_equal. exact (IH _ _ _ A1 B2 Ez).
Qed.
Lemma whole_said o v r cfg w c : PushEnd o v r cfg w (own w c) -> forall i, Lane_units i (said w i (xs c)) /\ Lane_units i (heard w i (xs c)).
Proof. unfold PushEnd. destruct (cfg w) as [d e]. intros (_ & _ & _ & U) i. destruct (U i) as [A B]. rewrite own_said_ in A. rewrite own_heard_ in B. auto. Qed.
Theorem units_alike o v r cfg c : PushConf o v r cfg c -> forall w i, heard (opposite w) i (xs c) = firstn (len (heard (opposite w) i (xs c))) (said w i (xs c)).
Proof.
  intros ((s & R) & C) w i. destruct (read_octets _ _ w i (crun_x _ _ R)) as [z Z]. pose proof (proj1 (whole_said _ _ _ _ _ _ (C w) i)) as A. pose proof (proj2 (whole_said _ _ _ _ _ _ (C (opposite w)) i)) as B.
  unfold Lane_units in A, B. destruct (pushes i); [exact (same_push _ _ _ _ A B Z)|exact (same_units _ _ _ _ _ _ A B Z)].
Qed.
Lemma lane_full i l x : Lane_units i l -> In x l -> fst x <> [].
Proof.
  unfold Lane_units. destruct (pushes i); [|apply units_full]. generalize 0. induction l as [|[t u] l IH]; intros n U I; [destruct I|]. inversion U as [|n0 x0 u0 l0 H U0]; subst. destruct I as [<-|I]; [|exact (IH _ U0 I)]. cbn. intros ->. exact (unit_nonempty _ _ _ _ H).
Qed.
Lemma in_heard_said o v r cfg c w i x : PushConf o v r cfg c -> In x (heard (opposite w) i (xs c)) -> In x (said w i (xs c)).
Proof. intros C I. rewrite (units_alike _ _ _ _ _ C w i) in I. rewrite <- (firstn_skipn (len (heard (opposite w) i (xs c))) (said w i (xs c))). apply in_or_app. now left. Qed.
Theorem told_promised o v r cfg c q i : PushConf o v r cfg c -> Told_on q i c -> Promised_on q i c.
Proof.
  intros C (txt & blk & I). assert (J : In (txt, UFrame (FPromise q blk)) (heard AtClient i (xs c))) by (apply heard_in, cx_in_xs; exact I).
  apply (in_heard_said _ _ _ _ _ AtServer i _ C), said_in in J as (fs & J). apply cx_in_xs in J. now exists txt, blk, fs.
Qed.
(** ** What an end's own events say of the whole *)
Lemma he_by w e : by_x w (he e) = by_x w e. Proof. destruct e; reflexivity. Qed.
Lemma hat_own w t : hat (ownx w t) = ownx w (hat t).
Proof. unfold ownx, hat. induction t as [|e t IH]; [reflexivity|]. cbn [filter map]. rewrite he_by. destruct (by_x w e); cbn [map]; now rewrite IH. Qed.
Lemma strip_own w c : strip (own w c) = own w (strip c).
Proof. unfold strip, own. induction c as [|e c IH]; [reflexivity|]. cbn [filter]. destruct (by_c w e) eqn:B, (negb (push_event e)) eqn:Q; cbn [filter]; rewrite ?B, ?Q, IH; reflexivity. Qed.
Lemma push_parts o v r cfg w c : PushEnd o v r cfg w (own w c) ->
  (exists m b, (exists p q z, Out p q m b w (hat (xs c)) z) /\ (exists p q z, In_ p q (fst (cfg w)) (snd (cfg w)) w (hat (xs c)) z) /\ Final w (hat (xs c)) /\ EarlyStatic w (hat (xs c)) /\
    each (step_ok_ true v r m b (fst (cfg w)) (snd (cfg w)) w) [] (own w (strip c)) = true) /\
  each (push_ok o v w) [] (own w c) = true /\ One_request (own w c) /\ forall i, Lane_units i (said w i (xs c)) /\ Lane_units i (heard w i (xs c)).
Proof.
  intros C. pose proof (whole_said _ _ _ _ _ _ C) as W. unfold PushEnd in C. destruct (cfg w) as [d e]. rewrite xs_own, hat_own, strip_own in C. destruct C as ((m & b & (p & q & z & O) & (p' & q' & z' & I) & F & E & S) & K & U & _).
  split; [|split; [exact K|split; [exact U|exact W]]]. exists m, b. cbn [fst snd]. split; [exists p, q, z; now apply out_own|]. split; [exists p', q', z'; now apply in_own|]. split; [exact (final_own _ _ F)|]. split; [exact (early_own _ _ E)|exact S].
Qed.
Definition hw (i : nat) (x : bytes * unit3 * option (list field)) : bytes * unit3 * option (list field) := (hunit i (fst x), snd x).
Lemma hat_sayings w i t : sayings w (hl i) (hat t) = map (hw i) (sayings w i t).
Proof.
  unfold hat. induction t as [|e t IH]; [reflexivity|]. cbn [map]. unfold sayings in *. cbn [flat_map]. rewrite map_app, IH. f_equal. destruct e; try reflexivity. cbn. rewrite hl_eqb. destruct (same_side _ _); cbn [andb]; [|reflexivity]. destruct (Nat.eqb_spec sid i) as [->|]; [|reflexivity].
  cbn. unfold hw. cbn. now rewrite <- surjective_pairing.
Qed.
Lemma hat_said w i t : said w (hl i) (hat t) = map (hunit i) (said w i t).
Proof. rewrite !said_sayings, hat_sayings, !map_map. apply map_ext. reflexivity. Qed.
Lemma hat_heard w i t : heard w (hl i) (hat t) = map (hunit i) (heard w i t).
Proof.
  unfold hat. induction t as [|e t IH]; [reflexivity|]. cbn [map]. unfold heard in *. cbn [flat_map]. rewrite map_app, IH. f_equal. destruct e; try reflexivity. cbn. rewrite hl_eqb. destruct (same_side _ _); cbn [andb]; [|reflexivity]. destruct (Nat.eqb_spec sid i) as [->|]; [|reflexivity].
  cbn. now rewrite <- surjective_pairing.
Qed.
Lemma hat_alike o v r cfg c : PushConf o v r cfg c -> Alike_ (hat (xs c)).
Proof.
  intros C a b E w i. apply map_eq_app in E as (a' & b' & E & <- & _). rewrite <- (hl_twice i). set (j := hl i).
  assert (K : exists c1 c2, c = c1 ++ c2 /\ xs c1 = a').
  { destruct b' as [|x b']; [exists c, []; rewrite !app_nil_r in *; auto|]. destruct (xs_at _ _ _ _ E) as (c1 & c2 & Ec & Xc). exists c1, (CX x :: c2). auto. }
  destruct K as (c1 & c2 & -> & <-). apply push_front in C. fold (hat (xs c1)). rewrite hat_heard, hat_said, length_map. rewrite (units_alike _ _ _ _ _ C w j) at 1. rewrite firstn_map. reflexivity.
Qed.
Lemma hat_full o v r cfg c w i x : PushConf o v r cfg c -> In x (said w i (hat (xs c))) -> fst x <> [].
Proof.
  intros (_ & C) I. destruct (push_parts _ _ _ _ _ _ (C w)) as ((m & b & (p & q & z & O) & _) & _). exact (units_full _ _ _ _ (proj1 (out_units _ _ _ _ _ _ _ O i)) I).
Qed.

(** ** The control streams *)
Definition kept (x : bytes * unit3) : bool := negb (push_unit (snd x)).
Lemma xs_cons_ e c : xs (e :: c) = xs [e] ++ xs c. Proof using. change (e :: c) with ([e] ++ c). apply xs_app. Qed.
Lemma strip_said w i c : pushes i = false -> said w i (xs (strip c)) = filter kept (said w i (xs c)).
Proof.
  intros N. unfold strip. induction c as [|e c IH]; [reflexivity|]. rewrite (xs_cons_ e), said_app, filter_app, <- IH. cbn [filter]. destruct e as [[v j txt u fs|v j m|v j txt u|v op j|v j|v j|v j|v y|v]|v j|v j]; try (cbn [push_event]; destruct (negb _); [rewrite xs_cons_, said_app|]; reflexivity).
  destruct (negb (push_event (CX (XSay v j txt u fs)))) eqn:B; cbn [push_event] in B; [rewrite xs_cons_, said_app; f_equal|]; cbn [xs flat_map app]; rewrite said_one; destruct (lane_cases v w j i) as [[-> [-> ->]]|[-> _]]; try reflexivity; rewrite N in B; cbn [orb] in B; cbn [filter kept snd]; unfold kept; cbn [snd]; rewrite B; reflexivity.
Qed.
Lemma strip_heard w i c : pushes i = false -> heard w i (xs (strip c)) = filter kept (heard w i (xs c)).
Proof.
  intros N. unfold strip. induction c as [|e c IH]; [reflexivity|]. rewrite (xs_cons_ e), heard_app, filter_app, <- IH. cbn [filter]. destruct e as [[v j txt u fs|v j m|v j txt u|v op j|v j|v j|v j|v y|v]|v j|v j]; try (cbn [push_event]; destruct (negb _); [rewrite xs_cons_, heard_app|]; reflexivity).
  destruct (negb (push_event (CX (XRead v j txt u)))) eqn:B; cbn [push_event] in B; [rewrite xs_cons_, heard_app; f_equal|]; cbn [xs flat_map app]; rewrite heard_one; destruct (lane_cases v w j i) as [[-> [-> ->]]|[-> _]]; try reflexivity; rewrite N in B; cbn [orb] in B; cbn [filter kept snd]; unfold kept; cbn [snd]; rewrite B; reflexivity.
Qed.
Lemma filter_front {A} (f : A -> bool) l r n : l = firstn n r -> filter f l = firstn (len (filter f l)) (filter f r).
Proof using. intros ->. rewrite <- (firstn_skipn n r) at 3. rewrite filter_app, firstn_app, firstn_all, Nat.sub_diag, firstn_O. symmetry. apply app_nil_r. Qed.
Lemma strip_alike o v r cfg c w i : PushConf o v r cfg c -> pushes i = false -> heard (opposite w) i (xs (strip c)) = firstn (len (heard (opposite w) i (xs (strip c)))) (said w i (xs (strip c))).
Proof. intros C N. rewrite strip_said, strip_heard by exact N. exact (filter_front _ _ _ _ (units_alike _ _ _ _ _ C w i)). Qed.
Lemma push_event_of o v w c x : each (push_ok o v w) [] (own w c) = true -> by_x w x = true -> In x (xs c) -> exists a b, own w c = a ++ CX x :: b /\ push_ok o v w a (CX x) = true.
Proof. apply each_event. Qed.
Lemma hat_sets o v r cfg c w : PushConf o v r cfg c -> reads_sets w (hat (xs c)) = true -> exists i txt pairs, pushes i = false /\ In (XRead w i txt (UFrame (FSettings pairs))) (xs (strip c)).
Proof.
  intros (_ & C) N. apply reads_one in N as (j & txt & pairs & N). apply in_map_iff in N as (x & E & I). destruct x as [v0 i t u fs|v0 i m|v0 i t u|v0 op i|v0 i|v0 i|v0 i|v0 y|v0]; try discriminate E. cbn [he] in E. cbv zeta in E. injection E as -> _ _ E.
  assert (U : u = UFrame (FSettings pairs)). { unfold hunit in E. cbn [snd] in E. destruct u as [ty|f|c0|f]; try (destruct (pushes i)); try (destruct f); try (destruct (same_feed _)); cbn [snd] in E; congruence. } subst u.
  destruct (push_parts _ _ _ _ _ _ (C w)) as (_ & K & _). destruct (push_event_of _ _ _ _ (XRead w i t (UFrame (FSettings pairs))) K (same_side_refl w) I) as (a & b & _ & Q). cbn [push_ok] in Q. unfold read_push in Q. cbv zeta in Q.
  assert (N : pushes i = false). { destruct (pushes i); [|reflexivity]. destruct w; [|discriminate Q]. apply andb_true_iff in Q as [_ Q]. discriminate Q. }
  exists i, t, pairs. split; [exact N|]. apply cx_in_xs. apply cx_in_xs in I. apply filter_In. split; [exact I|]. cbn [push_event push_unit no_push]. now rewrite N.
Qed.
Lemma push_settled o v r cfg c w m b m' b' : PushConf o v r cfg c -> each (step_ok_ true (v w) r m b (fst (cfg w)) (snd (cfg w)) w) [] (own w (strip c)) = true ->
  each (step_ok_ true (v (opposite w)) r m' b' (fst (cfg (opposite w))) (snd (cfg (opposite w))) (opposite w)) [] (own (opposite w) (strip c)) = true ->
  reads_sets w (hat (xs c)) = true -> m = fst (cfg (opposite w)) /\ b = snd (cfg (opposite w)).
Proof.
  intros C S S' N. destruct (hat_sets _ _ _ _ _ _ C N) as (i & txt & pairs & Np & I). destruct (sets_read _ _ _ _ _ _ _ _ S _ _ _ I) as [Ch A].
  pose proof (strip_alike _ _ _ _ _ (opposite w) i C Np) as U. rewrite opposite_twice in U. pose proof (on_control_prefix _ _ _ U Ch) as Ca. exact (told_same _ _ _ _ _ (on_said _ _ _ _ _ _ _ _ S' _ _ Ca) A).
Qed.

(** ** What is decoded is what was meant *)
Lemma hat_consistent o v r cfg c : PushConf o v r cfg c -> forall w, Consistent3 w (hat (xs c)).
Proof.
  intros C w. pose proof (hat_alike _ _ _ _ _ C) as A. pose proof (fun w i x => hat_full _ _ _ _ _ w i x C) as Fu. destruct (proj1 (push_parts _ _ _ _ _ _ (proj2 C w))) as (m & b & O & I & F & E & S), (proj1 (push_parts _ _ _ _ _ _ (proj2 C (opposite w)))) as (m' & b' & O' & I' & F' & E' & S').
  destruct (reads_sets w (hat (xs c))) eqn:N.
  - destruct (push_settled _ _ _ _ _ _ _ _ _ _ C S S' N) as (-> & ->). destruct O as (p & q & z & O), I' as (p' & q' & z' & I'), O' as (p2 & q2 & z2 & O'), I as (p3 & q3 & z3 & I).
    refine (parts_consistent _ w _ _ _ _ _ _ _ _ _ A Fu O I' _ _ F'); [do 5 eexists; exact O'|do 5 eexists; exact I].
  - destruct (E (hat (xs c)) [] (eq_sym (app_nil_r _)) (unsettled_if _ _ N)) as (p & q & o0 & O0). destruct I' as (p' & q' & i' & I'). exact (parts_static _ w _ _ _ _ _ _ _ _ _ A Fu O0 I').
Qed.
(** A section may be of a message, of a promise or of a push stream. *)
Definition Section_of (u : unit3) (blk : bytes) : Prop := u = UFrame (FHeaders blk) \/ exists q, u = UFrame (FPromise q blk).
Theorem sections_alike o v r cfg c : PushConf o v r cfg c -> forall w a b s fs f j, xs c = a ++ XDec (opposite w) (Deliver s fs f) j :: b ->
  exists txt u blk, nth_error (sayings w (stream s) (xs c)) j = Some (txt, u, Some fs) /\ Section_of u blk.
Proof.
  intros C w a b s fs f j E. destruct (hat_consistent _ _ _ _ _ C w) as [_ D]. destruct (D (hat a) (hat b) (hsec s) fs (option_map hfeed f) j) as (txt & blk & H); [rewrite E at 1; unfold hat; now rewrite map_app|].
  cbn [hsec stream] in H. rewrite hat_sayings, nth_error_map in H. destruct (nth_error _ j) as [[[x u] fs0]|]; [|discriminate H]. cbn in H. unfold hw in H. cbn [fst snd] in H. injection H as Hu ->. exists x, u, blk. split; [reflexivity|].
  unfold Section_of, hunit in *. cbn [snd] in Hu. destruct u as [ty|g|c0|g]; try (destruct (pushes (stream s))); try (destruct g); try (destruct (same_feed _)); try discriminate Hu; injection Hu as _ ->; eauto.
Qed.
(** ** Push IDs, promises and push streams *)
Lemma said_at w i c : forall l1 x l2, said w i (xs c) = l1 ++ x :: l2 -> exists c1 fs c2, c = c1 ++ CX (XSay w i (fst x) (snd x) fs) :: c2 /\ said w i (xs c1) = l1.
Proof using.
  induction c as [|e c IH] using rev_ind; intros l1 x l2 E; [destruct l1; discriminate E|]. rewrite xs_app, said_app in E.
  assert (D : said w i (xs [e]) = [] \/ exists txt u fs, e = CX (XSay w i txt u fs) /\ said w i (xs [e]) = [(txt, u)]).
  { destruct e as [[v j txt u fs|v j m|v j txt u|v op j|v j|v j|v j|v y|v]|v j|v j]; auto. cbn [xs flat_map app]. rewrite said_one. destruct (lane_cases v w j i) as [[-> [-> ->]]|[-> _]]; eauto 6. }
  destruct D as [D|(txt & u & fs & -> & D)]; rewrite D in E; [rewrite app_nil_r in E; destruct (IH _ _ _ E) as (c1 & fs & c2 & -> & K); exists c1, fs, (c2 ++ [e]); now rewrite <- app_assoc|].
  destruct l2 as [|y l2 _] using rev_ind; [apply app_inj_tail in E as [E <-]; exists c, fs, []; auto|]. change (x :: l2 ++ [y]) with ((x :: l2) ++ [y]) in E. rewrite app_assoc in E. apply app_inj_tail in E as [E _].
  destruct (IH _ _ _ E) as (c1 & fs' & c2 & -> & K). exists c1, fs', (c2 ++ [CX (XSay w i txt u fs)]). now rewrite <- app_assoc.
Qed.
Lemma push_at o v w c1 e c2 : each (push_ok o v w) [] (own w (c1 ++ e :: c2)) = true -> by_c w e = true -> push_ok o v w (own w c1) e = true.
Proof. intros K B. rewrite own_app in K. unfold own at 2 in K. cbn [filter] in K. rewrite B in K. exact (each_at _ _ _ _ K). Qed.
Lemma push_rule o v r cfg w c : PushConf o v r cfg c -> each (push_ok o (v w) w) [] (own w c) = true.
Proof. intros (_ & C). exact (proj1 (proj2 (push_parts _ _ _ _ _ _ (C w)))). Qed.
Lemma frames_said_in w f t : In f (frames_said w t) <-> exists i txt fs, In (XSay w i txt (UFrame f) fs) t.
Proof using.
  unfold frames_said. rewrite in_flat_map. split.
  - intros (e & I & J). destruct e; try destruct J. destruct u as [ty|g|c0|g]; try destruct J. destruct (same_side who w) eqn:Q; [|destruct J]. apply same_side_iff in Q as ->. destruct J as [->|[]]. eauto.
  - intros (i & txt & fs & I). eexists. split; [exact I|]. cbn. rewrite same_side_refl. now left.
Qed.
Lemma frames_heard_in w f t : In f (frames_heard w t) <-> exists i txt, In (XRead w i txt (UFrame f)) t.
Proof using.
  unfold frames_heard. rewrite in_flat_map. split.
  - intros (e & I & J). destruct e; try destruct J. destruct u as [ty|g|c0|g]; try destruct J. destruct (same_side who w) eqn:Q; [|destruct J]. apply same_side_iff in Q as ->. destruct J as [->|[]]. eauto.
  - intros (i & txt & I). eexists. split; [exact I|]. cbn. rewrite same_side_refl. now left.
Qed.
Lemma own_cx w x c : In x (xs (own w c)) -> In (CX x) c.
Proof using. rewrite xs_own. intros I. apply cx_in_xs. unfold ownx in I. now apply filter_In in I as [I _]. Qed.
Lemma promise_said q w c : existsb (is_promise q) (frames_said w (xs (own w c))) = true -> exists i txt blk fs, In (CX (XSay w i txt (UFrame (FPromise q blk)) fs)) c.
Proof using. intros E. apply existsb_exists in E as (f & I & B). destruct f; try discriminate B. apply Nat.eqb_eq in B as ->. apply frames_said_in in I as (i & txt & fs & I). apply own_cx in I. eauto 6. Qed.
Lemma promise_is q c : existsb (is_promise q) (frames_said AtServer (xs (own AtServer c))) = true -> Promised q c.
Proof using. intros E. destruct (promise_said _ _ _ E) as (i & txt & blk & fs & I). exists i, txt, blk, fs. exact I. Qed.
(** A server stream with the type 1 is one of pushes, and there is nothing
    of it before the Push ID. *)
Theorem head_rules o v r cfg c i q : PushConf o v r cfg c -> Push_lane c i q -> pushes i = true /\ exists c1 b fs c2, c = c1 ++ CX (XSay AtServer i b (UType q) fs) :: c2 /\ (exists a, said AtServer i (xs c1) = [(a, UType 1)]) /\
  used_said q (xs (own AtServer c1)) = false /\ existsb (allows q) (frames_heard AtServer (xs (own AtServer c1))) = true /\ (o = PromiseFirst -> Promised q c1) /\ (existsb is_bye (frames_heard AtServer (xs (own AtServer c1))) = true -> Promised q c1).
Proof.
  intros C [U (a & b & l & E)]. pose proof (push_rule _ _ _ _ AtServer _ C) as K. assert (N : pushes i = true).
  { destruct (said_at _ _ _ [] _ _ E) as (c1 & fs & c2 & -> & _). apply push_at in K; [|reflexivity]. cbn [push_ok fst snd] in K. unfold say_push in K. cbv zeta in K. destruct (pushes i); [reflexivity|]. unfold type_ok in K. rewrite U in K. discriminate K. }
  split; [exact N|]. destruct (said_at _ _ _ [(a, UType 1)] _ _ E) as (c1 & fs & c2 & -> & S). exists c1, b, fs, c2. split; [reflexivity|]. split; [eauto|]. cbn [fst snd] in K. apply push_at in K; [|reflexivity]. cbn [push_ok] in K. unfold say_push in K. cbv zeta in K. rewrite N, own_said_, S in K. cbn [List.length] in K.
  rewrite !andb_true_iff in K. destruct K as [[[[A B] Od] G] _]. split; [now apply negb_true_iff|]. split; [exact A|]. split.
  - intros ->. exact (promise_is _ _ Od).
  - intros Y. rewrite Y in G. cbn [negb orb] in G. exact (promise_is _ _ G).
Qed.
Lemma used_by q i c1 b fs c2 a : pushes i = true -> said AtServer i (xs c1) = [(a, UType 1)] -> used_said q (xs (own AtServer (c1 ++ CX (XSay AtServer i b (UType q) fs) :: c2))) = true.
Proof.
  intros N S. apply existsb_exists. exists (XSay AtServer i b (UType q) fs). split; [rewrite xs_own; apply ownx_in; [reflexivity|]; apply cx_in_xs; apply in_or_app; right; now left|]. rewrite N, own_said_, xs_app, said_app, S. cbn [andb app head_is].
  change (xs (CX (XSay AtServer i b (UType q) fs) :: c2)) with ([XSay AtServer i b (UType q) fs] ++ xs c2). rewrite said_app, said_one. cbn [same_side andb]. rewrite Nat.eqb_refl. cbn [app]. apply Nat.eqb_refl.
Qed.
Theorem one_stream o v r cfg c i j q : PushConf o v r cfg c -> Push_lane c i q -> Push_lane c j q -> i = j.
Proof.
  intros C A B. destruct (Nat.eq_dec i j) as [|D]; [assumption|exfalso]. destruct (head_rules _ _ _ _ _ _ _ C A) as (Na & a1 & x & fx & a2 & Ea & (ha & Sa) & Ua & _), (head_rules _ _ _ _ _ _ _ C B) as (Nb & b1 & y & fy & b2 & Eb & (hb & Sb) & Ub & _).
  rewrite Ea in Eb. apply app_eq_app in Eb as (z & [[E1 E2]|[E1 E2]]); (destruct z as [|e z]; cbn [app] in E2; [injection E2; intros; congruence|injection E2 as <- E2]).
  - rewrite E1, (used_by _ _ _ _ _ _ _ Nb Sb) in Ua. discriminate Ua.
  - rewrite E1, (used_by _ _ _ _ _ _ _ Na Sa) in Ub. discriminate Ub.
Qed.
Theorem first_promised v r cfg c i q : PushConf PromiseFirst v r cfg c -> Push_lane c i q -> Promised q c.
Proof. intros C A. destruct (head_rules _ _ _ _ _ _ _ C A) as (_ & c1 & b & fs & c2 & -> & _ & _ & _ & H & _). destruct (H eq_refl) as (j & txt & blk & f & I). exists j, txt, blk, f. apply in_or_app. now left. Qed.
(** A frame of a push stream is after its Push ID, whichever the order. *)
Lemma push_heads n l : Push_units n l -> n = 0 -> 2 <= len l -> exists a t b q r, l = (a, UType t) :: (b, UType q) :: r.
Proof using.
  intros U -> L. destruct l as [|[a u] [|[b u'] l]]; cbn in L; try lia. inversion U as [|n0 x0 u0 l0 A U']; subst. inversion U' as [|n1 x1 u1 l1 B _]; subst. cbn in A, B.
  destruct (take_integer a) as [[t z]|]; [|discriminate A]. destruct (take_integer b) as [[q z']|]; [|discriminate B]. injection A as <- _. injection B as <- _. eauto 6.
Qed.
Theorem frame_after_id o v r cfg c1 i txt f fs c2 : PushConf o v r cfg (c1 ++ CX (XSay AtServer i txt (UFrame f) fs) :: c2) -> pushes i = true -> exists q, Push_lane c1 i q.
Proof.
  intros C N. pose proof (push_at _ _ _ _ _ _ (push_rule _ _ _ _ AtServer _ C) eq_refl) as K. cbn [push_ok] in K. unfold say_push in K. cbv zeta in K. rewrite N, own_said_ in K. rewrite !andb_true_iff in K. destruct K as [[L _] _]. apply Nat.leb_le in L.
  apply push_front in C. destruct (proj2 (proj2 (proj2 (push_parts _ _ _ _ _ _ (proj2 C AtServer)))) i) as [U _]. unfold Lane_units in U. rewrite N in U. destruct (push_heads _ _ U eq_refl L) as (a & t & b & q & l & E).
  exists q. split; [unfold pushes in N; now apply andb_true_iff in N as [N _]|]. assert (t = 1); [|subst t; now exists a, b, l].
  destruct (said_at _ _ _ [] _ _ E) as (d1 & g & d2 & Ec & S). rewrite Ec in C. pose proof (push_at _ _ _ _ _ _ (push_rule _ _ _ _ AtServer _ C) eq_refl) as K. cbn [push_ok fst snd] in K. unfold say_push in K. cbv zeta in K. rewrite N, own_said_, S in K. now apply Nat.eqb_eq.
Qed.
(** When a server may promise. *)
Theorem promise_rules o v r cfg c1 i txt q blk fs c2 : PushConf o v r cfg (c1 ++ CX (XSay AtServer i txt (UFrame (FPromise q blk)) fs) :: c2) ->
  on_request i = true /\ opened i (own AtServer c1) = true /\ (exists m j t, In (CX (XRead AtServer j t (UFrame (FMaxPush m)))) c1 /\ q <= m) /\ ((exists n j t, In (CX (XRead AtServer j t (UFrame (FGoaway n)))) c1) -> Promised q c1) /\ fs <> None.
Proof.
  intros C. pose proof (push_at _ _ _ _ _ _ (push_rule _ _ _ _ AtServer _ C) eq_refl) as K. cbn [push_ok] in K. unfold say_push in K. cbv zeta in K. destruct (pushes i) eqn:N.
  - rewrite !andb_true_iff in K. destruct K as [[_ K] _]. discriminate K.
  - rewrite !andb_true_iff in K. destruct K as [[[[[A B] _] M] G] F]. split; [exact A|]. split; [exact B|]. split; [|split].
    + apply existsb_exists in M as (f & I & L). destruct f; try discriminate L. apply Nat.leb_le in L. apply frames_heard_in in I as (j & t & I). apply own_cx in I. eauto 6.
    + intros (n & j & t & I). apply orb_true_iff in G as [G|G]; [|exact (promise_is _ _ G)]. exfalso. apply negb_true_iff in G. apply Bool.diff_true_false. rewrite <- G. symmetry. apply existsb_exists. exists (FGoaway n). split; [|reflexivity].
      apply frames_heard_in. exists j, t. rewrite xs_own. apply ownx_in; [reflexivity|now apply cx_in_xs].
    + intros ->. discriminate F.
Qed.

(** What is decoded at unit [j] of the stream that the section names. *)
Definition Decoded_promise (c : list cev) (q : nat) (fs : list field) : Prop := exists a b s f j txt blk, xs c = a ++ XDec AtClient (Deliver s fs f) j :: b /\ nth_error (heard AtClient (stream s) (xs c)) j = Some (txt, UFrame (FPromise q blk)).
Lemma unit_same o v r cfg c w i j x : PushConf o v r cfg c -> nth_error (heard (opposite w) i (xs c)) j = Some x -> nth_error (said w i (xs c)) j = Some x.
Proof. intros C N. rewrite (units_alike _ _ _ _ _ C w i) in N. rewrite nth_error_firstn in N. destruct (j <? _); [exact N|discriminate N]. Qed.
Lemma sayings_in w i t x u fs : In (x, u, fs) (sayings w i t) -> In (XSay w i x u fs) t.
Proof using. unfold sayings. rewrite in_flat_map. intros (e & I & J). destruct e; cbn in J; try (now destruct J). destruct (lane_cases who w sid i) as [[Q [-> ->]]|[Q _]]; rewrite Q in J; [|destruct J]. destruct J as [J|[]]. now injection J as -> -> ->. Qed.
Theorem told_fields o v r cfg c q fs : PushConf o v r cfg c -> Decoded_promise c q fs -> exists i txt blk, In (CX (XSay AtServer i txt (UFrame (FPromise q blk)) (Some fs))) c.
Proof.
  intros C (a & b & s & f & j & txt & blk & E & N). apply (unit_same _ _ _ _ _ AtServer _ _ _ C) in N. destruct (sections_alike _ _ _ _ _ C AtServer _ _ _ _ _ _ E) as (txt' & u & blk' & S & _). rewrite said_sayings, nth_error_map, S in N. cbn in N. injection N as -> ->.
  exists (stream s), txt, blk. apply cx_in_xs. exact (sayings_in _ _ _ _ _ _ (nth_error_In _ _ S)).
Qed.
Theorem told_same_ o v r cfg c q fs fs' : PushConf o v r cfg c -> Decoded_promise c q fs -> Decoded_promise c q fs' -> fs = fs'.
Proof.
  intros C A B. destruct (told_fields _ _ _ _ _ _ _ C A) as (i & t & k & I), (told_fields _ _ _ _ _ _ _ C B) as (i' & t' & k' & I'). destruct C as (_ & C). destruct (push_parts _ _ _ _ _ _ (C AtServer)) as (_ & _ & U & _).
  assert (E : Some fs = Some fs'); [|now injection E]. apply (U q i t k _ i' t' k'); apply filter_In; split; try assumption; reflexivity.
Qed.
End Lanes.

(** ** With no pushes *)
Definition none (i : nat) : bool := false.
Lemma pushes_none i : pushes none i = false. Proof. unfold pushes, none. apply andb_false_r. Qed.
Lemma hl_none i : hl none i = i. Proof. unfold hl, none. rewrite pushes_none, andb_false_r. reflexivity. Qed.
Lemma hsec_none s : hsec none s = s. Proof. destruct s. unfold hsec. cbn. now rewrite hl_none. Qed.
Lemma feed_none f : hfeed none f = f. Proof. destruct f; cbn; now rewrite ?hl_none. Qed.
Lemma he_none e : push_event none (CX e) = false -> he none e = e.
Proof.
  assert (F : forall f, option_map (hfeed none) f = f) by (intros [f|]; cbn; now rewrite ?feed_none).
  assert (U : forall i x, push_unit (snd x) = false -> hunit none i x = x). { intros i [x u] H. unfold hunit. cbn [snd] in *. destruct u as [ty|f|y|f]; [now rewrite pushes_none|destruct f; try reflexivity; discriminate H|reflexivity|]. destruct f; cbn; now rewrite ?hl_none, ?Nat.eqb_refl. }
  destruct e as [v i x u fs|v i m|v i x u|v op j|v i|v i|v i|v y|v]; cbn [push_event he]; rewrite ?pushes_none, ?hl_none; intros H; try reflexivity; try (rewrite U by exact H; reflexivity).
  destruct op; cbn [hop]; now rewrite ?hsec_none, ?hl_none, ?F.
Qed.
Lemma strip_none c : (forall e, In e c -> push_event none e = false) -> strip none c = c /\ hat none (xs c) = xs c.
Proof.
  induction c as [|e c IH]; intros H; [auto|]. destruct IH as [A B]; [intros x I; apply H; now right|]. pose proof (H e (or_introl eq_refl)) as E. split.
  - unfold strip in *. cbn [filter]. now rewrite E, A.
  - rewrite xs_cons_, hat_app, B. f_equal. destruct e as [x|v i|v i]; try reflexivity. cbn. now rewrite (he_none _ E).
Qed.
Lemma units_wide p k l : Units p k l -> Units unlimited k l.
Proof. induction 1 as [|k x u l A U IH]; constructor; [exact (free_unit _ _ _ _ A)|exact IH]. Qed.
(** [Conf] is this domain where there are no pushes. *)
Definition Of_none (c : list cev) : Prop := forall e, In e c -> push_event none e = false.
Lemma each_all f l : (forall a e b, l = a ++ e :: b -> f a e = true) -> each f [] l = true.
Proof.
  induction l as [|e l IH] using rev_ind; intros H; [reflexivity|]. rewrite each_app. cbn [each app]. rewrite IH, (H l e [] eq_refl); [reflexivity|]. intros a x b ->. apply (H a x (b ++ [e])). now rewrite <- app_assoc.
Qed.
Lemma conf_of_none v r cfg c : Conf v r cfg c -> Of_none c.
Proof.
  intros (_ & C) e I. destruct e as [[u i x y fs|u i m|u i x y|u op j|u i|u i|u i|u z|u]|u i|u i]; cbn [push_event]; rewrite ?pushes_none; try reflexivity; cbn [orb]; destruct y as [ty|f|z|f]; try reflexivity; cbn [push_unit]; apply negb_false_iff;
    destruct (end_parts _ _ _ _ _ (C u)) as (m & b & _ & _ & _ & _ & S); apply cx_in_xs in I; pose proof (fun B => each_event _ u _ _ S B I) as K0; destruct (K0 (same_side_refl u)) as (a & z & _ & K); clear K0; cbn [step_ok_] in K; unfold say_ok, read_ok in K; cbv zeta in K; rewrite !andb_true_iff in K.
  - destruct K as [[[_ K] _] _]. cbn [unit_ok] in K. unfold frame_ok in K. destruct (said_kind _ _ _); [discriminate K|]. rewrite !andb_true_iff in K. tauto.
  - destruct K as [_ K]. cbn [unit_ok] in K. unfold frame_ok in K. destruct (heard_kind _ _ _); [discriminate K|]. rewrite !andb_true_iff in K. tauto.
Qed.
Theorem conf_push o v r cfg c : Conf v r cfg c -> PushConf none o v r cfg c.
Proof.
  intros C. pose proof (conf_of_none _ _ _ _ C) as N. destruct C as (R & C). split; [exact R|]. intros w. destruct (end_parts _ _ _ _ _ (C w)) as (m0 & b0 & (p0 & q0 & o0 & O0) & (p1 & q1 & i1 & I1) & _). specialize (C w). unfold PushEnd. unfold EndConf_ in C. destruct (cfg w) as [d e].
  assert (Nw : Of_none (own w c)) by (intros x I; apply N; now apply filter_In in I as [I _]). destruct (strip_none _ Nw) as [-> ->]. destruct C as (m & b & O & I & F & E & S).
  split; [now exists m, b|]. split; [|split].
  - apply each_all. intros a x l Ex. pose proof (Nw x (eq_ind_r (fun z => In x z) (in_elt x a l) Ex)) as Nx. rewrite Ex in S. apply each_at in S. assert (Bx : by_c w x = true) by (assert (J : In x (own w c)) by (rewrite Ex; apply in_elt); now apply filter_In in J as [_ J]).
    destruct x as [[u i x y fs|u i z|u i x y|u op j|u i|u i|u i|u z|u]|u i|u i]; cbn [push_ok push_event step_ok_] in *; rewrite ?pushes_none in *; try reflexivity; cbn [orb] in Nx.
    + unfold say_push. cbv zeta. rewrite pushes_none. unfold say_ok in S. cbv zeta in S. rewrite !andb_true_iff in S. destruct S as [[[_ S] _] _]. destruct y as [ty|f|z|f]; try (destruct w; reflexivity); [|destruct f; try (destruct w; reflexivity); discriminate Nx]. destruct w; [reflexivity|]. cbn. destruct ty as [|[|ty]]; [now rewrite orb_true_r|discriminate S|now rewrite orb_true_r].
    + unfold read_push. cbv zeta. rewrite pushes_none. unfold read_ok in S. cbv zeta in S. rewrite !andb_true_iff in S. destruct S as [_ S]. destruct y as [ty|f|z|f]; try (destruct w; reflexivity); [|destruct f; try (destruct w; reflexivity); discriminate Nx]. destruct w; [|reflexivity]. cbn. destruct ty as [|[|ty]]; [now rewrite orb_true_r|discriminate S|now rewrite orb_true_r].
  - intros q i x blk fs i' x' blk' fs' I2 _. apply Nw in I2. cbn [push_event push_unit no_push] in I2. rewrite orb_true_r in I2. discriminate I2.
  - intros i. unfold Lane_units. rewrite pushes_none, own_said_, own_heard_. split; [exact (units_wide _ _ _ (proj1 (out_units _ _ _ _ _ _ _ O0 i)))|exact (units_wide _ _ _ (proj1 (in_units _ _ _ _ _ _ _ I1 i)))].
Qed.
Theorem push_conf o v r cfg c : PushConf none o v r cfg c -> Of_none c -> Conf v r cfg c.
Proof.
  intros (R & C) N. split; [exact R|]. intros w. specialize (C w). unfold PushEnd in C. unfold EndConf_. destruct (cfg w) as [d e]. assert (Nw : Of_none (own w c)) by (intros x I; apply N; now apply filter_In in I as [I _]). destruct (strip_none _ Nw) as [E1 E2]. rewrite E1, E2 in C. exact (proj1 C).
Qed.
