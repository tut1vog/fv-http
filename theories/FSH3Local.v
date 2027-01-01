(** * FS-III-A, FS45, FS49: what one end of an HTTP/3 connection owes

    What there was ([HFXBudget.H3Budgeted], [HSH3Fit.H3Fit]) is of whole
    connections: each of the two asks that both SETTINGS have been read,
    so a connection cut short before that is none of theirs, and [H3Fit]
    puts the two ends under numbers that they share.  Here an end is
    judged by its own events alone, at every point of the execution.

    - [by_c w e], [own w c]: what end [w] does, and what comes to it.
      The octets that come on a lane that the peer writes are [w]'s;
    - [out_own], [in_own], [final_own], [early_own]: the writing part,
      the reading part, and the two side conditions of HF-X depend on
      these events only;
    - [say_ok], [read_ok], [step_ok]: what is asked of one event, given
      what the end has seen and done before it: lanes and numbers (RFC
      9000 §2.1, 9114 §6.1), a single control stream whose first frame is
      SETTINGS and no later one is (§6.2.1, §7.2.4), the streams that a
      frame may be on (§7.2, Table 1), the critical streams that stay
      open (§6.2.1, 9204 §4.2), GOAWAY (§5.2);
    - [timing], [need]: the four readings of when a server may begin a
      response (D8 of docs/fs-i-a.md).  They are of the server alone;
    - [level]: under [LShould] also the SHOULD of RFC 9114 §3.3 and §5.2
      that an end says GOAWAY before it closes.  It is the only SHOULD
      that is looked at;
    - [EndConf]: one end conforms; [end_front]: then it did at every
      earlier point.

    Out of scope, and so in no execution here: server push, and with it
    CANCEL_PUSH and MAX_PUSH_ID; CONNECT; 0-RTT; the codes of errors.
    Which frames may follow which in a message is not asked here (FS54). *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3ControlSettings HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap HFXH3Static HFXConform HFXBudget HFXH3End HFXBackH3 HXMade3.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The events of one end *)
Definition by_x (w : side) (e : xev) : bool := match e with
  | XSay v _ _ _ _ | XRead v _ _ _ | XDec v _ _ | XFin v _ | XReset v _ | XStop v _ | XRefuse v _ | XLeave v => same_side v w
  | XArrive v _ _ => same_side (opposite v) w end.
Definition by_c (w : side) (e : cev) : bool := match e with CX x => by_x w x | CEnd v _ | CDone v _ => same_side v w end.
Definition own (w : side) (c : list cev) : list cev := filter (by_c w) c.
Definition ownx (w : side) (t : list xev) : list xev := filter (by_x w) t.
Lemma own_app w a b : own w (a ++ b) = own w a ++ own w b. Proof. apply filter_app. Qed.
Lemma xs_own w c : xs (own w c) = ownx w (xs c).
Proof. induction c as [|e c IH]; [reflexivity|]. destruct e as [x|v i|v i]; cbn [own filter by_c]; [|destruct (same_side v w); exact IH..]. change (xs (CX x :: c)) with (x :: xs c). unfold ownx. cbn [filter]. destruct (by_x w x); [cbn; f_equal|]; exact IH. Qed.
Lemma quiet_by w e : by_x w e = false -> quiet w e = true.
Proof. destruct e; cbn; intros H; try reflexivity; now rewrite H. Qed.
Lemma ownx_said w sid t : said w sid (ownx w t) = said w sid t.
Proof. induction t as [|e t IH]; [reflexivity|]. unfold ownx in *. cbn [filter]. change (e :: t) with ([e] ++ t). rewrite said_app, <- IH. destruct (by_x w e) eqn:B; [exact (said_app w sid [e] _)|]. rewrite (said_quiet _ _ _ (quiet_by _ _ B)). reflexivity. Qed.
Lemma ownx_heard w sid t : heard w sid (ownx w t) = heard w sid t.
Proof. induction t as [|e t IH]; [reflexivity|]. unfold ownx in *. cbn [filter]. change (e :: t) with ([e] ++ t). rewrite heard_app, <- IH. destruct (by_x w e) eqn:B; [exact (heard_app w sid [e] _)|]. rewrite (heard_quiet _ _ _ (quiet_by _ _ B)). reflexivity. Qed.
Lemma ownx_in w e t : by_x w e = true -> (In e (ownx w t) <-> In e t).
Proof. intros B. unfold ownx. rewrite filter_In. tauto. Qed.

Local Ltac last_of H := inversion H; subst; try (match goal with E : [] = _ ++ [_] |- _ => destruct (app_cons_not_nil _ _ _ E) | E : _ ++ [_] = [] |- _ => symmetry in E; destruct (app_cons_not_nil _ _ _ E) end);
  match goal with E : _ ++ [_] = _ ++ [_] |- _ => apply app_inj_tail in E as [-> ->] end.
Theorem out_own p q m b w t : forall o, Out p q m b w (ownx w t) o <-> Out p q m b w t o.
Proof.
  unfold ownx. induction t as [|e t IH] using rev_ind; intros o; [reflexivity|]. rewrite filter_app. cbn [filter]. destruct (by_x w e) eqn:B.
  - split; intros H; apply out_snoc in H as (o0 & H & S); apply IH in H; destruct S; econstructor; eassumption.
  - rewrite app_nil_r, IH. split; intros H; [exact (Ou_else _ _ _ _ _ _ _ _ H (quiet_by _ _ B))|]. apply out_snoc in H as (o0 & H & S).
    destruct S; cbn in B; rewrite ?same_side_refl in B; try discriminate B. exact H.
Qed.
Theorem in_own p q m b w t : forall i, In_ p q m b w (ownx w t) i <-> In_ p q m b w t i.
Proof.
  unfold ownx. induction t as [|e t IH] using rev_ind; intros i; [reflexivity|]. rewrite filter_app. cbn [filter]. destruct (by_x w e) eqn:B.
  - split; intros H; apply in_snoc in H as (i0 & H & S); apply IH in H; destruct S; try (econstructor; eassumption).
    + change (filter (by_x w) t) with (ownx w t). rewrite ownx_heard. econstructor; eassumption.
    + rewrite <- (ownx_heard w sid t). econstructor; eassumption.
  - rewrite app_nil_r, IH. split; intros H; [exact (In_else _ _ _ _ _ _ _ _ H (quiet_by _ _ B))|]. apply in_snoc in H as (i0 & H & S).
    destruct S; cbn in B; rewrite ?same_side_refl in B; try discriminate B. exact H.
Qed.
Lemma final_own w t : Final w (ownx w t) -> Final w t.
Proof.
  intros F t1 t2 id f j txt blk E I. refine (F (ownx w t1) (ownx w t2) id f j txt blk _ _).
  - rewrite E. unfold ownx. rewrite filter_app. cbn [filter by_x]. now rewrite same_side_refl.
  - apply ownx_in; [cbn; apply same_side_refl|exact I].
Qed.
Lemma early_own w t : EarlyStatic w (ownx w t) -> EarlyStatic w t.
Proof.
  intros H t1 t2 E U. destruct (H (ownx w t1) (ownx w t2)) as (p & q & o & O).
  - rewrite E. apply filter_app.
  - intros sid pairs. rewrite ownx_heard. apply U.
  - exists p, q, o. now apply out_own.
Qed.

(** ** What is asked at one event *)
Definition lane_ok (w : side) (sid : nat) : bool := (Z.of_nat sid <? 2 ^ 62)%Z && ((sid mod 4 =? 0) || (sid mod 4 =? match w with AtClient => 2 | AtServer => 3 end)).
Definition said_kind (w : side) (sid : nat) (t : list xev) : lk := kind_after (kind0 sid) (said w sid t).
Definition heard_kind (w : side) (sid : nat) (t : list xev) : lk := kind_after (kind0 sid) (heard w sid t).
Definition crit (k : lk) : bool := match k with Typed k => critical k | Untyped => false end.
Definition is_ctl (k : lk) : bool := match k with Typed Control => true | _ => false end.
Definition is_zero (u : unit3) : bool := match u with UType 0 => true | _ => false end.
Definition ctl_said (w : side) (t : list xev) : bool := existsb (fun e => match e with XSay v _ _ u _ => same_side v w && is_zero u | _ => false end) t.
Definition ctl_heard (w : side) (t : list xev) : bool := existsb (fun e => match e with XRead v _ _ u => same_side v w && is_zero u | _ => false end) t.
Definition bye_of (u : unit3) : list nat := match u with UFrame (FGoaway id) => [id] | _ => [] end.
Definition byes_said (w : side) (t : list xev) : list nat := flat_map (fun e => match e with XSay v _ _ u _ => if same_side v w then bye_of u else [] | _ => [] end) t.
Definition byes_heard (w : side) (t : list xev) : list nat := flat_map (fun e => match e with XRead v _ _ u => if same_side v w then bye_of u else [] | _ => [] end) t.
Definition is_set (u : unit3) : bool := match u with UFrame (FSettings _) => true | _ => false end.
Definition set_said (w : side) (t : list xev) : bool := existsb (fun e => match e with XSay v _ _ u _ => same_side v w && is_set u | _ => false end) t.
Definition no_push (f : frame) : bool := match f with FCancel _ | FPromise _ _ | FMaxPush _ => false | _ => true end.

(** The values of a SETTINGS frame: as said, and as taken by a reader,
    who may take any of the values of an identifier that is there twice. *)
Definition banned (i : nat) : bool := existsb (Nat.eqb i) [2; 3; 4; 5].
Definition clean (l : settings_list) : bool := forallb (fun p => negb (banned (fst p))) l.
Fixpoint nodupb (l : list nat) : bool := match l with [] => true | x :: r => negb (existsb (Nat.eqb x) r) && nodupb r end.
Definition takes_ (l : settings_list) (i v : nat) : bool := match values l i with [] => v =? 0 | vs => existsb (Nat.eqb v) vs end.
Definition announces (d e : nat) (l : settings_list) : bool := nodupb (map fst l) && clean l && takes_ l 1 d && takes_ l 7 e.
Definition adopts (c b : nat) (l : settings_list) : bool := clean l && takes_ l 1 c && takes_ l 7 b.

(** A unit that [v] writes on lane [sid], the [n]th there: [first] is that
    there is no control stream of [v]'s yet, [byes] the identifiers of its
    GOAWAY frames so far. *)
Definition frame_ok (v : side) (k : lk) (n : nat) (sets : settings_list -> bool) (byes : list nat) (f : frame) : bool :=
  match k with Typed k0 => placement (opposite v) k0 f && no_push f &&
    (if is_ctl k then match f with FSettings l => (n =? 1) && sets l | FGoaway id => negb (n =? 1) && (match v with AtServer => id mod 4 =? 0 | AtClient => true end) && forallb (Nat.leb id) byes | _ => negb (n =? 1) end else true)
  | Untyped => false end.
Definition unit_ok (v : side) (k : lk) (n : nat) (first : bool) (sets : settings_list -> bool) (byes : list nat) (u : unit3) : bool :=
  match u with
  | UType ty => match classify (fun _ => false) ty with Pushed => false | Control => first | _ => true end
  | UFrame f => frame_ok v k n sets byes f
  | _ => true end.

(** ** FS46: when a server may begin *)
Inductive timing := StreamG | ByteG | ReadG | DecodeG.
(** The request stream is there: something has come on it or on one that
    the client opens after it (RFC 9000 §2.1, §3.2). *)
Definition opened (i : nat) (c : list cev) : bool := existsb (fun e => match e with CX (XArrive AtClient j _) => (j mod 4 =? 0) && (i <=? j) | _ => false end) c.
Definition arrived (i : nat) (c : list cev) : bool := existsb (fun e => match e with CX (XArrive AtClient j _) => j =? i | _ => false end) c.
Definition taken_up (i : nat) (c : list cev) : bool := existsb (fun x => message_frame (snd x)) (heard AtServer i (xs c)).
Definition decoded (i : nat) (c : list cev) : bool := existsb (fun e => match e with CX (XDec AtServer (Deliver s _ _) _) => stream s =? i | _ => false end) c.
Definition need (r : timing) (i : nat) (c : list cev) : bool := match r with StreamG => true | ByteG => arrived i c | ReadG => arrived i c && taken_up i c | DecodeG => arrived i c && taken_up i c && decoded i c end.

(** [o]: whether its own SETTINGS are asked to be written before any frame
    of a message.  RFC 9114 has them sent "as soon as the transport is
    ready to send data" (§7.2.4.2); that this orders the writing on two
    streams is how it is read here, and [FSH3Order] has what hangs on it. *)
Definition say_ok (o : bool) (r : timing) (d e : nat) (w : side) (past : list cev) (sid : nat) (u : unit3) : bool := let t := xs past in
  lane_ok w sid && unit_ok w (said_kind w sid t) (len (said w sid t)) (negb (ctl_said w t)) (announces d e) (byes_said w t) u &&
  (if message_frame u then negb o || set_said w t else true) &&
  (if on_request sid then match w with
    | AtClient => negb (len (said w sid t) =? 0) || (len (byes_heard w t) =? 0)
    | AtServer => opened sid past && (if message_frame u then need r sid past else true) end else true).
Definition read_ok (c b : nat) (w : side) (past : list cev) (sid : nat) (u : unit3) : bool := let t := xs past in
  lane_ok (opposite w) sid && unit_ok (opposite w) (heard_kind w sid t) (len (heard w sid t)) (negb (ctl_heard w t)) (adopts c b) (byes_heard w t) u.
Inductive level := LMust | LShould.
Definition step_ok_ (o : bool) (v : level) (r : timing) (c b d e : nat) (w : side) (past : list cev) (x : cev) : bool := match x with
  | CX (XSay _ sid _ u _) => say_ok o r d e w past sid u
  | CX (XRead _ sid _ u) => read_ok c b w past sid u
  | CX (XFin _ sid) | CX (XReset _ sid) => lane_ok w sid && negb (crit (said_kind w sid (xs past)))
  | CX (XStop _ sid) | CEnd _ sid => lane_ok (opposite w) sid && negb (crit (heard_kind w sid (xs past)))
  | CX (XArrive v sid _) => lane_ok v sid
  | CX (XLeave _) => match v with LMust => true | LShould => negb (len (byes_said w (xs past)) =? 0) end
  | CX (XDec _ _ _) | CX (XRefuse _ _) | CDone _ _ => true end.
Abbreviation step_ok := (step_ok_ true).
Fixpoint each (f : list cev -> cev -> bool) (past l : list cev) : bool := match l with [] => true | e :: r => f past e && each f (past ++ [e]) r end.
Lemma each_app f a b : forall p, each f p (a ++ b) = each f p a && each f (p ++ a) b.
Proof. induction a as [|e a IH]; intros p; cbn [app each]; [now rewrite app_nil_r|]. rewrite IH, <- app_assoc, andb_assoc. reflexivity. Qed.
Lemma each_at f a e b : each f [] (a ++ e :: b) = true -> f a e = true.
Proof. rewrite each_app. cbn [app each]. rewrite !andb_true_iff. tauto. Qed.
Lemma each_wider f g l : (forall p e, f p e = true -> g p e = true) -> forall p, each f p l = true -> each g p l = true.
Proof. intros H. induction l as [|e l IH]; intros p; [reflexivity|]. cbn [each]. rewrite !andb_true_iff. intros [A B]. auto. Qed.

(** ** One end *)
(** [cfg w]: the table capacity and the number of blocked streams that [w]
    announces.  What it writes under is what it has read. *)
Definition config := side -> nat * nat.
Definition EndConf_ (o : bool) (v : level) (r : timing) (cfg : config) (w : side) (l : list cev) : Prop := let (d, e) := cfg w in
  exists c b, (exists p q o, Out p q c b w (xs l) o) /\ (exists p q i, In_ p q d e w (xs l) i) /\ Final w (xs l) /\ EarlyStatic w (xs l) /\ each (step_ok_ o v r c b d e w) [] l = true.
Abbreviation EndConf := (EndConf_ true).

Lemma early_front w a b : EarlyStatic w (a ++ b) -> EarlyStatic w a.
Proof. intros H t1 t2 E. apply (H t1 (t2 ++ b)). now rewrite E, app_assoc. Qed.
Lemma final_front w a b : Final w (a ++ b) -> Final w a.
Proof. intros F t1 t2 id f j txt blk E I. apply (F t1 (t2 ++ b) id f j txt blk); [now rewrite E, <- app_assoc|apply in_or_app; now left]. Qed.
Theorem end_front {ord : bool} v r cfg w a b : EndConf_ ord v r cfg w (a ++ b) -> EndConf_ ord v r cfg w a.
Proof.
  unfold EndConf_. destruct (cfg w) as [d e]. intros (c & bb & (p & q & o & O) & (p' & q' & i & I) & F & E & S). rewrite xs_app in O, I, F, E. rewrite each_app in S. apply andb_true_iff in S as [S _].
  exists c, bb. destruct (out_prefix _ _ _ _ _ _ _ _ O) as (o0 & O0). destruct (in_prefix _ _ _ _ _ _ _ _ I) as (i0 & I0). split; [eauto|]. split; [eauto|]. split; [exact (final_front _ _ _ F)|]. split; [exact (early_front _ _ _ E)|exact S].
Qed.

(** ** Wider and narrower *)
Definition rank (r : timing) : nat := match r with DecodeG => 0 | ReadG => 1 | ByteG => 2 | StreamG => 3 end.
Definition rle (a b : timing) : bool := rank a <=? rank b.
Definition lle (a b : level) : bool := match a, b with LMust, LShould => false | _, _ => true end.
Lemma rle_refl r : rle r r = true. Proof. destruct r; reflexivity. Qed.
Lemma lle_refl v : lle v v = true. Proof. destruct v; reflexivity. Qed.
Lemma need_wider r r' i c : rle r r' = true -> need r i c = true -> need r' i c = true.
Proof. destruct r, r'; try discriminate; intros _; cbn [need]; rewrite ?andb_true_iff; tauto. Qed.
Lemma step_wider {ord : bool} v v' r r' c b d e w p x : lle v v' = true -> rle r r' = true -> step_ok_ ord v r c b d e w p x = true -> step_ok_ ord v' r' c b d e w p x = true.
Proof.
  intros V R. destruct x as [x|u i|u i]; cbn [step_ok_]; auto. destruct x; auto.
  - unfold say_ok. cbv zeta. rewrite !andb_true_iff. intros [A B]. split; [exact A|]. destruct (on_request sid); [|exact B]. destruct w; [exact B|]. apply andb_true_iff in B as [B C]. rewrite B. cbn [andb]. destruct (message_frame u); [|exact C]. exact (need_wider _ _ _ _ R C).
  - destruct v, v'; first [discriminate V|auto].
Qed.
Theorem end_wider {ord : bool} v v' r r' cfg w l : lle v v' = true -> rle r r' = true -> EndConf_ ord v r cfg w l -> EndConf_ ord v' r' cfg w l.
Proof.
  intros V R. unfold EndConf_. destruct (cfg w) as [d e]. intros (c & b & O & I & F & E & S). exists c, b. do 4 (split; [assumption|]). refine (each_wider _ _ _ _ _ S). intros p x. now apply step_wider.
Qed.
(** The reading is the server's. *)
Theorem client_any {ord : bool} v r r' cfg l : EndConf_ ord v r cfg AtClient l -> EndConf_ ord v r' cfg AtClient l.
Proof.
  unfold EndConf_. destruct (cfg AtClient) as [d e]. intros (c & b & O & I & F & E & S). exists c, b. do 4 (split; [assumption|]). refine (each_wider _ _ _ _ _ S). intros p x. destruct x as [x|u i|u i]; auto.
Qed.

(** ** An end that uses no table *)
Lemma early_zero p q w t o : Out p q 0 0 w t o -> EarlyStatic w t.
Proof. intros O t1 t2 E _. rewrite E in O. destruct (out_prefix _ _ _ _ _ _ _ _ O) as (o1 & O1). eauto. Qed.
Definition gives_up (w : side) (t : list xev) : bool := existsb (fun e => match e with XDec v (Abandon _ _) _ => same_side v w | _ => false end) t.
Lemma final_by w t : gives_up w t = false -> Final w t.
Proof.
  intros G t1 t2 id f j txt blk E _. apply Bool.diff_true_false. rewrite <- G. symmetry. apply existsb_exists. exists (XDec w (Abandon id f) j). split; [rewrite E; apply in_or_app; right; now left|apply same_side_refl].
Qed.
Theorem end_static {ord : bool} v r w l cfg p q o p' q' i : cfg w = (0, 0) -> Out p q 0 0 w (xs l) o -> In_ p' q' 0 0 w (xs l) i -> gives_up w (xs l) = false -> each (step_ok_ ord v r 0 0 0 0 w) [] l = true -> EndConf_ ord v r cfg w l.
Proof. intros C O I G S. unfold EndConf_. rewrite C. exists 0, 0. split; [eauto|]. split; [eauto|]. split; [exact (final_by _ _ G)|]. split; [exact (early_zero _ _ _ _ _ O)|exact S]. Qed.
