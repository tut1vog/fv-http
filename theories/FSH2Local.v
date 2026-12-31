(** * FS-II-B, FS34 and FS35: what one end of an HTTP/2 connection owes,
      read off its own frames

    [HFXH2Into.Behaves] is HF's machine for one end: frames, field
    blocks and streams.  It says nothing of flow control, of SETTINGS or
    of the limit on streams (HSD-H2-05).  These are added here, each a
    function of the events of that end alone:

    - [own], [behaves_own]: the events of one end, and that its machine
      looks at no others;
    - [flow_of r]: flow control of what it sends, RFC 9113 §§5.2, 6.9,
      under a reading [r] of a negative window;
    - [ctl_of]: §3.4, its first frame is SETTINGS and so is the first it
      takes; §§4.2 and 6.5.2, no frame is larger than the other end has
      allowed; §5.1.2, no more streams are open than the other end has
      allowed; §6.5.2, the values of SETTINGS are valid; §6.5.3, no
      acknowledgement of what was not received;
    - [says_bye]: §6.8, "SHOULD always send a GOAWAY frame before closing
      a connection", by level.

    The readings, [reading_of]: [Lit], [Def] and [Len] are the three that
    D7 has; [Cau] is [FSWindow.caused], which is unresolved and is not
    [Formal].

    - [audit_def], [audit_lit], [audit_cau], [audit_len]: each is the
      reading of [HFH2DebtHistory], [FSWindow] or [HFH2FlowHistory];
      [run_def]: the log under [Def] is that of [HFH2DebtHistory.run];
    - [flow_mono]: what a stricter reading allows, a wider one allows,
      over the whole log of a connection.

    A frame that is a connection error is not read by an end that
    conforms: it refuses it ([HFXH2Free.IRefuse]).  Left out, and wider
    for it: whether an acknowledgement is ever sent (no finite run can
    lack it for good), the limits that an end sets on what it receives,
    PRIORITY, and server push.  No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2ControlSettings HFH2StateFlow HFH2Credit HFH2FlowHistory HFH2DebtHistory FSWindow HFXH2Unit HFXH2Wire HFXH2Free HFXH2Into.
From FvHttp Require Import HFH2Envelope.
From FvHttp Require HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** FS34: the events of one end *)
Definition own (who : endpoint) (t : list iev) : list iev := filter (by_ who) t.
Lemma own_app who a b : own who (a ++ b) = own who a ++ own who b. Proof. apply filter_app. Qed.
Lemma own_twice who t : own who (own who t) = own who t.
Proof. unfold own. induction t as [|e t IH]; [reflexivity|]. cbn [filter]. destruct (by_ who e) eqn:B; [cbn [filter]; rewrite B; now f_equal|exact IH]. Qed.
Theorem behaves_own pol limit who t : forall l, Behaves pol limit who (own who t) l <-> Behaves pol limit who t l.
Proof.
  unfold own. induction t as [|e t IH] using rev_ind; intros l; [reflexivity|]. rewrite filter_app. cbn [filter]. destruct (by_ who e) eqn:N.
  - split; intros B;
      (inversion B as [E|t0 l0 pc k c x q B0 F K U S E|t0 l0 pc k c x kept q B0 F K U S E|t0 l0 B0 E|t0 l0 B0 E|t0 l0 e0 B0 N0 E]; [first [destruct (filter (by_ who) t); discriminate E|destruct t; discriminate E]|..];
        apply app_inj_tail in E as [-> <-]; apply IH in B0; econstructor; eassumption).
  - rewrite app_nil_r, IH. split; intros B; [exact (Be_else _ _ _ _ _ _ B N)|].
    inversion B as [E|t0 l0 pc k c x q B0 F K U S E|t0 l0 pc k c x kept q B0 F K U S E|t0 l0 B0 E|t0 l0 B0 E|t0 l0 e0 B0 N0 E]; [destruct t; discriminate E|..];
      apply app_inj_tail in E as [-> <-]; try exact B0; cbn in N; rewrite is_end_same in N; discriminate N.
Qed.
(** The frame of these octets. *)
Definition cut (txt : bytes) : option (header * bytes) := match extract max_payload txt with Packet h pl [] => Some (h, pl) | _ => None end.
Definition frame_ev (e : iev) : option (way * header * bytes) :=
  match e with ISay _ txt _ => option_map (fun p => (Out, fst p, snd p)) (cut txt) | IRead _ txt _ _ => option_map (fun p => (In_, fst p, snd p)) (cut txt) | _ => None end.
Definition frames (l : list iev) : list (way * header * bytes) := flat_map (fun e => match frame_ev e with Some f => [f] | None => [] end) l.
Lemma frames_app a b : frames (a ++ b) = frames a ++ frames b. Proof. apply flat_map_app. Qed.

(** ** FS35: flow control, by reading *)
Inductive reading_of := Cau | Lit | Def | Len.
Definition Formal (r : reading_of) : Prop := r <> Cau.
Definition rank (r : reading_of) : nat := match r with Cau => 0 | Lit => 1 | Def => 2 | Len => 3 end.
Definition rle (a b : reading_of) : bool := rank a <=? rank b.
Local Open Scope Z_scope.
Definition rmark (r : reading_of) (m : marks) w e u : marks := match r with Cau => ltrack false m w e u | Lit => ltrack true m w e u | Def => track m u | Len => clear end.
Definition may_go (m : marks) e : bool := match e with Payload i _ _ => negb (m i) | _ => true end.
Lemma may_go_is m e : may_go m e = true <-> permitted m e.
Proof. destruct e; cbn; try tauto. now rewrite negb_true_iff. Qed.
Fixpoint raudit r live w old (m : marks) es : option (windows * Z * marks) :=
  match es with
  | [] => Some (w, old, m)
  | e :: rest => if may_go m e && stepb live w old e then let (u, mid) := after w old e in raudit r live u mid (rmark r m w e u) rest else None end.

Theorem audit_def live es : forall w old m, raudit Def live w old m es = audit live w old m es.
Proof. induction es as [|e es IH]; intros w old m; [reflexivity|]. cbn [raudit audit rmark]. unfold may_go. destruct (_ && _); [|reflexivity]. destruct (after w old e). apply IH. Qed.
Lemma audit_reading r held : (forall m w e u, rmark r m w e u = ltrack held m w e u) -> forall live es w old m v new n, raudit r live w old m es = Some (v, new, n) <-> reading live held w old m es v new n.
Proof.
  intros Q live es. induction es as [|e es IH]; intros w old m v new n; cbn [raudit].
  - split; [intros [= <- <- <-]; constructor|]. intros H. inversion H; subst. reflexivity.
  - split.
    + destruct (_ && _) eqn:C; [|discriminate]. apply andb_true_iff in C as [P S]. destruct (after w old e) as [u mid] eqn:A. intros E. rewrite Q in E. apply IH in E. econstructor; [now apply may_go_is|apply stepb_iff; eauto|exact E].
    + intros H. inversion H as [|? u mid ? ? ? ? P S R]; subst. apply stepb_iff in S as [S A]. apply may_go_is in P. rewrite P, S, <- A, Q. cbn [andb]. now apply IH.
Qed.
Theorem audit_lit live w old m es v new n : raudit Lit live w old m es = Some (v, new, n) <-> literal live w old m es v new n.
Proof. now apply audit_reading. Qed.
Theorem audit_cau live w old m es v new n : raudit Cau live w old m es = Some (v, new, n) <-> caused live w old m es v new n.
Proof. now apply audit_reading. Qed.
Theorem audit_len live es : forall w old v new, (exists n, raudit Len live w old clear es = Some (v, new, n)) <-> history live w old es v new.
Proof.
  induction es as [|e es IH]; intros w old v new; cbn [raudit rmark].
  - split; [intros (n & [= <- <- _]); constructor|]. intros H. inversion H; subst. now exists clear.
  - replace (may_go clear e) with true by (destruct e; reflexivity). cbn [andb]. split.
    + intros (n & E). destruct (stepb live w old e) eqn:S; [|discriminate E]. destruct (after w old e) as [u mid] eqn:A. econstructor; [apply stepb_iff; eauto|]. apply IH. eauto.
    + intros H. inversion H as [|? u mid ? ? ? S R]; subst. apply stepb_iff in S as [S A]. rewrite S, <- A. now apply IH.
Qed.

(** *** The log of a connection *)
Definition rframe r (s : sender) (w : way) (h : header) (pl : bytes) : outcome :=
  if closes w h then Fine (Sender (without (Z.to_nat (sid h)) (sending s)) (used s) (window s) (setting s) (mark s))
  else match observed w h pl with
  | [Increase i n as e] =>
      if spoils (window s) (sending s) e then Fine (Sender (without i (sending s)) (used s) (window s) (setting s) (mark s))
      else match raudit r (sending s) (window s) (setting s) (mark s) (filter (relevant (sending s)) [e]) with
           | Some (v, new, n) => Fine (Sender (sending s) (used s) v new n) | None => PeerFault end
  | es =>
      match raudit r (sending s) (window s) (setting s) (mark s) es with
      | Some (v, new, n) => Fine (Sender (match es with [e] => match finishes e with Some i => without i (sending s) | None => sending s end | _ => sending s end) (used s) v new n)
      | None => match w with Out => Breach | In_ => PeerFault end end
  end.
Theorem rframe_def s w h pl : rframe Def s w h pl = one_item s (Frame w h pl).
Proof. unfold rframe. cbn [one_item]. destruct (closes w h); [reflexivity|]. destruct (observed w h pl) as [|[] [|]]; rewrite ?audit_def; reflexivity. Qed.
(** HEADERS of the client opens the stream: a second one there is a
    trailer section. *)
Definition opener who (w : way) (h : header) : bool := (kind h =? 1) && match who, w with Client, Out | Server, In_ => true | _, _ => false end.
Definition newly who (s : sender) w h : bool := opener who w h && negb (Nat.eqb (Z.to_nat (sid h)) 0) && negb (existsb (Nat.eqb (Z.to_nat (sid h))) (used s)).
Definition opened_at (s : sender) i : sender := Sender (i :: sending s) (i :: used s) (put (window s) i (setting s)) (setting s) (fun j => if Nat.eqb j i then false else mark s j).
Definition fstep r who (s : sender) (f : way * header * bytes) : outcome := let '(w, h, pl) := f in rframe r (if newly who s w h then opened_at s (Z.to_nat (sid h)) else s) w h pl.
Fixpoint frun r who (s : sender) (l : list (way * header * bytes)) : outcome := match l with [] => Fine s | f :: l => match fstep r who s f with Fine u => frun r who u l | o => o end end.
Definition flow_of r who (l : list iev) : bool := match frun r who fresh (frames l) with Fine _ => true | _ => false end.

(** The same as a log of [HFH2DebtHistory]. *)
Fixpoint log who (s : sender) (l : list (way * header * bytes)) : list HFH2DebtHistory.item := match l with [] => []
  | (w, h, pl) :: l => (if newly who s w h then [Opens (Z.to_nat (sid h))] else []) ++ Frame w h pl :: match fstep Def who s (w, h, pl) with Fine u => log who u l | _ => [] end end.
Theorem run_def who l : forall s, frun Def who s l = run s (log who s l).
Proof.
  induction l as [|[[w h] pl] l IH]; intros s; [reflexivity|]. cbn [frun log].
  assert (E : fstep Def who s (w, h, pl) = one_item (if newly who s w h then opened_at s (Z.to_nat (sid h)) else s) (Frame w h pl)) by (cbn [fstep]; apply rframe_def).
  destruct (newly who s w h) eqn:N.
  - assert (Q : one_item s (Opens (Z.to_nat (sid h))) = Fine (opened_at s (Z.to_nat (sid h)))).
    { cbn [one_item]. unfold newly in N. apply andb_true_iff in N as [N N2]. apply andb_true_iff in N as [_ N1]. apply negb_true_iff in N1, N2. rewrite N1, N2. reflexivity. }
    cbn [app run]. rewrite Q. rewrite <- E. destruct (fstep Def who s (w, h, pl)) as [u| | |]; [apply IH|reflexivity..].
  - cbn [app run]. rewrite <- E. destruct (fstep Def who s (w, h, pl)) as [u| | |]; [apply IH|reflexivity..].
Qed.
Theorem flow_complies who l : flow_of Def who l = true -> sender_complies fresh (log who fresh (frames l)).
Proof.
  unfold flow_of. rewrite run_def. intros F. split; [split; [exact start_agrees|split; [cbn; lia|apply incl_refl]]|]. destruct (run _ _); try discriminate F. split; discriminate.
Qed.

(** *** Wider readings *)
Record Eased (s s' : sender) : Prop := { ea_live : sending s' = sending s; ea_used : used s' = used s; ea_win : window s' = window s; ea_set : setting s' = setting s; ea_mark : covers (mark s) (mark s') }.
Lemma covers_refl m : covers m m. Proof. intros i H. exact H. Qed.
Lemma eased_refl s : Eased s s. Proof. constructor; auto using covers_refl. Qed.
Lemma covers_trans a b c : covers a b -> covers b c -> covers a c. Proof. intros A B i H. exact (A i (B i H)). Qed.
Lemma covers_len a : covers a clear. Proof. intros i H. discriminate H. Qed.
Lemma covers_mark r r' l m w e u : rle r r' = true -> covers l m -> covers (rmark r l w e u) (rmark r' m w e u).
Proof.
  intros L C.
  assert (Same : forall held, covers (ltrack held l w e u) (ltrack held m w e u)).
  { intros held i H. unfold ltrack in *. apply orb_true_iff in H as [H|H]; [now rewrite H|]. apply andb_true_iff in H as [M R]. rewrite (C _ M), R. apply orb_true_r. }
  assert (T : covers (track l u) (track m u)).
  { intros i H. unfold track in *. apply owes_true in H. apply owes_true. destruct H as [H|[H B]]; [now left|right; split; [exact H|exact (C _ B)]]. }
  destruct r, r'; try discriminate L; cbn [rmark]; auto using covers_len, covers_track, covers_held.
Qed.
Lemma audit_mono r r' live es : rle r r' = true -> forall w old l m, covers l m -> forall v new n, raudit r live w old l es = Some (v, new, n) -> exists n', raudit r' live w old m es = Some (v, new, n') /\ covers n n'.
Proof.
  intros L. induction es as [|e es IH]; intros w old l m C v new n E; cbn [raudit] in *; [injection E as <- <- <-; eauto|].
  destruct (_ && _) eqn:G; [|discriminate E]. apply andb_true_iff in G as [P S]. rewrite S. apply may_go_is, (covers_permitted _ _ _ C), may_go_is in P. rewrite P. cbn [andb]. destruct (after w old e) as [u mid]. exact (IH _ _ _ _ (covers_mark _ _ _ _ _ _ _ L C) _ _ _ E).
Qed.
Lemma frame_mono r r' s s' w h pl u : rle r r' = true -> Eased s s' -> rframe r s w h pl = Fine u -> exists u', rframe r' s' w h pl = Fine u' /\ Eased u u'.
Proof.
  intros L [A B C D M] E. unfold rframe in *. rewrite A, B, C, D. destruct (closes w h); [injection E as <-; eexists; split; [reflexivity|constructor; auto]|].
  assert (G : forall es f x, match raudit r (sending s) (window s) (setting s) (mark s) es with Some (v, new, n) => Fine (Sender f (used s) v new n) | None => x end = Fine u -> (forall z, x <> Fine z) ->
     exists u', match raudit r' (sending s) (window s) (setting s) (mark s') es with Some (v, new, n) => Fine (Sender f (used s) v new n) | None => x end = Fine u' /\ Eased u u').
  { intros es f x E' Nx. destruct (raudit r _ _ _ _ es) as [[[v new] n]|] eqn:R; [|destruct (Nx _ E')]. injection E' as <-. destruct (audit_mono _ _ _ _ L _ _ _ _ M _ _ _ R) as (n' & -> & C'). eexists. split; [reflexivity|]. constructor; auto. }
  assert (N : forall z, match w with Out => Breach | In_ => PeerFault end <> Fine z) by (intros z; destruct w; discriminate).
  destruct (observed w h pl) as [|[i n|z|i q fin] [|e' es]]; try (apply (G _ _ _ E N)); [exact (G [] _ _ E N)|].
  destruct (spoils _ _ _); [injection E as <-; eexists; split; [reflexivity|constructor; auto]|]. apply (G _ _ _ E). discriminate.
Qed.
Theorem flow_mono r r' who : rle r r' = true -> forall l s s' u, Eased s s' -> frun r who s l = Fine u -> exists u', frun r' who s' l = Fine u' /\ Eased u u'.
Proof.
  intros L. induction l as [|[[w h] pl] l IH]; intros s s' u M E; cbn [frun] in *; [injection E as <-; eauto|].
  destruct (fstep r who s (w, h, pl)) as [v| | |] eqn:F; try discriminate E. cbn [fstep] in F.
  assert (N : newly who s' w h = newly who s w h) by (unfold newly; now rewrite (ea_used _ _ M)).
  assert (M' : Eased (if newly who s w h then opened_at s (Z.to_nat (sid h)) else s) (if newly who s w h then opened_at s' (Z.to_nat (sid h)) else s')).
  { destruct (newly who s w h); [|exact M]. destruct M as [A B C D Q]. unfold opened_at. constructor; cbn; try congruence. intros i. destruct (Nat.eqb i _); auto. }
  destruct (frame_mono _ _ _ _ _ _ _ _ L M' F) as (v' & F' & M2). cbn [fstep]. rewrite N, F'. exact (IH _ _ _ M2 E).
Qed.
Corollary flow_wider r r' who l : rle r r' = true -> flow_of r who l = true -> flow_of r' who l = true.
Proof. unfold flow_of. intros L F. destruct (frun r who fresh (frames l)) as [u| | |] eqn:E; try discriminate F. destruct (flow_mono _ _ _ L _ _ _ _ (eased_refl _) E) as (u' & -> & _). reflexivity. Qed.
Lemma frun_app r who a b : forall s, frun r who s (a ++ b) = match frun r who s a with Fine u => frun r who u b | o => o end.
Proof. induction a as [|f a IH]; intros s; [reflexivity|]. cbn [app frun]. destruct (fstep r who s f); auto. Qed.

(** ** SETTINGS, the size of a frame, the number of streams *)
(** [c_live]: the streams that this end has opened and that are not
    closed, with which of the two sides has ended. *)
Record ctl := Ctl {
  c_theirs : settings;        (* what the other end has said that it takes *)
  c_mine : settings;          (* what this end has said *)
  c_began : bool;             (* it has said its first SETTINGS *)
  c_heard : bool;             (* it has taken the other's first SETTINGS *)
  c_owed : nat;               (* SETTINGS taken and not yet acknowledged *)
  c_live : list (nat * (bool * bool)) }.
Definition ctl0 := Ctl HFH2ControlSettings.initial HFH2ControlSettings.initial false false 0 [].
Definition plain_settings h := (kind h =? 4) && negb (ack h).
Definition ended (w : way) (h : header) : bool := ((kind h =? 0) || (kind h =? 1)) && flag h 0.
Definition half (w : way) (h : header) (l : list (nat * (bool * bool))) : list (nat * (bool * bool)) :=
  let i := Z.to_nat (sid h) in
  if kind h =? 3 then filter (fun x => negb (Nat.eqb (fst x) i)) l
  else if ended w h then filter (fun x => negb (fst (snd x) && snd (snd x))) (map (fun x => if Nat.eqb (fst x) i then (fst x, match w with Out => (true, snd (snd x)) | In_ => (fst (snd x), true) end) else x) l)
  else l.
Definition room (s : settings) (n : nat) : bool := match concurrent (HFH2ControlSettings.peer s) with Some m => Z.of_nat (S n) <=? m | None => true end.
Definition cstep who (seen : list nat) (c : ctl) (f : way * header * bytes) : option ctl :=
  let '(w, h, pl) := f in
  let i := Z.to_nat (sid h) in
  match w with
  | Out =>
      if (c_began c || plain_settings h) && (size h <=? max_frame (HFH2ControlSettings.peer (c_theirs c))) then
        if plain_settings h then
          match parameters pl with
          | Some ps => match apply_all who (c_mine c) ps with Applied m => Some (Ctl (c_theirs c) m true (c_heard c) (c_owed c) (c_live c)) | ConnectionFailure _ => None end
          | None => None end
        else if kind h =? 4 then match c_owed c with S n => Some (Ctl (c_theirs c) (c_mine c) true (c_heard c) n (c_live c)) | O => None end
        else if opener who Out h && negb (existsb (Nat.eqb i) seen) then
          if room (c_theirs c) (length (c_live c)) then Some (Ctl (c_theirs c) (c_mine c) true (c_heard c) (c_owed c) (half w h ((i, (false, false)) :: c_live c))) else None
        else Some (Ctl (c_theirs c) (c_mine c) true (c_heard c) (c_owed c) (half w h (c_live c)))
      else None
  | In_ =>
      if c_heard c || plain_settings h then
        if plain_settings h then
          match parameters pl with
          | Some ps => match apply_all (other who) (c_theirs c) ps with Applied m => Some (Ctl m (c_mine c) (c_began c) true (S (c_owed c)) (c_live c)) | ConnectionFailure _ => None end
          | None => None end
        else Some (Ctl (c_theirs c) (c_mine c) (c_began c) true (c_owed c) (half w h (c_live c)))
      else None
  end.
Fixpoint crun who (seen : list nat) (c : ctl) (l : list (way * header * bytes)) : option ctl :=
  match l with
  | [] => Some c
  | f :: l => match cstep who seen c f with
              | Some d => crun who (if opener who (fst (fst f)) (snd (fst f)) then Z.to_nat (sid (snd (fst f))) :: seen else seen) d l
              | None => None end end.
Definition ctl_of who (l : list iev) : bool := match crun who [] ctl0 (frames l) with Some _ => true | None => false end.

(** ** By level *)
Inductive level := LMust | LShould.
Definition lle a b : bool := match a, b with LMust, LShould => false | _, _ => true end.
Definition is_bye (e : iev) : bool := match e with ISay _ _ (Some (_, Bye _)) => true | _ => false end.
Fixpoint says_bye (said : bool) (l : list iev) : bool :=
  match l with
  | [] => true
  | e :: l => (match e with IStop _ | ILeave _ => said | _ => true end) && says_bye (said || is_bye e) l end.
Definition level_of (v : level) (l : list iev) : bool := match v with LMust => true | LShould => says_bye false l end.
Lemma level_wider a b l : lle a b = true -> level_of a l = true -> level_of b l = true.
Proof. destruct a, b; try discriminate; cbn; auto. Qed.
