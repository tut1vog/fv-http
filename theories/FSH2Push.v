(** * FS-VI-A, FS99 to FS101: HTTP/2 connections with server push, by the
      rules of RFC 9113

    [SKH2Push.PConf] is a connection on which the server promises.  It is
    wider than the RFC in three places, which its own text lists.  Here the
    rules that are missing are put next to it, each on the events of one
    end, and the rest of [PConf] is taken as it is.

    SETTINGS (§§6.5.2, 6.6):
    - [Off]: whatever the server may have applied of the client's SETTINGS
      by now, ENABLE_PUSH is 0;  [Refuses]: then the client takes no
      PUSH_PROMISE;
    - [never_off]: on a connection whose two ends conform in the sense of
      [PConf] this rule is never broken: the acknowledgement comes after
      every promise that was made before the SETTINGS were applied.  So
      it is a rule of the client alone, and removes no connection.

    GOAWAY (§6.8), "MUST NOT open additional streams": [opening] has the two
    readings of it for a stream of the server: PUSH_PROMISE opens it, or its
    first HEADERS.  [Halts].

    Messages (§8.4): [Heeds]: of a promise that is not one by what the
    client knows, the client uses nothing.  [cut_quiet]: once the
    server has said RST_STREAM, or has read the client's, it says nothing
    on that stream;  [done_quiet]:
    nor after the end of the response.

    [PushConf21]: all of it.  [pushconf_wide]: it is within [PConf21], so
    what was shown of that holds.  [pushconf_front]: beginnings conform.
    [pushconf_old] (FS101): where nothing is promised, it is
    [FSH2Entry.MessageConf21].  [push_servers]: and the connections are those
    of servers that conform whatever the client does.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import FSEarly Bytes Spec HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2DebtHistory HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Into TRFreeTwo TRFreeRun TRUnits2 TRMade2 FSH2Local FSH2Conf FSH2Msg FSH2Seen FSH2Entry SKH2Push SKH2PushDuty.
From FvHttp Require HFH2Frames HFH2Envelope HFHpack HFH2Fields HFH2Message FSH2Use.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Promise_ q fs := (HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Promise q) fs)).
Local Abbreviation ownt := FSH2Local.own.

(** ** FS99: the SETTINGS of the client *)
Definition sets_of (l : list (bytes * meaning)) : list bytes := flat_map (fun p => match cut (fst p) with Some (h, pl) => if plain_settings h then [pl] else [] | None => [] end) l.
Definition acks_of (l : list (bytes * meaning)) : nat := len (flat_map (fun p => match cut (fst p) with Some (h, _) => if negb (plain_settings h) && (HFH2Envelope.kind h =? 4)%Z then [tt] else [] | None => [] end) l).
Lemma sets_app a b : sets_of (a ++ b) = sets_of a ++ sets_of b. Proof. apply flat_map_app. Qed.
Lemma acks_app a b : acks_of (a ++ b) = acks_of a + acks_of b. Proof. unfold acks_of. now rewrite flat_map_app, length_app. Qed.
Lemma sets_one tx x : sets_of [(tx, x)] = match cut tx with Some (h, pl) => if plain_settings h then [pl] else [] | None => [] end.
Proof. cbn. destruct (cut tx) as [[h pl]|]; [destruct (plain_settings h)|]; reflexivity. Qed.
Lemma acks_one tx x : acks_of [(tx, x)] = match cut tx with Some (h, _) => if negb (plain_settings h) && (HFH2Envelope.kind h =? 4)%Z then 1 else 0 | None => 0 end.
Proof. unfold acks_of. cbn. destruct (cut tx) as [[h pl]|]; [destruct (negb _ && _)|]; reflexivity. Qed.
Lemma none_said : sets_of [] = [] /\ acks_of [] = 0. Proof. split; reflexivity. Qed.
Definition next_ (s : settings) (pl : bytes) : settings := match parameters pl with Some ps => match apply_all Client s ps with Applied m => m | ConnectionFailure _ => s end | None => s end.
(** ENABLE_PUSH after these SETTINGS of the client. *)
Definition pushes (l : list bytes) : bool := (push (HFH2ControlSettings.peer (fold_left next_ l HFH2ControlSettings.initial)) =? 1)%Z.
Definition Off (l : list iev) : Prop := forall k, acks_of (iread Client l) <= k <= len (sets_of (isaid Client l)) -> pushes (firstn k (sets_of (isaid Client l))) = false.
Definition takes_promise (e : iev) : bool := match e with IRead Client txt _ _ => match cut txt with Some (h, _) => (HFH2Envelope.kind h =? 5)%Z | None => false end | _ => false end.
Definition Refuses (l : list iev) : Prop := forall a e b, l = a ++ e :: b -> takes_promise e = true -> ~ Off a.

(** What a server has applied, and what it still has to acknowledge. *)
Lemma cstep_sets seen c w h pl d : cstep Server seen c (w, h, pl) = Some d ->
  c_theirs d = (match w with In_ => if plain_settings h then next_ (c_theirs c) pl else c_theirs c | Out => c_theirs c end) /\
  c_owed d + (match w with Out => if negb (plain_settings h) && (HFH2Envelope.kind h =? 4)%Z then 1 else 0 | In_ => 0 end) = c_owed c + (match w with In_ => if plain_settings h then 1 else 0 | Out => 0 end).
Proof.
  unfold cstep. destruct w.
  - destruct (_ && _); [|discriminate]. destruct (plain_settings h); cbn [negb andb].
    + destruct (parameters pl) as [ps|]; [|discriminate]. destruct (apply_all _ _ _); [|discriminate]. intros [= <-]. cbn. split; [reflexivity|lia].
    + destruct (HFH2Envelope.kind h =? 4)%Z; [destruct (c_owed c); [discriminate|]; intros [= <-]; cbn; split; [reflexivity|lia]|].
      destruct (_ && _); [destruct (room _ _); [|discriminate]|]; intros [= <-]; cbn; (split; [reflexivity|lia]).
  - destruct (_ || _); [|discriminate]. destruct (plain_settings h).
    + unfold next_. destruct (parameters pl) as [ps|]; [|discriminate]. change (other Server) with Client. destruct (apply_all _ _ _); [|discriminate]. intros [= <-]. cbn. split; [reflexivity|lia].
    + intros [= <-]. cbn. split; [reflexivity|lia].
Qed.
Lemma pcstep_sets seen res c e w h pl d : pcstep Server seen res c e (w, h, pl) = Some d -> (opens_promise e = true -> may_push Server c = true) /\
  c_theirs d = (match w with In_ => if plain_settings h then next_ (c_theirs c) pl else c_theirs c | Out => c_theirs c end) /\
  c_owed d + (match w with Out => if negb (plain_settings h) && (HFH2Envelope.kind h =? 4)%Z then 1 else 0 | In_ => 0 end) = c_owed c + (match w with In_ => if plain_settings h then 1 else 0 | Out => 0 end).
Proof.
  unfold pcstep. destruct (opens_promise e), (may_push Server c); cbn [andb negb]; try discriminate; intros H; (split; [auto|]); destruct (starts_push w h res); try (exact (cstep_sets _ _ _ _ _ _ H)); (destruct (room _ _); [|discriminate H]); exact (cstep_sets _ _ _ _ _ _ H).
Qed.
Lemma pctl_sets l : Forall (fun e => HFXH2Into.by_ Server e = true) l -> forall seen res c d, pctl_run Server seen res c l = Some d ->
  c_theirs d = fold_left next_ (sets_of (iread Server l)) (c_theirs c) /\ c_owed d + acks_of (isaid Server l) = c_owed c + len (sets_of (iread Server l)).
Proof.
  induction 1 as [|e l B F IH]; intros seen res c d E; [injection E as <-; split; [reflexivity|cbn; lia]|]. change (e :: l) with ([e] ++ l). rewrite iread_app, isaid_app, sets_app, acks_app, fold_left_app, length_app. cbn [pctl_run] in E.
  destruct (frame_ev e) as [[[w h] pl]|] eqn:Fe.
  - destruct (pcstep _ _ _ _ _ _) as [c1|] eqn:P; [|discriminate E]. destruct (IH _ _ _ _ E) as [-> Ow]. apply pcstep_sets in P as (_ & P1 & P2).
    destruct e as [w0 tx x|w0 m|w0 m|w0 tx x kp|w0 y|w0|w0 b|w0]; try discriminate Fe; cbn in B; cbn [frame_ev] in Fe; destruct (cut tx) as [[h' pl']|] eqn:Cu; try discriminate Fe; cbn in Fe; injection Fe as <- <- <-;
      cbn [isaid iread flat_map]; rewrite B; cbn [app]; rewrite ?sets_one, ?acks_one, ?(proj1 none_said), ?(proj2 none_said), ?Cu.
    + cbn [fold_left List.length]. rewrite P1. split; [reflexivity|]. lia.
    + rewrite P1. destruct (plain_settings h'); cbn [fold_left app List.length]; (split; [reflexivity|lia]).
  - destruct (IH _ _ _ _ E) as [-> Ow]. destruct e as [w0 tx x|w0 m|w0 m|w0 tx x kp|w0 y|w0|w0 b|w0]; try (cbn; split; [reflexivity|lia]); cbn in B; cbn [frame_ev] in Fe; (destruct (cut tx) as [[h' pl']|] eqn:Cu; [discriminate Fe|]);
      cbn [isaid iread flat_map]; rewrite B; cbn [app]; rewrite ?sets_one, ?acks_one, ?(proj1 none_said), ?(proj2 none_said), ?Cu; cbn; (split; [reflexivity|lia]).
Qed.
Lemma pctl_at who a e b : forall seen res c d, pctl_run who seen res c (a ++ e :: b) = Some d -> exists c1, pctl_run who seen res c a = Some c1 /\ (opens_promise e = true -> may_push who c1 = true).
Proof.
  induction a as [|x a IH]; intros seen res c d E; cbn [app pctl_run] in *.
  - exists c. split; [reflexivity|]. intros O. unfold opens_promise in O. destruct (frame_ev e) as [[[w h] pl]|] eqn:F; [|discriminate O]. unfold pcstep in E. unfold opens_promise in E at 1. rewrite F, O in E. destruct (may_push who c); [reflexivity|discriminate E].
  - destruct (frame_ev x) as [[[w h] pl]|]; [|exact (IH _ _ _ _ E)]. destruct (pcstep _ _ _ _ _ _) as [c1|]; [exact (IH _ _ _ _ E)|discriminate E].
Qed.

Section Conn.
Variables (v : endpoint -> level) (r : endpoint -> reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> Z).
Theorem never_off t : PConf v r pol limit t -> Refuses t.
Proof.
  intros C a e b -> T O. change (e :: b) with ([e] ++ b) in C. rewrite app_assoc in C. apply pconf_front in C. destruct e as [w tx x|w m|w m|w txt x kp|w y|w|w b0|w]; try discriminate T. destruct w; [|discriminate T]. cbn [takes_promise] in T.
  pose proof (pconf_consistent _ _ _ _ _ C Client) as Co. unfold Consistent in Co. rewrite iread_app, isaid_app in Co. cbn [iread isaid flat_map is_end app other] in Co. rewrite app_nil_r in Co.
  assert (Es : isaid Server a = iread Client a ++ (txt, x) :: skipn (len (iread Client a ++ [(txt, x)])) (isaid Server a)) by (rewrite <- (firstn_skipn (len (iread Client a ++ [(txt, x)])) (isaid Server a)) at 1; rewrite <- Co, <- app_assoc; reflexivity).
  apply said_at in Es as (c1 & c2 & Ea & E1). subst a. clear Co. apply pconf_front in C. pose proof C as (_ & Cs). destruct (Cs Server) as (_ & _ & D & _). unfold pctl_of in D. rewrite FSH2Local.own_app in D. cbn [ownt filter HFXH2Into.by_ is_end] in D. fold (ownt Server c2) in D.
  destruct (pctl_run _ _ _ _ _) as [d|] eqn:E; [|discriminate D]. clear D. apply pctl_at in E as (d1 & E & M).
  assert (Mp : may_push Server d1 = true). { apply M. unfold opens_promise. cbn [frame_ev]. destruct (cut txt) as [[h pl]|]; [exact T|discriminate T]. } clear M.
  assert (Fo : Forall (fun e => HFXH2Into.by_ Server e = true) (ownt Server c1)) by (apply Forall_forall; intros e I; apply filter_In in I; tauto).
  destruct (pctl_sets _ Fo _ _ _ _ E) as [Th Ow]. rewrite isaid_own, iread_own in *. cbn [c_theirs c_owed ctl0] in Th, Ow.
  pose proof (pconf_consistent _ _ _ _ _ C Server) as Co. unfold Consistent in Co. change (other Server) with Client in Co. change (ISay Server txt x :: c2) with ([ISay Server txt x] ++ c2) in Co, O. rewrite !isaid_app, !iread_app in Co.
  pose proof (pconf_consistent _ _ _ _ _ (pconf_front _ _ _ _ _ _ C) Server) as C1. unfold Consistent in C1. change (other Server) with Client in C1.
  set (ks := sets_of (iread Server c1)) in *. assert (Pre : exists z, sets_of (isaid Client (c1 ++ [ISay Server txt x] ++ c2)) = ks ++ z).
  { rewrite isaid_app, sets_app. unfold ks. rewrite C1. eexists. rewrite <- (firstn_skipn (len (iread Server c1)) (isaid Client c1)) at 1. rewrite sets_app, <- app_assoc. reflexivity. }
  destruct Pre as (z & Pre). unfold Off in O. rewrite Pre in O. specialize (O (len ks)). rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in O.
  change (ISay Server txt x :: c2) with ([ISay Server txt x] ++ c2) in E1. rewrite <- E1 in O. rewrite length_app in O. assert (F : pushes ks = false) by (apply O; lia). unfold may_push in Mp. rewrite Th in Mp. unfold pushes in F. congruence.
Qed.
End Conn.

(** ** FS99: GOAWAY *)
(** What opens a stream of the server. *)
Inductive opening := ByPromise | ByHeaders.
Definition Told_bye (l : list iev) : Prop := exists txt i g kp, In (IRead Server txt (Some (i, Bye g)) kp) l.
Definition head_on (q : nat) (e : iev) : bool := match e with ISay Server txt _ => match cut txt with Some (h, _) => (HFH2Envelope.kind h =? 1)%Z && Nat.eqb (Z.to_nat (HFH2Envelope.sid h)) q | None => false end | _ => false end.
Definition Halts (o : opening) (l : list iev) : Prop := match o with
  | ByPromise => forall a e b, l = a ++ e :: b -> opens_promise e = true -> ~ Told_bye a
  | ByHeaders => forall a e b q, l = a ++ e :: b -> head_on q e = true -> Promised q a -> (forall e', In e' a -> head_on q e' = false) -> ~ Told_bye a end.
Lemma halts_front o a b : Halts o (a ++ b) -> Halts o a.
Proof. destruct o; [intros H x e y -> | intros H x e y q ->]; [apply (H x e (y ++ b))|apply (H x e (y ++ b) q)]; now rewrite <- app_assoc. Qed.
Lemma refuses_front a b : Refuses (a ++ b) -> Refuses a.
Proof. intros H x e y ->. apply (H x e (y ++ b)). now rewrite <- app_assoc. Qed.
Lemma halts_old o t : Pushless t -> Halts o t.
Proof.
  intros P. destruct o.
  - intros a e b -> O. destruct (P e) as [_ Q]; [apply in_or_app; right; now left|congruence].
  - intros a e b q -> _ (i & txt & fs & I). destruct (P _ (in_or_app _ _ _ (or_introl I))) as [Q _]. discriminate Q.
Qed.

(** ** FS100: refusal, abort and end *)
Lemma promise_off who d (b : book) q j t : advance who (view b q) d Reserve = Some t -> view b j <> Idle -> view (write b q t) j = view b j \/ view (write b q t) j = Closed.
Proof. intros A N. apply TRTurn2.view_other. intros ->. destruct (view b q); try discriminate A. now apply N. Qed.
Section Any.
Variables (pol : HFHpack.policy) (limit : Z) (who : endpoint).
Lemma wended_stays p i x q j : Speaks who p i x q -> Ended (view (p_book p) j) -> Ended (view (p_book q) j) /\ on_ j (Some (i, x)) = [].
Proof.
  intros S E. destruct S as [t (op & Op & A & _) _|g _ ->]; [|split; [exact E|reflexivity]]. cbn [moved p_book]. destruct (Nat.eq_dec j i) as [->|N].
  - rewrite write_here. destruct E as [E|E]; rewrite E in A; destruct x as [[[f|pr] fs|f d z|]| |g]; cbn in Op; try discriminate Op; injection Op as <-; cbn in A; try discriminate A. injection A as <-. split; [now right|reflexivity].
  - split; [|exact (on_other _ _ _ N)]. destruct (TRTurn2.view_other (p_book p) i t j N) as [-> | ->]; [exact E|now right].
Qed.
Lemma wended_learns p i x kept q j : Learns who p i x kept q -> Ended (view (p_book p) j) -> Ended (view (p_book q) j).
Proof.
  intros L E. destruct L as [t (op & Op & A & _)| |]; [|exact E|exact E]. cbn [moved p_book]. destruct (Nat.eq_dec j i) as [->|N].
  - rewrite write_here. destruct E as [E|E]; rewrite E in A; destruct x as [[[f|pr] fs|f d z|]| |g]; cbn in Op; try discriminate Op; injection Op as <-; cbn in A; try discriminate A; injection A as <-; try destruct f; cbn; unfold Ended; auto.
  - destruct (TRTurn2.view_other (p_book p) i t j N) as [-> | ->]; [exact E|now right].
Qed.
Lemma wsays_end p i x q j : Speaks who p i x q -> finished (on_ j (Some (i, x))) = true -> Ended (view (p_book q) j).
Proof.
  intros S F. destruct (Nat.eq_dec j i) as [->|N]; [|rewrite (on_other _ _ _ N) in F; discriminate F]. destruct S as [t (op & Op & A & _) _|g _ ->]; [|discriminate F]. cbn [moved p_book]. rewrite write_here.
  destruct x as [[[f|pr] fs|f d z|]| |g]; cbn in F; try discriminate F; rewrite Nat.eqb_refl in F; cbn in F; rewrite orb_false_r in F; subst f; cbn in Op; injection Op as <-; destruct (view (p_book p) i); cbn in A; try discriminate A; try (destruct who; cbn in A; try discriminate A); injection A as <-; unfold Ended; cbn; auto.
Qed.
Lemma pended_says p i x q j : PSpeaks who p i x q -> Ended (view (p_book p) j) -> Ended (view (p_book q) j) /\ on_ j (Some (i, x)) = [].
Proof.
  intros [q0 S|q0 fs -> -> _ _ (A & _)] E; [exact (wended_stays _ _ _ _ _ S E)|]. split; [|reflexivity]. cbn [moved p_book]. destruct (promise_off _ _ _ _ j _ A) as [->| ->]; [destruct E as [->| ->]; discriminate|exact E|now right].
Qed.
Lemma pended_learns p i x kept q j : PLearns who p i x kept q -> Ended (view (p_book p) j) -> Ended (view (p_book q) j).
Proof.
  intros [k q0 _ L|q0 fs -> _ _ _ (A & _)] E; [exact (wended_learns _ _ _ _ _ _ L E)|]. cbn [moved p_book]. destruct (promise_off _ _ _ _ j _ A) as [->| ->]; [destruct E as [->| ->]; discriminate|exact E|now right].
Qed.
Lemma psays_end p i x q j : PSpeaks who p i x q -> finished (on_ j (Some (i, x))) = true -> Ended (view (p_book q) j).
Proof. intros [q0 S|q0 fs _ -> _ _ _] F; [exact (wsays_end _ _ _ _ _ S F)|discriminate F]. Qed.
Theorem pended_there t l : PBehaves pol limit who t l -> forall j, finished (said_on who j t) = true -> Ended (view (p_book (l_peer l)) j).
Proof.
  induction 1 as [|t l pc k c x q B IH F Sz U Sp|t l pc k c x kept q B IH F Sz U Le|t l B IH|t l B IH|t l e B IH N]; intros j Fi.
  - discriminate Fi.
  - rewrite said_on_app, finished_app in Fi. cbn [l_peer]. destruct Sp as [_ Sp]. assert (Q : said_on who j [ISay who (pc_text pc) x] = on_ j x) by (unfold said_on; cbn; rewrite is_end_same; cbn; apply app_nil_r). rewrite Q in Fi. destruct x as [[i y]|]; [|subst q; cbn in Fi; rewrite orb_false_r in Fi; exact (IH j Fi)].
    apply orb_true_iff in Fi as [Fi|Fi]; [exact (proj1 (pended_says _ _ _ _ _ Sp (IH j Fi)))|exact (psays_end _ _ _ _ _ Sp Fi)].
  - rewrite said_on_app in Fi. change (said_on who j [IRead who (pc_text pc) x kept]) with (@nil HFH2Frames.event) in Fi. rewrite app_nil_r in Fi. cbn [l_peer]. destruct Le as [_ Le]. destruct x as [[i y]|]; [exact (pended_learns _ _ _ _ _ _ Le (IH j Fi))|destruct Le as [-> _]; exact (IH j Fi)].
  - rewrite said_on_app in Fi. cbn in Fi. rewrite app_nil_r in Fi. exact (IH j Fi).
  - rewrite said_on_app in Fi. cbn in Fi. rewrite app_nil_r in Fi. exact (IH j Fi).
  - rewrite said_on_app in Fi. replace (said_on who j [e]) with (@nil HFH2Frames.event) in Fi; [rewrite app_nil_r in Fi; exact (IH j Fi)|]. destruct e as [w tx x| | | | | | |]; try reflexivity. unfold said_on. cbn in N |- *. now rewrite N.
Qed.
(** A message that is finished stays as it is. *)
Theorem done_quiet a b l j : PBehaves pol limit who (a ++ b) l -> finished (said_on who j a) = true -> said_on who j (a ++ b) = said_on who j a.
Proof.
  revert l. induction b as [|e b IH] using rev_ind; intros l B F; [now rewrite app_nil_r|]. rewrite app_assoc in *. apply pbehaves_last in B as (l0 & B & D). pose proof (IH _ B F) as E. rewrite said_on_app, E.
  replace (said_on who j [e]) with (@nil HFH2Frames.event); [apply app_nil_r|]. symmetry. destruct e as [w tx x| | | | | | |]; try reflexivity. unfold said_on. cbn. cbn [PDid] in D. destruct (is_end w who) eqn:W; [|reflexivity]. cbn. rewrite app_nil_r.
  destruct D as (c & q & [_ Sp] & _). destruct x as [[i y]|]; [|reflexivity]. exact (proj2 (pended_says _ _ _ _ j Sp (pended_there _ _ B j ltac:(now rewrite E)))).
Qed.
End Any.
Theorem pasks_front c pol limit a b l : PBehaves pol limit Client (a ++ b) l -> Asks c (a ++ b) -> Asks c a.
Proof.
  intros B A i. destruct (A i) as [A1 A2]. split.
  - intros f fs rest E. apply (A1 f fs (rest ++ said_on Client i b)). now rewrite said_on_app, E.
  - intros F N. rewrite <- (done_quiet _ _ _ _ _ _ i B F). apply A2; now rewrite (done_quiet _ _ _ _ _ _ i B F).
Qed.
Section Server_.
Variables (pol : HFHpack.policy) (limit : Z).
Local Abbreviation PB := (PBehaves pol limit Server).
Theorem panswers_front c a b l : PB (a ++ b) l -> Answers c (a ++ b) -> Answers c a.
Proof.
  intros B A j m F M N. destruct (A j m) as (st & fs & R); [now rewrite (done_quiet _ _ _ _ _ _ j B F)|rewrite heard_on_app; now apply method_more|exact N|]. exists st, fs. now rewrite (done_quiet _ _ _ _ _ _ j B F) in R.
Qed.
Theorem pushed_front c a b l : PB (a ++ b) l -> Push_answers c (a ++ b) -> Push_answers c a.
Proof. intros B A i q txt fs m I F M. rewrite <- (done_quiet _ _ _ _ _ _ q B F). apply (A i q txt fs m); [apply in_or_app; now left|now rewrite (done_quiet _ _ _ _ _ _ q B F)|exact M]. Qed.

(** RST_STREAM, said or read: the stream is closed, and stays so. *)
Definition cuts (j : nat) (e : iev) : Prop := (exists txt, e = ISay Server txt (Some (j, Rst))) \/ exists txt kp, e = IRead Server txt (Some (j, Rst)) kp.
Lemma closed_stays t e l l' j : PDid Server e l l' -> view (p_book (l_peer l)) j = Closed -> PB t l -> view (p_book (l_peer l')) j = Closed /\ forall txt x kd, e = ISay Server txt x -> kind_of x <> Some (j, kd).
Proof.
  intros D V _. assert (Mv : forall d i x st, Moves Server d (p_book (l_peer l)) i x st -> view (write (p_book (l_peer l)) i st) j = Closed /\ j <> i).
  { intros d i x st M. assert (N : j <> i) by (intros ->; exact (proj1 (moves_state _ _ _ _ _ _ M) V)). split; [|exact N]. destruct (TRTurn2.view_other (p_book (l_peer l)) i st j N) as [->| ->]; [exact V|reflexivity]. }
  destruct e as [w tx x|w m|w m|w tx x kp|w y|w|w b|w]; cbn [PDid] in D; try (subst l'; split; [exact V|discriminate]).
  - destruct (is_end w Server) eqn:W; [|subst l'; split; [exact V|intros txt x0 kd [= -> _ _]; discriminate W]]. destruct D as (c & q & [_ Sp] & -> & _). cbn [l_peer]. destruct x as [[i y]|]; [|subst q; split; [exact V|intros txt x0 kd [= _ _ <-]; discriminate]].
    destruct Sp as [q [st M _|g _ ->]|q fs _ -> _ _ (A & _)].
    + cbn [moved p_book]. destruct (Mv _ _ _ _ M) as [V' N]. split; [exact V'|]. intros txt x0 kd [= _ _ <-] K. destruct y as [[[? | ?] ?|? ? ?|]| |]; cbn in K; try discriminate K; injection K as K _; now destruct N.
    + split; [exact V|]. intros txt x0 kd [= _ _ <-]. discriminate.
    + cbn [moved p_book]. split; [|intros txt x0 kd [= _ _ <-]; discriminate]. destruct (promise_off _ _ _ _ j _ A) as [->| ->]; [congruence|exact V|reflexivity].
  - destruct (is_end w Server) eqn:W; [|subst l'; split; [exact V|discriminate]]. destruct D as (c & q & [_ Le] & -> & _). split; [|discriminate]. cbn [l_peer]. destruct x as [[i y]|]; [|destruct Le as [-> _]; exact V].
    destruct Le as [k q _ [st M|_ _|g _ _ _]|q fs Bad _ _ _ _]; [exact (proj1 (Mv _ _ _ _ M))|exact V|exact V|discriminate Bad].
  - split; [|discriminate]. subst l'. destruct (is_end w Server); exact V.
  - split; [|discriminate]. subst l'. destruct (is_end w Server); exact V.
Qed.
Lemma cut_closes e l l' j : PDid Server e l l' -> cuts j e -> view (p_book (l_peer l')) j = Closed.
Proof.
  intros D [(txt & ->)|(txt & kp & ->)]; cbn [PDid] in D; rewrite is_end_same in D; destruct D as (c & q & [_ S] & -> & _); cbn [l_peer].
  - destruct S as [q [st (op & Op & A & _) _|g _ E]|q fs _ E _ _ _]; try discriminate E. injection Op as <-. cbn [moved p_book]. rewrite write_here. cbn in A. destruct (view _ _); try discriminate A; now injection A as <-.
  - destruct S as [k q _ [st (op & Op & A & _)|Cl _|g _ E _]|q fs Bad _ _ _ _]; try discriminate; [|exact Cl]. injection Op as <-. cbn [moved p_book]. rewrite write_here. cbn in A. destruct (view _ _); try discriminate A; now injection A as <-.
Qed.
Theorem cut_quiet a e b l j : PB (a ++ e :: b) l -> cuts j e -> forall txt x kd, In (ISay Server txt x) b -> kind_of x <> Some (j, kd).
Proof.
  intros B C. enough (H : view (p_book (l_peer l)) j = Closed /\ forall txt x kd, In (ISay Server txt x) b -> kind_of x <> Some (j, kd)) by exact (proj2 H).
  revert l B. induction b as [|f b IH] using rev_ind; intros l B.
  - apply pbehaves_last in B as (l0 & _ & D). split; [exact (cut_closes _ _ _ _ D C)|intros txt x kd []].
  - change (a ++ e :: b ++ [f]) with (a ++ (e :: b) ++ [f]) in B. rewrite app_assoc in B. apply pbehaves_last in B as (l0 & B & D). destruct (IH _ B) as [V Q]. destruct (closed_stays _ _ _ _ _ D V B) as [V' Q']. split; [exact V'|].
    intros txt x kd I. apply in_app_or in I as [I|[I|[]]]; [exact (Q _ _ _ I)|exact (Q' _ _ _ I)].
Qed.
End Server_.

(** What the client knows of methods and of who speaks for what need not be
    what the server knows: each has its own [facts]. *)
Definition Heeds (c : HFH2Fields.policy) (f : facts) (rt : list rev2) : Prop := forall i q txt fs kp, In (IRead Client txt (Some (i, Promise_ q fs)) kp) (conn rt) -> ~ promised c f fs ->
  forall p n, Takes rt p n -> ~ Held (took2 (conn rt) false) false q p.

(** ** The domain *)
Section Domain.
Variables (c : HFH2Fields.policy) (f : endpoint -> facts) (o : opening).
Variables (v : endpoint -> level) (r : endpoint -> reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> Z).
Definition Rules (t : list iev) : Prop := (Refuses t /\ Asks c t) /\ Halts o t /\ Answers c t /\ Promises c (f Server) t /\ Push_answers c t.
Definition PushConf21 (rt : list rev2) : Prop := PConf21 v r pol limit rt /\ Rules (conn rt) /\ Heeds c (f Client) rt.
Theorem pushconf_wide rt : PushConf21 rt -> PConf21 v r pol limit rt.
Proof. intros (C & _). exact C. Qed.
(** The first rule is the client's, and is kept anyhow. *)
Theorem refuses_free rt : PushConf21 rt <-> PConf21 v r pol limit rt /\ (Asks c (conn rt) /\ Halts o (conn rt) /\ Answers c (conn rt) /\ Promises c (f Server) (conn rt) /\ Push_answers c (conn rt)) /\ Heeds c (f Client) rt.
Proof. unfold PushConf21, Rules. split; [tauto|]. intros (C & R & H). pose proof (never_off _ _ _ _ _ (proj2 C)). tauto. Qed.
Theorem pushconf_old rt : Pushless (conn rt) -> (PushConf21 rt <-> MessageConf21 c v r pol limit rt).
Proof.
  intros Q. assert (Np : forall i q txt fs, ~ In (ISay Server txt (Some (i, Promise_ q fs))) (conn rt)) by (intros i q txt fs I; destruct (Q _ I) as [X _]; discriminate X). split.
  - intros (((s & R) & C) & ((_ & A) & _ & B & _ & _) & _). split; [|split; assumption]. split; [|exact (proj1 (pconf_old _ _ _ _ _ Q) C)]. exists s. apply prun_old; [|exact R]. intros n T. destruct (told_promised _ _ _ _ _ _ C T) as (i & txt & fs & I). exact (Np _ _ _ _ I).
  - intros (((s & R) & C) & A & B). apply (proj2 (pconf_old _ _ _ _ _ Q)) in C. split; [split; [exists s; now apply prun_wide|exact C]|]. split; [split; [split; [exact (never_off _ _ _ _ _ C)|exact A]|split; [now apply halts_old|split; [exact B|split]]]|].
    + intros i q txt fs I. destruct (Np _ _ _ _ I).
    + intros i q txt fs m I. destruct (Np _ _ _ _ I).
    + intros i q txt fs kp I. destruct (told_promised _ _ _ _ _ _ C (ex_intro _ i (ex_intro _ txt (ex_intro _ fs (ex_intro _ kp I))))) as (i' & txt' & fs' & I'). destruct (Np _ _ _ _ I').
Qed.
Lemma heeds_front x y : Heeds c (f Client) (x ++ y) -> Heeds c (f Client) x.
Proof.
  intros H i q txt fs kp I N p n T L. refine (H i q txt fs kp _ N p n _ _); [rewrite conn_app; apply in_or_app; now left|apply in_or_app; now left|]. rewrite conn_app. exact (proj2 (took2_stays _ (conn y) (q, false) p q (conj eq_refl L))).
Qed.

(** *** FS99: the server by itself *)
Definition PServerEnd (l : list iev) : Prop := PEndConf (v Server) (r Server) (pol Server) (limit Server) Server l /\ Halts o l /\ Answers c l /\ Promises c (f Server) l /\ Push_answers c l.
Definition PClientEnd (l : list iev) : Prop := PEndConf (v Client) (r Client) (pol Client) (limit Client) Client l /\ Refuses l /\ Asks c l.
Lemma pend_front v0 r0 pol0 l0 who a b : PEndConf v0 r0 pol0 l0 who (a ++ b) -> PEndConf v0 r0 pol0 l0 who a.
Proof.
  intros ((q & B) & F & D & L). split; [exact (pbehaves_front _ _ _ _ _ _ B)|]. split; [|split; [|exact (level_front _ _ _ L)]].
  - unfold pflow_of in *. rewrite pflow_app in F. destruct (pflow_run r0 who fresh a); auto.
  - unfold pctl_of in *. destruct (pctl_run who [] [] ctl0 (a ++ b)) as [d|] eqn:E; [|discriminate D]. apply pctl_app in E as (d0 & ->). reflexivity.
Qed.
Lemma server_front a b : PServerEnd (ownt Server (a ++ b)) -> PServerEnd (ownt Server a).
Proof.
  rewrite FSH2Local.own_app. intros (E & H & A & P & Q). pose proof E as ((l & B) & _). split; [exact (pend_front _ _ _ _ _ _ _ E)|]. split; [exact (halts_front _ _ _ H)|]. split; [exact (panswers_front _ _ _ _ _ _ B A)|]. split; [|exact (pushed_front _ _ _ _ _ _ B Q)].
  intros i q txt fs I. apply (P i q txt fs). apply in_or_app. now left.
Qed.
Definition PKept (B : list iev -> Prop) : Prop := Good view2 (fun t => PServerEnd (ownt Server t)) B.
(** What is so of every server that always conforms, whatever it is given,
    is so of every connection of two ends that conform, and back. *)
Theorem push_servers (P : list iev -> Prop) : (forall B, PKept B -> forall t, B t -> PClientEnd (ownt Client t) -> P t) <-> (forall t, runs2 t -> PServerEnd (ownt Server t) -> PClientEnd (ownt Client t) -> P t).
Proof. exact (proj1 (own_exact _ server_front (fun t => PClientEnd (ownt Client t) -> P t))). Qed.
Theorem push_served t : runs2 t -> PServerEnd (ownt Server t) -> exists B, PKept B /\ One_way view2 B /\ B t.
Proof. intros R E. refine (served view2 view2_lawful _ t _ R _); [exact (own_stable PServerEnd)|]. exact (proj2 (own_always PServerEnd server_front t R) E). Qed.
Theorem ends_pconf t : runs2 t -> PServerEnd (ownt Server t) -> PClientEnd (ownt Client t) -> PConf v r pol limit t.
Proof. intros R (A & _) (B & _). split; [exact R|]. intros []; assumption. Qed.
Theorem pushconf_front x y : PushConf21 (x ++ y) -> PushConf21 x.
Proof.
  intros (C & ((F & A) & H & B & P & Q) & D). pose proof (pc_front _ _ _ _ _ _ C) as Cx. destruct C as (_ & C). rewrite conn_app in *. destruct (pconf_behaves _ _ _ _ _ C Server) as (ls & Bs), (pconf_behaves _ _ _ _ _ C Client) as (lc & Bc).
  split; [exact Cx|]. split; [|exact (heeds_front _ _ D)]. split; [split; [exact (refuses_front _ _ F)|]|].
  - exact (pasks_front _ _ _ _ _ _ Bc A).
  - split; [exact (halts_front _ _ _ H)|]. split; [exact (panswers_front _ _ _ _ _ _ Bs B)|]. split; [|exact (pushed_front _ _ _ _ _ _ Bs Q)]. intros i q txt fs I. apply (P i q txt fs). apply in_or_app. now left.
Qed.
End Domain.
