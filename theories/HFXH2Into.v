(** * HF-X-V, HFX48 to HFX50 (file HFXH2Into): from ends that conform, each
      for itself, to the execution of HF-X-IV

    [Behaves]: one end, with what it does and the octets it is given.  It
    is HF's machine: it makes and reads frames as in [HFXH2Free.Follows_],
    and moves its own book of the streams.  It is never told what the
    other end meant, nor that it agrees.

    - [behaves_conforms]: such an end conforms as a sender and as a
      receiver;
    - [into_wire]: when both ends behave, what happened is an execution of
      [HFXH2Wire.WRun]: event by event the same, but for the refusals, of
      which that has none.  What [WRun] asks of a reader, that it makes of
      a frame what was meant, follows here and is not asked;
    - [no_stream_error]: and what a reader makes out of the next frame, its
      streams take, as long as the other end's GOAWAYs do not go up
      ([HFXH2Accept.can_read]).  No refusal comes from being out of
      step. *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept.
From FvHttp Require HFH2Frames HFH2Envelope HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".
Local Abbreviation Free := HFHpack.arbitrary.

(** ** One end *)
(** What it may say, and what it makes of an item that comes: the rules of
    [HFXH2Unit.UStep] that speak of this end alone. *)
Inductive Speaks who (p : peer) (i : nat) (x : item) : peer -> Prop :=
| Sp_item t : Moves who Local (p_book p) i x t -> (view (p_book p) i = Idle -> open_allowed (p_bye p)) ->
    Speaks who p i x (moved p i t (match x with Rst => i :: p_rst p | _ => p_rst p end))
| Sp_bye g : i = 0 -> x = Bye g -> Speaks who p i x p.
Inductive Learns who (p : peer) (i : nat) (x : item) : bool -> peer -> Prop :=
| Le_item t : Moves who Remote (p_book p) i x t -> Learns who p i x true (moved p i t (p_rst p))
| Le_late : view (p_book p) i = Closed -> In i (p_rst p) /\ is_msg x = true \/ x = Rst -> Learns who p i x false p
| Le_bye g : i = 0 -> x = Bye g -> (0 <= last g <= limit_of (p_bye p))%Z -> Learns who p i x true (noted p g).
Definition SpeaksM who p (x : meaning) q : Prop := p_says p = true /\ match x with Some (i, y) => Speaks who p i y q | None => q = p end.
Definition LearnsM who p (x : meaning) kept q : Prop := p_hears p = true /\ match x with Some (i, y) => Learns who p i y kept q | None => q = p /\ kept = true end.
Record loc := Loc { l_peer : peer; l_out : dec; l_in : dec }.
(** The largest size that SETTINGS can say. *)
Definition top : N := 4294967295.
Definition sized (k : option N) : Prop := forall n, k = Some n -> (n <= top)%N.
Definition by_ who (e : iev) : bool :=
  match e with ISay w _ _ | IRead w _ _ _ | IStop w | ILeave w => is_end w who | _ => false end.
Section End_.
Variables (pol : HFHpack.policy) (limit : Z) (who : endpoint).
Inductive Behaves : list iev -> loc -> Prop :=
| Be_here : Behaves [] (Loc peer0 dec0 dec0)
| Be_say t l pc k c x q : Behaves t l -> framed limit pc -> sized k -> understand pol pc k (l_out l) = Some (c, x) -> SpeaksM who (l_peer l) x q ->
    Behaves (t ++ [ISay who (pc_text pc) x]) (Loc q c (l_in l))
| Be_read t l pc k c x kept q : Behaves t l -> framed limit pc -> sized k -> understand pol pc k (l_in l) = Some (c, x) -> LearnsM who (l_peer l) x kept q ->
    Behaves (t ++ [IRead who (pc_text pc) x kept]) (Loc q (l_out l) c)
| Be_stop t l : Behaves t l -> Behaves (t ++ [IStop who]) (Loc (with_flags (l_peer l) false (p_hears (l_peer l))) (l_out l) (l_in l))
| Be_leave t l : Behaves t l -> Behaves (t ++ [ILeave who]) (Loc (with_flags (l_peer l) false false) (l_out l) (l_in l))
| Be_else t l e : Behaves t l -> by_ who e = false -> Behaves (t ++ [e]) l.
Theorem behaves_conforms t l : Behaves t l -> SenderConforms who t /\ ReceiverConforms who t.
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
End End_.

(** ** Both *)
Definition shape (e : wev) : iev :=
  match e with
  | WSay w _ p _ x => ISay w (pc_text p) x | WWrite w m => IWrite w m | WArrive w m => IArrive w m | WRead w _ p _ x k => IRead w (pc_text p) x k
  | WStop w => IStop w | WEnd w c => IEnd w c | WLeave w => ILeave w end.
Definition no_refusal (e : iev) : bool := match e with IRefuse _ _ => false | _ => true end.
Record Matches (big : Z) (t : list iev) (s : ist) (L : endpoint -> loc) (h : list wev) (w : wst) : Prop := {
  ma_run : WRun Free big h w;
  ma_same : map shape h = filter no_refusal t;
  ma_peer : forall e, u_end (w_u w) e = l_peer (L e);
  ma_says : forall e, p_says (l_peer (L e)) = i_says s e;
  ma_hears : forall e, i_hears s e = true \/ i_says s e = true -> p_hears (l_peer (L e)) = true;
  ma_out : forall e, Looser top (fst (l_out (L e))) (fst (w_out w e)) /\ snd (l_out (L e)) = snd (w_out w e);
  ma_in : forall e, Looser top (fst (l_in (L e))) (fst (w_in w e)) /\ snd (l_in (L e)) = snd (w_in w e);
  ma_txt : forall e, whole_ e (w_txt w e) = i_txt s e;
  ma_put : forall e, w_put w e = i_put s e; ma_come : forall e, w_come w e = i_come s e;
  ma_took : forall e, start_of (other e) (w_txt w (other e)) (w_got w e) = i_took s e;
  ma_net : forall e, w_net w e = i_net s e;
  ma_sizes : forall e, Forall (fun r => snd (fst r) = Some top) (said_ e h) /\ Forall (fun r => snd (fst r) = Some top) (read_by e h) }.
Lemma looser_dec p pc k c d c' x : Looser top (fst c) (fst d) /\ snd c = snd d -> sized k -> understand p pc k c = Some (c', x) ->
  exists d', understand Free pc (Some top) d = Some (d', x) /\ Looser top (fst c') (fst d') /\ snd c' = snd d'.
Proof. destruct c as [c w], d as [d v]. cbn [fst snd]. intros [L <-] K U. destruct (looser _ _ _ _ _ _ _ _ _ L K U) as (d' & U' & L'). exists (d', snd c'). auto. Qed.
Lemma whole_snoc who l p : whole_ who (l ++ [p]) = whole_ who l ++ pc_text p.
Proof. unfold whole_. rewrite flat_map_app. cbn. rewrite app_nil_r, app_assoc. reflexivity. Qed.
Lemma recs_same k (l l' : list frame_rec) : Forall (fun r => snd (fst r) = k) l -> Forall (fun r => snd (fst r) = k) l' -> map piece_of l = map piece_of l' -> map fst l = map fst l'.
Proof.
  intros H. revert l'. induction H as [|[[p j] x] l E H IH]; intros [|[[p' j'] x'] l'] H' M; try discriminate; [reflexivity|]. inversion H' as [|? ? E' H1]; subst. cbn in *. injection M as -> M. f_equal; [congruence|exact (IH _ H1 M)].
Qed.
Lemma split_at {A : Type} (l : list A) n x : nth_error l n = Some x -> l = firstn n l ++ x :: skipn (S n) l.
Proof. revert n. induction l as [|a l IH]; intros [|n] N; try discriminate; [injection N as ->; reflexivity|]. cbn [firstn skipn app]. f_equal. exact (IH _ N). Qed.
(** The octets that the reader takes for a frame are the next frame. *)
Lemma next_piece big h w who pc limit : WRun Free big h w -> framed limit pc -> (limit <= big)%Z ->
  firstn (length (pc_text pc)) (skipn (start_of (other who) (w_txt w (other who)) (w_got w who)) (whole_ (other who) (w_txt w (other who)))) = pc_text pc ->
  nth_error (w_txt w (other who)) (w_got w who) = Some pc.
Proof.
  intros R F L E. set (l := w_txt w (other who)) in *. set (n := w_got w who) in *.
  assert (S : skipn (start_of (other who) l n) (whole_ (other who) l) = flat_map pc_text (skipn n l)).
  { unfold whole_. rewrite <- (firstn_skipn n l) at 2. rewrite flat_map_app, app_assoc. unfold start_of. rewrite <- length_app, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  rewrite S in E. pose proof (kp_framed _ _ _ _ _ (records _ _ _ _ R (other who))) as Fr. fold l in Fr.
  destruct (nth_error l n) as [q|] eqn:N.
  - pose proof (proj1 (Forall_forall _ _) Fr q (nth_error_In _ _ N)) as Fq. assert (Sk : skipn n l = q :: skipn (Datatypes.S n) l) by (rewrite (split_at _ _ _ N) at 1; rewrite skipn_app, skipn_all2 by (rewrite length_firstn; lia); rewrite firstn_length_le by (apply Nat.lt_le_incl, nth_error_Some; congruence); rewrite Nat.sub_diag; reflexivity).
    rewrite Sk in E. cbn [flat_map] in E. pose proof (firstn_skipn (length (pc_text pc)) (pc_text q ++ flat_map pc_text (skipn (Datatypes.S n) l))) as G. rewrite E in G. destruct (same_piece _ _ _ _ _ _ F Fq G) as [-> _]. reflexivity.
  - apply nth_error_None in N. rewrite skipn_all2 in E by exact N. cbn in E. rewrite firstn_nil in E. symmetry in E. destruct (framed_some _ _ F E).
Qed.
(** And it holds it to mean what was meant. *)
Lemma next_meaning big h w who pc c x : WRun Free big h w -> (forall e, Forall (fun r => snd (fst r) = Some top) (said_ e h) /\ Forall (fun r => snd (fst r) = Some top) (read_by e h)) ->
  nth_error (w_txt w (other who)) (w_got w who) = Some pc -> understand Free pc (Some top) (w_in w who) = Some (c, x) ->
  match x with Some y => nth_error (u_said (w_u w) (other who)) (u_read (w_u w) who) = Some y | None => True end.
Proof.
  intros R Sz N U. pose proof (records _ _ _ _ R who) as K. pose proof (records _ _ _ _ R (other who)) as K'. set (n := w_got w who) in *.
  rewrite <- (kp_said _ _ _ _ _ K'), nth_error_map in N. destruct (nth_error (said_ (other who) h) n) as [r|] eqn:M; [|discriminate N]. injection N as Er.
  pose proof (split_at _ _ _ M) as Sp. pose proof (kp_out _ _ _ _ _ K') as Do. rewrite Sp in Do.
  assert (Same : read_by who h = firstn n (said_ (other who) h) /\ exists b, Decodes Free (firstn n (said_ (other who) h)) b /\ w_in w who = b).
  { destruct (decodes_firstn _ _ _ n (kp_out _ _ _ _ _ K')) as (b & Db). destruct (decodes_only _ _ _ Db _ _ (kp_in _ _ _ _ _ K)) as [E1 E2]; [|split; [exact E1|exists b; auto]].
    apply (recs_same (Some top)); [exact (proj2 (Sz who))|apply Forall_forall; intros z I; apply (proj1 (Forall_forall _ _) (proj1 (Sz (other who)))); rewrite <- (firstn_skipn n (said_ (other who) h)); apply in_or_app; auto|].
    rewrite (kp_read _ _ _ _ _ K), <- (kp_said _ _ _ _ _ K'), firstn_map. reflexivity. }
  destruct Same as (Sm & b & Db & Eb). destruct x as [y|]; [|exact I].
  assert (X : snd r = Some y).
  { assert (Ur : exists b' d, Decodes Free (firstn n (said_ (other who) h)) b' /\ understand Free (piece_of r) (snd (fst r)) b' = Some (d, snd r)).
    { clear - Do. revert Do. generalize (w_out w (other who)). generalize (firstn n (said_ (other who) h)). intros l1. induction (skipn (S n) (said_ (other who) h)) as [|q l2 IH] using rev_ind; intros c D; [apply decodes_last in D as (b & D & U); eauto|].
      change (l1 ++ r :: l2 ++ [q]) with (l1 ++ (r :: l2) ++ [q]) in D. rewrite app_assoc in D. apply decodes_last in D as (b & D & _). exact (IH _ D). }
    destruct Ur as (b' & d & Db' & Ur). destruct (decodes_only _ _ _ Db _ _ Db' eq_refl) as [_ ->]. rewrite (proj1 (Forall_forall _ _) (proj1 (Sz (other who))) r (nth_error_In _ _ M)), Er, <- Eb, U in Ur. injection Ur as _ <-. reflexivity. }
  destruct (read_said _ _ who (wire_units _ _ _ _ R)) as (_ & L & _ & _). destruct (read_said _ _ (other who) (wire_units _ _ _ _ R)) as (Es & _).
  rewrite (proj1 (carried_units _ _ _ _ R (other who))) in Es. rewrite <- (length_map fst), (proj2 (carried_units _ _ _ _ R who)), Sm in L. rewrite <- Es, <- L.
  replace (carried (said_ (other who) h)) with (carried (firstn n (said_ (other who) h)) ++ y :: carried (skipn (S n) (said_ (other who) h))).
  - rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - rewrite Sp at 3. unfold carried. rewrite flat_map_app. cbn [flat_map]. rewrite X. reflexivity.
Qed.

(** The streams, as each end moves them. *)
Lemma speaks_into u who x q : SpeaksM who (u_end u who) x q -> exists u', Says u who x u' /\ (forall e, u_end u' e = at_end (u_end u) who q e) /\ p_says q = p_says (u_end u who) /\ p_hears q = p_hears (u_end u who).
Proof.
  intros [P S]. destruct x as [[i y]|]; [destruct S as [t M O|g -> ->]|subst q]; (eexists; split; [split; [exact P|first [apply US_say; eassumption|apply US_bye; exact P|reflexivity]]|]); (split; [|split; reflexivity]); intros e; try reflexivity.
  unfold at_end. destruct (is_end e who) eqn:E; [apply is_end_eq in E as ->|]; reflexivity.
Qed.
Lemma learns_into u who x kept q : LearnsM who (u_end u who) x kept q -> match x with Some y => nth_error (u_said u (other who)) (u_read u who) = Some y | None => True end ->
  exists u', Hears u who x kept u' /\ (forall e, u_end u' e = at_end (u_end u) who q e) /\ p_says q = p_says (u_end u who) /\ p_hears q = p_hears (u_end u who).
Proof.
  intros [P S] N. destruct x as [[i y]|]; [destruct S as [t M|C D|g -> -> G]|destruct S as [-> ->]];
    (eexists; split; [split; [exact P|first [apply US_read; eassumption|apply US_late; eassumption|apply US_told; eassumption|split; reflexivity]]|]); (split; [|split; reflexivity]); intros e; try reflexivity.
  unfold at_end. destruct (is_end e who) eqn:E; [apply is_end_eq in E as ->|]; reflexivity.
Qed.

(** What the last event was for one end. *)
Definition Did pol limit who (e : iev) (l l' : loc) : Prop :=
  match e with
  | ISay w txt x => if is_end w who then exists pc k c q, txt = pc_text pc /\ framed limit pc /\ sized k /\ understand pol pc k (l_out l) = Some (c, x) /\ SpeaksM who (l_peer l) x q /\ l' = Loc q c (l_in l) else l' = l
  | IRead w txt x kept => if is_end w who then exists pc k c q, txt = pc_text pc /\ framed limit pc /\ sized k /\ understand pol pc k (l_in l) = Some (c, x) /\ LearnsM who (l_peer l) x kept q /\ l' = Loc q (l_out l) c else l' = l
  | IStop w => l' = if is_end w who then Loc (with_flags (l_peer l) false (p_hears (l_peer l))) (l_out l) (l_in l) else l
  | ILeave w => l' = if is_end w who then Loc (with_flags (l_peer l) false false) (l_out l) (l_in l) else l
  | _ => l' = l end.
Lemma behaves_last pol limit who t e l' : Behaves pol limit who (t ++ [e]) l' -> exists l, Behaves pol limit who t l /\ Did pol limit who e l l'.
Proof.
  intros B. inversion B as [E|t0 l pc k c x q B0 F K U S E|t0 l pc k c x kept q B0 F K U S E|t0 l B0 E|t0 l B0 E|t0 l e0 B0 N E]; [destruct t; discriminate E|..];
    apply app_inj_tail in E as [-> <-]; first [exists l'; split; [exact B0|]|exists l; split; [exact B0|]]; cbn [Did]; rewrite ?is_end_same; try reflexivity; try (exists pc, k, c, q; auto 8; fail).
  destruct e0; cbn [by_] in N; cbn; try rewrite N; reflexivity.
Qed.

Lemma put_in {A : Type} (f : endpoint -> A) (g : endpoint -> A) who v : g who = v -> (forall e, is_end e who = false -> g e = f e) -> forall e, g e = at_end f who v e.
Proof. intros H G e. unfold at_end. destruct (is_end e who) eqn:E; [apply is_end_eq in E as ->; exact H|exact (G _ E)]. Qed.
Section Both.
Variables (pol : endpoint -> HFHpack.policy) (limit : endpoint -> Z) (big : Z).
Hypothesis wide : forall e, (limit e <= big)%Z.
Theorem matches_step t s L h w e s' L' : IRun t s -> Matches big t s L h w -> IStep s e s' -> (forall a, Did (pol a) (limit a) a e (L a) (L' a)) -> exists h' w', Matches big (t ++ [e]) s' L' h' w'.
Proof.
  intros IR M S D. pose proof (ma_run _ _ _ _ _ _ M) as R. pose proof (records _ _ _ _ R) as K.
  destruct S as [who txt x P|who m P N Le|who m P N N0 Le|who txt x kept P Le F|who why P|who P|who clean P N Q|who P].
  - (* it says *)
    pose proof (D who) as D1. cbn [Did] in D1. rewrite is_end_same in D1. destruct D1 as (pc & k & c & q & -> & F & Sz & U & Sp & EL).
    assert (EO : forall a, is_end a who = false -> L' a = L a) by (intros a E; specialize (D a); cbn [Did] in D; replace (is_end who a) with false in D by (destruct who, a; cbn in *; congruence); exact D).
    destruct (looser_dec _ _ _ _ _ _ _ (ma_out _ _ _ _ _ _ M who) Sz U) as (d & U' & Lo). rewrite <- (ma_peer _ _ _ _ _ _ M who) in Sp. destruct (speaks_into _ _ _ _ Sp) as (u' & Sy & Eu & P1 & P2). rewrite (ma_peer _ _ _ _ _ _ M who) in P1, P2.
    eexists; eexists. constructor; [econstructor; [exact R|]; apply (WS_say _ _ _ who pc (Some top) x d u'); [exact (framed_wide _ _ _ (wide who) F)|exact U'|exact Sy]| | | | | | | | | | | |];
      cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net].
    + rewrite map_app, filter_app, (ma_same _ _ _ _ _ _ M). reflexivity.
    + intros a. rewrite Eu. unfold at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite EL; reflexivity|rewrite (EO _ E); apply (ma_peer _ _ _ _ _ _ M)].
    + intros a. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite EL; cbn [l_peer]; rewrite P1|rewrite (EO _ E)]; apply (ma_says _ _ _ _ _ _ M).
    + intros a. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite EL; cbn [l_peer]; rewrite P2|rewrite (EO _ E)]; apply (ma_hears _ _ _ _ _ _ M).
    + intros a. unfold at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite EL; exact Lo|rewrite (EO _ E); apply (ma_out _ _ _ _ _ _ M)].
    + intros a. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite EL|rewrite (EO _ E)]; apply (ma_in _ _ _ _ _ _ M).
    + intros a. unfold at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite whole_snoc, (ma_txt _ _ _ _ _ _ M); reflexivity|apply (ma_txt _ _ _ _ _ _ M)].
    + apply (ma_put _ _ _ _ _ _ M).
    + apply (ma_come _ _ _ _ _ _ M).
    + intros a. rewrite <- (ma_took _ _ _ _ _ _ M a). unfold at_end. destruct (is_end (other a) who) eqn:E; [apply is_end_eq in E as <-|reflexivity]. apply start_more. exact (kp_few _ _ _ _ _ (K a)).
    + apply (ma_net _ _ _ _ _ _ M).
    + intros a. rewrite said_app, read_app. destruct (ma_sizes _ _ _ _ _ _ M a) as [S1 S2]. split; apply Forall_app; (split; [assumption|]); cbn; [destruct (is_end who a)|]; repeat constructor.
  - eexists; eexists. constructor; [econstructor; [exact R|]; apply (WS_write _ _ _ who m); [rewrite (ma_peer _ _ _ _ _ _ M), (ma_says _ _ _ _ _ _ M); exact P|exact N|rewrite (ma_put _ _ _ _ _ _ M), (ma_txt _ _ _ _ _ _ M); exact Le]| | | | | | | | | | | |];
      cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net]; try (intros a; rewrite (D a : L' a = L a); apply M).
    + rewrite map_app, filter_app, (ma_same _ _ _ _ _ _ M). reflexivity.
    + apply M.
    + intros a. rewrite (ma_put _ _ _ _ _ _ M). unfold at_end. rewrite (ma_put _ _ _ _ _ _ M). reflexivity.
    + apply M.
    + apply M.
    + apply M.
    + intros a. rewrite said_app, read_app. cbn. rewrite !app_nil_r. apply M.
  - eexists; eexists. constructor; [econstructor; [exact R|]; apply (WS_arrive _ _ _ who m); [rewrite (ma_peer _ _ _ _ _ _ M); apply (ma_hears _ _ _ _ _ _ M); auto|rewrite (ma_net _ _ _ _ _ _ M); exact N|exact N0|rewrite (ma_put _ _ _ _ _ _ M), (ma_come _ _ _ _ _ _ M); exact Le]| | | | | | | | | | | |];
      cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net]; try (intros a; rewrite (D a : L' a = L a); apply M).
    + rewrite map_app, filter_app, (ma_same _ _ _ _ _ _ M). reflexivity.
    + apply M.
    + apply M.
    + intros a. rewrite (ma_come _ _ _ _ _ _ M). unfold at_end. rewrite (ma_come _ _ _ _ _ _ M). reflexivity.
    + apply M.
    + apply M.
    + intros a. rewrite said_app, read_app. cbn. rewrite !app_nil_r. apply M.
  - (* it reads *)
    pose proof (D who) as D1. cbn [Did] in D1. rewrite is_end_same in D1. destruct D1 as (pc & k & c & q & -> & Fr & Sz & U & Sp & EL).
    assert (EO : forall a, is_end a who = false -> L' a = L a) by (intros a E; specialize (D a); cbn [Did] in D; replace (is_end who a) with false in D by (destruct who, a; cbn in *; congruence); exact D).
    destruct (looser_dec _ _ _ _ _ _ _ (ma_in _ _ _ _ _ _ M who) Sz U) as (d & U' & Lo). rewrite <- (ma_txt _ _ _ _ _ _ M), <- (ma_took _ _ _ _ _ _ M) in F.
    pose proof (next_piece _ _ _ _ _ _ R Fr (wide who) F) as Nx. destruct (frame_there (other who) _ _ _ Nx) as (_ & Nxt & _).
    rewrite <- (ma_peer _ _ _ _ _ _ M who) in Sp. destruct (learns_into _ _ _ _ _ Sp (next_meaning _ _ _ _ _ _ _ R (ma_sizes _ _ _ _ _ _ M) Nx U')) as (u' & Sy & Eu & P1 & P2). rewrite (ma_peer _ _ _ _ _ _ M who) in P1, P2.
    eexists; eexists. constructor; [econstructor; [exact R|]; apply (WS_read _ _ _ who pc (Some top) x d kept u'); [exact Nx|rewrite Nxt, (ma_took _ _ _ _ _ _ M), (ma_come _ _ _ _ _ _ M); exact Le|exact U'|exact Sy]| | | | | | | | | | | |];
      cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net].
    + rewrite map_app, filter_app, (ma_same _ _ _ _ _ _ M). reflexivity.
    + intros a. rewrite Eu. unfold at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite EL; reflexivity|rewrite (EO _ E); apply (ma_peer _ _ _ _ _ _ M)].
    + intros a. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite EL; cbn [l_peer]; rewrite P1|rewrite (EO _ E)]; apply (ma_says _ _ _ _ _ _ M).
    + intros a. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite EL; cbn [l_peer]; rewrite P2|rewrite (EO _ E)]; apply (ma_hears _ _ _ _ _ _ M).
    + intros a. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite EL|rewrite (EO _ E)]; apply (ma_out _ _ _ _ _ _ M).
    + intros a. unfold at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite EL; exact Lo|rewrite (EO _ E); apply (ma_in _ _ _ _ _ _ M)].
    + apply (ma_txt _ _ _ _ _ _ M).
    + apply (ma_put _ _ _ _ _ _ M).
    + apply (ma_come _ _ _ _ _ _ M).
    + intros a. unfold at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite Nxt, (ma_took _ _ _ _ _ _ M); reflexivity|apply (ma_took _ _ _ _ _ _ M)].
    + apply (ma_net _ _ _ _ _ _ M).
    + intros a. rewrite said_app, read_app. destruct (ma_sizes _ _ _ _ _ _ M a) as [S1 S2]. split; apply Forall_app; (split; [assumption|]); cbn; [|destruct (is_end who a)]; repeat constructor.
  - (* it refuses: nothing in the other *)
    exists h, w. constructor; cbn [i_txt i_put i_come i_took i_says i_hears i_net]; try (intros a; rewrite (D a : L' a = L a); apply M); try apply M.
    + rewrite filter_app, (ma_same _ _ _ _ _ _ M). cbn. rewrite app_nil_r. reflexivity.
    + intros a H. rewrite (D a : L' a = L a). apply (ma_hears _ _ _ _ _ _ M). unfold at_end in H. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; auto|exact H].
  - assert (EL : forall a, L' a = if is_end who a then Loc (with_flags (l_peer (L a)) false (p_hears (l_peer (L a)))) (l_out (L a)) (l_in (L a)) else L a) by exact D.
    eexists; eexists. constructor; [econstructor; [exact R|]; apply (WS_stop _ _ _ who); apply US_stop; rewrite (ma_peer _ _ _ _ _ _ M), (ma_says _ _ _ _ _ _ M); exact P| | | | | | | | | | | |];
      cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net]; try apply M.
    + rewrite map_app, filter_app, (ma_same _ _ _ _ _ _ M). reflexivity.
    + intros a. rewrite EL. cbn. unfold now_. pose proof (ma_peer _ _ _ _ _ _ M a) as X. destruct who, a; cbn; rewrite <- ?X; reflexivity.
    + intros a. rewrite EL. pose proof (ma_says _ _ _ _ _ _ M a) as X. destruct who, a; cbn in *; auto.
    + intros a. rewrite EL. pose proof (ma_hears _ _ _ _ _ _ M a) as X. destruct who, a; cbn in *; intros [H|H]; try discriminate H; auto.
    + intros a. rewrite EL. pose proof (ma_out _ _ _ _ _ _ M a) as X. destruct (is_end who a); exact X.
    + intros a. rewrite EL. pose proof (ma_in _ _ _ _ _ _ M a) as X. destruct (is_end who a); exact X.
    + intros a. rewrite said_app, read_app. cbn. rewrite !app_nil_r. apply M.
  - eexists; eexists. constructor; [econstructor; [exact R|]; apply (WS_end _ _ _ who clean); [rewrite (ma_peer _ _ _ _ _ _ M); apply (ma_hears _ _ _ _ _ _ M); auto|rewrite (ma_net _ _ _ _ _ _ M); exact N|rewrite (ma_peer _ _ _ _ _ _ M), (ma_says _ _ _ _ _ _ M), (ma_come _ _ _ _ _ _ M), (ma_put _ _ _ _ _ _ M); exact Q]| | | | | | | | | | | |];
      cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net]; try (intros a; rewrite (D a : L' a = L a); apply M); try apply M.
    + rewrite map_app, filter_app, (ma_same _ _ _ _ _ _ M). reflexivity.
    + intros a. unfold at_end. rewrite (ma_net _ _ _ _ _ _ M). reflexivity.
    + intros a. rewrite said_app, read_app. cbn. rewrite !app_nil_r. apply M.
  - assert (EL : forall a, L' a = if is_end who a then Loc (with_flags (l_peer (L a)) false false) (l_out (L a)) (l_in (L a)) else L a) by exact D.
    eexists; eexists. constructor; [econstructor; [exact R|]; apply (WS_leave _ _ _ who); apply US_leave; rewrite (ma_peer _ _ _ _ _ _ M); apply (ma_hears _ _ _ _ _ _ M); tauto| | | | | | | | | | | |];
      cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net]; try apply M.
    + rewrite map_app, filter_app, (ma_same _ _ _ _ _ _ M). reflexivity.
    + intros a. rewrite EL. cbn. unfold now_. pose proof (ma_peer _ _ _ _ _ _ M a) as X. destruct who, a; cbn; rewrite <- ?X; reflexivity.
    + intros a. rewrite EL. pose proof (ma_says _ _ _ _ _ _ M a) as X. destruct who, a; cbn in *; auto.
    + intros a. rewrite EL. pose proof (ma_hears _ _ _ _ _ _ M a) as X. destruct who, a; cbn in *; intros [H|H]; try discriminate H; auto.
    + intros a. rewrite EL. pose proof (ma_out _ _ _ _ _ _ M a) as X. destruct (is_end who a); exact X.
    + intros a. rewrite EL. pose proof (ma_in _ _ _ _ _ _ M a) as X. destruct (is_end who a); exact X.
    + intros a. rewrite said_app, read_app. cbn. rewrite !app_nil_r. apply M.
Qed.
(** ** The execution of HF-X-IV *)
Theorem into_wire t s L : IRun t s -> (forall e, Behaves (pol e) (limit e) e t (L e)) -> exists h w, Matches big t s L h w.
Proof.
  intros R. revert L. induction R as [|t s ev s' R IH S]; intros L B.
  - assert (E : forall e, L e = Loc peer0 dec0 dec0).
    { intros a. specialize (B a). inversion B as [E|? ? ? ? ? ? ? ? ? ? ? ? E|? ? ? ? ? ? ? ? ? ? ? ? ? E|? ? ? E|? ? ? E|? ? ? ? ? E]; try (symmetry in E; destruct (app_cons_not_nil _ _ _ E)); reflexivity. }
    exists [], wst0. constructor; try (intros a; rewrite (E a)); try reflexivity; try (intros a; split; constructor); try constructor; try (split; [apply looser_start; unfold top; lia|reflexivity]).
    all: try (apply looser_start; unfold top; lia); try intros a; destruct a; reflexivity.
  - destruct (behaves_last _ _ _ _ _ _ (B Client)) as (lc & Bc & Dc). destruct (behaves_last _ _ _ _ _ _ (B Server)) as (ls & Bs & Ds).
    destruct (IH (fun e => match e with Client => lc | Server => ls end)) as (h & w & M); [intros []; assumption|].
    apply (matches_step _ _ _ _ _ _ _ _ R M S). intros []; assumption.
Qed.
(** So all that HF-X-IV proves of its executions is proved of this one. *)
Corollary into_run t s L : IRun t s -> (forall e, Behaves (pol e) (limit e) e t (L e)) -> exists h w, WRun Free big h w /\ map shape h = filter no_refusal t.
Proof. intros R B. destruct (into_wire _ _ _ R B) as (h & w & M). exists h, w. split; apply M. Qed.

(** ** The streams never refuse *)
Definition items_of (l : list (bytes * meaning)) : list (nat * item) := flat_map (fun r => match snd r with Some y => [y] | None => [] end) l.
Lemma isaid_shape who h : items_of (isaid who (map shape h)) = carried (said_ who h).
Proof.
  induction h as [|e h IH]; [reflexivity|]. change (e :: h) with ([e] ++ h). rewrite map_app, isaid_app, said_app. unfold items_of, carried in *. rewrite !flat_map_app. f_equal; [|exact IH].
  destruct e as [w n p k x| | | | | |]; try reflexivity. cbn. destruct (is_end w who); reflexivity.
Qed.
Lemma isaid_kept who t : isaid who (filter no_refusal t) = isaid who t.
Proof. induction t as [|e t IH]; [reflexivity|]. unfold isaid in *. destruct e; cbn; rewrite ?IH; reflexivity. Qed.
Lemma said_items t s L h w who : Matches big t s L h w -> u_said (w_u w) who = items_of (isaid who t).
Proof.
  intros M. destruct (read_said _ _ who (wire_units _ _ _ _ (ma_run _ _ _ _ _ _ M))) as (<- & _). rewrite (proj1 (carried_units _ _ _ _ (ma_run _ _ _ _ _ _ M) who)), <- isaid_shape, (ma_same _ _ _ _ _ _ M), isaid_kept. reflexivity.
Qed.
Theorem no_stream_error t s L who pc k c x : IRun t s -> (forall e, Behaves (pol e) (limit e) e t (L e)) -> Descends (items_of (isaid (other who) t)) -> i_hears s who = true ->
  framed (limit who) pc -> sized k -> firstn (length (pc_text pc)) (skipn (i_took s who) (i_txt s (other who))) = pc_text pc -> understand (pol who) pc k (l_in (L who)) = Some (c, x) ->
  exists kept q, LearnsM who (l_peer (L who)) x kept q.
Proof.
  intros IR B D H F Sz N U. destruct (into_wire _ _ _ IR B) as (h & w & M). pose proof (ma_run _ _ _ _ _ _ M) as R.
  assert (Hp : p_hears (l_peer (L who)) = true) by (apply (ma_hears _ _ _ _ _ _ M); auto).
  destruct x as [[i y]|]; [|exists true, (l_peer (L who)); split; auto].
  destruct (looser_dec _ _ _ _ _ _ _ (ma_in _ _ _ _ _ _ M who) Sz U) as (d & U' & _). rewrite <- (ma_txt _ _ _ _ _ _ M), <- (ma_took _ _ _ _ _ _ M) in N.
  pose proof (next_piece _ _ _ _ _ _ R F (wide who) N) as Nx. pose proof (next_meaning _ _ _ _ _ _ _ R (ma_sizes _ _ _ _ _ _ M) Nx U') as Nm. cbn in Nm.
  rewrite <- (said_items _ _ _ _ _ _ M) in D. rewrite <- (ma_peer _ _ _ _ _ _ M) in Hp |- *. destruct (can_read _ _ _ _ _ (wire_units _ _ _ _ R) D Hp Nm) as (kept & s' & S).
  exists kept. inversion S as [| |w0 j z t0 P0 N0 Mv E|w0 j z P0 N0 V0 Lt E|w0 g P0 N0 Lg E| |]; subst; eexists; (split; [exact Hp|]); [eapply Le_item; eassumption|apply Le_late; assumption|eapply Le_bye; eauto].
Qed.
End Both.

(** ** And back *)
(** An execution of HF-X-IV, in which one [pol] and one [limit] serve
    both ends, is one of two ends that behave: so there are such ends for
    all that it can do, and [WRun] asks no more of them than that. *)
Record Seen_ (w : wst) (s : ist) : Prop := {
  se_txt : forall e, i_txt s e = whole_ e (w_txt w e); se_put : forall e, i_put s e = w_put w e; se_come : forall e, i_come s e = w_come w e;
  se_took : forall e, i_took s e = start_of (other e) (w_txt w (other e)) (w_got w e);
  se_says : forall e, i_says s e = p_says (u_end (w_u w) e); se_hears : forall e, i_hears s e = p_hears (u_end (w_u w) e); se_net : forall e, i_net s e = w_net w e }.
Definition choice_of (e : wev) : option N := match e with WSay _ _ _ k _ | WRead _ _ _ k _ _ => k | _ => None end.
Definition loc_of (w : wst) e : loc := Loc (u_end (w_u w) e) (w_out w e) (w_in w e).
Lemma says_back u who x u' : Says u who x u' -> exists q, SpeaksM who (u_end u who) x q /\ u_end u' who = q /\ (forall e, is_end e who = false -> u_end u' e = u_end u e) /\ p_says q = p_says (u_end u who) /\ p_hears q = p_hears (u_end u who).
Proof.
  intros [P S]. destruct x as [[i y]|]; [|subst u'; exists (u_end u who); repeat split; auto].
  inversion S as [w0 j z t P0 M O E|w0 g P0 E| | | | |]; subst; (eexists; split; [split; [exact P|first [eapply Sp_item; eassumption|eapply Sp_bye; reflexivity]]|]); cbn [say_ u_end]; unfold now_; rewrite at_here;
    (split; [reflexivity|]); (split; [intros e N; apply at_there; exact N|]); split; reflexivity.
Qed.
Lemma hears_back u who x kept u' : Hears u who x kept u' -> exists q, LearnsM who (u_end u who) x kept q /\ u_end u' who = q /\ (forall e, is_end e who = false -> u_end u' e = u_end u e) /\ p_says q = p_says (u_end u who) /\ p_hears q = p_hears (u_end u who).
Proof.
  intros [P S]. destruct x as [[i y]|]; [|destruct S as [-> ->]; exists (u_end u who); repeat split; auto].
  inversion S as [| |w0 j z t P0 N0 M E|w0 j z P0 N0 V0 Lt E|w0 g P0 N0 Lg E| |]; subst; (eexists; split; [split; [exact P|first [eapply Le_item; eassumption|apply Le_late; assumption|eapply Le_bye; eauto]]|]); cbn [read_ u_end]; unfold now_; rewrite at_here;
    (split; [reflexivity|]); (split; [intros e N; apply at_there; exact N|]); split; reflexivity.
Qed.
Theorem from_wire pol limit h w : WRun pol limit h w -> Forall (fun e => sized (choice_of e)) h -> exists s, IRun (map shape h) s /\ Seen_ w s /\ forall e, Behaves pol limit e (map shape h) (loc_of w e).
Proof.
  induction 1 as [|h w ev w' R IH S]; intros Sz.
  - exists ist0. split; [constructor|]. split; [constructor; intros []; reflexivity|]. intros e. constructor.
  - apply Forall_app in Sz as [Sz Sk]. inversion Sk as [|? ? Sk1 _]; subst. destruct (IH Sz) as (s & I & Se & B). clear IH Sk Sz. pose proof (records _ _ _ _ R) as K. rewrite map_app. cbn [map].
    assert (Oth : forall a who, is_end a who = false -> is_end who a = false) by (intros [] []; auto).
    destruct Se as [T1 T2 T3 T4 T5 T6 T7].
    destruct S as [who p k x c u F U Sy|who m P M L|who m P N M L|who p k x c kept u N L U Hy|who u St|who clean P N Q|who u St]; cbn [shape choice_of] in *.
    + destruct (says_back _ _ _ _ Sy) as (q & Sp & Eq & Eo & P1 & P2). eexists. split; [econstructor; [exact I|apply IS_say; rewrite T5; exact (proj1 Sy)]|]. split.
      * constructor; intros a; cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net]; auto.
        -- unfold at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite whole_snoc, T1; reflexivity|apply T1].
        -- rewrite T4. unfold at_end. destruct (is_end (other a) who) eqn:E; [apply is_end_eq in E as <-|reflexivity]. symmetry. apply start_more. exact (kp_few _ _ _ _ _ (K a)).
        -- rewrite T5. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; congruence|rewrite (Eo _ E); reflexivity].
        -- rewrite T6. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; congruence|rewrite (Eo _ E); reflexivity].
      * intros a. unfold loc_of. cbn [w_u w_out w_in]. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite at_here, Eq; exact (Be_say _ _ _ _ _ _ _ _ _ _ (B who) F Sk1 U Sp)|].
        rewrite (Eo _ E), at_there by exact E. apply (Be_else _ _ _ _ _ _ (B a)). cbn. auto.
    + eexists. split; [econstructor; [exact I|apply IS_write; [rewrite T5; exact P|exact M|rewrite T1, T2; exact L]]|]. split; [|intros a; apply (Be_else _ _ _ _ _ _ (B a)); reflexivity].
      constructor; intros a; cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net]; auto. rewrite T2. unfold at_end. rewrite T2. reflexivity.
    + eexists. split; [econstructor; [exact I|apply IS_arrive; [rewrite T6; exact P|rewrite T7; exact N|exact M|rewrite T2, T3; exact L]]|]. split; [|intros a; apply (Be_else _ _ _ _ _ _ (B a)); reflexivity].
      constructor; intros a; cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net]; auto. rewrite T3. unfold at_end. rewrite T3. reflexivity.
    + destruct (hears_back _ _ _ _ _ Hy) as (q & Sp & Eq & Eo & P1 & P2). destruct (frame_there (other who) _ _ _ N) as (F1 & F2 & _). eexists. split; [econstructor; [exact I|apply IS_read; [rewrite T6; exact (proj1 Hy)|rewrite T3, T4, <- F2; exact L|rewrite T1, T4; exact F1]]|]. split.
      * constructor; intros a; cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net]; auto.
        -- unfold at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; rewrite F2, T4; reflexivity|apply T4].
        -- rewrite T5. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; congruence|rewrite (Eo _ E); reflexivity].
        -- rewrite T6. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; congruence|rewrite (Eo _ E); reflexivity].
      * intros a. unfold loc_of. cbn [w_u w_out w_in]. destruct (is_end a who) eqn:E.
        -- apply is_end_eq in E as ->. rewrite at_here, Eq. pose proof (proj1 (Forall_forall _ _) (kp_framed _ _ _ _ _ (K (other who))) _ (nth_error_In _ _ N)) as Fr. exact (Be_read _ _ _ _ _ _ _ _ _ _ _ (B who) Fr Sk1 U Sp).
        -- rewrite (Eo _ E), at_there by exact E. apply (Be_else _ _ _ _ _ _ (B a)). cbn. auto.
    + inversion St as [| | | | |w0 P E|]; subst. eexists. split; [econstructor; [exact I|apply IS_stop; rewrite T5; exact P]|]. split.
      * constructor; intros a; cbn; auto; unfold now_, at_end; destruct (is_end a who) eqn:E; auto; apply is_end_eq in E as ->; cbn; auto.
      * intros a. unfold loc_of. cbn [w_u w_out w_in put_ u_end]. unfold now_, at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; exact (Be_stop _ _ _ _ _ (B who))|]. apply (Be_else _ _ _ _ _ _ (B a)). cbn. auto.
    + eexists. split; [econstructor; [exact I|apply IS_end; [rewrite T6; exact P|rewrite T7; exact N|rewrite T5, T3, T2; exact Q]]|]. split; [|intros a; apply (Be_else _ _ _ _ _ _ (B a)); reflexivity].
      constructor; intros a; cbn [w_u w_txt w_put w_come w_got w_out w_in w_net i_txt i_put i_come i_took i_says i_hears i_net]; auto. unfold at_end. rewrite T7. reflexivity.
    + inversion St as [| | | | | |w0 P E]; subst. eexists. split; [econstructor; [exact I|apply IS_leave; right; rewrite T6; exact P]|]. split.
      * constructor; intros a; cbn; auto; unfold now_, at_end; destruct (is_end a who) eqn:E; auto; apply is_end_eq in E as ->; cbn; auto.
      * intros a. unfold loc_of. cbn [w_u w_out w_in put_ u_end]. unfold now_, at_end. destruct (is_end a who) eqn:E; [apply is_end_eq in E as ->; exact (Be_leave _ _ _ _ _ (B who))|]. apply (Be_else _ _ _ _ _ _ (B a)). cbn. auto.
Qed.
