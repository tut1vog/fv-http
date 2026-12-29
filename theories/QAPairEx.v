(** * QA-II-B: requests cut wrongly before, behind and on both sides of an
      intermediary (QA26), and what [QABound.look] leaves out (QA28)

    The rules here are abstract, functions on numbers, of no
    implementation; and nothing is said of the harm that a wrong cut does.

    - [two_sides]: any execution of the client's connection and any of an
      upstream one, with any two rules, are the two parts of an execution
      of the intermediary, if every request sent is one that it makes of
      the request it has in hand;
    - [both_sides]: the intermediary that passes requests on as they are
      ([HFXPairEx.copier]), with [f] in the place of the right length
      downstream and [g] upstream: the downstream connection is cut right
      if and only if [f n = n], the upstream one if and only if [g n = n],
      and there is a history of which [TRJoint.Boundary] says that both
      are.  So all four cases are there ([four_cases]);
    - [loose]: the weakest rule that is [Solid];
    - [head_lost]: two executions with the same requests begun and taken,
      of which one is right and the other wrong: the place of a header
      section must be looked at too;
    - [read_otherwise]: a request is taken at its own octets, all of them,
      and taken for another request.  [Cutting] holds, as does the origin
      of every octet: neither says that what was read is what was written;
    - [same_look]: two executions that look the same, of which one gives
      the client the response to its request and the other that to
      another. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response H1Ser HFOctets HFServerRead HFAssoc HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXProxy HFXHops HFXPairEx QAFrame QARead QAKeep QADiffer QAPair QABound QATold.
From FvHttp Require TRJoint TRCut.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Two executions of connections make one of the intermediary *)
Section Two.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Local Abbreviation pair := (Pair rd ru cd sd cu su G).
Definition as_down (e : xev) : pev F := match ev_gens e with [] => @PDown F e | gs => @PGive F e (map (fun _ => Own) gs) end.
Definition as_up (c : nat) (src : option nat) (e : xev) : pev F := match ev_begun e with [] => @PUp F c e | _ => @PSend F c e src end.
Lemma put_down t b : Run rd cd sd t b -> (forall g, In g (gens t) -> g_own G g) -> pair (map as_down t) (@mkPst F b []).
Proof.
  induction 1 as [|t b e b' R IH S]; intros O; [constructor|]. rewrite map_app. cbn [map]. unfold gens in *. rewrite snoc_flat in O.
  refine (Jt_step _ _ _ _ _ _ _ _ _ _ _ (IH (fun g I => O g (in_or_app _ _ _ (or_introl I)))) _). unfold as_down. destruct (ev_gens e) as [|g gs] eqn:E.
  - apply J_down; [exact S|exact E].
  - apply J_give; [exact S|cbn; rewrite E; discriminate|]. cbn [f_puts h1_front]. rewrite E. assert (O' : forall x, In x (g :: gs) -> g_own G x) by (intros x I; apply O, in_or_app; now right).
    clear -O'. induction (g :: gs) as [|x l IHl]; constructor; [exact (O' _ (or_introl eq_refl))|apply IHl; intros y I; apply O'; now right].
Qed.
Lemma put_up t0 b0 src t b : pair t0 (@mkPst F b0 [jfresh]) -> Run ru cu su t b -> (forall x, In x (begun t) -> MadeOf G t0 src (qi_req x)) -> pair (t0 ++ map (as_up 0 src) t) (@mkPst F b0 [b]).
Proof.
  intros P0. induction 1 as [|t b e b' R IH S]; intros M; [cbn; rewrite app_nil_r; exact P0|]. rewrite map_app, app_assoc. cbn [map]. unfold begun in *. rewrite snoc_flat in M.
  refine (Jt_step _ _ _ _ _ _ _ _ _ _ _ (IH (fun x I => M x (in_or_app _ _ _ (or_introl I)))) _). unfold as_up. destruct (ev_begun e) as [|x xs] eqn:E.
  - exact (J_up _ _ _ _ _ _ _ b0 [] b e b' [] S E).
  - pose proof (begun_one _ _ _ E). subst xs. refine (J_send _ _ _ _ _ _ _ b0 [] b e b' [] x src S E _). apply madeof_more, M, in_or_app. right. now left.
Qed.
Lemma down_downs t : down_ev (map as_down t) = t.
Proof. unfold down_ev. induction t as [|e t IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. unfold as_down. destruct (ev_gens e); reflexivity. Qed.
Lemma up_downs c t : up_ev c (map as_down t) = [].
Proof. unfold up_ev. induction t as [|e t IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. unfold as_down. destruct (ev_gens e); reflexivity. Qed.
Lemma holds_downs t : holds (map as_down t) = [].
Proof. unfold holds. induction t as [|e t IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. unfold as_down. destruct (ev_gens e); reflexivity. Qed.
Lemma down_ups src t : down_ev (map (as_up 0 src) t) = [].
Proof. unfold down_ev. induction t as [|e t IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. unfold as_up. destruct (ev_begun e); reflexivity. Qed.
Lemma up_ups src c t : up_ev c (map (as_up 0 src) t) = if c =? 0 then t else [].
Proof. unfold up_ev. induction t as [|e t IH]; [now destruct (c =? 0)|]. cbn [map flat_map]. rewrite IH. unfold as_up. destruct (ev_begun e), c; reflexivity. Qed.
Theorem two_sides t1 b1 t2 b2 i v : Run rd cd sd t1 b1 -> Run ru cu su t2 b2 -> shown b1 i v -> (forall g, In g (gens t1) -> g_own G g) -> (forall x, In x (begun t2) -> g_send G v (qi_req x)) ->
  exists t s, pair t s /\ down_ev (F := F) t = t1 /\ up_ev 0 t = t2 /\ (forall c, up_ev (S c) t = []) /\ holds t = [(i, v)].
Proof.
  intros R1 R2 Sh O M. pose proof (put_down _ _ R1 O) as P1. pose proof (Jt_step _ _ _ _ _ _ _ _ _ _ _ P1 (J_own _ _ _ _ _ _ _ _ (@PHold F i v) _ eq_refl (PS_hold F G cu su (map as_down t1) b1 [] i v Sh))) as P2.
  pose proof (Jt_step _ _ _ _ _ _ _ _ _ _ _ P2 (J_own _ _ _ _ _ _ _ _ (@POpen F) _ eq_refl (PS_open F G cu su _ b1 []))) as P3. cbn [app] in P3.
  assert (Ho : holds ((map as_down t1 ++ [@PHold F i v]) ++ [@POpen F]) = [(i, v)]).
  { destruct (records_kept F (map as_down t1) [@PHold F i v]) as (E1 & _). destruct (records_kept F (map as_down t1 ++ [@PHold F i v]) [@POpen F]) as (E2 & _). rewrite E2, E1, holds_downs. reflexivity. }
  eexists _, _. split; [apply (put_up _ _ (Some 0) _ _ P3 R2); intros x I; exists i, v; split; [rewrite Ho; reflexivity|exact (M _ I)]|].
  destruct (records_kept F ((map as_down t1 ++ [@PHold F i v]) ++ [@POpen F]) (map (as_up 0 (Some 0)) t2)) as (K1 & _ & _ & _ & K5 & K6).
  assert (Up : forall c, up_ev c ((map as_down t1 ++ [@PHold F i v]) ++ [@POpen F]) = []) by (intros c; unfold up_ev; rewrite !flat_map_app; fold (up_ev (F := F) c); rewrite up_downs; reflexivity).
  split; [rewrite K5, down_ups, app_nil_r; unfold down_ev; rewrite !flat_map_app; fold (down_ev (F := F)); rewrite down_downs; cbn; rewrite !app_nil_r; reflexivity|].
  split; [rewrite K6, Up, up_ups; reflexivity|]. split; [intros c; rewrite K6, Up, up_ups; reflexivity|]. rewrite K1, Ho. unfold holds. clear. enough (E : forall l, flat_map (fun e : pev F => match e with PHold i v => [(i, v)] | _ => [] end) (map (as_up 0 (Some 0)) l) = []) by (rewrite E; reflexivity).
  induction l as [|e l IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. unfold as_up. destruct (ev_begun e); reflexivity.
Qed.
End Two.

(** ** A wrong length on either side *)
Definition n_a : nat := len ga.
Lemma solid_off d f : (forall n, 0 < n -> 0 < f n) -> Solid (off d f).
Proof.
  intros P. destruct (solid_std d) as [A B]. constructor; [|exact B]. intros v q m due z (z0 & u & T & E & L). apply A in T. pose proof (P (len (v_in v) - len z0) ltac:(lia)). rewrite E in *. rewrite length_app in *. lia.
Qed.
Lemma off_side c d f : c_persist c = true -> ReqPersists (k_proxy d) qa -> (forall n, 0 < n -> 0 < f n) -> exists t b, Run (off d f) c d t b /\ gens t = [] /\ (forall x, In x (begun t) -> qi_req x = qa) /\ nth_error (s_log (snd b)) 0 = Some (Took qa) /\
  (Cutting t <-> f n_a = n_a).
Proof.
  intros Pc Pq P. set (job := fun _ : nat => qa).
  assert (Le : f n_a <= TRCut.upto (TRCut.size (txt job)) (S (f n_a))) by (refine (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) _); apply upto_enough; intros; exact fine_a).
  destruct (off_took job (fun _ => 1) (fun _ => ok3) c d (fun _ => fine_a) (fun _ => eq_refl) Pc f (S (f n_a)) (Nat.lt_0_succ _) Pq Le) as (t & b & R & Tb & Tt & Tg & Nh).
  exists t, b. split; [exact R|]. split; [exact Tg|]. split; [rewrite Tb; intros x I; apply in_map_iff in I as (i & <- & _); reflexivity|].
  split; [destruct (takes_num _ _ _ _ _ R) as (<- & _); rewrite Tt; reflexivity|]. unfold Cutting, Whole_, Placed. rewrite Tb, Tt. split.
  - intros (W & _). destruct (W _ _ (or_introl eq_refl) eq_refl) as (y & I & (A1 & A2)). apply in_map_iff in I as (i & <- & _). cbn in A1, A2. destruct i as [|i]; [cbn in A2; exact A2|].
    pose proof (upto_more job (fun _ => fine_a) 0 (S i) ltac:(lia)) as U. cbn [TRCut.upto] in U, A1. lia.
  - intros E. split; [|intros t1 i q t2 X; destruct (Nh i q); rewrite X; apply in_or_app; right; now left]. intros x q [<-|[]] _. exists (ask job 0). split; [now left|]. split; [reflexivity|]. exact E.
Qed.
Theorem both_sides f g : (forall n, 0 < n -> 0 < f n) -> (forall n, 0 < n -> 0 < g n) ->
  exists t s h, Pair (off px f) (off origin2 g) cl2 px cx origin2 copier t s /\ Told_as (tag_all cl2 px t) h /\
    (Cutting (down_ev (F := h1_front cl2 px) t) <-> f n_a = n_a) /\ (Cutting (up_ev 0 t) <-> g n_a = n_a) /\ (forall c, up_ev (S c) t = []) /\ holds t = [(0, Whole qa)] /\
    (TRJoint.Boundary h <-> f n_a = n_a /\ g n_a = n_a).
Proof.
  intros Pf Pg. assert (Q1 : ReqPersists (k_proxy px) qa) by (apply persists_iff; split; [reflexivity|left; vm_compute; lia]). assert (Q2 : ReqPersists (k_proxy origin2) qa) by (apply persists_iff; split; [reflexivity|left; vm_compute; lia]).
  destruct (off_side cl2 px f eq_refl Q1 Pf) as (t1 & b1 & R1 & G1 & _ & L1 & C1). destruct (off_side cx origin2 g eq_refl Q2 Pg) as (t2 & b2 & R2 & _ & B2 & _ & C2).
  destruct (two_sides (off px f) (off origin2 g) cl2 px cx origin2 copier t1 b1 t2 b2 0 (Whole qa) R1 R2 L1) as (t & s & R & D & U & N & H); [rewrite G1; intros x []|intros x I; cbn; rewrite (B2 _ I); reflexivity|].
  destruct (told_all _ _ _ _ _ _ _ (solid_off px f Pf) (solid_off origin2 g Pg) _ _ R) as (h & T & _). exists t, s, h. split; [exact R|]. split; [exact T|]. rewrite D, U. do 4 (split; [assumption|]).
  rewrite (boundary_all _ _ _ _ _ _ _ (solid_off px f Pf) (solid_off origin2 g Pg) _ _ _ R T). unfold Cuts. rewrite D, C1, <- C2. split.
  - intros (A & B). split; [exact A|]. specialize (B 0). rewrite U in B. exact B.
  - intros (A & B). split; [exact A|]. intros [|c]; [rewrite U; exact B|rewrite N; exact cutting_none].
Qed.
(** Right on both sides; wrong downstream alone; upstream alone; on both. *)
Corollary four_cases (wd wu : bool) : exists f g t s, Pair (off px f) (off origin2 g) cl2 px cx origin2 copier t s /\
  (Cutting (down_ev (F := h1_front cl2 px) t) <-> wd = false) /\ (Cutting (up_ev 0 t) <-> wu = false).
Proof.
  set (h := fun w : bool => fun n => if w then S n else n). assert (P : forall w n, 0 < n -> 0 < h w n) by (intros [] n; cbn; lia). assert (E : forall w, h w n_a = n_a <-> w = false) by (intros []; cbn; split; intros X; try reflexivity; try discriminate X; lia).
  destruct (both_sides (h wd) (h wu) (P wd) (P wu)) as (t & s & _ & R & _ & A & B & _). exists (h wd), (h wu), t, s. rewrite A, B, !E. split; [exact R|]. split; reflexivity.
Qed.

(** ** What must be looked at, and what is not seen *)
Definition loose : rule := mkRule (fun v a m due z => forall q, a = Took q -> len z < len (v_in v)) (fun v q => v_in v <> []) (fun _ _ _ => True).
Theorem loose_solid : Solid loose.
Proof. constructor; [intros v q m due z H; exact (H _ eq_refl)|auto]. Qed.
Theorem solid_loose r : Solid r <-> Within r loose.
Proof.
  split; [intros [A B]; repeat split|intros W; exact (solid_within _ _ W loose_solid)]; cbn [r_take r_head loose]; [intros v a m due z H q ->; exact (A _ _ _ _ _ H)|exact B].
Qed.
(** One request has come in whole. *)
Lemma one_in r : exists t k s, Run r cl2 origin2 t (k, s) /\ begun t = [mkQinst 0 qa ga 0] /\ takes t = [] /\ overs ToServer t = [] /\ (forall i q, ~ In (XsHead i q) t) /\ s_log s = [] /\ s_mode s = Reading /\ s_write s = WOpen /\ s_end s = EOpen /\ s_in s = ga /\ s_all s = ga /\ c_out k = ga.
Proof.
  destruct (here_write (fun _ => qa) (fun _ => 1) (fun _ => ok3) cl2 origin2 (fun _ => fine_a) (fun _ => eq_refl) eq_refl r 0 0 0 0 [] cfresh sfresh (Run_here _ _ _)) as (k & s & R & H); [constructor; try reflexivity; cbn; lia|reflexivity|].
  eexists _, k, s. split; [exact R|]. destruct H as [H1 H2 H3 H4 H5 H6 H7 H8 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 T1 T2 L1 L2 L3 L4]. do 3 (split; [reflexivity|]). split; [intros i q [I|[I|[I|[]]]]; discriminate I|]. repeat split; try assumption.
Qed.

Lemma ask_step r t k s e : Run r cl2 origin2 t (k, s) -> server_ev e = true -> asks e = true -> s_write s = WOpen -> s_all (sapply e s) = s_all s -> s_end (sapply e s) = s_end s -> Reads r e s -> xfacts e (k, s) -> Run r cl2 origin2 (t ++ [e]) (xapply e (k, s)).
Proof.
  intros R Sv A W E1 E2 Rd Fa. refine (Run_step _ _ _ _ _ _ _ R _). split; [|split; [reflexivity|exact Fa]]. unfold Asks, SAsks. cbn [fst snd]. rewrite Sv, A, E1, E2. split; [auto|]. split; [exact (proj1 (both_begin _ _ _ _ _ R))|exact (fin_same _ _ _ _)].
Qed.
Theorem head_lost : exists t b t' b', Run loose cl2 origin2 t b /\ Run loose cl2 origin2 t' b' /\ begun t = begun t' /\ takes t = takes t' /\ Cutting t /\ ~ Cutting t'.
Proof.
  destruct (one_in loose) as (t & k & s & R & B & T & O & Nh & Lg & Md & W & En & I0 & A0 & _). assert (Re : reached t = 0) by (unfold reached; rewrite O; reflexivity).
  assert (R1 : Run loose cl2 origin2 (t ++ [XsHead 0 qa]) (xapply (XsHead 0 qa) (k, s))) by (apply ask_step; try reflexivity; try assumption; [cbn [Reads view r_head loose v_in]; rewrite I0; vm_compute; discriminate|cbn [xfacts snd]; rewrite Lg; auto]).
  assert (R2 : Run loose cl2 origin2 (t ++ [XsPass 0 1 Reading]) (xapply (XsPass 0 1 Reading) (k, s))).
  { apply ask_step; try reflexivity; try assumption; [split; [discriminate|exact I]|]. cbn [xfacts snd]. unfold spos. rewrite I0, A0, Md. split; [lia|]. split; [vm_compute; lia|discriminate]. }
  assert (R3 : Run loose cl2 origin2 ((t ++ [XsPass 0 1 Reading]) ++ [XsHead 0 qa]) (xapply (XsHead 0 qa) (xapply (XsPass 0 1 Reading) (k, s)))).
  { unfold xapply at 2. cbn [fst snd]. apply ask_step; try reflexivity; try assumption; [cbn [Reads view r_head loose v_in sapply s_in]; rewrite I0; vm_compute; discriminate|cbn [xfacts snd sapply s_log s_mode]; rewrite Lg; auto]. }
  assert (H1 : seen (t ++ [XsHead 0 qa]) = [(0, None)] /\ seen ((t ++ [XsPass 0 1 Reading]) ++ [XsHead 0 qa]) = [(1, None)]).
  { assert (S0 : seen t = [] /\ ahead t = false).
    { destruct (seen_from _ _ _ _ _ R) as (X & _ & Y). assert (Sn : seen t = []).
      { destruct (seen t) as [|(a & [z|]) l]; [reflexivity|..]; exfalso; [destruct (proj1 (X a z) (or_introl eq_refl)) as (x & q & I1 & _); rewrite T in I1; destruct I1|]. destruct (Y a (or_introl eq_refl)) as (t1 & i & q & t2 & E & _). apply (Nh i q). rewrite E. apply in_or_app. right. now left. }
      split; [exact Sn|]. destruct (ahead t) eqn:Ah; [|reflexivity]. destruct (ahead_last _ _ _ _ _ R Ah) as (l & E). rewrite Sn in E. destruct l; discriminate E. }
    destruct S0 as (S0 & Ah). rewrite !seen_one, !ahead_one, Ah, S0, reached_one, Re. cbn [ahead1]. destruct (1 =? 0); auto. }
  destruct H1 as (H1 & H2). exists (t ++ [XsHead 0 qa]), (xapply (XsHead 0 qa) (k, s)), ((t ++ [XsPass 0 1 Reading]) ++ [XsHead 0 qa]), (xapply (XsHead 0 qa) (xapply (XsPass 0 1 Reading) (k, s))).
  assert (Bg : begun (t ++ [XsHead 0 qa]) = begun t /\ begun ((t ++ [XsPass 0 1 Reading]) ++ [XsHead 0 qa]) = begun t) by (unfold begun; rewrite !flat_map_app; cbn; rewrite !app_nil_r; auto). destruct Bg as (B1 & B2).
  split; [exact R1|]. split; [exact R3|]. split; [congruence|]. split; [unfold takes; rewrite !flat_map_app; cbn; rewrite !app_nil_r; reflexivity|]. rewrite (cutting_seen _ _ _ _ _ R1), (cutting_seen _ _ _ _ _ R3), H1, H2. unfold written. rewrite B1, B2, B. cbn [map qi_at qi_text]. split.
  - constructor; [|constructor]. exists (0 + len ga). split; [now left|exact I].
  - intros X. inversion X as [|v l (z & [E|[]] & _) _]; subst. discriminate E.
Qed.
(** QA-F12: where an octet is from, and that the cut is right, say nothing
    of what was read. *)
Theorem read_otherwise : exists t b y x, Run loose cl2 origin2 t b /\ Cutting t /\ begun t = [y] /\ takes t = [x] /\ SameSpan y x /\ tk_entry x = Took qb /\ qi_req y = qa /\ qb <> qa /\
  forall p v, nth_error (ins ToServer t) p = Some v -> nth_error (qi_text y) (p - qi_at y) = Some v.
Proof.
  destruct (one_in loose) as (t & k & s & R & B & T & O & Nh & Lg & Md & W & En & I0 & A0 & _). set (e := XsTake 0 (Took qb) 0 (len ga) Reading false).
  assert (R1 : Run loose cl2 origin2 (t ++ [e]) (xapply e (k, s))).
  { apply ask_step; try reflexivity; try assumption; [split; [discriminate|]; cbn [r_take loose view v_in]; intros q _; rewrite I0; vm_compute; lia|]. cbn [e xfacts snd]. unfold spos. rewrite I0, A0, Lg. split; [reflexivity|]. lia. }
  exists (t ++ [e]), (xapply e (k, s)), (mkQinst 0 qa ga 0), (mkTaking 0 (Took qb) 0 (len ga)). assert (B1 : begun (t ++ [e]) = [mkQinst 0 qa ga 0]) by (unfold begun in *; rewrite flat_map_app, B; reflexivity). assert (T1 : takes (t ++ [e]) = [mkTaking 0 (Took qb) 0 (len ga)]) by (unfold takes in *; rewrite flat_map_app, T; reflexivity).
  split; [exact R1|]. split.
  { split; [|intros t1 i q t2 E; exfalso; assert (X : In (XsHead i q) (t ++ [e])) by (rewrite E; apply in_or_app; right; now left); apply in_app_or in X as [X|[X|[]]]; [exact (Nh _ _ X)|discriminate X]].
    intros x q I1 _. rewrite T1 in I1. destruct I1 as [<-|[]]. rewrite B1. eexists. split; [now left|]. split; reflexivity. }
  do 2 (split; [assumption|]). split; [split; reflexivity|]. do 2 (split; [reflexivity|]). split; [vm_compute; discriminate|].
  intros p v N. unfold ins in N. rewrite flat_map_app in N. cbn in N. rewrite app_nil_r in N. fold (ins ToServer t) in N. rewrite <- (state_ins _ _ _ ToServer _ _ R) in N. cbn [r_side snd qi_text qi_at] in *. rewrite A0 in N. rewrite Nat.sub_0_r. exact N.
Qed.
(** Whom a response was made for: HF-X itself has the two executions. *)
Theorem same_look : exists t t' s s', PRun copier cx origin2 jfresh t s /\ PRun copier cx origin2 jfresh t' s' /\ Alike (look (cd := cl2) (sd := px) t) (look (cd := cl2) (sd := px) t') /\ Cuts (cd := cl2) (sd := px) t /\ Cuts (cd := cl2) (sd := px) t' /\ Paired cl2 px t /\ ~ Paired cl2 px t'.
Proof.
  destruct wire_blind as (t & t' & s & s' & R & R' & E & P & N). exists t, t', s, s'. split; [exact R|]. split; [exact R'|]. split; [|split; [exact (cuts_std _ _ _ _ _ _ _ R)|split; [exact (cuts_std _ _ _ _ _ _ _ R')|auto]]].
  assert (Fd : forall u : list (pev (h1_front cl2 px)), down_ev u = flat_map (fun x : cev (h1_front cl2 px) => match x with CDown e => [e] | _ => [] end) (conns u)).
  { induction u as [|x u IH]; [reflexivity|]. unfold down_ev, conns in *. cbn [flat_map]. rewrite flat_map_app, <- IH. destruct x; reflexivity. }
  assert (Fu : forall c (u : list (pev (h1_front cl2 px))), up_ev c u = flat_map (fun x : cev (h1_front cl2 px) => match x with CUp c' e => if c' =? c then [e] else [] | _ => [] end) (conns u)).
  { intros c. induction u as [|x u IH]; [reflexivity|]. unfold up_ev, conns in *. cbn [flat_map]. rewrite flat_map_app, <- IH. destruct x; cbn [ev_up ev_conn flat_map app]; rewrite ?app_nil_r; reflexivity. }
  split; unfold look, look1; cbn [fst snd]; [|intros c]; [rewrite (Fd t), (Fd t'), E|rewrite (Fu c t), (Fu c t'), E]; reflexivity.
Qed.
