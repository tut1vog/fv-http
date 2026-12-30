(** * SD-2.1-B2 (file TRPass): HF's executions of an intermediary, with
      the source of every octet

    [HFXProxy] already has the intermediary's own act: [PPick] takes a
    response in hand and [PGive] names the one that the new response is
    made of, whichever it is.  What it does not have is who the response
    in hand was made for by its server, which octets go into which, and
    what the client uses.  Here these are put next to it, HTTP/1.1 on both
    sides.

    - [JRun]: one execution of all connections, each by itself one of
      [TRMade1].  An octet that is written to the client names the octets
      upstream it is taken from; each has arrived before, and that is all
      that is asked.  A request upstream names what it was sent for;
    - [pass_fair], [pass_exact], [pass_is], [pass_chain]: [TRRelay] holds
      of every one;
    - [pair_pass]: every execution of [HFXProxy] is had so with any
      sources, any origins and any draws that were there in time.  So the
      connections, in whatever order, tell none of them;
    - [turns_right]: what an implementation has to show, for HTTP/1.1. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAPair QABound TRBook TRHop TRCommon TROrigin TRDesync TRDesyncVia TRUnits TRMade1 TRSpots TRRelay TRSides.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Inductive jev := JDn (e : rev1) (ds : list (list (nat * nat))) | JUp (c : nat) (e : rev1) (o : list (Origin nat)).
Definition dn (t : list jev) : list rev1 := flat_map (fun e => match e with JDn e _ => [e] | _ => [] end) t.
Definition ups (c : nat) (t : list jev) : list rev1 := flat_map (fun e => match e with JUp c' e _ => if c' =? c then [e] else [] | _ => [] end) t.
(** For each octet written to the client: from which connections and octets. *)
Definition draws (t : list jev) : list (list (nat * nat)) := flat_map (fun e => match e with JDn _ ds => ds | _ => [] end) t.
Definition origs (c : nat) (t : list jev) : list (Origin nat) := flat_map (fun e => match e with JUp c' _ o => if c' =? c then o else [] | _ => [] end) t.
Definition out1 (e : rev1) : nat := len (labels [e]).
Definition arrived (c : list xev) : nat := len (ins ToClient c).
Lemma dn_app a b : dn (a ++ b) = dn a ++ dn b. Proof. apply flat_map_app. Qed.
Lemma ups_app c a b : ups c (a ++ b) = ups c a ++ ups c b. Proof. apply flat_map_app. Qed.
Lemma draws_app a b : draws (a ++ b) = draws a ++ draws b. Proof. apply flat_map_app. Qed.
Lemma origs_app c a b : origs c (a ++ b) = origs c a ++ origs c b. Proof. apply flat_map_app. Qed.
Section Pass.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Inductive JRun : list jev -> Prop :=
| JR_here : JRun []
| JR_dn t e ds : JRun t -> (exists b, RRun rd cd sd (dn t ++ [e]) b) -> len ds = out1 e ->
    Forall (Forall (fun x => snd x < arrived (conn (ups (fst x) t)))) ds -> JRun (t ++ [JDn e ds])
| JR_up t c e o : JRun t -> (exists b, RRun ru cu su (ups c t ++ [e]) b) -> len o = len (begun (conn [e])) ->
    Forall (fun x => match x with ClientRequest i => Begun1 i (conn (dn t)) | ProxyOwn => True end) o -> JRun (t ++ [JUp c e o]).
Theorem jrun_dn t : JRun t -> exists b, RRun rd cd sd (dn t) b.
Proof. induction 1 as [|t e ds R IH X _ _|t c e o R IH X _ _]; [exists jfresh; constructor| |]; rewrite dn_app; cbn; [exact X|rewrite app_nil_r; exact IH]. Qed.
Theorem jrun_up t c : JRun t -> exists b, RRun ru cu su (ups c t) b.
Proof.
  induction 1 as [|t e ds R IH X _ _|t c' e o R IH X _ _]; [exists jfresh; constructor| |]; rewrite ups_app; cbn; [rewrite app_nil_r; exact IH|]. destruct (Nat.eqb_spec c' c) as [->|N]; [exact X|cbn; rewrite app_nil_r; exact IH].
Qed.
Lemma draws_len t : JRun t -> len (draws t) = len (labels (dn t)).
Proof. induction 1 as [|t e ds R IH X L _|t c e o R IH X _ _]; [reflexivity| |]; rewrite draws_app, dn_app, labels_app, !length_app, IH; f_equal. cbn. rewrite app_nil_r, L. unfold out1. cbn. now rewrite app_nil_r. Qed.
Lemma origs_len t c : JRun t -> len (origs c t) = len (begun (conn (ups c t))).
Proof.
  assert (B : forall a b, begun (a ++ b) = begun a ++ begun b) by (intros a b; apply flat_map_app).
  induction 1 as [|t e ds R IH X L _|t c' e o R IH X L _]; [reflexivity| |]; rewrite origs_app, ups_app, conn_app, B, !length_app, IH; f_equal. cbn. rewrite !app_nil_r. destruct (c' =? c); [rewrite L; reflexivity|reflexivity].
Qed.
Lemma origs_begun t c i : JRun t -> In (ClientRequest i) (origs c t) -> Begun1 i (conn (dn t)).
Proof.
  induction 1 as [|t e ds R IH X L _|t c' e o R IH X L F]; [intros []| |]; rewrite origs_app, dn_app, conn_app; intros I; apply begun1_more; apply in_app_or in I as [I|I]; auto; cbn in I; [contradiction|].
  rewrite app_nil_r in I. destruct (c' =? c); [|destruct I]. rewrite Forall_forall in F. exact (F _ I).
Qed.
Lemma draws_arrived t c p' l : JRun t -> In l (draws t) -> In (c, p') l -> p' < arrived (conn (ups c t)).
Proof.
  assert (Up : forall a b, arrived a <= arrived (a ++ b)) by (intros a b; unfold arrived, ins; rewrite flat_map_app, length_app; lia).
  induction 1 as [|t e ds R IH X L F|t c' e o R IH X L F]; [intros []| |]; rewrite draws_app, ups_app, conn_app; intros I J; (refine (Nat.lt_le_trans _ _ _ _ (Up _ _))); apply in_app_or in I as [I|I]; auto; cbn in I; [|contradiction].
  rewrite app_nil_r in I. rewrite Forall_forall in F. specialize (F _ I). rewrite Forall_forall in F. exact (F _ J).
Qed.

(** ** What [TRRelay] says of it *)
Definition sent_for (t : list jev) (c j : nat) (o : Origin nat) : Prop := nth_error (origs c t) j = Some o.
Definition drew_ (t : list jev) (_ : unit) (p c : nat) (_ : unit) (p' : nat) : Prop := exists l, nth_error (draws t) p = Some l /\ In (c, p') l.
Definition Pass_facts (t : list jev) := Relay_facts (side1 (dn t)) (fun c => side1 (ups c t)) (sent_for t) (drew_ t).
Definition Pass_desync (t : list jev) := Relay_desync (side1 (dn t)) (fun c => side1 (ups c t)) (sent_for t) (drew_ t).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Section Of.
Variable t : list jev.
Hypothesis R : JRun t.
Lemma fair_dn : Fair (side1 (dn t)). Proof. destruct (jrun_dn _ R) as (b & Rb). exact (fair1 _ _ _ _ _ Sd Rb). Qed.
Lemma fair_up c : Fair (side1 (ups c t)). Proof. destruct (jrun_up _ c R) as (b & Rb). exact (fair1 _ _ _ _ _ Su Rb). Qed.
Lemma sent_one c j o o' : sent_for t c j o -> sent_for t c j o' -> o = o'. Proof. unfold sent_for. congruence. Qed.
Lemma sent_there c q j i : s_deeds (side1 (ups c t)) (Asked q j) -> sent_for t c j (ClientRequest i) -> exists a, s_deeds (side1 (dn t)) (Asked a i).
Proof.
  intros _ S. apply nth_error_In in S. pose proof (origs_begun _ _ _ R S) as B. destruct (nth_error (begun (conn (dn t))) i) as [y|] eqn:N; [|apply nth_error_None in N; unfold Begun1 in B; lia].
  exists (true, qi_at y). apply asked_in. eauto.
Qed.
Theorem pass_exact : Core (Pass_facts t) <-> ~ Pass_desync t.
Proof. exact (relay_exact _ _ _ fair_dn fair_up sent_one sent_there _). Qed.
(** An octet that the client was given in the answer to [i] is from what
    was made for a request that was sent for another, or for none. *)
Definition Mixed_up : Prop := exists p k i l c p' k', Octet (dn t) p k /\ Right (dn t) k i /\ nth_error (draws t) p = Some l /\ In (c, p') l /\ Octet (ups c t) p' k' /\
  forall j, Right (ups c t) k' j -> ~ sent_for t c j (ClientRequest i).
Theorem mixed_is : Misdrawn (side1 (dn t)) (fun c => side1 (ups c t)) (sent_for t) (drew_ t) <-> Mixed_up.
Proof.
  destruct (jrun_dn _ R) as (b & Rb). split.
  - intros (x & p & q & i & c & y & p' & (k & i0 & y0 & O & M & N & ->) & A & (l & Nl & I) & H). apply asked_in in A as (y1 & N1 & E). injection E as E. pose proof (one_place _ _ _ Sd _ _ Rb _ _ _ _ N N1 E) as <-.
    destruct H as [(k' & O' & M')|(q' & j & o & (k' & j0 & y2 & O' & M' & N2 & ->) & A' & S & Ne)]; exists p, k, i0, l, c, p', k'; (split; [exact O|]); (split; [exact M|]); (split; [exact Nl|]); (split; [exact I|]); (split; [exact O'|]); intros j1 M1; unfold Right in *; [congruence|].
    destruct (jrun_up _ c R) as (b' & Rb'). apply asked_in in A' as (y3 & N3 & E'). injection E' as E'. pose proof (one_place _ _ _ Su _ _ Rb' _ _ _ _ N2 N3 E') as <-. assert (j1 = j0) as -> by congruence. intros S'. exact (Ne (sent_one _ _ _ _ S S')).
  - intros (p & k & i & l & c & p' & k' & O & M & Nl & I & O' & Z). destruct (jrun_up _ c R) as (b' & Rb').
    pose proof (makes_begun _ _ _ _ _ _ _ Rb M) as B. destruct (nth_error (begun (conn (dn t))) i) as [y|] eqn:N; [|apply nth_error_None in N; unfold Begun1 in B; lia].
    exists tt, p, (true, qi_at y), i, c, tt, p'. split; [exists k, i, y; auto|]. split; [apply asked_in; eauto|]. split; [now exists l|].
    destruct (octet_cause _ _ _ _ _ Rb' _ _ O') as [(j & q & F & A & Rj)|F]; [right|now left]. pose proof (makes_begun _ _ _ _ _ _ _ Rb' Rj) as Bj. unfold Begun1 in Bj. rewrite <- (origs_len _ c R) in Bj.
    destruct (nth_error (origs c t) j) as [o|] eqn:No; [|apply nth_error_None in No; lia].
    exists q, j, o. split; [exact F|]. split; [exact A|]. split; [exact No|]. intros ->. exact (Z _ Rj No).
Qed.
Theorem pass_is : Pass_desync t <-> TRMade1.Desync_plus (dn t) \/ (exists c, TRMade1.Desync_plus (ups c t)) \/ Mixed_up.
Proof. unfold Pass_desync. rewrite (relay_is _ _ _ fair_dn fair_up sent_there), mixed_is. reflexivity. Qed.
Theorem pass_chain p n l c p' k j : ~ Pass_desync t -> Takes (dn t) p n -> nth_error (draws t) p = Some l -> In (c, p') l -> Octet (ups c t) p' k -> Right (ups c t) k j -> sent_for t c j (ClientRequest n).
Proof.
  intros N T Nl I O M. destruct (jrun_up _ c R) as (b' & Rb'). pose proof (makes_begun _ _ _ _ _ _ _ Rb' M) as B. pose proof B as B'. unfold Begun1 in B'. rewrite <- (origs_len _ _ R) in B'.
  destruct (nth_error (origs c t) j) as [o|] eqn:No; [|apply nth_error_None in No; lia]. destruct (nth_error (begun (conn (ups c t))) j) as [y|] eqn:Ny; [|apply nth_error_None in Ny; unfold Begun1 in B; lia].
  assert (o = ClientRequest n) as ->; [|exact No]. refine (chain_right _ _ _ fair_dn fair_up sent_there _ tt p n c tt p' (true, qi_at y) j o N T _ _ _ No); [now exists l|exists k, j, y; auto|apply asked_in; eauto].
Qed.
(** *** What an implementation has to show
    Of its own acts: a server makes what it writes for the request that
    the response is counted for; the client uses what it reads for the
    request it files it for; and the intermediary takes what it gives for
    [i] from what was made for a request sent for [i].  The rest is of the
    octets on each connection alone. *)
Definition Own_draws : Prop := forall p k i l c p', Octet (dn t) p k -> Right (dn t) k i -> nth_error (draws t) p = Some l -> In (c, p') l ->
  exists k' j, Octet (ups c t) p' k' /\ Right (ups c t) k' j /\ sent_for t c j (ClientRequest i).
Definition Turns (e : list rev1) : Prop := Made_in_turn e /\ Used_as_filed e /\ Counted_alike e.
Theorem turns_right : Turns (dn t) -> (forall c, Turns (ups c t)) -> Own_draws -> ~ Desync (wire_deeds (conn (dn t))) -> (forall c, ~ Desync (wire_deeds (conn (ups c t)))) -> ~ Pass_desync t.
Proof.
  intros (A1 & A2 & A3) B O Nd Nu D. apply pass_is in D as [D|[(c & D)|(p & k & i & l & c & p' & k' & Ok & M & Nl & I & O' & Z)]].
  - destruct (jrun_dn _ R) as (b & Rb). apply (desync_is _ _ _ Sd _ _ Rb) in D as [D|D]; [exact (Nd D)|exact (turn_fine _ _ _ Sd _ _ Rb A1 A2 A3 D)].
  - destruct (jrun_up _ c R) as (b & Rb), (B c) as (B1 & B2 & B3). apply (desync_is _ _ _ Su _ _ Rb) in D as [D|D]; [exact (Nu _ D)|exact (turn_fine _ _ _ Su _ _ Rb B1 B2 B3 D)].
  - destruct (O _ _ _ _ _ _ Ok M Nl I) as (k1 & j & O1 & M1 & S). unfold Octet in *. assert (k1 = k') as -> by congruence. exact (Z _ M1 S).
Qed.
End Of.

(** ** Every execution of [HFXProxy], with any of these *)
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Local Abbreviation PairR := (Pair rd ru cd sd cu su G).
Variables (srcd : nat -> option nat) (srcu : nat -> nat -> option nat) (orig : nat -> nat -> Origin nat) (from : nat -> list (nat * nat)).
Record In_time (t : list (pev F)) : Prop := {
  it_dn : Ready srcd (down_ev t);
  it_up : forall c, Ready (srcu c) (up_ev c t);
  it_from : forall t1 e t2 v p c p', t = t1 ++ e :: t2 -> down_ev [e] = [XsWrite v] -> wrote_ (down_ev t1) <= p < wrote_ (down_ev t1) + len v -> In (c, p') (from p) -> p' < arrived (up_ev c t1);
  it_orig : forall t1 e t2 c x i, t = t1 ++ e :: t2 -> up_ev c [e] = [x] -> begun [x] <> [] -> orig c (len (begun (up_ev c t1))) = ClientRequest i -> Begun1 i (down_ev t1) }.
Lemma in_time_front t e : In_time (t ++ [e]) -> In_time t.
Proof.
  intros [A B C D]. constructor.
  - intros c1 v c2 p j E. apply (A c1 v (c2 ++ down_ev [e])). change (down_ev (t ++ [e])) with (flat_map (ev_down F) (t ++ [e])). rewrite flat_map_app. change (flat_map (ev_down F) t) with (down_ev t). now rewrite E, <- app_assoc.
  - intros c c1 v c2 p j E. apply (B c c1 v (c2 ++ up_ev c [e])). change (up_ev c (t ++ [e])) with (flat_map (ev_up F c) (t ++ [e])). rewrite flat_map_app. change (flat_map (ev_up F c) t) with (up_ev c t). now rewrite E, <- app_assoc.
  - intros t1 e1 t2 v p c p' ->. apply (C t1 e1 (t2 ++ [e])). now rewrite <- app_assoc.
  - intros t1 e1 t2 c x i ->. apply (D t1 e1 (t2 ++ [e])). now rewrite <- app_assoc.
Qed.
Lemma rrun_front r cc sc a b s : RRun r cc sc (a ++ b) s -> exists s0, RRun r cc sc a s0.
Proof.
  revert s. induction b as [|e b IH] using rev_ind; intros s X; [rewrite app_nil_r in X; eauto|]. rewrite app_assoc in X.
  inversion X as [E|t0 s0 src X0 _ E|t0 s0 v ks s1 X0 _ _ _ E|t0 s0 e0 s1 X0 _ _ E|t0 s0 p n X0 _ _ E]; [destruct (a ++ b); discriminate E| | | |]; apply app_inj_tail in E as [-> _]; exact (IH _ X0).
Qed.
Definition drawn_of (e : rev1) : list (list (nat * nat)) := match e with RWrite _ ks => map from ks | _ => [] end.
Definition origs_of (c n : nat) (e : rev1) : list (Origin nat) := map (fun _ => orig c n) (begun (conn [e])).
Lemma jrun_downs l : forall j b, JRun j -> RRun rd cd sd (dn j ++ l) b -> (forall v ks p c p', In (RWrite v ks) l -> In p ks -> In (c, p') (from p) -> p' < arrived (conn (ups c j))) -> JRun (j ++ map (fun e => JDn e (drawn_of e)) l).
Proof.
  induction l as [|e l IH] using rev_ind; intros j b R X H; [cbn; now rewrite app_nil_r|]. rewrite map_app, app_assoc. rewrite app_assoc in X. destruct (rrun_front _ _ _ _ _ _ X) as (b0 & X0).
  assert (Dn : forall l0, dn (map (fun e => JDn e (drawn_of e)) l0) = l0) by (induction l0 as [|x l0 IHl]; cbn; [reflexivity|now f_equal]). assert (Un : forall c l0, ups c (map (fun e => JDn e (drawn_of e)) l0) = []) by (intros c; induction l0; cbn; auto).
  apply JR_dn; [apply (IH j b0 R X0); intros v ks p c p' I; apply (H v ks); apply in_or_app; now left|rewrite dn_app, Dn; eauto|unfold out1; destruct e; cbn; rewrite ?app_nil_r, ?length_map; reflexivity|].
  apply Forall_forall. intros ds I. apply Forall_forall. intros [c p'] J. cbn [fst snd]. rewrite ups_app, Un, app_nil_r. destruct e; try destruct I. cbn in I. apply in_map_iff in I as (p & <- & I). refine (H v ks p c p' _ I J). apply in_or_app. right. now left.
Qed.
Lemma jrun_ups c n l : forall j b, JRun j -> RRun ru cu su (ups c j ++ l) b -> (forall e i, In e l -> begun (conn [e]) <> [] -> orig c n = ClientRequest i -> Begun1 i (conn (dn j))) -> JRun (j ++ map (fun e => JUp c e (origs_of c n e)) l).
Proof.
  induction l as [|e l IH] using rev_ind; intros j b R X H; [cbn; now rewrite app_nil_r|]. rewrite map_app, app_assoc. rewrite app_assoc in X. destruct (rrun_front _ _ _ _ _ _ X) as (b0 & X0).
  assert (Un : forall l0, ups c (map (fun e => JUp c e (origs_of c n e)) l0) = l0) by (induction l0 as [|x l0 IHl]; cbn; [reflexivity|rewrite Nat.eqb_refl; cbn; now f_equal]). assert (Dn : forall l0, dn (map (fun e => JUp c e (origs_of c n e)) l0) = []) by (induction l0; cbn; auto).
  apply JR_up; [apply (IH j b0 R X0); intros e0 i I; apply (H e0 i); apply in_or_app; now left|rewrite ups_app, Un; eauto|unfold origs_of; apply length_map|].
  apply Forall_forall. intros o I. apply in_map_iff in I as (y & <- & I). destruct (orig c n) as [|i] eqn:Eo; [exact Logic.I|]. rewrite dn_app, Dn, app_nil_r. apply (H e i); [apply in_or_app; right; now left| |reflexivity]. intros Z. rewrite Z in I. destruct I.
Qed.
Lemma down_snoc t e : down_ev (t ++ [e]) = down_ev t ++ ev_down F e. Proof. unfold down_ev. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma up_snoc c t e : up_ev c (t ++ [e]) = up_ev c t ++ ev_up F c e. Proof. unfold up_ev. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma lift_one src n x : lifts src n [x] = lift1 src n x. Proof. cbn. apply app_nil_r. Qed.
Theorem pair_pass t s : PairR t s -> In_time t -> exists j, JRun j /\ dn j = lift srcd (down_ev t) /\ (forall c, ups c j = lift (srcu c) (up_ev c t)) /\
  draws j = map from (seq 0 (wrote_ (down_ev t))) /\ forall c, origs c j = map (orig c) (seq 0 (len (begun (up_ev c t)))).
Proof.
  intros R. induction R as [|t s e s' R IH S]; intros It.
  { exists []. split; [constructor|]. repeat split. }
  destruct (IH (in_time_front _ _ It)) as (j & Rj & Ed & Eu & Ew & Eo). assert (R' : PairR (t ++ [e]) s') by (eapply Jt_step; eassumption).
  assert (Kinds : (exists x, ev_down F e = [x] /\ forall c, ev_up F c e = []) \/ (exists c x, ev_down F e = [] /\ forall c', ev_up F c' e = if c =? c' then [x] else []) \/ (ev_down F e = [] /\ forall c, ev_up F c e = [])).
  { destruct e as [x|x srcs| |c x|c x src|i v|h]; cbn; [left; eauto|left; eauto|right; right; auto|right; left; eauto|right; left; eauto|right; right; auto|right; right; auto]. }
  destruct Kinds as [(x & Ex & Un)|[(c & x & Dn & Ux)|(Dn & Un)]].
  - assert (Q : lift srcd (down_ev (t ++ [e])) = lift srcd (down_ev t) ++ lift1 srcd (wrote_ (down_ev t)) x) by (rewrite down_snoc, Ex; unfold lift; now rewrite lifts_app, lift_one).
    destruct (lift_run _ _ _ srcd _ _ (qa_pair_down _ _ _ _ _ _ _ _ _ R') (it_dn _ It)) as [X _]. rewrite Q, <- Ed in X. pose proof (fun c => up_snoc c t e) as Us.
    exists (j ++ map (fun e => JDn e (drawn_of e)) (lift1 srcd (wrote_ (down_ev t)) x)).
    assert (D1 : forall l, dn (map (fun e => JDn e (drawn_of e)) l) = l) by (induction l as [|y l IHl]; cbn; [reflexivity|now f_equal]).
    assert (D2 : forall c l, ups c (map (fun e => JDn e (drawn_of e)) l) = [] /\ origs c (map (fun e => JDn e (drawn_of e)) l) = []) by (intros c; induction l; cbn; auto).
    split; [|split; [|split; [|split]]].
    + refine (jrun_downs _ _ _ Rj X _). intros v ks p c p' I J K. destruct x; cbn [lift1] in I; try (destruct I as [I|[]]; discriminate I). apply in_app_or in I as [I|[I|[]]]; [apply in_map_iff in I as (y & I & _); discriminate I|]. injection I as -> <-. apply in_seq in J.
      rewrite Eu. unfold lift. rewrite lifts_conn. refine (it_from _ It t e [] v p c p' eq_refl _ J K). unfold down_ev. cbn. now rewrite Ex.
    + now rewrite dn_app, D1, Ed, Q.
    + intros c. rewrite ups_app, (proj1 (D2 c _)), app_nil_r, Eu, Us, Un. now rewrite app_nil_r.
    + rewrite draws_app, Ew, down_snoc, Ex, wrote_app, seq_app, map_app. f_equal. cbn [Nat.add]. destruct x; try reflexivity. cbn [lift1]. rewrite map_app, draws_app.
      assert (Z : forall l, draws (map (fun e => JDn e (drawn_of e)) (map (fun p => RMake (srcd p)) l)) = []) by (induction l; cbn; auto). rewrite Z. unfold wrote_, outs. cbn. now rewrite !app_nil_r.
    + intros c. rewrite origs_app, (proj2 (D2 c _)), app_nil_r, Eo, Us, Un. now rewrite app_nil_r.
  - set (n := wrote_ (up_ev c t)). set (m := len (begun (up_ev c t))).
    assert (Q : lift (srcu c) (up_ev c (t ++ [e])) = lift (srcu c) (up_ev c t) ++ lift1 (srcu c) n x) by (rewrite up_snoc, Ux, Nat.eqb_refl; unfold lift; now rewrite lifts_app, lift_one).
    destruct (qa_pair_each _ _ _ _ _ _ _ _ _ c R') as (b & Rb). destruct (lift_run _ _ _ (srcu c) _ _ Rb (it_up _ It c)) as [X _]. rewrite Q, <- Eu in X.
    exists (j ++ map (fun e => JUp c e (origs_of c m e)) (lift1 (srcu c) n x)).
    assert (U1 : forall c' l, ups c' (map (fun e => JUp c e (origs_of c m e)) l) = if c =? c' then l else []) by (intros c'; induction l as [|y l IHl]; cbn; [now destruct (c =? c')|destruct (c =? c'); cbn; [now f_equal|exact IHl]]).
    assert (U2 : forall l, dn (map (fun e => JUp c e (origs_of c m e)) l) = [] /\ draws (map (fun e => JUp c e (origs_of c m e)) l) = []) by (induction l; cbn; auto).
    split; [|split; [|split; [|split]]].
    + refine (jrun_ups _ _ _ _ _ Rj X _). intros e0 i I Ne Oi. rewrite Ed. unfold lift. rewrite lifts_conn.
      assert (e0 = ROf x) as ->. { destruct x; cbn [lift1] in I; try (destruct I as [I|[]]; now rewrite <- I). exfalso. apply in_app_or in I as [I|[I|[]]]; [apply in_map_iff in I as (y & <- & _); now apply Ne|subst e0; now apply Ne]. }
      refine (it_orig _ It t e [] c x i eq_refl _ Ne Oi). unfold up_ev. cbn. now rewrite Ux, Nat.eqb_refl.
    + rewrite dn_app, (proj1 (U2 _)), app_nil_r, Ed, down_snoc, Dn. now rewrite app_nil_r.
    + intros c'. rewrite ups_app, U1, Eu. destruct (Nat.eqb_spec c c') as [<-|N]; [now rewrite Q|]. rewrite app_nil_r, up_snoc, Ux, (proj2 (Nat.eqb_neq _ _) N). now rewrite app_nil_r.
    + rewrite draws_app, (proj2 (U2 _)), app_nil_r, Ew, down_snoc, Dn. now rewrite app_nil_r.
    + intros c'. rewrite origs_app, Eo, up_snoc, Ux. destruct (Nat.eqb_spec c c') as [<-|N].
      * unfold begun. rewrite flat_map_app, length_app, seq_app, map_app. f_equal. fold (begun (up_ev c t)). fold m. cbn [Nat.add].
        assert (Z : forall l, origs c (map (fun e => JUp c e (origs_of c m e)) (map (fun p => RMake (srcu c p)) l)) = []) by (induction l; cbn; rewrite ?Nat.eqb_refl; auto).
        destruct x; cbn [lift1]; rewrite ?map_app, ?origs_app, ?Z; cbn; rewrite ?Nat.eqb_refl; reflexivity.
      * rewrite !app_nil_r. assert (Z : forall l, origs c' (map (fun e => JUp c e (origs_of c m e)) l) = []) by (induction l; cbn; [reflexivity|now rewrite (proj2 (Nat.eqb_neq _ _) N)]). now rewrite Z, app_nil_r.
  - exists j. split; [exact Rj|]. rewrite down_snoc, Dn, app_nil_r. split; [exact Ed|]. split; [intros c; rewrite up_snoc, Un, app_nil_r; apply Eu|]. split; [exact Ew|]. intros c. rewrite up_snoc, Un, app_nil_r. apply Eo.
Qed.
End Pass.

(** ** What such an execution has, by the assignments alone *)
Section Read_off.
Variables (srcd : nat -> option nat) (srcu : nat -> nat -> option nat) (orig : nat -> nat -> Origin nat) (from : nat -> list (nat * nat)).
Variables (Cd : list xev) (Cu : nat -> list xev) (us : list (nat * nat)).
Definition uses_ : list rev1 := map (fun x => RTake (fst x) (snd x)) us.
Variable t : list jev.
Hypothesis Dt : dn t = lift srcd Cd ++ uses_.
Hypothesis Ut : forall c, ups c t = lift (srcu c) (Cu c).
Hypothesis Wt : draws t = map from (seq 0 (wrote_ Cd)).
Hypothesis Ot : forall c, origs c t = map (orig c) (seq 0 (len (begun (Cu c)))).
Lemma uses_none : labels uses_ = [] /\ makes uses_ = [] /\ conn uses_ = [].
Proof. unfold uses_. induction us as [|x l (A & B & C)]; [auto|]. cbn. auto. Qed.
Lemma dn_octet p k : Octet (dn t) p k <-> p < wrote_ Cd /\ k = p.
Proof.
  unfold Octet. rewrite Dt, labels_app, (proj1 uses_none), app_nil_r. unfold lift. rewrite (proj1 (lifts_labels _ _ _)), nth_error_seq. destruct (Nat.ltb_spec p (wrote_ Cd)); cbn; split; [now intros [= <-]|now intros [_ ->]|discriminate|lia].
Qed.
Lemma dn_right p n : p < wrote_ Cd -> (Right (dn t) p n <-> srcd p = Some n).
Proof.
  intros L. unfold Right. rewrite Dt, makes_app, (proj1 (proj2 uses_none)), app_nil_r. unfold lift. rewrite (proj2 (lifts_labels _ _ _)), nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) L). cbn. split; congruence.
Qed.
Lemma up_octet c p k : Octet (ups c t) p k <-> p < wrote_ (Cu c) /\ k = p.
Proof. unfold Octet. rewrite Ut. unfold lift. rewrite (proj1 (lifts_labels _ _ _)), nth_error_seq. destruct (Nat.ltb_spec p (wrote_ (Cu c))); cbn; split; [now intros [= <-]|now intros [_ ->]|discriminate|lia]. Qed.
Lemma up_right c p n : p < wrote_ (Cu c) -> (Right (ups c t) p n <-> srcu c p = Some n).
Proof. intros L. unfold Right. rewrite Ut. unfold lift. rewrite (proj2 (lifts_labels _ _ _)), nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) L). cbn. split; congruence. Qed.
Lemma dn_takes p n : Takes (dn t) p n <-> In (p, n) us.
Proof.
  unfold Takes. rewrite Dt. split.
  - intros I. apply in_app_or in I as [I|I]; [destruct (lift_takes _ _ _ _ I)|]. unfold uses_ in I. apply in_map_iff in I as ([p' n'] & E & I). cbn in E. now injection E as -> ->.
  - intros I. apply in_or_app. right. unfold uses_. exact (in_map (fun x => RTake (fst x) (snd x)) _ _ I).
Qed.
Theorem off_down : TRMade1.Astray (dn t) <-> exists p n, In (p, n) us /\ p < wrote_ Cd /\ srcd p <> Some n.
Proof.
  split.
  - intros (p & n & k & T%dn_takes & [L ->]%dn_octet & N). exists p, n. rewrite (dn_right _ _ L) in N. auto.
  - intros (p & n & I & L & N). exists p, n, p. split; [now apply dn_takes|]. split; [now apply dn_octet|]. now rewrite (dn_right _ _ L).
Qed.
Theorem off_up c : ~ TRMade1.Astray (ups c t).
Proof. intros (p & n & k & T & _). unfold Takes in T. rewrite Ut in T. exact (lift_takes _ _ _ _ T). Qed.
Theorem off_link : Mixed_up t <-> exists p i c p', p < wrote_ Cd /\ srcd p = Some i /\ In (c, p') (from p) /\ p' < wrote_ (Cu c) /\
  forall j, srcu c p' = Some j -> j < len (begun (Cu c)) -> orig c j <> ClientRequest i.
Proof.
  assert (Df : forall p l, p < wrote_ Cd -> (nth_error (draws t) p = Some l <-> l = from p)) by (intros p l L; rewrite Wt, nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) L); cbn; split; congruence).
  assert (Of : forall c j o, sent_for t c j o <-> j < len (begun (Cu c)) /\ orig c j = o).
  { intros c j o. unfold sent_for. rewrite Ot, nth_error_map, nth_error_seq. destruct (Nat.ltb_spec j (len (begun (Cu c)))); cbn; split; try discriminate; try (now intros [= <-]); [now intros [_ ->]|lia]. }
  split.
  - intros (p & k & i & l & c & p' & k' & [L ->]%dn_octet & M & Nl & I & [L' ->]%up_octet & Z). apply (Df _ _ L) in Nl as ->. apply (dn_right _ _ L) in M. exists p, i, c, p'. do 4 (split; [assumption|]). intros j S Lj Oj. exact (Z j (proj2 (up_right _ _ _ L') S) (proj2 (Of _ _ _) (conj Lj Oj))).
  - intros (p & i & c & p' & L & M & I & L' & Z). exists p, p, i, (from p), c, p', p'. split; [now apply dn_octet|]. split; [now apply dn_right|]. split; [now apply Df|]. split; [exact I|]. split; [now apply up_octet|].
    intros j M' S. apply (up_right _ _ _ L') in M'. apply Of in S as [Lj Oj]. exact (Z _ M' Lj Oj).
Qed.
End Read_off.
Section Use.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
(** The client uses what it has read. *)
Theorem use_run us t : JRun rd ru cd sd cu su t -> (forall p n, In (p, n) us -> (exists i, Filed_as (conn (dn t)) p i) /\ Begun1 n (conn (dn t))) ->
  JRun rd ru cd sd cu su (t ++ map (fun x => JDn (RTake (fst x) (snd x)) []) us) /\ dn (t ++ map (fun x => JDn (RTake (fst x) (snd x)) []) us) = dn t ++ uses_ us /\
  (forall c, ups c (t ++ map (fun x => JDn (RTake (fst x) (snd x)) []) us) = ups c t) /\ draws (t ++ map (fun x => JDn (RTake (fst x) (snd x)) []) us) = draws t /\ forall c, origs c (t ++ map (fun x => JDn (RTake (fst x) (snd x)) []) us) = origs c t.
Proof.
  intros R H. assert (Z : forall l, dn (map (fun x => JDn (RTake (fst x) (snd x)) []) l) = uses_ l /\ (forall c, ups c (map (fun x => JDn (RTake (fst x) (snd x)) []) l) = [] /\ origs c (map (fun x => JDn (RTake (fst x) (snd x)) []) l) = []) /\ draws (map (fun x => JDn (RTake (fst x) (snd x)) []) l) = []).
  { induction l as [|x l (A & B & C)]; [repeat split|]. split; [exact (f_equal (cons (RTake (fst x) (snd x))) A)|]. split; [exact B|exact C]. }
  destruct (Z us) as (A & B & C). rewrite dn_app, draws_app, A, C, app_nil_r. split; [|split; [reflexivity|split; [intros c; now rewrite ups_app, (proj1 (B c)), app_nil_r|split; [reflexivity|intros c; now rewrite origs_app, (proj2 (B c)), app_nil_r]]]].
  clear A B C. induction us as [|x l IH] using rev_ind; [cbn; now rewrite app_nil_r|]. rewrite map_app, app_assoc. destruct (Z l) as (A & _). destruct x as [p n].
  assert (Rl : JRun rd ru cd sd cu su (t ++ map (fun x => JDn (RTake (fst x) (snd x)) []) l)) by (apply IH; intros q m I; apply H, in_or_app; now left). apply JR_dn; [exact Rl| |reflexivity|constructor].
  destruct (jrun_dn _ _ _ _ _ _ _ Rl) as (b & Rb). exists b. assert (Q : dn (t ++ map (fun x => JDn (RTake (fst x) (snd x)) []) l) = dn t ++ uses_ l) by (rewrite dn_app; now rewrite A). rewrite Q in Rb. rewrite Q. destruct (H p n ltac:(apply in_or_app; right; now left)) as [Fi Be]. assert (E : conn (dn t ++ uses_ l) = conn (dn t)) by (rewrite conn_app, (proj2 (proj2 (uses_none l))); apply app_nil_r).
  constructor; [exact Rb|rewrite E; exact Fi|now rewrite E].
Qed.
End Use.
