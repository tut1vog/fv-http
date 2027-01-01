(** * FS-IV, FS61 and FS69: what it is for a server not to depend on what
      it has not been given, for any version

    RFC 9113 §8.1 and RFC 9114 §4.1 let a server answer before it has the
    whole request "if the response does not depend on any portion of the
    request that has not been sent and received".  That compares two
    executions.  What a server is given differs from version to version,
    so a version hands over a [view]:

    - [v_run]: the executions;
    - [v_act]: the events that are the server's own doing;
    - [v_seen]: what the server has been given and has done, in order.
      What has come and is not read yet is in it; what has not come is not;
    - [v_did]: how an act stands in it, and [v_mine]: which entries are
      acts.  Two acts may stand alike: an event of a model can say more
      than the server had ([FSH1Seen.shown]).

    [Lawful] is all that is asked of a view.  A server is a set of
    executions, closed under beginnings and under what is not its own
    ([Serving]).

    - [Independent B]: after the same [v_seen] the same acts are in [B];
      [independent_closed]: that is, [B] goes by [v_seen] alone;
      [independent_iff]: that is, it is given by a relation from what was
      seen to what is done.  State, policy and clocks are in the relation;
    - [same_acts], [unseen_same]: any run of acts, and anything that the
      server does not see;
    - [first_difference]: where nothing is left to choose ([One_way]), two
      executions first differ in something that came;
    - [Read_only], [read_independent], [arrived_counts]: to go by what was
      read, and not by what has come, is more than is asked;
    - [looks], [looks_dependent], [no_trace_property]: a server that looks
      at what has not come; and no property of single executions says that
      a server does not.

    For SK, with a duty [D] on executions, which may be one that the server
    cannot check:

    - [Good D B]: [B] is a server, independent, and keeps [D] in all it
      does.  [Shadow D h]: [D] holds of every execution that looks to the
      server like [h];
    - [served_only], [served]: the executions of such servers are exactly
      those with [Shadow D] at every moment ([Always]);
    - [over_exact]: so a claim on all of them, over all such servers, is
      one on those executions, and it is enough to take servers that never
      have a choice;
    - [shadow_local]: for a duty that goes by [v_seen], [Shadow D] is [D].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
Set Default Goal Selector "!".

Record view := View {
  v_ev : Type; v_sight : Type;
  v_run : list v_ev -> Prop; v_act : v_ev -> bool;
  v_seen : list v_ev -> list v_sight; v_did : v_ev -> v_sight; v_mine : v_sight -> bool }.
Record Lawful (V : view) : Prop := {
  lw_start : v_run V [];
  lw_front : forall a b, v_run V (a ++ b) -> v_run V a;
  lw_none : v_seen V [] = [];
  lw_act : forall h e, v_run V (h ++ [e]) -> v_act V e = true -> v_seen V (h ++ [e]) = v_seen V h ++ [v_did V e];
  lw_rest : forall h e, v_run V (h ++ [e]) -> v_act V e = false -> v_seen V (h ++ [e]) = v_seen V h \/ exists a, v_seen V (h ++ [e]) = v_seen V h ++ [a] /\ v_mine V a = false;
  lw_mine : forall e, v_act V e = true -> v_mine V (v_did V e) = true }.

Section Of.
Variable V : view.
Hypothesis L : Lawful V.
Local Abbreviation ev := (v_ev V).
Local Abbreviation Run := (v_run V).
Local Abbreviation act := (v_act V).
Local Abbreviation seen := (v_seen V).
Local Abbreviation did := (v_did V).
Local Abbreviation mine := (v_mine V).

(** ** What is seen, and where an act stands in it *)
Lemma split_end {A} (h a b : list A) (x e : A) : h ++ [x] = a ++ e :: b -> (h = a /\ x = e /\ b = []) \/ exists b', b = b' ++ [x] /\ h = a ++ e :: b'.
Proof.
  intros E. destruct b as [|y b _] using rev_ind; [left; apply app_inj_tail in E as [-> ->]; auto|right]. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> ->]. eauto.
Qed.
Lemma seen_more h x : Run (h ++ x) -> exists w, seen (h ++ x) = seen h ++ w.
Proof.
  induction x as [|e x IH] using rev_ind; intros R; [exists []; now rewrite !app_nil_r|]. rewrite app_assoc in *. destruct (IH (lw_front V L _ _ R)) as (w & E).
  destruct (act e) eqn:A; [rewrite (lw_act V L _ _ R A), E; exists (w ++ [did e]); now rewrite app_assoc|]. destruct (lw_rest V L _ _ R A) as [Q|(a & Q & _)]; rewrite Q, E; [eauto|exists (w ++ [a]); now rewrite app_assoc].
Qed.
Lemma act_split h : Run h -> forall v e0 w, act e0 = true -> seen h = v ++ did e0 :: w -> exists a e b, h = a ++ e :: b /\ seen a = v /\ act e = true /\ did e = did e0.
Proof.
  induction h as [|x h IH] using rev_ind; intros R v e0 w A0 E; [rewrite (lw_none V L) in E; destruct v; discriminate E|]. pose proof (lw_front V L _ _ R) as R0.
  assert (Before : forall w', seen h = v ++ did e0 :: w' -> exists a e b, h ++ [x] = a ++ e :: b /\ seen a = v /\ act e = true /\ did e = did e0).
  { intros w' E'. destruct (IH R0 _ _ _ A0 E') as (a & e & b & -> & H). exists a, e, (b ++ [x]). split; [now rewrite <- app_assoc|exact H]. }
  destruct (act x) eqn:A.
  - rewrite (lw_act V L _ _ R A) in E. apply split_end in E as [(E1 & E2 & _)|(w' & _ & E')]; [exists h, x, []; auto|eauto].
  - destruct (lw_rest V L _ _ R A) as [Q|(a & Q & M)]; rewrite Q in E; [eauto|]. apply split_end in E as [(_ & E2 & _)|(w' & _ & E')]; [rewrite E2, (lw_mine V L _ A0) in M; discriminate M|eauto].
Qed.
Lemma seen_acts es : forall h, Run (h ++ es) -> forallb act es = true -> seen (h ++ es) = seen h ++ map did es.
Proof.
  induction es as [|e es IH] using rev_ind; intros h R A; [now rewrite !app_nil_r|]. rewrite forallb_app in A. apply andb_true_iff in A as [A1 A2]. cbn in A2. rewrite andb_true_r in A2. rewrite app_assoc in *.
  rewrite (lw_act V L _ _ R A2), (IH _ (lw_front V L _ _ R) A1), map_app, app_assoc. reflexivity.
Qed.
Lemma act_shows h e x : Run (h ++ e :: x) -> act e = true -> List.length (seen h) < List.length (seen (h ++ e :: x)).
Proof.
  intros R A. change (e :: x) with ([e] ++ x) in *. rewrite app_assoc in *. destruct (seen_more _ _ R) as (w & ->). rewrite (lw_act V L _ _ (lw_front V L _ _ R) A), !length_app. cbn. lia.
Qed.

(** ** Servers *)
Record Serving (B : list ev -> Prop) : Prop := {
  sv_start : B [];
  sv_runs : forall h, B h -> Run h;
  sv_front : forall a b, B (a ++ b) -> B a;
  sv_open : forall h e, B h -> act e = false -> Run (h ++ [e]) -> B (h ++ [e]) }.
Definition Independent (B : list ev -> Prop) : Prop := forall h1 h2 e e', B h1 -> B h2 -> seen h1 = seen h2 ->
  act e = true -> act e' = true -> did e = did e' -> B (h1 ++ [e]) -> Run (h2 ++ [e']) -> B (h2 ++ [e']).
Theorem independent_closed B : Serving B -> (Independent B <-> forall h h', B h -> Run h' -> seen h' = seen h -> B h').
Proof.
  intros Sv. split.
  - intros I h h'. revert h. induction h' as [|e' h' IH] using rev_ind; intros h H R E; [exact (sv_start _ Sv)|]. pose proof (lw_front V L _ _ R) as R0. destruct (act e') eqn:A.
    + rewrite (lw_act V L _ _ R A) in E. destruct (act_split h (sv_runs _ Sv _ H) (seen h') e' [] A (eq_sym E)) as (a & e & b & -> & S & Ae & D).
      assert (Ha : B (a ++ [e])) by (apply (sv_front _ Sv _ b); now rewrite <- app_assoc). pose proof (sv_front _ Sv _ _ Ha) as Ha0. exact (I a h' e e' Ha0 (IH a Ha0 R0 (eq_sym S)) S Ae A D Ha R).
    + apply (sv_open _ Sv); [|exact A|exact R]. destruct (lw_rest V L _ _ R A) as [Q|(a & Q & M)]; [exact (IH h H R0 (eq_trans (eq_sym Q) E))|].
      (* the beginning of [h] before what came last *)
      rewrite Q in E. clear Q R e' A. revert E. induction h as [|x h IHh] using rev_ind; intros E; [rewrite (lw_none V L) in E; destruct (seen h'); discriminate E|].
      pose proof (sv_runs _ Sv _ H) as Rh. pose proof (sv_front _ Sv _ _ H) as Hh. destruct (act x) eqn:Ax.
      * rewrite (lw_act V L _ _ Rh Ax) in E. apply app_inj_tail in E as [_ E]. rewrite E, (lw_mine V L _ Ax) in M. discriminate M.
      * destruct (lw_rest V L _ _ Rh Ax) as [Q|(a0 & Q & _)]; rewrite Q in E; [exact (IHh Hh E)|]. apply app_inj_tail in E as [E _]. exact (IH h Hh R0 E).
  - intros C h1 h2 e e' H1 H2 E A A' D H R. apply (C (h1 ++ [e])); [exact H|exact R|]. rewrite (lw_act V L _ _ R A'), (lw_act V L _ _ (sv_runs _ Sv _ H) A), E, D. reflexivity.
Qed.
Definition Obeys (R : list (v_sight V) -> v_sight V -> Prop) (h : list ev) : Prop := Run h /\ forall a e b, h = a ++ e :: b -> act e = true -> R (seen a) (did e).
Lemma obeys_snoc R h e : Run (h ++ [e]) -> Obeys R h -> (act e = true -> R (seen h) (did e)) -> Obeys R (h ++ [e]).
Proof. intros S (_ & O) N. split; [exact S|]. intros a x b E A. apply split_end in E as [(-> & -> & _)|(b' & _ & E)]; [auto|exact (O _ _ _ E A)]. Qed.
Theorem obeys_server R : Serving (Obeys R) /\ Independent (Obeys R).
Proof.
  split.
  - split; [split; [exact (lw_start V L)|intros [|? a] e b E; discriminate E]|intros h (S & _); exact S| |].
    + intros a b (S & O). split; [exact (lw_front V L _ _ S)|]. intros a0 e b0 E A. apply (O a0 e (b0 ++ b)); [now rewrite E, <- app_assoc|exact A].
    + intros h e O A S. apply obeys_snoc; [exact S|exact O|congruence].
  - intros h1 h2 e e' O1 O2 E A A' D O R2. apply obeys_snoc; [exact R2|exact O2|]. intros _. rewrite <- E, <- D. exact (proj2 O h1 e [] eq_refl A).
Qed.
Theorem independent_iff B : Serving B -> (Independent B <-> exists R, forall h, B h <-> Obeys R h).
Proof.
  intros Sv. split.
  - intros I. exists (fun v a => exists h e, act e = true /\ B (h ++ [e]) /\ seen h = v /\ did e = a). intros h. split.
    + intros H. split; [exact (sv_runs _ Sv _ H)|]. intros a e b -> A. exists a, e. split; [exact A|]. split; [|auto]. apply (sv_front _ Sv _ b). now rewrite <- app_assoc.
    + induction h as [|e h IH] using rev_ind; intros O; [exact (sv_start _ Sv)|]. pose proof (IH (sv_front _ (proj1 (obeys_server _)) _ _ O)) as H. destruct O as (S & O). destruct (act e) eqn:A; [|exact (sv_open _ Sv _ _ H A S)].
      destruct (O h e [] eq_refl A) as (h' & e' & A' & H' & E & D). exact (I h' h e' e (sv_front _ Sv _ _ H') H E A' A D H' S).
  - intros (R & H). intros h1 h2 e e' H1 H2 E A A' D H3 R2. apply H in H1, H2, H3. apply H. exact (proj2 (obeys_server R) _ _ _ _ H1 H2 E A A' D H3 R2).
Qed.
Lemma all_runs : Serving Run /\ Independent Run.
Proof. split; [split; [exact (lw_start V L)|auto|exact (lw_front V L)|auto]|]. intros h1 h2 e e' _ _ _ _ _ _ _ R. exact R. Qed.

(** ** What the answers do not depend on *)
Theorem same_acts B : Serving B -> Independent B -> forall h1 h2 es es', B h1 -> B h2 -> seen h1 = seen h2 -> forallb act es = true -> forallb act es' = true -> map did es = map did es' ->
  B (h1 ++ es) -> Run (h2 ++ es') -> B (h2 ++ es').
Proof.
  intros Sv I h1 h2 es es' _ _ E A A' D H R. apply (proj1 (independent_closed B Sv) I (h1 ++ es)); [exact H|exact R|]. rewrite (seen_acts _ _ R A'), (seen_acts _ _ (sv_runs _ Sv _ H) A), E, D. reflexivity.
Qed.
Theorem unseen_same B : Serving B -> Independent B -> forall h more es, B (h ++ es) -> Run ((h ++ more) ++ es) -> seen (h ++ more) = seen h -> forallb act es = true -> B ((h ++ more) ++ es).
Proof.
  intros Sv I h more es H R E A. apply (proj1 (independent_closed B Sv) I (h ++ es)); [exact H|exact R|]. rewrite (seen_acts _ _ R A), (seen_acts _ _ (sv_runs _ Sv _ H) A), E. reflexivity.
Qed.
(** Nothing is left to choose: state, policy and clock are settled. *)
Definition One_way (B : list ev -> Prop) : Prop := forall h1 h2 e e', B (h1 ++ [e]) -> B (h2 ++ [e']) -> seen h1 = seen h2 -> act e = true -> act e' = true -> did e = did e'.
Theorem first_difference B : Serving B -> One_way B -> forall h1 h2 v a1 w1 a2 w2, B h1 -> B h2 -> seen h1 = v ++ a1 :: w1 -> seen h2 = v ++ a2 :: w2 -> a1 <> a2 ->
  ~ exists e1 e2, act e1 = true /\ act e2 = true /\ a1 = did e1 /\ a2 = did e2.
Proof.
  intros Sv O h1 h2 v a1 w1 a2 w2 H1 H2 E1 E2 N (e1 & e2 & A1 & A2 & -> & ->).
  destruct (act_split _ (sv_runs _ Sv _ H1) _ _ _ A1 E1) as (x1 & y1 & z1 & -> & S1 & B1 & D1), (act_split _ (sv_runs _ Sv _ H2) _ _ _ A2 E2) as (x2 & y2 & z2 & -> & S2 & B2 & D2).
  apply N. rewrite <- D1, <- D2. refine (O x1 x2 y1 y2 _ _ (eq_trans S1 (eq_sym S2)) B1 B2); [apply (sv_front _ Sv _ z1)|apply (sv_front _ Sv _ z2)]; now rewrite <- app_assoc.
Qed.

(** ** What has come, and what was read *)
(** What the server has done is all that it goes by: what has come, and
    no act has taken up, makes no difference to it. *)
Definition Read_only (B : list ev -> Prop) : Prop := forall h1 h2 e e', B h1 -> B h2 -> filter mine (seen h1) = filter mine (seen h2) ->
  act e = true -> act e' = true -> did e = did e' -> B (h1 ++ [e]) -> Run (h2 ++ [e']) -> B (h2 ++ [e']).
Theorem read_independent B : Read_only B -> Independent B.
Proof. intros F h1 h2 e e' H1 H2 E. apply F; [exact H1|exact H2|now rewrite E]. Qed.
Lemma mine_more x e b : Run (x ++ e :: b) -> act e = true -> List.length (filter mine (seen x)) < List.length (filter mine (seen (x ++ e :: b))).
Proof.
  intros R A. change (e :: b) with ([e] ++ b) in *. rewrite app_assoc in *. destruct (seen_more _ _ R) as (w & ->). rewrite (lw_act V L _ _ (lw_front V L _ _ R) A), !filter_app, !length_app. cbn. rewrite (lw_mine V L _ A). cbn. lia.
Qed.
Theorem arrived_counts h1 h2 e : Run (h1 ++ [e]) -> Run (h2 ++ [e]) -> act e = true -> filter mine (seen h1) = filter mine (seen h2) -> seen h1 <> seen h2 ->
  exists B, Serving B /\ Independent B /\ B h1 /\ B h2 /\ B (h1 ++ [e]) /\ ~ B (h2 ++ [e]) /\ ~ Read_only B.
Proof.
  intros R1 R2 A F N. set (R := fun (v : list (v_sight V)) (a : v_sight V) => v <> seen h2). exists (Obeys R). destruct (obeys_server R) as [Sv I].
  assert (H1 : Obeys R h1).
  { split; [exact (lw_front V L _ _ R1)|]. intros a x b E Ax Q. pose proof (lw_front V L _ _ R1) as R0. rewrite E in R0. pose proof (mine_more _ _ _ R0 Ax) as M. rewrite <- E, F, Q in M. lia. }
  assert (H2 : Obeys R h2).
  { split; [exact (lw_front V L _ _ R2)|]. intros a x b E Ax Q. pose proof (lw_front V L _ _ R2) as R0. rewrite E in R0. pose proof (mine_more _ _ _ R0 Ax) as M. rewrite <- E, Q in M. lia. }
  assert (H3 : Obeys R (h1 ++ [e])) by (apply obeys_snoc; [exact R1|exact H1|intros _; exact N]).
  assert (H4 : ~ Obeys R (h2 ++ [e])) by (intros (_ & O); exact (O h2 e [] eq_refl A eq_refl)).
  split; [exact Sv|]. split; [exact I|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. intros Ro. exact (H4 (Ro h1 h2 e e H1 H2 F A A eq_refl H3 R2)).
Qed.

(** ** A server that looks *)
(** It does an act of the kind [K] only where [Q] holds of the whole
    execution so far, with what has not come. *)
Definition looks (K : ev -> bool) (Q : list ev -> bool) (h : list ev) : Prop := Run h /\ forall a e b, h = a ++ e :: b -> K e = true -> Q a = true.
Lemma looks_server K Q : (forall e, K e = true -> act e = true) -> Serving (looks K Q).
Proof.
  intros KA. split; [split; [exact (lw_start V L)|intros [|? a] e b E; discriminate E]|intros h (S & _); exact S| |].
  - intros a b (S & O). split; [exact (lw_front V L _ _ S)|]. intros a0 e b0 E. apply (O a0 e (b0 ++ b)). now rewrite E, <- app_assoc.
  - intros h e (_ & O) A S. split; [exact S|]. intros a x b E Kx. apply split_end in E as [(_ & -> & _)|(b' & _ & E)]; [rewrite (KA _ Kx) in A; discriminate A|exact (O _ _ _ E Kx)].
Qed.
Theorem looks_dependent K Q h1 h2 e : (forall e, K e = true -> act e = true) -> Run (h1 ++ [e]) -> Run (h2 ++ [e]) -> K e = true -> seen h1 = seen h2 ->
  forallb (fun e => negb (K e)) h1 = true -> forallb (fun e => negb (K e)) h2 = true -> Q h1 = true -> Q h2 = false ->
  Serving (looks K Q) /\ looks K Q h1 /\ looks K Q h2 /\ looks K Q (h1 ++ [e]) /\ ~ looks K Q (h2 ++ [e]) /\ ~ Independent (looks K Q).
Proof.
  intros KA R1 R2 Ke E N1 N2 Q1 Q2. assert (No : forall h, Run h -> forallb (fun e => negb (K e)) h = true -> looks K Q h).
  { intros h R N. split; [exact R|]. intros a x b Eh Kx. rewrite forallb_forall in N. specialize (N x ltac:(rewrite Eh; apply in_or_app; right; now left)). rewrite Kx in N. discriminate N. }
  pose proof (No _ (lw_front V L _ _ R1) N1) as H1. pose proof (No _ (lw_front V L _ _ R2) N2) as H2.
  assert (H3 : looks K Q (h1 ++ [e])) by (split; [exact R1|]; intros a x b Ea Kx; apply split_end in Ea as [(<- & _ & _)|(b' & _ & Ea)]; [exact Q1|exact (proj2 H1 _ _ _ Ea Kx)]).
  assert (H4 : ~ looks K Q (h2 ++ [e])) by (intros (_ & O); rewrite (O h2 e [] eq_refl Ke) in Q2; discriminate Q2).
  split; [exact (looks_server K Q KA)|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. intros I. exact (H4 (I h1 h2 e e H1 H2 E (KA _ Ke) (KA _ Ke) eq_refl H3 R2)).
Qed.
Theorem no_trace_property B0 : Serving B0 -> ~ Independent B0 -> ~ exists P : list ev -> Prop, forall B, Serving B -> (Independent B <-> forall h, B h -> P h).
Proof.
  intros S0 N (P & H). destruct all_runs as [Sv I]. pose proof (proj1 (H _ Sv) I) as All. apply N, (H _ S0). intros h Hh. exact (All _ (sv_runs _ S0 _ Hh)).
Qed.

(** ** With a duty *)
Section Duty.
Variable D : list ev -> Prop.
Definition Good (B : list ev -> Prop) : Prop := Serving B /\ Independent B /\ forall h, B h -> D h.
Definition Shadow (h : list ev) : Prop := forall h', Run h' -> seen h' = seen h -> D h'.
Definition Always (P : list ev -> Prop) (h : list ev) : Prop := forall a b, h = a ++ b -> P a.
(** What comes does not break it. *)
Definition Stable : Prop := forall h e, Run (h ++ [e]) -> act e = false -> Shadow h -> Shadow (h ++ [e]).
Theorem served_only B h : Good B -> B h -> Run h /\ Always Shadow h.
Proof.
  intros (Sv & I & G) H. split; [exact (sv_runs _ Sv _ H)|]. intros a b -> h' R E. exact (G _ (proj1 (independent_closed B Sv) I a h' (sv_front _ Sv _ _ H) R E)).
Qed.
(** Each act of [h], where the server has seen what it had in [h]. *)
Definition as_in (h : list ev) (v : list (v_sight V)) (a : v_sight V) : Prop := exists x e y, h = x ++ e :: y /\ act e = true /\ seen x = v /\ did e = a.
Lemma as_in_one h v a a' : Run h -> as_in h v a -> as_in h v a' -> a = a'.
Proof.
  intros R (x & e & y & -> & A & E & <-) (x' & e' & y' & E' & A' & Ex & <-). apply app_eq_app in E' as (l & [[E1 E2]|[E1 E2]]); destruct l as [|z l].
  - now injection E2 as ->.
  - injection E2 as <- _. rewrite E1 in R, E. rewrite <- app_assoc in R. cbn in R. pose proof (act_shows x' e' (l ++ e :: y)) as X. specialize (X R A'). clear X.
    assert (R' : Run (x' ++ e' :: l)) by (apply (lw_front V L _ (e :: y)); rewrite <- app_assoc; exact R). pose proof (act_shows _ _ _ R' A'). rewrite E, Ex in H. lia.
  - now injection E2 as ->.
  - injection E2 as <- E2. rewrite E1 in Ex. assert (R' : Run (x ++ e :: l)) by (apply (lw_front V L _ (e' :: y')); rewrite <- app_assoc; cbn; rewrite <- E2; exact R). pose proof (act_shows _ _ _ R' A). rewrite Ex, E in H. lia.
Qed.
Theorem served h : Stable -> Run h -> Always Shadow h -> exists B, Good B /\ One_way B /\ B h.
Proof.
  intros St R Al. exists (Obeys (as_in h)). destruct (obeys_server (as_in h)) as [Sv I]. split; [split; [exact Sv|split; [exact I|]]|split].
  - assert (Sh : forall g, Obeys (as_in h) g -> Shadow g).
    { induction g as [|e g IH] using rev_ind; intros O; [exact (Al [] h eq_refl)|]. pose proof (IH (sv_front _ Sv _ _ O)) as Sg. destruct O as (Rg & O). destruct (act e) eqn:A; [|exact (St _ _ Rg A Sg)].
      destruct (O g e [] eq_refl A) as (x & e0 & y & E & A0 & Ex & De). intros g' R' E'. apply (Al (x ++ [e0]) y); [now rewrite <- app_assoc|exact R'|].
      assert (Rx : Run (x ++ [e0])) by (apply (lw_front V L _ y); rewrite <- app_assoc; cbn; rewrite <- E; exact R). rewrite E', (lw_act V L _ _ Rg A), (lw_act V L _ _ Rx A0), Ex, De. reflexivity. }
    intros g O. exact (Sh g O g (proj1 O) eq_refl).
  - intros h1 h2 e e' (_ & O1) (_ & O2) E A A'. pose proof (O1 h1 e [] eq_refl A) as X1. pose proof (O2 h2 e' [] eq_refl A') as X2. rewrite <- E in X2. exact (as_in_one h _ _ _ R X1 X2).
  - split; [exact R|]. intros a e b E A. exists a, e, b. auto.
Qed.
Theorem over_exact P : Stable -> ((forall B, Good B -> forall h, B h -> P h) <-> forall h, Run h -> Always Shadow h -> P h) /\ ((forall B, Good B -> One_way B -> forall h, B h -> P h) <-> forall h, Run h -> Always Shadow h -> P h).
Proof.
  intros St. split; split.
  - intros H h R A. destruct (served h St R A) as (B & G & _ & Hh). exact (H B G h Hh).
  - intros H B G h Hh. destruct (served_only B h G Hh). auto.
  - intros H h R A. destruct (served h St R A) as (B & G & O & Hh). exact (H B G O h Hh).
  - intros H B G _ h Hh. destruct (served_only B h G Hh). auto.
Qed.
Definition Local_duty : Prop := forall h h', Run h -> Run h' -> seen h' = seen h -> D h -> D h'.
Lemma shadow_local h : Local_duty -> Run h -> (Shadow h <-> D h).
Proof. intros Lc R. split; [intros S; exact (S h R eq_refl)|intros H h' R' E; exact (Lc h h' R R' E H)]. Qed.
Lemma local_stable : Local_duty -> (forall h e, Run (h ++ [e]) -> act e = false -> D h -> D (h ++ [e])) -> Stable.
Proof. intros Lc S h e R A H. apply shadow_local; [exact Lc|exact R|]. apply S; [exact R|exact A|]. exact (H h (lw_front V L _ _ R) eq_refl). Qed.
End Duty.
End Of.
