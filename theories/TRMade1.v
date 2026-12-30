(** * SD-2.1-B2 (file TRMade1): what a response was made for and what it
      was used for, on one HTTP/1.1 connection

    SD 2.0 has two readings of the source here.  [TRDesync.deeds1] takes
    it from the place where the server stood in its input when it began
    the response.  [TRMade.deeds_o] takes it from [HXOrder.OMake], an act
    of the server, but of a whole response, and there the octets that are
    written are those of the response.  Here it is an act of its own for
    every octet that is written, as [TRMade2] has it for HTTP/2, by way of
    [TRSpots]; and so is the use.

    - [RRun]: an execution of [QARead.Run], with any reading of requests.
      [RMake src]: the server makes something, for a request that the
      client has begun, or for none; [RWrite v ks]: it writes [v], and the
      [n]-th octet of [v] is of what was made as number [nth n ks];
      [RTake p n]: the client uses octet [p] for its request [n];
    - [rrun_x]: without these it is an execution of [Run]; [lift_run]:
      every one is had so, with any source for each octet;
    - [plus_exact], [desync_is]: the frozen core holds exactly where there
      is no desync; the desync is one that the octets show, or [Astray];
    - [either_way]: whichever octet of a response was read, and whichever
      request had been begun: the source decides, and nothing that is said
      of the octets can tell;
    - [same_rule]: where the place is right about the source, SD 2.0 says
      the same;
    - [turn_fine]: a server that makes each response for the request it is
      counted for, and a client that uses it for the one it filed it for:
      then nothing is astray. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRBook TRSettled TRHop TRCommon TRGate TRDesync TRBreach TRShape TRUnits TRSpots.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The execution *)
Inductive rev1 := RMake (src : option nat) | RWrite (v : bytes) (ks : list nat) | ROf (e : xev) | RTake (p n : nat).
Definition wire1 (e : rev1) : list xev := match e with RWrite v _ => [XsWrite v] | ROf e => [e] | _ => [] end.
Definition conn (t : list rev1) : list xev := flat_map wire1 t.
Definition makes (t : list rev1) : list (option nat) := flat_map (fun e => match e with RMake src => [src] | _ => [] end) t.
(** For each octet that the server wrote, what it is of. *)
Definition labels (t : list rev1) : list nat := flat_map (fun e => match e with RWrite _ ks => ks | _ => [] end) t.
Definition writes (e : xev) : bool := match e with XsWrite _ => true | _ => false end.
Definition Begun1 (j : nat) (c : list xev) : Prop := j < len (begun c).
Definition Filed_as (c : list xev) (p i : nat) : Prop := exists a z f s, In (i, a, z, f, s) (files_ c) /\ a <= p < z.
Section Exec.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Inductive RRun : list rev1 -> cconn * sconn -> Prop :=
| RR_here : RRun [] jfresh
| RR_make t b src : RRun t b -> (forall j, src = Some j -> Begun1 j (conn t)) -> RRun (t ++ [RMake src]) b
| RR_write t b v ks b' : RRun t b -> Step r cc sc b (XsWrite v) b' -> len ks = len v -> Forall (fun k => k < len (makes t)) ks -> RRun (t ++ [RWrite v ks]) b'
| RR_of t b e b' : RRun t b -> Step r cc sc b e b' -> writes e = false -> RRun (t ++ [ROf e]) b'
| RR_take t b p n : RRun t b -> (exists i, Filed_as (conn t) p i) -> Begun1 n (conn t) -> RRun (t ++ [RTake p n]) b.
Lemma conn_app a b : conn (a ++ b) = conn a ++ conn b. Proof. apply flat_map_app. Qed.
Lemma makes_app a b : makes (a ++ b) = makes a ++ makes b. Proof. apply flat_map_app. Qed.
Lemma labels_app a b : labels (a ++ b) = labels a ++ labels b. Proof. apply flat_map_app. Qed.
Theorem rrun_x t b : RRun t b -> Run r cc sc (conn t) b.
Proof. induction 1 as [|t b src R IH|t b v ks b' R IH S|t b e b' R IH S|t b p n R IH]; [constructor| | | |]; rewrite conn_app; cbn [conn flat_map wire1 app]; rewrite ?app_nil_r; auto; econstructor; eauto. Qed.
Lemma wrote_app a b : wrote_ (a ++ b) = wrote_ a + wrote_ b. Proof. unfold wrote_, outs. now rewrite flat_map_app, length_app. Qed.
Lemma wrote_quiet e : writes e = false -> wrote_ [e] = 0. Proof. destruct e; try discriminate; reflexivity. Qed.
Lemma labels_len t b : RRun t b -> len (labels t) = wrote_ (conn t).
Proof.
  induction 1 as [|t b src R IH|t b v ks b' R IH S L F|t b e b' R IH S W|t b p n R IH]; [reflexivity| | | |]; rewrite labels_app, conn_app, length_app, wrote_app, IH; cbn [labels conn flat_map wire1 app len]; rewrite ?app_nil_r; try reflexivity.
  - unfold wrote_, outs. cbn. rewrite app_nil_r. lia.
  - now rewrite wrote_quiet.
Qed.
Lemma labels_made t b k : RRun t b -> In k (labels t) -> k < len (makes t).
Proof.
  induction 1 as [|t b src R IH|t b v ks b' R IH S L F|t b e b' R IH S W|t b p n R IH]; [intros []| | | |]; rewrite labels_app, makes_app, length_app; cbn [labels makes flat_map app len]; rewrite ?app_nil_r; intros I; try (specialize (IH I); lia).
  apply in_app_or in I as [I|I]; [specialize (IH I); lia|]. rewrite Forall_forall in F. specialize (F _ I). lia.
Qed.
Lemma begun1_more j c c' : Begun1 j c -> Begun1 j (c ++ c').
Proof. unfold Begun1, begun. rewrite flat_map_app, length_app. lia. Qed.
Lemma makes_begun t b k j : RRun t b -> nth_error (makes t) k = Some (Some j) -> Begun1 j (conn t).
Proof.
  intros R N. apply nth_error_In in N. induction R as [|t b src R IH B|t b v ks b' R IH S L F|t b e b' R IH S W|t b p n R IH]; [destruct N| | | |]; rewrite conn_app; apply begun1_more; rewrite makes_app in N; apply in_app_or in N as [N|N]; auto; cbn in N; try contradiction; destruct N as [N|[]]; auto.
Qed.
Lemma takes_ok t b p n : RRun t b -> In (RTake p n) t -> (exists i, Filed_as (conn t) p i) /\ Begun1 n (conn t).
Proof.
  assert (Up : forall c c' p, (exists i, Filed_as c p i) -> exists i, Filed_as (c ++ c') p i) by (intros c c' q (i & a & z & f & s & I & L); exists i, a, z, f, s; split; [unfold files_; rewrite flat_map_app; apply in_or_app; now left|exact L]).
  induction 1 as [|t b src R IH B|t b v ks b' R IH S L F|t b e b' R IH S W|t b p' n' R IH H B]; intros I; [destruct I| | | |]; apply in_app_or in I as [I|[I|[]]]; try discriminate I; try (destruct (IH I) as [X Y]; rewrite conn_app; split; [now apply Up|now apply begun1_more]).
  injection I as -> ->. rewrite conn_app. split; [now apply Up|now apply begun1_more].
Qed.

(** *** Every connection, with any source for every octet *)
Definition lift1 (src : nat -> option nat) (n : nat) (e : xev) : list rev1 := match e with
  | XsWrite v => map (fun p => RMake (src p)) (seq n (len v)) ++ [RWrite v (seq n (len v))] | e => [ROf e] end.
Fixpoint lifts (src : nat -> option nat) (n : nat) (c : list xev) : list rev1 := match c with [] => [] | e :: c => lift1 src n e ++ lifts src (n + wrote_ [e]) c end.
Definition lift src c := lifts src 0 c.
Definition Ready (src : nat -> option nat) (c : list xev) : Prop := forall c1 v c2 p j, c = c1 ++ XsWrite v :: c2 -> wrote_ c1 <= p < wrote_ c1 + len v -> src p = Some j -> Begun1 j c1.
Lemma lifts_app src c c' : forall n, lifts src n (c ++ c') = lifts src n c ++ lifts src (n + wrote_ c) c'.
Proof. induction c as [|e c IH]; intros n; [cbn; now rewrite Nat.add_0_r|]. cbn [app lifts]. rewrite IH, app_assoc. change (e :: c) with ([e] ++ c). now rewrite wrote_app, Nat.add_assoc. Qed.
Lemma conn_makes (f : nat -> option nat) l : conn (map (fun p => RMake (f p)) l) = []. Proof. induction l; cbn; auto. Qed.
Lemma labels_makes (f : nat -> option nat) l : labels (map (fun p => RMake (f p)) l) = []. Proof. induction l; cbn; auto. Qed.
Lemma makes_makes (f : nat -> option nat) l : makes (map (fun p => RMake (f p)) l) = map f l. Proof. induction l as [|x l IH]; cbn; [reflexivity|]. f_equal. exact IH. Qed.
Lemma lift1_conn src n e : conn (lift1 src n e) = [e].
Proof. destruct e; try reflexivity. cbn [lift1]. now rewrite conn_app, conn_makes. Qed.
Lemma lifts_conn src c : forall n, conn (lifts src n c) = c.
Proof. induction c as [|e c IH]; intros n; [reflexivity|]. cbn [lifts]. now rewrite conn_app, lift1_conn, IH. Qed.
Lemma lifts_labels src c : forall n, labels (lifts src n c) = seq n (wrote_ c) /\ makes (lifts src n c) = map src (seq n (wrote_ c)).
Proof.
  induction c as [|e c IH]; intros n; [split; reflexivity|]. cbn [lifts]. rewrite labels_app, makes_app. destruct (IH (n + wrote_ [e])) as [-> ->]. change (e :: c) with ([e] ++ c). rewrite wrote_app, seq_app, map_app.
  assert (Q : labels (lift1 src n e) = seq n (wrote_ [e]) /\ makes (lift1 src n e) = map src (seq n (wrote_ [e]))); [|destruct Q as [-> ->]; auto].
  destruct e; try (split; reflexivity). cbn [lift1]. rewrite labels_app, makes_app, labels_makes, makes_makes. unfold wrote_, outs. cbn. rewrite !app_nil_r. split; reflexivity.
Qed.
Lemma lift_takes src c p n : ~ In (RTake p n) (lift src c).
Proof.
  unfold lift. generalize 0. induction c as [|e c IH]; intros m; [intros []|]. cbn [lifts]. intros I. apply in_app_or in I as [I|I]; [|exact (IH _ I)].
  destruct e; cbn [lift1] in I; try (destruct I as [I|[]]; discriminate I). apply in_app_or in I as [I|[I|[]]]; [|discriminate I]. apply in_map_iff in I as (x & I & _). discriminate I.
Qed.
Lemma run_makes t b (f : nat -> option nat) l : RRun t b -> (forall p j, In p l -> f p = Some j -> Begun1 j (conn t)) -> RRun (t ++ map (fun p => RMake (f p)) l) b.
Proof.
  revert t. induction l as [|x l IH]; intros t R B; [cbn; now rewrite app_nil_r|]. cbn [map]. change (RMake (f x) :: map (fun p => RMake (f p)) l) with ([RMake (f x)] ++ map (fun p => RMake (f p)) l). rewrite app_assoc. apply IH.
  - constructor; [exact R|]. intros j E. exact (B x j (or_introl eq_refl) E).
  - intros p j I E. rewrite conn_app. apply begun1_more. exact (B p j (or_intror I) E).
Qed.
(** One more event. *)
Lemma lift_step t b src n e b' : RRun t b -> Step r cc sc b e b' -> labels t = seq 0 n -> len (makes t) = n ->
  (forall v p j, e = XsWrite v -> n <= p < n + len v -> src p = Some j -> Begun1 j (conn t)) -> RRun (t ++ lift1 src n e) b'.
Proof.
  intros R S La Ma B. destruct (writes e) eqn:W; [|destruct e; try discriminate W; now apply (RR_of _ b)]. destruct e; try discriminate W. cbn [lift1]. rewrite app_assoc.
  apply (RR_write _ b); [apply run_makes; [exact R|]; intros p j I E; apply in_seq in I; exact (B _ p j eq_refl I E)|exact S|apply length_seq|].
  apply Forall_forall. intros k I. apply in_seq in I. rewrite makes_app, makes_makes, length_app, length_map, length_seq. lia.
Qed.
Theorem lift_run src c b : Run r cc sc c b -> Ready src c -> RRun (lift src c) b /\ conn (lift src c) = c.
Proof.
  intros R. split; [|apply lifts_conn]. revert H. induction R as [|c b e b' R IH S]; intros Rd; [constructor|]. unfold lift. rewrite lifts_app. cbn [lifts Nat.add]. rewrite app_nil_r. destruct (lifts_labels src c 0) as [La Ma].
  apply (lift_step _ b); [apply IH; intros c1 v c2 p j -> L; apply (Rd c1 v (c2 ++ [e])); [now rewrite <- app_assoc|exact L]|exact S|exact La|unfold lift; now rewrite Ma, length_map, length_seq|].
  intros v p j -> L E. unfold lift. rewrite lifts_conn. exact (Rd c v [] p j eq_refl L E).
Qed.
End Exec.

(** ** The source and the use of an octet *)
Definition Octet (t : list rev1) (p k : nat) : Prop := nth_error (labels t) p = Some k.
Definition Right (t : list rev1) (k n : nat) : Prop := nth_error (makes t) k = Some (Some n).
Definition Takes (t : list rev1) (p n : nat) : Prop := In (RTake p n) t.
(** Used for one request, and made for another or for none. *)
Definition Astray (t : list rev1) : Prop := exists p n k, Takes t p n /\ Octet t p k /\ ~ Right t k n.
Lemma right_dec t k n : Right t k n \/ ~ Right t k n.
Proof. unfold Right. destruct (nth_error (makes t) k) as [[j|]|]; [destruct (Nat.eq_dec j n) as [->|N]; [now left|right; congruence]|right; discriminate|right; discriminate]. Qed.

(** ** The facts and the deeds *)
Definition no_for (_ : HFXRun.rinst) (_ : nat) : Prop := False.
Definition no_none (_ : HFXRun.rinst) : Prop := False.
(** What the octets say by themselves: the frozen facts and deeds, less
    what they have of the source. *)
Definition wire_facts (c : list xev) := From no_for no_none c.
Definition wire_deeds (c : list xev) := deeds_from no_for no_none c.
Definition Made_for (t : list rev1) (_ : unit) (p : nat) (q : bool * nat) : Prop := exists k j y, Octet t p k /\ Right t k j /\ nth_error (begun (conn t)) j = Some y /\ q = (true, qi_at y).
Definition Made_none (t : list rev1) (_ : unit) (p : nat) : Prop := exists k, Octet t p k /\ nth_error (makes t) k = Some None.
Definition none3 (_ : bool) (_ _ : nat) : Prop := False.
Definition none2 (_ : bool) (_ : nat) : Prop := False.
Definition Facts1 (t : list rev1) := Spot_facts (wire_facts (conn t)) (fun _ => Takes t) (Made_for t) (Made_none t) none3 none2.
Definition Desync_plus (t : list rev1) := Spot_desync (wire_deeds (conn t)) (fun _ => Takes t) (Made_for t) (Made_none t) none3 none2.
Lemma wire_in c f : wire_facts c f -> match f with Says _ | Exits _ _ => True | _ => False end.
Proof. intros H. inversion H as [f0 B W|g q I F|g I F]; subst; [|destruct F|destruct F]. destruct W; try exact I; discriminate B. Qed.
Lemma wire_plain c d : wire_deeds c d -> plain d.
Proof. intros H. inversion H as [d0 B W|g q I F|g I F]; subst; [|destruct F|destruct F]. destruct W; try exact I; discriminate B. Qed.
Section Extract.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Variables (t : list rev1) (b : cconn * sconn).
Hypothesis R : RRun r cc sc t b.
Local Abbreviation c := (conn t).
Lemma shape_ : Shape c. Proof. exact (run_shape _ _ _ _ _ So (rrun_x _ _ _ _ _ R)). Qed.
Lemma wire_core : Core (wire_facts c) <-> ~ Desync (wire_deeds c).
Proof. exact (shape_exact _ _ _ shape_). Qed.
Lemma asked_in q n : wire_deeds c (Asked q n) <-> exists y, nth_error (begun c) n = Some y /\ q = (true, qi_at y).
Proof. split; [intros H; inversion H as [d B W| |]; subst; inversion W; subst; eauto|intros (y & N & ->); constructor; [reflexivity|now constructor]]. Qed.
Lemma one_place i j y y' : nth_error (begun c) i = Some y -> nth_error (begun c) j = Some y' -> qi_at y = qi_at y' -> i = j.
Proof. intros N N' E. pose proof (h_ask _ shape_ _ _ N). pose proof (h_ask _ shape_ _ _ N'). apply (h_one _ shape_ (qi_at y)); [exists y|exists y']; (split; [assumption|lia]). Qed.
Lemma request_there x p q : Made_for t x p q -> exists j, wire_deeds c (Asked q j) /\ (forall n, wire_deeds c (Asked q n) -> n = j) /\
  (exists d, wire_facts c (Says d) /\ c_at d = q /\ Some_unit d /\ c_who d = Some j) /\ forall d n, wire_facts c (Says d) -> c_at d = q -> c_who d = Some n -> n = j.
Proof.
  intros (k & j & y & _ & _ & N & ->). exists j. split; [apply asked_in; eauto|]. split; [intros n (y' & N' & E)%asked_in; injection E as E; symmetry; exact (one_place _ _ _ _ N N' E)|]. split.
  - exists (Claim (Some j) true (qi_at y) (qi_at y + len (qi_text y)) Whole true). split; [constructor; [reflexivity|now constructor]|]. split; [reflexivity|]. split; [|reflexivity]. unfold Some_unit. cbn. pose proof (h_ask _ shape_ _ _ N). lia.
  - intros d n H Q W. inversion H as [f B Wi| |]; subst. inversion Wi; subst; unfold c_at in Q; cbn in Q, W; try discriminate Q; try discriminate W. injection Q as Q. injection W as <-. symmetry. eapply one_place; eauto.
Qed.
Lemma octet_there p n : Takes t p n -> exists k, Octet t p k.
Proof.
  intros T. destruct (takes_ok _ _ _ _ _ _ _ R T) as ((i & a & z & f & s & I & L) & _). destruct (h_file _ shape_ _ _ _ _ _ I) as [_ Lw]. unfold Octet. destruct (nth_error (labels t) p) as [k|] eqn:N; [eauto|]. apply nth_error_None in N. rewrite (labels_len _ _ _ _ _ R) in N. lia.
Qed.
Lemma octet_cause p k : Octet t p k -> (exists j q, Made_for t tt p q /\ wire_deeds c (Asked q j) /\ Right t k j) \/ Made_none t tt p.
Proof.
  intros O. pose proof (labels_made _ _ _ _ _ _ R (nth_error_In _ _ O)) as L. destruct (nth_error (makes t) k) as [[j|]|] eqn:M; [left|right; now exists k|apply nth_error_None in M; lia].
  pose proof (makes_begun _ _ _ _ _ _ _ R M) as B. destruct (nth_error (begun c) j) as [y|] eqn:N; [|apply nth_error_None in N; unfold Begun1 in B; lia]. exists j, (true, qi_at y). split; [exists k, j, y; auto|]. split; [apply asked_in; eauto|exact M].
Qed.
Theorem astray_is : Strays (wire_deeds c) (fun _ => Takes t) (Made_for t) (Made_none t) <-> Astray t.
Proof.
  split.
  - intros (x & p & n & T & [(k & O & M)|(q & j & (k & j0 & y & O & M & N & ->) & A & Ne)]); exists p, n, k; (split; [exact T|]; split; [exact O|]); unfold Right in *; [congruence|]. intros M'. apply asked_in in A as (y' & N' & E). injection E as E. apply Ne. rewrite (one_place _ _ _ _ N' N (eq_sym E)). congruence.
  - intros (p & n & k & T & O & N). exists tt, p, n. split; [exact T|]. destruct (octet_cause _ _ O) as [(j & q & F & A & Rj)|F]; [right; exists q, j; repeat split; auto; now intros ->|now left].
Qed.
Theorem double_out p n n' : Takes t p n -> Takes t p n' -> n <> n' -> Astray t.
Proof. intros T T' N. destruct (octet_there _ _ T) as (k & O). destruct (right_dec t k n) as [Y|Y]; [exists p, n', k|exists p, n, k]; repeat split; auto. unfold Right in *. congruence. Qed.
(** Of every execution there is. *)
Theorem plus_exact : Core (Facts1 t) <-> ~ Desync_plus t.
Proof.
  apply spots_core; [exact (wire_in c)|exact (wire_plain c)|exact wire_core|exact request_there|intros ? ? ? ? []|].
  intros _ x p n n' T T'. destruct (Nat.eq_dec n n') as [E|N]; [now left|right; right]. apply astray_is. exact (double_out _ _ _ T T' N).
Qed.
Theorem desync_is : Desync_plus t <-> Desync (wire_deeds c) \/ Astray t.
Proof. unfold Desync_plus. rewrite (spots_desync _ _ _ _ (wire_plain c)), astray_is, desync_u_is. split; [intros [[D|(? & ? & ? & [] & _)]|D]; auto|intros [D|D]; auto]. Qed.

(** ** The source by the place, as SD 2.0 has it *)
Definition Old_wrong (g : HFXRun.rinst) (n : nat) : Prop := deeds1 c (Made_unasked (false, ri_at g)) \/ exists q j, deeds1 c (Made_at (false, ri_at g) q) /\ deeds1 c (Asked q j) /\ j <> n.
Definition Uses_filed : Prop := forall p n, Takes t p n <-> deeds1 c (Used (false, p) n).
Definition Place_rule : Prop := forall p n k g, Takes t p n -> Octet t p k -> In g (gens c) -> ri_at g <= p < stop g -> (Old_wrong g n <-> ~ Right t k n).
Lemma deeds_plain d : plain d -> (deeds1 c d <-> wire_deeds c d).
Proof. intros Pl. split; [intros H; constructor; [now destruct d|exact H]|]. intros H. inversion H as [d0 B W|g q I F|g I F]; subst; [exact W|destruct F|destruct F]. Qed.
Lemma message_less {L} (E E' : deed L -> Prop) : (forall d, plain d -> E d -> E' d) -> D_message E -> D_message E'.
Proof.
  intros H D. destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; pose proof (H (Put _ _ _ _) I O) as O'; pose proof (H (Got _ _ _ _) I G) as G'.
  - exact (DM_inside _ _ _ _ _ _ _ _ O' G' M).
  - exact (DM_across _ _ _ _ _ _ _ _ O' G' M1 M2).
  - exact (DM_short _ _ _ _ _ _ O' G' M).
  - exact (DM_long _ _ _ _ _ _ O' G' M).
  - exact (DM_cut _ _ _ _ _ O' G' M).
Qed.
Lemma state_less {L} (E E' : deed L -> Prop) : (forall d, plain d -> E d -> E' d) -> D_state E -> D_state E'.
Proof. intros H (m & x & y & A & B & N). exists m, x, y. split; [exact (H (Then_ _ _ _) I A)|]. split; [exact (H (Then_ _ _ _) I B)|exact N]. Qed.
Lemma old_is : Desync (deeds1 c) <-> Desync (wire_deeds c) \/ D_consumption (deeds1 c) \/ D_attribution (deeds1 c).
Proof.
  assert (Ms : D_message (deeds1 c) <-> D_message (wire_deeds c)) by (split; apply message_less; intros d Pl; apply deeds_plain; exact Pl).
  assert (St : D_state (deeds1 c) <-> D_state (wire_deeds c)) by (split; apply state_less; intros d Pl; apply deeds_plain; exact Pl).
  rewrite (wire_only (wire_deeds c) (wire_plain c)). unfold Desync. rewrite Ms, St. tauto.
Qed.
Lemma in_response p : p < wrote_ c -> exists g l s, In (g, l, s) (gives_ c) /\ In g (gens c) /\ ri_at g <= p < stop g.
Proof. intros L. destruct (sh_at no_for _ shape_ _ L) as (g & l & s & I & O). exists g, l, s. split; [exact I|]. split; [exact (gives_in _ _ _ _ I)|exact O]. Qed.
Lemma put_of g l s : In (g, l, s) (gives_ c) -> deeds1 c (Put false (ri_at g) (Nat.min (stop g) (wrote_ c)) Open_).
Proof. apply H_reply_out. Qed.
Lemma put_in a z e p : deeds1 c (Put false a z e) -> a <= p < z -> exists g, In g (gens c) /\ ri_at g = a /\ ri_at g <= p < stop g.
Proof. intros P L. inversion P as [| | |g l s I F|g l s I|g l s I F Sh| | | | | |]; subst; exists g; (split; [exact (gives_in _ _ _ _ I)|]); (split; [reflexivity|lia]). Qed.
Lemma made_in m : (exists q, deeds1 c (Made_at m q)) \/ deeds1 c (Made_unasked m) -> exists g, In g (gens c) /\ m = (false, ri_at g).
Proof. intros [(q & H)|H]; inversion H; subst; eauto using gives_in. Qed.
Theorem same_rule : Uses_filed -> Place_rule -> (Desync_plus t <-> Desync (deeds1 c)).
Proof.
  intros U P. rewrite desync_is, old_is. enough (Q : Astray t <-> D_consumption (deeds1 c) \/ D_attribution (deeds1 c)) by (rewrite Q; reflexivity).
  assert (Go : forall g p n, In g (gens c) -> ri_at g <= p < stop g -> deeds1 c (Used (false, p) n) -> Old_wrong g n -> Astray t).
  { intros g p n I L Us W. apply U in Us. destruct (octet_there _ _ Us) as (k & O). exists p, n, k. split; [exact Us|]. split; [exact O|]. exact (proj1 (P _ _ _ _ Us O I L) W). }
  split.
  - intros (p & n & k & T & O & N). assert (L : p < wrote_ c) by (rewrite <- (labels_len _ _ _ _ _ R); apply nth_error_Some; unfold Octet in O; congruence). destruct (in_response _ L) as (g & l & s & Ig & I & Lg).
    apply (P _ _ _ _ T O I Lg) in N. apply U in T. pose proof (put_of _ _ _ Ig) as Pt. destruct N as [N|(q & j & M & A & Ne)].
    + right. refine (DA_none _ false (ri_at g) _ Open_ p n Pt _ N T). lia.
    + left. exists false, (ri_at g), (Nat.min (stop g) (wrote_ c)), Open_, p, q, j, n. repeat split; auto; lia.
  - intros [(l & a & z & e & p & q & n & n' & Pt & L & M & A & Us & Ne)|D].
    + destruct (made_in (l, a) (or_introl (ex_intro _ q M))) as (g0 & _ & E). injection E as -> _. destruct (put_in _ _ _ _ Pt L) as (g & I & <- & Lg). refine (Go g p n' I Lg Us _). right. exists q, n. auto.
    + destruct D as [m q n n' M A Us Ne|l a z e p n Pt L M Us|m r0 q q' q0 X|m r0 q q' X|m r0 q X]; try (inversion X; fail).
      * destruct (made_in m (or_introl (ex_intro _ q M))) as (g & I & ->). refine (Go g (ri_at g) n' I _ Us _); [pose proof (sh_some no_for no_none _ shape_ _ I); lia|]. right. exists q, n. auto.
      * destruct (made_in (l, a) (or_intror M)) as (g0 & _ & E). injection E as -> _. destruct (put_in _ _ _ _ Pt L) as (g & I & <- & Lg). refine (Go g p n I Lg Us _). now left.
Qed.
(** ** Both ends count alike *)
(** What an implementation has to show of its own acts: [k]'s source is
    the request that the response at [g] is counted for, and what is used
    is used for the request that it was filed for.  The third is of the
    connection: the two ends count the same. *)
Definition Made_in_turn : Prop := forall p k g, Octet t p k -> In g (gens c) -> ri_at g <= p < stop g -> Right t k (ri_group g).
Definition Used_as_filed : Prop := forall p n, Takes t p n -> Filed_as c p n.
Definition Counted_alike : Prop := forall p n g, Filed_as c p n -> In g (gens c) -> ri_at g <= p < stop g -> n = ri_group g.
Theorem turn_fine : Made_in_turn -> Used_as_filed -> Counted_alike -> ~ Astray t.
Proof.
  intros M U C (p & n & k & T & O & N). assert (L : p < wrote_ c) by (rewrite <- (labels_len _ _ _ _ _ R); apply nth_error_Some; unfold Octet in O; congruence). destruct (in_response _ L) as (g & l & s & _ & I & Lg).
  apply N. rewrite (C _ _ _ (U _ _ T) I Lg). exact (M _ _ _ O I Lg).
Qed.
End Extract.

(** ** The octets do not tell *)
Theorem either_way r cc sc c b src p j i : Run r cc sc c b -> Ready src c -> Filed_as c p i -> Begun1 j c ->
  Solid r -> exists t, RRun r cc sc t b /\ conn t = c /\ (forall q n, Takes t q n <-> q = p /\ n = j) /\ (Astray t <-> src p <> Some j).
Proof.
  intros R Rd F B So. destruct (lift_run _ _ _ src c b R Rd) as [Rt Et]. exists (lift src c ++ [RTake p j]).
  assert (R' : RRun r cc sc (lift src c ++ [RTake p j]) b) by (constructor; [exact Rt|rewrite Et; eauto|now rewrite Et]).
  assert (E' : conn (lift src c ++ [RTake p j]) = c) by (rewrite conn_app, Et; apply app_nil_r). split; [exact R'|]. split; [exact E'|].
  assert (Tk : forall q n, Takes (lift src c ++ [RTake p j]) q n <-> q = p /\ n = j).
  { intros q n. split; [intros T; apply in_app_or in T as [T|[T|[]]]; [destruct (lift_takes _ _ _ _ T)|injection T; auto]|intros [-> ->]; apply in_or_app; right; now left]. }
  split; [exact Tk|]. destruct (lifts_labels src c 0) as [La Ma].
  assert (Lp : p < wrote_ c) by (destruct F as (a & z & f & s & I & L); destruct (h_file _ (run_shape _ _ _ _ _ So R) _ _ _ _ _ I); lia).
  assert (O : Octet (lift src c ++ [RTake p j]) p p). { unfold Octet, lift. rewrite labels_app, La. cbn. rewrite app_nil_r, nth_error_seq. now rewrite (proj2 (Nat.ltb_lt _ _) Lp). }
  assert (M : nth_error (makes (lift src c ++ [RTake p j])) p = Some (src p)). { unfold lift. rewrite makes_app, Ma. cbn. rewrite app_nil_r, nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) Lp). reflexivity. }
  split.
  - intros (q & n & k & T & O' & N) E. apply Tk in T as [-> ->]. unfold Octet in *. assert (k = p) as -> by congruence. apply N. unfold Right. congruence.
  - intros N. exists p, j, p. split; [now apply Tk|]. split; [exact O|]. unfold Right. congruence.
Qed.
