(** * SD-TR-I: what the executions of RT commit to, and when the machine cannot follow (TR02, TR06)

    Two systems supply the executions, both with a gateway that is free to
    choose wrongly.

    - [Wire]: [RTSys]'s, octets on both connections, no connection breaks.
    - [Walk]: [RTSettled]'s, where either end may reset a stream at any time
      and the origin may close; the client's connection is a sequence of
      frames there.

    [Wire] and [Walk] carry the list of commits along with the run.  At each
    step it grows by the events and notes that the step gave out, with their
    own operands, by what became visible on the client's connection, and by
    what was given up.  Nothing in it is looked up afterwards by comparing
    messages.  [walk_at], [at_walk], [wire_exec]: they are the runs of RT.

    [Misdelivered] is the error, stated on the execution without the
    machine: something of an answer was put on stream [i], the answer was
    settled on a response, and the octets of that response are an answer of
    the origin to a request, whose octets were written for another stream
    than [i].

    [wire_exactly], [walk_exactly]: in every reachable execution, whatever
    the gateway chose and wherever it stands, the machine fails if and only
    if a response was misdelivered.  So on this domain it lets no
    misdelivery pass and refuses nothing else, no abort in particular.
    [misdelivered_iff]: the same error by numbers, a relay to a stream that
    the response does not belong to, once it shows.

    [Wire] asks one thing of every state, [sourced]: a stream on which
    something of an answer was put has an answer settled.  In [RTSettled]'s
    system that is a theorem ([walk_sourced]).  In [RTSys]'s it is proved for
    right gateways only ([RTWay]); [TREx] checks it step by step on the
    runs of the others.

    What the domain does not exercise: the origin and the gateway never
    disagree here about where a message ends ([RTGen.same_places]), so the
    machine's guards on octets never fail on it. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2State HFH2AuditSession HFSeq HFServerConn HFClientConn
  RefH2Watch RefH2Run RTSys RTObs RTGen RTProxy RTHops RTAbort RTAbortObs RTSettled TRMach.
From FvHttp Require RefH2Duo RefClient RTCut.
Import ListNotations.

(** ** What a step adds *)
Definition nilb {A} (l : list A) : bool := match l with [] => true | _ => false end.
Lemma nilb_no {A} (l : list A) : negb (nilb l) = true <-> l <> [].
Proof. destruct l; cbn; split; intros H; try discriminate; try reflexivity; now destruct H. Qed.
Definition since {A} (l l' : list A) : list A := skipn (length l) l'.
Lemma since_app {A} (l z : list A) : since l (l ++ z) = z.
Proof. unfold since. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.
(** Streams on which the gateway has put something. *)
Definition said_streams (y : core) : list nat := nodup Nat.eq_dec (map fst (half HFH2State.Local (w_seen (g_watch y)))).
Definition puts (y y' : core) : list commit := map Put (filter (fun i => nilb (g_said y i) && negb (nilb (g_said y' i))) (said_streams y')).
Definition reset_in (l : list observation) : list nat := nodup Nat.eq_dec (flat_map (fun o => match o with Control _ j Reset => [j] | _ => [] end) l).
Definition quits (w : side) (l l' : list observation) : list commit := map (Quit w) (filter (fun i => negb (given_up l i)) (reset_in l')).
Definition visible (y y' : core) : list commit :=
  quits AtClient (w_seen (c_watch y)) (w_seen (c_watch y')) ++ quits AtGate (w_seen (g_watch y)) (w_seen (g_watch y')) ++ puts y y'.
Definition news (s s' : desk) : list commit :=
  map Ev (since (k_t s) (k_t s')) ++ map Nt (since (k_u s) (k_u s')) ++ map Left (since (k_left s) (k_left s')) ++
  (if x_end (k_x s') && negb (x_end (k_x s)) then [Shut] else []) ++ visible (x_core (k_x s)) (x_core (k_x s')).

Definition sourced (y : core) : Prop := forall i, g_said y i <> [] -> slot (y_g y) i <> None.
Inductive Wire (jobs : list job) : list commit -> list event -> core -> Prop :=
| Wi_start y : start jobs = Some y -> sourced y -> Wire jobs [] [] y
| Wi_step p t y m y' es : Wire jobs p t y -> step m y = Some (y', es) -> sourced y' -> Wire jobs (p ++ map Ev es ++ visible y y') (t ++ es) y'.
Inductive Walk (jobs : list job) : list commit -> desk -> Prop :=
| Wa_start s : open_desk jobs = Some s -> Walk jobs [] s
| Wa_step p s d s' : Walk jobs p s -> deed jobs d s = Some s' -> Walk jobs (p ++ news s s') s'.
(** One exchange, one request upstream: the domain of the first round. *)
Definition Single (t : list event) : Prop := NoDup (map fst (fwd_pairs t)).

Theorem wire_exec jobs p t y : Wire jobs p t y -> Exec jobs t y.
Proof. induction 1 as [y S _|p t y m y' es _ IH S _]; [now constructor|exact (X_step _ _ _ _ _ _ IH S)]. Qed.
Theorem walk_at jobs p s : Walk jobs p s -> At jobs s.
Proof.
  induction 1 as [s S|p s d s' _ (z & O & D) E]; [exists s; split; [exact S|constructor]|]. exists z. split; [exact O|exact (De_more _ _ _ _ _ D E)].
Qed.
Theorem at_walk jobs s : At jobs s -> exists p, Walk jobs p s.
Proof. intros (z & O & D). induction D as [|d s' s'' _ (p & W) E]; [exists []; now constructor|]. eexists. exact (Wa_step _ _ _ _ _ W E). Qed.
(** Going on only adds. *)
Theorem walk_on jobs p s s' : Walk jobs p s -> Deeds jobs s s' -> exists q, Walk jobs (p ++ q) s'.
Proof.
  intros W. induction 1 as [|d s' s'' _ (q & W') E]; [exists []; now rewrite app_nil_r|]. exists (q ++ news s' s''). rewrite app_assoc. exact (Wa_step _ _ _ _ _ W' E).
Qed.

(** ** The error, without the machine *)
Definition Misdelivered (t : list event) (y : core) : Prop := exists i n s j q k j',
  In (ERelay i n) t /\ g_said y i <> [] /\                             (* the answer on stream i is the n-th response read, and shows *)
  In (EGot n (fst s) (snd s)) t /\ In (ESaid j (fst s) (snd s)) t /\   (* whose octets are the origin's answer to its j-th request *)
  In (ETake j (fst q) (snd q)) t /\ In (EFwd k j' (fst q) (snd q)) t /\ (* whose octets were written for stream k *)
  k <> i.

(** ** Tables *)
Lemma by_nat_in {A} n (l : list (nat * A)) : is_in (by_nat n l) = true <-> In n (map fst l).
Proof.
  unfold by_nat. destruct (find _ l) as [[m x]|] eqn:F; cbn.
  - apply find_some in F as [I E]. apply Nat.eqb_eq in E. cbn in E. subst m. split; [intros _; exact (in_map fst _ _ I)|reflexivity].
  - split; [discriminate|]. intros I. apply in_map_iff in I as ([m x] & E & I). cbn in E. subst m. pose proof (find_none _ _ F _ I) as N. cbn in N. now rewrite Nat.eqb_refl in N.
Qed.
Lemma by_span_in {A} s (l : list (span * A)) : is_in (by_span s l) = true <-> In s (map fst l).
Proof.
  unfold by_span. destruct (find _ l) as [[m x]|] eqn:F; cbn.
  - apply find_some in F as [I E]. apply eqs_ok in E. cbn in E. subst m. split; [intros _; exact (in_map fst _ _ I)|reflexivity].
  - split; [discriminate|]. intros I. apply in_map_iff in I as ([m x] & E & I). cbn in E. subst m. pose proof (find_none _ _ F _ I) as N. cbn [fst] in N. now rewrite (proj2 (eqs_ok s s) eq_refl) in N.
Qed.
Lemma not_true b : b <> true -> b = false.
Proof. now destruct b. Qed.
Lemma by_nat_out {A} n (l : list (nat * A)) : ~ In n (map fst l) -> by_nat n l = None.
Proof. intros N. destruct (by_nat n l) eqn:E; [|reflexivity]. destruct N. apply by_nat_in. now rewrite E. Qed.
Lemma nodup_fst {A B} (l : list (A * B)) a x y : NoDup (map fst l) -> In (a, x) l -> In (a, y) l -> x = y.
Proof.
  induction l as [|[b z] l IH]; intros N I J; [destruct I|]. cbn in N. inversion N as [|? ? N1 N2]; subst.
  destruct I as [I|I], J as [J|J]; [congruence| | |exact (IH N2 I J)].
  - injection I as -> ->. destruct N1. exact (in_map fst _ _ J).
  - injection J as -> ->. destruct N1. exact (in_map fst _ _ I).
Qed.
Lemma by_nat_is {A} n x (l : list (nat * A)) : NoDup (map fst l) -> In (n, x) l -> by_nat n l = Some x.
Proof.
  intros N I. unfold by_nat. destruct (find _ l) as [[m z]|] eqn:F.
  - apply find_some in F as [J E]. apply Nat.eqb_eq in E. cbn in E. subst m. cbn. f_equal. exact (nodup_fst _ _ _ _ N J I).
  - pose proof (find_none _ _ F _ I) as Q. cbn in Q. now rewrite Nat.eqb_refl in Q.
Qed.
Lemma by_span_is {A} s x (l : list (span * A)) : NoDup (map fst l) -> In (s, x) l -> by_span s l = Some x.
Proof.
  intros N I. unfold by_span. destruct (find _ l) as [[m z]|] eqn:F.
  - apply find_some in F as [J E]. apply eqs_ok in E. cbn in E. subst m. cbn. f_equal. exact (nodup_fst _ _ _ _ N J I).
  - pose proof (find_none _ _ F _ I) as Q. cbn [fst] in Q. now rewrite (proj2 (eqs_ok s s) eq_refl) in Q.
Qed.
Lemma by_nat_more {A} n (l : list (nat * A)) k x : by_nat n (l ++ [(k, x)]) = match by_nat n l with Some v => Some v | None => if k =? n then Some x else None end.
Proof. unfold by_nat. rewrite find_more. destruct (find _ l) as [[? ?]|]; [reflexivity|]. cbn. now destruct (k =? n). Qed.
Lemma some_span (l : list (nat * span)) s : existsb (fun p => eqs (snd p) s) l = true <-> In s (map snd l).
Proof.
  rewrite existsb_exists, in_map_iff. split; [intros (x & I & E); apply eqs_ok in E; exists x; auto|intros (x & E & I); exists x; split; [exact I|now apply eqs_ok]].
Qed.
Lemma some_num (l : list (span * nat)) j : existsb (fun p => snd p =? j) l = true <-> In j (map snd l).
Proof. rewrite existsb_exists, in_map_iff. split; [intros (x & I & E); apply Nat.eqb_eq in E; exists x; auto|intros (x & E & I); exists x; split; [exact I|now apply Nat.eqb_eq]]. Qed.
Lemma nodup_last {A} (l : list A) x : NoDup (l ++ [x]) -> ~ In x l.
Proof. intros N I. apply NoDup_remove in N as [_ N]. rewrite app_nil_r in N. exact (N I). Qed.

(** ** The store of a history *)
Definition sents (t : list event) : list (span * nat) := flat_map (fun e => match e with EFwd i _ a b => [((a, b), i)] | _ => [] end) t.
Definition turn (l : list (nat * span)) : list (span * nat) := map (fun p => (snd p, fst p)) l.
Definition bases (t : list event) : list (nat * basis) := flat_map (fun e => match e with ERelay i n => [(i, From n)] | EReplace i _ | EOwn i => [(i, Mine)] | _ => [] end) t.
Definition own_ends (u : list note) : list (nat * basis) := flat_map (fun e => match e with NFail i => [(i, Mine)] | _ => [] end) u.
Record Holds (m : store) (t : list event) (u : list note) : Prop := {
  ho_sent : m_sent m = sents t;
  ho_took : m_took m = takes t;
  ho_said : m_said m = turn (saids t);
  ho_got : m_got m = gots t;
  ho_ans : forall i, by_nat i (m_ans m) = match by_nat i (bases t) with Some b => Some b | None => by_nat i (own_ends u) end }.
Lemma sents_spans t : map fst (sents t) = map snd (fwds t).
Proof. unfold sents, fwds. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map]. rewrite !map_app. f_equal; [now destruct e|exact IH]. Qed.
Lemma sents_in t s i : In (s, i) (sents t) <-> exists j, In (EFwd i j (fst s) (snd s)) t.
Proof.
  unfold sents. rewrite in_flat_map. split.
  - intros (e & I & J). destruct e; cbn in J; first [destruct J as [J|[]]|destruct J]. injection J as <- <-. eauto.
  - intros (j & I). eexists. split; [exact I|]. left. now destruct s.
Qed.
Lemma turn_fst l : map fst (turn l) = map snd l.
Proof. unfold turn. rewrite map_map. reflexivity. Qed.
Lemma turn_snd l : map snd (turn l) = map fst l.
Proof. unfold turn. rewrite map_map. reflexivity. Qed.
Lemma turn_in l s j : In (s, j) (turn l) <-> In (j, s) l.
Proof. unfold turn. rewrite in_map_iff. split; [intros ([a b] & E & I); injection E as <- <-; exact I|intros I; exists (j, s); auto]. Qed.
Lemma bases_fst t : map fst (bases t) = settles t.
Proof. unfold bases, settles. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map]. rewrite map_app, IH. now destruct e. Qed.
Lemma bases_in t i b : In (i, b) (bases t) <-> (exists n, b = From n /\ In (ERelay i n) t) \/ (b = Mine /\ (In (EOwn i) t \/ exists n, In (EReplace i n) t)).
Proof.
  unfold bases. rewrite in_flat_map. split.
  - intros (e & I & J). destruct e; cbn in J; first [destruct J as [J|[]]|destruct J]; injection J as <- <-; eauto 6.
  - intros [(n & -> & I)|(-> & [I|(n & I)])]; (eexists; split; [exact I|now left]).
Qed.
Lemma own_ends_in u i : In i (map fst (own_ends u)) <-> In (NFail i) u.
Proof.
  unfold own_ends. rewrite in_map_iff. split.
  - intros ([j b] & E & I). cbn in E. subst j. apply in_flat_map in I as (e & I & J). destruct e; cbn in J; [destruct J as [J|[]]; now injection J as <- _|destruct J].
  - intros I. exists (i, Mine). split; [reflexivity|]. apply in_flat_map. eexists. split; [exact I|now left].
Qed.
Lemma empty_holds : Holds empty_store [] [].
Proof. constructor; reflexivity. Qed.

(** Facts of the history that the store needs. *)
Section History.
Variables (jobs : list job) (t : list event) (y : core).
Hypothesis X : Reach jobs t y.
Let F : Facts t y := proj1 (exec_facts _ _ _ X).
Let L : level t y := same_places _ _ _ X.
Lemma spans_fwds : NoDup (map snd (fwds t)).
Proof. exact (chain_once _ _ _ (proj2 (fa_fwds _ _ F)) (fwds_full _ _ F)). Qed.
Lemma spans_takes : NoDup (map snd (takes t)).
Proof. exact (chain_once _ _ _ (proj2 (fa_takes _ _ F)) (takes_full _ _ F)). Qed.
Lemma spans_saids : NoDup (map snd (saids t)).
Proof. exact (chain_once _ _ _ (proj2 (fa_saids _ _ F)) (saids_full _ _ F)). Qed.
Lemma spans_gots : NoDup (map snd (gots t)).
Proof. exact (chain_once _ _ _ (proj2 (fa_gots _ _ F)) (gots_full _ _ F)). Qed.
Lemma nums_takes : NoDup (map fst (takes t)).
Proof. rewrite (proj1 (fa_takes _ _ F)). apply seq_NoDup. Qed.
Lemma nums_saids : NoDup (map fst (saids t)).
Proof. rewrite (proj1 (fa_saids _ _ F)). apply seq_NoDup. Qed.
Lemma nums_gots : NoDup (map fst (gots t)).
Proof. rewrite (proj1 (fa_gots _ _ F)). apply seq_NoDup. Qed.
Lemma got_num n v : fetched (g_up (y_g y)) n = Some v -> In n (map fst (gots t)).
Proof.
  intros E. rewrite (proj1 (fa_gots _ _ F)). apply in_seq. split; [lia|]. cbn. apply nth_error_Some. unfold fetched in E. now destruct (nth_error _ n).
Qed.
(** The chain from a response back to the stream of its request. *)
Lemma chain_back n : In n (map fst (gots t)) -> exists s q k, In (n, s) (gots t) /\ In (n, s) (saids t) /\ In (n, q) (takes t) /\ In (EFwd k n (fst q) (snd q)) t /\ In (k, n) (fwd_pairs t).
Proof.
  intros I. apply in_map_iff in I as ([m s] & E & I). cbn in E. subst m. pose proof (got_said _ _ _ _ L I) as J. exists s.
  pose proof (said_event _ _ _ J) as V. apply (fa_true _ _ F) in V. cbn [true_of] in V. destruct V as (_ & q0 & r0 & V & _).
  assert (Q : In n (map fst (takes t))) by (rewrite (proj1 (fa_takes _ _ F)); apply in_seq; split; [lia|]; cbn; apply nth_error_Some; congruence).
  apply in_map_iff in Q as ([m q] & E & Q). cbn in E. subst m. exists q. destruct (lv_q _ _ L) as (z & Z).
  assert (W : In (n, q) (fwds t)) by (rewrite Z; apply in_or_app; now left). apply fwd_event in W as (k & W). exists k. do 4 (split; [assumption|]). apply fwd_pair_in. eauto.
Qed.
Lemma belongs_is m u n k : Holds m t u -> In n (map fst (gots t)) -> (belongs m n = Some k <-> In (k, n) (fwd_pairs t)).
Proof.
  intros H I. destruct (chain_back n I) as (s & q & k' & A & B & C & D & P). unfold belongs. rewrite (ho_got _ _ _ H), (by_nat_is (A:=span) _ _ _ nums_gots A), (ho_said _ _ _ H).
  rewrite (by_span_is s n) by (rewrite ?turn_fst; first [exact spans_saids|now apply turn_in]). rewrite (ho_took _ _ _ H), (by_nat_is (A:=span) _ _ _ nums_takes C), (ho_sent _ _ _ H).
  rewrite (by_span_is q k') by (rewrite ?sents_spans; first [exact spans_fwds|apply sents_in; eauto]).
  split; [intros [= <-]; exact P|intros P'; f_equal; exact (fwd_pair_once _ _ _ _ _ _ X P P')].
Qed.
Theorem misdelivered_iff : Misdelivered t y <-> exists i n, mispaired t i n /\ g_said y i <> [].
Proof.
  split.
  - intros (i & n & s & j & q & k & j' & R & S & G & A & T & W & N). exists i, n. split; [|exact S]. split; [exact R|]. intros P. apply N.
    assert (I : In (n, s) (gots t)) by (apply in_flat_map; eexists; split; [exact G|left; now destruct s]).
    destruct (chain_back n (in_map fst _ _ I)) as (s' & q' & k' & A1 & B1 & C1 & D1 & P1). assert (s' = s) as -> by exact (nodup_fst _ _ _ _ nums_gots A1 I).
    assert (J : In (j, s) (saids t)) by (apply in_flat_map; eexists; split; [exact A|left; now destruct s]).
    assert (j = n) as -> by (apply (nodup_fst (turn (saids t)) s); [rewrite turn_fst; exact spans_saids|now apply turn_in|now apply turn_in]).
    assert (K : In (n, q) (takes t)) by (apply in_flat_map; eexists; split; [exact T|left; now destruct q]). assert (q' = q) as -> by exact (nodup_fst _ _ _ _ nums_takes C1 K).
    assert (k = k') as -> by (apply (nodup_fst (sents t) q); [rewrite sents_spans; exact spans_fwds|apply sents_in; eauto|apply sents_in; eauto]).
    exact (fwd_pair_once _ _ _ _ _ _ X P1 P).
  - intros (i & n & [R N] & S). pose proof (fa_true _ _ F _ R) as V. cbn [true_of] in V. destruct V as (q0 & r0 & a & V & _).
    destruct (chain_back n (got_num _ _ V)) as (s & q & k & A & B & C & D & P). exists i, n, s, n, q, k, n.
    split; [exact R|]. split; [exact S|]. split; [exact (got_event _ _ _ A)|]. split; [exact (said_event _ _ _ B)|]. split; [exact (take_event _ _ _ C)|]. split; [exact D|]. intros ->. exact (N P).
Qed.
End History.

(** ** The machine follows every step upstream *)
Lemma step_events m y y' es : step m y = Some (y', es) -> es = [] \/ (exists e, es = [e] /\ match e with ETake _ _ _ | ESaid _ _ _ => False | _ => True end) \/ exists j a b c d, es = [ETake j a b; ESaid j c d].
Proof. intros S. destruct m; stepped S; auto; first [right; left; eexists; split; [reflexivity|exact I]|right; right; repeat eexists]. Qed.
Section Follow.
Variables (jobs : list job) (t es : list event) (u ns : list note) (y y' : core) (m : store).
Hypothesis X : Reach jobs t y.
Hypothesis X' : Reach jobs (t ++ es) y'.
Hypothesis H : Holds m t u.
Hypothesis Free : forall i, In i (settles es) -> ~ In (NFail i) u.
Let F' : Facts (t ++ es) y' := proj1 (exec_facts _ _ _ X').
Let L' : level (t ++ es) y' := same_places _ _ _ X'.

Lemma settle_new i b e : es = [e] -> bases [e] = [(i, b)] -> sents [e] = [] -> takes [e] = [] -> saids [e] = [] -> gots [e] = [] ->
  exists m', settle_on m i b = Some m' /\ Holds m' (t ++ es) u.
Proof.
  intros -> B Z1 Z2 Z3 Z4. assert (Se : settles [e] = [i]) by (now rewrite <- bases_fst, B).
  assert (N1 : ~ In i (settles t)).
  { pose proof (fa_once _ _ F') as N. unfold settles in N. rewrite flat_map_app in N. fold (settles t) in N. fold (settles [e]) in N. rewrite Se in N. exact (nodup_last _ _ N). }
  assert (N2 : ~ In (NFail i) u) by (apply Free; rewrite Se; now left).
  assert (Q : by_nat i (m_ans m) = None) by (rewrite (ho_ans _ _ _ H), (by_nat_out i (bases t)) by (rewrite bases_fst; exact N1); apply by_nat_out; now rewrite own_ends_in).
  unfold settle_on. rewrite Q. cbn [is_in]. eexists. split; [reflexivity|]. destruct H as [H1 H2 H3 H4 H5].
  unfold sents, takes, saids, gots, turn in *. constructor; cbn [m_sent m_took m_said m_got m_ans]; unfold sents, takes, saids, gots, turn; rewrite ?flat_map_app.
  - now rewrite Z1, app_nil_r.
  - now rewrite Z2, app_nil_r.
  - now rewrite Z3, app_nil_r.
  - now rewrite Z4, app_nil_r.
  - intros k. unfold bases in *. rewrite flat_map_app, B, !by_nat_more, H5. destruct (by_nat k (flat_map _ t)); [reflexivity|]. destruct (Nat.eqb_spec i k) as [<-|]; [|now destruct (by_nat k _)]. now rewrite (by_nat_out i (own_ends u)) by (now rewrite own_ends_in).
Qed.
Lemma same_ans (t0 : list event) : bases t0 = [] -> forall i, by_nat i (m_ans m) = match by_nat i (bases (t ++ t0)) with Some b => Some b | None => by_nat i (own_ends u) end.
Proof. intros B i. unfold bases in *. rewrite flat_map_app, B, app_nil_r. exact (ho_ans _ _ _ H i). Qed.

Theorem follows : es = [] \/ (exists e, es = [e] /\ match e with ETake _ _ _ | ESaid _ _ _ => False | _ => True end) \/ (exists j a b c d, es = [ETake j a b; ESaid j c d]) ->
  exists m', runs_on m (map Ev es) = Some m' /\ Holds m' (t ++ es) u.
Proof.
  intros [E|[(e & E & Ne)|(j & a & b & c & d & E)]].
  - rewrite E, app_nil_r. exists m. auto.
  - destruct e as [i j a b|j a b|j a b|n a b|i n|i|i n]; try contradiction; clear Ne.
    + rewrite E. cbn [map runs_on does]. pose proof (spans_fwds _ _ _ X') as N. rewrite E in N. unfold fwds in N. rewrite flat_map_app, map_app in N. apply nodup_last in N.
      rewrite (ho_sent _ _ _ H). rewrite (not_true (is_in _)) by (rewrite by_span_in, sents_spans; exact N). eexists. split; [reflexivity|].
      constructor; cbn [m_sent m_took m_said m_got m_ans]; unfold sents, takes, saids, gots; rewrite ?flat_map_app; cbn [flat_map]; rewrite ?app_nil_r; try apply H; try reflexivity. now apply same_ans.
    + rewrite E. cbn [map runs_on does]. rewrite (ho_said _ _ _ H), (ho_got _ _ _ H).
      pose proof (spans_gots _ _ _ X') as N. rewrite E in N. unfold gots in N. rewrite flat_map_app, map_app in N. apply nodup_last in N.
      pose proof (nums_gots _ _ _ X') as M. rewrite E in M. unfold gots in M. rewrite flat_map_app, map_app in M. apply nodup_last in M.
      assert (I : In (a, b) (map snd (saids t))).
      { assert (J : In (n, (a, b)) (gots (t ++ es))) by (rewrite E; unfold gots; rewrite flat_map_app; apply in_or_app; right; now left). apply (got_said _ _ _ _ L') in J. rewrite E in J. unfold saids in J. rewrite flat_map_app in J. cbn [flat_map] in J. rewrite app_nil_r in J. exact (in_map snd _ _ J). }
      rewrite (proj2 (by_span_in (a, b) (turn (saids t)))) by (now rewrite turn_fst). rewrite (not_true (existsb _ _)) by (rewrite some_span; exact N). rewrite (not_true (is_in _)) by (rewrite by_nat_in; exact M).
      cbn [andb negb]. eexists. split; [reflexivity|].
      constructor; cbn [m_sent m_took m_said m_got m_ans]; unfold sents, takes, saids, gots; rewrite ?flat_map_app; cbn [flat_map]; rewrite ?app_nil_r; try apply H; try reflexivity. now apply same_ans.
    + assert (G : is_in (by_nat n (m_got m)) = true).
      { rewrite (ho_got _ _ _ H). apply by_nat_in. assert (I : In (ERelay i n) (t ++ es)) by (rewrite E; apply in_elt). apply (fa_true _ _ F') in I. cbn [true_of] in I. destruct I as (q & r & v & I & _). apply (got_num _ _ _ X') in I. rewrite E in I. unfold gots in I. now rewrite flat_map_app, app_nil_r in I. }
      destruct (settle_new i (From n) _ E eq_refl eq_refl eq_refl eq_refl eq_refl) as (m' & S & Hm). exists m'. split; [|exact Hm]. rewrite E. cbn [map runs_on does]. now rewrite G, S.
    + destruct (settle_new i Mine _ E eq_refl eq_refl eq_refl eq_refl eq_refl) as (m' & S & Hm). exists m'. split; [|exact Hm]. rewrite E. cbn [map runs_on does]. now rewrite S.
    + assert (G : is_in (by_nat n (m_got m)) = true).
      { rewrite (ho_got _ _ _ H). apply by_nat_in. assert (I : In (EReplace i n) (t ++ es)) by (rewrite E; apply in_elt). apply (fa_true _ _ F') in I. cbn [true_of] in I. destruct I as (q & r & v & I & _). apply (got_num _ _ _ X') in I. rewrite E in I. unfold gots in I. now rewrite flat_map_app, app_nil_r in I. }
      destruct (settle_new i Mine _ E eq_refl eq_refl eq_refl eq_refl eq_refl) as (m' & S & Hm). exists m'. split; [|exact Hm]. rewrite E. cbn [map runs_on does]. now rewrite G, S.
  - assert (Tk : takes (t ++ es) = takes t ++ [(j, (a, b))]) by (rewrite E; unfold takes; now rewrite flat_map_app).
    assert (Sa : saids (t ++ es) = saids t ++ [(j, (c, d))]) by (rewrite E; unfold saids; now rewrite flat_map_app).
    assert (Fw : fwds (t ++ es) = fwds t) by (rewrite E; unfold fwds; now rewrite flat_map_app, app_nil_r).
    pose proof (spans_takes _ _ _ X') as N1. rewrite Tk, map_app in N1. apply nodup_last in N1. pose proof (nums_takes _ _ _ X') as N2. rewrite Tk, map_app in N2. apply nodup_last in N2.
    pose proof (spans_saids _ _ _ X') as N3. rewrite Sa, map_app in N3. apply nodup_last in N3. pose proof (nums_saids _ _ _ X') as N4. rewrite Sa, map_app in N4. apply nodup_last in N4.
    assert (I : In (a, b) (map snd (fwds t))) by (destruct (lv_q _ _ L') as (z & Z); rewrite <- Fw, Z, Tk, !map_app; apply in_or_app; left; apply in_or_app; right; now left).
    rewrite E. cbn [map runs_on does]. rewrite (ho_sent _ _ _ H), (ho_took _ _ _ H), (ho_said _ _ _ H).
    rewrite (proj2 (by_span_in (a, b) (sents t))) by (now rewrite sents_spans). rewrite (not_true (existsb _ _)) by (rewrite some_span; exact N1). rewrite (not_true (is_in _)) by (rewrite by_nat_in; exact N2).
    cbn [andb negb m_took m_said m_sent m_got m_ans]. match goal with |- context [is_in (by_nat j ?l)] => replace (is_in (by_nat j l)) with true by (symmetry; apply by_nat_in; rewrite map_app; apply in_or_app; right; now left) end.
    rewrite (not_true (existsb _ _)) by (rewrite some_num, turn_snd; exact N4). rewrite (not_true (is_in _)) by (rewrite by_span_in, turn_fst; exact N3).
    cbn [andb negb]. eexists. split; [reflexivity|].
    constructor; cbn [m_sent m_took m_said m_got m_ans]; unfold sents, takes, saids, gots, turn; rewrite ?flat_map_app; cbn [flat_map]; rewrite ?app_nil_r, ?map_app; try apply H; try reflexivity. now apply same_ans.
Qed.
End Follow.

(** ** What is put on a stream *)
Lemma puts_run m l : match runs_on m (map Put l) with Some m' => m' = m /\ forall i, In i l -> does m (Put i) = Some m | None => exists i, In i l /\ does m (Put i) = None end.
Proof.
  induction l as [|i l IH]; [split; [reflexivity|intros i []]|]. cbn [map runs_on].
  assert (D : does m (Put i) = Some m \/ does m (Put i) = None) by (cbn [does]; destruct (by_nat i (m_ans m)) as [[n|]|]; auto; destruct (belongs m n) as [k|]; auto; destruct (k =? i); auto).
  destruct D as [D|D]; rewrite D; [|exists i; split; [now left|exact D]]. destruct (runs_on m (map Put l)) as [m'|].
  - destruct IH as [-> IH]. split; [reflexivity|]. intros j [<-|I]; auto.
  - destruct IH as (j & I & N). exists j. split; [now right|exact N].
Qed.
Lemma stops_run m l : forallb stops l = true -> runs_on m l = Some m.
Proof. induction l as [|c l IH]; [reflexivity|]. cbn [forallb runs_on]. rewrite andb_true_iff. intros [S Z]. rewrite (stops_free m c S). exact (IH Z). Qed.
Lemma quits_stop w l l' : forallb stops (quits w l l') = true.
Proof. unfold quits. induction (filter _ _); [reflexivity|assumption]. Qed.
Lemma lefts_stop l : forallb stops (map Left l) = true.
Proof. now induction l. Qed.
(** Putting something on stream i is allowed if and only if the answer is
    the gateway's own, or a response to the request of stream i. *)
Definition settled_somehow (t : list event) (u : list note) i := In i (settles t) \/ In (NFail i) u.
Lemma put_ok jobs t u y m i : Reach jobs t y -> Holds m t u -> settled_somehow t u i -> (does m (Put i) = None <-> exists n, mispaired t i n).
Proof.
  intros X H S. cbn [does]. rewrite (ho_ans _ _ _ H). pose proof (proj1 (exec_facts _ _ _ X)) as F.
  assert (N : NoDup (map fst (bases t))) by (rewrite bases_fst; exact (fa_once _ _ F)).
  assert (One : forall n, In (ERelay i n) t -> by_nat i (bases t) = Some (From n)) by (intros n I; apply (by_nat_is (A:=basis) _ _ _ N), bases_in; left; eauto).
  destruct (by_nat i (bases t)) as [[n|]|] eqn:B.
  - unfold by_nat in B. destruct (find _ _) as [[k z]|] eqn:Fd; [|discriminate B]. apply find_some in Fd as [I E]. apply Nat.eqb_eq in E. cbn in E, B. subst k. injection B as ->.
    apply bases_in in I as [(n' & [= <-] & R)|(Q & _)]; [|discriminate Q]. pose proof (fa_true _ _ F _ R) as V. cbn [true_of] in V. destruct V as (q & r & a & V & _). pose proof (got_num _ _ _ X _ _ V) as G.
    split.
    + intros Z. exists n. split; [exact R|]. intros P. apply (belongs_is _ _ _ X _ _ _ _ H G) in P. rewrite P, Nat.eqb_refl in Z. discriminate Z.
    + intros (n' & R' & P). apply One in R'. injection R' as <-. destruct (belongs m n) as [k|] eqn:Bl; [|reflexivity]. destruct (Nat.eqb_spec k i) as [->|]; [|reflexivity]. destruct P. now apply (belongs_is _ _ _ X _ _ _ _ H G).
  - split; [discriminate|]. intros (n & R & _). apply One in R. discriminate R.
  - split; [|intros (n & R & _); apply One in R; discriminate R]. intros Z. exfalso. destruct S as [S|S].
    + rewrite <- bases_fst in S. apply by_nat_in in S. now rewrite B in S.
    + apply own_ends_in, by_nat_in in S. destruct (by_nat i (own_ends u)) as [[n|]|] eqn:O; [|discriminate Z|discriminate S].
      unfold by_nat in O. destruct (find _ _) as [[k z]|] eqn:Fd; [|discriminate O]. apply find_some in Fd as [I _]. cbn in O. injection O as ->. unfold own_ends in I. apply in_flat_map in I as (e & _ & I). destruct e; cbn in I; [destruct I as [I|[]]; discriminate I|destruct I].
Qed.
Lemma nodup_apart {A} (l r : list A) x : NoDup (l ++ r) -> In x l -> In x r -> False.
Proof.
  induction l as [|a l IH]; intros N I J; [destruct I|]. cbn in N. inversion N as [|? ? N1 N2]; subst. destruct I as [->|I]; [apply N1, in_or_app; now right|exact (IH N2 I J)].
Qed.
Lemma put_some m i : does m (Put i) = Some m \/ does m (Put i) = None.
Proof. cbn [does]. destruct (by_nat i (m_ans m)) as [[n|]|]; auto. destruct (belongs m n) as [k|]; auto. destruct (k =? i); auto. Qed.

(** ** The invariant *)
Definition Agrees (jobs : list job) (p : list commit) (t : list event) (u : list note) (y : core) : Prop :=
  match play p with
  | Some m => Holds m t u /\ ~ exists i n, mispaired t i n /\ g_said y i <> []
  | None => exists i n, mispaired t i n /\ g_said y i <> [] end.
Lemma said_in y i : g_said y i <> [] -> In i (said_streams y).
Proof.
  intros N. unfold said_streams. apply nodup_In. unfold g_said in N. destruct (project i _) as [|e z] eqn:P; [now destruct N|]. destruct (project_in _ _ _ _ P) as (e' & I). exact (in_map fst _ _ I).
Qed.
Lemma agrees_more jobs p t u y es ns y' mid : Reach jobs t y -> Reach jobs (t ++ es) y' -> Agrees jobs p t u y ->
  (forall m, Holds m t u -> exists m', runs_on m (map Ev es ++ map Nt ns) = Some m' /\ Holds m' (t ++ es) (u ++ ns)) ->
  (forall i, g_said y i <> [] -> settled_somehow t u i) -> (forall i, In i (settles es) -> ~ In (NFail i) u) ->
  forallb stops mid = true -> (forall i, g_said y i <> [] -> g_said y' i <> []) -> (forall i, g_said y' i <> [] -> settled_somehow (t ++ es) (u ++ ns) i) ->
  Agrees jobs (p ++ map Ev es ++ map Nt ns ++ mid ++ puts y y') (t ++ es) (u ++ ns) y'.
Proof.
  intros X X' A Up S0 Free St Gr So. unfold Agrees, play in *. rewrite runs_app. destruct (runs_on empty_store p) as [m|].
  - destruct A as [H N]. destruct (Up m H) as (m' & R & H'). rewrite (app_assoc (map Ev es)), runs_app, R, runs_app, (stops_run _ _ St). pose proof (puts_run m' (filter (fun i => nilb (g_said y i) && negb (nilb (g_said y' i))) (said_streams y'))) as Q.
    fold (puts y y') in Q. unfold puts in Q. unfold puts. destruct (runs_on m' _) as [m2|].
    + destruct Q as [-> Q]. split; [exact H'|]. intros (i & n & M & S). destruct (g_said y i) as [|e z] eqn:E.
      * assert (I : In i (filter (fun i => nilb (g_said y i) && negb (nilb (g_said y' i))) (said_streams y'))) by (apply filter_In; split; [exact (said_in _ _ S)|]; rewrite E; now apply nilb_no).
        apply Q in I. rewrite (proj2 (put_ok _ _ _ _ _ _ X' H' (So i S))) in I by eauto. discriminate I.
      * (* something was there before: so was the relay, and it was wrong *)
        destruct M as [M P]. assert (R0 : In (ERelay i n) t).
        { apply in_app_or in M as [M|M]; [exact M|exfalso]. assert (Ie : In i (settles es)) by (apply in_flat_map; eexists; split; [exact M|now left]).
          destruct (S0 i) as [Q0|Q0]; [rewrite E; discriminate| |exact (Free i Ie Q0)].
          pose proof (fa_once _ _ (proj1 (exec_facts _ _ _ X'))) as D. unfold settles in D. rewrite flat_map_app in D. exact (nodup_apart _ _ i D Q0 Ie). }
        apply N. exists i, n. split; [split; [exact R0|]|rewrite E; discriminate]. intros P0. apply P. rewrite pairs_app. apply in_or_app. now left.
    + destruct Q as (i & I & Q). apply filter_In in I as [_ I]. apply andb_true_iff in I as [_ I]. apply nilb_no in I. apply (put_ok _ _ _ _ _ _ X' H' (So i I)) in Q as (n & Q). eauto.
  - destruct A as (i & n & [M P] & S). exists i, n. split; [|exact (Gr i S)]. split; [apply in_or_app; now left|]. intros Q. apply P.
    pose proof (fa_true _ _ (proj1 (exec_facts _ _ _ X)) _ M) as (q & r & a & V & _). exact (fwd_pair_back _ _ _ _ _ _ _ X X' (proj1 (got_sent _ _ _ _ _ X V)) Q).
Qed.

(** ** Both systems *)
Lemma said_log y y' : (exists os, w_seen (g_watch y') = w_seen (g_watch y) ++ os) -> forall i, g_said y i <> [] -> g_said y' i <> [].
Proof. intros (os & E) i N. unfold g_said in *. rewrite E, RTCut.half_app, RefH2Duo.project_app. intros Z. apply app_eq_nil in Z as [Z _]. exact (N Z). Qed.
Lemma slot_settled jobs t y i : Reach jobs t y -> (slot (y_g y) i <> None <-> In i (settles t)).
Proof.
  intros X. rewrite (fa_settles _ _ (proj1 (exec_facts _ _ _ X))). split.
  - intros S. unfold slot in S. destruct (find _ _) as [[k a]|] eqn:E; [|now destruct S]. apply find_some in E as [I E]. apply Nat.eqb_eq in E. cbn in E. subst k. exact (in_map fst _ _ I).
  - intros I S. exact (slot_none _ _ S I).
Qed.
Lemma mid_app (a b c d e f : list commit) : a ++ b ++ (c ++ d) ++ e ++ f = a ++ b ++ c ++ d ++ e ++ f.
Proof. now rewrite <- !app_assoc. Qed.
Theorem wire_agrees jobs p t y : Wire jobs p t y -> Agrees jobs p t [] y.
Proof.
  induction 1 as [y S So|p t y m y' es W IH S So].
  - unfold Agrees. cbn [play runs_on]. split; [exact empty_holds|]. intros (i & n & [[] _] & _).
  - pose proof (wire_exec _ _ _ _ W) as X0. pose proof (exec_reach _ _ _ X0) as X. pose proof (exec_reach _ _ _ (X_step _ _ _ _ _ _ X0 S)) as X'.
    assert (S0 : sourced y) by (destruct W; assumption).
    replace (p ++ map Ev es ++ visible y y') with (p ++ map Ev es ++ map Nt [] ++ (quits AtClient (w_seen (c_watch y)) (w_seen (c_watch y')) ++ quits AtGate (w_seen (g_watch y)) (w_seen (g_watch y'))) ++ puts y y') by (unfold visible; cbn [map]; now rewrite <- !app_assoc).
    change (@nil note) with (@nil note ++ []) at 2. apply (agrees_more jobs p t [] y es [] y'); auto.
    + intros m0 H. destruct (follows jobs t es [] y' m0 X' H (fun _ _ I => I) (step_events _ _ _ _ S)) as (m' & R & H'). exists m'. cbn [map app]. rewrite app_nil_r. auto.
    + intros i N. left. apply (slot_settled _ _ _ _ X). exact (S0 i N).
    + rewrite forallb_app, !quits_stop. reflexivity.
    + apply said_log. exact (step_seen _ _ _ _ S).
    + intros i N. left. apply (slot_settled _ _ _ _ X'). exact (So i N).
Qed.

Lemma fails_noted jobs t u x : Run jobs t u x -> forall i, In (NFail i) u <-> failed x i <> None.
Proof.
  induction 1 as [x B|t u x a x' es ns _ IH A]; intros i.
  - unfold begin in B. destruct (start jobs); [|discriminate]. injection B as <-. cbn. split; [intros []|intros N; now destruct N].
  - assert (Same : ns = [] -> x_fail x' = x_fail x -> In (NFail i) (u ++ ns) <-> failed x' i <> None) by (intros -> E; rewrite app_nil_r; unfold failed; rewrite E; exact (IH i)).
    destruct a as [m|j k|j| |j k|j| | | |j st|j k]; cbn [acts] in A.
    1: { destruct (allowed x m); [|discriminate]. destruct (step m _) as [[y' es']|]; [|discriminate]. injection A as <- <- <-. now apply Same. }
    1-6: unfold c_does, g_does in A; repeat match type of A with match ?q with _ => _ end = Some _ => destruct q; try discriminate A end; injection A as <- <- <-; now apply Same.
    + destruct (x_shut x); [discriminate|]. injection A as <- <- <-. now apply Same.
    + destruct (_ && _); [|discriminate]. injection A as <- <- <-. now apply Same.
    + destruct (whole _ j) as [[fs b]|]; [|discriminate]. destruct (answer_of x j); [discriminate|]. destruct (_ && _); [|discriminate]. injection A as <- <- <-.
      unfold failed. cbn [x_fail]. rewrite find_more, in_app_iff. pose proof (IH i) as I0. unfold failed in I0. destruct (find _ (x_fail x)) as [[? ?]|] eqn:E.
      * cbn. split; [discriminate|]. intros _. left. apply I0. discriminate.
      * cbn. destruct (Nat.eqb_spec j i) as [->|N]; cbn; [split; [discriminate|auto]|]. split; [intros [I|[I|[]]]; [now apply I0 in I|congruence]|intros Z; now destruct Z].
    + destruct (answer_of x j); [discriminate|]. destruct (fetched _ k); [|discriminate]. injection A as <- <- <-. rewrite in_app_iff, IH. cbn. split; [intros [I|[I|[]]]; [exact I|discriminate I]|auto].
Qed.
(** What was put on a stream has an answer settled for it. *)
Theorem walk_sourced jobs t u x i : Run jobs t u x -> g_said (x_core x) i <> [] -> settled_somehow t u i.
Proof.
  intros R N. destruct (hd_answer _ _ _ (run_held _ _ _ _ R) i) as [Z|(fs & b & A & _)]; [now destruct N|]. unfold answer_of in A. destruct (slot (y_g (x_core x)) i) as [a|] eqn:S.
  - left. apply (slot_settled _ _ _ _ (run_reach _ _ _ _ R)). congruence.
  - right. apply (fails_noted _ _ _ _ R). congruence.
Qed.
Lemma acts_seen jobs a x x' es ns : acts jobs a x = Some (x', es, ns) -> exists os, w_seen (g_watch (x_core x')) = w_seen (g_watch (x_core x)) ++ os.
Proof.
  intros A. assert (Same : w_seen (g_watch (x_core x')) = w_seen (g_watch (x_core x)) -> exists os, w_seen (g_watch (x_core x')) = w_seen (g_watch (x_core x)) ++ os) by (intros ->; exists []; now rewrite app_nil_r).
  assert (Gd : forall os a b, g_does x os a b = Some (x', es, ns) -> exists os, w_seen (g_watch (x_core x')) = w_seen (g_watch (x_core x)) ++ os).
  { intros os b c G. unfold g_does, noted in G. destruct (takes_ _ _ _); [|discriminate]. injection G as <- _ _. exists os. reflexivity. }
  assert (Cd : forall os a b, c_does x os a b = Some (x', es, ns) -> exists os, w_seen (g_watch (x_core x')) = w_seen (g_watch (x_core x)) ++ os).
  { intros os b c G. unfold c_does in G. destruct (noted _ _ _); [|discriminate]. injection G as <- _ _. now apply Same. }
  destruct a as [m|j k|j| |j k|j| | | |j st|j k]; cbn [acts] in A;
    repeat match type of A with match ?q with _ => _ end = Some _ => let E := fresh "E" in destruct q eqn:E; try discriminate A end; try (exact (Gd _ _ _ A)); try (exact (Cd _ _ _ A)); try (injection A as <- _ _; now apply Same).
  injection A as <- _ _. exact (step_seen _ _ _ _ E0).
Qed.
Lemma acts_events jobs a x x' es ns : acts jobs a x = Some (x', es, ns) ->
  (ns = [] /\ (es = [] \/ (exists e, es = [e] /\ match e with ETake _ _ _ | ESaid _ _ _ => False | _ => True end) \/ exists j a b c d, es = [ETake j a b; ESaid j c d]) /\ forall i, In i (settles es) -> failed x i = None) \/
  (es = [] /\ exists i, ns = [NFail i] /\ answer_of x i = None) \/ (es = [] /\ exists i n, ns = [NDrop i n]).
Proof.
  intros A. destruct a as [m|j k|j| |j k|j| | | |j st|j k]; cbn [acts] in A.
  1: { left. destruct (allowed x m) eqn:U; [|discriminate]. destruct (step m _) as [[y' es']|] eqn:S; [|discriminate]. injection A as <- <- <-. split; [reflexivity|]. split; [exact (step_events _ _ _ _ S)|]. intros i I.
       destruct m; try discriminate U; stepped S; cbn in I; try (now destruct I); destruct I as [<-|[]]; cbn [allowed] in U; now destruct (failed x _). }
  1-8: left; unfold c_does, g_does in A; repeat match type of A with match ?q with _ => _ end = Some _ => destruct q; try discriminate A end; injection A as <- <- <-; split; [reflexivity|]; split; [now left|intros i []].
  - right. left. destruct (whole _ j) as [[fs b]|]; [|discriminate]. destruct (answer_of x j) eqn:E; [discriminate|]. destruct (_ && _); [|discriminate]. injection A as <- <- <-. eauto.
  - right. right. destruct (answer_of x j); [discriminate|]. destruct (fetched _ k); [|discriminate]. injection A as <- <- <-. eauto.
Qed.
Lemma since_same {A} (l : list A) : since l l = [].
Proof. unfold since. apply skipn_all. Qed.
Theorem walk_agrees jobs p s : Walk jobs p s -> Agrees jobs p (k_t s) (k_u s) (x_core (k_x s)).
Proof.
  induction 1 as [s S|p s d s' W IH D].
  - unfold open_desk in S. destruct (begin jobs); [|discriminate]. injection S as <-. unfold Agrees. cbn [play runs_on k_t k_u]. split; [exact empty_holds|]. intros (i & n & [[] _] & _).
  - pose proof (desk_run _ _ (walk_at _ _ _ W)) as R. pose proof (desk_run _ _ (walk_at _ _ _ (Wa_step _ _ _ _ _ W D))) as R'. pose proof (run_reach _ _ _ _ R) as X. pose proof (run_reach _ _ _ _ R') as X'.
    assert (Sr : forall i, g_said (x_core (k_x s)) i <> [] -> settled_somehow (k_t s) (k_u s) i) by (intros i; exact (walk_sourced _ _ _ _ i R)).
    assert (Sr' : forall i, g_said (x_core (k_x s')) i <> [] -> settled_somehow (k_t s') (k_u s') i) by (intros i; exact (walk_sourced _ _ _ _ i R')).
    assert (E : exists mid, forallb stops mid = true /\ news s s' = map Ev (since (k_t s) (k_t s')) ++ map Nt (since (k_u s) (k_u s')) ++ mid ++ puts (x_core (k_x s)) (x_core (k_x s'))).
    { eexists (map Left (since (k_left s) (k_left s')) ++ (if x_end (k_x s') && negb (x_end (k_x s)) then [Shut] else []) ++ quits AtClient _ _ ++ quits AtGate _ _).
      split; [|unfold news, visible; now rewrite <- !app_assoc]. rewrite !forallb_app, !quits_stop, lefts_stop. match goal with |- context [if ?b then [Shut] else _] => now destruct b end. }
    destruct E as (mid & Sm & ->). destruct d as [a|j]; cbn [deed] in D.
    + destruct (minds s a); [|discriminate]. destruct (acts jobs a (k_x s)) as [[[x' es] ns]|] eqn:A; [|discriminate]. injection D as <-. cbn [k_t k_u k_x] in *. rewrite !since_app.
      apply (agrees_more jobs p _ _ _ _ _ _ mid X X' IH); auto; [| |exact (said_log _ _ (acts_seen _ _ _ _ _ _ A))].
      * intros m H. destruct (acts_events _ _ _ _ _ _ A) as [(-> & Sh & Fr)|[(-> & i & -> & An)|(-> & i & n & ->)]].
        -- cbn [map]. rewrite !app_nil_r. apply (follows jobs _ es _ _ m X' H); [|exact Sh]. intros i I J. apply (fails_noted _ _ _ _ R) in J. exact (J (Fr i I)).
        -- cbn [map app runs_on does]. rewrite !app_nil_r. unfold answer_of in An. destruct (slot _ i) as [[? ?]|] eqn:Sl; [discriminate An|].
           assert (N1 : ~ In i (map fst (bases (k_t s)))) by (rewrite bases_fst; intros I; apply (slot_settled _ _ _ _ X) in I; exact (I Sl)).
           assert (N2 : ~ In i (map fst (own_ends (k_u s)))) by (rewrite own_ends_in; intros I; apply (fails_noted _ _ _ _ R) in I; exact (I An)).
           unfold settle_on. rewrite (ho_ans _ _ _ H), (by_nat_out _ _ N1), (by_nat_out _ _ N2). cbn [is_in]. eexists. split; [reflexivity|]. destruct H as [H1 H2 H3 H4 H5]. constructor; cbn [m_sent m_took m_said m_got m_ans]; auto.
           intros k. unfold own_ends in *. rewrite flat_map_app. cbn [flat_map app]. rewrite !by_nat_more, H5. now destruct (by_nat k (bases _)).
        -- cbn [map app runs_on does]. rewrite !app_nil_r. exists m. split; [reflexivity|]. destruct H as [H1 H2 H3 H4 H5]. constructor; auto. intros k. unfold own_ends in *. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. exact (H5 k).
      * intros i I J. destruct (acts_events _ _ _ _ _ _ A) as [(-> & Sh & Fr)|[(-> & _)|(-> & _)]]; [|destruct I|destruct I]. apply (fails_noted _ _ _ _ R) in J. exact (J (Fr i I)).
    + destruct (may_leave s j); [|discriminate]. injection D as <-. cbn [k_t k_u k_x] in *. rewrite !since_same. rewrite <- (app_nil_r (k_t s)), <- (app_nil_r (k_u s)).
      apply (agrees_more jobs p _ _ _ [] [] _ mid X); rewrite ?app_nil_r; auto. intros m H. exists m. auto.
Qed.

(** ** The main theorems *)
Theorem wire_exactly jobs p t y : Wire jobs p t y -> (~ OK p <-> Misdelivered t y).
Proof.
  intros W. pose proof (wire_agrees _ _ _ _ W) as A. rewrite (misdelivered_iff _ _ _ (exec_reach _ _ _ (wire_exec _ _ _ _ W))). unfold Agrees, OK in *. destruct (play p) as [m|].
  - split; [intros N; destruct N; discriminate|]. intros E. destruct (proj2 A E).
  - split; [auto|intros _ N; now apply N].
Qed.
Theorem walk_exactly jobs p s : Walk jobs p s -> (~ OK p <-> Misdelivered (k_t s) (x_core (k_x s))).
Proof.
  intros W. pose proof (walk_agrees _ _ _ W) as A. rewrite (misdelivered_iff _ _ _ (run_reach _ _ _ _ (desk_run _ _ (walk_at _ _ _ W)))). unfold Agrees, OK in *. destruct (play p) as [m|].
  - split; [intros N; destruct N; discriminate|]. intros E. destruct (proj2 A E).
  - split; [auto|intros _ N; now apply N].
Qed.
(** So whether a history went wrong depends on the state it led to, not on
    the order of what happened on the way. *)
Corollary walk_ok_same jobs p q s : Walk jobs p s -> Walk jobs q s -> (OK p <-> OK q).
Proof.
  intros A B. pose proof (walk_exactly _ _ _ A) as [A1 A2]. pose proof (walk_exactly _ _ _ B) as [B1 B2]. split; intros K; [destruct (ok_dec q) as [|N]|destruct (ok_dec p) as [|N]]; try assumption; exfalso; [exact (A2 (B1 N) K)|exact (B2 (A1 N) K)].
Qed.
(** A misdelivery stays, whatever follows; an abort does not undo it. *)
Theorem misdelivery_stays jobs p s s' : Walk jobs p s -> Misdelivered (k_t s) (x_core (k_x s)) -> Deeds jobs s s' -> Misdelivered (k_t s') (x_core (k_x s')).
Proof.
  intros W M D. destruct (walk_on _ _ _ _ W D) as (q & W'). apply (walk_exactly _ _ _ W'). apply never_mended. now apply (walk_exactly _ _ _ W).
Qed.
(** A gateway that settles each stream on its own response never fails. *)
Theorem paired_ok jobs p s : Walk jobs p s -> (forall i n, relays (k_t s) i n -> In (i, n) (fwd_pairs (k_t s))) -> OK p.
Proof.
  intros W P. destruct (ok_dec p) as [K|N]; [exact K|exfalso]. apply (walk_exactly _ _ _ W) in N. apply (misdelivered_iff _ _ _ (run_reach _ _ _ _ (desk_run _ _ (walk_at _ _ _ W)))) in N as (i & n & [R Q] & _). exact (Q (P _ _ R)).
Qed.
