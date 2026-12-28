(** * RS-IV: REF executions as histories of SD-TR's transaction machine (RS32, RS37, RS38)

    The machine and its commits are [TRMach]'s, SD-TR's first round (PR 879
    at e468f383), taken as they are.

    [happened y w x]: the execution of which [y] is the state and [w] the
    record has the commit [x].  Each is told by the programs' own octets,
    or by the record of whose answer an answer is ([w_org]):
    - [EFwd], [ETake], [ESaid], [EGot]: a request sent on, read whole by
      the origin server's program, answered by it, the response read;
    - [ERelay], [EReplace], [NFail], [EOwn]: the final answer to a request
      of the user is the response of that connection; the proxy's own,
      with a response read there; the proxy's own, with none; the proxy's
      own, with no connection opened;
    - [Put]: there is a final answer.  That is earlier than its first octet
      on the wire, so there are more of them here than SD-TR asks for, and
      each is allowed or not as the later one would be.
    A connection of its own for each request: the machine knows octets by
    number, for one connection upstream, so octet [a] of connection [c] has
    the number [at_ c a], and no two octets have the same.  Interim
    responses are no commits: the machine's round leaves them out.

    [Order y w p]: [p] has commits of the execution, none twice, each after
    those that it could not have been without ([cause]).  The order in time
    is meant to be one of these; the steps of the closed system are not
    followed one by one here, so what is proved is for all of them.
    [every_order]: one exists that leaves nothing out.  So an [Order] is
    an abstraction by causes, no refinement event by event.  The commits
    that say that somebody stops are not tied to events at all; they can be
    taken out and the machine says the same ([stops_aside]).

    [followed], [follows_iff]: the machine can do [p] if and only if every
    origin server whose answer is in [p] had read its request whole
    ([heeded]).  [said_needs_take], [relay_needs_take]: it is the machine
    that demands this, not the reading of REF: no history has a response
    passed on without a request taken. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require Cantor.
From FvHttp Require Import RTSys RTAbort TRMach.
From FvHttp Require Import Bytes Spec Response HFServerRead HFSeq HFServerConn HFClientConn HFConn HFProxy.
From FvHttp Require Import RefDesk RefRelay RefRelayJoint RefClosed.
From FvHttp Require RefUser RefCore RefRelayConform.
From FvHttp Require Import RSRelay RSFate RSSeat RSFacts.
Import ListNotations.
Set Default Goal Selector "!".

(** ** What the machine has in store *)
Record Store_of (a : list commit) (m : store) : Prop := {
  so_sent : forall s e i, In ((s, e), i) (m_sent m) <-> exists c, In (Ev (EFwd i c s e)) a;
  so_took : forall j s e, In (j, (s, e)) (m_took m) <-> In (Ev (ETake j s e)) a;
  so_said : forall j s e, In ((s, e), j) (m_said m) <-> In (Ev (ESaid j s e)) a;
  so_got : forall n s e, In (n, (s, e)) (m_got m) <-> In (Ev (EGot n s e)) a;
  so_from : forall i n, In (i, From n) (m_ans m) <-> In (Ev (ERelay i n)) a;
  so_mine : forall i, In (i, Mine) (m_ans m) <-> (exists n, In (Ev (EReplace i n)) a) \/ In (Ev (EOwn i)) a \/ In (Nt (NFail i)) a }.
Lemma play_snoc a x : play (a ++ [x]) = match play a with Some m => does m x | None => None end.
Proof. unfold play. rewrite runs_app. destruct (TRMach.runs_on empty_store a) as [m|]; [cbn [TRMach.runs_on]; now destruct (does m x)|reflexivity]. Qed.
Lemma or_none (P Q : Prop) : ~ Q -> (P \/ Q <-> P). Proof. tauto. Qed.
Theorem store_of a : forall m, play a = Some m -> Store_of a m.
Proof.
  induction a as [|x a IH] using rev_ind; intros m P.
  - injection P as <-. constructor; intros; cbn; firstorder.
  - rewrite play_snoc in P. destruct (play a) as [m0|]; [|discriminate P]. destruct (IH m0 eq_refl) as [A B C D E F].
    assert (Same : m0 = m -> match x with Ev _ | Nt (NFail _) => False | _ => True end -> Store_of (a ++ [x]) m).
    { intros <- T. constructor; intros; rewrite ?A, ?B, ?C, ?D, ?E, ?F; repeat setoid_rewrite in_app_iff; cbn [In];
        (destruct x as [e0|[?|? ?]|?|? ?| |?]; try contradiction; clear; firstorder congruence). }
    destruct x as [[i j s e|j s e|j s e|n s e|i n|i|i n]|[i|i n]|i|w i| |i]; cbn [does] in P; unfold settle_on in P;
      try (apply Same; [congruence|exact I]);
      try (destruct (_ : bool); [|discriminate P]); try (destruct (_ : bool); [discriminate P|]);
      try (injection P as <-; constructor; cbn [m_sent m_took m_said m_got m_ans]; intros; repeat setoid_rewrite in_app_iff; rewrite ?A, ?B, ?C, ?D, ?E, ?F; cbn [In]; clear; firstorder congruence).
    + injection P as <-. constructor; cbn [m_sent m_took m_said m_got m_ans]; intros; repeat setoid_rewrite in_app_iff; rewrite ?A, ?B, ?C, ?D, ?E, ?F; cbn [In]; try (clear; firstorder congruence).
      split; [intros [(c & H)|[[= <- <- <-]|[]]]; eauto|intros (c & [H|[[= <- <- <- <-]|[]]]); eauto].
    + try (destruct (is_in (by_nat i _)); [discriminate P|]). injection P as <-.
      constructor; cbn [m_sent m_took m_said m_got m_ans]; intros; repeat setoid_rewrite in_app_iff; rewrite ?A, ?B, ?C, ?D, ?E, ?F; cbn [In]; try (clear; firstorder congruence).
      split; [intros [[(c & H)|H]|[[= <-]|[]]]; [eauto|tauto|eauto]|intros [(c & [H|[[= <- <-]|[]]])|H]; [eauto|auto|]; clear - H; firstorder congruence].
    + apply Same; [|exact I]. destruct (by_nat i _) as [[n|]|]; [|congruence|discriminate P]. destruct (belongs m0 n) as [k|]; [|discriminate P]. destruct (k =? i); [congruence|discriminate P].
Qed.
Lemma by_nat_in {A} n (l : list (nat * A)) b : by_nat n l = Some b -> In (n, b) l.
Proof. unfold by_nat. destruct (find _ l) as [[n' b']|] eqn:F; [|discriminate]. intros [= <-]. apply find_some in F as [I E]. apply Nat.eqb_eq in E. cbn [fst snd] in *. now subst. Qed.
Lemma by_nat_some {A} n (l : list (nat * A)) b : In (n, b) l -> exists b', by_nat n l = Some b'.
Proof. unfold by_nat. intros I. destruct (find _ l) as [p|] eqn:F; [cbn; eauto|]. pose proof (find_none _ _ F _ I) as X. cbn in X. now rewrite Nat.eqb_refl in X. Qed.
Lemma by_nat_not {A} n (l : list (nat * A)) : (forall b, ~ In (n, b) l) -> is_in (by_nat n l) = false.
Proof. intros N. destruct (by_nat n l) as [b|] eqn:E; [|reflexivity]. destruct (N _ (by_nat_in _ _ _ E)). Qed.
Lemma by_span_in {A} s (l : list (RTSys.span * A)) b : by_span s l = Some b -> In (s, b) l.
Proof. unfold by_span. destruct (find _ l) as [[s' b']|] eqn:F; [|discriminate]. intros [= <-]. apply find_some in F as [I E]. apply eqs_ok in E. cbn [fst snd] in *. now subst. Qed.
Lemma by_span_some {A} s (l : list (RTSys.span * A)) b : In (s, b) l -> exists b', by_span s l = Some b'.
Proof. unfold by_span. intros I. destruct (find _ l) as [p|] eqn:F; [cbn; eauto|]. pose proof (find_none _ _ F _ I) as X. cbn [fst] in X. now rewrite (proj2 (eqs_ok s s) eq_refl) in X. Qed.
Lemma by_span_not {A} s (l : list (RTSys.span * A)) : (forall b, ~ In (s, b) l) -> is_in (by_span s l) = false.
Proof. intros N. destruct (by_span s l) as [b|] eqn:E; [|reflexivity]. destruct (N _ (by_span_in _ _ _ E)). Qed.
Lemma is_some {A} (a : A) : is_in (Some a) = true. Proof. reflexivity. Qed.
Lemma none_there {A} (f : A -> bool) l : (forall a, In a l -> f a = true -> False) -> existsb f l = false.
Proof. intros N. destruct (existsb f l) eqn:E; [|reflexivity]. apply existsb_exists in E as (a & I & F). destruct (N _ I F). Qed.

(** ** The commits of an execution *)
Definition at_ c a := Cantor.to_nat (c, a).
Lemma at_one c a c' a' : at_ c a = at_ c' a' -> c = c' /\ a = a'.
Proof. intros E. apply (f_equal Cantor.of_nat) in E. unfold at_ in E. rewrite !Cantor.cancel_of_to in E. now injection E. Qed.
Definition final_answer w i h r := said_at (w_srv w) i h r /\ interim (rsp_status r) = false /\ forall h' r', h' < h -> said_at (w_srv w) i h' r' -> interim (rsp_status r') = true.
Lemma final_one w i h r h' r' : final_answer w i h r -> final_answer w i h' r' -> h = h' /\ r = r'.
Proof.
  intros (S & F & M) (S' & F' & M'). assert (h = h') as <-.
  { destruct (Nat.lt_trichotomy h h') as [L|[L|L]]; [rewrite (M' _ _ L S) in F; discriminate|exact L|rewrite (M _ _ L S') in F'; discriminate]. }
  destruct S as (g & G & H), S' as (g' & G' & H'). rewrite G in G'. injection G' as <-. rewrite H in H'. injection H' as <-. auto.
Qed.
Inductive happened (y : system) (w : world) : commit -> Prop :=
| H_sent c i k q : nth_error (w_ups w) c = Some (i, k) -> c_sent k = [q] -> happened y w (Ev (EFwd i c (at_ c 0) (at_ c (length (queued k)))))
| H_took c i k h d q z cl : nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) -> read_there h d q -> server_says RefCore.reader EOpen (in_of h) = SRead q z cl ->
    happened y w (Ev (ETake c (at_ c 0) (at_ c (length (in_of h) - length z))))
| H_said c i k h d : nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) -> text_of h d <> [] -> happened y w (Ev (ESaid c (at_ c 0) (at_ c (length (text_of h d)))))
| H_got c i k n r : nth_error (w_ups w) c = Some (i, k) -> In (n, r) (c_got k) -> happened y w (Ev (EGot c (at_ c 0) (at_ c (length (c_all k) - length (c_in k)))))
| H_relay i h r c n : final_answer w i h r -> w_org w i h = Some (c, n) -> happened y w (Ev (ERelay i c))
| H_replace i h r c k p : final_answer w i h r -> w_org w i h = None -> nth_error (w_ups w) c = Some (i, k) -> In p (c_got k) -> happened y w (Ev (EReplace i c))
| H_fail i h r c k : final_answer w i h r -> w_org w i h = None -> nth_error (w_ups w) c = Some (i, k) -> c_got k = [] -> happened y w (Nt (NFail i))
| H_own i h r : final_answer w i h r -> w_org w i h = None -> ~ In i (map fst (w_ups w)) -> happened y w (Ev (EOwn i))
| H_put i h r : final_answer w i h r -> happened y w (TRMach.Put i)
| H_stop x : stops x = true -> happened y w x.
Inductive cause : commit -> commit -> Prop :=
| C_took i c s e s' e' : cause (Ev (EFwd i c s e)) (Ev (ETake c s' e'))
| C_said c s e s' e' : cause (Ev (ETake c s e)) (Ev (ESaid c s' e'))
| C_got c s e s' e' : cause (Ev (ESaid c s e)) (Ev (EGot c s' e'))
| C_relay c s e i : cause (Ev (EGot c s e)) (Ev (ERelay i c))
| C_replace c s e i : cause (Ev (EGot c s e)) (Ev (EReplace i c))
| C_put_relay i c : cause (Ev (ERelay i c)) (TRMach.Put i)
| C_put_replace i c : cause (Ev (EReplace i c)) (TRMach.Put i)
| C_put_own i : cause (Ev (EOwn i)) (TRMach.Put i)
| C_put_fail i : cause (Nt (NFail i)) (TRMach.Put i).
Record Order y w (p : list commit) : Prop := {
  or_true : forall x, In x p -> happened y w x;
  or_once : forall a x b, p = a ++ x :: b -> stops x = false -> ~ In x a;
  or_after : forall a x b z, p = a ++ x :: b -> happened y w z -> cause z x -> In z a }.
Lemma order_front y w a b : Order y w (a ++ b) -> Order y w a.
Proof.
  intros [T O A]. constructor.
  - intros x I. apply T, in_or_app. now left.
  - intros a1 x b1 -> S. apply (O a1 x (b1 ++ b)); [now rewrite <- app_assoc|exact S].
  - intros a1 x b1 z ->. apply (A a1 x (b1 ++ b)). now rewrite <- app_assoc.
Qed.
Lemma order_cause y w p z x : Order y w p -> In x p -> happened y w z -> cause z x -> In z p.
Proof. intros O I H C. apply in_split in I as (a & b & ->). apply in_or_app. left. exact (or_after _ _ _ O a x b z eq_refl H C). Qed.

(** [happened] lets every commit that only says that somebody stops
    ([stops]) into an execution, with no event of the programs to show for
    it.  The machine does not heed them: a history does as well without. *)
Definition acts (p : list commit) := filter (fun x => negb (stops x)) p.
Lemma acts_runs p : forall m, TRMach.runs_on m (acts p) = TRMach.runs_on m p.
Proof.
  induction p as [|x p IH]; intros m; [reflexivity|]. unfold acts in *. cbn [filter TRMach.runs_on]. destruct (stops x) eqn:S; cbn [negb]; [rewrite (stops_free m x S); apply IH|].
  cbn [TRMach.runs_on]. destruct (does m x); [apply IH|reflexivity].
Qed.
Theorem stops_aside p : play (acts p) = play p /\ (OK (acts p) <-> OK p).
Proof. assert (E : play (acts p) = play p) by apply acts_runs. split; [exact E|]. unfold OK. now rewrite E. Qed.

Section Follow.
Variables (u0 : RefUser.user) (y : system) (svs : list (sconn * list sconn)) (w : world).
Hypothesis (Fresh : RefUser.u_conn u0 = cfresh) (Cl : RefClosed.Closed u0 y) (St : RSRelay.stands y svs w).
Local Abbreviation did := (happened y w).

(** Of each kind an exchange has one commit. *)
Lemma sent_fun i i' c c' s e e' : did (Ev (EFwd i c s e)) -> did (Ev (EFwd i' c' s e')) -> i = i' /\ c = c' /\ e = e'.
Proof. intros A B. inversion A; subst; [|discriminate]. inversion B; subst; [|discriminate]. match goal with H : at_ _ _ = at_ _ _ |- _ => apply at_one in H as [<- _] end. repeat split; congruence. Qed.
Lemma took_fun c c' s s' e e' : did (Ev (ETake c s e)) -> did (Ev (ETake c' s' e')) -> c = c' \/ s = s' -> c = c' /\ s = s' /\ e = e'.
Proof.
  intros A B E. inversion A; subst; [|discriminate]. inversion B; subst; [|discriminate].
  assert (c = c') as <- by (destruct E as [E|E]; [exact E|now apply at_one in E]). repeat split; congruence.
Qed.
Lemma said_fun c c' s s' e e' : did (Ev (ESaid c s e)) -> did (Ev (ESaid c' s' e')) -> c = c' \/ s = s' -> c = c' /\ s = s' /\ e = e'.
Proof.
  intros A B E. inversion A; subst; [|discriminate]. inversion B; subst; [|discriminate].
  assert (c = c') as <- by (destruct E as [E|E]; [exact E|now apply at_one in E]). repeat split; congruence.
Qed.
Lemma got_fun c c' s s' e e' : did (Ev (EGot c s e)) -> did (Ev (EGot c' s' e')) -> c = c' \/ s = s' -> c = c' /\ s = s' /\ e = e'.
Proof.
  intros A B E. inversion A; subst; [|discriminate]. inversion B; subst; [|discriminate].
  assert (c = c') as <- by (destruct E as [E|E]; [exact E|now apply at_one in E]). repeat split; congruence.
Qed.
(** Which answer it was, and where it came from. *)
Definition settles_as i x := match x with Ev (ERelay j _) | Ev (EReplace j _) | Ev (EOwn j) | Nt (NFail j) => j = i | _ => False end.
Lemma upstream_one c c' i k k' : nth_error (w_ups w) c = Some (i, k) -> nth_error (w_ups w) c' = Some (i, k') -> c = c' /\ k = k'.
Proof.
  intros N N'. destruct St as (_ & R & _). pose proof (lk_once _ (relays_linked _ (RefRelayConform.rr_world _ _ _ R))) as O.
  assert (c = c') as <-; [|split; congruence]. apply (proj1 (NoDup_nth_error _) O); [rewrite length_map; exact (nth_lt _ _ _ N)|]. now rewrite !nth_error_map, N, N'.
Qed.
Lemma listed c i k : nth_error (w_ups w) c = Some (i, k) -> In i (map fst (w_ups w)).
Proof. intros N. apply nth_error_In in N. exact (in_map fst _ _ N). Qed.
Lemma settled_one i x x' : did x -> did x' -> settles_as i x -> settles_as i x' -> x = x'.
Proof.
  intros A B Sx Sx'. destruct A; try contradiction; try (destruct x; try discriminate; contradiction); cbn in Sx; subst;
    (destruct B; try contradiction; try (match goal with x : commit |- _ => destruct x as [[]|[]| | | |]; try discriminate; contradiction end); cbn in Sx'; subst);
    match goal with F : final_answer _ _ _ _, G : final_answer _ _ _ _ |- _ => destruct (final_one _ _ _ _ _ _ F G) as [<- <-] end; try congruence.
  all: try (match goal with F : nth_error (w_ups w) _ = Some (?i, _), G : nth_error (w_ups w) _ = Some (?i, _) |- _ => destruct (upstream_one _ _ _ _ _ F G) as [<- <-] end).
  all: try reflexivity; try congruence.
  all: try (exfalso; match goal with N : ~ In _ _, G : nth_error _ _ = Some _ |- _ => exact (N (listed _ _ _ G)) end).
  all: try (exfalso; match goal with N : c_got _ = [], I : In _ _ |- _ => rewrite N in I; destruct I end).
Qed.
Lemma put_settled i : did (TRMach.Put i) -> exists x, did x /\ settles_as i x /\ cause x (TRMach.Put i).
Proof.
  intros A. inversion A as [| | | | | | | |i0 h r F|]; subst; [|discriminate]. destruct (w_org w i h) as [[c n]|] eqn:O.
  - exists (Ev (ERelay i c)). split; [eapply H_relay; eassumption|]. split; [reflexivity|constructor].
  - destruct (in_dec Nat.eq_dec i (map fst (w_ups w))) as [I|N].
    + apply in_map_iff in I as ([j k] & E & I). cbn in E. subst j. apply In_nth_error in I as (c & N). destruct (c_got k) as [|p l] eqn:G.
      * exists (Nt (NFail i)). split; [eapply H_fail; eassumption|]. split; [reflexivity|constructor].
      * exists (Ev (EReplace i c)). split; [eapply H_replace; [eassumption..|rewrite G; now left]|]. split; [reflexivity|constructor].
    + exists (Ev (EOwn i)). split; [eapply H_own; eassumption|]. split; [reflexivity|constructor].
Qed.
(** Each thing done has its cause: what is read was written. *)
Lemma got_said c s e : did (Ev (EGot c s e)) -> exists h d, nth_error (y_desks y) c = Some (h, d) /\ text_of h d <> [] /\ did (Ev (ESaid c (at_ c 0) (at_ c (length (text_of h d))))).
Proof.
  intros A. inversion A as [| | |c0 i k n r N I| | | | | |]; subst; [|discriminate]. destruct (read_whole _ _ _ _ _ _ _ _ St N I) as (q & cl & _ & _ & _ & Rs).
  destruct St as (B & _ & _ & Up & Ds). destruct (Up _ _ _ N) as (Ju & _). destruct (conn_ends _ _ _ _ Ju) as (_ & _ & _ & (z & Z)).
  assert (Nc : c_all k <> []) by (intros X; rewrite X in Rs; exact (RSFacts.nothing_read _ _ _ _ _ Rs)).
  unfold server_at in Z. destruct (nth_error svs c) as [[s past]|] eqn:N2.
  - destruct (nth_error (y_desks y) c) as [[h d]|] eqn:D; [|apply nth_error_None in D; rewrite (be_count _ _ B) in D; apply nth_lt in N2; lia]. exists h, d.
    destruct (Ds _ _ _ _ _ D N2) as (_ & _ & _ & Ao). rewrite (nth_error_nth _ _ _ N2) in Z. cbn [fst] in Z. rewrite Ao in Z.
    assert (T : text_of h d <> []) by (unfold text_of; rewrite Z; destruct (c_all k); [congruence|discriminate]). split; [reflexivity|]. split; [exact T|]. eapply H_said; eassumption.
  - exfalso. rewrite nth_overflow in Z by now apply nth_error_None. cbn in Z. symmetry in Z. now apply app_eq_nil in Z as [Z _].
Qed.
Lemma relay_got i c : did (Ev (ERelay i c)) -> exists k p, nth_error (w_ups w) c = Some (i, k) /\ In p (c_got k).
Proof.
  intros A. inversion A as [| | | |i0 h r c0 n (S & _) O| | | | |]; subst; [|discriminate]. destruct St as (_ & R & _). pose proof (lk_replies _ (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) _ _ _ S) as H.
  rewrite O in H. destruct H as (k & q & q' & u & N & _ & _ & G & _). apply nth_error_In in G. eauto.
Qed.
Lemma got_of_conn i c k p : nth_error (w_ups w) c = Some (i, k) -> In p (c_got k) -> exists s e, did (Ev (EGot c s e)).
Proof. intros N I. destruct p. eexists. eexists. eapply H_got; eassumption. Qed.

(** ** The machine follows, as long as the origin answers what it has read *)
Definition heeded (p : list commit) := forall c s e, In (Ev (ESaid c s e)) p -> exists h d q, nth_error (y_desks y) c = Some (h, d) /\ read_there h d q.
Lemma heeded_took c s e p : heeded p -> In (Ev (ESaid c s e)) p -> did (Ev (ESaid c s e)) -> exists s' e', did (Ev (ETake c s' e')).
Proof.
  intros H I A. destruct (H _ _ _ I) as (h & d & q & D & Rd). inversion A; subst; [|discriminate]. pose proof (proj2 Rd) as (z & cl & E). eexists. eexists. eapply H_took; [eassumption|exact D|exact Rd|exact E].
Qed.
Theorem followed p : Order y w p -> heeded p -> OK p.
Proof.
  induction p as [|x a IH] using rev_ind; intros Od Hd; [exact ok_start|].
  assert (K : OK a) by (apply IH; [exact (order_front _ _ _ _ Od)|intros c s e I; apply (Hd c s e), in_or_app; now left]).
  unfold OK in *. rewrite play_snoc. destruct (play a) as [m|] eqn:P; [|congruence]. pose proof (store_of _ _ P) as [A B C D E F]. clear K IH.
  assert (Hx : did x) by (apply (or_true _ _ _ Od), in_or_app; right; now left).
  assert (Ha : forall z, In z a -> did z) by (intros z I; apply (or_true _ _ _ Od), in_or_app; now left).
  assert (Nx : stops x = false -> ~ In x a) by (exact (or_once _ _ _ Od a x [] eq_refl)).
  assert (Bx : forall z, did z -> cause z x -> In z a) by (intros z; exact (or_after _ _ _ Od a x [] z eq_refl)).
  assert (Settled : forall i b, settles_as i x -> stops x = false -> settle_on m i b <> None).
  { intros i b Sx Nq. unfold settle_on. rewrite by_nat_not; [discriminate|]. intros [n|] I.
    - apply E in I. apply (Nx Nq). now rewrite (settled_one i _ _ Hx (Ha _ I) Sx eq_refl).
    - apply F in I. apply (Nx Nq). destruct I as [(n & I)|[I|I]]; now rewrite (settled_one i _ _ Hx (Ha _ I) Sx eq_refl). }
  destruct x as [[i j s e|j s e|j s e|n s e|i n|i|i n]|[i|i n]|i|sd i| |i]; cbn [does]; try discriminate.
  - rewrite by_span_not; [discriminate|]. intros i' I. apply A in I as (c' & I). destruct (sent_fun _ _ _ _ _ _ _ Hx (Ha _ I)) as (<- & <- & _). now apply Nx.
  - pose proof Hx as Hx'. inversion Hx' as [|c i k h d q z cl N Ds Rd Rs| | | | | | | |]; subst; [|discriminate].
    destruct (took_whole _ _ _ _ _ _ _ _ _ St N Ds Rd) as (Sq & Iq & Zq). rewrite (Zq _ _ Rs), Nat.sub_0_r, Iq in *.
    assert (I : In (Ev (EFwd i j (at_ j 0) (at_ j (length (queued k))))) a) by (apply Bx; [eapply H_sent; eassumption|constructor]).
    destruct (by_span_some _ _ _ (proj2 (A _ _ _) (ex_intro (fun c0 => In (Ev (EFwd i c0 _ _)) a) _ I))) as (i' & ->). rewrite is_some. cbn [andb].
    rewrite none_there; [cbn [negb andb]|]. 2:{ intros [j' [s' e']] J X. apply eqs_ok in X. cbn [snd] in X. injection X as -> ->. apply B in J. destruct (took_fun _ _ _ _ _ _ Hx (Ha _ J) (or_intror eq_refl)) as (<- & _). now apply Nx. }
    rewrite by_nat_not; [discriminate|]. intros [s' e'] J. apply B in J. destruct (took_fun _ _ _ _ _ _ Hx (Ha _ J) (or_introl eq_refl)) as (_ & <- & <-). now apply Nx.
  - destruct (heeded_took j s e _ Hd ltac:(apply in_or_app; right; now left) Hx) as (s1 & e1 & T).
    destruct (@by_nat_some RTSys.span _ _ _ (proj2 (B _ _ _) (Bx _ T (C_said _ _ _ _ _)))) as (q & ->). rewrite is_some. cbn [andb].
    rewrite none_there; [cbn [negb andb]|]. 2:{ intros [[s' e'] j'] J X. apply Nat.eqb_eq in X. cbn [snd] in X. subst j'. apply C in J. destruct (said_fun _ _ _ _ _ _ Hx (Ha _ J) (or_introl eq_refl)) as (_ & <- & <-). now apply Nx. }
    rewrite by_span_not; [discriminate|]. intros j' J. apply C in J. destruct (said_fun _ _ _ _ _ _ Hx (Ha _ J) (or_intror eq_refl)) as (<- & _). now apply Nx.
  - destruct (got_said _ _ _ Hx) as (h & d & Ds & _ & Sd). pose proof (Bx _ Sd (C_got _ _ _ _ _)) as I. destruct (Hd n _ _ (in_or_app _ _ _ (or_introl I))) as (h' & d' & q & Ds' & Rd).
    rewrite Ds in Ds'. injection Ds' as <- <-. pose proof Hx as Hx'. inversion Hx' as [| | |c i k n0 r N G| | | | | |]; subst; [|discriminate].
    destruct (same_octets _ _ _ _ _ _ _ _ _ _ _ _ Fresh Cl St N Ds Rd G) as [Zi Al]. rewrite Zi, Al, Nat.sub_0_r in *.
    destruct (by_span_some _ _ _ (proj2 (C _ _ _) I)) as (j & ->). rewrite is_some. cbn [andb].
    rewrite none_there; [cbn [negb andb]|]. 2:{ intros [j' [s' e']] J X. apply eqs_ok in X. cbn [snd] in X. injection X as -> ->. apply D in J. destruct (got_fun _ _ _ _ _ _ Hx (Ha _ J) (or_intror eq_refl)) as (<- & _). now apply Nx. }
    rewrite by_nat_not; [discriminate|]. intros [s' e'] J. apply D in J. destruct (got_fun _ _ _ _ _ _ Hx (Ha _ J) (or_introl eq_refl)) as (_ & <- & <-). now apply Nx.
  - destruct (relay_got _ _ Hx) as (k & p & N & I). destruct (got_of_conn _ _ _ _ N I) as (s & e & G). destruct (@by_nat_some RTSys.span _ _ _ (proj2 (D _ _ _) (Bx _ G (C_relay _ _ _ _)))) as (b & ->). rewrite is_some. now apply Settled.
  - now apply Settled.
  - pose proof Hx as Hx'. inversion Hx' as [| | | | |i0 h r c k p Fa O N I| | | |]; subst; [|discriminate]. destruct (got_of_conn _ _ _ _ N I) as (s & e & G). destruct (@by_nat_some RTSys.span _ _ _ (proj2 (D _ _ _) (Bx _ G (C_replace _ _ _ _)))) as (b & ->). rewrite is_some. now apply Settled.
  - now apply Settled.
  - destruct (put_settled _ Hx) as (z & Hz & Sz & Cz). pose proof (Bx _ Hz Cz) as Iz.
    assert (S : exists b, In (i, b) (m_ans m)).
    { destruct z as [[| | | |i1 n| i1|i1 n]|[i1|]| | | |]; try contradiction; cbn in Sz; subst i1; [exists (From n); now apply E|exists Mine; apply F; auto|exists Mine; apply F; eauto|exists Mine; apply F; auto]. }
    destruct S as (b0 & S). destruct (by_nat_some _ _ _ S) as (b & Eb). rewrite Eb. destruct b as [n|]; [|discriminate].
    apply by_nat_in, E in Eb. pose proof (order_front _ _ _ _ Od) as Oa. destruct (relay_got _ _ (Ha _ Eb)) as (k & p & N & I). destruct (got_of_conn _ _ _ _ N I) as (s & e & G).
    pose proof (order_cause _ _ _ _ _ Oa Eb G (C_relay _ _ _ _)) as Ig. destruct (got_said _ _ _ G) as (h & d & Ds & _ & Sd). pose proof (order_cause _ _ _ _ _ Oa Ig Sd (C_got _ _ _ _ _)) as Is.
    destruct (Hd n _ _ (in_or_app _ _ _ (or_introl Is))) as (h' & d' & q & Ds' & Rd). rewrite Ds in Ds'. injection Ds' as <- <-. pose proof (proj2 Rd) as (z0 & cl & Rs). pose proof (H_took _ _ _ _ _ _ _ _ _ _ N Ds Rd Rs) as Tk.
    pose proof (order_cause _ _ _ _ _ Oa Is Tk (C_said _ _ _ _ _)) as It. unfold belongs.
    destruct (@by_nat_some RTSys.span _ _ _ (proj2 (D _ _ _) Ig)) as ([s1 e1] & E1). rewrite E1. apply by_nat_in, D in E1.
    assert (X1 : s1 = at_ n 0 /\ e1 = at_ n (length (text_of h d))).
    { pose proof (Ha _ E1) as G1. inversion G1 as [| | |c i1 k1 n1 r1 N1 G2| | | | | |]; subst; [|discriminate]. destruct (same_octets _ _ _ _ _ _ _ _ _ _ _ _ Fresh Cl St N1 Ds Rd G2) as [Zi Al]. now rewrite Zi, Al, Nat.sub_0_r. }
    destruct X1 as [-> ->]. destruct (by_span_some _ _ _ (proj2 (C _ _ _) Is)) as (j & E2). rewrite E2. apply by_span_in, C in E2. destruct (said_fun _ _ _ _ _ _ Sd (Ha _ E2) (or_intror eq_refl)) as (<- & _).
    destruct (@by_nat_some RTSys.span _ _ _ (proj2 (B _ _ _) It)) as ([s2 e2] & E3). rewrite E3. apply by_nat_in, B in E3. destruct (took_fun _ _ _ _ _ _ Tk (Ha _ E3) (or_introl eq_refl)) as (_ & <- & <-).
    destruct (took_whole _ _ _ _ _ _ _ _ _ St N Ds Rd) as (Sq & Iq & Zq). rewrite (Zq _ _ Rs), Nat.sub_0_r, Iq in *. pose proof (H_sent y w _ _ _ _ N Sq) as Fw. pose proof (order_cause _ _ _ _ _ Oa It Fw (C_took _ _ _ _ _ _)) as If.
    destruct (by_span_some _ _ _ (proj2 (A _ _ _) (ex_intro (fun c0 => In (Ev (EFwd i c0 _ _)) a) _ If))) as (i' & E4). rewrite E4. apply by_span_in, A in E4 as (c' & E4). destruct (sent_fun _ _ _ _ _ _ _ Fw (Ha _ E4)) as (<- & _). rewrite Nat.eqb_refl. discriminate.
Qed.
End Follow.

(** ** What the machine demands of the origin *)
Lemma step_at p x : OK p -> In x p -> exists a m, Store_of a m /\ does m x <> None /\ incl a p.
Proof.
  intros K I. apply in_split in I as (a & b & ->). assert (K1 : OK (a ++ [x])) by (apply (ok_before _ b); now rewrite <- app_assoc). unfold OK in K1. rewrite play_snoc in K1.
  destruct (play a) as [m|] eqn:P; [|now destruct K1]. exists a, m. split; [exact (store_of _ _ P)|]. split; [exact K1|]. intros z I. apply in_or_app. now left.
Qed.
(** An answer that the origin gives is an answer to a request that it has
    taken, *)
Theorem said_needs_take p j s e : OK p -> In (Ev (ESaid j s e)) p -> exists s' e', In (Ev (ETake j s' e')) p.
Proof.
  intros K I. destruct (step_at _ _ K I) as (a & m & S & D & Inc). cbn [does] in D. destruct (by_nat j (m_took m)) as [[s' e']|] eqn:E; [|now destruct D].
  apply by_nat_in, (so_took _ _ S) in E. exists s', e'. exact (Inc _ E).
Qed.
(** and so is each response that the gateway passes on. *)
Theorem relay_needs_take p i n : OK p -> In (Ev (ERelay i n)) p -> exists j s e, In (Ev (ETake j s e)) p.
Proof.
  intros K I. destruct (step_at _ _ K I) as (a & m & S & D & Inc). cbn [does] in D. destruct (by_nat n (m_got m)) as [[s e]|] eqn:E; [|now destruct D].
  apply by_nat_in, (so_got _ _ S) in E. apply Inc in E. destruct (step_at _ _ K E) as (a1 & m1 & S1 & D1 & Inc1). cbn [does] in D1. destruct (by_span (s, e) (m_said m1)) as [j|] eqn:E1; [|now destruct D1].
  apply by_span_in, (so_said _ _ S1) in E1. apply Inc1 in E1. destruct (said_needs_take _ _ _ _ K E1) as (s' & e' & T). eauto.
Qed.
Theorem follows_iff u0 y svs w p : RefUser.u_conn u0 = cfresh -> RefClosed.Closed u0 y -> RSRelay.stands y svs w -> Order y w p -> (OK p <-> heeded y p).
Proof.
  intros U C S O. split; [|exact (followed _ _ _ _ U C S _ O)]. intros K c s e I. destruct (said_needs_take _ _ _ _ K I) as (s' & e' & T).
  pose proof (or_true _ _ _ O _ T) as A. inversion A; subst; [|discriminate]. eauto.
Qed.

(** ** There is such an order, and it leaves nothing out *)
Lemma collect (P : nat -> commit -> Prop) N : (forall c x, P c x -> c < N) -> (forall c x x', P c x -> P c x' -> x = x') -> (forall c c' x, P c x -> P c' x -> c = c') -> (forall c, c < N -> (exists x, P c x) \/ ~ exists x, P c x) ->
  exists l, (forall x, In x l <-> exists c, P c x) /\ NoDup l.
Proof.
  intros B F G D. assert (H : forall M, M <= N -> exists l, (forall x, In x l <-> exists c, c < M /\ P c x) /\ NoDup l).
  { induction M as [|M IH]; intros L; [exists []; split; [intros x; split; [intros []|intros (c & X & _); lia]|constructor]|]. destruct (IH ltac:(lia)) as (l & A & Nd). destruct (D M ltac:(lia)) as [(x & X)|X].
    - exists (x :: l). split.
      + intros z. cbn [In]. rewrite A. split; [intros [<-|(c & Lc & Z)]; [exists M|exists c]; split; auto; lia|intros (c & Lc & Z)]. destruct (Nat.eq_dec c M) as [->|]; [left; exact (F _ _ _ X Z)|right; exists c; split; [lia|exact Z]].
      + constructor; [|exact Nd]. intros I. apply A in I as (c & Lc & Z). rewrite (G _ _ _ X Z) in Lc. lia.
    - exists l. split; [|exact Nd]. intros z. rewrite A. split; intros (c & Lc & Z); exists c; (split; [|exact Z]); [lia|]. destruct (Nat.eq_dec c M) as [->|]; [destruct X; eauto|lia]. }
  destruct (H N (le_n _)) as (l & A & Nd). exists l. split; [|exact Nd]. intros x. rewrite A. split; [intros (c & _ & Z); eauto|intros (c & Z); exists c; split; [exact (B _ _ Z)|exact Z]].
Qed.
Lemma order_snoc y w a x : Order y w a -> happened y w x -> (stops x = false -> ~ In x a) -> (forall z, happened y w z -> cause z x -> In z a) -> Order y w (a ++ [x]).
Proof.
  intros [T O A] H N C.
  assert (Sp : forall a1 x1 b, a ++ [x] = a1 ++ x1 :: b -> (a1 = a /\ x1 = x) \/ exists b', a = a1 ++ x1 :: b').
  { intros a1 x1 b E. destruct b as [|z b _] using rev_ind; [apply app_inj_tail in E as [<- <-]; auto|]. right. exists b. rewrite app_comm_cons, app_assoc in E. now apply app_inj_tail in E as [E _]. }
  constructor.
  - intros z I. apply in_app_or in I as [I|[<-|[]]]; auto.
  - intros a1 x1 b E S. destruct (Sp _ _ _ E) as [[-> ->]|(b' & E')]; [auto|exact (O _ _ _ E' S)].
  - intros a1 x1 b z E Hz Cz. destruct (Sp _ _ _ E) as [[-> ->]|(b' & E')]; [auto|exact (A _ _ _ _ E' Hz Cz)].
Qed.
Lemma order_more y w a l : Order y w a -> NoDup l -> (forall x, In x l -> happened y w x /\ ~ In x a /\ forall z, happened y w z -> cause z x -> In z a) -> Order y w (a ++ l).
Proof.
  intros O. induction l as [|x l IH] using rev_ind; intros N H; [now rewrite app_nil_r|]. apply NoDup_remove in N as [N Nx]. rewrite app_nil_r in N, Nx. rewrite app_assoc.
  destruct (H x ltac:(apply in_or_app; right; now left)) as (Hx & Na & C). apply order_snoc; [apply IH; [exact N|intros z I; apply H, in_or_app; now left]|exact Hx| |].
  - intros _ I. apply in_app_or in I as [I|I]; auto.
  - intros z Hz Cz. apply in_or_app. left. exact (C _ Hz Cz).
Qed.
Lemma cause_acts z x : cause z x -> stops z = false.
Proof. now destruct 1. Qed.
Lemma final_first w i r h : said_at (w_srv w) i h r -> interim (rsp_status r) = false -> exists h' r', final_answer w i h' r'.
Proof.
  revert r. induction h as [h IH] using lt_wf_ind. intros r S F. destruct S as (g & G & H).
  destruct (existsb (fun r => negb (interim (rsp_status r))) (firstn h g)) eqn:E.
  - apply existsb_exists in E as (r1 & I & F1). apply negb_true_iff in F1. apply In_nth_error in I as (h1 & H1). assert (L : h1 < h) by (apply nth_lt in H1; rewrite length_firstn in H1; lia).
    apply (IH h1 L r1); [|exact F1]. exists g. split; [exact G|]. rewrite <- (firstn_skipn h g), nth_error_app1 by exact (nth_lt _ _ _ H1). exact H1.
  - exists h, r. split; [exists g; auto|]. split; [exact F|]. intros h' r' L (g' & G' & H'). rewrite G in G'. injection G' as <-. destruct (interim (rsp_status r')) eqn:X; [reflexivity|]. exfalso.
    assert (Y : existsb (fun r => negb (interim (rsp_status r))) (firstn h g) = true); [|congruence]. apply existsb_exists. exists r'. split; [|now rewrite X].
    apply (nth_error_In _ h'). rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) L). exact H'.
Qed.
Lemma final_dec w i : (exists h r, final_answer w i h r) \/ ~ exists h r, final_answer w i h r.
Proof.
  destruct (nth_error (vgroups (w_srv w)) i) as [g|] eqn:G; [|right; intros (h & r & (g & G' & _) & _); congruence].
  destruct (existsb (fun r => negb (interim (rsp_status r))) g) eqn:E.
  - left. apply existsb_exists in E as (r & I & F). apply In_nth_error in I as (h & H). apply negb_true_iff in F. eapply final_first; [|exact F]. exists g. eauto.
  - right. intros (h & r & (g' & G' & H) & F & _). rewrite G in G'. injection G' as <-. apply not_true_iff_false in E. apply E, existsb_exists. exists r. split; [exact (nth_error_In _ _ H)|now rewrite F].
Qed.
Theorem every_order u0 y svs w : RefUser.u_conn u0 = cfresh -> RefClosed.Closed u0 y -> RSRelay.stands y svs w ->
  exists p, Order y w p /\ forall x, happened y w x -> stops x = false -> In x p.
Proof.
  intros U C St. pose (N := length (w_ups w) + length (vgroups (w_srv w))).
  assert (Up : forall c i k, nth_error (w_ups w) c = Some (i, k) -> c < N) by (intros c i k E; apply nth_lt in E; unfold N; lia).
  assert (Fa : forall i h r, final_answer w i h r -> i < N) by (intros i h r ((g & G & _) & _); apply nth_lt in G; unfold N; lia).
  destruct (collect (fun c x => happened y w x /\ exists i s e, x = Ev (EFwd i c s e)) N) as (l0 & A0 & N0).
  { intros c x (H & i & s & e & ->). inversion H; subst; [eauto|discriminate]. }
  { intros c x x' (H & i & s & e & ->) (H' & i' & s' & e' & ->). inversion H; subst; [|discriminate]. inversion H'; subst; [|discriminate]. congruence. }
  { intros c c' x (_ & i & s & e & ->) (_ & i' & s' & e' & [=]). congruence. }
  { intros c _. destruct (nth_error (w_ups w) c) as [[i k]|] eqn:E; [|right; intros (x & H & i & s & e & ->); inversion H; subst; [congruence|discriminate]].
    destruct (one_sent _ _ _ _ _ _ St E) as [Z|(q & Q)]; [right; intros (x & H & i' & s & e & ->); inversion H; subst; [congruence|discriminate]|]. left. eexists. split; [eapply H_sent; eassumption|eauto]. }
  destruct (collect (fun c x => happened y w x /\ exists s e, x = Ev (ETake c s e)) N) as (l1 & A1 & N1).
  { intros c x (H & s & e & ->). inversion H; subst; [eauto|discriminate]. }
  { intros c x x' (H & s & e & ->) (H' & s' & e' & ->). now destruct (took_fun _ _ _ _ _ _ _ _ H H' (or_introl eq_refl)) as (_ & <- & <-). }
  { intros c c' x (_ & s & e & ->) (_ & s' & e' & [=]). congruence. }
  { intros c _. destruct (nth_error (w_ups w) c) as [[i k]|] eqn:E; [|right; intros (x & H & s & e & ->); inversion H; subst; [congruence|discriminate]].
    destruct (nth_error (y_desks y) c) as [[h d]|] eqn:D; [|right; intros (x & H & s & e & ->); inversion H; subst; [congruence|discriminate]].
    destruct (spoken_dec h d) as [Sp|Sp]; [|right; intros (x & H & s & e & ->); inversion H; subst; [|discriminate]; match goal with X : nth_error (y_desks y) c = _, R : read_there _ _ _ |- _ => rewrite D in X; injection X as <- <-; exact (Sp (proj1 R)) end].
    destruct (server_says RefCore.reader EOpen (in_of h)) as [q z cl|?| |] eqn:Rs; [left|right..]; try (intros (x & H & s & e & ->); inversion H; subst; [|discriminate]; congruence).
    eexists. split; [eapply H_took; [exact E|exact D|split; [exact Sp|eauto]|exact Rs]|eauto]. }
  destruct (collect (fun c x => happened y w x /\ exists s e, x = Ev (ESaid c s e)) N) as (l2 & A2 & N2).
  { intros c x (H & s & e & ->). inversion H; subst; [eauto|discriminate]. }
  { intros c x x' (H & s & e & ->) (H' & s' & e' & ->). now destruct (said_fun _ _ _ _ _ _ _ _ H H' (or_introl eq_refl)) as (_ & <- & <-). }
  { intros c c' x (_ & s & e & ->) (_ & s' & e' & [=]). congruence. }
  { intros c _. destruct (nth_error (w_ups w) c) as [[i k]|] eqn:E; [|right; intros (x & H & s & e & ->); inversion H; subst; [congruence|discriminate]].
    destruct (nth_error (y_desks y) c) as [[h d]|] eqn:D; [|right; intros (x & H & s & e & ->); inversion H; subst; [congruence|discriminate]].
    destruct (text_of h d) as [|b t] eqn:T; [right; intros (x & H & s & e & ->); inversion H; subst; [congruence|discriminate]|left].
    eexists. split; [eapply H_said; [exact E|exact D|congruence]|eauto]. }
  destruct (collect (fun c x => happened y w x /\ exists s e, x = Ev (EGot c s e)) N) as (l3 & A3 & N3).
  { intros c x (H & s & e & ->). inversion H; subst; [eauto|discriminate]. }
  { intros c x x' (H & s & e & ->) (H' & s' & e' & ->). now destruct (got_fun _ _ _ _ _ _ _ _ H H' (or_introl eq_refl)) as (_ & <- & <-). }
  { intros c c' x (_ & s & e & ->) (_ & s' & e' & [=]). congruence. }
  { intros c _. destruct (nth_error (w_ups w) c) as [[i k]|] eqn:E; [|right; intros (x & H & s & e & ->); inversion H; subst; [congruence|discriminate]].
    destruct (c_got k) as [|[n r] t] eqn:G; [right; intros (x & H & s & e & ->); inversion H as [| | |c0 i0 k0 n0 r0 E0 I0| | | | | |]; subst; [|discriminate]; rewrite E in E0; injection E0 as <- <-; rewrite G in I0; destruct I0|left].
    eexists. split; [eapply (H_got y w c i k n r); [exact E|rewrite G; now left]|eauto]. }
  assert (Se : forall i, (exists x, happened y w x /\ settles_as i x) \/ ~ exists h r, final_answer w i h r).
  { intros i. destruct (final_dec w i) as [(h & r & F)|F]; [left|now right]. destruct (put_settled _ _ _ (H_put y w _ _ _ F)) as (x & H & S & _). eauto. }
  assert (Sf : forall i x, happened y w x -> settles_as i x -> exists h r, final_answer w i h r).
  { intros i x H S. destruct H; try contradiction; cbn in S; subst; eauto. match goal with H : stops ?x = true |- _ => destruct x as [[]|[]| | | |]; try discriminate; contradiction end. }
  destruct (collect (fun i x => happened y w x /\ settles_as i x) N) as (l4 & A4 & N4).
  { intros i x (H & S). destruct (Sf _ _ H S) as (h & r & F). eauto. }
  { intros i x x' (H & S) (H' & S'). exact (settled_one _ _ _ St _ _ _ H H' S S'). }
  { intros i i' x (_ & S) (_ & S'). destruct x as [[]|[]| | | |]; try contradiction; cbn in S, S'; congruence. }
  { intros i _. destruct (Se i) as [X|X]; [now left|right]. intros (x & H & S). exact (X (Sf _ _ H S)). }
  destruct (collect (fun i x => happened y w x /\ x = TRMach.Put i) N) as (l5 & A5 & N5).
  { intros i x (H & ->). inversion H; subst; [eauto|discriminate]. }
  { intros i x x' (_ & ->) (_ & ->). reflexivity. }
  { intros i i' x (_ & ->) (_ & [=]). congruence. }
  { intros i _. destruct (final_dec w i) as [(h & r & F)|F]; [left; eexists; split; [eapply H_put; exact F|reflexivity]|right; intros (x & H & ->); inversion H; subst; [eauto|discriminate]]. }
  assert (O : Order y w []) by (constructor; [intros x []|intros [|]; discriminate|intros [|]; discriminate]).
  exists (((((([] ++ l0) ++ l1) ++ l2) ++ l3) ++ l4) ++ l5).
  Local Ltac no_other := intros I; repeat (apply in_app_or in I as [I|I]); [destruct I|..].
  assert (K0 : Order y w ([] ++ l0)).
  { apply order_more; [exact O|exact N0|]. intros x I. apply A0 in I as (c & H & i & s & e & ->). split; [exact H|]. split; [intros []|]. intros z _ Z. inversion Z. }
  assert (K1 : Order y w (([] ++ l0) ++ l1)).
  { apply order_more; [exact K0|exact N1|]. intros x I. apply A1 in I as (c & H & s & e & ->). split; [exact H|]. split; [intros J; apply A0 in J as (c' & _ & ? & ? & ? & J); discriminate J|].
    intros z Hz Z. inversion Z; subst. apply A0. eauto 6. }
  assert (K2 : Order y w ((([] ++ l0) ++ l1) ++ l2)).
  { apply order_more; [exact K1|exact N2|]. intros x I. apply A2 in I as (c & H & s & e & ->). split; [exact H|]. split; [intros J; apply in_app_or in J as [J|J]; [apply A0 in J as (c' & _ & ? & ? & ? & J)|apply A1 in J as (c' & _ & ? & ? & J)]; discriminate J|].
    intros z Hz Z. inversion Z; subst. apply in_or_app. right. apply A1. eauto 6. }
  assert (K3 : Order y w (((([] ++ l0) ++ l1) ++ l2) ++ l3)).
  { apply order_more; [exact K2|exact N3|]. intros x I. apply A3 in I as (c & H & s & e & ->). split; [exact H|].
    split; [intros J; repeat (apply in_app_or in J as [J|J]); [destruct J|apply A0 in J as (c' & _ & ? & ? & ? & J)|apply A1 in J as (c' & _ & ? & ? & J)|apply A2 in J as (c' & _ & ? & ? & J)]; discriminate J|].
    intros z Hz Z. inversion Z; subst. apply in_or_app. right. apply A2. eauto 6. }
  assert (K4 : Order y w ((((([] ++ l0) ++ l1) ++ l2) ++ l3) ++ l4)).
  { apply order_more; [exact K3|exact N4|]. intros x I. apply A4 in I as (i & H & S). split; [exact H|].
    split; [intros J; repeat (apply in_app_or in J as [J|J]); [destruct J|apply A0 in J as (c' & _ & ? & ? & ? & ->)|apply A1 in J as (c' & _ & ? & ? & ->)|apply A2 in J as (c' & _ & ? & ? & ->)|apply A3 in J as (c' & _ & ? & ? & ->)]; exact S|].
    intros z Hz Z. destruct Z; try contradiction; apply in_or_app; right; apply A3; eauto 6. }
  split.
  - apply order_more; [exact K4|exact N5|]. intros x I. apply A5 in I as (i & H & ->). split; [exact H|].
    split; [intros J; repeat (apply in_app_or in J as [J|J]); [destruct J|apply A0 in J as (c' & _ & ? & ? & ? & J)|apply A1 in J as (c' & _ & ? & ? & J)|apply A2 in J as (c' & _ & ? & ? & J)|apply A3 in J as (c' & _ & ? & ? & J)|apply A4 in J as (c' & _ & J)]; [discriminate J..|exact J]|].
    intros z Hz Z. apply in_or_app. right. apply A4. exists i. split; [exact Hz|]. inversion Z; subst; reflexivity.
  - intros x H S. repeat rewrite in_app_iff. destruct x as [[i j s e|j s e|j s e|n s e|i n|i|i n]|[i|i n]|i|sd i| |i]; try discriminate S.
    + do 5 left. right. apply A0. eauto 6.
    + do 4 left. right. apply A1. eauto 6.
    + do 3 left. right. apply A2. eauto 6.
    + do 2 left. right. apply A3. eauto 6.
    + left. right. apply A4. exists i. split; [exact H|reflexivity].
    + left. right. apply A4. exists i. split; [exact H|reflexivity].
    + left. right. apply A4. exists i. split; [exact H|reflexivity].
    + left. right. apply A4. exists i. split; [exact H|reflexivity].
    + right. apply A5. eauto.
Qed.
