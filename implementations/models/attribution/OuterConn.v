(** * DELTA-O72-A (file OuterConn): the connection of a client that may send
      anything, in the terms of SD 2.1 and SD 2.2

    What SD has of a client's connection of HTTP/1.1 ([TRLinks.engine1],
    [FSJoin.side22]) is read off a run of HF, and there the client sends
    nothing but requests of the strict grammar.  Here nothing is asked of what
    is sent.  A connection is the list of what was seen on it, octet by octet
    ([oev]), and from that list alone its [TRRelay.side] is read.  No
    definition of SD is changed.

    - [CSend]: an octet goes out.  While all that the client has sent is of
      the grammar, the octet carries the client's own mark: a message ends
      there, or not.  From the first octet on for which that is not so there
      is none, and none is made up: [mine] is what there is;
    - [PTake]: the proxy takes an octet into the request that it reads, and
      says if the request ends there.  The requests have their numbers and
      their places from here;
    - [PMake]: the proxy writes an octet of a response, made for the request
      that begins at that place, or for none;
    - [CCome], [CUse]: an octet comes to the client, and what the client did
      with it.  It used it for its message that begins at some place of its
      line; or used it and does not say for what; or threw it away;
    - [Stop]: an end writes no more.  What it has not ended by then is over
      with that, or cut off.

    What is read off ([oside]):
    - the request line has what the client put there as far as [mine] goes.
      Where a client never spoke the grammar there is no [Put] on it, so no
      desync of a message on that line either ([request_silent]): it is not
      judged.  The rest is what it is with the marks or without
      ([unmark_side]).  It is not said that the client meant what the proxy read;
    - a request is asked where the proxy has found one to begin.  That is the
      rule for what an input denotes, and no claim of the client's;
    - an octet is used for request [n] if the client used it for its message
      that begins just where the proxy has found request [n] to begin.  Else
      it is not known for which ([Unsure]): that is no desync, and it is not
      safe;
    - [oside_desync]: what can be wrong with such a connection is that the
      request line is out of step, or the line of the responses, or that an
      octet was used for a request that it was not made for;
    - [in_step]: a client that cuts the responses as the proxy made them, each
      for the request that it was made for, is in step, whatever it sent;
    - [oside_exact]: the claims contradict each other exactly where there is a
      desync.  No end has to have read all, and none has to agree with the
      other.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TRDesync TRBreach TRUnits TRSpots TRRelay TRLink.
From DMAttr Require Import LineCuts.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Whole := TRCommon.Whole.

Inductive use_for := ForAsk (a : nat) | Unsaid | Dropped.
Inductive oev :=
| CSend (m : option bool)
| PTake (b : bool)
| PMake (q : option nat) (b : bool) (x : fate)
| CCome
| CUse (k : use_for) (b : bool) (x : fate)
| Stop (l : bool) (ok : bool).

(** ** What is read from the list *)
Definition marks (t : list oev) : list (option bool) := flat_map (fun e => match e with CSend m => [m] | _ => [] end) t.
Definition taken (t : list oev) : list bool := flat_map (fun e => match e with PTake b => [b] | _ => [] end) t.
Definition made (t : list oev) : list (option nat * bool * fate) := flat_map (fun e => match e with PMake q b x => [(q, b, x)] | _ => [] end) t.
Definition comes (t : list oev) : nat := len (filter (fun e => match e with CCome => true | _ => false end) t).
Definition used (t : list oev) : list (use_for * bool * fate) := flat_map (fun e => match e with CUse k b x => [(k, b, x)] | _ => [] end) t.
Definition stops (l : bool) (t : list oev) : list bool := flat_map (fun e => match e with Stop l' ok => if Bool.eqb l l' then [ok] else [] | _ => [] end) t.
Fixpoint own (l : list (option bool)) : list bool := match l with Some b :: l => b :: own l | _ => [] end.
Definition mine (t : list oev) : list bool := own (marks t).
(** All that it sent is of the grammar so far. *)
Definition Spoken (t : list oev) : Prop := len (mine t) = len (marks t).
Definition cuts {A B} (l : list (A * bool * B)) : list bool := map (fun x => snd (fst x)) l.

Lemma marks_app a b : marks (a ++ b) = marks a ++ marks b. Proof. apply flat_map_app. Qed.
Lemma taken_app a b : taken (a ++ b) = taken a ++ taken b. Proof. apply flat_map_app. Qed.
Lemma made_app a b : made (a ++ b) = made a ++ made b. Proof. apply flat_map_app. Qed.
Lemma used_app a b : used (a ++ b) = used a ++ used b. Proof. apply flat_map_app. Qed.
Lemma stops_app l a b : stops l (a ++ b) = stops l a ++ stops l b. Proof. apply flat_map_app. Qed.
Lemma comes_app a b : comes (a ++ b) = comes a + comes b. Proof. unfold comes. now rewrite filter_app, length_app. Qed.
Lemma cuts_app {A B} (a b : list (A * bool * B)) : cuts (a ++ b) = cuts a ++ cuts b. Proof. apply map_app. Qed.
Lemma own_len l : len (own l) <= len l. Proof. induction l as [|[b|] l IH]; cbn; lia. Qed.
Lemma own_app a b : exists z, own (a ++ b) = own a ++ z.
Proof. induction a as [|[x|] a (z & IH)]; [now exists (own b)|exists z; cbn; now rewrite IH|now exists []]. Qed.
Lemma mine_app a b : exists z, mine (a ++ b) = mine a ++ z. Proof. unfold mine. rewrite marks_app. apply own_app. Qed.

(** ** The runs *)
(** A place where the proxy has found a request to begin, and its number. *)
Definition asks (t : list oev) (a : nat) : Prop := opens (taken t) a /\ a < len (taken t).
Definition number (t : list oev) (a : nat) : nat := trues (firstn a (taken t)).
Definition may (t : list oev) (e : oev) : Prop := match e with
  | CSend _ => stops true t = []
  | PTake _ => len (taken t) < len (marks t)
  | PMake q _ _ => stops false t = [] /\ match q with Some a => asks t a | None => True end
  | CCome => comes t < len (made t)
  | CUse _ _ _ => len (used t) < comes t
  | Stop l _ => stops l t = [] end.
Inductive orun : list oev -> Prop :=
| OR_here : orun []
| OR_next t e : orun t -> may t e -> orun (t ++ [e]).
Lemma orun_front t t' : orun (t ++ t') -> orun t.
Proof. induction t' as [|e t' IH] using rev_ind; intros R; [now rewrite app_nil_r in R|]. rewrite app_assoc in R. apply IH. inversion R as [E|t0 e0 R0 M E]; [destruct (t ++ t'); discriminate E|]. now apply app_inj_tail in E as [-> _]. Qed.
Lemma orun_last t e : orun (t ++ [e]) -> orun t /\ may t e.
Proof. intros R. inversion R as [E|t0 e0 R0 M E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. auto. Qed.
Lemma asks_more t t' a : asks t a -> asks (t ++ t') a /\ number (t ++ t') a = number t a.
Proof. intros [O L]. unfold asks, number. rewrite taken_app. split; [split; [now apply opens_more|rewrite length_app; lia]|]. rewrite firstn_app. replace (a - len (taken t)) with 0 by lia. cbn. now rewrite app_nil_r. Qed.
Lemma asks_dec t a : asks t a \/ ~ asks t a.
Proof. unfold asks. destruct (opens_dec (taken t) a), (Nat.lt_ge_cases a (len (taken t))); [now left|right; lia|right; tauto|right; tauto]. Qed.
Record Counts (t : list oev) : Prop := mkCounts {
  co_take : len (taken t) <= len (marks t); co_come : comes t <= len (made t); co_use : len (used t) <= comes t;
  co_made : forall p a b x, nth_error (made t) p = Some (Some a, b, x) -> asks t a }.
Lemma counts t : orun t -> Counts t.
Proof.
  induction 1 as [|t e R [A B C D] M]; [split; cbn; try lia; intros [|p] ? ? ? E; discriminate E|].
  assert (D' : forall p a b x, nth_error (made t) p = Some (Some a, b, x) -> asks (t ++ [e]) a) by (intros; eapply asks_more, D; eauto).
  split; rewrite ?taken_app, ?marks_app, ?comes_app, ?used_app, ?made_app, ?length_app.
  1-3: destruct e; cbn in *; lia.
  intros p a b x N. destruct (Nat.lt_ge_cases p (len (made t))) as [L|L]; [rewrite nth_error_app1 in N by exact L; eauto|]. rewrite nth_error_app2 in N by exact L.
  destruct e; cbn in N; try (destruct (p - _); discriminate N). destruct (p - _) as [|k]; [|destruct k; discriminate N]. injection N as -> -> ->. apply asks_more, M.
Qed.
(** Who has stopped writes no more, and says it once. *)
Lemma quiet t t' : orun (t ++ t') -> (stops true t <> [] -> marks t' = []) /\ (stops false t <> [] -> made t' = []) /\ forall l, stops l t <> [] -> stops l t' = [].
Proof.
  induction t' as [|e t' IH] using rev_ind; intros R; [auto|]. rewrite app_assoc in R. apply orun_last in R as [R M]. destruct (IH R) as (A & B & C). rewrite marks_app, made_app.
  assert (K : forall l, stops l (t ++ t') = [] -> stops l t = []) by (intros l E; rewrite stops_app in E; now apply app_eq_nil in E). split; [|split].
  - intros S. rewrite (A S). destruct e; try reflexivity. destruct (S (K _ M)).
  - intros S. rewrite (B S). destruct e; try reflexivity. destruct (S (K _ (proj1 M))).
  - intros l S. rewrite stops_app, (C _ S). destruct e as [| | | | |l' ok]; try reflexivity. cbn. destruct (Bool.eqb_spec l l') as [<-|]; [destruct (S (K _ M))|reflexivity].
Qed.

(** ** One line *)
(** [q]: how the writer stopped, if it has. *)
Inductive Puts (w : list bool) (q : option bool) : nat -> nat -> extent -> Prop :=
| P_out a z : block w a z -> Puts w q a z Open_
| P_over a z : block w a (S z) -> nth_error w z = Some true -> Puts w q a (S z) Over
| P_last a z : block w a (S z) -> nth_error w z = Some false -> S z = len w -> q = Some true -> Puts w q a (S z) Over
| P_cut a z : block w a (S z) -> nth_error w z = Some false -> S z = len w -> q = Some false -> Puts w q a (S z) Cut.
Inductive Gots (r : list bool) (kept : nat -> Prop) : nat -> nat -> bool -> Prop :=
| G_some a z : block r a z -> kept a -> Gots r kept a z false
| G_all a z : block r a (S z) -> nth_error r z = Some true -> kept a -> Gots r kept a (S z) true.
Lemma puts_block w q a z e : Puts w q a z e -> block w a z. Proof. intros []; assumption. Qed.
Lemma gots_block r k a z v : Gots r k a z v -> block r a z /\ k a. Proof. intros []; auto. Qed.
Lemma puts_more w w' q q' a z e : (q <> None -> w' = [] /\ q' = q) -> Puts w q a z e -> Puts (w ++ w') q' a z e.
Proof.
  intros Q H. destruct H as [a z B|a z B N|a z B N L E|a z B N L E]; [apply P_out; now apply block_more|apply P_over; [now apply block_more|now apply nth_app]| |];
    (destruct (Q ltac:(congruence)) as [-> ->]; rewrite app_nil_r); [now apply P_last|now apply P_cut].
Qed.
Lemma gots_more r r' (k k' : nat -> Prop) a z v : (forall m, k m -> k' m) -> Gots r k a z v -> Gots (r ++ r') k' a z v.
Proof. intros K H. destruct H as [a z B N|a z B N M]; [apply G_some; [now apply block_more|auto]|apply G_all; [now apply block_more|now apply nth_app|auto]]. Qed.
(** An end does not contradict itself. *)
Lemma block_whole l a z k a' z' : block l a (S k) -> nth_error l k = Some true -> block l a' z' -> a = a' -> z = S k -> z' <= z.
Proof. intros B N B' <- ->. destruct (Nat.le_gt_cases z' (S k)) as [L|L]; [exact L|exfalso]. pose proof (bl_some _ _ _ B). rewrite (bl_one _ _ _ B' k) in N by lia. discriminate N. Qed.
Lemma puts_self w q a z e a' z' e' : Puts w q a z e -> Puts w q a' z' e' -> Nat.max a a' < Nat.min z z' -> a = a' /\ (e = Over -> z' <= z /\ e' <> Cut).
Proof.
  intros H H' M. pose proof (puts_block _ _ _ _ _ H) as B. pose proof (puts_block _ _ _ _ _ H') as B'. assert (E : a = a') by exact (block_one _ _ _ _ _ B B' M). split; [exact E|]. intros ->.
  assert (L : z' <= z). { inversion H as [|a0 k B0 N|a0 k B0 N Q _|]; subst; [exact (block_whole _ _ _ k _ _ B N B' eq_refl eq_refl)|pose proof (bl_in _ _ _ B'); lia]. }
  split; [exact L|]. intros ->. inversion H' as [| | |a1 k1 B1 N1 Q1 E1]; subst. inversion H as [|a0 k B0 N|a0 k B0 N Q E0|]; subst; [|congruence]. pose proof (bl_in _ _ _ B). assert (k = k1) by lia. congruence.
Qed.
Lemma gots_self r k a z v a' z' v' : Gots r k a z v -> Gots r k a' z' v' -> Nat.max a a' < Nat.min z z' -> a = a' /\ (v = true -> z' <= z).
Proof.
  intros H H' M. destruct (gots_block _ _ _ _ _ H) as [B _], (gots_block _ _ _ _ _ H') as [B' _]. assert (E : a = a') by exact (block_one _ _ _ _ _ B B' M). split; [exact E|]. intros ->. inversion H; subst. eapply block_whole; eauto.
Qed.

(** ** The side *)
Section Read.
Variable t : list oev.
Definition wrote (l : bool) : list bool := if l then mine t else cuts (made t).
Definition read (l : bool) : list bool := if l then taken t else cuts (used t).
(** A client that stopped within the grammar has stopped there; where it
    left the grammar nothing is said of its last message. *)
Definition ended (l : bool) : option bool := match stops l t with [] => None | ok :: _ => if l then if len (mine t) =? len (marks t) then Some ok else None else Some ok end.
Definition kept (l : bool) (a : nat) : Prop := if l then True else exists k b x, nth_error (used t) a = Some (k, b, x) /\ k <> Dropped.
(** How an end goes on after the message that begins there. *)
Definition fate_w (a : nat) : option fate := option_map snd (nth_error (made t) a).
Definition fate_r (a : nat) : option fate := option_map snd (nth_error (used t) a).
Definition lasts (x : option fate) : bool := match x with Some Goes_on => false | _ => true end.
Definition leaves (x : fate) : bool := match x with Leaves => true | _ => false end.
Definition puts (l : bool) := Puts (wrote l) (ended l).
Definition gots (l : bool) := Gots (read l) (kept l).

Inductive ODeeds : deed bool -> Prop :=
| OD_put l a z e : puts l a z e -> ODeeds (Put l a z e)
| OD_got l a z v : gots l a z v -> ODeeds (Got l a z v)
| OD_ask a : asks t a -> ODeeds (Asked (true, a) (number t a))
| OD_w a z e x : puts false a z e -> fate_w a = Some x -> ODeeds (Then_ false (false, a) x)
| OD_r a z v x : gots false a z v -> fate_r a = Some x -> ODeeds (Then_ true (false, a) x).
Definition last_w (l : bool) (a : nat) : bool := if l then true else lasts (fate_w a).
Definition last_r (l : bool) (a : nat) : bool := if l then true else lasts (fate_r a).
Inductive OFacts : @fact nat bool -> Prop :=
| OF_put l a z e : puts l a z e -> OFacts (Says (Claim None l a z (ext_of e) (last_w l a)))
| OF_got l a z v : gots l a z v -> OFacts (Says (Claim None l a z (if v then Whole else Part) (last_r l a)))
| OF_who a : asks t a -> OFacts (Says (Claim (Some (number t a)) true a (S a) Part true))
| OF_w a z e x : puts false a z e -> fate_w a = Some x -> x <> Goes_on -> OFacts (Exits (false, a) (leaves x))
| OF_r a z v x : gots false a z v -> fate_r a = Some x -> x <> Goes_on -> OFacts (Exits (false, a) (leaves x)).
Definition takes_for (_ : unit) (p n : nat) : Prop := exists a b x, nth_error (used t) p = Some (ForAsk a, b, x) /\ asks t a /\ number t a = n.
Definition made_for (_ : unit) (p : nat) (q : bool * nat) : Prop := fst q = true /\ exists b x, nth_error (made t) p = Some (Some (snd q), b, x).
Definition made_none (_ : unit) (p : nat) : Prop := exists b x, nth_error (made t) p = Some (None, b, x).
Definition oside : side bool unit := Side _ _ OFacts ODeeds takes_for made_for made_none (fun _ _ _ => False) (fun _ _ => False).
(** Octets that were used, and it is not known for which request. *)
Definition Unsure : Prop := exists p k b x, nth_error (used t) p = Some (k, b, x) /\ (k = Unsaid \/ exists a, k = ForAsk a /\ ~ asks t a).

Lemma asks_got a : asks t a -> gots true a (S a) false.
Proof. intros [O L]. apply G_some; [|exact I]. constructor; [exact O|lia|exact L|intros; lia]. Qed.
Lemma fate_made a z e : puts false a z e -> exists x, fate_w a = Some x.
Proof. intros H. apply puts_block in H as [_ L I _]. cbn in I. unfold cuts in I. rewrite length_map in I. destruct (nth_in (made t) a ltac:(lia)) as [x N]. exists (snd x). unfold fate_w. now rewrite N. Qed.
Lemma fate_used a z v : gots false a z v -> exists x, fate_r a = Some x.
Proof. intros H. apply gots_block in H as [_ (k & b & x & N & _)]. exists x. unfold fate_r. now rewrite N. Qed.
Lemma got_low l a z v : gots l a z v -> gots l a (S a) false.
Proof. intros H. apply gots_block in H as [[O L I _] K]. apply G_some; [|exact K]. constructor; [exact O|lia|lia|intros; lia]. Qed.
Lemma puts_wide l a z e : puts l a z e -> a < z. Proof. intros H. apply puts_block in H. apply H. Qed.
Lemma gots_wide l a z v : gots l a z v -> a < z. Proof. intros H. apply gots_block in H as [H _]. apply H. Qed.

(** *** What is wrong, and nothing else *)
Lemma only_these : Desync ODeeds <-> D_message ODeeds \/ D_state ODeeds.
Proof.
  split; [|intros [D|D]; [now left|now right; right; right]]. intros [D|[D|[D|D]]]; [now left| | |now right]; exfalso.
  - destruct D as (l & a & z & e & p & q & n & n' & _ & _ & M & _). inversion M.
  - destruct D as [m q n n' M _ _ _|l a z e p n _ _ M _|m r q q' q0 M _ _ _|m r q q' M _ _|m r q M _]; inversion M.
Qed.
(** A claim of either end about a line: whose it is. *)
Lemma says_of c : OFacts (Says c) -> (exists e, puts (c_line c) (c_from c) (c_to c) e /\ c_ext c = ext_of e /\ c_last c = last_w (c_line c) (c_from c) /\ c_who c = None) \/
  (exists v, gots (c_line c) (c_from c) (c_to c) v /\ c_ext c = (if v then Whole else Part) /\ c_last c = last_r (c_line c) (c_from c) /\ forall n, c_who c = Some n -> c_line c = true /\ n = number t (c_from c)).
Proof.
  intros H. inversion H as [l a z e P|l a z v G|a A| |]; subst; cbn.
  - left. exists e. auto.
  - right. exists v. repeat split; auto; discriminate.
  - right. exists false. split; [now apply asks_got|]. split; [reflexivity|]. split; [reflexivity|]. intros n [= <-]. auto.
Qed.
Lemma across_no : ~ D_message ODeeds -> forall l a z e a' z' v, puts l a z e -> gots l a' z' v -> Nat.max a a' < Nat.min z z' -> a = a' /\ (e = Over -> z' <= z) /\ (v = true -> z <= z' /\ e <> Cut).
Proof.
  intros N l a z e a' z' v P G M. pose proof (OD_put _ _ _ _ P) as P'. pose proof (OD_got _ _ _ _ G) as G'.
  assert (E : a = a') by (destruct (Nat.lt_trichotomy a a') as [L|[L|L]]; [|exact L|]; exfalso; apply N; [refine (DM_inside _ _ _ _ _ _ _ _ P' G' _); lia|refine (DM_across _ _ _ _ _ _ _ _ P' G' _ _); lia]). subst a'.
  split; [reflexivity|]. split.
  - intros ->. destruct (Nat.le_gt_cases z' z) as [L|L]; [exact L|]. exfalso. apply N. refine (DM_long _ _ _ _ _ _ P' G' _). lia.
  - intros ->. split; [destruct (Nat.le_gt_cases z z') as [L|L]; [exact L|]; exfalso; apply N; exact (DM_short _ _ _ _ _ _ P' G' L)|]. intros ->. apply N. refine (DM_cut _ _ _ _ _ P' G' _). lia.
Qed.
Lemma state_no : ~ D_state ODeeds -> forall a z e z' v, puts false a z e -> gots false a z' v -> fate_w a = fate_r a.
Proof.
  intros N a z e z' v P G. destruct (fate_made _ _ _ P) as (x & X), (fate_used _ _ _ G) as (y & Y). rewrite X, Y. f_equal. assert (D : x = y \/ x <> y) by (destruct x, y; (now left) || (right; discriminate)). destruct D as [D|D]; [exact D|]. exfalso. apply N.
  exists (false, a), x, y. split; [exact (OD_w _ _ _ _ P X)|]. split; [exact (OD_r _ _ _ _ G Y)|exact D].
Qed.
Theorem oside_exact : Core OFacts <-> ~ Desync ODeeds.
Proof.
  rewrite only_these. split.
  - intros C [D|D].
    + assert (K : forall l a z e a' z' v, ODeeds (Put l a z e) -> ODeeds (Got l a' z' v) -> Nat.max a a' < Nat.min z z' -> a = a' /\ (e = Over -> z' <= z) /\ (v = true -> z <= z' /\ e <> Cut)).
      { intros l a z e a' z' v P G M. inversion P as [? ? ? ? P'| | | |]; subst. inversion G as [|? ? ? ? G'| | |]; subst. destruct (k_line _ C _ _ (OF_put _ _ _ _ P') (OF_got _ _ _ _ G') (conj eq_refl M)) as (_ & E & _ & W & W'). unfold Within in W, W'. cbn in *. split; [exact E|]. split.
        - intros ->. exact (proj1 (W eq_refl)).
        - intros ->. destruct (W' eq_refl) as [Lz Nb]. split; [exact Lz|]. intros ->. now apply Nb. }
      assert (Wp : forall l a z e, ODeeds (Put l a z e) -> a < z) by (intros l a z e P; inversion P; subst; eapply puts_wide; eauto). assert (Wg : forall l a z v, ODeeds (Got l a z v) -> a < z) by (intros l a z v G; inversion G; subst; eapply gots_wide; eauto).
      destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; pose proof (Wp _ _ _ _ P); pose proof (Wg _ _ _ _ G); destruct (K _ _ _ _ _ _ _ P G ltac:(lia)) as (E & U & V); try lia.
      destruct (V eq_refl) as [_ X]. now apply X.
    + destruct D as (m & x & y & P & G & Ne). inversion P as [| | |a z e x0 P' X|]; subst. inversion G as [| | | |a0 z' v y0 G' Y]; subst.
      pose proof (puts_wide _ _ _ _ P'). pose proof (gots_wide _ _ _ _ G'). assert (Mx : Nat.max a a < Nat.min z z') by lia. destruct (k_line _ C _ _ (OF_put _ _ _ _ P') (OF_got _ _ _ _ G') (conj eq_refl Mx)) as (_ & _ & L & _). cbn in L. rewrite X, Y in L.
      destruct x, y; try discriminate L; try (now apply Ne); pose proof (k_out _ C _ _ _ (OF_w _ _ _ _ P' X ltac:(discriminate)) (OF_r _ _ _ _ G' Y ltac:(discriminate))) as Q; discriminate Q.
  - intros N. assert (Nm : ~ D_message ODeeds) by tauto. assert (Ns : ~ D_state ODeeds) by tauto. clear N.
    assert (Lw : forall l a z e z' v, puts l a z e -> gots l a z' v -> last_w l a = last_r l a) by (intros [] a z e z' v P G; [reflexivity|cbn; now rewrite (state_no Ns _ _ _ _ _ P G)]).
    constructor.
    + intros c d Hc Hd [Li M]. apply says_of in Hc. apply says_of in Hd. destruct c as [w l a z e b], d as [w' l' a' z' e' b']. cbn [c_line c_from c_to c_ext c_last c_who] in *. subst l'. unfold Agree, Within. cbn [c_line c_from c_to c_ext c_last c_who].
      destruct Hc as [(x & P & -> & -> & ->)|(v & G & -> & -> & W)], Hd as [(x' & P' & -> & -> & ->)|(v' & G' & -> & -> & W')].
      * destruct (puts_self _ _ _ _ _ _ _ _ P P' M) as [<- U]. destruct (puts_self _ _ _ _ _ _ _ _ P' P ltac:(lia)) as [_ U']. split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|]. split; intros Q; [destruct x|destruct x']; try discriminate Q; [destruct (U eq_refl) as [X Y]|destruct (U' eq_refl) as [X Y]]; (split; [exact X|]); [destruct x'|destruct x]; cbn; congruence.
      * destruct (across_no Nm _ _ _ _ _ _ _ P G' M) as (<- & U & V). split; [discriminate|]. split; [reflexivity|]. split; [exact (Lw _ _ _ _ _ _ P G')|]. split.
        -- intros Q. destruct x; try discriminate Q. split; [auto|destruct v'; discriminate].
        -- intros Q. destruct v'; [|discriminate Q]. destruct (V eq_refl) as [X Y]. split; [exact X|destruct x; cbn; congruence].
      * destruct (across_no Nm _ _ _ _ _ _ _ P' G ltac:(lia)) as (<- & U & V). split; [discriminate|]. split; [reflexivity|]. split; [symmetry; exact (Lw _ _ _ _ _ _ P' G)|]. split.
        -- intros Q. destruct v; [|discriminate Q]. destruct (V eq_refl) as [X Y]. split; [exact X|destruct x'; cbn; congruence].
        -- intros Q. destruct x'; try discriminate Q. split; [auto|destruct v; discriminate].
      * destruct (gots_self _ _ _ _ _ _ _ _ G G' M) as [<- U]. destruct (gots_self _ _ _ _ _ _ _ _ G' G ltac:(lia)) as [_ U']. split; [|split; [reflexivity|split; [reflexivity|]]].
        -- intros n n' X Y. destruct (W _ X) as [_ ->], (W' _ Y) as [_ ->]. reflexivity.
        -- split; intros Q; [destruct v|destruct v']; try discriminate Q; (split; [auto|]); [destruct v'|destruct v]; discriminate.
    + intros m q c d x y H. inversion H.
    + intros m q r H. inversion H.
    + intros m c H. inversion H.
    + intros m b b' H H'. assert (X : forall m b, OFacts (Exits m b) -> exists a x, m = (false, a) /\ b = leaves x /\ ((exists z e, puts false a z e) /\ fate_w a = Some x \/ (exists z v, gots false a z v) /\ fate_r a = Some x)) by (intros m0 b0 Q; inversion Q; subst; do 2 eexists; repeat split; eauto 6).
      destruct (X _ _ H) as (a & x & -> & -> & C), (X _ _ H') as (a' & x' & [= <-] & -> & C'). f_equal. destruct C as [((z & e & P) & F)|((z & v & G) & F)], C' as [((z' & e' & P') & F')|((z' & v' & G') & F')]; try congruence.
      * rewrite (state_no Ns _ _ _ _ _ P G') in F. congruence.
      * rewrite (state_no Ns _ _ _ _ _ P' G) in F'. congruence.
Qed.
Lemma asked_is q j : ODeeds (Asked q j) <-> exists a, q = (true, a) /\ asks t a /\ number t a = j.
Proof. split; [intros H; inversion H; subst; eauto|intros (a & -> & A & <-); now constructor]. Qed.
Lemma number_one a b : asks t a -> asks t b -> number t a = number t b -> a = b.
Proof.
  assert (G : forall a b, opens (taken t) b -> a < b -> b < len (taken t) -> number t a < number t b).
  { intros x y O L Ly. destruct y as [|m]; [lia|]. cbn in O. unfold number. rewrite (count_next _ _ _ O). assert (F : firstn m (taken t) = firstn x (taken t) ++ skipn x (firstn m (taken t))) by (rewrite <- (firstn_skipn x (firstn m (taken t))) at 1; now rewrite firstn_firstn, Nat.min_l by lia). rewrite F, trues_app. lia. }
  intros [O L] [O' L'] E. destruct (Nat.lt_trichotomy a b) as [Q|[Q|Q]]; [|exact Q|]; exfalso; [pose proof (G _ _ O' Q L')|pose proof (G _ _ O Q L)]; lia.
Qed.
Hypothesis R : orun t.
Theorem oside_fair : Fair oside.
Proof.
  pose proof (counts _ R) as [_ Cc Cu Cm]. constructor; cbn [oside s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f H. destruct H; exact I.
  - intros d H. destruct H; exact I.
  - exact oside_exact.
  - intros x p [l a] (E & b & y & N). cbn in E, N. subst l. pose proof (Cm _ _ _ _ N) as A. exists (number t a). split; [now constructor|]. split; [intros n H; now inversion H|]. split.
    + eexists. split; [exact (OF_who _ A)|]. repeat split. unfold Some_unit. cbn. lia.
    + intros c n H E Q. inversion H; subst; try discriminate Q. injection E as ->. injection Q as <-. reflexivity.
  - intros l p n n' [].
  - intros _ x p n n' (a & b & y & N & _ & E) (a' & b' & y' & N' & _ & E'). left. congruence.
  - intros _ x p n (a & b & y & N & _). apply nth_low in N. destruct (nth_in (made t) p ltac:(lia)) as [[[[q|] b'] y'] N']; [left; exists (true, q); split; [reflexivity|]; cbn; eauto|right; do 2 eexists; exact N'].
  - intros x p [l a] [l' a'] (E & b & y & N) (E' & b' & y' & N'). cbn in *. congruence.
  - intros x p [l a] (E & b & y & N) (b' & y' & N'). cbn in *. congruence.
  - intros q q' j A A'. apply asked_is in A as (a & -> & A & E), A' as (a' & -> & A' & E'). f_equal. apply number_one; congruence.
  - intros q i j A A'. apply asked_is in A as (a & -> & A & E), A' as (a' & [= <-] & A' & E'). congruence.
  - intros q j c A H E _. apply asked_is in A as (a & -> & _). destruct c as [w l a0 z e b]. cbn in E. injection E as -> ->. inversion H; subst; reflexivity.
Qed.

(** *** What is wrong, kind by kind *)
(** What was done on one of the lines. *)
Definition On (l : bool) (d : deed bool) : Prop := match d with Put l' _ _ _ | Got l' _ _ _ => l' = l /\ ODeeds d | _ => False end.
Definition Request_off : Prop := D_message (On true).
Definition Response_off : Prop := D_message (On false) \/ D_state ODeeds.
(** An octet that was used for request [n] was made for another, or for
    none. *)
Definition Misused : Prop := exists p n, takes_for tt p n /\ (made_none tt p \/ exists a, made_for tt p (true, a) /\ asks t a /\ number t a <> n).
Lemma message_lines : D_message ODeeds <-> Request_off \/ D_message (On false).
Proof.
  unfold Request_off. split.
  - intros D. assert (X : exists l, D_message (On l)); [|destruct X as ([] & X); auto]. destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; exists l.
    + exact (DM_inside _ _ _ _ _ _ _ _ (conj eq_refl P) (conj eq_refl G) M).
    + exact (DM_across _ _ _ _ _ _ _ _ (conj eq_refl P) (conj eq_refl G) M1 M2).
    + exact (DM_short _ _ _ _ _ _ (conj eq_refl P) (conj eq_refl G) M).
    + exact (DM_long _ _ _ _ _ _ (conj eq_refl P) (conj eq_refl G) M).
    + exact (DM_cut _ _ _ _ _ (conj eq_refl P) (conj eq_refl G) M).
  - intros [D|D]; destruct D as [l a z e a' z' v [_ P] [_ G] M|l a z e a' z' v [_ P] [_ G] M1 M2|l a z e z' [_ P] [_ G] M|l a z z' v [_ P] [_ G] M|l a z z' [_ P] [_ G] M];
      first [exact (DM_inside _ _ _ _ _ _ _ _ P G M)|exact (DM_across _ _ _ _ _ _ _ _ P G M1 M2)|exact (DM_short _ _ _ _ _ _ P G M)|exact (DM_long _ _ _ _ _ _ P G M)|exact (DM_cut _ _ _ _ _ P G M)].
Qed.
Lemma strays_are : Stray_on oside <-> Misused.
Proof.
  split.
  - intros (x & p & n & T & [N|(q & j & F & A & Ne)]); [exists p, n; auto|]. exists p, n. split; [exact T|]. right. apply asked_is in A as (a & -> & A & <-). exists a. auto.
  - intros (p & n & T & [N|(a & F & A & Ne)]); exists tt, p, n; (split; [exact T|]); [now left|right]. exists (true, a), (number t a). split; [exact F|]. split; [now constructor|exact Ne].
Qed.
Theorem oside_desync : Desync_on oside <-> Request_off \/ Response_off \/ Misused.
Proof.
  rewrite (side_desync _ oside_fair). unfold Acts_of. rewrite (acts_desync _ _ _ _ (f_plain _ oside_fair)). fold (Stray_on oside). rewrite strays_are. cbn [oside s_deeds]. rewrite only_these, message_lines. unfold Response_off.
  assert (Q : ~ Loose_on oside) by (intros (l & p & n & [] & _)). tauto.
Qed.
(** A client that never spoke the grammar: there is nothing of its own on
    the request line, and that line is not judged. *)
Theorem request_silent : mine t = [] -> (forall a z e, ~ ODeeds (Put true a z e)) /\ ~ Request_off.
Proof.
  intros E. assert (N : forall a z e, ~ ODeeds (Put true a z e)).
  { intros a z e H. inversion H as [? ? ? ? P| | | |]; subst. apply puts_block in P as [_ L I _]. cbn in I. rewrite E in I. cbn in I. lia. }
  split; [exact N|]. intros D. destruct D as [l a z e a' z' v [-> P] _ _|l a z e a' z' v [-> P] _ _ _|l a z e z' [-> P] _ _|l a z z' v [-> P] _ _|l a z z' [-> P] _ _]; exact (N _ _ _ P).
Qed.
(** A client that cuts the responses as the proxy made them, and holds each
    for the answer to the request that it was made for, is in step, whatever
    it has sent and whatever it meant. *)
Definition In_step : Prop := forall p k b x, nth_error (used t) p = Some (k, b, x) -> exists q x', nth_error (made t) p = Some (q, b, x') /\ (k = Dropped \/ exists a, k = ForAsk a /\ q = Some a /\ x = x').
Lemma step_block : In_step -> forall a z v, gots false a z v -> puts false a z (if v then Over else Open_).
Proof.
  intros S. assert (Nx : forall m b, nth_error (cuts (used t)) m = Some b -> nth_error (cuts (made t)) m = Some b).
  { intros m b. unfold cuts. rewrite !nth_error_map. destruct (nth_error (used t) m) as [[[k b'] x]|] eqn:E; [|discriminate]. intros [= <-]. destruct (S _ _ _ _ E) as (q & x' & -> & _). reflexivity. }
  assert (Bl : forall a z, block (cuts (used t)) a z -> block (cuts (made t)) a z).
  { intros a z [O A I N]. constructor; [destruct a; [exact O|exact (Nx _ _ O)]|exact A| |intros m L1 L2; apply Nx; auto]. destruct z as [|z]; [lia|]. destruct (nth_in (cuts (used t)) z I) as [b B]. apply Nx in B. apply nth_low in B. lia. }
  intros a z v G. inversion G as [a0 z0 B _|a0 z0 B E _]; subst; [apply P_out|apply P_over]; auto.
Qed.
Theorem in_step : In_step -> ~ Response_off /\ ~ Misused /\ ~ Unsure.
Proof.
  intros S. pose proof (step_block S) as B. split; [|split].
  - assert (K : forall l a z e a' z' v, On false (Put l a z e) -> On false (Got l a' z' v) -> a < z /\ a' < z' /\ (Nat.max a a' < Nat.min z z' -> a = a' /\ (e = Over -> z' <= z) /\ (v = true -> z <= z' /\ e <> Cut))).
    { intros l a z e a' z' v [-> P] [_ G]. inversion P as [? ? ? ? P'| | | |]; subst. inversion G as [|? ? ? ? G'| | |]; subst. split; [exact (puts_wide _ _ _ _ P')|]. split; [exact (gots_wide _ _ _ _ G')|]. intros M. pose proof (B _ _ _ G') as P2.
      destruct (puts_self _ _ _ _ _ _ _ _ P' P2 M) as [E U]. destruct (puts_self _ _ _ _ _ _ _ _ P2 P' ltac:(lia)) as [_ U']. split; [exact E|]. split; [intros Q; exact (proj1 (U Q))|]. intros ->. exact (U' eq_refl). }
    intros [D|(m & x & y & P & G & Ne)].
    + destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; destruct (K _ _ _ _ _ _ _ P G) as (W & W' & Q); destruct (Q ltac:(lia)) as (E & U & V); try lia. destruct (V eq_refl) as [_ X]. now apply X.
    + inversion P as [| | |a z e x0 P' X|]; subst. inversion G as [| | | |a0 z' v y0 G' Y]; subst. apply gots_block in G' as [_ (k & b & y' & N & D)]. destruct (S _ _ _ _ N) as (q & x' & N' & [Q|(a' & _ & _ & Q)]); [exact (D Q)|]. unfold fate_w in X. unfold fate_r in Y. rewrite N' in X. rewrite N in Y. cbn in X, Y. congruence.
  - intros (p & n & (a & b & y & N & A & E) & H). destruct (S _ _ _ _ N) as (q & x' & N' & [Q|(a' & [= <-] & -> & _)]); [discriminate Q|]. destruct H as [(b' & y' & N2)|(a' & (_ & b' & y' & N2) & _ & Ne)]; cbn in N2; congruence.
  - intros (p & k & b & x & N & H). destruct (S _ _ _ _ N) as (q & x' & N' & [->|(a' & -> & -> & _)]); [destruct H as [Q|(a & Q & _)]; discriminate Q|]. destruct H as [Q|(a & [= <-] & Na)]; [discriminate Q|]. exact (Na (co_made _ (counts _ R) _ _ _ _ N')).
Qed.
(** Nothing used for a request is without a response made for it. *)
Theorem used_right p n : ~ Desync_on oside -> takes_for tt p n -> exists a, made_for tt p (true, a) /\ asks t a /\ number t a = n.
Proof.
  intros N T. pose proof T as (a & b & y & E & _). pose proof (counts _ R) as [_ Cc Cu Cm]. apply nth_low in E. destruct (nth_in (made t) p ltac:(lia)) as [[[[q|] b'] y'] E'].
  - pose proof (Cm _ _ _ _ E') as A. exists q. assert (F : made_for tt p (true, q)) by (split; [reflexivity|cbn; eauto]). split; [exact F|]. split; [exact A|]. destruct (Nat.eq_dec (number t q) n) as [X|X]; [exact X|]. exfalso. apply N, oside_desync. right. right. exists p, n. split; [exact T|]. right. exists q. auto.
  - exfalso. apply N, oside_desync. right. right. exists p, n. split; [exact T|]. left. do 2 eexists. exact E'.
Qed.
End Read.

(** ** What the client meant is not needed for the rest *)
(** Two connections that differ only in the marks of the client: the same but
    for what the client put on the request line. *)
Definition unmark (e : oev) : oev := match e with CSend _ => CSend None | _ => e end.
Lemma unmark_read t : taken (map unmark t) = taken t /\ made (map unmark t) = made t /\ used (map unmark t) = used t /\ comes (map unmark t) = comes t /\ len (marks (map unmark t)) = len (marks t) /\ forall l, stops l (map unmark t) = stops l t.
Proof.
  induction t as [|e t (A & B & C & D & E & F)]; [repeat split|]. unfold comes in *. cbn [map]. unfold taken, made, used, marks, stops in *. cbn [flat_map filter].
  destruct e; cbn; cbn in A, B, C, D, E; rewrite ?A, ?B, ?C, ?D, ?E; repeat split; try reflexivity; intros l'; cbn; now rewrite F.
Qed.
Lemma unmark_mine t : mine (map unmark t) = [].
Proof. unfold mine. induction t as [|e t IH]; [reflexivity|]. destruct e; cbn; try exact IH; reflexivity. Qed.
Lemma unmark_run t : orun t -> orun (map unmark t).
Proof.
  induction 1 as [|t e R IH M]; [constructor|]. rewrite map_app. apply OR_next; [exact IH|]. destruct (unmark_read t) as (A & B & C & D & E & F). unfold may, asks in *. destruct e; cbn [unmark]; rewrite ?A, ?B, ?C, ?D, ?E, ?F; exact M.
Qed.
Theorem unmark_side t : let s := oside t in let s' := oside (map unmark t) in
  (forall d, (forall a z e, d <> Put true a z e) -> (s_deeds s d <-> s_deeds s' d)) /\ (forall a z e, ~ s_deeds s' (Put true a z e)) /\
  (forall x p n, s_takes s x p n <-> s_takes s' x p n) /\ (forall x p q, s_for s x p q <-> s_for s' x p q) /\ (forall x p, s_none s x p <-> s_none s' x p) /\ (Unsure t <-> Unsure (map unmark t)).
Proof.
  destruct (unmark_read t) as (A & B & C & D & E & F). cbn [oside s_deeds s_takes s_for s_none].
  assert (As : forall a, asks (map unmark t) a <-> asks t a) by (intros a; unfold asks; now rewrite A). assert (Nu : forall a, number (map unmark t) a = number t a) by (intros a; unfold number; now rewrite A).
  assert (Pu : forall a z e, puts (map unmark t) false a z e <-> puts t false a z e) by (intros; unfold puts, wrote, ended; now rewrite B, F).
  assert (Go : forall l a z v, gots (map unmark t) l a z v <-> gots t l a z v) by (intros l a z v; unfold gots, read, kept; destruct l; [now rewrite A|now rewrite C]).
  split; [|split; [exact (proj1 (request_silent _ (unmark_mine t)))|]].
  - intros d N. split; intros H; destruct H as [[] a z e P|l a z v G|a Q|a z e x P X|a z v x G X]; try (now destruct (N a z e)).
    + apply OD_put. now apply Pu.
    + apply OD_got. now apply Go.
    + rewrite <- Nu. apply OD_ask. now apply As.
    + apply (OD_w _ a z e); [now apply Pu|unfold fate_w; now rewrite B].
    + apply (OD_r _ a z v); [now apply Go|unfold fate_r; now rewrite C].
    + apply OD_put. now apply Pu.
    + apply OD_got. now apply Go.
    + rewrite Nu. apply OD_ask. now apply As.
    + apply (OD_w _ a z e); [now apply Pu|unfold fate_w in *; now rewrite B in X].
    + apply (OD_r _ a z v); [now apply Go|unfold fate_r in *; now rewrite C in X].
  - split; [|split; [|split]].
    + intros x p n. unfold takes_for. rewrite C. split; intros (a & b & y & N & Q & W); exists a, b, y; (split; [exact N|]); split; try (now apply As); rewrite Nu in *; exact W.
    + intros x p q. unfold made_for. now rewrite B.
    + intros x p. unfold made_none. now rewrite B.
    + unfold Unsure. rewrite C. split; intros (p & k & b & x & N & [Q|(a & Q & W)]); exists p, k, b, x; (split; [exact N|]); auto; right; exists a; (split; [exact Q|]); now rewrite As in *.
Qed.

(** ** The kind of connection *)
Definition outer_engine : engine := Engine oev bool unit orun (fun _ => True) oside (fun t _ p => p < comes t) oev (fun t => t) orun.
Lemma ended_more t t' l : orun (t ++ t') -> ended t l <> None -> wrote (t ++ t') l = wrote t l /\ ended (t ++ t') l = ended t l.
Proof.
  intros R E. destruct (quiet _ _ R) as (A & B & _). unfold ended in *. rewrite stops_app. destruct (stops l t) as [|ok s] eqn:S; [congruence|]. cbn [app]. destruct l.
  - assert (X : marks t' = []) by (apply A; congruence). unfold wrote, mine. rewrite marks_app, X, app_nil_r. auto.
  - unfold wrote. rewrite made_app, B, app_nil_r by congruence. auto.
Qed.
Lemma wrote_more t t' l : exists w, wrote (t ++ t') l = wrote t l ++ w.
Proof. destruct l; cbn; [apply mine_app|]. rewrite made_app, cuts_app. eauto. Qed.
Lemma read_more t t' l : exists w, read (t ++ t') l = read t l ++ w.
Proof. destruct l; cbn; [rewrite taken_app; eauto|]. rewrite used_app, cuts_app. eauto. Qed.
Lemma puts_go t t' l a z e : orun (t ++ t') -> puts t l a z e -> puts (t ++ t') l a z e.
Proof.
  intros R P. unfold puts in *. destruct (ended t l) as [ok|] eqn:E.
  - destruct (ended_more t t' l R ltac:(congruence)) as [-> ->]. now rewrite E.
  - destruct (wrote_more t t' l) as (w & ->). exact (puts_more _ _ None _ _ _ _ ltac:(congruence) P).
Qed.
Lemma gots_go t t' l a z v : gots t l a z v -> gots (t ++ t') l a z v.
Proof.
  unfold gots. destruct (read_more t t' l) as (w & ->). apply gots_more. intros m. destruct l; cbn; [auto|]. intros (k & b & x & N & D). exists k, b, x. rewrite used_app. split; [now apply nth_app|exact D].
Qed.
Lemma fate_w_go t t' a x : fate_w t a = Some x -> fate_w (t ++ t') a = Some x.
Proof. unfold fate_w. rewrite made_app. destruct (nth_error (made t) a) as [y|] eqn:N; [|discriminate]. now rewrite (nth_app _ _ _ _ N). Qed.
Lemma fate_r_go t t' a x : fate_r t a = Some x -> fate_r (t ++ t') a = Some x.
Proof. unfold fate_r. rewrite used_app. destruct (nth_error (used t) a) as [y|] eqn:N; [|discriminate]. now rewrite (nth_app _ _ _ _ N). Qed.
Lemma odeeds_more t t' : orun (t ++ t') -> forall d, ODeeds t d -> ODeeds (t ++ t') d.
Proof.
  intros R d H. destruct H as [l a z e P|l a z v G|a A|a z e x P X|a z v x G X].
  - apply OD_put. now apply puts_go.
  - apply OD_got. now apply gots_go.
  - destruct (asks_more _ t' _ A) as [A' E]. rewrite <- E. now apply OD_ask.
  - apply (OD_w _ a z e); [now apply puts_go|now apply fate_w_go].
  - apply (OD_r _ a z v); [now apply gots_go|now apply fate_r_go].
Qed.
Lemma ofacts_more t t' : orun (t ++ t') -> forall f, OFacts t f -> OFacts (t ++ t') f.
Proof.
  intros R f H. destruct H as [l a z e P|l a z v G|a A|a z e x P X N|a z v x G X N].
  - assert (E : last_w t l a = last_w (t ++ t') l a) by (destruct l; [reflexivity|]; cbn; destruct (fate_made _ _ _ _ P) as (x & X); now rewrite X, (fate_w_go _ t' _ _ X)). rewrite E. apply OF_put. now apply puts_go.
  - assert (E : last_r t l a = last_r (t ++ t') l a) by (destruct l; [reflexivity|]; cbn; destruct (fate_used _ _ _ _ G) as (x & X); now rewrite X, (fate_r_go _ t' _ _ X)). rewrite E. apply OF_got. now apply gots_go.
  - destruct (asks_more _ t' _ A) as [A' E]. rewrite <- E. now apply OF_who.
  - apply (OF_w _ a z e x); [now apply puts_go|now apply fate_w_go|exact N].
  - apply (OF_r _ a z v x); [now apply gots_go|now apply fate_r_go|exact N].
Qed.
Lemma oside_grows t t' : orun (t ++ t') -> Grows (oside t) (oside (t ++ t')).
Proof.
  intros R. constructor; cbn [oside s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - exact (ofacts_more _ _ R).
  - intros q j. exact (odeeds_more _ _ R _).
  - intros x p n (a & b & y & N & A & E). destruct (asks_more _ t' _ A) as [A' E']. exists a, b, y. rewrite used_app. split; [now apply nth_app|]. split; [exact A'|congruence].
  - intros x p q (E & b & y & N). split; [exact E|]. exists b, y. rewrite made_app. now apply nth_app.
  - intros x p (b & y & N). exists b, y. rewrite made_app. now apply nth_app.
  - intros l p n [].
  - intros l p [].
Qed.
Lemma made_is t x p : Is_made (oside t) x p <-> p < len (made t).
Proof.
  split.
  - intros [(q & _ & b & y & N)|(b & y & N)]; exact (nth_low _ _ _ N).
  - intros L. destruct (nth_in _ _ L) as [[[[a|] b] y] N]; [left; exists (true, a); split; [reflexivity|]; cbn; eauto|right; do 2 eexists; exact N].
Qed.
Lemma asked_dec t j : Is_asked (oside t) j \/ ~ Is_asked (oside t) j.
Proof.
  assert (G : forall k, (exists a, a < k /\ asks t a /\ number t a = j) \/ forall a, a < k -> ~ (asks t a /\ number t a = j)).
  { induction k as [|k [(a & L & H)|IH]]; [right; intros; lia|left; exists a; split; [lia|exact H]|]. destruct (asks_dec t k) as [A|A]; [destruct (Nat.eq_dec (number t k) j) as [E|E]; [left; exists k; auto|]|]; right; intros a L [A' E']; (destruct (Nat.eq_dec a k) as [->|Ne]; [tauto|apply (IH a); [lia|tauto]]). }
  destruct (G (len (taken t))) as [(a & _ & A & E)|H]; [left; exists (true, a); apply asked_is; eauto|right]. intros (q & Q). apply asked_is in Q as (a & _ & A & E). exact (H a (proj2 A) (conj A E)).
Qed.
Theorem outer_lawful : Lawful outer_engine.
Proof.
  constructor; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run outer_engine].
  - constructor.
  - intros j (q & Q). apply asked_is in Q as (a & _ & [_ L] & _). cbn in L. lia.
  - intros x p M. apply made_is in M. cbn in M. lia.
  - exact orun_front.
  - auto.
  - intros t R _. exact (oside_fair _ R).
  - exact oside_grows.
  - intros t j _. apply asked_dec.
  - intros t x p _. rewrite made_is. destruct (Nat.lt_ge_cases p (len (made t))); [now left|right; lia].
  - intros t x p R _ _ C. apply made_is. pose proof (co_come _ (counts _ R)). lia.
  - intros t t' _ p _ L. rewrite comes_app. lia.
  - intros t t' R _. exact (desync_more _ _ (odeeds_more _ _ R)).
  - auto.
  - reflexivity.
  - intros t e _ R. exists [e]. auto.
Qed.
