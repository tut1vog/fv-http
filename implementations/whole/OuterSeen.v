(** * DELTA-O72-A (file OuterSeen): from what a client did and what nginx has
      on record to a connection of [OuterConn]

    [OuterConn] has a connection in octets and marks.  Here each of these is
    read off an execution of [OuterWorld]: the client's list of what it did
    ([OuterClient.xdo]) and the state of nginx for its connection
    ([NgxSide.st]).  Nothing is asked of the octets that were sent.

    - [took_marks]: where nginx has ended a request, on what it read;
      [starts]: where its requests begin.  A request is denoted by these
      places, and by no claim of the client's;
    - [wrote_marks]: for each octet that nginx wrote, the request that the
      response is for, if it ends there, and if more is to come.  An octet of
      which no response is on record is made for none;
    - [use_marks]: for each octet that the client has dealt with, what it did
      with it, in its own words: the message that it names, and that by the
      place where it says that the message begins.  Where nginx has begun its
      requests does not come into it;
    - [Own_marks]: what the client's own marks have to be: a message of the
      grammar that it says is its own, and that it did send.  With no marks
      at all that holds of every client ([no_marks]);
    - [seen_on], [seen_run]: put together these are a connection of
      [OuterConn], for each client of each execution that takes the octets in
      their order ([In_turn]); who reads by RFC 9112 does ([rfc_turn],
      [hist_turn]).  One who does not has nothing on record as used
      ([heeds = false]), and all else is there;
    - [asks_seen], [takes_seen], [vague_seen]: what is read there of the
      requests and of the uses is what nginx and the client had.

    It is about one moment.  That the connections of two moments go on from
    one another is not said.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFOctets HFClientConn.
From FvHttp Require TRDesync TRRelay TRLink.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import Facts.
From DMCommon Require Hist.
From DMNginx Require NgxSide.
From DMJoint Require Import ReqAgree.
From DMAttr Require LineCuts OuterConn.
From IVPair Require Import PoolView PoolLoans PoolWorld RefuseWorld PoolChunk ChunkWorld ChunkFacts OuterClient OuterWorld OuterFacts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Module D := DMNginx.NgxSide.
Module OC := DMAttr.OuterConn.
Module LC := DMAttr.LineCuts.
Module T := FvHttp.TRDesync.

(** ** Octets with a mark on the last *)
Definition octs {A} (k : A) (n : nat) (e : bool) (x : T.fate) : list (A * bool * T.fate) := map (fun j => (k, e && (S j =? n), x)) (seq 0 n).
Lemma octs_len {A} (k : A) n e x : len (octs k n e x) = n. Proof. unfold octs. now rewrite length_map, length_seq. Qed.
Lemma octs_nth {A} (k : A) n e x j y : nth_error (octs k n e x) j = Some y <-> j < n /\ y = (k, e && (S j =? n), x).
Proof.
  unfold octs. rewrite nth_error_map. destruct (Nat.lt_ge_cases j n) as [L|L].
  - rewrite (nth_error_nth' _ 0) by (rewrite length_seq; exact L). rewrite seq_nth by exact L. cbn. split; [intros [= <-]; auto|intros [_ ->]; reflexivity].
  - rewrite (proj2 (nth_error_None (seq 0 n) j)) by (rewrite length_seq; exact L). split; [discriminate|lia].
Qed.

(** ** Places that go up *)
Definition Goes_up (es : list nat) (N : nat) : Prop := forall i a b, nth_error (0 :: es) i = Some a -> nth_error es i = Some b -> a < b <= N.
Definition flag (es : list nat) (p : nat) : bool := existsb (fun e => S p =? e) es.
Lemma flag_is es p : flag es p = true <-> In (S p) es.
Proof. unfold flag. rewrite existsb_exists. split; [intros (e & I & E); apply Nat.eqb_eq in E; now subst|intros I; exists (S p); split; [exact I|apply Nat.eqb_refl]]. Qed.
Lemma up_lt es N : Goes_up es N -> forall j i a b, i < j -> nth_error (0 :: es) i = Some a -> nth_error (0 :: es) j = Some b -> a < b.
Proof.
  intros U j. induction j as [|j IH]; intros i a b L Ea Eb; [lia|]. cbn in Eb. destruct (nth_error (0 :: es) j) as [c|] eqn:Ec; [|apply nth_error_None in Ec; assert (j < len es) by (apply nth_error_Some; congruence); cbn in Ec; lia].
  pose proof (U _ _ _ Ec Eb). destruct (Nat.eq_dec i j) as [->|N0]; [assert (a = c) by congruence; lia|]. pose proof (IH i a c ltac:(lia) Ea eq_refl). lia.
Qed.
Lemma up_le es N : Goes_up es N -> forall j b, nth_error (0 :: es) j = Some b -> b <= N.
Proof. intros U [|j] b E; [injection E as <-; lia|]. cbn in E. destruct (nth_error (0 :: es) j) as [c|] eqn:Ec; [exact (proj2 (U _ _ _ Ec E))|]. apply nth_error_None in Ec. assert (j < len es) by (apply nth_error_Some; congruence). cbn in Ec. lia. Qed.
Section UP.
Variables (es : list nat) (N : nat).
Hypothesis U : Goes_up es N.
Definition flags : list bool := map (flag es) (seq 0 N).
Lemma flags_len : len flags = N. Proof. unfold flags. now rewrite length_map, length_seq. Qed.
Lemma flags_nth p : p < N -> nth_error flags p = Some (flag es p).
Proof. intros L. unfold flags. rewrite nth_error_map, (nth_error_nth' _ 0) by (rewrite length_seq; exact L). now rewrite seq_nth. Qed.
Lemma up_opens i a : nth_error (0 :: es) i = Some a -> LC.opens flags a /\ LC.trues (firstn a flags) = i.
Proof.
  revert a. induction i as [|i IH]; intros a E; [injection E as <-; split; [exact I|reflexivity]|]. cbn in E. destruct (nth_error (0 :: es) i) as [c|] eqn:Ec; [|apply nth_error_None in Ec; assert (i < len es) by (apply nth_error_Some; congruence); cbn in Ec; lia].
  destruct (IH c eq_refl) as [_ Tc]. pose proof (U _ _ _ Ec E) as B. destruct a as [|a]; [lia|].
  assert (Fa : nth_error flags a = Some true) by (rewrite flags_nth by lia; f_equal; apply flag_is; exact (nth_error_In _ _ E)). split; [exact Fa|]. rewrite (LC.count_next _ _ _ Fa).
  enough (G : forall d, c + d <= a -> LC.trues (firstn (c + d) flags) = i) by (replace a with (c + (a - c)) at 1 by lia; rewrite G by lia; lia).
  induction d as [|d IHd]; intros Ld; [now rewrite Nat.add_0_r|]. replace (c + S d) with (S (c + d)) by lia. assert (Fd : nth_error flags (c + d) = Some false).
  { rewrite flags_nth by lia. f_equal. destruct (flag es (c + d)) eqn:F; [exfalso|reflexivity]. apply flag_is, In_nth_error in F as (j & Ej). change (nth_error (0 :: es) (S j) = Some (S (c + d))) in Ej. assert (Ei : nth_error (0 :: es) (S i) = Some (S a)) by exact E.
    destruct (Nat.lt_trichotomy (S j) (S i)) as [L|[L|L]]; [|rewrite L in Ej; assert (S a = S (c + d)) by congruence; lia|pose proof (up_lt _ _ U _ _ _ _ L Ei Ej); lia].
    destruct (Nat.eq_dec (S j) i) as [<-|Ne]; [assert (S (c + d) = c) by congruence; lia|pose proof (up_lt _ _ U _ _ _ _ (ltac:(lia) : S j < i) Ej Ec); lia]. }
  rewrite (LC.count_next _ _ _ Fd), IHd by lia. lia.
Qed.
Lemma opens_up a : LC.opens flags a -> exists i, nth_error (0 :: es) i = Some a.
Proof.
  destruct a as [|a]; [intros _; now exists 0|]. cbn. intros F. assert (L : a < N) by (rewrite <- flags_len; apply nth_error_Some; congruence). rewrite flags_nth in F by exact L. injection F as F. apply flag_is, In_nth_error in F as (i & E). now exists (S i).
Qed.
End UP.

(** ** What nginx has on record *)
Definition wholeb (l : D.life) : bool := match c_ph (D.l_end l) with PEnd (EAcc _ _ _) => true | _ => false end.
Lemma wholeb_is l : wholeb l = true <-> D.whole (D.l_end l).
Proof. unfold wholeb, D.whole. destruct (c_ph (D.l_end l)) as [c|c k|h|h k|h k|c|c|[| | | | | | | |]]; split; intros Q; try discriminate Q; try (destruct Q as (? & ? & ? & Q); discriminate Q); eauto. Qed.
Section NGX.
Variables (cd : D.code) (n : D.st).
Definition ends_of (ls : list D.life) : list nat := flat_map (fun l => if wholeb l then [end_of cd l] else []) ls.
Local Abbreviation es := (ends_of (D.s_lives n)).
Local Abbreviation got_ := (len (D.s_got n)).
Definition starts : list nat := 0 :: es.
Definition took_marks : list bool := flags es got_.
(** The request that a response is for: where it begins, if nginx has read an
    octet of it. *)
Definition made_at (e : D.out_ev) : option nat := match nth_error starts (D.e_no e) with Some a => if a <? got_ then Some a else None | None => None end.
Definition all_made : list (option nat * bool * T.fate) := flat_map (fun e => octs (made_at e) (len (D.e_text e)) (match D.e_upto e with D.Whole => true | _ => false end) (if D.e_final e then T.Ends_ else T.Goes_on)) (D.s_resp n).
Definition wrote_marks : list (option nat * bool * T.fate) := map (fun p => match nth_error all_made p with Some y => y | None => (None, false, T.Ends_) end) (seq 0 (len (D.s_wire n))).
Lemma wrote_len : len wrote_marks = len (D.s_wire n). Proof. unfold wrote_marks. now rewrite length_map, length_seq. Qed.
Hypotheses (Ct : Contracts cd) (R : DMNginx.NgxChunk.client_run cd n).
Lemma ends_front ls : (forall l, In l ls -> wholeb l = true) -> ends_of ls = map (end_of cd) ls.
Proof. induction ls as [|l ls IH]; intros H; [reflexivity|]. cbn. rewrite (H l (or_introl eq_refl)). cbn. f_equal. apply IH. intros x I. apply H. now right. Qed.
Lemma ends_split : exists ls z, D.s_lives n = ls ++ z /\ es = map (end_of cd) ls /\ forall l, In l ls -> wholeb l = true.
Proof.
  assert (A : forall i l, nth_error (D.s_lives n) i = Some l -> wholeb l = true \/ S i = len (D.s_lives n)).
  { intros i l E. destruct (spans_run cd n i l Ct R E) as [[W _ _]|(L & _ & _)]; [left; now apply wholeb_is|now right]. }
  destruct (D.s_lives n) as [|x q _] eqn:El using rev_ind; [exists [], []; repeat split; intros l []|].
  assert (F : forall l, In l q -> wholeb l = true).
  { intros l I. apply In_nth_error in I as (i & E). assert (Li : i < len q) by (apply nth_error_Some; congruence). destruct (A i l) as [W|L]; [now rewrite nth_error_app1|exact W|rewrite length_app in L; cbn in L; lia]. }
  destruct (wholeb x) eqn:Wx.
  - exists (q ++ [x]), []. rewrite app_nil_r. split; [reflexivity|]. assert (F' : forall l, In l (q ++ [x]) -> wholeb l = true) by (intros l I; apply in_app_or in I as [I|[<-|[]]]; auto). split; [now apply ends_front|exact F'].
  - exists q, [x]. split; [reflexivity|]. split; [|exact F]. unfold ends_of. rewrite flat_map_app. cbn. rewrite Wx, app_nil_r. now apply ends_front.
Qed.
Lemma ends_up : Goes_up es got_.
Proof.
  destruct ends_split as (ls & z & El & Ee & F). intros i a b Ea Eb. rewrite Ee in Ea, Eb. rewrite nth_error_map in Eb. destruct (nth_error ls i) as [l|] eqn:Li; [|discriminate Eb]. injection Eb as <-.
  assert (Ln : nth_error (D.s_lives n) i = Some l) by (rewrite El; rewrite nth_error_app1; [exact Li|apply nth_error_Some; congruence]). destruct (spans_run cd n i l Ct R Ln) as [[_ O (S1 & S2)]|(_ & N & _)]; [|exfalso; apply N, wholeb_is, F; exact (nth_error_In _ _ Li)].
  assert (Ef : first_of cd l = a). { rewrite O. destruct i as [|i]; [now injection Ea|]. cbn in Ea. rewrite nth_error_map in Ea. destruct (nth_error ls i) as [l'|] eqn:Li'; [|discriminate Ea]. injection Ea as <-. cbn. rewrite El, nth_error_app1 by (apply nth_error_Some; congruence). now rewrite Li'. }
  lia.
Qed.
(** A place where a request begins is one where nginx begins one, and the
    number is nginx's. *)
Theorem starts_open i a : nth_error starts i = Some a -> LC.opens took_marks a /\ LC.trues (firstn a took_marks) = i.
Proof. exact (up_opens _ _ ends_up i a). Qed.
Theorem open_starts a : LC.opens took_marks a -> exists i, nth_error starts i = Some a.
Proof. exact (opens_up _ _ a). Qed.
(** The same place as in [OuterFacts.Took]. *)
Theorem starts_first i l : nth_error (D.s_lives n) i = Some l -> D.whole (D.l_end l) -> nth_error starts i = Some (first_of cd l) /\ nth_error starts (S i) = Some (end_of cd l).
Proof.
  intros E W. destruct ends_split as (ls & z & El & Ee & F). destruct (spans_run cd n i l Ct R E) as [[_ O _]|(Ln & N & _)]; [|contradiction].
  assert (Li : nth_error ls i = Some l).
  { rewrite El in E. destruct (Nat.lt_ge_cases i (len ls)) as [L|L]; [now rewrite nth_error_app1 in E|exfalso]. rewrite nth_error_app2 in E by exact L. assert (K : In (end_of cd l) (ends_of z)) by (apply in_flat_map; exists l; split; [exact (nth_error_In _ _ E)|]; rewrite (proj2 (wholeb_is l) W); now left).
    assert (Z : ends_of z = []). { pose proof Ee as Q. rewrite El in Q. unfold ends_of in Q. rewrite flat_map_app in Q. fold (ends_of ls) in Q. fold (ends_of z) in Q. rewrite (ends_front ls F) in Q. apply (app_inv_head (map (end_of cd) ls)). now rewrite app_nil_r. } rewrite Z in K. destruct K. }
  unfold starts. rewrite Ee. split; [|cbn; rewrite nth_error_map, Li; reflexivity]. rewrite O. destruct i as [|i]; [reflexivity|]. cbn. rewrite nth_error_map, El, nth_error_app1 by (assert (S i < len ls) by (apply nth_error_Some; congruence); lia).
  destruct (nth_error ls i) as [l'|] eqn:Q; [reflexivity|]. apply nth_error_None in Q. assert (S i < len ls) by (apply nth_error_Some; congruence). lia.
Qed.
Lemma made_open p a b x : nth_error wrote_marks p = Some (Some a, b, x) -> LC.opens took_marks a /\ a < len took_marks.
Proof.
  unfold wrote_marks. rewrite nth_error_map. destruct (nth_error (seq 0 _) p) as [p'|]; [|discriminate]. cbn. destruct (nth_error all_made p') as [y|] eqn:E; [|discriminate]. intros [= ->]. apply nth_error_In, in_flat_map in E as (e & _ & I). apply In_nth_error in I as (j & N). apply octs_nth in N as (_ & [= M _ _]).
  unfold made_at in M. destruct (nth_error starts (D.e_no e)) as [c|] eqn:S; [|discriminate M]. destruct (Nat.ltb_spec c got_) as [L|]; [|discriminate M]. injection M as <-. split; [exact (proj1 (starts_open _ _ S))|unfold took_marks; now rewrite flags_len].
Qed.
End NGX.

(** ** What the client did with what came *)
Definition At_turn (t : list xdo) (e : xdo) : Prop := match e with ExUses _ _ a z _ _ | ExDrops a z => a = at_ t /\ a <= z | _ => True end.
Definition In_turn (l : list xdo) : Prop := forall l1 e l2, l = l1 ++ e :: l2 -> At_turn l1 e.
Section USE.
(** All that it did, for the places of its messages. *)
Variable L : list xdo.
Definition named (i : option nat) : OC.use_for := match i with Some i => match nth_error (claims L) i with Some (a, _, _) => OC.ForAsk a | None => OC.Unsaid end | None => OC.Unsaid end.
Definition goes (fin : bool) (m : cmode) : T.fate := if fin then match m with MSwitched => T.Leaves | _ => T.Ends_ end else T.Goes_on.
Definition use_octs (e : xdo) : list (OC.use_for * bool * T.fate) := match e with
  | ExUses i _ a z fin m => octs (named i) (z - a) true (goes fin m) | ExDrops a z => octs OC.Dropped (z - a) true T.Ends_ | _ => [] end.
Definition use_marks (l : list xdo) : list (OC.use_for * bool * T.fate) := flat_map use_octs l.
Lemma use_app a b : use_marks (a ++ b) = use_marks a ++ use_marks b. Proof. apply flat_map_app. Qed.
Lemma turn_front l l' : In_turn (l ++ l') -> In_turn l.
Proof. intros H l1 e l2 ->. apply (H l1 e (l2 ++ l')). now rewrite <- app_assoc. Qed.
Lemma use_len l : In_turn l -> len (use_marks l) = at_ l.
Proof.
  induction l as [|e l IH] using rev_ind; intros H; [reflexivity|]. rewrite use_app, length_app, (IH (turn_front _ _ H)), at_snoc. pose proof (H l e [] eq_refl) as Q. cbn [use_marks flat_map]. rewrite app_nil_r.
  destruct e; cbn in *; rewrite ?octs_len; lia.
Qed.
Lemma use_nth l p y : In_turn l -> (nth_error (use_marks l) p = Some y <-> exists l1 e l2, l = l1 ++ e :: l2 /\ at_ l1 <= p /\ nth_error (use_octs e) (p - at_ l1) = Some y).
Proof.
  intros H. split.
  - induction l as [|e l IH] using rev_ind; intros E; [destruct p; discriminate E|]. rewrite use_app in E. pose proof (turn_front _ _ H) as H0. destruct (Nat.lt_ge_cases p (len (use_marks l))) as [Lp|Lp].
    + rewrite nth_error_app1 in E by exact Lp. destruct (IH H0 E) as (l1 & e' & l2 & -> & Q). exists l1, e', (l2 ++ [e]). rewrite <- app_assoc. auto.
    + rewrite nth_error_app2 in E by exact Lp. cbn in E. rewrite app_nil_r in E. rewrite (use_len _ H0) in E, Lp. exists l, e, []. auto.
  - intros (l1 & e & l2 & -> & Lp & E). pose proof (use_len _ (turn_front _ _ H)) as Ln. change (e :: l2) with ([e] ++ l2). rewrite !use_app. rewrite nth_error_app2, Ln by (rewrite Ln; exact Lp). apply LC.nth_app. cbn. now rewrite app_nil_r.
Qed.
End USE.

(** ** The client's own marks *)
Record Own_marks (l : list xdo) (ms : list (option bool)) : Prop := mkOwn {
  ow_len : len ms = len (sent l);
  ow_text : forall a z, LC.block (OC.own ms) a z -> exists i u q c, Claim l i a u (Some q) /\ ReqOctets strict u q c /\ z <= a + len u /\ firstn (z - a) (skipn a (sent l)) = firstn (z - a) u /\ (nth_error (OC.own ms) (z - 1) = Some true <-> z = a + len u) }.
Definition mute (l : list xdo) : list (option bool) := repeat None (len (sent l)).
Lemma own_mute k : OC.own (repeat None k) = []. Proof. destruct k; reflexivity. Qed.
(** Of every client, whatever it sent, no mark may be had. *)
Theorem no_marks l : Own_marks l (mute l).
Proof. split; [apply repeat_length|]. intros a z [_ A I _]. unfold mute in I. rewrite own_mute in I. cbn in I. lia. Qed.

(** ** Together *)
Definition tell (ms : list (option bool)) (tk : list bool) (md : list (option nat * bool * T.fate)) (c : nat) (us : list (OC.use_for * bool * T.fate)) (e1 e2 : bool) : list OC.oev :=
  map OC.CSend ms ++ map OC.PTake tk ++ map (fun y => OC.PMake (fst (fst y)) (snd (fst y)) (snd y)) md ++ repeat OC.CCome c ++ map (fun y => OC.CUse (fst (fst y)) (snd (fst y)) (snd y)) us ++ (if e1 then [OC.Stop true false] else []) ++ (if e2 then [OC.Stop false false] else []).
Lemma flat_none {A B C} (f : B -> list C) (g : A -> B) l : (forall x, f (g x) = []) -> flat_map f (map g l) = [].
Proof. intros H. induction l as [|x l IH]; [reflexivity|]. cbn. now rewrite H, IH. Qed.
Lemma flat_self {A B} (f : B -> list A) (g : A -> B) l : (forall x, f (g x) = [x]) -> flat_map f (map g l) = l.
Proof. intros H. induction l as [|x l IH]; [reflexivity|]. cbn. now rewrite H, IH. Qed.
Lemma flat_rep {B C} (f : B -> list C) x c : f x = [] -> flat_map f (repeat x c) = []. Proof. intros H. induction c as [|c IH]; [reflexivity|]. cbn. now rewrite H, IH. Qed.
Lemma run_more t l : OC.orun t -> (forall l1 e l2, l = l1 ++ e :: l2 -> OC.may (t ++ l1) e) -> OC.orun (t ++ l).
Proof.
  intros R H. induction l as [|e l IH] using rev_ind; [now rewrite app_nil_r|]. rewrite app_assoc. apply OC.OR_next; [|exact (H l e [] eq_refl)]. apply IH. intros l1 e' l2 ->. apply (H l1 e' (l2 ++ [e])). now rewrite <- app_assoc.
Qed.
Ltac piece := match goal with
  | |- context [flat_map ?f (map ?g ?l)] => first [rewrite (flat_none f g l) by (intros; reflexivity) | rewrite (flat_self f g l) by (intros; repeat match goal with x : _ * _ |- _ => destruct x end; reflexivity)]
  | |- context [flat_map ?f (repeat ?x ?c)] => rewrite (flat_rep f x c) by reflexivity end.
Ltac pieces := unfold OC.marks, OC.taken, OC.made, OC.used, OC.stops; rewrite ?flat_map_app; repeat piece.
Section TELL.
Variables (ms : list (option bool)) (tk : list bool) (md : list (option nat * bool * T.fate)) (c : nat) (us : list (OC.use_for * bool * T.fate)) (e1 e2 : bool).
Local Abbreviation all := (tell ms tk md c us e1 e2).
Lemma tell_reads : OC.marks all = ms /\ OC.taken all = tk /\ OC.made all = md /\ OC.used all = us /\ OC.comes all = c /\ OC.stops true all = (if e1 then [false] else []) /\ OC.stops false all = (if e2 then [false] else []).
Proof.
  unfold tell. repeat split.
  1-4: pieces; destruct e1, e2; cbn; rewrite ?app_nil_r; reflexivity.
  2-3: pieces; destruct e1, e2; reflexivity.
  rewrite !OC.comes_app. unfold OC.comes. assert (Z : forall A (g : A -> OC.oev) l, (forall x, match g x with OC.CCome => true | _ => false end = false) -> filter (fun e => match e with OC.CCome => true | _ => false end) (map g l) = []) by (intros A g l H; induction l as [|x l IH]; [reflexivity|]; cbn; now rewrite H).
  rewrite !Z by reflexivity. assert (Q : filter (fun e => match e with OC.CCome => true | _ => false end) (repeat OC.CCome c) = repeat OC.CCome c) by (induction c as [|c' IH]; [reflexivity|]; cbn; now rewrite IH). rewrite Q, repeat_length. destruct e1, e2; cbn; lia.
Qed.
Hypotheses (Ht : len tk <= len ms) (Hm : forall p a b x, nth_error md p = Some (Some a, b, x) -> LC.opens tk a /\ a < len tk) (Hc : c <= len md) (Hu : len us <= c).
Lemma cut_map {A B} (g : A -> B) l l1 e l2 : map g l = l1 ++ e :: l2 -> exists k x k', l = k ++ x :: k' /\ l1 = map g k /\ e = g x.
Proof. intros E. apply map_eq_app in E as (k & k2 & -> & <- & E). destruct k2 as [|x k']; [discriminate E|]. injection E as <- _. exists k, x, k'. auto. Qed.
Theorem tell_run : OC.orun all.
Proof.
  unfold tell. rewrite !app_assoc. set (A := map OC.CSend ms). set (B := map OC.PTake tk). set (C := map _ md). set (K := repeat OC.CCome c). set (V := map _ us).
  assert (R1 : OC.orun A).
  { apply (run_more [] A OC.OR_here). intros l1 e l2 E. unfold A in E. destruct (cut_map _ _ _ _ _ E) as (k & x & k' & _ & -> & ->). cbn. pieces. reflexivity. }
  assert (R2 : OC.orun (A ++ B)).
  { apply run_more; [exact R1|]. intros l1 e l2 E. unfold B in E. destruct (cut_map _ _ _ _ _ E) as (k & x & k' & Ek & -> & ->). cbn. unfold A. pieces. rewrite app_nil_r. cbn. apply (f_equal (@List.length _)) in Ek. rewrite length_app in Ek. cbn in Ek. lia. }
  assert (R3 : OC.orun ((A ++ B) ++ C)).
  { apply run_more; [exact R2|]. intros l1 e l2 E. unfold C in E. destruct (cut_map _ _ _ _ _ E) as (k & [[q b] x] & k' & Ek & -> & ->). cbn. unfold A, B. split; [pieces; reflexivity|]. destruct q as [a|]; [|exact I]. unfold OC.asks.
    assert (X : OC.taken ((map OC.CSend ms ++ map OC.PTake tk) ++ map (fun y => OC.PMake (fst (fst y)) (snd (fst y)) (snd y)) k) = tk) by (pieces; cbn; now rewrite app_nil_r). rewrite X. apply (Hm (len k) a b x). rewrite Ek, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  assert (R4 : OC.orun (((A ++ B) ++ C) ++ K)).
  { apply run_more; [exact R3|]. intros l1 e l2 E. assert (Ee : e = OC.CCome) by (apply (repeat_spec c OC.CCome); fold K; rewrite E; apply in_or_app; right; now left). subst e. assert (El : l1 = repeat OC.CCome (len l1)) by (apply Forall_eq_repeat, Forall_forall; intros x Ix; symmetry; apply (repeat_spec c OC.CCome); fold K; rewrite E; apply in_or_app; now left).
    assert (Lc : len l1 < c) by (apply (f_equal (@List.length _)) in E; unfold K in E; rewrite repeat_length, length_app in E; cbn in E; lia). cbn. rewrite El, OC.comes_app.
    assert (Z1 : OC.made (((A ++ B) ++ C) ++ repeat OC.CCome (len l1)) = md) by (unfold A, B, C; pieces; cbn; now rewrite app_nil_r). rewrite Z1.
    assert (Z2 : OC.comes ((A ++ B) ++ C) = 0). { rewrite !OC.comes_app. unfold OC.comes, A, B, C. assert (Z : forall A (g : A -> OC.oev) l, (forall x, match g x with OC.CCome => true | _ => false end = false) -> filter (fun e => match e with OC.CCome => true | _ => false end) (map g l) = []) by (intros A0 g l H; induction l as [|x l IH]; [reflexivity|]; cbn; now rewrite H). now rewrite !Z. }
    assert (Z3 : OC.comes (repeat OC.CCome (len l1)) = len l1) by (generalize (len l1); intros j; induction j as [|j IH]; [reflexivity|]; change (S (OC.comes (repeat OC.CCome j)) = S j); now rewrite IH). lia. }
  assert (Kc : forall X, OC.comes (((A ++ B) ++ C) ++ K) <= OC.comes ((((A ++ B) ++ C) ++ K) ++ X)) by (intros X; rewrite (OC.comes_app _ X); lia).
  assert (Cc : c <= OC.comes (((A ++ B) ++ C) ++ K)). { rewrite (OC.comes_app _ K). assert (Z3 : OC.comes K = c) by (unfold K; generalize c; intros j; induction j as [|j IH]; [reflexivity|]; change (S (OC.comes (repeat OC.CCome j)) = S j); now rewrite IH). lia. }
  assert (R5 : OC.orun ((((A ++ B) ++ C) ++ K) ++ V)).
  { apply run_more; [exact R4|]. intros l1 e l2 E. unfold V in E. destruct (cut_map _ _ _ _ _ E) as (k & [[q b] x] & k' & Ek & -> & ->). cbn. eapply Nat.lt_le_trans; [|exact (Nat.le_trans _ _ _ Cc (Kc _))]. unfold A, B, C, K. pieces. cbn. apply (f_equal (@List.length _)) in Ek. rewrite length_app in Ek. cbn in Ek. lia. }
  assert (R6 : OC.orun (((((A ++ B) ++ C) ++ K) ++ V) ++ (if e1 then [OC.Stop true false] else []))).
  { destruct e1; [|now rewrite app_nil_r]. apply OC.OR_next; [exact R5|]. cbn. unfold A, B, C, K, V. pieces. reflexivity. }
  destruct e2; [|now rewrite app_nil_r]. apply OC.OR_next; [exact R6|]. cbn. unfold A, B, C, K, V. destruct e1; pieces; reflexivity.
Qed.
End TELL.

(** The connection as it is at one moment. *)
Definition seen_on (cd : D.code) (n : D.st) (l : list xdo) (ms : list (option bool)) (heeds : bool) : list OC.oev :=
  tell ms (took_marks cd n) (wrote_marks cd n) (len (came l)) (if heeds then use_marks l l else []) (stopped l) (D.s_shut n).

(** ** In the joint execution *)
Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Hypothesis Ct1 : Contracts cd1.
Local Abbreviation hist := (phist_o rd cd1 cd2 hostv).
(** Who reads by RFC 9112 takes the octets in their order. *)
Lemma rfc_turn c t e wire over : by_rfc c t e -> Can wire over t e -> At_turn t e.
Proof. destruct e as [| | | |i [r|] a z fin m|a z| | |]; cbn; try exact (fun _ _ => I); [intros (_ & _ & A & _) (B & _); auto|intros (_ & _ & A & _) (B & _); auto|intros (_ & A & _) (B & _); auto]. Qed.
Definition Turns (k : nat) : Prop := forall t e wire over, rd k t e -> Can wire over t e -> At_turn t e.
Lemma rfc_turns k c : rd k = by_rfc c -> Turns k. Proof. intros E t e wire over. rewrite E. apply rfc_turn. Qed.
Theorem hist_turn h M j k : Turns k -> hist h M -> j <= M -> In_turn (o_ev (h j) k) /\ at_ (o_ev (h j) k) <= len (came (o_ev (h j) k)).
Proof.
  intros Tu H L. refine (Hist.hist_all _ _ (fun w => In_turn (o_ev w k) /\ at_ (o_ev w k) <= len (came (o_ev w k))) h M _ _ H j L).
  - intros w [A _ _]. rewrite A. split; [intros [|x l1] e l2 E; discriminate E|cbn; lia].
  - intros w w' [A B] S. destruct S as [i e ev C R E O|i p' _ _ _ _|c u o' _ _ _]; cbn [o_ev]; auto. destruct (Nat.eq_dec k i) as [->|N]; [|rewrite (O k N); auto]. rewrite E. split.
    + intros l1 e' l2 Q. destruct l2 as [|x l2] using rev_ind; [apply app_inj_tail in Q as [<- <-]; exact (Tu _ _ _ _ R C)|]. clear IHl2. rewrite app_comm_cons, app_assoc in Q. apply app_inj_tail in Q as [Q _]. exact (A _ _ _ Q).
    + rewrite at_snoc, came_snoc, length_app. destruct e; cbn in *; lia.
Qed.
Section AT.
Variables (h : nat -> oworld) (M j k : nat) (ms : list (option bool)) (heeds : bool).
Hypotheses (H : hist h M) (Lj : j <= M) (Ow : Own_marks (o_ev (h j) k) ms) (Tu : heeds = true -> Turns k).
Local Abbreviation l := (o_ev (h j) k).
Local Abbreviation n := (side_o (h j) k).
Local Abbreviation t := (seen_on cd1 n l ms heeds).
Lemma at_base : Basic_o cd1 cd2 hostv (shown (h j)). Proof. exact (outer_base _ _ _ _ _ _ _ H Lj). Qed.
Lemma at_side : DMNginx.NgxChunk.client_run cd1 n. Proof. exact (base_side cd1 cd2 hostv _ k at_base). Qed.
(** Whatever was sent: it is a connection of [OuterConn]. *)
Theorem seen_run : OC.orun t.
Proof.
  apply tell_run.
  - rewrite (ow_len _ _ Ow). unfold took_marks. rewrite flags_len. exact (got_len rd cd1 cd2 hostv _ k at_base).
  - intros p a b x. exact (made_open cd1 n Ct1 at_side p a b x).
  - rewrite wrote_len. destruct (he_came _ _ (heard_all _ _ _ _ _ _ _ k H Lj)) as (z & E). rewrite E, length_app. lia.
  - destruct heeds; [|cbn; lia]. destruct (hist_turn _ _ _ _ (Tu eq_refl) H Lj) as [A B]. rewrite (use_len _ _ A). exact B.
Qed.
Corollary seen_fair : TRRelay.Fair (OC.oside t). Proof. exact (OC.oside_fair _ seen_run). Qed.
Lemma taken_seen : OC.taken t = took_marks cd1 n /\ OC.mine t = OC.own ms. Proof. destruct (tell_reads ms (took_marks cd1 n) (wrote_marks cd1 n) (len (came l)) (if heeds then use_marks l l else []) (stopped l) (D.s_shut n)) as (A & B & _). unfold OC.mine, seen_on. rewrite A, B. auto. Qed.
(** The requests are those of nginx, by their places and numbers. *)
Theorem asks_seen a i : (OC.asks t a /\ OC.number t a = i) <-> nth_error (starts cd1 n) i = Some a /\ a < len (D.s_got n).
Proof.
  unfold OC.asks, OC.number. rewrite (proj1 taken_seen). unfold took_marks at 2. rewrite flags_len. split.
  - intros [[O L] E]. destruct (open_starts cd1 n a O) as (i' & S). destruct (starts_open cd1 n Ct1 at_side _ _ S) as [_ Q]. assert (i' = i) as <- by congruence. auto.
  - intros [S L]. destruct (starts_open cd1 n Ct1 at_side _ _ S) as [O Q]. auto.
Qed.
(** A client that has no mark of its own: nothing is said of the request line. *)
Theorem mute_seen : ms = mute l -> ~ OC.Request_off t.
Proof. intros E. apply OC.request_silent. rewrite (proj2 taken_seen), E. apply own_mute. Qed.
Hypothesis He : heeds = true.
Lemma used_seen p y : nth_error (OC.used t) p = Some y <-> exists l1 e l2, l = l1 ++ e :: l2 /\ at_ l1 <= p /\ nth_error (use_octs l e) (p - at_ l1) = Some y.
Proof. destruct (tell_reads ms (took_marks cd1 n) (wrote_marks cd1 n) (len (came l)) (use_marks l l) (stopped l) (D.s_shut n)) as (_ & _ & _ & A & _). unfold seen_on. rewrite He, A. apply use_nth. exact (proj1 (hist_turn _ _ _ _ (Tu He) H Lj)). Qed.
(** An octet is on record as used for request [i] of nginx exactly where the
    client used it for a message of which it says that it begins just there. *)
Theorem takes_seen p i : OC.takes_for t tt p i <-> exists l1 m r a z fin g l2 b u q, l = l1 ++ ExUses (Some m) r a z fin g :: l2 /\ a <= p < z /\ Claim l m b u q /\ nth_error (starts cd1 n) i = Some b /\ b < len (D.s_got n).
Proof.
  destruct (hist_turn _ _ _ _ (Tu He) H Lj) as [It _]. split.
  - intros (b & e & x & N & As & Nu). apply used_seen in N as (l1 & ev & l2 & E & Lp & N). destruct ev as [| | | |m r a z fin g|a z| | |]; cbn [use_octs] in N; try (destruct (p - at_ l1); discriminate N); apply octs_nth in N as (Lz & Q); [|discriminate Q].
    pose proof (It _ _ _ E) as [-> Az]. injection Q as Q _ _. unfold named in Q. destruct m as [m|]; [|discriminate Q]. destruct (nth_error (claims l) m) as [[[b' u] q]|] eqn:C; [|discriminate Q]. injection Q as ->.
    destruct (proj1 (asks_seen b' i) (conj As Nu)) as [Sa Lb]. exists l1, m, r, (at_ l1), z, fin, g, l2, b', u, q. split; [exact E|]. split; [lia|]. auto.
  - intros (l1 & m & r & a & z & fin & g & l2 & b & u & q & E & Lp & C & Sa & Lb). pose proof (It _ _ _ E) as [-> Az]. destruct (proj2 (asks_seen b i) (conj Sa Lb)) as [As Nu]. exists b, (S (p - at_ l1) =? z - at_ l1), (goes fin g). split; [|auto].
    apply used_seen. exists l1, (ExUses (Some m) r (at_ l1) z fin g), l2. split; [exact E|]. split; [lia|]. cbn [use_octs]. apply octs_nth. split; [lia|]. unfold named. unfold Claim in C. now rewrite C.
Qed.
(** What is open: an octet was used for a message of which the client says
    nothing, or that it says begins where nginx has begun none. *)
Theorem vague_seen : OC.Unsure t <-> exists l1 m r a z fin g l2, l = l1 ++ ExUses m r a z fin g :: l2 /\ a < z /\ (named l m = OC.Unsaid \/ exists b, named l m = OC.ForAsk b /\ ~ OC.asks t b).
Proof.
  destruct (hist_turn _ _ _ _ (Tu He) H Lj) as [It _]. split.
  - intros (p & k0 & b & x & N & Q). apply used_seen in N as (l1 & ev & l2 & E & Lp & N). destruct ev as [| | | |m r a z fin g|a z| | |]; cbn [use_octs] in N; try (destruct (p - at_ l1); discriminate N); apply octs_nth in N as (Lz & [= -> _ _]).
    + pose proof (It _ _ _ E) as [-> Az]. exists l1, m, r, (at_ l1), z, fin, g, l2. split; [exact E|]. split; [lia|exact Q].
    + destruct Q as [Q|(b0 & Q & _)]; discriminate Q.
  - intros (l1 & m & r & a & z & fin & g & l2 & E & Lz & Q). pose proof (It _ _ _ E) as [-> Az]. exists (at_ l1), (named l m), (true && (1 =? z - at_ l1)), (goes fin g). split; [|exact Q].
    apply used_seen. exists l1, (ExUses m r (at_ l1) z fin g), l2. split; [exact E|]. split; [lia|]. cbn [use_octs]. apply octs_nth. rewrite Nat.sub_diag. split; [lia|reflexivity].
Qed.
End AT.
End WORLD.
