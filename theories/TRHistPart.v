(** * SD-2.0-X-A: which clauses of the core a past mechanism breaks

    That a proof uses [k_line] alone does not say that the other clauses
    hold.  Here they are looked at one by one, in the executions of
    [TRHistEx].

    - [core_parts]: the core is its seven clauses;
    - [others_right]: a test for the six besides [k_line], on the facts of
      one connection.  Two of them, [k_cross] and [k_kind], are of what an
      intermediary relays, and hold of one connection always;
    - [only_line]: eight executions, where the request or the response is
      cut elsewhere, break [k_line] and nothing else, so without it the
      core would hold of them.  This is said of the executions as they
      stand, not that they end where the core first fails;
    - [queue_run], [queue_answer]: the server has two requests in one, the
      client goes on, and is given for its third request the answer to its
      second.  That breaks [k_answer] too, whatever [k_line] says.

      The other five hold ([queue_five]).

    So [k_line] cannot be left out.  [k_answer] sees the last execution by
    itself, but so does [k_line]: that [k_answer] is needed too is not
    shown here. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFDuplexEx HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx QARead QARecv QAKeep QABound TREnds TRBook TRSurplusEx TRCommon TRHop TRHistMech TRHistEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Claim_ := (@Claim nat bool).

(** ** The clauses, each by itself *)
Section Parts.
Context {E L : Type}.
Variable P : @fact E L -> Prop.
Definition P_line : Prop := forall c d, P (Says c) -> P (Says d) -> Meet c d -> Agree c d.
Definition P_answer : Prop := forall m q c d x y, P (Answers m q) -> P (Says c) -> P (Says d) -> c_at c = m -> c_at d = q -> Some_unit c -> Some_unit d -> c_who c = Some x -> c_who d = Some y -> x = y.
Definition P_cross : Prop := forall m q r q', P (Answers m q) -> P (Relays m r) -> P (Answers r q') -> ~ P (Own q') /\ forall q0, P (Relays q' q0) -> q0 = q.
Definition P_stray : Prop := forall m c, P (Stray m) -> P (Says c) -> c_at c = m -> Some_unit c -> c_who c = None.
Definition P_kind : Prop := forall m r c d, P (Relays m r) -> P (Says c) -> P (Says d) -> c_at c = m -> c_at d = r -> Some_unit c -> Some_unit d -> c_last c = true -> c_last d = true.
Definition P_life : Prop := forall c d x, P (Says c) -> P (Says d) -> c_who c = Some x -> c_who d = Some x -> c_line c = c_line d -> Some_unit c -> Some_unit d -> c_last c = true -> c_from d <= c_from c.
Definition P_out : Prop := forall m b b', P (Exits m b) -> P (Exits m b') -> b = b'.
Definition Others : Prop := P_answer /\ P_cross /\ P_stray /\ P_kind /\ P_life /\ P_out.
Theorem core_parts : Core P <-> P_line /\ Others.
Proof. split; [intros [A B C D F G H]; exact (conj A (conj B (conj C (conj D (conj F (conj G H))))))|intros (A & B & C & D & F & G & H); constructor; assumption]. Qed.
Corollary line_alone : ~ Core P -> Others -> ~ P_line.
Proof. intros N O A. apply N, core_parts. auto. Qed.
End Parts.

(** ** The test *)
Definition answerb (t : list xev) : bool := forallb (fun x : HFXRun.rinst * bool * bool => let '(g, _, _) := x in match nth_error (bk_back (book_of t)) (ri_at g) with
  | Some (Some (a, _)) => forallb (fun f : nat * nat * nat * bool * bool => let '(i, b, z, _, _) := f in negb ((b =? ri_at g) && (b <? z)) || forallb (fun j => match nth_error (begun t) j with Some y => negb ((qi_at y =? a) && (0 <? len (qi_text y))) || (i =? j) | None => true end) (seq 0 (len (begun t)))) (files_ t)
  | _ => true end) (gives_ t).
Definition strayb (t : list xev) : bool := forallb (fun x : HFXRun.rinst * bool * bool => let '(g, _, _) := x in match nth_error (bk_back (book_of t)) (ri_at g) with
  | Some None => forallb (fun f : nat * nat * nat * bool * bool => let '(_, b, z, _, _) := f in negb ((b =? ri_at g) && (b <? z))) (files_ t)
  | _ => true end) (gives_ t).
Definition lifeb (t : list xev) : bool := forallb (fun f : nat * nat * nat * bool * bool => let '(i, a, z, l, _) := f in forallb (fun f' : nat * nat * nat * bool * bool => let '(i', a', z', _, _) := f' in negb ((i =? i') && l && (a <? z) && (a' <? z')) || (a' <=? a)) (files_ t)) (files_ t).
Definition exits_ (t : list xev) : list (nat * bool) := flat_map (fun x : HFXRun.rinst * bool * bool => let '(g, l, s) := x in if l then [(ri_at g, s)] else []) (gives_ t) ++ flat_map (fun f : nat * nat * nat * bool * bool => let '(_, a, z, l, s) := f in if l && (a <? z) then [(a, s)] else []) (files_ t).
Definition outb (t : list xev) : bool := forallb (fun x => forallb (fun y => negb (fst x =? fst y) || Bool.eqb (snd x) (snd y)) (exits_ t)) (exits_ t).
Lemma exits_there t m b : Wire t (Exits m b) -> exists a, m = (false, a) /\ In (a, b) (exits_ t).
Proof.
  intros W. unfold exits_. inversion W as [| | | | | |g s I|i a z s I L]; subst; eexists; (split; [reflexivity|]); apply in_or_app; [left|right]; apply in_flat_map; [exists (g, true, b)|exists (i, a, z, true, b)]; (split; [exact I|]); [now left|].
  cbn beta iota. rewrite (proj2 (Nat.ltb_lt _ _) L). now left.
Qed.
Lemma who_files t c x : Wire t (Says c) -> c_who c = Some x -> c_line c = false -> exists a z f s, In (x, a, z, f, s) (files_ t) /\ c = Claim_ (Some x) false a z Whole f.
Proof. intros W H L. inversion W; subst c; cbn in *; try discriminate. injection H as ->. eauto 6. Qed.
Lemma who_begun t c x : Wire t (Says c) -> c_who c = Some x -> c_line c = true -> exists y, nth_error (begun t) x = Some y /\ c_from c = qi_at y /\ c_to c = qi_at y + len (qi_text y).
Proof. intros W H L. inversion W; subst c; cbn in *; try discriminate. injection H as ->. eauto. Qed.
Theorem answer_right t : answerb t = true -> P_answer (Wire t).
Proof.
  intros A. unfold answerb in A. rewrite forallb_forall in A.
  intros m q c d x y Wa Wc Wd Ec Ed Sc Sd Xc Xd. unfold Some_unit, c_at in *. revert Ec Ed. inversion Wa as [| | | |g l s a n I N| | |]. subst m q. intros Ec Ed. injection Ec as Lc Fc. injection Ed as Ld Fd. destruct (who_files _ _ _ Wc Xc Lc) as (b & z & f & s' & J & ->). destruct (who_begun _ _ _ Wd Xd Ld) as (y0 & Y & Y1 & Y2). cbn in Fc, Sc. specialize (A _ I). cbn beta iota in A. rewrite N in A. rewrite forallb_forall in A. specialize (A _ J). cbn beta iota in A.
  subst b. rewrite Nat.eqb_refl, (proj2 (Nat.ltb_lt _ _) Sc) in A. cbn [andb negb orb] in A. rewrite forallb_forall in A. specialize (A y ltac:(apply in_seq; split; [lia|apply nth_error_Some; congruence])). rewrite Y in A.
  assert (K1 : qi_at y0 = a) by congruence. assert (K2 : 0 < len (qi_text y0)) by lia. rewrite (proj2 (Nat.eqb_eq _ _) K1), (proj2 (Nat.ltb_lt _ _) K2) in A. cbn in A. now apply Nat.eqb_eq.
Qed.
(** The five besides [k_line] and [k_answer]. *)
Definition Five {E L : Type} (P : @fact E L -> Prop) : Prop := P_cross P /\ P_stray P /\ P_kind P /\ P_life P /\ P_out P.
Theorem five_right t : strayb t && lifeb t && outb t = true -> Five (Wire t).
Proof.
  rewrite !andb_true_iff. intros ((A & F) & O). unfold strayb in A. rewrite forallb_forall in A. repeat split.
  - intros X. inversion H0.
  - intros q0 X. inversion H0.
  - intros m c Ws Wc Ec Sc. unfold Some_unit, c_at in *. revert Ec. inversion Ws as [| | | | |g l s I N| |]. subst m. intros Ec. injection Ec as Lc Fc. destruct (c_who c) as [x|] eqn:X; [exfalso|reflexivity]. destruct (who_files _ _ _ Wc X Lc) as (b & z & f & s' & J & ->). cbn in Fc, Sc.
    specialize (A _ I). cbn beta iota in A. rewrite N, forallb_forall in A. specialize (A _ J). cbn beta iota in A. subst b. rewrite Nat.eqb_refl, (proj2 (Nat.ltb_lt _ _) Sc) in A. discriminate A.
  - intros m r c d X. inversion X.
  - intros c d x Wc Wd Xc Xd El Sc Sd La. unfold Some_unit in *. destruct (c_line c) eqn:Lc.
    + destruct (who_begun _ _ _ Wc Xc Lc) as (y & Y & -> & _). destruct (who_begun _ _ _ Wd Xd (eq_sym El)) as (y' & Y' & -> & _). replace y' with y by congruence. lia.
    + destruct (who_files _ _ _ Wc Xc Lc) as (a & z & f & s & J & ->). destruct (who_files _ _ _ Wd Xd (eq_sym El)) as (a' & z' & f' & s' & J' & ->). cbn in *. subst f. unfold lifeb in F. rewrite forallb_forall in F. specialize (F _ J). cbn beta iota in F. rewrite forallb_forall in F. specialize (F _ J'). cbn beta iota in F.
      rewrite Nat.eqb_refl, (proj2 (Nat.ltb_lt _ _) Sc), (proj2 (Nat.ltb_lt _ _) Sd) in F. cbn in F. now apply Nat.leb_le.
  - intros m b b' W W'. destruct (exits_there _ _ _ W) as (a & -> & I). destruct (exits_there _ _ _ W') as (a' & [= <-] & I'). unfold outb in O. rewrite forallb_forall in O. specialize (O _ I). cbn beta in O. rewrite forallb_forall in O. specialize (O _ I'). cbn [fst snd] in O. rewrite Nat.eqb_refl in O. now apply Bool.eqb_true_iff.
Qed.
Theorem others_right t : answerb t && (strayb t && lifeb t && outb t) = true -> Others (Wire t).
Proof. intros H. apply andb_true_iff in H as [A B]. exact (conj (answer_right _ A) (five_right _ B)). Qed.

(** ** Eight executions: [k_line], and nothing else *)
Definition Only_line (t : list xev) : Prop := ~ P_line (Wire t) /\ Others (Wire t).
Lemma only_ t : ~ Core (Wire t) -> answerb t && (strayb t && lifeb t && outb t) = true -> Only_line t.
Proof. intros N H. pose proof (others_right _ H) as O. split; [exact (line_alone _ N O)|exact O]. Qed.
Theorem only_line : Only_line unread /\ Only_line pause_ /\ Only_line radix_ /\ Only_line beyond_ /\ Only_line head_ /\ Only_line interim_ /\ Only_line over_ /\ Only_line split_.
Proof.
  refine (conj (only_ _ _ _) (conj (only_ _ _ _) (conj (only_ _ _ _) (conj (only_ _ _ _) (conj (only_ _ _ _) (conj (only_ _ _ _) (conj (only_ _ _ _) (only_ _ _ _)))))))); try (vm_compute; reflexivity).
  - destruct unread_run as (b & R). exact (length_unread _ _ (rrun_links _ _ _ _ _ _ R) unread_is).
  - destruct pause_run as (b & R). exact (pause _ _ (rrun_links _ _ _ _ _ _ R) pause_is).
  - destruct radix_run as (b & R). exact (radix _ _ (rrun_links _ _ _ _ _ _ R) radix_is).
  - destruct beyond_run as (b & R). exact (beyond _ _ (rrun_links _ _ _ _ _ _ R) beyond_is).
  - exact (head_length _ head_is).
  - exact (interim_open _ interim_is).
  - exact (read_past _ over_is).
  - exact (second_inside _ split_is).
Qed.

(** ** Where it has gone on to the answers *)
Definition n_a := len t5. Definition n_b := len gb. Definition n_r := len ok3.
Definition a0 := mkRinst 0 0 ok3_r ok3 0. Definition a1 := mkRinst 1 0 ok3_r ok3 n_r. Definition a2 := mkRinst 2 0 ok3_r ok3 (n_r + n_r).
Definition queue_ : list xev := [XcStart 0 p5 t5 0; XcWrite t5; XcStart 1 qb gb n_a; XcWrite gb; XcStart 2 qb gb (n_a + n_b); XcWrite gb; XsArrive (t5 ++ gb ++ gb);
  XsTake 0 (Took (bare p5)) 0 n5 Reading false; XsTake 1 (Took qb) n5 n_a Reading false; XsTake 2 (Took qb) n_a (n_a + n_b) Reading false; XsTake 3 (Took qb) (n_a + n_b) (n_a + n_b + n_b) Reading false;
  XsAnswer 0 [a0] false; XsWrite ok3; XsAnswer 1 [a1] false; XsWrite ok3; XsAnswer 2 [a2] false; XsWrite ok3; XcArrive (ok3 ++ ok3 ++ ok3);
  XcRead 0 ok3_r 0 n_r true MSend; XcRead 1 ok3_r n_r (n_r + n_r) true MSend; XcRead 2 ok3_r (n_r + n_r) (n_r + n_r + n_r) true MSend].
Lemma ok3_post : RspOctets rstrict (B "POST") ok3 ok3_r CKeep. Proof. apply rsp_text. vm_compute. reflexivity. Qed.
Theorem queue_run : exists b, RRun (kstd cl2) no_content cl2 px queue_ b.
Proof.
  pose proof ok3_post as Okp. pose proof ok3_text as Okg. unfold queue_. begin_ (kstd cl2) no_content cl2 px. go (XcStart 0 p5 t5 0). go (XcWrite t5). go (XcStart 1 qb gb n_a). go (XcWrite gb). go (XcStart 2 qb gb (n_a + n_b)). go (XcWrite gb). go (XsArrive (t5 ++ gb ++ gb)).
  go (XsTake 0 (Took (bare p5)) 0 n5 Reading false); [take_ ltac:(heads p5)|]. go (XsTake 1 (Took qb) n5 n_a Reading false); [take_ ltac:(heads qb)|].
  go (XsTake 2 (Took qb) n_a (n_a + n_b) Reading false); [take_ ltac:(heads qb)|]. go (XsTake 3 (Took qb) (n_a + n_b) (n_a + n_b + n_b) Reading false); [take_ ltac:(heads qb)|].
  go (XsAnswer 0 [a0] false). go (XsWrite ok3). go (XsAnswer 1 [a1] false). go (XsWrite ok3). go (XsAnswer 2 [a2] false). go (XsWrite ok3). go (XcArrive (ok3 ++ ok3 ++ ok3)).
  go (XcRead 0 ok3_r 0 n_r true MSend); [hears p5 CKeep (ok3 ++ ok3) ltac:(cbn [kr_read kstd c_end c_in]; apply (says_text _ _ ok3); [vm_compute; reflexivity|exact ok3_post])|].
  go (XcRead 1 ok3_r n_r (n_r + n_r) true MSend); [hears qb CKeep ok3 ltac:(cbn [kr_read kstd c_end c_in]; apply (says_text _ _ ok3); [vm_compute; reflexivity|exact ok3_text])|].
  go (XcRead 2 ok3_r (n_r + n_r) (n_r + n_r + n_r) true MSend); [hears qb CKeep (@nil byte) ltac:(cbn [kr_read kstd c_end c_in]; apply (says_text _ _ ok3); [vm_compute; reflexivity|exact ok3_text])|]. done_.
Qed.
Theorem queue_answer : ~ P_answer (Wire queue_).
Proof.
  intros A. assert (Q : 2 = 1); [|discriminate Q].
  refine (A (false, n_r + n_r) (true, n_a) (Claim_ (Some 2) false (n_r + n_r) (n_r + n_r + n_r) Whole true) (Claim_ (Some 1) true n_a (n_a + n_b) Whole true) 2 1 _ _ _ eq_refl eq_refl _ _ eq_refl eq_refl).
  - apply (W_for queue_ a2 true false n_a n_b); vm_compute; tauto.
  - apply (W_file queue_ 2 (n_r + n_r) (n_r + n_r + n_r) true false). vm_compute. tauto.
  - exact (W_req queue_ 1 (mkQinst 1 qb gb n_a) eq_refl).
  - apply Nat.ltb_lt. vm_compute. reflexivity.
  - apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
Theorem queue_line : ~ P_line (Wire queue_).
Proof.
  intros A. assert (T : In (0, n5, true) (bk_got (book_of queue_))) by (vm_compute; tauto).
  destruct (A _ _ (W_got queue_ queue_ [] 0 n5 true (eq_sym (app_nil_r _)) T) (W_req queue_ 0 (mkQinst 0 p5 t5 0) eq_refl)) as (_ & _ & _ & H & _); [split; [reflexivity|]; apply Nat.ltb_lt; vm_compute; reflexivity|].
  destruct (H eq_refl) as [K _]. apply Nat.leb_le in K. vm_compute in K. discriminate K.
Qed.
Theorem queue_five : Five (Wire queue_).
Proof. apply five_right. vm_compute. reflexivity. Qed.
