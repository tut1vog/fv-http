(** * SD-2.0-X-A: a response made for another request, and [k_answer] alone

    Of a past mechanism (PH-42) it is known that a server answered the
    requests of one connection at once and wrote the responses in another
    order, so that one client was given what was made for another.  In
    [HXOrder] an execution says for which request a response was made, and
    here the facts of a connection are read with that:

    - [Sourced t]: the facts of [TRHop.Wire], but [Answers] and [Stray] are
      by [HXOrder.Made], what the server did, and not by the place of the
      response;
    - [five_kept], [line_kept]: the five other clauses do not depend on the
      source as long as every response was made for some request;
    - [answer_alone]: in [crossed_half], [crossed], [alike_half] and
      [alike] [k_answer] is broken and the five others hold.  So [k_answer]
      cannot be left out;
    - [turn_core]: in [straight] and [ahead], where each response goes to
      its own request, the core holds, in whichever order the responses
      were made;
    - [credited]: in any execution, a response made for one request and
      credited to another breaks the core; [credited_d]: and it is a
      [D_attribution] of [TRDesync], which does not know the core, for the
      deeds [deeds_s] with the same source;
    - [order_desync]: so each of the four is an execution with a desync
      that only [k_answer] sees; [order_fine]: in the other two there is
      none;
    - [source_kept]: no source is lost, also of a response given before
      the request's content is in;
    - [same_seen], [no_judge]: of two executions with the same events on
      both ends one is a desync and the other is not, so no judge that
      sees only these is right of all; [same_seen_once], [no_judge_once]:
      also if both are under the one rule that allows any order;
    - [place_blind]: read by the place alone, the four have nothing wrong;
      it is the source that tells.

    These executions let the server answer in any order
    ([HXOrder.each_once]), which RFC 9112 §9.3.2 does not allow. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFDuplexEx HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QABound TREnds TRBook TRSurplusEx TRCommon TRHop TRDesync TRCheck TRHistPart HXWrite HXReply HFExpectConnEx HXPledge HXFinal HXFinalEx HXOrder HXOrderEx.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Claim_ := (@Claim nat bool).

(** ** The facts, with the source *)
Definition of_source (f : @fact nat bool) : bool := match f with Answers _ _ | Stray _ => true | _ => false end.
Inductive Sourced (t : list oev) : @fact nat bool -> Prop :=
| S_wire f : of_source f = false -> Wire (wire t) f -> Sourced t f
| S_for g j k : Made t g (Some j) -> nth_error (takes (wire t)) j = Some k -> Sourced t (Answers (false, ri_at g) (true, tk_from k))
| S_none g : Made t g None -> Sourced t (Stray (false, ri_at g))
| S_early g cl f t1 t2 : t = t1 ++ OEv (HEarly g cl f) :: t2 -> nth_error (takes (wire t)) (ri_group g) = None -> Sourced t (Answers (false, ri_at g) (true, bk_pos (book_of (wire t1)))).
(** No source is lost: whatever a response was made for, there is a fact
    of it.  One given before the content is about the request the server
    is reading; until that one is taken, its place is where reading it
    began. *)
Theorem source_kept hd g o c d t x r v : ORun hd g o c d t x -> Made t r v -> match v with Some _ => exists q, Sourced t (Answers (false, ri_at r) q) | None => Sourced t (Stray (false, ri_at r)) end.
Proof.
  intros R M. destruct v as [j|]; [|now apply S_none]. destruct M as (j' & b & I & E). destruct b; [|discriminate E]. injection E as <-.
  destruct (nth_error (takes (wire t)) j) as [k|] eqn:N; [eexists; refine (S_for _ _ _ _ _ N); exists j, true; auto|].
  destruct (source_asked _ _ _ _ _ _ _ _ _ _ R I) as [(a & L & _)|(_ & -> & t1 & cl & f & t2 & y1 & q & E & _)]; [|eexists; exact (S_early _ _ _ _ _ _ E N)].
  exfalso. destruct (reply_nums _ _ _ _ _ (hrun_strip _ _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ _ R)))) as (_ & _ & Lg & _). fold (wire t) in Lg. rewrite <- Lg in L. apply nth_error_None in N. assert (Lt : j < len (map tk_entry (takes (wire t)))) by (apply nth_error_Some; congruence). rewrite length_map in Lt. lia.
Qed.
(** And there is such a response: given, read, and its request never taken. *)
Theorem early_kept : exists t x r q, ORun hstd (ghf cl2 HFExpectConnEx.oe) in_order cl2 HFExpectConnEx.oe t x /\ In r (gens (wire t)) /\ takes (wire t) = [] /\ Sourced t (Answers (false, ri_at r) q).
Proof.
  destruct early_agreed as (t & b & R & E & _). destruct (std_order _ _ _ _ _ _ R) as (x & Rx & _). assert (W : wire (sourced t) = HXFinalEx.early_run) by (unfold wire; now rewrite plain_sourced).
  assert (I : exists r, In r (gens (wire (sourced t)))) by (rewrite W; eexists; vm_compute; now left). destruct I as (r & I). exists (sourced t), x, r.
  assert (T : takes (wire (sourced t)) = []) by (rewrite W; vm_compute; reflexivity).
  destruct (proj1 (source_some _ _ _ _ _ _ _ _ Rx) I) as (v & M). pose proof (source_kept _ _ _ _ _ _ _ _ _ Rx M) as K. destruct v as [j|]; [destruct K as (q & K); exists q; auto|].
  exfalso. destruct M as (j & b' & J & Eb). destruct b'; [discriminate Eb|]. destruct (source_asked _ _ _ _ _ _ _ _ _ _ Rx J) as [(a & L & _)|(X & _)]; [|discriminate X].
  assert (Lg : map tk_entry (takes (wire (sourced t))) = s_log (snd (o_two x))) by exact (proj1 (proj2 (proj2 (reply_nums _ _ _ _ _ (hrun_strip _ _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ _ Rx))))))). rewrite T in Lg. cbn in Lg. rewrite <- Lg in L. destruct j; discriminate L.
Qed.
(** Nothing given before the content. *)
Definition no_early (t : list oev) : bool := forallb (fun e => match e with OEv (HEarly _ _ _) => false | _ => true end) t.
Lemma none_early t t1 g cl f t2 : no_early t = true -> t <> t1 ++ OEv (HEarly g cl f) :: t2.
Proof. intros N ->. unfold no_early in N. rewrite forallb_app in N. cbn in N. rewrite andb_false_r in N. discriminate N. Qed.
Lemma sourced_says t c : Sourced t (Says c) <-> Wire (wire t) (Says c).
Proof. split; [intros H; now inversion H|now constructor]. Qed.
Lemma sourced_exits t m b : Sourced t (Exits m b) <-> Wire (wire t) (Exits m b).
Proof. split; [intros H; now inversion H|now constructor]. Qed.
Theorem line_kept t : P_line (Wire (wire t)) <-> P_line (Sourced t).
Proof. unfold P_line. split; intros H c d; [rewrite !sourced_says; apply H|specialize (H c d); rewrite !sourced_says in H; exact H]. Qed.
Theorem five_kept t : (forall g, ~ Made t g None) -> Five (Wire (wire t)) -> Five (Sourced t).
Proof.
  intros N (_ & _ & F & O). assert (Re : forall m r, ~ Sourced t (Relays m r)) by (intros m r H; inversion H as [f _ W| | |]; subst; inversion W). split; [|split; [|split]].
  - intros m q r _ R. destruct (Re _ _ R).
  - intros m c S. inversion S as [f E W| |g M|]; subst; [discriminate E|destruct (N _ M)].
  - intros c d x. rewrite !sourced_says. apply F.
  - intros m b b'. rewrite !sourced_exits. apply O.
Qed.

(** ** What is broken, and what holds *)
Definition Only_answer (t : list oev) : Prop := ~ P_answer (Sourced t) /\ P_line (Sourced t) /\ Five (Sourced t).
Definition asked_all (t : list oev) : bool := forallb (fun x => snd (snd x)) (flat_map ev_made t).
Lemma asked_right t : asked_all t = true -> forall g, ~ Made t g None.
Proof. unfold asked_all. rewrite forallb_forall. intros A g (j & b & I & E). specialize (A _ I). cbn in A. subst b. discriminate E. Qed.
(** A response of one request, credited to another. *)
Lemma answer_broken t g j i z f s k y y' : Made t g (Some j) -> nth_error (takes (wire t)) j = Some k -> In (i, ri_at g, z, f, s) (files_ (wire t)) -> ri_at g < z ->
  nth_error (begun (wire t)) j = Some y -> qi_at y = tk_from k -> 0 < len (qi_text y) -> i <> j -> y' = y -> ~ P_answer (Sourced t).
Proof.
  intros M T F L B E P N _ A. apply N. refine (A _ _ (Claim_ (Some i) false (ri_at g) z Whole f) (Claim_ (Some j) true (qi_at y) (qi_at y + len (qi_text y)) Whole true) i j (S_for t g j k M T) _ _ eq_refl _ L _ eq_refl eq_refl).
  - apply sourced_says. exact (W_file _ _ _ _ _ _ F).
  - apply sourced_says. exact (W_req _ _ _ B).
  - unfold c_at. cbn. now rewrite E.
  - unfold Some_unit. cbn. lia.
Qed.
(** The facts by place are those of an execution of HF. *)
Definition fine (t : list xev) : bool := boundaryb t && hopb t && endsb t && forallb (fun g => ri_at g <? stop g) (gens t).
Lemma fine_core c d t x : ORun hstd (ghf c d) in_order c d t x -> fine (wire t) = true -> Core (Wire (wire t)).
Proof.
  intros R. unfold fine. rewrite !andb_true_iff, forallb_forall. intros (((B & H) & E) & G). apply order_std, hrun_strip, reply_hf, run_embeds in R. apply (hop_is _ _ _ (solid_std _) _ _ R).
  split; [now apply boundaryb_iff|]. split; [now apply hopb_right|]. apply endsb_right; [exact E|]. intros g I. apply Nat.ltb_lt. exact (G _ I).
Qed.
(** The same octets with each response made for the request in whose turn
    it is written. *)
Definition own1 (p : response * bytes) : list oev := before2 ++ OMake 0 (ent 0) [p] :: turn 0 0 p 0.
Definition own2 (p p' : response * bytes) : list oev := own1 p ++ OMake 1 (ent 1) [p'] :: turn 1 1 p' (len (snd p)).
Theorem own1_b : exists x, ORun hstd g0 in_order cl2 origin2 (own1 pb) x.
Proof. obefore in_order. om 0 (ent 0) [pb]. ot 0 0 qa pb 0. done. Qed.
Theorem own1_a : exists x, ORun hstd g0 in_order cl2 origin2 (own1 pa) x.
Proof. obefore in_order. om 0 (ent 0) [pa]. ot 0 0 qa pa 0. done. Qed.
Theorem own2_ba : exists x, ORun hstd g0 in_order cl2 origin2 (own2 pb pa) x.
Proof. obefore in_order. om 0 (ent 0) [pb]. ot 0 0 qa pb 0. om 1 (ent 1) [pa]. ot 1 1 qb pa (len t502). done. Qed.
Theorem place_blind : Core (Wire (wire crossed_half)) /\ Core (Wire (wire crossed)) /\ Core (Wire (wire alike_half)) /\ Core (Wire (wire alike)).
Proof.
  split; [|split; [|split]].
  - replace (wire crossed_half) with (wire (own1 pb)) by (vm_compute; reflexivity). destruct own1_b as (x & R). apply (fine_core _ _ _ _ R). vm_compute. reflexivity.
  - replace (wire crossed) with (wire (own2 pb pa)) by (vm_compute; reflexivity). destruct own2_ba as (x & R). apply (fine_core _ _ _ _ R). vm_compute. reflexivity.
  - replace (wire alike_half) with (wire (own1 pa)) by (vm_compute; reflexivity). destruct own1_a as (x & R). apply (fine_core _ _ _ _ R). vm_compute. reflexivity.
  - replace (wire alike) with (wire alike_own) by (vm_compute; reflexivity). destruct alike_own_run as (x & R). apply (fine_core _ _ _ _ R). vm_compute. reflexivity.
Qed.
Lemma only_answer_ t : Core (Wire (wire t)) -> asked_all t = true -> ~ P_answer (Sourced t) -> Only_answer t.
Proof. intros C A N. apply core_parts in C as (L & _ & O). split; [exact N|]. split; [now apply line_kept|apply five_kept; [exact (asked_right _ A)|exact O]]. Qed.
(** In each, what was made for the second request is had for an answer to
    the first. *)
Lemma second_first t p : In (resp 0 p 0, (1, true)) (flat_map ev_made t) -> nth_error (takes (wire t)) 1 = Some (mkTaking 1 (Took qb) (len ga) (len ga + len gb)) -> In (0, 0, len (snd p), true, false) (files_ (wire t)) -> 0 < len (snd p) ->
  nth_error (begun (wire t)) 1 = Some (mkQinst 1 qb gb (len ga)) -> ~ P_answer (Sourced t).
Proof.
  intros M T F L B. refine (answer_broken t (resp 0 p 0) 1 0 _ _ _ _ _ _ _ T F L B eq_refl _ _ eq_refl); [exists 1, true; auto|apply Nat.ltb_lt; vm_compute; reflexivity|discriminate].
Qed.
Theorem answer_alone : Only_answer crossed_half /\ Only_answer crossed /\ Only_answer alike_half /\ Only_answer alike.
Proof.
  destruct place_blind as (C1 & C2 & C3 & C4). refine (conj (only_answer_ _ C1 _ (second_first _ pb _ _ _ _ _)) (conj (only_answer_ _ C2 _ (second_first _ pb _ _ _ _ _)) (conj (only_answer_ _ C3 _ (second_first _ pa _ _ _ _ _)) (only_answer_ _ C4 _ (second_first _ pa _ _ _ _ _)))));
    first [vm_compute; reflexivity | vm_compute; tauto | apply Nat.ltb_lt; vm_compute; reflexivity].
Qed.

(** ** Each to its own *)
Definition ownb (t : list oev) : bool := no_early t && forallb (fun x : rinst * (nat * bool) => let '(g, (j, b)) := x in b && match nth_error (takes (wire t)) j with
  | Some k => forallb (fun f : nat * nat * nat * bool * bool => let '(i, a, z, _, _) := f in negb ((a =? ri_at g) && (a <? z)) || forallb (fun n => match nth_error (begun (wire t)) n with Some y => negb ((qi_at y =? tk_from k) && (0 <? len (qi_text y))) || (i =? n) | None => true end) (seq 0 (len (begun (wire t))))) (files_ (wire t))
  | None => true end) (flat_map ev_made t).
Lemma own_answer t : ownb t = true -> asked_all t = true /\ P_answer (Sourced t).
Proof.
  unfold ownb, asked_all. rewrite andb_true_iff, !forallb_forall. intros [Ne A]. split; [intros [g [j b]] I; specialize (A _ I); cbn in A |- *; now apply andb_true_iff in A as [A _]|].
  intros m q c d x y Wa Wc Wd Ec Ed Sc Sd Xc Xd. rewrite sourced_says in Wc, Wd. unfold Some_unit, c_at in *. revert Ec Ed. inversion Wa as [f E W|g j k (j' & b & I & E) T| |g cl f t1 t2 E]; subst; [discriminate E| |destruct (none_early _ _ _ _ _ _ Ne eq_refl)]. intros Ec Ed. injection Ec as Lc Fc. injection Ed as Ld Fd.
  destruct b; [|discriminate E]. injection E as <-. destruct (who_files _ _ _ Wc Xc Lc) as (a & z & f & s & J & ->). destruct (who_begun _ _ _ Wd Xd Ld) as (y0 & Y & Y1 & Y2). cbn in Fc, Sc. subst a.
  specialize (A _ I). cbn beta iota in A. cbn [andb] in A. rewrite T, forallb_forall in A. specialize (A _ J). cbn beta iota in A. rewrite Nat.eqb_refl, (proj2 (Nat.ltb_lt _ _) Sc) in A. cbn [andb negb orb] in A. rewrite forallb_forall in A.
  specialize (A y ltac:(apply in_seq; split; [lia|apply nth_error_Some; congruence])). rewrite Y, (proj2 (Nat.eqb_eq _ _) (eq_trans (eq_sym Y1) Fd)), (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : 0 < len (qi_text y0))) in A. cbn in A. now apply Nat.eqb_eq.
Qed.
Lemma own_core c d t x : ORun hstd (ghf c d) in_order c d t x -> fine (wire t) = true -> ownb t = true -> Core (Sourced t).
Proof.
  intros R F O. pose proof (fine_core _ _ _ _ R F) as C. apply core_parts in C as (L & _ & V). destruct (own_answer _ O) as [A P]. apply core_parts. split; [now apply line_kept|]. split; [exact P|]. apply five_kept; [exact (asked_right _ A)|exact V].
Qed.
Theorem turn_core : Core (Sourced straight) /\ Core (Sourced ahead) /\ Core (Sourced alike_own).
Proof.
  split; [|split]; [destruct straight_run as (x & R)|destruct ahead_run as (x & R)|destruct alike_own_run as (x & R)]; apply (own_core _ _ _ _ R); vm_compute; reflexivity.
Qed.
(** The same events on both ends, and only the source differs. *)
Corollary source_tells : wire alike = wire alike_own /\ Core (Sourced alike_own) /\ ~ Core (Sourced alike).
Proof. split; [vm_compute; reflexivity|]. split; [exact (proj2 (proj2 turn_core))|]. intros C. apply core_parts in C as (_ & A & _). exact (proj1 (proj2 (proj2 (proj2 answer_alone))) A). Qed.
Theorem credited t g j i k y : Made t g (Some j) -> Credited t g i -> ri_text g <> [] -> i <> j ->
  nth_error (takes (wire t)) j = Some k -> nth_error (begun (wire t)) j = Some y -> qi_text y <> [] -> qi_at y = tk_from k -> ~ Core (Sourced t).
Proof.
  intros M (r & f & m & I) T N K Y Ne E C. apply core_parts in C as (_ & A & _). revert A.
  refine (answer_broken t g j i (ri_at g + len (ri_text g)) f (switched m) k y y M K _ _ Y E _ N eq_refl).
  - unfold files_. apply in_flat_map. eexists. split; [exact I|now left].
  - destruct (ri_text g); [now destruct T|cbn; lia].
  - destruct (qi_text y); [now destruct Ne|cbn; lia].
Qed.

(** ** The desync, by what was done *)
Definition of_maker (d : deed bool) : bool := match d with Made_at _ _ | Made_unasked _ => true | _ => false end.
Inductive deeds_s (t : list oev) : deed bool -> Prop :=
| E_wire d : of_maker d = false -> deeds1 (wire t) d -> deeds_s t d
| E_made g j k : Made t g (Some j) -> nth_error (takes (wire t)) j = Some k -> deeds_s t (Made_at (false, ri_at g) (true, tk_from k))
| E_none g : Made t g None -> deeds_s t (Made_unasked (false, ri_at g))
| E_early g cl f t1 t2 : t = t1 ++ OEv (HEarly g cl f) :: t2 -> nth_error (takes (wire t)) (ri_group g) = None -> deeds_s t (Made_at (false, ri_at g) (true, bk_pos (book_of (wire t1)))).
(** Both ends have the [j]-th request at one place. *)
Theorem credited_d t g j i k y : Made t g (Some j) -> Credited t g i -> ri_text g <> [] -> i <> j ->
  nth_error (takes (wire t)) j = Some k -> nth_error (begun (wire t)) j = Some y -> qi_at y = tk_from k -> D_attribution (deeds_s t).
Proof.
  intros M (r & f & m & I) T N K Y E. refine (DA_other _ _ _ _ _ (E_made _ _ _ _ M K) _ _ (fun X => N (eq_sym X))).
  - apply E_wire; [reflexivity|]. rewrite <- E. exact (H_asked _ _ _ Y).
  - apply E_wire; [reflexivity|]. refine (H_used _ i (ri_at g) (ri_at g + len (ri_text g)) f (switched m) _ _ _); [|destruct (ri_text g); [now destruct T|cbn; lia]].
    unfold files_. apply in_flat_map. eexists. split; [exact I|now left].
Qed.
Definition Alone (t : list oev) : Prop := (exists x, ORun hstd g0 each_once cl2 origin2 t x) /\ Desync (deeds_s t) /\ Only_answer t.
Lemma alone_ t p l : (exists x, ORun hstd g0 each_once cl2 origin2 t x) -> Story t ((resp 0 p 0, 1, 0) :: l) -> snd p <> [] -> nth_error (takes (wire t)) 1 = Some (mkTaking 1 (Took qb) (len ga) (len ga + len gb)) ->
  nth_error (begun (wire t)) 1 = Some (mkQinst 1 qb gb (len ga)) -> Only_answer t -> Alone t.
Proof.
  intros R [_ S] N K Y O. split; [exact R|]. split; [|exact O]. destruct (S _ _ _ (or_introl eq_refl)) as [M C]. right. right. left. exact (credited_d _ _ _ _ _ _ M C N ltac:(discriminate) K Y eq_refl).
Qed.
Theorem order_desync : Alone crossed_half /\ Alone crossed /\ Alone alike_half /\ Alone alike.
Proof.
  destruct answer_alone as (A1 & A2 & A3 & A4).
  refine (conj (alone_ _ pb _ crossed_half_run crossed_half_story _ _ _ A1) (conj (alone_ _ pb _ crossed_run crossed_story _ _ _ A2) (conj (alone_ _ pa _ alike_half_run alike_half_story _ _ _ A3) (alone_ _ pa _ alike_run alike_story _ _ _ A4))));
    first [discriminate | vm_compute; reflexivity].
Qed.

(** ** Where each goes to its own *)
Definition placedb (t : list oev) : bool := no_early t && forallb (fun x : rinst * (nat * bool) => let '(g, (j, b)) := x in b && existsb (fun y : rinst * bool * bool => ri_at (fst (fst y)) =? ri_at g) (gives_ (wire t)) &&
  match nth_error (takes (wire t)) j, nth_error (bk_back (book_of (wire t))) (ri_at g) with Some k, Some (Some (a, _)) => a =? tk_from k | _, _ => false end) (flat_map ev_made t).
Lemma placed_less t d : placedb t = true -> deeds_s t d -> deeds1 (wire t) d.
Proof.
  unfold placedb. rewrite andb_true_iff, forallb_forall. intros [Ne A] [d0 _ H|g j k (j' & b & I & E) T|g (j' & b & I & E)|g cl f t1 t2 E _]; [exact H| | |destruct (none_early _ _ _ _ _ _ Ne E)].
  - destruct b; [|discriminate E]. injection E as <-. specialize (A _ I). cbn beta iota in A. apply andb_true_iff in A as [A B]. apply andb_true_iff in A as [_ A]. rewrite T in B. destruct (nth_error (bk_back (book_of (wire t))) (ri_at g)) as [[[a n]|]|] eqn:N; try discriminate B.
    apply Nat.eqb_eq in B as <-. apply existsb_exists in A as ([[g' l] s] & J & E). cbn [fst] in E. apply Nat.eqb_eq in E. rewrite <- E in *. exact (H_made _ _ _ _ _ _ J N).
  - destruct b; [discriminate E|]. specialize (A _ I). cbn in A. discriminate A.
Qed.
Lemma fine_none c d t x : ORun hstd (ghf c d) in_order c d t x -> fine (wire t) = true -> placedb t = true -> ~ Desync (deeds_s t).
Proof.
  intros R F P D. apply (desync_more _ (deeds1 (wire t)) (fun d => placed_less _ d P)) in D. revert D. pose proof (fine_core _ _ _ _ R F) as C. apply order_std, hrun_strip, reply_hf, run_embeds in R. exact (proj1 (core_is_no_desync _ _ _ (solid_std _) _ _ R) C).
Qed.
Theorem order_fine : ~ Desync (deeds_s straight) /\ ~ Desync (deeds_s ahead) /\ ~ Desync (deeds_s alike_own).
Proof.
  split; [|split]; [destruct straight_run as (x & R)|destruct ahead_run as (x & R)|destruct alike_own_run as (x & R)]; apply (fine_none _ _ _ _ R); vm_compute; reflexivity.
Qed.
(** ** What the events of both ends do not tell
    Two executions with the same events on both ends and the same state,
    the one a desync and the other none ([HXOrderEx.no_look]); so no
    judge that is given only these ([J]) is right of all executions. *)
Theorem same_seen : exists x x', ORun hstd g0 each_once cl2 origin2 alike x /\ ORun hstd g0 in_order cl2 origin2 alike_own x' /\ plain alike = plain alike_own /\ o_two x = o_two x' /\
  Desync (deeds_s alike) /\ ~ Desync (deeds_s alike_own).
Proof.
  destruct no_look as (x & x' & R & R' & P & S & _). exists x, x'. exact (conj R (conj R' (conj P (conj S (conj (proj1 (proj2 (proj2 (proj2 (proj2 order_desync))))) (proj2 (proj2 order_fine))))))).
Qed.
Corollary no_judge (J : list hev -> cconn * sconn -> Prop) : ~ forall o t x, ORun hstd g0 o cl2 origin2 t x -> (J (plain t) (o_two x) <-> Desync (deeds_s t)).
Proof.
  intros H. destruct same_seen as (x & x' & R & R' & P & S & D & N). apply N, (H _ _ _ R'). rewrite <- P, <- S. apply (H _ _ _ R), D.
Qed.
(** The same with one rule for the order in both: any order. *)
Theorem own_any : exists x, ORun hstd g0 each_once cl2 origin2 alike_own x.
Proof. unfold alike_own. obefore each_once. om 0 (ent 0) [pa]. ot 0 0 qa pa 0. om 1 (ent 1) [pa]. ot 1 1 qb pa (len ok3). done. Qed.
Theorem same_seen_once : exists x x', ORun hstd g0 each_once cl2 origin2 alike x /\ ORun hstd g0 each_once cl2 origin2 alike_own x' /\ plain alike = plain alike_own /\ o_two x = o_two x' /\
  Desync (deeds_s alike) /\ ~ Desync (deeds_s alike_own).
Proof.
  destruct same_seen as (x & _ & R & _ & P & _ & D & N), own_any as (x' & R'). exists x, x'. split; [exact R|]. split; [exact R'|]. split; [exact P|]. split; [|exact (conj D N)].
  rewrite (reply_state _ _ _ _ _ (hrun_strip _ _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ _ R)))), (reply_state _ _ _ _ _ (hrun_strip _ _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ _ R')))), P. reflexivity.
Qed.
Corollary no_judge_once (J : list hev -> cconn * sconn -> Prop) : ~ forall t x, ORun hstd g0 each_once cl2 origin2 t x -> (J (plain t) (o_two x) <-> Desync (deeds_s t)).
Proof.
  intros H. destruct same_seen_once as (x & x' & R & R' & P & S & D & N). apply N, (H _ _ R'). rewrite <- P, <- S. apply (H _ _ R), D.
Qed.
