(** * SD-2.0-X: when the reader is bound to an end of the message

    A server has read the header section of a request and waits for content.
    To wait is no desync.  To be bound to an end that is not the message's
    is one.  Which of the two it is, the events do not say: they say that
    the server stands within a request, and which fields it saw.

    - [Pledged]: the server stands within the message at [a]; it can still
      take it, [n] octets of it, for whole; and whoever the client is, and
      whatever it has done that the server did not see, in no way in which
      things can go on does the server take another number for whole.  So
      that only one end is left is a matter of the server and its rule,
      and not of what this client happens still to have ([fenced_free]).
      It may give the message up: a pledge is broken by nothing but
      another end.
    - [Wire_], [deeds_]: the facts and the deeds of an HTTP/1.1 connection,
      each with the pledges: the receiver's message is the one from [a] to
      [a + n].  No new condition of the core, and no new kind of desync.
    - [pledged_core]: with these too the core holds exactly where there is
      no desync, in every execution and under any [Solid] rule.
    - [pledge_wrong]: a pledge to another end than the message's is a
      desync there and then; and in every execution that goes on from there
      and in which the server takes the message for whole, the core is
      broken by what it took ([pledge_kept]).
    - [pledge_right]: where every execution under the rule satisfies the
      core, so it does with the pledges.
    - [waits]: a request without content, in which the server saw a length
      of 7.  Its events are those of an execution under three rules
      ([same_events]): under one the server is bound to an end 7 octets too
      far ([waits_bound]), under another to the right one ([waits_right]),
      and under the third to none, since it never takes a request
      ([waits_free]).  Only the first is a desync.  So nothing that is read
      off the events alone tells the three apart. *)
From Stdlib Require Import String List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole H1Ser HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFUri HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx TREnd TRLevel TRSync QARead QAKeep QABound TREnds TRLine TRBook TRSafe TRCommon TRSettled TRSurplusEx TRHop TRDesync.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Pledge.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Local Abbreviation Run := (QARead.Run r cc sc).
Definition Took_whole (t : list xev) (a n : nat) : Prop := In (a, n, true) (bk_got (book_of t)).
(** To the server these two are the same: it did, and had come in, the same. *)
Definition Same_server (t t0 : list xev) : Prop := filter server_ev t0 = filter server_ev t.
Record Pledged (t : list xev) (a n : nat) : Prop := {
  pl_in : bk_at (book_of t) = true /\ bk_pos (book_of t) = a;
  pl_can : exists t' b', Run (t ++ t') b' /\ Took_whole (t ++ t') a n;
  pl_only : forall cc0 t0 t' b' n', Same_server t t0 -> QARead.Run r cc0 sc (t0 ++ t') b' -> Took_whole (t0 ++ t') a n' -> n' = n }.
(** Of this client alone, with all that it has done, also what the server has
    not seen. *)
Definition Held_here (t : list xev) (a n : nat) : Prop :=
  (bk_at (book_of t) = true /\ bk_pos (book_of t) = a) /\ (exists t' b', Run (t ++ t') b' /\ Took_whole (t ++ t') a n) /\ forall t' b' n', Run (t ++ t') b' -> Took_whole (t ++ t') a n' -> n' = n.
Lemma pledged_here t a n : Pledged t a n -> Held_here t a n.
Proof. intros [A B O]. split; [exact A|]. split; [exact B|]. intros t' b' n' R I. exact (O _ t _ _ _ eq_refl R I). Qed.
Definition Bound_in (t : list xev) (a n : nat) : Prop := exists t1 t2, t = t1 ++ t2 /\ Pledged t1 a n.
Definition pledge_ (a n : nat) : @claim nat bool := Claim None true a (a + n) Whole true.
Definition Wire_ (t : list xev) (f : fact) : Prop := Wire t f \/ exists a n, Bound_in t a n /\ f = Says (pledge_ a n).
Definition deeds_ (t : list xev) (d : deed bool) : Prop := deeds1 t d \/ exists a n, Bound_in t a n /\ d = Got true a (a + n) true.
Lemma pledge_one t a n n' : Pledged t a n -> Pledged t a n' -> n = n'.
Proof. intros [_ (t' & b' & R & I) _] [_ _ O]. exact (O _ t _ _ _ eq_refl R I). Qed.
Lemma bound_more t t' a n : Bound_in t a n -> Bound_in (t ++ t') a n.
Proof. intros (t1 & t2 & -> & P). exists t1, (t2 ++ t'). split; [now rewrite app_assoc|exact P]. Qed.

Hypothesis So : Solid r.
Lemma bound_over t b a n : Run t b -> Bound_in t a n -> 0 < n /\ exists i y, nth_error (begun t) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y).
Proof.
  intros R (t1 & t2 & -> & [[At <-] (t' & b' & R' & I) _]). split; [exact (got_some _ _ _ So _ _ _ _ R' I)|]. destruct (whole_front _ _ _ _ _ _ R) as (b1 & R1).
  pose proof (sound _ _ _ (so_head _ So) _ _ R1) as S. destruct (sd_at _ _ S At) as (l & E). assert (J : In (bk_pos (book_of t1), 0, false) (bk_got (book_of t1))) by (rewrite E; apply in_elt).
  pose proof (sd_got _ _ S _ _ _ J) as Q. unfold in_reach in Q. cbn [fst snd] in Q. destruct (req_over _ _ _ So _ _ (bk_pos (book_of t1)) R1 ltac:(lia)) as (i & y & Y & L). exists i, y. split; [|exact L].
  rewrite begun_app, nth_error_app1 by (apply nth_error_Some; congruence). exact Y.
Qed.
Lemma core_with t b : Run t b -> Core (Wire t) -> (forall a n, Bound_in t a n -> Of_begun t (pledge_ a n)) -> Core (Wire_ t).
Proof.
  intros R C Pl. destruct (core_hop _ _ _ So _ _ R C) as (Bd & _). constructor.
  - intros c d Pc Pd M. destruct (c_line c) eqn:L.
    + assert (L' : c_line d = true) by (destruct M; congruence). apply (begun_agree _ _ _ _ _ _ _ R); [| |exact M]; [destruct Pc as [Pc|(a & n & B & [= ->])]|destruct Pd as [Pd|(a & n & B & [= ->])]]; first [exact (Pl _ _ B)|now apply (up_claims _ _ _ So _ _ _ R Bd)].
    + destruct Pc as [Pc|(a & n & B & [= ->])]; [|discriminate L]. destruct Pd as [Pd|(a & n & B & [= ->])]; [|destruct M as [M _]; cbn in M; congruence]. exact (k_line _ C _ _ Pc Pd M).
  - intros m q c d x y [Pa|(? & ? & _ & Pa)] [Pc|(? & ? & _ & [= ->])] [Pd|(? & ? & _ & [= ->])] Ec Ed Sc Sd Wc Wd; try discriminate. exact (k_answer _ C _ _ _ _ _ _ Pa Pc Pd Ec Ed Sc Sd Wc Wd).
  - intros m q r0 [Pa|(? & ? & _ & Pa)] [Pb|(? & ? & _ & Pb)]; try discriminate. inversion Pb.
  - intros m c [Pa|(? & ? & _ & Pa)] [Pc|(? & ? & _ & [= ->])] Ec Sc; try discriminate; [exact (k_stray _ C _ _ Pa Pc Ec Sc)|reflexivity].
  - intros c d x [Pc|(? & ? & _ & [= ->])] [Pd|(? & ? & _ & [= ->])] Wc Wd El Sc Sd La; try discriminate. exact (k_life _ C _ _ _ Pc Pd Wc Wd El Sc Sd La).
  - intros m x y [Pa|(? & ? & _ & Pa)] [Pb|(? & ? & _ & Pb)]; try discriminate. exact (k_out _ C _ _ _ Pa Pb).
Qed.
Theorem pledged_core t b : Run t b -> (Core (Wire_ t) <-> ~ Desync (deeds_ t)).
Proof.
  intros R. split.
  - intros C D. assert (C1 : Core (Wire t)) by (refine (core_less _ _ _ C); intros f H; now left). pose proof (desync_out _ _ _ So _ _ R C1) as N1.
    assert (K : forall a z e a' n, deeds_ t (Put true a z e) -> Bound_in t a' n -> (a < a' < z \/ a' < a < a' + n /\ a < z \/ a = a' /\ a < z) -> a = a' /\ z = a' + n /\ e = Over).
    { intros a z e a' n [P|(? & ? & _ & P)] B M; [|discriminate P]. inversion P as [i y Y| | | | | | | | | | |]; subst. destruct (bound_over _ _ _ _ R B) as (Pn & _).
      destruct (k_line _ C (Claim (Some i) true (qi_at y) (qi_at y + len (qi_text y)) Whole true) (pledge_ a' n)) as (_ & E1 & _ & W1 & W2).
      - left. exact (W_req _ _ _ Y).
      - right. exists a', n. auto.
      - split; [reflexivity|cbn; lia].
      - cbn in E1. destruct (W1 eq_refl) as [Z1 _]. destruct (W2 eq_refl) as [Z2 _]. cbn in Z1, Z2. split; [exact E1|]. split; [lia|reflexivity]. }
    destruct D as [D|[D|[D|D]]].
    + destruct D as [l a z e a' z' v P [G|(x & n & B & [= -> -> -> ->])] M|l a z e a' z' v P [G|(x & n & B & [= -> -> -> ->])] M1 M2|l a z e z' P [G|(x & n & B & [= -> -> ->])] M|l a z z' v P [G|(x & n & B & [= -> -> -> ->])] M|l a z z' P [G|(x & n & B & [= -> -> ->])] M];
        try (destruct P as [P|(? & ? & _ & P)]; [|discriminate P]; apply N1; left; first [exact (DM_inside _ _ _ _ _ _ _ _ P G M)|exact (DM_across _ _ _ _ _ _ _ _ P G M1 M2)|exact (DM_short _ _ _ _ _ _ P G M)|exact (DM_long _ _ _ _ _ _ P G M)|exact (DM_cut _ _ _ _ _ P G M)]);
        destruct (bound_over _ _ _ _ R B) as (Pn & _); destruct (K _ _ _ _ _ P B ltac:(lia)) as (E1 & E2 & E3); try discriminate E3; lia.
    + apply N1. right. left. destruct D as (l & a & z & e & p & q & n & n' & A & Lp & M & Q & U & Ne). destruct A as [A|(? & ? & _ & A)]; [|discriminate A]. destruct M as [M|(? & ? & _ & M)]; [|discriminate M]. destruct Q as [Q|(? & ? & _ & Q)]; [|discriminate Q]. destruct U as [U|(? & ? & _ & U)]; [|discriminate U]. exists l, a, z, e, p, q, n, n'. auto 8.
    + apply N1. right. right. left. destruct D; repeat match goal with H : deeds_ _ _ |- _ => destruct H as [H|(? & ? & _ & H)]; [|discriminate H] end; [eapply DA_other|eapply DA_none|eapply DA_passed|eapply DA_own|eapply DA_passed_none]; eauto.
    + apply N1. right. right. right. destruct D as (m & x & y & A & B & Ne). destruct A as [A|(? & ? & _ & A)]; [|discriminate A]. destruct B as [B|(? & ? & _ & B)]; [|discriminate B]. exists m, x, y. auto.
  - intros N. assert (N1 : ~ Desync (deeds1 t)) by (intros D; apply N; refine (desync_more _ _ _ D); intros d H; now left). pose proof (no_desync_core _ _ _ So _ _ R N1) as C.
    assert (Pl : forall a n, Bound_in t a n -> Of_begun t (pledge_ a n)).
    { intros a n B. destruct (bound_over _ _ _ _ R B) as (Pn & i & y & Y & L). assert (G : deeds_ t (Got true a (a + n) true)) by (right; eauto). assert (P : deeds_ t (Put true (qi_at y) (qi_at y + len (qi_text y)) Over)) by (left; exact (H_ask _ _ _ Y)).
      assert (E1 : qi_at y = a) by (destruct (Nat.eq_dec (qi_at y) a) as [X|X]; [exact X|exfalso; apply N; left; refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia]). subst a.
      assert (E2 : n = len (qi_text y)). { destruct (Nat.lt_trichotomy n (len (qi_text y))) as [X|[X|X]]; [exfalso; apply N; left; refine (DM_short _ _ _ _ _ _ P G _); lia|exact X|exfalso; apply N; left; refine (DM_long _ _ _ _ _ _ P G _); lia]. }
      exists i, y. subst n. cbn. repeat split; auto; discriminate. }
    exact (core_with _ _ R C Pl).
Qed.
(** Where the server has in the end taken every request that it stood in, the
    pledges say nothing more. *)
Definition settledb (t : list xev) : bool :=
  forallb (fun k => let b := book_of (firstn k t) in negb (bk_at b) || existsb (fun g => (fst (fst g) =? bk_pos b) && snd g) (bk_got (book_of t))) (seq 0 (S (len t))).
Theorem settled_core t b : Run t b -> settledb t = true -> Core (Wire t) -> Core (Wire_ t).
Proof.
  intros R S C. apply (core_with _ _ R C). intros a n (t1 & t2 & E & P). unfold settledb in S. rewrite forallb_forall in S. specialize (S (len t1)). cbv zeta in S. rewrite E, firstn_app, Nat.sub_diag, firstn_all, app_nil_r, <- E in S.
  assert (L : In (len t1) (seq 0 (Datatypes.S (len t)))) by (apply in_seq; rewrite E, length_app; lia). specialize (S L). destruct (pl_in _ _ _ P) as [At Ps]. rewrite At, Ps in S. cbn [negb orb] in S. apply existsb_exists in S as ([[a' n'] f] & I & Q). cbn in Q. apply andb_true_iff in Q as [Q ->]. apply Nat.eqb_eq in Q as ->.
  destruct (core_hop _ _ _ So _ _ R C) as (Bd & _). destruct (Bd _ _ _ I) as (y & Y & A & _ & Al). specialize (Al eq_refl). apply In_nth_error in Y as (i & Y). rewrite E in R, I. pose proof (pl_only _ _ _ P _ _ _ _ _ eq_refl R I) as En.
  exists i, y. split; [exact Y|]. subst a n' n. cbn. repeat split; auto; try discriminate; lia.
Qed.
Lemma wire_less t f : Wire t f -> Wire_ t f. Proof. now left. Qed.
Lemma answers_same t p q : Wire_ t (Answers p q) <-> Wire t (Answers p q). Proof. split; [intros [H|(? & ? & _ & H)]; [exact H|discriminate H]|apply wire_less]. Qed.
Lemma stray_same t p : Wire_ t (Stray p) <-> Wire t (Stray p). Proof. split; [intros [H|(? & ? & _ & H)]; [exact H|discriminate H]|apply wire_less]. Qed.
(** Bound to another end than the message's. *)
Theorem pledge_wrong t a n i y : Bound_in t a n -> nth_error (begun t) i = Some y -> qi_at y = a -> 0 < len (qi_text y) -> n <> len (qi_text y) -> Desync (deeds_ t).
Proof.
  intros B Y <- Ly Ne. left. assert (G : deeds_ t (Got true (qi_at y) (qi_at y + n) true)) by (right; eauto). assert (P : deeds_ t (Put true (qi_at y) (qi_at y + len (qi_text y)) Over)) by (left; exact (H_ask _ _ _ Y)).
  destruct (Nat.lt_ge_cases n (len (qi_text y))) as [X|X]; [refine (DM_short _ _ _ _ _ _ P G _)|refine (DM_long _ _ _ _ _ _ P G _)]; lia.
Qed.
(** Then no way on leads to a sound end: it is never taken for whole, or
    what is taken breaks the core as it is now. *)
Theorem pledge_kept t a n i y t' b' n' : Pledged t a n -> nth_error (begun t) i = Some y -> qi_at y = a -> n <> len (qi_text y) -> Run (t ++ t') b' -> Took_whole (t ++ t') a n' -> ~ Core (Wire (t ++ t')).
Proof.
  intros P Y A Ne R I C. rewrite (pl_only _ _ _ P _ _ _ _ _ eq_refl R I) in I. destruct (core_hop _ _ _ So _ _ R C) as (Bd & _). destruct (Bd _ _ _ I) as (y' & Y' & A' & _ & E). specialize (E eq_refl). apply In_nth_error in Y' as (j & Y').
  assert (Y1 : nth_error (begun (t ++ t')) i = Some y) by (rewrite begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y). pose proof (got_some _ _ _ So _ _ _ _ R I) as Pn.
  destruct (proj2 (begun_place _ _ _ _ _ R) _ _ Y1) as (_ & _ & Ps). assert (i = j) as <- by (apply (of_one _ _ _ _ _ a _ _ R); [exists y|exists y']; (split; [assumption|lia])). congruence.
Qed.
Theorem pledge_right : (forall t b, Run t b -> Core (Wire t)) -> forall t b, Run t b -> Core (Wire_ t).
Proof.
  intros All t b R. apply (core_with _ _ R (All _ _ R)). intros a n (t1 & t2 & -> & P). destruct (pl_can _ _ _ P) as (t' & b' & R' & I). destruct (core_hop _ _ _ So _ _ R' (All _ _ R')) as (Bd & _). destruct (Bd _ _ _ I) as (y & Y & A & _ & E). specialize (E eq_refl).
  pose proof (got_some _ _ _ So _ _ _ _ R' I) as Pn. destruct (whole_front _ _ _ _ _ _ R) as (b1 & R1). pose proof (sound _ _ _ (so_head _ So) _ _ R1) as S. destruct (pl_in _ _ _ P) as [At Ps]. destruct (sd_at _ _ S At) as (l & El).
  assert (J : In (a, 0, false) (bk_got (book_of t1))) by (rewrite El, Ps; apply in_elt). pose proof (sd_got _ _ S _ _ _ J) as Q. unfold in_reach in Q. cbn [fst snd] in Q.
  apply In_nth_error in Y as (j & Y). destruct (early_req _ _ _ (so_head _ So) t1 t' b' a j R' ltac:(lia) ltac:(exists y; split; [exact Y|lia])) as (y2 & Y2 & _).
  assert (y2 = y) as -> by (rewrite begun_app, nth_error_app1 in Y by (apply nth_error_Some; congruence); congruence).
  exists j, y. split; [rewrite begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y2|]. subst a n. cbn. repeat split; auto; discriminate.
Qed.
End Pledge.

(** ** A request without content, and a length that the server saw *)
Lemma go_on r c d t b e b' : QARead.Run r c d t b -> XStep c d b e b' -> QARead.asks e = false -> QARead.Run r c d (t ++ [e]) b'.
Proof. intros R X A. exact (Run_step _ _ _ _ _ _ _ R (proj2 (other_same r c d b e b' A) X)). Qed.
Definition with_length : request := mkRequest (B "GET") (B "/a") (1, 1) [(B "Host", B "a"); (B "Content-Length", B "7")] [] [].
(** It sees a length, and takes for whole what the header section and [n]
    more octets are; or none. *)
Definition sees_ (P : nat -> Prop) : rule := mkRule
  (fun v a m due z => a = Took with_length /\ m = Reading /\ due = false /\ v_mode v = Bodying with_length /\ exists k u, P k /\ v_in v = u ++ z /\ len u = len ga + k)
  (fun v q => q = with_length /\ v_in v <> [] /\ v_mode v = Reading)
  (fun _ _ _ => False).
Definition sees (n : option nat) : rule := sees_ (fun k => n = Some k).
Lemma sees_solid_ P : Solid (sees_ P).
Proof. constructor; [|intros v q (_ & N & _); exact N]. intros v q m due z (_ & _ & _ & _ & k & u & _ & -> & L). assert (0 < len ga) by (apply Nat.ltb_lt; vm_compute; reflexivity). rewrite length_app. lia. Qed.
Lemma sees_solid n : Solid (sees n). Proof. apply sees_solid_. Qed.
Definition waits : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsHead 0 with_length].
Definition more_ : list xev := [XcStart 1 qb gb (len ga); XcWrite gb; XsArrive gb].
Local Abbreviation Run_ n := (QARead.Run (sees n) cl2 px).
(** Whatever is taken for whole is as long as that. *)
Theorem size_kept_ P c t b : QARead.Run (sees_ P) c px t b -> forall a m, Took_whole t a m -> exists k, P k /\ m = len ga + k.
Proof.
  intros R. induction R as [|t b e b' R IH St]; [intros a m []|]. intros a m. pose proof (sound _ _ _ (so_head _ (sees_solid_ P)) _ _ R) as S. pose proof (sd_pos _ _ S) as Ps. pose proof (sd_le _ _ S) as Le. pose proof (sd_at _ _ S) as At.
  destruct St as (A & _ & Fa). destruct b as [k v]. cbn [fst snd] in *. unfold Took_whole in *. rewrite book_snoc. destruct (book_of t) as [i p g en w bk]. cbn [bk_got bk_pos bk_at] in *.
  destruct (match e with XsTake _ _ _ _ _ _ => true | _ => false end) eqn:Tk; [destruct e as [ | | | | | | | | | | |j x a0 z m0 due| | | | | | | | | ]; try discriminate Tk; cbn [enter]|].
  2: { destruct e; try discriminate Tk; cbn [enter bk_got]; try exact (IH a m). intros I. apply in_app_or in I as [I|[[=]|[]]]. exact (IH _ _ I). }
  cbn [xfacts fst snd] in Fa. destruct Fa as (_ & -> & Lz). unfold Asks in A. cbn [server_ev] in A. destruct A as (A & _). unfold SAsks in A. cbn [QARead.asks] in A. destruct A as (_ & _ & T). cbn [sees_ r_take view v_mode v_in fst snd] in T. destruct T as (-> & _ & _ & _ & k0 & u & Pk & Eu & Lu).
  assert (Q : z - spos v = len ga + k0). { apply (f_equal (@List.length _)) in Eu. rewrite length_app, length_skipn in Eu. unfold spos in *. lia. }
  assert (New : forall l, In (a, m, true) (l ++ [(p, z - p, true)]) -> In (a, m, true) l \/ m = len ga + k0) by (intros l I; apply in_app_or in I as [I|[[= _ <-]|[]]]; [now left|right; congruence]).
  destruct w.
  - destruct (At eq_refl) as (l & ->). rewrite removelast_last. cbn [bk_got took]. intros I. apply New in I as [I| ->]; [|eauto]. apply (IH a m). apply in_or_app. now left.
  - destruct (p <? z); [|destruct (_ && _)]; cbn [bk_got took]; intros I; [apply New in I as [I| ->]; [exact (IH _ _ I)|eauto]| |exact (IH _ _ I)]. apply in_app_or in I as [I|[[=]|[]]]. exact (IH _ _ I).
Qed.
Theorem size_kept n c t b : QARead.Run (sees n) c px t b -> forall a m, Took_whole t a m -> exists k, n = Some k /\ m = len ga + k.
Proof. exact (size_kept_ _ c t b). Qed.

Lemma go_head r c d t k s q : QARead.Run r c d t (k, s) -> s_write s = WOpen -> s_mode s = Reading -> r_head r (view s) q -> Begins (s_all s) (c_out k) ->
  QARead.Run r c d (t ++ [XsHead (len (s_log s)) q]) (xapply (XsHead (len (s_log s)) q) (k, s)).
Proof. intros R W M T Bg. refine (Run_step _ _ _ _ _ _ _ R _). split; [|split; [reflexivity|cbn; auto]]. unfold Asks. cbn [server_ev]. split; [|split; [exact Bg|exact (fin_same _ _ _ _)]]. cbn. auto. Qed.
Lemma go_take r c d t k s en a z' m due : QARead.Run r c d t (k, s) -> s_write s = WOpen -> (forall q, m <> Bodying q) -> r_take r (view s) en m due (skipn (z' - a) (s_in s)) -> a = spos s -> a <= z' <= len (s_all s) -> Begins (s_all s) (c_out k) ->
  QARead.Run r c d (t ++ [XsTake (len (s_log s)) en a z' m due]) (xapply (XsTake (len (s_log s)) en a z' m due) (k, s)).
Proof. intros R W M T E L Bg. refine (Run_step _ _ _ _ _ _ _ R _). split; [|split; [reflexivity|cbn; auto]]. unfold Asks. cbn [server_ev]. split; [|split; [exact Bg|exact (fin_same _ _ _ _)]]. cbn. auto. Qed.
Ltac now_ R := match type of R with QARead.Run _ _ _ _ ?b => let b' := eval vm_compute in b in change b with b' in R; cbn [app] in R end.
Ltac okay := first [yes|reflexivity|discriminate|exact fine_a|exact fine_b|apply begins_firstn'; vm_compute; reflexivity|vm_compute; reflexivity].
Ltac start_ R q := match type of R with QARead.Run _ _ _ _ (?k, ?s) => let R1 := fresh in pose proof (go_on _ _ _ _ _ _ _ R (x_start cl2 px k s q ltac:(okay) ltac:(okay) ltac:(okay) ltac:(okay) ltac:(okay) ltac:(okay) ltac:(okay)) eq_refl) as R1; clear R; rename R1 into R end; now_ R.
Ltac write_ R w := match type of R with QARead.Run _ _ _ _ (?k, ?s) => let R1 := fresh in pose proof (go_on _ _ _ _ _ _ _ R (x_write cl2 px k s w [] ltac:(okay) ltac:(okay) ltac:(okay)) eq_refl) as R1; clear R; rename R1 into R end; now_ R.
Ltac comes_ R w := match type of R with QARead.Run _ _ _ _ (?k, ?s) => let R1 := fresh in pose proof (go_on _ _ _ _ _ _ _ R (x_sarrive cl2 px k s w ltac:(okay) ltac:(okay) ltac:(okay)) eq_refl) as R1; clear R; rename R1 into R end; now_ R.
Theorem waits_run n : exists b, Run_ n waits b /\ exists b1, Run_ n (waits ++ more_) b1 /\ forall k, n = Some k -> k <= len gb -> exists b2, Run_ n (waits ++ more_ ++ [XsTake 0 (Took with_length) 0 (len ga + k) Reading false]) b2.
Proof.
  assert (R : Run_ n [] jfresh) by constructor. now_ R.
  start_ R qa. write_ R ga. comes_ R ga.
  match type of R with QARead.Run _ _ _ _ (?k, ?s) => let R1 := fresh in pose proof (go_head _ _ _ _ k s with_length R ltac:(okay) ltac:(okay) ltac:(split; [reflexivity|split; [discriminate|reflexivity]]) ltac:(okay)) as R1; clear R; rename R1 into R end. now_ R.
  eexists. split; [exact R|]. start_ R qb. write_ R gb. comes_ R gb. eexists. split; [exact R|]. intros k0 -> L.
  match type of R with QARead.Run _ _ _ ?t (?k, ?s) => pose proof (go_take _ _ _ _ k s (Took with_length) 0 (len ga + k0) Reading false R) as R1 end. eexists. apply R1; clear R1; [reflexivity|discriminate| |reflexivity| |okay].
  - do 4 (split; [reflexivity|]). exists k0, (firstn (len ga + k0) (ga ++ gb)). split; [reflexivity|]. rewrite Nat.sub_0_r. split; [exact (eq_sym (firstn_skipn (len ga + k0) (ga ++ gb)))|]. rewrite length_firstn, length_app. lia.
  - split; [lia|]. change (len ga + k0 <= len (ga ++ gb)). rewrite length_app. lia.
Qed.
Lemma waits_in t1 t2 : waits = t1 ++ t2 -> bk_at (book_of t1) = true -> t1 = waits /\ bk_pos (book_of t1) = 0.
Proof. intros E At. destruct t1 as [|e1 [|e2 [|e3 [|e4 [|e5 t1]]]]]; cbn in E; try discriminate E; [discriminate At| | | |]; injection E; intros; subst; try discriminate At. split; reflexivity. Qed.
Theorem waits_pledge k : k <= len gb -> Pledged (sees (Some k)) cl2 px waits 0 (len ga + k).
Proof.
  intros L. destruct (waits_run (Some k)) as (_ & _ & _ & _ & H). destruct (H _ eq_refl L) as (b2 & R2). constructor.
  - split; reflexivity.
  - exists (more_ ++ [XsTake 0 (Took with_length) 0 (len ga + k) Reading false]), b2. split; [exact R2|]. unfold Took_whole. rewrite app_assoc, book_snoc. change (book_of (waits ++ more_)) with (Bk (len (ga ++ gb)) 0 [(0, 0, false)] [] true []). cbn [enter bk_got removelast app took]. rewrite Nat.sub_0_r. now left.
  - intros c0 t0 t' b' n' _ R I. destruct (size_kept _ _ _ _ R _ _ I) as (k' & [= <-] & ->). reflexivity.
Qed.
Lemma waits_only n a m : Bound_in (sees n) cl2 px waits a m -> a = 0 /\ exists k, n = Some k /\ m = len ga + k.
Proof. intros (t1 & t2 & E & [[At Ps] (t' & b' & R & I) _]). destruct (waits_in _ _ E At) as [_ P0]. split; [congruence|exact (size_kept _ _ _ _ R _ _ I)]. Qed.
Theorem waits_core : Core (Wire waits).
Proof.
  destruct (waits_run None) as (b & R & _). apply (hop_is _ _ _ (sees_solid None) _ _ R). split; [apply boundaryb_iff; vm_compute; reflexivity|]. split; [apply hopb_right; vm_compute; reflexivity|].
  split; [intros g l s i a z f s' _ []|intros g s i z s' _ []].
Qed.
(** Bound to 7 octets that the message does not have: a desync, and the core breaks. *)
Theorem waits_bound : (exists b, Run_ (Some 7) waits b) /\ Pledged (sees (Some 7)) cl2 px waits 0 (len ga + 7) /\ Desync (deeds_ (sees (Some 7)) cl2 px waits) /\ ~ Core (Wire_ (sees (Some 7)) cl2 px waits).
Proof.
  destruct (waits_run (Some 7)) as (b & R & _). split; [eauto|]. assert (P := waits_pledge 7 ltac:(apply Nat.leb_le; vm_compute; reflexivity)). split; [exact P|].
  assert (D : Desync (deeds_ (sees (Some 7)) cl2 px waits)). { refine (pledge_wrong _ _ _ _ 0 (len ga + 7) 0 (mkQinst 0 qa ga 0) _ _ _ _ _); [exists waits, []; auto|reflexivity|reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity|cbn [qi_text]; lia]. }
  split; [exact D|]. intros C. exact (proj1 (pledged_core _ _ _ (sees_solid _) _ _ R) C D).
Qed.
(** Bound to the message's own end, or to none: there is no desync, and it only waits. *)
Theorem waits_right n : n = Some 0 \/ n = None -> (exists b, Run_ n waits b) /\ ~ Desync (deeds_ (sees n) cl2 px waits) /\ Core (Wire_ (sees n) cl2 px waits).
Proof.
  intros N. destruct (waits_run n) as (b & R & _). split; [eauto|]. assert (C : Core (Wire_ (sees n) cl2 px waits)); [|split; [exact (proj1 (pledged_core _ _ _ (sees_solid _) _ _ R) C)|exact C]].
  apply (core_with _ _ _ (sees_solid _) _ _ R waits_core). intros a m B. destruct (waits_only _ _ _ B) as (-> & k & E & ->). destruct N as [->| ->]; [injection E as <-|discriminate E].
  exists 0, (mkQinst 0 qa ga 0). cbn [pledge_ c_from c_to c_last c_who c_ext qi_at qi_text]. repeat split; auto; try discriminate; lia.
Qed.
Theorem waits_free a m : ~ Pledged (sees None) cl2 px waits a m.
Proof. intros P. destruct (waits_only None a m ltac:(exists waits, []; auto)) as (_ & k & E & _). discriminate E. Qed.
(** *** One end left by the client alone
    The server may take any number of octets after the header section.  The
    client is done and will send no more, which the server has not seen: so
    this execution can go on to one end only.  That binds the server to
    nothing: with a client that is not done all is the same to it, and it
    can take one octet more. *)
Definition free_ : rule := sees_ (fun _ => True).
Definition fenced : list xev := waits ++ [XcClose].
Lemma free_more n t b : Run_ n t b -> QARead.Run free_ cl2 px t b.
Proof. apply run_more. split; [|split; auto]. intros v a m due z (E & M & D & Mo & k & u & _ & I & L). do 4 (split; [assumption|]). exists k, u. auto. Qed.
Definition Done_with (w : bytes) (b : cconn * sconn) : Prop := c_mode (fst b) = MClosed /\ c_out (fst b) = w /\ Begins (s_all (snd b)) w.
Lemma done_step r c d w b e b' : Done_with w b -> QARead.Step r c d b e b' -> Done_with w b'.
Proof.
  intros (M & O & Bg) (A & -> & _). destruct b as [k s]. cbn [fst snd] in *. unfold Asks in A. unfold Done_with, xapply. cbn [fst snd] in *. destruct (server_ev e) eqn:S.
  - destruct A as (_ & A & _). assert (K : kapply e k = k) by (destruct e; try discriminate S; reflexivity). rewrite K. rewrite O in A. auto.
  - destruct A as (A & _). rewrite (sapply_client _ _ S). assert (N : ~ reads k) by (intros [X|X]; congruence).
    destruct e; try discriminate S; cbn [KOccurs kapply c_mode c_out with_mode] in *; try (destruct (N (proj1 A))); auto; first [congruence|destruct A; congruence].
Qed.
Lemma run_is r c d t b : QARead.Run r c d t b -> b = replay t.
Proof. induction 1 as [|t b e b' _ IH (_ & -> & _)]; [reflexivity|]. rewrite replay_snoc, <- IH. reflexivity. Qed.
Lemma done_on r c d w t b : QARead.Run r c d t b -> Done_with w b -> forall t' b', QARead.Run r c d (t ++ t') b' -> Done_with w b'.
Proof.
  intros R D t'. induction t' as [|e t' IH] using rev_ind; intros b' R'; [rewrite app_nil_r in R'; now rewrite (run_is _ _ _ _ _ R'), <- (run_is _ _ _ _ _ R)|].
  rewrite app_assoc in R'. destruct (QAKeep.run_last _ _ _ _ _ _ R') as (b0 & R0 & S). exact (done_step _ _ _ _ _ _ _ (IH _ R0) S).
Qed.
Theorem fenced_free : (exists b, QARead.Run free_ cl2 px fenced b) /\ Held_here free_ cl2 px fenced 0 (len ga) /\ forall a n, ~ Pledged free_ cl2 px fenced a n.
Proof.
  destruct (waits_run (Some 0)) as (b0 & R0 & _). apply free_more in R0.
  assert (E : exists k s, b0 = (k, s) /\ Begins (c_all k) (s_out s) /\ s_all s = ga /\ s_in s = ga /\ c_out k = ga /\ s_log s = [] /\ s_write s = WOpen /\ s_mode s = Bodying with_length).
  { rewrite (run_is _ _ _ _ _ R0). eexists _, _. split; [reflexivity|]. vm_compute. split; [exists []; reflexivity|]. repeat split. }
  destruct E as (k & s & -> & Bk & Al & In_ & Ou & Lo & Wr & Mo).
  pose proof (go_on _ _ _ _ _ _ _ R0 (x_close cl2 px k s Bk) eq_refl) as R1. fold fenced in R1.
  assert (D : Done_with ga (xapply XcClose (k, s))) by (split; [reflexivity|split; [exact Ou|cbn; rewrite Al; exists []; now rewrite app_nil_r]]).
  assert (T : QARead.Run free_ cl2 px (fenced ++ [XsTake 0 (Took with_length) 0 (len ga) Reading false]) (xapply (XsTake 0 (Took with_length) 0 (len ga) Reading false) (xapply XcClose (k, s)))).
  { cbn [xapply kapply sapply fst snd] in R1 |- *. pose proof (go_take _ _ _ _ _ s (Took with_length) 0 (len ga) Reading false R1 Wr ltac:(discriminate)) as X. rewrite Lo in X. apply X; clear X.
    - do 3 (split; [reflexivity|]). split; [exact Mo|]. exists 0, ga. split; [exact I|]. cbn [view v_in]. rewrite Nat.sub_0_r, In_, skipn_all, app_nil_r. split; [reflexivity|lia].
    - unfold spos. rewrite Al, In_. lia.
    - rewrite Al. lia.
    - rewrite Al. change (Begins ga (c_out k)). rewrite Ou. exists []. now rewrite app_nil_r. }
  assert (Tk : Took_whole (fenced ++ [XsTake 0 (Took with_length) 0 (len ga) Reading false]) 0 (len ga)) by (vm_compute; now left).
  split; [eauto|]. split.
  - split; [split; reflexivity|]. split; [eauto|]. intros t' b' n' R' I. destruct (size_kept_ _ _ _ _ R' _ _ I) as (j & _ & ->).
    pose proof (sound _ _ _ (so_head _ (sees_solid_ _)) _ _ R') as S. pose proof (sd_got _ _ S _ _ _ I) as Q. unfold in_reach in Q. cbn [fst snd] in Q. rewrite (sd_in _ _ S) in Q.
    destruct (done_on _ _ _ _ _ _ R1 D _ _ R') as (_ & _ & (z & Ez)). apply (f_equal (@List.length _)) in Ez. rewrite length_app in Ez. lia.
  - intros a n P. destruct (waits_run (Some 1)) as (_ & _ & _ & _ & H). destruct (H 1 eq_refl ltac:(apply Nat.leb_le; vm_compute; reflexivity)) as (b2 & R2). apply free_more in R2.
    assert (P0 : a = 0) by (rewrite <- (proj2 (pl_in _ _ _ _ _ _ P)); reflexivity). subst a.
    pose proof (pl_only _ _ _ _ _ _ P cl2 fenced _ _ _ eq_refl T Tk) as E1.
    pose proof (pl_only _ _ _ _ _ _ P cl2 waits _ _ (len ga + 1) eq_refl R2 ltac:(vm_compute; now left)) as E2. lia.
Qed.
(** So no reading of the events alone finds what is a desync here. *)
Theorem same_events : ~ exists X : list xev -> Prop, forall n b, Run_ n waits b -> (X waits <-> Desync (deeds_ (sees n) cl2 px waits)).
Proof.
  intros (X & H). destruct waits_bound as ((b & R) & _ & D & _). destruct (waits_right None (or_intror eq_refl)) as ((b' & R') & N & _). apply N, (H _ _ R'), (H _ _ R). exact D.
Qed.
