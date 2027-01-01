(** * FS-V-D, FS95: how much of the grammar of HTTP a verdict of SD 2.2
      rests on, on HTTP/1.1

    HF's server writes a response, and SD 2.2 says where it ends
    ([FSEnd.by_request], [TRHop.Framed]), by one and the same relation
    [HFOctets.RspOctets rstrict].  If that relation were wrong, both would
    be wrong alike.  Here is what would change then.

    - [bare]: what was done on the connection, and of a response only how
      far it has been written.  No grammar is asked;
    - [put_by Fr J]: the deeds of SD 2.2 with any [Fr] for "ends itself"
      and any judge [J] of what is whole.  [put_same]: with [Framed] and
      [by_request] they are those of SD 2.2;
    - [Given_up Fr J]: the server has shut, the client ended a response
      exactly where the writing stopped, more of it had been made, and [Fr]
      and [J] have it for given up;
    - [ends_split]: whatever [Fr] and [J] are, there is a desync if and
      only if the bare deeds have one or there is a [Given_up].  So the
      grammar is asked at one response at most ([one_response]), and only
      after the shut: [FSEnd21.split21] had any [J], and [Framed] fixed;
    - [bare_exact], [bare_split]: for SD 2.2 itself, with the standard rule
      and with any;
    - [off_close]: without such an end at the shut ([At_close]) the three
      states are those of what was done alone;
    - [close_asks]: at such an end, if nothing else is wrong, the verdict is
      the answer: it is needed there;
    - [verdict_any], [states_any]: and any two [Fr], [J] give the same.

    What is asked there is little:
    - [head_len]: where the first empty line ends.  It knows two octets;
    - [whole_is]: a proper part of a text that ends itself is whole for a
      method if and only if the method is one whose answer has no content
      (HEAD, or CONNECT with a status of 2xx) and the part ends with its
      first empty line.  No length, no transfer coding, no field is read;
    - [by_blank], [blank_same]: that as a judge, without [RspOctets]; the
      verdict is the same with it ([blank_deeds], [blank_verdict]);
    - [std_cut_other]: with HF's own client, a response is given up at such
      an end only if the client ended it for a request of another number.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Dead.
From FvHttp Require Import Bytes Grammar Spec Response RRole HFOctets HFClientRead HFGiven HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TREnd TREnds TRBook TRSafe TRSettled TRHop TRCommon TRGate TRDesync TRPledge TRShape TRUnits TRSpots TRRelay TRSides TRLink TRLinks TRMade1 FSEnd FSEnd21 FSCand FSCandSide FSCandState FSCandAsk FSJoinAsk FSPledge.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** What was done, and no grammar *)
Inductive bare (t : list xev) : deed bool -> Prop :=
| B_ask i y : nth_error (begun t) i = Some y -> bare t (Put true (qi_at y) (qi_at y + len (qi_text y)) Over)
| B_asked i y : nth_error (begun t) i = Some y -> bare t (Asked (true, qi_at y) i)
| B_take t1 t2 a n f : t = t1 ++ t2 -> In (a, n, f) (bk_got (book_of t1)) -> bare t (Got true a (a + n) f)
| B_out g l s : In (g, l, s) (gives_ t) -> bare t (Put false (ri_at g) (Nat.min (stop g) (wrote_ t)) Open_)
| B_then_s g l s : In (g, l, s) (gives_ t) -> bare t (Then_ false (false, ri_at g) (fate_of l s))
| B_read i a z f s : In (i, a, z, f, s) (files_ t) -> a < z -> bare t (Got false a z true)
| B_used i a z f s p : In (i, a, z, f, s) (files_ t) -> a <= p < z -> bare t (Used (false, p) i)
| B_then_c i a z f s : In (i, a, z, f, s) (files_ t) -> a < z -> bare t (Then_ true (false, a) (fate_of f s)).

(** ** The ends, by anyone's word *)
Section Word.
Variables (Fr : HFXRun.rinst -> Prop) (J : judge) (t : list xev).
Inductive put_by : deed bool -> Prop :=
| P_bare d : put_rsp d = false -> bare t d -> put_by d
| P_sent g l s : In (g, l, s) (gives_ t) -> put_by (Put false (ri_at g) (Nat.min (stop g) (wrote_ t)) Open_)
| P_full g l s : In (g, l, s) (gives_ t) -> Fr g -> stop g <= wrote_ t -> put_by (Put false (ri_at g) (stop g) Over)
| P_shut g l s : In (g, l, s) (gives_ t) -> ~ Fr g -> In XsShut t -> put_by (Put false (ri_at g) (Nat.min (stop g) (wrote_ t)) Over)
| P_whole g l s : In (g, l, s) (gives_ t) -> Fr g -> In XsShut t -> ri_at g < wrote_ t < stop g -> Is_whole J t g -> put_by (Put false (ri_at g) (wrote_ t) Over)
| P_cut g l s : In (g, l, s) (gives_ t) -> Fr g -> In XsShut t -> ri_at g < wrote_ t < stop g -> Is_cut J t g -> put_by (Put false (ri_at g) (wrote_ t) Cut).
Definition Given_up : Prop := In XsShut t /\ exists g, Ended_here t g /\ Fr g /\ Is_cut J t g.
(** An end that is not in force. *)
Definition Open_by : Prop := exists g, Ended_here t g /\ ~ (stop g <= wrote_ t \/ In XsShut t /\ (~ Fr g \/ Is_whole J t g \/ Is_cut J t g)).
End Word.
(** The server has shut, and the client ended a response just there. *)
Definition At_close (t : list xev) : Prop := In XsShut t /\ exists g, Ended_here t g.
Lemma given_close Fr J t : Given_up Fr J t -> At_close t.
Proof. intros (S & g & E & _). split; [exact S|eauto]. Qed.
Theorem open_off Fr J t : ~ At_close t -> (Open_by Fr J t <-> exists g, Ended_here t g).
Proof.
  intros N. split; intros (g & E); [destruct E as [E _]; eauto|]. exists g. split; [exact E|]. intros [L|[Sh _]]; [destruct E as (? & ? & ? & ? & ? & _ & _ & L'); lia|apply N; split; eauto].
Qed.

Section Any0.
Variables (Fr : HFXRun.rinst -> Prop) (J : judge) (t : list xev).
Local Abbreviation F := (put_by Fr J t).
Lemma bare_put d : bare t d -> F d.
Proof. intros H. destruct (put_rsp d) eqn:N; [|now apply P_bare]. inversion H; subst; try discriminate N. eapply P_sent; eassumption. Qed.
Theorem given_desync : Given_up Fr J t -> Desync F.
Proof.
  intros (Sh & g & (l & s & i & f & s' & I & K & L) & Kf & V).
  left. apply (DM_cut _ false (ri_at g) (wrote_ t) (wrote_ t)); [exact (P_cut _ _ _ _ _ _ I Kf Sh L V)| |lia]. apply P_bare; [reflexivity|]. exact (B_read t _ _ _ _ _ K ltac:(lia)).
Qed.
End Any0.
Section Ends.
Variable t : list xev.
Hypothesis S : Shape t.
Local Abbreviation some_ := (sh_some no_for no_none t S).
(** There is one such response. *)
Theorem one_response g g' : Ended_here t g -> Ended_here t g' -> g = g'.
Proof.
  intros (l & s & i & f & x & I & _ & L) (l' & s' & i' & f' & x' & I' & _ & L').
  refine (sh_same _ S _ _ (Nat.max (ri_at g) (ri_at g')) (gives_in _ _ _ _ I) (gives_in _ _ _ _ I') _ _); lia.
Qed.
Lemma got_bare a z v : bare t (Got false a z v) -> v = true /\ a < z <= wrote_ t /\ exists i f s, In (i, a, z, f, s) (files_ t).
Proof. intros G. inversion G as [| | | | |i a0 z0 f s I L| |]; subst. split; [reflexivity|]. destruct (h_file _ S _ _ _ _ _ I). split; [lia|eauto]. Qed.
(** To read past the end of a response is to run into the next one. *)
Lemma past g l s z' v : In (g, l, s) (gives_ t) -> bare t (Got false (ri_at g) z' v) -> Nat.min (stop g) (wrote_ t) < z' -> Desync (bare t).
Proof.
  intros I G L. destruct (got_bare _ _ _ G) as (_ & Lz & _). pose proof (some_ _ (gives_in _ _ _ _ I)) as Sg. destruct (sh_at no_for _ S (stop g) ltac:(lia)) as (g' & l' & s' & I' & Lg).
  assert (X : ri_at g' = stop g).
  { destruct (Nat.eq_dec (ri_at g') (stop g)) as [X|X]; [exact X|exfalso]. assert (g = g') as <- by (refine (sh_same _ S _ _ (stop g - 1) (gives_in _ _ _ _ I) (gives_in _ _ _ _ I') _ _); lia). lia. }
  left. refine (DM_across _ false (ri_at g') (Nat.min (stop g') (wrote_ t)) Open_ (ri_at g) z' v (B_out _ _ _ _ I') G _ _); lia.
Qed.
Section Any.
Variables (Fr : HFXRun.rinst -> Prop) (J : judge).
Local Abbreviation F := (put_by Fr J t).
Lemma put_rest d : F d -> put_rsp d = false -> bare t d.
Proof. intros H N. inversion H; subst; first [assumption|discriminate N]. Qed.
Lemma put_why a z e : F (Put false a z e) -> exists g l s, In (g, l, s) (gives_ t) /\ ri_at g = a /\ z = Nat.min (stop g) (wrote_ t) /\ bare t (Put false a z Open_) /\
  (e = Cut -> In XsShut t /\ Fr g /\ ri_at g < wrote_ t < stop g /\ Is_cut J t g).
Proof.
  intros H. assert (Q : exists g l s, In (g, l, s) (gives_ t) /\ ri_at g = a /\ z = Nat.min (stop g) (wrote_ t) /\ (e = Cut -> In XsShut t /\ Fr g /\ ri_at g < wrote_ t < stop g /\ Is_cut J t g)).
  { inversion H as [d N G|g l s I|g l s I K L|g l s I N Sh|g l s I K Sh L V|g l s I K Sh L V]; subst; try discriminate; exists g, l, s; (split; [exact I|]); (split; [reflexivity|]); (split; [lia|]); first [discriminate|auto]. }
  destruct Q as (g & l & s & I & <- & -> & C). exists g, l, s. split; [exact I|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact (B_out _ _ _ _ I)|exact C].
Qed.
(** FS95.  Whoever says what ends itself and what is whole, all that it can
    add is that the one response was given up. *)
Theorem ends_split : Desync F <-> Desync (bare t) \/ Given_up Fr J t.
Proof.
  split.
  - intros [D|[D|[D|D]]].
    + destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; (apply put_rest in G; [|now destruct l]); destruct l;
        try (left; left; (apply put_rest in P; [|reflexivity]); first [solve [eapply DM_inside; eassumption]|solve [eapply DM_across; eassumption]|solve [eapply DM_short; eassumption]|solve [eapply DM_long; eassumption]|solve [eapply DM_cut; eassumption]]);
        destruct (put_why _ _ _ P) as (g & l & s & I & Ea & Ez & O & C).
      * left. left. exact (DM_inside _ _ _ _ _ _ _ _ O G M).
      * left. left. exact (DM_across _ _ _ _ _ _ _ _ O G M1 M2).
      * left. left. exact (DM_short _ _ _ _ _ _ O G M).
      * left. subst a. apply (past _ _ _ _ _ I G). lia.
      * destruct (C eq_refl) as (Sh & K & L & V). destruct (got_bare _ _ _ G) as (_ & Lz & i & f & s' & Fi). destruct (Nat.lt_ge_cases z' z) as [X|X]; [left; left; exact (DM_short _ _ _ _ _ _ O G X)|right].
        split; [exact Sh|]. exists g. split; [|auto]. exists l, s, i, f, s'. assert (wrote_ t = z') as -> by lia. subst a. split; [exact I|]. split; [exact Fi|lia].
    + left. right. left. destruct D as (l & a & z & e & p & q & n & n' & P & L & M & A & U & N). apply put_rest in M, A, U; try reflexivity. destruct l; [apply put_rest in P; [|reflexivity]|destruct (put_why _ _ _ P) as (_ & _ & _ & _ & _ & _ & O & _)]; do 8 eexists; eauto 9.
    + left. right. right. left. destruct D as [m q n n' M A U N|l a z e p n P L M U|m r q q' q0 P M B N|m r q q' P M B|m r q P M].
      * apply put_rest in M, A, U; try reflexivity. eapply DA_other; eauto.
      * apply put_rest in M, U; try reflexivity. inversion M.
      * apply put_rest in P, M, B; try reflexivity. eapply DA_passed; eauto.
      * apply put_rest in P, M, B; try reflexivity. eapply DA_own; eauto.
      * apply put_rest in P, M; try reflexivity. eapply DA_passed_none; eauto.
    + left. right. right. right. destruct D as (m & x & y & A & B & N). apply put_rest in A, B; try reflexivity. exists m, x, y. auto.
  - intros [D|G]; [exact (desync_more _ _ (bare_put Fr J t) D)|exact (given_desync Fr J t G)].
Qed.
End Any.
End Ends.

(** ** SD 2.2 *)
Lemma rest_bare c d : put_rsp d = false -> (deeds_bound no_for no_none c no_pledge d <-> bare c d).
Proof.
  intros N. split.
  - intros [H|(a & n & [] & _)]. inversion H as [d0 B W|g q I F|g I F]; subst; [|destruct F|destruct F]. destruct W; try discriminate N; try discriminate B; econstructor; eassumption.
  - intros H. left. destruct H; try discriminate N; (apply Q_deed; [reflexivity|]); [eapply H_ask|eapply H_asked|eapply H_take|eapply H_then_s|eapply H_read|eapply H_used|eapply H_then_c]; eassumption.
Qed.
Theorem put_same c d : put_by Framed by_request c d <-> free_deeds c d.
Proof.
  unfold free_deeds, Deeds2. split; intros H; destruct H; first [apply F_rest; [assumption|now apply rest_bare]|apply P_bare; [assumption|now apply rest_bare]|eapply F_sent|eapply F_full|eapply F_shut|eapply F_whole|eapply F_cut|eapply P_sent|eapply P_full|eapply P_shut|eapply P_whole|eapply P_cut]; eassumption.
Qed.
(** The source and the use, which [TRMade1] records. *)
Definition Wrong_use (t : list rev1) : Prop := exists x p n, Takes t p n /\ (Made_none t x p \/ exists j y, Made_for t x p (true, qi_at y) /\ nth_error (begun (conn t)) j = Some y /\ j <> n).
Lemma stray_use t : Stray_on (free_side t) <-> Wrong_use t.
Proof.
  unfold Stray_on, Strays, Wrong_use. cbn [free_side s_takes s_none s_for s_deeds].
  assert (A : forall q j, free_deeds (conn t) (Asked q j) <-> exists y, nth_error (begun (conn t)) j = Some y /\ q = (true, qi_at y)).
  { intros q j. rewrite <- put_same. split; [intros H; apply put_rest in H; [|reflexivity]; inversion H; subst; eauto|intros (y & Y & ->); apply P_bare; [reflexivity|now apply B_asked]]. }
  split.
  - intros (x & p & n & T & [Z|(q & j & M & K & N)]); exists x, p, n; (split; [exact T|]); [now left|right]. apply A in K as (y & Y & ->). exists j, y. auto.
  - intros (x & p & n & T & [Z|(j & y & M & Y & N)]); exists x, p, n; (split; [exact T|]); [now left|right]. exists (true, qi_at y), j. split; [exact M|]. split; [apply A; eauto|exact N].
Qed.
(** What was done and recorded: no grammar, no rule for reading, no
    configuration, no other run. *)
Definition Bare (t : list rev1) : Prop := Desync (bare (conn t)) \/ Wrong_use t.
(** The verdict with other words for what ends itself and what is whole. *)
Definition Viol_by Fr J (t : list rev1) : Prop := Desync (put_by Fr J (conn t)) \/ Wrong_use t.
Definition Pending_by Fr J (t : list rev1) : Prop := ~ Viol_by Fr J t /\ Open_by Fr J (conn t).
Definition Safe_by Fr J (t : list rev1) : Prop := ~ Viol_by Fr J t /\ ~ Open_by Fr J (conn t).
Lemma desync0_by t : Desync0 t <-> Viol_by Framed by_request t.
Proof. rewrite by_octets0, stray_use. unfold Viol_by. rewrite (desync_same _ _ (put_same (conn t))). reflexivity. Qed.

Section Any.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Theorem by_split Fr J t b : RRun r cc sc t b -> (Viol_by Fr J t <-> Bare t \/ Given_up Fr J (conn t)).
Proof. intros R. unfold Viol_by, Bare. rewrite (ends_split _ (run_shape _ _ _ _ _ So (rrun_x _ _ _ _ _ R))). tauto. Qed.
Theorem bare_split t b : RRun r cc sc t b -> (Viol r cc sc t <-> Bare t \/ Given_up Framed by_request (conn t) \/ Misbound r cc sc (conn t)).
Proof. intros R. unfold Viol. rewrite (free_split _ _ _ So _ _ R), desync0_by, (by_split _ _ _ _ R). tauto. Qed.
(** Two words for it that differ do so at the one response alone. *)
Theorem verdict_any Fr J Fr' J' t b : RRun r cc sc t b -> (forall g, In XsShut (conn t) -> Ended_here (conn t) g -> (Fr g /\ Is_cut J (conn t) g <-> Fr' g /\ Is_cut J' (conn t) g)) -> (Viol_by Fr J t <-> Viol_by Fr' J' t).
Proof.
  intros R H. rewrite (by_split _ _ _ _ R), (by_split Fr' _ _ _ R). assert (Q : Given_up Fr J (conn t) <-> Given_up Fr' J' (conn t)); [|now rewrite Q].
  split; intros (Sh & g & E & K); (split; [exact Sh|]); exists g; (split; [exact E|]); now apply (H g Sh E).
Qed.
Theorem states_any Fr J Fr' J' t b : RRun r cc sc t b -> ~ At_close (conn t) -> (Viol_by Fr J t <-> Viol_by Fr' J' t) /\ (Pending_by Fr J t <-> Pending_by Fr' J' t) /\ (Safe_by Fr J t <-> Safe_by Fr' J' t).
Proof.
  intros R N. assert (V : Viol_by Fr J t <-> Viol_by Fr' J' t) by (apply (verdict_any _ _ _ _ _ _ R); intros g Sh E; destruct N; split; eauto).
  unfold Pending_by, Safe_by. rewrite V, (open_off Fr J _ N), (open_off Fr' J' _ N). tauto.
Qed.
End Any.

Section Std.
Variables (c : ccfg) (d : scfg).
Theorem bare_exact t b : RRun (std d) c d t b -> (Viol (std d) c d t <-> Bare t \/ Given_up Framed by_request (conn t)).
Proof. intros R. unfold Viol. rewrite (free_exact _ _ _ _ R), desync0_by, (by_split _ _ _ (solid_std d) _ _ _ _ R). reflexivity. Qed.
Theorem states_by t b : RRun (std d) c d t b -> (Viol (std d) c d t <-> Viol_by Framed by_request t) /\ (Pending (std d) c d t <-> Pending_by Framed by_request t) /\ (Safe (std d) c d t <-> Safe_by Framed by_request t).
Proof. intros R. unfold Pending, Safe, Pending_by, Safe_by, Viol. rewrite (free_exact _ _ _ _ R), desync0_by. tauto. Qed.
(** Nothing but what was done, unless the client ended a response where the
    server had shut in the midst of it. *)
Theorem off_close t b : RRun (std d) c d t b -> ~ At_close (conn t) ->
  (Viol (std d) c d t <-> Bare t) /\ (Pending (std d) c d t <-> ~ Bare t /\ exists g, Ended_here (conn t) g) /\ (Safe (std d) c d t <-> ~ Bare t /\ ~ exists g, Ended_here (conn t) g).
Proof.
  intros R N. assert (V : Viol (std d) c d t <-> Bare t) by (rewrite (bare_exact _ _ R); split; [intros [B|G]; [exact B|destruct (N (given_close _ _ _ G))]|now left]).
  unfold Pending, Safe. rewrite V. change (Unsettled (conn t)) with (Open_by Framed by_request (conn t)). rewrite (open_off _ _ _ N). tauto.
Qed.
(** And there it cannot be done without: if nothing else is wrong, the
    verdict is the answer. *)
Theorem close_asks t b g : RRun (std d) c d t b -> ~ Bare t -> In XsShut (conn t) -> Ended_here (conn t) g -> (Viol (std d) c d t <-> Framed g /\ Is_cut by_request (conn t) g).
Proof.
  intros R N Sh E. rewrite (bare_exact _ _ R). split; [|intros [F K]; right; split; [exact Sh|exists g; auto]].
  intros [B|(_ & g' & E' & K)]; [destruct (N B)|]. rewrite (one_response _ (run_shape _ _ _ _ _ (solid_std d) (rrun_x _ _ _ _ _ R)) _ _ E E'). exact K.
Qed.
End Std.

(** ** What is asked at the one response *)
Definition blank_here (x : bytes) : bool := match x with a :: b :: c :: d :: _ => byte_eqb a CR && byte_eqb b LF && byte_eqb c CR && byte_eqb d LF | _ => false end.
(** The octets up to the first empty line, with it. *)
Fixpoint head_len (x : bytes) : option nat := if blank_here x then Some 4 else match x with [] => None | _ :: x' => option_map S (head_len x') end.
(** An answer to that method has no content, where others with that status
    have: HEAD, and CONNECT if it is granted (RFC 9112 §6.3, items 1, 2). *)
Definition bare_for (m : bytes) (st : nat) : bool := bytes_eqb m s_HEAD || (bytes_eqb m s_CONNECT && (200 <=? st) && (st <? 300)).

Lemma head_len_cons b x : blank_here (b :: x) = false -> head_len (b :: x) = option_map S (head_len x).
Proof. intros H. cbn [head_len]. now rewrite H. Qed.
Lemma lf_lf : byte_eqb LF LF = true. Proof. reflexivity. Qed.
Lemma not_lf b : b <> LF -> byte_eqb b LF = false.
Proof. intros N. destruct (byte_eqb b LF) eqn:E; [now apply byte_eqb_eq in E|reflexivity]. Qed.
Lemma head_line c z : ~ In LF c -> head_len (c ++ CR :: LF :: z) = option_map (Nat.add (len c)) (head_len (CR :: LF :: z)).
Proof.
  induction c as [|b c IH]; intros N; [cbn [List.app len]; now destruct (head_len _)|]. cbn [List.app]. rewrite head_len_cons.
  - rewrite IH by (intros I; apply N; now right). destruct (head_len (CR :: LF :: z)); reflexivity.
  - assert (X : forall y, blank_here (b :: CR :: y) = false) by (intros [|? [|? y]]; cbn; try reflexivity; now rewrite andb_false_r).
    destruct c as [|b' c]; cbn [List.app]; [apply X|]. assert (b' <> LF) as Nb by (intros ->; apply N; right; now left). apply not_lf in Nb.
    destruct (c ++ CR :: LF :: z) as [|? [|? y]]; cbn; try reflexivity. now rewrite Nb, andb_false_r.
Qed.
Lemma head_next c z : ~ In LF c -> c <> [] -> head_len (CR :: LF :: c ++ CR :: LF :: z) = option_map (Nat.add (2 + len c)) (head_len (CR :: LF :: z)).
Proof.
  intros N Ne. rewrite head_len_cons.
  - rewrite head_len_cons by (destruct (c ++ CR :: LF :: z) as [|? [|? [|? y]]]; reflexivity). rewrite (head_line _ _ N). destruct (head_len (CR :: LF :: z)); reflexivity.
  - destruct c as [|b c]; [now destruct Ne|]. cbn [List.app]. destruct c as [|b' c]; cbn [List.app]; [cbn; now rewrite andb_false_r|]. assert (b' <> LF) as Nb by (intros ->; apply N; right; now left). apply not_lf in Nb. cbn. now rewrite Nb, andb_false_r.
Qed.
Lemma strict_line pos x c x' : pline strict pos x = LOk c x' -> x = c ++ CR :: LF :: x' /\ ~ In LF c.
Proof.
  unfold pline, line, next_line. destruct (split_lf x) as [[raw y]|] eqn:E; [|discriminate]. apply split_lf_spec in E as [-> N]. destruct (strip_cr raw) as [c0|] eqn:C; [|destruct pos; discriminate].
  destruct pos; cbn; intros [= <- <-]; apply Dead.strip_cr_some in C; subst raw; (split; [now rewrite <- app_assoc|intros I; apply N, in_or_app; now left]).
Qed.
Lemma head_fields cur first x fs x' : Fields strict PFields cur first x fs x' -> exists u, x = u ++ x' /\ head_len (CR :: LF :: x) = Some (2 + len u).
Proof.
  induction 1 as [cur first x x' o L Fl|cur first x x1 n r o fs x' L M Fl _ (u & -> & H)| | |]; try solve [match goal with W : _ strict = true |- _ => discriminate W | W : _ strict _ = true |- _ => discriminate W end].
  - apply strict_line in L as [-> _]. exists [CR; LF]. split; reflexivity.
  - apply strict_line in L as [-> N]. exists ((n ++ COLON :: r) ++ [CR; LF] ++ u). split; [rewrite <- !app_assoc; reflexivity|]. rewrite head_next, H; [|exact N|destruct n; discriminate]. cbn [option_map]. f_equal. rewrite !length_app. cbn. lia.
Qed.
Theorem head_end x ver st rs fs x' : RHead rstrict x ver st rs fs x' -> exists u, x = u ++ x' /\ head_len x = Some (len u).
Proof.
  intros H. destruct H as [x c x1 ver st rs fs x' L _ F]. cbn [rp_base rstrict] in *. apply strict_line in L as [-> N]. apply head_fields in F as (u & -> & H). exists (c ++ [CR; LF] ++ u). split; [rewrite <- !app_assoc; reflexivity|].
  rewrite (head_line _ _ N), H. cbn [option_map]. f_equal. rewrite !length_app. cbn. lia.
Qed.
Lemma blank_cut w y : 4 <= len w -> blank_here (w ++ y) = blank_here w.
Proof. intros L. destruct w as [|? [|? [|? [|? w]]]]; cbn in L; try lia. reflexivity. Qed.
Lemma head_low x n : head_len x = Some n -> 4 <= n <= len x.
Proof.
  revert n. induction x as [|b x IH]; intros n; [discriminate|]. cbn [head_len]. destruct (blank_here (b :: x)) eqn:B; [intros [= <-]; destruct x as [|? [|? [|? x]]]; cbn in B; try discriminate; cbn; lia|].
  destruct (head_len x) as [k|]; [|discriminate]. intros [= <-]. specialize (IH _ eq_refl). cbn. lia.
Qed.
Lemma head_more w y n : head_len w = Some n -> head_len (w ++ y) = Some n.
Proof.
  revert n. induction w as [|b w IH]; intros n H; [discriminate H|]. pose proof (head_low _ _ H) as L. change ((b :: w) ++ y) with (b :: (w ++ y)). cbn [head_len] in H |- *. change (b :: w ++ y) with ((b :: w) ++ y). rewrite blank_cut by lia.
  destruct (blank_here (b :: w)); [exact H|]. destruct (head_len w) as [k|]; [|discriminate H]. now rewrite (IH _ eq_refl).
Qed.
Lemma head_less w y n : head_len (w ++ y) = Some n -> n <= len w -> head_len w = Some n.
Proof.
  revert n. induction w as [|b w IH]; intros n H L; [pose proof (head_low _ _ H); cbn in L; lia|]. pose proof (head_low _ _ H) as L0. change ((b :: w) ++ y) with (b :: (w ++ y)) in H. cbn [head_len] in H |- *. change (b :: w ++ y) with ((b :: w) ++ y) in H. rewrite blank_cut in H by lia.
  destruct (blank_here (b :: w)); [exact H|]. destruct (head_len (w ++ y)) as [k|]; [|discriminate H]. injection H as <-. cbn in L. now rewrite (IH _ eq_refl) by lia.
Qed.

(** A proper part of a text that ends itself. *)
Theorem whole_is m0 m w y r0 k0 : RspOctets rstrict m0 (w ++ y) r0 k0 -> y <> [] -> (Whole_for m w <-> bare_for m (rsp_status r0) = true /\ head_len w = Some (len w)).
Proof.
  intros U0 Ny. pose proof (proj2 (U0 false) []) as T. cbv beta in T. rewrite app_nil_r in T. inversion T as [? maj' minor' st' rs' fs' x1' b' tr' ? c0' ? Hh' V' B' K']; subst. cbn [rsp_status].
  assert (Full : tunnel m0 st' = false /\ no_body m0 st' = false \/ x1' = []) by (inversion B'; subst; auto).
  destruct (head_end _ _ _ _ _ _ Hh') as (h' & Eh' & Hl). split.
  - intros (r & k & U). pose proof (proj2 (U false) y) as L. cbv beta in L. inversion L as [? maj minor st rs fs x1 b tr ? c0 ? Hh V B K]; subst.
    destruct (rhead_one _ _ _ _ _ _ _ _ _ _ _ (RHead_mono _ _ (rprofile_le_lenient _) _ _ _ _ _ _ Hh) (RHead_mono _ _ (rprofile_le_lenient _) _ _ _ _ _ _ Hh')) as (Ev & Es & _ & _ & Ex). injection Ev as Ev. subst st' minor' x1'.
    assert (C : (tunnel m st = true \/ no_body m st = true) /\ x1 = y).
    { inversion B as [? Tu|? Tu Nb|? Tu Nb Te Eo|? Tu Nb E1 E2 Eo|? ? ? ? forced Tu Nb Ne Bo]; subst; try discriminate; [auto|auto|exfalso].
      destruct (body_cut _ _ _ _ _ _ _ _ Bo) as (v & Ex & _). destruct Full as [[T0 N0]|X]; [|rewrite X in Ex; symmetry in Ex; apply app_eq_nil in Ex as [_ X']; exact (Ny X')].
      inversion B' as [? Tu'|? Tu' Nb'|? Tu' Nb' Te Eo|? Tu' Nb' E1 E2 Eo|? ? ? ? forced' Tu' Nb' Ne' Bo']; subst; try discriminate; try congruence.
      refine (Ny (eq_sym (proj1 (rsp_one_cut rstrict rstrict false m _ _ _ _ _ _ _ _ L)))). exact (Rs_intro _ _ _ _ 1 minor st rs' fs' _ _ _ _ _ _ Hh' eq_refl (RB_framed _ _ _ _ _ _ _ _ _ _ forced' Tu Nb Ne' Bo') K'). }
    destruct C as [C ->]. destruct Full as [[T0 N0]|X]; [|now destruct Ny]. apply app_inv_tail in Eh' as <-. split; [|exact (head_less _ _ _ Hl (le_n _))].
    unfold bare_for, tunnel, no_body in *. destruct (bytes_eqb m s_HEAD); [reflexivity|]. apply orb_false_iff in T0 as [_ T0]. rewrite T0 in C. cbn [orb] in N0, C. apply orb_false_iff in N0 as [N0 N1]. apply orb_false_iff in N0 as [N0 N2]. apply orb_false_iff in N0 as [_ N0]. rewrite N0, N1, N2 in C. destruct C as [C|C]; [|discriminate C]. now rewrite orb_false_r in C.
  - intros [Bf Hw]. apply (head_more _ y) in Hw. rewrite Hl in Hw. injection Hw as Hw. assert (w = h' /\ y = x1') as [-> ->] by (apply app_eq_app in Eh' as (z & [[-> ->]|[-> ->]]); rewrite length_app in Hw; (destruct z; [now rewrite app_nil_r|cbn in Hw; lia])).
    destruct (rhead_cut _ _ _ _ _ _ _ Hh') as (h & Eh & _ & G). apply app_inv_tail in Eh as <-. refine (bare_strict _ _ _ _ _ _ _ Hh' _ _ eq_refl G).
    unfold bare_for, tunnel, no_body in *. apply orb_true_iff in Bf as [-> | ->]; [right; reflexivity|now left].
Qed.
(** The same as a judge.  It knows the method of the request, the status,
    and where the first empty line is. *)
Definition by_blank : judge := Judge
  (fun t g => exists y, nth_error (begun t) (ri_group g) = Some y /\ (bare_for (req_method (qi_req y)) (rsp_status (ri_rsp g)) = true /\ head_len (TRHop.put_of t g) = Some (len (TRHop.put_of t g))))
  (fun t g => exists y, nth_error (begun t) (ri_group g) = Some y /\ ~ (bare_for (req_method (qi_req y)) (rsp_status (ri_rsp g)) = true /\ head_len (TRHop.put_of t g) = Some (len (TRHop.put_of t g)))).
Theorem blank_same t g : Framed g -> ri_at g < wrote_ t < stop g -> (Is_whole by_request t g <-> Is_whole by_blank t g) /\ (Is_cut by_request t g <-> Is_cut by_blank t g).
Proof.
  intros (m0 & k0 & U) L. destruct (put_split _ _ L) as (y & E & Ny). rewrite E in U. cbn [by_request by_blank Is_whole Is_cut].
  split; split; intros (q & Q & V); exists q; (split; [exact Q|]); pose proof (whole_is _ (req_method (qi_req q)) _ _ _ _ U Ny) as W; tauto.
Qed.
(** So the deeds are the same, one by one, on any execution. *)
Theorem blank_deeds t d : put_by Framed by_request t d <-> put_by Framed by_blank t d.
Proof. split; intros H; destruct H; first [now apply P_bare|eapply P_sent; eassumption|eapply P_full; eassumption|eapply P_shut; eassumption|eapply P_whole; try eassumption; now apply blank_same|eapply P_cut; try eassumption; now apply blank_same]. Qed.
Section Blank.
Variables (c : ccfg) (d : scfg).
Theorem blank_verdict t b : RRun (std d) c d t b -> (Viol (std d) c d t <-> Viol_by Framed by_blank t) /\ (Pending (std d) c d t <-> Pending_by Framed by_blank t) /\ (Safe (std d) c d t <-> Safe_by Framed by_blank t).
Proof.
  intros R. destruct (states_by _ _ _ _ R) as (A & B & C). rewrite A, B, C. clear A B C.
  assert (V : Viol_by Framed by_request t <-> Viol_by Framed by_blank t).
  { apply (verdict_any _ _ _ (solid_std d) _ _ _ _ _ _ R). intros g _ (? & ? & ? & ? & ? & _ & _ & L). split; intros [F K]; (split; [exact F|]); now apply (blank_same _ _ F L). }
  assert (O : Open_by Framed by_request (conn t) <-> Open_by Framed by_blank (conn t)).
  { split; intros (g & E & N); exists g; (split; [exact E|]); intros H; destruct E as (? & ? & ? & ? & ? & _ & _ & L); (destruct H as [H|[Sh H]]; [lia|]); apply N; right; (split; [exact Sh|]); left; intros F; apply N; right; (split; [exact Sh|]);
      destruct (blank_same _ _ F L) as [W C]; tauto. }
  unfold Pending_by, Safe_by. rewrite V, O. tauto.
Qed.
End Blank.

(** ** With HF's own client *)
(** A text read to the end of the connection is no part of one that ends
    itself ([TRSettled.close_whole], for the lenient grammar). *)
Lemma close_no_part m m' w y r r' k : ByClose rlenient m w r' -> RspOctets rstrict m' (w ++ y) r k -> y = [].
Proof.
  intros (minor & st & rs & fs & h & Hh & _ & _ & _ & T & N & D) U. pose proof (proj2 (U false) []) as R. cbv beta in R. rewrite app_nil_r in R.
  inversion R as [? maj minor' st' rs' fs' x1 b tr ? c0 ? Hh' V B K]; subst. destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (u & Ew & _ & G). rewrite Ew, <- app_assoc in Hh'. pose proof (G (rsp_body r' ++ y)) as G1.
  destruct (rhead_one _ _ _ _ _ _ _ _ _ _ _ (RHead_mono _ _ (rprofile_le_lenient _) _ _ _ _ _ _ Hh') G1) as (Ev & Es & _ & Sf & Ex). injection Ev as Ev. subst st' minor'.
  assert (Z : x1 = [] -> y = []) by (intros Z; rewrite Z in Ex; symmetry in Ex; now apply app_eq_nil in Ex).
  inversion B; subst; try discriminate; try (apply Z; congruence).
  exfalso. match goal with X : Body _ _ _ _ _ _ _ _ |- _ => apply Body_framing in X end. destruct D as [(D1 & D3 & D4 & D2 & D5)|[D1 D2]].
  - eapply (HFServerRead.faulty_not_framed _ _ _ _ _ (SpRun.fs_sim_sym _ _ Sf)); [left; split; eassumption|eassumption].
  - match goal with Y : _ <> [] \/ _ <> [] |- _ => destruct Y as [Y|Y]; apply Y end; [exact (proj1 (HFServerRead.none_sim _ _ _ (SpRun.fs_sim_sym _ _ Sf)) D1)|exact (proj1 (HFServerRead.none_sim _ _ _ (SpRun.fs_sim_sym _ _ Sf)) D2)].
Qed.
(** What the client has for a response is one to the method of the request
    that it has it for. *)
Theorem client_read r c d t b i a z f s : QARead.Run r c d t b -> In (i, a, z, f, s) (files_ t) -> a < z ->
  exists y, nth_error (begun t) i = Some y /\ exists rs, (exists k, RspOctets rlenient (req_method (qi_req y)) (firstn (z - a) (skipn a (outs ToClient t))) rs k) \/ ByClose rlenient (req_method (qi_req y)) (firstn (z - a) (skipn a (outs ToClient t))) rs.
Proof.
  intros R. revert i a z f s. induction R as [|t b e b' R IH S1]; intros i a z f s I Lz; [destruct I|]. unfold files_ in I. rewrite flat_map_app in I. cbn [flat_map] in I. rewrite app_nil_r in I.
  assert (Eo : outs ToClient (t ++ [e]) = outs ToClient t ++ put ToClient e) by (unfold outs; rewrite flat_map_app; cbn; now rewrite app_nil_r).
  assert (Keep : forall y w, outs ToClient t = y ++ w -> z <= len y -> firstn (z - a) (skipn a (outs ToClient (t ++ [e]))) = firstn (z - a) (skipn a y)).
  { intros y w E L. rewrite Eo, E, <- app_assoc, skipn_app, firstn_app. replace (z - a - len (skipn a y)) with 0 by (rewrite length_skipn; lia). cbn. apply app_nil_r. }
  apply in_app_or in I as [I|I].
  - pose proof (file_out _ _ _ _ _ _ _ _ _ _ R I) as L. rewrite (Keep _ [] (eq_sym (app_nil_r _)) L). destruct (IH _ _ _ _ _ I Lz) as (y & Y & H). exists y. split; [|exact H]. rewrite begun_app. now apply nth_app.
  - destruct b as [k s0].
    assert (D : exists fin, Declares e i a z fin). { destruct e; cbn [ev_files] in I; try (destruct I; fail); destruct I as [[= <- <- <- <- _]|[]]; eexists; constructor. }
    destruct D as (fin & D). destruct (said_fits _ _ _ _ _ _ _ _ _ _ _ _ R S1 D) as (_ & _ & q & rs & ck & [Rq Lp Rs] & _).
    destruct (run_there _ _ _ _ _ _ R) as (Ea & _). destruct (proj2 (QAKeep.both_begin _ _ _ _ _ R)) as (w & B). pose proof (QAKeep.state_outs _ _ _ ToClient _ _ R) as Es. cbn in B, Es. rewrite Es, Ea in B.
    unfold request_at in Rq. destruct (nth_error (begun t) i) as [y|] eqn:Y; [|apply nth_error_None in Y; rewrite (proj2 (nth_error_None _ _)) in Rq; [discriminate Rq|now rewrite length_map]].
    rewrite (map_nth_error qi_req _ _ Y) in Rq. injection Rq as <-. exists y. split; [rewrite begun_app; now apply nth_app|]. rewrite (Keep _ _ B (proj2 Lp)).
    set (X := ins ToClient t) in *. assert (Cut : skipn a X = firstn (z - a) (skipn a X) ++ skipn z X) by (rewrite <- (firstn_skipn (z - a) (skipn a X)) at 1; rewrite skipn_skipn; now replace (z - a + a) with z by lia).
    exists rs. assert (Q : (exists u, skipn a X = u ++ skipn z X /\ RspOctets rlenient (req_method (qi_req y)) u rs ck) \/ ByClose rlenient (req_method (qi_req y)) (skipn a X) rs /\ skipn z X = []).
    { destruct (finished (seen t)); [apply rsp_octets_or_close in Rs as [Q|(Q1 & Q2 & _)]; auto|left; now apply rsp_octets]. }
    destruct Q as [(u & Eu & U)|[Bc Z]]; [left; exists ck|right]; [rewrite Cut in Eu; apply app_inv_tail in Eu as ->; exact U|]. rewrite Cut, Z, app_nil_r in Bc. exact Bc.
Qed.
(** So at the one response it is given up only if the client has it for a
    request of another number than the server. *)
Theorem std_cut_other r c d t b g i f s : QARead.Run r c d t b -> Ended_here t g -> Framed g -> Is_cut by_request t g -> In (i, ri_at g, wrote_ t, f, s) (files_ t) -> i <> ri_group g.
Proof.
  intros R E Fr C I ->. destruct E as (l & s1 & _ & _ & _ & Ig & _ & L). destruct (client_read _ _ _ _ _ _ _ _ _ _ R I (proj1 L)) as (y & Y & rs & H). rewrite (FSJoinAsk.put_is _ _ _ _ _ _ R (gives_in _ _ _ _ Ig) L) in H.
  destruct H as [(k & U)|U].
  - destruct (cut_any _ _ Fr L C) as (y' & Y' & N). rewrite Y in Y'. injection Y' as <-. exact (N _ _ U).
  - destruct (put_split _ _ L) as (z & Ez & Nz). destruct Fr as (m0 & k0 & U0). rewrite Ez in U0. exact (Nz (close_no_part _ _ _ _ _ _ _ U U0)).
Qed.
