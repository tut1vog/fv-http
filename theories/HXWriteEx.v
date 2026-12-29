(** * HFX98 (file HXWriteEx): what can be written now, at the least that
      shows it

    - [take_apart]: in every execution, whatever the three rules are: if
      the server took a message to stop elsewhere than its writer did, the
      claims of the two do not go together ([TRCommon.Core] fails).  It
      asks nothing of the octets, and nothing in [HXWrite] says that the
      two ends agree;
    - [beyond]: a request that the strict grammar does not have is written
      here, and in no execution of [QARecv.RRun], whatever its rules;
    - [any_take]: a client writes any requests in any octets, and a server
      with a rule of its own takes any beginning of what came in for a
      request.  So each pair (where the writer ends, where the reader
      ends) has an execution;
    - [one_for_two]: the server may be HF's own.  Octets that are two
      requests to it, written by a client that means one.

    The requests are variables: there is no message here for use on
    anything. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response H1Ser HFOctets HFServerRead HFClientRead HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QARecv HXWrite TRBook TRCommon TRHop.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Two ends of one message *)
Section Any.
Variables (w : wrule) (h : krule) (r : rule) (c : ccfg) (d : scfg).
Local Abbreviation run := (WRun w h r c d).
Lemma write_pos t b : run t b -> bk_pos (book_of t) = spos (snd b) /\ len (s_in (snd b)) <= len (s_all (snd b)).
Proof.
  induction 1 as [|t [k s] e b' _ [P L] S]; [split; reflexivity|]. destruct (wstep_facts _ _ _ _ _ _ _ _ S) as (-> & F). clear S. rewrite book_snoc. unfold spos in *. cbn [snd xapply] in *. destruct (book_of t) as [i p g en wt bk]. cbn [bk_pos] in P. subst p.
  destruct e; cbn [enter sapply s_in s_all bk_pos] in *; rewrite ?length_app, ?length_skipn; try (split; lia); cbn [wfacts xfacts snd] in F; unfold spos in F.
  - split; [|lia]. destruct wt; [cbn [bk_pos]; lia|]. destruct (_ <? _); [cbn [bk_pos]; lia|]. destruct (_ && _); cbn [bk_pos]; lia.
  - split; lia.
Qed.
Lemma write_got t i q a z m due b : run (t ++ [XsTake i (Took q) a z m due]) b -> a < z -> In (a, z - a, true) (bk_got (book_of (t ++ [XsTake i (Took q) a z m due]))).
Proof.
  intros R L. destruct (write_last _ _ _ _ _ _ _ _ R) as ([k s] & R0 & S). destruct (wstep_facts _ _ _ _ _ _ _ _ S) as (_ & F). destruct (write_pos _ _ R0) as [P _]. cbn [wfacts xfacts snd] in *. destruct F as (_ & A & _). rewrite <- A in P.
  rewrite book_snoc. destruct (book_of t) as [i0 p g en wt bk]. cbn [bk_pos] in P. subst p. cbn [enter]. destruct wt; [cbn [bk_got]; apply in_or_app; right; now left|].
  rewrite (proj2 (Nat.ltb_lt a z) L). cbn [bk_got]. apply in_or_app. right. now left.
Qed.
Theorem take_apart t b y i q z m due : run t b -> In y (begun t) -> In (XsTake i (Took q) (qi_at y) z m due) t -> qi_at y < z -> qi_text y <> [] -> z <> qi_at y + len (qi_text y) -> ~ Core (Wire t).
Proof.
  intros R Iy Ie L Nt Nz C. apply In_nth_error in Iy as (n & Ny). apply in_split in Ie as (t1 & t2 & E). assert (E' : t = (t1 ++ [XsTake i (Took q) (qi_at y) z m due]) ++ t2) by (rewrite <- app_assoc; exact E).
  pose proof R as R'. rewrite E' in R'. destruct (write_split _ _ _ _ _ _ _ _ R') as (b1 & R1). pose proof (write_got _ _ _ _ _ _ _ _ R1 L) as G. assert (T0 : 0 < len (qi_text y)) by (destruct (qi_text y); [now destruct Nt|cbn; lia]).
  pose proof (W_req t n y Ny) as S1. pose proof (W_got t _ _ _ _ _ E' G) as S2. cbn iota in S2. replace (qi_at y + over_ (z - qi_at y)) with z in S2 by (unfold over_; lia).
  destruct (k_line _ C _ _ S1 S2) as (_ & _ & _ & W1 & W2); [split; [reflexivity|]; cbn; lia|]. destruct (W1 eq_refl) as [X _]. destruct (W2 eq_refl) as [Y _]. cbn in X, Y. lia.
Qed.
End Any.

(** ** What was not there before *)
Theorem beyond c d q u : ~ strictly q u -> SaysAlways (c_persist c) (req_fields q) -> says_close (req_fields q) = false ->
  exists t b, WRun freely (kstd c) (std d) c d t b /\ In (q, u) (map (fun y => (qi_req y, qi_text y)) (begun t)) /\ forall h r b', ~ RRun h r c d t b'.
Proof.
  intros N Sa Nc. destruct (proj1 (writes_one freely (kstd c) (std d) c d q u Sa Nc) I) as (t & b & R & B). exists t, b. split; [exact R|]. split; [rewrite B; now left|].
  intros h r b' R'. apply write_std, begun_ruled in R'. destruct (begun t) as [|y [|]]; try discriminate B. injection B as <- <-. inversion R'; contradiction.
Qed.

(** ** Any two ends *)
Theorem any_take c d q u l q' z : SaysAlways (c_persist c) (req_fields q) -> says_close (req_fields q) = false -> u <> [] ->
  Forall (fun x => SaysAlways (c_persist c) (req_fields (fst x)) /\ says_close (req_fields (fst x)) = false) l -> 0 < z <= len (written ((q, u) :: l)) ->
  exists t b, WRun freely (kstd c) any c d t b /\ map (fun y => (qi_req y, qi_text y)) (begun t) = (q, u) :: l /\ In (XsTake 0 (Took q') 0 z Reading false) t /\ (z <> len u -> ~ Core (Wire t)).
Proof.
  intros Sa Nc Nu F Z. destruct (write_arrives freely (kstd c) any c d ((q, u) :: l) (written ((q, u) :: l))) as (t & [k s] & R & B & O & T & Is & M & I & Al & Lg & W & E).
  - constructor; [split; [exact I|auto]|]. revert F. apply Forall_impl. intros x H. split; [exact I|exact H].
  - exists []. now rewrite app_nil_r.
  - cbn [snd] in *. set (e := XsTake 0 (Took q') 0 z Reading false). assert (R' : WRun freely (kstd c) any c d (t ++ [e]) (xapply e (k, s))).
    { econstructor; [exact R|]. split; [|split; [reflexivity|]].
      - split; [split; [exact W|]; split; [intros x X; discriminate X|exact Logic.I]|]. split; [exact (proj1 (both_ways _ _ _ _ _ _ _ R))|apply fin_same].
      - cbn. unfold spos. rewrite Lg, I, Al, Nat.sub_diag. repeat split; lia. }
    exists (t ++ [e]), (xapply e (k, s)). split; [exact R'|]. split; [unfold begun in *; rewrite snoc_flat, app_nil_r; exact B|]. split; [apply in_or_app; right; now left|].
    intros Nz. destruct (write_lies _ _ _ _ _ ToServer _ _ R) as (Tl & _). unfold begun in B. destruct (flat_map ev_begun t) as [|y l0] eqn:Eb; [discriminate B|]. injection B as Eq Eu _.
    assert (A0 : qi_at y = 0). { assert (Mm : mades ToServer t = map IReq (flat_map ev_begun t)) by (unfold mades; clear; induction t as [|x t IH]; [reflexivity|]; cbn [flat_map]; rewrite IH, map_app; destruct x; reflexivity). rewrite Mm, Eb in Tl. exact (proj1 Tl). }
    refine (take_apart _ _ _ _ _ _ _ y 0 q' z Reading false R' _ _ _ _ _).
    + unfold begun. rewrite snoc_flat, Eb. now left.
    + rewrite A0. apply in_or_app. right. now left.
    + lia.
    + now rewrite Eu.
    + rewrite A0, Eu. exact Nz.
Qed.

(** ** One for two, with HF's own server *)
Lemma hf_step w c d k s e b : Kept (k, s) -> ev_begun e = [] -> XStep c d (k, s) e b -> WStep w (kstd c) (std d) c d (k, s) e b.
Proof. intros K N S. apply (wstep_other _ _ _ _ _ _ _ _ N), rstep_std. exact (proj2 (step_std _ _ _ _ _ K) S). Qed.
Lemma long q : Fine q -> 0 < len (ser q).
Proof. intros (N & _). destruct (ser q); [now destruct N|cbn; lia]. Qed.
Theorem one_for_two c d q q1 q2 : Fine q1 -> Fine q2 -> ReqPersists (k_proxy d) q1 -> ReqPersists (k_proxy d) q2 -> SaysAlways (c_persist c) (req_fields q) -> says_close (req_fields q) = false ->
  let u := ser q1 ++ ser q2 in exists t b, WRun freely (kstd c) (std d) c d t b /\ map (fun y => (qi_req y, qi_text y)) (begun t) = [(q, u)] /\ s_log (snd b) = [Took q1; Took q2] /\
    In (XsTake 0 (Took q1) 0 (len (ser q1)) Reading false) t /\ In (XsTake 1 (Took q2) (len (ser q1)) (len u) Reading false) t /\
    ~ Core (Wire t) /\ forall h r b', ~ RRun h r c d t b'.
Proof.
  intros F1 F2 P1 P2 Sa Nc u. pose proof (long _ F1) as L1. pose proof (long _ F2) as L2.
  destruct (write_arrives freely (kstd c) (std d) c d [(q, u)] u) as (t & [k s] & R & B & O & T & Is & M & I & Al & Lg & W & E).
  - repeat constructor; assumption.
  - exists []. unfold written. cbn. now rewrite !app_nil_r.
  - cbn [snd] in *. set (e1 := XsTake 0 (Took q1) 0 (len (ser q1)) Reading false). set (e2 := XsTake 1 (Took q2) (len (ser q1)) (len u) Reading false).
    assert (Sp : spos s = 0) by (unfold spos; rewrite I, Al; apply Nat.sub_diag).
    assert (R1 : WRun freely (kstd c) (std d) c d (t ++ [e1]) (xapply e1 (k, s))).
    { econstructor; [exact R|]. pose proof (x_take c d k s q1 (ser q2) W M I F1 P1 ltac:(rewrite I, Al; lia) (proj1 (both_ways _ _ _ _ _ _ _ R))) as S. cbn zeta in S. rewrite Lg, Sp in S. cbn [len Nat.add] in S.
      apply hf_step; [exact (proj1 (write_kept_in _ _ _ _ _ _ _ R))|reflexivity|exact S]. }
    set (s1 := sapply e1 s) in *. change (xapply e1 (k, s)) with (k, s1) in *.
    assert (I1 : s_in s1 = ser q2) by (cbn; rewrite Nat.sub_0_r, I; unfold u; now rewrite skipn_cut).
    assert (Sp1 : spos s1 = len (ser q1)) by (unfold spos; rewrite I1; cbn; rewrite Al; unfold u; rewrite length_app; lia).
    assert (R2 : WRun freely (kstd c) (std d) c d ((t ++ [e1]) ++ [e2]) (xapply e2 (k, s1))).
    { econstructor; [exact R1|]. pose proof (x_take c d k s1 q2 [] W eq_refl ltac:(now rewrite app_nil_r) F2 P2 (proj1 (write_kept_in _ _ _ _ _ _ _ R1)) (proj1 (both_ways _ _ _ _ _ _ _ R1))) as S. cbn zeta in S.
      assert (Lg1 : len (s_log s1) = 1) by (cbn; now rewrite Lg). rewrite Lg1, Sp1, <- length_app in S. fold u in S.
      apply hf_step; [exact (proj1 (write_kept_in _ _ _ _ _ _ _ R1))|reflexivity|exact S]. }
    exists ((t ++ [e1]) ++ [e2]), (xapply e2 (k, s1)). assert (B' : begun ((t ++ [e1]) ++ [e2]) = begun t) by (unfold begun; rewrite !snoc_flat; cbn; now rewrite !app_nil_r).
    destruct (begun t) as [|y [|]] eqn:Eb; try discriminate B. injection B as Eq Eu.
    split; [exact R2|]. split; [rewrite B'; cbn; now rewrite Eq, Eu|]. split; [cbn; now rewrite Lg|]. split; [rewrite <- app_assoc; apply in_or_app; right; now left|]. split; [apply in_or_app; right; now left|]. split.
    + assert (A0 : qi_at y = 0). { destruct (write_lies _ _ _ _ _ ToServer _ _ R) as (Tl & _). assert (Mm : mades ToServer t = map IReq (begun t)) by (unfold mades, begun; clear; induction t as [|x t IH]; [reflexivity|]; cbn [flat_map]; rewrite IH, map_app; destruct x; reflexivity). rewrite Mm, Eb in Tl. exact (proj1 Tl). }
      refine (take_apart _ _ _ _ _ _ _ y 0 q1 (len (ser q1)) Reading false R2 _ _ _ _ _); [rewrite B'; now left|rewrite A0, <- app_assoc; apply in_or_app; right; now left|lia|rewrite Eu; unfold u; destruct (ser q1); [cbn in L1; lia|discriminate]|rewrite A0, Eu; unfold u; rewrite length_app; lia].
    + intros h r b' R'. apply write_std, begun_ruled in R'. rewrite B' in R'. inversion R' as [|? ? (cl & U) _]; subst. rewrite Eu in U. pose proof (req_not_early _ _ _ _ _ _ _ _ F1 U) as X. rewrite X in L2. cbn in L2. lia.
Qed.
