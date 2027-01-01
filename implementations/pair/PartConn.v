(** * IV1320 (file PartConn): a connection of an account at any moment, as an
      execution of the interface of SD 2.1

    [OverNgx.conn_over] needs a connection that is over.  Here it may be
    anywhere: requests that nobody took, a response that is not all written
    or was cut, one that its client has read in part.

    [E] are the responses that the server has begun, [w0] is how many of their
    octets are on the line, [n] requests are taken whole or have an end that
    their reader holds, [m] responses are read whole, and [pa] says how far
    the one behind them was read, if it was.

    - [Seen_so]: these are the facts of the account;
    - [conn_part] (IV1320): so there is an execution of [TRPart1.PRun] on which
      is just that ([PartFull.Full_seen]), and an execution of [TRMade1.RRun]
      that differs from it only in the response that was read in part.

    One thing the account may have and the execution has not: a request that
    was read in part while its reader does not hold its end.  No implementation
    is named here but for the shape of [E].  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRCommon TRRelay TRLinks TRMade1 TRPart1 TRBook TRPledge QARead QABound.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets TRHop.
From DMCommon Require Import MsgText Facts CommFacts.
From DMNginx Require NgxSide NgxFacts.
From DMJoint Require Import RespAgree ReuseAgree PairFacts PairSD.
From IVDelta Require Import DeltaPath DeltaSerial.
From IVPair Require Import PairLined ClientTexts GoodText ConnSide PledgeSame OneConn OverConn OverText OverNgx PartRun PartSeen PartFull PartText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation texts := NgxFacts.texts.
Module D := DMNginx.NgxSide.
Module V := FvHttp.TRPart1.

(** ** Small things *)
Lemma down_set (P : nat -> Prop) N : (forall i, P i \/ ~ P i) -> (forall i j, i <= j -> j < N -> P j -> P i) -> exists k, k <= N /\ forall i, i < N -> P i <-> i < k.
Proof.
  intros Dc. induction N as [|N IH]; intros Dn; [exists 0; split; [lia|intros; lia]|]. destruct IH as (k & Lk & K); [intros i j A B; apply Dn; lia|]. destruct (Dc N) as [Y|No].
  - exists (S N). split; [lia|]. intros i Li. split; [auto|]. intros _. exact (Dn i N ltac:(lia) ltac:(lia) Y).
  - exists k. split; [lia|]. intros i Li. destruct (Nat.eq_dec i N) as [->|Ne]; [split; [intros Q; destruct (No Q)|lia]|apply K; lia].
Qed.
Lemma got_stays x b e : TRBook.bk_at b = false -> In x (TRBook.bk_got b) -> In x (TRBook.bk_got (TRBook.enter b e)).
Proof. destruct b as [i p g en w bk]. cbn. intros -> I. destruct e; cbn; auto; try (apply in_or_app; auto). repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn; auto; apply in_or_app; auto. Qed.
Lemma got_along ql x c : forall b, along (Good_book ql) b c -> In x (TRBook.bk_got b) -> In x (TRBook.bk_got (fold_left TRBook.enter c b)).
Proof. induction c as [|e c IH]; intros b A I; [exact I|]. destruct A as ((m & _ & [_ _ Z]) & A). apply (IH _ A). apply got_stays; assumption. Qed.
Lemma tags_items ll : forall i, map snd (tags i ll) = items ll.
Proof. induction ll as [|l ll IH]; intros i; [reflexivity|]. cbn [tags]. rewrite map_app, IH, map_map. cbn. now rewrite map_id. Qed.
(** How far the first responses go. *)
Lemma far_item ll i g : nth_error (gins 0 0 ll) i = Some g -> read_far ll i = ri_at g /\ read_far ll (S i) = stop g.
Proof.
  intros N. assert (Li : i < len (tags 0 ll)) by (rewrite <- (tags_len ll 0 0); apply nth_error_Some; congruence). destruct (nth_error (tags 0 ll) i) as [x|] eqn:X; [|apply nth_error_None in X; lia].
  destruct (gins_nth ll 0 0 i x X) as (g' & G & _ & G2 & _ & G4). rewrite N in G. injection G as <-.
  assert (F : forall j, read_far ll j = len (concat (map (fun y : nat * item => snd (snd y)) (firstn j (tags 0 ll))))) by (intros j; unfold read_far, gtext; rewrite <- (tags_items ll 0), firstn_map, map_map; reflexivity).
  rewrite !F. cbn in G4. split; [symmetry; exact G4|]. unfold stop. rewrite G4, G2, (NgxFacts.firstn_snoc _ _ _ X), map_app, concat_app, length_app. cbn. now rewrite app_nil_r.
Qed.
Lemma said_framed ql : forall ll v, Said_ok (map (@fst request bytes) ql) ll v -> forall i a g, In g (gins i a ll) -> Framed g.
Proof.
  induction ql as [|[q u] ql IH]; intros [|l ll] v Ok i a g I; try (destruct I; fail); [destruct Ok|]. destruct Ok as (k & G & Ok). cbn [gins] in I. apply in_app_or in I as [I|I].
  - unfold gnews in I. assert (J : In (ri_rsp g, ri_text g) l).
    { destruct (gins_in i a [l] g) as (l0 & _ & N & J); [cbn [gins]; rewrite app_nil_r; exact I|]. destruct (ri_group g - i) as [|[|d]]; [injection N as <-; exact J|discriminate N|discriminate N]. }
    destruct (group_framed _ _ _ _ G J) as (k0 & R). exists (req_method q), k0. exact R.
  - destruct ll as [|l' ll]; [destruct I|]. exact (IH _ _ (proj2 (proj2 Ok)) _ _ _ I).
Qed.

(** ** The account *)
Section CONN.
Variables (F : nat -> cfact -> Prop) (u : conn) (M : nat) (px : bool) (qu : list (request * bytes)) (E : list D.out_ev).
Variables (n w0 m : nat) (sh : bool) (pa : option (nat * bool)).
Local Abbreviation up := (Line u ToServer).
Local Abbreviation back := (Line u ToClient).
Record Seen_so : Prop := mkSeenSo {
  so_ask : forall i a z, (exists k, F k (Put up i a z Complete true)) <-> exists q w, nth_error qu i = Some (q, w) /\ a = len (qtext (firstn i qu)) /\ z = a + len w;
  so_tex : forall j q w, nth_error qu j = Some (q, w) -> exists cl, ReqOctets strict w q cl;
  so_most : n <= len qu;
  so_take : forall k i a z, (exists fin, F k (Got up i a z Complete fin)) \/ F k (Decided up i a z) -> i < n;
  so_took : forall i, i < n -> exists k a z, (exists fin, F k (Got up i a z Complete fin)) \/ F k (Decided up i a z);
  so_put : forall k i a z g fin, F k (Put back i a z g fin) -> i < len E /\ z <= upto E (S i);
  so_has : forall i e, nth_error E i = Some e -> F M (Put back i (upto E i) (upto E (S i)) (grade_of (D.e_upto e)) (D.e_final e)) /\ F M (Answer u i (D.e_no e)) /\ forall a z g fin, F M (Put back i a z g fin) -> g = grade_of (D.e_upto e);
  so_last : forall k i a z fin, F k (Put back i a z Complete fin) -> F M (Put back i a z Complete fin);
  so_no : forall i e, nth_error E i = Some e -> D.e_no e = nfin (firstn i E);
  so_open : forall i e, nth_error E i = Some e -> D.e_upto e <> D.Whole -> S i = len E;
  so_fine : forall e, In e E -> Fine (map (@fst request bytes) qu) e;
  so_for : forall e, In e E -> D.e_no e < n;
  so_wrote : forall q, (exists k, F k (Written back q)) <-> q <= w0;
  so_some : w0 <= len (texts E);
  so_shut : (exists k, F k (Shuts back)) <-> sh = true;
  so_read : forall k i a z fin, F k (Got back i a z Complete fin) -> i < m;
  so_reads : forall i, i < m -> exists k a z fin, F k (Got back i a z Complete fin);
  so_part : forall k i a z g f, F k (Got back i a z g f) -> a < z -> i < m \/ i = m /\ exists z', z <= z' /\ pa = Some (z', f);
  so_parts : forall z f, pa = Some (z, f) -> exists k a g, F k (Got back m a z g f) /\ a < z }.
Hypotheses (L : Lined F) (Fm : Firm F u) (Ke : Keeps_part px qu n E) (So : Seen_so).

Lemma item_of i : i < len E -> exists e, nth_error E i = Some e.
Proof. intros Li. destruct (nth_error E i) as [e|] eqn:N; [eauto|]. apply nth_error_None in N. lia. Qed.
Lemma put_is k i a z g fin : F k (Put back i a z g fin) -> exists e, nth_error E i = Some e /\ a = upto E i /\ fin = D.e_final e /\ z <= upto E (S i) /\ (g = Complete -> D.e_upto e = D.Whole /\ z = upto E (S i)).
Proof.
  intros P. destruct (so_put So _ _ _ _ _ _ P) as (Li & Lz). destruct (item_of _ Li) as (e & N). exists e. destruct (so_has So _ _ N) as (P1 & _ & Gr). destruct (li_start F L _ _ _ _ _ _ _ _ _ _ _ _ P P1) as (-> & ->).
  split; [exact N|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Lz|]. intros ->. pose proof (so_last So _ _ _ _ _ P) as P2. apply Gr in P2. split; [destruct (D.e_upto e); [discriminate P2|reflexivity|discriminate P2]|]. pose proof (proj1 (li_full F L _ _ _ _ _ _ _ _ _ _ _ P P1)). lia.
Qed.
Lemma got_is k i a z g fin : F k (Got back i a z g fin) -> exists e, nth_error E i = Some e /\ a = upto E i /\ fin = D.e_final e /\ z <= upto E (S i) /\ z <= w0 /\ (g = Complete -> D.e_upto e = D.Whole /\ z = upto E (S i)).
Proof.
  intros G. destruct (li_got F L _ _ _ _ _ _ _ G) as [(X0 & _)|(z' & g' & P & Le & Wr & Q)]; [discriminate X0|]. destruct (put_is _ _ _ _ _ _ P) as (e & N & Ea & Ef & Lz & Ec). exists e. split; [exact N|]. split; [exact Ea|]. split; [exact Ef|]. split; [lia|]. split; [apply (so_wrote So); eauto|]. intros Eg. destruct (Q Eg) as (Eg' & ->). exact (Ec Eg').
Qed.
Lemma some_text i : i < len E -> upto E i < upto E (S i).
Proof. intros Li. destruct (item_of _ Li) as (e & N). exact (li_some F L _ _ _ _ _ _ _ (proj1 (so_has So _ _ N))). Qed.
(** The responses of which an octet is on the line. *)
Lemma begun_count : exists k0, k0 <= len E /\ (forall i, i < len E -> upto E i < w0 <-> i < k0) /\ w0 <= upto E k0 /\ m <= k0 /\ (k0 = 0 -> w0 = 0).
Proof.
  destruct (down_set (fun i => upto E i < w0) (len E)) as (k0 & Lk & K); [intros i; lia|intros i j Le _ Q; pose proof (upto_le E i j Le); lia|]. exists k0. split; [exact Lk|]. split; [exact K|].
  assert (All : upto E (len E) = len (texts E)) by (unfold upto; now rewrite firstn_all). pose proof (so_some So) as Sm. split; [|split].
  - destruct (Nat.eq_dec k0 (len E)) as [->|Ne]; [lia|]. destruct (Nat.le_gt_cases w0 (upto E k0)) as [Q|Q]; [exact Q|]. apply K in Q; lia.
  - assert (Cm : m = 0 \/ exists m', m = S m') by (destruct m; eauto). destruct Cm as [Em|(m' & Em)]; [lia|]. rewrite Em. destruct (so_reads So m' ltac:(lia)) as (k & a & z & fin & G). destruct (got_is _ _ _ _ _ _ G) as (e & N & _ & _ & _ & Lz & Q). destruct (Q eq_refl) as (_ & ->). assert (Li : m' < len E) by (apply nth_error_Some; congruence). pose proof (some_text _ Li). apply (K _ Li). lia.
  - intros ->. destruct (len E) as [|l] eqn:El; [cbn in All; lia|]. destruct (Nat.eq_dec w0 0) as [Q|Q]; [exact Q|]. assert (Z : upto E 0 = 0) by reflexivity. assert (0 < 0) by (apply K; lia). lia.
Qed.

(** ** The texts *)
Lemma texts_wire : exists ll v, text_ ll v = firstn w0 (texts E) /\ Partly px qu n ll v m /\ len (text_ ll v) = w0 /\ (forall i e, nth_error E i = Some e -> upto E i < w0 -> exists g, nth_error (gins 0 0 ll) i = Some g /\ ri_group g = D.e_no e /\ fin_of g = D.e_final e /\ ri_at g = upto E i /\ upto E (S i) <= stop g /\ (D.e_upto e = D.Whole -> stop g = upto E (S i))) /\
  (forall i g, nth_error (gins 0 0 ll) i = Some g -> (i < len E /\ upto E i < w0) \/ w0 <= ri_at g) /\
  (* the last group is one of which an octet is there *)
  (ll <> [] -> exists i e, nth_error E i = Some e /\ upto E i < w0 /\ len ll = S (D.e_no e)).
Proof.
  destruct begun_count as (k0 & Lk & K & Wk & Lm & Z0). set (E1 := firstn k0 E). assert (L1 : len E1 = k0) by (unfold E1; rewrite length_firstn; lia).
  assert (Nx : forall i, i < k0 -> nth_error E1 i = nth_error E i) by (intros i Li; unfold E1; rewrite nth_error_firstn; now rewrite (proj2 (Nat.ltb_lt _ _) Li)).
  assert (Ux : forall i, i <= k0 -> upto E1 i = upto E i) by (intros i Li; unfold upto, E1; rewrite firstn_firstn; now replace (Nat.min i k0) with i by lia).
  assert (Ie : forall e, In e E1 -> In e E) by (intros e I; rewrite <- (firstn_skipn k0 E); apply in_or_app; left; exact I).
  assert (Lt : forall i e, nth_error E1 i = Some e -> i < k0) by (intros i e Q; rewrite <- L1; apply nth_error_Some; congruence).
  assert (K1 : Keeps_part px qu n E1) by (destruct Ke as [A B C]; split; [exact A|exact B|]; intros e e' q w I I'; exact (C e e' q w (Ie _ I) (Ie _ I'))).
  destruct (begun_texts px qu n E1 (so_most So) K1) as (ll & Ll & G & Z).
  - intros i e Q. pose proof (Lt _ _ Q) as Li. rewrite Nx in Q by exact Li. unfold E1. rewrite firstn_firstn. replace (Nat.min i k0) with i by lia. exact (so_no So _ _ Q).
  - intros i e Q U. pose proof (Lt _ _ Q) as Li. rewrite Nx in Q by exact Li. pose proof (so_open So _ _ Q U). lia.
  - intros e I. exact (so_fine So _ (Ie _ I)).
  - intros e I. exact (so_for So _ (Ie _ I)).
  - assert (T1 : len (texts E1) = upto E k0) by reflexivity. assert (N0 : E1 = [] -> k0 = 0) by (intros Q; rewrite Q in L1; symmetry; exact L1).
    destruct (cut_text px qu n E1 ll w0 (so_most So) Ll K1 G Z) as (v & Sd & Tx); [lia|intros i Li; rewrite Ux by lia; apply K; lia|auto|].
    assert (Lv : len (text_ ll v) = w0) by (rewrite Tx, length_firstn; lia).
    assert (At : forall i e, nth_error E i = Some e -> upto E i < w0 -> exists g, nth_error (gins 0 0 ll) i = Some g /\ ri_group g = D.e_no e /\ fin_of g = D.e_final e /\ ri_at g = upto E i /\ upto E (S i) <= stop g /\ (D.e_upto e = D.Whole -> stop g = upto E (S i))).
    { intros i e Q Lw. assert (Li : i < k0) by (apply K; [apply nth_error_Some; congruence|exact Lw]). destruct (gr_at _ _ _ G i e ltac:(rewrite Nx by exact Li; exact Q)) as (g & G1 & G2 & G3 & G4 & G5 & G6). rewrite Ux in G4, G5, G6 by lia. exists g. auto 9. }
    exists ll, v. split; [rewrite Tx; unfold NgxFacts.texts at 2; rewrite <- (firstn_skipn k0 E), map_app, concat_app, firstn_app; change (concat (map D.e_text (firstn k0 E))) with (texts E1); replace (w0 - len (texts E1)) with 0 by lia; cbn; now rewrite app_nil_r|]. split; [|split; [exact Lv|split; [exact At|split]]].
    + split.
      * clear - Ke So. assert (T : forall j q w, nth_error qu j = Some (q, w) -> (exists cl, ReqOctets strict w q cl) /\ (S j < len qu -> says_close (req_fields q) = false)) by (intros j q w N; split; [exact (so_tex So _ _ _ N)|exact (kp_sent _ _ _ _ Ke _ _ _ N)]).
        revert T. generalize qu as l. induction l as [|[q w] l IH]; intros T; [exact Logic.I|]. split; [exact (proj1 (T 0 q w eq_refl))|]. split; [intros Ne; apply (proj2 (T 0 q w eq_refl)); destruct l; [congruence|cbn; lia]|]. apply IH. intros j q0 w1 N. destruct (T (S j) q0 w1 N) as (A & B). split; [exact A|]. intros Q. apply B. cbn. lia.
      * split; [exact (so_most So)|]. clear - Ke So.
        assert (T : forall j q w, nth_error (firstn n qu) j = Some (q, w) -> exists cl, ReqOctets strict w q cl /\ (S j < len (firstn n qu) -> cl = false /\ ReqPersists px q)).
        { intros j q w N. pose proof (so_most So) as Ln. assert (Lf : len (firstn n qu) = n) by (rewrite length_firstn; lia). assert (Lj : j < n) by (rewrite <- Lf; apply nth_error_Some; congruence). rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Lj) in N. rewrite Lf. destruct (so_tex So _ _ _ N) as (cl & U).
          destruct (Nat.lt_ge_cases (S j) n) as [Lt|Ge]; [|exists cl; split; [exact U|lia]]. pose proof (kp_take _ _ _ _ Ke _ _ _ N Lt) as P. exists false. split; [exact (req_goes _ _ _ _ U P)|auto]. }
        revert T. generalize (firstn n qu) as l. induction l as [|[q w] l IH]; intros T; [exact Logic.I|]. split; [destruct (T 0 q w eq_refl) as (cl & U & P); exists cl; split; [exact U|]; intros Ne; apply P; destruct l; [congruence|cbn; lia]|]. apply IH. intros j q0 w1 N. destruct (T (S j) q0 w1 N) as (cl & A & B). exists cl. split; [exact A|]. intros Q. apply B. cbn. lia.
      * auto.
      * rewrite Lv. change (len (gtext (firstn m (items ll)))) with (read_far ll m). assert (Cm : m = 0 \/ exists m', m = S m') by (destruct m; eauto). destruct Cm as [Em|(m' & Em)]; rewrite Em; [split; [lia|cbn; lia]|]. destruct (so_reads So m' ltac:(lia)) as (k & a & z & fin & Gt). destruct (got_is _ _ _ _ _ _ Gt) as (e & N & _ & _ & _ & Lz & Q). destruct (Q eq_refl) as (Wh & ->).
        destruct (At _ _ N ltac:(apply K; [apply nth_error_Some; congruence|lia])) as (g & G1 & _ & _ & _ & _ & G6). rewrite (proj2 (far_item _ _ _ G1)), (G6 Wh). split; [|exact Lz]. assert (Lg : m' < len (gins 0 0 ll)) by (apply nth_error_Some; congruence). rewrite tags_len, <- (length_map snd), tags_items in Lg. lia.
    + intros i g Q. destruct (Nat.lt_ge_cases i k0) as [Li|Li]; [left; split; [lia|apply K; lia]|right]. pose proof (gr_more _ _ _ G i g Q ltac:(lia)) as A. rewrite L1, Ux in A by lia. lia.
    + intros Nl. assert (Ps : 0 < k0) by (destruct (Nat.eq_dec k0 0) as [Q|Q]; [exfalso; apply Nl, Z; destruct E1; [reflexivity|cbn in L1; lia]|lia]).
      destruct (item_of (pred k0) ltac:(lia)) as (e & N). exists (pred k0), e. split; [exact N|]. split; [apply K; lia|]. apply (gr_len _ _ _ G). rewrite L1, Nx by lia. exact N.
Qed.
Lemma texts_there : exists ll v, Partly px qu n ll v m /\ len (text_ ll v) = w0 /\ (forall i e, nth_error E i = Some e -> upto E i < w0 -> exists g, nth_error (gins 0 0 ll) i = Some g /\ ri_group g = D.e_no e /\ fin_of g = D.e_final e /\ ri_at g = upto E i /\ upto E (S i) <= stop g /\ (D.e_upto e = D.Whole -> stop g = upto E (S i))) /\
  (forall i g, nth_error (gins 0 0 ll) i = Some g -> (i < len E /\ upto E i < w0) \/ w0 <= ri_at g) /\
  (* the last group is one of which an octet is there *)
  (ll <> [] -> exists i e, nth_error E i = Some e /\ upto E i < w0 /\ len ll = S (D.e_no e)).
Proof. destruct texts_wire as (ll & v & _ & H). exists ll, v. exact H. Qed.

(** ** The execution has the same on it *)
Section SEEN.
Variables (ll : list (list item)) (v : bytes).
Hypotheses (P : Partly px qu n ll v m) (Lv : len (text_ ll v) = w0).
Hypothesis At : forall i e, nth_error E i = Some e -> upto E i < w0 -> exists g, nth_error (gins 0 0 ll) i = Some g /\ ri_group g = D.e_no e /\ fin_of g = D.e_final e /\ ri_at g = upto E i /\ upto E (S i) <= stop g /\ (D.e_upto e = D.Whole -> stop g = upto E (S i)).
Hypothesis More : forall i g, nth_error (gins 0 0 ll) i = Some g -> (i < len E /\ upto E i < w0) \/ w0 <= ri_at g.
Lemma read_text i : i < m -> exists e g k, nth_error E i = Some e /\ nth_error (gins 0 0 ll) i = Some g /\ F k (Got back i (upto E i) (upto E (S i)) Complete (D.e_final e)) /\ ri_group g = D.e_no e /\ fin_of g = D.e_final e /\ ri_at g = upto E i /\ stop g = upto E (S i) /\ upto E (S i) <= w0.
Proof.
  intros Li. destruct (so_reads So _ Li) as (k & a & z & fin & G). destruct (got_is _ _ _ _ _ _ G) as (e & N & -> & -> & _ & Lz & Q). destruct (Q eq_refl) as (Wh & ->). pose proof (some_text i ltac:(apply nth_error_Some; congruence)). destruct (At _ _ N ltac:(lia)) as (g & G1 & G2 & G3 & G4 & _ & G6). exists e, g, k. rewrite (G6 Wh). auto 9.
Qed.
Lemma far_is : read_far ll m = upto E m.
Proof. assert (Cm : m = 0 \/ exists m', m = S m') by (destruct m; eauto). destruct Cm as [Em|(m' & Em)]; rewrite Em; [reflexivity|]. destruct (read_text m' ltac:(lia)) as (e & g & k & _ & G1 & _ & _ & _ & _ & G6 & _). now rewrite (proj2 (far_item _ _ _ G1)). Qed.
Lemma far_low : upto E m <= w0.
Proof. rewrite <- far_is, <- Lv. exact (proj2 (pt_read _ _ _ _ _ _ P)). Qed.
Lemma end_all i : i < len E -> S i = len E -> w0 <= upto E (S i).
Proof. intros _ ->. unfold upto. rewrite firstn_all. exact (so_some So). Qed.
Lemma src_is p j : p < w0 -> src_ ll p = Some j <-> exists i e, nth_error E i = Some e /\ upto E i <= p < upto E (S i) /\ D.e_no e = j.
Proof.
  intros Lp. unfold src_. split.
  - intros N. destruct (lab_at _ 0 0 _ _ N) as (g & I & Eg & R). apply In_nth_error in I as (i & I). destruct (More _ _ I) as [(Li & Lw)|Q]; [|lia]. destruct (item_of _ Li) as (e & Ne). destruct (At _ _ Ne Lw) as (g' & G1 & G2 & _ & G4 & _ & G6). rewrite I in G1. injection G1 as <-. exists i, e. split; [exact Ne|]. split; [|congruence].
    destruct (D.e_upto e) eqn:U; [pose proof (end_all i Li (so_open So _ _ Ne ltac:(congruence)))|rewrite <- (G6 eq_refl)|pose proof (end_all i Li (so_open So _ _ Ne ltac:(congruence)))]; lia.
  - intros (i & e & Ne & R & <-). destruct (At _ _ Ne ltac:(lia)) as (g & G1 & G2 & _ & G4 & G5 & _). rewrite <- G2. apply (at_lab _ 0 0 g p (nth_error_In _ _ G1)). lia.
Qed.
Lemma same_item i j p : i < len E -> upto E i <= p < upto E (S i) -> upto E j <= p < upto E (S j) -> i = j.
Proof. intros _ A B. destruct (Nat.lt_trichotomy i j) as [Q|[Q|Q]]; [|exact Q|]; [pose proof (upto_le E (S i) j Q)|pose proof (upto_le E (S j) i Q)]; lia. Qed.
Lemma paired_no k i j e : F k (Paired u i j) -> nth_error E i = Some e -> j = D.e_no e.
Proof. intros Pr N. exact (li_answer F L _ _ _ _ _ _ (li_paired F L _ _ _ _ Pr) (proj1 (proj2 (so_has So _ _ N)))). Qed.
Lemma pa_ok : match pa with Some (z, _) => read_far ll m < z <= len (text_ ll v) | None => True end.
Proof. destruct pa as [[z f]|] eqn:Ep; [|exact Logic.I]. destruct (so_parts So z f Ep) as (k & a & g & G & Lz). destruct (got_is _ _ _ _ _ _ G) as (e & _ & Ea & _ & _ & Lw & _). rewrite far_is, Lv. lia. Qed.
Lemma pa_low : match pa with Some (z, _) => read_far ll m < z | None => True end.
Proof. pose proof pa_ok as Q. destruct pa as [[z f]|]; [lia|exact Logic.I]. Qed.
Variables (rl : FvHttp.QARead.rule) (cc : ccfg) (sc : scfg) (t1 t2 : list FvHttp.TRMade1.rev1).
Hypothesis Sh : Shown_part qu n ll v m sh t1 t2.
Local Abbreviation e0 := (FvHttp.TRMade1.conn (t1 ++ t2)).
Local Abbreviation T0 := (sp_told _ _ _ _ _ _ _ _ Sh).
Lemma conn_two : e0 = FvHttp.TRMade1.conn t1 ++ FvHttp.TRMade1.conn t2. Proof. apply FvHttp.TRMade1.conn_app. Qed.
Lemma wrote_is : FvHttp.TRHop.wrote_ e0 = w0.
Proof. rewrite conn_two. unfold FvHttp.TRHop.wrote_. now rewrite (tp_outs _ _ _ _ _ _ _ _ T0). Qed.
Lemma part_taken a k f : Taken rl cc sc e0 a k f <-> f = true /\ exists i q w, i < n /\ nth_error qu i = Some (q, w) /\ a = len (qtext (firstn i qu)) /\ k = len w.
Proof.
  rewrite conn_two. destruct (tp_book _ _ _ _ _ _ _ _ T0) as (Al & En). split.
  - intros [(c1 & c2 & Q & I)|(_ & c1 & c2 & Q & B)].
    + rewrite Q in Al. assert (I2 : In (a, k, f) (TRBook.bk_got (TRBook.book_of (c1 ++ c2)))).
      { unfold TRBook.book_of in *. rewrite fold_left_app. apply (got_along qu); [|exact I]. clear - Al. revert Al. generalize TRBook.book0 as b. induction c1 as [|x c1 IH]; intros b Al; [exact Al|exact (IH _ (proj2 Al))]. }
      rewrite <- Q, (rs_got _ _ _ En) in I2. apply in_map_iff in I2 as (y & [= <- <- <-] & I2). split; [reflexivity|]. apply In_nth_error in I2 as (i & I2). apply qins_at in I2 as (q & w & N & ->). assert (Li : i < n) by (assert (i < len (firstn n qu)) by (apply nth_error_Some; congruence); rewrite length_firstn in H; lia).
      exists i, q, w. rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Li) in N. split; [exact Li|]. split; [exact N|]. split; [|reflexivity]. cbn. rewrite firstn_firstn. now replace (Nat.min i n) with i by lia.
    + exfalso. rewrite Q in Al. destruct (along_at _ _ _ _ Al) as (k1 & _ & [_ _ A]). destruct B as [(A' & _) _ _]. unfold TRBook.book_of in A'. congruence.
  - intros (-> & i & q & w & Li & N & -> & ->). left. eexists _, []. rewrite app_nil_r. split; [reflexivity|]. rewrite (rs_got _ _ _ En).
    assert (N' : nth_error (firstn n qu) i = Some (q, w)) by (rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Li); exact N). refine (in_map whole_at _ (mkQinst (0 + i) q w (0 + len (qtext (firstn i (firstn n qu))))) (nth_error_In _ i _)) || idtac.
    apply in_map_iff. exists (mkQinst (0 + i) q w (0 + len (qtext (firstn i (firstn n qu))))). split; [unfold whole_at; cbn; rewrite firstn_firstn; now replace (Nat.min i n) with i by lia|]. apply (nth_error_In _ i). apply qins_at. eauto.
Qed.
Lemma gives_is g l s : In (g, l, s) (gives_ e0) <-> (exists i, nth_error (gins 0 0 ll) i = Some g) /\ l = fin_of g /\ s = false.
Proof. rewrite conn_two, (tp_gives _ _ _ _ _ _ _ _ T0), in_map_iff. unfold given. split; [intros (h & [= -> <- <-] & I); split; [exact (In_nth_error _ _ I)|auto]|intros ((i & I) & -> & ->); exists g; split; [reflexivity|exact (nth_error_In _ _ I)]]. Qed.
Lemma files_is k a z f s : In (k, a, z, f, s) (files_ e0) <-> exists i g, i < m /\ nth_error (gins 0 0 ll) i = Some g /\ k = ri_group g /\ a = ri_at g /\ z = stop g /\ f = fin_of g /\ s = false.
Proof.
  rewrite conn_two, (tp_files _ _ _ _ _ _ _ _ T0), in_map_iff. unfold OneConn.filed. split.
  - intros (h & [= <- <- <- <- <-] & I). apply In_nth_error in I as (i & I). rewrite nth_error_firstn in I. destruct (Nat.ltb_spec i m) as [Li|Li]; [|discriminate I]. exists i, h. auto 9.
  - intros (i & g & Li & I & -> & -> & -> & -> & ->). exists g. split; [reflexivity|]. apply (nth_error_In _ i). rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Li). exact I.
Qed.
Lemma so_seen : Part_seen rl cc sc F u (t1 ++ t2).
Proof.
  constructor.
  - intros i a z. rewrite (so_ask So), conn_two, (tp_begun _ _ _ _ _ _ _ _ T0). split.
    + intros (q & w & N & -> & ->). eexists. split; [apply qins_at; eauto|]. cbn. auto.
    + intros (y & N & -> & ->). apply qins_at in N as (q & w & N & ->). exists q, w. cbn. auto.
  - intros a k f. rewrite part_taken. split.
    + intros (-> & i & q & w & Li & N & -> & ->). split; [reflexivity|]. destruct (so_tex So _ _ _ N) as (cl & (Ne & _)) || idtac. destruct (so_took So _ Li) as (k1 & a1 & z1 & T1).
      assert (Pu : exists k2, F k2 (Put up i a1 z1 Complete true)) by (destruct T1 as [(fin & G)|Dc]; [destruct (fm_read F u Fm _ _ _ _ _ _ G) as (z' & P1 & _ & _ & Ez); rewrite <- (Ez eq_refl) in P1; eauto|exact (fm_bound F u Fm _ _ _ _ Dc)]).
      pose proof Pu as (k2 & P2). pose proof (li_some F L _ _ _ _ _ _ _ P2) as Lz. apply (so_ask So) in Pu as (q' & w' & N' & -> & ->). rewrite N in N'. injection N' as <- <-. split; [lia|]. exists k1, i. exact T1.
    + intros (-> & Lk0 & k1 & i & T1). split; [reflexivity|]. pose proof (so_take So _ _ _ _ T1) as Li.
      assert (Pu : exists k2, F k2 (Put up i a (a + k) Complete true)) by (destruct T1 as [(fin & G)|Dc]; [destruct (fm_read F u Fm _ _ _ _ _ _ G) as (z' & P1 & _ & _ & Ez); rewrite <- (Ez eq_refl) in P1; eauto|exact (fm_bound F u Fm _ _ _ _ Dc)]).
      apply (so_ask So) in Pu as (q & w & N & -> & Q). exists i, q, w. repeat (split; [assumption||reflexivity|]). lia.
  - intros k i a z g fin Pu La. rewrite wrote_is in La. destruct (put_is _ _ _ _ _ _ Pu) as (e & N & -> & -> & Lz & Q). destruct (At _ _ N La) as (x & G1 & _ & G3 & G4 & G5 & G6). exists x, false. split; [apply gives_is; split; [eauto|auto]|]. split; [auto|]. split; [lia|]. intros Eg. destruct (Q Eg) as (Wh & ->). symmetry. auto.
  - intros g l s I. apply gives_is in I as ((i & I) & -> & ->). rewrite wrote_is. destruct (More _ _ I) as [(Li & Lw)|Q]; [right|left; exact Q]. destruct (item_of _ Li) as (e & N). destruct (At _ _ N Lw) as (g' & G1 & _ & G3 & G4 & _ & G6). rewrite I in G1. injection G1 as <-. rewrite G4, G3. exists M, i, (upto E (S i)), (grade_of (D.e_upto e)). split; [exact (proj1 (so_has So _ _ N))|].
    destruct (D.e_upto e) eqn:U; [pose proof (end_all i Li (so_open So _ _ N ltac:(congruence)))|rewrite (G6 eq_refl)|pose proof (end_all i Li (so_open So _ _ N ltac:(congruence)))]; lia.
  - intros q. rewrite wrote_is. apply (so_wrote So).
  - rewrite conn_two, (so_shut So). symmetry. exact (tp_shut _ _ _ _ _ _ _ _ T0).
  - intros a z f. split.
    + intros (k & i & G). pose proof (so_read So _ _ _ _ _ G) as Li. destruct (got_is _ _ _ _ _ _ G) as (e & N & -> & -> & _ & _ & Q). destruct (Q eq_refl) as (_ & ->). destruct (read_text _ Li) as (e' & g & k' & N' & G1 & _ & _ & G3 & G4 & G5 & _). rewrite N in N'. injection N' as <-. exists (ri_group g), false. apply files_is. exists i, g. auto 9.
    + intros (k & s & I). apply files_is in I as (i & g & Li & I & _ & -> & -> & -> & _). destruct (read_text _ Li) as (e' & g' & k' & _ & G1 & G & _ & G3 & G4 & G5 & _). rewrite I in G1. injection G1 as <-. rewrite G3, G4, G5. eauto.
  - intros p j Lp. rewrite wrote_is in Lp. rewrite (sp_made _ _ _ _ _ _ _ _ Sh), Lv, (src_is p j Lp). split.
    + intros (k & i & (a & z & g & fin & Pu & R) & An). split; [exact Lp|]. destruct (put_is _ _ _ _ _ _ Pu) as (e & N & -> & _ & Lz & _). exists i, e. split; [exact N|]. split; [lia|]. exact (li_answer F L _ _ _ _ _ _ (proj1 (proj2 (so_has So _ _ N))) An).
    + intros (_ & i & e & N & R & <-). destruct (so_has So _ _ N) as (Pu & An & _). exists M, i. split; [|exact An]. do 4 eexists. split; [exact Pu|exact R].
  - intros p. apply (sp_none _ _ _ _ _ _ _ _ Sh).
  - intros p j. rewrite (sp_used _ _ _ _ _ _ _ _ Sh), far_is. pose proof far_low as Fl. split.
    + intros (Lp & Sr). apply src_is in Sr as (i & e & N & R & <-); [|lia]. assert (Li : i < m) by (destruct (Nat.lt_ge_cases i m) as [Q|Q]; [exact Q|pose proof (upto_le E m i Q); lia]). destruct (read_text _ Li) as (e' & g & k & N' & _ & G & _). rewrite N in N'. injection N' as <-. destruct (li_took F L _ _ _ _ _ _ _ G) as (j & Pr). rewrite (paired_no _ _ _ _ Pr N) in Pr.
      exists k, i. do 3 eexists. split; [exact G|]. split; [exact R|exact Pr].
    + intros (k & i & a & z & f & G & R & Pr). pose proof (so_read So _ _ _ _ _ G) as Li. destruct (got_is _ _ _ _ _ _ G) as (e & N & -> & _ & _ & _ & Q). destruct (Q eq_refl) as (_ & ->). pose proof (upto_le E (S i) m Li). split; [lia|]. apply src_is; [lia|]. exists i, e. split; [exact N|]. split; [exact R|]. symmetry. exact (paired_no _ _ _ _ Pr N).
  - intros g l s I. apply gives_is in I as ((i & I) & _ & ->). split; [|reflexivity]. exact (said_framed _ _ _ (proj2 (pt_said _ _ _ _ _ _ P)) 0 0 g (nth_error_In _ _ I)).
  - intros k a z f s I. apply files_is in I as (_ & _ & _ & _ & _ & _ & _ & _ & Q). exact Q.
Qed.
Variable t : list V.tev.
Hypothesis Sf : Shown_full qu n ll v m sh pa t1 t2 t.
Lemma so_full : Full_seen rl cc sc F u t (t1 ++ t2).
Proof.
  constructor.
  - exact (full_same _ _ _ _ _ _ _ _ _ _ Sf pa_low).
  - exact so_seen.
  - intros a z f I. apply (full_part _ _ _ _ _ _ _ _ _ _ Sf pa_low) in I as (Ep & ->). destruct (so_parts So z f Ep) as (k & a & g & G & _). destruct (got_is _ _ _ _ _ _ G) as (e & _ & Ea & _). rewrite far_is, <- Ea. eauto.
  - intros k i a z g f G Lz. destruct (so_part So _ _ _ _ _ _ G Lz) as [Li|(-> & z' & Le & Ep)].
    + destruct (read_text _ Li) as (e & x & k' & N & G1 & _ & _ & G3 & G4 & G5 & _). destruct (got_is _ _ _ _ _ _ G) as (e' & N' & -> & -> & Lz' & _). rewrite N in N'. injection N' as <-. exists (upto E (S i)). split; [exact Lz'|]. right. exists (ri_group x), false. rewrite <- (proj1 (full_same _ _ _ _ _ _ _ _ _ _ Sf pa_low)). apply files_is. exists i, x. auto 9.
    + exists z'. split; [exact Le|]. left. apply (full_part _ _ _ _ _ _ _ _ _ _ Sf pa_low). split; [exact Ep|]. destruct (got_is _ _ _ _ _ _ G) as (_ & _ & -> & _). now rewrite far_is.
  - intros p j. rewrite (full_used _ _ _ _ _ _ _ _ _ _ Sf pa_low). pose proof far_low as Fl. pose proof pa_ok as Ok. rewrite far_is in *. split.
    + intros (Lp & Sr). assert (Lw : p < w0) by (destruct pa as [[z f]|]; cbn [held] in Lp; lia). apply (src_is _ _ Lw) in Sr as (i & e & N & R & <-). destruct (Nat.lt_ge_cases i m) as [Li|Li].
      * destruct (read_text _ Li) as (e' & g & k & N' & _ & G & _). rewrite N in N'. injection N' as <-. destruct (li_took F L _ _ _ _ _ _ _ G) as (j & Pr). rewrite (paired_no _ _ _ _ Pr N) in Pr. exists k, i. do 4 eexists. split; [exact G|]. split; [exact R|exact Pr].
      * pose proof (upto_le E m i Li) as Um. destruct pa as [[z f]|] eqn:Ep; cbn [held] in Lp; [|lia]. destruct (so_parts So z f Ep) as (k & a & g & G & Lz). destruct (got_is _ _ _ _ _ _ G) as (e' & N' & Ea & _ & Lz' & _). assert (i = m) as -> by (apply (same_item i m p); [apply nth_error_Some; congruence|exact R|lia]). rewrite N in N'. injection N' as <-.
        destruct (li_took F L _ _ _ _ _ _ _ G) as (j & Pr). rewrite (paired_no _ _ _ _ Pr N) in Pr. exists k, m, a, z, g, f. split; [exact G|]. split; [lia|exact Pr].
    + intros (k & i & a & z & g & f & G & R & Pr). destruct (got_is _ _ _ _ _ _ G) as (e & N & -> & _ & Lz & Lw & _). split.
      * destruct (so_part So _ _ _ _ _ _ G ltac:(lia)) as [Li|(-> & z' & Le & Ep)]; [pose proof (upto_le E (S i) m Li); destruct pa as [[z' f']|]; cbn [held]; lia|]. destruct pa as [[z1 f1]|]; [|discriminate Ep]. injection Ep as -> ->. cbn [held]. lia.
      * apply src_is; [lia|]. exists i, e. split; [exact N|]. split; [lia|]. symmetry. exact (paired_no _ _ _ _ Pr N).
Qed.
End SEEN.
End CONN.
(** IV1320 *)
Theorem conn_part cc sc F u M qu E n w0 m sh pa : c_persist cc = true -> k_persist sc = true -> k_lv sc = Must -> Lined F -> Firm F u -> Keeps_part (k_proxy sc) qu n E -> Seen_so F u M qu E n w0 m sh pa ->
  exists t1 t2 t b, let std := FvHttp.QARead.std sc in FvHttp.TRMade1.RRun std cc sc (t1 ++ t2) b /\ V.PRun std cc sc t b /\ (exists ll v, Partly (k_proxy sc) qu n ll v m /\ Shown_full qu n ll v m sh pa t1 t2 t) /\ Full_seen std cc sc F u t (t1 ++ t2) /\
    ~ TRRelay.Desync_on (FvHttp.TRLinks.pledge1 std cc sc (t1 ++ t2)) /\ ~ TRRelay.Desync_on (V.part_side std cc sc t).
Proof.
  intros Pc Pd Lv L W Ke So. destruct (texts_there F u M _ qu E n w0 m sh pa L Ke So) as (ll & v & P & Lt & At & Mo & _).
  destruct (full_spoken cc sc qu n ll v m sh pa Pc Pd Lv P (pa_ok F u M _ qu E n w0 m sh pa L So ll v P Lt At)) as (t1 & t2 & t & b & R0 & R & Sf). exists t1, t2, t, b.
  pose proof (so_full F u M _ qu E n w0 m sh pa L W So ll v P Lt At Mo (FvHttp.QARead.std sc) cc sc t1 t2 (sf_old _ _ _ _ _ _ _ _ _ _ Sf) t Sf) as Fs. pose proof (FvHttp.QABound.solid_std sc) as Sd.
  split; [exact R0|]. split; [exact R|]. split; [eauto|]. split; [exact Fs|]. split; [exact (part_quiet _ _ _ F u _ Sd b R0 (fu_seen _ _ _ _ _ _ _ Fs) L W)|exact (full_quiet _ _ _ F u t _ Sd b b R R0 Fs L W)].
Qed.
