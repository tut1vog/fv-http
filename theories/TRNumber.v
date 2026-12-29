(** * SD-2.0-VI: counting, which only HTTP/1.1 has to do

    HTTP/1.1 does not write on a response which request it is for.  The
    client counts its requests and the server its answers, and
    [TREnds.Level] compares the two ends by that number.  The common core
    knows no numbers: it compares what the two say of one message
    ([TRHop.Out_]).

    - [same_number]: where the ends of the responses agree and the client
      threw nothing away, the two counts agree on every response read;
    - [level_out]: there, [Level] and [Out_] are the same;
    - [hop_safe]: so what [TRSafe] asks of a connection, with [Ends_], is
      the common core. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HSAlign TREnd TRLevel TRSync QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRHop.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Exchanges in order *)
(** Messages with their number and whether they end it: from [n] on, up to
    [m]. *)
Fixpoint Counts (n : nat) (l : list (nat * bool)) (m : nat) : Prop := match l with [] => n = m | (j, f) :: l => j = n /\ Counts (if f then S n else n) l m end.
Lemma counts_app l l' n m : Counts n (l ++ l') m <-> exists k, Counts n l k /\ Counts k l' m.
Proof.
  revert n. induction l as [|[j f] l IH]; intros n; cbn [app Counts]; [split; [eauto|intros (k & -> & H); exact H]|]. rewrite IH. split; [intros (A & k & B & C); eauto|intros (k & (A & B) & C); eauto].
Qed.
Lemma counts_up l n m : Counts n l m -> n <= m /\ forall j f, In (j, f) l -> n <= j /\ (f = true -> j < m).
Proof.
  revert n. induction l as [|[j f] l IH]; intros n; [intros ->; split; [lia|intros ? ? []]|]. intros [-> C]. destruct (IH _ C) as [L H]. destruct f; (split; [lia|]); intros j' f' [[= <- <-]|I]; try (split; [lia|intros; try discriminate; lia]); destruct (H _ _ I); split; auto; lia.
Qed.
Definition no_extra_ (e : xev) : bool := match e with XcExtra a z => z <=? a | _ => true end.
Definition Straight_ (t : list xev) : Prop := forallb no_extra_ t = true.
Definition gnum (x : HFXRun.rinst * bool * bool) : nat * bool := (ri_group (fst (fst x)), snd (fst x)).
Definition fnum (x : nat * nat * nat * bool * bool) : nat * bool := let '(i, _, _, f, _) := x in (i, f).

Section Count.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Local Abbreviation Run := (QARead.Run r cc sc).

Lemma wrote_last m up ws w d k : Wrote m up ws w d k -> exists l r, ws = l ++ [r] /\ interim (rsp_status r) = false /\ Forall (fun r => interim (rsp_status r) = true) l.
Proof.
  induction 1 as [r0 u k _ F _|r0 u B|r0 u k0 ws w d k _ I _ _ (l & r1 & -> & F & A)]; [exists [], r0; auto|exists [], r0; split; [reflexivity|split; [exact (proj1 (byclose_final _ _ _ B))|constructor]]|exists (r0 :: l), r1; auto].
Qed.
Lemma replied_last a ws w k : Replied a ws w k -> exists l r, ws = l ++ [r] /\ interim (rsp_status r) = false /\ Forall (fun r => interim (rsp_status r) = true) l.
Proof. destruct a; cbn; [intros (d & W); exact (wrote_last _ _ _ _ _ _ W)|intros (r0 & d & -> & _ & W); exact (wrote_last _ _ _ _ _ _ W)|intros (r0 & d & -> & _ & W); exact (wrote_last _ _ _ _ _ _ W)]. Qed.
Lemma marks_count sw gs i : (forall g, In g gs -> ri_group g = i) -> Counts i (map gnum (marks sw gs)) (match gs with [] => i | _ => S i end).
Proof.
  induction gs as [|g [|h gs] IH]; intros H; [reflexivity|cbn; split; [apply H; now left|reflexivity]|]. change (marks sw (g :: h :: gs)) with ((g, false, false) :: marks sw (h :: gs)). cbn [map Counts gnum fst snd]. split; [apply H; now left|]. apply (IH (fun x I => H x (or_intror I))).
Qed.
Lemma pre_none (s : sconn) a w k : pre_final (s_pre s) = false -> Replied a (map fst (s_pre s) ++ []) w k -> False.
Proof.
  intros P R. rewrite app_nil_r in R. destruct (replied_last _ _ _ _ R) as (l & r0 & E & F & _). assert (I : In r0 (map fst (s_pre s))) by (rewrite E; apply in_or_app; right; now left). apply in_map_iff in I as (x & <- & I).
  enough (pre_final (s_pre s) = true) by congruence. unfold pre_final. apply existsb_exists. exists x. split; [exact I|now rewrite F].
Qed.
Definition said_ (s : sconn) : nat := s_done s + (if pre_final (s_pre s) then 1 else 0).
Theorem server_counts t b : Run t b -> Counts 0 (map gnum (gives_ t)) (said_ (snd b)).
Proof.
  induction 1 as [|t [k s] e b' R IH S]; [reflexivity|]. destruct S as (O & -> & Fa). unfold gives_ in *. rewrite flat_map_app, map_app. cbn [flat_map]. rewrite app_nil_r. apply counts_app. exists (said_ s). split; [exact IH|]. change (snd (xapply e (k, s))) with (sapply e s).
  assert (An : forall i gs, HFXRun.Answers s i gs -> i = s_done s /\ forall g, In g gs -> ri_group g = s_done s) by (intros i gs (_ & -> & E & _); split; [reflexivity|]; intros g I; rewrite E in I; exact (proj1 (insts_in _ _ _ _ _ _ I))).
  destruct e; try reflexivity; cbn [xfacts fst snd] in Fa; unfold Asks, SAsks in O; cbn [server_ev asks SOccurs fst snd ev_gives] in O |- *.
  - destruct O as ((_ & _ & a & k0 & _ & Rp & _ & _ & _ & _ & _ & Pf) & _). destruct (An _ _ Fa) as (_ & G). pose proof (marks_count false _ _ G) as M. unfold said_. cbn [sapply s_done s_pre pre_final existsb]. destruct (pre_final (s_pre s)) eqn:P.
    + destruct (Pf eq_refl) as [N _]. destruct gs; [cbn; lia|discriminate N].
    + destruct gs as [|g gs]; [destruct (pre_none _ _ _ _ P Rp)|]. rewrite !Nat.add_0_r. exact M.
  - destruct O as ((_ & _ & a & _ & _ & Rp & _ & _ & P) & _). destruct (An _ _ Fa) as (_ & G). pose proof (marks_count true _ _ G) as M. unfold said_. cbn [sapply s_done s_pre pre_final existsb]. rewrite P. destruct gs as [|g gs]; [destruct (pre_none _ _ _ _ P Rp)|]. rewrite !Nat.add_0_r. exact M.
  - destruct O as ((_ & _ & _ & P & _) & _). destruct Fa as (_ & G & _). unfold said_. cbn [sapply s_done s_pre map gnum fst snd Counts]. unfold pre_final in *. rewrite existsb_app, P. cbn. rewrite Nat.add_0_r, G. split; [reflexivity|]. destruct (interim _); cbn; lia.
Qed.
Lemma skip_some m x st x' : Skipped m x st x' -> len x' < len x.
Proof.
  intros (mi & rs & fs & x1 & b & tr & H & B & _). apply rhead_cut in H as (u & -> & N & _). apply rbody_cut in B as (v & ->). rewrite !length_app. destruct u; [now destruct N|cbn; lia].
Qed.
(** The client: its count, and that it leaves nothing between two. *)
Fixpoint Row (a : nat) (l : list (nat * nat * nat * bool * bool)) (z : nat) : Prop := match l with [] => a = z | x :: l => let '(_, a', z', _, _) := x in a' = a /\ a < z' /\ Row z' l z end.
Lemma row_app l l' a z : Row a l z -> forall z', Row z l' z' -> Row a (l ++ l') z'.
Proof. revert a. induction l as [|[[[[i a'] z'] f] s] l IH]; intros a; cbn [app Row]; [intros ->; auto|]. intros (-> & L & H) z0 H'. eauto. Qed.
Theorem client_counts t b : Run t b -> Counts 0 (map fnum (files_ t)) (c_owner (fst b)) /\ (Straight_ t -> Row 0 (files_ t) (kpos (fst b))).
Proof.
  induction 1 as [|t [k s] e b' R [IH1 IH2] S]; [split; reflexivity|]. pose proof (proj1 (filed _ _ _ _ _ R)) as Lw. pose proof (proj2 (in_kept _ _ _ _ _ R)) as Lk. destruct S as (O & -> & Fa). unfold files_ in *. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. change (fst (xapply e (k, s))) with (kapply e k). cbn [fst snd] in *.
  assert (Sk : forall i st a z fin m, e = XcSkip i st a z fin m -> a < z).
  { intros i st a z fin m ->. cbn [xfacts fst] in Fa. destruct Fa as (_ & _ & L & _). unfold Asks in O. cbn [server_ev KOccurs fst] in O. destruct O as ((_ & q & os & _ & _ & Sk & _) & _). apply skip_some in Sk. rewrite length_skipn in Sk. lia. }
  split.
  - rewrite map_app. apply counts_app. exists (c_owner k). split; [exact IH1|]. destruct e; try reflexivity; cbn [xfacts fst] in Fa.
    + unfold c_owner. cbn. rewrite !length_app. cbn. lia.
    + destruct Fa as (-> & _ & _ & q & os & W & _). cbn [ev_files map fnum Counts]. split; [reflexivity|]. unfold c_owner in *. cbn [kapply c_sent c_wait]. rewrite W in *. destruct fin; cbn [tl List.length] in *; lia.
    + destruct Fa as (-> & _ & _ & q & os & W & _). cbn [ev_files map fnum Counts]. split; [reflexivity|]. unfold c_owner in *. cbn [kapply c_sent c_wait]. rewrite W in *. destruct fin; cbn [tl List.length] in *; lia.
  - intros St. unfold Straight_ in St. rewrite forallb_app in St. apply andb_true_iff in St as [St Se]. cbn in Se. rewrite andb_true_r in Se. apply (row_app _ _ _ _ (IH2 St)). unfold kpos in *. destruct e; try reflexivity; cbn [xfacts fst] in Fa; cbn [ev_files Row kapply c_all c_in]; unfold kpos in *; rewrite ?length_app, ?length_skipn.
    + lia.
    + destruct Fa as (_ & -> & L & _). repeat split; lia.
    + pose proof (Sk _ _ _ _ _ _ eq_refl). destruct Fa as (_ & -> & L & _). repeat split; lia.
    + cbn in Se. apply Nat.leb_le in Se. destruct Fa as (-> & -> & _). lia.
Qed.

(** ** The two counts *)
Lemma both_count F : forall G p n m m' z, Row p F z -> Tiles p (map IRsp (map (fun x => fst (fst x)) G)) -> (forall x, In x G -> ri_text (fst (fst x)) <> []) -> Counts n (map fnum F) m -> Counts n (map gnum G) m' ->
  (forall g l s i a z f s', In (g, l, s) G -> In (i, a, z, f, s') F -> Nat.max (ri_at g) a < Nat.min (stop g) z -> ri_at g = a /\ l = f) ->
  forall g l s i z f s', In (g, l, s) G -> In (i, ri_at g, z, f, s') F -> ri_group g = i.
Proof.
  induction F as [|[[[[i0 a0] z0] f0] s0] F IH]; intros G p n m m' z R T Ne Cf Cg Al g l s i z1 f s' Ig If; [destruct If|]. destruct G as [|[[g0 l0] s1] G]; [destruct Ig|].
  destruct R as (-> & L0 & R). destruct T as [T1 T2]. cbn [mi_at fst] in T1. change (mi_end (IRsp (fst (fst (g0, l0, s1))))) with (stop g0) in T2. pose proof (Ne _ (or_introl eq_refl)) as N0. cbn [fst] in N0. assert (Lg : ri_at g0 < stop g0) by (unfold stop; destruct (ri_text g0); [now destruct N0|cbn; lia]).
  destruct (Al g0 l0 s1 i0 p z0 f0 s0 (or_introl eq_refl) (or_introl eq_refl) ltac:(lia)) as (_ & ->). destruct Cf as [-> Cf], Cg as [Eg Cg]. cbn [fst] in Eg.
  assert (Lf : forall x, In x F -> z0 <= snd (fst (fst (fst x)))).
  { clear -R. revert z0 R. induction F as [|[[[[i a] z1] f] s] F IH]; intros z0 R x; [intros []|]. destruct R as (-> & L & R). intros [<-|I]; [cbn; lia|]. specialize (IH _ R _ I). lia. }
  assert (Lh : forall x, In x G -> stop g0 <= ri_at (fst (fst x))) by (intros x I; exact (proj1 (tiles_low _ _ _ T2 (in_map IRsp _ _ (in_map (fun x => fst (fst x)) _ _ I))))).
  destruct Ig as [[= <- <- <-]|Ig], If as [[= <- E2 <- <- <-]|If].
  - exact Eg.
  - specialize (Lf _ If). cbn in Lf. lia.
  - specialize (Lh _ Ig). cbn in Lh. lia.
  - assert (E1 : stop g0 = z0).
    { destruct (Nat.lt_trichotomy (stop g0) z0) as [Q|[Q|Q]]; [|exact Q|].
      - exfalso. destruct G as [|[[g1 l1] s2] G]; [destruct Ig|]. destruct T2 as [T2 _]. cbn [mi_at map fst] in T2. pose proof (Ne _ (or_intror (or_introl eq_refl))) as N1. cbn [fst] in N1. assert (L1 : ri_at g1 < stop g1) by (unfold stop; destruct (ri_text g1); [now destruct N1|cbn; lia]).
        destruct (Al g1 l1 s2 _ p z0 _ _ (or_intror (or_introl eq_refl)) (or_introl eq_refl) ltac:(lia)) as (E & _). lia.
      - exfalso. destruct F as [|[[[[i1 a1] z2] f1] s2] F]; [destruct If|]. destruct R as (-> & L1 & _).
        destruct (Al g0 _ s1 i1 z0 z2 f1 s2 (or_introl eq_refl) (or_intror (or_introl eq_refl)) ltac:(lia)) as (E & _). lia. }
    rewrite E1 in T2. exact (IH G z0 _ _ _ _ R T2 (fun x I => Ne x (or_intror I)) Cf Cg (fun g l s i a z f s' I J => Al g l s i a z f s' (or_intror I) (or_intror J)) g l s i z1 f s' Ig If).
Qed.
Theorem same_number t b : Run t b -> Straight_ t -> Ends_ t -> forall g l s i z f s', In (g, l, s) (gives_ t) -> In (i, ri_at g, z, f, s') (files_ t) -> ri_group g = i.
Proof.
  intros R St En. destruct (client_counts _ _ R) as [Cf Rw]. destruct (gens_lie _ _ _ So _ _ R) as [T _]. rewrite <- gives_gens in T. assert (Ne : forall x, In x (gives_ t) -> ri_text (fst (fst x)) <> []) by (intros [[g l] s] I; exact (gens_text _ _ _ _ _ _ R (gives_in _ _ _ _ I))). apply (both_count _ _ _ _ _ _ _ (Rw St) T Ne Cf (server_counts _ _ R)). intros g l s i a z f s' I J M. destruct (En _ _ _ _ _ _ _ _ I J M) as (E1 & E2 & _). auto.
Qed.

(** ** The connection that has left HTTP *)
Lemma gives_split t t' x : In x (gives_ t) -> In x (gives_ (t ++ t')).
Proof. intros I. unfold gives_. rewrite flat_map_app. apply in_or_app. now left. Qed.
Lemma marks_last sw gs : gs <> [] -> exists g, In g gs /\ In (g, true, sw) (marks sw gs).
Proof. induction gs as [|g [|h gs] IH]; intros N; [now destruct N|exists g; split; now left|]. destruct IH as (x & I & J); [discriminate|]. exists x. split; [now right|]. change (marks sw (g :: h :: gs)) with ((g, false, false) :: marks sw (h :: gs)). now right. Qed.
Lemma marks_true sw gs g l : In (g, l, true) (marks sw gs) -> sw = true /\ l = true.
Proof. induction gs as [|h [|k gs] IH]; [intros []|intros [[= _ <- ->]|[]]; auto|]. change (marks sw (h :: k :: gs)) with ((h, false, false) :: marks sw (k :: gs)). intros [[=]|I]. exact (IH I). Qed.
(** Leaving HTTP is what one response does, and that ends the exchange. *)
Lemma left_give t b i : Run t b -> TRSync.Left t i <-> exists g, In (g, true, true) (gives_ t) /\ ri_group g = i.
Proof.
  intros R. split.
  - intros (gs & I). apply in_split in I as (t1 & t2 & ->). destruct (run_at _ _ _ _ _ _ _ R) as ([k s] & b1 & R0 & (O & _ & Fa)). unfold Asks, SAsks in O. cbn [server_ev asks SOccurs fst snd xfacts] in O, Fa. destruct O as ((_ & _ & a & _ & _ & Rp & _ & _ & P) & _).
    assert (N : gs <> []) by (intros ->; exact (pre_none _ _ _ _ P Rp)). destruct (marks_last true gs N) as (g & Ig & J). exists g. split; [unfold gives_; rewrite flat_map_app; apply in_or_app; right; cbn; apply in_or_app; now left|].
    destruct Fa as (_ & _ & E & _). rewrite E in Ig. exact (proj1 (insts_in _ _ _ _ _ _ Ig)).
  - intros (g & I & <-). unfold gives_ in I. apply in_flat_map in I as (e & I & J). destruct e; try destruct J as [[=]|[]]; try contradiction J.
    + destruct (marks_true _ _ _ _ J) as [X _]. discriminate X.
    + exists gs. assert (G : In g gs) by (rewrite <- (marks_in true gs); exact (in_map (fun x => fst (fst x)) _ _ J)). apply in_split in I as (t1 & t2 & ->). destruct (run_at _ _ _ _ _ _ _ R) as ([k s] & b1 & R0 & (_ & _ & Fa)). cbn [xfacts fst snd] in Fa. destruct Fa as (_ & _ & E & _). rewrite E in G.
      rewrite (proj1 (insts_in _ _ _ _ _ _ G)). apply in_elt.
Qed.
Lemma counts_once l : forall n m l1 l2 l3 i, Counts n l m -> l = l1 ++ (i, true) :: l2 ++ (i, true) :: l3 -> False.
Proof.
  intros n m l1 l2 l3 i C ->. apply counts_app in C as (k & _ & [-> C]). apply counts_app in C as (k2 & C2 & [-> _]). pose proof (proj1 (counts_up _ _ _ C2)). lia.
Qed.
Lemma one_last t b g g' s s' : Run t b -> In (g, true, s) (gives_ t) -> In (g', true, s') (gives_ t) -> ri_group g = ri_group g' -> (g, s) = (g', s').
Proof.
  intros R I I' E. pose proof (server_counts _ _ R) as C. apply in_split in I as (l1 & l2 & El). rewrite El in I'. apply in_app_or in I' as [I'|[[= <- <-]|I']]; [|reflexivity|]; exfalso; apply in_split in I' as (l3 & l4 & ->); rewrite El in C.
  all: rewrite <- ?app_assoc in C; cbn [app] in C; rewrite ?map_app in C; cbn [map] in C; rewrite ?map_app in C; cbn [map] in C; change (gnum (g, true, s)) with (ri_group g, true) in C; change (gnum (g', true, s')) with (ri_group g', true) in C; rewrite E in C; exact (counts_once _ _ _ _ _ _ _ C eq_refl).
Qed.
(** A response read was given before that. *)
Lemma given_first t1 e t2 b i a z f s : Run (t1 ++ e :: t2) b -> In (i, a, z, f, s) (ev_files e) -> a < z -> exists g l s0, In (g, l, s0) (gives_ t1) /\ ri_at g <= a < stop g.
Proof.
  intros R I L. replace (t1 ++ e :: t2) with ((t1 ++ [e]) ++ t2) in R by (now rewrite <- app_assoc). destruct (whole_front _ _ _ _ _ _ R) as (b1 & R1). destruct (whole_front _ _ _ _ _ _ R1) as (b0 & R0).
  pose proof (proj2 (reach_far _ _ _ (so_head _ So) _ _ R1) i a z) as Z. assert (J : In (i, a, z) (took_in (t1 ++ [e]))) by (apply (file_took _ _ _ _ f s); unfold files_; rewrite flat_map_app; apply in_or_app; right; cbn; rewrite app_nil_r; exact I).
  specialize (Z J). assert (E : bk_back (book_of (t1 ++ [e])) = bk_back (book_of t1)) by (rewrite book_snoc; destruct e; try contradiction I; destruct (book_of t1); reflexivity). rewrite E in Z. exact (gen_at _ _ _ So _ _ a R0 ltac:(lia)).
Qed.
Lemma file_some t b i a z f s : Run t b -> Straight_ t -> In (i, a, z, f, s) (files_ t) -> a < z.
Proof.
  intros R St. pose proof (proj2 (client_counts _ _ R) St) as Rw. revert Rw. generalize 0, (kpos (fst b)). induction (files_ t) as [|[[[[i0 a0] z0] f0] s0] l IH]; intros p q; [intros _ []|]. intros (E & L & H) [[= <- <- <- <- <-]|I]; [rewrite E; exact L|exact (IH _ _ H I)].
Qed.
Theorem level_out t b : Run t b -> Straight_ t -> Ends_ t -> (Level t <-> Out_ t).
Proof.
  intros R St En. rewrite <- (level_exact _ _ _ _ _ R). pose proof (same_number _ _ R St En) as Nu.
  assert (K : forall t1 e t2 i m, t = t1 ++ e :: t2 -> Takes e i m -> exists a z, In (i, a, z, true, switched m) (ev_files e) /\ a < z /\ In (i, a, z, true, switched m) (files_ t)).
  { intros t1 e t2 i m E [(r0 & a & z & ->)|(st & a & z & ->)]; exists a, z; (assert (I : In (i, a, z, true, switched m) (files_ t)) by (rewrite E; unfold files_; rewrite flat_map_app; apply in_or_app; right; now left)); (split; [now left|split; [exact (file_some _ _ _ _ _ _ _ R St I)|exact I]]). }
  assert (Sw : forall m, switched m = true <-> m = MSwitched) by (intros []; split; cbn; congruence).
  assert (Fr : forall t1 e t2, t = t1 ++ e :: t2 -> exists b1, Run t1 b1) by (intros t1 e t2 E; rewrite E in R; exact (whole_front _ _ _ _ _ _ R)).
  assert (Q : forall t1 e t2 i a z s', t = t1 ++ e :: t2 -> In (i, a, z, true, s') (ev_files e) -> a < z -> In (i, a, z, true, s') (files_ t) -> exists g s, In (g, true, s) (gives_ t1) /\ In (g, true, s) (gives_ t) /\ ri_at g = a /\ ri_group g = i /\ (s = true <-> TRSync.Left t1 i)).
  { intros t1 e t2 i a z s' E I L J. pose proof R as R'. rewrite E in R'. destruct (given_first _ _ _ _ _ _ _ _ _ R' I L) as (g & l & s & G & Lg). assert (G' : In (g, l, s) (gives_ t)) by (rewrite E; now apply gives_split).
    destruct (En _ _ _ _ _ _ _ _ G' J ltac:(lia)) as (E1 & -> & _). assert (E2 : ri_group g = i) by (rewrite <- E1 in J; exact (Nu _ _ _ _ _ _ _ G' J)). exists g, s. repeat split; auto; destruct (Fr _ _ _ E) as (b1 & R1).
    - intros ->. apply (left_give _ _ i R1). eauto.
    - intros Lf. apply (left_give _ _ i R1) in Lf as (g' & G1 & E3). assert (X : (g, s) = (g', true)) by (apply (one_last _ _ _ _ _ _ R1 G G1); congruence). now injection X. }
  split.
  - intros N g s i z s' I J L. unfold files_ in J. pose proof J as J'. apply in_flat_map in J as (e & Ie & J). apply in_split in Ie as (t1 & t2 & E). destruct (Q _ _ _ _ _ _ _ E J L J') as (g' & s1 & G1 & G' & E1 & E2 & W).
    assert (X : (g, true, s) = (g', true, s1)) by (apply (give_same _ _ _ So _ _ _ _ R I G'); cbn; congruence). injection X as -> ->.
    assert (T : exists m, Takes e i m /\ s' = switched m) by (destruct e; try contradiction J; destruct J as [[= <- _ _ -> <-]|[]]; eexists; (split; [|reflexivity]); [left|right]; eauto). destruct T as (m & T & ->).
    destruct (bool_dec s1 (switched m)) as [D|D]; [exact D|]. exfalso. apply N. exists t1, e, t2, i, m. split; [exact E|]. split; [exact T|]. rewrite <- W, <- Sw. destruct s1, (switched m); intuition congruence.
  - intros O (t1 & e & t2 & i & m & E & T & N). destruct (K _ _ _ _ _ E T) as (a & z & I & L & J). destruct (Q _ _ _ _ _ _ _ E I L J) as (g & s & G1 & G & <- & _ & W). apply N. rewrite <- W, <- Sw. rewrite (O _ _ _ _ _ G J L). reflexivity.
Qed.
(** What [TRSafe] asks of a connection, and the common core. *)
Theorem hop_safe t b : Run t b -> Straight_ t -> (Core (Wire t) <-> (BoundaryB t /\ HopB t /\ Level t) /\ Ends_ t).
Proof. intros R St. rewrite (hop_is _ _ _ So _ _ R). split; [intros (A & B & C & D)|intros ((A & B & D) & C)]; pose proof (level_out _ _ R St C); tauto. Qed.
End Count.
