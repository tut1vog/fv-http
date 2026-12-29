(** * QA-IV (file DeltaLead): one execution that grows, on one connection

    The client writes the requests [qs]; the server is somewhere in them.
    [cnt] says where, in numbers: octets written, octets that came in,
    requests taken, whether the server is past the header section of the
    next one, and the place that it has reached.  Each such count has one
    state of HF's connection ([ks], [sv]).

    - [At g n]: [g] is an execution with progress ([QAPace.Paced]) in this
      state, and [QAPace.at_hand] is the place of [n];
    - [lead]: from it every greater count is reached, by going on from [g].

    So a sequence of growing counts has one execution, and not one for each
    count.  No implementation is mentioned: [DeltaFollow] gives the counts. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Mono SpRun Response HFClientRead HFOctets HFServerRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets TREnds TRSync TRSyncMake TRBook QAFrame QARead QAKeep QABound QAPace.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Record cnt := Cnt { n_sent : nat; n_in : nat; n_done : nat; n_body : bool; n_at : nat }.

Lemma next_firstn {A : Type} (l : list A) : forall k x, nth_error l k = Some x -> firstn (S k) l = firstn k l ++ [x].
Proof. induction l as [|y l IH]; intros [|k] x E; try discriminate E; [injection E as ->; reflexivity|]. cbn [nth_error] in E. cbn [firstn app]. f_equal. exact (IH k x E). Qed.

(** The octets at the place of a request are that request's, as far as they came in. *)
Lemma begun_lies cd sd t b y n : XRun cd sd t b -> In y (begun t) -> n <= len (qi_text y) -> qi_at y + n <= len (ins ToServer t) -> firstn n (skipn (qi_at y) (ins ToServer t)) = firstn n (qi_text y).
Proof.
  intros R I Ln Li. destruct (mades_tile ToServer _ _ _ _ R) as (T & X). assert (J : In (IReq y) (mades ToServer t)).
  { clear -I. unfold begun in I. unfold mades. apply in_flat_map in I as (e & Ie & I). apply in_flat_map. exists e. split; [exact Ie|]. destruct e; cbn in *; try destruct I as [<-|[]]; try contradiction; now left. }
  destruct (tile_there _ _ _ T J) as (p & r & Ep & Lp). cbn [mi_text mi_at] in *. destruct (ins_outs ToServer _ _ _ _ R) as (w & Ew). rewrite X, Ew, <- app_assoc in Ep. rewrite Nat.add_0_r in Lp. rewrite <- Lp in *.
  apply (f_equal (skipn (len p))) in Ep. rewrite (skipn_cut p) in Ep by reflexivity. rewrite skipn_app, (proj2 (Nat.sub_0_le (len p) (len (ins ToServer t)))) in Ep by lia. cbn [skipn] in Ep.
  apply (f_equal (firstn n)) in Ep. rewrite !firstn_app in Ep. rewrite (proj2 (Nat.sub_0_le n (len (skipn (len p) (ins ToServer t))))) in Ep by (rewrite length_skipn; lia). rewrite (proj2 (Nat.sub_0_le n (len (qi_text y)))), !firstn_O, !app_nil_r in Ep by exact Ln. exact Ep.
Qed.

Section Lead.
Variables (cd : ccfg) (sd : scfg) (qs : list request) (txt : request -> bytes) (hd : request -> nat).
Hypotheses (P1 : c_persist cd = true).
Hypothesis Hq : forall q, In q qs -> ReqOctets strict (txt q) q false /\ ReqPersists (k_proxy sd) q /\ says_close (req_fields q) = false /\ HeadOf (firstn (hd q) (txt q)) q.
Local Abbreviation ts := (map txt qs).
Local Abbreviation TT := (concat (map txt qs)).
Definition upto_ (k : nat) : nat := len (concat (firstn k (map txt qs))).
Local Abbreviation U := upto_.
Local Arguments upto_ : simpl never.
(** The events that it has, with the numbers of [qs] in them. *)
Definition own (e : xev) : Prop := match e with
  | XcStart i q u a => nth_error qs i = Some q /\ u = txt q /\ a = upto_ i
  | XcWrite _ | XsArrive _ => True
  | XsTake i en a z m due => (exists q, nth_error qs i = Some q /\ en = Took q) /\ a = upto_ i /\ z = upto_ (S i) /\ m = Reading
  | XsHead i q => nth_error qs i = Some q
  | _ => False end.
Definition Grown (g : list gev) (b : cconn * sconn) (x y : nat) : Prop := Paced (QARead.std sd) by_text cd sd g b x y /\ Forall own (erase g).
Local Abbreviation run := Grown.
Lemma erase_app (g g' : list gev) : erase (g ++ g') = erase g ++ erase g'. Proof. unfold erase. apply flat_map_app. Qed.
Lemma run_order g b x y : run g b x y -> spos (snd b) <= y /\ y <= x /\ x <= len (s_all (snd b)). Proof. intros (P & _). exact (pace_order _ _ _ _ _ _ _ _ P). Qed.

Lemma up_next k q : nth_error qs k = Some q -> U (S k) = U k + len (txt q).
Proof.
  intros E. unfold upto_. rewrite (next_firstn _ _ _ (map_nth_error txt _ _ E)), concat_app, length_app. cbn [concat]. rewrite app_nil_r. reflexivity.
Qed.
Lemma up_cut k : k <= len qs -> firstn (U k) TT = concat (firstn k ts) /\ U k <= len TT.
Proof.
  intros _. unfold upto_. assert (E : TT = concat (firstn k ts) ++ concat (skipn k ts)) by (rewrite <- concat_app, firstn_skipn; reflexivity). rewrite E.
  split; [rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O; apply app_nil_r|rewrite length_app; lia].
Qed.
Lemma up_all : U (len qs) = len TT. Proof. unfold upto_. rewrite firstn_all2 by (rewrite length_map; lia). reflexivity. Qed.
Lemma up_rest k q : nth_error qs k = Some q -> exists v, skipn (U k) TT = txt q ++ v.
Proof.
  intros E. destruct (nth_error_split _ _ (map_nth_error txt _ _ E)) as (l1 & l2 & Es & L). exists (concat l2). unfold upto_. rewrite Es, <- L, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
  etransitivity; [exact (f_equal (skipn _) (concat_app l1 (txt q :: l2)))|exact (skipn_cut _ _ _ eq_refl)].
Qed.

(** ** The state that a count has *)
Definition ks (m s : nat) : cconn := mkCconn [] [] EOpen (firstn m qs) (firstn m qs) [] (firstn s TT) (skipn s (firstn (U m) TT)) MSend.
Definition sv (i k : nat) (md : smode) : sconn := mkSconn (firstn i TT) (skipn (U k) (firstn i TT)) EOpen (map Took (firstn k qs)) md false 0 [] [] [] WOpen [].
Record Fits (n : cnt) : Prop := mkFits {
  ft_sent : n_in n <= n_sent n <= len TT;
  ft_done : n_done n <= len qs /\ U (n_done n) <= n_at n <= n_in n;
  ft_low : n_at n <= U (S (n_done n));
  ft_body : n_body n = true -> exists q, nth_error qs (n_done n) = Some q /\ U (n_done n) + hd q <= n_in n }.
Record At (g : list gev) (b : cconn * sconn) (x y : nat) (n : cnt) : Prop := mkAt {
  at_run : run g b x y;
  at_base : exists m md, b = (ks m (n_sent n), sv (n_in n) (n_done n) md) /\ m <= len qs /\ n_sent n <= U m /\
    (if n_body n then exists q, nth_error qs (n_done n) = Some q /\ md = Bodying q else md = Reading);
  at_look : (if n_body n then y else x) = n_at n;
  at_top : x <= U (S (n_done n));
  at_ate : n_body n = false -> y <= U (n_done n) }.
(** Later in the same execution. *)
Definition Before (n n' : cnt) : Prop := n_sent n <= n_sent n' /\ n_in n <= n_in n' /\
  (n_done n < n_done n' \/ n_done n = n_done n' /\ (n_body n = n_body n' /\ n_at n <= n_at n' \/ n_body n = false /\ n_body n' = true)).

Lemma up_mono j k : j <= k -> U j <= U k.
Proof. intros L. unfold upto_. replace (firstn j ts) with (firstn j (firstn k ts)) by (rewrite firstn_firstn; f_equal; lia). rewrite <- (firstn_skipn j (firstn k ts)) at 2. rewrite concat_app, length_app. lia. Qed.
Lemma sv_pos i k md : U k <= i <= len TT -> spos (sv i k md) = U k.
Proof. intros L. unfold spos, sv. cbn. rewrite length_skipn, length_firstn. lia. Qed.
Lemma sv_len i k md : i <= len TT -> len (s_all (sv i k md)) = i. Proof. intros L. cbn. rewrite length_firstn. lia. Qed.
Lemma pfx s s' : s <= s' -> firstn s' TT = firstn s TT ++ skipn s (firstn s' TT).
Proof. intros L. rewrite <- (firstn_skipn s (firstn s' TT)) at 1. rewrite firstn_firstn, Nat.min_l by exact L. reflexivity. Qed.

(** ** One event at a time *)
Lemma ev g b x y e b' : run g b x y -> own e -> XStep cd sd b e b' -> spos (snd b') = spos (snd b) -> run (g ++ [inl e]) b' x y.
Proof.
  intros (P & O) Oe S E. pose proof (pace_std cd sd _ _ _ _ _ _ P S) as Q. pose proof (pace_order _ _ _ _ _ _ _ _ P). rewrite E in Q. rewrite !Nat.max_l in Q by lia.
  split; [exact Q|]. rewrite erase_app. apply Forall_app. split; [exact O|repeat constructor; exact Oe].
Qed.
Lemma write1 g m s s' S0 x y : run g (ks m s, S0) x y -> s_out S0 = [] -> s <= s' <= U m -> s' <= len TT ->
  exists g', run (g ++ g') (ks m s', S0) x y.
Proof.
  intros P So L Lt. eexists. apply (ev _ _ _ _ (XcWrite (skipn s (firstn s' TT))) _ P I); [|reflexivity].
  assert (E : skipn s (firstn (U m) TT) = skipn s (firstn s' TT) ++ skipn s' (firstn (U m) TT)).
  { rewrite (pfx s' (U m)) at 1 by lia. rewrite skipn_app, length_firstn, (proj2 (Nat.sub_0_le s (Nat.min s' (len TT)))) by lia. reflexivity. }
  split; [|split].
  - unfold Occurs. cbn. rewrite So. split; [split; [left; reflexivity|eexists; exact E]|]. split; [exists []; reflexivity|intros _ Q; discriminate Q].
  - unfold xapply, ks. cbn. f_equal. f_equal; [apply pfx; lia|]. rewrite E at 1. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  - cbn. eexists. exact E.
Qed.
Lemma start1 g m q S0 x y : run g (ks m (U m), S0) x y -> s_out S0 = [] -> nth_error qs m = Some q -> exists g', run (g ++ g') (ks (S m) (U m), S0) x y.
Proof.
  intros P So E. assert (Lm : m < len qs) by (apply nth_error_Some; congruence). destruct (Hq q (nth_error_In _ _ E)) as (Uq & _ & Sc & _). destruct (up_cut m ltac:(lia)) as (_ & Lu).
  assert (Le : skipn (U m) (firstn (U m) TT) = []) by (apply skipn_all2; rewrite length_firstn; lia).
  assert (Tx : txt q = skipn (U m) (firstn (U (S m)) TT)).
  { destruct (up_rest m q E) as (v & Ev). rewrite skipn_firstn_comm, Ev, (up_next _ _ E). replace (U m + len (txt q) - U m) with (len (txt q)) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity. }
  eexists. apply (ev _ _ _ _ (XcStart m q (txt q) (U m)) _ P (conj E (conj eq_refl eq_refl))); [|reflexivity]. split; [|split].
  - unfold Occurs. cbn. rewrite So, Le. split; [split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [eexists; exact Uq|]; split; [|reflexivity]; unfold SaysAlways; rewrite P1; discriminate|]. split; [exists []; reflexivity|intros _ Q; discriminate Q].
  - unfold xapply, ks. cbn. rewrite Sc. f_equal. rewrite <- (next_firstn _ _ _ E). f_equal.
    symmetry. exact Tx.
  - cbn. rewrite Le, !length_firstn. split; [lia|]. split; [lia|]. split; [reflexivity|]. eexists. exact Uq.
Qed.
Lemma write_to s' S0 x y : s' <= len TT -> s_out S0 = [] -> forall j g m s, run g (ks m s, S0) x y -> m <= len qs -> s <= s' -> s <= U m -> len qs - m <= j ->
  exists g' m', run (g ++ g') (ks m' s', S0) x y /\ m' <= len qs /\ s' <= U m'.
Proof.
  intros Lt So. induction j as [|j IH]; intros g m s P Lm L1 L2 Lj.
  - assert (m = len qs) as -> by lia. rewrite up_all in L2. destruct (write1 _ _ _ s' _ _ _ P So) as (g' & P'); [rewrite up_all; lia|exact Lt|]. exists g', (len qs). split; [exact P'|]. rewrite up_all. auto.
  - destruct (Nat.le_gt_cases s' (U m)) as [L|L].
    + destruct (write1 _ _ _ s' _ _ _ P So ltac:(lia) Lt) as (g' & P'). exists g', m. auto.
    + destruct (write1 _ _ _ (U m) _ _ _ P So ltac:(lia) ltac:(lia)) as (g1 & Q1).
      destruct (nth_error qs m) as [q|] eqn:E; [|apply nth_error_None in E; assert (m = len qs) as -> by lia; rewrite up_all in L; lia]. assert (m < len qs) by (apply nth_error_Some; congruence).
      destruct (start1 _ _ _ _ _ _ Q1 So E) as (g2 & Q2). destruct (IH _ _ _ Q2 ltac:(lia) ltac:(lia) (up_mono m (S m) ltac:(lia)) ltac:(lia)) as (g3 & m' & Q3 & A). exists (g1 ++ g2 ++ g3), m'. rewrite !app_assoc in *. auto.
Qed.
Lemma arrive g m s i i' k md x y : run g (ks m s, sv i k md) x y -> U k <= i <= i' -> i' <= s <= len TT -> exists g', run (g ++ g') (ks m s, sv i' k md) x y.
Proof.
  intros P L1 L2. eexists. apply (ev _ _ _ _ (XsArrive (skipn i (firstn i' TT))) _ P I); [|cbn [snd]; rewrite !sv_pos by lia; reflexivity].
  split; [|split; [|exact I]].
  - unfold Occurs. cbn. rewrite <- (pfx i i') by lia. split; [split; [reflexivity|discriminate]|]. split; [|intros _ Q; discriminate Q]. exists (skipn i' (firstn s TT)). apply pfx. lia.
  - unfold xapply, sv. cbn. f_equal. rewrite <- (pfx i i') by lia. f_equal. rewrite (pfx i i') at 1 by lia. rewrite skipn_app, length_firstn, (proj2 (Nat.sub_0_le (U k) (Nat.min i (len TT)))) by lia. reflexivity.
Qed.
Lemma take1 g m s i k md q x y : run g (ks m s, sv i k md) x y -> nth_error qs k = Some q -> U (S k) <= i <= len TT -> i <= s -> x <= U (S k) -> md = Reading \/ md = Bodying q ->
  exists g', run (g ++ g') (ks m s, sv i (S k) Reading) (U (S k)) (U (S k)).
Proof.
  intros P E L Ls Lx Md. pose proof (up_next _ _ E) as Un. pose proof (run_order _ _ _ _ P) as Po. destruct (Hq q (nth_error_In _ _ E)) as (Uq & Ps & _).
  assert (Lk : k < len qs) by (apply nth_error_Some; congruence).
  assert (Z : skipn (U (S k) - U k) (skipn (U k) (firstn i TT)) = skipn (U (S k)) (firstn i TT)) by (rewrite skipn_skipn; f_equal; lia).
  assert (Si : skipn (U k) (firstn i TT) = txt q ++ skipn (U (S k)) (firstn i TT)).
  { destruct (up_rest _ _ E) as (v & Ev). rewrite <- (firstn_skipn (len (txt q)) (skipn (U k) (firstn i TT))). f_equal; [|rewrite <- Z; f_equal; lia]. rewrite skipn_firstn_comm, Ev, firstn_firstn, Nat.min_l by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. apply app_nil_r. }
  assert (Fk : map Took (firstn (S k) qs) = map Took (firstn k qs) ++ [Took q]) by (rewrite (next_firstn _ _ _ E), map_app; reflexivity).
  assert (St : XStep cd sd (ks m s, sv i k md) (XsTake k (Took q) (U k) (U (S k)) Reading false) (ks m s, sv i (S k) Reading)).
  { split; [|split].
    - unfold Occurs. cbn. rewrite Z. split.
      + split; [reflexivity|]. split.
        * rewrite Si. assert (Rq : Req lenient_req (txt q ++ skipn (U (S k)) (firstn i TT)) q (skipn (U (S k)) (firstn i TT)) false) by exact (Req_mono _ _ (profile_le_strict _) _ _ _ _ (proj2 Uq (skipn (U (S k)) (firstn i TT)))). destruct Md as [-> | ->]; [eapply R1_take|eapply R1_rest]; try exact Rq; right; (split; [reflexivity|split; [reflexivity|exact Ps]]).
        * apply E_took; [intros N; destruct (N Ps)|discriminate].
      + split; [exists (skipn i (firstn s TT)); apply pfx; lia|intros _ Q; discriminate Q].
    - unfold xapply, sv. cbn. rewrite Z. do 2 f_equal. exact Fk.
    - cbn [xfacts fst snd]. rewrite sv_pos, sv_len by lia. cbn [sv s_log]. rewrite length_map, length_firstn. lia. }
  eexists. pose proof (pace_std cd sd _ _ _ _ _ _ (proj1 P) St) as Q. cbn [snd] in Q. rewrite sv_pos in Q by lia. rewrite !Nat.max_r in Q by lia.
  split; [exact Q|]. rewrite erase_app. apply Forall_app. split; [exact (proj2 P)|repeat constructor; exists q; auto].
Qed.
Lemma takes_to g m s i k' : i <= len TT -> i <= s -> U k' <= i -> k' <= len qs -> forall j k md x y, k' = k + j -> 0 < j -> run g (ks m s, sv i k md) x y -> x <= U (S k) -> (md = Reading \/ exists q, nth_error qs k = Some q /\ md = Bodying q) ->
  exists g', run (g ++ g') (ks m s, sv i k' Reading) (U k') (U k').
Proof.
  intros L1 L2 L3 L4. intros j. revert g. induction j as [|j IH]; intros g k md x y Ek Lj P Lx Md; [lia|].
  destruct (nth_error qs k) as [q|] eqn:E; [|apply nth_error_None in E; lia]. pose proof (up_mono (S k) k' ltac:(lia)).
  destruct (take1 _ _ _ _ _ _ q _ _ P E ltac:(lia) L2 Lx) as (g1 & Q1); [destruct Md as [->|(q' & [= <-] & ->)]; auto|].
  destruct j as [|j]; [exists g1; replace k' with (S k) by lia; exact Q1|].
  destruct (IH _ (S k) Reading _ _ ltac:(lia) ltac:(lia) Q1 (up_mono (S k) (S (S k)) ltac:(lia)) (or_introl eq_refl)) as (g2 & Q2). exists (g1 ++ g2). rewrite app_assoc. exact Q2.
Qed.
Lemma head1 g m s i k q x y : run g (ks m s, sv i k Reading) x y -> nth_error qs k = Some q -> U k + hd q <= i <= len TT -> i <= s -> exists g', run (g ++ g') (ks m s, sv i k (Bodying q)) x y.
Proof.
  intros P E L Ls. assert (Lk : k < len qs) by (apply nth_error_Some; congruence). destruct (Hq q (nth_error_In _ _ E)) as (_ & _ & _ & H).
  eexists. apply (ev _ _ _ _ (XsHead k q) _ P E); [|cbn [snd]; rewrite !sv_pos by lia; reflexivity]. split; [|split; [reflexivity|]].
  - unfold Occurs. cbn. split; [split; [reflexivity|]; split; [reflexivity|]|split; [exists (skipn i (firstn s TT)); apply pfx; lia|intros _ Q; discriminate Q]].
    destruct (up_rest _ _ E) as (v & Ev). rewrite skipn_firstn_comm, Ev, <- (firstn_skipn (hd q) (firstn (i - U k) (txt q ++ v))). apply head_of_more. rewrite firstn_firstn, Nat.min_l by lia.
    rewrite <- (firstn_skipn (hd q) (txt q)) at 1. rewrite <- app_assoc.
    destruct (Nat.le_gt_cases (hd q) (len (txt q))) as [Lh|Lh].
    + rewrite firstn_app, firstn_firstn, Nat.min_id, length_firstn, Nat.min_l, Nat.sub_diag, firstn_O, app_nil_r by lia. exact H.
    + rewrite app_assoc, firstn_skipn. rewrite firstn_app. apply head_of_more. exact H.
  - cbn. rewrite length_map, length_firstn. split; [lia|reflexivity].
Qed.
Lemma look1 g m s i k md x y z : run g (ks m s, sv i k md) x y -> i <= len TT -> U k <= i -> (md = Reading \/ exists q, md = Bodying q) -> x <= z <= i -> z <= U (S k) -> run (g ++ [inr (Looked z)]) (ks m s, sv i k md) z y.
Proof.
  intros (P & O) Li Lk Md L Lz. split; [|rewrite erase_app; apply Forall_app; split; [exact O|constructor]]. apply (P_look _ _ _ _ _ _ _ _ _ P); [destruct Md as [->|(q & ->)]; [left|right; exists q]; reflexivity|cbn [snd]; rewrite sv_len by exact Li; exact L|].
  intros n (q & u & v & T & Ex & ->). cbn [snd] in *. rewrite sv_pos by lia. cbn [sv s_in] in Ex.
  destruct (Nat.le_gt_cases z (U k)) as [Ls|Ls]; [lia|]. destruct (nth_error qs k) as [q0|] eqn:E.
  2:{ apply nth_error_None in E. exfalso. assert (U (S k) = U k) by (unfold upto_; rewrite !firstn_all2 by (rewrite length_map; lia); reflexivity). lia. }
  destruct (up_rest _ _ E) as (v0 & Ev). destruct (Hq q0 (nth_error_In _ _ E)) as (U0 & _). pose proof (proj2 U0 v0) as R0. rewrite <- Ev in R0.
  rewrite skipn_firstn_comm in Ex. set (r := skipn (i - U k) (skipn (U k) TT)).
  assert (Es : skipn (U k) TT = u ++ v ++ r) by (rewrite app_assoc, <- Ex; symmetry; apply firstn_skipn).
  destruct (text_reads _ _ (v ++ r) T) as (cl1 & R1). rewrite Es in R0, Ev. pose proof (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ R0 R1)) as Q. rewrite Q in Ev.
  apply app_inv_tail in Ev. rewrite (up_next _ _ E), <- Ev in Lz. exact Lz.
Qed.

(** ** Any later count is reached from here *)
Definition jf : cconn * sconn := (cfresh, sfresh).
Theorem lead_start : At [] jf 0 0 (Cnt 0 0 0 false 0).
Proof.
  split; [exact (conj (P_here _ _ _ _) (Forall_nil _))| |reflexivity|cbn; lia|cbn; lia]. exists 0, Reading. cbn [n_body n_sent n_in n_done]. split; [|split; [lia|split; [lia|reflexivity]]]. unfold ks, sv, upto_. cbn. reflexivity.
Qed.
Theorem lead g b x y n n' : At g b x y n -> Fits n -> Fits n' -> Before n n' -> exists d b' x' y', At (g ++ d) b' x' y' n'.
Proof.
  intros [P (m & md & -> & Lm & Lsm & Md) Z Tp Ate] [A1 A2 A3 A4] [B1 B2 B3 B4] (L1 & L2 & L3). destruct n as [s i k bd z], n' as [s' i' k' bd' z']. cbn [n_sent n_in n_done n_body n_at] in *.
  pose proof (run_order _ _ _ _ P) as O0.
  destruct (write_to s' _ _ _ (proj2 B1) (eq_refl : s_out (sv i k md) = []) _ _ _ _ P Lm L1 Lsm (le_n _)) as (g1 & m' & Q1 & Lm' & Ls').
  destruct (arrive _ _ _ _ i' _ _ _ _ Q1 ltac:(lia) ltac:(lia)) as (g2 & Q2).
  assert (Md' : md = Reading \/ exists q, nth_error qs k = Some q /\ md = Bodying q) by (destruct bd; [right; exact Md|left; exact Md]).
  (* the requests that are taken *)
  assert (T : exists g3 md3 x3 y3, run (((g ++ g1) ++ g2) ++ g3) (ks m' s', sv i' k' md3) x3 y3 /\ x3 <= U (S k') /\ (k < k' /\ md3 = Reading /\ x3 = U k' /\ y3 = U k' \/ k = k' /\ md3 = md /\ x3 = x /\ y3 = y)).
  { destruct L3 as [L3|(<- & _)].
    - destruct (takes_to _ m' s' i' k' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (k' - k) k md x y ltac:(lia) ltac:(lia) Q2 Tp Md') as (g3 & Q3). exists g3, Reading, (U k'), (U k'). split; [exact Q3|]. split; [apply up_mono; lia|]. left. auto.
    - exists [], md, x, y. rewrite app_nil_r. auto 10. }
  destruct T as (g3 & md3 & x3 & y3 & Q3 & Lx3 & D3). pose proof (run_order _ _ _ _ Q3) as O3. cbn [snd] in O3. rewrite sv_pos, sv_len in O3 by lia.
  assert (H : exists g4 md4, run ((((g ++ g1) ++ g2) ++ g3) ++ g4) (ks m' s', sv i' k' md4) x3 y3 /\ (if bd' then exists q, nth_error qs k' = Some q /\ md4 = Bodying q else md4 = Reading)).
  { destruct bd'.
    - destruct (B4 eq_refl) as (q & Eq & Lh). assert (C : md3 = Reading \/ md3 = Bodying q) by (destruct D3 as [(_ & -> & _)|(<- & -> & _)]; [auto|]; destruct Md' as [->|(q1 & E1 & ->)]; [auto|right; congruence]).
      destruct C as [->| ->]; [destruct (head1 _ _ _ _ _ _ _ _ Q3 Eq ltac:(lia) ltac:(lia)) as (g4 & Q4); exists g4, (Bodying q); eauto|exists [], (Bodying q); rewrite app_nil_r; eauto].
    - exists [], md3. rewrite app_nil_r. split; [exact Q3|]. destruct D3 as [(_ & -> & _)|(<- & -> & _)]; [reflexivity|]. destruct L3 as [L3|(_ & [(Eb & _)|(_ & Eb)])]; [lia| |discriminate Eb]. rewrite Eb in Md. exact Md. }
  destruct H as (g4 & md4 & Q4 & M4). assert (M4' : md4 = Reading \/ exists q, md4 = Bodying q) by (destruct bd'; [destruct M4 as (q & _ & ->); right; exists q; reflexivity|left; exact M4]).
  destruct bd'.
  - assert (Ly : y3 <= z') by (destruct D3 as [(_ & _ & _ & ->)|(<- & _ & -> & ->)]; [lia|]; destruct L3 as [L3|(_ & [(Eb & Lz)|(Eb & _)])]; [lia|rewrite Eb in Z; lia|]; specialize (Ate Eb); lia).
    pose proof (look1 _ _ _ _ _ _ _ _ (Nat.max x3 z') Q4 ltac:(lia) ltac:(lia) M4' ltac:(lia) ltac:(lia)) as Q5. destruct M4 as (q & Eq & ->).
    assert (Q6 : run (((((g ++ g1) ++ g2) ++ g3) ++ g4) ++ [inr (Looked (Nat.max x3 z'))] ++ [inr (Eaten z')]) (ks m' s', sv i' k' (Bodying q)) (Nat.max x3 z') z').
    { rewrite app_assoc. split; [exact (P_eat _ _ _ _ _ _ _ _ z' (proj1 Q5) (ex_intro _ q eq_refl) ltac:(lia))|rewrite erase_app; apply Forall_app; split; [exact (proj2 Q5)|constructor]]. } exists (g1 ++ g2 ++ g3 ++ g4 ++ [inr (Looked (Nat.max x3 z'))] ++ [inr (Eaten z')]), (ks m' s', sv i' k' (Bodying q)), (Nat.max x3 z'), z'.
    split; [rewrite !app_assoc in *; exact Q6| |reflexivity|cbn [n_done]; lia|discriminate]. exists m', (Bodying q). cbn [n_body n_sent n_in n_done]. eauto 10.
  - assert (Lz : x3 <= z') by (destruct D3 as [(_ & _ & -> & _)|(<- & _ & -> & _)]; [lia|]; destruct L3 as [L3|(_ & [(Eb & Lz)|(_ & Eb)])]; [lia|rewrite Eb in Z; lia|discriminate Eb]).
    pose proof (look1 _ _ _ _ _ _ _ _ z' Q4 ltac:(lia) ltac:(lia) M4' ltac:(lia) ltac:(lia)) as Q5. exists (g1 ++ g2 ++ g3 ++ g4 ++ [inr (Looked z')]), (ks m' s', sv i' k' Reading), z', y3. subst md4.
    split; [rewrite !app_assoc in *; exact Q5| |reflexivity|cbn [n_done]; lia|cbn [n_done]; intros _; destruct D3 as [(_ & _ & _ & ->)|(<- & _ & _ & ->)]; [lia|]; destruct L3 as [L3|(_ & [(Eb & _)|(_ & Eb)])]; [lia|exact (Ate Eb)|discriminate Eb]]. exists m', Reading. cbn [n_body n_sent n_in n_done]. auto 10.
Qed.
(** ** What it shows *)
Lemma nums_are {A B : Type} (f : nat -> B) (v : A -> B) (num : A -> nat) (l : list A) : map num l = seq 0 (len l) -> (forall x, In x l -> v x = f (num x)) -> map v l = map f (seq 0 (len l)).
Proof. intros E H. rewrite <- E, map_map. apply map_ext_in. exact H. Qed.
Lemma own_takes t : Forall own t -> forall a, In a (takes t) -> tk_from a = U (tk_num a) /\ tk_to a = U (S (tk_num a)) /\ exists q, nth_error qs (tk_num a) = Some q /\ tk_entry a = Took q.
Proof.
  intros O a I. unfold takes in I. apply in_flat_map in I as (e & Ie & I). rewrite Forall_forall in O. specialize (O e Ie). destruct e; try destruct O; cbn in I; try (now destruct I). destruct I as [<-|[]]. cbn [tk_num tk_from tk_to tk_entry]. destruct H0 as (-> & -> & _). auto.
Qed.
Lemma take_nums t b : XRun cd sd t b -> map tk_num (takes t) = seq 0 (len (takes t)).
Proof.
  destruct b as [k s]. intros R. destruct (takes_log _ _ _ _ _ R) as (_ & H). apply (nth_ext _ _ 0 0); [rewrite length_map, length_seq; reflexivity|]. intros n L. rewrite length_map in L. rewrite seq_nth by exact L.
  destruct (nth_error (takes t) n) as [x|] eqn:E; [|apply nth_error_None in E; lia]. rewrite (nth_error_nth _ _ 0 (map_nth_error tk_num _ _ E)). exact (proj1 (H _ _ E)).
Qed.
Theorem at_shows g b x y n : At g b x y n -> Fits n ->
  outs ToServer (erase g) = firstn (n_sent n) TT /\ ins ToServer (erase g) = firstn (n_in n) TT /\
  map (fun a => (tk_from a, tk_to a)) (takes (erase g)) = map (fun j => (U j, U (S j))) (seq 0 (n_done n)) /\
  map tk_entry (takes (erase g)) = map Took (firstn (n_done n) qs) /\
  at_hand (snd b) x y = if U (n_done n) <? n_at n then Some (U (n_done n), n_at n) else None.
Proof.
  intros [(P & O) (m & md & -> & Lm & Lsm & Md) Z Tp Ate] [A1 A2 A3 A4]. pose proof (pace_run _ _ _ _ _ _ P) as R.
  split; [rewrite <- (outs_state ToServer _ _ _ _ R); reflexivity|]. split; [rewrite <- (ins_state ToServer _ _ _ _ R); reflexivity|].
  pose proof (proj1 (takes_log _ _ _ _ _ R)) as El. cbn [sv s_log] in El. assert (Lk : len (takes (erase g)) = n_done n) by (apply (f_equal (@List.length _)) in El; rewrite !length_map, length_firstn in El; lia).
  split; [rewrite <- Lk; apply (nums_are _ _ tk_num); [exact (take_nums _ _ R)|]; intros a I; destruct (own_takes _ O a I) as (-> & -> & _); reflexivity|]. split; [exact El|].
  unfold at_hand. cbn [snd]. rewrite sv_pos by lia. rewrite <- Z. cbn [sv s_mode]. destruct (n_body n); [destruct Md as (q & _ & ->)|rewrite Md]; reflexivity.
Qed.

Lemma own_begun t : Forall own t -> forall y, In y (begun t) -> exists q, nth_error qs (qi_num y) = Some q /\ qi_text y = txt q /\ qi_at y = U (qi_num y).
Proof.
  intros O y I. unfold begun in I. apply in_flat_map in I as (e & Ie & I). rewrite Forall_forall in O. specialize (O e Ie). destruct e; try destruct O; cbn in I; try (now destruct I). destruct I as [<-|[]]. cbn [qi_num qi_text qi_at]. destruct H0 as (-> & ->). eauto.
Qed.

(** ** SD-2.0's account of it *)
Lemma txt_some q : In q qs -> 0 < len (txt q).
Proof. intros I. destruct (Hq q I) as (_ & _ & _ & H). apply head_some in H. destruct (txt q); [destruct (H (firstn_nil _ (hd q)))|cbn; lia]. Qed.
Definition whole_of (a : taking) : nat * nat * bool := (tk_from a, tk_to a - tk_from a, true).
Definition begins_ (s : sconn) : bool := match s_mode s with Bodying _ => true | _ => false end.
Theorem own_book t b : XRun cd sd t b -> Forall own t -> (s_mode (snd b) = Reading \/ exists q, s_mode (snd b) = Bodying q) /\
  bk_pos (book_of t) = spos (snd b) /\ bk_at (book_of t) = begins_ (snd b) /\
  bk_got (book_of t) = map whole_of (takes t) ++ (if begins_ (snd b) then [(spos (snd b), 0, false)] else []) /\
  (begins_ (snd b) = true -> exists y, In y (begun t) /\ qi_at y = spos (snd b)).
Proof.
  induction 1 as [|t b e b' R IH St]; intros O; [split; [left; reflexivity|]; repeat split; discriminate|]. apply Forall_app in O as (O & Oe). apply Forall_inv in Oe. destruct (IH O) as (M & B1 & B2 & B3 & B4). rewrite book_snoc.
  unfold takes, begun in *. rewrite !flat_map_app. pose proof St as (Oc & -> & Fa). pose proof (run_kept _ _ _ _ _ (run_embeds _ _ _ _ R)) as Kp. unfold Kept in Kp.
  destruct b as [k s]. destruct (book_of t) as [bi p g0 en0 w bk]. cbn [snd bk_pos bk_at bk_got] in *. subst p w.
  assert (Same : forall y, In y (flat_map ev_begun t) -> In y (flat_map ev_begun t ++ flat_map ev_begun [e])) by (intros y I; apply in_or_app; left; exact I).
  destruct e; try (now destruct Oe); cbn [xapply snd enter bk_pos bk_at bk_got flat_map ev_takes app map] in *; rewrite ?app_nil_r in *; try (split; [exact M|]; split; [reflexivity|]; split; [reflexivity|]; split; [exact B3|]; intros Q; destruct (B4 Q) as (y & I & A); eauto; fail).
  - (* arrival *) assert (Es : spos (sapply (XsArrive y) s) = spos s) by (unfold spos; cbn; rewrite !length_app; lia). rewrite Es. split; [exact M|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact B3|]. intros Q. destruct (B4 Q) as (y1 & I & A). eauto.
  - (* a request is taken *) destruct Oe as ((q & Eq & ->) & -> & -> & ->). cbn [xfacts fst snd] in Fa. destruct Fa as (_ & Ea & Le). pose proof (up_next _ _ Eq) as Un. pose proof (txt_some _ (nth_error_In _ _ Eq)) as Np.
    set (s1 := sapply _ s). assert (Es : spos s1 = U (S i)) by (unfold s1, spos in *; cbn; rewrite length_skipn; lia). assert (Bn : begins_ s1 = false) by reflexivity.
    split; [left; reflexivity|]. rewrite Es, Bn, app_nil_r, map_app. cbn [map]. unfold whole_of at 2. cbn [tk_from tk_to].
    destruct (begins_ s) eqn:Bg.
    + cbn [bk_pos bk_at bk_got]. rewrite B3, removelast_last, <- Ea. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|discriminate].
    + rewrite <- Ea, (proj2 (Nat.ltb_lt _ _)) by lia. cbn [bk_pos bk_at bk_got]. rewrite app_nil_r in B3. rewrite B3. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|discriminate].
  - (* a header section is read *) destruct (head_whole _ _ _ _ _ _ _ R St) as (y & I & A). rewrite <- (reached_run _ _ _ _ _ (run_embeds _ _ _ _ R)) in A. cbn [snd] in A. cbn [xfacts fst snd] in Fa. destruct Fa as (_ & Md). unfold begins_ in B3. rewrite Md, app_nil_r in B3.
    split; [right; eexists; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite B3; reflexivity|]. intros _. exists y. split; [exact I|exact A].
Qed.
(** SD-2.0's three conditions of a connection ([TRPairs.DownE]). *)
Theorem own_down t b : XRun cd sd t b -> Forall own t -> BoundaryB t /\ HopB t /\ Level t.
Proof.
  intros R O. destruct (own_book _ _ R O) as (_ & _ & _ & G & Y). split; [|split].
  - intros a n f I. rewrite G in I. apply in_app_or in I as [I|I].
    + apply in_map_iff in I as (k & [= <- <- <-] & I). destruct (own_takes _ O _ I) as (_ & _ & q & _ & Eq). destruct (takes_whole _ _ _ _ _ _ R I Eq) as (y & N & S1 & S2). exists y. split; [exact (nth_error_In _ _ N)|]. split; [auto|]. rewrite S1, S2. split; [lia|]. intros _. lia.
    + destruct (begins_ (snd b)); [|destruct I]. destruct I as [[= <- <- <-]|[]]. destruct (Y eq_refl) as (y & I & A). exists y. split; [exact I|]. split; [exact A|]. split; [lia|discriminate].
  - intros i a z p I. exfalso. unfold took_in in I. apply in_flat_map in I as (e & Ie & I). rewrite Forall_forall in O. specialize (O e Ie). destruct e; try destruct O; destruct I.
  - apply (level_exact _ _ _ _ _ (run_embeds _ _ _ _ R)). apply stay_no. apply (@Forall_impl _ own); [|exact O]. intros e Oe. split; [intros i gs ->; exact Oe|]. intros i T. destruct e; try destruct Oe; destruct T as [(? & ? & ? & T)|(? & ? & ? & T)]; discriminate T.
Qed.
End Lead.
