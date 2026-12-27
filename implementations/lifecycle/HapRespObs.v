(** * IV581 to IV588: the responses of both hops, and the whole history

    From one run of [HapRelay] the response records of SD-II's observation
    are read off:

    - [up_ic]: what HAProxy took from the server: for each response the
      number of the attachment whose stream read it, and its place;
    - [cl_ig]: what HAProxy wrote to the client: the place, and the number
      of the request whose stream wrote it;
    - [rel]: which request a relayed response was written for, and which
      attachment's stream had read it.
    The numbers are found by looking up streams ([pos_of]), not by counting
    responses.  The other two records belong to the interfaces:
    - [up_ig]: the server's record [g] of what it wrote (IV-O397a);
    - [cl_ic c]: the client took the first [c] of the responses written, and
      counts them with its requests (IV-O398).

    - [up_ic_at], [cl_ig_at] (IV583): both agree with counting; this is
      proved, with the rules [r_done] and [r_next];
    - [up_answers], [cl_answers] (IV587): [LRespI] of each hop;
    - [rel_relayed], [rel_forwarded] (IV584): the relay lies within the
      forwarding record;
    - [Relays], [relays_ok] (IV584, IV585, IV588): the clauses that R-IV
      ([RHop4]) adds for responses, stated on these records; [HapRespHop4]
      takes them over;
    - [cut_refs], [cut_covers], [cut_same] (IV584): in R-IV a forwarding
      record that is ahead of the writes is ill-formed; with the claim of
      completeness, writes and record are cut at one place;
    - [history] (IV586), the main result: under [HapReqC.Sees], [Served] and
      the client's counting, SD-II-R-II's [HCC2] holds of the whole
      observation, requests and responses, if and only if the two begun
      reads fit.  [HapReqC.whole_rest] is then left with nothing.

    No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec.
From FvHttp Require H1Joint SMCore.
From FvHttp Require Import RHccI RHop2.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct.
From FvHapBridge Require HeadSpec HapNext HapHtx HapEmit HapBack.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require ConnSafe HapForward HapMany HapSafe.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdC HapReads NgxReads ReqProj HapReqC HapRelay HapRespSrc.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Lists numbered by place *)
Definition taken_as (l : list (nat * nat)) : list (nat * (nat * nat)) := combine (seq 0 (length l)) l.
Definition made_for (l : list (nat * nat)) : list ((nat * nat) * option nat) := combine l (map Some (seq 0 (length l))).
Definition one {T : Type} (x : option T) : list T := match x with Some y => [y] | None => [] end.
Lemma recs_from l : forall a i, recs_at (combine (seq a (length l)) l) i = if i <? a then [] else one (nth_error l (i - a)).
Proof.
  induction l as [|s l IH]; intros a i; [destruct (i <? a); [reflexivity|destruct (i - a); reflexivity]|]. unfold recs_at in *. cbn [length seq combine filter fst]. specialize (IH (S a) i).
  destruct (Nat.eqb_spec a i) as [->|N]; cbn [map snd].
  - rewrite IH, Nat.ltb_irrefl, Nat.sub_diag. destruct (Nat.ltb_spec i (S i)); [reflexivity|lia].
  - rewrite IH. destruct (Nat.ltb_spec i a), (Nat.ltb_spec i (S a)); try lia; [reflexivity|]. replace (i - a) with (S (i - S a)) by lia. reflexivity.
Qed.
Lemma recs_taken l i : recs_at (taken_as l) i = one (nth_error l i).
Proof. unfold taken_as. rewrite recs_from, Nat.sub_0_r. reflexivity. Qed.
Lemma inst_from l : forall a i, inst_at (combine l (map Some (seq a (length l)))) i = if i <? a then [] else one (nth_error l (i - a)).
Proof.
  induction l as [|s l IH]; intros a i; [destruct (i <? a); [reflexivity|destruct (i - a); reflexivity]|]. unfold inst_at in *. cbn [length seq combine map filter snd]. specialize (IH (S a) i).
  destruct (Nat.eqb_spec a i) as [->|N]; cbn [map fst].
  - rewrite IH, Nat.ltb_irrefl, Nat.sub_diag. destruct (Nat.ltb_spec i (S i)); [reflexivity|lia].
  - rewrite IH. destruct (Nat.ltb_spec i a), (Nat.ltb_spec i (S a)); try lia; [reflexivity|]. replace (i - a) with (S (i - S a)) by lia. reflexivity.
Qed.
Lemma inst_made l i : inst_at (made_for l) i = one (nth_error l i).
Proof. unfold made_for. rewrite inst_from, Nat.sub_0_r. reflexivity. Qed.
Lemma taken_in l k s : In (k, s) (taken_as l) <-> nth_error l k = Some s.
Proof.
  unfold taken_as. split.
  - intros I. apply In_nth_error in I as (j & E). rewrite nth_combine, nth_seq in E. destruct (Nat.ltb_spec j (length l)) as [L|L]; [|discriminate E]. destruct (nth_error l j) as [s'|] eqn:Ej; [|discriminate E]. injection E as <- <-. exact Ej.
  - intros E. apply (nth_error_In _ k). rewrite nth_combine, nth_seq, E. assert (L : k < length l) by (apply nth_error_Some; congruence). apply Nat.ltb_lt in L. rewrite L. reflexivity.
Qed.
Lemma made_in l k s : In (s, Some k) (made_for l) <-> nth_error l k = Some s.
Proof.
  unfold made_for. split.
  - intros I. apply In_nth_error in I as (j & E). rewrite nth_combine, nth_error_map, nth_seq in E. destruct (nth_error l j) as [s'|] eqn:Ej; [|discriminate E]. destruct (Nat.ltb_spec j (length l)) as [L|L]; [|discriminate E]. injection E as <- <-. exact Ej.
  - intros E. apply (nth_error_In _ k). rewrite nth_combine, nth_error_map, nth_seq, E. assert (L : k < length l) by (apply nth_error_Some; congruence). apply Nat.ltb_lt in L. rewrite L. reflexivity.
Qed.
Lemma map_snd_combine {S T : Type} (l : list S) : forall l' : list T, length l = length l' -> map snd (combine l l') = l'.
Proof. induction l as [|a l IH]; intros [|b l'] L; try discriminate L; [reflexivity|]. injection L as L. cbn. rewrite (IH _ L). reflexivity. Qed.
Lemma fst_made l : map fst (made_for l) = l.
Proof. unfold made_for. apply map_fst_combine. rewrite length_map. symmetry. apply length_seq. Qed.
Lemma snd_taken l : map snd (taken_as l) = l.
Proof. unfold taken_as. rewrite map_snd_combine by apply length_seq. reflexivity. Qed.

(** A writer that took the first [c] of the responses made, numbered alike,
    has them right (IV587). *)
Lemma counted_answers {V : Type} (o : @iobs V) w l c : ig o = made_for l -> ic o = taken_as (firstn c l) -> LRespI o w.
Proof.
  intros G C i _. rewrite G, C, recs_taken, inst_made. split.
  - rewrite nth_error_firstn. destruct (i <? c); [apply prefix_refl|apply prefix_nil].
  - intros k s I L. apply taken_in in I. rewrite nth_error_firstn in *. destruct (Nat.ltb_spec k c) as [Q|Q]; [|discriminate I]. destruct (Nat.ltb_spec i c); [reflexivity|lia].
Qed.

(** ** Streams looked up *)
Fixpoint pos_of (x : nat) (l : list nat) : nat := match l with [] => 0 | y :: l' => if x =? y then 0 else S (pos_of x l') end.
Lemma pos_of_at l : NoDup l -> forall i x, nth_error l i = Some x -> pos_of x l = i.
Proof.
  induction 1 as [|y l N _ IH]; intros [|i] x E; try discriminate; cbn in *; [injection E as ->; rewrite Nat.eqb_refl; reflexivity|].
  destruct (Nat.eqb_spec x y) as [->|_]; [destruct (N (nth_error_In _ _ E))|rewrite (IH i x E); reflexivity].
Qed.

Definition up_ic (s : yst) : list (nat * (nat * nat)) := map (fun x => (pos_of (rd_sid x) (y_att s), rd_at x)) (y_rd s).
Definition cl_ig (s : yst) : list ((nat * nat) * option nat) := map (fun x => (wr_at x, Some (pos_of (wr_sid x) (y_own s)))) (y_wr s).
Definition up_ig (g : list (nat * bytes)) : list ((nat * nat) * option nat) := combine (places (map snd g)) (map (fun x => Some (fst x)) g).
Definition cl_ic (c : nat) (s : yst) : list (nat * (nat * nat)) := taken_as (firstn c (map wr_at (y_wr s))).
Definition rel1 (s : yst) (x : wr) : list ((nat * nat) * nat) :=
  match wr_from x with
  | Some (m, _) => match nth_error (y_rd s) m with Some y => [((0, pos_of (wr_sid x) (y_own s)), pos_of (rd_sid y) (y_att s))] | None => [] end
  | None => []
  end.
Definition rel (s : yst) : list ((nat * nat) * nat) := flat_map (rel1 s) (y_wr s).
(** The requests for which HAProxy wrote something of its own. *)
Definition own_answers (s : yst) : list (nat * nat) := flat_map (fun x => match wr_from x with None => [(0, pos_of (wr_sid x) (y_own s))] | Some _ => [] end) (y_wr s).

Section RUN.
Variables (K : Type) (e : HapSafe.exec K) (s : yst).
Hypothesis R : yrun code K e s.
Local Abbreviation x := (y_x s).

Lemma att_once : NoDup (y_att s).
Proof. apply NoDup_nth_error. intros i j L E. destruct (nth_error (y_att s) i) as [a|] eqn:Ei; [|apply nth_error_None in Ei; lia]. exact (att_inj code K e s R i j a Ei (eq_sym E)). Qed.
Lemma wr_pos i w : nth_error (y_wr s) i = Some w -> pos_of (wr_sid w) (y_own s) = i.
Proof. intros E. exact (pos_of_at _ (na_once _ (names code K e s R)) _ _ (prefix_at wr_sid _ _ (wt_sid _ (writes code K e s eq_refl R)) _ _ E)). Qed.
Lemma rd_pos m y : nth_error (y_rd s) m = Some y -> pos_of (rd_sid y) (y_att s) = m.
Proof. intros E. exact (pos_of_at _ att_once _ _ (prefix_at rd_sid _ _ (re_sid _ (reads code K e s eq_refl R)) _ _ E)). Qed.

Lemma ext_nth {T : Type} (l l' : list T) : (forall i, nth_error l i = nth_error l' i) -> l = l'.
Proof. intros E. apply nth_error_ext. exact E. Qed.
Theorem up_ic_at : up_ic s = taken_as (map rd_at (y_rd s)).
Proof.
  apply ext_nth. intros i. unfold up_ic, taken_as. rewrite nth_error_map, nth_combine, nth_seq, length_map, nth_error_map. destruct (nth_error (y_rd s) i) as [y|] eqn:E; cbn [option_map].
  - assert (L : i < length (y_rd s)) by (apply nth_error_Some; congruence). apply Nat.ltb_lt in L. rewrite L, (rd_pos _ _ E). reflexivity.
  - destruct (i <? _); reflexivity.
Qed.
Theorem cl_ig_at : cl_ig s = made_for (map wr_at (y_wr s)).
Proof.
  apply ext_nth. intros i. unfold cl_ig, made_for. rewrite nth_error_map, nth_combine, !nth_error_map, nth_seq, length_map. destruct (nth_error (y_wr s) i) as [w|] eqn:E; cbn [option_map]; [|reflexivity].
  assert (L : i < length (y_wr s)) by (apply nth_error_Some; congruence). apply Nat.ltb_lt in L. rewrite L, (wr_pos _ _ E). reflexivity.
Qed.

Theorem rel_relayed a k : In (a, k) (rel s) <-> fst a = 0 /\ Relayed s (snd a) k.
Proof.
  unfold rel. rewrite in_flat_map. split.
  - intros (w & I & Iw). apply In_nth_error in I as (j & Ej). unfold rel1 in Iw. destruct (wr_from w) as [[m r]|] eqn:F; [|destruct Iw]. destruct (nth_error (y_rd s) m) as [y|] eqn:Em; [|destruct Iw].
    destruct Iw as [Iw|[]]. injection Iw as <- <-. rewrite (wr_pos _ _ Ej), (rd_pos _ _ Em). split; [reflexivity|]. exists w, r. auto.
  - destruct a as [c i]. cbn [fst snd]. intros (-> & Rl). destruct (relay_ends code K e s R i k Rl) as (_ & _ & w & y & r & _ & _ & Ew & Ey & F & _).
    exists w. split; [exact (nth_error_In _ _ Ew)|]. unfold rel1. rewrite F, Ey, (wr_pos _ _ Ew), (rd_pos _ _ Ey). left. reflexivity.
Qed.
Theorem own_not_relayed a : In a (own_answers s) <-> fst a = 0 /\ exists w, nth_error (y_wr s) (snd a) = Some w /\ wr_from w = None.
Proof.
  unfold own_answers. rewrite in_flat_map. split.
  - intros (w & I & Iw). apply In_nth_error in I as (j & Ej). destruct (wr_from w) eqn:F; [destruct Iw|]. destruct Iw as [<-|[]]. rewrite (wr_pos _ _ Ej). split; [reflexivity|]. exists w. auto.
  - destruct a as [c i]. cbn [fst snd]. intros (-> & w & Ew & F). exists w. split; [exact (nth_error_In _ _ Ew)|]. rewrite F, (wr_pos _ _ Ew). left. reflexivity.
Qed.
Theorem rel_forwarded a k : In (a, k) (rel s) -> In (a, k) (fwds 0 x).
Proof. destruct a as [c i]. intros I. apply rel_relayed in I as (E & Rl). cbn in E, Rl. subst c. exact (relay_numbers code K e s i k eq_refl eq_refl R Rl). Qed.

(** ** The server's record *)
Section SRV.
Variable g : list (nat * bytes).
Hypothesis Sv : Served s g.
Local Abbreviation us := (map snd g).
Lemma up_ig_at : up_ig g = made_for (places us).
Proof.
  unfold up_ig, made_for. f_equal. rewrite places_len, length_map, <- (sd_one _ _ Sv), map_map. reflexivity.
Qed.
Lemma rd_places : map rd_at (y_rd s) = firstn (length (y_rd s)) (places us).
Proof.
  destruct (read_places code K e eq_refl s us R (sd_arrives _ _ Sv)) as [_ L Ea]. apply ext_nth. intros i. rewrite nth_error_map, nth_error_firstn. destruct (nth_error (y_rd s) i) as [y|] eqn:E; cbn [option_map].
  - assert (Li : i < length (y_rd s)) by (apply nth_error_Some; congruence). apply Nat.ltb_lt in Li. rewrite Li. destruct (Ea i y E) as (t & p & Et & _ & A & _). rewrite places_nth, Et, A. reflexivity.
  - apply nth_error_None in E. destruct (Nat.ltb_spec i (length (y_rd s))); [lia|reflexivity].
Qed.
Theorem up_answers {V : Type} (o : @iobs V) w : ig o = up_ig g -> ic o = up_ic s -> LRespI o w.
Proof. intros G C. apply (counted_answers o w (places us) (length (y_rd s))); [rewrite G; exact up_ig_at|]. rewrite C, up_ic_at, rd_places. reflexivity. Qed.
Lemma texts_some : length g <= length (HapBack.b_log (x_back x)) -> Forall (fun t : bytes => t <> []) us.
Proof.
  intros L. apply Forall_forall. intros t I. apply In_nth_error in I as (k & E). assert (Lk : k < length us) by (apply nth_error_Some; congruence). rewrite length_map in Lk.
  destruct (nth_error (HapBack.b_log (x_back x)) k) as [p|] eqn:Ep; [|apply nth_error_None in Ep; lia]. destruct (ar_text _ _ (sd_arrives _ _ Sv) k t p E Ep) as (r & (_ & (v & w & z & P) & _)).
  intros ->. discriminate P.
Qed.
End SRV.
Theorem cl_answers {V : Type} (o : @iobs V) w c : ig o = cl_ig s -> ic o = cl_ic c s -> LRespI o w.
Proof. intros G C. apply (counted_answers o w (map wr_at (y_wr s)) c); [rewrite G; exact cl_ig_at|exact C]. Qed.

(** ** The records are those of a connection used in sequence (IV583) *)
Lemma run_excl l : forall a z, Run a l z -> forall i, i < length l -> a <= fst (nth i l (0, 0)) /\ fst (nth i l (0, 0)) < snd (nth i l (0, 0)) /\ forall j, i < j -> j < length l -> snd (nth i l (0, 0)) <= fst (nth j l (0, 0)).
Proof.
  induction l as [|(b, c) l IH]; intros a z H i L; [cbn in L; lia|]. destruct H as (-> & Lt & H). destruct i as [|i]; cbn [nth fst snd].
  - split; [lia|]. split; [exact Lt|]. intros [|j] Lj Lh; [lia|]. cbn [length] in Lh. exact (proj1 (IH _ _ H j ltac:(lia))).
  - cbn [length] in L. destruct (IH _ _ H i ltac:(lia)) as (A & B & C). split; [lia|]. split; [exact B|]. intros [|j] Lj Lh; [lia|]. cbn [length] in Lh. exact (C j ltac:(lia) ltac:(lia)).
Qed.
Lemma run_seq a z l : Run a l z -> Seq l.
Proof. intros H. split; [intros i j L Lj; exact (proj2 (proj2 (run_excl l a z H i ltac:(lia))) j L Lj)|intros j L; exact (proj1 (proj2 (run_excl l a z H j L)))]. Qed.
Lemma seq_firstn l n : Seq l -> Seq (firstn n l).
Proof.
  intros (E & N). assert (Q : forall i, i < length (firstn n l) -> nth i (firstn n l) (0, 0) = nth i l (0, 0) /\ i < length l).
  { intros i L. rewrite length_firstn in L. split; [|lia]. rewrite nth_firstn. destruct (Nat.ltb_spec i n); [reflexivity|lia]. }
  split; [intros i j L Lj; rewrite (proj1 (Q i ltac:(lia))), (proj1 (Q j Lj)); exact (E i j L (proj2 (Q j Lj)))|intros j L; rewrite (proj1 (Q j L)); exact (N j (proj2 (Q j L)))].
Qed.
Lemma written_seq : Seq (map wr_at (y_wr s)).
Proof. exact (run_seq _ _ _ (pl_out _ (places_ok code K e s R))). Qed.
Lemma taken_seq : Seq (map rd_at (y_rd s)).
Proof. exact (run_seq _ _ _ (pl_in _ (places_ok code K e s R))). Qed.

(** ** What R-IV asks of the relay (IV584, IV585, IV588)

    One instance for each request, so both instance numbers are 0.  The
    clauses are those of [RHop4.WF4] and [RHop4.Cons4] that speak of [fr],
    for the records above. *)
Definition fr4 : list ((nat * nat) * nat * (nat * nat)) := map (fun y => (fst y, 0, (snd y, 0))) (rel s).
Record Relays (nc nu : nat) : Prop := mkRelays {
  rl_ref : forall c i m k n, In ((c, i), m, (k, n)) fr4 -> c = 0 /\ i < nc /\ k < nu /\ m < length (inst_at (cl_ig s) i) /\ n < length (recs_at (up_ic s) k);
  rl_all : forall i m, m < length (inst_at (cl_ig s) i) -> (exists y, In ((0, i), m, y) fr4) \/ In (0, i) (own_answers s);
  rl_fwd : forall a m k n, In (a, m, (k, n)) fr4 -> In (a, k) (fwds 0 x);
  rl_one : forall a m y y', In (a, m, y) fr4 -> In (a, m, y') fr4 -> y = y';
  rl_once : forall a m m' y, In (a, m, y) fr4 -> In (a, m', y) fr4 -> m = m';
  rl_up : forall a m m' k n k' n', In (a, m, (k, n)) fr4 -> In (a, m', (k', n')) fr4 -> m < m' -> k < k' \/ (k = k' /\ n < n');
  rl_drop : forall a m k n, In (a, m, (k, n)) fr4 -> forall n', n' < length (recs_at (up_ic s) k) -> exists m', In (a, m', (k, n')) fr4;
  rl_own : forall a m y, In (a, m, y) fr4 -> ~ In a (own_answers s) }.
Lemma fr4_in a m k n : In (a, m, (k, n)) fr4 <-> m = 0 /\ n = 0 /\ In (a, k) (rel s).
Proof.
  unfold fr4. rewrite in_map_iff. split; [intros ((a' & k') & E & I); injection E as <- <- <- <-; auto|intros (-> & -> & I); exists (a, k); auto].
Qed.
Lemma one_len {T : Type} (z : option T) n : n < length (one z) <-> n = 0 /\ z <> None.
Proof. destruct z; cbn; split; [intros L; split; [lia|discriminate]|lia|lia|intros (_ & N); destruct (N eq_refl)]. Qed.
Theorem relays_ok nc nu : x_got x <= nc -> length (y_rd s) <= nu -> Relays nc nu.
Proof.
  intros Lc Lu. assert (Wi : forall i, nth_error (map wr_at (y_wr s)) i <> None <-> i < length (y_wr s)) by (intros i; rewrite nth_error_map; rewrite <- nth_error_Some; destruct (nth_error (y_wr s) i); cbn; split; congruence).
  assert (Ri : forall i, nth_error (map rd_at (y_rd s)) i <> None <-> i < length (y_rd s)) by (intros i; rewrite nth_error_map; rewrite <- nth_error_Some; destruct (nth_error (y_rd s) i); cbn; split; congruence).
  assert (One : forall a k k', In (a, k) (rel s) -> In (a, k') (rel s) -> k = k').
  { intros a k k' I I'. apply rel_relayed in I as (_ & w & r & Ew & F), I' as (_ & w' & r' & Ew' & F'). congruence. }
  split.
  - intros c i m k n I. apply fr4_in in I as (-> & -> & I). apply rel_relayed in I as (Ec & Rl). cbn [fst snd] in Ec, Rl. destruct (relay_ends code K e s R i k Rl) as (_ & _ & w & y & r & _ & _ & Ew & Ey & _).
    assert (Li : i < length (y_wr s)) by (apply nth_error_Some; congruence). assert (Lk : k < length (y_rd s)) by (apply nth_error_Some; congruence).
    pose proof (wt_le _ (writes code K e s eq_refl R)) as Le. rewrite (na_len _ (names code K e s R)) in Le. split; [exact Ec|]. split; [lia|]. split; [lia|].
    rewrite cl_ig_at, up_ic_at, inst_made, recs_taken. split; apply one_len; (split; [reflexivity|]); [apply Wi; exact Li|apply Ri; exact Lk].
  - intros i m L. rewrite cl_ig_at, inst_made in L. apply one_len in L as (-> & N). apply Wi in N. destruct (nth_error (y_wr s) i) as [w|] eqn:Ew; [|apply nth_error_None in Ew; lia].
    destruct (wr_from w) as [[k r]|] eqn:F; [left; exists (k, 0); apply fr4_in; split; [reflexivity|]; split; [reflexivity|]; apply rel_relayed; split; [reflexivity|exists w, r; auto]|right; apply own_not_relayed; split; [reflexivity|exists w; auto]].
  - intros a m k n I. apply fr4_in in I as (_ & _ & I). exact (rel_forwarded _ _ I).
  - intros a m [k n] [k' n'] I I'. apply fr4_in in I as (_ & -> & I), I' as (_ & -> & I'). rewrite (One _ _ _ I I'). reflexivity.
  - intros a m m' [k n] I I'. apply fr4_in in I as (-> & _), I' as (-> & _). reflexivity.
  - intros a m m' k n k' n' I I' L. apply fr4_in in I as (-> & _), I' as (-> & _). lia.
  - intros a m k n I n' L. apply fr4_in in I as (-> & -> & I). rewrite up_ic_at, recs_taken in L. apply one_len in L as (-> & _). exists 0. apply fr4_in. auto.
  - intros a m [k n] I O. apply fr4_in in I as (_ & _ & I). apply rel_relayed in I as (_ & w & r & Ew & F). apply own_not_relayed in O as (_ & w' & Ew' & F'). congruence.
Qed.
End RUN.

(** ** Writes and forwarding record, cut apart, in R-IV (IV584)

    [HapReqHop3.cuts] says that [RHop3] does not notice a record that is
    ahead of the writes.  R-IV asks that each entry refers to a request that
    was written; so there it is ill-formed. *)
Section CUT.
Variables (K : Type) (e : HapSafe.exec K) (x : xst).
Hypothesis R : Bound K e x.
Variables (j j' : nat).
Hypotheses (Lj : j <= length (HapBack.b_log (x_back x))) (Lj' : j' <= length (HapBack.b_log (x_back x))).
Local Abbreviation written := (firstn j (up_w K e x)).
Local Abbreviation noted := (firstn j' (fwds 0 x)).
Lemma written_len : length written = j.
Proof. rewrite length_firstn, (up_len K e x R). lia. Qed.
Lemma noted_in a k : In (a, k) noted <-> k < j' /\ fst a = 0 /\ nth_error (x_who x) k = Some (snd a).
Proof. destruct a as [c n]. unfold fwds. rewrite entries_firstn, entries_in, nth_error_firstn. cbn [fst snd]. destruct (Nat.ltb_spec k j'); [tauto|]. split; [intros (_ & E); discriminate E|lia]. Qed.
Lemma who_at k : k < length (HapBack.b_log (x_back x)) -> exists n, nth_error (x_who x) k = Some n.
Proof. intros L. rewrite <- (Forall2_length (proj2 R)) in L. destruct (nth_error (x_who x) k) as [n|] eqn:E; [exists n; reflexivity|]. apply nth_error_None in E. lia. Qed.
(** Every entry refers to something written: the record is not ahead. *)
Theorem cut_refs : (forall a k, In (a, k) noted -> k < length written) <-> j' <= j.
Proof.
  rewrite written_len. split.
  - intros Q. destruct (Nat.le_gt_cases j' j) as [L|L]; [exact L|exfalso]. destruct (who_at j ltac:(lia)) as (n & E). assert (I : In ((0, n), j) noted) by (apply noted_in; auto). pose proof (Q _ _ I). lia.
  - intros L a k I. apply noted_in in I. lia.
Qed.
(** Every message written has an entry: it is not behind. *)
Theorem cut_covers : (forall k, k < length written -> exists a, In (a, k) noted) <-> j <= j'.
Proof.
  rewrite written_len. split.
  - intros Q. destruct (Nat.le_gt_cases j j') as [L|L]; [exact L|exfalso]. destruct (Q j' L) as (a & I). apply noted_in in I. lia.
  - intros L k Lk. destruct (who_at k ltac:(lia)) as (n & E). exists (0, n). apply noted_in. cbn. split; [lia|auto].
Qed.
(** Both: the two are cut at one place, as [HapFwdC.cut_together] has it for
    [RHop2]. *)
Theorem cut_same : (forall a k, In (a, k) noted -> k < length written) /\ (forall k, k < length written -> exists a, In (a, k) noted) <-> j = j'.
Proof. rewrite cut_refs, cut_covers. lia. Qed.
End CUT.

(** ** Requests and responses together (IV586) *)
Lemma got_bound K e x : xrun K e x -> x_got x <= length (ends K e).
Proof.
  induction 1 as [|x x' _ IH S]; [cbn; lia|]. destruct S; cbn [x_got] in *; try exact IH.
  - destruct H0 as (w & c & E & _). assert (x_got s < length (ends K e)) by (apply nth_error_Some; congruence). lia.
  - assert (x_got s < length (ends K e)) by (apply nth_error_Some; congruence). lia.
Qed.
Lemma aligned_seq {V : Type} (l : list ((nat * nat) * V)) w : (forall i sp v, nth_error l i = Some (sp, v) -> exists v0, nth_error w i = Some (sp, v0)) -> Seq (map (@fst (nat * nat) V) w) -> Seq (map (@fst (nat * nat) V) l).
Proof.
  intros A (E & N). assert (Q : forall i, i < length (map (@fst (nat * nat) V) l) -> nth i (map (@fst (nat * nat) V) l) (0, 0) = nth i (map (@fst (nat * nat) V) w) (0, 0) /\ i < length (map (@fst (nat * nat) V) w)).
  { intros i L. rewrite length_map in L. destruct (nth_error l i) as [[sp v]|] eqn:Ei; [|apply nth_error_None in Ei; lia]. destruct (A i sp v Ei) as (v0 & Ew).
    rewrite (nth_error_nth _ _ (0, 0) (map_nth_error (@fst (nat * nat) V) _ _ Ei)), (nth_error_nth _ _ (0, 0) (map_nth_error (@fst (nat * nat) V) _ _ Ew)). split; [reflexivity|]. rewrite length_map. apply nth_error_Some. congruence. }
  split; [intros i j L Lj; rewrite (proj1 (Q i ltac:(lia))), (proj1 (Q j Lj)); exact (E i j L (proj2 (Q j Lj)))|intros j L; rewrite (proj1 (Q j L)); exact (N j (proj2 (Q j L)))].
Qed.

Section Hops.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (us : list bytes) (B : HapOct.octs) (t : hops K).
Hypothesis H : Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t.
(** The run with the responses, over the same requests. *)
Variables (y : yst) (g : list (nat * bytes)).
Hypotheses (Ry : yrun code K (t_front K t) y) (Ey : y_x y = t_mid K t) (Sv : Served y g).
Variables (j : nat) (vs ds : list request) (o : @iobs request) (e2 : @hop2 request) (c : nat).
Hypotheses (Se : Sees K qs us t j vs ds o e2) (L2 : 2 <= j) (Lj : j <= length (HapBack.b_log (x_back (t_mid K t)))).
(** The records of the responses.  [sr_after] (IV-O397b): the server has
    not made more answers than it accepted requests; a bound on the counts,
    not an order of the events. *)
Record SeesResp : Prop := mkSeesResp {
  sr_wrote : ig o = cl_ig y;
  sr_took : ic o = cl_ic c y;
  sr_made : ig (up e2) = up_ig g;
  sr_read : ic (up e2) = up_ic y;
  sr_relay : fr e2 = rel y;
  sr_after : length g <= length (ir (up e2)) }.
Hypothesis Sr : SeesResp.

Lemma two_read : length (ir (up e2)) = 2.
Proof. rewrite (se_took _ _ _ _ _ _ _ _ _ Se). exact (ngx_ir_len K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds (se_holds _ _ _ _ _ _ _ _ _ Se)). Qed.
Lemma read_made : length (y_rd y) <= length g.
Proof. rewrite <- (length_map snd g). exact (so_len _ _ (read_places code K _ eq_refl y _ Ry (sd_arrives _ _ Sv))). Qed.
Lemma got_asked : x_got (y_x y) <= length qs.
Proof. pose proof (got_bound K _ _ (run_x code K _ y Ry)) as L. unfold ends in L. rewrite length_app, length_map in L. rewrite (ho_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H). cbn in L. lia. Qed.
Lemma all_len : length (client_all qs us vs) = length qs + length vs.
Proof.
  unfold client_all. rewrite length_combine, places_len, !length_app, length_map. rewrite (texts_of_len us vs (se_behind _ _ _ _ _ _ _ _ _ Se)). apply Nat.min_id.
Qed.
Lemma sent_len : length (firstn j (up_w K (t_front K t) (t_mid K t))) = j.
Proof.
  rewrite length_firstn. pose proof H as []. rewrite (up_len K (t_front K t) (t_mid K t) (run_bound K _ _ ho_run)). lia.
Qed.

Theorem answers : Answers e2.
Proof.
  destruct Sr as [G1 C1 G2 C2 F Af]. split; [|split].
  - intros [|c'] o' w N _; rewrite (se_one _ _ _ _ _ _ _ _ _ Se) in N; [injection N as <-; exact (cl_answers K _ y Ry o w c G1 C1)|destruct c'; discriminate N].
  - intros w _. exact (up_answers K _ y Ry g Sv (up e2) w G2 C2).
  - intros a k I. rewrite F in I. pose proof (rel_forwarded K _ y Ry a k I) as I'. rewrite Ey in I'. rewrite (se_fwd _ _ _ _ _ _ _ _ _ Se).
    destruct a as [c' i]. unfold fwds in *. rewrite entries_firstn. apply entries_in in I' as (-> & W). apply entries_in. split; [reflexivity|]. rewrite nth_error_firstn.
    apply (rel_relayed K _ y Ry) in I as (_ & Rl). destruct (relay_ends code K _ y Ry _ _ Rl) as (_ & _ & _ & z & _ & _ & _ & _ & Ez & _). assert (Lk : k < length (y_rd y)) by (apply nth_error_Some; congruence).
    pose proof read_made. rewrite two_read in Af. destruct (Nat.ltb_spec k j); [exact W|lia].
Qed.

Theorem known : Known2 e2.
Proof.
  pose proof (first_hop K Kok Kq C kf OK QOK IO HR cap Hcap) as _. pose proof H as []. destruct Sr as [G1 C1 G2 C2 F Af]. rewrite two_read in Af. pose proof read_made as Lr. pose proof Se as [E1 T Ew Er Eu Hd Et Ef].
  pose proof (client_all_seq qs us vs (texts_of_len _ _ T) ho_plain (texts_of_ne _ _ T)) as S1. pose proof (ups_seq K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H j) as S2.
  assert (Lw : length (y_wr y) <= length qs) by (pose proof (wt_le _ (writes code K _ y eq_refl Ry)) as L; rewrite (na_len _ (names code K _ y Ry)) in L; pose proof got_asked; lia).
  split.
  - intros [|c'] o' N; rewrite E1 in N; [|destruct c'; discriminate N]. injection N as <-. exists (client_all qs us vs). split; [exact Ew|]. split.
    + split; [intros w E; rewrite Ew in E; injection E as <-; exact S1|]. split.
      * rewrite Er. apply (aligned_seq _ (client_all qs us vs)); [|exact S1]. intros i sp v Ei.
        assert (Li : i < length qs) by (rewrite <- (hap_ir_len K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ us ho_plain ho_count ho_fit ho_start ho_last ho_exe ho_wrote); apply nth_error_Some; congruence).
        destruct (nth_error qs i) as [q|] eqn:Eq; [|apply nth_error_None in Eq; lia]. destruct (hap_reads K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ us ho_plain ho_count ho_fit ho_start ho_last ho_exe ho_wrote i q Eq) as (v' & N' & _).
        rewrite Ei in N'. injection N' as -> <-. exists q. exact (client_all_nth _ _ _ _ _ Eq).
      * split; [rewrite G1, (cl_ig_at K _ y Ry), fst_made; exact (written_seq K _ y Ry)|]. rewrite C1. unfold cl_ic. rewrite snd_taken. exact (seq_firstn _ _ (written_seq K _ y Ry)).
    + split.
      * intros sp k I. rewrite G1, (cl_ig_at K _ y Ry) in I. apply made_in in I. assert (k < length (map wr_at (y_wr y))) by (apply nth_error_Some; congruence). rewrite length_map in *. rewrite all_len. lia.
      * intros k sp I. rewrite C1 in I. apply taken_in in I. rewrite nth_error_firstn in I. destruct (k <? c); [|discriminate I]. assert (k < length (map wr_at (y_wr y))) by (apply nth_error_Some; congruence). rewrite length_map in *. rewrite all_len. lia.
  - exists (firstn j (up_w K (t_front K t) (t_mid K t))). split; [exact Eu|]. split.
    + split; [intros w E; rewrite Eu in E; injection E as <-; exact S2|]. split.
      * rewrite Et. apply (aligned_seq _ (firstn j (up_w K (t_front K t) (t_mid K t)))); [|exact S2]. intros i sp v Ei.
        destruct (ngx_read K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds i sp v Hd Ei) as (Li & -> & n & z & q & a & [_ _ _ Ev _] & _). exists a. rewrite nth_error_firstn. destruct (Nat.ltb_spec i j); [exact Ev|lia].
      * split; [|rewrite C2, (up_ic_at K _ y Ry), snd_taken; exact (taken_seq K _ y Ry)]. rewrite G2, (up_ig_at y g Sv), fst_made. rewrite <- (firstn_all2 (n := length (places (map snd g))) (places (map snd g)) (le_n _)). apply places_seq.
        apply (texts_some y g Sv). rewrite Ey. lia.
    + unfold Known. rewrite sent_len. split.
      * intros sp k I. rewrite G2, (up_ig_at y g Sv) in I. apply made_in in I. assert (k < length (places (map snd g))) by (apply nth_error_Some; congruence). rewrite places_len, length_map in *. lia.
      * intros k sp I. rewrite C2, (up_ic_at K _ y Ry) in I. apply taken_in in I. assert (k < length (map rd_at (y_rd y))) by (apply nth_error_Some; congruence). rewrite length_map in *. lia.
Qed.

(** *** The main result *)
Theorem history : HCC2 Held NgxHF.Corresponds HapForward.FwdCorr e2 <-> Fits (client_all qs us vs) (length qs) (ip o) /\ Fits (firstn j (up_w K (t_front K t) (t_mid K t))) 2 (ip (up e2)).
Proof.
  rewrite (hcc2_split _ _ _ e2 known), (request_history K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H j vs ds o e2 Se L2 Lj). pose proof answers. tauto.
Qed.
(** And R-IV's clauses for the relay, with the numbers of this observation. *)
Theorem relays : Relays y (length (client_all qs us vs)) j /\ forall a m k n, In (a, m, (k, n)) (fr4 y) -> In (a, k) (fq e2) /\ exists sp v, nth_error (ir (up e2)) k = Some (sp, v).
Proof.
  pose proof read_made as Lr. pose proof (sr_after Sr) as Af. pose proof two_read as Tw. rewrite Tw in Af. pose proof got_asked as Lg. assert (Rs : Relays y (length (client_all qs us vs)) j) by (apply (relays_ok K _ y Ry); [rewrite all_len; lia|lia]).
  split; [exact Rs|]. intros a m k n I. split.
  - apply answers. rewrite (sr_relay Sr). apply fr4_in in I. tauto.
  - destruct a as [c' i]. destruct (rl_ref _ _ _ Rs _ _ _ _ _ I) as (_ & _ & _ & _ & Ln). rewrite (up_ic_at K _ y Ry), recs_taken in Ln. apply one_len in Ln as (_ & Ln). rewrite nth_error_map in Ln.
    destruct (nth_error (y_rd y) k) eqn:E; [|destruct (Ln eq_refl)]. assert (k < length (y_rd y)) by (apply nth_error_Some; congruence).
    destruct (nth_error (ir (up e2)) k) as [[sp v]|] eqn:Ek; [eauto|]. apply nth_error_None in Ek. lia.
Qed.
End Hops.
