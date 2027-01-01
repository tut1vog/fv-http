(** * DELTA-O91 (file TcpWhen): an older execution in the new layer, with the
      moments at which its requests arrive

    [TcpLift.lift] says that an older execution that is [Calm] is one of
    [TcpWorld], and not when its octets arrive.  But an old execution is told by
    what an origin had read at a moment; in the new layer there is between what
    was written and what was read what has arrived, and that can be more than
    the one and less than the other.  So here it is asked for each timetable.

    - [Timetable]: for each moment and each connection to an origin, how many
      octets of the requests have arrived there: no fewer than were read, no
      more than were written, and never fewer than before.  [at_once]: all
      that was written is there; [as_read]: only what was read;
    - [lift_at]: for each timetable an execution of [TcpWorld] with the same
      states in the same order, in which the requests arrive by it ([Along]).
      What is known of an end in it is only this: nginx has found that the path
      of a connection failed, and has closed that connection;
    - [must_cut] (the cause): an attempt that ended because the end of its
      connection was found, while the origin of that connection has not ended
      its sending up to now, ended for the path: neither end had closed.  This
      is of every execution of [TcpWorld], not only of those made here;
    - [noted_at], [one_note], [again_cut], [done_plain]: what the notes say.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxOctets NgxOrigin NgxRefuse NgxChunk NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
From DMJoint Require PairRun ChunkRun.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TcpLine TcpWorld TcpFail TcpFacts TcpLift.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

(** An origin has read no less than before. *)
Lemma read_up cd a b : NB.body_step cd a b -> (D.read_to a <= D.read_to b)%Z.
Proof.
  intros S. apply NB.body_client in S. destruct S as [S|S|S|S|x y _ _ _ Lt _ ->|s v kp bg at0 tb nx out g w t ls E F _ -> ->].
  - exact (DMJoint.PairRun.read_grows _ _ _ S).
  - exact (DMJoint.ChunkRun.chunk_reads _ _ _ S).
  - destruct S as [_ _ _ G _ _ O]. unfold D.read_to. rewrite G, O. lia.
  - destruct S; unfold D.read_to; cbn [D.s_got D.s_octs]; rewrite ?length_app, ?NgxOctets.lost_app; cbn; lia.
  - unfold D.read_to. cbn [D.s_got D.s_octs]. rewrite NgxOctets.lost_app. cbn. lia.
  - unfold D.read_to. cbn. lia.
Qed.

Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation Lstep := (lstep rd cd1 cd2 hostv).
Local Abbreviation Lhist := (lhist rd cd1 cd2 hostv).
Local Abbreviation Hist_o := (phist_o rd cd1 cd2 hostv).
Local Abbreviation Star := (star Lstep).

(** ** When the requests arrive *)
Record Timetable (h : nat -> oworld) (M : nat) (a : nat -> nat -> nat) : Prop := mkTimetable {
  tt_read : forall n c, n <= M -> took (h n) (Up c) Back <= a n c;
  tt_made : forall n c, n <= M -> a n c <= wrote (h n) (Up c) Front;
  tt_up : forall n c, n < M -> a n c <= a (S n) c }.
Theorem at_once h M : Hist_o h M -> Timetable h M (fun n c => wrote (h n) (Up c) Front).
Proof.
  intros H. split; intros n c L; [exact (took_wrote _ _ _ _ _ _ n H L (Up c) Back)|lia|].
  exact (wrote_grows _ _ _ _ _ _ (Up c) Front (Hist.hi_step _ _ _ _ H n L)).
Qed.
Theorem as_read h M : Hist_o h M -> Timetable h M (fun n c => took (h n) (Up c) Back).
Proof.
  intros H. split; intros n c L; [lia|exact (took_wrote _ _ _ _ _ _ n H L (Up c) Back)|].
  cbn [took]. destruct (Hist.hi_step _ _ _ _ H n L) as [j e ev _ _ _ _|j p' _ _ _ _|d u o' _ S _]; cbn [o_or]; try lia.
  destruct (Nat.eq_dec c d) as [->|N]; [rewrite put_at; pose proof (read_up _ _ _ S); lia|rewrite put_off by exact N; lia].
Qed.
(** What a step reads of a request had been written before it. *)
Lemma read_before w w' c : Step w w' -> Lined w -> took w' (Up c) Back <= wrote w (Up c) Front.
Proof.
  intros S L. destruct (one_end_moves _ _ _ _ _ _ (Up c) S) as [Q|Q]; destruct (same_all _ _ _ _ Q) as (Q1 & Q2 & _).
  - rewrite <- Q1. exact (lined_step _ _ _ _ _ _ S L (Up c) Back).
  - rewrite Q2. exact (L (Up c) Back).
Qed.
(** More of the requests arrives, on each connection as much as is asked. *)
Lemma raise b K l : Clean l -> (forall c, told l (Up c) Front = None) -> (forall c, arrived l (Up c) Front <= b c <= wrote (l_w l) (Up c) Front) ->
  exists l', Star l l' /\ l_w l' = l_w l /\ Clean l' /\ (forall i s, told l' i s = told l i s) /\ l_saw l' = l_saw l /\ l_log l' = l_log l /\ forall c, arrived l' (Up c) Front = if c <? K then b c else arrived l (Up c) Front.
Proof.
  intros C T B. induction K as [|K (l1 & S1 & W1 & C1 & T1 & Sa1 & Lg1 & A1)]; [exists l; split; [apply star_refl|]; repeat (split; [solve [auto]|]); reflexivity|].
  assert (Ak : arrived l1 (Up K) Front = arrived l (Up K) Front) by (rewrite A1, Nat.ltb_irrefl; reflexivity). destruct (B K) as (B1 & B2).
  assert (Ot : forall c, c <> K -> (c <? S K) = (c <? K)) by (intros c N; destruct (Nat.ltb_spec c (S K)), (Nat.ltb_spec c K); lia || reflexivity).
  assert (At : (K <? S K) = true) by (apply Nat.ltb_lt; lia).
  destruct (Nat.eq_dec (arrived l1 (Up K) Front) (b K)) as [E|N].
  - exists l1. do 6 (split; [assumption|]). intros c. destruct (Nat.eq_dec c K) as [->|Nc]; [now rewrite At|now rewrite Ot, A1 by exact Nc].
  - pose proof (LsLine rd cd1 cd2 hostv l1 (Up K) Front _ (TvOctets l1 (Up K) Front (b K) ltac:(rewrite T1; apply T) ltac:(lia) ltac:(rewrite W1; exact B2))) as S.
    eexists. split; [exact (star_app _ _ _ _ S1 (star_one _ _ _ S))|]. cbn [l_w l_saw l_log]. split; [exact W1|].
    assert (Q : forall j t, told (LW (l_w l1) (set_dir (Up K) Front (Dir (b K) (d_rst (l_dir l1 (Up K) Front)) None) (l_dir l1)) (l_cut l1) (l_sent l1) (l_saw l1) (l_log l1)) j t = told l1 j t).
    { intros j t. unfold told. cbn [l_dir]. destruct (set_dec (Up K) Front j t) as [[= -> ->]|No]; [rewrite set_at; symmetry; exact (eq_trans (T1 _ _) (T K))|now rewrite set_off by exact No]. }
    split; [|split; [intros i s; rewrite Q; apply T1|do 2 (split; [assumption|])]].
    + split; cbn [l_w l_sent]; [exact (fit_step _ _ _ _ _ _ S (cl_fit _ C1))|intros j t; rewrite Q; apply (cl_told _ C1)|exact (cl_sent _ C1)].
    + intros c. unfold arrived at 1. cbn [l_dir]. destruct (Nat.eq_dec c K) as [->|Nc]; [now rewrite set_at, At|]. rewrite set_off by congruence. rewrite Ot by exact Nc. exact (A1 c).
Qed.
Lemma raise_all b l : Clean l -> (forall c, told l (Up c) Front = None) -> (forall c, arrived l (Up c) Front <= b c <= wrote (l_w l) (Up c) Front) ->
  exists l', Star l l' /\ l_w l' = l_w l /\ Clean l' /\ (forall i s, told l' i s = told l i s) /\ l_saw l' = l_saw l /\ l_log l' = l_log l /\ forall c, arrived l' (Up c) Front = b c.
Proof.
  intros C T B. destruct (raise b (len (m_cs (o_px (l_w l)))) l C T B) as (l' & S & W & C' & T' & Sa & Lg & A). exists l'. do 6 (split; [assumption|]). intros c. rewrite A.
  destruct (Nat.ltb_spec c (len (m_cs (o_px (l_w l))))) as [L|L]; [reflexivity|]. specialize (B c). cbn [wrote] in B. unfold con_o in B. rewrite (proj2 (nth_error_None _ _) L) in B. lia.
Qed.

(** ** The same execution, by a timetable *)
Record Along (h : nat -> oworld) (M : nat) (a : nat -> nat -> nat) (g : nat -> lworld) (N : nat) (f : nat -> nat) : Prop := mkAlong {
  al_end : f M = N;
  al_order : forall i j, i <= j -> j <= M -> f i <= f j;
  al_same : forall n, n <= M -> l_w (g (f n)) = h n;
  al_when : forall n c, n <= M -> arrived (g (f n)) (Up c) Front = a n c;
  (* nginx has found no client gone; and of the ends only failed paths are known, to nginx, which has closed there *)
  al_saw : forall n k, n <= M -> l_saw (g (f n)) k = false;
  al_told : forall n i s, n <= M -> told (g (f n)) i s <> None -> told (g (f n)) i s = Some Cut /\ exists c, i = Up c /\ s = Back /\ quit (h n) (Up c) Front = true;
  (* no call to write was made for an attempt of which no octet was written *)
  al_sent : forall n k x, n <= M -> tx_of (h n) k = Some x -> X.tx_on (Some x) <> None -> X.t_put x = 0 -> l_sent (g (f n)) k = false }.
Theorem lift_at h M a : Hist_o h M -> Calm (h M) -> Timetable h M a -> exists g N f, Lhist g N /\ Along h M a g N f.
Proof.
  intros H C [A1 A2 A3]. pose proof (calm_back _ _ _ _ _ _ H C) as Ca. set (l0 := LW (h 0) (fun _ _ => Dir 0 false None) (fun _ => false) (fun _ => false) (fun _ => false) []).
  assert (I0 : lstart l0) by (split; auto; exact (Hist.hi_start _ _ _ _ H)).
  set (R := fun n l => l_w l = h n /\ Clean l /\ (forall k, l_saw l k = false) /\ (forall i s, told l i s <> Some Fin) /\ forall c, arrived l (Up c) Front = a n c).
  assert (Tn : forall n l, R n l -> forall c, told l (Up c) Front = None).
  { intros n l (_ & Cl & _ & Nf & _) c. destruct (told_case l (Up c) Front) as [T|T]; [exact T|]. destruct (cl_told _ Cl _ _ T) as [Tf|(d & _ & Q & _)]; [destruct (Nf _ _ Tf)|discriminate Q]. }
  destruct (follow Lstep R (fun n => n) M l0) as (g & N & f & G0 & G & Fm & Mo & A).
  - split; [reflexivity|]. split; [split; [exact (fit_start _ I0)|intros i s T; contradiction T; reflexivity|discriminate]|]. split; [reflexivity|]. split; [discriminate|]. intros c. change (arrived l0 (Up c) Front) with 0.
    pose proof (A2 0 c ltac:(lia)) as Z. destruct (Hist.hi_start _ _ _ _ H) as [_ Q _]. cbn [wrote] in Z. unfold con_o in Z. rewrite Q in Z. cbn in Z. destruct c; cbn in Z; lia.
  - intros n l L Rn. pose proof (Tn _ _ Rn) as Tl. destruct Rn as (E & Cl & Sa & Nf & Ar). pose proof (Hist.hi_step _ _ _ _ H n L) as S. pose proof (took_wrote _ _ _ _ _ _ n H ltac:(lia)) as Ld.
    (* what has come before the step *)
    set (b := fun c => Nat.min (a (Datatypes.S n) c) (wrote (h n) (Up c) Front)).
    destruct (raise_all b l Cl Tl) as (l1 & S1 & W1 & C1 & T1 & Sa1 & _ & Ar1).
    { intros c. rewrite Ar, E. unfold b. pose proof (A3 n c L). pose proof (A2 n c ltac:(lia)). lia. }
    rewrite E in W1. destruct (lift_step rd cd1 cd2 hostv l1 (h (Datatypes.S n)) C1) as (l2 & S2 & W2 & C2 & Sa2 & T2 & Ar2 & _); rewrite ?W1.
    + exact Ld.
    + exact (pool_run _ _ _ _ _ _ n H ltac:(lia)).
    + exact (Ca n ltac:(lia)).
    + exact (Ca (Datatypes.S n) ltac:(lia)).
    + exact S.
    + intros k Sk. rewrite Sa1, Sa in Sk. discriminate Sk.
    + assert (Nf2 : forall i s, told l2 i s <> Some Fin) by (intros i s; destruct (T2 i s) as [->|(-> & _)]; [rewrite T1; apply Nf|discriminate]).
      assert (Tl2 : forall c, told l2 (Up c) Front = None).
      { intros c. destruct (T2 (Up c) Front) as [->|(_ & d & _ & Q & _)]; [rewrite T1; apply Tl|discriminate Q]. }
      destruct (raise_all (a (Datatypes.S n)) l2 C2 Tl2) as (l3 & S3 & W3 & C3 & T3 & Sa3 & _ & Ar3).
      { intros c. rewrite W2. split; [|exact (A2 _ c L)]. rewrite Ar2, Ar1; unfold b; [lia|]. rewrite Ar1. unfold b. pose proof (A1 _ c L). pose proof (read_before _ _ c S Ld). lia. }
      exists l3. split; [exact (star_app _ _ _ _ S1 (star_app _ _ _ _ S2 S3))|]. split; [congruence|]. split; [exact C3|]. split; [intros k; now rewrite Sa3, Sa2, Sa1|]. split; [intros i s; rewrite T3; apply Nf2|exact Ar3].
  - exists g, N, f. split; [split; [rewrite G0; exact I0|exact G]|]. split.
    + exact Fm.
    + exact Mo.
    + intros n L. apply (A n L).
    + intros n c L. apply (A n L).
    + intros n k L. apply (A n L).
    + intros n i s L T. destruct (A n L) as (E & Cl & _ & Nf & _). destruct (cl_told _ Cl _ _ T) as [Q|(c & -> & -> & Q & Tc)]; [destruct (Nf _ _ Q)|]. split; [exact Tc|]. exists c. rewrite E in Q. auto.
    + intros n k x L E T Z. destruct (A n L) as (W & Cl & _). destruct (l_sent (g (f n)) k) eqn:Se; [|reflexivity]. rewrite <- W in E. pose proof (cl_sent _ Cl k x E T Se). lia.
Qed.

(** ** What the cause must have been *)
Section CAUSE.
Variables (g : nat -> lworld) (N : nat).
Hypothesis G : Lhist g N.
Lemma quit_later i s n m : n <= m -> m <= N -> quit (l_w (g n)) i s = true -> quit (l_w (g m)) i s = true.
Proof.
  intros L. induction L as [|m L IH]; intros Lm Q; [exact Q|]. specialize (IH ltac:(lia) Q). destruct (line_silent _ _ _ _ _ _ (Hist.hi_step _ _ _ _ G m Lm)) as [->|(_ & _ & _ & S)]; [exact IH|exact (quit_stays _ _ _ _ _ _ _ _ S IH)].
Qed.
Theorem must_cut n c j k m f z : n <= N -> In (NtEnd c j k m f (Some (Stopped z))) (l_log (g n)) -> quit (l_w (g n)) (Up c) Back = false -> z = Cut.
Proof.
  intros L I Q. destruct (log_true _ _ _ _ _ _ _ _ G L I) as (i & Li & x & _ & _ & _ & _ & _ & W). pose proof (fit_all _ _ _ _ _ _ i G ltac:(lia)) as F.
  assert (Fo : Found (g i) k c x (Stopped z)) by (inversion W; subst; assumption).
  assert (No : quit (l_w (g i)) (Up c) Back = true -> False) by (intros Y; pose proof (quit_later _ _ i n ltac:(lia) L Y); congruence).
  destruct z; [destruct Fo as (T & _); destruct No; exact (proj1 (fi_fin _ F _ _ T))|destruct No; apply away_quit; exact (fi_abort _ F _ _ (fi_rst _ F _ _ Fo))|reflexivity].
Qed.
(** An attempt that is not running has its note. *)
Theorem noted_at n c j k m : n <= N -> Tried (o_px (l_w (g n))) c j k m -> ~ Live (o_px (l_w (g n))) c j k -> exists f q, In (NtEnd c j k m f q) (l_log (g n)).
Proof.
  intros L T Nl. destruct (log_book _ _ _ _ _ _ n G L) as (Lo & Tr & R & I). destruct (one_end _ _ _ _ _ R _ _ _ _ T) as [(Lv & _)|(_ & f & J & _)]; [contradiction|]. apply I in J as (q & J). eauto.
Qed.
Theorem one_note n m0 c j k m k' m' f q f' q' : n <= m0 -> m0 <= N -> In (NtEnd c j k m f q) (l_log (g n)) -> In (NtEnd c j k' m' f' q') (l_log (g m0)) -> f = f'.
Proof.
  intros L Lm I J. destruct (lt_log _ _ (later_all _ _ _ _ _ _ _ _ G L Lm)) as (z & Z). assert (I' : In (NtEnd c j k m f q) (l_log (g m0))) by (rewrite Z; apply in_or_app; auto).
  destruct (log_book _ _ _ _ _ _ m0 G Lm) as (Lo & Tr & R & B). exact (bk_one _ _ _ (book_all _ _ _ _ _ R) _ _ _ _ _ _ _ _ (proj2 (B _ _ _ _ _) (ex_intro _ q I')) (proj2 (B _ _ _ _ _) (ex_intro _ q' J))).
Qed.
Theorem again_cut n c j k m q : n <= N -> In (NtEnd c j k m FAgain q) (l_log (g n)) -> quit (l_w (g n)) (Up c) Back = false -> q = Some (Stopped Cut).
Proof. intros L I Q. destruct (again_note _ _ _ _ _ _ _ G L _ _ _ _ _ I) as (i & x & z & b & _ & _ & -> & _). now rewrite (must_cut _ _ _ _ _ _ _ L I Q). Qed.
Theorem done_plain n c j k m q : n <= N -> In (NtEnd c j k m FDone q) (l_log (g n)) -> quit (l_w (g n)) (Up c) Back = false -> q = None.
Proof.
  intros L I Q. destruct q as [q|]; [exfalso|reflexivity]. destruct (log_true _ _ _ _ _ _ _ _ G L I) as (i & _ & x & _ & _ & _ & _ & _ & W). inversion W; subst. discriminate (must_cut _ _ _ _ _ _ _ L I Q).
Qed.
End CAUSE.
End WORLD.
