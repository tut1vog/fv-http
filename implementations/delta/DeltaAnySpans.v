(** * IV1030 (file DeltaAnySpans): where the requests lie that HAProxy has
      read, whatever the client wrote

    [HapTaken.taken] are the places of the requests that HAProxy read to
    their ends, by its own counts of what it received and what is left in
    its buffer.  [HapTaken.taken_at] finds them at the places of the client's
    requests, when the client writes well-formed ones.  Here the client
    writes any octets:
    - [spans_run]: the places lie one behind the other, from the first octet
      on, and none is empty; there is one for each request that was read;
    - [spans_step]: a step of HAProxy leaves them, or adds one.

    So "the request number [i] of this client connection, as HAProxy read
    it" is a name that stays.  Nothing is said of what the client meant.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes.
From HapFV Require Import HapOct HapState HapObs HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HapNext HapHtx.
From IVLife Require Import HapLife HapReuse LifeHS HapMany HapSafe HapPtr HapInterim HapFeed HapFeedOut HapFeedSrc HapTaken.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Fixpoint Contig (a : nat) (l : list (nat * nat)) (z : nat) : Prop := match l with [] => a = z | (b, c) :: l => b = a /\ a < c /\ Contig c l z end.
Lemma contig_app l : forall a l' z, Contig a (l ++ l') z <-> exists m, Contig a l m /\ Contig m l' z.
Proof.
  induction l as [|(b, c) l IH]; intros a l' z; cbn [app Contig]; [split; [eauto|intros (m & -> & H); exact H]|]. rewrite IH. split; [intros (-> & L & m & H1 & H2); eauto 8|intros (m & (-> & L & H1) & H2); eauto 8].
Qed.

Section SPANS.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (IO : InitOk K C kf).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Local Abbreviation Run := (DRun K Q (no_undo K) cap).
Local Abbreviation Step := (DStep K Q (no_undo K) cap).
(** What is left of the octets when the request is at its end. *)
Lemma done_step x v y : Step x v y -> d_st K (snd x) = MDone -> d_st K (snd y) = MDone /\ length (left K y) = length (left K x) + length (dev_recv K v).
Proof.
  intros S Dn. unfold left. destruct S; cbn [fst snd] in *; try congruence; try (exfalso; unfold inbody in *; destruct H as [H|[H|H]]; congruence); cbn [offs dev_recv set_buf set_eos set_stat d_st d_buf skipn length]; try (split; [exact Dn|]; rewrite ?length_app; lia).
  rewrite Dn. cbn [set_sc set_buf d_st d_buf skipn]. split; [exact Dn|lia].
Qed.
Lemma err_state CC q h q' : HapRun CC q h q' -> q_err q = None -> q_err q' <> None -> q_state q' <> MDone.
Proof. intros R E0 E1. destruct R as [q|q h q1 e q2 R S]; [congruence|]. destruct S; cbn in *; try congruence. Qed.
Lemma done_left B tr y : Run B tr y -> d_st K (snd y) = MDone -> length (left K y) < length (B ++ d_recvd K tr).
Proof.
  induction 1 as [L|tr x e y R IH St]; [discriminate|]. intros Dn.
  assert (G : d_stat K (snd y) = DGo \/ d_stat K (snd y) = DBlk \/ d_st K (snd x) = MDone).
  { pose proof (loc_run K Q (no_undo K) cap _ _ _ R) as Lo. unfold LocOk in Lo.
    destruct St; cbn [fst snd set_buf set_eos set_stat set_body set_tlr set_req set_hdr set_sc d_stat d_st] in *; auto; try tauto; try congruence.
    - match goal with B : BodyCall _ _ _ _ _ _ _ _ |- _ => destruct B as (q' & _ & _ & _ & (d & Ew & _) & _) end. rewrite Ew. cbn [set_body d_stat]. auto.
    - exfalso. match goal with B : BodyCall _ _ _ _ _ _ _ _ |- _ => destruct B as (q' & (Rb & _) & _ & _ & (d & Ew & _) & Er) end. rewrite Ew in Dn. cbn [set_body d_st] in Dn. refine (err_state _ _ _ _ Rb eq_refl _ Dn). congruence.
    - exfalso. match goal with B : BodyCall _ _ _ _ _ _ _ _ |- _ => destruct B as (q' & (Rb & _) & _ & _ & (d & Ew & _) & Er) end. rewrite Ew in Dn. cbn [set_body d_st] in Dn. destruct Er as (_ & _ & _ & _ & Er & _). congruence.
    - destruct (d_st K w); cbn [set_buf set_sc d_stat]; tauto. }
  destruct (d_st K (snd x)) eqn:Sx.
  6: { destruct (done_step _ _ _ St Sx) as (_ & L). specialize (IH eq_refl). unfold d_recvd in *. rewrite flat_map_app, app_assoc, length_app. cbn [flat_map]. rewrite app_nil_r. lia. }
  all: destruct y as [o w]; cbn [snd] in *; assert (G' : d_stat K w = DGo \/ d_stat K w = DBlk) by (destruct G as [G|[G|G]]; [auto|auto|congruence]);
    destruct (owned K Kok Q (no_undo K) cap (quiet_ok K Kok Kq C OK) ltac:(discriminate) _ _ _ _ (DRunS K Q (no_undo K) cap _ _ _ _ _ R St) G') as (y & m & Ly & _ & _ & X); rewrite Dn in X; destruct X as (k0 & h0 & evs & q & _ & _ & -> & Ne & _); rewrite <- Ly, length_app; unfold left; cbn [fst snd]; destruct (h_used evs); [congruence|cbn [length]; lia].
Qed.

(** ** The places lie one behind the other *)
Fixpoint got_from (n : nat) (g : list (item K)) : nat := match g with [] => n | i :: g => got_from (n + length (d_recvd K (i_steps K i)) + length (i_idle K i)) g end.
Lemma from_app g i : forall n x, taken_from K n x (g ++ [i]) = taken_from K n x g ++ [(start_from K n x g, got_from n g + length (d_recvd K (i_steps K i)) - length (d_buf K (i_end i)))] /\
  start_from K n x (g ++ [i]) = got_from n g + length (d_recvd K (i_steps K i)) + length (i_idle K i) - length (d_buf K (i_next K i)).
Proof.
  induction g as [|j g IH]; intros n x; cbn [app taken_from start_from got_from]; [split; reflexivity|]. destruct (IH (n + length (d_recvd K (i_steps K j)) + length (i_idle K j)) (i_next K j)) as (E1 & E2). rewrite E1, E2. split; reflexivity.
Qed.
Lemma from_len g : forall n x, length (taken_from K n x g) = length g.
Proof. induction g as [|i g IH]; intros n x; cbn [taken_from length]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma got_from_all g tr : forall n, got_from n g + length (d_recvd K tr) = n + length (later_got K g tr).
Proof.
  induction g as [|i g IH]; intros n; cbn [got_from]; [reflexivity|]. rewrite IH, got_kept, !length_app. lia.
Qed.
Lemma from_contig M x g tr y : Log K Q (no_undo K) kf cap M cap x g tr y -> forall e B n, x = begin K Q e B -> length B <= cap -> length B <= n ->
  Contig (n - length B) (taken_from K n x g) (start_from K n x g) /\
  exists e1 B1 tr1, Run B1 tr1 y /\ d_recvd K tr1 = d_recvd K tr /\ start_from K n x g + length B1 = got_from n g /\ (length B1 <= cap) /\ (exists x1, x1 = begin K Q e1 B1 /\ DStar K Q (no_undo K) cap (LOut, x1) tr y).
Proof.
  intros Lg. remember cap as cap' eqn:Ec in Lg at 2. revert Ec.
  induction Lg as [cap' x tr y S|cap' x tr w m c d e' c' w' g tr2 y S _ A N A' Lc _ IH]; intros -> e B n -> LB Ln; cbn [taken_from start_from got_from Contig i_steps i_idle i_end i_next]; rewrite begin_buf.
  - split; [reflexivity|]. destruct (begin_run K Q (no_undo K) _ _ _ _ _ LB S) as (tr' & R & Er). exists e, B, tr'. repeat split; [exact R|exact Er|lia|exact LB|]. eauto.
  - assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption). destruct (next_start K Q kf IO' cap c w d e' c' w' A N A') as (Dn & _ & _ & _ & Ew).
    destruct (begin_run K Q (no_undo K) _ _ _ _ _ LB S) as (tr' & R & Er). pose proof (done_left _ _ _ R Dn) as Dl. unfold left in Dl. cbn [fst snd offs skipn] in Dl. rewrite length_app, Er in Dl.
    destruct (IH eq_refl e' (d_buf K w ++ d) (n + length (d_recvd K tr) + length d) Ew Lc ltac:(rewrite length_app; lia)) as (I1 & I2).
    split; [|exact I2]. split; [reflexivity|]. split; [lia|]. rewrite length_app in I1. replace (n + length (d_recvd K tr) - length (d_buf K w)) with (n + length (d_recvd K tr) + length d - (length (d_buf K w) + length d)) by lia. exact I1.
Qed.

Section RUN.
Variables (B : octs).
Hypothesis LB : length B <= cap.
Local Abbreviation x0 := (begin K Q false B).
Lemma all_got s l : slog K Q kf cap x0 s l -> n_got K (s_f K s) = length (had K B s).
Proof. intros R. destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & _). unfold n_got, n_first, had. rewrite Ef, begin_buf, length_app. reflexivity. Qed.
Theorem spans_run s l : slog K Q kf cap x0 s l -> let f := s_f K s in
  length (taken K f) = done_count K f /\ here K f <= n_got K f /\ (is_done K f = true -> here K f < upto K f) /\ upto K f <= n_got K f + d_next K (cur K f) + here K f /\
  Contig 0 (taken K f) (if is_done K f then upto K f else here K f) /\ (is_done K f = true -> upto K f <= n_got K f).
Proof.
  intros R f. destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & X). fold f in Ef, X. unfold Exe in X. cbn [to_exec x_start x_kept x_steps x_end] in X. rewrite Ef in X.
  destruct (from_contig _ _ _ _ _ X false B (length B) eq_refl LB (le_n _)) as (C1 & e1 & B1 & tr1 & R1 & E1 & E2 & _). rewrite Nat.sub_diag in C1.
  assert (Hh : here K f + length B1 + length (d_recvd K (f_tr K f)) = n_got K f).
  { unfold here, n_got, n_first. rewrite Ef, begin_buf, E2. apply got_from_all. }
  assert (Dn : is_done K f = true -> here K f < upto K f /\ upto K f <= n_got K f).
  { unfold is_done, upto. intros I. destruct (d_st K (cur K f)) eqn:Sd; try discriminate I. pose proof (done_left _ _ _ R1 Sd) as L. rewrite length_app, E1 in L. lia. }
  split; [unfold taken, done_count, nreq; rewrite length_app, from_len; destruct (is_done K f); reflexivity|]. split; [lia|]. split; [intros I; apply Dn, I|]. split; [unfold upto; destruct (d_st K (cur K f)); lia|].
  split; [|intros I; apply Dn, I]. unfold taken. apply contig_app. exists (here K f). split; [unfold here, n_first; rewrite Ef, begin_buf; exact C1|].
  destruct (is_done K f); cbn [Contig]; [|reflexivity]. split; [reflexivity|]. split; [apply Dn; reflexivity|reflexivity].
Qed.
Lemma spans_same f v y : Step (f_at K f) v y -> exists t, taken K (move K f v y) = taken K f ++ t.
Proof.
  intros S. unfold taken. change (taken_from K (n_first K (move K f v y)) (f_from K (move K f v y)) (f_kept K (move K f v y))) with (taken_from K (n_first K f) (f_from K f) (f_kept K f)).
  destruct (is_done K f) eqn:I; [|rewrite app_nil_r; eauto]. exists []. rewrite app_nil_r. f_equal. unfold is_done in *. destruct (d_st K (cur K f)) eqn:Sd; try discriminate I.
  destruct (done_step _ _ _ S Sd) as (Sd' & L). cbn [move cur f_at] in *. unfold cur at 1. cbn [move f_at]. rewrite Sd'. change (here K (move K f v y)) with (here K f). do 2 f_equal. unfold upto. unfold cur at 1. cbn [move f_at]. rewrite Sd', Sd.
  unfold n_got, n_first. cbn [move f_from f_kept f_tr f_at]. rewrite L. unfold later_got. rewrite !length_app. unfold d_recvd. rewrite flat_map_app, length_app. cbn [flat_map]. rewrite app_nil_r. lia.
Qed.
Theorem spans_step s l s' l' : slog K Q kf cap x0 s l -> sstep K Q kf cap s l s' l' -> exists t, taken K (s_f K s') = taken K (s_f K s) ++ t.
Proof.
  intros R S. destruct S; cbn [s_f] in *; try (exists []; rewrite app_nil_r; reflexivity); try (eapply spans_same; eassumption).
  assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption). match goal with A : At _ _ c _, N : Next _ _ _ _ _, A' : At _ _ c' _ |- _ => destruct (next_start K Q kf IO' cap c _ d e c' w' A N A') as (Dn & _ & _ & _ & Ew) end.
  exists []. rewrite app_nil_r. unfold taken. unfold n_first. cbn [f_from f_kept]. rewrite (proj1 (from_app _ _ _ _)). cbn [i_steps i_end].
  replace (is_done K (Fr K (f_from K f) (f_kept K f ++ [Item K (f_tr K f) (cur K f) m d w']) w' [] (LOut, w'))) with false by (unfold is_done, cur; cbn [f_at snd]; rewrite Ew; destruct e; reflexivity).
  rewrite app_nil_r. unfold is_done. rewrite Dn. f_equal. unfold here, upto, n_got, n_first. rewrite Dn. rewrite <- got_from_all. unfold left, cur in *. match goal with E : fst (f_at _ _) = LOut |- _ => rewrite E end. reflexivity.
Qed.
End RUN.
End SPANS.
