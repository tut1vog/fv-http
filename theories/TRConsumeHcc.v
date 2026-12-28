(** * SD-TR and SD-II: [Intact] on HCC-X's observation of a hop

    [UConsume.HIntact] speaks of the spans of an HTTP/1.1 observation,
    [TRConsume.Intact] of what an origin has counted in.

    - [Seen s c o]: [o] shows the requests written on connection [c], and of
      each request begun on it where it begins and how far it is counted in
      now, finished or not ([br] and [bp] together).  [shown_of] is such an
      observation, so there always is one.
    - [intact_seen]: with one for every connection, the two conditions are
      the same, part by part ([starts_seen], [within_seen]).
    - [rt_intact]: on RT's executions the condition always holds.  RT's
      origin takes a request whole or not at all.
    - [brc_no_seal]: [brc] does not say that the reader will take no more.
      In RT's observation it says that the record of what was taken so far
      is whole, and it is true at every moment ([brc_always]), also when a
      request is left that the origin takes a step later.
    - [stop_seals]: that the origin has closed its connection
      ([rt_sealed]) does say so: whatever is done afterwards, it takes
      nothing, received before or not.  [sealed_runs]: the two cases. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import XOne XOneH1B RTSys RTObs RTGen RTHops HFServerConn HFClientConn RTAbort RTAbortObs RTAbortEx RTSettled RTOver RTOverEx TRMach TRRun TRSettle TRSource TREarly TRGround TRConsume UConsume.
From FvHttp Require RTEx RTRightEx XOneH1Ex TREx.
Import ListNotations.
Local Abbreviation len := List.length.
Local Abbreviation eps s c := (p_eps (st_pipe s c)).

(** ** What of an execution the observation has to show *)
Record Seen (s : state) (c : nat) (o : hobs) : Prop := {
  se_sent : forall a b, (exists y, In y (bw (hq o)) /\ bsp y = (a, b)) <-> exists i, In (Sent i c a b) (st_log s);
  se_taken : forall a b, (exists x, In x (taken (hq o)) /\ bsp x = (a, b)) <-> exists j m, nth_error (eps s c) j = Some (a, m) /\ b = a + m }.
Section One.
Variables (s : state) (c : nat) (o : hobs).
Hypothesis S : Seen s c o.
Lemma starts_one : HStarts o <-> forall j a m, nth_error (eps s c) j = Some (a, m) -> exists i b, In (Sent i c a b) (st_log s).
Proof.
  split.
  - intros H j a m E. destruct (proj2 (se_taken _ _ _ S a (a + m))) as (x & I & Ex); [eauto|]. destruct (H _ I) as (y & J & Ey). destruct (bsp y) as [a' b] eqn:B. rewrite Ex in Ey. cbn in Ey. subst a'.
    destruct (proj1 (se_sent _ _ _ S a b)) as (i & Q); [eauto|]. eauto.
  - intros H x I. destruct (bsp x) as [a b] eqn:B. destruct (proj1 (se_taken _ _ _ S a b)) as (j & m & E & _); [eauto|]. destruct (H _ _ _ E) as (i & b' & Q). destruct (proj2 (se_sent _ _ _ S a b')) as (y & J & Ey); [eauto|]. exists y. split; [exact J|]. now rewrite Ey.
Qed.
Lemma within_one : HWithin o <-> forall j a m i a' b, nth_error (eps s c) j = Some (a, m) -> In (Sent i c a' b) (st_log s) -> a' <= a < b -> a + m <= b.
Proof.
  split.
  - intros H j a m i a' b E Q L. destruct (proj2 (se_taken _ _ _ S a (a + m))) as (x & I & Ex); [eauto|]. destruct (proj2 (se_sent _ _ _ S a' b)) as (y & J & Ey); [eauto|]. specialize (H _ _ I J). rewrite Ex, Ey in H. exact (H L).
  - intros H x y I J L. destruct (bsp x) as [a b] eqn:B, (bsp y) as [a' b'] eqn:B'. destruct (proj1 (se_taken _ _ _ S a b)) as (j & m & E & ->); [eauto|]. destruct (proj1 (se_sent _ _ _ S a' b')) as (i & Q); [eauto|]. exact (H _ _ _ _ _ _ E Q L).
Qed.
End One.
Section All.
Variables (s : state) (o : nat -> hobs).
Hypothesis S : forall c, Seen s c (o c).
Theorem starts_seen : Starts s <-> forall c, HStarts (o c).
Proof. split; [intros H c; apply (starts_one _ _ _ (S c)); exact (H c)|intros H c; exact (proj1 (starts_one _ _ _ (S c)) (H c))]. Qed.
Theorem within_seen : Within s <-> forall c, HWithin (o c).
Proof. split; [intros H c; apply (within_one _ _ _ (S c)); exact (H c)|intros H c; exact (proj1 (within_one _ _ _ (S c)) (H c))]. Qed.
Theorem intact_seen h : Run h s -> (Intact s <-> forall c, HIntact (o c)).
Proof. intros R. rewrite (intact_two _ _ R), starts_seen, within_seen. unfold HIntact. split; [intros [A B] c; auto|intros H; split; intros c; apply H]. Qed.
End All.

(** There is such an observation of every execution. *)
Definition msg_at (s : span) : span * option nat * hv := (s, None, XOneH1Ex.qa).
Definition shown_of (s : state) (c : nat) : hobs :=
  HObs (BDir (map msg_at (flat_map (fun x => match x with Sent _ c' a b => if c' =? c then [(a, b)] else [] | _ => [] end) (st_log s)))
             (map (fun q => msg_at (fst q, fst q + snd q)) (eps s c)) None true true)
       (BDir [] [] None true true) [] [] [] [] [] External External false.
Theorem shown_seen s c : Seen s c (shown_of s c).
Proof.
  constructor; intros a b; unfold taken; cbn [shown_of hq bw br bp].
  - split.
    + intros (y & I & E). apply in_map_iff in I as (q & <- & I). cbn in E. subst q. apply in_flat_map in I as (x & I & J). destruct x as [i c' a' b'| | | | | | | | |]; try contradiction. destruct (Nat.eqb_spec c' c) as [->|]; [|contradiction]. destruct J as [J|[]]. injection J as -> ->. eauto.
    + intros (i & I). exists (msg_at (a, b)). split; [|reflexivity]. apply in_map. apply in_flat_map. exists (Sent i c a b). split; [exact I|]. rewrite Nat.eqb_refl. now left.
  - rewrite app_nil_r. split.
    + intros (x & I & E). apply in_map_iff in I as ([a' m] & <- & I). cbn in E. injection E as -> <-. apply In_nth_error in I as (j & E). eauto.
    + intros (j & m & E & ->). exists (msg_at (a, a + m)). split; [|reflexivity]. apply in_map_iff. exists (a, m). split; [reflexivity|exact (nth_error_In _ _ E)].
Qed.
Theorem intact_shown h s : Run h s -> (Intact s <-> forall c, HIntact (shown_of s c)).
Proof. apply intact_seen. intros c. apply shown_seen. Qed.

(** ** RT's executions *)
Theorem rt_intact jobs t x : Reach jobs t (x_core x) -> HIntact (hopB_cut t x).
Proof.
  intros X. set (y := x_core x) in *. pose proof (RTHops.sent_on _ _ _ X) as On1. pose proof (RTHops.took_on _ _ _ X) as On2. destruct (lv_q _ _ (same_places _ _ _ X)) as (z & Z).
  assert (Tk : forall v, In v (taken (hq (hopB_cut t x))) -> exists n w, nth_error (bw (hq (hopB_cut t x))) n = Some w /\ bsp w = bsp v).
  { intros v I. change (hq (hopB_cut t x)) with (hq (hopB t y)) in *. unfold taken in I. cbn [hopB hq br bp bw] in *. rewrite app_nil_r in I. apply In_nth_error in I as (n & E). destruct (on_nth _ _ _ _ _ On2 E) as (_ & M & _).
    assert (M' : nth_error (fwds t) n = Some (n, bsp v)) by (rewrite Z, nth_error_app1; [exact M|apply nth_error_Some; intros Q; pose proof (eq_trans (eq_sym M) Q) as Q'; discriminate Q']).
    pose proof (map_nth_error key_of _ _ M') as Q. rewrite <- (on_rows _ _ _ On1) in Q. apply map_at in Q as (w & N & Ew). exists n, w. split; [exact N|]. unfold at_, key_of in Ew. cbn in Ew. now injection Ew. }
  split.
  - intros v I. destruct (Tk _ I) as (n & w & N & E). exists w. split; [exact (nth_error_In _ _ N)|now rewrite E].
  - intros v w' I J L. destruct (Tk _ I) as (n & w & N & E). rewrite <- E in *. change (bw (hq (hopB_cut t x))) with (sentq t (g_up (y_g y))) in *. apply In_nth_error in J as (n' & N').
    destruct (on_nth _ _ _ _ _ On1 N) as (_ & M & _). destruct (on_nth _ _ _ _ _ On1 N') as (_ & M' & _). destruct (on_chain _ _ _ On1) as (q & C).
    destruct (bsp w) as [a b] eqn:B, (bsp w') as [a' b'] eqn:B'. cbn [fst snd] in *. pose proof (on_full _ _ _ On1 _ _ _ (nth_error_In _ _ M)) as F1. destruct (Nat.lt_trichotomy n n') as [Q|[Q|Q]].
    + pose proof (chain_apart _ _ _ C _ _ _ _ Q M M') as K. cbn in K. lia.
    + subst n'. rewrite M in M'. injection M' as _ <-. lia.
    + pose proof (chain_apart _ _ _ C _ _ _ _ Q M' M) as K. cbn in K. lia.
Qed.
(** [brc] is true of every execution at every moment. *)
Theorem brc_always jobs t x : Reach jobs t (x_core x) -> brc (hq (hopB_cut t x)) = true.
Proof. intros X. change (all_in (tookq t (y_o (x_core x))) (s_log (y_o (x_core x))) = true). unfold all_in. apply Nat.eqb_eq. exact (on_length _ _ _ (RTHops.took_on _ _ _ X)). Qed.
Definition hop_at jobs ps : option hobs := match end_of jobs ps [] with Some s => Some (hopB_cut (k_t s) (k_x s)) | None => None end.
(** One request written and none taken, then one step more. *)
Theorem brc_no_seal : exists o o', hop_at RTEx.twice (firstn 5 TREx.half_right) = Some o /\ hop_at RTEx.twice (firstn 6 TREx.half_right) = Some o' /\
  brc (hq o) = true /\ HRest o /\ HIntact o /\ br (hq o) = [] /\ len (br (hq o')) = 1.
Proof.
  destruct (hop_at RTEx.twice (firstn 5 TREx.half_right)) as [o|] eqn:E; [|vm_compute in E; discriminate E]. destruct (hop_at RTEx.twice (firstn 6 TREx.half_right)) as [o'|] eqn:E'; [|vm_compute in E'; discriminate E'].
  exists o, o'. split; [reflexivity|]. split; [reflexivity|]. unfold hop_at in E. destruct (end_of _ _ _) as [s|] eqn:Es; [|discriminate E]. injection E as <-.
  pose proof (run_reach _ _ _ _ (desk_run _ _ (end_at _ _ _ _ Es))) as X. split; [exact (brc_always _ _ _ X)|]. split; [|split; [exact (rt_intact _ _ _ X)|]]; vm_compute in Es; injection Es as <-.
  - eexists. split; [vm_compute; left; reflexivity|]. intros (v & [] & _).
  - split; [vm_compute; reflexivity|]. vm_compute in E'. injection E' as <-. reflexivity.
Qed.

(** ** What does say so *)
(** The origin has closed its connection.  What it had received and not
    looked at stays where it is. *)
Definition rt_sealed (s : desk) : sealed_obs := Sealed (hopB_cut (k_t s) (k_x s)) (x_shut (k_x s)).
Definition is_take (e : RTSys.event) : bool := match e with ETake _ _ _ => true | _ => false end.
Lemma shut_act jobs a x x' es ns : acts jobs a x = Some (x', es, ns) -> x_shut x = true -> x_shut x' = true /\ y_o (x_core x') = y_o (x_core x) /\ existsb is_take es = false.
Proof.
  intros A Sh. destruct a as [m|i n|i| |i n|i| | | |i st|i n]; cbn [acts] in A; unfold c_does, g_does in A.
  2-11: repeat match type of A with match ?q with _ => _ end = _ => destruct q; try discriminate A end; injection A as <- <- <-; now auto.
  destruct (allowed x m) eqn:Al; [|discriminate A]. destruct (step m (x_core x)) as [[y' es']|] eqn:St; [|discriminate A]. injection A as <- <- <-. cbn [on_core x_shut x_core]. split; [exact Sh|].
  destruct m; cbn [allowed] in Al; rewrite ?Sh in Al; try discriminate Al; stepped St; split; reflexivity.
Qed.
Lemma no_take es : existsb is_take es = false -> takes es = [] /\ forall o, tookq es o = [].
Proof.
  induction es as [|e es IH]; [auto|]. cbn [existsb]. intros K. apply orb_false_iff in K as [E K]. destruct (IH K) as [I1 I2]. destruct e; try discriminate E; split; first [exact I1|exact I2].
Qed.
Theorem stop_seals jobs s s' : Deeds jobs s s' -> HSealed (rt_sealed s) ->
  HSealed (rt_sealed s') /\ takes (k_t s') = takes (k_t s) /\ taken (hq (so_obs (rt_sealed s'))) = taken (hq (so_obs (rt_sealed s))).
Proof.
  intros D Sh. assert (K : x_shut (k_x s') = true /\ y_o (x_core (k_x s')) = y_o (x_core (k_x s)) /\ exists es, k_t s' = k_t s ++ es /\ existsb is_take es = false).
  { induction D as [|d s1 s2 _ (IH1 & IH2 & es & IH3 & IH4) D]; [split; [exact Sh|]; split; [reflexivity|]; exists []; split; [symmetry; apply app_nil_r|reflexivity]|]. destruct d as [a|i]; cbn [deed] in D.
    - destruct (minds _ _); [|discriminate D]. destruct (acts jobs a (k_x s1)) as [[[x' es'] ns]|] eqn:A; [|discriminate D]. injection D as <-. cbn [k_x k_t]. destruct (shut_act _ _ _ _ _ _ A IH1) as (Q1 & Q2 & Q3). split; [exact Q1|]. split; [now rewrite Q2|].
      exists (es ++ es'). split; [now rewrite IH3, app_assoc|]. now rewrite existsb_app, IH4, Q3.
    - destruct (may_leave _ _); [|discriminate D]. injection D as <-. cbn [k_x k_t]. eauto 6. }
  destruct K as (K1 & K2 & es & K3 & K4). split; [exact K1|]. destruct (no_take _ K4) as [N1 N2]. split.
  - rewrite K3. unfold takes in *. now rewrite flat_map_app, N1, app_nil_r.
  - unfold taken. cbn [rt_sealed so_obs hopB_cut hopB hq br bp]. rewrite K2, K3. f_equal. specialize (N2 (y_o (x_core (k_x s)))). unfold tookq in *. now rewrite flat_map_app, N2, app_nil_r.
Qed.
(** The gateway knows of the end only after there was one. *)
Theorem end_shut jobs t u x : RTAbort.Run jobs t u x -> x_end x = true -> x_shut x = true.
Proof.
  induction 1 as [x B|t u x a x' es ns _ IH A]; [unfold begin in B; destruct (RTSys.start jobs); [|discriminate B]; now injection B as <-|]. intros E. destruct (x_shut x) eqn:Sh; [exact (proj1 (shut_act _ _ _ _ _ _ A Sh))|].
  destruct (x_end x) eqn:En; [discriminate (IH eq_refl)|]. exfalso.
  destruct a as [m|i n|i| |i n|i| | | |i st|i n]; cbn [acts] in A; unfold c_does, g_does, on_core in A; rewrite ?Sh, ?En in A; cbn [andb] in A; try discriminate A;
    repeat match type of A with match ?q with _ => _ end = _ => destruct q; try discriminate A end; try discriminate A; injection A as <- <- <-; cbn [x_end] in E; congruence.
Qed.
(** With the request left and the connection closed, nothing is open; at
    the fifth step of [brc_no_seal] it is a Gap. *)
Theorem sealed_runs : (exists s, end_of RTRightEx.one closed_untaken [] = Some s /\ HSealed (rt_sealed s) /\ HRest (so_obs (rt_sealed s)) /\ HIntact (so_obs (rt_sealed s))) /\
  exists s, end_of RTEx.twice (firstn 5 TREx.half_right) [] = Some s /\ HRestGap (rt_sealed s).
Proof.
  split.
  - destruct (end_of RTRightEx.one closed_untaken []) as [s|] eqn:Es; [|vm_compute in Es; discriminate Es]. exists s. split; [reflexivity|]. pose proof (run_reach _ _ _ _ (desk_run _ _ (end_at _ _ _ _ Es))) as X.
    split; [|split; [|exact (rt_intact _ _ _ X)]]; vm_compute in Es; injection Es as <-; [reflexivity|]. eexists. split; [vm_compute; left; reflexivity|]. intros (v & [] & _).
  - destruct (end_of RTEx.twice (firstn 5 TREx.half_right) []) as [s|] eqn:Es; [|vm_compute in Es; discriminate Es]. exists s. split; [reflexivity|]. pose proof (run_reach _ _ _ _ (desk_run _ _ (end_at _ _ _ _ Es))) as X.
    split; [exact (rt_intact _ _ _ X)|]. vm_compute in Es. injection Es as <-. split; [|intros H; discriminate H]. eexists. split; [vm_compute; left; reflexivity|]. intros (v & [] & _).
Qed.
