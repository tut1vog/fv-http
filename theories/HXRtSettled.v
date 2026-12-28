(** * HF-X-IV, HFX39 (file HXRtSettled): what the gateway of RT gave up for
      good, on the history of the execution

    [RTSettled] runs RT's round trip with a desk that keeps what was given
    up: responses dropped and requests that will not be sent on.  Each of
    its runs has a history of [HFXFate.LRun], as each run of [RTAbort]
    has ([HXRtAbort.cut_noted]), and there

        Leave i               is the request of stream [i], taken in hand
                              whole, given up      ([PHold], [LLeave])
        Act (ADrop i n)       is the response read as the [n]-th given up
                              with stream [i]      ([PPick], [LDrop])

    - [desk_history]: the events, the notes and the list of what was left
      are those of the history, and it is kept to ([Kept]) and has true
      labels ([Faithful]): [RTAbort] alone has neither
      ([HXRtAbortEx.used_after_drop], [HXRtFaithful.wrong_label]);
    - [desk_unsent]: a request left was not sent on, and is not in any
      continuation at the desk.

    Whether giving up was right is not said here. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Spec Response HFUri HFSeq HFClientConn HFServerConn HFConn RefH2Run RTSys RTObs RTGen RTHops RTAbort RTAbortObs RTSettled HFXRun HFXInst HFXProxy HFXHops HFXOctets HFXLink HXRt HFXEnds HFXFate HFXStatus HFXWhole HXRtAbort HXRtFaithful.
From FvHttp Require RefRelay RefLife RefH2Duo XOneView HFH2State HFH2Message.
Import ListNotations.

Set Default Goal Selector "!".

Section Desk.
Variable jobs : list job.
Local Abbreviation cu := RefRelay.upc.
Local Abbreviation su := RefLife.origin.
Local Abbreviation F := (cut_front jobs).
Local Abbreviation G := (cut_program jobs).
Local Abbreviation Runs := (LRun F G cu su).
Local Abbreviation done := (does_ F).
Local Abbreviation tells := (tell jobs).

(** ** What uses a thing in hand is an event *)
Lemma named_event d0 T s a e srcs b z src k : PRun (F := F) G cu su d0 T s -> T = a ++ PGive (F := F) e srcs :: b -> f_puts F e = [z] -> srcs = [src] -> GivenOf G a z src -> named src = Some k ->
  exists hd n r, nth_error (picks T) k = Some hd /\ h_view hd = Read n r /\ In n (uses (ev_of jobs a (PGive (F := F) e srcs))).
Proof.
  intros P E Ez -> Gv Nm. destruct e as [c|i a0|i a0]; [discriminate Ez| |]; injection Ez as <-; destruct src as [|k0|k0]; try discriminate Nm; injection Nm as ->; destruct Gv as (hd & N & Mk).
  1, 2: assert (V : exists n r, h_view hd = Read n r) by (first [destruct Mk as (_ & n & r & st & Mk); exists n, r; exact (proj1 Mk)|destruct Mk as (_ & n & r & Mk); exists n, r; exact (proj1 Mk)]);
    destruct V as (n & r & V); exists hd, n, r; (split; [rewrite E, (proj1 (proj2 (records_kept F a _))); apply nth_kept; exact N|]); (split; [exact V|]); cbn [ev_of]; rewrite N; destruct hd as [c1 f1 a1 q1 v1]; cbn in V; subst v1; left; reflexivity.
  all: exfalso; destruct Mk as (Z & _); discriminate Z.
Qed.
Lemma evs_ev (h0 : list (pev F)) e : evs (tell_one jobs h0 (LDo F e)) = ev_of jobs h0 e.
Proof. unfold tell_one. rewrite evs_app. assert (A : forall l, evs (map inl l) = l) by (induction l as [|z l IH]; [reflexivity|]; cbn; f_equal; exact IH). assert (B : forall l, evs (map inr l) = []) by (induction l as [|z l IH]; [reflexivity|exact IH]). rewrite A, B. apply app_nil_r. Qed.
(** A response used in the last part of a history is so on record there. *)
Lemma use_told d0 h h' x z src k : Runs d0 (h ++ h') (hist_st jobs x) -> In (z, src) (gives (done h')) -> named src = Some k ->
  exists hd n r, nth_error (picks (done (h ++ h'))) k = Some hd /\ h_view hd = Read n r /\ In n (uses (evs (tells h h'))).
Proof.
  intros R I Nm. unfold gives in I. apply in_flat_map in I as (e & Ie & I). apply in_split in Ie as (a & b & Ed). destruct (does_split jobs _ _ _ _ Ed) as (l1 & l2 & -> & <-).
  assert (ET : done (h ++ l1 ++ LDo F e :: l2) = done (h ++ l1) ++ e :: done l2) by (rewrite app_assoc, !does_app; reflexivity).
  destruct e as [|e srcs| | | | |]; try contradiction I. pose proof (l_erase _ _ _ _ _ _ _ R) as P. destruct (gives_one jobs d0 _ _ R _ _ _ _ ET) as (z1 & s1 & Ez & -> & Gv & _).
  assert (Q : s1 = src) by (cbn [gives flat_map] in I; rewrite Ez in I; destruct I as [I|[]]; injection I as _ ->; reflexivity). subst s1.
  destruct (named_event _ _ _ _ _ _ _ _ _ _ P ET Ez eq_refl Gv Nm) as (hd & n & r & N & V & U). exists hd, n, r. split; [exact N|]. split; [exact V|].
  rewrite tell_app, evs_app, uses_app. apply in_or_app. right. cbn [tell]. rewrite evs_app, uses_app. apply in_or_app. left. rewrite evs_ev. exact U.
Qed.
(** One response, one number. *)
Lemma one_number d0 h x k k' hd hd' n n' r r' : Runs d0 h (hist_st jobs x) -> Reach jobs (evs (tells [] h)) (x_core x) -> nth_error (picks (done h)) k = Some hd -> nth_error (picks (done h)) k' = Some hd' ->
  h_view hd = Read n r -> h_view hd' = Read n' r' -> h_at hd = h_at hd' -> n = n'.
Proof.
  intros R X N N' V V' E. destruct (cut_generated _ _ _ _ R _ _ _ _ X N V) as (_ & g & I & <- & A). destruct (cut_generated _ _ _ _ R _ _ _ _ X N' V') as (_ & g' & I' & <- & A').
  rewrite (gens_at _ _ _ _ _ _ (lrun_up _ _ _ _ R) I I'); [reflexivity|congruence].
Qed.

(** ** Kept to, step by step *)
Definition KeptDrops (h : list (lev F)) : Prop := forall h1 k i h2, h = h1 ++ LDrop F k i :: h2 -> ~ uses_rsp F (done h) k h2.
Lemma kept_step d0 h h' x0 x : Runs d0 h (hist_st jobs x0) -> Runs d0 (h ++ h') (hist_st jobs x) -> Reach jobs (evs (tells [] (h ++ h'))) (x_core x) -> KeptDrops h ->
  (forall h1 k i h2, h ++ h' = h1 ++ LDrop F k i :: h2 -> note_of jobs (done h1) (LDrop F k i) <> []) ->
  (forall n, In n (uses (evs (tells h h'))) -> ~ In n (dropped (nts (tells [] (h ++ h'))))) -> KeptDrops (h ++ h').
Proof.
  intros R0 R X K Nd Ap h1 k i h2 E (z & src & k' & I & Nm & (hd & hd' & N & N' & Ec & Ea)).
  (* the note of what was dropped *)
  assert (D : exists n r, h_view hd = Read n r /\ In n (dropped (nts (tells [] (h ++ h'))))).
  { pose proof (Nd _ _ _ _ E) as Q. cbn [note_of] in Q. destruct (nth_error (picks (done h1)) k) as [[c f a q [n r|]]|] eqn:N1; try (now destruct Q).
    assert (Eh : hd = mkHand c f a q (Read n r)) by (rewrite E, does_app, (proj1 (proj2 (records_kept F _ _))), (nth_kept _ _ _ _ N1) in N; congruence).
    exists n, r. rewrite Eh. split; [reflexivity|]. apply dropped_in. exists i. apply note_in. exists h1, (LDrop F k i), h2. split; [exact E|]. cbn [note_of]. rewrite N1. left. reflexivity. }
  destruct D as (n & r & V & D).
  assert (Late : In (z, src) (gives (done h')) -> False).
  { intros J. destruct (use_told _ _ _ _ _ _ _ R J Nm) as (hd2 & n2 & r2 & N2 & V2 & U). rewrite N' in N2. injection N2 as <-. pose proof (one_number _ _ _ _ _ _ _ _ _ _ _ R X N N' V V2 Ea) as <-. exact (Ap _ U D). }
  apply app_eq_app in E as (m & [[Eh E2]|[Eh E2]]).
  - destruct m as [|e m]; cbn [app] in E2.
    + rewrite <- E2 in *. apply Late. cbn [does_ flat_map done_of app]. exact I.
    + injection E2 as <- ->. rewrite does_app, (proj1 (proj2 (proj2 (proj2 (records_kept F _ _))))) in I. apply in_app_or in I as [I|I]; [|exact (Late I)].
      apply (K _ _ _ _ Eh). exists z, src, k'. split; [exact I|]. split; [exact Nm|].
      assert (N1 : nth_error (picks (done h)) k = Some hd).
      { rewrite Eh in R0. destruct (drop_cause _ _ _ _ _ _ _ _ _ _ R0) as (y & Ny). assert (Ny' : nth_error (picks (done h)) k = Some y) by (rewrite Eh, does_app, (proj1 (proj2 (records_kept F _ _))); apply nth_kept; exact Ny).
        rewrite Ny'. rewrite does_app, (proj1 (proj2 (records_kept F _ _))), (nth_kept _ _ _ _ Ny') in N. exact N. }
      assert (N2 : nth_error (picks (done h)) k' = Some hd').
      { rewrite Eh in R0. change (h1 ++ LDrop F k i :: m) with (h1 ++ [LDrop F k i] ++ m) in R0. rewrite app_assoc in R0. destruct (use_told _ _ _ _ _ _ _ R0 I Nm) as (y & _ & _ & Ny & _). rewrite <- app_assoc in Ny. cbn [app] in Ny. rewrite <- Eh in Ny.
        rewrite Ny. rewrite does_app, (proj1 (proj2 (records_kept F _ _))), (nth_kept _ _ _ _ Ny) in N'. exact N'. }
      exists hd, hd'. auto.
  - apply Late. rewrite E2, does_app, (proj1 (proj2 (proj2 (proj2 (records_kept F _ _))))). apply in_or_app. right. exact I.
Qed.

(** ** A part of a history with no request given up *)
Definition no_leave (e : lev F) : bool := match e with LLeave _ _ => false | _ => true end.
Lemma without_leaves d0 h h' s : Runs d0 (h ++ h') s -> exists h2, Runs d0 (h ++ h2) s /\ done h2 = done h' /\ leaves F h2 = [] /\ (forall g, tells g h2 = tells g h') /\ (forall g, Noted jobs g h' -> Noted jobs g h2).
Proof.
  revert s. induction h' as [|e h' IH] using rev_ind; intros s R.
  - exists []. rewrite app_nil_r in *. auto.
  - rewrite app_assoc in R. inversion R as [E|h1 s1 e0 s2 R1 S E|h1 s1 k R1 L E|h1 s1 k i R1 L E]; [destruct (h ++ h'); discriminate E|..]; apply app_inj_tail in E as [-> <-]; destruct (IH _ R1) as (h2 & A & B & C & D & N).
    + assert (Ed : done (h ++ h') = done (h ++ h2)) by (rewrite !does_app, B; reflexivity). exists (h2 ++ [LDo F e0]). split; [rewrite app_assoc; eapply LR_do; [exact A|rewrite <- Ed; exact S]|]. split; [rewrite !does_app, B; reflexivity|].
      split; [unfold leaves in *; rewrite flat_map_app, C; reflexivity|]. assert (T : forall g, tell_one jobs (done (g ++ h2)) (LDo F e0) = tell_one jobs (done (g ++ h')) (LDo F e0)) by (intros g; rewrite !does_app, B; reflexivity).
      split; [intros g; rewrite !tell_app, D; cbn [tell]; rewrite T; reflexivity|]. intros g Q. apply noted_app in Q as [Q _]. apply noted_app. split; [exact (N g Q)|cbn; auto].
    + exists h2. split; [exact A|]. rewrite does_app. cbn [does_ flat_map done_of app]. rewrite app_nil_r. split; [exact B|]. split; [exact C|]. split; [intros g; rewrite tell_app, D; cbn [tell]; unfold tell_one; cbn; rewrite app_nil_r; reflexivity|].
      intros g Q. apply noted_app in Q as [Q _]. exact (N g Q).
    + assert (Ed : done (h ++ h') = done (h ++ h2)) by (rewrite !does_app, B; reflexivity). exists (h2 ++ [LDrop F k i]). split; [rewrite app_assoc; eapply LR_drop; [exact A|rewrite <- Ed; exact L]|]. split; [rewrite !does_app, B; reflexivity|].
      split; [unfold leaves in *; rewrite flat_map_app, C; reflexivity|]. assert (T : forall g, tell_one jobs (done (g ++ h2)) (LDrop F k i) = tell_one jobs (done (g ++ h')) (LDrop F k i)) by (intros g; rewrite !does_app, B; reflexivity).
      split; [intros g; rewrite !tell_app, D; cbn [tell]; rewrite T; reflexivity|]. intros g Q. apply noted_app in Q as [Q Q1]. apply noted_app. split; [exact (N g Q)|]. cbn [Noted] in *. replace (done (g ++ h2)) with (done (g ++ h')) by (rewrite !does_app, B; reflexivity). exact Q1.
Qed.

(** ** Each run of the desk *)
(** A request that the gateway has read to its end is there to be taken in
    hand whole. *)
Lemma read_whole t u x i : RTAbort.Run jobs t u x -> done_on (gw_seen (x_core x)) HFH2State.Local i = true -> exists v, whole (y_g (x_core x)) i = Some v.
Proof.
  intros R D. unfold done_on in D. change (RefH2Duo.ended (HFH2Frames.project i (HFH2AuditSession.half HFH2State.Local (gw_seen (x_core x)))) = true) in D. rewrite (proj1 (gw_side x i)) in D. change (RefH2Duo.ended (g_read (x_core x) i) = true) in D. destruct (read_full _ _ _ i (run_held _ _ _ _ R) D) as (j & _ & _ & Fu & _). unfold whole.
  change (asked (y_g (x_core x)) i) with (g_read (x_core x) i). rewrite D. exists (ask_fields j, HFH2Message.body (g_read (x_core x) i)).
  destruct Fu as [[_ ->]|(cs & d & -> & _ & _)]; [reflexivity|]. assert (Q : XOneView.h2heads (map (HFH2Frames.Chunk false) cs ++ [HFH2Frames.Chunk true d]) = []) by (induction cs as [|c cs IH]; [reflexivity|exact IH]).
  unfold XOneView.h2heads in *. cbn [flat_map]. rewrite Q. reflexivity.
Qed.
Lemma leaves_app (a b : list (lev F)) : leaves F (a ++ b) = leaves F a ++ leaves F b.
Proof. apply flat_map_app. Qed.
Record Desked d0 (s : desk) (h : list (lev F)) : Prop := {
  dk_run : Runs d0 h (hist_st jobs (k_x s));
  dk_events : evs (tells [] h) = k_t s;
  dk_notes : nts (tells [] h) = k_u s;
  dk_noted : forall h1 k i h2, h = h1 ++ LDrop F k i :: h2 -> note_of jobs (done h1) (LDrop F k i) <> [];
  dk_left : forall i, In i (k_left s) <-> Left F h i;
  dk_drops : KeptDrops h }.
Lemma noted_split g h : Noted jobs g h -> forall h1 k i h2, h = h1 ++ LDrop F k i :: h2 -> note_of jobs (done (g ++ h1)) (LDrop F k i) <> [].
Proof. intros N h1 k i h2 ->. apply noted_app in N as [_ [N _]]. exact N. Qed.
Lemma left_kept h h' i : (forall k, In k (leaves F h) -> k < length (holds (done h))) -> leaves F h' = [] -> Left F (h ++ h') i <-> Left F h i.
Proof.
  intros L N. unfold Left. rewrite leaves_app, N, app_nil_r, does_app, (proj1 (records_kept F _ _)). split; intros (k & v & I & Q); exists k, v; (split; [exact I|]); [rewrite nth_error_app1 in Q by exact (L k I); exact Q|apply nth_kept; exact Q].
Qed.
Lemma leaves_held d0 h x k : Runs d0 h x -> In k (leaves F h) -> k < length (holds (done h)).
Proof.
  intros R I. unfold leaves in I. apply in_flat_map in I as (e & Ie & I). apply in_split in Ie as (a & b & ->). destruct e as [e|k0|k0 i0]; try contradiction I. destruct I as [->|[]]. destruct (leave_cause _ _ _ _ _ _ _ _ _ R) as (y & N).
  rewrite does_app, (proj1 (records_kept F _ _)), length_app. assert (k < length (holds (done a))) by (apply nth_error_Some; congruence). lia.
Qed.
Lemma run_unmarked t u x : RTAbort.Run jobs t u x -> Unmarked (x_core x).
Proof.
  induction 1 as [x B|t u x a x' es ns _ U S]; [|exact (act_unmarked _ _ _ _ _ _ S U)]. unfold begin in B. destruct (start jobs) as [y|] eqn:S; [|discriminate B]. injection B as <-. unfold start in S. destruct (mux_client jobs); [|discriminate]. destruct gate_link; [|discriminate]. injection S as <-. split; reflexivity.
Qed.
Lemma desk_step d0 s h d s' : At jobs s -> Desked d0 s h -> deed jobs d s = Some s' -> exists h', Desked d0 s' (h ++ h').
Proof.
  intros A [R E1 E2 Nd Lf K] D. pose proof (desk_run _ _ A) as Rn. assert (A' : At jobs s') by (destruct A as (z & O & Ds); exists z; split; [exact O|exact (De_more _ _ _ _ _ Ds D)]).
  pose proof (run_reach _ _ _ _ (desk_run _ _ A')) as X'. destruct d as [a|i]; cbn [deed] in D.
  - destruct (minds s a) eqn:M; [|discriminate D]. destruct (acts jobs a (k_x s)) as [[[x' es] ns]|] eqn:Ac; [|discriminate D]. injection D as <-. cbn [k_t k_u k_left k_x] in *.
    destruct (go_act jobs d0 h (k_x s) a x' es ns R (run_unmarked _ _ _ Rn) Ac) as (l & (h0 & R0 & T0 & N0) & L1 & L2). destruct (without_leaves _ _ _ _ R0) as (h' & R' & Ed & Lv & T & N). specialize (N _ N0). rewrite <- T in T0. exists h'.
    assert (E1' : evs (tells [] (h ++ h')) = k_t s ++ es) by (rewrite tell_app, evs_app; cbn [app]; rewrite T0, E1, L1; reflexivity). assert (E2' : nts (tells [] (h ++ h')) = k_u s ++ ns) by (rewrite tell_app, nts_app; cbn [app]; rewrite T0, E2, L2; reflexivity).
    assert (Nd' : forall h1 k i h2, h ++ h' = h1 ++ LDrop F k i :: h2 -> note_of jobs (done h1) (LDrop F k i) <> []).
    { intros h1 k i h2 E. apply app_eq_app in E as (m & [[Eh E3]|[-> E3]]).
      - destruct m as [|e m]; cbn [app] in E3; [rewrite app_nil_r in Eh; subst h1; pose proof (noted_split _ _ N [] k i h2 (eq_sym E3)) as Q; rewrite app_nil_r in Q; exact Q|]. injection E3 as <- _. exact (Nd _ _ _ _ Eh).
      - exact (noted_split _ _ N m k i h2 E3). }
    constructor; cbn [k_t k_u k_left k_x]; [exact R'|exact E1'|exact E2'|exact Nd'|intros i; rewrite Lf; symmetry; apply left_kept; [intros k; exact (leaves_held _ _ _ k R)|exact Lv]|].
    apply (kept_step _ _ _ _ _ R R'); [rewrite E1'; exact X'|exact K|exact Nd'|]. rewrite T0, L1, E2'. intros n U Dr. rewrite dropped_app in Dr. destruct (act_uses _ _ _ _ _ _ _ Ac U) as (i & Ea). apply in_app_or in Dr as [Dr|Dr].
    + destruct Ea as [-> |(st & ->)]; cbn [minds] in M; exact (held_no _ _ M Dr).
    + apply dropped_in in Dr as (i' & Dr). destruct (act_notes _ _ _ _ _ _ _ _ Ac Dr) as (Eq & _). destruct Ea as [-> |(st & ->)]; discriminate Eq.
  - destruct (may_leave s i) eqn:M; [|discriminate D]. injection D as <-. cbn [k_t k_u k_left k_x] in *. unfold may_leave in M. rewrite !andb_true_iff in M. destruct M as [[[[_ M] _] _] _].
    destruct (read_whole _ _ _ _ Rn M) as (v & W). set (k := length (holds (done h))). set (e1 := LDo F (PHold (F := F) i v)). exists [e1; LLeave F k].
    assert (R1 : Runs d0 (h ++ [e1]) (hist_st jobs (k_x s))) by (eapply LR_do; [exact R|apply PS_hold; exact W]).
    assert (Hs : holds (done (h ++ [e1])) = holds (done h) ++ [(i, v)]) by (rewrite does_app, (proj1 (records_kept F _ _)); reflexivity).
    assert (R' : Runs d0 (h ++ [e1; LLeave F k]) (hist_st jobs (k_x s))) by (change [e1; LLeave F k] with ([e1] ++ [LLeave F k]); rewrite app_assoc; eapply LR_leave; [exact R1|rewrite Hs, length_app; unfold k; cbn; lia]).
    assert (T : tells h [e1; LLeave F k] = []) by reflexivity.
    assert (E1' : evs (tells [] (h ++ [e1; LLeave F k])) = k_t s) by (rewrite tell_app; cbn [app]; rewrite T, app_nil_r; exact E1). assert (E2' : nts (tells [] (h ++ [e1; LLeave F k])) = k_u s) by (rewrite tell_app; cbn [app]; rewrite T, app_nil_r; exact E2).
    assert (Nd' : forall h1 k0 i0 h2, h ++ [e1; LLeave F k] = h1 ++ LDrop F k0 i0 :: h2 -> note_of jobs (done h1) (LDrop F k0 i0) <> []).
    { intros h1 k0 i0 h2 E. apply app_eq_app in E as (m & [[Eh E3]|[-> E3]]).
      - destruct m as [|e m]; cbn [app] in E3; [discriminate E3|]. injection E3 as <- _. exact (Nd _ _ _ _ Eh).
      - destruct m as [|? [|? [|? ?]]]; discriminate E3. }
    constructor; cbn [k_t k_u k_left k_x]; [exact R'|exact E1'|exact E2'|exact Nd'| |].
    + intros j. rewrite in_app_iff, Lf. unfold Left. rewrite leaves_app. change (done (h ++ [e1; LLeave F k])) with (done (h ++ [e1; LLeave F k])). assert (Hs' : holds (done (h ++ [e1; LLeave F k])) = holds (done h) ++ [(i, v)]) by (rewrite does_app, (proj1 (records_kept F _ _)); reflexivity). rewrite Hs'. split.
      * intros [(k0 & w & I & Q)|[<-|[]]]; [exists k0, w; split; [apply in_or_app; auto|apply nth_kept; exact Q]|]. exists k, v. split; [apply in_or_app; right; left; reflexivity|]. unfold k. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
      * intros (k0 & w & I & Q). apply in_app_or in I as [I|[<-|[]]]; [left; exists k0, w; split; [exact I|rewrite nth_error_app1 in Q by exact (leaves_held _ _ _ _ R I); exact Q]|].
        right. left. unfold k in Q. rewrite nth_error_app2, Nat.sub_diag in Q by lia. injection Q as -> _. reflexivity.
    + apply (kept_step _ _ _ _ _ R R'); [rewrite E1'; exact X'|exact K|exact Nd'|]. rewrite T. intros n [].
Qed.
Lemma desk_more d0 s h s' : At jobs s -> Desked d0 s h -> Deeds jobs s s' -> exists h', Desked d0 s' (h ++ h').
Proof.
  intros A D Ds. induction Ds as [|d s1 s2 Ds (h1 & IH) E]; [exists []; rewrite app_nil_r; exact D|]. assert (A1 : At jobs s1) by (destruct A as (z & O & D0); exists z; split; [exact O|exact (deeds_trans _ _ _ _ D0 Ds)]).
  destruct (desk_step _ _ _ _ _ A1 IH E) as (h2 & Q). exists (h1 ++ h2). rewrite app_assoc. exact Q.
Qed.
Lemma desk_opens s0 : open_desk jobs = Some s0 -> exists d0 h, Desked d0 s0 h.
Proof.
  unfold open_desk. destruct (begin jobs) as [x|] eqn:B; [|discriminate]. intros [= <-]. unfold begin in B. destruct (start jobs) as [y|] eqn:S; [|discriminate B]. injection B as <-. unfold start in S. destruct (mux_client jobs); [|discriminate]. destruct gate_link as [l|]; [|discriminate]. injection S as <-.
  eexists _, [LDo F (POpen (F := F))]. constructor; cbn [k_t k_u k_left k_x]; try reflexivity.
  - exact (LR_do F G cu su _ [] _ _ _ (LR_here _ _ _ _ _) (PS_open F G cu su [] _ [])).
  - intros [|? [|? ?]] k i h2 E; discriminate E.
  - intros i. split; [intros []|intros (k & v & [] & _)].
  - intros [|? [|? ?]] k i h2 E; discriminate E.
Qed.
(** What is on the history is kept to, and has true labels. *)
Lemma desked_kept d0 s h : At jobs s -> Desked d0 s h -> Kept F h /\ Faithful F h.
Proof.
  intros A [R E1 E2 Nd Lf K]. split.
  - intros h1 e h2 E. destruct e as [e|k|k i]; [exact I| |exact (K _ _ _ _ E)].
    intros (z & k' & Iz & Es & (i & v & v' & N & N')). assert (Il : In i (k_left s)).
    { apply Lf. exists k, v. split; [rewrite E, leaves_app; apply in_or_app; right; left; reflexivity|exact N]. }
    destruct (left_stays _ _ _ A Il) as [_ _ _ Un]. assert (Iz' : In z (sends (done h))) by (rewrite E, does_app, (proj1 (proj2 (proj2 (records_kept F _ _)))); apply in_or_app; right; exact Iz).
    apply (Un (HFXInst.qi_num (sd_inst z))). rewrite <- E1. apply fwd_in. apply (cut_fwd _ _ _ _ R). exists z, k', v'. auto.
  - intros h1 k i h2 E. pose proof (Nd _ _ _ _ E) as Q. cbn [note_of] in Q. destruct (nth_error (picks (done h1)) k) as [[c f a q [n r|]]|] eqn:N1; try (now destruct Q).
    assert (Id : In (NDrop i n) (k_u s)) by (rewrite <- E2; apply note_in; exists h1, (LDrop F k i), h2; split; [exact E|]; cbn [note_of]; rewrite N1; left; reflexivity).
    assert (Pr : In (i, n) (fwd_pairs (k_t s))).
    { destruct (drop_in_time _ _ _ _ A Id) as (s0 & s1 & _ & D & Ds & _ & P & _). destruct (deeds_more _ _ _ (deeds_trans _ _ _ _ (De_more _ _ _ _ _ (De_here _ _) D) Ds)) as ((es & ->) & _). unfold fwd_pairs. rewrite flat_map_app. apply in_or_app. left. exact P. }
    apply (made_pair jobs d0 h (k_x s) (k_t s) R E1) in Pr. pose proof (l_erase _ _ _ _ _ _ _ R) as P.
    set (hd := mkHand c f a q (Read n r)) in *. assert (Np : nth_error (picks (done h)) k = Some hd) by (rewrite E, does_app, (proj1 (proj2 (records_kept F _ _))); apply nth_kept; exact N1).
    assert (X : Reach jobs (evs (tells [] h)) (x_core (k_x s))) by (rewrite E1; exact (run_reach _ _ _ _ (desk_run _ _ A))). destruct (cut_generated _ _ _ _ R _ _ _ _ X Np eq_refl) as (Ef & _). pose proof (one_up_ _ _ _ _ R _ _ Np) as Ec.
    assert (ET : done h = done h1 ++ done (LDrop F k i :: h2)) by (rewrite E; apply does_app). rewrite ET in P.
    apply (picked_then F G cu su d0 _ (done (LDrop F k i :: h2)) (hist_st jobs (k_x s)) k i hd); [intros q0 []|exact P|exact N1|]. rewrite <- ET. exists hd. split; [exact Np|]. rewrite Ec, Ef. exact Pr.
Qed.
(** Every run of the desk, and every continuation of it. *)
Theorem desk_history s : At jobs s -> exists d0 h, Runs d0 h (hist_st jobs (k_x s)) /\ evs (tells [] h) = k_t s /\ nts (tells [] h) = k_u s /\ (forall i, In i (k_left s) <-> Left F h i) /\ Kept F h /\ Faithful F h /\
  forall s', Deeds jobs s s' -> exists h', Runs d0 (h ++ h') (hist_st jobs (k_x s')) /\ evs (tells [] (h ++ h')) = k_t s' /\ nts (tells [] (h ++ h')) = k_u s' /\ (forall i, In i (k_left s') <-> Left F (h ++ h') i) /\ Kept F (h ++ h') /\ Faithful F (h ++ h').
Proof.
  intros A. pose proof A as (s0 & O & Ds). destruct (desk_opens _ O) as (d0 & h0 & D0). assert (A0 : At jobs s0) by (exists s0; split; [exact O|constructor]). destruct (desk_more _ _ _ _ A0 D0 Ds) as (h1 & D). exists d0, (h0 ++ h1).
  pose proof (desked_kept _ _ _ A D) as [Kp Fa]. pose proof D as [R E1 E2 Nd Lf K]. do 6 (split; [assumption|]). intros s' Ds'. destruct (desk_more _ _ _ _ A D Ds') as (h' & D'). exists h'.
  assert (A' : At jobs s') by (exists s0; split; [exact O|exact (deeds_trans _ _ _ _ Ds Ds')]). destruct (desked_kept _ _ _ A' D') as [Kp' Fa']. destruct D' as [R' E1' E2' _ Lf' _]. auto 10.
Qed.
(** A request left was not sent on, and is not in any continuation. *)
Theorem desk_unsent s i : At jobs s -> In i (k_left s) -> exists d0 h, Runs d0 h (hist_st jobs (k_x s)) /\ Left F h i /\ ~ Sent F h i /\ forall h' x, Runs d0 (h ++ h') x -> Kept F (h ++ h') -> ~ Sent F (h ++ h') i.
Proof.
  intros A I. destruct (desk_history _ A) as (d0 & h & R & E1 & _ & Lf & _). exists d0, h. apply Lf in I as L. split; [exact R|]. split; [exact L|].
  assert (N : ~ Sent F h i).
  { intros (z & k & v & Iz & Es & N). destruct (left_stays _ _ _ A I) as [_ _ _ Un]. apply (Un (HFXInst.qi_num (sd_inst z))). rewrite <- E1. apply fwd_in. apply (cut_fwd _ _ _ _ R). exists z, k, v. auto. }
  split; [exact N|]. intros h' x R' K'. exact (left_unsent F G cu su d0 _ _ _ _ R' L N K').
Qed.
End Desk.
