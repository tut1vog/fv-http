(** * DELTA-O91 (file TcpOld): the executions of D2-B and D2-C1 in the new
      layer

    [TryTwo.retry_beside] and [ServeTwo.serve_beside] are executions of the
    older model, which allows more than [TcpWorld].  Here each of them is one of
    [TcpWorld]: all that was said of it is said of an execution [h] of the old
    model, and for each timetable of the requests ([TcpWhen.Timetable]) there is
    one of the new with the states of [h] in their order, moment for moment
    ([TcpWhen.Along]).  No rule of the new layer was changed for this.

    - [retry_there] (D2-B).  At [m] the HEAD was given up on connection 0: it is
      written whole, its origin has read nothing of it, and the note of the
      attempt is there.  At [p] the POST has connection 1: no call to write was
      made for it, and nginx has not found its client gone, so the retry that
      follows is one that the source makes;
    - [serve_there] (D2-C1).  At [m1] the POST is answered, and the origin has
      read all but its last octet; at [m2] the HEAD behind it was given up;
    - in both, each attempt that was tried again ended for a path that failed
      ([Cut]).  And it can be nothing else in any execution of [TcpWorld] that
      ends in this state, for the origins there have not closed ([only_cut]).
      So these executions are not examples of an origin that closes a
      connection that was kept.

    In [retry_there] the connection of client 0, which has its answer, stays
    open; in the proof of [retry_beside] nginx closes it.  Nothing was said of
    it there.

    The octets are chosen, the steps are those of the model; no program was
    run.  No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia.
From FvHttp Require NgxPassed.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RSer RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse NgxBodies NgxChunkNormal.
From DMNginx Require NgxChunk NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyLife NgxProxyWide NgxProxyChunk.
From DMJoint Require Import PairRun PairTwo ServeRun.
From DMJoint Require ReqAgree ReqMade ChunkRun.
From IVPair Require Import PoolView PoolLoans PoolWorld WholeWit PoolTwo PoolRefuse RefuseWorld PoolChunk ChunkWorld ChunkFacts OuterClient OuterWorld OuterFacts OuterSides.
From IVPair Require Import TryBook TcpLine TcpWorld TcpFail TcpFacts TcpLift TcpWhen.
From IVPair Require ChunkTwo TryRule TryConn TryFacts TryTwo ServeTwo TcpTwo.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zsb := (ReqLineStep.zs hostb).
Local Abbreviation len := List.length.
Module X := DMNgxProxy.NgxProxy.
Module C2 := IVPair.ChunkTwo.
Module TF := IVPair.TryFacts.
Module TT := IVPair.TryTwo.
Module SV := IVPair.ServeTwo.
Module TC := IVPair.TcpTwo.

Lemma open_quit w c : TT.Open_ctl (o_or w c) -> quit w (Up c) Back = false.
Proof. intros (_ & A & B). cbn [quit]. unfold no_more. now rewrite A, B. Qed.
Lemma calm_of w : (forall k, seen (o_ev w k) = EOpen) -> (forall k, k_gone (s_ctl (side_o w k)) = false /\ k_ling (s_ctl (side_o w k)) = false) -> (forall c, TT.Open_ctl (o_or w c)) -> (forall u, In u (m_cs (o_px w)) -> ~ Over u) -> Calm w.
Proof.
  intros A B C D. split; [exact A| |intros c u U; exact (D u (nth_error_In _ _ U))].
  intros [j|c] [Q|Q]; cbn [back] in Q; [destruct (B j)|destruct (B j)|destruct (C c) as (? & ? & _)|destruct (C c) as (? & ? & _)]; congruence.
Qed.

(** ** What the notes say, for both *)
Section NOTES.
Variables (rd : nat -> reading) (cd1 cd2 : code) (hostv : bytes) (h : nat -> oworld) (M : nat) (a : nat -> nat -> nat) (g : nat -> lworld) (N : nat) (f : nat -> nat).
Hypotheses (G : lhist rd cd1 cd2 hostv g N) (Al : Along h M a g N f) (Op : forall c, TT.Open_ctl (o_or (h M) c)).
Variable P : list deal -> list entry -> Prop.
Hypothesis Bk : forall L T, trun cd1 (ReqLineStep.zs hostv) (o_px (h M)) L T -> P L T.
Lemma last_is : l_w (g N) = h M. Proof. rewrite <- (al_end _ _ _ _ _ _ Al). exact (al_same _ _ _ _ _ _ Al M (le_n M)). Qed.
Lemma open_at n c : n <= N -> quit (l_w (g n)) (Up c) Back = false.
Proof.
  intros L. destruct (quit (l_w (g n)) (Up c) Back) eqn:Q; [|reflexivity]. pose proof (quit_later _ _ _ _ _ _ G (Up c) Back n N L (le_n N) Q) as Z. rewrite last_is, (open_quit _ c (Op c)) in Z. discriminate Z.
Qed.
Lemma at_last c j k m q : (forall L T, P L T -> In (End c j k m q) T) -> exists y, In (NtEnd c j k m q y) (l_log (g N)) /\ (q = FAgain -> y = Some (Stopped Cut)) /\ (q = FDone -> y = None).
Proof.
  intros I. destruct (log_book _ _ _ _ _ _ N G (le_n N)) as (L & T & R & B). rewrite last_is in R. destruct (proj1 (B _ _ _ _ _) (I L T (Bk L T R))) as (y & J). exists y. split; [exact J|].
  split; intros ->; [exact (again_cut _ _ _ _ _ _ G N c j k m y (le_n N) J (open_at N c (le_n N)))|exact (done_plain _ _ _ _ _ _ G N c j k m y (le_n N) J (open_at N c (le_n N)))].
Qed.
(** An attempt that was given up has its note at the moment [n] when its client
    has another connection. *)
Lemma at_moment n c j k m x d : n <= M -> Tried (o_px (h n)) c j k m -> q_tx (m_cl (o_px (h n)) k) = Some x -> X.tx_on (Some x) = Some d -> d <> c -> (forall L T, P L T -> In (End c j k m FAgain) T) ->
  In (NtEnd c j k m FAgain (Some (Stopped Cut))) (l_log (g (f n))).
Proof.
  intros L T Ex Ed Nd I. assert (Lf : f n <= N) by (rewrite <- (al_end _ _ _ _ _ _ Al); exact (al_order _ _ _ _ _ _ Al n M L (le_n M))). pose proof (al_same _ _ _ _ _ _ Al n L) as E.
  destruct (noted_at _ _ _ _ _ _ G (f n) c j k m Lf) as (q & y & J); [rewrite E; exact T|rewrite E; intros (Q & _); rewrite Ex in Q; congruence|].
  destruct (at_last _ _ _ _ _ I) as (y' & J' & _). pose proof (one_note _ _ _ _ _ _ G _ _ _ _ _ _ _ _ _ _ _ _ Lf (le_n N) J J') as ->.
  now rewrite (again_cut _ _ _ _ _ _ G _ _ _ _ _ _ Lf J (open_at _ c Lf)) in J.
Qed.
End NOTES.

(** Whoever ends in the state [w], in which no origin has closed: an attempt
    that ended because its connection did, did so for the path. *)
Definition Only_cut (rd : nat -> reading) (cd1 cd2 : code) (w : oworld) : Prop := forall g N c j k m f z, lhist rd cd1 cd2 hostb g N -> l_w (g N) = w -> In (NtEnd c j k m f (Some (Stopped z))) (l_log (g N)) -> z = Cut.
Lemma only_cut rd cd1 cd2 w : (forall c, TT.Open_ctl (o_or w c)) -> Only_cut rd cd1 cd2 w.
Proof. intros O g N c j k m f z G E I. refine (must_cut _ _ _ _ _ _ G N c j k m f z (le_n N) I _). rewrite E. exact (open_quit _ _ (O c)). Qed.

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation rfc := (fun k : nat => by_rfc (cw ro lv)).

(** ** The HEAD and the POST that are tried twice (D2-B) *)
Lemma ready_kept w k G : Basic_o cdp cdr hostb (shown w) -> TC.Kept_one w k G -> TT.Ready w (TC.kept_or k G).
Proof.
  intros Bw [K1 K2 K3 K4 K5 K6 K7 K8 (l & K9 & K10)]. split; [exact K1|exact K2|exact K8| |].
  - intros [|j]; [exact K5|]. rewrite (proj2 (K7 (S j) ltac:(discriminate))). reflexivity.
  - apply (sendable_sized cdp cdr hostb cdp_contracts (shown w) C2.host_ok Bw). intros c u j a i x U A W Q. cbn [shown w_px] in *. rewrite K1 in U. rewrite K8 in W. destruct c as [|c]; [|destruct c; discriminate U]. injection U as <-. destruct j as [|j]; [|destruct j; discriminate A]. injection A as <-. injection W as <-.
    unfold side_o in K9. rewrite K9 in Q. injection Q as <-. intros Z. congruence.
Qed.
Theorem retry_there : exists h m p M, phist_o rfc cdp cdr hostb h M /\ m <= p /\ p <= M /\
  (* all that [retry_beside] says *)
  (forall L T, trun cdp zsb (o_px (h M)) L T -> TT.Beside h m M L T) /\
  (* at [m], of what was written on connection 0 only the first request was read *)
  (wrote (h m) (Up 0) Front = len (up1 ++ up1) /\ took (h m) (Up 0) Back = len up1) /\
  Only_cut rfc cdp cdr (h M) /\
  forall a, Timetable h M a -> exists g N f, lhist rfc cdp cdr hostb g N /\ Along h M a g N f /\
    In (NtEnd 0 1 1 0 FAgain (Some (Stopped Cut))) (l_log (g (f m))) /\
    (tx_of (h p) 4 = Some (X.Tx 0 up2 0 (X.THead 1 true)) /\ l_sent (g (f p)) 4 = false /\ l_saw (g (f p)) 4 = false) /\
    In (NtEnd 1 0 1 0 FDone None) (l_log (g N)) /\ In (NtEnd 1 1 4 0 FAgain (Some (Stopped Cut))) (l_log (g N)).
Proof.
  destruct (TC.kept_one ro lv) as (h0 & M0 & k & G & H0 & K0). pose proof (ready_kept _ _ _ (outer_base _ _ _ _ _ _ M0 H0 (le_n _)) K0) as Y. destruct K0 as [K1 K2 K3 K4 K5 K6 K7 _ _].
  destruct (TT.retry_after ro lv h0 M0 _ k G H0 Y eq_refl K3 K7 ltac:(rewrite K4; reflexivity)) as (h & m & p & M & H & Lm & B & [(O1 & O2) Ost (F1 & F2) (P1 & P2) Q1 Q2 Q3 Q4 Q5]).
  exists h, m, p, M. do 4 (split; [assumption|]).
  assert (C0 : nth_error (m_cs (o_px (h m))) 0 = Some TT.conn0).
  { destruct (TF.world_book _ _ _ _ (outer_base _ _ _ _ _ _ M H (le_n _))) as (L & T & R). exact (proj1 (proj1 (proj2 (B L T R)))). }
  split.
  { split; [cbn [wrote]; unfold con_o; rewrite C0; reflexivity|]. cbn [took]. rewrite Ost, (K2 0). unfold NgxSide.read_to, TC.kept_or. cbn [s_got s_octs]. rewrite K3. vm_compute. reflexivity. }
  split; [exact (only_cut _ _ _ _ Q4)|].
  assert (Ca : Calm (h M)).
  { apply calm_of; [exact Q1| |exact Q4|].
    - intros j. destruct (Nat.eq_dec j 0) as [->|Nj]; [rewrite Q3, K6; split; reflexivity|destruct (Q2 j Nj) as (? & ? & _); auto].
    - rewrite Q5. intros u [<-|[<-|[<-|[]]]] (O & (R & _)); [discriminate R|discriminate R|discriminate O]. }
  intros a Ti. destruct (lift_at _ _ _ _ h M a H Ca Ti) as (g & N & f & Hg & Al). exists g, N, f. split; [exact Hg|]. split; [exact Al|].
  pose proof (at_last _ _ _ _ h M a g N f Hg Al Q4 _ B) as La. split; [|split; [|split]].
  - refine (at_moment _ _ _ _ h M a g N f Hg Al Q4 _ B m 0 1 1 0 _ 1 Lm _ F1 eq_refl ltac:(discriminate) _).
    + exists TT.conn0, TT.a_again. rewrite F2. repeat split. exact C0.
    + intros L T Be. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 Be)))))).
  - split; [exact P1|]. split; [exact (al_sent _ _ _ _ _ _ Al p 4 _ O2 P1 ltac:(discriminate) eq_refl)|exact (al_saw _ _ _ _ _ _ Al p 4 O2)].
  - destruct (La 1 0 1 0 FDone) as (y & J & _ & Z); [intros L T Be; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 Be)))))))|]. now rewrite (Z eq_refl) in J.
  - destruct (La 1 1 4 0 FAgain) as (y & J & Z & _); [intros L T Be; destruct Be as (_ & _ & _ & (_ & _ & _ & E & _) & _); exact E|]. now rewrite (Z eq_refl) in J.
Qed.

(** ** The origin that answers early and reads on (D2-C1) *)
Theorem serve_there : exists h m1 m2 M, phist_o rfc cdp cds hostb h M /\ m1 <= m2 /\ m2 <= M /\
  (* all that [serve_beside] says *)
  (forall L T, trun cdp zsb (o_px (h M)) L T -> SV.Late h m1 m2 M L T) /\
  (* what was written on connection 0, and what was read of it *)
  (wrote (h m1) (Up 0) Front = len up2 /\ took (h m1) (Up 0) Back = len upart /\ len up2 = S (len upart)) /\
  (wrote (h m2) (Up 0) Front = len (up2 ++ up1) /\ took (h m2) (Up 0) Back = len upart) /\
  Only_cut rfc cdp cds (h M) /\
  forall a, Timetable h M a -> exists g N f, lhist rfc cdp cds hostb g N /\ Along h M a g N f /\
    In (NtEnd 0 1 2 0 FAgain (Some (Stopped Cut))) (l_log (g (f m2))) /\ In (NtEnd 1 0 2 0 FDone None) (l_log (g N)).
Proof.
  destruct (SV.serve_told ro lv) as (h & m1 & m2 & M & H & L1 & L2 & B & [Rd (F1 & F2) Q1 Q2 Q4 Q5]). exists h, m1, m2, M. do 4 (split; [assumption|]).
  assert (Cs : nth_error (m_cs (o_px (h m1))) 0 = Some SV.kept0 /\ nth_error (m_cs (o_px (h m2))) 0 = Some SV.conn0 /\ o_or (h m2) 0 = o_or (h m1) 0).
  { destruct (TF.world_book _ _ _ _ (outer_base _ _ _ _ _ _ M H (le_n _))) as (L & T & R). destruct (B L T R) as (_ & (_ & _ & C1 & _) & (C2_ & _ & _ & E & _) & _). auto. }
  destruct Cs as (C1 & C2_ & E). split; [|split].
  { split; [cbn [wrote]; unfold con_o; rewrite C1; reflexivity|]. split; [cbn [took]; rewrite <- E, Rd; apply Nat2Z.id|vm_compute; reflexivity]. }
  { split; [cbn [wrote]; unfold con_o; rewrite C2_; reflexivity|]. cbn [took]. rewrite Rd. apply Nat2Z.id. }
  split; [exact (only_cut _ _ _ _ Q4)|].
  assert (Ca : Calm (h M)).
  { apply calm_of; [exact Q1|intros j; destruct (Q2 j) as (? & ? & _); auto|exact Q4|]. rewrite Q5. intros u [<-|[<-|[]]] (O & (R & _)); [discriminate R|discriminate O]. }
  intros a Ti. destruct (lift_at _ _ _ _ h M a H Ca Ti) as (g & N & f & Hg & Al). exists g, N, f. split; [exact Hg|]. split; [exact Al|]. split.
  - refine (at_moment _ _ _ _ h M a g N f Hg Al Q4 _ B m2 0 1 2 0 _ 1 L2 _ F1 eq_refl ltac:(discriminate) _).
    + exists SV.conn0, SV.a_lost. rewrite F2. repeat split. exact C2_.
    + intros L T La. destruct La as (_ & _ & (_ & _ & _ & _ & _ & I & _) & _). exact I.
  - destruct (at_last _ _ _ _ h M a g N f Hg Al Q4 _ B 1 0 2 0 FDone) as (y & J & _ & Z); [intros L T La; destruct La as (_ & _ & (_ & _ & _ & _ & _ & _ & I) & _); exact I|]. now rewrite (Z eq_refl) in J.
Qed.
End WIT.
