(** * HS-IV-L C: one client run across a whole pipeline of response groups

    HS232 ([HSTrack.group_run]) tracks **one** response group along a run.
    What it does not give is the hand-off: the state at which that group is
    finished and the client stands at the next group's first octet, which
    is what lets the same argument run again for the next request.  This
    file supplies the hand-off ([group_hand]) and iterates it along a
    sequence of groups ([groups_run]): each request's records are its own
    group, in order, up to runs of spaces.

    Two small facts about records are proved on the way and are worth
    having on their own: the owner index never goes backwards along a run
    ([owner_mono]), and records already under an earlier request are never
    touched again ([got_keeps]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** The owner index and old records *)

Lemma owner_step c k k2 : KRun c cfresh k -> KStep c k k2 -> c_owner k <= c_owner k2.
Proof.
  intros R0 S0.
  assert (Lk : length (c_wait k) <= length (c_sent k)).
  { destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv c) R0)) as (done & Wd).
    rewrite Wd, length_app. lia. }
  destruct S0 as [y ? ?|e0 ? ?|q0 u cl ? ? ? ? ? J|v u ? ?|q0 os0 r0 x0 k0 ? Ew0 Cs Ff|q0 os0 r0 x0 k0 ? Ew0 Cs Ff|q0 os0 st x0 ? Ew0 ? ?|n0 ? Ew0 ? ?|?|];
    unfold c_owner in *; cbn [c_sent c_wait length] in *; try lia.
  - rewrite !length_app. cbn [length]. lia.
  - rewrite Ew0 in Lk |- *. cbn [length] in Lk |- *. lia.
  - destruct (interim_up (offers_upgrade q0) st); cbn [c_sent c_wait] in *;
      rewrite Ew0 in Lk |- *; cbn [length] in Lk |- *; lia.
Qed.

Lemma owner_mono c k k' : KRun c cfresh k -> KRun c k k' -> c_owner k <= c_owner k'.
Proof.
  intros R0 R. induction R as [|k2 k3 R IH S0]; [lia|].
  refine (Nat.le_trans _ _ _ IH (owner_step c k2 k3 _ S0)).
  exact (krun_trans _ _ _ _ R0 R).
Qed.

Lemma got_keeps_step c k k2 i : KStep c k k2 -> i < c_owner k -> got_of i (c_got k2) = got_of i (c_got k).
Proof.
  intros S0 Hi.
  destruct S0 as [y ? ?|e0 ? ?|q0 u cl ? ? ? ? ? J|v u ? ?|q0 os0 r0 x0 k0 ? Ew0 Cs Ff|q0 os0 r0 x0 k0 ? Ew0 Cs Ff|q0 os0 st x0 ? Ew0 ? ?|n0 ? Ew0 ? ?|?|];
    cbn [c_got]; try reflexivity.
  - rewrite got_of_snoc. replace (Nat.eqb (c_owner k) i) with false by (symmetry; apply Nat.eqb_neq; lia).
    apply app_nil_r.
  - rewrite got_of_snoc. replace (Nat.eqb (c_owner k) i) with false by (symmetry; apply Nat.eqb_neq; lia).
    apply app_nil_r.
  - destruct (interim_up (offers_upgrade q0) st); reflexivity.
Qed.

Lemma got_keeps c k k' i : KRun c cfresh k -> KRun c k k' -> i < c_owner k -> got_of i (c_got k') = got_of i (c_got k).
Proof.
  intros R0 R Hi. induction R as [|k2 k3 R IH S0]; [reflexivity|].
  rewrite <- IH. apply (got_keeps_step c k2 k3 i S0).
  refine (Nat.lt_le_trans _ _ _ Hi _). exact (owner_mono c k k2 R0 R).
Qed.

(** A record never sits above the owner index: [HFClientConn.KInv]'s
    [ki_owns] already says so, so "nothing recorded yet above this
    request" need not be assumed. *)
Lemma got_above c k i : KRun c cfresh k -> c_owner k < i -> got_of i (c_got k) = [].
Proof.
  intros R Lt. destruct (got_of i (c_got k)) as [|r l] eqn:E; [reflexivity|exfalso].
  assert (I0 : In r (got_of i (c_got k))) by (rewrite E; left; reflexivity).
  apply in_got_of in I0.
  destruct (ki_owns _ _ (krun_inv _ _ _ (cfresh_inv c) R) _ _ I0) as (_ & Le). lia.
Qed.

(** ** The hand-off

    [ChainAt] is [HSTrack.GroupAt] with the hand-off written into its first
    disjunct: once the group is finished, the state at which it was
    finished is kept as a witness, with where the client stands there and
    with the next request's records still empty.  That disjunct survives
    any later step without a case analysis, which is what makes iterating
    the argument cheap. *)
Definition ChainAt (c : ccfg) (k : cconn) (q : request) (os : list request) (ws : list response) (z : bytes) (h : conn) (k2 : cconn) : Prop :=
  (exists k1 y os1, KRun c k k1 /\ KRun c k1 k2 /\ c_in k1 = z ++ y /\ c_wait k1 = os ++ os1 /\
     c_owner k1 = S (c_owner k) /\ Forall2 rsp_sim ws (got_of (c_owner k) (c_got k1)) /\
     got_of (c_owner k1) (c_got k1) = [])
  \/ (exists ws1 ws2 w2 y os2, ws = ws1 ++ ws2 /\ Forall2 rsp_sim ws1 (got_of (c_owner k) (c_got k2)) /\
        c_in k2 = w2 ++ (z ++ y) /\ Wrote (req_method q) (offers_upgrade q) ws2 w2 false h /\
        c_wait k2 = q :: (os ++ os2) /\ c_owner k2 = c_owner k /\
        got_of (S (c_owner k)) (c_got k2) = []).

Theorem group_hand c k k' q os ws w z h : KRun c cfresh k ->
  c_wait k = q :: os -> c_in k = w ++ z -> Wrote (req_method q) (offers_upgrade q) ws w false h ->
  got_of (c_owner k) (c_got k) = [] -> KRun c k k' -> c_owner k < c_owner k' ->
  exists k1 y os1, KRun c k k1 /\ KRun c k1 k' /\ c_in k1 = z ++ y /\ c_wait k1 = os ++ os1 /\
    c_owner k1 = S (c_owner k) /\ Forall2 rsp_sim ws (got_of (c_owner k) (c_got k1)) /\
    got_of (c_owner k1) (c_got k1) = [].
Proof.
  intros R0 Ew Ex W G0 R Lt.
  assert (Ch : ChainAt c k q os ws z h k').
  { clear Lt. induction R as [|k2 k3 R IH S0].
    - right. exists [], ws, w, [], []. rewrite !app_nil_r.
      split; [reflexivity|]. split; [rewrite G0; constructor|].
      split; [exact Ex|]. split; [exact W|]. split; [exact Ew|].
      split; [reflexivity|]. exact (got_above c k _ R0 (Nat.lt_succ_diag_r _)).
    - assert (Lk2 : length (c_wait k2) <= length (c_sent k2)).
      { destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv c) (krun_trans _ _ _ _ R0 R))) as (done & Wd).
        rewrite Wd, length_app. lia. }
      destruct IH as [(k1 & y & os1 & R1 & R2 & Ei1 & Ew1 & Eo1 & Fa1 & G1)|
                      (ws1 & ws2 & w2 & y & os2 & Ews & Fa & Ei & Wt & Ewt & Eo & G2)].
      + (* already handed off: the witness carries over unchanged *)
        left. exists k1, y, os1. split; [exact R1|]. split; [exact (KR_step _ _ _ _ R2 S0)|].
        split; [exact Ei1|]. split; [exact Ew1|]. split; [exact Eo1|]. split; [exact Fa1|exact G1].
      + (* still reading the group *)
        destruct (wrote_front q ws2 w2 h Wt) as (r0 & ws0 & u & w0 & k0 & Ews2 & Ew2 & U & Wf).
        pose proof (KR_step _ _ _ _ R S0) as R3.
        destruct S0 as [y0 ? ?|e0 ? ?|q0 u1 cl ? ? ? ? ? J|v u1 ? ?|q0 os0 r1 x0 k1b ? Ew0 Cs Ff|q0 os0 r1 x0 k1b ? Ew0 Cs Ff|q0 os0 st x0 ? Ew0 Cr Sk|n0 ? Ew0 ? ?|?|].
        * (* K_arrive *)
          right. exists ws1, ws2, w2, (y ++ y0), os2. split; [exact Ews|]. split; [cbn [c_got]; exact Fa|].
          split; [cbn [c_in]; rewrite Ei, !app_assoc; reflexivity|]. split; [exact Wt|].
          split; [cbn [c_wait]; exact Ewt|]. split; [unfold c_owner in *; cbn [c_sent c_wait]; exact Eo|].
          cbn [c_got]. exact G2.
        * (* K_end *)
          right. exists ws1, ws2, w2, y, os2. split; [exact Ews|]. split; [cbn [c_got]; exact Fa|].
          split; [cbn [c_in]; exact Ei|]. split; [exact Wt|].
          split; [cbn [c_wait]; exact Ewt|]. split; [unfold c_owner in *; cbn [c_sent c_wait]; exact Eo|].
          cbn [c_got]. exact G2.
        * (* K_start: the new request joins the queue behind this one *)
          right. exists ws1, ws2, w2, y, (os2 ++ [q0]). split; [exact Ews|]. split; [cbn [c_got]; exact Fa|].
          split; [cbn [c_in]; exact Ei|]. split; [exact Wt|].
          split; [cbn [c_wait]; rewrite Ewt; cbn [app]; rewrite app_assoc; reflexivity|].
          split; [unfold c_owner in *; cbn [c_sent c_wait] in *; rewrite !length_app; cbn [length]; lia|].
          cbn [c_got]. exact G2.
        * (* K_write *)
          right. exists ws1, ws2, w2, y, os2. split; [exact Ews|]. split; [cbn [c_got]; exact Fa|].
          split; [cbn [c_in]; exact Ei|]. split; [exact Wt|].
          split; [cbn [c_wait]; exact Ewt|]. split; [unfold c_owner in *; cbn [c_sent c_wait]; exact Eo|].
          cbn [c_got]. exact G2.
        * (* K_interim: not the last response of the group *)
          rewrite Ewt in Ew0. assert (Eqq : q0 = q) by congruence. subst q0.
          rewrite Ei, Ew2 in Cs.
          destruct (front_read (c_role c) (c_end k2) _ u r0 k0 (w0 ++ (z ++ y)) ((u ++ w0) ++ (z ++ y)) [] r1 x0 k1b U
                      ltac:(rewrite app_nil_r, app_assoc; reflexivity) Cs) as (Sm & Ez & _).
          rewrite app_nil_r in Ez. subst x0.
          rewrite (is_final_sim q _ _ Sm), Ff in Wf.
          right. exists (ws1 ++ [r0]), ws0, w0, y, os2.
          split; [rewrite Ews, Ews2, <- app_assoc; reflexivity|].
          split; [cbn [c_got]; rewrite got_of_snoc, Eo, Nat.eqb_refl;
                  apply Forall2_app; [exact Fa|constructor; [exact Sm|constructor]]|].
          split; [cbn [c_in]; reflexivity|]. split; [exact Wf|].
          split; [cbn [c_wait]; exact Ewt|]. split; [unfold c_owner in *; cbn [c_sent c_wait]; exact Eo|].
          cbn [c_got]. rewrite got_of_snoc, Eo.
          replace (Nat.eqb (c_owner k) (S (c_owner k))) with false by (symmetry; apply Nat.eqb_neq; lia).
          rewrite app_nil_r. exact G2.
        * (* K_final: the group is finished here, and this is the hand-off *)
          rewrite Ewt in Ew0. assert (Eqq : q0 = q) by congruence. assert (Eos : os0 = os ++ os2) by congruence. subst q0 os0.
          rewrite Ei, Ew2 in Cs.
          destruct (front_read (c_role c) (c_end k2) _ u r0 k0 (w0 ++ (z ++ y)) ((u ++ w0) ++ (z ++ y)) [] r1 x0 k1b U
                      ltac:(rewrite app_nil_r, app_assoc; reflexivity) Cs) as (Sm & Ez & _).
          rewrite app_nil_r in Ez.
          rewrite (is_final_sim q _ _ Sm), Ff in Wf. destruct Wf as (-> & ->).
          left. exists (mkCconn (c_all k2) x0 (c_end k2) (c_sent k2) (os ++ os2) (c_got k2 ++ [(c_owner k2, r1)]) (c_out k2) (c_left k2)
                         (match k1b with CKeep => after_final q (c_mode k2) | CClose => MClosed | CTunnel => MSwitched end)), y, os2.
          split; [exact R3|]. split; [apply KR_here|].
          split; [cbn [c_in]; rewrite <- Ez; cbn [app]; reflexivity|].
          split; [cbn [c_wait]; reflexivity|].
          split; [unfold c_owner in *; cbn [c_sent c_wait] in *;
                  rewrite Ewt in Lk2, Eo; cbn [length] in Lk2, Eo;
                  rewrite length_app in Lk2, Eo |- *; lia|].
          split.
          { cbn [c_got]. rewrite got_of_snoc, Eo, Nat.eqb_refl, Ews, Ews2.
            apply Forall2_app; [exact Fa|constructor; [exact Sm|constructor]]. }
          cbn [c_got]. rewrite got_of_snoc, Eo.
          unfold c_owner in *. cbn [c_sent c_wait].
          rewrite Ewt in Lk2, Eo. cbn [length] in Lk2, Eo. rewrite length_app in Lk2, Eo |- *.
          replace (length (c_sent k2) - (length os + length os2))
            with (S (length (c_sent k) - length (c_wait k))) by lia.
          replace (Nat.eqb (length (c_sent k) - length (c_wait k)) (S (length (c_sent k) - length (c_wait k)))) with false
            by (symmetry; apply Nat.eqb_neq; lia).
          rewrite app_nil_r. exact G2.
        * (* K_skip: unreachable inside a written group *)
          exfalso. rewrite Ei, Ew2 in Cr. rewrite Ewt in Ew0. assert (Eqq : q0 = q) by congruence. subst q0.
          refine (group_no_skip (c_role c) (c_end k2) q ws2 w2 h (z ++ y) Wt _). rewrite Ew2. exact Cr.
        * (* K_extra: needs an empty queue *)
          exfalso. rewrite Ewt in Ew0. discriminate Ew0.
        * (* K_quiet *)
          right. exists ws1, ws2, w2, y, os2. split; [exact Ews|]. split; [cbn [c_got]; exact Fa|].
          split; [cbn [c_in]; exact Ei|]. split; [exact Wt|].
          split; [cbn [c_wait]; exact Ewt|]. split; [unfold c_owner in *; cbn [c_sent c_wait]; exact Eo|].
          cbn [c_got]. exact G2.
        * (* K_close *)
          right. exists ws1, ws2, w2, y, os2. split; [exact Ews|]. split; [cbn [c_got]; exact Fa|].
          split; [cbn [c_in]; exact Ei|]. split; [exact Wt|].
          split; [cbn [c_wait]; exact Ewt|]. split; [unfold c_owner in *; cbn [c_sent c_wait]; exact Eo|].
          cbn [c_got]. exact G2. }
  destruct Ch as [Hd|(ws1 & ws2 & w2 & y & os2 & _ & _ & _ & _ & _ & Eo & _)]; [exact Hd|exfalso; lia].
Qed.

(** ** A pipeline of groups

    [WroteSeq qs wss w h] says that [w] is the groups [wss] written, in
    order, for the requests [qs]. *)
Fixpoint WroteSeq (qs : list request) (wss : list (list response)) (w : bytes) : Prop :=
  match qs, wss with
  | [], [] => w = []
  | q :: qs', ws :: wss' => exists w1 w2 h, w = w1 ++ w2 /\ Wrote (req_method q) (offers_upgrade q) ws w1 false h /\ WroteSeq qs' wss' w2
  | _, _ => False
  end.

(** Each group picks its own end ([h]), so a pipeline may keep the
    connection after one group and close after another; this is also what
    [HFMulti.GTexts] allows, and the two agree. *)
Lemma wrote_seq_snoc qs rs v q ws w h : WroteSeq qs rs v -> Wrote (req_method q) (offers_upgrade q) ws w false h ->
  WroteSeq (qs ++ [q]) (rs ++ [ws]) (v ++ w).
Proof.
  revert rs v. induction qs as [|q0 qs IH]; intros rs v S0 W.
  - destruct rs as [|ws0 rs]; [|destruct S0]. cbn in S0. subst v. cbn [app].
    exists w, [], h. rewrite app_nil_r. split; [reflexivity|]. split; [exact W|reflexivity].
  - destruct rs as [|ws0 rs]; [destruct S0|].
    destruct S0 as (w1 & w2 & h0 & -> & W1 & S1). cbn [app].
    exists w1, (w2 ++ w), h0. split; [rewrite app_assoc; reflexivity|].
    split; [exact W1|exact (IH rs w2 S1 W)].
Qed.

Corollary gtexts_wrote_seq qs rs v : GTexts qs rs v -> WroteSeq qs rs v.
Proof.
  induction 1 as [|qs rs v q ws w h G IH W]; [reflexivity|].
  exact (wrote_seq_snoc _ _ _ _ _ _ _ IH W).
Qed.

(** HS-O48b-1 along a pipeline: for every request whose group the client
    has passed, the records under that request are that request's own
    group, in order, up to runs of spaces.  Nothing is quantified over the
    states in between. *)
Theorem groups_run c k k' qs wss os' w z : KRun c cfresh k ->
  c_wait k = qs ++ os' -> c_in k = w ++ z -> WroteSeq qs wss w ->
  got_of (c_owner k) (c_got k) = [] -> KRun c k k' ->
  forall j ws, nth_error wss j = Some ws -> c_owner k + j < c_owner k' ->
    Forall2 rsp_sim ws (got_of (c_owner k + j) (c_got k')).
Proof.
  revert wss os' w z k. induction qs as [|q qs IH]; intros wss os' w z k R0 Ew Ex Wq G0 R j ws Ej Lt.
  - destruct wss as [|ws0 wss]; [destruct j; discriminate Ej|destruct Wq].
  - destruct wss as [|ws0 wss]; [destruct j; discriminate Ej|].
    destruct Wq as (w1 & w2 & h & Ewq & W1 & Wq').
    cbn [app] in Ew. rewrite Ewq, <- app_assoc in Ex.
    destruct j as [|j].
    + cbn [nth_error] in Ej. assert (Ew0 : ws = ws0) by congruence. subst ws.
      rewrite Nat.add_0_r in Lt |- *.
      exact (group_run_passed c k k' q (qs ++ os') ws0 w1 (w2 ++ z) h R0 Ew Ex W1 G0 R Lt).
    + cbn [nth_error] in Ej.
      assert (Lt0 : c_owner k < c_owner k') by lia.
      destruct (group_hand c k k' q (qs ++ os') ws0 w1 (w2 ++ z) h R0 Ew Ex W1 G0 R Lt0)
        as (k1 & y & os1 & R1 & R2 & Ei1 & Ew1 & Eo1 & _ & G1).
      rewrite <- Nat.add_succ_comm, <- Eo1.
      refine (IH wss (os' ++ os1) w2 (z ++ y) k1 (krun_trans _ _ _ _ R0 R1) _ _ Wq' G1 R2 j ws Ej _).
      * rewrite Ew1, <- app_assoc. reflexivity.
      * rewrite Ei1, app_assoc. reflexivity.
      * rewrite Eo1. lia.
Qed.

(** The same, stated on [HFMulti.GTexts] itself. *)
Corollary groups_run_gtexts c k k' qs wss os' w z : KRun c cfresh k ->
  c_wait k = qs ++ os' -> c_in k = w ++ z -> GTexts qs wss w ->
  got_of (c_owner k) (c_got k) = [] -> KRun c k k' ->
  forall j ws, nth_error wss j = Some ws -> c_owner k + j < c_owner k' ->
    Forall2 rsp_sim ws (got_of (c_owner k + j) (c_got k')).
Proof.
  intros R0 Ew Ex G G0 R. exact (groups_run c k k' qs wss os' w z R0 Ew Ex (gtexts_wrote_seq _ _ _ G) G0 R).
Qed.
