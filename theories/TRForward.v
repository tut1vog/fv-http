(** * SD-2.0-V: octets really handed on, with an error on either side
      (SD2-49)

    [TRBoth.four_ways] has a gateway that answers by itself.  Here it
    hands on the octets of the origin's response, as they came, over the
    system of [TRCut]: the origin takes [n] octets for every request,
    whatever a request is, and says a response for each.

    - [forwarded]: for every [n] and both ways of the gateway, the
      condition on the way down holds exactly if the response went to the
      right exchange, and the whole exactly if besides [n] is the length
      of the request.
    - [cut_through]: the origin takes one octet too many, everything after
      it is in order, and the client has under its first request octets
      that rest on its second.  The condition on the way down holds: only
      the one on the way up sees this. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXInst HFXOctets HFXPairEx XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRDownEx TRFree TRServe TRServeStay TRReader TRServeEx TRStory TRStoryEx TRMend TRAudit.
From FvHttp Require TRCut.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation la := (len ga).
Local Abbreviation lr := (len ok3).
Local Abbreviation ev := (@ev oct).

Section Forward.
Let job (_ : nat) := qa.
Let txt (_ : nat) := ga.
Let rsp (_ : nat) := ok3_r.
Let rtx (_ : nat) := ok3.
Local Abbreviation cut_ n := (fun _ : nat => n).
Local Abbreviation sys n := (cut_step job txt (cut_ n) rsp rtx).
Local Abbreviation e0 := (TRCut.Ex 0 0 0 0).
Let Rs_ : forall j rest, Resp rlenient false (req_method (job j)) (rtx j ++ rest) (rsp j) rest CKeep := fun _ rest => Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (ok3_text false) rest).
Definition way n : hist := let T := TRCut.turn_of job txt (cut_ n) rsp rtx in [T e0 TRCut.MWrite; T (TRCut.Ex 1 0 0 0) TRCut.MWrite; T (TRCut.Ex 2 0 0 0) TRCut.MTake; T (TRCut.Ex 2 1 0 0) TRCut.MSay; T (TRCut.Ex 2 1 1 0) TRCut.MRead].
Lemma way_run n : n <= la + la -> URun e0 (sys n) (TRCut.Ex 2 1 1 1) (way n).
Proof.
  intros L. unfold way. cbv zeta.
  assert (A : forall e h m e', URun e0 (sys n) e h -> TRCut.Step txt (cut_ n) e m e' -> URun e0 (sys n) e' (h ++ [TRCut.turn_of job txt (cut_ n) rsp rtx e m])) by (intros e h m e' U S; econstructor; [exact U|]; exists m; auto).
  refine (A _ [_; _; _; _] _ _ (A _ [_; _; _] _ _ (A _ [_; _] _ _ (A _ [_] _ _ (A _ [] _ _ _ _) _) _) _) _); [constructor|constructor|constructor|apply TRCut.S_take; exact L|constructor; lia|constructor; lia].
Qed.
(** What was read is put to exchange 0, or to 1; the client reads it for
    its first request. *)
Definition down_ (right : bool) : list ev := let i := if right then 0 else 1 in [ECommit (Open i true None); EPut i (From 0 0) (reply true lr) []; ECommit (Close i); EFile 0 true lr].
Definition whole_ n right : list ev := map EUp (way n) ++ down_ right.
Lemma run_ups n u h : URun e0 (sys n) u h -> Exec framed e0 (sys n) (map EUp h) u.
Proof. induction 1 as [|u h x u' _ IH S]; [constructor|]. rewrite map_app. exact (X_up _ _ _ _ _ _ _ IH S). Qed.
Lemma whole_runs n right : 0 < n -> n <= la + la -> Exec framed e0 (sys n) (whole_ n right) (TRCut.Ex 2 1 1 1).
Proof.
  intros P L. pose proof (way_run n L) as U. destruct (TRCut.follow job txt (cut_ n) rsp rtx (fun _ => ltac:(discriminate)) (fun _ => P) (fun _ => ltac:(vm_compute; lia)) _ _ (proj1 (cut_run _ _ _ _ _ _ _) U)) as (s & I).
  pose proof (actual_laid _ _ (TRCut.in_real _ _ _ _ _ _ I)) as La. unfold whole_, down_. set (i := if right then 0 else 1).
  assert (Y : Exec framed e0 (sys n) (((map EUp (way n) ++ [ECommit (Open i true None)]) ++ [EPut i (From 0 0) (reply true lr) []]) ++ [ECommit (Close i) : ev]) (TRCut.Ex 2 1 1 1)).
  { constructor. constructor; [constructor; exact (run_ups _ _ _ U)|discriminate| |intros v []]. exists s. split; [exact (laid_state _ _ La)|]. rewrite (TRCut.ac_hpos _ _ _ _ _ (TRCut.in_acc _ _ _ _ _ _ I)). vm_compute. lia. }
  exact (X_file framed e0 (sys n) _ _ true lr Y ltac:(vm_compute; reflexivity) : Exec _ _ _ (_ ++ [_]) _).
Qed.
Lemma whole_ups n right : ups (whole_ n right) = way n.
Proof. unfold whole_. rewrite ups_app, ups_all. destruct right; reflexivity. Qed.
Lemma good_state : exists s, laid (way la) = Some s /\ forallb (fun A => match A with [] => false | _ => forallb (Nat.eqb 0) A end) (firstn lr (p_back (st_pipe s 0))) = true.
Proof. eexists. split; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
Theorem forwarded n right : 0 < n -> n <= la + la -> Exec framed e0 (sys n) (whole_ n right) (TRCut.Ex 2 1 1 1) /\
  (Consistent framed (story_of (whole_ n right)) <-> right = true) /\ (CoreN framed (story_of (whole_ n right)) <-> right = true /\ n = la).
Proof.
  intros P L. pose proof (whole_runs n right P L) as X. split; [exact X|].
  assert (D : Consistent framed (story_of (whole_ n right)) <-> right = true). { unfold Consistent. rewrite <- dcb_iff. destruct right; vm_compute; tauto. }
  split; [exact D|]. unfold CoreN. rewrite D, thin_story.
  destruct (exec_laid framed e0 (sys n) (cut_laid job txt (cut_ n) rsp rtx (fun _ => ltac:(discriminate)) (fun _ => P) (fun _ => ltac:(vm_compute; lia))) (cut_quiet job txt (cut_ n) rsp rtx) _ _ X) as (s & s' & La & _).
  rewrite (cut_serve job txt (cut_ n) rsp rtx (fun _ => ltac:(discriminate)) (fun _ => P) (fun _ => ltac:(vm_compute; lia)) Rs_ (fun _ => eq_refl) (fun _ => eq_refl) framed _ _ s X (laid_state _ _ La)). cbn [TRCut.x_took]. unfold TRCut.size, txt. split.
  - intros ((H & _) & ->). split; [reflexivity|exact (H 0 Nat.lt_0_1)].
  - intros (-> & ->). split; [|reflexivity]. split; [reflexivity|]. apply laid_state in La. rewrite whole_ups in La. destruct good_state as (s1 & E1 & G). rewrite La in E1. injection E1 as <-. rewrite forallb_forall in G.
    assert (In_ : forall e, In e (whole_ la true) -> (exists x, e = EUp x) \/ In e (down_ true)) by (intros e I; apply in_app_or in I as [I|I]; [left; apply in_map_iff in I as (x & <- & _); eauto|now right]).
    split; [|split; [|split]].
    + intros i c x bs vs I p A Lp E. destruct (In_ _ I) as [(? & Z)|[Z|[Z|[Z|[Z|[]]]]]]; try discriminate Z. injection Z as <- <- <- <- _. assert (Lq : p < lr) by (replace lr with (len (reply true lr)) by (vm_compute; reflexivity); exact (proj2 Lp)). clear Lp. specialize (G A). rewrite <- (firstn_skipn lr (p_back (st_pipe s 0))) in E.
      assert (Ln : lr <= len (p_back (st_pipe s 0))) by (assert (Q : exists s2, laid (way la) = Some s2 /\ lr <= len (p_back (st_pipe s2 0))) by (eexists; split; [vm_compute; reflexivity|vm_compute; lia]); destruct Q as (s2 & Q & Le); rewrite La in Q; now injection Q as <-).
      rewrite nth_error_app1 in E by (rewrite length_firstn; lia). specialize (G (nth_error_In _ _ E)). destruct A as [|a A]; [discriminate G|]. split; [discriminate|]. intros q J. rewrite forallb_forall in G. symmetry. now apply Nat.eqb_eq, G.
    + intros i o bs vs v I J. destruct (In_ _ I) as [(? & Z)|[Z|[Z|[Z|[Z|[]]]]]]; try discriminate Z. injection Z as _ _ _ <-. destruct J.
    + intros i l c k I. destruct (In_ _ I) as [(? & Z)|[Z|[Z|[Z|[Z|[]]]]]]; discriminate Z.
    + apply (living_by 2); vm_compute; reflexivity.
Qed.
(** One octet too many. *)
Theorem cut_through : let t := whole_ (S la) true in Exec framed e0 (sys (S la)) t (TRCut.Ex 2 1 1 1) /\ Consistent framed (story_of t) /\ ~ CoreN framed (story_of t) /\ exists s, Laid (base (tale_of t)) s /\ Foreign s t.
Proof.
  destruct (forwarded (S la) true ltac:(lia) ltac:(vm_compute; lia)) as (X & D & C). cbv zeta. split; [exact X|]. split; [now apply D|]. split; [intros H; apply C in H as [_ H]; exact (Nat.neq_succ_diag_l _ H)|].
  destruct (exec_laid framed e0 (sys (S la)) (cut_laid job txt (cut_ (S la)) rsp rtx (fun _ => ltac:(discriminate)) (fun _ => Nat.lt_0_succ _) (fun _ => ltac:(vm_compute; lia))) (cut_quiet job txt (cut_ (S la)) rsp rtx) _ _ X) as (s_ & s & _ & L & _).
  exists s. split; [exact L|]. apply laid_state in L. exists 0, 0, true, lr, 0, 0, (repeat 0 la ++ [1]). split; [vm_compute; reflexivity|]. split; [vm_compute; lia|].
  assert (Q : exists s1, laid (base (tale_of (whole_ (S la) true))) = Some s1 /\ nth_error (st_out s1) 0 = Some (0, Some (repeat 0 la ++ [1]))) by (eexists; split; [vm_compute; reflexivity|vm_compute; reflexivity]). destruct Q as (s1 & Q & O). rewrite L in Q. injection Q as <-. split; [exact O|].
  intros [_ H]. specialize (H 1 ltac:(apply in_or_app; right; now left)). discriminate H.
Qed.
End Forward.
