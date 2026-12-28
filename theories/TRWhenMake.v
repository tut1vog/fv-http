(** * SD-TR: the candidate where the gateway makes representations

    On the executions of [TRMake] the origin answers in order
    ([make_hop]), nothing is sent twice ([make_once]) and what is settled
    on is sent in the same step ([make_told]).  [make_two]: the candidate
    [TRWhen.Sync2] and [TRSync.Sync] say the same of every history. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRMake TRSync TRSyncMake TRApart TRWhen.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Lemma repeats_cut e e' : Repeats (e ++ e') -> Repeats e \/ Repeats e' \/ exists i c x n c' x' n', In (Copy i c x n) e /\ In (Copy i c' x' n') e'.
Proof.
  intros (e1 & e2 & e3 & i & c & x & n & x' & n' & E & L). symmetry in E. apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]).
  - right. left. exists l, e2, e3, i, c, x, n, x', n'. auto.
  - destruct l as [|y l]; cbn [app] in E2; [right; left; exists [], e2, e3, i, c, x, n, x', n'; auto|]. injection E2 as <- E2. symmetry in E2. apply app_eq_app in E2 as (l' & [[E3 E4]|[E3 E4]]).
    + destruct l' as [|y l']; cbn [app] in E4.
      * right. right. exists i, c, x, n, c, x', n'. subst e e'. split; [apply in_elt|now left].
      * injection E4 as <- E4. left. subst e l. exists e1, e2, l', i, c, x, n, x', n'. auto.
    + right. right. exists i, c, x, n, c, x', n'. subst e'. rewrite E1. split; [apply in_elt|]. apply in_elt.
Qed.
Ltac pick := repeat match goal with I : _ \/ _ |- _ => destruct I as [I|I] | I : False |- _ => destruct I | I : _ = _ |- _ => discriminate I end.
Section System.
Variables (jobs : list request) (site : request -> response) (able : request -> response -> op -> response -> Prop).
Hypothesis P : Proper jobs site.
Local Abbreviation Realizes := (TRMake.Realizes jobs site able).
Local Abbreviation done_conv := (TRMake.done_conv jobs site).
(** The origin of this domain answers in order, read or not. *)
Theorem make_hop e h : Realizes e h -> HopLinked h.
Proof.
  intros R. destruct (realizes_acts _ _ _ P _ _ R) as (s & A & K). exists s. split; [exact (actual_account _ _ A)|]. intros c k (y & x & i & N & O & Si & D). apply D. destruct (Nat.eq_dec c 0) as [->|C]; [|rewrite (other_wire _ _ _ _ _ _ R C) in N; destruct k; discriminate N].
  assert (L : k < x_got e). { assert (Lt : k < len (reads_in (wire 0 h))) by (apply nth_error_Some; now rewrite N). now rewrite (says_reads _ _ _ _ _ R), length_map, length_seq in Lt. }
  rewrite (says_reads _ _ _ _ _ R), nth_error_map, (nth_error_nth' _ 0), seq_nth in N by (rewrite ?length_seq; exact L). injection N as <-. cbn [rd_owner Nat.add] in Si. rewrite (ids_sent _ _ _ _ K) in Si.
  rewrite (ac_gather _ _ _ _ K), (own_ jobs site able P e (shape_of _ _ _ _ _ R) _ L) in O. injection O as <-. exact (nth_error_nth _ _ 0 Si).
Qed.
Lemma copied_given e h i c x n : Realizes e h -> In (Copy i c x n) (deeds h) -> In i (map gv_to (x_given e)).
Proof.
  induction 1 as [|e h m e' R IH St]; [intros []|]. rewrite deeds_app, deeds_one. intros I. apply in_app_or in I as [I|I].
  - specialize (IH I). destruct St; cbn [x_given]; try exact IH. rewrite map_app. apply in_or_app. now left.
  - destruct St; cbn [turn_of tn_acts In] in I; pick. injection I as <- _ _ _. cbn [x_given]. rewrite map_app. apply in_or_app. right. now left.
Qed.
Theorem make_once e h : Realizes e h -> OnceGiven h.
Proof.
  induction 1 as [|e h m e' R IH St]; [intros (e1 & e2 & e3 & i & c & x & n & x' & n' & E & _); destruct e1; discriminate E|]. unfold OnceGiven. rewrite deeds_app, deeds_one. intros Rp. apply repeats_cut in Rp as [Rp|[Rp|(i & c & x & n & c' & x' & n' & I & I')]]; [exact (IH Rp)| |].
  - assert (L : 2 <= len (filter (fun x => match x with Copy _ _ _ _ => true | _ => false end) (tn_acts (turn_of jobs site e m)))).
    { destruct Rp as (e1 & e2 & e3 & i & c & x & n & x' & n' & -> & _). rewrite filter_app. cbn [filter]. rewrite filter_app. cbn [filter]. rewrite length_app. cbn. rewrite length_app. cbn. lia. }
    destruct St; cbn in L; lia.
  - apply (copied_given _ _ _ _ _ _ R) in I. destruct St as [e i0 L N|e L|e L|e g T N L Ab]; cbn [turn_of tn_acts In] in I'; pick. injection I' as <- _ _ _. exact (N I).
Qed.
(** What is settled on here is sent in the same step. *)
Theorem make_told e h v : Realizes e h -> In v (convs h) -> Committed h v.
Proof.
  induction 1 as [|e h m e' R IH St]; [intros []|]. intros I. rewrite convs_app in I. apply in_app_or in I as [I|I]; [apply committed_stays, IH, I|]. pose proof (Re_more _ _ _ _ _ _ _ R St) as R'.
  destruct (realizes_acts _ _ _ P _ _ R') as (s & A & _). destruct St as [e i0 L N|e L|e L|e g T N L Ab]; cbn in I; try contradiction I. destruct I as [<-|[]].
  exists (h ++ [turn_of jobs site e (MGive g)]), [], (convs h), [], s. split; [now rewrite app_nil_r|]. split; [now rewrite convs_app|]. split; [intros w []|]. split; [exact (actual_account _ _ A)|].
  apply (given_placed _ _ _ _ _ g R' _ A). cbn [x_given]. apply in_or_app. right. now left.
Qed.
(** So the candidate changes no verdict here. *)
Theorem make_two e h : Realizes e h -> (Sync2 h <-> Sync h).
Proof.
  intros R. assert (Rl : Real h) by (destruct (realizes_acts _ _ _ P _ _ R) as (s & A & _); now exists s). split; intros S.
  - apply (sync_two _ Rl). split; [exact S|]. intros v I. exact (s2_kind _ S _ (make_told _ _ _ R I)).
  - apply (sync_two _ Rl). split; [exact S|]. split; [exact (make_once _ _ R)|exact (make_hop _ _ R)].
Qed.
End System.
