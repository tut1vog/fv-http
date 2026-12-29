(** * SD-2.0-V: witnesses (SD2-42, SD2-43, SD2-45)

    Three questions are answered by computing: what giving up does after a
    message was written whole, and what it does before; what is known when
    messages overlap; what the account says of a refusal that took nothing.

    - [dropped_fine], [dropped_same]: written whole, read or not, then
      given up: nothing is out of step, and all is as if it had been
      closed.  [next_fine]: nor does the next response go wrong.
    - [part_fine]: written in part, given up, and the client claims
      nothing.  [part_claimed]: it takes the part for the whole.
      [into_next]: given up, and the next one's octets are filed under it.
      [too_late]: an octet was misfiled before.
    - [still_caught]: what [TRStoryEx.caught] refuses is still refused.
    - [overlap_covered], [mixed_covered]: two exchanges at once: known of
      each, right in one case and wrong in the other.  [not_covered]:
      two messages at once to one exchange: [Each] has nothing against
      it, and it is not known to be right.
    - [refusal_kept]: refused with input and with none, nothing taken
      either time: told apart, and neither counted as taken. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFSeq HFServerConn HFDuplexEx HFMultiEx HFXRun HFXInst HFXPairEx XOneView TREnd TREndEx TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRJointEx TRSync TRSyncEx TRApart TRWhen TRWhenEx TRCore TRSeven TRDown TRDownEx TRFree TRServe TRServeStay TRReader TRBook TRServeEx TRStory TRStoryEx TRMend TREach.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation n5 := (len ta).
Local Abbreviation ev := (@ev oct).
Local Abbreviation Fine_ d := (Consistent framed (told_ up2 d)).
Ltac cn := unfold Consistent; apply dcb_iff; vm_compute; reflexivity.
Ltac ncn := let H := fresh in intros H; unfold Consistent in H; apply dcb_iff in H; vm_compute in H; discriminate H.
Ltac runs2 := match goal with |- Runs2 ?d => refine (proj1 (goes_exec up2 (proj1 up2_right) d (up_all up2) (up_done up2) (ups_all up2) _)); vm_compute; reflexivity end.
Ltac core2_ := match goal with |- CoreOf up2 ?d => apply (core_by up2 (proj1 up2_right) up2_quiet state2 d laid2 right2) end; [vm_compute; reflexivity|vm_compute; reflexivity|apply (living_by 2); vm_compute; reflexivity].

(** ** A client that reads as it likes *)
Section Lax.
Variable parse : nat -> list oct -> option (bool * nat).
Lemma ups_run (H : hist) : Exec parse 0 (replay H) (map EUp H) (len H).
Proof.
  enough (G : forall n, n <= len H -> Exec parse 0 (replay H) (map EUp (firstn n H)) n) by (rewrite <- (firstn_all H) at 2; now apply G). induction n as [|n IH]; intros L; [constructor|]. destruct (nth_error H n) as [x|] eqn:E; [|apply nth_error_None in E; lia].
  rewrite (firstn_S _ _ _ E), map_app. econstructor; [apply IH; lia|]. split; [exact E|reflexivity].
Qed.
End Lax.
(** It takes all that there is for a final response. *)
Definition to_end (_ : nat) (l : list oct) : option (bool * nat) := match l with [] => None | _ => Some (true, len l) end.
Definition RunsL (d : list ev) : Prop := Exec to_end 0 (replay up2) (up_all up2 ++ d) (len up2).
Lemma lax_exec d : forall t, Exec to_end 0 (replay up2) t (len up2) -> ups t = up2 ->
  (fix go (t d : list ev) : bool := match d with [] => true | e :: d => match e with EUp _ => false | ECommit _ => true
    | EPut _ o bs vs => match vs with [] => true | _ => false end && (0 <? len bs) && match o with Mine => true | From c x => x + len bs <=? p_hpos (st_pipe state2 c) end
    | EFile j f n => (j =? asked (files t)) && match to_end j (skipn (gone (files t)) (bytes_of t)) with Some (g, m) => Bool.eqb g f && (m =? n) | None => false end end && go (t ++ [e]) d end) t d = true -> Exec to_end 0 (replay up2) (t ++ d) (len up2).
Proof.
  induction d as [|e d IH]; intros t X U G; [now rewrite app_nil_r|]. apply andb_true_iff in G as [M G]. change (e :: d) with ([e] ++ d). rewrite app_assoc. destruct e as [x|s|i o bs vs|j f n]; [discriminate M|..].
  - apply IH; [now constructor|rewrite ups_app, U; apply app_nil_r|exact G].
  - destruct vs; [|discriminate M]. cbn [andb] in M. apply andb_true_iff in M as [M1 M2]. apply Nat.ltb_lt in M1. apply IH; [|rewrite ups_app, U; apply app_nil_r|exact G]. constructor; [exact X|destruct bs; [cbn in M1; lia|discriminate]| |intros v []]. destruct o as [c x|]; [|exact Logic.I]. exists state2. rewrite U. split; [exact laid2|now apply Nat.leb_le].
  - apply andb_true_iff in M as [M1 M2]. apply Nat.eqb_eq in M1 as ->. destruct (to_end _ _) as [[g m]|] eqn:P; [|discriminate M2]. apply andb_true_iff in M2 as [M2 M3]. apply eqb_prop in M2 as ->. apply Nat.eqb_eq in M3 as ->. apply IH; [now constructor|rewrite ups_app, U; apply app_nil_r|exact G].
Qed.
Ltac runsl := apply lax_exec; [apply ups_run|apply ups_all|vm_compute; reflexivity].

(** ** Given up after it was all written (SD2-42) *)
Definition d_unread (last : sub) : list ev := [ECommit (Open 0 true (Some (0, 0))); EPut 0 (From 0 0) (reply true n5) []; ECommit last].
Definition d_read (last : sub) : list ev := d_first ++ [ECommit last].
Definition d_later (last : sub) : list ev := d_unread last ++ [EFile 0 true n5].
Theorem dropped_fine : (Runs2 (d_read (Abort 0)) /\ CoreOf up2 (d_read (Abort 0)) /\ Fine_ (d_read (Abort 0))) /\ (Runs2 (d_unread (Abort 0)) /\ CoreOf up2 (d_unread (Abort 0)) /\ Fine_ (d_unread (Abort 0))) /\ (Runs2 (d_later (Abort 0)) /\ Fine_ (d_later (Abort 0))).
Proof. split; [split; [runs2|split; [core2_|cn]]|]. split; [split; [runs2|split; [core2_|cn]]|]. split; [runs2|cn]. Qed.
(** Regression 1: with [Close] in the place of [Abort]. *)
Theorem dropped_same : (CoreOf up2 (d_read (Close 0)) /\ Fine_ (d_read (Close 0))) /\ (CoreOf up2 (d_unread (Close 0)) /\ Fine_ (d_unread (Close 0))) /\ Fine_ (d_later (Close 0)).
Proof. repeat split; first [core2_|cn]. Qed.
(** Regression 2: what comes after goes to whom it belongs. *)
Definition d_next : list ev := d_unread (Abort 0) ++ send 1 true (Some (0, 1)) n5 (reply true n5) ++ [EFile 0 true n5; EFile 1 true n5].
Theorem next_fine : Runs2 d_next /\ CoreOf up2 d_next /\ Fine_ d_next.
Proof. split; [runs2|]. split; [core2_|cn]. Qed.

(** ** Given up before it was all written *)
Definition d_part : list ev := [ECommit (Open 0 true (Some (0, 0))); EPut 0 (From 0 0) (firstn 2 (reply true n5)) []; ECommit (Abort 0)].
Theorem part_fine : Runs2 d_part /\ CoreOf up2 d_part /\ Fine_ d_part.
Proof. split; [runs2|]. split; [core2_|cn]. Qed.
Theorem part_claimed : RunsL (d_part ++ [EFile 0 true 2]) /\ ~ Fine_ (d_part ++ [EFile 0 true 2]).
Proof. split; [runsl|ncn]. Qed.
Definition d_into : list ev := d_part ++ send 1 true (Some (0, 1)) n5 (reply true n5) ++ [EFile 0 true (2 + n5)].
Theorem into_next : RunsL d_into /\ ~ Fine_ d_into /\ ~ Owned (told_ up2 d_into).
Proof. split; [runsl|]. split; [ncn|]. intros O. apply ownedb_iff in O. vm_compute in O. discriminate O. Qed.
Theorem too_late : Runs2 (d_swapped ++ [ECommit (Abort 1)]) /\ ~ CoreOf up2 d_swapped /\ ~ Fine_ (d_mixed ++ [ECommit (Abort 0); ECommit (Abort 1)]).
Proof. split; [runs2|]. split; [exact (proj1 (proj2 (proj2 core_apart)))|ncn]. Qed.
(** Regression 3: the cases found before. *)
Theorem still_caught : ~ Fine_ d_twice /\ ~ Fine_ d_surplus /\ ~ Fine_ d_gave_up /\ ~ Fine_ d_order /\ ~ Consistent framed (told_ up1 (d_kind None)).
Proof. repeat split; ncn. Qed.
(** ... and no more events help. *)
Corollary caught_for_good d : ~ Fine_ (d_surplus ++ d) /\ ~ Fine_ (d_into ++ d).
Proof. unfold told_. split; rewrite app_assoc, story_app; apply mend_stays; [exact (proj1 (proj2 still_caught))|exact (proj1 (proj2 into_next))]. Qed.

(** ** More than one message at a time (SD2-43) *)
Ltac cov := intros i; destruct i as [|[|i]]; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity].
Definition coveredb (d : story oct) : bool := w_ok (writer_of (one 0 d)) && w_ok (writer_of (one 1 d)).
Theorem overlap_covered : ~ Serial2 (told_ up2 d_overlap) /\ Covered (told_ up2 d_overlap) /\ Each framed (told_ up2 d_overlap).
Proof.
  split; [vm_compute; discriminate|]. split; [cov|]. split; [apply ownedb_iff; vm_compute; reflexivity|]. intros i. unfold Consistent. apply dcb_iff. destruct i as [|[|i]]; vm_compute; reflexivity.
Qed.
Theorem mixed_covered : Covered (told_ up2 d_mixed) /\ ~ Each framed (told_ up2 d_mixed).
Proof. split; [cov|]. intros [O _]. apply ownedb_iff in O. vm_compute in O. discriminate O. Qed.
(** The interim message is not closed when the final one is opened. *)
Definition d_blur : list ev := [ECommit (Open 0 false None); ECommit (Open 0 true None); EPut 0 Mine (reply true n5) []; EFile 0 true n5].
Theorem not_covered : Runs2 d_blur /\ Each framed (told_ up2 d_blur) /\ ~ Covered (told_ up2 d_blur) /\ ~ ToldAll framed (told_ up2 d_blur).
Proof.
  split; [runs2|]. split; [|split].
  - split; [apply ownedb_iff; vm_compute; reflexivity|]. intros i. unfold Consistent. apply dcb_iff. destruct i as [|[|i]]; vm_compute; reflexivity.
  - intros C. specialize (C 0). vm_compute in C. discriminate C.
  - intros [_ H]. specialize (H 0 0 true n5 ltac:(vm_compute; reflexivity)). destruct H as [(m & N & _)|(_ & C & _)]; [vm_compute in N; discriminate N|vm_compute in C; discriminate C].
Qed.

(** ** A refusal that took nothing (SD2-45) *)
Definition no_rsp (n : nat) (u : bytes) : HFXRun.rinst := mkRinst 0 0 ok3_r u n.
Definition refused_ (arrived : bytes) : list xev := [XsArrive arrived; XsTake 0 (Refused 400 []) 0 0 Halted false; XsAnswer 0 [no_rsp 0 [Init.Byte.x41]] true].
Theorem refusal_kept : book_of (refused_ [Init.Byte.x41; Init.Byte.x42]) = Bk 2 0 [(0, 0, false)] [Some 0] true [Some (0, 0)] /\ book_of (refused_ []) = Bk 0 0 [] [None] false [None].
Proof. split; reflexivity. Qed.
