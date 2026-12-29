(** * SD-2.0-III: executions: witnesses (SD2-25 to SD2-28)

    - [both_fine], [each_fine]: two exchanges answered; an interim
      response and the final one, each handed on with its own source.
    - [twice_seen]: one answered twice: the core refuses it, and the
      client files the second under the next request.
    - [surplus_unseen], [gave_up_unseen], [order_unseen]: the core holds,
      and the client files an octet of one request's response under
      another.  [tale_blind]: in the first case the history is that of
      an execution in which nothing is wrong.
    - [kind_unseen]: an interim response given out as the final one: seen
      if the message names its source, otherwise only by the client.
    - [silent_kept]: an answer that the gateway made, with no word on what
      it was made of.
    The way up is a history that is given; the client reads by a declared
    length.  No real software is meant. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFXRun HFXInst HFXPairEx HFXOctets HFXOctetsEx
  XOneView TREnd TREndEx TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRJointEx TRSync TRSyncMake TRSyncEx TRApart TRWhen TRWhenEx TRFacts TRCore TRSeven TRDown TRDownEx TRFree TRServe TRReader.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation n5 := (len ta).
Local Abbreviation nh := (len th).

(** ** A client that reads by a declared length *)
(** One octet says the kind of the response and how many octets follow. *)
Definition oct := option (bool * nat).
Definition framed (_ : nat) (l : list oct) : option (bool * nat) := match l with Some (f, n) :: r => if n <=? len r then Some (f, S n) else None | _ => None end.
Definition reply (f : bool) (n : nat) : list oct := Some (f, n - 1) :: repeat None (n - 1).
Lemma framed_in j l f n : framed j l = Some (f, n) -> 0 < n <= len l.
Proof. destruct l as [|[[g m]|] r]; cbn; try discriminate. destruct (m <=? len r) eqn:L; [|discriminate]. apply Nat.leb_le in L. intros [= _ <-]. lia. Qed.
Lemma framed_more j l f n l' : framed j l = Some (f, n) -> framed j (l ++ l') = Some (f, n).
Proof. destruct l as [|[[g m]|] r]; cbn; try discriminate. destruct (m <=? len r) eqn:L; [|discriminate]. apply Nat.leb_le in L. rewrite length_app, (proj2 (Nat.leb_le _ _)) by lia. auto. Qed.
Lemma framed_own j l f n : framed j l = Some (f, n) -> framed j (firstn n l) = Some (f, n).
Proof. destruct l as [|[[g m]|] r]; cbn; try discriminate. destruct (m <=? len r) eqn:L; [|discriminate]. apply Nat.leb_le in L. intros [= <- <-]. cbn. rewrite length_firstn, Nat.min_l, Nat.leb_refl by exact L. reflexivity. Qed.

(** ** A way up that has happened *)
Section Replay.
Variable H : hist.
Definition replay (n : nat) (x : turn) (n' : nat) : Prop := nth_error H n = Some x /\ n' = S n.
Lemma replay_run n h : URun 0 replay n h -> h = firstn n H.
Proof. induction 1 as [|n h x n' _ IH [E ->]]; [reflexivity|]. rewrite IH. symmetry. exact (firstn_S _ _ _ E). Qed.
Hypothesis Hl : Happened H.
Hypothesis Hq : forallb (fun a => match a with Copy _ _ _ _ | Fresh _ _ => false | _ => true end) (deeds H) = true /\ convs H = [].
Lemma replay_laid n h : URun 0 replay n h -> Happened h.
Proof. intros R. rewrite (replay_run _ _ R). destruct Hl as (s & L). rewrite <- (firstn_skipn n H) in L. exact (laid_prefix _ _ _ L). Qed.
Lemma replay_quiet n h : URun 0 replay n h -> Forall quiet (deeds h) /\ convs h = [].
Proof.
  intros R. rewrite (replay_run _ _ R). destruct Hq as [Q C]. rewrite <- (firstn_skipn n H) in Q, C. rewrite deeds_app, forallb_app in Q. rewrite convs_app in C. apply andb_true_iff in Q as [Q _]. apply app_eq_nil in C as [C _]. split; [|exact C]. apply Forall_forall. intros a I. rewrite forallb_forall in Q. specialize (Q _ I). destruct a; try exact Logic.I; discriminate Q.
Qed.
Local Abbreviation Ex := (Exec framed 0 replay).
Local Abbreviation ev := (@ev oct).
Definition up_all : list ev := map EUp H.
Lemma ups_all h : @ups oct (map EUp h) = h.
Proof. unfold ups. induction h as [|x h IH]; [reflexivity|]. cbn. now rewrite IH. Qed.
Lemma up_done : Ex up_all (len H).
Proof.
  enough (G : forall n, n <= len H -> Ex (map EUp (firstn n H)) n) by (unfold up_all; rewrite <- (firstn_all H) at 1; now apply G). induction n as [|n IH]; intros L; [constructor|]. destruct (nth_error H n) as [x|] eqn:E; [|apply nth_error_None in E; lia].
  rewrite (firstn_S _ _ _ E), map_app. econstructor; [apply IH; lia|]. split; [exact E|reflexivity].
Qed.
(** To compute whether the rest is an execution, and what it does. *)
Definition hpos (c : nat) : nat := match laid H with Some s => p_hpos (st_pipe s c) | None => 0 end.
Definition may (t : list ev) (e : ev) : bool := match e with
  | EUp _ => false | ECommit _ => true
  | EPut _ o bs vs => match vs with [] => true | _ => false end && (0 <? len bs) && match o with From c x => x + len bs <=? hpos c | Mine => true end
  | EFile j f n => (j =? asked (files t)) && match framed j (skipn (gone (files t)) (bytes_of t)) with Some (g, m) => Bool.eqb g f && (m =? n) | None => false end end.
Fixpoint goes_on (t d : list ev) : bool := match d with [] => true | e :: d => may t e && goes_on (t ++ [e]) d end.
Lemma goes_exec d : forall t, Ex t (len H) -> ups t = H -> goes_on t d = true -> Ex (t ++ d) (len H) /\ ups (t ++ d) = H.
Proof.
  induction d as [|e d IH]; intros t X E G; [rewrite app_nil_r; auto|]. cbn [goes_on] in G. apply andb_true_iff in G as [M G]. change (e :: d) with ([e] ++ d). rewrite app_assoc. apply IH; [| |exact G].
  - destruct e as [x|s|i o bs vs|j f n]; cbn [may] in M; [discriminate M|now constructor| |].
    + destruct vs; [|discriminate M]. cbn [andb] in M. apply andb_true_iff in M as [M1 M2]. apply Nat.ltb_lt in M1. constructor; [exact X|destruct bs; [cbn in M1; lia|discriminate]| |intros v []]. destruct o as [c x|]; [|exact Logic.I]. rewrite E. unfold hpos in M2. apply Nat.leb_le in M2. destruct Hl as (s & L). pose proof (laid_state _ _ L) as Q. rewrite Q in M2. exists s. auto.
    + apply andb_true_iff in M as [M1 M2]. apply Nat.eqb_eq in M1 as ->. destruct (framed _ _) as [[g m]|] eqn:P; [|discriminate M2]. apply andb_true_iff in M2 as [M2 M3]. apply eqb_prop in M2 as ->. apply Nat.eqb_eq in M3 as ->. now constructor.
  - rewrite ups_app, E. destruct e; [discriminate M|cbn; apply app_nil_r..].
Qed.
Definition ownb (A : list nat) (i : nat) : bool := match A with [] => false | _ => forallb (Nat.eqb i) A end.
Lemma ownb_own A i : ownb A i = true <-> Own_ A i.
Proof.
  unfold Own_. destruct A as [|a A]; [split; [discriminate|intros [N _]; now destruct N]|]. cbn [ownb]. rewrite forallb_forall. split; [intros F; split; [discriminate|]; intros q I; symmetry; now apply Nat.eqb_eq, F|intros [_ F] q I; apply Nat.eqb_eq; symmetry; auto].
Qed.
Definition puts_ok (s : state) (e : ev) : bool := match e with
  | EPut i (From c x) bs vs => forallb (fun A => ownb A i) (slice x (len bs) (p_back (st_pipe s c))) && match vs with [] => true | _ => false end
  | EPut _ Mine _ vs => match vs with [] => true | _ => false end
  | ECommit (Open i l (Some (c, k))) => madeb (st_log s) H (i, l, (c, k)) | _ => true end.
(** The core, computed. *)
Theorem core_by (s : state) d : laid H = Some s -> UpRight s H -> goes_on up_all d = true -> forallb (puts_ok s) d = true -> Living (tale_of (up_all ++ d)) -> Core2F (tale_of (up_all ++ d)).
Proof.
  intros Q R G P Lv. destruct (goes_exec d up_all up_done (ups_all H) G) as [X E]. assert (L : Laid (ups (up_all ++ d)) s) by (rewrite E; destruct Hl as (s1 & L); pose proof (laid_state _ _ L); congruence).
  assert (In_ : forall e, In e (up_all ++ d) -> (exists x, e = EUp x) \/ In e d) by (intros e I; apply in_app_or in I as [I|I]; [left; apply in_map_iff in I as (x & <- & _); eauto|now right]). rewrite forallb_forall in P.
  apply (serve_core framed 0 replay replay_laid replay_quiet _ _ _ X L). rewrite E. split; [exact R|]. split; [|split; [|split; [|exact Lv]]].
  - intros i c x bs vs I p A Lp N. destruct (In_ _ I) as [(? & Z)|J]; [discriminate Z|]. specialize (P _ J). cbn [puts_ok] in P. apply andb_true_iff in P as [P _]. rewrite forallb_forall in P. apply ownb_own, P. apply in_slice. eauto.
  - intros i o bs vs v I J. destruct (In_ _ I) as [(? & Z)|K]; [discriminate Z|]. specialize (P _ K). destruct vs as [|v0 vs]; [destruct J|]. destruct o; cbn [puts_ok] in P; [apply andb_true_iff in P as [_ P]|]; discriminate P.
  - intros i l c k I. destruct (In_ _ I) as [(? & Z)|K]; [discriminate Z|]. specialize (P _ K). cbn [puts_ok madeb] in P. rewrite E. destruct (nth_error (reads_in (wire c H)) k) as [y|] eqn:N; [|discriminate P]. destruct (nth_error (sent_ids c (st_log s)) (rd_owner y)) as [j|] eqn:O; [|discriminate P].
    apply andb_true_iff in P as [P1 P2]. apply Nat.eqb_eq in P1 as ->. exists y. split; [exact N|]. split; [exact O|]. intros ->. exact P2.
Qed.
End Replay.

(** ** Two requests, both answered on the way up *)
Definition up2 : hist := two_asked 0 1.
Ltac state_of H := let s := eval vm_compute in (laid H) in match s with Some ?s => exact s end.
Lemma core_up d d' : Real (base (told d ++ d')) -> Core2 (told d ++ d') -> exists s, account d = Some s /\ UpRight s d.
Proof.
  intros R C. assert (T : Timely (told d)) by (intros a b i l c k E; exfalso; assert (I : In (Sub (Open i l (Some (c, k)))) (told d)) by (rewrite E; apply in_elt); apply in_map_iff in I as (x & X & _); discriminate X).
  pose proof (core2_prefix _ _ R T C) as C0. pose proof C0 as [(s & Q & _) _ _ _ _ _ _ _]. rewrite base_told in Q. exists s. split; [exact Q|]. rewrite <- (base_told d) in Q. destruct (proj1 (core2_at _ _ Q) C0) as [B _ _ _ _ W H E]. rewrite base_told in *. now constructor.
Qed.
Lemma up2_right : Happened up2 /\ exists s, laid up2 = Some s /\ UpRight s up2.
Proof.
  destruct same_octets_two_ways as (_ & C & _). assert (R : Real (base all_in)) by (replace (base all_in) with twice by (vm_compute; reflexivity); exact (proj1 (proj2 (proj2 (proj2 parts_and_twice))))). unfold all_in, asked2 in *. split.
  - rewrite base_app, base_told in R. apply real_prefix in R. destruct R as (s & A). exists s. exact (actual_laid _ _ A).
  - destruct (core_up _ _ R C) as (s & Q & U). exists s. split; [exact (account_laid _ _ Q)|exact U].
Qed.
Lemma up2_quiet : forallb (fun a => match a with Copy _ _ _ _ | Fresh _ _ => false | _ => true end) (deeds up2) = true /\ convs up2 = [].
Proof. split; vm_compute; reflexivity. Qed.
Local Abbreviation ev := (@ev oct).
(** One message, given whole; the client reads. *)
Definition send (i : nat) (l : bool) (src : option (nat * nat)) (x : nat) (bs : list oct) : list ev := [ECommit (Open i l src); EPut i (From 0 x) bs []; ECommit (Close i)].
Definition Runs2 (d : list ev) : Prop := Exec framed 0 (replay up2) (up_all up2 ++ d) (len up2).
Definition CoreOf (H : hist) (d : list ev) : Prop := Core2F (tale_of (up_all H ++ d)).
Definition state2 : state := ltac:(state_of up2).
Lemma laid2 : laid up2 = Some state2.
Proof. vm_compute. reflexivity. Qed.
Lemma right2 : UpRight state2 up2.
Proof. destruct up2_right as (_ & s & Q & U). rewrite laid2 in Q. now injection Q as <-. Qed.
Ltac runs2 := match goal with |- Runs2 ?d => refine (proj1 (goes_exec up2 (proj1 up2_right) d (up_all up2) (up_done up2) (ups_all up2) _)); vm_compute; reflexivity end.
Ltac core2_ := match goal with |- CoreOf up2 ?d => apply (core_by up2 (proj1 up2_right) up2_quiet state2 d laid2 right2) end; [vm_compute; reflexivity|vm_compute; reflexivity|apply (living_by 2); vm_compute; reflexivity].
Definition out_of (H : hist) (d : list ev) : list (nat * option (list nat)) := match laid (base (tale_of (up_all H ++ d))) with Some s => st_out s | None => [] end.
(** The client files, under request [j], an octet made of request [q]. *)
Definition Taken (H : hist) (d : list ev) (j q : nat) : Prop := exists k f n p i A, nth_error (files (up_all H ++ d)) k = Some (j, f, n) /\ gone (firstn k (files (up_all H ++ d))) <= p < gone (firstn k (files (up_all H ++ d))) + n /\
  nth_error (out_of H d) p = Some (i, Some A) /\ In q A.
Ltac disagree q := let A := fresh "A" in intros A; let m := fresh "m" in let N := fresh "N" in let W := fresh "W" in let T := fresh "T" in let K := fresh "K" in let F := fresh "F" in let E := fresh "E" in
  destruct (A q _ _ _ ltac:(vm_compute; reflexivity)) as (m & N & W & T & K & F & E); clear A; vm_compute in N; first [discriminate N|injection N as <-; first [discriminate W|discriminate T|discriminate K|vm_compute in F; discriminate F|vm_compute in E; discriminate E]].

(** *** Each its own *)
Definition d_both : list ev := send 0 true (Some (0, 0)) 0 (reply true n5) ++ [EFile 0 true n5] ++ send 1 true (Some (0, 1)) n5 (reply true n5) ++ [EFile 1 true n5].
Theorem both_fine : Runs2 d_both /\ CoreOf up2 d_both /\ Serial (up_all up2 ++ d_both) /\ Agree (up_all up2 ++ d_both).
Proof.
  assert (X : Runs2 d_both) by runs2. assert (S : Serial (up_all up2 ++ d_both)) by (vm_compute; reflexivity). split; [exact X|]. split; [core2_|]. split; [exact S|].
  apply (agree_iff framed 0 (replay up2) framed_in framed_more framed_own _ _ X S). intros k L. vm_compute in L. destruct k as [|[|k]]; [| |lia]; (eexists; split; [vm_compute; reflexivity|]; repeat split; vm_compute; reflexivity).
Qed.
(** *** One of them twice (SD2-25) *)
Definition d_twice : list ev := send 0 true (Some (0, 0)) 0 (reply true n5) ++ send 0 true (Some (0, 0)) 0 (reply true n5) ++ [EFile 0 true n5; EFile 1 true n5].
Theorem twice_seen : Runs2 d_twice /\ ~ Living (tale_of (up_all up2 ++ d_twice)) /\ ~ CoreOf up2 d_twice /\ Serial (up_all up2 ++ d_twice) /\ ~ Agree (up_all up2 ++ d_twice) /\ Taken up2 d_twice 1 0.
Proof.
  assert (N : ~ Living (tale_of (up_all up2 ++ d_twice))) by (apply (not_living 0); vm_compute; reflexivity). split; [runs2|]. split; [exact N|]. split; [intros (s & _ & C); exact (N (at_living _ _ C))|]. split; [vm_compute; reflexivity|]. split; [disagree 1|].
  exists 1, true, n5, n5, 0, (repeat 0 (len ga)). vm_compute. repeat split; lia.
Qed.
(** *** The same octets, all within one message, and what its first octet
    says of its length *)
Definition d_filled : list ev := send 0 true (Some (0, 0)) 0 (reply true n5) ++ [EFile 0 true n5].
Definition two_in (one : bool) : list ev := [ECommit (Open 0 true (Some (0, 0))); EPut 0 (From 0 0) (if one then Some (true, n5 + n5 - 1) :: repeat None (n5 - 1) else reply true n5) []; EPut 0 (From 0 0) (if one then repeat None n5 else reply true n5) []; ECommit (Close 0)].
Definition d_within : list ev := two_in true ++ [EFile 0 true (n5 + n5)].
Definition d_surplus : list ev := two_in false ++ [EFile 0 true n5; EFile 1 true n5].
Theorem within_fine : Runs2 d_within /\ CoreOf up2 d_within /\ Agree (up_all up2 ++ d_within).
Proof.
  assert (X : Runs2 d_within) by runs2. assert (S : Serial (up_all up2 ++ d_within)) by (vm_compute; reflexivity). split; [exact X|]. split; [core2_|].
  apply (agree_iff framed 0 (replay up2) framed_in framed_more framed_own _ _ X S). intros k L. vm_compute in L. destruct k as [|k]; [|lia]. eexists; split; [vm_compute; reflexivity|]; repeat split; vm_compute; reflexivity.
Qed.
Theorem surplus_unseen : Runs2 d_surplus /\ CoreOf up2 d_surplus /\ Serial (up_all up2 ++ d_surplus) /\ ~ Agree (up_all up2 ++ d_surplus) /\ Taken up2 d_surplus 1 0 /\ commits d_surplus = commits d_within.
Proof.
  split; [runs2|]. split; [core2_|]. split; [vm_compute; reflexivity|]. split; [disagree 1|]. split; [|reflexivity].
  exists 1, true, n5, n5, 0, (repeat 0 (len ga)). vm_compute. repeat split; lia.
Qed.
(** The history is the same.  So no condition on these histories can tell
    the two apart, [Core2] or another. *)
Theorem tale_blind : tale_of (up_all up2 ++ d_within) = tale_of (up_all up2 ++ d_surplus) /\ forall P : tale -> Prop, P (tale_of (up_all up2 ++ d_within)) <-> P (tale_of (up_all up2 ++ d_surplus)).
Proof. assert (E : tale_of (up_all up2 ++ d_within) = tale_of (up_all up2 ++ d_surplus)) by (vm_compute; reflexivity). split; [exact E|]. intros P. now rewrite E. Qed.
(** *** Given up without a word, and the next one answered *)
Definition d_gave_up : list ev := [ECommit (Abort 0)] ++ send 1 true (Some (0, 1)) n5 (reply true n5) ++ [EFile 0 true n5].
Theorem gave_up_unseen : Runs2 d_gave_up /\ CoreOf up2 d_gave_up /\ Serial (up_all up2 ++ d_gave_up) /\ ~ Agree (up_all up2 ++ d_gave_up) /\ Taken up2 d_gave_up 0 1.
Proof.
  split; [runs2|]. split; [core2_|]. split; [vm_compute; reflexivity|]. split; [disagree 0|].
  exists 0, true, n5, 0, 1, (repeat 1 (len gb)). vm_compute. repeat split; lia.
Qed.
(** *** The second answered first *)
Definition d_order : list ev := send 1 true (Some (0, 1)) n5 (reply true n5) ++ send 0 true (Some (0, 0)) 0 (reply true n5) ++ [EFile 0 true n5; EFile 1 true n5].
Theorem order_unseen : Runs2 d_order /\ CoreOf up2 d_order /\ Serial (up_all up2 ++ d_order) /\ ~ Agree (up_all up2 ++ d_order) /\ Taken up2 d_order 0 1 /\ Taken up2 d_order 1 0.
Proof.
  split; [runs2|]. split; [core2_|]. split; [vm_compute; reflexivity|]. split; [disagree 0|]. split.
  - exists 0, true, n5, 0, 1, (repeat 1 (len gb)). vm_compute. repeat split; lia.
  - exists 1, true, n5, n5, 0, (repeat 0 (len ga)). vm_compute. repeat split; lia.
Qed.

(** *** What was made and not said (SD2-28) *)
(** An answer that the gateway made, with no word on what it was made of:
    the execution itself does not say. *)
Definition d_silent : list ev := [ECommit (Open 1 true None); EPut 1 Mine (reply true n5) []; ECommit (Close 1)].
Theorem silent_kept : Runs2 d_silent /\ CoreOf up2 d_silent.
Proof. split; [runs2|core2_]. Qed.

(** ** An interim response and the final one, both read on the way up *)
Definition up1 : hist := two_said.
Lemma up1_right : Happened up1 /\ exists s, laid up1 = Some s /\ UpRight s up1.
Proof.
  destruct left_out_kept as ((R & _) & C). unfold left_out in *. split.
  - rewrite base_app, base_told in R. apply real_prefix in R. destruct R as (s & A). exists s. exact (actual_laid _ _ A).
  - destruct (core_up _ _ R C) as (s & Q & U). exists s. split; [exact (account_laid _ _ Q)|exact U].
Qed.
Lemma up1_quiet : forallb (fun a => match a with Copy _ _ _ _ | Fresh _ _ => false | _ => true end) (deeds up1) = true /\ convs up1 = [].
Proof. split; vm_compute; reflexivity. Qed.
Definition state1 : state := ltac:(state_of up1).
Lemma laid1 : laid up1 = Some state1.
Proof. vm_compute. reflexivity. Qed.
Lemma right1 : UpRight state1 up1.
Proof. destruct up1_right as (_ & s & Q & U). rewrite laid1 in Q. now injection Q as <-. Qed.
Definition Runs1 (d : list ev) : Prop := Exec framed 0 (replay up1) (up_all up1 ++ d) (len up1).
Ltac runs1 := match goal with |- Runs1 ?d => refine (proj1 (goes_exec up1 (proj1 up1_right) d (up_all up1) (up_done up1) (ups_all up1) _)); vm_compute; reflexivity end.
Ltac core1_ := match goal with |- CoreOf up1 ?d => apply (core_by up1 (proj1 up1_right) up1_quiet state1 d laid1 right1) end; [vm_compute; reflexivity|vm_compute; reflexivity|apply (living_by 2); vm_compute; reflexivity].
(** Each handed on, each with its own source (SD2-27).  With a record of
    one response to an exchange this could not be said at all. *)
Definition d_each : list ev := send 0 false (Some (0, 0)) 0 (reply false nh) ++ [EFile 0 false nh] ++ send 0 true (Some (0, 1)) nh (reply true n5) ++ [EFile 0 true n5].
Theorem each_fine : Runs1 d_each /\ CoreOf up1 d_each /\ Agree (up_all up1 ++ d_each) /\ account (base (tale_of (up_all up1 ++ d_each))) = None.
Proof.
  assert (X : Runs1 d_each) by runs1. assert (S : Serial (up_all up1 ++ d_each)) by (vm_compute; reflexivity). split; [exact X|]. split; [core1_|]. split; [|vm_compute; reflexivity].
  apply (agree_iff framed 0 (replay up1) framed_in framed_more framed_own _ _ X S). intros k L. vm_compute in L. destruct k as [|[|k]]; [| |lia]; (eexists; split; [vm_compute; reflexivity|]; repeat split; vm_compute; reflexivity).
Qed.
(** The interim response given out as the final one: seen where the
    message names it; where it names nothing, only by the client. *)
Definition d_kind (src : option (nat * nat)) : list ev := send 0 true src 0 (reply false nh) ++ [EFile 0 false nh].
Theorem kind_unseen : Runs1 (d_kind None) /\ CoreOf up1 (d_kind None) /\ ~ CoreOf up1 (d_kind (Some (0, 0))) /\ Serial (up_all up1 ++ d_kind None) /\ ~ Agree (up_all up1 ++ d_kind None).
Proof.
  split; [runs1|]. split; [core1_|]. split; [|split; [vm_compute; reflexivity|disagree 0]].
  intros (s & Q & C). pose proof (at_sourced _ _ C 0 true 0 0 ltac:(apply tale_opens, in_or_app; right; now left)) as (y & N & _ & F). vm_compute in N. injection N as <-. specialize (F eq_refl). discriminate F.
Qed.
