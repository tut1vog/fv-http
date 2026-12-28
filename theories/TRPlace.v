(** * SD-TR: an answer chosen, an answer put on a stream, an answer that arrived

    Three moments that one fact [Place] can be mistaken for:

    - [Selected]: the gateway has settled what stream [i] is answered with.
      The record has it already: [Use], [Swap] or [Own].
    - [Emitted]: it has written some of that answer on the stream, all of
      it or not.  This is what [Place] says ([place_emitted]).
    - received: the client has taken some of what was written, all of it or
      not: a prefix of it on each stream ([Reaches]).

    [emitted_selected], [received_emitted]: each needs the one before; and
    [chosen_unsent], [sent_unread]: none brings the next.

    REF's record has [Place] at the first moment (RS-VI).  [at_choice] is
    the record with [Place] moved there.

    - [choice_sound]: if [Judge] accepts that record, it accepts the one
      with [Place] where it belongs.  So what was accepted with the early
      record stands, and [Judge] need not be changed.
    - [choice_strict]: the other way it is too strict.  A wrong choice of
      which nothing was sent is refused, and is no error.

    [received_right]: when all that was emitted is right, so is all that was
    received.  [unread_wrong]: not conversely, and the judgement stays with
    what was emitted: the client can take the rest at any time. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RTSys RTAbort RTSettled RTGen RTHops RTProxy TRMach TRRun TREarly TRGround.
Import ListNotations.
Local Abbreviation len := List.length.

Definition Selected (s : state) (i : nat) : Prop := is_in (by_nat i (f_ans (gather (st_log s)))) = true.
Definition Emitted (s : state) (i : nat) : Prop := exists z, In (i, z) (st_out s).

(** ** The record has [Place] where something was emitted *)
Theorem place_emitted s : Run true s -> forall i, In (Place i) (st_log s) <-> Emitted s i.
Proof.
  intros R i. split; [|intros (z & I); exact (pt_place _ (put_run _ R) _ _ I)].
  revert i. induction R as [|s x s' R IH D _]; [intros i []|]. intros i I.
  assert (K : forall l, st_log s' = st_log s ++ l -> (exists o, st_out s' = st_out s ++ o) -> (In (Place i) l -> Emitted s' i) -> Emitted s' i).
  { intros l E (o & O) H. rewrite E in I. apply in_app_or in I as [I|I]; [|exact (H I)]. destruct (IH _ I) as (z & Z). exists z. rewrite O. apply in_or_app. now left. }
  destruct s as [f o l r]. destruct x as [i0 c0 n|c0 n|c0 n|c0 n|c0|c0 j n|c0 n|c0 n|i0 c0 k|i0 c0 k|i0|i0 c0 x n|i0 n|]; cbn [does] in D.
  12: { destruct (_ && _) eqn:L; [|discriminate D]. apply andb_true_iff in L as [L0 L]. apply Nat.ltb_lt in L0. apply Nat.leb_le in L. injection D as <-. apply (K _ eq_refl); [eexists; reflexivity|]. intros J. apply place_only in J. injection J as ->. cbn [st_out].
        destruct (slice x n (p_back (f c0))) as [|A z] eqn:E; [apply (f_equal (@len _)) in E; rewrite slice_len in E by exact L; cbn in E; lia|]. exists (Some A). cbn [st_out]. apply in_or_app. right. now left. }
  12: { destruct (0 <? n) eqn:L; [|discriminate D]. injection D as <-. apply (K _ eq_refl); [eexists; reflexivity|]. intros J. apply place_only in J. injection J as ->. destruct n; [discriminate L|]. exists None. cbn [st_out]. apply in_or_app. right. now left. }
  all: repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-;
    first [apply (K [] (eq_sym (app_nil_r _)))|apply (K _ eq_refl)]; try apply grown; intros J; try contradiction; destruct J as [J|[]]; discriminate J.
Qed.
Lemma find_app {A} (f : A -> bool) l l' : find f (l ++ l') = match find f l with Some x => Some x | None => find f l' end.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. destruct (f x); [reflexivity|exact IH]. Qed.
Lemma look_more_nat {A} k (l l' : list (nat * A)) v : by_nat k l = Some v -> by_nat k (l ++ l') = Some v.
Proof. unfold by_nat. rewrite find_app. destruct (find _ l); [auto|discriminate]. Qed.
Lemma look_more_span {A} k (l l' : list (span * A)) v : by_span k l = Some v -> by_span k (l ++ l') = Some v.
Proof. unfold by_span. rewrite find_app. destruct (find _ l); [auto|discriminate]. Qed.
Lemma look_more_msg {A} k (l l' : list (msg * A)) v : by_msg k l = Some v -> by_msg k (l ++ l') = Some v.
Proof. unfold by_msg. rewrite find_app. destruct (find _ l); [auto|discriminate]. Qed.
Record More_ (w w' : facts) : Prop := {
  mo_sent : exists z, f_sent w' = f_sent w ++ z; mo_began : exists z, f_began w' = f_began w ++ z; mo_said : exists z, f_said w' = f_said w ++ z;
  mo_read : exists z, f_read w' = f_read w ++ z; mo_ans : exists z, f_ans w' = f_ans w ++ z }.
Lemma more_gather u v : More_ (gather u) (gather (u ++ v)).
Proof.
  induction v as [|x v IH] using rev_ind; [rewrite app_nil_r; constructor; apply grown|]. rewrite app_assoc, gather_snoc. destruct IH as [(z1 & E1) (z2 & E2) (z3 & E3) (z4 & E4) (z5 & E5)]. destruct (gather (u ++ v)) as [s g d z r n]. cbn [f_sent f_began f_said f_read f_ans] in *. subst.
  destruct x; cbn [add]; constructor; cbn [f_sent f_began f_said f_read f_ans]; rewrite <- ?app_assoc; eauto.
Qed.
Lemma right_place_more u v i : right_place (gather u) i = true -> right_place (gather (u ++ v)) i = true.
Proof.
  destruct (more_gather u v) as [(z1 & E1) (z2 & E2) (z3 & E3) (z4 & E4) (z5 & E5)]. unfold right_place, owner. rewrite E1, E2, E3, E4, E5.
  destruct (by_nat i _) as [[c n|]|] eqn:F1; [|rewrite (look_more_nat _ _ _ _ F1); auto|discriminate]. rewrite (look_more_nat _ _ _ _ F1).
  destruct (by_span (c, n) _) as [m|] eqn:F2; [|discriminate]. rewrite (look_more_span _ _ _ _ F2). match goal with |- context [by_msg ?k (f_said (gather u))] => destruct (by_msg k (f_said (gather u))) as [j|] eqn:F3; [|discriminate] end. rewrite (look_more_msg _ _ _ _ F3).
  destruct (by_span (c, j) _) as [a|] eqn:F4; [|discriminate]. rewrite (look_more_span _ _ _ _ F4). destruct (by_span (c, a) (f_sent (gather u))) as [q|] eqn:F5; [|discriminate]. now rewrite (look_more_span _ _ _ _ F5).
Qed.
Theorem emitted_selected s : Run true s -> forall i, Emitted s i -> Selected s i.
Proof.
  intros R i E. apply (place_emitted _ R) in E. apply in_split in E as (u & v & E). pose proof (pt_after _ (put_run _ R) _ _ _ E) as K. unfold Selected. rewrite E. destruct (more_gather u (Place i :: v)) as [_ _ _ _ (z & Z)]. rewrite Z.
  destruct (by_nat i (f_ans (gather u))) as [q|] eqn:F; [|discriminate K]. now rewrite (look_more_nat _ _ _ _ F).
Qed.

(** ** [Place] at the choice *)
Definition chosen_by (x : fact) : option nat := match x with Use i _ _ | Swap i _ _ | Own i => Some i | _ => None end.
Definition at_choice (p : list fact) : list fact := flat_map (fun x => if placing x then [] else match chosen_by x with Some i => [x; Place i] | None => [x] end) p.
Lemma at_choice_app p q : at_choice (p ++ q) = at_choice p ++ at_choice q.
Proof. apply flat_map_app. Qed.
Lemma at_choice_unplaced p : unplaced (at_choice p) = unplaced p.
Proof. induction p as [|x p IH]; [reflexivity|]. change (at_choice (x :: p)) with (at_choice ([x] ++ p)). rewrite at_choice_app. unfold unplaced in *. rewrite filter_app, IH. destruct x; reflexivity. Qed.
Lemma chosen_there i : forall p, is_in (by_nat i (f_ans (gather p))) = true -> exists u x v, p = u ++ x :: v /\ chosen_by x = Some i.
Proof.
  induction p as [|x p IH] using rev_ind; [discriminate|]. rewrite gather_snoc. intros H.
  assert (Q : is_in (by_nat i (f_ans (gather p))) = true \/ chosen_by x = Some i).
  { destruct (gather p) as [s g d z r n]. cbn [f_ans]. apply by_nat_in in H. rewrite by_nat_in. destruct x; cbn [add f_ans] in H; try (now left); rewrite map_app, in_app_iff in H; destruct H as [H|[H|[]]]; try (now left); right; cbn in *; congruence. }
  destruct Q as [Q|Q]; [|exists p, x, []; auto]. destruct (IH Q) as (u & y & v & -> & E). exists u, y, (v ++ [x]). split; [now rewrite <- app_assoc|exact E].
Qed.
Lemma early_place p : (forall u i v, p = u ++ Place i :: v -> is_in (by_nat i (f_ans (gather u))) = true) -> EOK (at_choice p) -> EOK p.
Proof.
  intros Af K. apply only_place. split; [rewrite <- at_choice_unplaced; exact (eok_unplaced _ K)|]. intros a i b E. destruct (chosen_there _ _ (Af _ _ _ E)) as (u & x & v & -> & X).
  assert (Q : at_choice p = (at_choice u ++ [x]) ++ Place i :: at_choice (v ++ Place i :: b)).
  { rewrite E, <- app_assoc, at_choice_app. cbn [app]. change (at_choice (x :: v ++ Place i :: b)) with (at_choice ([x] ++ v ++ Place i :: b)). rewrite at_choice_app, <- app_assoc. f_equal. unfold at_choice at 1. cbn [flat_map]. rewrite X, app_nil_r. destruct x; try discriminate X; reflexivity. }
  pose proof (proj1 (eok_iff _) K _ _ _ Q) as F. cbn [allowed_] in F. rewrite gather_snoc, <- (gather_unplaced (at_choice u)), at_choice_unplaced, gather_unplaced, <- gather_snoc in F.
  change (u ++ x :: v) with (u ++ [x] ++ v). rewrite app_assoc. now apply right_place_more.
Qed.
(** The judgement on the record with [Place] at the choice. *)
Definition JudgeChoice (s : state) : Prop := EOK (at_choice (st_log s)) /\ forall i, Selected s i -> kept_in (gather (st_log s)) (st_read s) i = true.
Theorem choice_sound s : Run true s -> JudgeChoice s -> Judge s.
Proof.
  intros R [K H]. split; [exact (early_place _ (pt_after _ (put_run _ R)) K)|]. intros i P. apply H. apply (emitted_selected _ R). now apply (place_emitted _ R).
Qed.
(** Chosen for the wrong stream; nothing written on it. *)
Definition chosen_wrong := two ++ [Begin 0 10; End 0; Say 0 0 5; Hear 0 5; Pick 1 0 0].
Theorem choice_strict : exists s, play true start chosen_wrong = Some s /\ Run true s /\ Judge s /\ Right s /\ Selected s 1 /\ ~ Emitted s 1 /\ ~ JudgeChoice s.
Proof.
  destruct (play true start chosen_wrong) as [s|] eqn:P; [|vm_compute in P; discriminate P]. exists s. split; [reflexivity|]. pose proof (play_run true _ _ _ (R_start true) P) as R. split; [exact R|]. vm_compute in P. injection P as <-.
  split; [apply judgeb_ok; vm_compute; reflexivity|]. split; [intros i A []|]. split; [vm_compute; reflexivity|]. split; [intros (z & [])|]. intros [K _]. apply eokb_ok in K. vm_compute in K. discriminate K.
Qed.
Theorem chosen_unsent : exists s, Run true s /\ Selected s 1 /\ ~ Emitted s 1.
Proof. destruct choice_strict as (s & _ & R & _ & _ & S & N & _). eauto. Qed.

(** ** What arrives *)
Definition on_stream (i : nat) (l : list (nat * option (list nat))) := map snd (filter (fun q => fst q =? i) l).
(** [got i]: the octets that the client has taken from stream [i]. *)
Definition Reaches (s : state) (got : nat -> list (option (list nat))) : Prop := forall i, exists rest, on_stream i (st_out s) = got i ++ rest.
Definition RightGot (got : nat -> list (option (list nat))) : Prop := forall i A, In (Some A) (got i) -> A <> [] /\ forall k, In k A -> k = i.
Lemma stream_in i z l : In z (on_stream i l) <-> In (i, z) l.
Proof. unfold on_stream. rewrite in_map_iff. split; [intros ([j z'] & <- & I); apply filter_In in I as [I E]; apply Nat.eqb_eq in E; cbn in *; now subst|intros I; exists (i, z); split; [reflexivity|]; apply filter_In; split; [exact I|apply Nat.eqb_refl]]. Qed.
Theorem received_emitted s got : Reaches s got -> forall i, got i <> [] -> Emitted s i.
Proof. intros H i N. destruct (H i) as (q & E). destruct (got i) as [|z g] eqn:G; [now destruct N|]. exists z. apply stream_in. rewrite E. now left. Qed.
Theorem received_right s got : Reaches s got -> Right s -> RightGot got.
Proof. intros H R i A I. apply (R i A). apply stream_in. destruct (H i) as (q & ->). apply in_or_app. now left. Qed.
(** All that was emitted can arrive: right for whatever arrives is right. *)
Theorem right_got s : (forall got, Reaches s got -> RightGot got) <-> Right s.
Proof.
  split; [|intros R got H; exact (received_right _ _ H R)]. intros H i A I. apply (H (fun i => on_stream i (st_out s))); [intros j; exists []; now rewrite app_nil_r|]. now apply stream_in.
Qed.
Theorem unread_wrong : exists s got, Run true s /\ Reaches s got /\ RightGot got /\ (forall i, got i = []) /\ Emitted s 1 /\ ~ Right s.
Proof.
  destruct ground_runs as (_ & (s & P & R & _ & _ & _ & N) & _). exists s, (fun _ => []). split; [exact R|]. split; [intros i; eexists; reflexivity|]. split; [intros i A []|]. split; [reflexivity|]. split; [|intros H; apply N in H; discriminate H].
  vm_compute in P. injection P as <-. eexists. cbn. now left.
Qed.
Theorem sent_unread : exists s got, Run true s /\ Reaches s got /\ Emitted s 1 /\ got 1 = [].
Proof. destruct unread_wrong as (s & got & R & H & _ & N & E & _). exists s, got. auto. Qed.
