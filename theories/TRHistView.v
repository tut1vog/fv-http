(** * SD-2.0-X-A: that a request is read otherwise is nothing to the core

    Many past findings are about what a request asks for: two parties
    take the same message for requests with other targets, hosts or
    fields.  [TRHistEx.view_core] is one execution of that kind.  Here is
    what is true of all of them.

    - [renamed f t]: the same events, but the request that the server has
      for its [i]th is [f i q] and not [q];
    - [same_wire]: if [f] leaves the method alone, both ends claim exactly
      the same of messages, of answers and of leaving HTTP;
    - [view_free]: so the core holds of the one if and only if it holds of
      the other.  Such a difference neither breaks it nor mends it, in any
      sequence of events, with or without other faults;
    - [M_view], [view_sound]: where the server has taken the messages as
      they were sent but for that, the core is as it would be if it had
      read them rightly.

    The method is needed: it says whether a response has content.  What a
    source tells of a boundary is not covered by this. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets TRBook TRCommon TRSettled TRHop.
Import ListNotations.
Set Default Goal Selector "!".

Section View.
Variable f : nat -> request -> request.
Hypothesis Same : forall i q, req_method (f i q) = req_method q.
Definition ren (e : xev) : xev := match e with
  | XsTake i (Took q) a z m due => XsTake i (Took (f i q)) a z m due
  | XsHead i q => XsHead i (f i q) | XsDrop i q => XsDrop i (f i q) | _ => e end.
Definition renamed (t : list xev) : list xev := map ren t.

Lemma flat_same {A} (g : xev -> list A) t : (forall e, g (ren e) = g e) -> flat_map g (renamed t) = flat_map g t.
Proof. intros E. unfold renamed. induction t as [|e t IH]; [reflexivity|]. cbn. now rewrite E, IH. Qed.
Ltac by_event := intros e; destruct e as [| | | | | | | | | | |i en a z m due| | | | | | | | |]; try reflexivity; destruct en; reflexivity.
Lemma begun_same t : begun (renamed t) = begun t. Proof. apply flat_same. by_event. Qed.
Lemma gives_same t : gives_ (renamed t) = gives_ t. Proof. apply flat_same. by_event. Qed.
Lemma files_same t : files_ (renamed t) = files_ t. Proof. apply flat_same. by_event. Qed.
Lemma outs_same v t : outs v (renamed t) = outs v t. Proof. apply flat_same. destruct v; by_event. Qed.
Lemma wrote_same t : wrote_ (renamed t) = wrote_ t. Proof. unfold wrote_. now rewrite outs_same. Qed.
Lemma enter_same b e : enter b (ren e) = enter b e.
Proof. destruct b, e as [| | | | | | | | | | |i en a z m due| | | | | | | | |]; try reflexivity. destruct en; reflexivity. Qed.
Lemma book_same t : book_of (renamed t) = book_of t.
Proof. unfold book_of, renamed. generalize book0. induction t as [|e t IH]; intros b; [reflexivity|]. cbn. now rewrite enter_same, IH. Qed.
Lemma logged_same t : map amethod (logged (renamed t)) = map amethod (logged t).
Proof.
  unfold logged, renamed. induction t as [|e t IH]; [reflexivity|]. cbn [map flat_map]. rewrite !map_app, IH. f_equal. destruct e as [| | | | | | | | | | |i en a z m due| | | | | | | | |]; try reflexivity. destruct en; try reflexivity. cbn. now rewrite Same.
Qed.
Lemma heading_same t : option_map req_method (heading (renamed t)) = option_map req_method (heading t).
Proof.
  unfold heading, renamed. assert (H : forall h h', option_map req_method h = option_map req_method h' -> option_map req_method (fold_left (fun h e => match e with XsHead _ q => Some q | XsTake _ _ _ _ _ _ => None | _ => h end) (map ren t) h) = option_map req_method (fold_left (fun h e => match e with XsHead _ q => Some q | XsTake _ _ _ _ _ _ => None | _ => h end) t h')); [|now apply H].
  induction t as [|e t IH]; intros h h' E; [exact E|]. cbn [map fold_left]. apply IH. destruct e as [| | | | | | | | | | |i en a z m due| | | | | | | | |]; try exact E; [destruct en; reflexivity|]. cbn. now rewrite Same.
Qed.
Lemma shut_same t : In XsShut (renamed t) <-> In XsShut t.
Proof.
  unfold renamed. rewrite in_map_iff. split; [intros (e & E & I)|intros I; now exists XsShut]. destruct e as [| | | | | | | | | | |i en a z m due| | | | | | | | |]; try discriminate E; [destruct en; discriminate E|exact I].
Qed.
Lemma gens_same e : ev_gens (ren e) = ev_gens e.
Proof. destruct e as [| | | | | | | | | | |i en a z m due| | | | | | | | |]; try reflexivity. destruct en; reflexivity. Qed.
Lemma method_same t e g : method_at (renamed t) (ren e) g = method_at t e g.
Proof.
  assert (L : option_map amethod (nth_error (logged (renamed t)) (ri_group g)) = option_map amethod (nth_error (logged t) (ri_group g))) by (rewrite <- !nth_error_map, logged_same; reflexivity).
  destruct e as [| | | | | | | | | | |i en a z m due| | | | | | | | |]; try exact L; [destruct en; exact L|exact (heading_same t)].
Qed.
Lemma cut_back t t1' t2' : renamed t = t1' ++ t2' -> exists t1 t2, t = t1 ++ t2 /\ t1' = renamed t1 /\ t2' = renamed t2.
Proof. intros E. apply map_eq_app in E as (t1 & t2 & -> & <- & <-). now exists t1, t2. Qed.
Lemma settled_same t g m : Settled (renamed t) g m <-> Settled t g m.
Proof.
  split; intros (t1 & e & t2 & E & I & M).
  - apply cut_back in E as (u1 & u2 & -> & -> & E). destruct u2 as [|e' u2]; [discriminate E|]. cbn in E. injection E as -> ->. exists u1, e', u2. rewrite gens_same in I. rewrite method_same in M. auto.
  - subst t. exists (renamed t1), (ren e), (renamed t2). split; [unfold renamed; now rewrite map_app|]. rewrite gens_same, method_same. auto.
Qed.
Lemma commits_same t g z e : Commits (renamed t) g z e <-> Commits t g z e.
Proof.
  split; intros C.
  - inversion C as [L|F L|m k St U L|m r St U L Sh]; subst; rewrite ?wrote_same in *; [now apply C_sent|now apply C_more|eapply C_done; [exact (proj1 (settled_same _ _ _) St)|exact U|exact L]|].
    eapply C_shut; [exact (proj1 (settled_same _ _ _) St)|unfold put_of in *; rewrite wrote_same in U; exact U|exact L|exact (proj1 (shut_same _) Sh)].
  - assert (W := wrote_same t). inversion C as [L|F L|m k St U L|m r St U L Sh]; subst; rewrite <- W in *; [now apply C_sent|now apply C_more|eapply C_done; [exact (proj2 (settled_same _ _ _) St)|exact U|exact L]|].
    eapply C_shut; [exact (proj2 (settled_same _ _ _) St)|unfold put_of in *; rewrite wrote_same; exact U|exact L|exact (proj2 (shut_same _) Sh)].
Qed.
Theorem same_wire t x : Wire (renamed t) x <-> Wire t x.
Proof.
  split; intros W.
  - destruct W as [i y N|t1 t2 a n h E I|t1 t2 g l s z e E I C|i a z h s I|g l s a n I N|g l s I N|g s I|i a z s I L]; rewrite ?begun_same, ?gives_same, ?files_same, ?book_same in *.
    + eapply W_req; exact N.
    + apply cut_back in E as (u1 & u2 & -> & -> & _). rewrite book_same in I. eapply W_got; [reflexivity|exact I].
    + apply cut_back in E as (u1 & u2 & -> & -> & _). rewrite gives_same in I. eapply W_give; [reflexivity|exact I|now apply commits_same].
    + eapply W_file; exact I.
    + eapply W_for; eassumption.
    + eapply W_none; eassumption.
    + eapply W_out_s; exact I.
    + eapply W_out_c; eassumption.
  - destruct W as [i y N|t1 t2 a n h E I|t1 t2 g l s z e E I C|i a z h s I|g l s a n I N|g l s I N|g s I|i a z s I L].
    + eapply W_req. rewrite begun_same. exact N.
    + subst t. eapply (W_got _ (renamed t1) (renamed t2)); [unfold renamed; apply map_app|now rewrite book_same].
    + subst t. eapply (W_give _ (renamed t1) (renamed t2)); [unfold renamed; apply map_app|rewrite gives_same; exact I|now apply commits_same].
    + eapply W_file. rewrite files_same. exact I.
    + eapply W_for; [rewrite gives_same; exact I|rewrite book_same; exact N].
    + eapply W_none; [rewrite gives_same; exact I|rewrite book_same; exact N].
    + eapply W_out_s. rewrite gives_same. exact I.
    + eapply W_out_c; [rewrite files_same; exact I|exact L].
Qed.
Theorem view_free t : Core (Wire (renamed t)) <-> Core (Wire t).
Proof. split; apply core_less; intros x; apply same_wire. Qed.
End View.

(** [t] is what happened, [t0] the same if the server had read each
    request as it was meant. *)
Definition M_view (t0 t : list xev) : Prop := exists f, (forall i q, req_method (f i q) = req_method q) /\ t = renamed f t0.
Theorem view_sound t0 t : M_view t0 t -> (Core (Wire t) <-> Core (Wire t0)).
Proof. intros (f & S & ->). exact (view_free f S t0). Qed.
