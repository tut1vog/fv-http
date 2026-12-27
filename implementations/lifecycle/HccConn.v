(** * IV617, IV620: views of responses on one connection used in sequence

    [RResp5] keeps, beside the places of the responses, a view of each one
    written and of each one recorded.  On the connections here the
    responses are numbered by their place: [ig] is [made_for pl], [ic] is
    [taken_as (firstn c pl)].  So the views are two lists, [W] and [Rv],
    laid over the same places ([views_of]).

    - [conn_wf], [end_wf]: when these are well-formed.  The condition of
      [end_wf] is [Last_only]: a response that announces the end of the
      connection is the last one.  The end decision ([ends_after]) is that
      of the last view; it is not a second fact;
    - [conn_agree]: they agree, if views with the same number do;
    - [conn_full]: they are complete, if each view is.
    - [resp_view]: the view of a response that a component wrote or read, by
      code, method, content and announced end.  The boundary [bnd_of] is
      that of a response with Content-Length, the only ones of this domain.
    Nothing of a program is here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Response RHccI RHop4 RResp5.
From FvHttp Require Import HSExec.
From IVLife Require Import HapFwdRec HapRespObs.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition views_of {R : Type} (pl : list span) (c : nat) (W Rv : list R) : list (span * R) * list (span * R) := (combine pl W, combine (firstn c pl) Rv).
Lemma in_views {S R : Type} (l : list S) (l' : list R) s r : In (s, r) (combine l l') -> exists i, nth_error l i = Some s /\ nth_error l' i = Some r.
Proof.
  intros I. apply In_nth_error in I as (i & E). rewrite nth_combine in E. exists i. destruct (nth_error l i) as [s'|]; [|discriminate E]. destruct (nth_error l' i) as [r'|]; [|discriminate E]. injection E as -> ->. auto.
Qed.
Lemma views_in {S R : Type} (l : list S) (l' : list R) i s : length l' = length l -> nth_error l i = Some s -> exists r, nth_error l' i = Some r /\ In (s, r) (combine l l').
Proof.
  intros L E. assert (Li : i < length l') by (rewrite L; apply nth_error_Some; congruence). destruct (nth_error l' i) as [r|] eqn:F; [|apply nth_error_None in F; lia]. exists r. split; [reflexivity|]. apply (nth_error_In _ i). rewrite nth_combine, E, F. reflexivity.
Qed.
Lemma seq_nth (l : list span) i j s : Seq l -> nth_error l i = Some s -> nth_error l j = Some s -> i = j.
Proof.
  intros (E & N) Hi Hj. assert (Li : i < length l) by (apply nth_error_Some; congruence). assert (Lj : j < length l) by (apply nth_error_Some; congruence).
  pose proof (nth_error_nth _ _ (0, 0) Hi) as Qi. pose proof (nth_error_nth _ _ (0, 0) Hj) as Qj. pose proof (N i Li) as Ni. rewrite Qi in Ni.
  destruct (Nat.lt_trichotomy i j) as [L|[L|L]]; [|exact L|]; [pose proof (E i j L Lj) as X|pose proof (E j i L Li) as X]; rewrite Qi, Qj in X; lia.
Qed.

Section CONN.
Context {V R : Type} (mV : V -> option bytes) (mR : R -> option bytes) (mC : R -> option bool).
Variables (o : @iobs V) (pl : list span) (c : nat) (W Rv : list R).
Hypotheses (G : ig o = made_for pl) (Co : ic o = taken_as (firstn c pl)) (Sq : Seq pl) (LW : length W = length pl) (LR : length Rv = length (firstn c pl)).
Local Abbreviation p := (views_of pl c W Rv).

Lemma at_written s r i : In (s, r) (fst p) -> nth_error pl i = Some s -> nth_error W i = Some r.
Proof. intros I E. apply in_views in I as (i' & E' & F). rewrite (seq_nth pl i i' s Sq E E'). exact F. Qed.
Lemma cut_nth i s : nth_error (firstn c pl) i = Some s -> nth_error pl i = Some s.
Proof. rewrite nth_error_firstn. destruct (i <? c); [auto|discriminate]. Qed.
Lemma at_read s r i : In (s, r) (snd p) -> nth_error pl i = Some s -> nth_error Rv i = Some r.
Proof. intros I E. apply in_views in I as (i' & E' & F). rewrite (seq_nth pl i i' s Sq E (cut_nth _ _ E')). exact F. Qed.

(** Each view names the method of the request with its number, as the
    component itself has that request. *)
Theorem conn_wf : (forall i r sp v, nth_error W i = Some r -> nth_error (ir o) i = Some (sp, v) -> magree (mR r) (mV v)) ->
  (forall i r w sp v, nth_error Rv i = Some r -> iw o = Some w -> nth_error w i = Some (sp, v) -> magree (mR r) (mV v)) -> ConnWF mV mR o p.
Proof.
  intros Mw Mr. split; [|split; [|split; [|split; [|split]]]].
  - intros s a b Ia Ib. destruct (in_views _ _ _ _ Ia) as (i & E & F). pose proof (at_written s b i Ib E). congruence.
  - intros s a b Ia Ib. destruct (in_views _ _ _ _ Ia) as (i & E & F). pose proof (at_read s b i Ib (cut_nth _ _ E)). congruence.
  - intros s r I. destruct (in_views _ _ _ _ I) as (i & E & _). exists (Some i). rewrite G. apply made_in. exact E.
  - intros s r I. destruct (in_views _ _ _ _ I) as (i & E & _). exists i. rewrite Co. apply taken_in. exact E.
  - intros s j r sp v I N Iv. rewrite G in I. apply made_in in I. exact (Mw j r sp v (at_written s r j Iv I) N).
  - intros i s r w sp v I Ew N Iv. rewrite Co in I. apply taken_in in I. exact (Mr i r w sp v (at_read s r i Iv (cut_nth _ _ I)) Ew N).
Qed.

(** Announced ends (IV-O404). *)
Definition Last_only : Prop := forall i r, nth_error W i = Some r -> mC r = Some true -> S i = length W.
Definition ends_after : bool := match rev W with r :: _ => match mC r with Some b => b | None => false end | [] => false end.
Lemma combine_snoc {S T : Type} (l : list S) : forall (l' : list T) a b, length l = length l' -> combine (l ++ [a]) (l' ++ [b]) = combine l l' ++ [(a, b)].
Proof. induction l as [|x l IH]; intros [|z l'] a b L; try discriminate L; [reflexivity|]. injection L as L. cbn. rewrite (IH _ _ _ L). reflexivity. Qed.
Lemma last_made l : l <> [] -> forall s, last_resp (IObs (V := V) None [] None (made_for l) []) = Some s <-> nth_error l (length l - 1) = Some s.
Proof using.
  clear. intros N s. unfold last_resp. cbn [ig]. destruct (exists_last N) as (l' & a & ->). unfold made_for. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, seq_S, map_app. cbn [map]. rewrite combine_snoc by (rewrite length_map, length_seq; reflexivity). rewrite rev_app_distr. cbn.
  rewrite Nat.sub_0_r, nth_error_app2, Nat.sub_diag by lia. cbn. tauto.
Qed.
Theorem end_wf : Last_only -> EndWF mC o (fst p) ends_after.
Proof using G Sq LW.
  clear Co LR. intros Lo s a r b I Iv Eb. rewrite G in I. destruct (in_views _ _ _ _ Iv) as (i & E & F). assert (Li : i < length W) by (apply nth_error_Some; congruence).
  assert (Np : pl <> []) by (intros ->; destruct i; discriminate E). assert (Nw : W <> []) by (intros ->; destruct i; discriminate F).
  assert (La : last_resp o = Some s <-> nth_error pl (length pl - 1) = Some s) by (unfold last_resp; rewrite G; exact (last_made pl Np s)). rewrite La.
  assert (En : forall r', nth_error W (length W - 1) = Some r' -> ends_after = match mC r' with Some x => x | None => false end).
  { intros r' E'. unfold ends_after. destruct (exists_last Nw) as (W' & z & Ez). rewrite Ez in *. rewrite rev_app_distr. cbn. rewrite length_app, nth_error_app2 in E' by (cbn; lia). cbn [length] in E'. replace (length W' + 1 - 1 - length W') with 0 in E' by lia. injection E' as ->. reflexivity. }
  split.
  - intros ->. pose proof (Lo i r F Eb) as Lt. assert (Ei : i = length W - 1) by lia. split; [rewrite Ei in F; rewrite (En r F), Eb; reflexivity|]. rewrite <- LW, <- Ei. exact E.
  - intros (Ee & El). rewrite <- LW in El. pose proof (seq_nth pl _ _ s Sq E El) as Ei. rewrite Ei in F. rewrite (En r F), Eb in Ee. exact Ee.
Qed.

(** If the last response does not show what it announces, the end decision
    is not known.  [ends_after] is then [false], but nothing rests on it:
    either value will do. *)
Theorem end_free rend : Last_only -> (forall r, nth_error W (length W - 1) = Some r -> mC r = None) -> EndWF mC o (fst p) rend.
Proof using G Sq LW.
  clear Co LR. intros Lo No s a r b I Iv Eb. destruct (in_views _ _ _ _ Iv) as (i & E & F). assert (Li : i < length W) by (apply nth_error_Some; congruence).
  assert (Np : pl <> []) by (intros ->; destruct i; discriminate E).
  assert (La : last_resp o = Some s <-> nth_error pl (length pl - 1) = Some s) by (unfold last_resp; rewrite G; exact (last_made pl Np s)). rewrite La.
  split.
  - intros ->. pose proof (Lo i r F Eb) as Lt. assert (Ei : i = length W - 1) by lia. rewrite Ei in F. pose proof (No r F). congruence.
  - intros (_ & El). rewrite <- LW in El. pose proof (seq_nth pl _ _ s Sq E El) as Ei. rewrite Ei in F. pose proof (No r F). congruence.
Qed.

(** And the condition is needed: without it no end decision will do. *)
Theorem end_needs rend : EndWF mC o (fst p) rend -> Last_only.
Proof using G Sq LW.
  clear Co LR. intros Ew i r F Eb. assert (Li : i < length W) by (apply nth_error_Some; congruence). destruct (nth_error pl i) as [s|] eqn:E; [|apply nth_error_None in E; lia].
  assert (Np : pl <> []) by (intros ->; destruct i; discriminate E). assert (Iv : In (s, r) (fst p)) by (apply (nth_error_In _ i); cbn [views_of fst]; rewrite nth_combine, E, F; reflexivity).
  assert (I : In (s, Some i) (ig o)) by (rewrite G; apply made_in; exact E). destruct (proj1 (Ew s (Some i) r true I Iv Eb) eq_refl) as (_ & La). unfold last_resp in La. rewrite G in La. apply (last_made pl Np) in La.
  pose proof (seq_nth pl _ _ s Sq E La). lia.
Qed.

Theorem conn_agree (rok : R -> R -> Prop) : (forall i a b, nth_error W i = Some a -> nth_error Rv i = Some b -> rok a b) -> Agree rok p.
Proof. intros A s a b Ia Ib. destruct (in_views _ _ _ _ Ia) as (i & E & F). exact (A i a b F (at_read s b i Ib E)). Qed.
Theorem conn_full (full : R -> Prop) : Forall full W -> Forall full Rv -> ConnFull full o p.
Proof using G Co LW LR.
  rewrite !Forall_forall. intros Fw Fr. split; [|split].
  - intros s j I. rewrite G in I. apply made_in in I. destruct (views_in pl W j s LW I) as (r & E & Iv). exists r. split; [exact Iv|exact (Fw r (nth_error_In _ _ E))].
  - intros s I. exfalso. rewrite G in I. unfold made_for in I. apply in_combine_r in I. apply in_map_iff in I as (x & E & _). discriminate E.
  - intros i s I. rewrite Co in I. apply taken_in in I. destruct (views_in (firstn c pl) Rv i s LR I) as (r & E & Iv). exists r. split; [exact Iv|exact (Fr r (nth_error_In _ _ E))].
Qed.
Lemma no_conn_level s : ~ In (s, None) (ig o).
Proof. rewrite G. unfold made_for. intros I. apply in_combine_r in I. apply in_map_iff in I as (x & E & _). discriminate E. Qed.
End CONN.

(** ** Views of responses *)
Definition bnd_of (m : bytes) (code : nat) (body : bytes) : bnd := if no_body m code then NoBody else Len (length body).
Definition resp_view (code : nat) (m : option bytes) (body : bytes) (close : bool) : rview :=
  RV (Some code) m (Some Final) (option_map (fun m => bnd_of m code body) m) (Some close).
(** Nothing is known: for a response the model does not look into. *)
Definition no_view : rview := RV None None None None None.
Lemma resp_view_full code m body close : rfullc (resp_view code (Some m) body close).
Proof. repeat split; discriminate. Qed.
Lemma resp_view_fwd code m b1 b2 c1 c2 : rfwdc (resp_view code (Some m) b1 c1) (resp_view code (Some m) b2 c2).
Proof. repeat split; intros x y E E'; cbn in E, E'; congruence. Qed.
