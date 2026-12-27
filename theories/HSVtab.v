(** * HS490 (2): the shape of a component's table of response views

    A component's table pairs each response's interval with its view of
    that response.  Both components build it the same way: walk the
    intervals in order, and at each one take the view of the response that
    lies there, with the method of the request it answers; the writer's
    end decision falls on the last interval and on no other
    ([HSRview.rv_close_last]).  [vtab] is that walk, and this file proves
    what HCC v1 asks of such a table: it is a function of the interval
    ([vtab_fun]), its intervals are exactly the ones given
    ([vtab_spans]), each view is full where the framing judgement decided
    one ([vtab_full]), the method is the one of the request
    ([vtab_meth]), and the end decision is on the last interval
    ([vtab_close]).

    Nothing here is about a run: [vtab] takes the intervals, the methods
    and the responses as given, so that the run can supply them from each
    component's own data. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun HFUri Response HFOctets HFGiven HFDuplex RCore5 RField5 RResp5 HSQview HSRview HSRok.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Definition lastsp {A : Type} (l : list A) : option A :=
  match rev l with x :: _ => Some x | [] => None end.

Lemma lastsp_nth {A : Type} (l : list A) : lastsp l = nth_error l (length l - 1).
Proof.
  induction l as [|a l IH] using rev_ind; [reflexivity|].
  unfold lastsp. rewrite rev_app_distr. cbn [rev app].
  rewrite length_app. cbn [length]. replace (length l + 1 - 1) with (length l) by lia.
  rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

(** [n] is the number of intervals in all and [i] the one this call
    starts at, so that the end decision falls on the last. *)
Fixpoint vtab (rend : bool) (n i : nat) (sps : list (nat * nat)) (ms : list bytes) (rs : list response)
  : list ((nat * nat) * rview) :=
  match sps, ms, rs with
  | sp :: sps', m :: ms', r :: rs' =>
      (sp, rv_of m rend (Nat.eqb (S i) n) r) :: vtab rend n (S i) sps' ms' rs'
  | _, _, _ => []
  end.

Lemma vtab_nth rend n i sps ms rs j sp m r :
  nth_error sps j = Some sp -> nth_error ms j = Some m -> nth_error rs j = Some r ->
  nth_error (vtab rend n i sps ms rs) j = Some (sp, rv_of m rend (Nat.eqb (S (i + j)) n) r).
Proof.
  revert i sps ms rs. induction j as [|j IH]; intros i [|sp0 sps] [|m0 ms] [|r0 rs] N1 N2 N3;
    cbn [nth_error vtab] in *; try discriminate.
  - injection N1 as <-. injection N2 as <-. injection N3 as <-.
    rewrite Nat.add_0_r. reflexivity.
  - rewrite (IH (S i) sps ms rs N1 N2 N3). replace (S i + j) with (i + S j) by lia. reflexivity.
Qed.

Lemma vtab_nth_inv rend n i sps ms rs j sp v :
  nth_error (vtab rend n i sps ms rs) j = Some (sp, v) ->
  nth_error sps j = Some sp /\ exists m r, nth_error ms j = Some m /\ nth_error rs j = Some r /\
    v = rv_of m rend (Nat.eqb (S (i + j)) n) r.
Proof.
  revert i sps ms rs. induction j as [|j IH]; intros i [|sp0 sps] [|m0 ms] [|r0 rs] N;
    cbn [nth_error vtab] in *; try discriminate N.
  - injection N as <- <-. rewrite Nat.add_0_r.
    split; [reflexivity|]. exists m0, r0. split; [reflexivity|split; [reflexivity|reflexivity]].
  - destruct (IH (S i) sps ms rs N) as (N1 & m & r & N2 & N3 & Ev).
    split; [exact N1|]. exists m, r. split; [exact N2|split; [exact N3|]].
    rewrite Ev. replace (S i + j) with (i + S j) by lia. reflexivity.
Qed.

Lemma vtab_in_inv rend n i sps ms rs sp v :
  In (sp, v) (vtab rend n i sps ms rs) ->
  exists j, nth_error sps j = Some sp /\ exists m r, nth_error ms j = Some m /\
    nth_error rs j = Some r /\ v = rv_of m rend (Nat.eqb (S (i + j)) n) r.
Proof.
  intros I0. apply In_nth_error in I0 as (j & N).
  destruct (vtab_nth_inv rend n i sps ms rs j sp v N) as (N1 & m & r & N2 & N3 & Ev).
  exists j. split; [exact N1|]. exists m, r. split; [exact N2|split; [exact N3|exact Ev]].
Qed.

(** The intervals of the table are the ones it was given. *)
Lemma vtab_spans rend n i sps ms rs : length ms = length sps -> length rs = length sps ->
  map fst (vtab rend n i sps ms rs) = sps.
Proof.
  revert i ms rs. induction sps as [|sp sps IH]; intros i [|m ms] [|r rs] L1 L2;
    cbn [length map vtab] in *; try discriminate; try reflexivity.
  rewrite (IH (S i) ms rs ltac:(lia) ltac:(lia)). reflexivity.
Qed.

(** It is a function of the interval as soon as the intervals differ. *)
Theorem vtab_fun rend n i sps ms rs : NoDup sps -> FunV (vtab rend n i sps ms rs).
Proof.
  intros Nd sp a b Ia Ib.
  destruct (vtab_in_inv rend n i sps ms rs sp a Ia) as (j1 & N1 & m1 & r1 & M1 & R1 & Ea).
  destruct (vtab_in_inv rend n i sps ms rs sp b Ib) as (j2 & N2 & m2 & r2 & M2 & R2 & Eb).
  pose proof (proj1 (NoDup_nth_error sps) Nd) as Hnd.
  assert (Lj : j1 < length sps).
  { assert (Nn : nth_error sps j1 <> None) by congruence. apply nth_error_Some in Nn. exact Nn. }
  assert (Ej : j1 = j2) by (apply (Hnd j1 j2 Lj); rewrite N1, N2; reflexivity).
  subst j2. rewrite N1 in N2. rewrite M1 in M2. rewrite R1 in R2.
  injection M2 as <-. injection R2 as <-. rewrite Ea, Eb. reflexivity.
Qed.

(** Every view is full where the framing judgement decided a boundary. *)
Theorem vtab_full rend n i sps ms rs :
  (forall j m r, nth_error ms j = Some m -> nth_error rs j = Some r -> bnd_of m r <> None) ->
  forall sp v, In (sp, v) (vtab rend n i sps ms rs) -> rfullc v.
Proof.
  intros Hb sp v I0.
  destruct (vtab_in_inv rend n i sps ms rs sp v I0) as (j & _ & m & r & M & R & ->).
  apply rv_full. exact (Hb j m r M R).
Qed.

(** The method in a view is the method the table was given. *)
Theorem vtab_meth rend n i sps ms rs j sp m r :
  nth_error sps j = Some sp -> nth_error ms j = Some m -> nth_error rs j = Some r ->
  exists v, nth_error (vtab rend n i sps ms rs) j = Some (sp, v) /\ rmeth v = Some m.
Proof.
  intros N1 N2 N3. eexists. split; [exact (vtab_nth rend n i sps ms rs j sp m r N1 N2 N3)|reflexivity].
Qed.

(** The end decision falls on the last interval and on no other. *)
Theorem vtab_close rend sps ms rs sp v b :
  NoDup sps -> In (sp, v) (vtab rend (length sps) 0 sps ms rs) -> rclose v = Some b ->
  (b = true <-> rend = true /\ lastsp sps = Some sp).
Proof.
  intros Nd I0 Ec.
  destruct (vtab_in_inv rend (length sps) 0 sps ms rs sp v I0) as (j & N1 & m & r & _ & _ & Ev).
  assert (Lj : j < length sps) by (apply nth_error_Some; rewrite N1; discriminate).
  pose proof (proj1 (NoDup_nth_error sps) Nd) as Hnd.
  assert (Eb : b = andb rend (Nat.eqb (S j) (length sps))).
  { rewrite Ev in Ec. cbn [rclose rv_of] in Ec. injection Ec as <-.
    try reflexivity; f_equal; f_equal; lia. }
  rewrite lastsp_nth, Eb. destruct rend; cbn [andb].
  - destruct (Nat.eqb_spec (S j) (length sps)) as [Ej|Ej].
    + split; [intros _; split; [reflexivity|]|intros _; reflexivity].
      replace (length sps - 1) with j by lia. exact N1.
    + split; [discriminate|]. intros (_ & El). exfalso. apply Ej.
      assert (Ejj : j = length sps - 1) by (apply (Hnd j (length sps - 1) Lj); rewrite N1, El; reflexivity).
      lia.
  - split; [discriminate|]. intros (E & _). discriminate E.
Qed.
