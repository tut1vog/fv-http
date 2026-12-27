(** * HS490 (3): a component's table over the groups of a connection

    [HSVtab.vtab] walks one list of intervals.  A connection's intervals
    come group by group: group [i] answers request [i], its intervals are
    [H1Joint.spans_of] of the texts of its responses, and the end decision
    falls on the last response of the last group and on no other.
    [gtable] is that walk over the groups, and this file proves the
    group-level facts the assembly needs: what a table entry is
    ([gtable_in]), that the intervals are the groups' intervals in order
    ([gtable_spans]), that a table over intervals that are a [RHccI.Seq]
    is a function of the interval ([seq_nodup], [gtable_fun]), and that a
    tag in such a table is unique ([tag_unique]).

    The responses and the method are given per group, so each component
    supplies its own: the writer its decided responses, the reader the
    responses it recorded. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun HFUri Response HFOctets HFGiven HFDuplex
  H1Joint RCore5 RField5 RResp5 HSQview HSRview HSRok HSVtab HSProjResp.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** Intervals that follow one another are pairwise different *)
Theorem seq_nodup l : RHccI.Seq l -> NoDup l.
Proof.
  intros (Ex & Ne). apply (proj2 (NoDup_nth l (0, 0))). intros i j Li Lj E.
  destruct (Nat.lt_trichotomy i j) as [Lt|[Eq|Gt]]; [|exact Eq|].
  - exfalso. pose proof (Ex i j Lt Lj) as Le. rewrite E in Le.
    pose proof (Ne j Lj) as N1. lia.
  - exfalso. pose proof (Ex j i Gt Li) as Le. rewrite <- E in Le.
    pose proof (Ne i Li) as N1. lia.
Qed.

(** A table whose intervals are different maps each interval to one
    value, whatever the values are. *)
Theorem tag_unique {A : Type} (g : list ((nat * nat) * A)) sp x y :
  NoDup (map fst g) -> In (sp, x) g -> In (sp, y) g -> x = y.
Proof.
  intros Nd Ix Iy.
  apply In_nth_error in Ix as (i & Ni). apply In_nth_error in Iy as (j & Nj).
  assert (Mi : nth_error (map fst g) i = Some sp)
    by (rewrite nth_error_map, Ni; reflexivity).
  assert (Mj : nth_error (map fst g) j = Some sp)
    by (rewrite nth_error_map, Nj; reflexivity).
  assert (Li : i < length (map fst g))
    by (assert (Nn : nth_error (map fst g) i <> None) by congruence; apply nth_error_Some in Nn; exact Nn).
  assert (Eij : i = j) by (apply (proj1 (NoDup_nth_error (map fst g)) Nd i j Li); rewrite Mi, Mj; reflexivity).
  subst j. rewrite Ni in Nj. injection Nj as ->. reflexivity.
Qed.

(** ** One group's part of a table *)
Definition one_group (rend : bool) (a : nat) (us : list bytes) (m : bytes) (ws : list response)
  : list ((nat * nat) * rview) :=
  vtab rend (length ws) 0 (spans_of a (ilens us)) (repeat m (length ws)) ws.

Lemma nth_error_repeat_some {A : Type} (x : A) n j : j < n -> nth_error (repeat x n) j = Some x.
Proof.
  revert j. induction n as [|n IH]; intros [|j] L; cbn [repeat nth_error]; try lia; [reflexivity|].
  apply IH. lia.
Qed.

Lemma one_group_spans rend a us m ws : length us = length ws ->
  map fst (one_group rend a us m ws) = spans_of a (ilens us).
Proof.
  intros L. unfold one_group. apply vtab_spans.
  - rewrite repeat_length, length_spans_of. unfold ilens. rewrite length_map. exact (eq_sym L).
  - rewrite length_spans_of. unfold ilens. rewrite length_map. exact (eq_sym L).
Qed.

(** What an entry of one group's part is: an interval of that group, and
    the view of one of its responses with the method of its request. *)
Lemma one_group_in rend a us m ws sp v : In (sp, v) (one_group rend a us m ws) ->
  In sp (spans_of a (ilens us)) /\ exists r l, In r ws /\ v = rv_of m rend l r.
Proof.
  intros I0. unfold one_group in I0.
  destruct (vtab_in_inv _ _ _ _ _ _ _ _ I0) as (j & N1 & m0 & r & M & R & Ev).
  split; [exact (nth_error_In _ _ N1)|].
  assert (Em : m0 = m).
  { pose proof (nth_error_In _ _ M) as Im. revert Im.
    generalize (length ws) as z. intros z.
    induction z as [|z IH]; cbn [repeat In];
      [intros []|intros [E|E]; [exact (eq_sym E)|exact (IH E)]]. }
  subst m0. exists r, (Nat.eqb (S (0 + j)) (length ws)).
  split; [exact (nth_error_In _ _ R)|exact Ev].
Qed.

(** ** The whole table, group by group *)
Definition gdat : Type := ((nat * list bytes) * (bytes * list response))%type.
Definition gstart (d : gdat) : nat := fst (fst d).
Definition gtexts (d : gdat) : list bytes := snd (fst d).
Definition gmeth (d : gdat) : bytes := fst (snd d).
Definition grsps (d : gdat) : list response := snd (snd d).

Fixpoint gtable (rend : bool) (ds : list gdat) : list ((nat * nat) * rview) :=
  match ds with
  | [] => []
  | d :: t =>
      match t with
      | [] => one_group rend (gstart d) (gtexts d) (gmeth d) (grsps d)
      | _ :: _ => one_group false (gstart d) (gtexts d) (gmeth d) (grsps d) ++ gtable rend t
      end
  end.

Lemma gtable_spans rend ds : (forall d, In d ds -> length (gtexts d) = length (grsps d)) ->
  map fst (gtable rend ds) = concat (map (fun d => spans_of (gstart d) (ilens (gtexts d))) ds).
Proof.
  induction ds as [|d ds IH]; intros L; [reflexivity|].
  cbn [gtable map concat]. destruct ds as [|d2 ds].
  - cbn [concat map]. rewrite app_nil_r.
    exact (one_group_spans rend _ _ _ _ (L d (or_introl eq_refl))).
  - rewrite map_app, (one_group_spans false _ _ _ _ (L d (or_introl eq_refl))).
    rewrite (IH (fun d0 I0 => L d0 (or_intror I0))). reflexivity.
Qed.

(** An entry of the table is an entry of one of the groups. *)
Lemma gtable_in rend ds sp v : In (sp, v) (gtable rend ds) ->
  exists d, In d ds /\ In (sp, v) (one_group rend (gstart d) (gtexts d) (gmeth d) (grsps d)) \/
            In d ds /\ In (sp, v) (one_group false (gstart d) (gtexts d) (gmeth d) (grsps d)).
Proof.
  induction ds as [|d ds IH]; intros I0; [destruct I0|].
  cbn [gtable] in I0. destruct ds as [|d2 ds].
  - exists d. left. split; [left; reflexivity|exact I0].
  - apply in_app_or in I0 as [I0|I0].
    + exists d. right. split; [left; reflexivity|exact I0].
    + destruct (IH I0) as (d0 & [(I1 & I2)|(I1 & I2)]).
      * exists d0. left. split; [right; exact I1|exact I2].
      * exists d0. right. split; [right; exact I1|exact I2].
Qed.

(** With the intervals a [RHccI.Seq] the table is a function of the
    interval, whatever values the groups supplied. *)
Theorem gtable_fun rend ds : RHccI.Seq (map fst (gtable rend ds)) -> FunV (gtable rend ds).
Proof.
  intros Sq sp a b Ia Ib. exact (tag_unique _ sp a b (seq_nodup _ Sq) Ia Ib).
Qed.

(** ** Two components' tables over the same groups

    The tables differ only in the responses, and where the two components
    hold the same view of each response the tables are the same list. *)
Lemma vtab_ext rend n i sps ms rs rs' :
  Forall2 (fun r r' => forall m l, rv_of m rend l r = rv_of m rend l r') rs rs' ->
  vtab rend n i sps ms rs = vtab rend n i sps ms rs'.
Proof.
  intros Hf. revert n i sps ms. induction Hf as [|r r' rs rs' Hr _ IH]; intros n i sps ms.
  - destruct sps, ms; reflexivity.
  - destruct sps as [|sp sps]; [reflexivity|]. destruct ms as [|m ms]; [reflexivity|].
    cbn [vtab]. rewrite (Hr m (Nat.eqb (S i) n)), (IH n (S i) sps ms). reflexivity.
Qed.

Lemma one_group_ext rend a us m ws ws' :
  Forall2 (fun r r' => forall m0 l, rv_of m0 rend l r = rv_of m0 rend l r') ws ws' ->
  length ws = length ws' -> one_group rend a us m ws = one_group rend a us m ws'.
Proof.
  intros Hf L. unfold one_group. rewrite L. exact (vtab_ext rend _ _ _ _ _ _ Hf).
Qed.

(** ** What HCC v1 asks of such a table *)

(** Every interval of the table is one of the writer's instances. *)
Theorem gtable_within (o : @RHccI.iobs qview) rend ds sp v :
  map fst (RHccI.ig o) = map fst (gtable rend ds) -> In (sp, v) (gtable rend ds) ->
  exists j, In (sp, j) (RHccI.ig o).
Proof.
  intros Em I0.
  assert (Im : In sp (map fst (gtable rend ds))) by exact (in_map fst _ (sp, v) I0).
  rewrite <- Em in Im. apply in_map_iff in Im as ((sp0 & j) & E & I1).
  cbn in E. subst sp0. exists j. exact I1.
Qed.

(** Every instance of the writer has a view in the table. *)
Theorem gtable_onto (o : @RHccI.iobs qview) rend ds sp j :
  map fst (RHccI.ig o) = map fst (gtable rend ds) -> In (sp, j) (RHccI.ig o) ->
  exists v, In (sp, v) (gtable rend ds).
Proof.
  intros Em I0.
  assert (Im : In sp (map fst (RHccI.ig o))) by exact (in_map fst _ (sp, j) I0).
  rewrite Em in Im. apply in_map_iff in Im as ((sp0 & v) & E & I1).
  cbn in E. subst sp0. exists v. exact I1.
Qed.

(** The method in each view is the method of the group's request, so it
    agrees with the request view wherever the tag says which request. *)
Theorem gtable_meth rend ds sp v :
  In (sp, v) (gtable rend ds) ->
  exists d, In d ds /\ In sp (spans_of (gstart d) (ilens (gtexts d))) /\ rmeth v = Some (gmeth d).
Proof.
  intros I0. destruct (gtable_in rend ds sp v I0) as (d & [(I1 & I2)|(I1 & I2)]).
  - destruct (one_group_in _ _ _ _ _ _ _ I2) as (Is & r & l & _ & ->).
    exists d. split; [exact I1|split; [exact Is|reflexivity]].
  - destruct (one_group_in _ _ _ _ _ _ _ I2) as (Is & r & l & _ & ->).
    exists d. split; [exact I1|split; [exact Is|reflexivity]].
Qed.

(** Each view is full where the framing judgement decided a boundary. *)
Theorem gtable_full rend ds :
  (forall d r, In d ds -> In r (grsps d) -> bnd_of (gmeth d) r <> None) ->
  forall sp v, In (sp, v) (gtable rend ds) -> rfullc v.
Proof.
  intros Hb sp v I0.
  destruct (gtable_in rend ds sp v I0) as (d & [(I1 & I2)|(I1 & I2)]).
  - destruct (one_group_in _ _ _ _ _ _ _ I2) as (_ & r & l & Ir & ->).
    apply rv_full. exact (Hb d r I1 Ir).
  - destruct (one_group_in _ _ _ _ _ _ _ I2) as (_ & r & l & Ir & ->).
    apply rv_full. exact (Hb d r I1 Ir).
Qed.

(** The two components' tables are the same list where they hold the same
    view of each response, group by group. *)
Lemma f2_at (rd : bool) (rs rs' : list response) :
  Forall2 (fun r r' => forall m0 rd0 l, rv_of m0 rd0 l r = rv_of m0 rd0 l r') rs rs' ->
  Forall2 (fun r r' => forall m0 l, rv_of m0 rd l r = rv_of m0 rd l r') rs rs'.
Proof.
  induction 1 as [|a b l l' H _ IH]; constructor;
    [intros m0 l0; exact (H m0 rd l0)|exact IH].
Qed.

Theorem gtable_ext rend ds ds' :
  Forall2 (fun d d' => gstart d = gstart d' /\ gtexts d = gtexts d' /\ gmeth d = gmeth d' /\
             length (grsps d) = length (grsps d') /\
             Forall2 (fun r r' => forall m0 rd0 l, rv_of m0 rd0 l r = rv_of m0 rd0 l r') (grsps d) (grsps d')) ds ds' ->
  gtable rend ds = gtable rend ds'.
Proof.
  induction 1 as [|d d' ds ds' Hd Ht IH]; [reflexivity|].
  destruct Hd as (Ea & Eu & Em & Lw & Hf).
  destruct ds as [|d2 ds]; inversion Ht as [|x y xs ys Hd2 Ht2 E1 E2]; subst; cbn [gtable].
  - rewrite Ea, Eu, Em. exact (one_group_ext rend _ _ _ _ _ (f2_at rend _ _ Hf) Lw).
  - rewrite Ea, Eu, Em, (one_group_ext false _ _ _ _ _ (f2_at false _ _ Hf) Lw).
    f_equal. exact IH.
Qed.

(** Hence the two components agree on every response. *)
Theorem gtable_agree rend ds ds' :
  RHccI.Seq (map fst (gtable rend ds)) -> gtable rend ds = gtable rend ds' ->
  Agree rokc (gtable rend ds, gtable rend ds').
Proof.
  intros Sq Et sp a b Ia Ib. cbn [fst snd] in Ia, Ib. rewrite <- Et in Ib.
  rewrite (gtable_fun rend ds Sq sp a b Ia Ib). apply rokc_refl.
Qed.

(** ** The end decision falls on the last interval of the last group *)
Lemma lastsp_app {A : Type} (l1 l2 : list A) : l2 <> [] -> lastsp (l1 ++ l2) = lastsp l2.
Proof.
  intros Ne. unfold lastsp. rewrite rev_app_distr.
  destruct (rev l2) as [|x t] eqn:E; [|reflexivity].
  exfalso. apply Ne. apply (f_equal (@rev A)) in E. rewrite rev_involutive in E. exact E.
Qed.

Lemma lastsp_in {A : Type} (l : list A) x : lastsp l = Some x -> In x l.
Proof.
  unfold lastsp. destruct (rev l) as [|y t] eqn:E; [discriminate|].
  intros Ex. injection Ex as <-. apply (f_equal (@rev A)) in E. rewrite rev_involutive in E.
  rewrite E. apply in_or_app. right. left. reflexivity.
Qed.

Lemma nodup_app_disjoint {A : Type} (l1 l2 : list A) x :
  NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; intros Nd I1 I2; [destruct I1|].
  inversion Nd as [|z zs Hn Nd' E]; subst. destruct I1 as [<-|I1].
  - apply Hn. apply in_or_app. right. exact I2.
  - exact (IH Nd' I1 I2).
Qed.

Lemma one_group_nonempty rend a us m ws : length us = length ws -> ws <> [] ->
  one_group rend a us m ws <> [].
Proof.
  intros L Ne E. apply Ne.
  destruct ws as [|w ws0]; [reflexivity|]. exfalso.
  destruct us as [|u us0]; [cbn in L; discriminate L|].
  unfold one_group in E. cbn in E. discriminate E.
Qed.

Lemma gtable_nonempty rend ds : ds <> [] ->
  (forall d, In d ds -> length (gtexts d) = length (grsps d)) ->
  (forall d, In d ds -> grsps d <> []) -> gtable rend ds <> [].
Proof.
  destruct ds as [|d ds]; intros Ne L N; [destruct (Ne eq_refl)|].
  cbn [gtable]. destruct ds as [|d2 ds].
  - exact (one_group_nonempty rend _ _ _ _ (L d (or_introl eq_refl)) (N d (or_introl eq_refl))).
  - intros E. apply app_eq_nil in E as (E1 & _).
    exact (one_group_nonempty false _ _ _ _ (L d (or_introl eq_refl)) (N d (or_introl eq_refl)) E1).
Qed.

(** HCC v1's one representation of termination, on such a table: the end
    decision is on the last interval of the last group and on no other. *)
Theorem gtable_close rend ds sp v b :
  (forall d, In d ds -> length (gtexts d) = length (grsps d)) ->
  (forall d, In d ds -> grsps d <> []) ->
  NoDup (map fst (gtable rend ds)) ->
  In (sp, v) (gtable rend ds) -> rclose v = Some b ->
  (b = true <-> rend = true /\ lastsp (map fst (gtable rend ds)) = Some sp).
Proof.
  induction ds as [|d ds IH]; intros L N Nd I0 Ec; [destruct I0|].
  assert (Ld : length (gtexts d) = length (grsps d)) by exact (L d (or_introl eq_refl)).
  assert (Ls : length (spans_of (gstart d) (ilens (gtexts d))) = length (grsps d)).
  { rewrite length_spans_of. unfold ilens. rewrite length_map. exact Ld. }
  destruct ds as [|d2 ds].
  - cbn [gtable] in Nd, I0 |- *.
    rewrite (one_group_spans rend _ _ _ _ Ld) in Nd |- *.
    unfold one_group in I0. rewrite <- Ls in I0.
    exact (vtab_close rend _ _ _ sp v b Nd I0 Ec).
  - assert (Ne2 : map fst (gtable rend (d2 :: ds)) <> []).
    { intros E. apply map_eq_nil in E.
      exact (gtable_nonempty rend (d2 :: ds) ltac:(discriminate)
               (fun d0 I1 => L d0 (or_intror I1)) (fun d0 I1 => N d0 (or_intror I1)) E). }
    cbn [gtable] in Nd, I0 |- *. rewrite map_app in Nd |- *.
    rewrite (lastsp_app _ _ Ne2).
    rewrite (one_group_spans false _ _ _ _ Ld) in Nd.
    apply in_app_or in I0 as [I1|I1].
    + destruct (one_group_in _ _ _ _ _ _ _ I1) as (Is & r & l & _ & ->).
      cbn [rclose rv_of] in Ec. injection Ec as <-.
      split; [discriminate|]. intros (_ & El). exfalso.
      exact (nodup_app_disjoint _ _ sp Nd Is (lastsp_in _ sp El)).
    + apply IH.
      * intros d0 I2. exact (L d0 (or_intror I2)).
      * intros d0 I2. exact (N d0 (or_intror I2)).
      * exact (NoDup_app_remove_l _ _ Nd).
      * exact I1.
      * exact Ec.
Qed.
