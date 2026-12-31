(** * IV1090 (file DeltaCliWalk): a client reads responses, by itself

    A client that has the octets [x], and is waiting for the answers to
    requests with the methods [ms], reads one response after the other.  It
    goes by its own parser, which may be more lenient than the strict grammar
    ([rp] is any profile of [Response]), and it sees neither numbers nor
    places of the sender.
    - [Walk x e i a]: it has read [e] responses, [i] of them final, and
      stands at octet [a];
    - [Half x i a z]: there it has the octets up to [z] of the answer to
      request [i], and no response ended before the last of these.

    [walk_row], [half_row]: if [x] is a front part of a row of texts each of
    which is, by the strict grammar, one response for the method of its
    request ([Told]), the client stands at the begin of a text of that row,
    counts as the sender does, and what it has in part is of that one text.
    No program is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response.
From IVLife Require Import HccClient.
From IVLife Require RplyPlus HapRespOut.
From DMCommon Require Import Compose.
From IVDelta Require Import DeltaFact DeltaTable DeltaRespText DeltaCliText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section WALK.
Variables (rp : RProfile) (ms : list bytes).
Inductive Walk (x : bytes) : nat -> nat -> nat -> Prop :=
| W0 : Walk x 0 0 0
| WS e i a m v rest c : Walk x e i a -> nth_error ms i = Some m -> Response.Resp rp false m (skipn a x) v rest c ->
    Walk x (S e) (if 200 <=? rsp_status v then S i else i) (length x - length rest).
Definition Half (x : bytes) (i a z : nat) : Prop := exists e m, Walk x e i a /\ nth_error ms i = Some m /\ a < z <= length x /\ forall n, ~ RplyPlus.c_end rp m (firstn (pred (z - a)) (skipn a x)) n.

Definition ends_ (l : list item) : nat := length (filter (fun y => snd (fst y)) l).
Lemma ends_app a b : ends_ (a ++ b) = ends_ a + ends_ b. Proof. unfold ends_. rewrite filter_app, length_app. reflexivity. Qed.
Record Told (L : list item) : Prop := mkTold {
  to_no : forall p i f t, nth_error L p = Some (i, f, t) -> i = ends_ (firstn p L) /\ t <> [];
  to_one : forall p i f t m, nth_error L p = Some (i, f, t) -> nth_error ms i = Some m -> exists s, Strict m t s /\ f = (200 <=? s) }.

Variables (L : list item) (x : bytes).
Hypotheses (T : Told L) (F : starts x (concat (txs L))).
Lemma row_at p y : nth_error L p = Some y -> skipn (at_us (txs L) p) (concat (txs L)) = snd y ++ concat (txs (skipn (S p) L)) /\ at_us (txs L) (S p) = at_us (txs L) p + length (snd y) /\ at_us (txs L) (S p) <= length (concat (txs L)).
Proof.
  intros E. destruct (nth_error_split _ _ E) as (l1 & l2 & -> & <-).
  assert (E1 : firstn (length l1) (txs (l1 ++ y :: l2)) = txs l1) by (unfold txs; rewrite firstn_map, firstn_app, firstn_all, Nat.sub_diag; cbn; rewrite app_nil_r; reflexivity).
  assert (E2 : firstn (S (length l1)) (txs (l1 ++ y :: l2)) = txs l1 ++ [snd y]) by (unfold txs; rewrite firstn_map, firstn_app, firstn_all2 by lia; replace (S (length l1) - length l1) with 1 by lia; cbn [firstn]; rewrite map_app; reflexivity).
  assert (E3 : skipn (S (length l1)) (l1 ++ y :: l2) = l2) by (rewrite skipn_app, skipn_all2 by lia; replace (S (length l1) - length l1) with 1 by lia; reflexivity).
  assert (E4 : concat (txs (l1 ++ y :: l2)) = concat (txs l1) ++ snd y ++ concat (txs l2)) by (unfold txs; rewrite map_app, concat_app; reflexivity).
  unfold at_us. rewrite E1, E2, E3, E4, concat_app. cbn [concat]. rewrite app_nil_r, !length_app. split; [|lia]. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.
Lemma past p : length L <= p -> at_us (txs L) p = length (concat (txs L)).
Proof. intros H. unfold at_us, txs. rewrite firstn_all2 by (rewrite length_map; exact H). reflexivity. Qed.
Theorem walk_row e i a : Walk x e i a -> e <= length L /\ i = ends_ (firstn e L) /\ a = at_us (txs L) e /\ a <= length x.
Proof.
  destruct F as (z & Ez). induction 1 as [|e i a m v rest c W (I1 & I2 & I3 & I4) Em R]; [repeat split; cbn; lia|].
  pose proof (HccClient.resp_more _ _ _ _ _ _ z R) as R'. rewrite <- HccClient.skipn_low, <- Ez in R' by exact I4.
  destruct (nth_error L e) as [((j, f), t)|] eqn:Ee.
  2: { exfalso. apply nth_error_None in Ee. rewrite I3, (past _ Ee), skipn_all in R'. exact (HccClient.resp_some _ _ _ _ _ R'). }
  destruct (to_no _ T _ _ _ _ Ee) as (Ej & _). rewrite <- I2 in Ej. subst j. destruct (to_one _ T _ _ _ _ _ Ee Em) as (s & (w & c1 & Sw & Sr) & Ef).
  destruct (row_at _ _ Ee) as (R1 & R2 & R3). cbn [snd] in *. rewrite I3, R1 in R'. destruct (resp_agree _ _ _ _ _ _ _ _ _ _ (Sr _) R') as (Er & Q). destruct Q as (_ & St & _).
  assert (Lx : length (concat (txs L)) = length x + length z) by (rewrite Ez; apply length_app).
  assert (Lr : length (concat (txs (skipn (S e) L))) = length rest + length z) by (rewrite <- Er; apply length_app).
  pose proof (f_equal (@length _) R1) as Lk. rewrite length_skipn, length_app in Lk.
  assert (Le : e < length L) by (apply nth_error_Some; congruence). split; [lia|]. split; [|split; [lia|lia]].
  assert (En : ends_ (firstn (S e) L) = ends_ (firstn e L) + if f then 1 else 0).
  { destruct (nth_error_split _ _ Ee) as (l1 & l2 & El & Ll). rewrite El, <- Ll, !firstn_app, firstn_all2 by lia. rewrite firstn_all, Nat.sub_diag. replace (S (length l1) - length l1) with 1 by lia. cbn [firstn]. rewrite app_nil_r, ends_app. f_equal. unfold ends_. cbn. destruct f; reflexivity. }
  rewrite St, Sw, <- Ef, En. destruct f; lia.
Qed.
Theorem half_row i a z : Half x i a z -> exists p f t, nth_error L p = Some (i, f, t) /\ a = at_us (txs L) p /\ a < z <= a + length t.
Proof.
  intros (e & m & W & Em & Lz & N). destruct (walk_row _ _ _ W) as (E1 & E2 & E3 & E4). destruct F as (y & Ey). assert (Lx : length (concat (txs L)) = length x + length y) by (rewrite Ey; apply length_app).
  destruct (nth_error L e) as [((j, f), t)|] eqn:Ee.
  2: { exfalso. apply nth_error_None in Ee. rewrite (past _ Ee) in E3. lia. }
  destruct (to_no _ T _ _ _ _ Ee) as (Ej & _). rewrite <- E2 in Ej. subst j. exists e, f, t. split; [exact Ee|]. split; [exact E3|]. split; [lia|].
  destruct (Nat.le_gt_cases z (a + length t)) as [Lt|Lt]; [exact Lt|exfalso]. destruct (to_one _ T _ _ _ _ _ Ee Em) as (s & (w & c1 & _ & Sr) & _). destruct (row_at _ _ Ee) as (R1 & _). cbn [snd] in R1.
  assert (Sk : skipn a x ++ y = t ++ concat (txs (skipn (S e) L))) by (rewrite <- R1, <- E3, Ey, HccClient.skipn_low by exact E4; reflexivity).
  set (n := pred (z - a)) in *. assert (Ln : length t <= n) by (unfold n; lia).
  assert (Fr : firstn n (skipn a x) = t ++ firstn (n - length t) (concat (txs (skipn (S e) L)))).
  { transitivity (firstn n (t ++ concat (txs (skipn (S e) L)))); [|rewrite firstn_app, firstn_all2 by exact Ln; reflexivity]. rewrite <- Sk, firstn_app, (proj2 (Nat.sub_0_le n _)) by (rewrite length_skipn; unfold n; lia). cbn [firstn]. rewrite app_nil_r. reflexivity. }
  rewrite Fr in N. apply (N (length t)). eexists w, _, c1. split; [eapply Resp_mono; [apply rprofile_le_strict|apply Sr]|]. rewrite length_app. reflexivity.
Qed.
(** A response that was read whole is one text of the row, to its end, and it
    is final for the client where it is for the sender. *)
Theorem whole_row e i a m v rest c : Walk x e i a -> nth_error ms i = Some m -> Response.Resp rp false m (skipn a x) v rest c ->
  exists t, nth_error L e = Some (i, 200 <=? rsp_status v, t) /\ a = at_us (txs L) e /\ length x - length rest = a + length t /\ a + length t <= length x.
Proof.
  intros W Em R. destruct (walk_row _ _ _ W) as (_ & I2 & I3 & _). destruct (walk_row _ _ _ (WS _ _ _ _ _ _ _ _ W Em R)) as (J1 & J2 & J3 & J4).
  destruct (nth_error L e) as [((j, f), t)|] eqn:Ee; [|apply nth_error_None in Ee; lia]. destruct (to_no _ T _ _ _ _ Ee) as (Ej & _). rewrite <- I2 in Ej. subst j. destruct (row_at _ _ Ee) as (_ & R2 & _). cbn [snd] in R2.
  exists t. split; [|split; [exact I3|split; [rewrite J3, R2, I3; reflexivity|rewrite I3, <- R2, <- J3; exact J4]]]. do 3 f_equal.
  assert (En : ends_ (firstn (S e) L) = ends_ (firstn e L) + if f then 1 else 0).
  { destruct (nth_error_split _ _ Ee) as (l1 & l2 & El & Ll). rewrite El, <- Ll, !firstn_app, firstn_all2 by lia. rewrite firstn_all, Nat.sub_diag. replace (S (length l1) - length l1) with 1 by lia. cbn [firstn]. rewrite app_nil_r, ends_app. f_equal. unfold ends_. cbn. destruct f; reflexivity. }
  rewrite <- J2, <- I2 in En. destruct f, (200 <=? rsp_status v); try reflexivity; lia.
Qed.
End WALK.
