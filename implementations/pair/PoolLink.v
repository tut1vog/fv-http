(** * IV1364, IV1365 (file PoolLink): the executions of the connections, taken
      together, are one execution of [TRMany]

    For each client there is an execution of its connection, and for each
    connection to a server one of that.  [ds] and [o] say what is to be on
    record: what an octet was taken from, and what a request was sent for.
    Here they are put together.

    [PartLink.two_run] does this for one client and one server.  Here there
    are any number of both: first what the clients ask, then the connections
    to the servers, one after the other, then what the clients are given.  This
    is one order in which each thing comes after what it needs, and it is not
    said to be the order in which it was; what SD 2.1 judges does not ask for
    another.

    - [multi_run] (IV1364): it is an execution, if what an octet was taken from
      had come, and the request that another was sent for had been asked;
    - [multi_rec], [multi_sent]: what is on record is [ds] and [o];
    - [fam_at]: the connections of many clients as one list of events.

    Nothing is asked of whose octets they are.  No implementation is named
    here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRDesync TRRelay TRLink TRMany.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** Lists that belong to numbers, one after the other *)
Definition fam {A B : Type} (g : nat -> A -> B) (W : nat -> list A) (N : nat) : list B := flat_map (fun c => map (g c) (W c)) (seq 0 N).
Lemma fam_next {A B : Type} (g : nat -> A -> B) W N : fam g W (S N) = fam g W N ++ map (g N) (W N).
Proof. unfold fam. rewrite seq_S, flat_map_app. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma fam_at {A : Type} (W : nat -> list A) N k : at_c k (fam pair W N) = if k <? N then W k else [].
Proof.
  induction N as [|N IH]; [reflexivity|]. rewrite fam_next, at_app, IH, at_map. destruct (Nat.ltb_spec k N) as [L|L], (Nat.eqb_spec N k) as [E|E], (Nat.ltb_spec k (S N)) as [L'|L']; try lia; subst; cbn; rewrite ?app_nil_r; reflexivity.
Qed.

Section MULTI.
Variables a b : engine.
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
Variables (ds : g_X a -> nat -> option (list (nat * (g_X b * nat)))) (o : nat -> nat -> option (Origin nat)).
Definition downs (w : list (g_ev a)) : list (jev a b) := map (fun e => JDn a b e ds) w.
Definition up1 (c : nat) (w : list (g_ev b)) : list (jev a b) := map (fun e => JUp a b c e (o c)) w.
Definition upsN (W : nat -> list (g_ev b)) (N : nat) : list (jev a b) := fam (fun c e => JUp a b c e (o c)) W N.
Definition multi (w1 : list (g_ev a)) (W : nat -> list (g_ev b)) (N : nat) (w2 : list (g_ev a)) : list (jev a b) := downs w1 ++ upsN W N ++ downs w2.
Lemma downs_is w : dn a b (downs w) = w /\ forall c, ups a b c (downs w) = [].
Proof. induction w as [|e w (IH & IH')]; [split; reflexivity|]. split; [cbn; f_equal; exact IH|intros c; exact (IH' c)]. Qed.
Lemma up1_is c w : dn a b (up1 c w) = [] /\ forall c', ups a b c' (up1 c w) = if c =? c' then w else [].
Proof.
  induction w as [|e w (IH & IH')]; [split; [reflexivity|intros c'; destruct (c =? c'); reflexivity]|]. split; [exact IH|]. intros c'. specialize (IH' c'). unfold up1, ups in *. cbn [map flat_map]. rewrite IH'. destruct (c =? c'); reflexivity.
Qed.
Lemma upsN_is W N : dn a b (upsN W N) = [] /\ forall c, ups a b c (upsN W N) = if c <? N then W c else [].
Proof.
  induction N as [|N (IH & IH')]; [split; reflexivity|]. unfold upsN in *. rewrite fam_next. change (map (fun e => JUp a b N e (o N)) (W N)) with (up1 N (W N)). destruct (up1_is N (W N)) as (A & B).
  split; [rewrite dn_app, IH; exact A|]. intros c. rewrite ups_app, IH', B. destruct (Nat.ltb_spec c N) as [L|L], (Nat.eqb_spec N c) as [E|E], (Nat.ltb_spec c (S N)) as [L'|L']; try lia; subst; rewrite ?app_nil_r; reflexivity.
Qed.
Lemma multi_dn w1 W N w2 : dn a b (multi w1 W N w2) = w1 ++ w2.
Proof. unfold multi. rewrite !dn_app, (proj1 (downs_is w1)), (proj1 (downs_is w2)), (proj1 (upsN_is W N)). reflexivity. Qed.
Lemma multi_up w1 W N w2 c : ups a b c (multi w1 W N w2) = if c <? N then W c else [].
Proof. unfold multi. rewrite !ups_app, !(proj2 (downs_is _)), (proj2 (upsN_is W N)). apply app_nil_r. Qed.

Variables (w1 w2 : list (g_ev a)) (W : nat -> list (g_ev b)) (N : nat).
Hypotheses (Ra : g_run a (w1 ++ w2)) (Rb : forall c, c < N -> g_run b (W c)).
Hypothesis Quiet1 : forall x p, ~ Is_made (g_side a w1) x p.
Hypothesis Asks1 : forall i, Is_asked (g_side a (w1 ++ w2)) i -> Is_asked (g_side a w1) i.
Hypothesis Came : forall x p l c y q, Is_made (g_side a (w1 ++ w2)) x p -> ds x p = Some l -> In (c, (y, q)) l -> c < N /\ g_came b (W c) y q.
Hypothesis For : forall c j i, c < N -> Is_asked (g_side b (W c)) j -> o c j = Some (ClientRequest i) -> Is_asked (g_side a (w1 ++ w2)) i.
Lemma made_on u v x p : g_run a (u ++ v) -> Is_made (g_side a u) x p -> Is_made (g_side a (u ++ v)) x p.
Proof. intros R [(q & Q)|Q]; [left; exists q; exact (gr_for _ _ (g_grows _ La _ _ R) _ _ _ Q)|right; exact (gr_none _ _ (g_grows _ La _ _ R) _ _ Q)]. Qed.
Lemma asked_on_ u v j : g_run b (u ++ v) -> Is_asked (g_side b u) j -> Is_asked (g_side b (u ++ v)) j.
Proof. intros R (q & Q). exists q. exact (gr_asked _ _ (g_grows _ Lb _ _ R) _ _ Q). Qed.
(** IV1364 *)
Theorem multi_run : JRun a b (multi w1 W N w2).
Proof.
  assert (R1 : forall u v, w1 = u ++ v -> JRun a b (downs u)).
  { induction u as [|e u IH] using rev_ind; intros v E; [constructor|]. unfold downs. rewrite map_app. cbn [map]. fold (downs u).
    assert (Rs : g_run a (u ++ [e])) by (apply (g_front _ La _ (v ++ w2)); rewrite app_assoc, <- E; exact Ra).
    apply JR_dn; [apply (IH (e :: v)); rewrite E, <- app_assoc; reflexivity|rewrite (proj1 (downs_is u)); exact Rs|]. intros x p l c y q (Md & _) _ _. exfalso. rewrite (proj1 (downs_is u)) in Md. apply (Quiet1 x p). rewrite E. apply made_on; [rewrite <- E; exact (g_front _ La _ _ Ra)|exact Md]. }
  assert (R2 : forall n, n <= N -> JRun a b (downs w1 ++ upsN W n)).
  { induction n as [|n IH]; intros Le; [cbn; rewrite app_nil_r; exact (R1 w1 [] (eq_sym (app_nil_r _)))|]. unfold upsN. rewrite fam_next. fold (upsN W n). change (map (fun e => JUp a b n e (o n)) (W n)) with (up1 n (W n)).
    assert (R2 : forall u v, W n = u ++ v -> JRun a b (downs w1 ++ upsN W n ++ up1 n u)); [|exact (R2 (W n) [] (eq_sym (app_nil_r _)))].
    induction u as [|e u IHu] using rev_ind; intros v E; [cbn; rewrite app_nil_r; apply IH; lia|]. unfold up1. rewrite map_app. cbn [map]. fold (up1 n u). rewrite !app_assoc, <- (app_assoc (downs w1)).
    assert (Eu : ups a b n (downs w1 ++ upsN W n ++ up1 n u) = u) by (rewrite !ups_app, (proj2 (downs_is _)), (proj2 (upsN_is W n)), (proj2 (up1_is n u)), Nat.ltb_irrefl, Nat.eqb_refl; reflexivity).
    assert (Ed : dn a b (downs w1 ++ upsN W n ++ up1 n u) = w1) by (rewrite !dn_app, (proj1 (downs_is _)), (proj1 (upsN_is W n)), (proj1 (up1_is n u)); apply app_nil_r).
    assert (Rn : g_run b (W n)) by (apply Rb; lia).
    apply JR_up; [apply (IHu (e :: v)); rewrite E, <- app_assoc; reflexivity|rewrite Eu; apply (g_front _ Lb _ v); rewrite <- E; exact Rn|]. rewrite Eu, Ed. intros j i (As & _) Eo. apply Asks1. apply (For n j i); [lia| |exact Eo]. rewrite E. apply asked_on_; [rewrite <- E; exact Rn|exact As]. }
  assert (R3 : forall u v, w2 = u ++ v -> JRun a b (multi w1 W N u)); [|exact (R3 w2 [] (eq_sym (app_nil_r _)))].
  induction u as [|e u IH] using rev_ind; intros v E; [unfold multi; cbn; rewrite app_nil_r; apply R2; lia|].
  assert (Es : multi w1 W N (u ++ [e]) = multi w1 W N u ++ [JDn a b e ds]) by (unfold multi, downs; rewrite map_app, !app_assoc; reflexivity). rewrite Es.
  assert (Rs : g_run a ((w1 ++ u) ++ [e])) by (apply (g_front _ La _ v); rewrite <- !app_assoc; rewrite <- app_assoc in E; rewrite <- E; exact Ra).
  apply JR_dn; [apply (IH (e :: v)); rewrite E, <- app_assoc; reflexivity|rewrite multi_dn; exact Rs|]. rewrite multi_dn. intros x p l c y q (Md & _) Eo I. destruct (Came x p l c y q) as (Lc & Q); [|exact Eo|exact I|rewrite multi_up, (proj2 (Nat.ltb_lt _ _) Lc); exact Q].
  rewrite E. replace (w1 ++ (u ++ [e]) ++ v) with (((w1 ++ u) ++ [e]) ++ v) by now rewrite <- !app_assoc. apply made_on; [|exact Md]. rewrite <- !app_assoc. rewrite <- app_assoc in E. rewrite <- E. exact Ra.
Qed.
Lemma multi_dn_is e d : In (JDn a b e d) (multi w1 W N w2) -> d = ds.
Proof. unfold multi, downs, upsN, fam. rewrite !in_app_iff, !in_map_iff, in_flat_map. intros [(? & [= _ ->] & _)|[(? & _ & X)|(? & [= _ ->] & _)]]; try reflexivity. apply in_map_iff in X as (? & X & _). discriminate X. Qed.
Lemma multi_up_is c e d : In (JUp a b c e d) (multi w1 W N w2) -> c < N /\ d = o c.
Proof. unfold multi, downs, upsN, fam. rewrite !in_app_iff, !in_map_iff, in_flat_map. intros [(? & X & _)|[(c' & I & X)|(? & X & _)]]; [discriminate X| |discriminate X]. apply in_map_iff in X as (? & [= -> _ <-] & _). apply in_seq in I. split; [lia|reflexivity]. Qed.
Theorem multi_rec x p r : Rec_of a b (multi w1 W N w2) x p r <-> Is_made (g_side a (w1 ++ w2)) x p /\ r = ds x p.
Proof.
  assert (One : forall r, Rec_of a b (multi w1 W N w2) x p r -> Is_made (g_side a (w1 ++ w2)) x p /\ r = ds x p).
  { intros r0 (t1 & e & d & t2 & E & (Md & _) & ->). assert (d = ds) as -> by (apply (multi_dn_is e); rewrite E; apply in_or_app; right; left; reflexivity). split; [|reflexivity].
    pose proof (multi_dn w1 W N w2) as Q. rewrite E, dn_app in Q. change (dn a b (JDn a b e ds :: t2)) with ([e] ++ dn a b t2) in Q. rewrite app_assoc in Q. rewrite <- Q. apply made_on; [rewrite Q; exact Ra|exact Md]. }
  split; [apply One|]. intros (Md & ->). destruct (rec_there _ _ La _ x p multi_run) as (r0 & H); [rewrite multi_dn; exact Md|]. pose proof (One _ H) as (_ & ->). exact H.
Qed.
Theorem multi_sent c j r : Sent_as a b (multi w1 W N w2) c j r <-> c < N /\ Is_asked (g_side b (W c)) j /\ r = o c j.
Proof.
  assert (One : forall r, Sent_as a b (multi w1 W N w2) c j r -> c < N /\ Is_asked (g_side b (W c)) j /\ r = o c j).
  { intros r0 (t1 & e & d & t2 & E & (Md & _) & ->). destruct (multi_up_is c e d) as (Lc & ->); [rewrite E; apply in_or_app; right; left; reflexivity|]. split; [exact Lc|]. split; [|reflexivity].
    assert (Q : (ups a b c t1 ++ [e]) ++ ups a b c t2 = W c).
    { pose proof (multi_up w1 W N w2 c) as Q. rewrite (proj2 (Nat.ltb_lt _ _) Lc), E, ups_app in Q. rewrite <- Q, <- app_assoc. f_equal. unfold ups. cbn. rewrite Nat.eqb_refl. reflexivity. }
    rewrite <- Q. apply asked_on_; [rewrite Q; exact (Rb c Lc)|exact Md]. }
  split; [apply One|]. intros (Lc & Md & ->). destruct (sent_there _ _ Lb _ c j multi_run) as (r0 & H); [rewrite multi_up, (proj2 (Nat.ltb_lt _ _) Lc); exact Md|]. pose proof (One _ H) as (_ & _ & ->). exact H.
Qed.
Lemma multi_goods : g_good a (w1 ++ w2) -> (forall c, c < N -> g_good b (W c)) -> g_good b [] -> Goods a b (multi w1 W N w2).
Proof. intros A B C. split; [rewrite multi_dn; exact A|]. intros c. rewrite multi_up. destruct (Nat.ltb_spec c N) as [L|L]; [exact (B c L)|exact C]. Qed.
End MULTI.
