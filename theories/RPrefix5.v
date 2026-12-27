(** * SD-II-R-V (R121–R124): execution prefixes, early responses, shared fetch, retry and revalidation

    - R121, prefixes: a client that has recorded only the first of its
      responses so far is judged on that prefix; a violation found there
      is not undone by the records that follow ([hcci_cprefix],
      [cprefix_viol]), provided the client records its responses in
      request order ([Ordered]).
    - R122, early responses: a server may answer a request it is still
      reading ([early_ok]: safe); if it then reads the rest of that
      request as a new one, the reads no longer follow the writer
      ([early_desync]: a violation of the request clauses).
    - R123–R124: a response shared by two client requests, a retried
      upstream request, a response made by the proxy itself, and a
      revalidation the proxy sends on its own all stay safe in the fifth
      round ([shared5], [retry5], [local5], [reval5]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import RHccI RHop4 RHop5 RHop4Ex RHop5Ex.
From FvHttp Require RHccIEx RHop3.
Import ListNotations.

(** ** R121: the client's records, a prefix at a time *)
Definition Ordered (c : list (nat * span)) : Prop :=
  forall j1 j2 a b, nth_error c j1 = Some a -> nth_error c j2 = Some b -> j1 < j2 -> fst a <= fst b.

Definition CPrefix {V} (o' o : @iobs V) : Prop :=
  iw o' = iw o /\ ir o' = ir o /\ ip o' = ip o /\ ig o' = ig o /\ exists t, ic o = ic o' ++ t.

Lemma recs_app c t i : recs_at (c ++ t) i = recs_at c i ++ recs_at t i.
Proof. unfold recs_at. rewrite filter_app, map_app. reflexivity. Qed.

Lemma prefix_app a t b : Prefix (a ++ t) b -> Prefix a b.
Proof.
  unfold Prefix. intros E.
  assert (F : firstn (length a) (firstn (length (a ++ t)) b) = firstn (length a) b) by (rewrite firstn_firstn; f_equal; rewrite length_app; lia).
  rewrite <- F, E, firstn_app. replace (length a - length a) with 0 by lia. rewrite firstn_O, app_nil_r, firstn_all. reflexivity.
Qed.

Lemma recs_none t i : (forall x, In x t -> fst x <> i) -> recs_at t i = [].
Proof.
  induction t as [|x t IH]; intros N; [reflexivity|]. unfold recs_at. cbn.
  destruct (Nat.eqb (fst x) i) eqn:E; [apply Nat.eqb_eq in E; exfalso; exact (N x (or_introl eq_refl) E)|].
  apply IH. intros y I. exact (N y (or_intror I)).
Qed.

Section Prefix.
  Context {V : Type} (ok : V -> V -> Prop).

  Theorem hcci_cprefix (o' o : @iobs V) : Ordered (ic o) -> CPrefix o' o -> HCCI ok o -> HCCI ok o'.
  Proof.
    intros Od (Ew & Er & Ep & Eg & t & Ec) (H & Vh & (W1 & W2 & W3) & (R1 & R2 & R3)).
    exists H. split; [exact Vh|split; [split; [|split]|split; [|split]]].
    - intros w E. apply W1. rewrite <- Ew. exact E.
    - intros i N. assert (N' : recs_at (ic o) i <> []) by (rewrite Ec, recs_app; destruct (recs_at (ic o') i); [contradiction|discriminate]).
      destruct (W2 i N') as (L & P). split; [exact L|]. rewrite Ec, recs_app in P. exact (prefix_app _ _ _ P).
    - intros i k s I Lk. assert (I' : In (k, s) (ic o)) by (rewrite Ec; apply in_or_app; left; exact I).
      pose proof (W3 i k s I' Lk) as E. rewrite Ec, recs_app in E.
      rewrite (recs_none t i), app_nil_r in E; [exact E|].
      intros x Ix Fx. apply In_nth_error in I as (j1 & J1). apply In_nth_error in Ix as (j2 & J2).
      assert (K1 : nth_error (ic o) j1 = Some (k, s)) by (rewrite Ec, nth_error_app1; [exact J1|apply nth_error_Some; congruence]).
      assert (K2 : nth_error (ic o) (length (ic o') + j2) = Some x) by (rewrite Ec, nth_error_app2 by lia; replace (length (ic o') + j2 - length (ic o')) with j2 by lia; exact J2).
      assert (Lj : j1 < length (ic o')) by (apply nth_error_Some; congruence).
      pose proof (Od j1 _ _ _ K1 K2 ltac:(lia)) as O. cbn in O. lia.
    - intros j sp v N. apply R1. rewrite <- Er. exact N.
    - intros sp N. rewrite Er. apply R2. rewrite <- Ep. exact N.
    - intros j. rewrite Eg. apply R3.
  Qed.

  Corollary cprefix_viol (o' o : @iobs V) : Ordered (ic o) -> CPrefix o' o -> ~ HCCI ok o' -> ~ HCCI ok o.
  Proof. intros Od P N S. exact (N (hcci_cprefix o' o Od P S)). Qed.
End Prefix.

(** Without the order the prefix may look worse than the whole: the
    client recorded a response of request 1, then the rest of request 0. *)
Definition wp : list (span * RHccIEx.fv) := [((0, 2), RHccIEx.va); ((2, 4), RHccIEx.va)].
Definition op (c : list (nat * span)) : @iobs RHccIEx.fv := IObs (Some wp) wp None [((0, 1), Some 0); ((1, 3), Some 0); ((3, 5), Some 1)] c.

Theorem unordered_prefix : HCCI eq (op [(0, (0, 1)); (1, (3, 5)); (0, (1, 3))]) /\ ~ HCCI eq (op [(0, (0, 1)); (1, (3, 5))]) /\ ~ Ordered (ic (op [(0, (0, 1)); (1, (3, 5)); (0, (1, 3))])).
Proof.
  split; [|split].
  - exists [((0, 2), RHccIEx.va, [(0, 1); (1, 3)]); ((2, 4), RHccIEx.va, [(3, 5)])].
    split; [RHccIEx.seqt|split; [split; [|split]|split; [|split]]].
    + intros w E. injection E as <-. split; reflexivity.
    + intros [|[|i]] N; [split; [cbn; lia|reflexivity]|split; [cbn; lia|reflexivity]|exfalso; apply N; reflexivity].
    + intros i k s I L. cbn in I. destruct I as [E|[E|[E|[]]]]; injection E as <- <-; try lia. destruct i; [reflexivity|lia].
    + intros [|[|[|j]]] sp v N; cbn in N; try discriminate; injection N as <- <-; eexists _, _; split; reflexivity.
    + intros sp E; discriminate E.
    + intros [|[|j]]; [reflexivity|reflexivity|cbn; destruct j; reflexivity].
  - apply (skipped_not_hcci _ _ 0 1 (3, 5)); [right; left; reflexivity|lia|vm_compute; discriminate].
  - intros O. specialize (O 1 2 _ _ eq_refl eq_refl ltac:(lia)). cbn in O. lia.
Qed.

(** ** R122: early responses *)
Definition wl : list (span * RHccIEx.fv) := [((0, 10), RHccIEx.va)].

(** The server has read four octets of the request and answers it. *)
Definition oearly : @iobs RHccIEx.fv := IObs (Some wl) [] (Some (0, 4)) [((0, 3), Some 0)] [(0, (0, 3))].

Theorem early_ok : ISafe eq oearly.
Proof.
  split; [RHccIEx.obswf|split; [eexists; reflexivity|]].
  exists [((0, 10), RHccIEx.va, [(0, 3)])]. split; [RHccIEx.seqt|split; [split; [|split]|split; [|split]]].
  - intros w E. injection E as <-. split; reflexivity.
  - intros [|i] N; [split; [cbn; lia|reflexivity]|exfalso; apply N; reflexivity].
  - intros i k s [E|[]] L. injection E as <- _. lia.
  - intros j sp v N. destruct j; discriminate N.
  - intros sp E. injection E as <-. eexists _, _, _. split; [reflexivity|cbn; lia].
  - intros [|j]; [reflexivity|cbn; destruct j; reflexivity].
Qed.

(** After answering early, the server reads the rest of the request as a
    request of its own. *)
Definition odesync : @iobs RHccIEx.fv :=
  IObs (Some wl) [((0, 4), RHccIEx.va); ((4, 10), RHccIEx.va)] None [((0, 3), Some 0); ((3, 6), Some 1)] [(0, (0, 3))].

Theorem early_desync : IViol eq odesync.
Proof.
  split; [RHccIEx.obswf|].
  intros (H & _ & (W1 & _) & (R1 & _)). destruct (W1 wl eq_refl) as (Ws & _).
  destruct (R1 0 (0, 4) RHccIEx.va eq_refl) as (v0 & g & N & _).
  destruct H as [|x H]; [discriminate N|]. cbn in N. injection N as Ex. subst x. cbn in Ws. discriminate Ws.
Qed.

(** ** R123–R124: normal proxy behaviour in the fifth round *)
Ltac noconn := split; [intros c o xs s N I; destruct c as [|[|c]]; cbn in N;
  first [injection N as <- <-; inl2|destruct c; discriminate N|discriminate N]|intros s I; inl2].

Theorem local5 : Safe5 cok cok fwdc cfull (lift (Hop4 [(co1, [])] up0 [] [] [] [] [(0, 0)] [] [] true true [])).
Proof. refine (proj2 (proj1 (lift_verdicts cok cok fwdc cfull _ _)) _); [noconn|exact t_local4]. Qed.

Theorem shared5 : Safe5 cok cok fwdc cfull (lift (Hop4 [(co1, []); (co1, [])] u1 [] [((0, 0), 0); ((1, 0), 0)] [] [((0, 0), 0, (0, 0)); ((1, 0), 0, (0, 0))] [] [] [] true true [])).
Proof. refine (proj2 (proj1 (lift_verdicts cok cok fwdc cfull _ _)) _); [noconn|exact t_shared4]. Qed.

Theorem retry5 : Safe5 cok cok fwdc cfull (lift (Hop4 [(co1, [])] ur [] [((0, 0), 0); ((0, 0), 1)] [] [((0, 0), 0, (1, 0))] [] [] [] true true [])).
Proof. refine (proj2 (proj1 (lift_verdicts cok cok fwdc cfull _ _)) _); [noconn|exact t_retry4]. Qed.

(** Revalidation: the proxy answers the client itself and sends a request
    of its own upstream ([fo]), whose response it does not relay. *)
Definition xreval : hop4 := Hop4 [(co1, [])] u1 [] [] [0] [] [(0, 0)] [] [] true true [].

Theorem reval4 : CSafe xreval.
Proof.
  split; [|split].
  - split; [conn1 ltac:(exact (proj1 co1_x))|split; [exact (proj1 co1_x)|split]].
    + intros _ k L. cbn in L. destruct k; [|lia]. left. left. reflexivity.
    + split; [cinstt; right; left; reflexivity|].
      split; [intros a k []|split; [intros k I; inl2; (split; [refk|intros a []])|split; [intros a m k n []|]]].
      split; [intros a I; inl2; refa|split; [intros k []|split; [intros k n st []|split; [intros x s1 s2 []|intros a []]]]].
  - split; [conn1 ltac:(split; [eexists; reflexivity|viewst])|split; [eexists; reflexivity|split; [viewst|split; [reflexivity|split; [reflexivity|]]]]].
    intros a m k n n' [].
  - split; [conn1 ltac:(exact (proj2 co1_x))|split; [exact (proj2 co1_x)|]].
    split; [intros c i k v v' []|split; [intros _ a m k n []|split; [intros a m s s' []|split; [intros a m m' s []|]]]].
    split; [intros a m m' k n k' n' []|split; [intros _ a m k n []|split; [intros a m s []|intros a m k n sp v []]]].
Qed.

Theorem reval5 : Safe5 cok cok fwdc cfull (lift xreval).
Proof. refine (proj2 (proj1 (lift_verdicts cok cok fwdc cfull _ _)) _); [noconn|exact reval4]. Qed.
