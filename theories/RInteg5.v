(** * SD-II-R-V (R-V-2): the integrated candidate on one concrete observation

    All layers of the fifth round on one observation: requests seen as
    [RField5.qview] (method, target identity of [RCore5], fields compared
    by [SNField.FKeep], content, trailers), the relay judged by
    [RField5.qfwd] (HF's end-to-end fields), the two-hop candidate with
    the 408 exception and termination ([RHop5]), and the response views
    of [RResp5].

    The client sends a GET with [Connection: x-o], [X-O: 1], [X-A: 1];
    the proxy forwards it without the option, the origin answers 200, the
    proxy relays it.  [i_safe]: Safe.  [i_value]: the proxy changes the
    end-to-end [X-A] on the way: Viol by the field clause.  [i_status]:
    the proxy relays the origin's 200 as a 204: Viol by the response
    relay clause. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFUri RHccI RHop4 RHop5 RResp5 RCore5 RField5 RHop4Ex RResp5Ex.
From FvHttp Require RHccIEx SNField SNTarget.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Definition tv : tview := tview_of SNTarget.cxh (get (B "/x") (B "a")).
Definition qr (fs : list field) : qview := QV (Some (B "GET")) (Some tv) (Some fs) (Some []) (Some []) (Some 4).
Definition qa : qview := qr rd.
Definition qb (x : bytes) : qview := qr [(B "Host", B "a"); (B "X-A", x)].

Lemma fsame_refl fs : fsame fs fs.
Proof. intros n. apply SNField.fkeep_eq. reflexivity. Qed.

Lemma qok_refl a : qok a a.
Proof.
  split; [intros p q E F; congruence|split; [intros p q E F; congruence|split; [intros p q E F; rewrite E in F; injection F as <-; apply fsame_refl|split]]].
  - intros p q E F; congruence.
  - split; [intros p q E F; rewrite E in F; injection F as <-; apply fsame_refl|intros p q E F; congruence].
Qed.

Lemma qr_full fs : qfull (qr fs).
Proof. split; [discriminate|split; [eexists _, _; split; [reflexivity|split; vm_compute; reflexivity]|repeat split; discriminate]]. Qed.

Lemma fwd_ab : qfwd qa (qb (B "1")).
Proof.
  split; [intros p q E F; cbn in E, F; congruence|split; [intros p q E F; cbn in E, F; congruence|split; [|split]]].
  - intros fs fs' E F. cbn in E, F. injection E as <-. injection F as <-. exact drop_option_ok.
  - intros p q E F. cbn in E, F. congruence.
  - intros fs fs' E F. cbn in E, F. injection E as <-. injection F as <-. intros n _. apply SNField.fkeep_eq. reflexivity.
Qed.

Definition oc : @iobs qview := IObs (Some [((0, 4), qa)]) [((0, 4), qa)] None [((0, 5), Some 0)] [(0, (0, 5))].
Definition ou (x : bytes) : @iobs qview := IObs (Some [((0, 4), qb x)]) [((0, 4), qb x)] None [((0, 5), Some 0)] [(0, (0, 5))].

Lemma one_x (u : qview) : let o := IObs (Some [((0, 4), u)]) [((0, 4), u)] None [((0, 5), Some 0)] [(0, (0, 5))] in
  XObsWF o [] /\ HCCIx qok o [].
Proof.
  intros o. destruct (RHccIEx.safe_by qok o [((0, 4), u)] eq_refl ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt)
    ltac:(RHccIEx.semt; apply qok_refl) ltac:(intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia])) as (W & _ & S).
  split; [split; [exact W|constructor]|apply hccix_nil; exact S].
Qed.

Definition xi (x : bytes) : @hop4 qview := Hop4 [(oc, [])] (ou x) [] [((0, 0), 0)] [] [((0, 0), 0, (0, 0))] [] [] [] true true [].

Ltac viewsq := split; intros y Y; cbn in Y; repeat (destruct Y as [Y|Y]; [subst y; apply qr_full|]); destruct Y.

Lemma wf_xi x : WF4 (xi x).
Proof.
  split; [conn1 ltac:(exact (proj1 (one_x qa)))|split; [exact (proj1 (one_x (qb x)))|split]].
  - intros _ k L. cbn in L. destruct k; [|lia]. right. exists (0, 0). left. reflexivity.
  - split; [cinstt; left; eexists; inn|].
    split; [intros a k I; inl2; (split; [refa|refk])|].
    split; [intros k []|].
    split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
    split; [intros a []|split; [intros k []|]].
    split; [intros k n st []|split; [intros y s1 s2 []|intros a []]].
Qed.

Lemma cons_xi x : qfwd qa (qb x) -> Cons4 qok qok qfwd (xi x).
Proof.
  intros F. split; [conn1 ltac:(exact (proj2 (one_x qa)))|split; [exact (proj2 (one_x (qb x)))|]].
  split; [intros c i k v v' I Ec Ep; inl2; injection Ec as <-; injection Ep as <-; exact F|].
  split; [intros _ a m k n I; inl2; inn|].
  split; [intros a m s s' I J; inl2; congruence|].
  split; [intros a m m' s I J; inl2; congruence|].
  split; [intros a m m' k n k' n' I J Lm; inl2; lia|].
  split; [intros _ a m k n I n' L _; inl2; unfold uinst in L; cbn in L; destruct n' as [|n']; try lia; left; eexists; inn|].
  split; [intros a m s I J; inl2|].
  intros a m k n sp v I N. inl2; injection N as <- <-; left; eexists; reflexivity.
Qed.

Lemma noconn_xi x : NoConn (xi x).
Proof.
  split; [intros c o xs s N I; destruct c as [|c]; cbn in N; [injection N as <- <-|destruct c; discriminate N]; inl2|intros s I; inl2].
Qed.

Definition r200 : rview := RV (Some 200) (Some (B "GET")) (Some Final) (Some (Len 1)) (Some false).
Definition r204 : rview := RV (Some 204) (Some (B "GET")) (Some Final) (Some NoBody) (Some false).

Definition ei (x : bytes) (rc : rview) : @rhop qview rview := RH (lift (xi x)) [([((0, 5), rc)], [((0, 5), rc)])] ([((0, 5), r200)], [((0, 5), r200)]).

Lemma cwf1 (o : @iobs qview) (v : qview) (r : rview) : o = IObs (Some [((0, 4), v)]) [((0, 4), v)] None [((0, 5), Some 0)] [(0, (0, 5))] ->
  qm v = Some (B "GET") -> rmeth r = Some (B "GET") -> rclose r = Some false ->
  ConnWF qm rmeth o ([((0, 5), r)], [((0, 5), r)]) /\ EndWF rclose o [((0, 5), r)] false.
Proof.
  intros -> Mv Mr Cr. split; [split; [intros s a b I J; cl; reflexivity|split; [intros s a b I J; cl; reflexivity|]]|].
  - split; [intros s r' I; cl; eexists; inn|split; [intros s r' I; cl; eexists; inn|split]].
    + intros s j r' sp v' I N J. cl. intros p q E F. congruence.
    + intros i s r' w sp v' I Ew N J. cl. intros p q E F. congruence.
  - intros s a r' b I J E. cl. assert (b = false) by congruence. subst b. split; [discriminate|intros (F & _); discriminate F].
Qed.

Lemma wfv_ei x rc : rmeth rc = Some (B "GET") -> rclose rc = Some false -> WFV qm rmeth rclose (ei x rc).
Proof.
  intros Mr Cr. split; [apply lift_wf; apply wf_xi|split; [cbn; lia|split]].
  - intros [|c0] o xs N; [cbn in N; injection N as <- <-; apply (cwf1 oc qa); first [reflexivity|assumption]|destruct c0; discriminate N].
  - split; [apply (cwf1 (ou x) (qb x)); reflexivity|split; [intros [|c0] o xs N; [cbn in N; injection N as <- <-; intros sp E; discriminate E|destruct c0; discriminate N]|intros sp E; discriminate E]].
Qed.

Theorem i_safe : SafeV qok qok qfwd qfull rokc rfwdc rfullc qm rmeth rclose (ei (B "1") r200).
Proof.
  assert (Fr : rfullc r200) by (repeat split; discriminate).
  split; [apply wfv_ei; reflexivity|split].
  - split; [apply (lift_complete qfull _ (noconn_xi _))|split].
    + split; [conn1 ltac:(split; [eexists; reflexivity|viewsq])|split; [eexists; reflexivity|split; [viewsq|split; [reflexivity|split; [reflexivity|]]]]].
      intros a m k n n' I L. inl2; unfold uinst in L; cbn in L; destruct n' as [|n']; try lia; left; eexists; inn.
    + intros [|c0] o xs N; [cbn in N; injection N as <- <-|destruct c0; discriminate N].
      split; [intros s j I; cl; eexists; split; [inn|exact Fr]|split; [intros s I; cl|intros i s I; cl; eexists; split; [inn|exact Fr]]].
    + split; [intros s j I; cl; eexists; split; [inn|exact Fr]|split; [intros s I; cl|intros i s I; cl; eexists; split; [inn|exact Fr]]].
  - split; [apply (proj2 (lift_cons qok qok qfwd _ (noconn_xi _))); exact (cons_xi _ fwd_ab)|split; [|split]].
    + intros [|[|c0]] s a b I J; [cl; apply rokc_refl|destruct I|destruct I].
    + intros s a b I J. cl. apply rokc_refl.
    + intros a m k n s s' ra rb I K M Ia Ib. cl. apply rfwdc_refl.
Qed.

Theorem i_value : ViolV qok qok qfwd rokc rfwdc qm rmeth rclose (ei (B "2") r200).
Proof.
  apply (viol5_violv _ _ _ _ _ _ _ _ _ (wfv_ei (B "2") r200 eq_refl eq_refl)).
  apply (RField5.fwd_conflict qok qok qfwd _ (proj2 (lift_wf _) (wf_xi _)) 0 0 0 qa (qb (B "2"))); [inn|reflexivity|reflexivity|].
  intros (_ & _ & K & _). specialize (K _ _ eq_refl eq_refl (B "x-a") ltac:(vm_compute; reflexivity)). vm_compute in K. discriminate K.
Qed.

Theorem i_status : ViolV qok qok qfwd rokc rfwdc qm rmeth rclose (ei (B "1") r204).
Proof.
  apply (relay_conflict _ _ _ _ _ _ _ _ _ (wfv_ei (B "1") r204 eq_refl eq_refl) (0, 0) 0 0 0 (0, 5) (0, 5) r200 r204); [inn|reflexivity|reflexivity|inn|inn|].
  intros (S & _). specialize (S _ _ eq_refl eq_refl). discriminate S.
Qed.
