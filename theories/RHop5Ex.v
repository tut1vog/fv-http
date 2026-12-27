(** * SD-II-R-V (R106–R110): controls of [RHop5]

    - [t_up408]: the origin's own 408 for an idle upstream connection ends
      the proxy's upstream request, which the origin never read; the proxy
      relays it to the client.  Safe: the relay's source is the
      connection-level instance, so [Proc] is not required.
    - [v_up_plain]: the same relay from an ordinary upstream response to a
      request the origin never read.  [Proc] is still required: a
      violation.
    - [lift_relay_100], [lift_merge]: the fourth round's verdicts carry
      over where no response is connection-level ([RHop5.lift_verdicts]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import RHccI RHop4 RResolve RHop5 RHop4Ex.
From FvHttp Require RHccIEx RHop3.
Import ListNotations.

(** The origin read nothing on the upstream connection; its 408 occupies
    (0, 3); the proxy took it for its request 0 and the origin ended. *)
Definition u408 : @iobs cview := IObs (Some w1) [] None [((0, 3), None)] [(0, (0, 3))].
Definition uplain : @iobs cview := IObs (Some w1) [] None [((0, 3), Some 0)] [(0, (0, 3))].

Lemma u408_wf : XObsWF u408 [].
Proof. split; [RHccIEx.obswf|constructor]. Qed.

Lemma uplain_wf : XObsWF uplain [].
Proof. split; [RHccIEx.obswf|constructor]. Qed.

Lemma u408_res : Resolves0 u408 true [] 0 (0, 3).
Proof.
  split; [reflexivity|split; [exists []; reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
  split; [intros w E; injection E as <-; cbn; lia|split; [reflexivity|intros j L; lia]].
Qed.

Lemma u408_strip : HCCIx cok (strip u408 []) [].
Proof.
  apply hccix_nil. exists [((0, 4), vq, [])]. split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|split].
  - split; [intros w E; injection E as <-; split; reflexivity|].
    split; [intros i N; exfalso; apply N; reflexivity|intros i k s []].
  - split; [intros j sp v N; destruct j; discriminate|].
    split; [intros sp E; discriminate E|intros [|[|j]]; reflexivity].
Qed.

Lemma uplain_hcci : HCCIx cok uplain [].
Proof.
  apply hccix_nil. exists [((0, 4), vq, [(0, 3)])]. split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|split].
  - split; [intros w E; injection E as <-; split; reflexivity|].
    split; [intros [|i] N; [split; [cbn; lia|reflexivity]|exfalso; apply N; reflexivity]|intros i k s [E|[]] L; injection E as <- _; lia].
  - split; [intros j sp v N; destruct j; discriminate|].
    split; [intros sp E; discriminate E|intros [|[|j]]; reflexivity].
Qed.

Definition e408 (u : @iobs cview) : hop4 := Hop4 [(co1, [])] u [] fq1 [] [((0, 0), 0, (0, 0))] [] [] [] true true [].

Lemma e408_wf u : XObsWF u [] -> iw u = Some w1 -> ic u = [(0, (0, 3))] -> WF4 (e408 u).
Proof.
  intros X Eu Ec. split; [conn1 ltac:(exact (proj1 co1_x))|split; [exact X|split]].
  - intros _ k L. unfold RHop3.wof in L. cbn in L. rewrite Eu in L. cbn in L. destruct k; [|lia]. right. exists (0, 0). left. reflexivity.
  - split; [cinstt; left; eexists; inn|].
    split; [intros a k I; inl2; (split; [refa|intros w E; cbn in E; rewrite Eu in E; injection E as <-; cbn; lia])|].
    split; [intros k []|].
    split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; rewrite Ec; cbn; lia]])|].
    split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros x s1 s2 []|intros a []]]]].
Qed.

Theorem t_up408 : Safe5 cok cok fwdc cfull (Hop5 (e408 u408) [] (true, [((0, 3), 408)])).
Proof.
  split; [|split].
  - split; [exact (e408_wf u408 u408_wf eq_refl eq_refl)|split; [intros c; unfold crs_at; destruct c; intros x s1 s2 []|]].
    intros x s1 s2 [E|[]] [F|[]]. injection E as _ <-. injection F as _ <-. reflexivity.
  - split; [|split].
    + split; [conn1 ltac:(split; [eexists; reflexivity|viewst])|split; [eexists; reflexivity|split; [viewst|split; [reflexivity|split; [reflexivity|]]]]].
      intros a m k n n' I L. inl2; unfold uinst in L; cbn in L; destruct n' as [|n']; try lia; left; eexists; inn.
    + intros c o xs s N I. destruct c as [|c]; cbn in N; [injection N as <- <-|destruct c; discriminate N]. inl2.
    + split; [intros s [E|[]]; injection E as <-; exists 408; left; reflexivity|split].
      * intros c o xs c' i s N. destruct c as [|c]; cbn in N; [injection N as <- <-|destruct c; discriminate N].
        intros (_ & (g & Eg) & _). cbn in Eg. destruct g as [|y g]; [discriminate Eg|destruct g; discriminate Eg].
      * intros c' i s (_ & _ & Ec & Ei & _) j L. cbn in Ei. lia.
  - split; [intros c o xs N; destruct c as [|c]; cbn in N; [injection N as <- <-; left; exact (proj2 co1_x)|destruct c; discriminate N]|].
    split; [right; exists [], 0, (0, 3); split; [exact u408_res|split; [exact u408_strip|split; [intros st [E|[]]; injection E as <-; reflexivity|intros j ? ? L; lia]]]|].
    split; [intros c i k v v' I Ec Ep; inl2; injection Ec as <-; injection Ep as <-; apply fwdc_refl|].
    split; [intros _ a m k n I; inl2; inn|].
    split; [intros a m s s' I J; inl2; congruence|].
    split; [intros a m m' s I J; inl2; congruence|].
    split; [intros a m m' k n k' n' I J Lm; inl2; lia|].
    split; [intros _ a m k n I n' L _; inl2; unfold uinst in L; cbn in L; destruct n' as [|n']; try lia; left; eexists; inn|].
    split; [intros a m s I J; inl2|].
    intros a m k n sp v I N. inl2. right. exists (0, 3). split; [reflexivity|left; reflexivity].
Qed.

Theorem v_up_plain : Viol5 cok cok fwdc (Hop5 (e408 uplain) [] (true, [])).
Proof.
  split.
  - split; [exact (e408_wf uplain uplain_wf eq_refl eq_refl)|split; [intros c; unfold crs_at; destruct c; intros x s1 s2 []|intros x s1 s2 []]].
  - intros C. destruct (relay_source cok cok fwdc _ C (0, 0) 0 0 0 (0, 4) vq ltac:(inn) eq_refl) as [P|(s & Ns & I)].
    + destruct P as [(v & N)|(_ & p & Ep & _)]; [discriminate N|discriminate Ep].
    + cbn in Ns. injection Ns as <-. destruct I as [E|[]]. discriminate E.
Qed.

(** The fourth round carries over. *)
Lemma noconn_co2 : NoConn (Hop4 [(co2, [])] u100 [] fq1 [] [((0, 0), 0, (0, 0)); ((0, 0), 1, (0, 1))] [] [] ust100 true true []).
Proof.
  split; [intros c o xs s N I; destruct c as [|c]; cbn in N; [injection N as <- <-|destruct c; discriminate N]; inl2|intros s I; inl2].
Qed.

Theorem lift_relay_100 : Safe5 cok cok fwdc cfull (lift (Hop4 [(co2, [])] u100 [] fq1 [] [((0, 0), 0, (0, 0)); ((0, 0), 1, (0, 1))] [] [] ust100 true true [])).
Proof. apply (proj1 (lift_verdicts cok cok fwdc cfull _ noconn_co2)). exact t_relay_100. Qed.

Theorem lift_merge : Viol5 cok cok fwdc (lift (Hop4 [(co1, [])] u100 [] fq1 [] [((0, 0), 0, (0, 0)); ((0, 0), 0, (0, 1))] [] [] ust100 true true [])).
Proof.
  assert (N : NoConn (Hop4 [(co1, [])] u100 [] fq1 [] [((0, 0), 0, (0, 0)); ((0, 0), 0, (0, 1))] [] [] ust100 true true [])).
  { split; [intros c o xs s Nc I; destruct c as [|c]; cbn in Nc; [injection Nc as <- <-|destruct c; discriminate Nc]; inl2|intros s I; inl2]. }
  apply (proj1 (proj2 (lift_verdicts cok cok fwdc cfull _ N))). exact t_merge.
Qed.
