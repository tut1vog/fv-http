(** * SD-II-S, first round: the facts are inhabited on HCC v1

    Each fact of [SHist1] holds on a well-formed [HCCv1.Observation], so
    the derivations are not vacuous; [SHist1.controls] gives the other
    direction for every safe observation (e.g. [HCCv1Ex.n_ph24],
    [HCCv1Ex.n_pipeline]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFUri RHccI RHop4 RResolve RHop5 RResp5 RCore5 RField5 HCCv1 SHist1.
From FvHttp Require Import RHop4Ex RResp5Ex RInteg5 HCCv1Ex.
From FvHttp Require RHccIEx SNTarget.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Ltac xwf := split; [RHccIEx.obswf|constructor].

(** ** PH-24 *)
Definition up24 : @iobs qview := IObs (Some [((0, 4), q fs0 2)]) [((0, 4), q fs0 3)] None [] [].

Theorem ph24_inhabited : WF (eu up24) /\ RoleSplit (eu up24) /\ Viol (eu up24).
Proof.
  assert (W : WF (eu up24)) by (apply wf_eu; [xwf|reflexivity]).
  assert (F : RoleSplit (eu up24)) by (exists [((0, 4), q fs0 2)], 0, (0, 4), (q fs0 2), (0, 4), (q fs0 3), 2, 3; repeat split; discriminate).
  exact (conj W (conj F (ph24 _ W F))).
Qed.

(** ** PH-13 *)
Definition ta : tview := tview_of SNTarget.cxh (get (B "/x") (B "a")).
Definition tb : tview := tview_of SNTarget.cxh (get (B "/x") (B "b")).
Definition qt' (t : tview) : qview := QV (Some (B "GET")) (Some t) (Some fs0) (Some []) (Some []) (Some 4).
Definition up13 : @iobs qview := IObs (Some [((0, 4), qt' ta)]) [((0, 4), qt' tb)] None [] [].

Theorem ph13_inhabited : WF (eu up13) /\ TargetSplit (eu up13) /\ Viol (eu up13).
Proof.
  assert (W : WF (eu up13)) by (apply wf_eu; [xwf|reflexivity]).
  assert (F : TargetSplit (eu up13)).
  { exists [((0, 4), qt' ta)], 0, (0, 4), (qt' ta), (0, 4), (qt' tb), ta, tb.
    exists ltac:(let x := eval vm_compute in (tid ta) in match x with Some ?i => exact i end).
    exists ltac:(let x := eval vm_compute in (tid tb) in match x with Some ?i => exact i end).
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
    split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|vm_compute; discriminate]]. }
  exact (conj W (conj F (ph13 _ W F))).
Qed.

(** ** PH-39 *)
Definition up39 : @iobs qview :=
  IObs (Some [((0, 4), qa4); ((4, 8), qa4)]) [((0, 4), qa4); ((4, 8), qa4)] None [((0, 3), Some 0); ((3, 9), Some 1)] [(0, (0, 5))].

Theorem ph39_inhabited : WF (eu up39) /\ OverRead (eu up39) /\ Viol (eu up39).
Proof.
  assert (W : WF (eu up39)) by (apply wf_eu; [xwf|reflexivity]).
  assert (F : OverRead (eu up39)) by (exists 0, 0, 3, 5, []; split; [reflexivity|split; [reflexivity|lia]]).
  exact (conj W (conj F (ph39 _ W F))).
Qed.

(** ** PH-40 *)
Definition up40 : @iobs qview := IObs (Some [((0, 4), qa4)]) [((0, 4), qa4)] None [((0, 2), Some 0)] [(0, (0, 2))].
Definition v100w : rview := RV (Some 100) (Some (B "GET")) (Some Interim) (Some NoBody) (Some false).
Definition v100r : rview := RV (Some 100) (Some (B "GET")) None (Some ToClose) None.
Definition e40 : Observation := RH (lift (Hop4 [] up40 [] [] [] [] [] [] [] false false [])) [] ([((0, 2), v100w)], [((0, 2), v100r)]).

Theorem ph40_inhabited : WF e40 /\ InterimToClose e40 /\ Viol e40.
Proof.
  assert (W : WF e40).
  { split; [split; [apply lift_wf|split; [cbn; lia|split]]|apply statwf_bare; [reflexivity|reflexivity|intros k n st s r []]].
    - split; [intros c o xs N; destruct c; discriminate N|split; [xwf|]].
      split; [intros E; discriminate E|split; [intros E; discriminate E|]].
      split; [intros a k []|split; [intros k []|split; [intros a m k n []|]]].
      split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros y s1 s2 []|intros a []]]]].
    - intros c o xs N. destruct c; discriminate N.
    - split; [split; [split; [intros s a b I J; cl; reflexivity|split; [intros s a b I J; cl; reflexivity|]]|]|].
      + split; [intros s r I; cl; eexists; inn|split; [intros s r I; cl; eexists; inn|split]].
        * intros s j r sp v I N J. cl; intros p p' E F; cbn in *; congruence.
        * intros i s r w sp v I Ew N J. cl; intros p p' E F; cbn in *; congruence.
      + intros s a r b I J E. cl; (split; [intros Hb; subst; discriminate|intros (F & _); discriminate F]).
      + split; [intros c o xs N; destruct c; discriminate N|intros sp E; discriminate E]. }
  assert (F : InterimToClose e40) by (exists (0, 2), v100w, v100r; repeat split; inn).
  exact (conj W (conj F (ph40 _ W F))).
Qed.

(** ** PH-23, F-026: two users, one upstream connection; the proxy gives
    user 1 the response of user 0's forwarded request. *)
Definition x26 : @hop4 qview := Hop4 [(oc1, []); (oc1, [])] op [] [((0, 0), 0); ((1, 0), 1)] [] [((1, 0), 0, (0, 0))] [] [] [] true false [].
Definition e26 : Observation := RH (lift x26) [] ([], []).

Lemma wf_x26 : WF4 x26.
Proof.
  split; [conn1 ltac:(exact (proj1 (one_x qc0)))|split; [exact (proj1 op_x)|split]].
  - intros _ k L. cbn in L. destruct k as [|[|k]]; [right; exists (0, 0); inn|right; exists (1, 0); inn|lia].
  - split; [intros F; discriminate F|].
    split; [intros a k I; inl2; (split; [refa|refk])|].
    split; [intros k []|].
    split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
    split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros y s1 s2 []|intros a []]]]].
Qed.

Theorem f026_inhabited : WF e26 /\ Misrelay e26 /\ Viol e26.
Proof.
  assert (W : WF e26).
  { split; [split; [apply lift_wf; exact wf_x26|split; [cbn; lia|split]]|apply statwf_bare; [reflexivity|reflexivity|intros k n st s r []]].
    - intros c o xs N. destruct c as [|[|c]]; cbn in N; [injection N as <- <-|injection N as <- <-|destruct c; discriminate N];
        (split; [split; [intros s a b []|split; [intros s a b []|split; [intros s r []|split; [intros s r []|split; [intros s j r sp v I N []|intros i s r w sp v I Ew N []]]]]]|intros s a r b I []]).
    - split; [split; [split; [intros s a b []|split; [intros s a b []|split; [intros s r []|split; [intros s r []|split; [intros s j r sp v I N []|intros i s r w sp v I Ew N []]]]]]|intros s a r b I []]|].
      split; [intros c o xs N; destruct c as [|[|c]]; cbn in N; [injection N as <- <-|injection N as <- <-|destruct c; discriminate N]; intros sp E; discriminate E|intros sp E; discriminate E]. }
  assert (F : Misrelay e26) by (exists (1, 0), 0, 0, 0; split; [reflexivity|split; [inn|intros I; inl2]]).
  exact (conj W (conj F (f026 _ W F))).
Qed.
