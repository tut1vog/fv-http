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
  assert (F : OverRead (eu up39)) by (exists 0, [], [], 0, 3, 5, []; split; [reflexivity|split; [reflexivity|lia]]).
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

(** ** PH-40, the cross-group variant (F184): the back-end wrote a 100
    on [(0, 2)] and the final response on [(2, 6)]; the front-end took
    [(0, 6)] as one response. *)
Definition up40x : @iobs qview := IObs (Some [((0, 4), qa4)]) [((0, 4), qa4)] None [((0, 2), Some 0); ((2, 6), Some 0)] [(0, (0, 6))].
Definition e40x : Observation := RH (lift (Hop4 [] up40x [] [] [] [] [] [] [] false false [])) [] ([((0, 2), v100w)], []).

Theorem ph40x_inhabited : WF e40x /\ InterimOver e40x /\ Viol e40x.
Proof.
  assert (W : WF e40x).
  { split; [split; [apply lift_wf|split; [cbn; lia|split]]|apply statwf_bare; [reflexivity|reflexivity|intros k n st s r []]].
    - split; [intros c o xs N; destruct c; discriminate N|split; [xwf|]].
      split; [intros E; discriminate E|split; [intros E; discriminate E|]].
      split; [intros a k []|split; [intros k []|split; [intros a m k n []|]]].
      split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros y s1 s2 []|intros a []]]]].
    - intros c o xs N. destruct c; discriminate N.
    - split; [split; [split; [intros s a b I J; cl; reflexivity|split; [intros s a b []|]]|]|].
      + split; [intros s r I; cl; eexists; inn|split; [intros s r []|split]].
        * intros s j r sp v I N J. cl; intros p p' E F; cbn in *; congruence.
        * intros i s r w sp v I Ew N [].
      + intros s a r b I J E. cl; (split; [intros Hb; subst; discriminate|intros (F & _); discriminate F]).
      + split; [intros c o xs N; destruct c; discriminate N|intros sp E; discriminate E]. }
  assert (F : InterimOver e40x) by (exists 0, [], [], 0, 2, 6, [(2, 6)], v100w; repeat split; [lia|left; reflexivity]).
  exact (conj W (conj F (ph40_over _ W F))).
Qed.

(** ** F186: targeted controls

    Each control is judged consistent by its own proof, and the fact is
    shown false on it directly, not through [SHist1.controls]. *)
Lemma consistent_eu u : HCCIx qok u [] -> (forall s, ~ In (s, None) (ig u)) -> Consistent (eu u).
Proof.
  intros X Nc. split; [split; [|split; [intros [|c] s a b []|split; [intros s a b []|intros a m k n s s' ra rb []]]]|intros c i k v v' []].
  assert (NC : NoConn (Hop4 [] u [] [] [] [] [] [] [] false false [])) by (split; [intros c o xs s N; destruct c; discriminate N|exact Nc]).
  apply (proj2 (lift_cons qok qok fwd1 _ NC)).
  split; [intros c o xs N; destruct c; discriminate N|split; [exact X|]].
  split; [intros c i k v v' []|split; [intros F; discriminate F|split; [intros a m s s' []|split; [intros a m m' s []|]]]].
  split; [intros a m m' k n k' n' []|split; [intros F; discriminate F|split; [intros a m s []|intros a m k n sp v []]]].
Qed.

(** PH-24: the content starts agree on the pipelined relay. *)
Theorem c24 : Safe ep /\ ~ RoleSplit ep.
Proof.
  split; [exact n_pipeline|]. intros (w & j & sp & v & sp' & v' & n & n' & Ew & Nw & Nr & Qv & Qv' & Nn).
  injection Ew as <-. change (ir (up_of ep)) with w2q in Nr. rewrite Nw in Nr. injection Nr as <- <-. congruence.
Qed.

(** PH-13: the proxy takes the first Host [a], the origin the second [A]:
    different positions and raw values, one identity. *)
Definition tA : tview := tview_of SNTarget.cxh (get (B "/x") (B "A")).
Definition up13n : @iobs qview := IObs (Some [((0, 4), qt' ta)]) [((0, 4), qt' tA)] None [] [].

Lemma tA_ta : tA = ta.
Proof. vm_compute. reflexivity. Qed.

Theorem c13 : WF (eu up13n) /\ Consistent (eu up13n) /\ ~ TargetSplit (eu up13n).
Proof.
  split; [apply wf_eu; [xwf|reflexivity]|split].
  - apply consistent_eu; [|intros s []]. unfold up13n. rewrite tA_ta.
    destruct (RHccIEx.safe_by qok (IObs (Some [((0, 4), qt' ta)]) [((0, 4), qt' ta)] None [] []) [((0, 4), qt' ta)] eq_refl
      ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt) ltac:(RHccIEx.semt; apply qok_refl)
      ltac:(intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia])) as (_ & _ & S).
    apply hccix_nil. exact S.
  - intros (w & j & sp & v & sp' & v' & t & t' & x & x' & Ew & Nw & Nr & Tv & Tv' & Ix & Ix' & Nx).
    injection Ew as <-. destruct j as [|j]; [|destruct j; discriminate Nw]. injection Nw as <- <-. injection Nr as <- <-.
    injection Tv as <-. injection Tv' as <-. rewrite tA_ta in Ix'. rewrite Ix in Ix'. injection Ix' as E. exact (Nx E).
Qed.

(** PH-39: a HEAD response and the next one, taken one by one. *)
Definition up39n : @iobs qview :=
  IObs (Some [((0, 4), qa4); ((4, 8), qa4)]) [((0, 4), qa4); ((4, 8), qa4)] None [((0, 3), Some 0); ((3, 9), Some 1)] [(0, (0, 3)); (1, (3, 9))].

Theorem c39 : WF (eu up39n) /\ Consistent (eu up39n) /\ ~ OverRead (eu up39n).
Proof.
  split; [apply wf_eu; [xwf|reflexivity]|split].
  - apply consistent_eu; [|intros s [E|[E|[]]]; discriminate E].
    destruct (RHccIEx.safe_by qok up39n [((0, 4), qa4); ((4, 8), qa4)] eq_refl ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt)
      ltac:(RHccIEx.semt; apply qok_refl) ltac:(intros [|[|i]] L; cbn in L; try lia; (split; [reflexivity|intros; reflexivity]))) as (_ & _ & S).
    apply hccix_nil. exact S.
  - apply no_over. intros [|[|i]]; reflexivity.
Qed.

(** PH-40: the proxy's own 100 and the final response, taken one by one
    ([HCCv1Ex.n_own100]). *)
Theorem c40 : Safe (eo [0] r100) /\ ~ InterimConflict (eo [0] r100).
Proof.
  split; [exact n_own100|]. intros [(s & ra & rb & Ia & Ib & _ & Ba & Bb)|F].
  - cbn in Ia, Ib. cl; discriminate.
  - apply (no_over (eo [0] r100)); [intros [|[|i]]; reflexivity|].
    destruct F as (i & pre & post & a & b & b' & r & ra & Rc & Ig & L & _). exists i, pre, post, a, b, b', r. auto.
Qed.

(** F-026: the ordered relay of a pipeline. *)
Theorem c026 : Safe ep /\ ~ Misrelay ep.
Proof. split; [exact n_pipeline|]. intros (a & m & k & n & _ & I & N). apply N. cbn in I |- *. inl2; inn. Qed.

(** ** F185: F-026 as an upstream desync, on HCC v1

    The third round's [RHop3Ex.t_f026] on the frozen candidate.  Two
    users, one request each; the proxy forwards them in order on one
    upstream connection and relays in order: its forwarding and relay
    records agree ([Cons5]'s relay clauses hold, [~ Misrelay]).  The
    back-end reads three requests where the proxy wrote two (F-025,
    [SLHist.TwoInOne]); the response the proxy gives user 1 was generated
    for the back-end's second read, which lies inside user 0's request. *)
Definition x026 : @hop4 qview := Hop4 [(oc1, []); (oc1, [])] up23q [] [((0, 0), 0); ((1, 0), 1)] [] [((0, 0), 0, (0, 0)); ((1, 0), 0, (1, 0))] [] [] [] true true [].
Definition e026 : Observation := RH (lift x026) [] ([], []).

Lemma wf_x026 : WF4 x026.
Proof.
  split; [conn1 ltac:(exact (proj1 (one_x qc0)))|split; [split; [RHccIEx.obswf|constructor]|split]].
  - intros _ k L. cbn in L. destruct k as [|[|k]]; [right; exists (0, 0); inn|right; exists (1, 0); inn|lia].
  - split; [intros _ c i m L; unfold cinst in L; destruct c as [|[|c]]; cbn in L;
      [destruct i as [|i]; cbn in L; [destruct m; [left; eexists; inn|lia]|lia]
      |destruct i as [|i]; cbn in L; [destruct m; [left; eexists; inn|lia]|lia]
      |destruct c; cbn in L; lia]|].
    split; [intros a k I; inl2; (split; [refa|refk])|].
    split; [intros k []|].
    split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
    split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros y s1 s2 []|intros a []]]]].
Qed.

Theorem f026_upstream :
  WF e026 /\ Viol e026 /\ ~ Misrelay e026 /\
  (forall c o xs, nth_error (cs (hx e026)) c = Some (o, xs) -> HCCIx qok o xs) /\
  (forall c i k v v', In ((c, i), k) (fq (hx e026)) -> cval (hx e026) c i = Some v -> pval (hx e026) k = Some v' -> fwd1 v v') /\
  (forall a m k n, In (a, m, (k, n)) (fr (hx e026)) -> In (a, k) (fq (hx e026))) /\
  In ((1, 0), 0, (1, 0)) (fr (hx e026)) /\ nth_error (uinst (hx e026) 1) 0 = Some (5, 10) /\
  In ((5, 10), Some 1) (ig (up_of e026)) /\ nth_error (map fst (ir (up_of e026))) 1 = Some (4, 8) /\
  In ((0, 0), 0) (fq (hx e026)) /\ nth_error (map fst (RHop3.wof (up_of e026))) 0 = Some (0, 8).
Proof.
  assert (W : WF e026).
  { split; [split; [apply lift_wf; exact wf_x026|split; [cbn; lia|split]]|apply statwf_bare; [reflexivity|reflexivity|intros k n st s r []]].
    - intros c o xs N. destruct c as [|[|c]]; cbn in N; [injection N as <- <-|injection N as <- <-|destruct c; discriminate N];
        (split; [split; [intros s a b []|split; [intros s a b []|split; [intros s r []|split; [intros s r []|split; [intros s j r sp v I N []|intros i s r w sp v I Ew N []]]]]]|intros s a r b I []]).
    - split; [split; [split; [intros s a b []|split; [intros s a b []|split; [intros s r []|split; [intros s r []|split; [intros s j r sp v I N []|intros i s r w sp v I Ew N []]]]]]|intros s a r b I []]|].
      split; [intros c o xs N; destruct c as [|[|c]]; cbn in N; [injection N as <- <-|injection N as <- <-|destruct c; discriminate N]; intros sp E; discriminate E|intros sp E; discriminate E]. }
  split; [exact W|split; [|split; [|split; [|split; [|split; [|split; [inn|split; [reflexivity|split; [inn|split; [reflexivity|split; [inn|reflexivity]]]]]]]]]]].
  - apply (ph23 _ RHist5.x23 W); [split; [eexists; split; reflexivity|reflexivity]|exists 0, 0, 1; vm_compute; lia].
  - intros (a & m & k & n & _ & I & N). apply N. cbn in I |- *. inl2; inn.
  - intros c o xs N. destruct c as [|[|c]]; cbn in N; [injection N as <- <-|injection N as <- <-|destruct c; discriminate N]; exact (proj2 (one_x qc0)).
  - intros c i k v v' I Ec Ep. inl2; injection Ec as <-; injection Ep as <-; left; apply fwd_same.
  - intros a m k n I. inl2; inn.
Qed.
