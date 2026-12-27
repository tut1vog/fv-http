(** * SD-II-S, third round: the facts are inhabited on HCC v1

    Partial reads (PH-06, PH-22, PH-05 and PH-19 before the next request is
    read to its end), the fresh request of PH-33 (Varnish), and crossing
    response records (PH-39, the cross-group PH-40), each with a targeted
    control. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec RHccI RHop4 RResolve RHop5 RResp5 RCore5 RField5 HCCv1 SHist1 SHist2 SHist3.
From FvHttp Require Import RHop4Ex RResp5Ex RInteg5 HCCv1Ex SHist1Ex SHist2Ex.
From FvHttp Require RHccIEx SNTarget.
From FvHttp Require Import HFUri.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** [ex] with a partial last read, which HCC v1 asks to be non-empty
    ([RResp5.IpOK]). *)
Lemma wf_exp u xs : XObsWF u xs -> (forall sp, ip u = Some sp -> fst sp < snd sp) -> WF (ex u xs).
Proof.
  intros X P. split; [split; [apply lift_wf|split; [cbn; lia|split]]|apply statwf_bare; [reflexivity|reflexivity|intros k n st s r []]].
  - split; [intros c o ys N; destruct c; discriminate N|split; [exact X|]].
    split; [intros E; discriminate E|split; [intros E; discriminate E|]].
    split; [intros a k []|split; [intros k []|split; [intros a m k n []|]]].
    split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros y s1 s2 []|intros a []]]]].
  - intros c o ys N. destruct c; discriminate N.
  - split; [split; [split; [intros s a b []|split; [intros s a b []|split; [intros s r []|split; [intros s r []|split; [intros s j r sp v I N []|intros i s r w sp v I Ew N []]]]]]|intros s a r b I []]|].
    split; [intros c o ys N; destruct c; discriminate N|intros sp E; exact (P sp E)].
Qed.

(** ** PH-06, PH-22: the back-end's read, still in progress, runs over the
    start of the front-end's next request (F-176: the later requests are
    taken as content and never processed). *)
Definition up22 : @iobs qview := IObs (Some w2q) [] (Some (0, 6)) [] [].

Theorem ph22_inhabited : WF (ex up22 []) /\ Crosses (ex up22 []) /\ Viol (ex up22 []).
Proof.
  assert (W : WF (ex up22 [])) by (apply wf_exp; [xwf|intros sp E; injection E as <-; cbn; lia]).
  assert (F : Crosses (ex up22 [])) by (exists w2q, 4, 8, (0, 6); split; [reflexivity|split; [right; left; reflexivity|split; [right; reflexivity|cbn; lia]]]).
  exact (conj W (conj F (crosses _ W F))).
Qed.

(** ** PH-05, PH-19 (F189): the next request has started at the cut and is
    not yet read to its end. *)
Definition up05p : @iobs qview := IObs (Some [((0, 8), qa4)]) [((0, 4), qa4)] (Some (4, 6)) [] [].

Theorem ph05p_inhabited : WF (ex up05p []) /\ StartsInside (ex up05p []) /\ Viol (ex up05p []).
Proof.
  assert (W : WF (ex up05p [])) by (apply wf_exp; [xwf|intros sp E; injection E as <-; cbn; lia]).
  assert (F : StartsInside (ex up05p [])) by (exists [((0, 8), qa4)], 0, 8, (4, 6); split; [reflexivity|split; [left; reflexivity|split; [right; reflexivity|cbn; lia]]]).
  exact (conj W (conj F (starts_inside _ W F))).
Qed.

(** ** PH-33 (Varnish, F-073): after the timeout the reader takes the
    second half as a fresh request.  The half it read before is not
    recorded as a read: whether it was a complete message, a partial read
    or dropped does not matter. *)
Definition up33 : @iobs qview := IObs (Some [((0, 8), qa4)]) [((4, 8), qa4)] None [] [].

Theorem ph33v_inhabited : WF (eu up33) /\ StartsInside (eu up33) /\ Viol (eu up33).
Proof.
  assert (W : WF (eu up33)) by (apply wf_eu; [xwf|reflexivity]).
  assert (F : StartsInside (eu up33)) by (exists [((0, 8), qa4)], 0, 8, (4, 8); split; [reflexivity|split; [left; reflexivity|split; [left; exists qa4; left; reflexivity|cbn; lia]]]).
  exact (conj W (conj F (starts_inside _ W F))).
Qed.

(** ** PH-39 (F188): the record for the HEAD request, [(0, 5)], runs past
    the back-end's response [(0, 3)] into the next instance [(3, 9)]. *)
Theorem ph39_next_inhabited : WF (eu up39) /\ OverReadNext (eu up39) /\ Viol (eu up39).
Proof.
  assert (W : WF (eu up39)) by (apply wf_eu; [xwf|reflexivity]).
  assert (F : OverReadNext (eu up39)).
  { exists 0, 0, 3, 5, (3, 9), (Some 1). split; [left; reflexivity|split; [left; reflexivity|split; [right; left; reflexivity|cbn; lia]]]. }
  exact (conj W (conj F (ph39_next _ W F))).
Qed.

(** PH-40, cross-group (F-120): the record [(0, 6)] runs over the start of
    the final response [(2, 6)] after the 100 [(0, 2)]. *)
Theorem ph40_cross : WF e40x /\ CrossRecord e40x /\ Viol e40x.
Proof.
  destruct ph40x_inhabited as (W & _ & _).
  assert (F : CrossRecord e40x) by (exists 0, (0, 6), (2, 6), (Some 0); split; [left; reflexivity|split; [right; left; reflexivity|cbn; lia]]).
  exact (conj W (conj F (cross_record _ W F))).
Qed.

(** ** Targeted controls *)

(** A partial read at the start of the next request, inside it: the
    pipelined requests, the second not yet read to its end. *)
Definition upp : @iobs qview := IObs (Some w2q) [((0, 4), qa4)] (Some (4, 6)) [] [].

Theorem cpart : WF (ex upp []) /\ Consistent (ex upp []) /\ ~ StartsInside (ex upp []) /\ ~ Crosses (ex upp []).
Proof.
  split; [apply wf_exp; [xwf|intros sp E; injection E as <-; cbn; lia]|split].
  - apply consistent_ex; [|intros s []].
    destruct (RHccIEx.safe_by qok upp w2q eq_refl ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt)
      ltac:(split; [intros [|j] sp v N; [injection N as <- <-; eexists; reflexivity|destruct j; discriminate N]
                   |intros sp E; injection E as <-; eexists _, _; split; [reflexivity|cbn; lia]])
      ltac:(RHccIEx.semt; apply qok_refl) ltac:(intros [|[|i]] L; cbn in L; try lia; (split; [reflexivity|intros; reflexivity]))) as (_ & _ & S).
    apply hccix_nil. exact S.
  - split.
    + intros (w & a & b & s & Ew & Iw & Rs & L). injection Ew as <-. cbn in Iw.
      destruct Rs as [(v & [E|[]])|E]; [injection E as <- _|injection E as <-];
        (destruct Iw as [E'|[E'|[]]]; injection E' as <- <-; cbn in L; lia).
    + intros (w & a & b & s & Ew & Iw & Rs & L). injection Ew as <-. cbn in Iw.
      destruct Rs as [(v & [E|[]])|E]; [injection E as <- _|injection E as <-];
        (destruct Iw as [E'|[E'|[]]]; injection E' as <- <-; cbn in L; lia).
Qed.

(** PH-33: the reader takes the request whole ([SHist2Ex.upn]). *)
Theorem c33 : WF (eu upn) /\ Consistent (eu upn) /\ ~ StartsInside (eu upn).
Proof.
  split; [exact (proj1 upn_ok)|split; [exact (proj2 upn_ok)|]].
  intros (w & a & b & s & Ew & Iw & Rs & L). injection Ew as <-. destruct Iw as [E'|[]]. injection E' as <- <-.
  destruct Rs as [(v & [E|[]])|E]; [injection E as <- _; cbn in L; lia|discriminate E].
Qed.

(** PH-39, PH-40: each record is the response it names
    ([SHist1Ex.up39n]). *)
Theorem c39x : WF (eu up39n) /\ Consistent (eu up39n) /\ ~ CrossRecord (eu up39n).
Proof.
  destruct c39 as (W & C & _). split; [exact W|split; [exact C|]].
  intros (i & s & t & g & Ic & It & L). cbn in Ic, It.
  destruct Ic as [E|[E|[]]]; injection E as <- <-; (destruct It as [E'|[E'|[]]]; injection E' as <- <-; cbn in L; lia).
Qed.

(** ** PH-54 on the historical request (P1)

    The source's case study writes the request as
    [GET nonhttp://admin.example.com] with [Host: public.example.com].
    HCC v1's fixed identity cannot identify the raw target
    ([SNTarget.TNoAuth], no identity): a view recorded that way is never
    complete ([HCCv1.undetermined]).  What differs is each side's own
    reading: NGINX takes the host from the malformed URI, Varnish from the
    Host field. *)
Definition traw : tview := tview_of SNTarget.cxh (get (B "nonhttp://admin.example.com") (B "public.example.com")).
Definition tng : tview := tview_of SNTarget.cxh (get (B "http://admin.example.com") (B "public.example.com")).
Definition tvr : tview := tview_of SNTarget.cxh (get (B "/") (B "public.example.com")).

Theorem raw_undetermined : tcls traw = SNTarget.TNoAuth /\ tid traw = None /\ ~ qfull (qt' traw).
Proof.
  split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]].
  apply (undetermined _ traw); [reflexivity|vm_compute; reflexivity].
Qed.

(** F196, case 1: two determined, different identities. *)
Definition up54h : @iobs qview := IObs (Some [((0, 4), qt' tng)]) [((0, 4), qt' tvr)] None [] [].

Theorem ph54_hist_inhabited : WF (eu up54h) /\ TargetSplit (eu up54h) /\ Viol (eu up54h).
Proof.
  assert (W : WF (eu up54h)) by (apply wf_eu; [xwf|reflexivity]).
  assert (F : TargetSplit (eu up54h)).
  { exists [((0, 4), qt' tng)], 0, (0, 4), (qt' tng), (0, 4), (qt' tvr), tng, tvr.
    exists ltac:(let x := eval vm_compute in (tid tng) in match x with Some ?i => exact i end).
    exists ltac:(let x := eval vm_compute in (tid tvr) in match x with Some ?i => exact i end).
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
    split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|vm_compute; discriminate]]. }
  exact (conj W (conj F (ph54 _ W F))).
Qed.

(** F196, case 2: a determined identity against the raw target's view,
    which has none.  [TargetSplit] does not hold, but the two views
    differ, and [qok] compares whole views: a violation
    ([SHist3.tview_split]), not a gap. *)
Definition up54r : @iobs qview := IObs (Some [((0, 4), qt' tng)]) [((0, 4), qt' traw)] None [] [].

Theorem ph54_raw : WF (eu up54r) /\ ~ TargetSplit (eu up54r).
Proof.
  split; [apply wf_eu; [xwf|reflexivity]|].
  intros (w & j & sp & v & sp' & v' & t & t' & x & x' & Ew & Nw & Nr & Tv & Tv' & Ix & Ix' & Nx).
  injection Ew as <-. destruct j as [|j]; [|destruct j; discriminate Nw]. injection Nr as <- <-. injection Tv' as <-.
  rewrite (proj1 (proj2 raw_undetermined)) in Ix'. discriminate Ix'.
Qed.

Lemma tng_traw : tng <> traw.
Proof.
  apply (det_undet_differ _ _ ltac:(let x := eval vm_compute in (tid tng) in match x with Some ?i => exact i end));
    [vm_compute; reflexivity|vm_compute; reflexivity].
Qed.

Theorem f196_det_undet : Viol (eu up54r) /\ ~ Gap (eu up54r) /\ ~ TargetSplit (eu up54r).
Proof.
  destruct ph54_raw as (W & N).
  assert (V : Viol (eu up54r)).
  { apply tview_split; [exact W|]. exists [((0, 4), qt' tng)], 0, (0, 4), (qt' tng), (0, 4), (qt' traw), tng, traw.
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|exact tng_traw]]]]]. }
  split; [exact V|split; [intros G; exact (proj1 (proj2 (proj2 (verdicts_disjoint _))) (conj V G))|exact N]].
Qed.

(** The same with the sides swapped: the writer's view has no identity. *)
Definition up54r' : @iobs qview := IObs (Some [((0, 4), qt' traw)]) [((0, 4), qt' tng)] None [] [].

Theorem f196_undet_det : Viol (eu up54r').
Proof.
  apply tview_split; [apply wf_eu; [xwf|reflexivity]|]. exists [((0, 4), qt' traw)], 0, (0, 4), (qt' traw), (0, 4), (qt' tng), traw, tng.
  split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
  intros E. exact (tng_traw (eq_sym E)).
Qed.

(** F196, case 3: both sides record the same view with no identity.  The
    observation is consistent and incomplete, only because of the target:
    a gap. *)
Definition up54u : @iobs qview := IObs (Some [((0, 4), qt' traw)]) [((0, 4), qt' traw)] None [] [].

Theorem f196_undet_same : Gap (eu up54u) /\ ~ Viol (eu up54u).
Proof.
  assert (G : Gap (eu up54u)).
  { split; [apply wf_eu; [xwf|reflexivity]|split].
    - intros ((((_ & _ & Vu & _) & _) & _) & _). apply (proj2 (proj2 raw_undetermined)). exact (proj2 Vu ((0, 4), qt' traw) ltac:(left; reflexivity)).
    - apply consistent_eu; [|intros s []].
      destruct (RHccIEx.safe_by qok up54u [((0, 4), qt' traw)] eq_refl
        ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt) ltac:(RHccIEx.semt; apply qok_refl)
        ltac:(intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia])) as (_ & _ & S).
      apply hccix_nil. exact S. }
  split; [exact G|intros V; exact (proj1 (proj2 (proj2 (verdicts_disjoint _))) (conj V G))].
Qed.

(** The only missing part of the view is the target's identity. *)
Theorem f196_only_target : qm (qt' traw) <> None /\ qf (qt' traw) <> None /\ qc (qt' traw) <> None /\
  qtr (qt' traw) <> None /\ qs (qt' traw) <> None /\ qt (qt' traw) = Some traw /\ tid traw = None.
Proof. repeat split; try discriminate. Qed.

(** Views with no identity carry no raw text: a different raw target of
    the same class gives the same view, so the observation is the same
    one, again a gap. *)
Definition traw2 : tview := tview_of SNTarget.cxh (get (B "nonhttp://other.example.com") (B "public.example.com")).

Theorem f196_raw_collapse : traw2 = traw.
Proof. apply undetermined_eq; vm_compute; reflexivity. Qed.

(** ** PH-14: path confusion (F-211, F-212, F-213)

    The caching proxy does not take the encoded question mark as a
    delimiter, the origin does.  Each side's own identity of the same
    target: the proxy's path is [/account%3Fa.png], the origin's is
    [/account] with the query [a.png].  The identities include the path
    and the query, so they differ. *)
Definition tpx : tview := tview_of SNTarget.cxh (get (B "/account%3Fa.png") (B "a")).
Definition tor : tview := tview_of SNTarget.cxh (get (B "/account?a.png") (B "a")).
Definition up14 : @iobs qview := IObs (Some [((0, 4), qt' tpx)]) [((0, 4), qt' tor)] None [] [].

Theorem ph14_inhabited : WF (eu up14) /\ TargetSplit (eu up14) /\ Viol (eu up14).
Proof.
  assert (W : WF (eu up14)) by (apply wf_eu; [xwf|reflexivity]).
  assert (F : TargetSplit (eu up14)).
  { exists [((0, 4), qt' tpx)], 0, (0, 4), (qt' tpx), (0, 4), (qt' tor), tpx, tor.
    exists ltac:(let x := eval vm_compute in (tid tpx) in match x with Some ?i => exact i end).
    exists ltac:(let x := eval vm_compute in (tid tor) in match x with Some ?i => exact i end).
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
    split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|vm_compute; discriminate]]. }
  exact (conj W (conj F (ph13 _ W F))).
Qed.

(** PH-14 control: both sides take the encoded question mark as part of
    the path; one identity. *)
Definition up14n : @iobs qview := IObs (Some [((0, 4), qt' tpx)]) [((0, 4), qt' tpx)] None [] [].

Theorem c14 : WF (eu up14n) /\ Consistent (eu up14n) /\ ~ TargetSplit (eu up14n).
Proof.
  split; [apply wf_eu; [xwf|reflexivity]|split].
  - apply consistent_eu; [|intros s []].
    destruct (RHccIEx.safe_by qok up14n [((0, 4), qt' tpx)] eq_refl
      ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt) ltac:(RHccIEx.semt; apply qok_refl)
      ltac:(intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia])) as (_ & _ & S).
    apply hccix_nil. exact S.
  - intros (w & j & sp & v & sp' & v' & t & t' & x & x' & Ew & Nw & Nr & Tv & Tv' & Ix & Ix' & Nx).
    injection Ew as <-. destruct j as [|j]; [|destruct j; discriminate Nw]. injection Nw as <- <-. injection Nr as <- <-.
    injection Tv as <-. injection Tv' as <-. rewrite Ix in Ix'. injection Ix' as E. exact (Nx E).
Qed.
