(** * SD-II-T-III-B: constructed two-hop observations (T66-T75, T79)

    All records here are constructed ([External]); the HF-derived
    two-hop verdicts are in [XTwoHF].  Hop B of HTTP/1.1 is
    [XOneH1Ex.pipe] (two pipelined exchanges, [HSafe]); hops of HTTP/2
    and HTTP/3 are one connection with streams [1; 3] (HTTP/2) or
    [0; 4] (HTTP/3).

    - [t66_h11_safe], [t69_h21_safe], [t70_h31_safe]: H1->H1, H2->H1 and
      H3->H1, both hops safe, the proxy's records right: safe.
    - [t72_h11_assoc], [t73_h21_assoc]: the same hops, both safe, the
      same views, the proxy relayed each response to the other exchange:
      a violation of the association kind only.  The formal contrast
      [Safe_A /\ Safe_B -/-> Safe_end-to-end], within one version and
      across versions.
    - [t74_unrecorded]: the same without the proxy's forwarding record:
      a gap, not a violation.
    - [t67_h22_safe], [t68_h33_safe], [t71_h23_safe]: H2->H2, H3->H3,
      H2->H3 safe, the latter with different stream identifiers and the
      responses in the other order on A (legal reordering).
    - [t71_h23_assoc]: H2->H3, both hops safe, a response relayed to the
      wrong stream: association kind.
    - [t75_h23_lifecycle]: H2->H3 with the client resetting stream [3]
      before its response and the proxy cancelling the forwarded stream
      [4]: safe (the two streams end differently on the two hops, which
      is not a misjudgement).
    - [t79_*]: mixed provenance per response instance and the conditional
      Expect conversion (IV740). *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec XOneView XOneH1B XOneH1Ex XOne XOneDec XTwo.
From FvHttp Require Grammar.
Import ListNotations.

Definition dv (p : option view1) : view1 := match p with Some v => v | None => V1 QReq None None None None None end.
Definition q1 := Eval vm_compute in dv (v1of qa).
Definition f1 := Eval vm_compute in dv (v1of (r200 false)).

Definition st2 (a b : nat) : list (nat * st) := [(a, Ended); (b, Ended)].

(** A multiplexed hop with streams [a], [b], one request and one final
    response each; [ord] puts the responses' takes in the other order. *)
Definition mux (a b : nat) (q f : view1) (ord : bool) : @obs view1 :=
  Obs (Dir [Wr (a, 0) (Some a) q; Wr (b, 0) (Some b) q] [Rd 0 (Some a) (Some (a, 0)) q; Rd 1 (Some b) (Some (b, 0)) q] true true)
      (Dir [Wr (a, 0) (Some a) f; Wr (b, 0) (Some b) f]
           (if ord then [Rd 0 (Some b) (Some (b, 0)) f; Rd 1 (Some a) (Some (a, 0)) f] else [Rd 0 (Some a) (Some (a, 0)) f; Rd 1 (Some b) (Some (b, 0)) f]) true true)
      (st2 a b) (st2 a b) (st2 a b) (st2 a b) External External.

Ltac inl2 := repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] | H : False |- _ => destruct H end.
Ltac clean := repeat match goal with
  | H : (_, _) = (_, _) |- _ => injection H as; subst
  | H : Some _ = Some _ |- _ => injection H as; subst
  | H : _ = _ |- _ => progress subst
  end; try discriminate.
Ltac fin2 := split; [reflexivity|split; [reflexivity|apply vok1_refl]].
Ltac xfine := let x := fresh in let X := fresh in intros x X; vm_compute in X; inl2; clean;
  (left; first [eexists; split; [vm_compute; left; reflexivity|fin2] | eexists; split; [vm_compute; right; left; reflexivity|fin2]]).
Ltac x1safe := apply (safe_check vok1 vfull1 final1 fullb1 fullb1_ok); try (vm_compute; reflexivity); xfine.

Lemma mux_safe a b ord : (a, b) = (1, 3) \/ (a, b) = (0, 4) -> Safe vok1 vfull1 final1 (mux a b q1 f1 ord).
Proof. intros [E|E]; injection E as -> ->; destruct ord; x1safe. Qed.

Definition J11 := jd h1p h1p v1of v1of.
Definition J21 := jd x1p h1p p1 v1of.
Definition J22 := jd x1p x1p p1 p1.

Ltac fwd_ok := try unfold J11; try unfold J21; try unfold J22; cbn [fwdq fwdqx fwdr jd]; match goal with |- lift ?pa ?pb _ ?a ?b =>
  exists (dv (pa a)), (dv (pb b)); split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]];
  replace (dv (pb b)) with (dv (pa a)) by (vm_compute; reflexivity); apply fwd1_refl end.
Ltac cbr := cbn [rk wk rs wi rv wv fst snd] in *.

Ltac no_convq := let kA := fresh in let kB := fresh in let x := fresh in let y := fresh in let F := fresh in let X := fresh in
  let K := fresh in let Y := fresh in let L := fresh in let N := fresh in
  intros (kA & kB & x & y & F & X & K & Y & L & N & _); cbn in F; vm_compute in X, Y; inl2; clean; cbr; clean; apply N; fwd_ok.
Ltac no_convr := let y := fresh in let i := fresh in let x := fresh in let Y := fresh in let I := fresh in let X := fresh in
  let S := fresh in let N := fresh in
  intros (y & i & x & Y & I & X & S & N); cbn in I; vm_compute in X, Y; inl2; clean; cbr; clean; apply N; fwd_ok.
Ltac no_assoc := let y := fresh in let i := fresh in let x := fresh in let kA := fresh in let kB := fresh in
  let Y := fresh in let K := fresh in let I := fresh in let X := fresh in let S := fresh in let L := fresh in let N := fresh in
  first [intros (? & _); discriminate
        |intros (_ & y & i & x & kA & kB & Y & K & I & X & S & L & N); cbn in I; vm_compute in X, Y; inl2; clean; cbr; clean; apply N; cbn; tauto].
Ltac no_unrel := let y := fresh in let i := fresh in let Y := fresh in let I := fresh in let N := fresh in
  intros (_ & y & i & Y & I & N); cbn in I; vm_compute in Y; inl2; clean; (apply N; first [eexists; split; [vm_compute; left; reflexivity|reflexivity] | eexists; split; [vm_compute; right; left; reflexivity|reflexivity]]).
Ltac no_dangling := let F := fresh in let N := fresh in
  intros (? & ? & F & [(_ & N)|(_ & N)]); cbn in F; inl2; clean; apply N; vm_compute; tauto.
Ltac no_orphan := let K := fresh in let N := fresh in let M := fresh in
  first [intros (? & _); discriminate
        |intros (_ & _ & ? & K & N & M); vm_compute in K; inl2; clean; apply N; cbn; tauto].
Ltac nd := cbn; repeat (constructor; [cbn; let H := fresh in intros H; inl2; clean|]); constructor.
Ltac no_dup := let Y := fresh in let Y' := fresh in let N := fresh in let I := fresh in let I' := fresh in
  intros (? & ? & ? & Y & Y' & N & I & I'); vm_compute in Y, Y'; inl2; clean; cbn in I, I'; inl2; clean; apply N; reflexivity.
Ltac no_expopen := let F := fresh in let X := fresh in let K := fresh in let Y := fresh in let L := fresh in let N := fresh in
  intros (? & ? & ? & ? & F & X & K & Y & L & N & _ & _); cbn in F; vm_compute in X, Y; inl2; clean; cbr; clean; apply N; fwd_ok.
Ltac relay_wit := first [eexists; split; [vm_compute; left; reflexivity|cbn; tauto] | eexists; split; [vm_compute; right; left; reflexivity|cbn; tauto]].
Ltac disposed := let x := fresh in let X := fresh in let Fx := fresh in let i := fresh in let S := fresh in
  intros x X Fx i S; vm_compute in X; inl2; clean; cbr; clean; try (vm_compute in Fx; discriminate Fx); left; relay_wit.
Ltac tcomp_tail := refine (conj eq_refl (conj eq_refl (conj _ (conj _ (conj _ _)))));
  [> let y := fresh in let Y := fresh in intros y Y; vm_compute in Y; inl2; clean; eexists; cbn; tauto
   | let k := fresh in let K := fresh in intros k K; vm_compute in K; inl2; clean; left; eexists; cbn; tauto
   | no_expopen
   | disposed ].

(** ** H1->H1 *)
Definition fr_right := [((0, 0), Relayed (0, 0)); ((0, 1), Relayed (0, 1))].
Definition fr_swap := [((0, 0), Relayed (0, 1)); ((0, 1), Relayed (0, 0))].
Definition t11 (fr : list (iid * src)) (fqc : bool) : two hobs hobs := Two pipe pipe [(0, 0); (1, 1)] fqc [] fr true [] [].

Theorem t66_h11_safe : TSafe J11 (t11 fr_right true).
Proof.
  destruct h1b_pipeline as (W & N & C).
  apply tsafe_of; [split; [exact W|split; [exact W|split; apply inodup_ok; vm_compute; reflexivity]]|intros [H|H]; contradiction|no_convq|no_convr|no_assoc|no_unrel|no_dangling|no_orphan|no_dup|].
  split; [exact C|split; [exact C|]]. tcomp_tail.
Qed.

Theorem t72_h11_assoc : JSafe h1p (ta (t11 fr_swap true)) /\ JSafe h1p (tb (t11 fr_swap true)) /\
  TViol J11 (t11 fr_swap true) /\ Assoc J11 (t11 fr_swap true) /\ ~ KDesync J11 (t11 fr_swap true) /\ ~ KConv J11 (t11 fr_swap true).
Proof.
  destruct h1b_pipeline as (W & N & C).
  assert (A : Assoc J11 (t11 fr_swap true)).
  { split; [reflexivity|]. exists (Wr (0, 0) (Some 0) (r200 false)), (0, 1), (Rd 1 (Some 1) (Some (0, 1)) (r200 false)), 0, 1.
    split; [vm_compute; tauto|split; [reflexivity|split; [cbn; tauto|split; [vm_compute; tauto|split; [reflexivity|split; [reflexivity|]]]]]].
    cbn. intros H; inl2; clean. }
  split; [exact h1b_pipeline|split; [exact h1b_pipeline|split; [split; [split; [exact W|split; [exact W|split; apply inodup_ok; vm_compute; reflexivity]]|right; right; right; left; exact A]|split; [exact A|split]]]].
  - intros [H|H]; contradiction.
  - intros [H|H]; revert H; [no_convq|no_convr].
Qed.

Theorem t74_unrecorded : TGap J11 (t11 fr_swap false).
Proof.
  destruct h1b_pipeline as (W & N & C).
  split; [split; [exact W|split; [exact W|split; apply inodup_ok; vm_compute; reflexivity]]|split].
  - intros [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; [destruct H as [H|H]; contradiction|revert H; no_convq|revert H; no_convr|revert H; no_assoc|revert H; no_unrel|revert H; no_dangling|revert H; no_orphan|revert H; no_dup].
  - intros (_ & _ & E & _). discriminate E.
Qed.

(** ** H2->H1 *)
Definition fr21 := [((1, 0), Relayed (0, 0)); ((3, 0), Relayed (0, 1))].
Definition fr21s := [((1, 0), Relayed (0, 1)); ((3, 0), Relayed (0, 0))].
Definition t21 (fr : list (iid * src)) : two (@obs view1) hobs := Two (mux 1 3 q1 f1 false) pipe [(1, 0); (3, 1)] true [] fr true [] [].

Theorem t69_h21_safe : TSafe J21 (t21 fr21).
Proof.
  destruct h1b_pipeline as (W & N & C). destruct (mux_safe 1 3 false (or_introl eq_refl)) as (Wa & Na & Ca).
  apply tsafe_of; [split; [exact Wa|split; [exact W|split; apply inodup_ok; vm_compute; reflexivity]]|intros [H|H]; contradiction|no_convq|no_convr|no_assoc|no_unrel|no_dangling|no_orphan|no_dup|].
  split; [exact Ca|split; [exact C|]]. tcomp_tail.
Qed.

Theorem t73_h21_assoc : JSafe x1p (ta (t21 fr21s)) /\ JSafe h1p (tb (t21 fr21s)) /\
  TViol J21 (t21 fr21s) /\ Assoc J21 (t21 fr21s) /\ ~ KDesync J21 (t21 fr21s) /\ ~ KConv J21 (t21 fr21s).
Proof.
  destruct h1b_pipeline as (W & N & C). destruct (mux_safe 1 3 false (or_introl eq_refl)) as (Wa & Na & Ca).
  assert (A : Assoc J21 (t21 fr21s)).
  { split; [reflexivity|]. exists (Wr (1, 0) (Some 1) f1), (0, 1), (Rd 1 (Some 1) (Some (0, 1)) (r200 false)), 1, 1.
    split; [vm_compute; tauto|split; [reflexivity|split; [cbn; tauto|split; [vm_compute; tauto|split; [reflexivity|split; [reflexivity|]]]]]].
    cbn. intros H; inl2; clean. }
  split; [exact (conj Wa (conj Na Ca))|split; [exact h1b_pipeline|split; [split; [split; [exact Wa|split; [exact W|split; apply inodup_ok; vm_compute; reflexivity]]|right; right; right; left; exact A]|split; [exact A|split]]]].
  - intros [H|H]; contradiction.
  - intros [H|H]; revert H; [no_convq|no_convr].
Qed.

Theorem t70_h31_safe : TSafe J21 (Two (mux 0 4 q1 f1 false) pipe [(0, 0); (4, 1)] true [] [((0, 0), Relayed (0, 0)); ((4, 0), Relayed (0, 1))] true [] []).
Proof.
  destruct h1b_pipeline as (W & N & C). destruct (mux_safe 0 4 false (or_intror eq_refl)) as (Wa & Na & Ca).
  apply tsafe_of; [split; [exact Wa|split; [exact W|split; apply inodup_ok; vm_compute; reflexivity]]|intros [H|H]; contradiction|no_convq|no_convr|no_assoc|no_unrel|no_dangling|no_orphan|no_dup|].
  split; [exact Ca|split; [exact C|]]. tcomp_tail.
Qed.

(** ** H2->H2, H3->H3, H2->H3 *)

Definition tmux (a b a' b' : nat) (ordA ordB : bool) (fr : list (iid * src)) : two (@obs view1) (@obs view1) :=
  Two (mux a b q1 f1 ordA) (mux a' b' q1 f1 ordB) [(a, a'); (b, b')] true [] fr true [] [].

Ltac tsafe_mux := let Wa := fresh in let Na := fresh in let Ca := fresh in let Wb := fresh in let Nb := fresh in let Cb := fresh in
  match goal with |- TSafe _ (tmux ?a ?b ?a' ?b' ?oA ?oB _) =>
    destruct (mux_safe a b oA ltac:(tauto)) as (Wa & Na & Ca); destruct (mux_safe a' b' oB ltac:(tauto)) as (Wb & Nb & Cb) end;
  apply tsafe_of; [split; [assumption|split; [assumption|split; apply inodup_ok; vm_compute; reflexivity]]|let H := fresh in intros [H|H]; contradiction|no_convq|no_convr|no_assoc|no_unrel|no_dangling|no_orphan|no_dup|];
  split; [assumption|split; [assumption|]]; tcomp_tail.

Theorem t67_h22_safe : TSafe J22 (tmux 1 3 1 3 false false [((1, 0), Relayed (1, 0)); ((3, 0), Relayed (3, 0))]).
Proof. tsafe_mux. Qed.

Theorem t68_h33_safe : TSafe J22 (tmux 0 4 0 4 false true [((0, 0), Relayed (0, 0)); ((4, 0), Relayed (4, 0))]).
Proof. tsafe_mux. Qed.

(** Streams [1; 3] forwarded as [0; 4]; the proxy took the origin's
    responses in order ([0] first), the client took them in the other
    order ([3] first). *)
Theorem t71_h23_safe : TSafe J22 (tmux 1 3 0 4 true false [((1, 0), Relayed (0, 0)); ((3, 0), Relayed (4, 0))]).
Proof. tsafe_mux. Qed.

(** The same with the proxy relaying [4]'s response to [1]: both hops
    safe, a violation of the association kind. *)
Theorem t71_h23_assoc : let t := tmux 1 3 0 4 true false [((1, 0), Relayed (4, 0)); ((3, 0), Relayed (0, 0))] in
  JSafe x1p (ta t) /\ JSafe x1p (tb t) /\ TViol J22 t /\ Assoc J22 t /\ ~ KConv J22 t.
Proof.
  intros t. destruct (mux_safe 1 3 true (or_introl eq_refl)) as (Wa & Na & Ca). destruct (mux_safe 0 4 false (or_intror eq_refl)) as (Wb & Nb & Cb).
  assert (A : Assoc J22 t).
  { split; [reflexivity|]. exists (Wr (1, 0) (Some 1) f1), (4, 0), (Rd 1 (Some 4) (Some (4, 0)) f1), 1, 4.
    split; [vm_compute; tauto|split; [reflexivity|split; [cbn; tauto|split; [vm_compute; tauto|split; [reflexivity|split; [reflexivity|]]]]]].
    cbn. intros H; inl2; clean. }
  split; [exact (conj Wa (conj Na Ca))|split; [exact (conj Wb (conj Nb Cb))|split; [split; [split; [exact Wa|split; [exact Wb|split; apply inodup_ok; vm_compute; reflexivity]]|right; right; right; left; exact A]|split; [exact A|]]]].
  intros [H|H]; revert H; [no_convq|no_convr].
Qed.

(** ** T79: mixed provenance and the conditional Expect conversion (IV740, F230, F231)
    One HTTP/2 stream on each hop; the client's request has content
    (five octets) and asks for [100-continue] (RFC 9110 §10.1.1 forbids
    the expectation on a request without content).  Each response
    instance the proxy wrote on A has its own source. *)
From Stdlib Require String.
Import String.StringSyntax.

Definition qb := Eval vm_compute in
  V1 QReq (Some (HFUri.B "POST")) (vt q1) (option_map (fun fs => fs ++ [(HFUri.B "content-length", HFUri.B "5")]) (vf q1)) (Some (HFUri.B "hello")) (vtr q1).
Definition qbe := Eval vm_compute in
  V1 (vrole qb) (vm qb) (vt qb) (option_map (fun fs => fs ++ [(Grammar.s_expect, HFUri.B "100-continue")]) (vf qb)) (vc qb) (vtr qb).
Definition c100 : view1 := V1 QInterim (Some (HFUri.B "100")) None (Some []) (Some []) (Some []).
Definition e103 : view1 := V1 QInterim (Some (HFUri.B "103")) None (Some []) (Some []) (Some []).

Definition hop1 (s : nat) (q : view1) (rs : list view1) : @obs view1 :=
  Obs (Dir [Wr (s, 0) (Some s) q] [Rd 0 (Some s) (Some (s, 0)) q] true true)
      (Dir (map (fun p => Wr (s, fst p) (Some s) (snd p)) (indexed rs)) (map (fun p => Rd (fst p) (Some s) (Some (s, fst p)) (snd p)) (indexed rs)) true true)
      [(s, Ended)] [(s, Ended)] [(s, Ended)] [(s, Ended)] External External.
Definition hop0 : @obs view1 := Obs (Dir [] [] true true) (Dir [] [] true true) [] [] [] [] External External.
(** The proxy read the request, forwarded it, and reset the stream
    before answering; the client saw the reset. *)
Definition hopab : @obs view1 :=
  Obs (Dir [Wr (1, 0) (Some 1) qbe] [Rd 0 (Some 1) (Some (1, 0)) qbe] true true) (Dir [] [] true true)
      [(1, Ended)] [(1, Aborted)] [(1, Ended)] [(1, Aborted)] External External.

Definition tX (a b : @obs view1) (fq : list (nat * nat)) (fr : list (iid * src)) (fx : list nat) (fd : list (iid * disp)) :=
  Two a b fq true [] fr true fx fd.

Lemma hs_1 : Safe vok1 vfull1 final1 (hop1 1 qbe [c100; f1]). Proof. x1safe. Qed.
Lemma hs_2 : Safe vok1 vfull1 final1 (hop1 1 qb [f1]). Proof. x1safe. Qed.
Lemma hs_3 : Safe vok1 vfull1 final1 (hop1 1 qbe [f1]). Proof. x1safe. Qed.
Lemma hs_4 : Safe vok1 vfull1 final1 (hop1 1 qb [c100; f1]). Proof. x1safe. Qed.
Lemma hs_5 : Safe vok1 vfull1 final1 (hop1 1 qbe [e103; f1]). Proof. x1safe. Qed.
Lemma hs_0 : Safe vok1 vfull1 final1 hop0. Proof. x1safe. Qed.
Lemma hs_ab : Safe vok1 vfull1 final1 hopab. Proof. x1safe. Qed.

Ltac hconf := first [exact (proj1 (proj2 hs_1))|exact (proj1 (proj2 hs_2))|exact (proj1 (proj2 hs_3))|exact (proj1 (proj2 hs_4))
  |exact (proj1 (proj2 hs_5))|exact (proj1 (proj2 hs_0))|exact (proj1 (proj2 hs_ab))].
Ltac hcomp := first [exact (proj2 (proj2 hs_1))|exact (proj2 (proj2 hs_2))|exact (proj2 (proj2 hs_3))|exact (proj2 (proj2 hs_4))
  |exact (proj2 (proj2 hs_5))|exact (proj2 (proj2 hs_0))|exact (proj2 (proj2 hs_ab))].
Ltac twf_e := split; [apply wfb_ok; vm_compute; reflexivity|split; [apply wfb_ok; vm_compute; reflexivity|split; apply inodup_ok; vm_compute; reflexivity]].
Ltac hops_ok := let H := fresh in intros [H|H]; revert H; hconf.

Lemma fwdx_qbe : fwd1x qbe qb.
Proof. unfold fwd1x. replace (unexpect qbe) with qb by (vm_compute; reflexivity). apply fwd1_refl. Qed.
Lemma nfwd_qbe : ~ fwd1 qbe qb.
Proof.
  intros (_ & _ & _ & Fl & _). specialize (Fl _ _ eq_refl eq_refl Grammar.s_expect eq_refl).
  vm_compute in Fl. first [discriminate Fl | destruct Fl as [Fl _]; discriminate Fl].
Qed.

(** The expectation removed and the forwarded request otherwise the
    same: never a conversion conflict. *)
Ltac no_convq_x := let F := fresh in let X := fresh in let K := fresh in let Y := fresh in let L := fresh in let N := fresh in let NX := fresh in
  intros (? & ? & ? & ? & F & X & K & Y & L & N & NX); cbn in F; vm_compute in X, Y; inl2; clean; cbr; clean;
  first [apply N; fwd_ok | apply NX; exists qbe, qb; split; [reflexivity|split; [reflexivity|exact fwdx_qbe]]].

Ltac tsafe_x := apply tsafe_of; [twf_e|hops_ok|no_convq_x|no_convr|no_assoc|no_unrel|no_dangling|no_orphan|no_dup|
  split; [hcomp|split; [hcomp|]]].

(** (a) Local 100 on the proxy's basis, the origin's final relayed, the
    expectation removed. *)
Theorem t79_local_relayed : TSafe J22 (tX (hop1 1 qbe [c100; f1]) (hop1 1 qb [f1]) [(1, 1)] [((1, 0), Local); ((1, 1), Relayed (1, 0))] [1] []).
Proof.
  tsafe_x. refine (conj eq_refl (conj eq_refl (conj _ (conj _ (conj _ _))))).
  - intros y Y; vm_compute in Y; inl2; clean; eexists; cbn; tauto.
  - intros k K; vm_compute in K; inl2; clean; left; eexists; cbn; tauto.
  - intros (? & ? & ? & ? & F & X & K & Y & L & N & _ & NH). cbn in F. vm_compute in X, Y. inl2. clean. apply NH.
    split; [left; reflexivity|]. exists (Wr (1, 0) (Some 1) c100). split; [vm_compute; tauto|split; [reflexivity|split; [cbn; tauto|reflexivity]]].
  - disposed.
Qed.

(** (b) Expect kept, the origin's 100 and final both relayed. *)
Theorem t79_relayed_relayed : TSafe J22 (tX (hop1 1 qbe [c100; f1]) (hop1 1 qbe [c100; f1]) [(1, 1)] [((1, 0), Relayed (1, 0)); ((1, 1), Relayed (1, 1))] [] []).
Proof. tsafe_x. tcomp_tail. Qed.

Ltac open_x fx := split; [twf_e|split; [intros [H|[H|[H|[H|[H|[H|[H|H]]]]]]];
    [hops_ok H|revert H; no_convq_x|revert H; no_convr|revert H; no_assoc|revert H; no_unrel|revert H; no_dangling|revert H; no_orphan|revert H; no_dup]|]].

(** (c) Expect removed, the origin's 100 relayed: the expectation was
    not taken over.  An open obligation, a gap: no Desync is claimed
    without an independent basis (F230). *)
Theorem t79_dropped_unhandled : let t := tX (hop1 1 qbe [c100; f1]) (hop1 1 qb [c100; f1]) [(1, 1)] [((1, 0), Relayed (1, 0)); ((1, 1), Relayed (1, 1))] [] [] in
  JSafe x1p (ta t) /\ JSafe x1p (tb t) /\ TGap J22 t /\ ExpectOpen J22 t.
Proof.
  intros t.
  assert (E : ExpectOpen J22 t).
  { exists 1, 1, (Rd 0 (Some 1) (Some (1, 0)) qbe), (Wr (1, 0) (Some 1) qb).
    split; [left; reflexivity|split; [vm_compute; tauto|split; [reflexivity|split; [vm_compute; tauto|split; [reflexivity|split]]]]].
    - intros (a & b & A & B & F). injection A as <-. injection B as <-. exact (nfwd_qbe F).
    - split; [exists qbe, qb; split; [reflexivity|split; [reflexivity|exact fwdx_qbe]]|]. intros (Fx & _). destruct Fx. }
  split; [exact hs_1|split; [exact hs_4|split; [|exact E]]].
  split; [twf_e|split; [|exact (expect_open_gap J22 t E)]].
  intros [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; [revert H; hops_ok|revert H; no_convq_x|revert H; no_convr|revert H; no_assoc|revert H; no_unrel|revert H; no_dangling|revert H; no_orphan|revert H; no_dup].
Qed.

(** (c') The proxy's own 103 instead of a 100, Expect removed: 103 does
    not answer the expectation (F230). *)
Theorem t79_local_103 : let t := tX (hop1 1 qbe [e103; f1]) (hop1 1 qb [f1]) [(1, 1)] [((1, 0), Local); ((1, 1), Relayed (1, 0))] [1] [] in
  JSafe x1p (ta t) /\ JSafe x1p (tb t) /\ TGap J22 t /\ ExpectOpen J22 t.
Proof.
  intros t.
  assert (E : ExpectOpen J22 t).
  { exists 1, 1, (Rd 0 (Some 1) (Some (1, 0)) qbe), (Wr (1, 0) (Some 1) qb).
    split; [left; reflexivity|split; [vm_compute; tauto|split; [reflexivity|split; [vm_compute; tauto|split; [reflexivity|split]]]]].
    - intros (a & b & A & B & F). injection A as <-. injection B as <-. exact (nfwd_qbe F).
    - split; [exists qbe, qb; split; [reflexivity|split; [reflexivity|exact fwdx_qbe]]|].
      intros (_ & y & Y & K & I & C). vm_compute in Y. inl2; clean; vm_compute in C; discriminate C. }
  split; [exact hs_5|split; [exact hs_2|split; [|exact E]]].
  split; [twf_e|split; [|exact (expect_open_gap J22 t E)]].
  intros [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; [revert H; hops_ok|revert H; no_convq_x|revert H; no_convr|revert H; no_assoc|revert H; no_unrel|revert H; no_dangling|revert H; no_orphan|revert H; no_dup].
Qed.

(** (d) The proxy answered both itself and forwarded nothing. *)
Theorem t79_local_local : TSafe J22 (tX (hop1 1 qbe [c100; f1]) hop0 [] [((1, 0), Local); ((1, 1), Local)] [] []).
Proof.
  tsafe_x. refine (conj eq_refl (conj eq_refl (conj _ (conj _ (conj _ _))))).
  - intros y Y; vm_compute in Y; inl2; clean; eexists; cbn; tauto.
  - intros k K; vm_compute in K; inl2; clean. right. exists (Wr (1, 1) (Some 1) f1). split; [vm_compute; tauto|split; [reflexivity|split; [cbn; tauto|reflexivity]]].
  - intros (? & ? & ? & ? & F & _). destruct F.
  - intros x X. destruct X.
Qed.

(** (e) The origin's 100 relayed, a final of the proxy's own, the
    origin's final taken with no recorded fate: a gap (F231). *)
Theorem t79_relayed_local : TGap J22 (tX (hop1 1 qbe [c100; f1]) (hop1 1 qbe [c100; f1]) [(1, 1)] [((1, 0), Relayed (1, 0)); ((1, 1), Local)] [] []).
Proof.
  split; [twf_e|split].
  - intros [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; [revert H; hops_ok|revert H; no_convq_x|revert H; no_convr|revert H; no_assoc|revert H; no_unrel|revert H; no_dangling|revert H; no_orphan|revert H; no_dup].
  - apply (undisposed_gap J22 _ (Rd 1 (Some 1) (Some (1, 1)) f1)); [vm_compute; tauto|reflexivity|].
    intros D. destruct (D (1, 1) eq_refl) as [(y & Y & I)|[I|(I & _)]].
    + vm_compute in Y. inl2; clean; cbn in I; inl2; clean.
    + cbn in I. destruct I.
    + cbn in I. destruct I.
Qed.

(** (e') The same with the replacement recorded: safe. *)
Theorem t79_replaced : TSafe J22 (tX (hop1 1 qbe [c100; f1]) (hop1 1 qbe [c100; f1]) [(1, 1)] [((1, 0), Relayed (1, 0)); ((1, 1), Local)] [] [((1, 1), Replaced)]).
Proof.
  tsafe_x. refine (conj eq_refl (conj eq_refl (conj _ (conj _ (conj _ _))))).
  - intros y Y; vm_compute in Y; inl2; clean; eexists; cbn; tauto.
  - intros k K; vm_compute in K; inl2; clean; left; eexists; cbn; tauto.
  - no_expopen.
  - intros x X Fx i S. vm_compute in X. inl2; clean; cbr; clean; try (vm_compute in Fx; discriminate Fx). right; left; cbn; tauto.
Qed.

(** (f) The proxy reset the client's stream; the origin's final, taken,
    abandoned with it: safe. *)
Theorem t79_abandoned : TSafe J22 (tX hopab (hop1 1 qbe [f1]) [(1, 1)] [] [] [((1, 0), Abandoned)]).
Proof.
  tsafe_x. refine (conj eq_refl (conj eq_refl (conj _ (conj _ (conj _ _))))).
  - intros y Y; destruct Y.
  - intros k K; vm_compute in K; inl2; clean; left; eexists; cbn; tauto.
  - no_expopen.
  - intros x X Fx i S. vm_compute in X. inl2; clean; cbr; clean. right; right. split; [cbn; tauto|]. exists 1, 1. split; [reflexivity|split; [cbn; tauto|left; reflexivity]].
Qed.

(** (g) One upstream final relayed twice to the same exchange: a
    violation of the association kind (F231). *)
Theorem t79_twice : TViol J22 (tX (hop1 1 qbe [f1; f1]) (hop1 1 qbe [f1]) [(1, 1)] [((1, 0), Relayed (1, 0)); ((1, 1), Relayed (1, 0))] [] []) /\
  DupRelay J22 (tX (hop1 1 qbe [f1; f1]) (hop1 1 qbe [f1]) [(1, 1)] [((1, 0), Relayed (1, 0)); ((1, 1), Relayed (1, 0))] [] []).
Proof.
  assert (D : DupRelay J22 (tX (hop1 1 qbe [f1; f1]) (hop1 1 qbe [f1]) [(1, 1)] [((1, 0), Relayed (1, 0)); ((1, 1), Relayed (1, 0))] [] [])).
  { exists (Wr (1, 0) (Some 1) f1), (Wr (1, 1) (Some 1) f1), (1, 0).
    split; [vm_compute; tauto|split; [vm_compute; tauto|split; [cbn; discriminate|split; cbn; tauto]]]. }
  split; [|exact D]. split; [|right; right; right; right; right; right; right; exact D].
  split; [apply wfb_ok; vm_compute; reflexivity|split; [exact (proj1 hs_3)|split; apply inodup_ok; vm_compute; reflexivity]].
Qed.

(** ** T75: different stream lifecycles, H2->H3
    The client resets stream [3] after the proxy read its request and
    before any response; the proxy cancels the forwarded stream [4]
    after the origin read it and before it answered. *)
Definition life (a b : nat) (q f : view1) : @obs view1 :=
  Obs (Dir [Wr (a, 0) (Some a) q; Wr (b, 0) (Some b) q] [Rd 0 (Some a) (Some (a, 0)) q; Rd 1 (Some b) (Some (b, 0)) q] true true)
      (Dir [Wr (a, 0) (Some a) f] [Rd 0 (Some a) (Some (a, 0)) f] true true)
      [(a, Ended); (b, Aborted)] [(a, Ended); (b, Aborted)] [(a, Ended); (b, Aborted)] [(a, Ended); (b, Aborted)] External External.

Theorem t75_h23_lifecycle : TSafe J22 (Two (life 1 3 q1 f1) (life 0 4 q1 f1) [(1, 0); (3, 4)] true [] [((1, 0), Relayed (0, 0))] true [] []).
Proof.
  assert (Sa : Safe vok1 vfull1 final1 (life 1 3 q1 f1)) by x1safe. assert (Sb : Safe vok1 vfull1 final1 (life 0 4 q1 f1)) by x1safe.
  destruct Sa as (Wa & Na & Ca). destruct Sb as (Wb & Nb & Cb).
  apply tsafe_of; [split; [exact Wa|split; [exact Wb|split; apply inodup_ok; vm_compute; reflexivity]]|intros [H|H]; contradiction|no_convq|no_convr|no_assoc|no_unrel|no_dangling|no_orphan|no_dup|].
  split; [exact Ca|split; [exact Cb|]]. tcomp_tail.
Qed.

(** ** F234: the association conflict of [t73_h21_assoc], as delivery
    The client of HTTP/2 stream [1] took a response the proxy relayed
    from the instance the HTTP/1.1 origin wrote for exchange [1], which
    the proxy forwarded stream [3] as, not stream [1]. *)
Ltac tk_wit := first [eexists; split; [vm_compute; left; reflexivity|reflexivity] | eexists; split; [vm_compute; right; left; reflexivity|reflexivity]].

Theorem t73_delivered : exists c y i x z kA kB,
  In c (r (rsp (oa J21 (t21 fr21s)))) /\ rk c = Some kA /\ rs c = Some (wi y) /\
  In y (w (rsp (oa J21 (t21 fr21s)))) /\ In (wi y, Relayed i) (fr (t21 fr21s)) /\
  In x (r (rsp (ob J21 (t21 fr21s)))) /\ rs x = Some i /\
  In z (w (rsp (ob J21 (t21 fr21s)))) /\ wi z = i /\ wk z = Some kB /\
  fqc (t21 fr21s) = true /\ ~ In (kA, kB) (fq (t21 fr21s)).
Proof.
  apply assoc_delivered.
  - intros (x & y & X & Y & S & N). vm_compute in X, Y. inl2; clean; cbr; clean; apply N; reflexivity.
  - intros y Y. vm_compute in Y. inl2; clean; tk_wit.
  - intros (x & y & X & Y & S & N). vm_compute in X, Y. inl2; clean; cbr; clean; apply N; reflexivity.
  - intros x i X S. vm_compute in X. inl2; clean; cbr; clean; vm_compute; tauto.
  - exact (proj1 (proj2 (proj2 (proj2 t73_h21_assoc)))).
Qed.

(** ** F235: two client exchanges sharing one upstream fetch
    HTTP/2 streams [1] and [3] carry the same request; the proxy forwards
    both as the one exchange [1] on hop B (request collapsing, RFC 9111
    §4) and relays the one final response the origin wrote to both
    streams, recording both relays as [Relayed (1, 0)].  Both hops safe,
    every proxy record complete and right, the observation complete;
    [DupRelay] still holds, so the verdict is a violation: the candidate
    does not tell a legitimately shared fetch from a duplicated delivery.
    A known expressive limit of HCC-X v0.1 (T-FINAL-L1), recorded, not
    worked around by recording the second relay as [Local]. *)
Definition tshare : two (@obs view1) (@obs view1) :=
  Two (mux 1 3 q1 f1 false) (hop1 1 q1 [f1]) [(1, 1); (3, 1)] true [] [((1, 0), Relayed (1, 0)); ((3, 0), Relayed (1, 0))] true [] [].

Theorem t81_shared_fetch :
  JSafe x1p (ta tshare) /\ JSafe x1p (tb tshare) /\ TComplete J22 tshare /\
  TViol J22 tshare /\ DupRelay J22 tshare /\
  ~ KDesync J22 tshare /\ ~ KConv J22 tshare /\ ~ Assoc J22 tshare /\ ~ Unrelayed J22 tshare /\ ~ Dangling J22 tshare /\ ~ Orphan J22 tshare.
Proof.
  destruct (mux_safe 1 3 false (or_introl eq_refl)) as (Wa & Na & Ca).
  assert (Sb : Safe vok1 vfull1 final1 (hop1 1 q1 [f1])) by x1safe. destruct Sb as (Wb & Nb & Cb).
  assert (D : DupRelay J22 tshare).
  { exists (Wr (1, 0) (Some 1) f1), (Wr (3, 0) (Some 3) f1), (1, 0).
    split; [vm_compute; tauto|split; [vm_compute; tauto|split; [cbn; discriminate|split; cbn; tauto]]]. }
  assert (C : TComplete J22 tshare) by (split; [exact Ca|split; [exact Cb|]]; tcomp_tail).
  refine (conj (conj Wa (conj Na Ca)) (conj (conj Wb (conj Nb Cb)) (conj C (conj _ (conj D (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
  - split; [split; [exact Wa|split; [exact Wb|split; apply inodup_ok; vm_compute; reflexivity]]|right; right; right; right; right; right; right; exact D].
  - intros [H|H]; contradiction.
  - intros [H|H]; revert H; [no_convq|no_convr].
  - no_assoc.
  - no_unrel.
  - no_dangling.
  - no_orphan.
Qed.
