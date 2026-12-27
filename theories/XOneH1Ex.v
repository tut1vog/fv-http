(** * SD-II-T-III-A, T45-T52: HTTP/1.1 controls on HCC-X1 with byte intervals

    | control | witness | verdict |
    | two pipelined requests, two responses | [h1b_pipeline] | Safe |
    | early response: the server read the headers only, answered and aborted | [h1b_early] | Gap |
    | the same partial read starting inside the request (PH-19 shape) | [h1b_early_inside] | Viol |
    | normal close: the server answers with close, the pipelined second request never read | [h1b_close] | Safe |
    | a legal 408 on an idle connection, never read by the client | [h1b_408] | Safe |
    | the same 408 while the client did not see the connection close | [h1b_408_open] | Gap |
    | two requests read as one (PH-23 shape) | [h1b_two_in_one] | Viol |
    | PH-54, a determined and an undetermined target (HCC v1: Viol, [SHist3Ex.f196_det_undet]) | [h1b_det_undet] | Gap |
    | the second request read from inside the first (PH-01 shape) | [h1b_inside] | Viol |

    An early response is a gap, not a violation: the partial take is a
    take of the request it starts with, so it is no conflict, and its
    view has no complete content (T47). *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec HFUri RHop4 RField5 RResp5 XOne XOneDec XOneH1B.
From FvHttp Require HCCv1Ex SHist1Ex SHist3Ex SFinal XOneH1Hist.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Local Notation span := (nat * nat)%type.

Definition qa : qview := HCCv1Ex.q HCCv1Ex.fs0 0.
Definition qnone : qview := QV None None None None None None.
Definition r200 (c : bool) : rview := RV (Some 200) (Some (B "GET")) (Some Final) (Some (Len 0)) (Some c).
Definition r408 : rview := RV (Some 408) None (Some Final) (Some (Len 0)) (Some true).

Lemma qa_full : qfull qa.
Proof. exact (HCCv1Ex.q_full _ _). Qed.

Lemma qok1_none a : qok1 a qnone.
Proof. repeat split; intros x y _ E; discriminate E. Qed.

Lemma fine_by (d : @dir hv) x y : In y (w d) -> rs x = Some (wi y) -> rk x = wk y -> hok (wv y) (rv x) -> Fine hok d x.
Proof. intros Y S K O. left. exists y. auto. Qed.

Ltac src_once := intros x y i X Y Sx Sy; vm_compute in X, Y;
  repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end; vm_compute in Sx, Sy; congruence.

Ltac excl1 := split; [intros i j L1 L2; vm_compute in L2; destruct j as [|[|[|j]]]; try lia; destruct i as [|[|i]]; try lia; vm_compute; lia
                    |intros j L; vm_compute in L; destruct j as [|[|[|j]]]; try lia; vm_compute; lia].
Ltac excl := split; excl1.

Ltac nb1 X N := vm_compute in X; repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end; apply N; vm_compute; tauto.
Ltac nb2 P N := vm_compute in P; first [discriminate P | injection P as <-; apply N; vm_compute; eexists; split; [left; reflexivity|split; [reflexivity|lia]]].
Ltac nobound := let B := fresh "B" in let X := fresh "X" in let N := fresh "N" in let x := fresh "x" in
  intros (_ & B); destruct B as [(x & X & N)|(x & X & N)]; [nb1 X N|nb2 X N].

Ltac meth := split; [intros y Y K; vm_compute in Y|intros x X K; vm_compute in X];
  repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end;
  first [match goal with K : _ <> None |- _ => exfalso; apply K; reflexivity end | vm_compute; discriminate | exact I].

Definition fin2 := [(0, Ended); (1, Ended)].

(** ** Normal pipelining *)
Definition pipe : hobs :=
  HObs (BDir [((0, 10), Some 0, HQ qa); ((10, 20), Some 1, HQ qa)] [((0, 10), Some 0, HQ qa); ((10, 20), Some 1, HQ qa)] None true true)
       (BDir [((0, 5), Some 0, HR (r200 false)); ((5, 10), Some 1, HR (r200 false))] [((0, 5), Some 0, HR (r200 false)); ((5, 10), Some 1, HR (r200 false))] None true true)
       [] fin2 fin2 fin2 fin2 FromHF FromHF false.

Theorem h1b_pipeline : HSafe pipe.
Proof.
  apply hsafe_of_safe.
  - apply (safe_run hok hfull hfinal hfullb hfullb_ok hok_refl); vm_compute; reflexivity.
  - meth.
  - reflexivity.
  - excl.
  - excl.
  - nobound.
  - nobound.
  - intros (c & [] & _).
Qed.

Ltac fin_ok := split; [reflexivity|split; [reflexivity|first [exact (hok_refl _)|cbn [hok wv rv]; exact (qok1_none _)]]].
Ltac fine_t := intros x X; vm_compute in X;
  repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end;
  left;
  first [ eexists; split; [vm_compute; left; reflexivity|]; fin_ok
        | eexists; split; [vm_compute; right; left; reflexivity|]; fin_ok
        | eexists; split; [vm_compute; right; right; left; reflexivity|]; fin_ok ].
Ltac noconf := apply (noconf_run hok hfinal);
  [apply wfb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity
  |fine_t|fine_t|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity].
Ltac hwf := split; [apply wfb_ok; vm_compute; reflexivity|split; excl].

(** ** Early response *)
Definition early (s : nat) : hobs :=
  HObs (BDir [((0, 30), Some 0, HQ qa)] [] (Some ((s, 10), Some 0, HQ qnone)) true true)
       (BDir [((0, 5), Some 0, HR (r200 true))] [((0, 5), Some 0, HR (r200 true))] None true true)
       [] [(0, Ended)] [(0, Ended)] [(0, Aborted)] [(0, Ended)] FromHF FromHF true.

Theorem h1b_early : HGap (early 0).
Proof.
  split; [hwf|split].
  - intros [C|[C|[C|C]]]; [revert C; noconf|revert C; nobound|revert C; nobound|destruct C as (c & [] & _)].
  - intros ((_ & _ & _ & _ & _ & _ & _ & (_ & F) & _) & _).
    destruct (F (Rd 0 (Some 0) (Some (0, 0)) (HQ qnone))) as [M _]; [vm_compute; left; reflexivity|apply M; reflexivity].
Qed.

Theorem h1b_early_inside : HViol (early 5).
Proof.
  split; [hwf|right; left; split; [reflexivity|right]].
  eexists; split; [reflexivity|]. intros (y & Y & E & _). vm_compute in Y. destruct Y as [<-|[]]. discriminate E.
Qed.

(** ** Normal close *)
Definition close : hobs :=
  HObs (BDir [((0, 10), Some 0, HQ qa); ((10, 20), Some 1, HQ qa)] [((0, 10), Some 0, HQ qa)] None true true)
       (BDir [((0, 5), Some 0, HR (r200 true))] [((0, 5), Some 0, HR (r200 true))] None true true)
       [] [(0, Ended); (1, Aborted)] [(0, Ended); (1, Aborted)] [(0, Ended)] [(0, Ended)] FromHF FromHF true.

Theorem h1b_close : HSafe close.
Proof.
  apply hsafe_of_safe.
  - apply (safe_check hok hfull hfinal hfullb hfullb_ok); try (vm_compute; reflexivity); fine_t.
  - meth.
  - reflexivity.
  - excl.
  - excl.
  - nobound.
  - nobound.
  - intros (c & [] & _).
Qed.

(** ** A legal 408 *)
Definition o408 (cl : bool) : hobs :=
  HObs (BDir [((0, 10), Some 0, HQ qa)] [((0, 10), Some 0, HQ qa)] None true true)
       (BDir [((0, 5), Some 0, HR (r200 false)); ((5, 10), None, HR r408)] [((0, 5), Some 0, HR (r200 false))] None true true)
       [] [(0, Ended)] [(0, Ended)] [(0, Ended)] [(0, Ended)] FromHF FromHF cl.

Lemma noconf_408 cl : ~ HConflict (o408 cl).
Proof. intros [C|[C|[C|C]]]; [revert C; noconf|revert C; nobound|revert C; nobound|destruct C as (c & [] & _)]. Qed.

Theorem h1b_408 : HSafe (o408 true).
Proof.
  split; [hwf|split; [apply noconf_408|split; [apply (evb_ok hfull hfullb hfullb_ok); vm_compute; reflexivity|split; [meth|]]]].
  split; [intros k K; vm_compute in K; destruct K as [<-|[]]; eexists; split; reflexivity|].
  split; [intros k K; vm_compute in K; destruct K as [<-|[]]; eexists; split; reflexivity|].
  split; [intros k K; vm_compute in K; destruct K as [<-|[]]; left; split; [vm_compute; left; reflexivity|split; intros k' K'; destruct K' as [<-|[]]; eexists; split; reflexivity]|].
  split; [intros y Y; vm_compute in Y; destruct Y as [<-|[]]; left; exists (Rd 0 (Some 0) (Some (0, 0)) (HQ qa)); split; [vm_compute; left; reflexivity|reflexivity]|].
  split; [intros y Y; vm_compute in Y; destruct Y as [<-|[<-|[]]];
          [left; exists (Rd 0 (Some 0) (Some (0, 0)) (HR (r200 false))); split; [vm_compute; left; reflexivity|reflexivity]|right; right; split; reflexivity]|].
  split; [|reflexivity].
  intros k K. destruct k as [|k]; [|discriminate K].
  exists (Rd 0 (Some 0) (Some (0, 0)) (HR (r200 false))). split; [vm_compute; left; reflexivity|split; reflexivity].
Qed.

Theorem h1b_408_open : HGap (o408 false).
Proof.
  split; [hwf|split; [apply noconf_408|]].
  intros (_ & _ & (_ & _ & _ & _ & T & _)).
  destruct (T (Wr (0, 1) None (HR r408))) as [(x & X & S)|[(k & K & _)|(_ & C)]];
    [vm_compute; tauto|vm_compute in X; destruct X as [<-|[]]; discriminate S|discriminate K|discriminate C].
Qed.

(** ** Boundary shapes *)
Definition bshape (rd : list (span * option nat * hv)) : hobs :=
  HObs (BDir [((0, 10), Some 0, HQ qa); ((10, 20), Some 1, HQ qa)] rd None true true)
       (BDir [] [] None true true) [] [] [] [] [] FromHF FromHF false.

Theorem h1b_two_in_one : HViol (bshape [((0, 20), Some 0, HQ qa)]).
Proof.
  split; [hwf|right; left; split; [reflexivity|left]].
  eexists; split; [left; reflexivity|]. vm_compute. intros [E|[E|[]]]; discriminate E.
Qed.

Theorem h1b_inside : HViol (bshape [((0, 10), Some 0, HQ qa); ((10, 15), Some 1, HQ qa); ((15, 20), Some 1, HQ qa)]).
Proof.
  split; [hwf|right; left; split; [reflexivity|left]].
  eexists; split; [right; left; reflexivity|]. vm_compute. intros [E|[E|[]]]; discriminate E.
Qed.

(** ** PH-54's over-strong verdict, on the same HCC v1 observation *)
Lemma qok1_54 : qok1 (SHist1Ex.qt' SHist3Ex.tng) (SHist1Ex.qt' SHist3Ex.traw).
Proof.
  split; [intros a b E F; cbn in E, F; congruence|split; [intros a b E F; apply SFinal.tok_u_undet; right; cbn in F; injection F as <-; vm_compute; reflexivity|]].
  split; [intros a b E F; cbn in E, F; injection E as <-; injection F as <-; apply fsame_refl'|split; [intros a b E F; cbn in E, F; congruence|split]].
  - intros a b E F. cbn in E, F. injection E as <-. injection F as <-. apply fsame_refl'.
  - intros a b E F. cbn in E, F. congruence.
Qed.

Theorem h1b_det_undet : HGap (XOneH1Hist.alpha_e (HCCv1Ex.eu SHist3Ex.up54r)).
Proof.
  split; [apply XOneH1Hist.wf_e; exact (proj1 SHist3Ex.ph54_raw)|split].
  - intros [C|[C|[C|C]]].
    + revert C. apply (noconf_run hok hfinal);
        [apply wfb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity| | |vm_compute; reflexivity..].
      * intros x X. vm_compute in X. destruct X as [<-|[]]. left. exists (Wr (0, 0) (Some 0) (HQ (SHist1Ex.qt' SHist3Ex.tng))).
        split; [vm_compute; left; reflexivity|split; [reflexivity|split; [reflexivity|exact qok1_54]]].
      * intros x X. vm_compute in X. destruct X.
    + revert C. nobound.
    + revert C. nobound.
    + destruct C as (c & X & _). vm_compute in X. destruct X.
  - intros ((_ & _ & _ & _ & _ & _ & _ & (_ & F) & _) & _).
    apply (proj2 (proj2 SHist3Ex.raw_undetermined)). exact (F (Rd 0 (Some 0) (Some (0, 0)) (HQ (SHist1Ex.qt' SHist3Ex.traw))) ltac:(vm_compute; left; reflexivity)).
Qed.
