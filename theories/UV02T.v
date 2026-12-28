(** * SD-II-VI, F285 and F286 (file UV02T): a two-hop judge that carries
      v0.2's one-hop semantics and V-C4's response conversion

    [UV02.QTViol] is built on [XTwoHF.J21 = jd x1p h1p p1 v1of]: hop B is
    judged by v0.1's [h1p] ([HConflict], [HComplete]) and responses are
    converted by [XTwo.fwd1] (the user's F284).  Here:

    - [h1q]: the HTTP/1.1 protocol of v0.2: conflict [UV02.QConflict]
      (V-C8, V-C2), completeness [UV02.QComplete []] (V-C8, V-C1);
    - [jdq]: [XTwo.jd] with responses converted by [UConvR.fwd1r] (V-C4);
      requests keep [fwd1] and [fwd1x];
    - [J21q := jdq x1p h1q p1 v1of]; the verdicts are [UV02]'s two-hop
      layer (V-C9, V-C6) over it: [TSafeQ], [TViolQ], [TGapQ], [TIllQ].

    Results:
    - [twfv_q]: validity (V-C9) is the same for [J21] and [J21q]: it does
      not depend on the conflict, completeness or conversion relations;
    - [hop_b_q]: a hop-B conflict of v0.1 that V-C8's 408 cannot excuse
      is one under [J21q];
    - [f30_T], [f29_T], [f21two_T], [f28_T], [m21_T], [m28_T]: the
      two-hop regressions of the 21 frozen units stay violations under
      [J21q] (F285, F286): the hop-B ones through [hop_b_q], the request
      conversion ones unchanged since requests keep [fwd1];
    - [m30_ill_T], [m29_ill_T]: PH-29 and PH-30's mechanism observations
      stay ill-recorded.  [m30_conf_T]: and PH-30's conflict diagnosis is
      kept under [J21q] (with F287 for PH-29: [m29_conf_T]). *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import XOne XOneView XOneH1B XTwo UViewC UV02 UV02R.
From FvHttp Require UCand UCand2 UConvR XTwoHF UFaith UFaith2 UMech.
Import ListNotations.

Set Default Goal Selector "!".

Definition h1q : proto hobs hv := Proto xone HWF QConflict (QComplete []).

Definition jdq {HA HB VA VB} (A : proto HA VA) (B : proto HB VB) (pa : VA -> option view1) (pb : VB -> option view1) : judge HA HB VA VB :=
  Judge A B (lift pa pb fwd1) (lift pa pb fwd1x) (lift pb pa UConvR.fwd1r)
        (fun v => is_continue (pa v)) (fun v => is_final (pa v)) (fun v => is_final (pb v)).

Definition J21q := jdq x1p h1q p1 v1of.

Definition TSafeQ t := UCand2.TWFV J21q t /\ ~ UCand2.TConflictV J21q t /\ UCand.TCompleteR J21q t.
Definition TViolQ t := UCand2.TWFV J21q t /\ UCand2.TConflictV J21q t.
Definition TGapQ t := UCand2.TWFV J21q t /\ ~ UCand2.TConflictV J21q t /\ ~ UCand.TCompleteR J21q t.
Definition TIllQ t := ~ UCand2.TWFV J21q t.

Theorem tverdicts_q t : ~ (TSafeQ t /\ TViolQ t) /\ ~ (TSafeQ t /\ TGapQ t) /\ ~ (TViolQ t /\ TGapQ t) /\
  (TIllQ t -> ~ TSafeQ t /\ ~ TViolQ t /\ ~ TGapQ t).
Proof.
  split; [intros ((_ & N & _) & (_ & C)); exact (N C)|split; [intros ((_ & _ & C) & (_ & _ & N)); exact (N C)|split; [intros ((_ & C) & (_ & N & _)); exact (N C)|]]].
  intros I. split; [intros (W & _); exact (I W)|split; [intros (W & _); exact (I W)|intros (W & _); exact (I W)]].
Qed.

(** ** Validity does not move *)
Theorem twfv_q t : UCand2.TWFV XTwoHF.J21 t <-> UCand2.TWFV J21q t.
Proof. split; intros W; exact W. Qed.

(** ** Hop B *)
Theorem hop_b_q o : HConflict0 o -> (forall k, Res408C o k -> HConflict0 (strip o)) -> pconf (PB J21q) o.
Proof. intros C S. left. exact (conj C S). Qed.

Lemma hop_b_noresp o : bw (hr o) = [] -> HWF o -> HConflict o -> pconf (PB J21q) o.
Proof. intros E W (C & _). apply (hop_b_q o C). intros k R. destruct (no_res408 o E k R). Qed.

(** ** The two-hop regressions *)
Theorem f30_T : TViolQ (UFaith.ftwo UMech.va30 75 UMech.req30 (nth 0 UMech.rd30 UMech.dreq)).
Proof.
  destruct UCand2.f30_kept as (W & _). split; [exact W|]. left. right.
  destruct UFaith.f30 as (Wh & _ & (_ & C) & _). refine (hop_b_noresp _ _ Wh C); reflexivity.
Qed.

Theorem f29_T : TViolQ (UFaith.ftwo UMech.va29 68 UFaith.req29 (nth 0 UMech.rd29 UMech.dreq)).
Proof.
  destruct UCand2.f29_kept as (W & _). split; [exact W|]. left. right.
  destruct UFaith.f29 as (Wh & _ & (_ & C) & _). refine (hop_b_noresp _ _ Wh C); reflexivity.
Qed.

Theorem f21two_T : TViolQ UFaith2.f21two.
Proof.
  destruct UCand2.f21_kept as (W & _). split; [exact W|]. left. right.
  destruct UFaith2.f21_viol as (Wh & (_ & C) & _). refine (hop_b_noresp _ _ Wh C); reflexivity.
Qed.

Theorem f28_T : TViolQ (UFaith.ftwo UMech.va28 65 (nth 0 UMech.wr28 UMech.dreq) (nth 0 UMech.wr28 UMech.dreq)).
Proof.
  destruct UV02R.f28_Q as (W & _). split; [exact W|]. right. left.
  destruct UFaith2.f28_reparse as (_ & _ & Q). exact Q.
Qed.

Theorem m21_T : TViolQ UMech.t21.
Proof.
  destruct UV02R.m21_Q as ((W & _) & (_ & Q)). split; [exact W|]. left. right. exact Q.
Qed.

Theorem m28_T : TViolQ UMech.t28.
Proof.
  destruct UV02R.m28_Q as (W & _). split; [exact W|]. right. left.
  destruct UMech.m28 as (_ & _ & _ & Q). exact Q.
Qed.

(** ** PH-29 and PH-30's mechanism observations *)
Theorem m30_ill_T : TIllQ UMech.t30.
Proof. intros W. exact (proj1 UV02R.m30_ill W). Qed.

Theorem m29_ill_T : TIllQ UMech.t29.
Proof. intros W. exact (UV02R.m29_ill W). Qed.

(** PH-30's diagnosis: the hop conflict is still found under [J21q]. *)
Theorem m30_conf_T : UCand2.TConflictV J21q UMech.t30.
Proof.
  destruct UMech.m30 as (_ & _ & C & _). left. right.
  destruct C as (C & _). apply (hop_b_q _ C).
  intros k R. destruct (no_res408 (tb UMech.t30) ltac:(vm_compute; reflexivity) k R).
Qed.

(** F287: PH-29's diagnosis is kept as well. *)
Theorem m29_conf_T : UCand2.TConflictV J21q UMech.t29.
Proof.
  destruct UMech.m29_viol as (_ & _ & C & _). left. right.
  destruct C as (C & _). apply (hop_b_q _ C).
  intros k R. destruct (no_res408 (tb UMech.t29) ltac:(vm_compute; reflexivity) k R).
Qed.
