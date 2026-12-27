(** * SD-II-T-I: a first runnable HCC-X candidate (T19, T20)

    HCC-X0, for analysis, not a replacement of HCC v1 (frozen):

    - correlation: each message carries a key (H1 position, H2/H3 stream);
      [XStream]'s consistency per key, no order between keys;
    - per message, each side's view: method, target view, content; the
      method and content compared where both sides recorded them;
    - the target compared only where both identities are determined
      ([SFinal.tok_u]); a view with no identity, or of a class outside
      the identity domain ([SNTarget.TUnsupported], F204), makes the
      observation incomplete, not inconsistent.  This is the change that S3-5 and the
      review of SD-II-T ("已知目标身份与未知目标身份并存") ask to test.

    Verdicts are [XStream]'s, instantiated. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFUri RCore5 RHop4 SFinal.
From FvHttp Require XStream SNTarget.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Record mview := MV { mq : bool; mm : option bytes; mt : option tview; mc : option bytes }.

Definition mok (a b : mview) : Prop :=
  agree eq (mm a) (mm b) /\ agree tok_u (mt a) (mt b) /\ agree eq (mc a) (mc b).
Definition mfull (a : mview) : Prop :=
  mm a <> None /\ (mq a = true -> exists t x, mt a = Some t /\ tcls t = SNTarget.TIdent /\ tid t = Some x) /\ mc a <> None.

Definition XSafe := XStream.XSafe mok mfull.
Definition XViol := XStream.XViol mok.
Definition XGap := XStream.XGap mok mfull.

(** Targets: [ta], [tb] two determined identities; [tn] the HCC v1
    view with no identity (two Host fields). *)
Definition ta : tview := tview_of SNTarget.cxh (B "GET", B "/x", [(B "Host", B "a")], []).
Definition tb : tview := tview_of SNTarget.cxh (B "GET", B "/x", [(B "Host", B "b")], []).
Definition tn : tview := tview_of SNTarget.cxh (B "GET", B "/x", [(B "Host", B "a"); (B "Host", B "b")], []).

Definition m (t : tview) (c : bytes) : mview := MV true (Some (B "GET")) (Some t) (Some c).
Definition rs (c : bytes) : mview := MV false (Some (B "GET")) None (Some c).

Lemma mok_refl a : mok a a.
Proof.
  split; [intros x y E F; congruence|split; [|intros x y E F; congruence]].
  intros t t' E F. rewrite E in F. injection F as <-. apply tok_u_of_eq. reflexivity.
Qed.

Definition obs (w r : tview) : @XStream.xobs mview :=
  XStream.XObs [(1, m w (B "q"))] [(1, m r (B "q"))] [(1, rs (B "hi"))] [(1, rs (B "hi"))] [].

Lemma wf1 w r : XStream.XWF (obs w r).
Proof.
  split; [repeat constructor; intros []|]. split; [repeat constructor; intros []|].
  split; [repeat constructor; intros []|]. split; [repeat constructor; intros []|].
  split; [intros k K; exact K|intros k []].
Qed.

(** Known and unknown target on one stream: a gap (HCC v1 gives a
    violation for the same pair, [SHist3Ex.f196_det_undet]). *)
Theorem known_unknown_gap : XGap (obs ta tn).
Proof.
  split; [apply wf1|split].
  - intros (_ & _ & F). destruct (F (1, m tn (B "q")) ltac:(cbn; auto)) as (_ & D & _). destruct (D eq_refl) as (t & x & E & _ & I).
    cbn in E. injection E as <-. vm_compute in I. discriminate I.
  - split.
    + intros k v [E|[]]. injection E as <- <-. exists (m ta (B "q")). split; [left; reflexivity|].
      split; [intros x y E F; cbn in E, F; congruence|split; [|intros x y E F; cbn in E, F; congruence]].
      intros t t' E F. injection E as <-. injection F as <-. apply tok_u_undet. right. vm_compute. reflexivity.
    + intros k r I. exists r. split; [exact I|apply mok_refl].
Qed.

(** Two determined identities that differ: a violation, as on HCC v1. *)
Theorem known_known_viol : XViol (obs ta tb).
Proof.
  split; [apply wf1|]. intros (Q & _). destruct (Q 1 (m tb (B "q")) (or_introl eq_refl)) as (v & [E|[]] & (_ & T & _)).
  injection E as <-. specialize (T ta tb eq_refl eq_refl).
  assert (X : exists x y, tid ta = Some x /\ tid tb = Some y /\ x <> y).
  { eexists _, _. split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|vm_compute; discriminate]]. }
  destruct X as (x & y & Ix & Iy & N). exact (N (T x y Ix Iy)).
Qed.

(** One identity on both sides: safe. *)
Theorem same_safe : XSafe (obs ta ta).
Proof.
  split; [apply wf1|split].
  - split; [intros k K; exact K|split; [intros k K; left; exact K|]].
    intros x I. cbn in I. destruct I as [<-|[<-|[<-|[<-|[]]]]]; cbn [snd];
      (split; [discriminate|split; [|discriminate]]); cbn [mq m rs]; intros Q; try discriminate Q;
      (exists ta; eexists; split; [reflexivity|split; vm_compute; reflexivity]).
  - split; [intros k v [E|[]]; injection E as <- <-; exists (m ta (B "q")); split; [left; reflexivity|apply mok_refl]|].
    intros k r I. exists r. split; [exact I|apply mok_refl].
Qed.

(** F204: a target outside the identity domain.  [GET *] and [GET /] have
    the same identity and two classes ([SFinal.same_ident_two_classes]);
    HCC v1 gives a violation ([SFinal.class_split]).  HCC-X0 compares the
    identities, which agree, and counts the unsupported class as not
    identified: a gap, neither safe nor a violation. *)
Theorem class_gap : XGap (obs tslash tstar) /\ ~ XSafe (obs tslash tstar) /\ ~ XViol (obs tslash tstar).
Proof.
  assert (C : XStream.XCons mok (obs tslash tstar)).
  { split.
    - intros k v [E|[]]. injection E as <- <-. exists (m tslash (B "q")). split; [left; reflexivity|].
      split; [intros x y E F; cbn in E, F; congruence|split; [|intros x y E F; cbn in E, F; congruence]].
      intros t t' E F. injection E as <-. injection F as <-. exact tok_u_class.
    - intros k r I. exists r. split; [exact I|apply mok_refl]. }
  assert (N : ~ XStream.XComplete mfull (obs tslash tstar)).
  { intros (_ & _ & F). destruct (F (1, m tstar (B "q")) ltac:(cbn; auto)) as (_ & D & _). destruct (D eq_refl) as (t & x & E & K & _).
    cbn in E. injection E as <-. rewrite (proj1 (proj2 same_ident_two_classes)) in K. discriminate K. }
  split; [split; [apply wf1|split; [exact N|exact C]]|split].
  - intros (_ & K & _). exact (N K).
  - intros (_ & K). exact (K C).
Qed.
