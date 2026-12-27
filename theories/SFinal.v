(** * SD-II-S-FINAL: what an unknown target decides on HCC v1 (SF-1 to SF-5)

    [RField5.qok] compares two target views with [agree eq]: once both
    sides record a view, class and identity must both be equal
    ([SHist3.tview_split]).  This file asks where that is stronger than
    "the two sides are known to disagree":

    - [class_split]: the same identity under two classes
      ([SNTarget.TUnsupported] for [GET *], [SNTarget.TIdent] for
      [GET /]) is a violation although no identity differs (SF-3).
    - [needs_parse_split]: on HCC v1's recording discipline (each side's
      view is the fixed identity [tview_of] of its own reading), two views
      differ only if the two readings differ; a determined identity
      against none is never a verdict on one shared reading (SF-2).
    - [tok_u]: a comparison of identities only where both are determined,
      for analysis only, not a candidate.  It keeps every target fact
      ([target_split_not_tok_u]: PH-13, PH-14 and PH-54 on each side's
      reading still conflict) and drops exactly the cases where an
      identity is missing or only the class differs (SF-4). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFUri RHccI RHop4 RResolve RHop5 RResp5 RCore5 RField5 HCCv1 SHist1 SHist3.
From FvHttp Require Import RHop4Ex RResp5Ex RInteg5 HCCv1Ex SHist1Ex.
From FvHttp Require RHccIEx SNTarget HFOrigin.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** ** SF-3: the class alone *)
Definition tstar : tview := tview_of SNTarget.cxh (B "GET", B "*", [(B "Host", B "a")], []).
Definition tslash : tview := tview_of SNTarget.cxh (B "GET", B "/", [(B "Host", B "a")], []).

Theorem same_ident_two_classes : tid tstar = tid tslash /\ tcls tstar = SNTarget.TUnsupported /\ tcls tslash = SNTarget.TIdent.
Proof. vm_compute. split; [reflexivity|split; reflexivity]. Qed.

Definition upcls : @iobs qview := IObs (Some [((0, 4), qt' tslash)]) [((0, 4), qt' tstar)] None [] [].

Theorem class_split : Viol (eu upcls) /\ ~ TargetSplit (eu upcls).
Proof.
  split.
  - apply tview_split; [apply wf_eu; [xwf|reflexivity]|].
    exists [((0, 4), qt' tslash)], 0, (0, 4), (qt' tslash), (0, 4), (qt' tstar), tslash, tstar.
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
    intros E. pose proof (proj2 (proj2 same_ident_two_classes)) as C. rewrite E in C. vm_compute in C. discriminate C.
  - intros (w & j & sp & v & sp' & v' & t & t' & x & x' & Ew & Nw & Nr & Tv & Tv' & Ix & Ix' & Nx).
    injection Ew as <-. destruct j as [|j]; [|destruct j; discriminate Nw]. injection Nw as <- <-. injection Nr as <- <-.
    injection Tv as <-. injection Tv' as <-. rewrite (proj1 same_ident_two_classes) in Ix'. rewrite Ix in Ix'.
    injection Ix' as E. exact (Nx E).
Qed.

(** ** SF-2: two views differ only where the two readings differ *)
Theorem needs_parse_split (cx : HFTargetUri.inbound) (v v' : TwoHop.fview) : tview_of cx v <> tview_of cx v' -> v <> v'.
Proof. intros N E. subst v'. exact (N eq_refl). Qed.

(** A determined identity against none: the readings differ. *)
Theorem det_undet_readings cx v v' x : tid (tview_of cx v) = Some x -> tid (tview_of cx v') = None -> v <> v'.
Proof. intros I I'. apply (needs_parse_split cx). exact (det_undet_differ _ _ x I I'). Qed.

(** ** SF-4: identities compared only where both are determined *)
Definition tok_u (t t' : tview) : Prop := forall x x', tid t = Some x -> tid t' = Some x' -> x = x'.

Theorem tok_u_of_eq t t' : t = t' -> tok_u t t'.
Proof. intros <- x x' I I'. rewrite I in I'. injection I' as E. exact E. Qed.

Theorem tok_u_undet t t' : tid t = None \/ tid t' = None -> tok_u t t'.
Proof. intros [N|N] x x' I I'; congruence. Qed.

Theorem tok_u_class : tok_u tslash tstar.
Proof. intros x x' I I'. rewrite (proj1 same_ident_two_classes) in I'. rewrite I in I'. injection I' as E. exact E. Qed.

(** Every target fact still conflicts under [tok_u]. *)
Theorem target_split_not_tok_u e : TargetSplit e ->
  exists w j sp v sp' v' t t', iw (up_of e) = Some w /\ nth_error w j = Some (sp, v) /\ nth_error (ir (up_of e)) j = Some (sp', v') /\
    qt v = Some t /\ qt v' = Some t' /\ ~ tok_u t t'.
Proof.
  intros (w & j & sp & v & sp' & v' & t & t' & x & x' & Ew & Nw & Nr & Tv & Tv' & Ix & Ix' & Nx).
  exists w, j, sp, v, sp', v', t, t'. do 5 (split; [assumption|]). intros T. exact (Nx (T x x' Ix Ix')).
Qed.

(** The three F196 pairs and the class pair under [tok_u]. *)
Theorem tok_u_cases : tok_u (tview_of SNTarget.cxh (B "GET", B "/x", [(B "Host", B "a"); (B "Host", B "b")], [])) tslash /\ tok_u tslash tstar.
Proof. split; [apply tok_u_undet; left; vm_compute; reflexivity|exact tok_u_class]. Qed.
