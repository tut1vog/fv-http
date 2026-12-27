(** * SD-II-R-V (R116, F173): the target identity in the core observation

    The fourth round left the target of [RHop4.cview] an opaque value; its
    draft described it as authority and path, which is the target identity
    before #668: "http://a/x" and "https://a/x" have the same authority and
    path and are different resources (RFC 9110 §4.2.2), and the query is
    part of the identity too.  Here the target observation is HF's:

    - [tcls]: SD-II-N's class ([SNTarget.tclass_of]): the model can make
      the identity ([TIdent]), HF gives no target URI or no origin
      ([TNoAuth]), or the form is outside the domain ([TUnsupported]:
      CONNECT, authority or asterisk form, OPTIONS for the server as a
      whole; ordinary OPTIONS is in);
    - [tid]: the identity ([SNTarget.hident]: [HFOrigin.ident_of] of
      [HFTargetUri.target_of], i.e. origin (scheme, host, port), normalized
      path, normalized query).

    The class is not HTTP/1.1 compliance ([SNTarget.Compliant] stays
    apart).  Two components agree on the target when they give the same
    class and the same identity; equal identities mean equivalent after
    the RFC 9110 §4.2.3 normalization HF chose. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes HFUri.
From FvHttp Require TwoHop SNTarget HFOrigin HFTargetUri RHop4.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Record tview := TV { tcls : SNTarget.tclass; tid : option HFOrigin.ident }.

Definition tview_of (cx : HFTargetUri.inbound) (v : TwoHop.fview) : tview :=
  TV (SNTarget.tclass_of cx v) (SNTarget.hident cx v).

Record cview5 := CV5 { cm5 : option bytes; ct5 : option tview; cf5 : option (list bytes); cr5 : option nat }.

Definition cok5 (a b : cview5) : Prop :=
  RHop4.agree eq (cm5 a) (cm5 b) /\ RHop4.agree eq (ct5 a) (ct5 b) /\ RHop4.agree eq (cf5 a) (cf5 b) /\ RHop4.agree eq (cr5 a) (cr5 b).

Definition cfull5 (a : cview5) : Prop := cm5 a <> None /\ ct5 a <> None /\ cf5 a <> None /\ cr5 a <> None.

Definition get (t : bytes) (h : bytes) : TwoHop.fview := (B "GET", t, [(B "Host", h)], []).

(** #668 again, on the core observation: the same authority and path under
    two schemes are two targets; so are two queries. *)
Theorem scheme_kept :
  tview_of SNTarget.cxh (get (B "http://a/x") (B "a")) <> tview_of SNTarget.cxh (get (B "https://a/x") (B "a")).
Proof. vm_compute. intros E. injection E as E. discriminate E. Qed.

Theorem query_kept :
  tview_of SNTarget.cxh (get (B "/x?a") (B "a")) <> tview_of SNTarget.cxh (get (B "/x?b") (B "a")).
Proof. vm_compute. intros E. injection E as E. discriminate E. Qed.

(** Normalization: origin-form with Host and absolute-form name the same
    identity. *)
Theorem forms_agree :
  tview_of SNTarget.cxh (get (B "http://a/x") (B "a")) = tview_of SNTarget.cxh (get (B "/x") (B "a")).
Proof. vm_compute. reflexivity. Qed.

(** Two components choosing different Host values (PH-13) disagree. *)
Theorem host_choice :
  tview_of SNTarget.cxh (get (B "/x") (B "a")) <> tview_of SNTarget.cxh (get (B "/x") (B "b")).
Proof. vm_compute. intros E. injection E as E. discriminate E. Qed.

(** A disagreement on the target view is a disagreement of [cok5]. *)
Theorem target_conflict a b : cm5 a = cm5 b -> ct5 a <> None -> ct5 b <> None -> ct5 a <> ct5 b -> ~ cok5 a b.
Proof.
  intros _ Na Nb N (_ & T & _). destruct (ct5 a) as [x|] eqn:Ea; [|exact (Na eq_refl)].
  destruct (ct5 b) as [y|] eqn:Eb; [|exact (Nb eq_refl)]. apply N. f_equal. exact (T x y eq_refl eq_refl).
Qed.
