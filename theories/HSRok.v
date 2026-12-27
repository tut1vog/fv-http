(** * HS490 (1): when the two components' views of a response agree

    HS475 showed that HF's guarantee between the server's decision and
    the client's record is [RResp5.rfwdc] and not [RResp5.rokc]
    ([HSRview.sent_rfwdc], [HSRview.sent_not_rokc]), and the witness was a
    response whose content the client had not got in full.  HCC v1 asks
    for [rokc], so the assembly needs to know exactly when it holds.

    It holds whenever the client has the server's content in full
    ([sent_rokc]), and then the two views are not merely in agreement but
    the same view ([sent_rv_eq]).  Where the client has only the
    beginning, the only component that can differ is the content boundary
    of a counted response ([sentas_bnd_nolen]): status, method and role
    agree in every case.  So the condition the assembly has to carry is
    about counted content alone, not about responses in general. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun HFUri Response HFOctets HFGiven HFDuplex RCore5 RField5 RResp5 HSQview HSRview.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** The framing judgement does not see the difference: it reads the
    status and the fields, and those agree up to runs of SP. *)
Lemma sentas_kind m r r' : SentAs r r' ->
  rsp_kind m (rsp_status r) (rsp_fields r) = rsp_kind m (rsp_status r') (rsp_fields r').
Proof.
  intros (_ & Est & _ & Ef & _). rewrite Est. unfold rsp_kind.
  rewrite (coded_kind_sim _ _ _ _ Ef). reflexivity.
Qed.

(** Only a counted response can have a different boundary. *)
Theorem sentas_bnd_nolen m r r' : SentAs r r' ->
  rsp_kind m (rsp_status r) (rsp_fields r) <> KCount -> bnd_of m r = bnd_of m r'.
Proof.
  intros S Nk. unfold bnd_of. rewrite <- (sentas_kind m r r' S).
  destruct (rsp_kind m (rsp_status r) (rsp_fields r)); try reflexivity.
  destruct (Nk eq_refl).
Qed.

Theorem sentas_bnd m r r' : SentAs r r' -> rsp_body r = rsp_body r' -> bnd_of m r = bnd_of m r'.
Proof.
  intros S Eb. unfold bnd_of. rewrite <- (sentas_kind m r r' S), Eb.
  destruct (rsp_kind m (rsp_status r) (rsp_fields r)); reflexivity.
Qed.

(** With the content in full the two components hold the same view. *)
Theorem sent_rv_eq m rend l r r' : SentAs r r' -> rsp_body r = rsp_body r' ->
  rv_of m rend l r = rv_of m rend l r'.
Proof.
  intros S Eb. pose proof S as S'. destruct S' as (_ & Est & _ & _ & _).
  unfold rv_of. rewrite Est, (sentas_bnd m r r' S Eb). reflexivity.
Qed.

Theorem sent_rokc m rend l r r' : SentAs r r' -> rsp_body r = rsp_body r' ->
  rokc (rv_of m rend l r) (rv_of m rend l r').
Proof. intros S Eb. rewrite (sent_rv_eq m rend l r r' S Eb). apply rokc_refl. Qed.

(** And without it, agreement still holds for every response that is not
    counted. *)
Theorem sent_rokc_nolen m rend l r r' : SentAs r r' ->
  rsp_kind m (rsp_status r) (rsp_fields r) <> KCount ->
  rokc (rv_of m rend l r) (rv_of m rend l r').
Proof.
  intros S Nk. pose proof S as S'. destruct S' as (_ & Est & _ & _ & _).
  unfold rv_of. rewrite Est, (sentas_bnd_nolen m r r' S Nk). apply rokc_refl.
Qed.
