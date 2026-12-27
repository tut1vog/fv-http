(** * HS474: the request view of the frozen candidate (HCC v1)

    HS-V-A projected an HF connection into [RHccI]'s observation with the
    requests themselves as the compared value and [SpRun.req_sim] as the
    agreement on one connection (HS454, HS456).  HCC v1 fixes both: a
    component's view of a request is [RField5.qview], and one connection's
    agreement is [RField5.qok], which compares a field that is not a known
    list field octet for octet (SD-II-R-V, [SNField.quote_missed]).

    This file builds that view from a request, and settles exactly what
    HF's own guarantee gives on it.  [req_sim] equates field values only
    up to runs of SP ([SpRun.sq]), so it does not by itself give [qok]:
    [sim_not_qok] is the witness, in the model, of a pair HF's guarantee
    admits and the candidate separates.  What closes the gap is stated and
    not assumed: [QN], the normality of the compared values, under which
    the two sides' requests are the same request ([req_sim_eq]).  Nothing
    here says the pair of [sim_not_qok] occurs on an HF connection; that
    question is HS483's and HS484's, and until it is settled the positive
    results of this line carry [QN] as an explicit premise. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Spec HFUri SpRun RCore5 RField5.
From FvHttp Require TwoHop SNTarget SNField HFTargetUri HFField.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** ** Normal values: what [SpRun.sq] leaves alone *)

Definition SqN (u : bytes) : Prop := sq u = u.
Definition FsN (fs : list field) : Prop := Forall (fun f => SqN (snd f)) fs.
Definition QN (q : request) : Prop := FsN (req_fields q) /\ FsN (req_trailers q).

Lemma sqn_eq u v : sq u = sq v -> SqN u -> SqN v -> u = v.
Proof. unfold SqN. intros E Nu Nv. rewrite <- Nu, <- Nv. exact E. Qed.

(** A value with no SP at all is normal; so is one whose SP never repeat. *)
Lemma nosp_sqn u : ~ In SP u -> SqN u.
Proof. exact (sq_nosp u). Qed.

Lemma fsim_eq f g : fsim f g -> SqN (snd f) -> SqN (snd g) -> f = g.
Proof.
  intros (E1 & E2) N1 N2. destruct f as (n, v). destruct g as (m, w). cbn in *.
  rewrite E1, (sqn_eq _ _ E2 N1 N2). reflexivity.
Qed.

Lemma fs_sim_eq fs fs' : fs_sim fs fs' -> FsN fs -> FsN fs' -> fs = fs'.
Proof.
  intros S. induction S as [|f g l l' Sf _ IH]; [reflexivity|].
  intros N N'. inversion N as [|? ? Nf Nl]; subst. inversion N' as [|? ? Ng Nl']; subst.
  rewrite (fsim_eq _ _ Sf Nf Ng), (IH Nl Nl'). reflexivity.
Qed.

(** Under normality HF's guarantee is equality of the whole request. *)
Theorem req_sim_eq q q' : req_sim q q' -> QN q -> QN q' -> q = q'.
Proof.
  intros (M & T & V & F & B & R) (Nf & Nt) (Nf' & Nt').
  destruct q as [m t v fs b tr]. destruct q' as [m' t' v' fs' b' tr']. cbn in *.
  rewrite M, T, V, B, (fs_sim_eq _ _ F Nf Nf'), (fs_sim_eq _ _ R Nt Nt'). reflexivity.
Qed.

(** ** The view itself

    Faithful by construction: every component is the component of the
    request the component itself holds, and the target view is the
    identity HF makes of that request's own method, target and fields
    ([RCore5.tview_of]).  [n] is where the content starts in the message
    as this component framed it (F177); the projection supplies it from
    the octets, not from the request. *)

Definition fview_of (q : request) : TwoHop.fview :=
  (req_method q, req_target q, req_fields q, req_body q).

Definition qv_of (cx : HFTargetUri.inbound) (n : nat) (q : request) : qview :=
  QV (Some (req_method q)) (Some (tview_of cx (fview_of q))) (Some (req_fields q))
     (Some (req_body q)) (Some (req_trailers q)) (Some n).

Theorem qv_faithful cx n q :
  qm (qv_of cx n q) = Some (req_method q) /\ qt (qv_of cx n q) = Some (tview_of cx (fview_of q)) /\
  qf (qv_of cx n q) = Some (req_fields q) /\ qc (qv_of cx n q) = Some (req_body q) /\
  qtr (qv_of cx n q) = Some (req_trailers q) /\ qs (qv_of cx n q) = Some n.
Proof. repeat split. Qed.

Lemma fsame_refl fs : fsame fs fs.
Proof. intros n. apply SNField.fkeep_eq. reflexivity. Qed.

Lemma qok_refl a : qok a a.
Proof.
  repeat split; intros x y E E'; rewrite E in E'; injection E' as E''; subst;
    try reflexivity; apply fsame_refl.
Qed.

(** ** What HF's guarantee gives on the candidate's agreement *)

Theorem qv_qok cx n q q' : req_sim q q' -> QN q -> QN q' -> qok (qv_of cx n q) (qv_of cx n q').
Proof. intros S N N'. rewrite (req_sim_eq _ _ S N N'). apply qok_refl. Qed.

(** A determined target identity is what the candidate's completeness asks
    of the view (F179). *)
Theorem qv_full cx n q : SNTarget.tclass_of cx (fview_of q) = SNTarget.TIdent -> qfull (qv_of cx n q).
Proof.
  intros T. destruct (SNTarget.identt_some cx (fview_of q) T) as (i & Hi).
  split; [cbn; discriminate|].
  split; [exists (tview_of cx (fview_of q)), i; cbn; split; [reflexivity|split; [exact T|exact Hi]]|].
  split; [cbn; discriminate|]. split; [cbn; discriminate|]. split; cbn; discriminate.
Qed.

(** ** The gap, as a witness in the model

    Two field values that differ only in a run of SP: HF's guarantee
    admits the pair, the candidate separates it.  This is a statement
    about the two relations, not about any HF execution. *)

Definition rq (h : bytes) : request := mkRequest (B "GET") (B "/x") (1, 1) [(B "Host", h)] [] [].

Theorem sim_not_qok :
  req_sim (rq (B "a b")) (rq (B "a  b")) /\
  ~ qok (qv_of SNTarget.cxh 0 (rq (B "a b"))) (qv_of SNTarget.cxh 0 (rq (B "a  b"))).
Proof.
  split.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor; [split; [reflexivity|vm_compute; reflexivity]|constructor]|].
    split; [reflexivity|constructor].
  - intros (_ & _ & QF & _). specialize (QF _ _ eq_refl eq_refl).
    specialize (QF (B "host")). vm_compute in QF. discriminate QF.
Qed.

(** Where the difference lands: the two values are two authorities, so the
    target identity itself differs, not only the field value. *)
Theorem sim_not_qt :
  tview_of SNTarget.cxh (fview_of (rq (B "a b"))) <> tview_of SNTarget.cxh (fview_of (rq (B "a  b"))).
Proof. vm_compute. intros E. injection E as E. discriminate E. Qed.
