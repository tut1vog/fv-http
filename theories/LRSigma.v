(** * LR-IV-A, applied: the members of TD-Σ v0.1

    The candidate of [TSCand] has twelve members, each with its own
    profiles [P i], systems and safety [SD i].  This module looks at it
    with the tools of [LRExpl]; it changes nothing in [TSCand], and the
    model witnesses it uses are those of the repository.

    - Reuse.  [brw_refuted], [time_refuted], [h2_refuted]: an existing
      model witness lies inside the member's own profile space and
      refutes its SD.  Each sits next to the member's safety theorem, at
      a profile that differs in one parameter ([brw_pair], [time_pair],
      [h2_pair], [dev_pair]).
    - Necessary distinctions.  [forgets_loses]: an abstraction of a
      member's profiles that identifies two such profiles does not keep
      the verdict.  So the distinctions made by the back end's method list
      of MBRW, the server timing of MTIME, the body framing of MH2 and the
      deviation of MDEV cannot be forgotten entirely.  Whether the common
      core keeps the parameter, a property derived from it, or leaves it to
      a local part is not decided here.
    - Abstractions that keep the verdict.  [mpair_is_mdev]: MPAIR is MDEV at
      the RFC deviation, with the same SD: the profiles embed and the safety
      predicate is kept.  Nothing here is said of the evaluation interface.  [sd_outside]: MSD has profiles that come
      from no legal execution, so merging along the T1 observation does not
      cover every MSD profile.
    - Verdicts that do not say much.  [constant_members]: SD is true on
      every profile of MRFC, MPS and MRESP, so any abstraction keeps their
      verdicts while their propositions differ.

    No axiom. *)
From Stdlib Require Import List Arith.
From FvHttp Require Import Bytes Spec.
From FvHttp Require ReqFwd Refine BodyDev Pair Browser ExpectTiming H2Msg H2Trans Downgrade DowngradeAgree
  JDDomain JCLocal ProfileEquiv TSProto TSCand LRHet.
Import ListNotations.

(** ** Reuse: witnesses inside the members *)

(** MBRW: a back end that skips the content of a POST, and the page of
    [Browser.csd_smuggles] (no-cors POST to /x). *)
Theorem brw_refuted : ~ TSCand.SD TSCand.MBRW (TSCand.sys TSCand.MBRW ([Browser.m_POST], strict, Browser.host_a, Browser.ua0)).
Proof.
  intros H. assert (A : TSCand.brw_allowed Browser.f_att) by (split; [exact Browser.f_att_allowed|discriminate]).
  destruct (H 3 [Browser.f_att] (Forall_cons _ A (Forall_nil _))) as (k & Hk & E).
  apply (f_equal (@length _)) in E. rewrite length_firstn in E. revert E. vm_compute. intros E. destruct k as [|[|k]]; discriminate E.
Qed.
Theorem brw_pair : TSCand.SD TSCand.MBRW (TSCand.sys TSCand.MBRW ([], strict, Browser.host_a, Browser.ua0)) /\
  ~ TSCand.SD TSCand.MBRW (TSCand.sys TSCand.MBRW ([Browser.m_POST], strict, Browser.host_a, Browser.ua0)).
Proof. split; [apply TSCand.brw_safe; [reflexivity|split; vm_compute; reflexivity]|exact brw_refuted]. Qed.

(** MTIME: a server that answers early and skips the content
    ([ExpectTiming.expect_skip_smuggles]). *)
Theorem time_refuted : ~ TSCand.SD TSCand.MTIME (TSCand.sys TSCand.MTIME (strict, fun _ => ExpectTiming.SFinalSkip)).
Proof.
  intros H. destruct ExpectTiming.w_ok as (_ & _ & Ok & _).
  destruct (H 0 3 [(ExpectTiming.w_post (ReqFwd.qw_bytes ExpectTiming.w_evil), ExpectTiming.CSend)]) as (k & Hk & E).
  { constructor; [split; [exact Ok|exact Logic.I]|constructor]. }
  apply (f_equal (@length _)) in E. rewrite length_map, length_firstn in E. revert E. vm_compute. intros E. destruct k as [|[|k]]; discriminate E.
Qed.
Theorem time_pair : TSCand.SD TSCand.MTIME (TSCand.sys TSCand.MTIME (strict, fun _ => ExpectTiming.SFinalRead)) /\
  ~ TSCand.SD TSCand.MTIME (TSCand.sys TSCand.MTIME (strict, fun _ => ExpectTiming.SFinalSkip)).
Proof. split; [apply TSCand.time_safe; discriminate|exact time_refuted]. Qed.

(** MH2: a translation that copies the content-length it received
    ([H2Trans.ex_cl_verbatim_smuggles]).  The message is the POST with no
    content-length and a request as its content. *)
Definition h2_msg : H2Msg.h2req :=
  match H2Msg.accept H2Msg.p_loose H2Trans.fl_post_nocl [H2Trans.evil_request] [] with
  | Some q => q
  | None => H2Msg.mkH2Req [] [] None [] [] [] []
  end.
Theorem h2_refuted : ~ TSCand.SD TSCand.MH2 (TSCand.sys TSCand.MH2 (H2Trans.t_verbatim, lenient)).
Proof.
  intros H. destruct (H h2_msg [] ltac:(vm_compute; reflexivity)) as (r & c & E & _).
  revert E. vm_compute. intros E. discriminate E.
Qed.
Theorem h2_pair : TSCand.SD TSCand.MH2 (TSCand.sys TSCand.MH2 (H2Trans.t_base, lenient)) /\
  ~ TSCand.SD TSCand.MH2 (TSCand.sys TSCand.MH2 (H2Trans.t_verbatim, lenient)).
Proof. split; [apply TSCand.h2_safe; reflexivity|exact h2_refuted]. Qed.

(** MDEV: the RFC deviation is the RFC back end. *)
Lemma xspec_rfc q x : BodyDev.be_xspec BodyDev.rfc_bdev q x = ReqFwd.be_spec q x.
Proof. unfold BodyDev.be_xspec, ReqFwd.be_spec. destruct (Exec.spec q x); reflexivity. Qed.
Theorem mpair_is_mdev F q : TSCand.SD TSCand.MPAIR (TSCand.sys TSCand.MPAIR (F, q)) <-> TSCand.SD TSCand.MDEV (TSCand.sys TSCand.MDEV (F, BodyDev.rfc_bdev, q)).
Proof.
  cbn [TSCand.SD TSCand.sys TSCand.SD_pair fst snd].
  split; apply ProfileEquiv.pointwise_nosmuggle; intros x; [symmetry|]; apply xspec_rfc.
Qed.
Theorem dev_pair : TSCand.SD TSCand.MDEV (TSCand.sys TSCand.MDEV (Pair.ngx_front, BodyDev.rfc_bdev, strict)) /\
  ~ TSCand.SD TSCand.MDEV (TSCand.sys TSCand.MDEV (Pair.ngx_front, BodyDev.cl0_all, strict)).
Proof.
  split; [|exact TSCand.dev_refuted]. apply mpair_is_mdev. intros fuel ws H.
  apply (TSCand.rfc_backend_safe strict). exact (Forall_impl _ Pair.ngx_front_ok H).
Qed.

(** ** Necessary distinctions *)

(** An abstraction [f] of a member's profiles keeps the verdict when SD is
    a function of [f]. *)
Definition KeepsSD (i : TSCand.mem) {B : Type} (f : TSCand.P i -> B) : Prop :=
  exists g : B -> Prop, forall p, TSCand.SD i (TSCand.sys i p) <-> g (f p).
Theorem forgets_loses i {B : Type} (f : TSCand.P i -> B) p p' :
  f p = f p' -> TSCand.SD i (TSCand.sys i p) -> ~ TSCand.SD i (TSCand.sys i p') -> ~ KeepsSD i f.
Proof. intros E S N (g & G). apply N, G. rewrite <- E. apply G, S. Qed.

(** Forgetting the method list of the back end in MBRW, the server
    timing in MTIME, or the deviation in MDEV loses the verdict.  For MH2
    the two profiles differ in the body framing alone. *)
Theorem brw_ms_needed {B : Type} (f : TSCand.P TSCand.MBRW -> B) :
  (forall ms ms' q h u, f (ms, q, h, u) = f (ms', q, h, u)) -> ~ KeepsSD TSCand.MBRW f.
Proof. intros F. exact (forgets_loses _ f _ _ (F _ _ _ _ _) (proj1 brw_pair) (proj2 brw_pair)). Qed.
Theorem time_sa_needed {B : Type} (f : TSCand.P TSCand.MTIME -> B) :
  (forall q sa sa', f (q, sa) = f (q, sa')) -> ~ KeepsSD TSCand.MTIME f.
Proof. intros F. exact (forgets_loses _ f _ _ (F _ _ _) (proj1 time_pair) (proj2 time_pair)). Qed.
Theorem dev_d_needed {B : Type} (f : TSCand.P TSCand.MDEV -> B) :
  (forall F d d' q, f (F, d, q) = f (F, d', q)) -> ~ KeepsSD TSCand.MDEV f.
Proof. intros F. exact (forgets_loses _ f _ _ (F _ _ _ _) (proj1 dev_pair) (proj2 dev_pair)). Qed.
Theorem h2_body_needed :
  H2Trans.t_verbatim = H2Trans.mkTProfile (H2Trans.tp_target H2Trans.t_base) (H2Trans.tp_path H2Trans.t_base) (H2Trans.tp_trailers H2Trans.t_base)
    Downgrade.BfClVerbatim (H2Trans.tp_conn H2Trans.t_base) (H2Trans.tp_te H2Trans.t_base) /\
  forall {B : Type} (f : TSCand.P TSCand.MH2 -> B), f (H2Trans.t_base, lenient) = f (H2Trans.t_verbatim, lenient) -> ~ KeepsSD TSCand.MH2 f.
Proof. split; [reflexivity|]. intros B f E. exact (forgets_loses _ f _ _ E (proj1 h2_pair) (proj2 h2_pair)). Qed.

(** ** Abstractions *)

(** MSD has profiles that no legal execution gives, so MT1 does not keep
    every MSD explanation. *)
Theorem sd_outside : exists o : TSCand.P TSCand.MSD, forall e : TSCand.P TSCand.MT1, JCLocal.t1_obs (TSProto.ex e) <> o.
Proof.
  exists ([(0, 0)], []). intros [e Le] E. cbn [TSProto.ex proj1_sig] in E. unfold JCLocal.t1_obs in E. injection E as Ew _.
  pose proof (proj1 Le) as W. rewrite Ew in W. cbn in W. destruct W as (_ & L & _). inversion L.
Qed.

(** ** Verdicts that are always true *)
Theorem constant_members :
  (forall p, TSCand.SD TSCand.MRFC (TSCand.sys TSCand.MRFC p)) /\ (forall p, TSCand.SD TSCand.MPS (TSCand.sys TSCand.MPS p)) /\
  (forall p, TSCand.SD TSCand.MRESP (TSCand.sys TSCand.MRESP p)) /\
  forall i B (f : TSCand.P i -> B), i = TSCand.MRFC \/ i = TSCand.MPS \/ i = TSCand.MRESP -> KeepsSD i f.
Proof.
  split; [exact TSCand.rfc_safe|]. split; [exact TSCand.ps_safe|]. split; [exact TSCand.resp_safe|].
  intros i B f [->|[->| ->]]; exists (fun _ => True); intros p; (split; [intros _; exact Logic.I|intros _]);
    [exact (TSCand.rfc_safe p)|exact (TSCand.ps_safe p)|exact (TSCand.resp_safe p)].
Qed.
