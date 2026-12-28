(** * SD-II-U-II: the Kettle 24 units on the frozen HCC-X v0.1

    New results here are only those the review of the 24 units needs
    beyond [UHist1] and [UHist1F]: a safe history for the first-request
    units PH-11 (F-048, F-049) and PH-12 (F-050, F-051), with the facts
    kept in a supplementary record beside the observation.  Both proxies
    forward a second request for another host down the same connection,
    and both sides of that connection agree on every message: the
    phenomenon is a per-connection authorization or routing policy, not
    an inconsistency of the communication history.  The frozen candidate
    does not change. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec Response HFUri RCore5 RHop4 RField5 RResp5 XOneView XOne XOneDec XOneH1B XOneH1Ex UHist1 UHist1F.
From FvHttp Require SNTarget XOneH2 XH2 XTwo XRun HFH2Examples HFH2Frames HFH2State HFH2AuditSession.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** A request for host [h]: the target the host names, and the Host
    field that names it. *)
Definition tgt (h : bytes) : tview := tview_of SNTarget.cxh (HFUri.B "GET", HFUri.B "/", [(HFUri.B "Host", h)], []).
Definition qh (h : bytes) : hv := HV (Some QReq) (Some (HFUri.B "GET")) (Some (tgt h)) (Some [(HFUri.B "Host", h)]) (Some []) (Some []) (h1st qa) None None None.

(** The second request, for another host. *)
Definition tv_int : tview := tgt (HFUri.B "internal").
Definition q_int : hv := qh (HFUri.B "internal").

(** The proxy's policy, kept beside the observation: the host each
    request names, whether the whitelist was applied, and the back-end
    connection each request went to. *)
Record policyobs := PL { allowed : list bytes; host1 : bytes; host2 : bytes; checked1 : bool; checked2 : bool; conn1 : nat; conn2 : nat }.

(** PH-11 (F-048, F-049): the whitelist applied to the first request
    only; the second, for a host not allowed, forwarded down the same
    connection.  PH-12 (F-050): the back end chosen by the first
    request's host, every later request of the client connection down the
    same back-end connection.  On the observation: two requests on one
    connection, each taken as written, whose targets are the targets the
    policy record's hosts name (F246: the link between the record and
    the messages is part of the predicate, not of the construction). *)
Definition FirstReq (o : hobs) (s : policyobs) : Prop :=
  In (host1 s) (allowed s) /\ ~ In (host2 s) (allowed s) /\ checked1 s = true /\ checked2 s = false /\ conn1 s = conn2 s /\
  exists y1 y2, nth_error (bw (hq o)) 0 = Some y1 /\ nth_error (bw (hq o)) 1 = Some y2 /\
    h1t (bval y1) = Some (tgt (host1 s)) /\ h1t (bval y2) = Some (tgt (host2 s)) /\ h1t (bval y1) <> h1t (bval y2) /\
    In y1 (br (hq o)) /\ In y2 (br (hq o)).

Definition o_first : hobs := two_obs (qh (HFUri.B "a")) q_int (0, 10) (10, 20).
Definition s_first : policyobs := PL [HFUri.B "a"] (HFUri.B "a") (HFUri.B "internal") true false 0 0.

Theorem w_first : FirstReq o_first s_first /\ HSafe o_first.
Proof.
  split.
  - split; [left; reflexivity|]. split; [intros [E|[]]; discriminate E|]. repeat split.
    exists ((0, 10), Some 0, qh (HFUri.B "a")), ((10, 20), Some 1, q_int). split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split]]]].
    + vm_compute. discriminate.
    + split; [left; reflexivity|right; left; reflexivity].
  - apply hsafe_of_safe.
    + apply (safe_run hok hfull hfinal hfullb hfullb_ok hok_refl); vm_compute; reflexivity.
    + meth.
    + reflexivity.
    + reflexivity.
    + excl.
    + excl.
    + nobound.
    + nobound.
    + nocomp.
Qed.

(** ** F246: PH-26, both host representations on one request

    RFC 9113 §8.3.1: a request with :authority takes its target from it;
    a Host field beside it must name the same authority.  The request
    carries :authority [a] and Host [a]; both sides take the target from
    :authority, the one the client's own request view has without the
    Host field.  Safe on the server record labelled [Ideal] (the
    completion assumption of [XOneH2]). *)
Definition get2 : list field := HFH2Examples.get ++ [(HFUri.B "host", HFUri.B "a")].
Definition dual : list HFH2AuditSession.observation :=
  [HFH2AuditSession.Frame HFH2State.Local 1 (HFH2Frames.Fields (HFH2Frames.Headers true) get2); XH2.h 1; XH2.d 1 (HFUri.B "hi")].
Definition o26 := XOneH2.h2obs XOneH2.aid dual [1] (XOneH2.ideal dual [1]).

Theorem w26 : XRun.lookup (HFUri.B ":authority") get2 = Some (HFUri.B "a") /\ XRun.lookup (HFUri.B "host") get2 = Some (HFUri.B "a") /\
  option_map vt (h2req (XH2.sreq dual 1)) = Some (target_of HFH2Examples.get) /\ XOneH2.X1Safe o26.
Proof.
  split; [reflexivity|split; [reflexivity|split; [vm_compute; reflexivity|]]].
  apply (safe_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); vm_compute; reflexivity.
Qed.

(** ** F248: PH-25, two :path fields on one request

    The two controls the review asked for, with the repeated field kept.
    The client's request view takes the first :path ([target_of]).  A
    server that takes the same one: safe ([w25_same], on [Ideal]).  A
    server record that took the second: a changed request, a violation
    ([v25_diff]).  F-037 says only that implementations differ in which
    :path they take; which side took which is not in the sources, so
    PH-25 stays undecided.  The input is not compliant (RFC 9113 §8.3.1:
    exactly one :path); the verdicts are about the communication, not
    about compliance. *)
Definition get_pp : list field := HFH2Examples.get ++ [(HFUri.B ":path", HFUri.B "/admin")].
Definition pp : list HFH2AuditSession.observation :=
  [HFH2AuditSession.Frame HFH2State.Local 1 (HFH2Frames.Fields (HFH2Frames.Headers true) get_pp); XH2.h 1; XH2.d 1 (HFUri.B "hi")].
Definition second_t : option tview :=
  target_of [(HFUri.B ":method", HFUri.B "GET"); (HFUri.B ":scheme", HFUri.B "https"); (HFUri.B ":authority", HFUri.B "a"); (HFUri.B ":path", HFUri.B "/admin")].
Definition repath (x : @rrec view1) : @rrec view1 :=
  Rd (rp x) (rk x) (rs x) (V1 (vrole (rv x)) (vm (rv x)) second_t (vf (rv x)) (vc (rv x)) (vtr (rv x))).
Definition srv_second : XOneH2.srv :=
  XOneH2.Srv (map repath (delivered (XOneH2.creq pp [1]))) (XOneH2.rw pp [1]) (XOneH2.ccq pp [1]) (XOneH2.ccr pp [1]) true true External.

Theorem w25_same : XOneH2.X1Safe (XOneH2.h2obs XOneH2.aid pp [1] (XOneH2.ideal pp [1])).
Proof. apply (safe_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); vm_compute; reflexivity. Qed.

Theorem v25_diff : XOneH2.X1Viol (XOneH2.h2obs XOneH2.aid pp [1] srv_second).
Proof.
  split; [apply wfb_ok; vm_compute; reflexivity|]. left. right. left.
  set (y := nth 0 (XOneH2.creq pp [1]) (Wr (0, 0) None (V1 QReq None None None None None))).
  exists (repath (Rd 0 (wk y) (Some (wi y)) (wv y))), y.
  split; [vm_compute; auto|split; [vm_compute; auto|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]]]].
  intros (_ & _ & T & _). vm_compute in T. specialize (T _ _ eq_refl eq_refl _ _ eq_refl eq_refl). discriminate T.
Qed.

(** ** F248: PH-28, a field name with a colon, downgraded

    [XTwo.fwd1] compares the end-to-end fields ([RField5.fkept]) and
    leaves out the names a proxy remakes, Host among them
    ([HFProxy.remade_req]).  A Host value changed and nothing else is a
    permitted remaking, not a conversion conflict ([host_remade]).  The
    mechanism of F-041 is another change: an HTTP/2 field whose name
    contains a colon is written on HTTP/1.1 as a Host line, so an
    end-to-end field of the sender's view is gone; neither [fwd1] nor
    [fwd1x] holds ([name_split]), the core of [XTwo.ConvQ] for that pair.
    The sources do not confirm one such downgrade (F-042: it rarely gives
    a full desync), so PH-28 stays undecided; a proxy that refuses the
    field leaves nothing to compare. *)
Definition v28 (fs : list field) : view1 := V1 QReq (Some (HFUri.B "GET")) (target_of HFH2Examples.get) (Some fs) (Some []) (Some []).
Definition f28a : list field := [(HFUri.B "host: evil", HFUri.B "443")].
Definition f28b : list field := [(HFUri.B "host", HFUri.B "evil: 443")].

Lemma fwd1_fields a b : vrole a = vrole b -> vm a = vm b -> vt a = vt b -> vc a = vc b -> vtr a = vtr b ->
  (forall f g, vf a = Some f -> vf b = Some g -> RField5.fkept (RField5.opts_of f) f g) -> XTwo.fwd1 a b.
Proof.
  intros R M T C Tr F. split; [exact R|split; [intros x y E G; congruence|split; [|split; [exact F|split; [intros x y E G; congruence|]]]]].
  - intros t t' E G. rewrite T in E. rewrite E in G. injection G as <-. apply SFinal.tok_u_of_eq. reflexivity.
  - intros x y E G. rewrite Tr in E. rewrite E in G. injection G as <-. right. apply XTwo.fkept_refl.
Qed.

Theorem host_remade : XTwo.fwd1 (v28 [(HFUri.B "host", HFUri.B "a")]) (v28 [(HFUri.B "host", HFUri.B "b")]).
Proof.
  apply fwd1_fields; try reflexivity. intros f g E G. injection E as <-. injection G as <-.
  apply XTwo.fkept_remade; repeat constructor.
Qed.

Theorem name_split : ~ XTwo.fwd1 (v28 f28a) (v28 f28b) /\ ~ XTwo.fwd1x (v28 f28a) (v28 f28b).
Proof.
  split; intros (_ & _ & _ & F & _); specialize (F _ _ eq_refl eq_refl (HFUri.B "host: evil") eq_refl); vm_compute in F; discriminate F.
Qed.

(** ** F244: PH-32, the Akamai case of Kettle 2022 (F-271 to F-273)

    Three kinds of fact, kept apart.  What the client sent (F-271): one
    connection, a POST with Content-Length 30 whose 30 bytes of content
    are a request line and an unfinished field line, then a second
    request.  What the server sent (F-272): a 301 redirect, then a 200
    whose content is that of /robots.txt.  How the source reads it (F-070,
    F-273): the redirect ignored the Content-Length and left the content on
    the connection, and the 200 answers the request formed from that
    content, the source marking both in one colour.  The reading fact the
    review asked for: the server's second take begins where the first
    message's content begins, strictly inside the first message. *)
Definition Facts32 (o : hobs) : Prop :=
  bwc (hq o) = true /\ exists y x h, In y (bw (hq o)) /\ In x (br (hq o)) /\
    fst (bsp y) < h /\ snd (bsp y) = h + 30 /\ fst (bsp x) = h.

Theorem facts32_viol o : HWF o -> Facts32 o -> HViol o.
Proof.
  intros W (C & y & x & h & Y & X & L & E & S). apply (starts_inside_x o W). split; [exact C|].
  exists y. split; [exact Y|]. left. exists x. split; [exact X|lia].
Qed.

Corollary facts32_unsafe o : Facts32 o -> ~ HSafe o.
Proof. intros F. apply viol_not_safe. intros W. exact (facts32_viol o W F). Qed.

(** Not vacuous: the client's two messages [0, 60) and [60, 90) (head 30
    bytes, content 30), the server's takes [0, 30) and [30, 90). *)
Definition o32 : hobs :=
  HObs (BDir [((0, 60), Some 0, qa); ((60, 90), Some 1, qa)] [((0, 30), Some 0, qa); ((30, 90), Some 1, qa)] None true true)
       (hr (two_obs qa qa (0, 1) (1, 2))) [] fin2 fin2 fin2 fin2 External External false.

Theorem w32 : HWF o32 /\ Facts32 o32 /\ HViol o32.
Proof.
  assert (W : HWF o32) by (split; [apply wfb_ok; vm_compute; reflexivity|split; excl]).
  assert (F : Facts32 o32).
  { split; [reflexivity|]. exists ((0, 60), Some 0, qa), ((30, 90), Some 1, qa), 30.
    split; [left; reflexivity|split; [right; left; reflexivity|cbn; lia]]. }
  split; [exact W|split; [exact F|exact (facts32_viol o32 W F)]].
Qed.
