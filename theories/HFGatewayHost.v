(** RFC 9110 §§3.7,7.2,7.6.1 and RFC 9112 §§3.2,3.3.
    A fixed reverse gateway route. The inbound authority is checked
    before cleanup. The next request uses the configured origin even
    when it happens to have the same name as the incoming authority.
    This is not a license for a forward proxy to change destinations. *)
From Stdlib Require Import String List Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec Response Proxy Conditional
  ClientReq HFContext HFClient HFProxy HFRole HFRoles HFUri HFTargetUri.
Import ListNotations.
Local Open Scope string_scope.

Record route := Route {
  accepts : uref -> Prop;
  origin : bytes
}.

Definition routed lv px c cx r q out :=
  form_of (req_method q) (req_target q) = FOrigin /\
  host_ok (snd (req_version q)) (req_fields q) = true /\
  (exists u, target_of cx q = Some u /\ accepts r u) /\
  GwReq lv px c q out /\
  req_method out = req_method q /\ req_target out = req_target q /\
  field_values s_host (req_fields out) = [origin r].

Theorem pinned lv px c cx r q out q' out' :
  routed lv px c cx r q out -> routed lv px c cx r q' out' ->
  field_values s_host (req_fields out) = field_values s_host (req_fields out').
Proof. intros (_&_&_&_&_&_&E) (_&_&_&_&_&_&F). congruence. Qed.

Theorem checked_before_cleanup lv px c cx r q out :
  routed lv px c cx r q out ->
  forall u, target_of cx q = Some u -> accepts r u.
Proof. intros (_&_&(a&E&A)&_) u U. congruence. Qed.

Theorem removed lv px c cx r q out :
  HostNamed q -> routed lv px c cx r q out ->
  ~Kept (req_fields q) (req_fields out) s_host /\
  ~FwdReq lv px q out.
Proof.
  intros H (_&_&_&_&_&_&F). split.
  - intros [_ N]. exact (N (proj2 H)).
  - intros R. pose proof (proj1 (host_gone_invalid _ _ _ _ R H)). congruence.
Qed.

Definition incoming h := mkRequest s_GET (B "/") (1,1)
  [(s_host,h);(s_connection,s_host)] [] [].
Definition outgoing := mkRequest s_GET (B "/") (1,1)
  [(s_host,B "b");(s_via_n,B "1.1 p")] [] [].
Definition fixed := Route (fun u => u_auth u = Some (B "a") \/ u_auth u = Some (B "b")) (B "b").
Definition secure := mkIn None true None.
Definition agent := mkClient true (fun _ _ => false) (fun _ => false).

Lemma outbound : ClientReq Should agent outgoing.
Proof.
  split; [vm_compute; reflexivity|]. split; [intros _ _ X; destruct (X eq_refl)|].
  split; [discriminate|]. split; [discriminate|]. left. reflexivity.
Qed.

Lemma relay h : GwReq Should (ex_px false) agent (incoming h) outgoing.
Proof.
  split; [|exact outbound]. constructor.
  - intros E. discriminate.
  - reflexivity.
  - split; [intros o H; inversion H|]. split.
    + intros n H N. change (In n [s_host]) in H. destruct H as [<-|[]].
      exfalso. apply N. right. now left.
    + intros n H. destruct H as [<-|[<-|[<-|[<-|[<-|[]]]]]]; left; reflexivity.
  - split; [intros; reflexivity|intros n E; discriminate].
  - exists []. split.
    + change (ViaEdit Should (px_org (ex_px false)) [] []). constructor.
    + exists (B "1.1 p"). split; [reflexivity|]. exists None.
      apply (own_member (1,1) (ex_px false)); reflexivity.
Qed.

Example two_hosts :
  forall h, h = B "a" \/ h = B "b" ->
  HostNamed (incoming h) /\ routed Should (ex_px false) agent secure fixed (incoming h) outgoing.
Proof.
  intros h H. split; [split; [reflexivity|now left]|].
  split; [reflexivity|]. split; [destruct H as [-> | ->]; reflexivity|].
  split.
  - destruct H as [-> | ->]; eexists; split; [reflexivity|left; reflexivity|reflexivity|right; reflexivity].
  - split; [apply relay|]. repeat split.
Qed.

From FvHttp Require HFFieldPolicyRoute.
Theorem cleanup lv px c cx r q out :
  HostNamed q -> routed lv px c cx r q out ->
  exists headers trailers,
    HFFieldPolicyRoute.Removed (req_fields q) (req_trailers q) headers trailers /\
    field_values s_host headers = [] /\ field_values s_host trailers = [] /\
    field_values s_host (req_fields out) = [origin r].
Proof.
  intros [_ N] (_&_&_&_&_&_&F).
  pose proof (HFFieldPolicyRoute.both_sections (req_fields q) (req_trailers q)
    _ _ s_host (conj eq_refl eq_refl) (or_intror N)) as [H T].
  eexists. eexists. split; [split; reflexivity|]. auto.
Qed.
