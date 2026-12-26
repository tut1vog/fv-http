(** RFC 9113 §8.3.1. The recipient may have only Host. The H2
    transmitter's projection must still generate :authority. Resolve
    only the target view, never insert the virtual field in the
    original decoded list or its compression history. Apply the
    recipient's comparison policy separately when both are present. *)
From Stdlib Require Import List Bool.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser SenderRules HFUri HFResource
  HFOrigin HFTargetUri HFGiven HFWebTarget HFH2Fields HFH2Frames HFH2Message
  HFH2Examples HFH3Fields HFTranslateTarget HFTranslateEx.
Import ListNotations String.StringSyntax.

Definition view fs :=
  match field_values authority_name fs, field_values s_host fs with
  | [], [h] => (authority_name,h)::fs
  | _, _ => fs end.

Definition incoming c m u fs :=
  HFH2Fields.valid c (HFH2Fields.Request m) fs /\
  projected H2 m u (view fs).
Definition deliver c m u fs d q :=
  incoming c m u fs /\ to_one H2 m u (view fs) d q.

Theorem explicit_first fs a :
  value authority_name fs a -> view fs = fs.
Proof. intros V. unfold view. rewrite V. reflexivity. Qed.

Theorem host_only fs h :
  field_values authority_name fs = [] -> value s_host fs h ->
  value authority_name (view fs) h /\ value s_host (view fs) h.
Proof.
  unfold value,view. intros A H. rewrite A,H.
  change (h::field_values authority_name fs = [h] /\ field_values s_host fs = [h]).
  now rewrite A.
Qed.

Theorem selected c m u fs d q a :
  deliver c m u fs d q -> value authority_name (view fs) a ->
  field_values s_host (req_fields q) = [a].
Proof.
  intros [_ T] A. exact (h2_to_h1_authority _ _ _ _ _ _ T A eq_refl a eq_refl).
Qed.
Theorem fallback c m u fs d q h :
  deliver c m u fs d q -> field_values authority_name fs = [] -> value s_host fs h ->
  field_values s_host (req_fields q) = [h].
Proof. intros D A H. exact (selected _ _ _ _ _ _ _ D (proj1 (host_only _ _ A H))). Qed.

Theorem make c m u fs a rest body :
  incoming c m u fs -> host_port u = Some a -> field_values s_host rest = [] ->
  deliver c m u fs ToOrigin (towards_origin m u a rest body).
Proof. intros I E H. split; [exact I|apply made_origin; [exact (proj2 I)|exact E|exact H]]. Qed.

Definition ps := [(B ":method",B "GET");(B ":scheme",B "https");(B ":path",B "/")].
Definition host_get := ps ++ [(s_host,B "a")].
Lemma accepted : HFH2Fields.valid base (HFH2Fields.Request (B "GET")) host_get.
Proof.
  valid_section ps [(s_host,B "a")]. split; [reflexivity|]. left.
  split; [discriminate|]. split; [apply matchb_spec; reflexivity|].
  exists (B "https"),(B "/"). split; [reflexivity|]. split; [reflexivity|].
  split; [apply matchb_spec; reflexivity|].
  left. split; [right; reflexivity|]. split; [left; apply matchb_spec; reflexivity|].
  constructor.
Qed.

Example inbound_only :
  ~ projected H2 (B "GET") target host_get /\
  deliver base (B "GET") target host_get ToOrigin direct.
Proof.
  split.
  - intros P. destruct (route_field _ _ _ _ P) as (a&_&A). discriminate.
  - apply make; [split; [apply accepted|]|reflexivity|reflexivity].
    constructor; [exact (clean_uri _ _ _ _ projection)|discriminate|reflexivity| |reflexivity|].
    + exists s_https. split; reflexivity.
    + exists (B "a"). split; reflexivity.
Qed.

From FvHttp Require HFH2MessageCompletion.
Module M := HFH2MessageCompletion.
Definition forward c m u fs d q why :=
  deliver c m u fs d q /\ ser_ok q = true /\
  exists sc s a h,
    u_sch u = Some s /\ scheme_of s = Some sc /\
    optional_value (field_values authority_name fs) a /\
    optional_value (field_values s_host fs) h /\
    M.compare_host false sc (fun x => x) a h False why.

Theorem wire c m u fs d q why tail :
  forward c m u fs d q why ->
  Req strict (ser q ++ tail) q tail (negb (persistent 1 (req_fields q))).
Proof. intros [_ [K _]]. now apply ser_roundtrip. Qed.

Theorem conflict c m u fs d q why a h :
  forward c m u fs d q why ->
  value authority_name fs a -> value s_host fs h ->
  (forall sc s, u_sch u = Some s -> scheme_of s = Some sc ->
    ~ SameOrigin (M.uri_of sc a) (M.uri_of sc h)) ->
  why /\ field_values s_host (req_fields q) = [a].
Proof.
  intros [D [_ (sc&s&oa&oh&S&K&A&H&C)]] V W N. split.
  - unfold optional_value in A,H. unfold value in V,W. rewrite V in A. rewrite W in H.
    destruct oa as [x|], oh as [y|]; try discriminate.
    injection A as <-. injection H as <-.
    pose proof (proj1 (M.non_origin _ _ _ _ _ _) C (N sc s S K)). tauto.
  - eapply selected; [exact D|]. now rewrite (explicit_first _ _ V).
Qed.

Example forwarded : forward base (B "GET") target host_get ToOrigin direct False.
Proof.
  split; [exact (proj2 inbound_only)|]. split; [vm_compute; reflexivity|].
  exists Https,s_https,None,(Some (B "a")). repeat split; try reflexivity.
  intros N. exfalso. apply N. exact I.
Qed.

(** Successful forwarding after both original authority sources have
    passed HTTP(S) syntax checks. Run these checks before comparison. *)
Definition checked_forward c m u fs d q why :=
  (forall n, n = authority_name \/ n = s_host ->
    Forall (matches web_authority) (field_values n fs)) /\
  forward c m u fs d q why.

Theorem invalid_host c m u fs d q why h :
  In h (field_values s_host fs) -> ~ matches web_authority h ->
  ~ checked_forward c m u fs d q why.
Proof.
  intros I N [V _]. specialize (V s_host (or_intror eq_refl)).
  rewrite Forall_forall in V. exact (N (V h I)).
Qed.
Example reject_userinfo c m u fs d q why :
  value s_host fs (B "user@a") -> ~checked_forward c m u fs d q why.
Proof.
  intros E. apply (invalid_host _ _ _ _ _ _ _ (B "user@a")).
  - rewrite E. now left.
  - intros H. apply matchb_spec in H. vm_compute in H. discriminate.
Qed.
Example checked_example : checked_forward base (B "GET") target host_get ToOrigin direct False.
Proof.
  split; [|exact forwarded]. intros n [-> | ->].
  - change (Forall (matches web_authority) (@nil bytes)). constructor.
  - change (Forall (matches web_authority) [B "a"]). constructor; [apply matchb_spec; reflexivity|constructor].
Qed.
