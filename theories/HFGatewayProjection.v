(** Control data only. A gateway uses a configured spelling of the
    same origin. Distinct targets require a separate routing policy.
    Header cleanup and decoded section validity are separate checks. *)
From Stdlib Require Import List Bool.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser SenderRules
  HFUri HFResource HFOrigin HFTargetUri HFWebTarget HFH2Fields HFH2Examples
  HFH3Fields HFTranslateTarget HFTranslateEx.
From FvHttp Require HFGatewayHost.
Import ListNotations String.StringSyntax.

Definition replace_authority u a :=
  mkRef (u_sch u) (Some a) (u_path u) (u_qry u) (u_frag u).
Definition gateway cx (q : request) (configured : bytes) ver fs :=
  exists u, target_of cx q = Some u /\ HttpUri false u /\
    SameOrigin u (replace_authority u configured) /\
    projected ver (req_method q) (replace_authority u configured) fs /\
    source_form ver q fs /\ value authority_name fs configured.

Theorem target_preserved cx q a ver fs u :
  gateway cx q a ver fs -> target_of cx q = Some u ->
  SameTarget (req_method q) u (replace_authority u a) /\
  value path_name fs (path_for (req_method q) u).
Proof.
  intros (v&T&_&(o&O&E)&P&_) U. rewrite U in T. injection T as <-.
  split; [split|].
  - unfold Equivalent,ident_of. rewrite O,E. eexists; split; reflexivity.
  - reflexivity.
  - exact (path_field _ _ _ _ P).
Qed.
Theorem fixed cx q q' a ver ver' fs gs :
  gateway cx q a ver fs -> gateway cx q' a ver' gs ->
  field_values authority_name fs = field_values authority_name gs.
Proof. intros (?&_&_&_&_&_&H) (?&_&_&_&_&_&G). unfold value in *. congruence. Qed.

Theorem no_method_form cx q a fs :
  form_of (req_method q) (req_target q) = FAsterisk ->
  ~ gateway cx q a H3 fs.
Proof. intros F (u&_&_&_&_&S&V). specialize (S eq_refl F). unfold value in V. congruence. Qed.

Definition inbound_get := HFGatewayHost.incoming (B "A:443").
Example variant ver :
  gateway tls inbound_get (B "a") ver HFH2Examples.get /\
  ~ from_one tls inbound_get ver HFH2Examples.get.
Proof.
  split.
  - exists (parse_ref (B "https://A:443/")). split; [reflexivity|].
    split; [apply http_uri_ok_iff; vm_compute; reflexivity|].
    split; [eexists; split; reflexivity|].
    split.
    + destruct ver; [exact projection|].
      constructor; [exact (clean_uri _ _ _ _ projection)|discriminate|reflexivity| |reflexivity|].
      * exists s_https. split; reflexivity.
      * exists (B "a"). split; [reflexivity|]. left. split; [reflexivity|now left].
    + split; [intros _ F; discriminate|reflexivity].
  - intros (u&T&P&_). destruct (route_field _ _ _ _ P) as (hp&H&F).
    change (Some (parse_ref (B "https://A:443/")) = Some u) in T. injection T as <-.
    change (Some (B "A:443") = Some hp) in H. injection H as <-.
    destruct ver; cbn [authority_for] in F; [discriminate|].
    destruct F as [[E _]|[E _]]; discriminate.
Qed.
