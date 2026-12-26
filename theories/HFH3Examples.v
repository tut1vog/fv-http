(** Executable frame traces and non-vacuity of the HTTP/3 judgments. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget
  HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Definition no_extra : nonweb := fun _ _ _ _ _ => False.
Definition no_hop : bytes -> Prop := fun _ => False.
Definition get := B "GET".
Definition query := [(method_name,get); (scheme_name,s_https);
                     (authority_name,B "a"); (path_name,B "//")].
Definition answer := [(status_name,B "200"); (s_content_length,B "2")].
Definition qstream := [Headers query].
Definition rstream := [Unknown; Headers answer; Data (B "a"); Promise; Data (B "b")].

Lemma query_layout : layout unextended no_hop RequestHead query.
Proof.
  exists query, []. split; [reflexivity|]. split; [|constructor].
  unfold query. repeat (apply Forall_cons; [split; [reflexivity|];
    split; [reflexivity|]; split; [discriminate|]; left;
    cbn [fst allowed_control In]; auto 6 |]). constructor.
Qed.

Lemma query_control : request_control no_extra query get.
Proof.
  split; [reflexivity|]. right. exists s_https, (B "//"), (Some (B "a")), None.
  do 4 (split; [reflexivity|]). split; [discriminate|].
  split; [apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|].
  left. split; [right; reflexivity|].
  split; [left; apply matchb_spec; reflexivity|].
  split; [apply matchb_spec; reflexivity|].
  split; [exact I|]. unfold h3_required. cbn [agreement]. intuition discriminate.
Qed.

Lemma query_valid :
  request_message unextended no_hop no_extra get query [] None.
Proof.
  split; [split; [exact query_layout|exact query_control]|].
  split; [exact I|]. split; [discriminate|]. left. reflexivity.
Qed.

Lemma answer_layout : layout unextended no_hop ResponseHead answer.
Proof.
  exists [(status_name,B "200")], [(s_content_length,B "2")].
  split; [reflexivity|]. split.
  - constructor; [|constructor]. split; [reflexivity|].
    split; [reflexivity|]. split; [discriminate|]. left. reflexivity.
  - constructor; [|constructor]. split; [reflexivity|]. split; [reflexivity|].
    split; [apply matchb_spec; reflexivity|].
    split; [apply matchb_spec; reflexivity|].
    split; [unfold fixed_hop; cbn [In fst]; intuition discriminate|].
    split; [intro X; destruct X|discriminate].
Qed.

Lemma answer_declared :
  declared (field_values s_content_length answer) 2.
Proof.
  split; [discriminate|].
  change (Forall (fun v => decimal v 2) [B "2"]). constructor; [|constructor].
  split; [apply matchb_spec|]; reflexivity.
Qed.

Lemma answer_valid :
  final_message unextended no_hop get answer [B "a"; B "b"] None.
Proof.
  exists 200. split.
  - split; [exact answer_layout|]. exists (B "200").
    split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
    split; [reflexivity|]. lia.
  - split; [lia|]. split; [exact I|]. split; [now intros _|]. right. split; [intros [E _]; discriminate|].
    right. split; [unfold no_content; intuition (discriminate || lia)|].
    right. exact answer_declared.
Qed.

Example paired_exchange :
  exchange unextended no_hop no_extra 0 0 qstream rstream get.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - exists query, [], None. split; [reflexivity|exact query_valid].
  - exists [], answer, [B "a"; B "b"]. left. split; [reflexivity|].
    split; [constructor|exact answer_valid].
Qed.

Example pushed_interim :
  scan (Push get) [Headers [(status_name,B "103")]; Headers answer; Data (B "ab")] =
    Some (Content [[(status_name,B "103")]] answer [B "ab"]).
Proof. reflexivity. Qed.

Example extra_status :
  malformed unextended no_hop no_extra (Reply get)
    [Headers answer; Data (B "ab"); Headers answer].
Proof.
  eapply second_message with (n:=status_name) (v:=B "200");
    [reflexivity|left; reflexivity|reflexivity].
Qed.

Example two_queries :
  malformed unextended no_hop no_extra Request [Headers query; Headers query].
Proof. apply (second_request _ _ _ query [] query get). left. reflexivity. Qed.

Example third_headers :
  scan Request [Headers query; Headers []; Headers []] = None.
Proof. reflexivity. Qed.

Example closed_length_mismatch :
  ~ response_content get 200 answer [B "a"].
Proof.
  intros H. assert (N : ~ no_content get 200) by
    (unfold no_content; intuition (discriminate || lia)).
  pose proof (regular_response_length _ _ _ _ _ N answer_declared H) as E.
  discriminate.
Qed.

Example metadata_not_received :
  response_content s_HEAD 200 answer [] /\ response_content get 304 answer [].
Proof. rewrite head_metadata, not_modified. auto. Qed.

Example disallowed_name :
  ~ layout unextended no_hop RequestHead [(B "Upper",B "a")].
Proof.
  intro L. pose proof (lowercase_required _ _ _ _ _ _ L (or_introl eq_refl)) as X.
  discriminate.
Qed.

Example te_allowed :
  layout unextended no_hop RequestHead [(te_name,B "trailers")].
Proof.
  exists [], [(te_name,B "trailers")]. split; [reflexivity|].
  split; [constructor|]. constructor; [|constructor].
  split; [reflexivity|]. split; [reflexivity|].
  split; [apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|].
  split; [unfold fixed_hop; cbn [In fst]; intuition discriminate|].
  split; [intro X; destruct X|]. intros _. split; [reflexivity|].
  constructor; [reflexivity|constructor].
Qed.
