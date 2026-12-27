(** Whom a request is for, read from the request itself.

    HTTP/2 and HTTP/3 put the target in the pseudo-fields.  [aimed] checks
    a field section against the target the user gave: it is HF's
    projection of that URI ([HFTranslateTarget.projected]), and the origin
    of the request, computed from what is sent and from nothing else, is
    the origin of that URI. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Grammar Spec HFUri HFResource HFOrigin HFH3Fields HFTranslateTarget.
Import ListNotations.

Definition web_ref sch a p := let '(pa,q) := cut x3f p in mkRef (Some sch) (Some a) pa q None.
Definition is_one (vs : list bytes) v := match vs with [w] => bytes_eqb w v | _ => false end.
Lemma is_one_ok vs v : is_one vs v = true -> vs = [v].
Proof. destruct vs as [|w [|]]; try discriminate. cbn. rewrite bytes_eqb_eq. now intros ->. Qed.
Definition aimed m sch a p (fs : list field) :=
  let u := web_ref sch a p in
  http_uri_ok false u && negb (bytes_eqb m s_CONNECT) && is_one (field_values method_name fs) m && is_one (field_values HFH3Fields.scheme_name fs) sch &&
  is_one (field_values path_name fs) (path_for m u) && is_one (field_values authority_name fs) a &&
  match field_values s_host fs with [] => true | _ => false end && match host_port u with Some h => bytes_eqb h a | None => false end.
(** The origin a request names (RFC 9110 §4.3.1): its scheme and its
    authority. *)
Definition request_origin (fs : list field) :=
  match field_values HFH3Fields.scheme_name fs, field_values authority_name fs with
  | [s],[a] => origin_of (mkRef (Some s) (Some a) [] None None) | _,_ => None end.
Definition site sch a := origin_of (mkRef (Some sch) (Some a) [] None None).

Theorem aimed_ok ver m sch a p fs : aimed m sch a p fs = true ->
  projected ver m (web_ref sch a p) fs /\ request_origin fs = site sch a /\ origin_of (web_ref sch a p) = site sch a.
Proof.
  unfold aimed. rewrite !andb_true_iff. intros [[[[[[[U C] M] S] P] A] H] D].
  apply http_uri_ok_iff in U. apply is_one_ok in M, S, P, A.
  destruct (field_values s_host fs) as [|] eqn:N; [|discriminate].
  destruct (host_port _) as [h|] eqn:E; [|discriminate]. apply bytes_eqb_eq in D. subst h.
  split; [constructor|split].
  - exact U.
  - intros ->. discriminate.
  - exact M.
  - exists sch. split; [unfold web_ref; now destruct (cut _ _)|exact S].
  - exact P.
  - exists a. split; [exact E|]. destruct ver; [exact A|]. left. split; [exact A|now left].
  - unfold request_origin. now rewrite S, A.
  - unfold web_ref. now destruct (cut _ _).
Qed.
