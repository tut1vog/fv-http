(** Request control data for HTTP/1.1 <-> HTTP/2 or HTTP/3.
    Ordinary HTTP(S), with the same target on both hops. Classic CONNECT
    has separate control data. No inference from a routing table. *)
From Stdlib Require Import List Arith Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser SenderRules HFUri HFResource
  HFOrigin HFTargetUri HFWebTarget HFH2Fields HFH3Fields.
Import ListNotations.

Inductive version := H2 | H3.
Definition value f fs v := field_values f fs = [v].
Definition path_for m u :=
  if server_wide m u then [x2a] else path_query (u_path u) (u_qry u).

(** RFC 9114 §4.3.1. For HTTP(S), either source may carry the
    authority, and both must agree when present. *)
Definition authority_for ver a fs :=
  match ver with
  | H2 => value authority_name fs a
  | H3 => (value authority_name fs a /\
             (field_values s_host fs = [] \/ value s_host fs a)) \/
          (field_values authority_name fs = [] /\ value s_host fs a)
  end.

(** Only the original HTTP/1.1 target form triggers omission. Classic
    CONNECT uses its own control projection outside [projected]. *)
Definition source_form ver q fs :=
  ver = H3 -> form_of (req_method q) (req_target q) = FAsterisk ->
  field_values authority_name fs = [].

(** The input target is reconstructed *before* translating. In
    particular, Host cannot replace the absolute-form authority. *)
Record projected ver m u fs : Prop := {
  clean_uri : HttpUri false u;
  not_connect : m <> s_CONNECT;
  method_field : value method_name fs m;
  scheme_field : exists s, u_sch u = Some s /\ value HFH3Fields.scheme_name fs s;
  path_field : value path_name fs (path_for m u);
  route_field : exists a, host_port u = Some a /\ authority_for ver a fs
}.

Definition from_one cx q ver fs :=
  exists u, target_of cx q = Some u /\ projected ver (req_method q) u fs /\ source_form ver q fs.

Definition to_one ver m u fs dest q :=
  projected ver m u fs /\ req_method q = m /\ Sends dest true u q.

Theorem selected_host ver m u fs d q a :
  to_one ver m u fs d q -> host_port u = Some a ->
  field_values s_host (req_fields q) = [a].
Proof.
  intros [_ [_ [_ (s & hp & _ & H & _ & V) _]]] A.
  assert (hp = a) by congruence. congruence.
Qed.

Lemma wide_meant m u : server_wide m (meant true m u) = server_wide m u.
Proof.
  unfold meant. cbn [andb]. destruct (server_wide m u) eqn:E; [exact E|].
  unfold server_wide. cbn [u_path u_qry].
  destruct (u_path u); rewrite andb_false_r; reflexivity.
Qed.

Theorem one_roundtrip cx q ver fs u d out next_cx :
  source_form ver q fs -> target_of cx q = Some u -> to_one ver (req_method q) u fs d out ->
  (d = ToOrigin -> forall s, u_sch u = Some s -> scheme_of s = Some (in_scheme next_cx)) ->
  from_one cx q ver fs /\ exists v, target_of next_cx out = Some v /\
    SameTarget (req_method q) u v /\ HttpUri false v.
Proof.
  intros F T [P [M S]] C. split; [exists u; auto|].
  destruct (target_kept _ _ _ _ _ S C) as (v & V & [E W] & H).
  exists v. split; [exact V|]. split; [|exact H].
  unfold Equivalent in E. rewrite M, meant_same in E. rewrite M,wide_meant in W.
  exact (conj E W).
Qed.

Theorem h2_to_h1_authority m u fs d out a :
  to_one H2 m u fs d out -> value authority_name fs a ->
  h2_generate_host false (Some a) (field_values s_host (req_fields out)).
Proof.
  intros T V _ b E. injection E as <-.
  destruct T as [P R]. destruct (route_field _ _ _ _ P) as (hp & H & F).
  change (value authority_name fs hp) in F. unfold value in F,V.
  assert (hp = a) by congruence. subst hp. eapply selected_host; [split; eassumption|exact H].
Qed.

Theorem h3_to_h1_authority m u fs d out a :
  to_one H3 m u fs d out -> value authority_name fs a ->
  h3_to_h1 (Some a) None (field_values s_host (req_fields out)).
Proof.
  intros [P R] V _ b E. injection E as <-.
  destruct (route_field _ _ _ _ P) as (hp & H & F).
  unfold authority_for in F. unfold value in *.
  assert (hp = a) by (intuition congruence).
  subst hp. eapply selected_host; [split; eassumption|exact H].
Qed.

Theorem h3_agreement m u fs a h :
  projected H3 m u fs -> value authority_name fs a -> value s_host fs h -> a = h.
Proof.
  intros P A H. destruct (route_field _ _ _ _ P) as (hp & _ & F).
  unfold authority_for, value in *. intuition congruence.
Qed.

Theorem h3_asterisk cx q fs :
  from_one cx q H3 fs -> form_of (req_method q) (req_target q) = FAsterisk ->
  field_values authority_name fs = [] /\ exists a, value s_host fs a.
Proof.
  intros (u & _ & P & S) F. specialize (S eq_refl F). split; [exact S|].
  destruct (route_field _ _ _ _ P) as (a & _ & [[A _]|[_ H]]).
  - unfold value in A. congruence.
  - exists a. exact H.
Qed.

(** A single canonical request to an origin. Calling this constructor
    presupposes that all other fields have been processed. *)
Definition towards_origin m u a rest body :=
  mkRequest m (path_for m u) (1,1) ((s_host,a)::rest) body [].

Theorem made_origin ver m u fs a rest body :
  projected ver m u fs -> host_port u = Some a ->
  field_values s_host rest = [] ->
  to_one ver m u fs ToOrigin (towards_origin m u a rest body).
Proof.
  intros P A R. split; [exact P|]. split; [reflexivity|]. constructor.
  - exists false. exact (clean_uri _ _ _ _ P).
  - destruct (scheme_field _ _ _ _ P) as (s & S & _).
    exists s,a. split; [exact S|]. split; [exact A|]. split.
    + cbn [towards_origin req_method req_target]. unfold SenderRules.request_target, path_for.
      assert (N : bytes_eqb m s_CONNECT = false).
      { apply not_true_iff_false. rewrite bytes_eqb_eq. exact (not_connect _ _ _ _ P). }
      rewrite N. cbn [andb]. destruct (server_wide m u) eqn:W.
      * unfold server_wide in W. apply andb_true_iff in W as [W _].
        apply andb_true_iff in W as [W _]. rewrite W. reflexivity.
      * rewrite andb_false_r. reflexivity.
    + change (a :: field_values s_host rest = [a]). rewrite R. reflexivity.
  - exact (not_connect _ _ _ _ P).
Qed.

(** A native HTTP/3 OPTIONS * can use :authority. The resulting
    HTTP/1.1 request has to be translated back using Host instead. *)
From Stdlib Require String.
Import String.StringSyntax.
Section AsteriskExample.
Local Definition wide_uri := parse_ref (B "https://a").
Local Definition star_fields n :=
  [(method_name,s_OPTIONS); (HFH3Fields.scheme_name,s_https);
   (path_name,[x2a]); (n,B "a")].
Local Definition star_request := towards_origin s_OPTIONS wide_uri (B "a") [] [].

Example asterisk_directions :
  to_one H3 s_OPTIONS wide_uri (star_fields authority_name) ToOrigin star_request /\
  from_one (mkIn None true None) star_request H3 (star_fields s_host) /\
  ~ from_one (mkIn None true None) star_request H3 (star_fields authority_name).
Proof.
  assert (P : forall n, n = authority_name \/ n = s_host ->
            projected H3 s_OPTIONS wide_uri (star_fields n)).
  { intros n N. constructor.
    - apply http_uri_ok_iff. vm_compute. reflexivity.
    - discriminate.
    - destruct N as [-> | ->]; reflexivity.
    - exists s_https. destruct N as [-> | ->]; split; reflexivity.
    - destruct N as [-> | ->]; reflexivity.
    - exists (B "a"). split; [reflexivity|]. destruct N as [-> | ->].
      + left. split; [reflexivity|left; reflexivity].
      + right. split; reflexivity. }
  split; [apply made_origin; [apply P; auto|reflexivity|reflexivity]|].
  split.
  - exists wide_uri. split; [reflexivity|]. split; [apply P; auto|].
    intros _ _. reflexivity.
  - intros F. destruct (h3_asterisk _ _ _ F eq_refl) as [E _]. discriminate.
Qed.
End AsteriskExample.
