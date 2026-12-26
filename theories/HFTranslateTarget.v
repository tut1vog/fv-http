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

Definition authority_for ver m u a fs :=
  match ver with
  | H2 => value authority_name fs a
  | H3 => if server_wide m u
          then field_values authority_name fs = [] /\ value s_host fs a
          else value authority_name fs a \/
            (field_values authority_name fs = [] /\ value s_host fs a)
  end.

(** The input target is reconstructed *before* translating. In
    particular, Host cannot replace the absolute-form authority. *)
Record projected ver m u fs : Prop := {
  clean_uri : HttpUri false u;
  not_connect : m <> s_CONNECT;
  method_field : value method_name fs m;
  scheme_field : exists s, u_sch u = Some s /\ value HFH3Fields.scheme_name fs s;
  path_field : value path_name fs (path_for m u);
  route_field : exists a, host_port u = Some a /\ authority_for ver m u a fs
}.

Definition from_one cx q ver fs :=
  exists u, target_of cx q = Some u /\ projected ver (req_method q) u fs.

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
  target_of cx q = Some u -> to_one ver (req_method q) u fs d out ->
  (d = ToOrigin -> forall s, u_sch u = Some s -> scheme_of s = Some (in_scheme next_cx)) ->
  from_one cx q ver fs /\ exists v, target_of next_cx out = Some v /\
    SameTarget (req_method q) u v /\ HttpUri false v.
Proof.
  intros T [P [M S]] C. split; [exists u; auto|].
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
  assert (hp = a) by (destruct (server_wide m u); intuition congruence).
  subst hp. eapply selected_host; [split; eassumption|exact H].
Qed.

Theorem h3_asterisk m u fs :
  projected H3 m u fs -> server_wide m u = true ->
  field_values authority_name fs = [] /\ value path_name fs [x2a] /\
    exists a, host_port u = Some a /\ value s_host fs a.
Proof.
  intros P W. destruct (route_field _ _ _ _ P) as (a & H & F).
  pose proof (path_field _ _ _ _ P) as R.
  unfold authority_for in F. unfold path_for in R. rewrite W in F,R.
  destruct F as [A V]. split; [exact A|]. split; [exact R|exists a; auto].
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
