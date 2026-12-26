(** Decoded request control data, RFC 9113 §8.3.1 and RFC 9114 §4.3.1
    with EID 7014. Lists preserve multiplicity. These projections do not
    check order, compression, or fields outside the projection. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec.
Import ListNotations.

Definition web_path (m p : bytes) :=
  matches origin_form p \/ (m = s_OPTIONS /\ p = [x2a]).

Definition web_pathb m p :=
  matchb origin_form p || (bytes_eqb m s_OPTIONS && bytes_eqb p [x2a]).

Theorem path_exact m p : web_pathb m p = true <-> web_path m p.
Proof.
  unfold web_pathb, web_path.
  rewrite orb_true_iff, andb_true_iff, matchb_spec, !bytes_eqb_eq. tauto.
Qed.

Theorem path_nonempty m p : web_path m p -> p <> [].
Proof.
  intros P E. subst. apply path_exact in P.
  unfold web_pathb in P. destruct (bytes_eqb m s_OPTIONS); discriminate.
Qed.

(** Missing path and no query. Existing paths with optional queries
    retain their bytes. Classic CONNECT has no :scheme or :path. *)
Definition pathless m := if bytes_eqb m s_OPTIONS then [x2a] else [x2f].

Theorem pathless_valid m : web_path m (pathless m).
Proof.
  unfold pathless. destruct (bytes_eqb m s_OPTIONS) eqn:E.
  - right. split; [apply bytes_eqb_eq; exact E|reflexivity].
  - left. apply matchb_spec. reflexivity.
Qed.

Definition web_control (methods schemes paths : list bytes) :=
  (methods = [s_CONNECT] /\ schemes = [] /\ paths = []) \/
  exists m s p, methods = [m] /\ schemes = [s] /\ paths = [p] /\
    m <> s_CONNECT /\ matches method_r m /\ (lower s = s_http \/ lower s = s_https) /\ web_path m p.

Theorem one_path ms ss ps :
  web_control ms ss ps -> ms <> [s_CONNECT] ->
  exists p, ps = [p] /\ p <> [].
Proof.
  intros [[M _]|[m [s [p [_ [_ [P [_ [_ [_ W]]]]]]]]]] N.
  - contradiction.
  - exists p. split; [exact P|exact (path_nonempty _ _ W)].
Qed.

Theorem connect_omits ss ps :
  web_control [s_CONNECT] ss ps -> ss = [] /\ ps = [].
Proof.
  intros [[_ H]|[m [s [p [M [_ [_ [N _]]]]]]]]; [exact H|].
  congruence.
Qed.

Example double_slash : web_pathb [x47] [x2f;x2f;x3f;x3f] = true.
Proof. reflexivity. Qed.
Example bad_escape : web_pathb [x47] [x2f;x25;x41] = false.
Proof. reflexivity. Qed.
Example options_star : pathless s_OPTIONS = [x2a].
Proof. reflexivity. Qed.

(** Authority and Host after duplicate checks. The authority grammar
    here is for http and https, without userinfo. *)
Definition web_authority := RSeq host_ne (ROpt (RSeq (RChar x3a) port)).
Definition syntax (a : option bytes) :=
  match a with None => True | Some v => matches web_authority v end.

Definition target_source (a h : option bytes) :=
  match a with Some v => Some v | None => h end.

Theorem authority_wins v h : target_source (Some v) h = Some v.
Proof. reflexivity. Qed.

Definition agreement (normalize : bytes -> bytes) (a h : option bytes) :=
  match a, h with
  | Some x, Some y => normalize x = normalize y
  | _, _ => True
  end.

(** Only a non-origin server must use the scheme-based normalizer.
    A reason witnesses an allowed departure from the SHOULD. *)
Definition h2_server (origin : bool) scheme_norm local_norm a h
    (malformed reason : Prop) :=
  ~ agreement (if origin then local_norm else scheme_norm) a h ->
  malformed \/ reason.

Definition h2_direct normalize (control a h : option bytes) :=
  a = control /\ syntax a /\ agreement normalize a h.

Definition h2_forward (control old_host a h : option bytes) :=
  a = control /\ syntax a /\ (h = old_host \/ h = None).

Definition h2_generate_host (changed : bool) (a : option bytes) (out : list bytes) :=
  changed = false -> forall v, a = Some v -> out = [v].

Theorem proxy_mismatch scheme_norm local_norm x y reason :
  scheme_norm x <> scheme_norm y ->
  h2_server false scheme_norm local_norm (Some x) (Some y) False reason -> reason.
Proof. intros N S. destruct (S N) as [F|R]; [destruct F|exact R]. Qed.

Theorem retain_or_drop control old :
  syntax control ->
  h2_forward control old control old /\ h2_forward control old control None.
Proof. unfold h2_forward. intuition. Qed.

(** H3, for schemes with mandatory authority. *)
Definition h3_required (a h : option bytes) :=
  (a <> None \/ h <> None) /\ a <> Some [] /\ h <> Some [] /\
  agreement (fun x => x) a h.

Definition h3_optional_absent (a h : option bytes) := a = None /\ h = None.
Definition h3_direct (a h : option bytes) (reason : Prop) :=
  (a <> None /\ h = None) \/ reason.
Definition h3_from_method_form (a : option bytes) := a = None.
Definition h3_to_h1 (a h : option bytes) (out : list bytes) :=
  h = None -> forall v, a = Some v -> out = [v].

Theorem h3_conflict x y :
  x <> y -> ~ h3_required (Some x) (Some y).
Proof. intros N [_ [_ [_ E]]]. exact (N E). Qed.

Theorem h3_host_copy a out :
  h3_required a None -> h3_to_h1 a None out ->
  exists v, a = Some v /\ v <> [] /\ out = [v].
Proof.
  intros [[A|H] [N _]] T; [|contradiction].
  destruct a as [v|]; [|contradiction].
  exists v. split; [reflexivity|]. split; [intros E; subst v; apply N; reflexivity|apply T; reflexivity].
Qed.

Theorem method_form_host a h :
  h3_required a h -> h3_from_method_form a -> h <> None.
Proof. unfold h3_required, h3_from_method_form. intuition. Qed.

Example no_userinfo : ~ syntax (Some [x61;x40;x62]).
Proof. cbn [syntax]. rewrite <- matchb_spec. discriminate. Qed.

(** Origin-form and asterisk-form translation to H1, with no change of
    request target. This proves the target check independently of the
    H1 parser's latitude for absolute-form userinfo. *)
Theorem h1_target policy m p :
  m <> s_CONNECT -> web_path m p -> target_ok policy m p = true.
Proof.
  intros N W. unfold target_ok.
  destruct (bytes_eqb m s_CONNECT) eqn:E.
  - apply bytes_eqb_eq in E. contradiction.
  - destruct W as [O|[M P]].
    + apply matchb_spec in O. rewrite O. reflexivity.
    + subst. reflexivity.
Qed.

Definition unchanged_h2_to_h1 a m p r :=
  m <> s_CONNECT /\ web_path m p /\ req_target r = p /\ req_method r = m /\
  target_authority p = None /\
  h2_generate_host false a (field_values s_host (req_fields r)).

Theorem translated_target policy v m p r :
  unchanged_h2_to_h1 (Some v) m p r ->
  target_ok policy (req_method r) (req_target r) = true /\
  effective_authority r = Some v.
Proof.
  intros [N [W [P [M [A G]]]]].
  split.
  - rewrite P, M. exact (h1_target _ _ _ N W).
  - unfold effective_authority. rewrite P, A, (G eq_refl v eq_refl). reflexivity.
Qed.
