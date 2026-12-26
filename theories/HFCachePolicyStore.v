(** RFC 9111 §§1-3 and 5.2.2.7. A candidate st records the ORIGINAL
    request/response. [kept] is the actual stored header list. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Server Conditional Cache Origin
  HFContext HFMethod HFCacheStorage HFCacheValidate HFCacheRangeHeaders
  HFCacheRange HFCachePolicy.
Import ListNotations.

Inductive actor := PrivateClient | SharedClient | Server | Tunnel.
Definition enabled who (implements : bool) :=
  implements = true -> who <> Tunnel.
Theorem optional who : enabled who false.
Proof. discriminate. Qed.
Theorem any_participant who : who <> Tunnel -> enabled who true.
Proof. unfold enabled. auto. Qed.

(** A behavioral extension must be understood, be present and have
    applicable semantics. The old directive remains on the wire. *)
Inductive duty := Method | Final | Status | NoStore | Private | Authorization
  | Basis | Target | ReuseMethod | Vary | Validation | Freshness.
Record extensions := Extensions {
  knows : bytes -> bool;
  permits : directive -> stored -> Prop;
  modifies : directive -> directive -> duty -> stored -> Prop
}.
Definition active ext st d :=
  In d (cc (s_resp st)) /\ ~ In (d_name d) registry /\ knows ext (d_name d) = true.
Definition override ext st rule :=
  exists d base, active ext st d /\ In base (cc (s_resp st)) /\
    d_name d <> d_name base /\ modifies ext d base rule st.
Definition check ext st rule (base : Prop) := base \/ override ext st rule.
Definition standard :=
  Extensions (fun _ => false) (fun _ _ => False) (fun _ _ _ _ => False).
Theorem fallback ext st rule P :
  (forall d, In d (cc (s_resp st)) -> ~ In (d_name d) registry ->
    knows ext (d_name d) = false) -> (check ext st rule P <-> P).
Proof.
  intros K. split; [|now left]. intros [H|[d [b [[I [N A]] _]]]]; auto.
  specialize (K d I N). congruence.
Qed.
Theorem base_only st rule P : check standard st rule P <-> P.
Proof. apply fallback. reflexivity. Qed.

Record implementation := Implementation {
  methods : bytes -> option props;
  method_support : bytes -> Prop;
  status_support : nat -> Prop;
  heuristic_extension : nat -> Prop;
  same_location : bytes -> bytes -> Prop;
  honor_request_store : bool
}.

Definition explicit_info c fs :=
  field_values s_expires fs <> [] \/ Cache.has d_max_age (cc fs) = true \/
  (k_shared c = true /\ Cache.has d_s_maxage (cc fs) = true).
Definition post_rule impl c st :=
  s_req_method st = s_POST_h ->
    explicit_info c (s_resp st) /\
    exists loc, field_values s_content_location (s_resp st) = [loc] /\
      same_location impl loc (s_uri st).
Definition method_rule impl c st :=
  let m := s_req_method st in
  c_cacheable (classify (methods impl) m) = true /\
  method_support impl m /\ post_rule impl c st.
Definition status_rule impl c st :=
  let status := s_status st in
  let mu := Cache.has d_must_understand (cc (s_resp st)) in
  ((status = 206 \/ status = 304 \/ mu = true) -> status_support impl status) /\
  (mu = true -> mu_status_ok c status = true).
Definition basis impl ext c st :=
  let fs := s_resp st in
  Cache.has d_public (cc fs) = true \/
  (k_shared c = false /\ Cache.has d_private (cc fs) = true) \/
  explicit_info c fs \/ (exists d, active ext st d /\ permits ext d st) \/
  In (s_status st) heur_status \/ heuristic_extension impl (s_status st).

(** Apply every private restriction, including repeated occurrences. *)
Definition limited c fs kept :=
  k_shared c = true -> forall arg, In (mkDir d_private arg) (cc fs) ->
    exists v, arg = Some v /\ list_elems [v] <> [] /\ k_qualified c = true /\
      forall name, In name (list_elems [v]) -> field_values (lower name) kept = [].

Theorem no_shared c fs kept :
  k_shared c = true -> In (mkDir d_private None) (cc fs) -> ~ limited c fs kept.
Proof. intros S P L. destruct (L S None P) as [v [E _]]. discriminate. Qed.
Theorem qualified_removed c fs kept v name :
  limited c fs kept -> k_shared c = true ->
  In (mkDir d_private (Some v)) (cc fs) -> In name (list_elems [v]) ->
  field_values (lower name) kept = [].
Proof.
  intros L S P I. destruct (L S _ P) as [x [E [_ [_ K]]]]. injection E as <-. auto.
Qed.

Definition release impl c st ignore reason :=
  disposition c (s_status st) (cc_view (cc (s_resp st))) ignore reason /\
  enforced (cc_view (cc (s_resp st))) ignore = false /\
  (honor_request_store impl = true -> Cache.has d_no_store (cc (s_req st)) = false).
Definition grant_policy ext r st :=
  (forall n, additional_grant r n -> ~ In n registry /\ knows ext n = true) /\
  authorized (config r) (additional_grant r) (satisfies r) st.
Definition admission impl ext r st kept ignore reason :=
  let c := config r in
  check ext st Method (method_rule impl c st) /\
  check ext st Final (200 <= s_status st < 600) /\
  check ext st Status (status_rule impl c st) /\
  check ext st NoStore (release impl c st ignore reason) /\
  check ext st Private (limited c (s_resp st) kept) /\
  check ext st Authorization (grant_policy ext r st) /\
  check ext st Basis (basis impl ext c st).

(** As in validation, [req_target q] here is the resolved target URI.
    A 304 can refresh stored responses, never create a standalone entry.
    Partial storage must additionally satisfy [retain]. *)
Definition original q resp st :=
  req_method q = s_req_method st /\ req_fields q = s_req st /\
  status resp = s_status st /\ rfields resp = s_resp st /\
  req_target q = s_uri st.
Inductive store impl ext r st policy ignore reason cap q resp (ended : bool) :
    option (list field * option entry) -> Prop :=
| Decline : store impl ext r st policy ignore reason cap q resp ended None
| Save : original q resp st -> s_status st <> 304 ->
    storage_ok policy (s_resp st) ->
    admission impl ext r st (store_headers policy (s_resp st)) ignore reason ->
    ended = true -> s_status st <> 206 ->
    store impl ext r st policy ignore reason cap q resp ended
      (Some (store_headers policy (s_resp st), None))
| Partial e : original q resp st ->
    storage_ok policy (s_resp st) ->
    headers e = store_headers policy (s_resp st) ->
    retain (admission impl ext r st (headers e) ignore reason) cap q resp true ended e ->
    store impl ext r st policy ignore reason cap q resp ended (Some (headers e, Some e)).

Theorem saved_exchange impl ext r st policy ignore reason cap q resp ended fs part :
  store impl ext r st policy ignore reason cap q resp ended (Some (fs,part)) ->
  original q resp st.
Proof. intros H. inversion H; assumption. Qed.

Theorem admitted impl ext r st policy ignore reason cap q resp ended fs part :
  store impl ext r st policy ignore reason cap q resp ended (Some (fs,part)) ->
  admission impl ext r st fs ignore reason.
Proof.
  intros H. inversion H; subst; auto. unfold retain, permitted in *. tauto.
Qed.
Theorem always_final impl r st kept ignore reason :
  admission impl standard r st kept ignore reason -> 200 <= s_status st < 600.
Proof. intros [_ [H _]]. apply base_only in H. exact H. Qed.
Theorem post_explicit impl r st kept ignore reason :
  admission impl standard r st kept ignore reason -> s_req_method st = s_POST_h ->
  explicit_info (config r) (s_resp st).
Proof.
  intros [H _] M. apply base_only in H. exact (proj1 (proj2 (proj2 H) M)).
Qed.
Theorem saved_post_target impl r st policy ignore reason cap q resp ended fs part :
  store impl standard r st policy ignore reason cap q resp ended (Some (fs,part)) ->
  req_method q = s_POST_h ->
  s_uri st = req_target q /\ explicit_info (config r) (rfields resp) /\
  exists loc, field_values s_content_location (rfields resp) = [loc] /\
    same_location impl loc (req_target q).
Proof.
  intros S P. pose proof S as E. apply saved_exchange in E.
  destruct E as (M & _ & _ & F & T). apply admitted in S.
  destruct S as [A _]. apply base_only in A. rewrite F,T. split; [reflexivity|].
  apply (proj2 (proj2 A)). congruence.
Qed.

Theorem unrecognized_method impl c st :
  is_standard_method (s_req_method st) = false -> methods impl (s_req_method st) = None ->
  ~ method_rule impl c st.
Proof. intros M U [H _]. unfold classify in H. rewrite M,U in H. discriminate. Qed.
Theorem private_basis impl ext c st :
  k_shared c = false -> Cache.has d_private (cc (s_resp st)) = true -> basis impl ext c st.
Proof. intros S P. right. left. auto. Qed.
Theorem public_basis impl ext c st :
  Cache.has d_public (cc (s_resp st)) = true -> basis impl ext c st.
Proof. now left. Qed.
