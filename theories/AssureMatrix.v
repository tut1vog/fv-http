(** * PF60: docs/assurance.md in the PFAssure representation

    A connection module: it imports the general assurance representation
    [PFAssure] (PF51–PF59) and a few HTTP pairing theorems, and changes
    neither.  No PF file imports this file.

    - Layers.  The four layers of docs/assurance.md §0.1 (逻辑 / 规范 /
      实现 / 部署) are the four assumption kinds of PF53
      ([layer_kind], [layer_kind_bij]).
    - Matrix.  The S/M/I/V/C/R table of §5 as evidence vectors
      ([row_*]).  A '–' cell is [None]: the dimension does not apply to
      the component (the spec core has no implementation and is not
      composed; the RFC 9111 cache part has no implementation).  Two
      readings of '–', kept apart (PF-F07): [vec_na_as_zero] and
      [level_na_as_zero] read '–' as 0, the conservative choice (no
      evidence on that dimension; used for the order between rows);
      [vec_applicable] and [level_applicable] drop it (the lowest score
      among the dimensions that apply to the component).  They differ on
      the spec core (0 / 4) and the cache (0 / 1); the first is never
      above the second ([na_zero_vs_applicable],
      [na_zero_le_applicable]).  Computed facts: incomparable
      pairs ([nginx_envoy_incomparable], [node_pingora_incomparable],
      [curl_envoy_incomparable]), one comparable pair
      ([haproxy_le_nginx]), the "take the lowest" levels ([levels]), and
      that the level does not reflect the order ([envoy_nginx_level_lossy]).
    - Claims.  Three existing theorems, wrapped without change:
      [EnvoyPair.pair_ngx_env] ([claim_env]), [GoPair.pair_ngx_go]
      ([claim_go]) and [Refine.compose] ([claim_back]), with the nginx
      writer step [NgxTomcat.ngx_front_vis_ok] as [claim_writer]; their
      premises become assumption ids with kinds ([kind_http]); the
      reports are computed ([report_env_*], [report_go_*],
      [composite_*]).  None is Full: what remains is refinement and
      environment.

    The objects of the claims are about one real deployment: a real
    back end [be], the proxy_set_header list [ex] of the deployed nginx,
    and the set [RealWrite] of writes the real nginx puts on the upstream
    connection.  The assumption ids mean (see [den_http]):
    - 100 (KRefine): the real Envoy is in [EnvoyReq.envoy_be];
    - 200 (KRefine): the real Go server is in [GoReq.go_be];
    - 101 (KRefine): each real nginx write is a write of the model
      [NgxTomcat.ngx_fwd_set ex], accepted by [ngx_fwd_ok_dev], with a
      visible target and a consistent body split ([WriterRefines]);
    - 102 (KEnv): the deployed proxy_set_header list leaves the framing
      headers alone ([NgxTomcat.set_ok ex = true]);
    - 110 (KPremise): every real nginx write is in [qw_ok_vis] (the
      conclusion of [claim_writer], a premise of [Refine.compose]). *)

From Stdlib Require Import List Arith Bool.
From FvHttp Require Import PFAssure.
From FvHttp Require Spec ReqFwd ReqFwdDev XReqLine Expect NgxTomcat EnvoyReq EnvoyPair GoReq GoPair Refine.
Import ListNotations.

(* ================================================================== *)
(** ** Layers (§0.1) and kinds *)

Inductive Layer := LLogic | LSpec | LImpl | LDeploy.

(** 逻辑: axioms of the logic; 规范: the specification and the stated
    property are what is meant, an explicit premise of every result;
    实现: model and code agree; 部署: version, configuration, topology. *)
Definition layer_kind (l : Layer) : Kind :=
  match l with LLogic => KLogic | LSpec => KPremise | LImpl => KRefine | LDeploy => KEnv end.

Definition kind_layer (k : Kind) : Layer :=
  match k with KLogic => LLogic | KPremise => LSpec | KRefine => LImpl | KEnv => LDeploy end.

Theorem layer_kind_bij :
  (forall l, kind_layer (layer_kind l) = l) /\ (forall k, layer_kind (kind_layer k) = k).
Proof. split; intros []; reflexivity. Qed.

(* ================================================================== *)
(** ** The §5 matrix: S, M, I, V, C, R *)

Definition row_spec_core : list (option nat) := [Some 4; Some 4; None; Some 4; None; Some 4].
Definition row_nginx    : list (option nat) := map Some [4; 4; 3; 4; 4; 3].
Definition row_haproxy  : list (option nat) := map Some [4; 4; 3; 3; 4; 3].
Definition row_node     : list (option nat) := map Some [4; 4; 2; 3; 3; 4].
Definition row_pingora  : list (option nat) := map Some [4; 4; 2; 2; 4; 4].
Definition row_curl     : list (option nat) := map Some [3; 4; 3; 3; 2; 3].
Definition row_envoy    : list (option nat) := map Some [4; 3; 1; 2; 4; 4].
Definition row_tomcat   : list (option nat) := map Some [4; 3; 1; 2; 3; 4].
Definition row_httpd    : list (option nat) := map Some [4; 3; 1; 2; 4; 4].
Definition row_go       : list (option nat) := map Some [4; 3; 1; 0; 4; 4].
Definition row_browser  : list (option nat) := map Some [1; 3; 1; 0; 3; 4].
Definition row_waf      : list (option nat) := map Some [2; 3; 1; 0; 3; 4].
Definition row_cache    : list (option nat) := [Some 2; Some 3; None; Some 1; Some 2; Some 4].

(** PF-F07.  '–' read as no evidence: conservative; a dimension that
    does not apply counts as one with no evidence.  Used for the order
    between rows. *)
Definition vec_na_as_zero (r : list (option nat)) : Vec :=
  map (fun o => match o with Some n => n | None => 0 end) r.

(** Only the dimensions that apply to the component. *)
Definition vec_applicable (r : list (option nat)) : Vec :=
  flat_map (fun o => match o with Some n => [n] | None => [] end) r.

Definition level_na_as_zero (r : list (option nat)) : nat := level (vec_na_as_zero r).
Definition level_applicable (r : list (option nat)) : nat := level (vec_applicable r).


Theorem nginx_envoy_incomparable : Incomparable (vec_na_as_zero row_nginx) (vec_na_as_zero row_envoy).
Proof. apply incomparable_b; reflexivity. Qed.

Theorem node_pingora_incomparable : Incomparable (vec_na_as_zero row_node) (vec_na_as_zero row_pingora).
Proof. apply incomparable_b; reflexivity. Qed.

Theorem curl_envoy_incomparable : Incomparable (vec_na_as_zero row_curl) (vec_na_as_zero row_envoy).
Proof. apply incomparable_b; reflexivity. Qed.

Theorem haproxy_le_nginx : vle (vec_na_as_zero row_haproxy) (vec_na_as_zero row_nginx).
Proof. apply vleb_spec. reflexivity. Qed.

(** "取最低": the engineering level of each row. *)
Theorem levels :
  map level_na_as_zero
    [row_spec_core; row_nginx; row_haproxy; row_node; row_pingora; row_curl; row_envoy;
     row_tomcat; row_httpd; row_go; row_browser; row_waf; row_cache]
  = [0; 3; 3; 2; 2; 2; 1; 1; 1; 0; 0; 0; 0] /\
  level_applicable row_spec_core = 4 /\ level_applicable row_cache = 1.
Proof. split; [|split]; reflexivity. Qed.

(** PF-F07: the two readings differ exactly on the rows with a '–'. *)
Theorem na_zero_vs_applicable :
  level_na_as_zero row_spec_core = 0 /\ level_applicable row_spec_core = 4 /\
  level_na_as_zero row_cache = 0 /\ level_applicable row_cache = 1 /\
  Forall (fun r => level_na_as_zero r = level_applicable r)
    [row_nginx; row_haproxy; row_node; row_pingora; row_curl; row_envoy;
     row_tomcat; row_httpd; row_go; row_browser; row_waf].
Proof. split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]. repeat constructor. Qed.

Lemma fold_min_in_or r x : fold_left Nat.min r x = x \/ In (fold_left Nat.min r x) r.
Proof.
  revert x. induction r as [|u r IH]; intros x; simpl; [left; reflexivity|].
  destruct (IH (Nat.min x u)) as [E|E]; [|right; right; exact E].
  rewrite E. destruct (Nat.le_ge_cases x u) as [H|H].
  - left. apply Nat.min_l, H.
  - right. left. symmetry. apply Nat.min_r, H.
Qed.

Lemma level_in a : a <> [] -> In (level a) a.
Proof.
  destruct a as [|x r]; [congruence|]. intros _. simpl.
  destruct (fold_min_in_or r x) as [E|E]; [left; symmetry; exact E|right; exact E].
Qed.

Lemma applicable_incl r : incl (vec_applicable r) (vec_na_as_zero r).
Proof.
  induction r as [|[n|] r IH]; simpl; intros y Hy; [exact Hy| |right; apply IH, Hy].
  destruct Hy as [<-|Hy]; [left; reflexivity|right; apply IH, Hy].
Qed.

Lemma applicable_nil r : vec_applicable r = [] -> Forall (fun n => n = 0) (vec_na_as_zero r).
Proof.
  induction r as [|[n|] r IH]; simpl; intros E; [constructor|discriminate|constructor; auto].
Qed.

(** PF-F07: reading '–' as 0 never gives a higher level. *)
Theorem na_zero_le_applicable r : level_na_as_zero r <= level_applicable r.
Proof.
  unfold level_na_as_zero, level_applicable.
  destruct (vec_applicable r) as [|x a] eqn:E.
  - apply applicable_nil in E. destruct (vec_na_as_zero r) as [|y b] eqn:F; [reflexivity|].
    assert (H : In (level (y :: b)) (y :: b)) by (apply level_in; discriminate).
    rewrite Forall_forall in E. rewrite (E _ H). apply Nat.le_0_l.
  - apply level_lower, applicable_incl. rewrite E. apply level_in. discriminate.
Qed.

(** Envoy's level is below nginx's, yet Envoy is not below nginx. *)
Theorem envoy_nginx_level_lossy :
  level (vec_na_as_zero row_envoy) <= level (vec_na_as_zero row_nginx) /\ ~ vle (vec_na_as_zero row_envoy) (vec_na_as_zero row_nginx).
Proof.
  split; [apply Nat.leb_le; reflexivity|]. intros H. apply vleb_spec in H. discriminate.
Qed.

(** §4: "X → Node.js": L1 for the front end, L3 for the back end; the
    conclusion takes the lowest. *)
Theorem node_pair_grade : level [1; 3] = 1.
Proof. reflexivity. Qed.

(* ================================================================== *)
(** ** Pairing theorems as claims *)

Definition WriterRefines (ex : list Spec.field) (RealWrite : ReqFwd.qwrite -> Prop) : Prop :=
  forall w, RealWrite w ->
    exists hostv buffering part m t fs chunked body,
      w = NgxTomcat.ngx_fwd_set ex hostv buffering part m t fs chunked body /\
      ReqFwdDev.ngx_fwd_ok_dev hostv m t fs = true /\
      forallb XReqLine.vis_byte t = true /\
      (chunked && negb buffering = true -> concat (part body) = body).

Definition den_http (be_env be_go : ReqFwd.backend) (ex : list Spec.field)
    (RealWrite : ReqFwd.qwrite -> Prop) : Den := fun h =>
  if Nat.eqb h 100 then EnvoyReq.envoy_be be_env
  else if Nat.eqb h 200 then GoReq.go_be be_go
  else if Nat.eqb h 101 then WriterRefines ex RealWrite
  else if Nat.eqb h 102 then NgxTomcat.set_ok ex = true
  else if Nat.eqb h 110 then (forall w, RealWrite w -> NgxTomcat.qw_ok_vis w)
  else True.

Definition kind_http : Kinds := fun h =>
  if Nat.eqb h 100 then KRefine
  else if Nat.eqb h 200 then KRefine
  else if Nat.eqb h 101 then KRefine
  else if Nat.eqb h 102 then KEnv
  else KPremise.

(** Objects: a fuel bound and a sequence of writes on one upstream
    connection.  Input scope: every write is one the real nginx emits.
    Semantic scope: the observation is method, target and content per
    position ([be_stream]); fields are not observed, so the predicate is
    [True] over this object type. *)
Definition conn_scope (RealWrite : ReqFwd.qwrite -> Prop) : Scope (nat * list ReqFwd.qwrite) :=
  mkScope (fun x => Forall RealWrite (snd x)) (fun _ => True) (fun _ => True).

Definition prefix_goal (be : ReqFwd.backend) (x : nat * list ReqFwd.qwrite) : Prop :=
  exists k, k <= length (snd x) /\
    ReqFwd.be_stream be (fst x) (ReqFwd.qstream (snd x)) = map ReqFwd.qw_view (firstn k (snd x)).

Definition claim_env be RealWrite : Claim :=
  mkClaim (nat * list ReqFwd.qwrite) (conn_scope RealWrite) (prefix_goal be) [100; 101; 102] 130.

Definition claim_go be RealWrite : Claim :=
  mkClaim (nat * list ReqFwd.qwrite) (conn_scope RealWrite) (prefix_goal be) [200; 101; 102] 230.

Lemma real_front ex RealWrite ws :
  WriterRefines ex RealWrite -> NgxTomcat.set_ok ex = true ->
  Forall RealWrite ws -> Forall NgxTomcat.ngx_front_vis ws.
Proof.
  intros Hw Hs H. eapply Forall_impl; [|exact H]. intros w Hr.
  destruct (Hw w Hr) as (hostv & buffering & part & m & t & fs & chunked & body & E & Ho & Hv & Hp).
  exists ex, hostv, buffering, part, m, t, fs, chunked, body. auto.
Qed.

Theorem claim_env_valid be_env be_go ex RealWrite :
  Valid (den_http be_env be_go ex RealWrite) (claim_env be_env RealWrite).
Proof.
  intros H [fuel ws] (Hin & _ & _). simpl in Hin.
  pose proof (H 100 (or_introl eq_refl)) as Hb.
  pose proof (H 101 (or_intror (or_introl eq_refl))) as Hw.
  pose proof (H 102 (or_intror (or_intror (or_introl eq_refl)))) as Hs.
  exact (EnvoyPair.pair_ngx_env be_env fuel ws Hb (real_front ex RealWrite ws Hw Hs Hin)).
Qed.

Theorem claim_go_valid be_env be_go ex RealWrite :
  Valid (den_http be_env be_go ex RealWrite) (claim_go be_go RealWrite).
Proof.
  intros H [fuel ws] (Hin & _ & _). simpl in Hin.
  pose proof (H 200 (or_introl eq_refl)) as Hb.
  pose proof (H 101 (or_intror (or_introl eq_refl))) as Hw.
  pose proof (H 102 (or_intror (or_intror (or_introl eq_refl)))) as Hs.
  exact (GoPair.pair_ngx_go be_go fuel ws Hb (real_front ex RealWrite ws Hw Hs Hin)).
Qed.

(** Evidence states.  Envoy's class membership has finite differential
    tests (§5, V = 2): External.  The nginx writer model and the deployed
    configuration are confirmed outside Rocq: External.  Go has no tests
    at all (§5, V = 0): nothing discharges 200. *)
Definition d_env_tests : DState := [(100, External)].
Definition d_env_deploy : DState := [(100, External); (101, External); (102, External)].
Definition d_go_deploy : DState := [(101, External); (102, External)].

Theorem report_env_none be RW :
  r_final (report kind_http (claim_env be RW) []) = Open [100; 101; 102] /\
  r_refine (report kind_http (claim_env be RW) []) = [100; 101] /\
  r_logic (report kind_http (claim_env be RW) []) = [] /\
  r_transfer (report kind_http (claim_env be RW) []) = true.
Proof. repeat split. Qed.

Theorem report_env_tests be RW :
  r_final (report kind_http (claim_env be RW) d_env_tests) = Open [101; 102] /\
  r_external (report kind_http (claim_env be RW) d_env_tests) = [100].
Proof. split; reflexivity. Qed.

Theorem report_env_deploy be RW :
  r_final (report kind_http (claim_env be RW) d_env_deploy) = ConditionalOn [100; 101; 102] /\
  r_remaining (report kind_http (claim_env be RW) d_env_deploy) = [].
Proof. split; reflexivity. Qed.

Theorem report_go_deploy be RW :
  r_final (report kind_http (claim_go be RW) d_go_deploy) = Open [200] /\
  r_external (report kind_http (claim_go be RW) d_go_deploy) = [101; 102] /\
  ~ closed_at kind_http d_go_deploy (hyps (claim_go be RW)) KRefine /\
  closed_at kind_http d_go_deploy (hyps (claim_go be RW)) KEnv /\
  closed_at kind_http d_go_deploy (hyps (claim_go be RW)) KLogic.
Proof.
  repeat split; try reflexivity; try (apply closedb_spec; reflexivity).
  intros H. apply closedb_spec in H. discriminate.
Qed.

(** With the External evidence trusted, the Envoy claim holds for the
    real deployment: the report is [ConditionalOn], never [Full]. *)
Corollary env_conditional be_env be_go ex RW :
  Sound (den_http be_env be_go ex RW) d_env_deploy -> Holds (claim_env be_env RW).
Proof.
  intros Hs. apply (reported_holds _ _ d_env_deploy (claim_env_valid be_env be_go ex RW) Hs).
  reflexivity.
Qed.

(* ================================================================== *)
(** ** The same result, composed from two claims (PF56) *)

(** The nginx writer: under 101 and 102, every real write is in
    [qw_ok_vis] ([NgxTomcat.ngx_front_vis_ok]).  Its conclusion is 110. *)
Definition claim_writer (RealWrite : ReqFwd.qwrite -> Prop) : Claim :=
  mkClaim ReqFwd.qwrite (mkScope RealWrite (fun _ => True) (fun _ => True))
    NgxTomcat.qw_ok_vis [101; 102] 110.

(** The back end: [Refine.compose] with [F = RealWrite], [W = qw_ok_vis];
    its premises are 110 and the Envoy class membership 100
    ([EnvoyReq.envoy_faithful] gives [gamma qw_ok_vis]). *)
Definition claim_back be RealWrite : Claim :=
  mkClaim (nat * list ReqFwd.qwrite) (conn_scope RealWrite)
    (fun x => Refine.obs_prefix (Refine.observed be (fst x) (snd x)) (Refine.forwarded (snd x)))
    [110; 100] 140.

Theorem claim_writer_valid be_env be_go ex RW :
  Valid (den_http be_env be_go ex RW) (claim_writer RW).
Proof.
  intros H w (Hw & _ & _). simpl in Hw.
  pose proof (H 101 (or_introl eq_refl)) as Hr. pose proof (H 102 (or_intror (or_introl eq_refl))) as Hs.
  apply NgxTomcat.ngx_front_vis_ok.
  pose proof (real_front ex RW [w] Hr Hs (Forall_cons _ Hw (Forall_nil _))) as F.
  inversion F. assumption.
Qed.

Theorem claim_writer_coherent be_env be_go ex RW :
  Coherent (den_http be_env be_go ex RW) (claim_writer RW).
Proof.
  split.
  - intros H w (Hw & _ & _). exact (H w Hw).
  - intros H w Hw. exact (H w (conj Hw (conj Logic.I Logic.I))).
Qed.

Theorem claim_back_valid be_env be_go ex RW :
  Valid (den_http be_env be_go ex RW) (claim_back be_env RW).
Proof.
  intros H [fuel ws] (Hin & _ & _). simpl in Hin.
  pose proof (H 110 (or_introl eq_refl)) as Hf. pose proof (H 100 (or_intror (or_introl eq_refl))) as Hb.
  exact (Refine.compose RW NgxTomcat.qw_ok_vis be_env Hf (EnvoyReq.envoy_faithful be_env Hb) fuel ws Hin).
Qed.

Theorem composite_valid be_env be_go ex RW :
  Valid (den_http be_env be_go ex RW) (PFAssure.chain (claim_writer RW) (claim_back be_env RW)).
Proof.
  apply chain_valid; [apply claim_writer_valid|apply claim_writer_coherent|apply claim_back_valid].
Qed.

(** The composite rests on exactly the assumptions of the pairing
    theorem, and reports the same. *)
Theorem composite_report be RW :
  hyps (PFAssure.chain (claim_writer RW) (claim_back be RW)) = [101; 102; 100] /\
  r_final (report kind_http (PFAssure.chain (claim_writer RW) (claim_back be RW)) d_env_deploy)
    = ConditionalOn [101; 102; 100] /\
  r_final (report kind_http (PFAssure.chain (claim_writer RW) (claim_back be RW)) d_env_tests)
    = Open [101; 102].
Proof. repeat split. Qed.

(** Discharging 110 by the reported writer claim (PF55) leaves only the
    Envoy refinement, and carries the writer's External ids. *)
Theorem composite_derived be RW :
  let d := [derive_entry d_go_deploy (claim_writer RW)] in
  r_remaining (report kind_http (claim_back be RW) d) = [100] /\
  r_external (report kind_http (claim_back be RW) d) = [101; 102] /\
  r_final (report kind_http (claim_back be RW) (d ++ [(100, External)]))
    = ConditionalOn [101; 102; 100].
Proof. repeat split. Qed.
