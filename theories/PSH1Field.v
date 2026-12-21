(** * PS-III-C1 (PS61–PS69): field-aware HTTP composition and policy
      preservation

    Protocol Security branch, phase PS-III-C1 ([docs/ps-v7.md]).
    PS-III-B ([PSH1Chain]) carried only the view (method, target,
    content) along a relay chain.  Here the observation keeps the field
    list ([TwoHop.fview]), and a relay states, for one field name, how
    the values it writes relate to the values the client side wrote.

    No new protocol behaviour.  The field-reporting readers are
    [TwoHop.fbe_spec] (faithful up to [fs_sim], [TwoHop.ffaithful_spec])
    and [TwoHop.fbe_ngx] (faithful up to [nview_rel],
    [TwoHop.ffaithful_ngx]) on the write class [qw_ok_ctl]; the writer is
    the nginx function-model writer [Pair.ngx_fwd] with
    [Pair.ngx_fwd_is_qser].

    - PS62/PS63 [fproj], [sees_proj], [field_view_integ]: field-level
      integrity projects to the view-level integrity of PS-III-B
      ([integ_map]); [spec_proj], [ngx_proj]: the field readers
      project to [ReqFwd.be_spec], [be_ngx].  [obs_finer]: the field
      observation is finer than the view in the sense of PS-II-C
      ([PSRealize.factor_finer]); [host_not_view_expressible]: a Host
      property is not expressible on the view
      ([PSRealize.unrepw_not_expressible]), so field-aware observation is
      needed.
    - PS64 [fkind]: four field contracts, [FExact], [FNorm N],
      [FRewrite f], [FFree]; [VKeeps]: a value policy carried by a
      contract.  [exact_keeps], [norm_keeps], [rewrite_keeps_iff] (the
      front-end and back-end policies may differ), [free_keeps_iff] (only
      a policy true of every value survives [FFree]).
      [fk_comp_*]: how contracts compose.
    - PS65 [frelay], [FCertified], [FIfaceOK], [FContract]: a field-aware
      relay and its three obligations; [frelay_integ], [frelay_outputs].
    - PS66 [rw_hfwd] (the Host of the request it read), [rw_hset] (a
      configured Host): Host contracts [FExact] and [FRewrite]; readers'
      contracts [spec_reader_norm] ([FNorm sq]), [ngx_reader_exact]
      ([FExact], names in [alnum_dash]), [ngx_reader_hides].
    - PS67 [field_policy]: an end-to-end value policy from [VKeeps] on the
      composed contract, through [PSCompose.integ_policy_on].
    - PS68 [http_field_chain]: a finite chain of relays, each with its own
      contract for the field, followed by a reader; the composed relation
      is the composition ([IPCompose.comp]) of the contracts.
    - PS69 [host_chain_nonempty]: an RFC reference relay and an nginx
      relay that both forward Host, read by [fbe_spec strict]: the
      premises hold and a request arrives with its Host. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec H1Ser FwdSer ReqFwd ReqFwdDev Pair NgxHeaders Deviation.
From FvHttp Require PSCompose PSH1Compose PSH1Chain PSRealize TwoHop NgxReq IPCompose.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Abbreviation fview := TwoHop.fview.
Abbreviation sees := TwoHop.sees.

(** ** PS62, PS63: field-aware observation and its projection *)

Definition fproj (v : fview) : PSH1Chain.view := match v with (m, t, _, b) => (m, t, b) end.

Lemma sees_proj R v w : sees R v w -> fproj v = qw_view w.
Proof. destruct v as [[[m t] fs] b]. intros (-> & -> & _ & ->). reflexivity. Qed.

Definition fwire (be : TwoHop.fbackend) (fuel : nat) : PSCompose.hop qwrite fview :=
  fun ws => TwoHop.fbe_stream be fuel (qstream ws).

Theorem fwire_integ P R be fuel :
  TwoHop.ffaithful_on P R be -> PSCompose.Integ P (sees R) (fwire be fuel).
Proof.
  intros F ws H. destruct (TwoHop.fbe_stream_prefix P R be fuel ws F H) as (k & Hk & G).
  exists k. split; assumption.
Qed.

(** Mapping the observed messages: [Integ] moves along any map that
    carries the relation (here: forgetting fields). *)
Theorem integ_map {M N K} (W : M -> Prop) (R : N -> M -> Prop) (R' : K -> M -> Prop) (f : N -> K) (h : PSCompose.hop M N) :
  (forall n m, R n m -> R' (f n) m) -> PSCompose.Integ W R h -> PSCompose.Integ W R' (fun ms => map f (h ms)).
Proof.
  intros S I ms H. destruct (I ms H) as (k & Hk & F). exists k. split; [exact Hk|].
  clear Hk H I. induction F; constructor; auto.
Qed.

Theorem field_view_integ P R (h : PSCompose.hop qwrite fview) :
  PSCompose.Integ P (sees R) h ->
  PSCompose.Integ P (fun o w => o = qw_view w) (fun ws => map fproj (h ws)).
Proof. apply integ_map. intros v w S. exact (sees_proj R v w S). Qed.

Theorem spec_proj q fuel x : map fproj (TwoHop.fbe_stream (TwoHop.fbe_spec q) fuel x) = be_stream (be_spec q) fuel x.
Proof.
  revert x. induction fuel as [|f IH]; intros x; [reflexivity|].
  cbn [TwoHop.fbe_stream be_stream]. unfold TwoHop.fbe_spec, be_spec.
  destruct (spec q x) as [r rest c| |]; cbn; [rewrite IH|..]; reflexivity.
Qed.

Theorem ngx_proj lim fuel x : map fproj (TwoHop.fbe_stream (TwoHop.fbe_ngx lim) fuel x) = be_stream (be_ngx lim) fuel x.
Proof.
  revert x. induction fuel as [|f IH]; intros x; [reflexivity|].
  cbn [TwoHop.fbe_stream be_stream]. unfold TwoHop.fbe_ngx, be_ngx.
  destruct (NgxReq.ngx_req lim x) as [m t v fs b r c| |]; cbn; [rewrite IH|..]; reflexivity.
Qed.

Definition fobs (w : qwrite) : fview := (qw_m w, qw_t w, qw_fs w, qw_body w).

Theorem obs_finer (W : qwrite -> Prop) : PSRealize.Finer W fobs qw_view.
Proof. apply (PSRealize.factor_finer W fobs qw_view fproj). intros w _. reflexivity. Qed.

Definition s2b (s : String.string) : bytes := NgxReq.s2b s.
Definition h_a : bytes := s2b "a".
Definition h_b : bytes := s2b "b".
Definition wq (h : bytes) : qwrite := mkQw hex (s2b "GET") (s2b "/") [host_hdr h] QLen [].

Lemma wq_ok_a : qw_ok (wq h_a).
Proof. split; [exact hex_hx_ok|]. split; [vm_compute; reflexivity|]. vm_compute. split; reflexivity. Qed.
Lemma wq_ok_b : qw_ok (wq h_b).
Proof. split; [exact hex_hx_ok|]. split; [vm_compute; reflexivity|]. vm_compute. split; reflexivity. Qed.

(** A Host property is not expressible on the view: PS-III-B's
    observation cannot carry a Host policy. *)
Theorem host_not_view_expressible :
  PSRealize.UnrepW qw_ok qw_view (fun w => TwoHop.w_host w = h_a) /\
  ~ PFExpress.Expressible (R := PSRealize.rsys qw_ok) (M := PSRealize.osys) qw_view (fun w => TwoHop.w_host w = h_a).
Proof.
  assert (U : PSRealize.UnrepW qw_ok qw_view (fun w => TwoHop.w_host w = h_a)).
  { exists (wq h_a), (wq h_b). split; [exact wq_ok_a|]. split; [exact wq_ok_b|].
    split; [reflexivity|]. split; [vm_compute; reflexivity|]. vm_compute. discriminate. }
  split; [exact U|]. exact (PSRealize.unrepw_not_expressible qw_ok qw_view _ U).
Qed.

(** ** PS64: four field contracts *)

Inductive fkind :=
| FExact
| FNorm (N : bytes -> bytes)
| FRewrite (f : list bytes -> list bytes)
| FFree.

(** [fk_rel k seen written]: what the contract says about the values of
    the field after the step ([seen]) and before it ([written]). *)
Definition fk_rel (k : fkind) (seen written : list bytes) : Prop :=
  match k with
  | FExact => seen = written
  | FNorm N => map N seen = map N written
  | FRewrite f => seen = f written
  | FFree => True
  end.

(** A value policy [P] before the step becomes [P'] after it. *)
Definition VKeeps (T : list bytes -> list bytes -> Prop) (P P' : list bytes -> Prop) : Prop :=
  forall a b, T a b -> P b -> P' a.

Theorem exact_keeps P : VKeeps (fk_rel FExact) P P.
Proof. intros a b E H. cbn in E. subst. exact H. Qed.

Theorem norm_keeps N (Q : list bytes -> Prop) :
  VKeeps (fk_rel (FNorm N)) (fun b => Q (map N b)) (fun a => Q (map N a)).
Proof. intros a b E H. cbn in E. rewrite E. exact H. Qed.

(** Rewriting: the back-end policy may differ from the front-end one; it
    has to hold of the rewritten value. *)
Theorem rewrite_keeps_iff f P P' :
  VKeeps (fk_rel (FRewrite f)) P P' <-> (forall b, P b -> P' (f b)).
Proof.
  split.
  - intros K b H. exact (K (f b) b eq_refl H).
  - intros H a b E Hb. cbn in E. subst. exact (H b Hb).
Qed.

(** No contract: only a policy that holds of every value is kept. *)
Theorem free_keeps_iff P P' : (exists b, P b) -> (VKeeps (fk_rel FFree) P P' <-> forall a, P' a).
Proof.
  intros [b Hb]. split.
  - intros K a. exact (K a b I Hb).
  - intros H a _ _ _. exact (H a).
Qed.

(** Composition: [IPCompose.comp T2 T1] is "step 1 by [T1], then step 2
    by [T2]". *)
Theorem fk_comp_exact_l (T : list bytes -> list bytes -> Prop) a c : IPCompose.comp (fk_rel FExact) T a c <-> T a c.
Proof. split; [intros (b & E & H); cbn in E; subst; exact H|intros H; exists a; split; [reflexivity|exact H]]. Qed.

Theorem fk_comp_exact_r (T : list bytes -> list bytes -> Prop) a c : IPCompose.comp T (fk_rel FExact) a c <-> T a c.
Proof. split; [intros (b & H & E); cbn in E; subst; exact H|intros H; exists c; split; [exact H|reflexivity]]. Qed.

Theorem fk_comp_rewrite f g a c :
  IPCompose.comp (fk_rel (FRewrite g)) (fk_rel (FRewrite f)) a c <-> fk_rel (FRewrite (fun x => g (f x))) a c.
Proof.
  cbn. split; [intros (b & -> & ->); reflexivity|intros ->; exists (f c); split; reflexivity].
Qed.

Theorem fk_comp_norm N a c :
  IPCompose.comp (fk_rel (FNorm N)) (fk_rel (FNorm N)) a c -> fk_rel (FNorm N) a c.
Proof. cbn. intros (b & E1 & E2). congruence. Qed.

Theorem fk_comp_free (T : list bytes -> list bytes -> Prop) a c : IPCompose.comp (fk_rel FFree) T a c -> fk_rel FFree a c.
Proof. intros _. exact I. Qed.

(** ** PS65: field-aware relays *)

Definition fval (n : bytes) (w : qwrite) : list bytes := field_values n (qw_fs w).
Definition svals (n : bytes) (v : fview) : list bytes := field_values n (TwoHop.seen_fields v).

Record frelay := mkFRelay {
  fr_be : TwoHop.fbackend;
  fr_R : list field -> list field -> Prop;
  fr_fuel : nat;
  fr_rw : fview -> qwrite }.

Definition fhop (r : frelay) : PSCompose.hop qwrite qwrite :=
  fun ws => map (fr_rw r) (fwire (fr_be r) (fr_fuel r) ws).

Section Relay.
Variable W : qwrite -> Prop.

(** Local correctness: faithful reader on [W]; the writer keeps the view
    of what it read. *)
Definition FCertified (r : frelay) : Prop :=
  TwoHop.ffaithful_on W (fr_R r) (fr_be r) /\
  forall v w, W w -> sees (fr_R r) v w -> qw_view (fr_rw r v) = fproj v.

(** Interface: what it writes stays in [W]. *)
Definition FIfaceOK (r : frelay) : Prop := forall v w, W w -> sees (fr_R r) v w -> W (fr_rw r v).

(** The field contract for name [n]. *)
Definition FContract (n : bytes) (T : list bytes -> list bytes -> Prop) (r : frelay) : Prop :=
  forall v w, W w -> sees (fr_R r) v w -> T (fval n (fr_rw r v)) (fval n w).

Definition FRel (n : bytes) (T : list bytes -> list bytes -> Prop) (w' w : qwrite) : Prop :=
  qw_view w' = qw_view w /\ T (fval n w') (fval n w).

Lemma fhop_prefix r ws :
  TwoHop.ffaithful_on W (fr_R r) (fr_be r) -> Forall W ws ->
  exists k, k <= length ws /\
    Forall2 (fun w' w => exists v, sees (fr_R r) v w /\ w' = fr_rw r v) (fhop r ws) (firstn k ws).
Proof.
  intros F H. destruct (TwoHop.fbe_stream_prefix W _ _ (fr_fuel r) ws F H) as (k & Hk & G).
  exists k. split; [exact Hk|]. unfold fhop, fwire. clear Hk. induction G; constructor; eauto.
Qed.

Theorem frelay_integ r n T :
  FCertified r -> FContract n T r -> PSCompose.Integ W (FRel n T) (fhop r).
Proof.
  intros [F Pv] C ws H. destruct (fhop_prefix r ws F H) as (k & Hk & G).
  exists k. split; [exact Hk|].
  assert (Hf := PSCompose.forall_firstn W k ws H). clear Hk H.
  induction G as [|w' w l l' (v & S & ->) _ IH]; constructor.
  - inversion Hf; subst. split; [rewrite (Pv v w); [exact (sees_proj _ v w S)|..]|apply C]; assumption.
  - inversion Hf; subst. apply IH. assumption.
Qed.

Theorem frelay_outputs r :
  TwoHop.ffaithful_on W (fr_R r) (fr_be r) -> FIfaceOK r -> PSCompose.Outputs W W (fhop r).
Proof.
  intros F O ws H. destruct (fhop_prefix r ws F H) as (k & _ & G).
  assert (Hf := PSCompose.forall_firstn W k ws H). clear H.
  induction G as [|w' w l l' (v & S & ->) _ IH]; constructor.
  - inversion Hf; subst. exact (O v w H1 S).
  - inversion Hf; subst. apply IH. assumption.
Qed.

(** ** PS68: a finite chain, each relay with its own contract *)

Fixpoint tcomp (Ts : list (list bytes -> list bytes -> Prop)) : list bytes -> list bytes -> Prop :=
  match Ts with [] => eq | T :: Ts' => IPCompose.comp (tcomp Ts') T end.

Definition FChainOK (n : bytes) (rs : list (frelay * (list bytes -> list bytes -> Prop))) : Prop :=
  Forall (fun rt => FCertified (fst rt) /\ FIfaceOK (fst rt) /\ FContract n (snd rt) (fst rt)) rs.

Theorem fchain_integ n rs :
  FChainOK n rs ->
  PSCompose.Integ W (FRel n (tcomp (map snd rs))) (PSCompose.run (map fhop (map fst rs))) /\
  PSCompose.Outputs W W (PSCompose.run (map fhop (map fst rs))).
Proof.
  induction 1 as [|[r T] rs (C & O & K) _ [IH OH]]; cbn [map fst snd tcomp PSCompose.run].
  - split; [|intros ms H; exact H].
    intros ms _. exists (length ms). split; [lia|]. rewrite firstn_all.
    induction ms; constructor; [split; reflexivity|assumption].
  - split; [|exact (PSCompose.outputs_comp W W W _ _ (frelay_outputs r (proj1 C) O) OH)].
    assert (I := PSCompose.integ_comp W W (FRel n T) (FRel n (tcomp (map snd rs))) (fhop r)
                   (PSCompose.run (map fhop (map fst rs))) (frelay_integ r n T C K) (frelay_outputs r (proj1 C) O) IH).
    refine (PSCompose.integ_rel_mono _ _ _ _ _ _ _ I).
    intros a c (b & [E1 T1] & [E2 T2]). split; [congruence|]. exists (fval n b). split; assumption.
Qed.

(** The final reader's own contract for [n]. *)
Definition RContract (n : bytes) (Tr : list bytes -> list bytes -> Prop) (R : list field -> list field -> Prop) : Prop :=
  forall fs fs', R fs fs' -> Tr (field_values n fs) (field_values n fs').

Definition E2E (n : bytes) (Tr T : list bytes -> list bytes -> Prop) (o : fview) (w : qwrite) : Prop :=
  fproj o = qw_view w /\ IPCompose.comp Tr T (svals n o) (fval n w).

Theorem http_field_chain n rs (be : TwoHop.fbackend) R Tr fuel :
  FChainOK n rs -> TwoHop.ffaithful_on W R be -> RContract n Tr R ->
  PSCompose.Integ W (E2E n Tr (tcomp (map snd rs)))
    (fun ws => fwire be fuel (PSCompose.run (map fhop (map fst rs)) ws)).
Proof.
  intros C F RC. destruct (fchain_integ n rs C) as [I O].
  assert (J := PSCompose.integ_comp W W _ (sees R) _ (fwire be fuel) I O (fwire_integ W R be fuel F)).
  refine (PSCompose.integ_rel_mono _ _ _ _ _ _ _ J).
  intros o w (w' & S & [E T]). split; [rewrite (sees_proj R o w' S); exact E|].
  exists (fval n w'). split; [|exact T]. apply RC. exact (TwoHop.sees_fields R o w' S).
Qed.

(** ** PS67: end-to-end value policies *)

Theorem field_policy n rs be R Tr fuel (P P' : list bytes -> Prop) :
  FChainOK n rs -> TwoHop.ffaithful_on W R be -> RContract n Tr R ->
  VKeeps (IPCompose.comp Tr (tcomp (map snd rs))) P P' ->
  PSCompose.PolicyPres W (fun w => P (fval n w)) (fun o => P' (svals n o))
    (fun ws => fwire be fuel (PSCompose.run (map fhop (map fst rs)) ws)).
Proof.
  intros C F RC K. apply (PSCompose.integ_policy_on _ _ W (E2E n Tr (tcomp (map snd rs)))).
  - exact (http_field_chain n rs be R Tr fuel C F RC).
  - intros o w _ [_ T] Hp. exact (K _ _ T Hp).
Qed.

End Relay.

(** ** PS66: Host *)

(** The readers' contracts. *)
Theorem spec_reader_norm n : RContract n (fk_rel (FNorm sq)) fs_sim.
Proof. intros fs fs' H. exact (TwoHop.fs_sim_values n fs fs' H). Qed.

Theorem ngx_reader_exact n : forallb alnum_dash n = true -> RContract n (fk_rel FExact) TwoHop.nview_rel.
Proof. intros Hn fs fs' H. unfold TwoHop.nview_rel in H. subst. exact (TwoHop.nview_values n fs' Hn). Qed.

Theorem ngx_reader_hides n fs : forallb alnum_dash n = false -> field_values n (nview fs) = [].
Proof. apply TwoHop.nview_hides. Qed.

(** The write class: [qw_ok_ctl], and the Host value can be written as a
    field line ([field_ok], what [Pair.ngx_fwd_ok] asks of a Host). *)
Definition WH (w : qwrite) : Prop := qw_ok_ctl w /\ field_ok (host_hdr (TwoHop.w_host w)) = true.

Lemma host_ok_one fs : host_ok 1 fs = true ->
  field_values s_host fs = [hd [] (field_values s_host fs)] /\ matchb host_value (hd [] (field_values s_host fs)) = true.
Proof.
  unfold host_ok. rewrite !andb_true_iff. intros [[_ Hk] Hall].
  destruct (field_values s_host fs) as [|h [|h' hs]]; cbn in Hk; try discriminate.
  cbn in Hall |- *. rewrite andb_true_r in Hall. auto.
Qed.

Lemma qser_ok_ctl_parts m t fs :
  qser_ok_ctl m t fs = true ->
  matchb method_r m = true /\ matchb request_target t = true /\ target_ok strict m t = true /\
  negb (bytes_eqb m s_CONNECT) = true /\ host_ok 1 fs = true.
Proof. unfold qser_ok_ctl. intros H. rewrite !andb_true_iff in H. tauto. Qed.

(** The Host the relay read: up to [sq], which a Host value does not change. *)
Definition rhost (v : fview) : bytes := sq (TwoHop.v_host v).

(** nginx writer forwarding the Host of the request it read ("Host $host"),
    no other client field, Content-Length framing. *)
Definition rw_hfwd (v : fview) : qwrite :=
  match v with (m, t, _, b) => ngx_fwd (rhost v) true (fun b => [b]) m t [] false b end.

(** nginx writer with a configured Host. *)
Definition rw_hset (hostv : bytes) (v : fview) : qwrite :=
  match v with (m, t, _, b) => ngx_fwd hostv true (fun b => [b]) m t [] false b end.

Lemma ngx_fwd_host h m t b : fval s_host (ngx_fwd h true (fun b => [b]) m t [] false b) = [h].
Proof. reflexivity. Qed.

(** What a Host-preserving reader relation gives about [rhost]. *)
Definition HostSeen (R : list field -> list field -> Prop) : Prop :=
  forall v w, qw_ok_ctl w -> sees R v w -> rhost v = TwoHop.w_host w.

Lemma host_seen_spec : HostSeen fs_sim.
Proof. intros v w H S. exact (TwoHop.sees_host_spec v w H S). Qed.

Lemma host_seen_ngx : HostSeen TwoHop.nview_rel.
Proof.
  intros v w H S. unfold rhost. rewrite (TwoHop.sees_host_ngx v w S). exact (TwoHop.qw_ok_ctl_host w H).
Qed.

Lemma ngx_fwd_wh h m t b :
  field_ok (host_hdr h) = true -> matchb host_value h = true ->
  matchb method_r m = true -> matchb request_target t = true -> target_ok strict m t = true ->
  negb (bytes_eqb m s_CONNECT) = true ->
  WH (ngx_fwd h true (fun b => [b]) m t [] false b) /\
  qw_view (ngx_fwd h true (fun b => [b]) m t [] false b) = (m, t, b).
Proof.
  intros Hf Hv H1 H2 H3 H4.
  destruct (ngx_fwd_is_qser h true (fun b => [b]) m t [] false b) as (Q & Em & Et & Eb).
  { unfold ngx_fwd_ok. rewrite H1, H2, H3, H4, Hf, Hv. reflexivity. }
  { discriminate. }
  split; [split; [exact (qw_ok_ctl_wider _ Q)|]|].
  - unfold TwoHop.w_host. change (field_values s_host (qw_fs (ngx_fwd h true (fun b => [b]) m t [] false b)))
      with (fval s_host (ngx_fwd h true (fun b => [b]) m t [] false b)). rewrite ngx_fwd_host. exact Hf.
  - reflexivity.
Qed.

Definition hfwd_relay (be : TwoHop.fbackend) (R : list field -> list field -> Prop) (fuel : nat) : frelay :=
  mkFRelay be R fuel rw_hfwd.

Definition hset_relay (be : TwoHop.fbackend) (R : list field -> list field -> Prop) (fuel : nat) (hostv : bytes) : frelay :=
  mkFRelay be R fuel (rw_hset hostv).

Section HostRelays.
Variables (be : TwoHop.fbackend) (R : list field -> list field -> Prop) (fuel : nat).
Hypothesis Hf : TwoHop.ffaithful_on qw_ok_ctl R be.
Hypothesis Hs : HostSeen R.

Lemma ffaithful_wh : TwoHop.ffaithful_on WH R be.
Proof. destruct Hf as [N F]. split; [exact N|]. intros w y [Hw _]. exact (F w y Hw). Qed.

Lemma wh_parts v w : WH w -> sees R v w ->
  exists m t fs b, v = (m, t, fs, b) /\ m = qw_m w /\ t = qw_t w /\ b = qw_body w /\
    field_ok (host_hdr (rhost v)) = true /\ matchb host_value (rhost v) = true /\
    matchb method_r m = true /\ matchb request_target t = true /\ target_ok strict m t = true /\
    negb (bytes_eqb m s_CONNECT) = true /\ fval s_host w = [rhost v].
Proof.
  intros [Hw Hfo] S. pose proof (Hs v w Hw S) as Eh.
  destruct Hw as (_ & Hq & _). destruct (qser_ok_ctl_parts _ _ _ Hq) as (H1 & H2 & H3 & H4 & H5).
  destruct (host_ok_one _ H5) as [E1 Hv].
  destruct v as [[[m t] fs] b]. destruct S as (-> & -> & _ & ->).
  exists (qw_m w), (qw_t w), fs, (qw_body w). rewrite Eh.
  do 4 (split; [reflexivity|]). split; [exact Hfo|]. split; [exact Hv|].
  do 4 (split; [assumption|]). exact E1.
Qed.

Theorem hfwd_ok :
  FCertified WH (hfwd_relay be R fuel) /\ FIfaceOK WH (hfwd_relay be R fuel) /\
  FContract WH s_host (fk_rel FExact) (hfwd_relay be R fuel).
Proof.
  split; [split; [exact ffaithful_wh|]|split]; intros v w H S; cbn [fr_rw hfwd_relay fr_R] in *;
    destruct (wh_parts v w H S) as (m & t & fs & b & -> & _ & _ & _ & Hfo & Hv & H1 & H2 & H3 & H4 & Ew);
    destruct (ngx_fwd_wh _ m t b Hfo Hv H1 H2 H3 H4) as [Wo Vo]; unfold rw_hfwd.
  - exact Vo.
  - exact Wo.
  - cbn [fk_rel]. rewrite ngx_fwd_host, Ew. reflexivity.
Qed.

Theorem hset_ok hostv : field_ok (host_hdr hostv) = true -> matchb host_value hostv = true ->
  FCertified WH (hset_relay be R fuel hostv) /\ FIfaceOK WH (hset_relay be R fuel hostv) /\
  FContract WH s_host (fk_rel (FRewrite (fun _ => [hostv]))) (hset_relay be R fuel hostv).
Proof.
  intros Hfo Hv.
  split; [split; [exact ffaithful_wh|]|split]; intros v w H S; cbn [fr_rw hset_relay fr_R] in *;
    destruct (wh_parts v w H S) as (m & t & fs & b & -> & _ & _ & _ & _ & _ & H1 & H2 & H3 & H4 & _);
    destruct (ngx_fwd_wh _ m t b Hfo Hv H1 H2 H3 H4) as [Wo Vo]; unfold rw_hset.
  - exact Vo.
  - exact Wo.
  - cbn [fk_rel]. apply ngx_fwd_host.
Qed.

End HostRelays.

(** The end-to-end Host policy through Host-forwarding relays and an RFC
    reader: a policy on the [sq]-normalized Host value, checked on every
    forwarded request, holds for every request read.  A Host value has
    no SP run, so [sq] does not change it. *)
Theorem host_policy_hfwd (hops : list (TwoHop.fbackend * (list field -> list field -> Prop) * nat)) q fuel
    (Q : list bytes -> Prop) :
  Forall (fun x => TwoHop.ffaithful_on qw_ok_ctl (snd (fst x)) (fst (fst x)) /\ HostSeen (snd (fst x))) hops ->
  PSCompose.PolicyPres WH (fun w => Q (map sq (fval s_host w))) (fun o => Q (map sq (svals s_host o)))
    (fun ws => fwire (TwoHop.fbe_spec q) fuel
       (PSCompose.run (map fhop (map fst (map (fun x => (hfwd_relay (fst (fst x)) (snd (fst x)) (snd x), fk_rel FExact)) hops))) ws)).
Proof.
  intros H. set (rs := map (fun x => (hfwd_relay (fst (fst x)) (snd (fst x)) (snd x), fk_rel FExact)) hops).
  assert (C : FChainOK WH s_host rs).
  { unfold rs. induction H as [|x hs [F S] _ IH]; constructor; [|exact IH]. cbn [fst snd].
    exact (hfwd_ok (fst (fst x)) (snd (fst x)) (snd x) F S). }
  apply (field_policy WH s_host rs (TwoHop.fbe_spec q) fs_sim (fk_rel (FNorm sq)) fuel (fun l => Q (map sq l)) (fun l => Q (map sq l))); [exact C| |apply spec_reader_norm|].
  - apply (ffaithful_wh _ _ (TwoHop.ffaithful_spec q)).
  - assert (Ex : forall Ts, Forall (fun T => T = fk_rel FExact) Ts -> forall a c, tcomp Ts a c -> a = c).
    { induction 1 as [|T Ts ET _ IH]; intros a c Hc; [exact Hc|]. cbn in Hc. subst T.
      destruct Hc as (b & H1 & H2). cbn in H2. subst. exact (IH a c H1). }
    assert (Hx : Forall (fun T => T = fk_rel FExact) (map snd rs)).
    { unfold rs. rewrite map_map. clear. induction hops; constructor; auto. }
    intros a c (b & Hn & Hb) Hp. rewrite (Ex _ Hx b c Hb) in Hn. cbn in Hn. rewrite Hn. exact Hp.
Qed.

(** ** PS69: a non-empty reference chain *)

Lemma wh_wq_a : WH (wq h_a).
Proof. split; [apply qw_ok_ctl_wider, wq_ok_a|vm_compute; reflexivity]. Qed.

Definition host_rs : list (frelay * (list bytes -> list bytes -> Prop)) :=
  [(hfwd_relay (TwoHop.fbe_spec strict) fs_sim 2, fk_rel FExact);
   (hfwd_relay (TwoHop.fbe_ngx 4096) TwoHop.nview_rel 2, fk_rel FExact)].

Theorem host_chain_nonempty :
  FChainOK WH s_host host_rs /\ WH (wq h_a) /\
  map (svals s_host) (fwire (TwoHop.fbe_spec strict) 2 (PSCompose.run (map fhop (map fst host_rs)) [wq h_a])) = [[h_a]] /\
  map fproj (fwire (TwoHop.fbe_spec strict) 2 (PSCompose.run (map fhop (map fst host_rs)) [wq h_a])) = [qw_view (wq h_a)].
Proof.
  split; [|split; [exact wh_wq_a|split; vm_compute; reflexivity]].
  constructor; [|constructor; [|constructor]]; cbn [fst snd].
  - exact (hfwd_ok _ _ 2 (TwoHop.ffaithful_spec strict) host_seen_spec).
  - exact (hfwd_ok _ _ 2 (TwoHop.ffaithful_ngx 4096) host_seen_ngx).
Qed.
