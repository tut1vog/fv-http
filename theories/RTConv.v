(** * RT-II: the gateway's conversions keep what HCC-X compares

    The gateway of [RTSys] converts with [RefBridge].  For every request
    section that [up_of] takes and every response that [down_of] takes, the
    message written on the other hop stands to the message read in HCC-X
    v0.1's own relation [fwd1]: same role, method or status, content, the
    same target identity, and every end-to-end field with its values.

    One premise is left, and it is not the gateway's: [plain_hop], that the
    message read carries none of the fields Trailer, Proxy-Authenticate
    and Proxy-Authentication-Info.  [RefBridge.regular] drops them, which
    RFC 9110 allows (§6.6.2, §11.7), but [fwd1] names what a proxy may
    remake by the table of requests ([HFProxy.remade_req]) in both
    directions, so that it calls the loss a change of meaning
    ([auth_info_dropped]).  The conversion is lawful by HF's own table of
    responses ([remade_resp]).  HCC-X is not changed here; see
    [docs/rt-ii.md]. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HFUri RSer RCore5 SFinal XOneView XOneH1Ex XTwo H2Resp RTSys.
From FvHttp Require HFSyntax HFAuth RHop4 RField5 SNField SNTarget HFProxy H1Ser H2Msg H2Enc XRun XOneH13 RefBridge HFTargetUri HFResource HFOrigin RefH2Run RefH2App RefH2Watch RefServer HFMethod HFH2Fields RefH2Message RefH2Wire Conditional.
Import ListNotations String.StringSyntax.
Local Abbreviation U := HFUri.B.

(** ** Fields *)
Definition dropped : list bytes := [U "trailer"; U "proxy-authenticate"; U "proxy-authentication-info"].
Definition plain_hop (fs : list field) : bool := forallb (fun f => negb (SNField.memb (lower (fst f)) dropped)) fs.
Lemma lower_twice n : lower (lower n) = lower n.
Proof. unfold lower. rewrite map_map. apply map_ext. intros c. now destruct c. Qed.
Lemma plain_none fs n : plain_hop fs = true -> SNField.memb n dropped = true -> field_values n fs = [].
Proof.
  intros P M. unfold plain_hop in P. rewrite forallb_forall in P. unfold field_values. replace (filter _ fs) with (@nil field); [reflexivity|]. symmetry.
  induction fs as [|f fs IH]; [reflexivity|]. cbn [filter]. destruct (bytes_eqb (lower (fst f)) n) eqn:E; [|apply IH; intros x I; apply P; now right].
  apply bytes_eqb_eq in E. specialize (P f (or_introl eq_refl)). now rewrite E, M in P.
Qed.
(** An end-to-end name that is not one of the three is not dropped. *)
Lemma hop_end opts n : SNField.e2e opts n = true -> RefBridge.hop opts n = true -> SNField.memb n dropped = true.
Proof.
  unfold SNField.e2e, RefBridge.hop. rewrite !andb_true_iff, !negb_true_iff. intros [[O K] R] H.
  rewrite !orb_true_iff in H. destruct H as [[H|H]|H].
  - exfalso. unfold H2Msg.conn_specific in H. rewrite !orb_true_iff, !bytes_eqb_eq in H. destruct H as [[[[-> | ->]| ->]| ->]| ->]; vm_compute in K, R; discriminate.
  - unfold SNField.memb in O. congruence.
  - cbn [existsb] in H. rewrite !orb_true_iff, !bytes_eqb_eq in H. destruct H as [->|[->|[->|[->|[->|[->|[->|H]]]]]]]; try discriminate; try reflexivity; vm_compute in K, R; discriminate.
Qed.
Lemma regular_values fs n : plain_hop fs = true -> SNField.e2e (RField5.opts_of fs) n = true -> field_values n (RefBridge.regular fs) = field_values n fs.
Proof.
  intros P E. unfold RefBridge.regular. change (conn_options fs) with (RField5.opts_of fs). generalize dependent (RField5.opts_of fs). intros opts E.
  destruct (SNField.memb n dropped) eqn:M.
  - rewrite (plain_none _ _ P M). unfold field_values. replace (filter _ (filter _ _)) with (@nil field); [reflexivity|]. symmetry. pose proof (plain_none _ _ P M) as Z. unfold field_values in Z. apply map_eq_nil in Z.
    clear P. induction fs as [|f fs IH]; [reflexivity|]. cbn [filter map] in *. destruct (bytes_eqb (lower (fst f)) n) eqn:Q; [discriminate|].
    destruct (negb _); cbn [filter fst]; rewrite ?lower_twice, ?Q; exact (IH Z).
  - clear P. unfold field_values. induction fs as [|f fs IH]; [reflexivity|]. cbn [filter map fst]. destruct (bytes_eqb (lower (fst f)) n) eqn:Q.
    + pose proof Q as Q'. apply bytes_eqb_eq in Q'. rewrite Q'. destruct (RefBridge.hop opts n) eqn:H; [rewrite (hop_end _ _ E H) in M; discriminate|]. cbn [negb filter fst].
      rewrite <- Q', lower_twice, Q'. rewrite (proj2 (bytes_eqb_eq n n) eq_refl). cbn [map snd]. now rewrite IH.
    + destruct (negb _); cbn [filter fst]; rewrite ?lower_twice, ?Q; exact IH.
Qed.
Lemma regular_kept fs : plain_hop fs = true -> RField5.fkept (RField5.opts_of fs) fs (RefBridge.regular fs).
Proof. intros P n E. apply SNField.fkeep_eq. now apply regular_values. Qed.
Lemma kept_more opts fs gs hs : Forall (fun f => SNField.memb (lower (fst f)) HFProxy.remade_req = true) hs -> RField5.fkept opts fs gs -> RField5.fkept opts fs (hs ++ gs).
Proof.
  intros H K n E. specialize (K n E). unfold SNField.FKeep in *. assert (V : field_values n (hs ++ gs) = field_values n gs); [|now rewrite V].
  unfold field_values. rewrite filter_app, map_app. change (map snd (filter _ hs)) with (field_values n hs). now rewrite (fv_remade opts n hs H E).
Qed.

(** ** Responses *)
Lemma split_none st fs st' l : split_status true st fs = Some (st', l) -> l = fs /\ st' = st /\ regular fs = fs.
Proof.
  revert st st' l. induction fs as [|[n v] fs IH]; intros st st' l; cbn [split_status]; [intros [= <- <-]; auto|].
  destruct (H2Msg.is_pseudo n) eqn:P; [discriminate|]. destruct (split_status true st fs) as [[s r]|] eqn:E; [|discriminate]. intros [= <- <-]. destruct (IH _ _ _ E) as (-> & -> & R).
  split; [reflexivity|]. split; [reflexivity|]. unfold regular in *. cbn [filter]. unfold pseudo at 1. cbn [fst]. replace (match n with c :: _ => Byte.eqb c ":" | [] => false end) with (H2Msg.is_pseudo n) by reflexivity.
  rewrite P. cbn [negb]. now rewrite R.
Qed.
Lemma status_text c : 200 <= c -> c < 600 -> st_bytes c = H1Ser.dec c /\ exists a l, st_bytes c = a :: l /\ Byte.eqb a "1" = false.
Proof.
  intros A B. assert (T : forallb (fun c => bytes_eqb (st_bytes c) (H1Ser.dec c) && match st_bytes c with a :: _ => negb (Byte.eqb a "1") | [] => false end) (seq 200 400) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in T. specialize (T c ltac:(apply in_seq; lia)). apply andb_true_iff in T as [T1 T2]. apply bytes_eqb_eq in T1. split; [exact T1|].
  destruct (st_bytes c) as [|a l]; [discriminate|]. exists a, l. split; [reflexivity|]. now apply negb_true_iff.
Qed.
(** What [down_of] writes. *)
Theorem down_is m r fs b : down_of m r = Some (fs, b) ->
  fs = (U ":status", st_bytes (rsp_status r)) :: RefBridge.regular (rsp_fields r) /\ b = rsp_body r /\ rsp_trailers r = [] /\ 200 <= rsp_status r < 600 /\ RefBridge.simple m = true /\ no_content m (rsp_status r) = false /\
  regular (RefBridge.regular (rsp_fields r)) = RefBridge.regular (rsp_fields r).
Proof.
  unfold down_of, RefBridge.answer1. destruct (_ =? 1); [|discriminate]. unfold RefBridge.answer_of. destruct (_ && _) eqn:G; [|discriminate]. rewrite !andb_true_iff in G. destruct G as [[[[[G1 G2] G3] G4] _] G6].
  apply Nat.leb_le in G2. apply Nat.ltb_lt in G3. unfold RefBridge.to23r. cbn [RefBridge.status RefBridge.lines RefBridge.payload].
  destruct (accept_resp _ _ _ _ _) as [p|] eqn:A; [|discriminate]. intros [= <- <-]. split; [reflexivity|]. split; [reflexivity|]. split; [now destruct (rsp_trailers r)|].
  split; [lia|]. split; [exact G1|]. split; [now apply negb_true_iff|]. unfold accept_resp, project_resp in A. cbn [existsb] in A. cbn [split_status] in A.
  change (H2Msg.is_pseudo status_name) with true in A. change (bytes_eqb status_name status_name) with true in A. cbn iota in A.
  assert (K : forall l st, split_status false st l = Some (st, l) \/ split_status false st l = None \/ True) by auto. clear K.
  destruct (split_status false _ _) as [[st rg]|] eqn:S; [|discriminate]. revert S. generalize (RefBridge.regular (rsp_fields r)). intros l S.
  destruct l as [|[n v] l]; [reflexivity|]. cbn [split_status] in S. destruct (H2Msg.is_pseudo n) eqn:P.
  - destruct (bytes_eqb n status_name); discriminate S.
  - destruct (split_status true _ l) as [[s z]|] eqn:E; [|discriminate]. destruct (split_none _ _ _ _ E) as (_ & _ & R). unfold regular in *. cbn [filter]. unfold pseudo at 1. cbn [fst].
    replace (match n with c :: _ => Byte.eqb c ":" | [] => false end) with (H2Msg.is_pseudo n) by reflexivity. rewrite P. cbn [negb]. now rewrite R.
Qed.
Theorem rsp_kept m r fs b : down_of m r = Some (fs, b) -> plain_hop (rsp_fields r) = true -> fwd1 (h1rsp r) (fnview fs b []) /\ XRun.interim_fs fs = false.
Proof.
  intros D P. destruct (down_is _ _ _ _ D) as (-> & -> & T & [L1 L2] & _ & _ & R). destruct (status_text _ L1 L2) as (E & a & l & E1 & E2).
  assert (F : regular ((U ":status", st_bytes (rsp_status r)) :: RefBridge.regular (rsp_fields r)) = RefBridge.regular (rsp_fields r)) by exact R.
  split; [|unfold XRun.interim_fs, XRun.lookup; cbn [find fst]; change (bytes_eqb (U ":status") (U ":status")) with true; cbn iota; cbn [snd]; now rewrite E1].
  unfold h1rsp, fnview. rewrite F, T. replace (rsp_status r <? 200) with false by (symmetry; apply Nat.ltb_ge; exact L1).
  split; [reflexivity|]. split; [intros x y [= <-] Y; cbn in Y; congruence|]. split; [intros x y X; discriminate X|]. split; [intros x y [= <-] [= <-]; now apply regular_kept|].
  split; [intros x y [= <-] [= <-]; reflexivity|]. intros x y _ [= <-]. now left.
Qed.

(** ** Requests *)
Lemma split_heads fs : forall sr p p' l, H2Msg.split_pseudo sr p fs = Some (p', l) -> l = regular fs /\
  (forall v, H2Msg.ps_method p' = Some v -> H2Msg.ps_method p = Some v \/ H2Msg.ps_method p = None /\ XRun.lookup (U ":method") fs = Some v) /\
  (forall v, H2Msg.ps_scheme p' = Some v -> H2Msg.ps_scheme p = Some v \/ H2Msg.ps_scheme p = None /\ XRun.lookup (U ":scheme") fs = Some v) /\
  (forall v, H2Msg.ps_authority p' = Some v -> H2Msg.ps_authority p = Some v \/ H2Msg.ps_authority p = None /\ XRun.lookup (U ":authority") fs = Some v) /\
  (forall v, H2Msg.ps_path p' = Some v -> H2Msg.ps_path p = Some v \/ H2Msg.ps_path p = None /\ XRun.lookup (U ":path") fs = Some v).
Proof.
  assert (L : forall n f fs, bytes_eqb (fst f) n = false -> XRun.lookup n (f :: fs) = XRun.lookup n fs) by (intros n f l E; unfold XRun.lookup; cbn [find]; now rewrite E).
  assert (H : forall n v fs, XRun.lookup n ((n, v) :: fs) = Some v) by (intros n v l; unfold XRun.lookup; cbn [find fst]; now rewrite (proj2 (bytes_eqb_eq n n) eq_refl)).
  induction fs as [|[n v] fs IH]; intros sr p p' l; cbn [H2Msg.split_pseudo]; [intros [= <- <-]; repeat split; auto|].
  destruct (H2Msg.is_pseudo n) eqn:P.
  - assert (R : regular ((n, v) :: fs) = regular fs) by (unfold regular; cbn [filter]; unfold pseudo at 1; cbn [fst]; replace (match n with c :: _ => Byte.eqb c ":" | [] => false end) with (H2Msg.is_pseudo n) by reflexivity; now rewrite P).
    destruct sr; [discriminate|]. unfold H2Msg.pkind_of.
    destruct (bytes_eqb n (H2Msg.pname H2Msg.PkMethod)) eqn:E1; [apply bytes_eqb_eq in E1 as ->|destruct (bytes_eqb n (H2Msg.pname H2Msg.PkScheme)) eqn:E2; [apply bytes_eqb_eq in E2 as ->|destruct (bytes_eqb n (H2Msg.pname H2Msg.PkAuthority)) eqn:E3; [apply bytes_eqb_eq in E3 as ->|destruct (bytes_eqb n (H2Msg.pname H2Msg.PkPath)) eqn:E4; [apply bytes_eqb_eq in E4 as ->|discriminate]]]];
      destruct p as [[?|] [?|] [?|] [?|]]; cbn [H2Msg.ps_add]; try discriminate; intros S; destruct (IH _ _ _ _ S) as (E & A & B & C & D); cbn [H2Msg.ps_method H2Msg.ps_scheme H2Msg.ps_authority H2Msg.ps_path] in *;
      (split; [exact (eq_trans E (eq_sym R))|]); clear E R;
      repeat split; intros w W;
      first [destruct (A _ W) as [X|[X Y]] | destruct (B _ W) as [X|[X Y]] | destruct (C _ W) as [X|[X Y]] | destruct (D _ W) as [X|[X Y]]]; first [discriminate X|injection X as <-; right; split; [reflexivity|apply H]|left; exact X|right; split; [reflexivity|rewrite L by reflexivity; exact Y]].
  - assert (R : regular ((n, v) :: fs) = (n, v) :: regular fs) by (unfold regular; cbn [filter]; unfold pseudo at 1; cbn [fst]; replace (match n with c :: _ => Byte.eqb c ":" | [] => false end) with (H2Msg.is_pseudo n) by reflexivity; now rewrite P).
    destruct (H2Msg.split_pseudo true p fs) as [[q z]|] eqn:S; [|discriminate]. intros [= <- <-]. destruct (IH _ _ _ _ S) as (-> & A & B & C & D).
    assert (N : forall k, bytes_eqb n (H2Msg.pname k) = false) by (intros k; destruct (bytes_eqb n (H2Msg.pname k)) eqn:E; [|reflexivity]; apply bytes_eqb_eq in E as ->; now destruct k).
    split; [exact (eq_sym R)|].
    split; [intros w W; rewrite L by exact (N H2Msg.PkMethod); exact (A _ W)|]. split; [intros w W; rewrite L by exact (N H2Msg.PkScheme); exact (B _ W)|].
    split; [intros w W; rewrite L by exact (N H2Msg.PkAuthority); exact (C _ W)|intros w W; rewrite L by exact (N H2Msg.PkPath); exact (D _ W)].
Qed.
(** What [up_of] writes. *)
Theorem up_is fs b u q : up_of fs b = Some (u, q) -> exists m a t, q = RefBridge.pack1 (RefBridge.Query m s_http a t (RefBridge.regular (regular fs)) b) /\
  XRun.lookup (U ":method") fs = Some m /\ XRun.lookup (U ":scheme") fs = Some s_http /\ XRun.lookup (U ":authority") fs = Some a /\ XRun.lookup (U ":path") fs = Some t /\
  RefBridge.simple m = true /\ matchb host_value a = true /\ matchb origin_form t = true /\ HFResource.a_host (HFResource.parse_auth a) <> [].
Proof.
  unfold up_of. destruct (H2Msg.accept _ _ _ _) as [p|] eqn:A; [|discriminate]. destruct (RefBridge.collect23 p) as [r|] eqn:C; [|discriminate]. destruct (RefBridge.to1 false r) as [v|] eqn:T; [|discriminate]. intros [= <- <-].
  destruct (RefBridge.to1_sound _ _ _ T) as [Sc _]. unfold H2Msg.accept in A. destruct (H2Msg.project fs [b] []) as [p0|] eqn:Pj; [|discriminate]. destruct (H2Msg.guards _ _ _); [|discriminate]. injection A as ->.
  unfold H2Msg.project in Pj. cbn [existsb] in Pj. destruct (H2Msg.split_pseudo _ _ _) as [[ps l]|] eqn:S; [|discriminate]. destruct (split_heads _ _ _ _ _ S) as (-> & L1 & L2 & L3 & L4).
  destruct (H2Msg.ps_method ps) as [m|]; [|discriminate]. destruct (H2Msg.ps_scheme ps) as [s|]; [|discriminate]. destruct (H2Msg.ps_path ps) as [t|]; [|discriminate]. destruct (H2Msg.path_present _ _); [|discriminate]. injection Pj as <-.
  unfold RefBridge.collect23 in C. cbn [H2Msg.q_authority H2Msg.q_method H2Msg.q_scheme H2Msg.q_path H2Msg.q_fields H2Msg.q_body H2Msg.q_trailers] in C. destruct (H2Msg.ps_authority ps) as [a|]; [|discriminate].
  unfold RefBridge.collect in C. destruct (_ && _) eqn:G; [|discriminate]. injection C as <-. cbn [RefBridge.proto RefBridge.scheme] in Sc. subst s. rewrite !andb_true_iff in G. destruct G as [[[[[[[G1 _] G2] G3] G4] _] _] _].
  exists m, a, t. cbn [concat]. rewrite app_nil_r. split; [reflexivity|].
  destruct (L1 _ eq_refl) as [X|[_ X1]]; [discriminate X|]. destruct (L2 _ eq_refl) as [X|[_ X2]]; [discriminate X|]. destruct (L3 _ eq_refl) as [X|[_ X3]]; [discriminate X|]. destruct (L4 _ eq_refl) as [X|[_ X4]]; [discriminate X|].
  repeat (split; [assumption|]). intros N. now rewrite N in G2.
Qed.

(** *** The target *)
Lemma no_host opts fs : field_values s_host (filter (fun f => negb (RefBridge.hop opts (fst f))) (map (fun f => (lower (fst f), snd f)) fs)) = [].
Proof.
  unfold field_values. induction fs as [|f fs IH]; [reflexivity|]. cbn [map filter fst]. destruct (RefBridge.hop opts (lower (fst f))) eqn:H; cbn [negb filter fst]; [exact IH|].
  destruct (bytes_eqb (lower (lower (fst f))) s_host) eqn:E; [|exact IH]. rewrite lower_twice in E. apply bytes_eqb_eq in E. rewrite E in H. exfalso. clear -H. unfold RefBridge.hop in H. apply orb_false_iff in H as [_ H]. vm_compute in H. discriminate H.
Qed.
Lemma one_target m t a fs cx : HFTargetUri.in_scheme cx = HFResource.Http -> HFTargetUri.in_default cx = None -> field_values s_host fs = [a] ->
  SNTarget.hident cx (m, t, fs, []) = SNTarget.hident XOneH13.cx1 (m, t, [(U "Host", a)], []).
Proof.
  intros S D F.
  assert (T : forall c gs, HFTargetUri.in_scheme c = HFResource.Http -> HFTargetUri.in_default c = None -> field_values s_host gs = [a] -> HFTargetUri.target_of c (SNTarget.hreq (m, t, gs, [])) =
    match HFTargetUri.form_of m t with
    | HFTargetUri.FAbsolute => Some (parse_ref t)
    | HFTargetUri.FAuthority => Some (mkRef (Some (HFResource.scheme_name HFResource.Http)) (Some t) [] None None)
    | HFTargetUri.FAsterisk => match Spec.host_of a with [] => None | _ => Some (mkRef (Some (HFResource.scheme_name HFResource.Http)) (Some a) [] None None) end
    | HFTargetUri.FOrigin => match Spec.host_of a with [] => None | _ => let '(p, qs) := cut x3f t in Some (mkRef (Some (HFResource.scheme_name HFResource.Http)) (Some a) p qs None) end end).
  { intros c gs S' D' F'. unfold HFTargetUri.target_of, HFTargetUri.host_field, HFTargetUri.named_auth. cbn [SNTarget.hreq req_target req_method req_fields]. rewrite F', S', D'. destruct (Spec.host_of a); reflexivity. }
  refine (f_equal (fun o => match o with Some u => HFOrigin.ident_of u | None => None end) _). exact (eq_trans (T cx fs S D F) (eq_sym (T XOneH13.cx1 [(U "Host", a)] eq_refl eq_refl eq_refl))).
Qed.
(** A shape of target that HCC-X may not identify: [SNTarget] reads the
    path "//x" of an OPTIONS as an authority without a path, and takes the
    request for one about the whole server.  The shape is wider than that:
    "//x/y" has it and has an identity.  [origin_named] below has the
    exact condition. *)
Definition slashes (m t : bytes) : bool := bytes_eqb m s_OPTIONS && match t with c :: d :: _ => byte_eqb c x2f && byte_eqb d x2f | _ => false end.
Lemma cut_slash sep r : byte_eqb x2f sep = false -> exists r' o, cut sep (x2f :: r) = (x2f :: r', o) /\ (r = [] -> r' = []) /\ (forall c l, r' = c :: l -> exists l', r = c :: l').
Proof.
  intros N. unfold cut. cbn [split_first]. rewrite N. destruct (split_first sep r) as [[a z]|] eqn:E.
  - exists a, (Some z). split; [reflexivity|]. destruct r as [|d r]; [discriminate|]. split; [discriminate|]. intros c l ->. cbn [split_first] in E. destruct (byte_eqb d sep); [discriminate|]. destruct (split_first sep r) as [[? ?]|]; [|discriminate]. injection E as -> _ _. eauto.
  - exists r, None. split; [reflexivity|]. split; [auto|eauto].
Qed.
Lemma slash_path r : match r with c :: _ => byte_eqb c x2f | [] => false end = false -> is_nil (u_path (parse_ref (x2f :: r))) = false.
Proof.
  intros N. unfold parse_ref. destruct (cut_slash x23 r eq_refl) as (r1 & o1 & -> & _ & A1). destruct (cut_slash x3f r1 eq_refl) as (r2 & o2 & -> & _ & A2).
  assert (N2 : match r2 with c :: _ => byte_eqb c x2f | [] => false end = false) by (destruct r2 as [|c l]; [reflexivity|]; destruct (A2 _ _ eq_refl) as (l1 & ->); destruct (A1 _ _ eq_refl) as (l2 & ->); exact N).
  cbn [split_first]. change (byte_eqb x2f COLON) with false. cbn iota. destruct (split_first COLON r2) as [[s z]|]; cbn iota beta; [change (is_nil (x2f :: s) || has SLASH (x2f :: s)) with true; cbn iota beta|];
    (destruct r2 as [|c l]; [reflexivity|]; change SLASH with x2f; rewrite N2, andb_false_r; reflexivity).
Qed.
(** Any target whose reference is not read as one to the server as a
    whole has an identity. *)
Lemma origin_named m t a cx fs : matchb origin_form t = true -> bytes_eqb m s_CONNECT = false -> HFTargetUri.server_wide m (parse_ref t) = false -> HFTargetUri.in_scheme cx = HFResource.Http -> HFTargetUri.in_default cx = None ->
  matchb host_value a = true -> field_values s_host fs = [a] -> HFResource.a_host (HFResource.parse_auth a) <> [] -> tident (tview_of cx (m, t, fs, [])) = true.
Proof.
  intros O C W S D M F H. apply matchb_spec in O, M. destruct (HFTargetUri.origin_slash _ O) as (r & ->).
  assert (Fo : HFTargetUri.form_of m (x2f :: r) = HFTargetUri.FOrigin) by (unfold HFTargetUri.form_of; rewrite C; reflexivity).
  assert (Su : SNTarget.supported (m, x2f :: r, fs, []) = true).
  { unfold SNTarget.supported. now rewrite C, Fo, W. }
  assert (Hn : exists x, SNTarget.hident cx (m, x2f :: r, fs, []) = Some x).
  { unfold SNTarget.hident, HFTargetUri.target_of. cbn [SNTarget.hreq req_target req_method]. rewrite Fo. unfold HFTargetUri.host_field. cbn [req_fields]. rewrite F. unfold HFTargetUri.named_auth.
    assert (Na : split_first x40 a = None).
    { destruct (split_first x40 a) as [[l z]|] eqn:E; [|reflexivity]. apply split_first_spec in E. exfalso. pose proof (alpha_ok_sound (fun b => negb (byte_eqb b x40)) host_value a ltac:(vm_compute; reflexivity) M) as Q.
      rewrite Forall_forall in Q. specialize (Q x40 ltac:(rewrite E; apply in_or_app; right; now left)). discriminate Q. }
    unfold HFResource.parse_auth in H. rewrite Na in H. pose proof (HFResource.split_hp_host a) as K. destruct (HFResource.split_hp a) as [h o] eqn:Sh. cbn [fst HFResource.a_host] in *. subst h.
    destruct (Spec.host_of a) as [|c l]; [now destruct H|]. destruct (cut x3f (x2f :: r)) as [p qs]. unfold HFOrigin.ident_of, HFOrigin.origin_of. cbn [u_sch u_auth]. rewrite S. change (HFResource.scheme_of (HFResource.scheme_name HFResource.Http)) with (Some HFResource.Http). cbn iota. eauto. }
  destruct Hn as (x & Hx). change (match SNTarget.tclass_of cx (m, x2f :: r, fs, []), SNTarget.hident cx (m, x2f :: r, fs, []) with SNTarget.TIdent, Some _ => true | _, _ => false end = true).
  assert (K : SNTarget.tclass_of cx (m, x2f :: r, fs, []) = SNTarget.TIdent) by (unfold SNTarget.tclass_of; now rewrite Su, Hx). now rewrite K, Hx.
Qed.
Lemma slashes_wide m r : slashes m (x2f :: r) = false -> HFTargetUri.server_wide m (parse_ref (x2f :: r)) = false.
Proof. unfold slashes, HFTargetUri.server_wide. destruct (bytes_eqb m s_OPTIONS); [|reflexivity]. cbn [andb]. intros W. rewrite slash_path; [reflexivity|exact W]. Qed.
Lemma origin_ident m t a cx fs : matchb origin_form t = true -> bytes_eqb m s_CONNECT = false -> slashes m t = false -> HFTargetUri.in_scheme cx = HFResource.Http -> HFTargetUri.in_default cx = None ->
  matchb host_value a = true -> field_values s_host fs = [a] -> HFResource.a_host (HFResource.parse_auth a) <> [] -> tident (tview_of cx (m, t, fs, [])) = true.
Proof.
  intros O C W. apply origin_named; [exact O|exact C|]. pose proof O as O1. apply matchb_spec in O1. destruct (HFTargetUri.origin_slash _ O1) as (r & ->). exact (slashes_wide _ _ W).
Qed.

(** ** A request's conversion *)
Lemma split_known fs : plain_hop fs = true -> plain_hop (regular fs) = true.
Proof. unfold plain_hop. rewrite !forallb_forall. intros H f I. apply H. now apply filter_In in I. Qed.
Lemma cx_http : XRun.cx_of (Some s_http) = Some (HFTargetUri.mkIn (Some HFResource.Http) false None).
Proof. reflexivity. Qed.
Lemma pack_host m a t fs b : field_values s_host (req_fields (RefBridge.pack1 (RefBridge.Query m s_http a t (RefBridge.regular fs) b))) = [a].
Proof.
  unfold RefBridge.pack1. cbn [req_fields RefBridge.authority RefBridge.content RefBridge.headers]. unfold field_values. cbn [filter fst]. change (bytes_eqb (lower s_host) s_host) with true. change (bytes_eqb (lower s_content_length) s_host) with false. cbn iota. cbn [map snd].
  f_equal. exact (no_host (conn_options fs) fs).
Qed.
Lemma options_not m : RefBridge.simple m = true -> forall t, slashes m t = false.
Proof. unfold RefBridge.simple, slashes. intros H t. apply orb_true_iff in H as [H|H]; apply bytes_eqb_eq in H; subst m; reflexivity. Qed.
Theorem req_kept fs b u q : up_of fs b = Some (u, q) -> plain_hop fs = true -> fwd1 (rqview fs b []) (h1req XOneH13.cx1 q) /\
  tident (tview_of XOneH13.cx1 (req_method q, req_target q, req_fields q, [])) = true.
Proof.
  intros E P. destruct (up_is _ _ _ _ E) as (m & a & t & -> & L1 & L2 & L3 & L4 & G1 & G2 & G3 & G4). pose proof (pack_host m a t (regular fs) b) as Ph.
  assert (C : bytes_eqb m s_CONNECT = false) by (unfold RefBridge.simple in G1; apply orb_true_iff in G1 as [H|H]; apply bytes_eqb_eq in H; subst m; reflexivity).
  split; [|exact (origin_ident m t a XOneH13.cx1 _ G3 C (options_not _ G1 t) eq_refl eq_refl G2 Ph G4)].
  unfold rqview, h1req. cbn [RefBridge.pack1 req_method req_body req_trailers RefBridge.method RefBridge.content].
  split; [reflexivity|]. split; [intros x y X [= <-]; exact (eq_sym (f_equal (fun o => match o with Some z => z | None => m end) (eq_trans (eq_sym L1) X)))|]. split.
  { cbn [vt]. unfold target_of. rewrite L1, L2, L3, L4. rewrite cx_http. intros x y [= <-] [= <-]. apply tok_u_of_eq.
    assert (Hi : forall cx gs, HFTargetUri.in_scheme cx = HFResource.Http -> HFTargetUri.in_default cx = None -> field_values s_host gs = [a] -> tident (tview_of cx (m, t, gs, [])) = true) by (intros cx gs S D F; exact (origin_ident m t a cx gs G3 C (options_not _ G1 t) S D G2 F G4)).
    assert (T : forall cx gs, HFTargetUri.in_scheme cx = HFResource.Http -> HFTargetUri.in_default cx = None -> field_values s_host gs = [a] -> SNTarget.tclass_of cx (m, t, gs, []) = SNTarget.TIdent).
    { intros cx gs S D F. specialize (Hi cx gs S D F). unfold tident, tview_of in Hi. cbn [tcls] in Hi. now destruct (SNTarget.tclass_of _ _). }
    assert (V : forall cx gs, HFTargetUri.in_scheme cx = HFResource.Http -> HFTargetUri.in_default cx = None -> field_values s_host gs = [a] -> tview_of cx (m, t, gs, []) = TV SNTarget.TIdent (SNTarget.hident XOneH13.cx1 (m, t, [(U "Host", a)], []))).
    { intros cx gs S D F. exact (f_equal2 TV (T cx gs S D F) (one_target m t a gs cx S D F)). }
    exact (eq_trans (V (HFTargetUri.mkIn (Some HFResource.Http) false None) [(U "Host", a)] eq_refl eq_refl eq_refl) (eq_sym (V XOneH13.cx1 _ eq_refl eq_refl Ph))). }
  split; [|split; [intros x y [= <-] [= <-]; reflexivity|intros x y _ [= <-]; now left]].
  intros x y [= <-] [= <-]. cbn [vf req_fields RefBridge.pack1 RefBridge.headers RefBridge.authority RefBridge.content]. apply (kept_more _ _ _ [(s_host, a); (s_content_length, H1Ser.dec (length b))]); [repeat constructor|]. now apply regular_kept, split_known.
Qed.

(** ** The loss that [fwd1] does not allow
    A definition against a definition: REF's conversion and HCC-X's
    condition on one response with a well-formed field.  It is no
    execution of [RTSys], whose origin never sends this field: the field
    belongs to a next hop that is a proxy and has authenticated this
    gateway (RFC 9110 §11.7.3), and the system has neither. *)
Definition auth_value := U "qop=auth".
Lemma auth_value_formed : HFAuth.AuthInfo true [(U "qop", U "auth")] auth_value.
Proof.
  assert (O : HFAuth.param_ok (U "qop", U "auth")).
  { split; [apply matchb_spec; vm_compute; reflexivity|]. apply Forall_forall. intros b I. apply matchb_spec. revert b I. apply forallb_forall. vm_compute. reflexivity. }
  pose proof (HFAuth.param_written _ O) as A. exists [auth_value]. split; [constructor; [exact A|constructor]|].
  assert (E : HFAuth.Element auth_value) by (right; right; left; exists (U "qop"), (U "auth"); exact (proj1 A)). exact (HFSyntax.S_some _ _ _ [] [] E (HFSyntax.M_nil _ _)).
Qed.
Definition tells_login := mkResponse (1, 1) 200 [] [(U "Proxy-Authentication-Info", auth_value); (U "Content-Length", U "0")] [] [].
Theorem auth_info_dropped : field_values (U "proxy-authentication-info") (rsp_fields tells_login) = [auth_value] /\ exists fs b, down_of Conditional.s_GET tells_login = Some (fs, b) /\ ~ fwd1 (h1rsp tells_login) (fnview fs b []) /\
  In (U "proxy-authentication-info") HFProxy.remade_resp /\ ~ In (U "proxy-authentication-info") HFProxy.remade_req.
Proof.
  split; [vm_compute; reflexivity|]. eexists; eexists. split; [vm_compute; reflexivity|]. split.
  - intros (_ & _ & _ & F & _). specialize (F _ _ eq_refl eq_refl (U "proxy-authentication-info") ltac:(vm_compute; reflexivity)). vm_compute in F. destruct F as [F _]. discriminate F.
  - split; [vm_compute; tauto|]. intros I. apply SNField.memb_in in I. vm_compute in I. discriminate I.
Qed.
