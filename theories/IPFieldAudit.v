(** * IP104-IP107 (file IPFieldAudit): the HopSpecs of the chain, field by field

    Intent Preservation (IP), phase V-B.  A bridge: it imports the frozen
    [SDAudit.ngx_spec], [SDAudit.sim_spec], [SDChainInt.mid_spec],
    [SDChainInt.chain_spec], [SDChainInt.chain_final_auth] and changes
    nothing in them.  The observers are those of IPFieldObs.

    IP104, [ngx_spec hostv] (keep [ngx_kept], authorisation [NgxAuth]).
    - [ngxa_hidden_iff]: a name is not kept iff it is one of the nine of
      [Pair.ngx_req_hidden]; [ngxa_hidden_split]: these are the six
      removed names [ngx_removed] and the three regenerated ones
      ([host], [content-length], [transfer-encoding]).
    - [ngxa_guar]: [Conforms (ngx_spec hostv) a c] iff [oeq (obs_O
      ngx_kept) a c] and [NgxAuth hostv a c]; [ngxa_fields]: the same,
      field by field; [ngxa_cl_consistent]: one nginx hop keeps the framing
      consistent with the final content; [ngxa_auth_input]: [NgxAuth]
      reads the input only through the length of its content;
      [ngxa_policy_raw]: the policy nginx satisfies ([NgxPolicy]) keeps
      the kept names raw, the HopSpec only up to [fnorm].
    - [ngxa_hop_witness]: a concrete pair: host rewritten, version (2,0)
      to (1,1), [connection] removed, trailers dropped, a kept name kept.

    IP105.  [mida_iff]: [auth mid_spec b b'] iff [b] is the full view of a
    write the HTTP/1.1 reader accepts and [req_sim b' (trim_req b)];
    [sima_conforms]: [Conforms sim_spec = req_sim]; [mida_conforms]:
    [Conforms mid_spec = auth mid_spec].

    IP106, [IPAuth.AFixes].
    - [ngxa_not_fixes]: [NgxAuth] fixes none of method, target, content,
      version, trailers, a kept name, nor [obs_preserve ngx_kept]: the
      missing condition is exactly the [Preserve ngx_kept] conjunct
      ([ngxa_guar]); [Conforms (ngx_spec hostv)] is not [auth] alone.
    - [mida_fixes]: [auth mid_spec] fixes [obs_O kall], [obs_version],
      [obs_trl] and [obs_preserve kall]; [mida_not_raw]: not the raw
      field list ([obs_fields], [obs_raw kall]).
    - [sima_fixes]: [req_sim] fixes [obs_O kall], [obs_version],
      [obs_trl]; [sima_not_raw]: not [obs_fields] nor [obs_raw kall].
    - [chain_not_fixes]: the composite authorisation of [chain_spec] does
      not fix [obs_preserve ngx_kept].

    IP107, the concrete nginx composite policy [chain_spec hostv
    (ngx_spec hostv') sim_spec].
    - [ngxa_chain_keep]: its kept set is [ngx_kept].
    - [ngxa_conf_final]: [Conforms] gives [obs_O ngx_kept] agreement and
      [NgxFinal hostv' c] (SDChainInt.chain_final_auth plus the framing
      shape); [ngxa_final]: the same through [EConf] with the decoded
      request as one witness; [ngxa_final_gen]: for any [P2], [P3] the
      field part on [ngx_kept && keep P2 && keep P3].
    - [ngxa_chain_witness]: a concrete conforming pair on the chain
      (through an actual [qwrite] accepted by the HTTP/1.1 reader).
    - [ngxa_framing_gap]: the composite does not give framing
      consistency: Content-Length 2 on an empty content.
    - [ngxa_needs_p2], [ngxa_needs_p3]: with a trivial authorisation in
      place of [ngx_spec hostv'] or of [sim_spec], [NgxFinal] fails. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair FwdSer InstH1 NgxPolicy NgxH2Pair H2Chain
  SDTransJoint SDSemPolicy SDAudit SDChainInt.
From FvHttp Require Import IPIntent IPRefine IPFamily IPBridge IPAuth IPAuthBridge IPFieldObs.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** IP104 *)
Theorem ngxa_hidden_iff nm : ngx_kept nm = false <-> In nm ngx_req_hidden.
Proof.
  unfold ngx_kept. rewrite negb_false_iff, existsb_exists. split.
  - intros (x & I & E). apply bytes_eqb_eq in E. subst. exact I.
  - intros I. exists nm. split; [exact I|apply bytes_eqb_eq; reflexivity].
Qed.

Theorem ngxa_hidden_split nm :
  In nm ngx_req_hidden <-> In nm ngx_removed \/ nm = s_host \/ nm = s_content_length \/ nm = s_transfer_encoding.
Proof.
  unfold ngx_req_hidden, ngx_removed. cbn [In]. split; intros H.
  - destruct H as [H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]; subst; tauto.
  - destruct H as [[H|[H|[H|[H|[H|[H|[]]]]]]]|[H|[H|H]]]; subst; tauto.
Qed.

Theorem ngxa_guar hostv a c : Conforms (ngx_spec hostv) a c <-> oeq (obs_O ngx_kept) a c /\ NgxAuth hostv a c.
Proof. unfold Conforms. cbn [keep auth ngx_spec]. rewrite fobs_preserve_iff. reflexivity. Qed.

Theorem ngxa_fields hostv a c : Conforms (ngx_spec hostv) a c ->
  oeq obs_method a c /\ oeq obs_target a c /\ oeq obs_body a c /\
  (forall nm, ngx_kept nm = true -> oeq (obs_fname nm) a c) /\
  req_version c = (1, 1) /\ field_values s_host (req_fields c) = [hostv] /\
  ((field_values s_transfer_encoding (req_fields c) = [s_chunked] /\ field_values s_content_length (req_fields c) = []) \/
   (field_values s_transfer_encoding (req_fields c) = [] /\
    field_values s_content_length (req_fields c) = [H1Ser.dec (length (req_body a))])) /\
  (forall nm, In nm ngx_removed -> field_values nm (req_fields c) = []) /\ req_trailers c = [].
Proof. intros C. apply ngxa_guar in C as (O & A). apply obs_O_oeq in O. unfold NgxAuth in A. tauto. Qed.

Theorem ngxa_cl_consistent hostv a c : Conforms (ngx_spec hostv) a c ->
  (field_values s_transfer_encoding (req_fields c) = [s_chunked] /\ field_values s_content_length (req_fields c) = []) \/
  (field_values s_transfer_encoding (req_fields c) = [] /\
   field_values s_content_length (req_fields c) = [H1Ser.dec (length (req_body c))]).
Proof.
  intros C. destruct (ngxa_fields _ _ _ C) as (_ & _ & B & _ & _ & _ & F & _). cbn in B. rewrite <- B. exact F.
Qed.

Theorem ngxa_auth_input hostv a a' c :
  NgxAuth hostv a c -> length (req_body a') = length (req_body a) -> NgxAuth hostv a' c.
Proof. intros (V & H & F & R & T) L. unfold NgxAuth. rewrite L. tauto. Qed.

Theorem ngxa_policy_raw hostv a c : NgxPolicy hostv a c -> PreserveRaw ngx_kept a c /\ Conforms (ngx_spec hostv) a c.
Proof. intros N. split; [exact (ngx_raw _ _ _ N)|exact (ngx_conforms _ _ _ N)]. Qed.

(** *** Concrete requests *)
Definition AllHidden (fs : list field) : Prop := Forall (fun f => existsb (bytes_eqb (lower (fst f))) ngx_req_hidden = true) fs.

Lemma fv_app nm fs gs : field_values nm (fs ++ gs) = field_values nm fs ++ field_values nm gs.
Proof. unfold field_values. rewrite filter_app, map_app. reflexivity. Qed.

Lemma fv_hidden_nil nm fs : AllHidden fs -> ngx_kept nm = true -> field_values nm fs = [].
Proof.
  intros H K. unfold field_values. induction H as [|f fs Hf _ IH]; [reflexivity|]. cbn [filter].
  rewrite (kept_neq _ _ Hf K). exact IH.
Qed.

Lemma pres_hidden (k : bytes -> bool) m t v1 v2 h1 h2 rest bd tr1 tr2 :
  (forall nm, k nm = true -> ngx_kept nm = true) -> AllHidden h1 -> AllHidden h2 ->
  Preserve k (mkRequest m t v1 (h1 ++ rest) bd tr1) (mkRequest m t v2 (h2 ++ rest) bd tr2).
Proof.
  intros Hk H1 H2. repeat split. intros nm K. cbn [req_fields]. rewrite !fv_app.
  rewrite (fv_hidden_nil nm h1 H1 (Hk nm K)), (fv_hidden_nil nm h2 H2 (Hk nm K)). reflexivity.
Qed.

Definition hv : bytes := s2b "a".
Definition hv' : bytes := s2b "b".
Definition s_GET : bytes := s2b "GET".
Definition s_root : bytes := s2b "/".
Definition xname : bytes := s2b "x".
Definition xf : field := (xname, s2b "1").

(** The source: an HTTP/2-like request (version (2,0)) with a client Host, a hop-by-hop field and a trailer. *)
Definition h_in : list field := [(s2b "host", s2b "evil"); (s2b "connection", s2b "close")].
Definition rin : request := mkRequest s_GET s_root (2, 0) (h_in ++ [xf]) [] [(s2b "t", s2b "v")].

(** What nginx writes (Content-Length framing), as a [qwrite]. *)
Definition h_n : list field := [(s2b "host", hv); (s2b "content-length", s2b "0")].
Definition w0 : qwrite := mkQw hex s_GET s_root (h_n ++ [xf]) QLen [].

Lemma w0_ok : qw_ok_ws_rt w0.
Proof. split; [split; [exact hex_hx_ok|split]|]; [vm_compute; reflexivity|cbn; split; vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

(** The back end's request (after nginx as intermediary with [hv']). *)
Definition h_f : list field := [(s2b "host", hv'); (s2b "content-length", s2b "0")].
Definition cfin : request := mkRequest s_GET s_root (1, 1) (h_f ++ [xf]) [] [].

Lemma hid_in : AllHidden h_in.
Proof. repeat constructor. Qed.
Lemma hid_n : AllHidden h_n.
Proof. repeat constructor. Qed.
Lemma hid_f : AllHidden h_f.
Proof. repeat constructor. Qed.

Lemma kept_x : ngx_kept xname = true.
Proof. reflexivity. Qed.

Ltac removed_nil := let nm := fresh in let I := fresh in
  intros nm I; cbn [In ngx_removed] in I; repeat (destruct I as [<-|I]; [vm_compute; reflexivity|]); destruct I.

Lemma ngx_auth_w0 : NgxAuth hv rin (qw_full w0).
Proof.
  split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [right; split; vm_compute; reflexivity|].
  split; [removed_nil|reflexivity].
Qed.

Lemma ngx_auth_f : NgxAuth hv' (qw_full_ws w0) cfin.
Proof.
  split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [right; split; vm_compute; reflexivity|].
  split; [removed_nil|reflexivity].
Qed.

Lemma mid_w0 : auth mid_spec (qw_full w0) (qw_full_ws w0).
Proof. exists w0. split; [exact w0_ok|]. split; [reflexivity|apply req_sim_refl]. Qed.

Theorem ngxa_hop_witness :
  Conforms (ngx_spec hv) rin (qw_full w0) /\
  field_values s_host (req_fields rin) <> field_values s_host (req_fields (qw_full w0)) /\
  req_version rin = (2, 0) /\ req_version (qw_full w0) = (1, 1) /\
  field_values s_connection (req_fields rin) = [s_close] /\ field_values s_connection (req_fields (qw_full w0)) = [] /\
  req_trailers rin <> [] /\ req_trailers (qw_full w0) = [] /\
  ngx_kept xname = true /\ fobs_fv xname rin = [s2b "1"] /\ oeq (obs_fname xname) rin (qw_full w0).
Proof.
  assert (C : Conforms (ngx_spec hv) rin (qw_full w0)).
  { split; [exact (pres_hidden ngx_kept _ _ _ _ _ _ _ _ _ _ (fun _ K => K) hid_in hid_n)|exact ngx_auth_w0]. }
  split; [exact C|]. split; [vm_compute; discriminate|]. split; [reflexivity|]. split; [reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [discriminate|]. split; [reflexivity|].
  split; [exact kept_x|]. split; [vm_compute; reflexivity|].
  apply ngxa_fields in C as (_ & _ & _ & F & _). exact (F xname kept_x).
Qed.

(** ** IP105 *)
Theorem mida_iff b b' :
  auth mid_spec b b' <-> (exists w, qw_ok_ws_rt w /\ b = qw_full w) /\ req_sim b' (trim_req b).
Proof.
  cbn [auth mid_spec]. unfold MidR. split.
  - intros (w & P & -> & S). split; [exists w; auto|exact S].
  - intros ((w & P & ->) & S). exists w. auto.
Qed.

Theorem sima_conforms a c : Conforms sim_spec a c <-> req_sim a c.
Proof. split; [intros [_ S]; exact S|apply sim_conforms]. Qed.

(** ** IP106 *)
Theorem mida_fixes :
  AFixes (obs_O kall) (auth mid_spec) /\ AFixes obs_version (auth mid_spec) /\ AFixes obs_trl (auth mid_spec) /\
  AFixes (obs_preserve kall) (auth mid_spec).
Proof.
  assert (H : forall b b', auth mid_spec b b' -> oeq (obs_O kall) b b' /\ req_version b = req_version b' /\
                                                 nview (req_trailers b) = nview (req_trailers b')).
  { intros b b' M. apply mida_iff in M as ((w & _ & ->) & S). apply req_sim_sym in S.
    split; [apply fobs_preserve_iff, (preserve_trans _ _ (trim_req (qw_full w))); [apply trim_preserve|apply sim_preserve, S]|].
    destruct S as (_ & _ & V & _ & _ & T). split; [exact V|]. apply fobs_fs_sim_nview, T. }
  split; [|split; [|split]]; intros b b' M; destruct (H b b' M) as (O & V & T); [exact O|exact V|exact T|].
  apply fobs_preserve_iff, O.
Qed.

Theorem mida_conforms b b' : Conforms mid_spec b b' <-> auth mid_spec b b'.
Proof. apply conforms_fixed. exact (proj2 (proj2 (proj2 mida_fixes))). Qed.

(** A write whose value carries OWS: the reader trims it. *)
Definition w_ows : qwrite := mkQw hex s_GET s_root (h_n ++ [(xname, s2b " 1")]) QLen [].

Lemma w_ows_ok : qw_ok_ws_rt w_ows.
Proof. split; [split; [exact hex_hx_ok|split]|]; [vm_compute; reflexivity|cbn; split; vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

Theorem mida_not_raw :
  auth mid_spec (qw_full w_ows) (qw_full_ws w_ows) /\
  ~ AFixes obs_fields (auth mid_spec) /\ ~ AFixes (obs_raw kall) (auth mid_spec).
Proof.
  assert (M : auth mid_spec (qw_full w_ows) (qw_full_ws w_ows)).
  { exists w_ows. split; [exact w_ows_ok|]. split; [reflexivity|apply req_sim_refl]. }
  split; [exact M|]. split.
  - intros F. specialize (F _ _ M). vm_compute in F. discriminate F.
  - intros F. specialize (F _ _ M). apply obs_raw_eq in F as (_ & _ & _ & R). specialize (R xname eq_refl).
    vm_compute in R. discriminate R.
Qed.

Theorem sima_fixes :
  AFixes (obs_O kall) (auth sim_spec) /\ AFixes obs_version (auth sim_spec) /\ AFixes obs_trl (auth sim_spec) /\
  AFixes (obs_preserve kall) (auth sim_spec).
Proof.
  destruct fobs_sim_finer as (F1 & F2 & F3).
  split; [|split; [|split]]; intros a c S; apply (fobs_sim_ker a c) in S; [exact (F1 _ _ S)|exact (F2 _ _ S)|exact (F3 _ _ S)|].
  apply fobs_preserve_iff, (F1 _ _ S).
Qed.

Theorem sima_not_raw : ~ AFixes obs_fields (auth sim_spec) /\ ~ AFixes (obs_raw kall) (auth sim_spec).
Proof.
  destruct sim_not_raw as (S & _ & N). split.
  - intros F. specialize (F _ _ S). vm_compute in F. discriminate F.
  - intros F. apply N, obs_raw_eq, (F _ _ S).
Qed.

(** [NgxAuth] fixes nothing of the input. *)
Definition aN : request := mkRequest (s2b "POST") (s2b "/z") (2, 0) [(xname, s2b "2")] (s2b "q") [(s2b "t", s2b "v")].
Definition cN : request := mkRequest s_GET s_root (1, 1) [(s2b "host", hv); (s2b "transfer-encoding", s_chunked); xf] [] [].

Theorem ngxa_not_fixes :
  auth (ngx_spec hv) aN cN /\
  ~ AFixes obs_method (auth (ngx_spec hv)) /\ ~ AFixes obs_target (auth (ngx_spec hv)) /\
  ~ AFixes obs_body (auth (ngx_spec hv)) /\ ~ AFixes obs_version (auth (ngx_spec hv)) /\
  ~ AFixes obs_trailers (auth (ngx_spec hv)) /\ ngx_kept xname = true /\ ~ AFixes (obs_fname xname) (auth (ngx_spec hv)) /\
  ~ AFixes (obs_preserve ngx_kept) (auth (ngx_spec hv)) /\ ~ Conforms (ngx_spec hv) aN cN.
Proof.
  assert (A : auth (ngx_spec hv) aN cN).
  { split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [left; split; vm_compute; reflexivity|].
    split; [removed_nil|reflexivity]. }
  assert (NP : ~ Preserve ngx_kept aN cN) by (intros (M & _); vm_compute in M; discriminate M).
  split; [exact A|].
  split; [intros F; specialize (F _ _ A); vm_compute in F; discriminate F|].
  split; [intros F; specialize (F _ _ A); vm_compute in F; discriminate F|].
  split; [intros F; specialize (F _ _ A); vm_compute in F; discriminate F|].
  split; [intros F; specialize (F _ _ A); vm_compute in F; discriminate F|].
  split; [intros F; specialize (F _ _ A); vm_compute in F; discriminate F|].
  split; [exact kept_x|].
  split; [intros F; specialize (F _ _ A); vm_compute in F; discriminate F|].
  split; [intros F; exact (NP (F _ _ A))|].
  intros [P _]. exact (NP P).
Qed.

(** ** IP107 *)
Theorem ngxa_chain_keep h1 h2 nm : keep (chain_spec h1 (ngx_spec h2) sim_spec) nm = ngx_kept nm.
Proof. cbn. destruct (ngx_kept nm); reflexivity. Qed.

Definition NgxFinal (hostv : bytes) (c : request) : Prop :=
  req_version c = (1, 1) /\ fnorm (field_values s_host (req_fields c)) = fnorm [hostv] /\
  ((fnorm (field_values s_transfer_encoding (req_fields c)) = fnorm [s_chunked] /\
    field_values s_content_length (req_fields c) = []) \/
   (field_values s_transfer_encoding (req_fields c) = [] /\
    exists n, fnorm (field_values s_content_length (req_fields c)) = fnorm [H1Ser.dec n])) /\
  (forall nm, In nm ngx_removed -> field_values nm (req_fields c) = []) /\ req_trailers c = [].

Lemma fnorm_sim nm fs fs' : fs_sim fs fs' -> fnorm (field_values nm fs) = fnorm (field_values nm fs').
Proof. intros F. rewrite !fnorm_sq, (field_values_sim nm _ _ F). reflexivity. Qed.

Lemma nil_sim nm fs fs' : fs_sim fs fs' -> field_values nm fs' = [] -> field_values nm fs = [].
Proof.
  intros F E. pose proof (field_values_sim nm _ _ F) as Q. rewrite E in Q.
  destruct (field_values nm fs); [reflexivity|discriminate Q].
Qed.

Theorem ngxa_conf_final h1 h2 r c : Conforms (chain_spec h1 (ngx_spec h2) sim_spec) r c ->
  oeq (obs_O ngx_kept) r c /\ NgxFinal h2 c.
Proof.
  intros Cf. destruct (chain_final_auth (fun (_ : unit) x => x = r) h1 h2 tt c (ex_intro _ r (conj eq_refl Cf)))
    as (V & Hh & Rm & Tr).
  destruct Cf as (Pr & b3 & (b2 & _ & (_ & _ & Fr & _)) & S). apply req_sim_sym in S. destruct S as (_ & _ & _ & F & _).
  split.
  - apply fobs_preserve_iff. apply (preserve_mono _ ngx_kept _ _ (fun nm K => eq_trans (ngxa_chain_keep h1 h2 nm) K) Pr).
  - split; [exact V|]. split; [exact Hh|]. split; [|split; [exact Rm|exact Tr]].
    destruct Fr as [(T & L)|(T & L)].
    + left. split; [rewrite (fnorm_sim _ _ _ F), T; reflexivity|exact (nil_sim _ _ _ F L)].
    + right. split; [exact (nil_sim _ _ _ F T)|]. exists (length (req_body b2)). rewrite (fnorm_sim _ _ _ F), L. reflexivity.
Qed.

Theorem ngxa_final {E} (Dec : E -> request -> Prop) h1 h2 e c :
  EConf Dec (chain_spec h1 (ngx_spec h2) sim_spec) e c ->
  exists r, Dec e r /\ oeq (obs_O ngx_kept) r c /\ auth (chain_spec h1 (ngx_spec h2) sim_spec) r c /\ NgxFinal h2 c.
Proof.
  intros (r & D & Cf). exists r. destruct (ngxa_conf_final _ _ _ _ Cf) as (O & N).
  split; [exact D|]. split; [exact O|]. split; [exact (proj2 Cf)|exact N].
Qed.

Theorem ngxa_final_gen h1 (P2 P3 : HopSpec) r c : Conforms (chain_spec h1 P2 P3) r c ->
  oeq obs_method r c /\ oeq obs_target r c /\ oeq obs_body r c /\
  forall nm, ngx_kept nm = true -> keep P2 nm = true -> keep P3 nm = true -> oeq (obs_fname nm) r c.
Proof.
  intros (Pr & _). apply fobs_preserve_split in Pr as (M & T & B & F). split; [exact M|]. split; [exact T|].
  split; [exact B|]. intros nm K2 K3 K4. apply F. cbn. rewrite K2, K3, K4. reflexivity.
Qed.

Lemma chain_auth_w0 (P2 P3 : HopSpec) c b3 :
  auth P2 (qw_full_ws w0) b3 -> auth P3 b3 c -> auth (chain_spec hv P2 P3) rin c.
Proof.
  intros A2 A3. exists b3. split; [|exact A3]. exists (qw_full_ws w0). split; [|exact A2].
  exists (qw_full w0). split; [exact ngx_auth_w0|exact mid_w0].
Qed.

Theorem ngxa_chain_witness :
  Conforms (chain_spec hv (ngx_spec hv') sim_spec) rin cfin /\ NgxFinal hv' cfin /\
  field_values s_host (req_fields rin) = [s2b "evil"] /\ field_values s_host (req_fields cfin) = [hv'] /\
  req_version rin = (2, 0) /\ field_values s_connection (req_fields rin) = [s_close] /\
  field_values s_connection (req_fields cfin) = [] /\ req_trailers rin <> [] /\ oeq (obs_fname xname) rin cfin.
Proof.
  assert (C : Conforms (chain_spec hv (ngx_spec hv') sim_spec) rin cfin).
  { split.
    - apply (pres_hidden _ _ _ _ _ _ _ _ _ _ _ (fun nm K => eq_trans (eq_sym (ngxa_chain_keep hv hv' nm)) K) hid_in hid_f).
    - apply (chain_auth_w0 (ngx_spec hv') sim_spec cfin cfin ngx_auth_f (req_sim_refl _)). }
  destruct (ngxa_conf_final _ _ _ _ C) as (O & N).
  split; [exact C|]. split; [exact N|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [discriminate|].
  apply obs_O_oeq in O as (_ & _ & _ & F). exact (F xname kept_x).
Qed.

Theorem chain_not_fixes :
  ~ AFixes (obs_preserve ngx_kept) (auth (chain_spec hv (ngx_spec hv') sim_spec)).
Proof.
  set (rX := mkRequest s_GET s_root (2, 0) (h_in ++ [(xname, s2b "2")]) [] []).
  assert (A : auth (chain_spec hv (ngx_spec hv') sim_spec) rX cfin).
  { exists cfin. split; [|apply req_sim_refl]. exists (qw_full_ws w0). split; [|exact ngx_auth_f].
    exists (qw_full w0). split; [|exact mid_w0]. apply (ngxa_auth_input hv rin); [exact ngx_auth_w0|reflexivity]. }
  intros F. destruct (F _ _ A) as (_ & _ & _ & K). specialize (K xname kept_x). vm_compute in K. discriminate K.
Qed.

(** Framing: one nginx hop is consistent ([ngxa_cl_consistent]); the composite is not. *)
Definition w1 : qwrite :=
  mkQw hex s_GET s_root [(s2b "host", hv); (s2b "transfer-encoding", s_chunked); xf] (QChunk [s2b "zz"] []) (s2b "zz").

Lemma w1_ok : qw_ok_ws_rt w1.
Proof.
  split; [split; [exact hex_hx_ok|split]|]; [vm_compute; reflexivity|cbn; repeat split; vm_compute; reflexivity|vm_compute; reflexivity].
Qed.

Definition rE : request := mkRequest s_GET s_root (2, 0) ([(s2b "host", s2b "evil")] ++ [xf]) [] [].
Definition cE : request := mkRequest s_GET s_root (1, 1) ([(s2b "host", hv'); (s2b "content-length", s2b "2")] ++ [xf]) [] [].

Theorem ngxa_framing_gap :
  Conforms (chain_spec hv (ngx_spec hv') sim_spec) rE cE /\ NgxFinal hv' cE /\
  field_values s_content_length (req_fields cE) = [H1Ser.dec 2] /\ length (req_body cE) = 0.
Proof.
  assert (C : Conforms (chain_spec hv (ngx_spec hv') sim_spec) rE cE).
  { split.
    - apply (pres_hidden _ _ _ _ _ _ _ _ _ _ _ (fun nm K => eq_trans (eq_sym (ngxa_chain_keep hv hv' nm)) K));
        repeat constructor.
    - exists cE. split; [|apply req_sim_refl]. exists (qw_full_ws w1). split.
      + exists (qw_full w1). split.
        * split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [left; split; vm_compute; reflexivity|].
          split; [removed_nil|reflexivity].
        * exists w1. split; [exact w1_ok|]. split; [reflexivity|apply req_sim_refl].
      + split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [right; split; vm_compute; reflexivity|].
        split; [removed_nil|reflexivity]. }
  split; [exact C|]. split; [exact (proj2 (ngxa_conf_final _ _ _ _ C))|]. split; [vm_compute; reflexivity|reflexivity].
Qed.

(** ** IP110: the two downstream specs are needed for [NgxFinal] *)
Definition triv_spec : HopSpec := {| keep := fun _ => true; auth := fun _ _ => True |}.
Definition c2 : request := mkRequest s_GET s_root (2, 0) ([] ++ [xf]) [] [].

Theorem ngxa_needs_p2 h : Conforms (chain_spec hv triv_spec sim_spec) rin c2 /\ ~ NgxFinal h c2.
Proof.
  split; [|intros (V & _); discriminate V]. split.
  - refine (pres_hidden _ _ _ _ _ _ _ _ _ _ _ _ hid_in (Forall_nil _)).
    intros nm K. cbn in K. destruct (ngx_kept nm); [reflexivity|discriminate K].
  - exact (chain_auth_w0 triv_spec sim_spec c2 c2 I (req_sim_refl _)).
Qed.

Theorem ngxa_needs_p3 h : Conforms (chain_spec hv (ngx_spec hv') triv_spec) rin c2 /\ ~ NgxFinal h c2.
Proof.
  split; [|intros (V & _); discriminate V]. split.
  - refine (pres_hidden _ _ _ _ _ _ _ _ _ _ _ _ hid_in (Forall_nil _)).
    intros nm K. cbn in K. destruct (ngx_kept nm); [reflexivity|discriminate K].
  - exact (chain_auth_w0 (ngx_spec hv') triv_spec c2 cfin ngx_auth_f I).
Qed.
