(** * nginx [grpc_pass], against the gRPC reading of [Grpc]

    Source: nginx 1.31.10, src/http/modules/ngx_http_grpc_module.c, with
    the default configuration of the module (no [grpc_set_header], no
    [grpc_hide_header], [grpc_pass_request_headers on], no URI rewrite
    in the location).  nginx is the front end here: it reads the
    client's request with its HTTP/2 receiver ([NgxH2.ngx_h2_section])
    and writes a new HTTP/2 request on its own connection to the gRPC
    server; on the way back it reads the server's response and writes it
    to the client.

    ** The request ([ngx_http_grpc_create_request],
       [ngx_http_grpc_body_output_filter])

    - pseudo-headers, in this order: [:method] (the request's method),
      [:scheme] ("https" when the upstream is grpcs://, else "http"),
      [:path] ([r->unparsed_uri]: the client's [:path] byte for byte, as
      nginx's HTTP/2 receiver accepts no space in it), [:authority] (the
      [grpc_pass] host);
    - the module's own headers ([ngx_http_grpc_headers]):
      [Content-Length: $content_length] (the client's Content-Length, if
      any), [TE: $grpc_internal_trailers] ("trailers" when the client's
      first TE contains "trailers" ignoring case, [ngx_strlcasestrn]),
      and Host, Connection, Proxy-Connection, Transfer-Encoding,
      Keep-Alive, Expect, Upgrade set to "" -- which removes them;
    - then every field nginx kept from the client
      ([r->headers_in.headers]), except the nine names above, with the
      name lower-cased ([ngx_http_v2_write_name]);
    - the body: the client's body bytes, cut into DATA frames whose
      sizes depend on buffers and flow-control windows, END_STREAM on the
      last; the client's trailer section is not forwarded.

    ** The response ([ngx_http_grpc_process_header], [ngx_http_grpc_filter],
       [ngx_http_v2_header_filter], [ngx_http_v2_send_chain])

    - a header section that ends the stream is answered with a header
      section that ends the stream (Content-Length taken as 0,
      [fin] in the HTTP/2 header filter): Trailers-Only is kept;
    - otherwise the header section, the DATA bytes (re-cut), and the
      upstream's trailer section as a trailer section, or an empty DATA
      frame with END_STREAM when there is none;
    - but the HTTP/2 header filter also ends the stream at the header
      section whenever the response's Content-Length is 0 and no
      [add_trailer] is configured: an upstream "content-length: 0"
      followed by trailers loses the trailers ([ngx_cl0_drops_status]).

    What is proved:

    - [ngx_grpc_agree]: for a request that an RFC 9113 receiver accepts
      and reads as a gRPC call, and that nginx accepts, the gRPC server
      behind nginx accepts the forwarded request with the same HTTP/2
      profile and reads the same call -- same path, content-type and
      messages, whatever DATA boundaries nginx chose -- except for the
      metadata entries nginx drops, which are exactly those of
      [ngx_passes]; [ngx_grpc_agree_clean] is the case where there are
      none.
    - [ngx_drops_underscore_meta], [ngx_drops_expect_meta]: both kinds of
      drop happen on requests every RFC receiver accepts, so the
      exception is needed.
    - [ngx_te_substring]: the TE rule is a substring search, so an
      HTTP/1.1 client's "TE: xtrailers" becomes "te: trailers" upstream.
    - [ngx_grpc_resp_agree]: for an upstream response without
      Content-Length that a gRPC client reads as some status and
      messages, the client behind nginx reads the same.
    - [ngx_cl0_drops_status]: with "content-length: 0" the upstream's
      grpc-status is lost and the client reads a protocol error instead
      of status 0.

    Out of scope: HTTP/1.1 clients beyond the TE rule (gRPC needs
    HTTP/2; their body is [Stream]'s and reaches the server as bytes);
    [grpc_set_header] and other configuration; gRPC-Web and JSON
    transcoding ([docs/grpc.md]). *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec H2Wire H2Msg NgxH2 Grpc.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** Configuration *)
Record gcfg := mkGCfg {
  gc_ssl : bool;            (** grpcs:// *)
  gc_authority : bytes;     (** the host of [grpc_pass] *)
}.

Definition gc_scheme (c : gcfg) : bytes := if gc_ssl c then s_https_n else s_http_n.

(** ** The request *)

(** The keys of [ngx_http_grpc_headers], lower-cased: the client's
    fields with these names are never copied. *)
Definition ngx_grpc_hashed (n : bytes) : bool :=
  existsb (bytes_eqb n)
    (map s2b ["content-length"; "te"; "host"; "connection"; "proxy-connection";
              "transfer-encoding"; "keep-alive"; "expect"; "upgrade"]).

Fixpoint is_prefix (p x : bytes) : bool :=
  match p, x with
  | [], _ => true
  | b :: p', c :: x' => byte_eqb b c && is_prefix p' x'
  | _ :: _, [] => false
  end.

Fixpoint contains (p x : bytes) : bool :=
  is_prefix p x || match x with [] => false | _ :: x' => contains p x' end.

(** [ngx_http_grpc_internal_trailers_variable] on [r->headers_in.te],
    the first TE field. *)
Definition ngx_te_trailers (kept : list field) : bool :=
  match named te_name kept with
  | f :: _ => contains trailers_value (lower (snd f))
  | [] => false
  end.

Definition ngx_cl_part (kept : list field) : list field :=
  match named cl_name kept with f :: _ => [(cl_name, snd f)] | [] => [] end.

Definition ngx_te_part (kept : list field) : list field :=
  if ngx_te_trailers kept then [(te_name, trailers_value)] else [].

Definition ngx_rest (kept : list field) : list field :=
  filter (fun f : field => negb (ngx_grpc_hashed (fst f))) kept.

(** The regular fields of the forwarded request. *)
Definition ngx_regular (kept : list field) : list field :=
  ngx_cl_part kept ++ ngx_te_part kept ++ ngx_rest kept.

Definition ngx_grpc_fields (c : gcfg) (ps : pseudos) (kept : list field) : list field :=
  match ps_method ps, ps_path ps with
  | Some m, Some pa =>
      [(pname PkMethod, m); (pname PkScheme, gc_scheme c);
       (pname PkPath, pa); (pname PkAuthority, gc_authority c)]
      ++ ngx_regular kept
  | _, _ => []
  end.

(** A name nginx's HTTP/2 receiver keeps ([NgxH2.ngx_name] says valid). *)
Definition ngx_valid (n : bytes) : bool :=
  match ngx_name n with Some false => true | _ => false end.

(** A client field that reaches the gRPC server. *)
Definition ngx_passes (f : field) : bool :=
  ngx_valid (fst f) && negb (ngx_grpc_hashed (fst f)).

Definition ngx_view (c : gcall) : gcall :=
  mkGCall (g_path c) (g_ctype c) (filter ngx_passes (g_meta c)) (g_msgs c).

(** ** Lemmas on the field lists *)

Lemma set_ps_add k v ps : set_ps k v ps = ps_add k v ps.
Proof. destruct k, ps as [[] [] [] []]; reflexivity. Qed.

Definition nonpseudo (l : list field) : bool :=
  forallb (fun f : field => negb (is_pseudo (fst f))) l.

Lemma ngx_fields_split fs :
  forall seen ps ps' kept,
  ngx_fields seen ps fs = Some (ps', kept) ->
  exists reg, split_pseudo seen ps fs = Some (ps', reg)
              /\ kept = filter (fun f : field => ngx_valid (fst f)) reg.
Proof.
  induction fs as [|[n v] fs IH]; intros seen ps ps' kept H.
  - cbn in H. injection H as <- <-. exists []. split; reflexivity.
  - cbn [ngx_fields] in H. cbn [split_pseudo].
    destruct (ngx_name n) as [inv|] eqn:N; [|discriminate].
    destruct (negb (ngx_value_ok v)); [discriminate|].
    destruct (is_pseudo n).
    + destruct seen; [discriminate|].
      destruct (pkind_of n) as [k|]; [|discriminate].
      destruct (ngx_pseudo_ok k v); [|discriminate].
      rewrite set_ps_add in H.
      destruct (ps_add k v ps) as [ps1|]; [|discriminate].
      exact (IH _ _ _ _ H).
    + destruct (ngx_fields true ps fs) as [[ps1 kept1]|] eqn:E; [|discriminate].
      injection H as <- <-.
      destruct (IH _ _ _ _ E) as [reg [R K]].
      rewrite R. exists ((n, v) :: reg). split; [reflexivity|].
      cbn [filter fst]. unfold ngx_valid at 1. rewrite N, K.
      destruct inv; reflexivity.
Qed.

Lemma split_pseudo_nonpseudo fs :
  forall seen ps ps' reg,
  split_pseudo seen ps fs = Some (ps', reg) -> nonpseudo reg = true.
Proof.
  induction fs as [|[n v] fs IH]; intros seen ps ps' reg H.
  - cbn in H. injection H as _ <-. reflexivity.
  - cbn [split_pseudo] in H. destruct (is_pseudo n) eqn:P.
    + destruct seen; [discriminate|]. destruct (pkind_of n); [|discriminate].
      destruct (ps_add _ v ps); [|discriminate]. exact (IH _ _ _ _ H).
    + destruct (split_pseudo true ps fs) as [[p1 r1]|] eqn:E; [|discriminate].
      injection H as _ <-. cbn. rewrite P. exact (IH _ _ _ _ E).
Qed.

Lemma split_regular l :
  forall seen ps, nonpseudo l = true -> split_pseudo seen ps l = Some (ps, l).
Proof.
  induction l as [|[n v] l IH]; intros seen ps H; [reflexivity|].
  cbn in H. apply andb_prop in H as [Hn Hl].
  cbn [split_pseudo]. destruct (is_pseudo n); [discriminate|].
  rewrite (IH true ps Hl). reflexivity.
Qed.

Lemma split_four m s pa a R :
  nonpseudo R = true ->
  split_pseudo false ps_empty
    ([(pname PkMethod, m); (pname PkScheme, s); (pname PkPath, pa); (pname PkAuthority, a)] ++ R)
  = Some (mkPseudos (Some m) (Some s) (Some a) (Some pa), R).
Proof.
  intros H. cbn [app split_pseudo is_pseudo pname byte_eqb].
  cbn. rewrite split_regular by exact H. reflexivity.
Qed.

Lemma filter_filter {A} (g h : A -> bool) l :
  filter g (filter h l) = filter (fun x => h x && g x) l.
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn.
  destruct (h x); cbn; [destruct (g x); cbn; rewrite IH; reflexivity|exact IH].
Qed.

Lemma filter_ext' {A} (g h : A -> bool) l :
  (forall x, g x = h x) -> filter g l = filter h l.
Proof.
  intros E. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite E, IH. reflexivity.
Qed.

Lemma forallb_filter {A} (g h : A -> bool) l :
  forallb g l = true -> forallb g (filter h l) = true.
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn. intros H.
  apply andb_prop in H as [H1 H2]. destruct (h x); cbn; [rewrite H1|]; auto.
Qed.

(** [named] removes nothing that a name-only filter keeps. *)
Lemma named_keep n g l :
  g n = true -> named n (filter (fun f : field => g (fst f)) l) = named n l.
Proof. intros Hg. unfold named. exact (named_filter n g l Hg). Qed.

Lemma named_drop n g l :
  g n = false -> named n (filter (fun f : field => g (fst f)) l) = [].
Proof.
  intros Hg. unfold named. induction l as [|f l IH]; [reflexivity|].
  cbn [filter]. destruct (g (fst f)) eqn:G; [|exact IH].
  cbn [filter]. destruct (bytes_eqb (fst f) n) eqn:E; [|exact IH].
  apply bytes_eqb_eq in E. rewrite E, Hg in G. discriminate.
Qed.

Lemma named_in n l f r : named n l = f :: r -> fst f = n /\ In f l.
Proof.
  intros H. assert (Hf : In f (named n l)) by (rewrite H; left; reflexivity).
  unfold named in Hf. apply filter_In in Hf as [Hi He].
  apply bytes_eqb_eq in He. split; assumption.
Qed.

Lemma named_app n l1 l2 : named n (l1 ++ l2) = named n l1 ++ named n l2.
Proof. unfold named. apply filter_app. Qed.

Lemma values_named n l : values n l = map snd (named n l).
Proof. reflexivity. Qed.

Lemma named_regular n kept :
  bytes_eqb cl_name n = false -> bytes_eqb te_name n = false ->
  ngx_grpc_hashed n = false ->
  named n (ngx_regular kept) = named n kept.
Proof.
  intros Hc Ht Hh. unfold ngx_regular, ngx_cl_part, ngx_te_part, ngx_rest.
  rewrite !named_app.
  rewrite (named_keep n (fun x => negb (ngx_grpc_hashed x)) kept) by (rewrite Hh; reflexivity).
  destruct (named cl_name kept) as [|f r]; destruct (ngx_te_trailers kept);
    unfold named; cbn [filter fst]; rewrite ?Hc, ?Ht; reflexivity.
Qed.

Lemma regular_nonpseudo kept : nonpseudo kept = true -> nonpseudo (ngx_regular kept) = true.
Proof.
  intros H. unfold ngx_regular, ngx_cl_part, ngx_te_part, ngx_rest, nonpseudo in *.
  rewrite !forallb_app. rewrite forallb_filter by exact H.
  destruct (named cl_name kept); destruct (ngx_te_trailers kept); reflexivity.
Qed.

Definition cfg_ok (p : mprofile) (c : gcfg) : bool :=
  pseudo_value_ok (mp_pseudo p) PkAuthority (gc_authority c).

Lemma scheme_ok l c : pseudo_value_ok l PkScheme (gc_scheme c) = true.
Proof. destruct l, c as [[] a]; reflexivity. Qed.

Definition chk (p : mprofile) (f : field) : bool :=
  name_ok (mp_name p) (fst f) && value_ok (mp_value p) (snd f) && field_allowed f.

Lemma te_field_ok p : chk p (te_name, trailers_value) = true.
Proof. destruct p as [[] [] ? ?]; reflexivity. Qed.

Lemma cl_consistent_named fs data :
  cl_consistent fs data =
  match named cl_name fs with
  | [] => true
  | [f] => match decimal (snd f) with
           | None => false
           | Some n => Nat.eqb n (length (concat data))
           end
  | _ => false
  end.
Proof. reflexivity. Qed.

Lemma host_agrees_nil s a fs : named host_name fs = [] -> host_agrees_n s a fs = true.
Proof. intros H. unfold host_agrees_n. change (filter _ fs) with (named host_name fs). rewrite H. reflexivity. Qed.

Lemma filter_in_filter {A} (g : A -> bool) l x : In x (filter g l) -> In x l.
Proof. intros H. apply filter_In in H. exact (proj1 H). Qed.

Lemma meta_cl_part kept :
  filter (fun f : field => negb (reserved (fst f))) (ngx_cl_part kept) = [].
Proof. unfold ngx_cl_part. destruct (named cl_name kept); reflexivity. Qed.

Lemma meta_te_part kept :
  filter (fun f : field => negb (reserved (fst f))) (ngx_te_part kept) = [].
Proof. unfold ngx_te_part. destruct (ngx_te_trailers kept); reflexivity. Qed.

(** ** Agreement on the request *)
Theorem ngx_grpc_agree lim p c fs data ch q g ps kept :
  accept p fs data [] = Some q ->
  grpc_read_req lim q = Some g ->
  ngx_h2_section fs = Some (ps, kept) ->
  cfg_ok p c = true ->
  concat ch = concat data ->
  exists q', accept p (ngx_grpc_fields c ps kept) ch [] = Some q'
          /\ grpc_read_req lim q' = Some (ngx_view g).
Proof.
  intros A G N Cf Ch.
  (* the RFC receiver's reading *)
  unfold accept, project in A. cbn [existsb] in A.
  destruct (split_pseudo false ps_empty fs) as [[p0 reg]|] eqn:SP; [|discriminate].
  destruct (ps_method p0) as [m|] eqn:Pm; [|discriminate].
  destruct (ps_scheme p0) as [s|] eqn:Ps; [|discriminate].
  destruct (ps_path p0) as [pa|] eqn:Pp; [|discriminate].
  destruct (path_present s pa) eqn:PPs; [|discriminate].
  destruct (guards p (mkH2Req m s (ps_authority p0) pa reg (concat data) []) data) eqn:Gd;
    [|discriminate].
  injection A as <-.
  assert (PPa : path_present (gc_scheme c) pa = true).
  { unfold path_present. destruct pa as [|b0 pa']; [|apply orb_true_r].
    exfalso. unfold grpc_read_req in G. cbn [q_path q_method q_fields path_ok] in G.
    rewrite andb_false_r in G. discriminate. }
  (* nginx's reading *)
  unfold ngx_h2_section in N.
  destruct (ngx_fields false ps_empty fs) as [[ps1 kept1]|] eqn:NF; [|discriminate].
  destruct (_ && _ && _); [|discriminate]. injection N as E1 E2. subst ps1 kept1.
  destruct (ngx_fields_split _ _ _ _ _ NF) as [reg1 [SP1 K]].
  rewrite SP in SP1. injection SP1 as E1 E2. subst ps reg1.
  pose proof (split_pseudo_nonpseudo _ _ _ _ _ SP) as NPreg.
  (* the guards the client passed *)
  unfold guards in Gd. cbn [q_fields q_trailers q_scheme q_authority] in Gd.
  apply andb_prop in Gd as [Gd Ghost].
  apply andb_prop in Gd as [Gd Gcl].
  apply andb_prop in Gd as [Gd Gps].
  apply andb_prop in Gd as [Gfc _].
  assert (Hin : forall f, In f kept -> chk p f = true).
  { intros f Hf. rewrite K in Hf. apply filter_in_filter in Hf.
    unfold field_checks in Gfc. rewrite forallb_forall in Gfc. exact (Gfc f Hf). }
  assert (Kcl : named cl_name kept = named cl_name reg)
    by (rewrite K; apply named_keep; reflexivity).
  assert (Kte : named te_name kept = named te_name reg)
    by (rewrite K; apply named_keep; reflexivity).
  (* the forwarded request *)
  set (R := ngx_regular kept).
  assert (NPR : nonpseudo R = true).
  { apply regular_nonpseudo. rewrite K. unfold nonpseudo in *.
    apply forallb_filter. exact NPreg. }
  unfold ngx_grpc_fields. rewrite Pm, Pp. fold R.
  unfold accept, project. cbn [existsb]. rewrite split_four by exact NPR.
  cbn [ps_method ps_scheme ps_path ps_authority].
  rewrite PPa.
  (* field checks *)
  assert (FC : field_checks p R = true).
  { unfold field_checks. change (forallb (chk p) R = true).
    unfold R, ngx_regular, ngx_cl_part, ngx_te_part, ngx_rest.
    rewrite !forallb_app. apply andb_true_intro; split; [|apply andb_true_intro; split].
    - destruct (named cl_name kept) as [|f r] eqn:NC; [reflexivity|].
      destruct (named_in _ _ _ _ NC) as [Hf Hk].
      cbn. rewrite andb_true_r. specialize (Hin f Hk).
      destruct f as [fn fv]. cbn in Hf. subst fn. exact Hin.
    - destruct (ngx_te_trailers kept); [cbn; rewrite te_field_ok; reflexivity|reflexivity].
    - apply forallb_forall. intros f Hf. apply filter_in_filter in Hf. exact (Hin f Hf). }
  (* pseudo-header checks *)
  assert (PC : pseudo_checks (mp_pseudo p)
                 (mkH2Req m (gc_scheme c) (Some (gc_authority c)) pa R (concat ch) []) = true).
  { unfold pseudo_checks in Gps |- *. cbn [q_method q_scheme q_path q_authority] in Gps |- *.
    apply andb_prop in Gps as [Gps _]. apply andb_prop in Gps as [Gps Gpa].
    apply andb_prop in Gps as [Gm _].
    rewrite Gm, Gpa, scheme_ok. exact Cf. }
  (* content-length *)
  assert (NR : named cl_name R = ngx_cl_part kept).
  { unfold R, ngx_regular, ngx_te_part, ngx_rest. rewrite !named_app.
    rewrite (named_drop cl_name (fun x => negb (ngx_grpc_hashed x)) kept) by reflexivity.
    unfold ngx_cl_part. destruct (named cl_name kept); destruct (ngx_te_trailers kept);
      reflexivity. }
  assert (CL : cl_consistent R ch = true).
  { rewrite cl_consistent_named, NR. rewrite cl_consistent_named in Gcl.
    unfold ngx_cl_part. rewrite Kcl.
    destruct (named cl_name reg) as [|f [|f' r]]; [reflexivity| |discriminate].
    cbn [snd]. rewrite Ch. exact Gcl. }
  (* Host *)
  assert (HO : forall s' a, host_agrees_n s' a R = true).
  { intros s' a. apply host_agrees_nil.
    unfold R, ngx_regular, ngx_cl_part, ngx_te_part, ngx_rest. rewrite !named_app.
    rewrite (named_drop host_name (fun x => negb (ngx_grpc_hashed x)) kept) by reflexivity.
    destruct (named cl_name kept); destruct (ngx_te_trailers kept); reflexivity. }
  unfold guards. cbn [q_fields q_trailers q_scheme q_authority].
  rewrite FC, PC, CL, HO, orb_true_r. cbn [field_checks forallb andb].
  eexists; split; [reflexivity|].
  (* the gRPC reading *)
  unfold grpc_read_req in G |- *. cbn [q_method q_fields q_path q_body] in G |- *.
  destruct (bytes_eqb m s_post) eqn:Mp; [|discriminate].
  destruct (path_ok pa) eqn:Pa; [|rewrite andb_false_r in G; discriminate].
  rewrite !andb_true_r in G |- *. cbn [andb] in G |- *.
  destruct (existsb (bytes_eqb trailers_value) (values te_name reg)) eqn:Te; [|discriminate].
  (* te: nginx sends "trailers" *)
  assert (TT : ngx_te_trailers kept = true).
  { unfold ngx_te_trailers. rewrite Kte.
    rewrite values_named in Te.
    destruct (named te_name reg) as [|f r] eqn:NT; [discriminate|].
    destruct (named_in _ _ _ _ NT) as [Hf Hk].
    unfold field_checks in Gfc. rewrite forallb_forall in Gfc.
    specialize (Gfc f Hk). apply andb_prop in Gfc as [_ Fa].
    unfold field_allowed in Fa. apply andb_prop in Fa as [_ Fa].
    rewrite Hf in Fa. cbn in Fa. apply bytes_eqb_eq in Fa. rewrite Fa. reflexivity. }
  assert (VTE : values te_name R = [trailers_value]).
  { rewrite values_named. unfold R, ngx_regular, ngx_cl_part, ngx_te_part, ngx_rest.
    rewrite !named_app, TT.
    rewrite (named_drop te_name (fun x => negb (ngx_grpc_hashed x)) kept) by reflexivity.
    destruct (named cl_name kept); reflexivity. }
  rewrite VTE. cbn [existsb]. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl). cbn [orb].
  (* content-type, grpc-encoding: the client's *)
  assert (VCT : values s_content_type R = values s_content_type reg).
  { rewrite !values_named. unfold R. rewrite named_regular by reflexivity.
    rewrite K, named_keep by reflexivity. reflexivity. }
  assert (VGE : values s_grpc_encoding R = values s_grpc_encoding reg).
  { rewrite !values_named. unfold R. rewrite named_regular by reflexivity.
    rewrite K, named_keep by reflexivity. reflexivity. }
  assert (CO : forall ms, compression_ok R ms = compression_ok reg ms)
    by (intros; unfold compression_ok; rewrite VGE; reflexivity).
  rewrite VCT, Ch.
  destruct (values s_content_type reg) as [|ct [|]]; try discriminate.
  destruct (ctype_ok ct); [|discriminate].
  destruct (gdecode lim (concat data)) as [ms| |]; try discriminate.
  rewrite CO. destruct (compression_ok reg ms); [|discriminate].
  injection G as <-. unfold ngx_view. cbn [g_path g_ctype g_meta g_msgs].
  do 2 f_equal.
  (* metadata *)
  unfold R, ngx_regular. rewrite !filter_app, meta_cl_part, meta_te_part.
  cbn [app]. unfold ngx_rest. rewrite K, !filter_filter. apply filter_ext'.
  intros [n v]. unfold ngx_passes. cbn [fst].
  destruct (ngx_valid n), (ngx_grpc_hashed n), (reserved n); reflexivity.
Qed.

Lemma filter_all {A} (g : A -> bool) l : forallb g l = true -> filter g l = l.
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn. intros H.
  apply andb_prop in H as [H1 H2]. rewrite H1, IH by exact H2. reflexivity.
Qed.

(** When every metadata entry is one nginx passes on, the server reads
    exactly the client's call. *)
Corollary ngx_grpc_agree_clean lim p c fs data ch q g ps kept :
  accept p fs data [] = Some q ->
  grpc_read_req lim q = Some g ->
  ngx_h2_section fs = Some (ps, kept) ->
  cfg_ok p c = true ->
  concat ch = concat data ->
  forallb ngx_passes (g_meta g) = true ->
  exists q', accept p (ngx_grpc_fields c ps kept) ch [] = Some q'
          /\ grpc_read_req lim q' = Some g.
Proof.
  intros A G N Cf Ch M.
  destruct (ngx_grpc_agree lim p c fs data ch q g ps kept A G N Cf Ch) as [q' [A' G']].
  exists q'. split; [exact A'|]. rewrite G'. unfold ngx_view. rewrite filter_all by exact M.
  destruct g; reflexivity.
Qed.

(** ** Witnesses for the request *)

(** The two readings as functions, for computing. *)
Definition rfc_reads (lim : nat -> bool) (p : mprofile) (fs : list field) (data : list bytes)
  : option gcall :=
  match accept p fs data [] with Some q => grpc_read_req lim q | None => None end.

Definition ngx_backend_reads (lim : nat -> bool) (p : mprofile) (c : gcfg)
  (fs : list field) (ch : list bytes) : option gcall :=
  match ngx_h2_section fs with
  | Some (ps, kept) =>
      match accept p (ngx_grpc_fields c ps kept) ch [] with
      | Some q => grpc_read_req lim q
      | None => None
      end
  | None => None
  end.

Definition w_cfg : gcfg := mkGCfg false (s2b "backend").

Definition w_call (extra : list field) : list field :=
  [(pname PkMethod, s2b "POST"); (pname PkScheme, s2b "http");
   (pname PkAuthority, s2b "a"); (pname PkPath, s2b "/pkg.Svc/M");
   (s_content_type, s_app_grpc); (te_name, trailers_value)] ++ extra.

(** One message, "hi", cut by nginx at a different place than the
    client cut it. *)
Definition w_data : list bytes := [[x00; x00; x00; x00; x02; x68; x69]].
Definition w_ch : list bytes := [[x00; x00]; [x00; x00; x02; x68]; [x69]].

Definition w_g (meta : list field) : gcall :=
  mkGCall (s2b "/pkg.Svc/M") s_app_grpc meta [mkGMsg false [x68; x69]].

(** A call with ordinary metadata goes through unchanged, for every one
    of the 24 RFC 9113 message-layer profiles. *)
Example ngx_grpc_plain p :
  rfc_reads no_lim p (w_call [(s2b "x-id", s2b "7")]) w_data = Some (w_g [(s2b "x-id", s2b "7")])
  /\ ngx_backend_reads no_lim p w_cfg (w_call [(s2b "x-id", s2b "7")]) w_ch
     = Some (w_g [(s2b "x-id", s2b "7")]).
Proof. destruct p as [[] [] [] []]; split; vm_compute; reflexivity. Qed.

(** gRPC metadata keys may contain "_" (PROTOCOL-HTTP2.md: Header-Name
    is 1*( %x30-39 / %x61-7A / "_" / "-" / ".")).  Every RFC 9113
    receiver accepts the field, nginx's HTTP/2 receiver drops it
    ([underscores_in_headers off]), and the server reads the call
    without it. *)
Theorem ngx_drops_underscore_meta p :
  rfc_reads no_lim p (w_call [(s2b "x_id", s2b "7")]) w_data = Some (w_g [(s2b "x_id", s2b "7")])
  /\ ngx_backend_reads no_lim p w_cfg (w_call [(s2b "x_id", s2b "7")]) w_ch = Some (w_g []).
Proof. destruct p as [[] [] [] []]; split; vm_compute; reflexivity. Qed.

(** "expect" is a valid metadata key, and nothing in HTTP/2 gives it a
    meaning (nginx itself ignores Expect on HTTP/2 streams,
    [ngx_http_test_expect]); [grpc_pass] removes it all the same. *)
Theorem ngx_drops_expect_meta p :
  rfc_reads no_lim p (w_call [(s2b "expect", s2b "x")]) w_data = Some (w_g [(s2b "expect", s2b "x")])
  /\ ngx_backend_reads no_lim p w_cfg (w_call [(s2b "expect", s2b "x")]) w_ch = Some (w_g []).
Proof. destruct p as [[] [] [] []]; split; vm_compute; reflexivity. Qed.

(** Without [te: trailers] the request is not a gRPC call, and nginx
    does not invent one: the server refuses it too. *)
Theorem ngx_no_te_no_call p :
  let fs := [(pname PkMethod, s2b "POST"); (pname PkScheme, s2b "http");
             (pname PkAuthority, s2b "a"); (pname PkPath, s2b "/pkg.Svc/M");
             (s_content_type, s_app_grpc)] in
  rfc_reads no_lim p fs w_data = None /\ ngx_backend_reads no_lim p w_cfg fs w_ch = None.
Proof. destruct p as [[] [] [] []]; split; vm_compute; reflexivity. Qed.

(** The TE rule is a case-insensitive substring search.  From HTTP/2
    nginx has already required TE to be "trailers"; from an HTTP/1.1
    client any TE value containing it -- "xtrailers", "Trailers" --
    becomes "te: trailers" upstream, although RFC 9113 §8.2.2 allows
    only "trailers" itself. *)
Theorem ngx_te_substring :
  ngx_te_trailers [(te_name, s2b "xtrailers")] = true
  /\ field_allowed (te_name, s2b "xtrailers") = false
  /\ ngx_te_trailers [(te_name, s2b "Trailers")] = true
  /\ ngx_te_part [(te_name, s2b "gzip, trailers")] = [(te_name, trailers_value)].
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** The response *)

(** Response header fields nginx does not copy: the module's
    [ngx_http_grpc_hide_headers] (nginx adds its own Date and Server)
    and the hop-by-hop fields of [ngx_http_upstream_headers_in]. *)
Definition ngx_hide_list : list bytes :=
  map s2b ["date"; "server"; "x-accel-expires"; "x-accel-redirect"; "x-accel-limit-rate";
           "x-accel-buffering"; "x-accel-charset"].

Definition ngx_hide_hdr (n : bytes) : bool :=
  existsb (bytes_eqb n) (ngx_hide_list ++ map s2b ["connection"; "keep-alive"; "transfer-encoding"; "upgrade"]).

(** Trailers go through [ngx_http_upstream_process_trailers], which
    applies the hide list only. *)
Definition ngx_hide_tr (n : bytes) : bool := existsb (bytes_eqb n) ngx_hide_list.

Definition ngx_cl_zero (hs : list field) : bool :=
  match named cl_name hs with
  | f :: _ => match NgxReq.atoof (snd f) with Some N0 => true | _ => false end
  | [] => false
  end.

(** nginx's response to the client, given the upstream's header fields,
    DATA payloads and trailer fields; [re] is how nginx cut the DATA
    bytes. *)
Definition ngx_grpc_resp (hs : list field) (data : list bytes) (tr : option (list field))
  (re : list bytes) : list field * list bytes * option (list field) :=
  let H := filter (fun f : field => negb (ngx_hide_hdr (fst f))) hs in
  if match data, tr with [], None => true | _, _ => false end || ngx_cl_zero hs
  then (H, [], None)
  else
    match tr with
    | Some (t0 :: t) => (H, re, Some (filter (fun f : field => negb (ngx_hide_tr (fst f))) (t0 :: t)))
    | _ => (H, re ++ [[]], None)
    end.

Lemma resp_names_kept n : resp_name n = true -> negb (ngx_hide_hdr n) = true /\ negb (ngx_hide_tr n) = true.
Proof.
  unfold resp_name. intros H.
  repeat (apply orb_prop in H as [H|H]); apply bytes_eqb_eq in H; subst n; split; reflexivity.
Qed.

Lemma read_resp_rechunk_tr lim hs d1 d2 t :
  concat d1 = concat d2 -> grpc_read_resp lim hs d1 (Some t) = grpc_read_resp lim hs d2 (Some t).
Proof.
  intros C. unfold grpc_read_resp. rewrite C.
  destruct (values s_status hs) as [|st [|]]; try reflexivity.
  destruct (negb (grpc_ctype hs)); [reflexivity|].
  destruct d1, d2; reflexivity.
Qed.

Lemma read_resp_non_grpc lim hs d1 d2 t1 t2 st :
  values s_status hs = [st] -> grpc_ctype hs = false ->
  grpc_read_resp lim hs d1 t1 = grpc_read_resp lim hs d2 t2.
Proof. intros V B. unfold grpc_read_resp. rewrite V, B. reflexivity. Qed.

Lemma read_resp_tr_filter lim g hs d t :
  (forall n, resp_name n = true -> g n = true) ->
  grpc_read_resp lim hs d (Some (filter (fun f : field => g (fst f)) t))
  = grpc_read_resp lim hs d (Some t).
Proof.
  intros Hg. unfold grpc_read_resp, grpc_status_in.
  rewrite (values_filter s_grpc_status g t (Hg s_grpc_status eq_refl)),
          (values_filter s_grpc_message g t (Hg s_grpc_message eq_refl)).
  reflexivity.
Qed.

Lemma read_resp_hdr_filter lim g hs d t :
  (forall n, resp_name n = true -> g n = true) ->
  grpc_read_resp lim (filter (fun f : field => g (fst f)) hs) d t
  = grpc_read_resp lim hs d t.
Proof.
  intros Hg. unfold grpc_read_resp, grpc_status_in, grpc_ctype, compression_ok.
  rewrite (values_filter s_status g hs (Hg s_status eq_refl)),
          (values_filter s_content_type g hs (Hg s_content_type eq_refl)),
          (values_filter s_grpc_status g hs (Hg s_grpc_status eq_refl)),
          (values_filter s_grpc_message g hs (Hg s_grpc_message eq_refl)),
          (values_filter s_grpc_encoding g hs (Hg s_grpc_encoding eq_refl)).
  reflexivity.
Qed.

(** A response whose stream ended without a status in trailers is read
    from its HTTP status alone (the synthesized status), the same as
    one whose DATA ended the stream. *)
Lemma read_resp_no_status lim hs d1 t1 d2 r :
  (t1 = Some [] \/ (d1 <> [] /\ t1 = None)) -> d2 <> [] ->
  grpc_read_resp lim hs d1 t1 = Some r ->
  grpc_read_resp lim hs d2 None = Some r.
Proof.
  intros Ht Hd2 G. unfold grpc_read_resp in G |- *.
  destruct (values s_status hs) as [|st [|]]; try discriminate.
  destruct (negb (grpc_ctype hs)); [exact G|].
  destruct d2 as [|x d2]; [contradiction|].
  destruct Ht as [-> | [Hd ->]].
  - destruct d1; exact G.
  - destruct d1; [contradiction|exact G].
Qed.

(** For an upstream response without Content-Length, the client behind
    nginx reads the status, message and messages the upstream sent,
    however nginx cut the DATA bytes. *)
Theorem ngx_grpc_resp_agree lim hs data tr re r :
  grpc_read_resp lim hs data tr = Some r ->
  named cl_name hs = [] ->
  concat re = concat data ->
  match ngx_grpc_resp hs data tr re with
  | (H, D, T) => grpc_read_resp lim H D T = Some r
  end.
Proof.
  intros G Ncl Re.
  assert (Z : ngx_cl_zero hs = false) by (unfold ngx_cl_zero; rewrite Ncl; reflexivity).
  assert (Kh : forall n, resp_name n = true -> negb (ngx_hide_hdr n) = true)
    by (intros n Hn; exact (proj1 (resp_names_kept n Hn))).
  assert (Kt : forall n, resp_name n = true -> negb (ngx_hide_tr n) = true)
    by (intros n Hn; exact (proj2 (resp_names_kept n Hn))).
  assert (Hre : re ++ [[]] <> []) by (destruct re; discriminate).
  unfold ngx_grpc_resp. cbv zeta. rewrite Z, orb_false_r.
  destruct data as [|d0 data]; destruct tr as [[|t0 t]|];
    rewrite (read_resp_hdr_filter _ _ _ _ _ Kh).
  - exact (read_resp_no_status lim hs [] (Some []) (re ++ [[]]) r (or_introl eq_refl) Hre G).
  - rewrite (read_resp_tr_filter _ _ _ _ _ Kt).
    rewrite (read_resp_rechunk_tr lim hs re [] _ Re). exact G.
  - exact G.
  - exact (read_resp_no_status lim hs (d0 :: data) (Some []) (re ++ [[]]) r (or_introl eq_refl) Hre G).
  - rewrite (read_resp_tr_filter _ _ _ _ _ Kt).
    rewrite (read_resp_rechunk_tr lim hs re (d0 :: data) _ Re). exact G.
  - assert (Hne : d0 :: data <> []) by discriminate.
    exact (read_resp_no_status lim hs (d0 :: data) None (re ++ [[]]) r (or_intror (conj Hne eq_refl)) Hre G).
Qed.

(** ** Witness for the response
    The upstream sends a header section with "content-length: 0", no
    DATA, and a trailer section with grpc-status 0 (OK).  A gRPC client
    reads status 0.  nginx's HTTP/2 header filter ends the stream at the
    header section, so the client behind nginx gets a header section
    with no grpc-status and no trailers.  The status-mapping table then
    applies ("200 is UNKNOWN because there should be a grpc-status in
    case of truly OK response"), so the client reads UNKNOWN (2) instead
    of OK. *)
Definition w_resp_hs : list field :=
  [(s_status, s_200); (s_content_type, s_app_grpc); (cl_name, s2b "0")].

Theorem ngx_cl0_drops_status :
  grpc_read_resp no_lim w_resp_hs [] (Some [(s_grpc_status, s2b "0")]) = Some (mkGResp 0 [] [])
  /\ ngx_grpc_resp w_resp_hs [] (Some [(s_grpc_status, s2b "0")]) [] = (w_resp_hs, [], None)
  /\ grpc_read_resp no_lim w_resp_hs [] None = Some (mkGResp 2 [] []).
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Trailers-Only goes through as Trailers-Only. *)
Example ngx_trailers_only :
  let hs := [(s_status, s_200); (s_content_type, s_app_grpc); (s_grpc_status, s2b "12")] in
  ngx_grpc_resp hs [] None [] = (hs, [], None)
  /\ grpc_read_resp no_lim hs [] None = Some (mkGResp 12 [] []).
Proof. split; vm_compute; reflexivity. Qed.
