(** * Two hops: the header section the back end sees, and the first
    request on a connection

    The pair theorems ([ReqFwd.be_stream_prefix], [ReqFwdDev],
    [EnvoyPair]) compare what the back end takes from a connection with
    what the front end forwarded on three components: method, target and
    content.  Two classes of Kettle's attacks live in the header section
    instead, so the comparison has to include it.

    - *Header disguise across two hops* (V-H / H-V, Kettle 2025): a field
      visible to the front end and hidden from the back end, or the other
      way round.  [ffaithful_spec]: every RFC profile reading what a
      re-serialising front end wrote sees the field list the front end
      wrote (up to SP runs in values).  [ffaithful_ngx]: nginx as a back
      end sees exactly the written fields whose names are letters, digits
      and '-' ([NgxHeaders.nview]), values trimmed, in the same order.
      Read off: [two_hop_no_hv] (the back end never sees a field the front
      end did not write, so H-V needs a front end that forwards bytes it
      did not parse as fields); [two_hop_rfc_values] (an RFC back end sees
      every written field); [two_hop_ngx_values], [two_hop_ngx_hides]
      (nginx sees every written field with an alnum-dash name and hides
      the others: a V-H whose only cause is the name filter).
      [hap_ngx_vh]: HAProxy forwards [X_A: 1], nginx behind it does not
      see it.  [verbatim_rfc_same_fields]: even a front end that forwards
      the received bytes unchanged cannot produce V-H/H-V with two RFC
      readers; [ngx_verbatim_vh] shows the nginx name filter doing it.

    - *First-request validation and routing* (Kettle 2022): the front end
      validates (or routes) only the first request on a connection and
      forwards the rest.  [pair_hosts]: the Host the back end reads for
      the i-th request is the Host the front end wrote for it.  So
      [validation_each_safe]: a front end that validates every request's
      Host lets through no request whose Host the back end reads as
      invalid; [routing_each_safe]: a back end that routes by Host routes
      each request where the front end meant it to, and a back end that
      routes the whole connection by its first request does too when the
      front end keeps one Host per upstream connection.
      [first_request_validation_bypass]: validating only the first request
      lets [Host: internal] through to the back end.

    Back ends with the header section: [fbe_spec] (any profile) and
    [fbe_ngx]; the Envoy back end's version is [EnvoyPair.env_reads_hosts].
    Front ends: every class whose writes are [ReqFwdDev.qw_ok_ctl]
    (nginx [ngx_front_ctl], HAProxy [hap_front], the browser, Pingora,
    Envoy with an RFC target). *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Prefix Stream H1Ser FwdSer ReqFwd Pair Ambiguity ReqFwdDev NgxReqLine NgxHeaders NgxReq Deviation.
From FvHttp Require ConnState EnvoyPair NgxNode.
From FvHttp Require CompSpec CompStream CompRefine.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** Back ends that report the header section *)

(** Method, target, field list, content. *)
Definition fview : Type := bytes * bytes * list field * bytes.

Definition fbackend := bytes -> option (fview * bytes).

Definition fbe_spec (q : Profile) : fbackend := fun x =>
  match spec q x with
  | OAccept r rest _ => Some ((req_method r, req_target r, req_fields r, req_body r), rest)
  | _ => None
  end.

(** nginx's own field list, values trimmed (what [$http_*] and the
    upstream modules read). *)
Definition fbe_ngx (lim : nat) : fbackend := fun x =>
  match ngx_req lim x with
  | NAccept m t _ fs b r _ => Some ((m, t, map tp fs, b), r)
  | _ => None
  end.

(** The back end saw [v] where the front end wrote [w]; [R] relates the
    field list seen to the field list written. *)
Definition sees (R : list field -> list field -> Prop) (v : fview) (w : qwrite) : Prop :=
  match v with (m, t, fs, b) => m = qw_m w /\ t = qw_t w /\ R fs (qw_fs w) /\ b = qw_body w end.

Definition ffaithful_on (P : qwrite -> Prop) (R : list field -> list field -> Prop) (be : fbackend) : Prop :=
  be [] = None /\
  forall w y, P w ->
    match be (qw_bytes w ++ y) with
    | Some (v, r) => sees R v w /\ r = y
    | None => True
    end.

Fixpoint fbe_stream (be : fbackend) (fuel : nat) (x : bytes) : list fview :=
  match fuel with
  | 0 => []
  | S fuel' =>
      match be x with
      | Some (v, r) => v :: fbe_stream be fuel' r
      | None => []
      end
  end.

Definition fbe_mr (be : fbackend) : CompStream.mreader fview byte := fun x =>
  match be x with Some (v, r) => CompStream.MAcc v r false | None => CompStream.MRej end.

Lemma fbe_stream_mstream be fuel : forall x, fbe_stream be fuel x = CompStream.mstream (fbe_mr be) fuel x.
Proof.
  induction fuel as [|f IH]; intros x; [reflexivity|]. cbn [fbe_stream CompStream.mstream].
  unfold fbe_mr. destruct (be x) as [[v r]|]; [|reflexivity]. rewrite IH. reflexivity.
Qed.

(** The connection step: what the back end takes, request by request, is
    what the front end forwarded, header section included. *)
Theorem fbe_stream_prefix (P : qwrite -> Prop) R be fuel : forall ws,
  ffaithful_on P R be -> Forall P ws ->
  exists k, k <= length ws /\ Forall2 (sees R) (fbe_stream be fuel (qstream ws)) (firstn k ws).
Proof.
  (* an instance of [CompRefine.hop_safe] *)
  intros ws [Hn Hf] Hws.
  assert (F : CompRefine.faithful_mr qw_bytes (fun w => w) (sees R) P (fbe_mr be)).
  { split.
    - intros q r c E. unfold fbe_mr in E. rewrite Hn in E. discriminate E.
    - intros w y q r c Hw E. specialize (Hf w y Hw). unfold fbe_mr in E.
      destruct (be (qw_bytes w ++ y)) as [[v r']|]; [|discriminate E].
      injection E as <- <- <-. destruct Hf as [Hs ->]. auto. }
  destruct (CompRefine.hop_safe _ _ _ qw_bytes (fun w => w) (sees R) P (fbe_mr be) F fuel ws Hws) as (k & Hk & G).
  exists k. rewrite length_map in Hk. split; [exact Hk|].
  rewrite fbe_stream_mstream. rewrite map_id in G. exact G.
Qed.

(** *** Any RFC profile *)

Lemma ffaithful_spec q : ffaithful_on qw_ok_ctl fs_sim (fbe_spec q).
Proof.
  split; [unfold fbe_spec; rewrite spec_nil; reflexivity|].
  intros [hx m t fs fr body] y (Hx & Hok & Hfr). unfold fbe_spec, qw_bytes.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (spec q (qser hx m t fs fr body ++ y)) as [r rest c| |] eqn:E; try exact I.
  apply spec_accept in E.
  destruct (req_unique _ _ _ _ _ _ _ _ _ E (qser_roundtrip_ctl hx m t fs fr body y Hx Hok Hfr))
    as ((Hm & Ht & _ & Hfs & Hb & _) & ->).
  cbn in Hm, Ht, Hfs, Hb. cbn. auto.
Qed.

(** *** nginx *)

Lemma ngx_req_shape lim x m t v fs b r c :
  ngx_req lim x = NAccept m t v fs b r c ->
  exists x1, ngx_reqline x = LDone (m, t, v) x1 /\
    ((fst v = 0 /\ fs = []) \/ exists x2, ngx_headers x1 = HDone fs x2).
Proof.
  intros H. unfold ngx_req in H.
  destruct (ngx_reqline x) as [[[m0 t0] v0] x1| |]; try discriminate.
  exists x1.
  destruct (match rl_host m0 t0 with Some h => negb (validate_host h) | None => false end); [discriminate|].
  destruct (fst v0 =? 0) eqn:E0.
  - injection H as <- <- <- <- _ _ _. split; [reflexivity|]. left. split; [apply Nat.eqb_eq, E0|reflexivity].
  - destruct (ngx_headers x1) as [fsn x2| |] eqn:Eh; try discriminate.
    assert (fs = fsn /\ m = m0 /\ t = t0 /\ v = v0) as (-> & -> & -> & ->).
    { repeat match type of H with
        | context [match ?e with _ => _ end] => destruct e; try discriminate
        | context [if ?e then _ else _] => destruct e; try discriminate
        end;
      injection H as <- <- <- <- _ _ _; auto. }
    split; [reflexivity|]. right. exists x2. reflexivity.
Qed.

(** When nginx and an RFC receiver it agrees with both accept, nginx's
    field list is the RFC one with the names nginx ignores left out and
    values trimmed. *)
Theorem ngx_req_fields lim p x m t v fs b r c rq r' c' :
  ngx_agree_profile p -> ngx_req lim x = NAccept m t v fs b r c -> Req p x rq r' c' ->
  map tp fs = nview (req_fields rq).
Proof.
  intros (Hu & Hcw & Hcr & Hnu & Hw & _) H HR.
  destruct (ngx_req_shape lim x m t v fs b r c H) as (x1 & Erl & Hsh).
  apply ngx_reqline_refines in Erl.
  inversion HR as [x0 mq tq maj minor fsq x1q body trq x' forced close Hhead Hmaj Ht Hh _ Hb0 Hcl]; subst.
  destruct (ngx_rl_agree p x m t v x1 mq tq _ fsq x1q Erl Hhead) as (_ & _ & Hv1 & HF).
  destruct Hsh as [[Hv0 _]|(x2 & Eh)]; [rewrite Hv1 in Hv0; discriminate|].
  destruct (nginx_fields_agree p x1 fsq x1q fs x2 Hu Hcw Hcr Hnu Hw HF Eh) as [_ Hview].
  exact Hview.
Qed.

Definition nview_rel (seen written : list field) : Prop := seen = nview written.

Lemma ffaithful_ngx lim : ffaithful_on qw_ok_ctl nview_rel (fbe_ngx lim).
Proof.
  split; [reflexivity|].
  intros [hx m t fs fr body] y (Hx & Hok & Hfr). unfold fbe_ngx, qw_bytes.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (ngx_req lim (qser hx m t fs fr body ++ y)) as [m' t' v' fs' b' r' c'| |] eqn:E;
    try exact I.
  pose proof (qser_roundtrip_ctl hx m t fs fr body y Hx Hok Hfr) as HR.
  destruct (ngx_req_agree lim strict_ctl _ _ _ _ _ _ _ _ _ _ _ strict_ctl_ngx E HR) as (Hm & Ht & Hb & Hr).
  pose proof (ngx_req_fields lim strict_ctl _ _ _ _ _ _ _ _ _ _ _ strict_ctl_ngx E HR) as Hf.
  cbn in Hm, Ht, Hb, Hf. subst. cbn. unfold nview_rel. auto.
Qed.

(** ** Header disguise across two hops (V-H / H-V) *)

Definition seen_fields (v : fview) : list field := match v with (_, _, fs, _) => fs end.

Lemma sees_fields R v w : sees R v w -> R (seen_fields v) (qw_fs w).
Proof. destruct v as [[[m t] fs] b]. intros (_ & _ & H & _). exact H. Qed.

(** H-V needs bytes the front end did not parse as fields: every field an
    RFC back end or nginx sees behind a re-serialising front end is (up to
    SP runs) a field the front end wrote. *)
Lemma fs_sim_in fs fs' f : fs_sim fs fs' -> In f fs -> exists g, In g fs' /\ fsim f g.
Proof.
  intros H. revert f. induction H as [|a b l l' Hab _ IH]; intros f Hin; [destruct Hin|].
  destruct Hin as [<-|Hin].
  - exists b. split; [left; reflexivity|exact Hab].
  - destruct (IH f Hin) as (g & Hg & Hfg). exists g. split; [right; exact Hg|exact Hfg].
Qed.

Lemma nview_in fs f : In f (nview fs) -> In f fs.
Proof. unfold nview. intros H. apply filter_In in H. apply H. Qed.

Theorem two_hop_no_hv q lim fuel ws :
  Forall qw_ok_ctl ws ->
  (exists k, k <= length ws /\
     Forall2 (fun v w => forall f, In f (seen_fields v) -> exists g, In g (qw_fs w) /\ fsim f g)
       (fbe_stream (fbe_spec q) fuel (qstream ws)) (firstn k ws)) /\
  (exists k, k <= length ws /\
     Forall2 (fun v w => forall f, In f (seen_fields v) -> In f (qw_fs w))
       (fbe_stream (fbe_ngx lim) fuel (qstream ws)) (firstn k ws)).
Proof.
  intros H. split.
  - destruct (fbe_stream_prefix _ _ _ fuel ws (ffaithful_spec q) H) as (k & Hk & HF).
    exists k. split; [exact Hk|]. eapply Forall2_impl; [|exact HF].
    intros v w Hs f Hf. exact (fs_sim_in _ _ f (sees_fields _ _ _ Hs) Hf).
  - destruct (fbe_stream_prefix _ _ _ fuel ws (ffaithful_ngx lim) H) as (k & Hk & HF).
    exists k. split; [exact Hk|]. eapply Forall2_impl; [|exact HF].
    intros v w Hs f Hf. apply sees_fields in Hs. unfold nview_rel in Hs. rewrite Hs in Hf.
    exact (nview_in _ _ Hf).
Qed.

(** An RFC back end sees every written field: for every name, the same
    values (up to SP runs). *)
Lemma fs_sim_values n fs fs' : fs_sim fs fs' -> map sq (field_values n fs) = map sq (field_values n fs').
Proof.
  induction 1 as [|[a av] [b bv] l l' [Hn Hv] _ IH]; [reflexivity|].
  cbn [fst snd] in Hn, Hv. subst b. unfold field_values in *. cbn [filter fst].
  destruct (bytes_eqb (lower a) n); cbn [map snd]; [rewrite Hv, IH; reflexivity|exact IH].
Qed.

Theorem two_hop_rfc_values q fuel ws :
  Forall qw_ok_ctl ws ->
  exists k, k <= length ws /\
    Forall2 (fun v w => forall n, map sq (field_values n (seen_fields v)) = map sq (field_values n (qw_fs w)))
      (fbe_stream (fbe_spec q) fuel (qstream ws)) (firstn k ws).
Proof.
  intros H. destruct (fbe_stream_prefix _ _ _ fuel ws (ffaithful_spec q) H) as (k & Hk & HF).
  exists k. split; [exact Hk|]. eapply Forall2_impl; [|exact HF].
  intros v w Hs n. exact (fs_sim_values n _ _ (sees_fields _ _ _ Hs)).
Qed.

(** nginx: names made of letters, digits and '-' are seen exactly; any
    other name is hidden. *)
Lemma alnum_dash_lower : forall b, alnum_dash (lower_byte b) = alnum_dash b.
Proof. intros b; destruct b; vm_compute; reflexivity. Qed.

Lemma forallb_alnum_dash_lower u : forallb alnum_dash (lower u) = forallb alnum_dash u.
Proof. unfold lower. induction u as [|b u IH]; [reflexivity|]. cbn [map forallb]. rewrite alnum_dash_lower, IH. reflexivity. Qed.

Lemma nview_values n fs : forallb alnum_dash n = true -> field_values n (nview fs) = field_values n fs.
Proof.
  intros Hn. unfold field_values, nview. induction fs as [|[a v] fs IH]; [reflexivity|].
  cbn [filter fst]. destruct (forallb alnum_dash a) eqn:Ea; cbn [filter fst].
  - destruct (bytes_eqb (lower a) n); cbn [map]; rewrite IH; reflexivity.
  - destruct (bytes_eqb (lower a) n) eqn:E; [|exact IH].
    apply bytes_eqb_eq in E. subst n. rewrite forallb_alnum_dash_lower, Ea in Hn. discriminate.
Qed.

Lemma nview_hides n fs : forallb alnum_dash n = false -> field_values n (nview fs) = [].
Proof.
  intros Hn. unfold field_values, nview. induction fs as [|[a v] fs IH]; [reflexivity|].
  cbn [filter fst]. destruct (forallb alnum_dash a) eqn:Ea; cbn [filter fst]; [|exact IH].
  destruct (bytes_eqb (lower a) n) eqn:E; [|exact IH].
  apply bytes_eqb_eq in E. subst n. rewrite forallb_alnum_dash_lower, Ea in Hn. discriminate.
Qed.

Theorem two_hop_ngx_values lim fuel ws :
  Forall qw_ok_ctl ws ->
  exists k, k <= length ws /\
    Forall2 (fun v w => forall n,
               (forallb alnum_dash n = true -> field_values n (seen_fields v) = field_values n (qw_fs w)) /\
               (forallb alnum_dash n = false -> field_values n (seen_fields v) = []))
      (fbe_stream (fbe_ngx lim) fuel (qstream ws)) (firstn k ws).
Proof.
  intros H. destruct (fbe_stream_prefix _ _ _ fuel ws (ffaithful_ngx lim) H) as (k & Hk & HF).
  exists k. split; [exact Hk|]. eapply Forall2_impl; [|exact HF].
  intros v w Hs n. apply sees_fields in Hs. unfold nview_rel in Hs. rewrite Hs.
  split; [apply nview_values|apply nview_hides].
Qed.

(** The framing fields and Host are alnum-dash, so nginx sees them as
    written. *)
Lemma framing_names_alnum_dash :
  forallb alnum_dash s_host = true /\ forallb alnum_dash s_content_length = true /\
  forallb alnum_dash s_transfer_encoding = true /\ forallb alnum_dash s_connection = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** *** Witnesses *)

(** HAProxy in front forwards a field whose name has '_'; nginx behind it
    ignores it ([NgxHeaders.ngx_ignore_bad_names_needed]), an RFC back end
    sees it.  A V-H, harmless for framing (no framing name can contain
    '_'), relevant to any check the front end makes on such a field. *)
Definition vh_fs : list field := [(s2b "Host", s2b "a"); (s2b "X_A", s2b "1")].
Definition vh_w : qwrite := hap_fwd_req (fun b => [b]) (s2b "GET") (s2b "/") vh_fs false [] [].

Theorem hap_ngx_vh :
  hap_front vh_w /\
  field_values (s2b "x_a") (qw_fs vh_w) = [s2b "1"] /\
  map (fun v => field_values (s2b "x_a") (seen_fields v)) (fbe_stream (fbe_ngx 4096) 2 (qstream [vh_w])) = [[]] /\
  map (fun v => field_values (s2b "x_a") (seen_fields v)) (fbe_stream (fbe_spec strict) 2 (qstream [vh_w])) =
    [[s2b "1"]].
Proof.
  split; [|split; [|split]]; [|vm_compute; reflexivity..].
  exists (fun b => [b]), (s2b "GET"), (s2b "/"), vh_fs, false, [], [].
  split; [reflexivity|]. split; [vm_compute; reflexivity|]. intros H; discriminate H.
Qed.

(** A front end that forwards the bytes it received, unchanged: with two
    RFC readers it still cannot disguise a field (they read the same
    list, [Ambiguity.req_unique]). *)
Theorem verbatim_rfc_same_fields p q x r1 rest1 c1 r2 rest2 c2 :
  spec p x = OAccept r1 rest1 c1 -> spec q x = OAccept r2 rest2 c2 ->
  rest1 = rest2 /\ forall n, map sq (field_values n (req_fields r1)) = map sq (field_values n (req_fields r2)).
Proof.
  intros E1 E2. apply spec_accept in E1, E2.
  destruct (req_unique _ _ _ _ _ _ _ _ _ E1 E2) as ((_ & _ & _ & Hfs & _) & ->).
  split; [reflexivity|]. intros n. exact (fs_sim_values n _ _ Hfs).
Qed.

(** ... but a reader with a deviation can.  nginx reading the bytes the
    client sent does not see [X_A]; passed on verbatim, an RFC back end
    does (H-V).  A re-serialising nginx front end does not forward it at
    all ([two_hop_no_hv]). *)
Definition w_us : bytes := req_of ["GET / HTTP/1.1"; "Host: a"; "X_A: 1"] [].

Theorem ngx_verbatim_vh :
  map (fun v => field_values (s2b "x_a") (seen_fields v)) (fbe_stream (fbe_ngx 4096) 2 w_us) = [[]] /\
  map (fun v => field_values (s2b "x_a") (seen_fields v)) (fbe_stream (fbe_spec strict) 2 w_us) = [[s2b "1"]].
Proof. split; vm_compute; reflexivity. Qed.

(** ** First-request validation and routing *)

Definition w_host (w : qwrite) : bytes := hd [] (field_values s_host (qw_fs w)).
Definition v_host (v : fview) : bytes := hd [] (field_values s_host (seen_fields v)).

(** A Host value has no SP, so SP runs cannot matter in it. *)
Lemma host_value_nosp : alpha_ok (fun b => negb (isSP b)) host_value = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sq_nosp u : Forall (fun b => negb (isSP b) = true) u -> sq u = u.
Proof.
  induction 1 as [|b u Hb _ IH]; [reflexivity|].
  cbn. apply negb_true_iff in Hb. rewrite Hb, IH. reflexivity.
Qed.

Lemma host_ok_hd fs : host_ok 1 fs = true -> sq (hd [] (field_values s_host fs)) = hd [] (field_values s_host fs).
Proof.
  unfold host_ok. rewrite !andb_true_iff. intros [_ Hall].
  destruct (field_values s_host fs) as [|h hs]; [reflexivity|].
  cbn [forallb] in Hall. apply andb_true_iff in Hall as [Hh _]. apply matchb_spec in Hh.
  cbn [hd]. apply sq_nosp. exact (alpha_ok_sound _ _ _ host_value_nosp Hh).
Qed.

Lemma qw_ok_ctl_host w : qw_ok_ctl w -> sq (w_host w) = w_host w.
Proof.
  intros (_ & Hok & _). unfold qser_ok_ctl in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[_ Hh] _]. exact (host_ok_hd _ Hh).
Qed.

Lemma in_firstn {A} k (l : list A) a : In a (firstn k l) -> In a l.
Proof.
  revert l. induction k as [|k IH]; intros [|b l] H; cbn in H; try contradiction.
  destruct H as [<-|H]; [left; reflexivity|right; exact (IH l H)].
Qed.

Lemma hd_map_sq l : hd [] (map sq l) = sq (hd [] l).
Proof. destruct l; reflexivity. Qed.

(** The Host the back end reads, up to SP runs (which a Host value cannot
    have), is the Host the front end wrote. *)
Lemma sees_host_spec v w : qw_ok_ctl w -> sees fs_sim v w -> sq (v_host v) = w_host w.
Proof.
  intros Hw Hs. apply sees_fields in Hs. unfold v_host.
  rewrite <- hd_map_sq, (fs_sim_values s_host _ _ Hs), hd_map_sq. exact (qw_ok_ctl_host w Hw).
Qed.

Lemma sees_host_ngx v w : sees nview_rel v w -> v_host v = w_host w.
Proof.
  intros Hs. apply sees_fields in Hs. unfold nview_rel in Hs. unfold v_host, w_host.
  rewrite Hs, nview_values; [reflexivity|vm_compute; reflexivity].
Qed.

(** The Hosts the back end reads on a connection are, position by
    position, the Hosts the front end wrote. *)
Theorem pair_hosts q lim fuel ws :
  Forall qw_ok_ctl ws ->
  (exists k, k <= length ws /\
     map (fun v => sq (v_host v)) (fbe_stream (fbe_spec q) fuel (qstream ws)) = map w_host (firstn k ws)) /\
  (exists k, k <= length ws /\
     map v_host (fbe_stream (fbe_ngx lim) fuel (qstream ws)) = map w_host (firstn k ws)).
Proof.
  intros H. split.
  - destruct (fbe_stream_prefix _ _ _ fuel ws (ffaithful_spec q) H) as (k & Hk & HF).
    exists k. split; [exact Hk|].
    assert (Hok : Forall qw_ok_ctl (firstn k ws)).
    { apply Forall_forall. intros w Hw. eapply Forall_forall; [exact H|]. exact (in_firstn k ws w Hw). }
    clear H. revert Hok. induction HF as [|v w vs ws' Hs _ IH]; intros Hok; [reflexivity|].
    inversion Hok; subst. cbn [map]. rewrite (sees_host_spec v w), IH; auto.
  - destruct (fbe_stream_prefix _ _ _ fuel ws (ffaithful_ngx lim) H) as (k & Hk & HF).
    exists k. split; [exact Hk|].
    induction HF as [|v w vs ws' Hs _ IH]; [reflexivity|].
    cbn [map]. rewrite (sees_host_ngx v w Hs), IH. reflexivity.
Qed.

Lemma Forall_firstn_of {A} (P : A -> Prop) k l : Forall P l -> Forall P (firstn k l).
Proof.
  intros H. apply Forall_forall. intros a Ha. eapply Forall_forall; [exact H|]. exact (in_firstn k l a Ha).
Qed.

Lemma Forall_of_map {A B} (P : B -> Prop) (f : A -> B) l : Forall P (map f l) -> Forall (fun x => P (f x)) l.
Proof. induction l as [|a l IH]; intros H; [constructor|]. inversion H; subst. constructor; auto. Qed.

Lemma Forall_map_of {A B} (P : B -> Prop) (f : A -> B) l : Forall (fun x => P (f x)) l -> Forall P (map f l).
Proof. induction 1; constructor; auto. Qed.

(** *** Validation: every request, or only the first *)

(** A front end that validates the Host of every request it forwards:
    every request the back end reads carries a valid Host. *)
Theorem validation_each_safe (valid : bytes -> bool) q lim fuel ws :
  Forall qw_ok_ctl ws -> Forall (fun w => valid (w_host w) = true) ws ->
  Forall (fun v => valid (sq (v_host v)) = true) (fbe_stream (fbe_spec q) fuel (qstream ws)) /\
  Forall (fun v => valid (v_host v) = true) (fbe_stream (fbe_ngx lim) fuel (qstream ws)).
Proof.
  intros H Hv. destruct (pair_hosts q lim fuel ws H) as [(k1 & _ & E1) (k2 & _ & E2)].
  split.
  - apply (Forall_of_map (fun h => valid h = true) (fun v => sq (v_host v))). rewrite E1.
    apply Forall_map_of. exact (Forall_firstn_of _ k1 ws Hv).
  - apply (Forall_of_map (fun h => valid h = true) v_host). rewrite E2.
    apply Forall_map_of. exact (Forall_firstn_of _ k2 ws Hv).
Qed.

(** Validating only the first request: the second one, with an invalid
    Host, reaches the back end.  The writes are Envoy's ([env_w]); any
    front end that validates the first request only behaves the same. *)
Definition valid_a (h : bytes) : bool := bytes_eqb h (s2b "a").

Definition fr_ws : list qwrite :=
  [EnvoyPair.env_w (s2b "a") (s2b "/a"); EnvoyPair.env_w (s2b "internal") (s2b "/admin")].

Theorem first_request_validation_bypass :
  Forall qw_ok_ctl fr_ws /\
  valid_a (w_host (hd (EnvoyPair.env_w [] []) fr_ws)) = true /\
  map w_host fr_ws = [s2b "a"; s2b "internal"] /\
  map (fun v => sq (v_host v)) (fbe_stream (fbe_spec strict) 3 (qstream fr_ws)) = [s2b "a"; s2b "internal"] /\
  map v_host (fbe_stream (fbe_ngx 4096) 3 (qstream fr_ws)) = [s2b "a"; s2b "internal"] /\
  valid_a (s2b "internal") = false.
Proof.
  split; [|repeat split; vm_compute; reflexivity].
  unfold fr_ws. constructor; [|constructor; [|constructor]].
  all: split; [exact hex_hx_ok|split; [vm_compute; reflexivity|vm_compute; split; reflexivity]].
Qed.

(** *** Routing: each request by its own Host, or the connection by the first *)

(** Route the whole connection by its first request. *)
Definition pin (hs : list bytes) : list bytes :=
  match hs with [] => [] | h :: _ => map (fun _ => h) hs end.

Lemma map_const_id (h : bytes) (hs : list bytes) : (forall x, In x hs -> x = h) -> map (fun _ => h) hs = hs.
Proof.
  induction hs as [|x hs IH]; intros H; [reflexivity|]. cbn [map].
  rewrite (H x (in_eq x hs)), IH; [reflexivity|]. intros y Hy. exact (H y (or_intror Hy)).
Qed.

Lemma pin_const (h : bytes) (hs : list bytes) : (forall x, In x hs -> x = h) -> pin hs = hs.
Proof.
  intros H. destruct hs as [|x hs]; [reflexivity|]. cbn [pin].
  pose proof (H x (in_eq x hs)) as Hx. subst x. apply map_const_id. exact H.
Qed.

Lemma hosts_const h k ws : (forall w, In w ws -> w_host w = h) ->
  forall x, In x (map w_host (firstn k ws)) -> x = h.
Proof.
  intros H x Hx. apply in_map_iff in Hx as (w & <- & Hw). exact (H w (in_firstn k ws w Hw)).
Qed.

(** A back end that routes each request by its Host routes it where the
    front end meant ([pair_hosts]).  A back end that routes the whole
    connection by its first request does too, when the front end puts
    only requests for one Host on an upstream connection. *)
Theorem routing_first_safe q lim fuel ws h :
  Forall qw_ok_ctl ws -> (forall w, In w ws -> w_host w = h) ->
  (exists k, k <= length ws /\
     pin (map (fun v => sq (v_host v)) (fbe_stream (fbe_spec q) fuel (qstream ws))) = map w_host (firstn k ws)) /\
  (exists k, k <= length ws /\
     pin (map v_host (fbe_stream (fbe_ngx lim) fuel (qstream ws))) = map w_host (firstn k ws)).
Proof.
  intros H Hh. destruct (pair_hosts q lim fuel ws H) as [(k1 & Hk1 & E1) (k2 & Hk2 & E2)].
  split; [exists k1|exists k2]; (split; [assumption|]);
    [rewrite E1|rewrite E2]; apply (pin_const h), (hosts_const h _ _ Hh).
Qed.

(** One upstream connection, two Hosts: routing by the first request
    sends the second to "a" ([EnvoyPair.env_pool_first_routing] is the
    same shape with Envoy's connection pool). *)
Theorem first_request_routing_pair :
  map (fun v => sq (v_host v)) (fbe_stream (fbe_spec strict) 3 (qstream fr_ws)) = [s2b "a"; s2b "internal"] /\
  pin (map (fun v => sq (v_host v)) (fbe_stream (fbe_spec strict) 3 (qstream fr_ws))) = [s2b "a"; s2b "a"].
Proof. split; vm_compute; reflexivity. Qed.

(** ** The front ends *)

(** The front-end classes whose writes are [qw_ok_ctl]. *)
Lemma hap_front_ctl w : hap_front w -> qw_ok_ctl w.
Proof. intros H. exact (qw_ok_ctl_wider w (hap_front_ok w H)). Qed.

Corollary two_hop_hap_ngx lim fuel ws :
  Forall hap_front ws ->
  exists k, k <= length ws /\
    Forall2 (fun v w => forall n,
               (forallb alnum_dash n = true -> field_values n (seen_fields v) = field_values n (qw_fs w)) /\
               (forallb alnum_dash n = false -> field_values n (seen_fields v) = []))
      (fbe_stream (fbe_ngx lim) fuel (qstream ws)) (firstn k ws).
Proof. intros H. apply two_hop_ngx_values. eapply Forall_impl; [|exact H]. exact hap_front_ctl. Qed.

Corollary two_hop_ngx_rfc q fuel ws :
  Forall NgxNode.ngx_front_ctl ws ->
  exists k, k <= length ws /\
    Forall2 (fun v w => forall n, map sq (field_values n (seen_fields v)) = map sq (field_values n (qw_fs w)))
      (fbe_stream (fbe_spec q) fuel (qstream ws)) (firstn k ws).
Proof. intros H. apply two_hop_rfc_values. eapply Forall_impl; [|exact H]. exact NgxNode.ngx_front_ctl_ok. Qed.
