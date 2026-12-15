(** * Deviations in body framing: CL.0, H2.0, 0.CL

    [Deviation.v] has deviation vocabularies for chunk lines ([ChunkDev])
    and field sections ([HeaderDev]); the body-framing step [Spec.ReqBody]
    had none.  [Kettle.cl0_needs_a_deviation] shows why that mattered: on
    the CL.0 payload every RFC profile reads the content, so the CL.0
    reading has to be a deviation, and there was nowhere to put it.  The
    pair theorems ([Pair.pair_ngx_hap] etc.) could therefore not say
    anything about the family -- not "impossible", but "not expressible".

    The deviation is a predicate on the request head: for which method and
    target this hop does not read the content a Content-Length announces.
    That covers the shapes the published attacks use: a server that never
    reads it ([cl0_all]), one that skips it for some methods ([cl0_methods],
    e.g. GET/HEAD/OPTIONS), and one that answers some paths before reading
    it and keeps the connection (static files, redirects, error pages:
    [cl0_paths]).  The last one is also the "answered, not closed" ending
    [Stream.stop] lacks: the hop accepts the request with an empty body and
    goes on reading the connection right where the head ended.

    - [XReqBody], [XReq]: [Spec.ReqBody] and [Spec.Req] with the deviation.
      When it fires (Content-Length framing only: no Transfer-Encoding, not
      CONNECT), the body is empty and the remainder starts at the end of
      the head; the framing fields are still checked ([Framing]).
    - [xreq_rfc]: with no deviation, [XReq] is [Req].
    - [be_xspec]: the executable back end; [be_xspec_sound]: what it
      returns is an [XReq] reading.
    - [faithful_xspec]: the pair theorems survive a CL.0 back end on every
      write where the deviation does not fire or there is no content to
      skip; [pair_ngx_xspec] reads that off for nginx in front.
    - [cl0_backend_smuggles]: and that condition is necessary: nginx in
      front of a CL.0 back end, on the Kettle payload, gives the back end
      a request ([GET /evil]) nginx never forwarded.  This is the theorem
      [docs/pair-nginx-haproxy.md] assumption 4 asked for.
    - [zero_cl_hops_disagree]: the 0.CL shape, one hop with the deviation
      and one without on the same bytes. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete
  Prefix Main Stream Ambiguity NgxReq H1Ser FwdSer ReqFwd Pair Kettle ReqFwdDev.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The vocabulary *)

Record BodyDev := mkBodyDev {
  bd_skip : bytes -> bytes -> bool
    (** given the method and the target: this hop does not read the
        content a Content-Length announces *)
}.

Definition rfc_bdev : BodyDev := mkBodyDev (fun _ _ => false).
Definition cl0_all : BodyDev := mkBodyDev (fun _ _ => true).
Definition cl0_methods (ms : list bytes) : BodyDev :=
  mkBodyDev (fun m _ => existsb (bytes_eqb m) ms).
Definition cl0_paths (P : bytes -> bool) : BodyDev := mkBodyDev (fun _ t => P t).

(** It fires only on Content-Length framing: chunked content has its own
    end marker and is not what the CL.0 family is about, and CONNECT has
    no content anyway ([Spec.ReqBody]). *)
Definition skips (d : BodyDev) (m t : bytes) (fs : list field) : bool :=
  bd_skip d m t && is_nil_list (field_values s_transfer_encoding fs) &&
  negb (bytes_eqb m s_CONNECT).

Definition XReqBody (d : BodyDev) (p : Profile) (m t : bytes) (minor : nat) (fs : list field)
  (x body : bytes) (tr : list field) (x' : bytes) (forced : bool) : Prop :=
  if skips d m t fs then body = [] /\ tr = [] /\ x' = x /\ Framing p minor fs forced
  else ReqBody p m minor fs x body tr x' forced.

Inductive XReq (d : BodyDev) (p : Profile) : bytes -> request -> bytes -> bool -> Prop :=
| XR_intro x m t maj minor fs x1 body tr x' forced close :
    Head p x (m, t, (maj, minor)) fs x1 ->
    maj = 1 ->
    target_ok p m t = true ->
    host_ok minor fs = true ->
    conn_noctl fs = true ->
    XReqBody d p m t minor fs x1 body tr x' forced ->
    (close = false -> forced = false /\ persistent minor fs = true) ->
    XReq d p x (mkRequest m t (maj, minor) fs body tr) x' close.

Theorem xreq_rfc p x r x' c : XReq rfc_bdev p x r x' c <-> Req p x r x' c.
Proof.
  split; intros H; inversion H; subst; econstructor; eauto;
    unfold XReqBody, skips in *; cbn [bd_skip rfc_bdev andb] in *; assumption.
Qed.

(** Where the deviation does not fire, [XReq] is [Req], so every
    agreement theorem about [Req] applies. *)
Theorem xreq_noskip d p x r x' c :
  XReq d p x r x' c -> skips d (req_method r) (req_target r) (req_fields r) = false ->
  Req p x r x' c.
Proof.
  intros H Hs. inversion H; subst. cbn in Hs. econstructor; eauto.
  unfold XReqBody in *. rewrite Hs in *. assumption.
Qed.

(** ** The executable back end *)

Definition be_xspec (d : BodyDev) (q : Profile) : backend := fun x =>
  match spec q x with
  | OAccept r rest _ =>
      if skips d (req_method r) (req_target r) (req_fields r)
      then Some (req_method r, req_target r, [], req_body r ++ rest)
      else Some (req_method r, req_target r, req_body r, rest)
  | _ => None
  end.

Theorem be_xspec_sound d q x m t b r :
  be_xspec d q x = Some (m, t, b, r) ->
  exists rq c, XReq d q x rq r c /\ req_method rq = m /\ req_target rq = t /\ req_body rq = b.
Proof.
  unfold be_xspec. destruct (spec q x) as [rq rest c| |] eqn:E; try discriminate.
  apply spec_accept in E.
  destruct (skips d (req_method rq) (req_target rq) (req_fields rq)) eqn:Es; intros H;
    injection H as <- <- <- <-.
  - inversion E as [x0 m0 t0 maj minor fs x1 body tr x' forced close Hh Hmaj Ht Hho Hco Hb Hcl]; subst.
    cbn [req_method req_target req_fields req_body] in *.
    unfold skips in Es. rewrite !andb_true_iff in Es. destruct Es as [[Hsk Hte] Hcn].
    apply negb_true_iff in Hcn. unfold ReqBody in Hb. rewrite Hcn in Hb.
    assert (Hx1 : x1 = body ++ rest /\ tr = []).
    { inversion Hb; subst.
      - exfalso. destruct (field_values s_transfer_encoding fs); [congruence|discriminate].
      - auto.
      - auto. }
    destruct Hx1 as [-> ->].
    exists (mkRequest m0 t0 (1, minor) fs [] []), c. split; [|auto].
    apply (XR_intro d q x m0 t0 1 minor fs (body ++ rest) [] [] (body ++ rest) forced c Hh eq_refl Ht Hho Hco).
    + unfold XReqBody, skips. rewrite Hte, Hcn. cbn [andb negb].
      rewrite Hsk. cbn [andb negb].
      split; [reflexivity|split; [reflexivity|split; [reflexivity|exact (Body_framing _ _ _ _ _ _ _ _ Hb)]]].
    + exact Hcl.
  - exists rq, c. split; [|auto]. inversion E; subst. econstructor; eauto.
    unfold XReqBody. cbn in Es. rewrite Es. assumption.
Qed.

(** ** The pair theorems with a CL.0 back end

    A write is safe for a back end with deviation [d] when the deviation
    does not fire on its method and target, or it carries no content. *)
Definition qw_xok (d : BodyDev) (w : qwrite) : Prop :=
  qw_ok_ctl w /\ (bd_skip d (qw_m w) (qw_t w) = false \/ qw_body w = []).

Theorem faithful_xspec d q : faithful_on (qw_xok d) (be_xspec d q).
Proof.
  split; [unfold be_xspec; rewrite spec_nil; reflexivity|].
  intros [hx m t fs fr body] y ((Hx & Hok & Hfr) & Hd). unfold be_xspec, qw_bytes.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (spec q (qser hx m t fs fr body ++ y)) as [r rest c| |] eqn:E; try exact I.
  apply spec_accept in E.
  destruct (req_unique _ _ _ _ _ _ _ _ _ E (qser_roundtrip_ctl hx m t fs fr body y Hx Hok Hfr))
    as ((Hm & Ht & _ & _ & Hb & _) & ->).
  cbn in Hm, Ht, Hb. rewrite Hm, Ht, Hb.
  destruct (skips d m t (req_fields r)) eqn:Es; [|auto].
  unfold skips in Es. rewrite !andb_true_iff in Es. destruct Es as [[Hsk _] _].
  destruct Hd as [Hd|Hd]; [congruence|subst body; auto].
Qed.

Theorem pair_ngx_xspec d q fuel ws :
  Forall (fun w => ngx_front_ctl w /\ (bd_skip d (qw_m w) (qw_t w) = false \/ qw_body w = [])) ws ->
  exists k, k <= length ws /\ be_stream (be_xspec d q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on (qw_xok d)); [apply faithful_xspec|].
  eapply Forall_impl; [|exact H]. intros w [Hw Hd]. split; [exact (ngx_front_ctl_ok w Hw)|exact Hd].
Qed.

(** ** The side condition is necessary

    nginx in front reads the Kettle payload [w_cl] as one POST whose
    content is [w_prefix] and forwards it with Content-Length.  A back
    end with [cl0_all] reads the POST without content and then the
    content as a second request. *)
Theorem cl0_backend_smuggles :
  exists w, ngx_front w /\ qw_view w = (s2b "POST", s2b "/x", w_prefix) /\
    be_stream (be_xspec cl0_all strict) 3 (qstream [w]) =
      [(s2b "POST", s2b "/x", []); (s2b "GET", s2b "/evil", [])].
Proof.
  destruct (ngx_req lim0 w_cl) as [m t v fs b r c| |] eqn:E;
    [|vm_compute in E; discriminate E|vm_compute in E; discriminate E].
  exists (ngx_fwd ph true one_chunk m t fs false b). split; [|split].
  - exists ph, true, one_chunk, m, t, fs, false, b. split; [reflexivity|]. split.
    + vm_compute in E. injection E as <- <- <- <- <- <- <-. vm_compute. reflexivity.
    + cbn. discriminate.
  - vm_compute in E. injection E as <- <- <- <- <- <- <-. vm_compute. reflexivity.
  - vm_compute in E. injection E as <- <- <- <- <- <- <-. vm_compute. reflexivity.
Qed.

Corollary cl0_backend_not_prefix :
  exists w, ngx_front w /\
    forall k, be_stream (be_xspec cl0_all strict) 3 (qstream [w]) <> map qw_view (firstn k [w]).
Proof.
  destruct cl0_backend_smuggles as (w & Hf & _ & Hs). exists w. split; [exact Hf|].
  intros k. rewrite Hs. intros H. apply (f_equal (@length _)) in H.
  rewrite length_map, length_firstn in H. cbn in H. lia.
Qed.

(** ** 0.CL: two hops, one with the deviation, on the same bytes *)
Theorem zero_cl_hops_disagree :
  be_xspec cl0_all strict w_cl = Some (s2b "POST", s2b "/x", [], w_prefix) /\
  be_spec strict w_cl = Some (s2b "POST", s2b "/x", w_prefix, []).
Proof. split; vm_compute; reflexivity. Qed.

(** The same through the relation: the CL.0 hop has an [XReq] reading
    that leaves [w_prefix] on the connection, which no RFC profile has
    ([Kettle.cl0_needs_a_deviation]). *)
Theorem cl0_xreq_leaves_prefix :
  exists r c, XReq cl0_all strict w_cl r w_prefix c /\ req_body r = [].
Proof.
  destruct (be_xspec_sound cl0_all strict w_cl _ _ _ _ (proj1 zero_cl_hops_disagree))
    as (r & c & H & _ & _ & Hb). eauto.
Qed.
