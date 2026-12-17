(** * The five security properties on the end-to-end chain

    The chain of V01-V07: a front end writes [ws] (each in [qw_ok]) on
    hop 1; nginx reads them, forwards with its declared policy and its
    close lifecycle ([NgxE2E.ngx_hop2]); a back end reads the bytes nginx
    really writes on hop 2.  The back end is any reader faithful on those
    bytes up to a relation [Rb] whose kept dimensions are [BackSem Rb Nb]
    ([ScopeCompose]); the RFC profiles and HAProxy are instances.

    Five properties, each stated over the declared observation scope and
    rewrites ([NgxE2E.W_e2e hostv], [ScopeCompose.N_chain Nb]; per hop
    [W_ngx]/[N_ngx] on hop 1):

    - [BoundaryI]: on each hop, the i-th request the receiver consumed
      ends where the sender's i-th write ends ([CompSpec.Boundary]),
      offsets on that hop's carrier.
    - [RequestI]: end to end, content (method, target, version, body)
      equal; authority as declared (the configured Host); every header
      field in scope up to SP runs and OWS ([Content], [Authority],
      [Field]).
    - [OriginI]: end to end, the i-th request the back end accepted is
      the front end's i-th, from the same origin ([Identity]; both ends
      read the origin of position i from [orgs], see
      [InstH1.h1_full_indep] for independent records).
    - [OrderI]: the back end's requests occur in the front end's order,
      none made up ([Order], [Cardinality]).
    - [ConnI]: nginx forwards nothing after a request it closes on and
      makes up no request (its writes are as many as its forwarded
      reads, which are a prefix of what its closing reader consumes);
      on the trace systems, at every reachable state, [CompTrace.Inv]:
      while the receiver is open, the consumed position is the end of
      the committed requests; the bytes of an aborted write ([s_tail])
      are empty or a proper prefix of one write.  [Inv] says nothing of
      this kind about [avail], the bytes delivered and not consumed,
      which may hold several whole requests
      ([SecTight.reach_two_unread]).  On hop 1 for every early-close
      policy ([ClosePolicy.ngx_close_trace_safe]) and on hop 2 for every
      RFC profile with its close flag
      ([SpFull.h1_full_sp_trace_safe_close]); the two hops as one
      system: [ChainTrace.chain_trace_safe].

    [chain_security] proves the first five for any back end in the
    class; [ngx_rfc_security] and [ngx_hap_security] instantiate it;
    [ngx_rfc_connection_traces] is the trace half of [ConnI].

    Not covered, and kept as external assumptions: the correspondence of
    nginx's and HAProxy's code with [ngx_req], [ngx_fwd], [hap_req] and
    the relay loop (X7); nginx's actual early-close policy ([early] is a
    parameter); the bytes nginx writes ([qw_bytes_sp], A1); early
    forwarding (nginx forwards a request only after reading it whole,
    which is the store-and-forward mode modelled here).  These are
    statements about the model, not an unconditional claim about a
    deployment. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd Pair ReqFwdSp
  CompSpec CompStream CompRefine CompTrace Middle RelayClose InstH1 SpFull NgxFull NgxPolicy NgxE2E
  ScopeCompose ClosePolicy.
From FvHttp Require HapFull NgxNgx Stream ProfileRefine NgxReq.
Import NgxReq(NAccept).
Import ListNotations.

Section Props.
  Variable O : Type.
  Variables (conn : nat) (orgs : nat -> O).
  Local Definition L := h1_lreq O.

  Definition BoundaryI (hop1_r hop1_s hop2_r hop2_s : list L) : Prop :=
    Boundary _ _ _ _ _ _ hop1_r hop1_s /\ Boundary _ _ _ _ _ _ hop2_r hop2_s.

  Definition RequestI W (N : h1_name -> Prop) (r s : list L) : Prop :=
    Content _ _ _ _ _ _ W r s /\ Authority _ _ _ _ _ _ W r s /\ Field _ _ _ _ _ _ W N r s.

  Definition OriginI (r s : list L) : Prop := Identity _ _ _ _ _ _ r s.

  Definition OrderI (r s : list L) : Prop := Order _ _ _ _ _ _ r s /\ Cardinality _ _ _ _ _ _ r s.

  Definition ConnI lim early hostv buffering part fuel (ws : list qwrite) : Prop :=
    let x := qstream ws in
    let ws2 := ngx_hop2 lim early hostv buffering part fuel ws in
    is_prefix (ngx_reads_close lim early hostv fuel x) (mstream (ngx_full_mr_close lim early) fuel x) /\
    length ws2 = length (ngx_reads_close lim early hostv fuel x) /\
    is_prefix (map qw_view ws2) (mstream (NgxNgx.ngx_mr lim early) fuel x) /\
    (forall m t v fs b r c f, NgxReq.ngx_req lim x = NAccept m t v fs b r c -> c || early m t = true ->
       fuel = S f -> length ws2 <= 1).

  (** Hop 2's boundary, for any faithful back end. *)
  Lemma hop2_boundary mr Rb fuel2 ws2 :
    faithful_exact byte qwrite request request qw_bytes_sp qw_full Rb qw_ok mr -> Forall qw_ok ws2 ->
    Boundary _ _ _ _ _ _ (chain_read O conn orgs mr fuel2 ws2) (h1_sent_sp O conn orgs ws2).
  Proof.
    intros Hb Hws. unfold Boundary, chain_read, h1_sent_sp.
    pose proof (hop_safe_ends _ _ _ _ qw_bytes_sp qw_full Rb qw_ok _ Hb ws2 Hws fuel2 0) as H.
    refine (prefix_by_imap _ _ _ _ 0 _ _ _ H).
    intros i [r e] [w e'] [_ He]. cbn in He |- *. exact He.
  Qed.

  Theorem chain_security mr Rb Nb lim early hostv buffering part fuel fuel2 ws :
    faithful_exact byte qwrite request request qw_bytes_sp qw_full Rb qw_ok mr -> BackSem Rb Nb ->
    Forall qw_ok ws -> (forall b, concat (part b) = b) ->
    let ws2 := ngx_hop2 lim early hostv buffering part fuel ws in
    let r := chain_read O conn orgs mr fuel2 ws2 in
    let s := h1_sent O conn orgs ws in
    BoundaryI (ngx_read O conn orgs lim fuel ws) s r (h1_sent_sp O conn orgs ws2) /\
    RequestI (W_e2e hostv) (N_chain Nb) r s /\
    OriginI r s /\ OrderI r s /\
    ConnI lim early hostv buffering part fuel ws.
  Proof.
    intros Hb HB Hws Hp ws2 r s.
    pose proof (ngx_chain_semantic O conn orgs mr Rb Nb lim early hostv buffering part fuel fuel2 ws Hb HB Hws Hp) as Sem.
    apply semantic_iff in Sem as (C & A & F & I).
    split; [split|].
    - destruct (proj1 (full_iff _ _ _ _ _ _ _ _ _ _) (ngx_full O conn orgs lim fuel ws Hws)) as [B _]. exact B.
    - apply (hop2_boundary mr Rb); [exact Hb|apply ngx_hop2_ok, Hp].
    - split; [repeat split; assumption|]. split; [exact I|]. split.
      + split; [exact (identity_order _ _ _ _ _ _ _ _ I)|exact (identity_cardinality _ _ _ _ _ _ _ _ I)].
      + unfold ConnI, ngx_hop2. cbv zeta. split; [apply ngx_reads_close_mr|]. split; [apply ngx_relay_close_count|].
        split; [apply ngx_relay_close_mr|].
        intros m t v fs b r0 c f E Cl ->. apply (ngx_relay_close_after_close lim early hostv buffering part f _ m t v fs b r0 c E Cl).
  Qed.
End Props.

(** ** Instances *)

Theorem ngx_rfc_security O conn orgs q lim early hostv buffering part fuel fuel2 ws :
  Forall qw_ok ws -> (forall b, concat (part b) = b) ->
  let ws2 := ngx_hop2 lim early hostv buffering part fuel ws in
  let r := h1_read_sp O conn orgs q fuel2 ws2 in
  let s := h1_sent O conn orgs ws in
  BoundaryI O (ngx_read O conn orgs lim fuel ws) s r (h1_sent_sp O conn orgs ws2) /\
  RequestI O (W_e2e hostv) (N_chain (fun _ => True)) r s /\
  OriginI O r s /\ OrderI O r s /\
  ConnI lim early hostv buffering part fuel ws.
Proof.
  intros Hws Hp. exact (chain_security O conn orgs (spec_full_mr q) req_sim _ lim early hostv buffering part fuel fuel2 ws
                          (spec_full_exact_sp q) req_sim_back Hws Hp).
Qed.

Theorem ngx_hap_security O conn orgs lim early hostv buffering part fuel fuel2 ws :
  Forall qw_ok ws -> (forall b, concat (part b) = b) ->
  let ws2 := ngx_hop2 lim early hostv buffering part fuel ws in
  let r := HapFull.hap_read_sp O conn orgs fuel2 ws2 in
  let s := h1_sent O conn orgs ws in
  BoundaryI O (ngx_read O conn orgs lim fuel ws) s r (h1_sent_sp O conn orgs ws2) /\
  RequestI O (W_e2e hostv) (N_chain (fun nm => HapFull.keep_hap nm = true)) r s /\
  OriginI O r s /\ OrderI O r s /\
  ConnI lim early hostv buffering part fuel ws.
Proof.
  intros Hws Hp. exact (chain_security O conn orgs HapFull.hap_full_mr HapFull.R_hap _ lim early hostv buffering part fuel fuel2 ws
                          HapFull.hap_full_exact_sp hap_back Hws Hp).
Qed.

(** The trace half of Connection Integrity: on hop 1 for every
    early-close policy of nginx, on hop 2 for every RFC profile [p] with
    its close flag ([profile_le p q] for some [q]). *)
Theorem ngx_rfc_connection_traces lim early p q :
  profile_le p q ->
  (forall s, Reach byte qwrite request qw_bytes qw_ok (ngx_close_mr lim early) s ->
     Inv byte qwrite request request qw_bytes qw_full (fun a y => exists b, a = b /\ R_ngx b y) qw_ok s) /\
  (forall s, Reach byte qwrite request qw_bytes_sp qw_ok (Stream.spec_mr p) s ->
     Inv byte qwrite request request qw_bytes_sp qw_full req_sim qw_ok s).
Proof.
  intros Hle. split.
  - apply ngx_close_trace_safe.
  - intros s. apply (h1_full_sp_trace_safe_close p q s Hle).
Qed.
