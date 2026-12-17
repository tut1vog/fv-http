(** * X03: independent origin records in the joint execution

    [ChainTrace.chain_trace_semantic] reads the back end's commits and
    the front end's writes with one origin record [orgs].  As in
    [SecTight] (W03, batch model), the components keep their own records:
    [orgsF] (front end), [orgsM] (nginx), [orgsB] (back end).  At every
    reachable joint state:

    - [chain_trace_semantic_indep], [chain_trace_identity_origin],
      [chain_trace_semantic_iff]: end-to-end [Semantic] holds iff the back
      end's and the front end's records agree on the positions the back
      end committed;
    - [chain_trace_origin_hops]: agreement on each hop (back end with
      nginx, nginx with the front end) is sufficient;
    - on the concrete run of [ChainRun]: [chain_trace_origin_mismatch]
      (records disagree, [Identity] fails on a reachable state) and
      [chain_trace_hop_origin_not_needed] (nginx's record disagrees with
      the front end's, hop-1 [Identity] fails, end-to-end [Semantic]
      holds): per-hop agreement is not necessary.

    The trace's logical requests carry end offset 0 ([ChainTrace.j_got]):
    these are statements about meaning and origin, not about boundaries;
    boundaries in the trace are [CompTrace.Inv]'s position clause. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd Pair ReqFwdSp
  CompSpec CompStream CompRefine CompTrace Middle RelayClose InstH1 SpFull NgxFull NgxPolicy NgxE2E
  ScopeCompose ClosePolicy SecTight ChainTrace ChainRun.
Import ListNotations.

Section Origins.
  Variable O : Type.
  Variables (conn : nat) (orgsF orgsM orgsB : nat -> O).
  Variables (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.
  Variable Rb : request -> request -> Prop.
  Hypothesis Hf2 : faithful_tr qw_bytes_sp qw_full Rb qw_ok mr2.
  Hypothesis Hs2 : accept_stable mr2.
  Variable Nb : bytes -> Prop.
  Hypothesis HB : BackSem Rb Nb.

  Abbreviation JR := (JReach lim early hostv buffering part mr2).

  (** nginx's commits on hop 1, under its own record. *)
  Definition j_mid (S : jst) : list (h1_lreq O) :=
    imap 0 (fun i r => h1_lreq_of conn orgsM i r 0) (s_got _ _ _ (j1 S)).

  Theorem chain_trace_semantic_indep S : JR S ->
    (forall i, i < length (s_got _ _ _ (j2 S)) -> orgsB i = orgsF i) ->
    Semantic _ _ _ _ _ _ (W_e2e hostv) (N_chain Nb) (j_got O conn orgsB S) (j_fwd O conn orgsF S).
  Proof.
    intros H Ag. unfold j_got. rewrite (relabel_origin conn orgsB orgsF (fun r => r) (fun _ => 0) _ Ag).
    exact (chain_trace_semantic lim early hostv buffering part mr2 Rb Hf2 Hs2 Nb HB O conn orgsF S H).
  Qed.

  Theorem chain_trace_identity_origin S :
    Identity _ _ _ _ _ _ (j_got O conn orgsB S) (j_fwd O conn orgsF S) ->
    forall i, i < length (s_got _ _ _ (j2 S)) -> orgsB i = orgsF i.
  Proof.
    intros I. exact (identity_origin_gen conn orgsB orgsF (fun r => r) qw_full (fun _ => 0) (fun _ => 0) _ _ I).
  Qed.

  Theorem chain_trace_semantic_iff S : JR S ->
    Semantic _ _ _ _ _ _ (W_e2e hostv) (N_chain Nb) (j_got O conn orgsB S) (j_fwd O conn orgsF S) <->
    (forall i, i < length (s_got _ _ _ (j2 S)) -> orgsB i = orgsF i).
  Proof.
    intros H. split; [|apply chain_trace_semantic_indep, H].
    intros Sm. apply semantic_iff in Sm as (_ & _ & _ & I). exact (chain_trace_identity_origin S I).
  Qed.

  Corollary chain_trace_origin_hops S : JR S ->
    (forall i, i < length (s_got _ _ _ (j2 S)) -> orgsB i = orgsM i) ->
    (forall i, i < length (s_got _ _ _ (j2 S)) -> orgsM i = orgsF i) ->
    Semantic _ _ _ _ _ _ (W_e2e hostv) (N_chain Nb) (j_got O conn orgsB S) (j_fwd O conn orgsF S).
  Proof.
    intros H A1 A2. apply chain_trace_semantic_indep; [exact H|]. intros i Hi. rewrite (A1 i Hi). apply A2, Hi.
  Qed.

  Theorem chain_trace_hop1_identity_origin S :
    Identity _ _ _ _ _ _ (j_mid S) (j_fwd O conn orgsF S) ->
    forall i, i < length (s_got _ _ _ (j1 S)) -> orgsM i = orgsF i.
  Proof.
    intros I. exact (identity_origin_gen conn orgsM orgsF (fun r => r) qw_full (fun _ => 0) (fun _ => 0) _ _ I).
  Qed.
End Origins.

(** ** On the concrete run *)
Theorem chain_trace_origin_mismatch :
  exists S, JReach 1000 never hostv_ex true part_ex (spec_full_mr strict) S /\
    ~ Identity _ _ _ _ _ _ (j_got bool 0 (fun i => Nat.eqb i 0) S) (j_fwd bool 0 (fun _ => false) S).
Proof.
  destruct chain_run_witness as (S & H & Ob & _).
  exists S. split; [exact H|]. intros I.
  assert (L : 0 < length (s_got _ _ _ (j2 S))) by (unfold observe in Ob; injection Ob; intros; lia).
  pose proof (chain_trace_identity_origin bool 0 (fun _ => false) (fun i => Nat.eqb i 0) S I 0 L) as E.
  discriminate E.
Qed.

Theorem chain_trace_hop_origin_not_needed :
  exists S, JReach 1000 never hostv_ex true part_ex (spec_full_mr strict) S /\
    ~ Identity _ _ _ _ _ _ (j_mid bool 0 (fun _ => true) S) (j_fwd bool 0 (fun _ => false) S) /\
    Semantic _ _ _ _ _ _ (W_e2e hostv_ex) (N_chain (fun _ => True))
      (j_got bool 0 (fun _ => false) S) (j_fwd bool 0 (fun _ => false) S).
Proof.
  destruct chain_run_witness as (S & H & Ob & _).
  exists S. split; [exact H|]. split.
  - intros I.
    assert (L : 0 < length (s_got _ _ _ (j1 S))) by (unfold observe in Ob; injection Ob; intros; lia).
    pose proof (chain_trace_hop1_identity_origin bool 0 (fun _ => false) (fun _ => true) S I 0 L) as E.
    discriminate E.
  - exact (chain_trace_semantic 1000 never hostv_ex true part_ex (spec_full_mr strict) req_sim
             (spec_full_tr_sp strict) (spec_full_stable strict) (fun _ => True) req_sim_back bool 0 (fun _ => false) S H).
Qed.
