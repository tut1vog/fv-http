(** * X02: the joint execution against the original batch relay

    [ChainBatch.chain_trace_batch] relates the joint execution to a batch
    function, [chain_batch], whose forward count [n] comes from the
    trace.  Here the trace is related to the batch model of V01-V07
    itself: nginx's relay [RelayClose.ngx_relay_close] (through
    [NgxE2E.ngx_hop2]) and the back end's batch reader on its output.

    - [relay_mstream]: the relay is [fwd_of] of the requests nginx's
      closing reader takes, up to the first that fails [ok_of]
      ([take_ok]);
    - [chain_trace_relay]: at every reachable joint state, nginx's hop-2
      writes are a prefix of [ngx_relay_close] run on hop 1's wire as it
      stands (enough fuel);
    - [chain_trace_relay_back]: the back end's commits are a prefix of
      its batch reader run on the relay's whole output (the back end
      stable);
    - [chain_trace_hop2]: with no aborted write on hop 1, the relay's
      input is [qstream] of the front end's writes, so both are prefixes
      of the V01-V07 objects [ngx_hop2 ... ws] and
      [mstream mr2 fuel2 (qstream_sp (ngx_hop2 ... ws))];
    - [ngx_rfc_chain_trace_e2e]: for the RFC back end the end-to-end
      relation of the joint state then follows from
      [NgxE2E.ngx_e2e_chain], the V-series batch theorem, unchanged. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd Pair ReqFwdSp
  CompSpec CompStream CompRefine CompTrace Middle RelayClose InstH1 SpFull NgxFull NgxPolicy NgxE2E
  ScopeCompose ClosePolicy ChainTrace ChainBatch.
From FvHttp Require NgxReq.
Import ListNotations.

Fixpoint take_ok (hostv : bytes) (l : list request) : list request :=
  match l with
  | [] => []
  | q :: l' => if ok_of hostv q then q :: take_ok hostv l' else []
  end.

Lemma relay_mstream lim early hostv buffering part fuel : forall x,
  ngx_relay_close lim early hostv buffering part fuel x =
  map (fwd_of hostv buffering part) (take_ok hostv (mstream (mr1 lim early) fuel x)).
Proof.
  induction fuel as [|f IH]; intros x; [reflexivity|].
  cbn [ngx_relay_close mstream]. unfold mr1 at 1. rewrite ngx_close_mr_eq. unfold ngx_full_mr_close.
  destruct (NgxReq.ngx_req lim x) as [m t v fs b r c| |]; [|reflexivity|reflexivity].
  cbn [take_ok]. change (ok_of hostv (mkRequest m t v fs b [])) with (ngx_fwd_ok hostv m t fs).
  destruct (ngx_fwd_ok hostv m t fs); [|reflexivity].
  cbn [map]. f_equal. destruct (c || early m t); [reflexivity|]. apply IH.
Qed.

Lemma firstn_take_ok hostv : forall n l,
  Forall (fun q => ok_of hostv q = true) (firstn n l) -> firstn n l = firstn n (take_ok hostv l).
Proof.
  induction n as [|n IH]; intros l H; [reflexivity|]. destruct l as [|q l]; [reflexivity|].
  cbn in H |- *. inversion H as [|? ? Hq Hl]; subst. rewrite Hq. cbn. f_equal. apply IH, Hl.
Qed.

Lemma mstream_app_prefix {Q A} (mr : mreader Q A) : accept_stable mr -> forall fuel x z,
  is_prefix (mstream mr fuel x) (mstream mr fuel (x ++ z)).
Proof.
  intros Hs. induction fuel as [|f IH]; intros x z; [exists 0; reflexivity|]. cbn [mstream].
  destruct (mr x) as [q r c| |] eqn:E; [|exists 0; reflexivity|exists 0; reflexivity].
  rewrite (Hs _ z _ _ _ E). destruct c; [exists 1; reflexivity|].
  destruct (IH r z) as [k Hk]. exists (S k). cbn. rewrite Hk. reflexivity.
Qed.

Lemma is_prefix_firstn {X} (l : list X) a k : is_prefix (firstn a (firstn k l)) l.
Proof. exists (Nat.min a k). apply firstn_firstn. Qed.

Lemma is_prefix_trans' {X} (l1 l2 l3 : list X) : is_prefix l1 l2 -> is_prefix l2 l3 -> is_prefix l1 l3.
Proof. intros [a ->] [k ->]. apply is_prefix_firstn. Qed.

Section Relay.
  Variables (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.

  Abbreviation JR := (JReach lim early hostv buffering part mr2).

  Theorem chain_trace_relay S N1 : JR S -> length (s_got _ _ _ (j1 S)) <= N1 ->
    s_fwd _ _ _ (j2 S) = firstn (length (s_fwd _ _ _ (j2 S)))
      (ngx_relay_close lim early hostv buffering part N1 (wire _ _ _ qw_bytes (j1 S))).
  Proof.
    intros H L1. destruct (jreach_parts _ _ _ _ _ _ S H) as (R1 & _ & _).
    pose proof (chain_fwd lim early hostv buffering part mr2 S H) as Fw.
    pose proof (fwd_len hostv buffering part S Fw) as Ln. destruct Fw as (E & Ok & _).
    pose proof (trace_batch _ _ _ _ _ _ _ _ _ (mr1_tr lim early) (mr1_stable lim early) _ N1 R1 L1) as B1.
    set (X := mstream (mr1 lim early) N1 (wire _ _ _ qw_bytes (j1 S))) in B1 |- *.
    set (n := length (s_fwd _ _ _ (j2 S))) in E, Ok, Ln |- *.
    assert (G : firstn n (s_got _ _ _ (j1 S)) = firstn n X).
    { rewrite B1 at 1. rewrite firstn_firstn, Nat.min_l by exact Ln. reflexivity. }
    rewrite G in E, Ok. rewrite relay_mstream. fold X.
    rewrite firstn_map, <- (firstn_take_ok hostv n X Ok). exact E.
  Qed.

  Variable Rb : request -> request -> Prop.
  Hypothesis Hf2 : faithful_tr qw_bytes_sp qw_full Rb qw_ok mr2.
  Hypothesis Hs2 : accept_stable mr2.

  Theorem chain_trace_relay_back S N1 N2 : JR S ->
    length (s_got _ _ _ (j1 S)) <= N1 -> length (s_got _ _ _ (j2 S)) <= N2 ->
    is_prefix (s_got _ _ _ (j2 S))
      (mstream mr2 N2 (qstream_sp (ngx_relay_close lim early hostv buffering part N1 (wire _ _ _ qw_bytes (j1 S))))).
  Proof.
    intros H L1 L2. destruct (jreach_parts _ _ _ _ _ _ S H) as (_ & R2 & _).
    pose proof (chain_fwd lim early hostv buffering part mr2 S H) as (_ & _ & T & _).
    pose proof (trace_batch _ _ _ _ _ _ _ _ _ Hf2 Hs2 _ N2 R2 L2) as B2.
    pose proof (chain_trace_relay S N1 H L1) as Rl.
    set (rl := ngx_relay_close lim early hostv buffering part N1 (wire _ _ _ qw_bytes (j1 S))) in Rl |- *.
    assert (W2 : wire _ _ _ qw_bytes_sp (j2 S) = qstream_sp (firstn (length (s_fwd _ _ _ (j2 S))) rl)).
    { unfold wire. rewrite T, app_nil_r, Rl at 1. reflexivity. }
    assert (Sp : qstream_sp rl = qstream_sp (firstn (length (s_fwd _ _ _ (j2 S))) rl) ++
                                 qstream_sp (skipn (length (s_fwd _ _ _ (j2 S))) rl)).
    { unfold qstream_sp. rewrite <- flat_map_app, firstn_skipn. reflexivity. }
    rewrite W2 in B2. rewrite Sp. eapply is_prefix_trans'; [|apply mstream_app_prefix, Hs2].
    exists (length (s_got _ _ _ (j2 S))). exact B2.
  Qed.

  (** With no aborted write on hop 1: the V01-V07 objects. *)
  Corollary chain_trace_hop2 S N1 N2 : JR S -> s_tail _ _ _ (j1 S) = [] ->
    length (s_got _ _ _ (j1 S)) <= N1 -> length (s_got _ _ _ (j2 S)) <= N2 ->
    let ws2 := ngx_hop2 lim early hostv buffering part N1 (s_fwd _ _ _ (j1 S)) in
    is_prefix (s_fwd _ _ _ (j2 S)) ws2 /\ is_prefix (s_got _ _ _ (j2 S)) (mstream mr2 N2 (qstream_sp ws2)).
  Proof.
    intros H T L1 L2 ws2.
    assert (Wq : wire _ _ _ qw_bytes (j1 S) = qstream (s_fwd _ _ _ (j1 S))) by (unfold wire; rewrite T, app_nil_r; reflexivity).
    split.
    - exists (length (s_fwd _ _ _ (j2 S))). unfold ws2, ngx_hop2. rewrite <- Wq. exact (chain_trace_relay S N1 H L1).
    - unfold ws2, ngx_hop2. rewrite <- Wq. exact (chain_trace_relay_back S N1 N2 H L1 L2).
  Qed.
End Relay.

(** The RFC back end: the end-to-end relation of a joint state from the
    V-series batch theorem [ngx_e2e_chain]. *)
Corollary ngx_rfc_chain_trace_e2e q lim early hostv buffering part S N1 N2 :
  JReach lim early hostv buffering part (spec_full_mr q) S -> s_tail _ _ _ (j1 S) = [] ->
  (forall b, concat (part b) = b) ->
  length (s_got _ _ _ (j1 S)) <= N1 -> length (s_got _ _ _ (j2 S)) <= N2 ->
  prefix_by (R_e2e hostv) (s_got _ _ _ (j2 S)) (map qw_full (s_fwd _ _ _ (j1 S))).
Proof.
  intros H T Hp L1 L2.
  destruct (chain_trace_hop2 lim early hostv buffering part (spec_full_mr q) req_sim (spec_full_tr_sp q) (spec_full_stable q)
              S N1 N2 H T L1 L2) as [_ [k Hk]].
  destruct (jreach_parts _ _ _ _ _ _ S H) as (R1 & _ & _).
  pose proof (trace_safe _ _ _ _ _ _ _ _ _ (mr1_tr lim early) (mr1_stable lim early) _ R1) as (Ok & _).
  rewrite Hk. eapply prefix_closed. apply ngx_e2e_chain; assumption.
Qed.
