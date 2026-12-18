(** * HAProxy as the intermediary of the composed execution

    [MidChain] is the joint system of [ChainTrace] with the intermediary
    as a parameter.  This file puts HAProxy there: it reads hop 1 with
    [HapFull.hap_full_mr] (faithful up to [HapFull.R_hap]: [hap_full_tr];
    [accept_stable]: [HapTrace.hap_full_stable]), writes
    [HapPolicy.hap_fwd_of] for a request it committed when
    [HapPolicy.hap_ok_of] holds, and otherwise closes the client
    connection; its writes satisfy [HapPolicy.HapPolicy] against its
    commits ([HapPolicy.hap_fwd_of_policy]).

    - [hap_mid_trace]: at every reachable joint state, both hops'
      [CompTrace.Inv], HAProxy's writes are [HapPolicy] images of a
      prefix of its commits, and the back end's commits are an
      [R_hmid Rb] prefix of the front end's writes, for any back end
      faithful on the "name: value" bytes.
    - [hap_rfc_mid_trace], [hap_rfc_mid_trace_semantic]: front end ->
      HAProxy -> RFC back end of any profile: the back end's logical
      requests have the front end's meaning over [InstH1.W_h1] (no
      rewrite of the authority: HAProxy keeps Host) on
      [N_hmid (fun _ => True)].
    - [hap_hap_mid_trace_semantic]: HAProxy behind HAProxy.
    - [hap_chain_run_witness], [hap_chain_run_safe]: the theorems are not
      vacuous: one concrete run ([hrun_ex], through [MidChain.mjrun]),
      with three requests written by the front end, two read and
      forwarded by HAProxy with Host unchanged, the second carrying
      [Connection: close] so that HAProxy stops reading with the third
      request delivered and unread, and both forwarded requests
      committed by the RFC back end.

    Nothing here runs HAProxy: the run is a term of the model, evaluated
    by [vm_compute].  That HAProxy parses as [hap_req] and writes as
    [hap_fwd_req] stays an external assumption, as for [HapTrace]. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd Pair ReqFwdSp
  CompSpec CompStream CompRefine CompTrace Middle RelayClose InstH1 SpFull NgxE2E ScopeCompose
  ChainTrace ChainRun MidChain HapPolicy.
From FvHttp Require HapFull HapTrace.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Lemma hap_full_tr : faithful_tr qw_bytes qw_full HapFull.R_hap qw_ok HapFull.hap_full_mr.
Proof.
  destruct HapFull.hap_full_exact as [Hn Hf]. split; [exact Hn|].
  intros w y v r c Hw E. destruct (Hf w y v r c Hw E) as [H1 H2]. auto.
Qed.

(** The joint system with HAProxy in the middle. *)
Abbreviation HReach part mr2 := (MReach HapFull.hap_full_mr (hap_fwd_of part) hap_ok_of mr2).

Theorem hap_mid_trace part mr2 Rb S :
  faithful_tr qw_bytes_sp qw_full Rb qw_ok mr2 -> accept_stable mr2 ->
  HReach part mr2 S ->
  Inv byte qwrite request request qw_bytes qw_full HapFull.R_hap qw_ok (j1 S) /\
  Inv byte qwrite request request qw_bytes_sp qw_full Rb qw_ok (j2 S) /\
  MidInv HapPolicy S /\
  prefix_by (R_hmid Rb) (s_got _ _ _ (j2 S)) (map qw_full (s_fwd _ _ _ (j1 S))).
Proof.
  intros Hf2 Hs2 H.
  exact (mid_trace_safe HapFull.hap_full_mr (hap_fwd_of part) hap_ok_of HapPolicy (hap_fwd_of_policy part) mr2
           HapFull.R_hap hap_full_tr HapTrace.hap_full_stable Rb Hf2 Hs2 S H).
Qed.

Section Lreqs.
  Variable O : Type.
  Variables (conn : nat) (orgs : nat -> O).

  Theorem hap_mid_trace_semantic part mr2 Rb Nb S :
    faithful_tr qw_bytes_sp qw_full Rb qw_ok mr2 -> accept_stable mr2 -> BackSem Rb Nb ->
    HReach part mr2 S ->
    Semantic _ _ _ _ _ _ W_h1 (N_hmid Nb) (j_got O conn orgs S) (j_fwd O conn orgs S).
  Proof.
    intros Hf2 Hs2 HB H.
    apply (mid_trace_semantic HapFull.hap_full_mr (hap_fwd_of part) hap_ok_of HapPolicy (hap_fwd_of_policy part) mr2
             HapFull.R_hap hap_full_tr HapTrace.hap_full_stable Rb Hf2 Hs2 O conn orgs W_h1 (N_hmid Nb)); [|exact H].
    intros i r3 r1 e e' Hr Hv. exact (hmid_meaning O conn orgs Rb Nb i r3 r1 e e' HB Hr Hv).
  Qed.

  (** front end -> HAProxy -> RFC back end *)
  Corollary hap_rfc_mid_trace_semantic q part S :
    HReach part (spec_full_mr q) S ->
    Semantic _ _ _ _ _ _ W_h1 (N_hmid (fun _ => True)) (j_got O conn orgs S) (j_fwd O conn orgs S).
  Proof. apply hap_mid_trace_semantic with (Rb := req_sim); [apply spec_full_tr_sp|apply spec_full_stable|apply req_sim_back]. Qed.

  (** front end -> HAProxy -> HAProxy *)
  Corollary hap_hap_mid_trace_semantic part S :
    HReach part HapFull.hap_full_mr S ->
    Semantic _ _ _ _ _ _ W_h1 (N_hmid (fun nm => HapFull.keep_hap nm = true)) (j_got O conn orgs S) (j_fwd O conn orgs S).
  Proof. apply hap_mid_trace_semantic with (Rb := HapFull.R_hap); [exact HapTrace.hap_full_tr_sp|exact HapTrace.hap_full_stable|apply hap_back]. Qed.
End Lreqs.

Corollary hap_rfc_mid_trace q part S :
  HReach part (spec_full_mr q) S ->
  prefix_by (R_hmid req_sim) (s_got _ _ _ (j2 S)) (map qw_full (s_fwd _ _ _ (j1 S))).
Proof. intros H. exact (proj2 (proj2 (proj2 (hap_mid_trace part _ req_sim S (spec_full_tr_sp q) (spec_full_stable q) H)))). Qed.

(** ** A concrete run *)

(** The bytes HAProxy writes on hop 2 for [w_post] and [w_close]: 50 and
    46 ([hrun_hop2_len]). *)
Definition hev_ex : list jev :=
  [JEFront (EWrite qwrite w_post); JEFront (EWrite qwrite w_close); JEFront (EWrite qwrite w_next);
   JEFront (EDeliver qwrite (length (qw_bytes w_post)));
   JENgx;
   JEFront (EDeliver qwrite (length (qw_bytes w_post ++ qw_bytes w_close ++ qw_bytes w_next)));
   JENgx;
   JEBack (EDeliver qwrite 1);
   JEBack (ERead qwrite);
   JEBack (EDeliver qwrite 50);
   JEBack (ERead qwrite);
   JEBack (EDeliver qwrite 96);
   JEBack (ERead qwrite)].

Definition hrun_ex : option jst :=
  mjrun HapFull.hap_full_mr (hap_fwd_of part_ex) hap_ok_of (spec_full_mr strict) jinit hev_ex.

Lemma hev_ex_ok : Forall jev_ok hev_ex.
Proof.
  pose proof qw_ok_ex as K. inversion K as [|? ? K1 K']; inversion K' as [|? ? K2 K'']; inversion K'' as [|? ? K3 _].
  unfold hev_ex. repeat (apply Forall_cons; [cbn; first [exact I|assumption]|]). apply Forall_nil.
Qed.

Lemma hrun_ex_some : exists S, hrun_ex = Some S.
Proof. vm_compute. eexists. reflexivity. Qed.

Lemma part_ex_ok b : concat (part_ex b) = b.
Proof. apply app_nil_r. Qed.

(** The run, observed: the front end wrote three requests; HAProxy
    committed two, stopped reading after the one with [Connection:
    close], forwarded both with the Host field unchanged; the back end
    committed both, the first one the POST with its body; the third
    request was delivered to HAProxy and never read. *)
Theorem hap_chain_run_witness :
  exists S, HReach part_ex (spec_full_mr strict) S /\
    observe S = (3, 2, true, 2, 2, false,
                 [(b2 "/a", [b2 "a"], b2 "hi"); (b2 "/", [b2 "a"], [])],
                 [(b2 "/a", [b2 "a"], b2 "hi"); (b2 "/", [b2 "a"], [])]) /\
    s_got _ _ _ (j2 S) = map qw_full (s_fwd _ _ _ (j2 S)) /\
    map (fun w => length (qw_bytes_sp w)) (s_fwd _ _ _ (j2 S)) = [50; 46] /\
    length (avail _ _ _ qw_bytes (j1 S)) = length (qw_bytes w_next).
Proof.
  destruct hrun_ex_some as [S HS]. exists S. split.
  - exact (mjrun_sound HapFull.hap_full_mr (hap_fwd_of part_ex) hap_ok_of (spec_full_mr strict)
             (fun q => hap_fwd_of_ok part_ex q part_ex_ok) hev_ex jinit S hev_ex_ok (MRInit _ _ _ _) HS).
  - unfold hrun_ex in HS. vm_compute in HS. injection HS as <-. vm_compute. repeat split; reflexivity.
Qed.

(** The theorems apply to it: the back end's commits are an [R_hmid]
    prefix of the front end's writes, with the meaning preserved. *)
Corollary hap_chain_run_safe :
  exists S, HReach part_ex (spec_full_mr strict) S /\
    length (s_got _ _ _ (j2 S)) = 2 /\
    prefix_by (R_hmid req_sim) (s_got _ _ _ (j2 S)) (map qw_full (s_fwd _ _ _ (j1 S))) /\
    Semantic _ _ _ _ _ _ W_h1 (N_hmid (fun _ => True)) (j_got unit 0 (fun _ => tt) S) (j_fwd unit 0 (fun _ => tt) S) /\
    length (j_got unit 0 (fun _ => tt) S) = 2.
Proof.
  destruct hap_chain_run_witness as (S & H & O & _).
  assert (L2 : length (s_got _ _ _ (j2 S)) = 2) by (unfold observe in O; injection O; intros; assumption).
  exists S. split; [exact H|]. split; [exact L2|]. split; [exact (hap_rfc_mid_trace _ _ _ H)|].
  split; [exact (hap_rfc_mid_trace_semantic unit 0 (fun _ => tt) strict part_ex S H)|].
  unfold j_got. rewrite imap_length. exact L2.
Qed.
