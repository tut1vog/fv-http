(** * SD-II-R-II (R36–R45): witnesses of the two-hop history [RHop2.HCC2]

    - Normal behaviour (R36–R40): two users forwarded on one upstream
      connection ([n2_pipe]); HF forwarding [HFProxy.FwdReq] as the
      forwarding relation ([n2_fwd_hf]); a cache hit, answered without
      an upstream request ([n2_cache]); an early response that ends the
      exchange before forwarding ([n2_early]).
    - Too weak or too strong: an upstream request with no client source
      ([v2_invented_up]); a forwarded request whose content changed
      ([v2_fwd_body]).
    - Result A of the review (R46–R50): every hop consistent and the
      history not ([v2_swap]): the proxy relays the response of one
      forwarded request to the other client request.  Without the relay
      record the same exchange is accepted ([n2_swap_unrecorded]).
    - Historical units (R41–R45): F-026 of PH-23, each user served the
      previous user's response, is a failure of [E2E] while every client
      connection is consistent ([f026]); PH-13 and PH-40 upstream
      violations carry over ([ph13_2], [ph40_2]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFUri.
From FvHttp Require SNField HFProxy HFContext HFProxyRunEx.
From FvHttp Require Import RHccI RHccIEx RHop2.
Import ListNotations.

Definition u0 : @iobs fv := IObs (Some [((0, 4), va)]) [((0, 4), va)] None [((0, 5), Some 0)] [(0, (0, 5))].

Lemma u0_safe : ISafe eq u0.
Proof.
  apply (safe_by eq _ [((0, 4), va)]); [reflexivity|obswf|knownt|alignt|semt; reflexivity|].
  intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia].
Qed.

Lemma u0_known : ObsWF u0 /\ Known u0 [((0, 4), va)].
Proof. split; [obswf|knownt]. Qed.

Definition up2 : @iobs fv :=
  IObs (Some [((0, 4), va); ((4, 8), va)]) [((0, 4), va); ((4, 8), va)] None [((0, 5), Some 0); ((5, 10), Some 1)] [(0, (0, 5)); (1, (5, 10))].

Lemma up2_safe : ISafe eq up2.
Proof.
  apply (safe_by eq _ [((0, 4), va); ((4, 8), va)]); [reflexivity|obswf|knownt|alignt|semt; reflexivity|].
  intros [|[|i]] L; cbn in L; try lia; (split; [reflexivity|intros; reflexivity]).
Qed.

Definition f2 : list ((nat * nat) * nat) := [((0, 0), 0); ((1, 0), 1)].
Definition e_pipe (r : list ((nat * nat) * nat)) : hop2 := Hop2 [u0; u0] up2 f2 r.

Lemma pipe_known r : Known2 (e_pipe r).
Proof.
  unfold Known2. split.
  2:{ exists [((0, 4), va); ((4, 8), va)]. split; [reflexivity|]. split; [obswf|knownt]. }
  intros c o N. destruct c as [|[|c]].
  - cbn in N. injection N as <-. exists [((0, 4), va)]. split; [reflexivity|exact u0_known].
  - cbn in N. injection N as <-. exists [((0, 4), va)]. split; [reflexivity|exact u0_known].
  - cbn in N. destruct c; discriminate N.
Qed.

Lemma pipe_hops r : (forall c o, nth_error (cs (e_pipe r)) c = Some o -> HCCI eq o) /\ HCCI eq (up (e_pipe r)).
Proof.
  split; [|exact (proj2 (proj2 up2_safe))].
  intros c o N. destruct c as [|[|c]].
  - cbn in N. injection N as <-. exact (proj2 (proj2 u0_safe)).
  - cbn in N. injection N as <-. exact (proj2 (proj2 u0_safe)).
  - cbn in N. destruct c; discriminate N.
Qed.

Lemma pipe_fwd3 r : (forall c i k, In ((c, i), k) (fq (e_pipe r)) -> exists v v', cval (e_pipe r) c i = Some v /\ pval (e_pipe r) k = Some v' /\ v = v') /\
  (forall a b k, In (a, k) (fq (e_pipe r)) -> In (b, k) (fq (e_pipe r)) -> a = b) /\
  (forall k, k < length (wof (up (e_pipe r))) -> exists a, In (a, k) (fq (e_pipe r))).
Proof.
  split; [|split].
  - intros c i k I. cbn in I. destruct I as [E|[E|[]]]; injection E; intros; subst; exists va, va; (split; [reflexivity|split; reflexivity]).
  - intros a b k Ia Ib. cbn in Ia, Ib. destruct Ia as [E|[E|[]]]; destruct Ib as [E'|[E'|[]]]; injection E; injection E'; intros; subst; congruence.
  - intros [|[|k]] L; cbn in L; [exists (0, 0); left; reflexivity|exists (1, 0); right; left; reflexivity|lia].
Qed.

(** ** Normal behaviour *)
Theorem n2_pipe : HCC2 eq eq eq (e_pipe f2).
Proof.
  apply (hcc2_local eq eq eq _ (pipe_known f2)). destruct (pipe_hops f2) as (A & B). split; [exact A|split; [exact B|]].
  destruct (pipe_fwd3 f2) as (F1 & F2 & F3). split; [exact F1|split; [exact F2|split; [exact F3|intros a k I; exact I]]].
Qed.

(** ** Result A: each hop consistent, the history not *)
Theorem v2_swap : ISafe eq u0 /\ ISafe eq up2 /\ ~ HCC2 eq eq eq (e_pipe [((0, 0), 1); ((1, 0), 0)]).
Proof.
  split; [exact u0_safe|split; [exact up2_safe|]].
  intros (Hs & H2 & _ & _ & _ & _ & _ & _ & _ & F4). specialize (F4 (0, 0) 1 (or_introl eq_refl)). cbn in F4.
  destruct F4 as [E|[E|[]]]; discriminate E.
Qed.

Theorem n2_swap_unrecorded : HCC2 eq eq eq (e_pipe []).
Proof.
  apply (hcc2_local eq eq eq _ (pipe_known [])). destruct (pipe_hops []) as (A & B). split; [exact A|split; [exact B|]].
  destruct (pipe_fwd3 []) as (F1 & F2 & F3). split; [exact F1|split; [exact F2|split; [exact F3|intros a k []]]].
Qed.

(** ** A cache hit and an early response: no upstream request *)
Definition up0 : @iobs fv := IObs (Some []) [] None [] [].

Lemma up0_ok : ObsWF up0 /\ Known up0 [] /\ HCCI eq up0.
Proof.
  assert (W : ObsWF up0) by obswf. assert (K : Known up0 []) by knownt. split; [exact W|split; [exact K|]].
  apply (hcci_local eq up0 [] eq_refl W K). split; [split; [intros j sp v N; destruct j; discriminate|intros sp E; discriminate E]|].
  split; [intros j sp v sp0 v0 N; destruct j; discriminate|intros i L; cbn in L; lia].
Qed.

Lemma one_conn (o : @iobs fv) w : iw o = Some w -> ObsWF o -> Known o w -> HCCI eq o -> HCC2 eq eq eq (Hop2 [o] up0 [] []).
Proof.
  intros Ew Wf Kn S. destruct up0_ok as (W0 & K0 & S0).
  apply (hcc2_local eq eq eq _). { split; [intros [|c] o' N; cbn in N; [injection N as <-; exists w; auto|destruct c; discriminate]|exists []; auto]. }
  split; [intros [|c] o' N; cbn in N; [injection N as <-; exact S|destruct c; discriminate]|split; [exact S0|]].
  split; [intros c i k []|split; [intros a b k []|split; [intros k L; cbn in L; lia|intros a k []]]].
Qed.

Theorem n2_cache : HCC2 eq eq eq (Hop2 [u0] up0 [] []).
Proof. apply (one_conn u0 [((0, 4), va)] eq_refl); [obswf|knownt|exact (proj2 (proj2 u0_safe))]. Qed.

(** The proxy read the start of the request, answered and closed. *)
Definition u_early : @iobs fv := IObs (Some [((0, 4), va)]) [] (Some (0, 2)) [((0, 3), Some 0)] [(0, (0, 3))].

Theorem n2_early : HCC2 eq eq eq (Hop2 [u_early] up0 [] []).
Proof.
  apply (one_conn u_early [((0, 4), va)] eq_refl); [obswf|knownt|].
  apply (hcci_local eq u_early [((0, 4), va)] eq_refl); [obswf|knownt|].
  split; [split; [intros j sp v N; destruct j; discriminate|intros sp E; injection E as <-; exists (0, 4), va; cbn; split; [reflexivity|lia]]|].
  split; [intros j sp v sp0 v0 N; destruct j; discriminate|].
  intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia].
Qed.

(** ** Too weak or too strong *)
Theorem v2_invented_up : ~ HCC2 eq eq eq (Hop2 [u0] u0 [] []).
Proof.
  intros (Hs & H2 & _ & _ & W2 & _ & _ & _ & F3 & _).
  rewrite (compat_len u0 [((0, 4), va)] H2 eq_refl W2) in F3. destruct (F3 0 ltac:(cbn; lia)) as (a & []).
Qed.

(** HF forwarding as the forwarding relation. *)
Definition uq (v : fv) : @iobs fv := IObs (Some [((0, 4), v)]) [((0, 4), v)] None [((0, 5), Some 0)] [(0, (0, 5))].
Definition e_fwd (v' : fv) : hop2 := Hop2 [uq (SNField.fview_of HFProxyRunEx.q1)] (uq v') [((0, 0), 0)] [((0, 0), 0)].

Lemma uq_ok x : ObsWF (uq x) /\ Known (uq x) [((0, 4), x)] /\ HCCI eq (uq x).
Proof.
  assert (W : ObsWF (uq x)) by obswf. assert (K : Known (uq x) [((0, 4), x)]) by knownt. split; [exact W|split; [exact K|]].
  apply (hcci_local eq (uq x) _ eq_refl W K). split; [alignt|split; [semt; reflexivity|]].
  intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia].
Qed.

Theorem n2_fwd_hf : HCC2 eq eq ok_f (e_fwd (SNField.fview_of HFProxyRunEx.q2)).
Proof.
  apply (hcc2_local eq eq ok_f).
  { split; [intros [|c] o N; cbn in N; [injection N as <-; exists [((0, 4), SNField.fview_of HFProxyRunEx.q1)]; split; [reflexivity|exact (conj (proj1 (uq_ok _)) (proj1 (proj2 (uq_ok _))))]|destruct c; discriminate]|].
    exists [((0, 4), SNField.fview_of HFProxyRunEx.q2)]. split; [reflexivity|exact (conj (proj1 (uq_ok _)) (proj1 (proj2 (uq_ok _))))]. }
  split; [intros [|c] o N; cbn in N; [injection N as <-; exact (proj2 (proj2 (uq_ok _)))|destruct c; discriminate]|split; [exact (proj2 (proj2 (uq_ok _)))|]].
  split; [|split; [|split]].
  - intros c i k [E|[]]. injection E; intros; subst. exists (SNField.fview_of HFProxyRunEx.q1), (SNField.fview_of HFProxyRunEx.q2).
    split; [reflexivity|split; [reflexivity|exists HFProxyRunEx.q1, HFProxyRunEx.q2; split; [reflexivity|split; [reflexivity|exact HFProxyRunEx.fwd_e]]]].
  - intros a b k [E|[]] [E'|[]]. injection E; injection E'; intros; subst; reflexivity.
  - intros [|k] L; cbn in L; [exists (0, 0); left; reflexivity|lia].
  - intros a k I. exact I.
Qed.

Lemma not_ok_f_body : ~ ok_f (SNField.fview_of HFProxyRunEx.q1) (SNField.fview_of q2z).
Proof.
  intros (q & q' & Ea & Eb & F). unfold SNField.fview_of in Ea, Eb. injection Ea as _ _ _ Ba. injection Eb as _ _ _ Bb.
  pose proof (HFProxy.fq_body _ _ _ _ F eq_refl) as Bq. rewrite <- Ba, <- Bb in Bq. vm_compute in Bq. discriminate Bq.
Qed.

Theorem v2_fwd_body : HCCI eq (uq (SNField.fview_of q2z)) /\ ~ HCC2 eq eq ok_f (e_fwd (SNField.fview_of q2z)).
Proof.
  split; [exact (proj2 (proj2 (uq_ok _)))|].
  intros (Hs & H2 & C & _ & W2 & _ & F1 & _). destruct (F1 0 0 0 (or_introl eq_refl)) as (o & x & y & Nc & Nx & Ny & F).
  cbn in Nc. injection Nc as <-. destruct (C 0 _ eq_refl) as (_ & Wc & _).
  pose proof (compat_val (uq _) _ _ 0 x eq_refl Wc Nx) as Ex. pose proof (compat_val (uq _) _ _ 0 y eq_refl W2 Ny) as Ey.
  cbn in Ex, Ey. injection Ex as Ex. injection Ey as Ey. rewrite <- Ex, <- Ey in F. exact (not_ok_f_body F).
Qed.

(** ** F-026 (PH-23): each user served the previous user's response

    Upstream, the origin read three requests where the proxy wrote two
    (the first message holds the smuggled one) and wrote a response for
    each; the proxy took the second response for its second message and
    relayed it to the second user.  Both users' connections are
    consistent; the end-to-end guarantee fails: the response relayed to
    the second user answers a read that is not the message forwarded from
    it. *)
Definition up23 : @iobs fv :=
  IObs (Some [((0, 8), va); ((8, 12), va)]) [((0, 4), va); ((4, 8), va); ((8, 12), va)] None
    [((0, 5), Some 0); ((5, 10), Some 1); ((10, 15), Some 2)] [(0, (0, 5)); (1, (5, 10))].

Theorem f026 : ISafe eq u0 /\ ~ E2E (Hop2 [u0; u0] up23 f2 f2) /\ ~ HCC2 eq eq eq (Hop2 [u0; u0] up23 f2 f2).
Proof.
  assert (N : ~ E2E (Hop2 [u0; u0] up23 f2 f2)).
  { intros E. destruct (E (1, 0) 1 (5, 10) (or_intror (or_introl eq_refl)) ltac:(vm_compute; left; reflexivity)) as (_ & _ & R).
    destruct (R (4, 8) va eq_refl) as (v' & Nw). cbn in Nw. discriminate Nw. }
  split; [exact u0_safe|split; [exact N|exact (e2e_viol eq eq eq (Hop2 [u0; u0] up23 f2 f2) _ eq_refl N)]].
Qed.

(** ** PH-13 and PH-40 upstream carry over *)
Theorem ph13_2 : ~ HCC2 eq eq eq (Hop2 [IObs (Some [((0, 4), sel_first raw2)]) [((0, 4), sel_first raw2)] None [] []] (oh raw2) [((0, 0), 0)] []).
Proof. apply hop2_up_viol. exact (proj2 v_host_raw). Qed.

Theorem ph40_2 : ~ HCC2 eq eq eq (Hop2 [u0; u0] (IObs (Some w24) w24 None [((0, 2), Some 0); ((2, 6), Some 0); ((6, 10), Some 1)] [(0, (0, 10))]) f2 []).
Proof. apply hop2_up_viol. exact (proj2 v_100_close_cross). Qed.
