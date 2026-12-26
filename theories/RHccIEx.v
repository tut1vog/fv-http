(** * SD-II-R-I review fixes (F152–F157, R26–R30): controls of the instance-level candidate [RHccI.HCCI]

    - F152: one request answered by 100 Continue [0,2) and a final
      response [2,6).  The four records of the review: duplicate,
      reversed, overlapping (ill-formed observations, [IIll]) and merged (a
      violation, [IViol]).  The first candidate [RHcc.HCC] accepts all
      four ([old_accepts]) and accepts overlapping groups of two requests
      ([old_groups_overlap]); [HCCI] does not.
    - F153, PH-40: the same-group controls (normal [n_100_final], merged
      [v_100_merged], 100 taken as final [v_100_as_final]) and the
      cross-group variant of F-119/F-120 ([v_100_close_cross]).
    - F154: an empty writer message is an ill-formed observation, not a
      violation ([empty_ill]), while [RHcc.HViol] holds on it.
    - F155: PH-03 and PH-07 in the unified verdict ([ph03_x], [ph07_x]).
    - F157: legal normalization by SD-II-N's [SNTarget.fwd_ok]
      ([n_norm], [v_norm_bad]); HF forwarding [HFProxy.FwdReq] on the run
      of [HFProxyRunEx.fwd_e] ([n_fwd], [v_fwd_body]); PH-13 from the same
      raw Host fields, each side applying its own selection
      ([v_host_raw], [n_host_raw]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFUri.
From Stdlib Require String.
Import String.StringSyntax.
From FvHttp Require TwoHop SNField SNTarget SLHist RCReg RHcc RHccI HFContext HFProxy HFProxyRunEx.
Import ListNotations.
Import RHccI.

Definition fv : Type := TwoHop.fview.
Definition va : fv := SNField.fview_of RCReg.qa.

Ltac seqt := split; [intros [|[|[|[|?]]]] [|[|[|[|?]]]]; cbn; lia|intros [|[|[|[|?]]]]; cbn; lia].
Ltac obswf := split; [intros ? E; first [discriminate E|injection E as <-; seqt]|split; [seqt|split; seqt]].
Ltac knownt := split; intros ? ? I; cbn in I; repeat (destruct I as [I|I]; [injection I; intros; subst; cbn; lia|]); destruct I.
Ltac alignt := split; [intros j sp v N; destruct j as [|[|[|j]]]; cbn in N; try discriminate; try (destruct j; discriminate); injection N as <- <-; eexists; reflexivity|intros sp E; discriminate E].
Ltac semt := intros j sp v sp0 v0 N Nw; destruct j as [|[|[|j]]]; cbn in N, Nw; try discriminate; try (destruct j; discriminate);
  injection N as <- <-; injection Nw as <- <-.
Ltac illt k := let W := fresh in intros W; destruct W as (_ & _ & _ & (W & _)); pose proof (W 0 k ltac:(lia) ltac:(cbn; lia)); cbn in *; lia.
Ltac mismatch i := apply (mismatch_not_hcci _ _ i); [vm_compute; discriminate|unfold Prefix; vm_compute; discriminate].

Lemma safe_by {V} (ok : V -> V -> Prop) (o : @iobs V) w : iw o = Some w -> ObsWF o -> Known o w -> ILAlign o w -> ILSem ok o w -> LRespI o w -> ISafe ok o.
Proof. intros Ew Wf Kn A S R. split; [exact Wf|split; [exists w; exact Ew|apply (hcci_local ok o w Ew Wf Kn); auto]]. Qed.

(** One request, answered by 100 Continue then the final response. *)
Definition w1 : list (span * fv) := [((0, 4), va)].
Definition g100 : list (span * option nat) := [((0, 2), Some 0); ((2, 6), Some 0)].
Definition o1 (c : list (nat * span)) : @iobs fv := IObs (Some w1) w1 None g100 c.

(** ** F152 *)
Theorem n_100_final : ISafe eq (o1 [(0, (0, 2)); (0, (2, 6))]).
Proof.
  apply (safe_by eq _ w1); [reflexivity|obswf|knownt|alignt|semt; reflexivity|].
  intros [|i] L; cbn in L; [|lia]. split; [reflexivity|intros; reflexivity].
Qed.

(** The writer has taken the 100 and is still reading. *)
Theorem n_100_reading : ISafe eq (o1 [(0, (0, 2))]).
Proof.
  apply (safe_by eq _ w1); [reflexivity|obswf|knownt|alignt|semt; reflexivity|].
  intros [|i] L; cbn in L; [|lia]. split; [reflexivity|intros k s I Lk; destruct I as [E|[]]; injection E; intros; lia].
Qed.

Theorem v_dup : IIll (o1 [(0, (0, 2)); (0, (0, 2)); (0, (2, 6))]) /\ ~ HCCI eq (o1 [(0, (0, 2)); (0, (0, 2)); (0, (2, 6))]).
Proof. split; [illt 1|mismatch 0]. Qed.

Theorem v_rev : IIll (o1 [(0, (2, 6)); (0, (0, 2))]) /\ ~ HCCI eq (o1 [(0, (2, 6)); (0, (0, 2))]).
Proof. split; [illt 1|mismatch 0]. Qed.

Theorem v_overlap : IIll (o1 [(0, (0, 4)); (0, (2, 6))]) /\ ~ HCCI eq (o1 [(0, (0, 4)); (0, (2, 6))]).
Proof. split; [illt 1|mismatch 0]. Qed.

Theorem v_merged : IViol eq (o1 [(0, (0, 6))]).
Proof. split; [obswf|mismatch 0]. Qed.

(** The first candidate accepts the four records, and overlapping groups
    of two requests: [RHcc.LResp] only asks each record to lie in its
    group, and [RHcc.WF] does not ask groups to be disjoint. *)
Definition old1 (c : list (nat * span)) : RHcc.hobs := RHcc.HObs (Some w1) w1 None [((0, 6), Some 0)] c.

Lemma old_ok c : (forall i a e, In (i, (a, e)) c -> i = 0 /\ e <= 6) -> RHcc.HCC eq (old1 c).
Proof.
  intros B. apply (RHcc.hcc_local eq (old1 c) w1 eq_refl).
  - split; [intros [|?] [|?]; cbn; lia|split; [intros [|?]; cbn; lia|split; [|split]]].
    + intros g g' j [E|[]] [E'|[]]. injection E; injection E'; intros; subst; reflexivity.
    + intros g j [E|[]]. injection E; intros; subst; cbn; lia.
    + intros i a e I. destruct (B i a e I) as (-> & _). cbn; lia.
  - split; [split|split].
    + intros [|[|j]] sp v N; cbn in N; try discriminate; try (destruct j; discriminate); injection N as <- <-; eexists; reflexivity.
    + intros sp E. discriminate E.
    + intros [|[|j]] sp v sp0 v0 N Nw; cbn in N, Nw; try discriminate; try (destruct j; discriminate); injection N as <- <-; injection Nw as <- <-; reflexivity.
    + intros i a e I L. destruct (B i a e I) as (-> & Le). exists (0, 6). split; [left; reflexivity|cbn; lia].
Qed.

Theorem old_accepts :
  RHcc.HCC eq (old1 [(0, (0, 2)); (0, (0, 2)); (0, (2, 6))]) /\ RHcc.HCC eq (old1 [(0, (2, 6)); (0, (0, 2))]) /\
  RHcc.HCC eq (old1 [(0, (0, 6))]) /\ RHcc.HCC eq (old1 [(0, (0, 4)); (0, (2, 6))]).
Proof.
  repeat split; apply old_ok; intros i a e I; cbn in I; repeat (destruct I as [I|I]; [injection I; intros; subst; lia|]); destruct I.
Qed.

Definition w24 : list (span * fv) := [((0, 2), va); ((2, 4), va)].

Theorem old_groups_overlap : RHcc.HCC eq (RHcc.HObs (Some w24) w24 None [((4, 10), Some 0); ((6, 12), Some 1)] []).
Proof.
  apply (RHcc.hcc_local eq (RHcc.HObs (Some w24) w24 None [((4, 10), Some 0); ((6, 12), Some 1)] []) w24 eq_refl).
  - split; [intros [|[|?]] [|[|?]]; cbn; lia|split; [intros [|[|?]]; cbn; lia|split; [|split]]].
    + intros g g' j I I'. cbn in I, I'. destruct I as [E|[E|[]]]; destruct I' as [E'|[E'|[]]]; injection E; injection E'; intros; subst; congruence.
    + intros g j I. cbn in I. destruct I as [E|[E|[]]]; injection E; intros; subst; cbn; lia.
    + intros i a e [].
  - split; [split|split].
    + intros [|[|[|j]]] sp v N; cbn in N; try discriminate; try (destruct j; discriminate); injection N as <- <-; eexists; reflexivity.
    + intros sp E. discriminate E.
    + intros [|[|[|j]]] sp v sp0 v0 N Nw; cbn in N, Nw; try discriminate; try (destruct j; discriminate); injection N as <- <-; injection Nw as <- <-; reflexivity.
    + intros i a e [].
Qed.

Theorem i_groups_overlap : IIll (IObs (Some w24) w24 None [((4, 10), Some 0); ((6, 12), Some 1)] []).
Proof. intros (_ & _ & (E & _) & _). pose proof (E 0 1 ltac:(lia) ltac:(cbn; lia)). cbn in *. lia. Qed.

(** ** F153, PH-40

    Same group: the 100 and the final response are two responses of one
    request.  F-119 (mechanism) says nginx takes the unexpected 100 for a
    response without Content-Length and reads until close; F-120
    (outcome) says the response of the smuggled request is returned.  So
    the frozen facts support the cross-group variant: the read to close
    takes the next group, written for another request
    ([v_100_close_cross]).  The same-group merge ([v_100_merged]) follows
    from the mechanism F-119 alone. *)
Definition v_100_merged : IViol eq (o1 [(0, (0, 6))]) := v_merged.

Theorem v_100_as_final : IViol eq (IObs (Some w24) w24 None [((0, 2), Some 0); ((2, 6), Some 0); ((6, 10), Some 1)] [(0, (0, 2)); (1, (2, 6))]).
Proof. split; [obswf|mismatch 1]. Qed.

Theorem v_100_close_cross : IViol eq (IObs (Some w24) w24 None [((0, 2), Some 0); ((2, 6), Some 0); ((6, 10), Some 1)] [(0, (0, 10))]).
Proof. split; [obswf|mismatch 0]. Qed.

Theorem n_100_two : ISafe eq (IObs (Some w24) w24 None [((0, 2), Some 0); ((2, 6), Some 0); ((6, 10), Some 1)] [(0, (0, 2)); (0, (2, 6)); (1, (6, 10))]).
Proof.
  apply (safe_by eq _ w24); [reflexivity|obswf|knownt|alignt|semt; reflexivity|].
  intros [|[|i]] L; cbn in L; try lia; (split; [reflexivity|intros; reflexivity]).
Qed.

(** ** F154: an empty writer message is ill-formed, not a violation *)
Theorem empty_ill : IIll (IObs (Some [((2, 2), va)]) [] None [] []) /\ RHcc.HViol eq (RHcc.HObs (Some [((2, 2), va)]) [] None [] []).
Proof.
  split.
  - intros (W & _). pose proof (proj2 (W [((2, 2), va)] eq_refl) 0 ltac:(cbn; lia)). cbn in *. lia.
  - intros (H & (_ & Ne) & (W & _) & _). destruct (W [((2, 2), va)] eq_refl) as (Sp & _). rewrite <- Sp in Ne.
    pose proof (Ne 0 ltac:(cbn; lia)). cbn in *. lia.
Qed.

(** ** F155: PH-03 and PH-07 in the unified verdict

    Without writer spans the base verdict is a gap; with the firewall's
    division, a protocol decision on the same bytes, it is a violation.  A
    bystander's parse, or a division of converted bytes, leaves the gap. *)
Definition o3 : @iobs fv := IObs None [((0, 3), va); ((3, 6), va)] None [] [].

Lemma o3_hcci : HCCI eq o3.
Proof.
  exists [((0, 3), va, []); ((3, 6), va, [])]. split; [seqt|split; [split; [|split]|split; [|split]]].
  - intros w E. discriminate E.
  - intros i N. exfalso. apply N. reflexivity.
  - intros i k s [].
  - intros [|[|[|j]]] sp v N; cbn in N; try discriminate; try (destruct j; discriminate); injection N as <- <-; eexists _, _; split; reflexivity.
  - intros sp E. discriminate E.
  - intros [|[|j]]; [reflexivity|reflexivity|destruct j; reflexivity].
Qed.

Theorem ph03_x :
  IGap eq o3 /\ XViol eq o3 [CObs [(0, 6)] true true] /\
  XGap eq o3 [CObs [(0, 6)] false true] /\ XGap eq o3 [CObs [(0, 6)] true false].
Proof.
  assert (Wf : ObsWF o3) by obswf.
  assert (G : HCCI eq o3) by exact o3_hcci.
  split; [split; [exact Wf|split; [reflexivity|exact G]]|].
  split; [split; [split; [exact Wf|constructor; [intros _; split; [intros [|?] [|?]; cbn; lia|intros [|?]; cbn; lia]|constructor]]|]|].
  { apply xparse_start_inside; [split; reflexivity|]. exists 1, 0. vm_compute. lia. }
  split; (split; [split; [exact Wf|constructor; [intros ([=] & [=])|constructor]]|split; [reflexivity|]]);
    apply hccix_irrelevant; [intros ([=] & _)|apply hccix_nil; exact G|intros (_ & [=])|apply hccix_nil; exact G].
Qed.

Theorem ph07_x : XViol eq (IObs None [((0, 2), va); ((2, 4), va)] None [] []) [CObs [(0, 4)] true true].
Proof.
  split; [split; [obswf|constructor; [intros _; split; [intros [|?] [|?]; cbn; lia|intros [|?]; cbn; lia]|constructor]]|].
  apply xparse_two_in_one; [split; reflexivity|]. exists 0, 0, 1. vm_compute. lia.
Qed.

(** ** F157: legal normalization and forwarding from SD-II-N and HF *)
Lemma sem_not_hcci {V} (ok : V -> V -> Prop) o s s' v v' : iw o = Some [(s, v)] -> ir o = [(s', v')] -> ~ ok v v' -> ~ HCCI ok o.
Proof.
  intros Ew Er N (H & _ & (W & _) & (R & _)). destruct (W _ Ew) as (_ & Vl).
  rewrite Er in R. destruct (R 0 s' v' eq_refl) as (v0 & g & Nh & O).
  destruct H as [|x H]; [discriminate Nh|]. cbn in Nh. injection Nh as Nh. subst x. cbn in Vl. unfold ival in Vl. cbn in Vl.
  injection Vl as E _. subst v0. exact (N O).
Qed.

(** SD-II-N: what a proxy may do to the target on the way to the origin
    (RFC 9112 §3.2.1, §3.2.2; RFC 9110 §7.7), fixed before any sample. *)
Definition ok_n (a b : fv) : Prop := a = b \/ SNTarget.fwd_ok SNTarget.ToOrigin SNTarget.cxh a b.

Definition one (a b : fv) : @iobs fv := IObs (Some [((0, 4), a)]) [((0, 4), b)] None [] [].

Theorem n_norm : ISafe ok_n (one (SNTarget.v_get (B "http://a") (B "a")) (SNTarget.v_get (B "/") (B "a"))) /\
  ISafe ok_n (one (SNTarget.v_get (B "/x") (B "a:80")) (SNTarget.v_get (B "/x") (B "a"))).
Proof.
  split; (eapply safe_by; [reflexivity|obswf|knownt|alignt|semt; right; vm_compute; reflexivity|intros [|i] L; cbn in L; [split; [reflexivity|intros k s []]|lia]]).
Qed.

Theorem v_norm_bad : IViol ok_n (one (SNTarget.v_get (B "/x") (B "a")) (SNTarget.v_get (B "/y") (B "a"))).
Proof.
  split; [obswf|]. eapply sem_not_hcci; [reflexivity|reflexivity|].
  intros [E|E]; [vm_compute in E; discriminate E|vm_compute in E; discriminate E].
Qed.

(** HF: the request a proxy forwards ([HFProxy.FwdReq] at level Should). *)
Definition ok_f (a b : fv) : Prop :=
  exists q q', a = SNField.fview_of q /\ b = SNField.fview_of q' /\ HFProxy.FwdReq HFContext.Should HFProxyRunEx.px0 q q'.

Theorem n_fwd : ISafe ok_f (one (SNField.fview_of HFProxyRunEx.q1) (SNField.fview_of HFProxyRunEx.q2)).
Proof.
  eapply safe_by; [reflexivity|obswf|knownt|alignt|semt; exists HFProxyRunEx.q1, HFProxyRunEx.q2; split; [reflexivity|split; [reflexivity|exact HFProxyRunEx.fwd_e]]|].
  intros [|i] L; cbn in L; [split; [reflexivity|intros k s []]|lia].
Qed.

(** The body changed on the way: no HF forwarding gives it. *)
Definition q2z : request := mkRequest (req_method HFProxyRunEx.q2) (req_target HFProxyRunEx.q2) (1, 1) (req_fields HFProxyRunEx.q2) (B "zz") [].

Theorem v_fwd_body : IViol ok_f (one (SNField.fview_of HFProxyRunEx.q1) (SNField.fview_of q2z)).
Proof.
  split; [obswf|]. eapply sem_not_hcci; [reflexivity|reflexivity|].
  intros (q & q' & Ea & Eb & F). unfold SNField.fview_of in Ea, Eb. injection Ea as _ _ _ Ba. injection Eb as _ _ _ Bb.
  pose proof (HFProxy.fq_body _ _ _ _ F eq_refl) as Bq. rewrite <- Ba, <- Bb in Bq. vm_compute in Bq. discriminate Bq.
Qed.

(** PH-13 (F-214, F-215): the same raw fields reach both sides; the
    caching proxy takes the first Host, the origin the second.  Each value
    is computed from the raw fields by the component's own rule. *)
Definition sel_first (fs : list field) : option bytes := hd_error (field_values (B "host") fs).
Definition sel_last (fs : list field) : option bytes := hd_error (rev (field_values (B "host") fs)).
Definition raw2 : list field := [(B "Host", B "a"); (B "Host", B "b")].
Definition raw1 : list field := [(B "Host", B "a")].

Definition oh (fs : list field) : @iobs (option bytes) := IObs (Some [((0, 4), sel_first fs)]) [((0, 4), sel_last fs)] None [] [].

Theorem v_host_raw : IViol eq (oh raw2).
Proof. split; [obswf|]. eapply sem_not_hcci; [reflexivity|reflexivity|]. vm_compute. discriminate. Qed.

Theorem n_host_raw : ISafe eq (oh raw1).
Proof.
  eapply safe_by; [reflexivity|obswf|knownt|alignt|semt; vm_compute; reflexivity|].
  intros [|i] L; cbn in L; [split; [reflexivity|intros k s []]|lia].
Qed.
