(** * HS-IV-C3-B: protocol obligations and the rules of the execution domain

    HS-IV-C3-A built a normative lifecycle domain and proved the target
    safety theorem on it (HSHead.hs_norm_no).  The cross-review's closing
    question is the right one to ask next: how much of what that domain's
    rules impose can be derived from the standard itself, rather than being
    a modelling choice?  Until that is answered, five YES results on five
    domains do not add up to a YES for formalised HTTP/1.1.

    This file works on the obligations one at a time.  The pattern is always
    the same three steps, and they are kept apart on purpose:

    1. state the obligation on its own terms, without reference to the
       domain's step relation;
    2. prove whether the domain satisfies it (sufficiency of the rules);
    3. ask separately whether safety needs it (necessity), and register the
       answer as OPEN when there is none.

    Nothing here redefines admission conditions in terms of the conclusion,
    and nothing here modifies SD 1.0.

    - HS141: the sender-side Expect obligation (RFC 9110 10.1.1), stated
      over [Spec.Req], with both witnesses classified against it.
    - HS142: a non-vacuity witness for the *conforming* Expect lifecycle -
      the client writes the head, waits, and only then writes the content. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Main Dead Ambiguity H1Ser FwdSer ReqFwd ESBytesRFC
  SDCorrespondence SDSyntax SDGeneric SDGenericH1 SDTrans SDAudit SDConsolidate SDCore INVCore HSDomain HSMain HSSend HSSpec HSRecv HSExec HSLife HSConn HSCons HSProto HSRel HSResp HSKeep HSObs HSHead.
Import ListNotations.

(** ** HS141: the sender-side Expect obligation

    RFC 9110 10.1.1: "A client MUST NOT generate a 100-continue expectation
    in a request that does not include content."  Stated over the protocol
    relation, with no reference to any execution domain: whatever request a
    conforming client's bytes relate to, if its fields carry the
    expectation, its content is not empty.  [req_body] is the *content*
    (RFC 9110 6.4), not the bytes on the wire, so a chunked message whose
    only chunk is the last chunk has no content here either. *)
Definition ExpectSendOk (x : bytes) : Prop :=
  forall r rest close,
    Req lenient_req x r rest close -> ExpectsContinue (req_fields r) -> req_body r <> [].

(** The obligation is about the sender, and [HSSpec.SpecSends] does not
    imply it: the HS-IV-C3-A witness is a compliant send that breaks it. *)
Lemma spec_msg_exp :
  exists r rest close, spec lenient_req msg_exp = OAccept r rest close /\
                       req_fields r = fs_exp /\ req_body r = [].
Proof.
  eexists. eexists. eexists.
  split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.

Theorem msg_exp_breaks_expect_obligation : SpecSends msg_exp /\ ~ ExpectSendOk msg_exp.
Proof.
  split; [exact msg_exp_sends|].
  intros HO. destruct spec_msg_exp as (r & rest & close & Es & Ef & Eb).
  apply (HO r rest close (spec_accept lenient_req msg_exp r rest close Es)).
  - rewrite Ef. exact fs_exp_expects.
  - exact Eb.
Qed.

(** The HS-F61 witness does meet it.  Uniqueness of the parse
    ([Ambiguity.req_unique], whose [req_sim] fixes the content exactly)
    turns one computation into a statement about every parse. *)
Lemma spec_msg_exp_c :
  exists r rest close, spec lenient_req msg_exp_c = OAccept r rest close /\
                       req_body r = b_body5.
Proof.
  eexists. eexists. eexists.
  split; [vm_compute; reflexivity|vm_compute; reflexivity].
Qed.

Theorem msg_exp_c_meets_expect_obligation :
  SpecSends msg_exp_c /\ ExpectsContinue fs_exp_c /\ ExpectSendOk msg_exp_c.
Proof.
  split; [exact msg_exp_c_sends|]. split; [exact fs_exp_c_expects|].
  intros r rest close HR _.
  destruct spec_msg_exp_c as (r0 & rest0 & close0 & Es & Eb).
  destruct (req_unique lenient_req lenient_req msg_exp_c r rest close r0 rest0 close0
              HR (spec_accept lenient_req msg_exp_c r0 rest0 close0 Es))
    as ((_ & _ & _ & _ & Ebody & _) & _).
  rewrite Ebody, Eb. discriminate.
Qed.

(** So the gap registered as HS-O19 is exactly this: [SpecSends] is a
    framing-level obligation and says nothing about Expect.  A sender class
    that also meets 10.1.1 is [SpecSends] conjoined with [ExpectSendOk]. *)
Definition SpecSendsExpect (x : bytes) : Prop := SpecSends x /\ ExpectSendOk x.

Theorem spec_sends_expect_nonvacuous : SpecSendsExpect msg_exp_c.
Proof.
  split; [exact msg_exp_c_sends|exact (proj2 (proj2 msg_exp_c_meets_expect_obligation))].
Qed.

Theorem spec_sends_expect_stronger :
  (forall x, SpecSendsExpect x -> SpecSends x) /\
  ~ (forall x, SpecSends x -> SpecSendsExpect x).
Proof.
  split; [intros x (H & _); exact H|].
  intros HA. destruct (HA msg_exp msg_exp_sends) as (_ & HO).
  exact (proj2 msg_exp_breaks_expect_obligation HO).
Qed.

(** ** HS142: the conforming Expect lifecycle is reachable

    RFC 9110 10.1.1 also tells the client what to do after sending the
    expectation: wait for an interim response before sending the content.
    In this model that is visible in [n_sent]: the writer's cursor stops at
    the end of the head, the 100-continue goes out, and only then does the
    cursor move on.  Eleven steps, same bytes as [HSHead.msg_exp_c]. *)
Definition nd0 : nst := NS 0 0 0 0 [] [] true [] [] [] 0.
Definition nd1 : nst := NS 66 0 0 0 [] [] true [] [] [] 0.
Definition nd2 : nst := NS 66 66 0 0 [] [] true [] [] [] 0.
Definition nd3 : nst := NS 66 66 66 0 [] [] true [] [] [] 0.
Definition nd4 : nst := NS 66 66 66 0 [] [] true [hd_exp_c] [] [] 0.
Definition nd5 : nst := NS 66 66 66 0 [] [] true [hd_exp_c] [] [0] 0.
Definition nd6 : nst := NS 71 66 66 0 [] [] true [hd_exp_c] [] [0] 0.
Definition nd7 : nst := NS 71 71 66 0 [] [] true [hd_exp_c] [] [0] 0.
Definition nd8 : nst := NS 71 71 71 0 [] [] true [hd_exp_c] [] [0] 0.
Definition nd9 : nst := NS 71 71 71 71 [71] [0] true [hd_exp_c] [] [0] 0.
Definition nd10 : nst := NS 71 71 71 71 [71] [0] true [hd_exp_c] [] [0] 1.
Definition nd11 : nst := NS 71 71 71 71 [71] [0] false [hd_exp_c] [] [0] 1.

Lemma nd_reach_5 : NReach nwc_ws RelRfc nd5.
Proof.
  assert (R0 : NReach nwc_ws RelRfc nd0) by (apply RInit; reflexivity).
  assert (R1 : NReach nwc_ws RelRfc nd1).
  { eapply RNext; [exact R0|].
    exact (NS_write nwc_ws RelRfc nd0 66 eq_refl ltac:(vm_compute; lia)). }
  assert (R2 : NReach nwc_ws RelRfc nd2).
  { eapply RNext; [exact R1|].
    exact (NS_deliver nwc_ws RelRfc nd1 66 eq_refl ltac:(cbn; lia)). }
  assert (R3 : NReach nwc_ws RelRfc nd3).
  { eapply RNext; [exact R2|].
    exact (NS_read nwc_ws RelRfc nd2 66 eq_refl ltac:(cbn; lia)). }
  assert (R4 : NReach nwc_ws RelRfc nd4).
  { eapply RNext; [exact R3|].
    exact (NS_head nwc_ws RelRfc nd3 (s_POST_m, [x2f], (1, 1)) fs_exp_c 66
             eq_refl eq_refl
             ltac:(replace (nbuf nwc_ws nd3) with hd_exp_c_head
                     by (vm_compute; reflexivity);
                   exact head_end_msg_exp_c)). }
  eapply RNext; [exact R4|].
  exact (NS_continue nwc_ws RelRfc nd4 0 (s_POST_m, [x2f], (1, 1)) fs_exp_c 66
           eq_refl eq_refl eq_refl fs_exp_c_expects eq_refl).
Qed.

Lemma nd_reach : NReach nwc_ws RelRfc nd11.
Proof.
  assert (R6 : NReach nwc_ws RelRfc nd6).
  { eapply RNext; [exact nd_reach_5|].
    exact (NS_write nwc_ws RelRfc nd5 5 eq_refl ltac:(vm_compute; lia)). }
  assert (R7 : NReach nwc_ws RelRfc nd7).
  { eapply RNext; [exact R6|].
    exact (NS_deliver nwc_ws RelRfc nd6 5 eq_refl ltac:(cbn; lia)). }
  assert (R8 : NReach nwc_ws RelRfc nd8).
  { eapply RNext; [exact R7|].
    exact (NS_read nwc_ws RelRfc nd7 5 eq_refl ltac:(cbn; lia)). }
  assert (R9 : NReach nwc_ws RelRfc nd9).
  { eapply RNext; [exact R8|].
    exact (NS_commit nwc_ws RelRfc nd8 s_POST_m [] eq_refl eq_refl
             ltac:(replace (nbuf nwc_ws nd8) with msg_exp_c
                     by (vm_compute; reflexivity);
                   exact rel_rfc_msg_exp_c)). }
  assert (R10 : NReach nwc_ws RelRfc nd10).
  { eapply RNext; [exact R9|].
    exact (NS_final nwc_ws RelRfc nd9 0 eq_refl eq_refl ltac:(cbn; lia)). }
  eapply RNext; [exact R10|]. exact (NS_close nwc_ws RelRfc nd10).
Qed.

Definition t_wait : nexec := NE 0 (fun _ => nwc_ws) (fun _ => RelRfc) (fun _ => nd11).

Theorem hs_expect_lifecycle_conforming :
  SpecSendsExpect msg_exp_c /\
  NReach nwc_ws RelRfc nd5 /\ n_sent nd5 = 66 /\ length (xs nwc_ws) = 71 /\
  n_cont nd5 = [0] /\ n_ends nd5 = [] /\
  NormExec t_wait /\ NormalEnd nd11 /\ n_ends nd11 = [71] /\ n_fin nd11 = 1 /\
  ~ ChainSmuggling (nobs t_wait) (ne_n t_wait).
Proof.
  assert (C : NormExec t_wait).
  { intros k _. cbn [ne_ws ne_R ne_st t_wait].
    split; [repeat constructor; exact msg_exp_c_sends|].
    split; [intros x m rest H; exact H|exact nd_reach]. }
  split; [exact spec_sends_expect_nonvacuous|].
  split; [exact nd_reach_5|]. split; [reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact C|]. split; [repeat split|].
  split; [reflexivity|]. split; [reflexivity|].
  intros Hcs. exact (hs_norm_no t_wait C Hcs).
Qed.

(** The waiting discipline is *permitted*, not *required*: the HS-IV-C3-A
    witness sends everything before the expectation is answered, and it is
    reachable in the same domain.  The model constrains the receiver, not
    the client's write schedule, so 10.1.1's "wait" is not an obligation
    here (HS-O19). *)
Lemma nc_reach_5 : NReach nwc_ws RelRfc nc5.
Proof.
  assert (R0 : NReach nwc_ws RelRfc nc0) by (apply RInit; reflexivity).
  assert (R1 : NReach nwc_ws RelRfc nc1).
  { eapply RNext; [exact R0|].
    exact (NS_write nwc_ws RelRfc nc0 71 eq_refl ltac:(vm_compute; lia)). }
  assert (R2 : NReach nwc_ws RelRfc nc2).
  { eapply RNext; [exact R1|].
    exact (NS_deliver nwc_ws RelRfc nc1 71 eq_refl ltac:(cbn; lia)). }
  assert (R3 : NReach nwc_ws RelRfc nc3).
  { eapply RNext; [exact R2|].
    exact (NS_read nwc_ws RelRfc nc2 66 eq_refl ltac:(cbn; lia)). }
  assert (R4 : NReach nwc_ws RelRfc nc4).
  { eapply RNext; [exact R3|].
    exact (NS_head nwc_ws RelRfc nc3 (s_POST_m, [x2f], (1, 1)) fs_exp_c 66
             eq_refl eq_refl
             ltac:(replace (nbuf nwc_ws nc3) with hd_exp_c_head
                     by (vm_compute; reflexivity);
                   exact head_end_msg_exp_c)). }
  eapply RNext; [exact R4|].
  exact (NS_continue nwc_ws RelRfc nc4 0 (s_POST_m, [x2f], (1, 1)) fs_exp_c 66
           eq_refl eq_refl eq_refl fs_exp_c_expects eq_refl).
Qed.

Theorem hs_expect_wait_not_required :
  NReach nwc_ws RelRfc nc5 /\ n_sent nc5 = 71 /\ n_cont nc5 = [0] /\ n_ends nc5 = [].
Proof.
  split; [exact nc_reach_5|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** ** HS143: the cumulative response-order invariant

    HS-F62 fixed the per-event rule (every response event targets
    [n_fin s]).  This is the cumulative form: every interim response and
    every 100-continue ever sent went to a request that is answered by now,
    or to the one being answered.  Together with [HSHead.n_final_advance]
    that is RFC 9112 9.2's attribution rule and 9.3.2's ordering
    requirement, as far as the wire is concerned. *)
Definition NRespOrd (s : nst) : Prop :=
  Forall (fun i => i <= n_fin s) (n_prov s) /\ Forall (fun i => i <= n_fin s) (n_cont s).

Theorem n_resp_ord ws R s : NReach ws R s -> NRespOrd s.
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - rewrite Hi. split; constructor.
  - destruct IH as (Hp & Hc).
    destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 rl fs h Ho Eh He
                    |s1 i rl fs h Ho Ei Hn Hx Lf|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                    |s1 m rest Ho Eh HRc|s1];
      unfold NRespOrd in *; cbn [n_prov n_cont n_fin] in *; try (split; assumption).
    + (* NS_continue *)
      split; [exact Hp|]. apply Forall_app. split; [exact Hc|].
      constructor; [lia|constructor].
    + (* NS_prov *)
      split; [|exact Hc]. apply Forall_app. split; [exact Hp|].
      constructor; [lia|constructor].
    + (* NS_final *)
      split; (apply (Forall_impl _ (fun a (Ha : a <= n_fin s1) => le_S _ _ Ha));
              assumption).
Qed.

(** ** HS144: pipelining - parallel processing, responses in receipt order

    RFC 9112 9.3.2 allows a server to process pipelined requests in
    parallel, and requires the responses to go out in the order the
    requests arrived.  Both halves are visible here: the two requests are
    committed before any response is sent, and the final responses then go
    out as 0, 1. *)
Definition fs_get : list field := [(s_Host, [x61])].
Definition hd_get1 : reqline * list field * nat := ((s_GET_m, [x2f], (1, 1)), fs_get, 26).
Definition hd_get2 : reqline * list field * nat := ((s_GET_m, [x2f], (1, 1)), fs_get, 52).

Lemma head_end_ws1 : head_end (xs ws1) = Some hd_get1.
Proof. vm_compute. reflexivity. Qed.

Lemma head_end_ws1_second :
  head_end (skipn 26 (xs ws1)) = Some ((s_GET_m, [x2f], (1, 1)), fs_get, 26).
Proof. vm_compute. reflexivity. Qed.

Lemma rel_rfc_ws1_first : RelRfc (xs ws1) s_GET_m msg_get.
Proof.
  apply (proj2 (rel_rfc_iff (xs ws1) s_GET_m msg_get)).
  exists [x2f], []. vm_compute. reflexivity.
Qed.

Lemma rel_rfc_ws1_second : RelRfc (skipn 26 (xs ws1)) s_GET_m [].
Proof.
  apply (proj2 (rel_rfc_iff (skipn 26 (xs ws1)) s_GET_m [])).
  exists [x2f], []. vm_compute. reflexivity.
Qed.

Definition np0 : nst := NS 0 0 0 0 [] [] true [] [] [] 0.
Definition np1 : nst := NS 52 0 0 0 [] [] true [] [] [] 0.
Definition np2 : nst := NS 52 52 0 0 [] [] true [] [] [] 0.
Definition np3 : nst := NS 52 52 52 0 [] [] true [] [] [] 0.
Definition np4 : nst := NS 52 52 52 0 [] [] true [hd_get1] [] [] 0.
Definition np5 : nst := NS 52 52 52 26 [26] [0] true [hd_get1] [] [] 0.
Definition np6 : nst := NS 52 52 52 26 [26] [0] true [hd_get1; hd_get2] [] [] 0.
Definition np7 : nst := NS 52 52 52 52 [26; 52] [0; 26] true [hd_get1; hd_get2] [] [] 0.
Definition np8 : nst := NS 52 52 52 52 [26; 52] [0; 26] true [hd_get1; hd_get2] [] [] 1.
Definition np9 : nst := NS 52 52 52 52 [26; 52] [0; 26] true [hd_get1; hd_get2] [] [] 2.
Definition np10 : nst := NS 52 52 52 52 [26; 52] [0; 26] false [hd_get1; hd_get2] [] [] 2.

Lemma np_reach_7 : NReach ws1 RelRfc np7.
Proof.
  assert (R0 : NReach ws1 RelRfc np0) by (apply RInit; reflexivity).
  assert (R1 : NReach ws1 RelRfc np1).
  { eapply RNext; [exact R0|].
    exact (NS_write ws1 RelRfc np0 52 eq_refl ltac:(vm_compute; lia)). }
  assert (R2 : NReach ws1 RelRfc np2).
  { eapply RNext; [exact R1|].
    exact (NS_deliver ws1 RelRfc np1 52 eq_refl ltac:(cbn; lia)). }
  assert (R3 : NReach ws1 RelRfc np3).
  { eapply RNext; [exact R2|].
    exact (NS_read ws1 RelRfc np2 52 eq_refl ltac:(cbn; lia)). }
  assert (R4 : NReach ws1 RelRfc np4).
  { eapply RNext; [exact R3|].
    exact (NS_head ws1 RelRfc np3 (s_GET_m, [x2f], (1, 1)) fs_get 26
             eq_refl eq_refl
             ltac:(replace (nbuf ws1 np3) with (xs ws1) by (vm_compute; reflexivity);
                   exact head_end_ws1)). }
  assert (R5 : NReach ws1 RelRfc np5).
  { eapply RNext; [exact R4|].
    exact (NS_commit ws1 RelRfc np4 s_GET_m msg_get eq_refl eq_refl
             ltac:(replace (nbuf ws1 np4) with (xs ws1) by (vm_compute; reflexivity);
                   exact rel_rfc_ws1_first)). }
  assert (R6 : NReach ws1 RelRfc np6).
  { eapply RNext; [exact R5|].
    exact (NS_head ws1 RelRfc np5 (s_GET_m, [x2f], (1, 1)) fs_get 26
             eq_refl eq_refl
             ltac:(replace (nbuf ws1 np5) with (skipn 26 (xs ws1))
                     by (vm_compute; reflexivity);
                   exact head_end_ws1_second)). }
  assert (R7 : NReach ws1 RelRfc np7).
  { eapply RNext; [exact R6|].
    exact (NS_commit ws1 RelRfc np6 s_GET_m [] eq_refl eq_refl
             ltac:(replace (nbuf ws1 np6) with (skipn 26 (xs ws1))
                     by (vm_compute; reflexivity);
                   exact rel_rfc_ws1_second)). }
  exact R7.
Qed.

Lemma np_reach : NReach ws1 RelRfc np10.
Proof.
  assert (R8 : NReach ws1 RelRfc np8).
  { eapply RNext; [exact np_reach_7|].
    exact (NS_final ws1 RelRfc np7 0 eq_refl eq_refl ltac:(cbn; lia)). }
  assert (R9 : NReach ws1 RelRfc np9).
  { eapply RNext; [exact R8|].
    exact (NS_final ws1 RelRfc np8 1 eq_refl eq_refl ltac:(cbn; lia)). }
  eapply RNext; [exact R9|]. exact (NS_close ws1 RelRfc np9).
Qed.

Definition t_pipe : nexec := NE 0 (fun _ => ws1) (fun _ => RelRfc) (fun _ => np10).

Theorem hs_pipeline_order :
  NormExec t_pipe /\
  NReach ws1 RelRfc np7 /\ n_ends np7 = [26; 52] /\ n_fin np7 = 0 /\
  NormalEnd np10 /\ n_fin np10 = 2 /\ length (hr (nobs t_pipe (ne_n t_pipe))) = 2 /\
  ~ ChainSmuggling (nobs t_pipe) (ne_n t_pipe).
Proof.
  assert (C : NormExec t_pipe).
  { intros k _. cbn [ne_ws ne_R ne_st t_pipe].
    split; [exact ws1_sends|]. split; [intros x m rest H; exact H|exact np_reach]. }
  split; [exact C|]. split; [exact np_reach_7|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [repeat split|]. split; [reflexivity|].
  split; [vm_compute; reflexivity|].
  intros Hcs. exact (hs_norm_no t_pipe C Hcs).
Qed.

(** ** HS145: arrival, physical read, logical consumption, commit

    Four positions, and the head event sits between two of them: the bytes
    of a parsed head have been *read*, but they have not been *consumed* -
    [n_pos] does not move until the commit.  That is the distinction
    HS-III-D drew for whole messages, now drawn inside a single message. *)
Lemma head_end_le x rl fs h : head_end x = Some (rl, fs, h) -> h <= length x.
Proof.
  unfold head_end.
  destruct (head_loop lenient_req (S (length x)) x) as [[rl0 fs0] rest| | |] eqn:E;
    try discriminate.
  intros Hi. injection Hi as _ _ <-. lia.
Qed.

Definition NHeadRead (s : nst) : Prop :=
  forall j rl fs h, nth_error (n_heads s) j = Some (rl, fs, h) -> h <= n_read s.

Theorem n_head_read ws R s : NReach ws R s -> NHeadRead s.
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - rewrite Hi. intros j rl fs h Hj. destruct j; discriminate.
  - destruct (n_ord ws R s0 HR) as (Hp & Hr & Hd & Hs).
    unfold NHeadRead in *.
    destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 rl fs h Ho Eh He
                    |s1 i rl fs h Ho Ei Hn Hx Lf|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                    |s1 m rest Ho Eh HRc|s1];
      intros j rl0 fs0 h0 Hj; cbn [n_heads n_read] in Hj |- *;
      try (exact (IH j rl0 fs0 h0 Hj)).
    + (* NS_read: the cursor only moves forward *)
      pose proof (IH j rl0 fs0 h0 Hj). lia.
    + (* NS_head: the new entry ends inside what has been read *)
      destruct (Nat.lt_ge_cases j (length (n_heads s1))) as [Lt|Ge].
      * rewrite nth_error_app1 in Hj by exact Lt. exact (IH j rl0 fs0 h0 Hj).
      * rewrite nth_error_app2 in Hj by exact Ge.
        assert (Ej : j = length (n_heads s1)).
        { destruct (j - length (n_heads s1)) eqn:E; cbn in Hj;
            [lia|rewrite nth_error_nil in Hj; discriminate]. }
        rewrite Ej, Nat.sub_diag in Hj. cbn in Hj. injection Hj as <- <- <-.
        assert (Lb : length (nbuf ws s1) = n_read s1 - n_pos s1).
        { unfold nbuf. rewrite length_skipn, length_firstn, Nat.min_l by lia.
          reflexivity. }
        pose proof (head_end_le (nbuf ws s1) rl fs h He) as Hle.
        rewrite Lb in Hle. lia.
Qed.

Theorem n_head_inflight ws R s rl fs h :
  NReach ws R s -> nth_error (n_heads s) (length (n_ends s)) = Some (rl, fs, h) ->
  n_pos s < h /\ h <= n_read s.
Proof.
  intros HR Hj. split.
  - destruct (n_heads_sound ws R s HR (length (n_ends s)) rl fs h Hj) as (_ & Hlt).
    destruct (n_stage ws R s HR) as (_ & _ & Bst & _).
    rewrite <- Bst, nth_middle in Hlt. exact Hlt.
  - exact (n_head_read ws R s HR (length (n_ends s)) rl fs h Hj).
Qed.

(** ** HS146 (partial): a cursor property, not a formalisation of 9.3

    RFC 9112 9.3 requires a server to read the entire request content or
    close the connection after sending the response, and it also requires a
    client to read the whole response content before reusing the
    connection.  Those are obligations spanning several events, and a cursor
    equation in a single state cannot express them (HS-F69): [NoGapConsume]
    mentions no response event, no request content, no close and no reuse.
    So keep it for what it is - a model-internal property of the consumption
    cursor, useful because the domains relate to it in different ways - and
    read none of what follows as "9.3 formalised".  The clause's formal
    semantics are HF's to provide; HS will consume them and prove safety
    against them. *)
Definition NoGapConsume (ends : list nat) (pos : nat) : Prop :=
  pos = prev ends (length ends).

(** The normative domain satisfies it, always. *)
Theorem norm_no_gap ws R s : NReach ws R s -> NoGapConsume (n_ends s) (n_pos s).
Proof. intros HR. exact (n_pos_last ws R s HR). Qed.

(** In the HS-IV-C2 domain the cursor runs ahead of the last commit by
    exactly the bytes that were abandoned, so there the duty holds iff
    nothing was abandoned. *)
Lemma k_pos_gap ws R s :
  KReach true ws R s -> k_pos s = prev (k_ends s) (length (k_ends s)) + k_skip s.
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - rewrite Hi. reflexivity.
  - destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 Ho Eh Lp
                    |s1 m rest Ho Eh Hsk HRc|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                    |s1 n Ho L|s1|s1];
      cbn [k_pos k_ends k_skip] in *; try exact IH.
    + (* commit: the new end is exactly the new cursor, and nothing was skipped *)
      rewrite length_app, Nat.add_1_r. cbn [prev]. rewrite nth_middle.
      rewrite (Hsk eq_refl). lia.
    + (* abandon: cursor and skip move together *)
      lia.
Qed.

Theorem keep_no_gap_iff ws R s :
  KReach true ws R s -> (NoGapConsume (k_ends s) (k_pos s) <-> k_skip s = 0).
Proof.
  intros HR. pose proof (k_pos_gap ws R s HR) as E. unfold NoGapConsume.
  split; intros H; lia.
Qed.

(** ** HS147: the correspondence, sufficiency and necessity kept apart

    HS-IV-C2 put a guard on commits into the *step* relation
    ([strict = true]).  What is proved here is weaker than "the guard can be
    replaced" (HS-F67): a *stronger state restriction* - no byte was ever
    abandoned - is enough to inherit the guarded domain's safety theorem,
    because such a state is reachable in the guarded domain too.  The
    guarded domain itself allows abandoning bytes (it only forbids
    committing afterwards), so [OblExec] is a strict subdomain
    ([noskip_strictly_stronger] below): the two are not equal, their
    observation sets have not been compared, and [k_skip = 0] has not been
    shown to be an RFC requirement. *)
Lemma kstep_skip_mono strict ws R s e s' :
  KStep strict ws R s e s' -> k_skip s <= k_skip s'.
Proof.
  intros Hst. destruct Hst; cbn [k_skip]; lia.
Qed.

Theorem kreach_strict_of_noskip ws R s :
  KReach false ws R s -> k_skip s = 0 -> KReach true ws R s.
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst]; intros H0.
  - apply RInit. exact Hi.
  - assert (H1 : k_skip s0 = 0).
    { pose proof (kstep_skip_mono false ws R s0 e s' Hst). lia. }
    eapply RNext; [exact (IH H1)|].
    exact (kstep_strict_of_noskip ws R s0 e s' Hst H1).
Qed.

Theorem keep_state_boundary ws R s :
  ProtoRel R -> Forall SpecSends ws -> KReach true ws R s ->
  HopSI (kpi ws s) /\ Exclusive (hr (kpi ws s)).
Proof.
  intros HP Hws HR.
  destruct (be_spec_h1v8 lenient_req eq_refl) as (Hbd & Hrs).
  assert (HC : CReach ws (be_spec lenient_req) (kerase s)).
  { apply rel_in_proto.
    exact (rreach_mono ws R RelRfc HP (kerase s) (kreach_erase ws R s HR)). }
  rewrite kpi_erase.
  exact (cpi_boundary ws (be_spec lenient_req) SpecSends spec_sends_frames
           spec_sends_nonempty Hws Hbd Hrs (kerase s) HC).
Qed.

Theorem keep_noskip_safe ws R s :
  ProtoRel R -> Forall SpecSends ws -> KReach false ws R s -> k_skip s = 0 ->
  HopSI (kpi ws s) /\ Exclusive (hr (kpi ws s)).
Proof.
  intros HP Hws HR H0.
  exact (keep_state_boundary ws R s HP Hws (kreach_strict_of_noskip ws R s HR H0)).
Qed.

(** The contrapositive is the statement the review asked for: in the
    unguarded domain, safety can only fail where the duty fails. *)
Corollary keep_violation_needs_gap ws R s :
  ProtoRel R -> Forall SpecSends ws -> KReach false ws R s ->
  ~ (HopSI (kpi ws s) /\ Exclusive (hr (kpi ws s))) -> k_skip s <> 0.
Proof.
  intros HP Hws HR HV H0. exact (HV (keep_noskip_safe ws R s HP Hws HR H0)).
Qed.

(** At the level of whole executions: with the state restriction on every
    state, the guarded domain's theorem is inherited.  This is an inclusion
    result, not an equivalence. *)
Definition OblExec (t : kexec) : Prop :=
  KeepExec false t /\ forall k, k <= ke_n t -> k_skip (ke_st t k) = 0.

Lemma obl_keeps_strict t : OblExec t -> KeepExec true t.
Proof.
  intros (C & H0) k Lk. destruct (C k Lk) as (Hws & HP & HR).
  split; [exact Hws|]. split; [exact HP|].
  exact (kreach_strict_of_noskip (ke_ws t k) (ke_R t k) (ke_st t k) HR (H0 k Lk)).
Qed.

Theorem hs_obl_no : HSNo OblExec ke_n kobs.
Proof. intros t C. exact (hs_keep_no t (obl_keeps_strict t C)). Qed.

Corollary hs_obl_not_yes : ~ HSYes OblExec ke_n kobs.
Proof. apply hs_no_iff. exact hs_obl_no. Qed.

Theorem hs_obl_nonvacuous : OblExec t_keep.
Proof.
  split; [|intros k _; reflexivity].
  intros k Lk. destruct (proj1 hs_keep_nonvacuous k Lk) as (Hws & HP & HR).
  split; [exact Hws|]. split; [exact HP|].
  exact (kreach_relax (ke_ws t_keep k) (ke_R t_keep k) (ke_st t_keep k) HR).
Qed.

(** The cursor-level property does not imply safety *under the H1
    observation*: the HS-IV-C2 witness satisfies it.  Having abandoned the
    bytes of the first request and then committed the second, its cursor
    sits exactly at the last commit end again, so no gap is visible at the
    cursor - yet bytes were abandoned, and the H1 observation of that state
    fails [HopSI].

    Read the scope of this carefully (HS-F66).  HS-IV-C2-R proved that the
    same execution *does* satisfy the carrier conditions under the faithful
    observation [HSObs.opi], so this theorem says nothing about safety under
    a faithful observation, and nothing about RFC 9112 9.3: it is about
    [NoGapConsume] and [kpi], two model-internal objects.  What stays open:
    whether [NoGapConsume] implies safety under the faithful observation
    (HS-O21), whether the clause's current reading suffices at all, and what
    the clause's correct formal shape is - [HSObs.Contiguous] is a
    *candidate*, not an established equivalent (HS-O18, and 9.3's formal
    semantics are HF's to provide). *)
Theorem no_gap_not_sufficient_h1 :
  KReach false ws1 RelRfc ks_bad /\
  NoGapConsume (k_ends ks_bad) (k_pos ks_bad) /\
  k_skip ks_bad <> 0 /\
  ~ HopSI (kpi ws1 ks_bad).
Proof.
  split; [exact ks_bad_reach|].
  split; [reflexivity|].
  split; [cbn [k_skip ks_bad]; exact (Nat.neq_sym _ _ (Nat.lt_neq 0 kg kg_pos))|].
  exact kpi_bad_violates.
Qed.

(** ** HS148: abnormal termination and what the observation covers

    Closing with a parsed head that was never committed is reachable, it is
    not [NormalEnd], and it is safe.  But notice what the observation says
    about it: nothing.  [nfoot] only runs over committed requests, so 66
    bytes that were read and parsed into a head contribute no reader
    message at all.  That is the same blind spot HS-O22 registered for
    abandoned bytes: [ChainSmuggling] cannot see a request that is dropped
    rather than mis-attributed - that lives in [SDGeneric.Complete]. *)
Definition nd_ab : nst := NS 66 66 66 0 [] [] false [hd_exp_c] [] [0] 0.

Lemma nd_ab_reach : NReach nwc_ws RelRfc nd_ab.
Proof.
  eapply RNext; [exact nd_reach_5|]. exact (NS_close nwc_ws RelRfc nd5).
Qed.

Definition t_ab : nexec := NE 0 (fun _ => nwc_ws) (fun _ => RelRfc) (fun _ => nd_ab).

Theorem hs_abnormal_end :
  NormExec t_ab /\ ~ NormalEnd nd_ab /\ n_read nd_ab = 66 /\
  nth_error (n_heads nd_ab) 0 = Some hd_exp_c /\
  hr (nobs t_ab (ne_n t_ab)) = [] /\
  ~ ChainSmuggling (nobs t_ab) (ne_n t_ab).
Proof.
  assert (C : NormExec t_ab).
  { intros k _. cbn [ne_ws ne_R ne_st t_ab].
    split; [repeat constructor; exact msg_exp_c_sends|].
    split; [intros x m rest H; exact H|exact nd_ab_reach]. }
  split; [exact C|].
  split; [intros (_ & Hh & _); cbn [n_heads n_ends] in Hh; discriminate|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  intros Hcs. exact (hs_norm_no t_ab C Hcs).
Qed.

(** ** HS149: the normative domain inside the duty-restricted domain

    HS-IV-C3-A showed HS-IV-B embeds in the normative domain with the same
    observation.  Composing that with HS-IV-C2's lifting: every normative
    state is also a state of the HS-IV-C2 domain that satisfies the duty of
    HS146 (nothing abandoned), with the same observation. *)
Theorem nreach_to_kreach ws R s :
  ProtoRel R -> NReach ws R s ->
  KReach true ws R (k_of_c (nerase s)) /\
  k_skip (k_of_c (nerase s)) = 0 /\
  kpi ws (k_of_c (nerase s)) = npi ws s.
Proof.
  intros HP HR.
  split; [exact (rreach_to_kreach true ws R (nerase s) HP (nreach_erase ws R s HR))|].
  split; [reflexivity|].
  rewrite kpi_erase. symmetry. exact (npi_faithful ws R s HR).
Qed.

(** ** HS150: the target theorem on the domain this round revised

    Two statements.  First, the HS-IV-C2 domain with the step guard
    *replaced* by the duty on states: [hs_obl_no] above.  Second, the
    normative domain with the sender class narrowed to those that also meet
    RFC 9110 10.1.1 - the obligation HS141 showed [SpecSends] misses. *)
Definition NormExecE (t : nexec) : Prop :=
  (forall k, k <= ne_n t -> Forall ExpectSendOk (ne_ws t k)) /\ NormExec t.

Theorem hs_norm_expect_no : HSNo NormExecE ne_n nobs.
Proof. intros t (_ & C). exact (hs_norm_no t C). Qed.

Corollary hs_norm_expect_not_yes : ~ HSYes NormExecE ne_n nobs.
Proof. apply hs_no_iff. exact hs_norm_expect_no. Qed.

Theorem hs_norm_expect_nonvacuous :
  NormExecE t_wait /\ NormalEnd nd11 /\ n_cont nd11 = [0] /\
  length (hr (nobs t_wait (ne_n t_wait))) = 1.
Proof.
  destruct hs_expect_lifecycle_conforming
    as (_ & _ & _ & _ & _ & _ & C & Hne & Hends & Hfin & _).
  split.
  - split; [|exact C].
    intros k _. cbn [ne_ws t_wait nwc_ws].
    constructor; [exact (proj2 (proj2 msg_exp_c_meets_expect_obligation))|constructor].
  - split; [exact Hne|]. split; [reflexivity|vm_compute; reflexivity].
Qed.

(** ** HS-F67: the state restriction is strictly stronger than the guard

    The guarded domain allows a receiver to abandon bytes; what it forbids
    is committing afterwards.  So a state with [k_skip <> 0] can be reachable
    under the guard, and [OblExec] excludes it.  Here is such a state: the
    HS-IV-C2 witness's own prefix, up to and including the abandon, before
    the commit that the guard would block. *)
Definition ks_part : kst := KS kL kL kL kg [] true 1 [] 1 kg.

Lemma ks_part_strict_reach : KReach true ws1 RelRfc ks_part.
Proof.
  pose proof kg_pos as Lg.
  assert (R1 : KReach true ws1 RelRfc (KS kL 0 0 0 [] true 0 [] 0 0)).
  { eapply RNext; [apply RInit; reflexivity|].
    assert (E : KS kL 0 0 0 [] true 0 [] 0 0
                = KS (0 + kL) 0 0 0 [] true 0 [] 0 0) by (f_equal; lia).
    rewrite E.
    exact (KS_write true ws1 RelRfc (KS 0 0 0 0 [] true 0 [] 0 0) kL eq_refl
             ltac:(cbn; unfold kL; lia)). }
  assert (R2 : KReach true ws1 RelRfc (KS kL kL 0 0 [] true 0 [] 0 0)).
  { eapply RNext; [exact R1|].
    assert (E : KS kL kL 0 0 [] true 0 [] 0 0
                = KS kL (0 + kL) 0 0 [] true 0 [] 0 0) by (f_equal; lia).
    rewrite E.
    exact (KS_deliver true ws1 RelRfc (KS kL 0 0 0 [] true 0 [] 0 0) kL eq_refl
             ltac:(cbn; lia)). }
  assert (R3 : KReach true ws1 RelRfc (KS kL kL kL 0 [] true 0 [] 0 0)).
  { eapply RNext; [exact R2|].
    assert (E : KS kL kL kL 0 [] true 0 [] 0 0
                = KS kL kL (0 + kL) 0 [] true 0 [] 0 0) by (f_equal; lia).
    rewrite E.
    exact (KS_read true ws1 RelRfc (KS kL kL 0 0 [] true 0 [] 0 0) kL eq_refl
             ltac:(cbn; lia)). }
  assert (R4 : KReach true ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 0 0)).
  { eapply RNext; [exact R3|].
    exact (KS_head true ws1 RelRfc (KS kL kL kL 0 [] true 0 [] 0 0) eq_refl eq_refl
             ltac:(cbn; lia)). }
  assert (R5 : KReach true ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 1 0)).
  { eapply RNext; [exact R4|].
    exact (KS_final true ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 0 0) 0 eq_refl eq_refl
             ltac:(cbn; lia)). }
  eapply RNext; [exact R5|].
  assert (E : ks_part = KS kL kL kL (0 + kg) [] true 1 [] 1 (0 + kg))
    by (unfold ks_part; f_equal; lia).
  rewrite E.
  exact (KS_abandon true ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 1 0) kg eq_refl
           eq_refl Lg ltac:(cbn; unfold kL; lia)).
Qed.

Theorem noskip_strictly_stronger :
  KReach true ws1 RelRfc ks_part /\ k_skip ks_part <> 0 /\
  (forall t, OblExec t -> KeepExec true t).
Proof.
  split; [exact ks_part_strict_reach|].
  split; [cbn [k_skip ks_part]; exact (Nat.neq_sym _ _ (Nat.lt_neq 0 kg kg_pos))|].
  exact obl_keeps_strict.
Qed.

(** ** HS-F68: [ExpectsContinue] recognises only the bare value

    RFC 9110 10.1.1's Expect field is a list of expectations, and
    [ExpectsContinue] compares the whole field value with [100-continue].  A
    conforming client may send the expectation inside a list; this field
    list is one such case, and the predicate does not see it.  So
    [ExpectSendOk] covers *part* of the sender-side obligation, not all of
    it (HS-O19).  The list semantics belong with the protocol formalisation
    (HF), not here. *)
Definition fs_exp_list : list field :=
  [(s_Host, [x61]); (s_expect_sent, s_100_continue ++ [x2c; x20; x66; x6f; x6f])].

Theorem expects_continue_list_gap : ~ ExpectsContinue fs_exp_list.
Proof.
  intros (v & Hin & Hl). vm_compute in Hin.
  destruct Hin as [<-|[]]. vm_compute in Hl. discriminate.
Qed.

(** ** HS-F71: the strict inclusion at the level of whole executions

    [noskip_strictly_stronger] exhibits a *state* that separates the two
    restrictions.  Since [KeepExec] is pointwise, that state is itself an
    execution of the guarded domain which [OblExec] rejects, so the
    inclusion [OblExec] c [KeepExec true] is strict at the level of
    executions too. *)
Definition t_part : kexec := KE 0 (fun _ => ws1) (fun _ => RelRfc) (fun _ => ks_part).

Theorem keep_strict_not_obl : KeepExec true t_part /\ ~ OblExec t_part.
Proof.
  split.
  - intros k _. cbn [ke_ws ke_R ke_st t_part].
    split; [exact ws1_sends|].
    split; [intros x m rest H; exact H|exact ks_part_strict_reach].
  - intros (_ & Hz). pose proof (Hz 0 (Nat.le_refl 0)) as H.
    cbn [ke_st t_part k_skip ks_part] in H.
    exact (Nat.lt_neq 0 kg kg_pos (eq_sym H)).
Qed.
