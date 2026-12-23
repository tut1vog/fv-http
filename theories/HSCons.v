(** * HS71-HS80 (file HSCons): logical consumption from the framing semantics

    HS-III-C left the consumption obligation [HSConn.ConsumesClaim] as an
    assumption whose normative source is open (HS-O10b, HS-O10c), and left
    the relation between the *logical* consumption position and a real
    recipient's physical reading open (HS-O14).  This file asks whether the
    framing semantics already formalised in HS-II can supply the
    consumption boundary by themselves.

    - [cst] (HS72): four positions, all distinct in the model - bytes
      written, bytes delivered, bytes *physically read* into the
      recipient's buffer, and bytes *logically consumed*.  Reading may run
      arbitrarily far ahead of consumption: a recipient may hold several
      complete requests in its buffer and still have consumed none of them.
    - [cbuf] (HS74): the pending protocol input is what has been read and
      not logically consumed.  A commit is taken on that buffer.
    - [CS_commit] (HS73, HS78): the only obligation on a recipient here is
      that its commits are *given by its framing function*: it commits
      whatever [be] reports on the pending input, and the bytes it
      logically consumes are exactly the bytes that framing attributed to
      that request ([length (cbuf ws s) - length rest]).  This is not a new
      safety assumption: it is what "logical consumption" means once
      framing determines where a request ends.
    - [c_to_z] (HS75, HS78): such a recipient satisfies HS-III-C's two
      obligations - [HSConn.zr_of_backend_claims] gives (A) from
      [HSRecv.BoundaryOn] and [HSLife.RestStable], and
      [HSConn.zr_of_backend_consumes] gives (B) by construction.  So on
      H1-v8 the conditions are *only* the framing obligations of HS-II and
      HS-III-A, with no separate consumption assumption
      ([c_boundary], [hs_h1v8_no], HS79).
    - [c_commit_at_ends], [c_reuse_body_read] (HS76, HS77): every commit
      lands exactly on a message end, so by the time a recipient commits
      the (k+1)-st request it has logically consumed the first k requests
      in full, bodies included.  Scope (HS-F34): that is a statement about
      *commits* in this model, which has no response event, no
      connection-reuse decision and no "done with this request" decision.
      RFC 9112 9.3's obligation is about responses and the connection's
      lifecycle, so it is *not* established as a theorem here; only the
      commit-side reading of it is.
    - Scope of the model (HS-F33): H1-v8 widens the *physical* execution
      (delivery, reading, read-ahead) but narrows the recipient: it is a
      framing function [be : backend], not HS-III-B's and HS-III-C's
      relational recipient with arbitrary internal state and
      non-determinism, and it has no separate processing event.  So H1-v8
      does not subsume H1-v6 or H1-v7; it is another set of conditions
      under which the same safety conclusion holds.  Unifying the two is
      not attempted here.
    - [c_ahead_safe] (HS72, HS-O14): read-ahead is harmless.  A reachable
      state whose buffer holds a whole second request, with one commit
      made, has a safe observation.  What the boundary results constrain is
      the logical consumption position; the physical read position is free
      above it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore INVCore HSDomain HSMain HSSend HSSpec HSRecv HSExec HSLife HSConn.
Import ListNotations.

(** ** HS72: written, delivered, read, consumed *)
Record cst := CS {
  c_sent : nat; c_deliv : nat; c_read : nat; c_pos : nat;
  c_ends : list nat; c_open : bool }.

Inductive CEv := CWrite (n : nat) | CDeliver (n : nat) | CRead (n : nat)
  | CCommit (m : bytes) | CAbort | CClose.

(** ** HS74: the pending protocol input *)
Definition cbuf (ws : list bytes) (s : cst) : bytes :=
  skipn (c_pos s) (firstn (c_read s) (xs ws)).

Inductive CStep (ws : list bytes) (be : backend) : cst -> CEv -> cst -> Prop :=
| CS_write s n :
    c_open s = true -> c_sent s + n <= length (xs ws) ->
    CStep ws be s (CWrite n)
      (CS (c_sent s + n) (c_deliv s) (c_read s) (c_pos s) (c_ends s) true)
| CS_deliver s n :
    c_open s = true -> c_deliv s + n <= c_sent s ->
    CStep ws be s (CDeliver n)
      (CS (c_sent s) (c_deliv s + n) (c_read s) (c_pos s) (c_ends s) true)
| CS_read s n :
    c_open s = true -> c_read s + n <= c_deliv s ->
    CStep ws be s (CRead n)
      (CS (c_sent s) (c_deliv s) (c_read s + n) (c_pos s) (c_ends s) true)
| CS_commit s m t b rest :
    c_open s = true -> be (cbuf ws s) = Some (m, t, b, rest) ->
    CStep ws be s (CCommit m)
      (CS (c_sent s) (c_deliv s) (c_read s)
          (c_pos s + (length (cbuf ws s) - length rest))
          (c_ends s ++ [c_pos s + (length (cbuf ws s) - length rest)]) true)
| CS_abort s :
    c_open s = true ->
    CStep ws be s CAbort
      (CS (c_sent s) (c_deliv s) (c_read s) (c_pos s) (c_ends s) false)
| CS_close s :
    CStep ws be s CClose
      (CS (c_sent s) (c_deliv s) (c_read s) (c_pos s) (c_ends s) false).

Definition CInit (s : cst) : Prop := s = CS 0 0 0 0 [] true.
Definition CReach (ws : list bytes) (be : backend) : cst -> Prop :=
  Reach cst CEv CInit (CStep ws be).

(** The four positions are ordered; no obligation on [be] is needed. *)
Definition COrd (ws : list bytes) (s : cst) : Prop :=
  c_pos s <= c_read s /\ c_read s <= c_deliv s /\ c_deliv s <= c_sent s /\
  c_sent s <= length (xs ws).

Lemma c_ord ws be s : CReach ws be s -> COrd ws s.
Proof.
  apply (ind_invariant cst CEv CInit (CStep ws be)). split.
  - intros s' ->. unfold COrd. cbn. lia.
  - intros s0 e s' H Hst. unfold COrd in *.
    destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 m t b rest Ho He|s1 Ho|s1];
      cbn [c_sent c_deliv c_read c_pos] in *; try lia.
    assert (Lb : length (cbuf ws s1) <= c_read s1 - c_pos s1).
    { unfold cbuf. rewrite length_skipn, length_firstn. lia. }
    lia.
Qed.

(** ** HS75, HS78: such a recipient is an HS-III-C recipient

    The bytes it reads are the bytes an HS-III-C recipient would call
    delivered: a commit can only see what has been read. *)
Definition z_of_c (s : cst) : zst unit :=
  ZS (c_sent s) (c_read s) (c_pos s) (c_ends s) (c_open s) tt.

Lemma cbuf_z ws s : cbuf ws s = z_in ws (z_of_c s).
Proof. reflexivity. Qed.

Lemma c_to_z ws be s :
  CReach ws be s -> ZReach ws (zr_of_backend be) tt (z_of_c s).
Proof.
  intros HR. induction HR as [s Hi|s e s' HR IH Hst].
  - apply RInit. unfold ZInit, z_of_c. rewrite Hi. reflexivity.
  - pose proof (c_ord ws be s HR) as (Hpr & Hrd & Hds & Hsl).
    destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 m t b rest Ho He|s1 Ho|s1].
    + eapply RNext; [exact IH|].
      exact (ZS_write unit ws (zr_of_backend be) (z_of_c s1) n Ho L).
    + unfold z_of_c in *; cbn [c_sent c_deliv c_read c_pos c_ends c_open] in *.
      rewrite Ho in IH. exact IH.
    + eapply RNext; [exact IH|].
      exact (ZS_deliver unit ws (zr_of_backend be) (z_of_c s1) n Ho ltac:(cbn [z_deliv z_sent z_of_c]; lia)).
    + eapply RNext; [exact IH|].
      apply (ZS_commit unit ws (zr_of_backend be) (z_of_c s1)
               (firstn (length (cbuf ws s1) - length rest) (cbuf ws s1))
               (length (cbuf ws s1) - length rest) tt).
      * exact Ho.
      * cbn [z_in z_of_c]. rewrite <- cbuf_z. lia.
      * cbn [z_in z_of_c z_rd rz_commit zr_of_backend]. rewrite <- cbuf_z.
        exists m, t, b, rest. split; [exact He|split; reflexivity].
    + eapply RNext; [exact IH|]. exact (ZS_abort unit ws (zr_of_backend be) (z_of_c s1) Ho).
    + eapply RNext; [exact IH|]. exact (ZS_close unit ws (zr_of_backend be) (z_of_c s1)).
Qed.

(** ** HS78, HS79: the boundary invariant, with framing obligations only *)
Theorem c_boundary ws be (P : bytes -> Prop) :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> BoundaryOn P be -> RestStable be ->
  forall s, CReach ws be s ->
    c_ends s = firstn (length (c_ends s)) (xc ws) /\
    c_pos s = xlen (length (c_ends s)) ws /\
    length (c_ends s) <= length ws.
Proof.
  intros HPf HPne Hws Hbd Hrs s HR.
  destruct (z_boundary_on ws (zr_of_backend be) P tt HPf HPne Hws
              (zr_of_backend_claims P be HPne Hbd Hrs)
              (consumes_claim_on P (zr_of_backend be) (zr_of_backend_consumes be))
              (z_of_c s) (c_to_z ws be s HR)) as (Ee & Ep & Lk).
  cbn [z_ends z_pos z_of_c] in Ee, Ep, Lk. auto.
Qed.

(** HS78 in one statement: the framing obligations of HS-II and HS-III-A
    give both HS-III-C obligations for a recipient whose commits and
    consumption are determined by its framing function.  (A) needs
    [BoundaryOn] and [RestStable]; (B) holds by construction. *)
Theorem framing_gives_obligations (P : bytes -> Prop) be :
  (forall u, P u -> 0 < length u) -> BoundaryOn P be -> RestStable be ->
  ClaimsComplete P (zr_of_backend be) /\ ConsumesClaim (zr_of_backend be).
Proof.
  intros HPne Hbd Hrs. split.
  - exact (zr_of_backend_claims P be HPne Hbd Hrs).
  - exact (zr_of_backend_consumes be).
Qed.

(** ** HS74: the pending input is exactly the requests not yet consumed *)
Corollary c_consumed_exact ws be (P : bytes -> Prop) :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> BoundaryOn P be -> RestStable be ->
  forall s, CReach ws be s ->
    firstn (c_pos s) (xs ws) = xs (firstn (length (c_ends s)) ws) /\
    skipn (c_pos s) (xs ws) = xs (skipn (length (c_ends s)) ws).
Proof.
  intros HPf HPne Hws Hbd Hrs s HR.
  destruct (c_boundary ws be P HPf HPne Hws Hbd Hrs s HR) as (_ & Ep & _).
  rewrite Ep. split; [apply xs_take_firstn|apply xs_skip_firstn].
Qed.

(** HS-F35: the pending buffer is a *prefix* of the not-yet-consumed part
    of the planned stream, not all of it: the bytes beyond [c_read] have
    not been read, and those beyond [c_sent] have not even been written. *)
Lemma cbuf_prefix ws s :
  cbuf ws s = firstn (c_read s - c_pos s) (skipn (c_pos s) (xs ws)).
Proof. unfold cbuf. apply skipn_firstn_comm. Qed.

Corollary cbuf_in_remaining ws be (P : bytes -> Prop) :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> BoundaryOn P be -> RestStable be ->
  forall s, CReach ws be s ->
    cbuf ws s = firstn (c_read s - c_pos s) (xs (skipn (length (c_ends s)) ws)).
Proof.
  intros HPf HPne Hws Hbd Hrs s HR.
  destruct (c_consumed_exact ws be P HPf HPne Hws Hbd Hrs s HR) as (_ & Es).
  rewrite cbuf_prefix, Es. reflexivity.
Qed.

(** ** HS76, HS77: every commit lands on a message end, and a recipient
    that goes on to the next request has consumed the previous ones in
    full - bodies included - and none of the next one. *)
Corollary c_commit_at_ends ws be (P : bytes -> Prop) :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> BoundaryOn P be -> RestStable be ->
  forall s, CReach ws be s ->
  forall j, j < length (c_ends s) -> nth j (c_ends s) 0 = xlen (S j) ws.
Proof.
  intros HPf HPne Hws Hbd Hrs s HR j Lj.
  destruct (c_boundary ws be P HPf HPne Hws Hbd Hrs s HR) as (Ee & _ & Lk).
  rewrite Ee at 1. rewrite nth_firstn, (proj2 (Nat.ltb_lt _ _) Lj).
  apply xc_nth. lia.
Qed.

Corollary c_reuse_body_read ws be (P : bytes -> Prop) :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> BoundaryOn P be -> RestStable be ->
  forall s, CReach ws be s ->
    c_pos s = xlen (length (c_ends s)) ws /\
    (length (c_ends s) < length ws -> c_pos s < xlen (S (length (c_ends s))) ws).
Proof.
  intros HPf HPne Hws Hbd Hrs s HR.
  destruct (c_boundary ws be P HPf HPne Hws Hbd Hrs s HR) as (_ & Ep & _).
  split; [exact Ep|]. intros Lk. rewrite xlen_S by exact Lk. rewrite Ep.
  assert (Hne : 0 < length (nth (length (c_ends s)) ws [])).
  { apply HPne. rewrite Forall_forall in Hws. apply Hws, nth_In. exact Lk. }
  lia.
Qed.

(** ** HS75: the observation *)
Definition cpi (ws : list bytes) (s : cst) : hop nat := zpi ws (z_of_c s).

Lemma cpi_reads ws s : length (hr (cpi ws s)) = length (c_ends s).
Proof. unfold cpi. rewrite zpi_reads. reflexivity. Qed.

Theorem cpi_boundary ws be (P : bytes -> Prop) :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> BoundaryOn P be -> RestStable be ->
  forall s, CReach ws be s -> HopSI (cpi ws s) /\ Exclusive (hr (cpi ws s)).
Proof.
  intros HPf HPne Hws Hbd Hrs s HR. unfold cpi.
  exact (zpi_boundary_on ws (zr_of_backend be) P tt HPf HPne Hws
           (zr_of_backend_claims P be HPne Hbd Hrs)
           (consumes_claim_on P (zr_of_backend be) (zr_of_backend_consumes be))
           (z_of_c s) (c_to_z ws be s HR)).
Qed.

(** ** HS79: H1-v8 and the NO on it

    The recipient conditions are exactly HS-II's framing obligation and
    HS-III-A's remainder stability.  There is no separate consumption
    assumption, and no constraint at all on how far the recipient reads
    ahead or on what it does between commits. *)
Record cexec := CE {
  ce_n : nat;
  ce_ws : nat -> list bytes;
  ce_be : nat -> backend;
  ce_st : nat -> cst }.

Definition CCompliant (P : bytes -> Prop) (t : cexec) : Prop :=
  forall k, k <= ce_n t ->
    Forall P (ce_ws t k) /\ BoundaryOn P (ce_be t k) /\ RestStable (ce_be t k) /\
    CReach (ce_ws t k) (ce_be t k) (ce_st t k).

Definition cobs (t : cexec) : forall k, hop nat := fun k => cpi (ce_ws t k) (ce_st t k).

Theorem hs_cons_reduction (P : bytes -> Prop) :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  HSNo (CCompliant P) ce_n cobs.
Proof.
  intros HPf HPne. apply hs_no_of_boundary. intros t C k Lk.
  destruct (C k Lk) as (Hws & Hbd & Hrs & HR).
  exact (cpi_boundary (ce_ws t k) (ce_be t k) P HPf HPne Hws Hbd Hrs (ce_st t k) HR).
Qed.

Definition H1v8 : cexec -> Prop := CCompliant SpecSends.

Theorem hs_h1v8_no : HSNo H1v8 ce_n cobs.
Proof. apply hs_cons_reduction; [exact spec_sends_frames|exact spec_sends_nonempty]. Qed.

Corollary hs_h1v8_not_yes : ~ HSYes H1v8 ce_n cobs.
Proof. apply hs_no_iff. exact hs_h1v8_no. Qed.

(** The formalised recipient family satisfies both conditions - they are
    HS-II and HS-III-A theorems, not new assumptions. *)
Lemma be_spec_h1v8 q :
  ws_colon q = false -> BoundaryOn SpecSends (be_spec q) /\ RestStable (be_spec q).
Proof.
  intros Hw. split; [exact (proj1 (be_spec_xreader q Hw))|exact (be_spec_rest_stable q)].
Qed.

(** ** HS72: read-ahead, concretely

    [cs_one] has read the whole connection and committed once; its pending
    input is a second complete request, read in full and not consumed.
    The observation is safe, and carries exactly one read message. *)
Definition cs_one : cst :=
  CS (length (xs ws0)) (length (xs ws0)) (length (xs ws0)) (length msg_cl)
     [length msg_cl] true.

Definition cs_full : cst :=
  CS (length (xs ws0)) (length (xs ws0)) (length (xs ws0)) (length (xs ws0))
     [length msg_cl; length (xs ws0)] true.

Lemma cs_one_reach : CReach ws0 (be_spec lenient_req) cs_one.
Proof.
  pose proof xs_ws0 as Exs.
  assert (LN : length (xs ws0) = length msg_cl + length msg_ch)
    by (rewrite Exs, length_app; reflexivity).
  destruct (be_spec_lenient_accepts msg_cl msg_ch msg_cl_sends) as (m1 & t1 & b1 & He1).
  assert (R1 : CReach ws0 (be_spec lenient_req) (CS (length (xs ws0)) 0 0 0 [] true)).
  { eapply RNext; [apply RInit; reflexivity|].
    exact (CS_write ws0 (be_spec lenient_req) (CS 0 0 0 0 [] true) (length (xs ws0))
             eq_refl ltac:(cbn [c_sent]; lia)). }
  assert (R2 : CReach ws0 (be_spec lenient_req)
                 (CS (length (xs ws0)) (length (xs ws0)) 0 0 [] true)).
  { eapply RNext; [exact R1|].
    exact (CS_deliver ws0 (be_spec lenient_req) (CS (length (xs ws0)) 0 0 0 [] true)
             (length (xs ws0)) eq_refl ltac:(cbn [c_deliv c_sent]; lia)). }
  assert (R3 : CReach ws0 (be_spec lenient_req)
                 (CS (length (xs ws0)) (length (xs ws0)) (length (xs ws0)) 0 [] true)).
  { eapply RNext; [exact R2|].
    exact (CS_read ws0 (be_spec lenient_req)
             (CS (length (xs ws0)) (length (xs ws0)) 0 0 [] true)
             (length (xs ws0)) eq_refl ltac:(cbn [c_read c_deliv]; lia)). }
  assert (Eb : cbuf ws0 (CS (length (xs ws0)) (length (xs ws0)) (length (xs ws0)) 0 [] true)
               = msg_cl ++ msg_ch)
    by (unfold cbuf; cbn [c_pos c_read]; rewrite firstn_all; exact Exs).
  eapply RNext; [exact R3|].
  assert (E : cs_one = CS (length (xs ws0)) (length (xs ws0)) (length (xs ws0))
                          (0 + (length (msg_cl ++ msg_ch) - length msg_ch))
                          ([] ++ [0 + (length (msg_cl ++ msg_ch) - length msg_ch)]) true).
  { unfold cs_one. rewrite length_app.
    replace (length msg_cl + length msg_ch - length msg_ch) with (length msg_cl) by lia.
    reflexivity. }
  rewrite E.
  assert (Ec : length (cbuf ws0 (CS (length (xs ws0)) (length (xs ws0)) (length (xs ws0)) 0 [] true))
               = length (msg_cl ++ msg_ch)) by (rewrite Eb; reflexivity).
  rewrite <- Ec.
  apply (CS_commit ws0 (be_spec lenient_req)
           (CS (length (xs ws0)) (length (xs ws0)) (length (xs ws0)) 0 [] true)
           m1 t1 b1 msg_ch); [reflexivity|].
  rewrite Eb. exact He1.
Qed.

Theorem c_ahead_safe :
  CReach ws0 (be_spec lenient_req) cs_one /\
  cbuf ws0 cs_one = msg_ch /\ SpecSends msg_ch /\
  HopSI (cpi ws0 cs_one) /\ length (hr (cpi ws0 cs_one)) = 1.
Proof.
  split; [exact cs_one_reach|].
  assert (Eb : cbuf ws0 cs_one = msg_ch).
  { unfold cbuf, cs_one. cbn [c_pos c_read].
    rewrite firstn_all, xs_ws0, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  split; [exact Eb|]. split; [exact msg_ch_sends|].
  destruct (be_spec_h1v8 lenient_req eq_refl) as (Hbd & Hrs).
  destruct (cpi_boundary ws0 (be_spec lenient_req) SpecSends spec_sends_frames
              spec_sends_nonempty ws0_sends Hbd Hrs cs_one cs_one_reach) as (Hsi & _).
  split; [exact Hsi|]. rewrite cpi_reads. reflexivity.
Qed.

Lemma cs_full_reach : CReach ws0 (be_spec lenient_req) cs_full.
Proof.
  pose proof xs_ws0 as Exs.
  assert (LN : length (xs ws0) = length msg_cl + length msg_ch)
    by (rewrite Exs, length_app; reflexivity).
  destruct (be_spec_lenient_accepts msg_ch [] msg_ch_sends) as (m2 & t2 & b2 & He2).
  rewrite app_nil_r in He2.
  assert (Eb : cbuf ws0 cs_one = msg_ch).
  { unfold cbuf, cs_one. cbn [c_pos c_read].
    rewrite firstn_all, xs_ws0, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  eapply RNext; [exact cs_one_reach|].
  assert (E : cs_full = CS (c_sent cs_one) (c_deliv cs_one) (c_read cs_one)
                (c_pos cs_one + (length (cbuf ws0 cs_one) - length (@nil byte)))
                (c_ends cs_one
                   ++ [c_pos cs_one + (length (cbuf ws0 cs_one) - length (@nil byte))])
                true).
  { rewrite Eb. unfold cs_full, cs_one.
    cbn [c_sent c_deliv c_read c_pos c_ends length app]. rewrite LN. reflexivity. }
  rewrite E.
  apply (CS_commit ws0 (be_spec lenient_req) cs_one m2 t2 b2 []); [reflexivity|].
  rewrite Eb. exact He2.
Qed.

Definition t_v8 : cexec :=
  CE 1 (fun _ => ws0) (fun _ => be_spec lenient_req) (fun _ => cs_full).

Theorem hs_h1v8_nonvacuous :
  H1v8 t_v8 /\ (forall k, k <= ce_n t_v8 -> length (hr (cobs t_v8 k)) = 2) /\
  ~ ChainSmuggling (cobs t_v8) (ce_n t_v8).
Proof.
  destruct (be_spec_h1v8 lenient_req eq_refl) as (Hbd & Hrs).
  assert (C : H1v8 t_v8).
  { intros k _. cbn [ce_ws ce_be ce_st t_v8].
    split; [exact ws0_sends|]. split; [exact Hbd|].
    split; [exact Hrs|exact cs_full_reach]. }
  split; [exact C|]. split.
  - intros k _. unfold cobs. cbn [ce_ws ce_st t_v8]. rewrite cpi_reads. reflexivity.
  - exact (hs_h1v8_no t_v8 C).
Qed.

(** ** HS77: after a stop, nothing is committed any more

    [CAbort] and [CClose] both close the connection, and from a closed
    state no step adds a read message.  This is why an execution that does
    not run to completion is still covered: it simply has fewer
    observations.  It is *not* a model of "send the response, then close"
    - there is no response event in this file (HS-O12). *)
Lemma c_closed_stuck ws be s e s' :
  c_open s = false -> CStep ws be s e s' -> c_ends s' = c_ends s /\ c_open s' = false.
Proof.
  intros Hc Hst.
  destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 m t b rest Ho He|s1 Ho|s1];
    try (rewrite Hc in Ho; discriminate).
  cbn [c_ends c_open]. split; reflexivity.
Qed.
