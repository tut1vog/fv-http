(** * HS101-HS110 (file HSResp): the request/response lifecycle

    HS-IV-B settled the admission condition: a recipient is admitted when
    every commit it may make is a parse the formal protocol relation
    permits ([HSRel.ProtoRel]).  What that model still lacks is the
    *lifecycle*: it has no response event, so RFC 9112 9.3's obligation
    about reading the content or closing the connection could only be
    stated on the commit side (HS-F34), and RFC 9110 10.1.1's permission
    to answer before the content has been read could not be expressed at
    all.  This file adds responses.

    The one thing it deliberately does not do is presuppose the order: a
    final response may be sent *before* the request it answers has been
    committed (RFC 9110 10.1.1), and interim responses may precede it (RFC
    9110 15.2).  What the protocol does require, and what the steps carry,
    is that responses go out in the order the requests arrived (RFC 9112
    9.3.2) and that each request gets at most one final response.

    - [lst], [LStep], [LReach] (HS101): the H1-v8 state plus two pieces of
      response bookkeeping - [l_fin], how many requests have been answered
      with a final response, and [l_prov], the requests that received an
      interim response.  A response names the request it answers by its
      index on the connection; [l_fin] doubles as that index, which is
      exactly the ordering requirement.
    - [l_resp_ord], [l_resp_scope] (HS101, HS102, HS104): the invariants.
      Every response names a request that has been committed or is the one
      in progress; interim responses never run ahead of the final-response
      progress; [l_fin] never passes the number of committed requests by
      more than one.
    - [l_final_before_commit], [l_final_after_read] (HS102, HS104): a
      final response for a request that has not been committed is
      reachable, so the model does not presuppose response-after-commit.
      It is *not* RFC 9110 10.1.1's case: there is no head-parse event
      here, so "the method, the target and the complete head have been
      received" cannot be stated (HS-O17, HS-F47).
    - [l_close_available] (HS103): the close *action* is available in every
      state.  That is not 9.3's obligation to close (HS-O18, HS-F48).
    - [l_committed_consumed] (HS107), [l_consumed_before_next]: every
      committed request's bytes - head and content - were logically
      consumed in full.  HS-F46: this is a consequence of the boundary
      invariant and carries no response premise, so it is *not* the
      lifecycle statement HS-F34 said was missing; that one needs an event
      for the reuse decision itself (HS-O18, HS-IV-C2).
    - [lpi], [lpi_resp_blind] (HS105): the SD observation is the H1-v8 one
      composed with the projection that forgets the response fields.
      Responses do not enter [SDCore.ChainSmuggling]'s observation; the
      map is not reinterpreted.
    - [rreach_to_lreach], [lreach_to_rreach] (HS106), [life_rel_same_obs]
      (HS-F50): every HS-IV-B execution embeds, every lifecycle execution
      projects back, and the two domains have the same observation set,
      hop by hop - which is what "the response events do not change what SD
      1.0 sees" means precisely.
    - [l_boundary] (HS107), [hs_resp_nonvacuous] (HS108),
      [hs_resp_no] (HS109): the boundary invariant transfers, the domain is
      non-empty with responses actually sent, and the third binary
      conclusion holds with no additional safety condition.

    What the response events do *not* yet do (HS-F49): they do not change
    any request-direction state.  No step of the request side has a
    response premise, there is no event by which a response triggers a
    change in request processing, and there is no connection-reuse decision
    event of its own.  So what this file establishes is the conservativity
    of the response extension: adding the interim and final response events
    defined here, with their ordering constraints, keeps SD 1.0's request
    boundary safety with no additional safety assumption, under the
    unchanged request execution semantics of HS-IV-B.

    Open (HS110): the model does not require that the request a response
    answers has begun arriving (there is no head-parse event), so
    answering "the next request" is permitted even when no bytes of it are
    there (HS-O17); and RFC 9112 9.3's obligation itself - read the content
    or close - is not stated, only the availability of each branch
    (HS-O18).  Expect/100-continue semantics, early request termination,
    close/write races, CONNECT and upgrade are HS-IV-C2. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore INVCore HSDomain HSMain HSSend HSSpec HSRecv HSExec HSLife HSConn HSCons HSProto HSRel.
Import ListNotations.

(** ** HS101: the state, with responses *)
Record lst := LS {
  l_sent : nat; l_deliv : nat; l_read : nat; l_pos : nat;
  l_ends : list nat; l_open : bool;
  l_prov : list nat;   (** requests that received an interim response *)
  l_fin : nat }.       (** requests answered with a final response, in order *)

Inductive LEv := LWrite (n : nat) | LDeliver (n : nat) | LRead (n : nat)
  | LCommit (m : bytes) | LProv (i : nat) | LFinal (i : nat) | LAbort | LClose.

Definition c_of_l (s : lst) : cst :=
  CS (l_sent s) (l_deliv s) (l_read s) (l_pos s) (l_ends s) (l_open s).

Definition lbuf (ws : list bytes) (s : lst) : bytes := cbuf ws (c_of_l s).

(** The request a response answers is named by its index on the connection.
    [l_fin s] is both the count of answered requests and the index of the
    next one to answer, which is RFC 9112 9.3.2: responses go out in the
    order the requests came in.  The side condition
    [l_fin s <= length (l_ends s)] allows answering a request that has been
    committed, and also the one still being received - RFC 9110 10.1.1. *)
Inductive LStep (ws : list bytes) (R : rrel) : lst -> LEv -> lst -> Prop :=
| LS_write s n :
    l_open s = true -> l_sent s + n <= length (xs ws) ->
    LStep ws R s (LWrite n)
      (LS (l_sent s + n) (l_deliv s) (l_read s) (l_pos s) (l_ends s) true
          (l_prov s) (l_fin s))
| LS_deliver s n :
    l_open s = true -> l_deliv s + n <= l_sent s ->
    LStep ws R s (LDeliver n)
      (LS (l_sent s) (l_deliv s + n) (l_read s) (l_pos s) (l_ends s) true
          (l_prov s) (l_fin s))
| LS_read s n :
    l_open s = true -> l_read s + n <= l_deliv s ->
    LStep ws R s (LRead n)
      (LS (l_sent s) (l_deliv s) (l_read s + n) (l_pos s) (l_ends s) true
          (l_prov s) (l_fin s))
| LS_commit s m rest :
    l_open s = true -> R (lbuf ws s) m rest ->
    LStep ws R s (LCommit m)
      (LS (l_sent s) (l_deliv s) (l_read s)
          (l_pos s + (length (lbuf ws s) - length rest))
          (l_ends s ++ [l_pos s + (length (lbuf ws s) - length rest)]) true
          (l_prov s) (l_fin s))
| LS_prov s :
    l_open s = true -> l_fin s <= length (l_ends s) ->
    LStep ws R s (LProv (l_fin s))
      (LS (l_sent s) (l_deliv s) (l_read s) (l_pos s) (l_ends s) true
          (l_prov s ++ [l_fin s]) (l_fin s))
| LS_final s :
    l_open s = true -> l_fin s <= length (l_ends s) ->
    LStep ws R s (LFinal (l_fin s))
      (LS (l_sent s) (l_deliv s) (l_read s) (l_pos s) (l_ends s) true
          (l_prov s) (S (l_fin s)))
| LS_abort s :
    l_open s = true ->
    LStep ws R s LAbort
      (LS (l_sent s) (l_deliv s) (l_read s) (l_pos s) (l_ends s) false
          (l_prov s) (l_fin s))
| LS_close s :
    LStep ws R s LClose
      (LS (l_sent s) (l_deliv s) (l_read s) (l_pos s) (l_ends s) false
          (l_prov s) (l_fin s)).

Definition LInit (s : lst) : Prop := s = LS 0 0 0 0 [] true [] 0.
Definition LReach (ws : list bytes) (R : rrel) : lst -> Prop :=
  Reach lst LEv LInit (LStep ws R).

(** ** HS103: closing is available in every state

    HS-F48: this says the close *action* is available
    ([forall s, exists s', s -Close-> s']), which is RFC 9112 9.6.  It is
    *not* RFC 9112 9.3's obligation: "available to close" and "must close
    in this situation" are different propositions, and the second is not
    established here (HS-O18). *)
Lemma l_close_available ws R s :
  LStep ws R s LClose
    (LS (l_sent s) (l_deliv s) (l_read s) (l_pos s) (l_ends s) false
        (l_prov s) (l_fin s)).
Proof. exact (LS_close ws R s). Qed.

(** ** HS104: the response invariants *)
Definition LRespOrd (s : lst) : Prop :=
  l_fin s <= S (length (l_ends s)) /\
  Forall (fun i => i <= l_fin s /\ i <= length (l_ends s)) (l_prov s).

Lemma l_resp_ord ws R s : LReach ws R s -> LRespOrd s.
Proof.
  apply (ind_invariant lst LEv LInit (LStep ws R)). split.
  - intros s' ->. unfold LRespOrd. cbn. split; [lia|constructor].
  - intros s0 e s' (Hf & Hp) Hst. unfold LRespOrd in *.
    destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 m rest Ho HRc|s1 Ho L|s1 Ho L|s1 Ho|s1];
      cbn [l_sent l_deliv l_read l_pos l_ends l_open l_prov l_fin] in *;
      try (split; [exact Hf|exact Hp]).
    + (* commit: [l_ends] grows *)
      rewrite length_app. cbn [length].
      split; [lia|]. revert Hp. apply Forall_impl. intros i (H1 & H2). split; [lia|lia].
    + (* interim response *)
      split; [exact Hf|]. apply Forall_app. split; [exact Hp|].
      constructor; [split; [lia|exact L]|constructor].
    + (* final response *)
      split; [lia|]. revert Hp. apply Forall_impl. intros i (H1 & H2). split; [lia|exact H2].
Qed.

(** ** HS101, HS102: every response names a committed request or the one in
    progress, and interim responses never run ahead of the final-response
    progress *)
Corollary l_resp_scope ws R s : LReach ws R s ->
  (forall i, i < l_fin s -> i <= length (l_ends s)) /\
  (forall i, In i (l_prov s) -> i <= l_fin s /\ i <= length (l_ends s)).
Proof.
  intros HR. destruct (l_resp_ord ws R s HR) as (Hf & Hp). split.
  - intros i Li. lia.
  - intros i Hi. rewrite Forall_forall in Hp. exact (Hp i Hi).
Qed.

(** ** HS102, HS104: a final response may precede the commit

    HS-F47: read this for exactly what it says.  Nothing in the model
    forces a response to come after the request it answers has been
    committed - not even after a single byte has arrived, and not even when
    [ws] is empty.  So it establishes that *the model permits a final
    response before the commit*; it does **not** establish that an early
    response in RFC 9110 10.1.1's sense - where the method, the target and
    the complete head have been received - has a formal execution here.
    There is no head-parse event in this model (HS-O17), so that case
    cannot yet be stated. *)
Theorem l_final_before_commit ws R : LReach ws R (LS 0 0 0 0 [] true [] 1).
Proof.
  eapply RNext; [apply RInit; reflexivity|].
  exact (LS_final ws R (LS 0 0 0 0 [] true [] 0) eq_refl ltac:(cbn; lia)).
Qed.

(** Closer to 10.1.1, though still short of it: the whole stream has been
    written, delivered and physically read, nothing has been committed, and
    a final response goes out.  The bytes of the request *are* there; what
    is missing is the event that says its head has been parsed. *)
Theorem l_final_after_read ws R :
  LReach ws R (LS (length (xs ws)) (length (xs ws)) (length (xs ws)) 0 [] true [] 1).
Proof.
  assert (R1 : LReach ws R (LS (length (xs ws)) 0 0 0 [] true [] 0)).
  { eapply RNext; [apply RInit; reflexivity|].
    exact (LS_write ws R (LS 0 0 0 0 [] true [] 0) (length (xs ws)) eq_refl
             ltac:(cbn; lia)). }
  assert (R2 : LReach ws R
                 (LS (length (xs ws)) (length (xs ws)) 0 0 [] true [] 0)).
  { eapply RNext; [exact R1|].
    exact (LS_deliver ws R (LS (length (xs ws)) 0 0 0 [] true [] 0)
             (length (xs ws)) eq_refl ltac:(cbn; lia)). }
  assert (R3 : LReach ws R
                 (LS (length (xs ws)) (length (xs ws)) (length (xs ws)) 0 [] true [] 0)).
  { eapply RNext; [exact R2|].
    exact (LS_read ws R (LS (length (xs ws)) (length (xs ws)) 0 0 [] true [] 0)
             (length (xs ws)) eq_refl ltac:(cbn; lia)). }
  eapply RNext; [exact R3|].
  exact (LS_final ws R
           (LS (length (xs ws)) (length (xs ws)) (length (xs ws)) 0 [] true [] 0)
           eq_refl ltac:(cbn; lia)).
Qed.

(** ** HS106: the lifecycle model and the HS-IV-B model *)
Definition l_of_c (s : cst) : lst :=
  LS (c_sent s) (c_deliv s) (c_read s) (c_pos s) (c_ends s) (c_open s) [] 0.

Lemma lbuf_c ws s : lbuf ws (l_of_c s) = cbuf ws s.
Proof. reflexivity. Qed.

Theorem rreach_to_lreach ws R s : RReach ws R s -> LReach ws R (l_of_c s).
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - apply RInit. unfold LInit, l_of_c. rewrite Hi. reflexivity.
  - destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 m rest Ho HRc|s1 Ho|s1].
    + eapply RNext; [exact IH|]. exact (LS_write ws R (l_of_c s1) n Ho L).
    + eapply RNext; [exact IH|]. exact (LS_deliver ws R (l_of_c s1) n Ho L).
    + eapply RNext; [exact IH|]. exact (LS_read ws R (l_of_c s1) n Ho L).
    + eapply RNext; [exact IH|]. exact (LS_commit ws R (l_of_c s1) m rest Ho HRc).
    + eapply RNext; [exact IH|]. exact (LS_abort ws R (l_of_c s1) Ho).
    + eapply RNext; [exact IH|]. exact (LS_close ws R (l_of_c s1)).
Qed.

Theorem lreach_to_rreach ws R s : LReach ws R s -> RReach ws R (c_of_l s).
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - apply RInit. unfold CInit, c_of_l. rewrite Hi. reflexivity.
  - destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 m rest Ho HRc|s1 Ho L|s1 Ho L|s1 Ho|s1].
    + eapply RNext; [exact IH|]. exact (RS_write ws R (c_of_l s1) n Ho L).
    + eapply RNext; [exact IH|]. exact (RS_deliver ws R (c_of_l s1) n Ho L).
    + eapply RNext; [exact IH|]. exact (RS_read ws R (c_of_l s1) n Ho L).
    + eapply RNext; [exact IH|]. exact (RS_commit ws R (c_of_l s1) m rest Ho HRc).
    + (* interim response: the projected state does not move *)
      unfold c_of_l in *; cbn [l_sent l_deliv l_read l_pos l_ends l_open] in *.
      rewrite Ho in IH. exact IH.
    + (* final response: likewise *)
      unfold c_of_l in *; cbn [l_sent l_deliv l_read l_pos l_ends l_open] in *.
      rewrite Ho in IH. exact IH.
    + eapply RNext; [exact IH|]. exact (RS_abort ws R (c_of_l s1) Ho).
    + eapply RNext; [exact IH|]. exact (RS_close ws R (c_of_l s1)).
Qed.

(** ** HS105: the observation

    The SD observation of a lifecycle state is the H1-v8 observation of
    its projection: responses are not part of it. *)
Definition lpi (ws : list bytes) (s : lst) : hop nat := cpi ws (c_of_l s).

Lemma lpi_resp_blind ws s s' : c_of_l s = c_of_l s' -> lpi ws s = lpi ws s'.
Proof. intros E. unfold lpi. rewrite E. reflexivity. Qed.

(** ** HS107: the boundary invariant transfers *)
Theorem l_boundary ws R s :
  (forall x m rest, R x m rest -> RelRfc x m rest) -> Forall SpecSends ws ->
  LReach ws R s ->
    l_ends s = firstn (length (l_ends s)) (xc ws) /\
    l_pos s = xlen (length (l_ends s)) ws /\
    length (l_ends s) <= length ws.
Proof.
  intros HP Hws HR.
  destruct (be_spec_h1v8 lenient_req eq_refl) as (Hbd & Hrs).
  assert (HC : CReach ws (be_spec lenient_req) (c_of_l s)).
  { apply rel_in_proto.
    exact (rreach_mono ws R RelRfc HP (c_of_l s) (lreach_to_rreach ws R s HR)). }
  destruct (c_boundary ws (be_spec lenient_req) SpecSends spec_sends_frames
              spec_sends_nonempty Hws Hbd Hrs (c_of_l s) HC) as (Ee & Ep & Lk).
  cbn [c_ends c_pos c_of_l] in Ee, Ep, Lk. auto.
Qed.

(** ** HS103, HS107: connection reuse after a final response

    [xlen] grows with the number of requests. *)
Lemma xs_firstn_le k (l : list bytes) : length (xs (firstn k l)) <= length (xs l).
Proof.
  rewrite <- (firstn_skipn k l) at 2.
  unfold xs. rewrite flat_map_app, length_app. lia.
Qed.

Lemma xlen_mono k k' ws : k <= k' -> xlen k ws <= xlen k' ws.
Proof.
  intros Le. unfold xlen.
  replace (firstn k ws) with (firstn k (firstn k' ws))
    by (rewrite firstn_firstn, Nat.min_l by exact Le; reflexivity).
  apply xs_firstn_le.
Qed.

(** HS-F46: what is actually proved here is about *commits*, not about
    responses.  Every committed request has been logically consumed in
    full - head and content.  The response bookkeeping plays no part in the
    proof, and the statement carries no response premise. *)
Theorem l_committed_consumed ws R s :
  (forall x m rest, R x m rest -> RelRfc x m rest) -> Forall SpecSends ws ->
  LReach ws R s ->
  forall i, S i <= length (l_ends s) -> xlen (S i) ws <= l_pos s.
Proof.
  intros HP Hws HR i Li.
  destruct (l_boundary ws R s HP Hws HR) as (_ & Ep & _).
  rewrite Ep. exact (xlen_mono (S i) (length (l_ends s)) ws Li).
Qed.

(** The connection-reuse reading of it, with the index condition that
    actually says "a later request was committed as well": request [i] has
    been answered and request [i+1] is committed, so the connection was
    reused.  Note that this still follows from the boundary invariant
    alone; the premise [i < l_fin s] is not used, which is exactly why RFC
    9112 9.3's obligation is *not* established by it (HS-O18, HS-IV-C2). *)
Corollary l_consumed_before_next ws R s :
  (forall x m rest, R x m rest -> RelRfc x m rest) -> Forall SpecSends ws ->
  LReach ws R s ->
  forall i, i < l_fin s -> S (S i) <= length (l_ends s) -> xlen (S i) ws <= l_pos s.
Proof.
  intros HP Hws HR i _ Li.
  exact (l_committed_consumed ws R s HP Hws HR i ltac:(lia)).
Qed.

(** ** HS109: the lifecycle domain and the third binary conclusion *)
Record lexec := LE {
  le_n : nat;
  le_ws : nat -> list bytes;
  le_R : nat -> rrel;
  le_st : nat -> lst }.

Definition LifeExec (t : lexec) : Prop :=
  forall k, k <= le_n t ->
    Forall SpecSends (le_ws t k) /\ ProtoRel (le_R t k) /\
    LReach (le_ws t k) (le_R t k) (le_st t k).

Definition lobs (t : lexec) : forall k, hop nat := fun k => lpi (le_ws t k) (le_st t k).

Theorem hs_resp_no : HSNo LifeExec le_n lobs.
Proof.
  apply hs_no_of_boundary. intros t C k Lk.
  destruct (C k Lk) as (Hws & HP & HR).
  destruct (be_spec_h1v8 lenient_req eq_refl) as (Hbd & Hrs).
  assert (HC : CReach (le_ws t k) (be_spec lenient_req) (c_of_l (le_st t k))).
  { apply rel_in_proto.
    exact (rreach_mono (le_ws t k) (le_R t k) RelRfc HP (c_of_l (le_st t k))
             (lreach_to_rreach (le_ws t k) (le_R t k) (le_st t k) HR)). }
  exact (cpi_boundary (le_ws t k) (be_spec lenient_req) SpecSends spec_sends_frames
           spec_sends_nonempty Hws Hbd Hrs (c_of_l (le_st t k)) HC).
Qed.

Corollary hs_resp_not_yes : ~ HSYes LifeExec le_n lobs.
Proof. apply hs_no_iff. exact hs_resp_no. Qed.

(** ** HS108: non-vacuity, with responses actually sent

    Two hops; on each, both requests are committed, request 0 gets an
    interim response and both get a final one. *)
Definition ls_full : lst :=
  LS (length (xs ws0)) (length (xs ws0)) (length (xs ws0)) (length (xs ws0))
     [length msg_cl; length (xs ws0)] true [0] 2.

Lemma ls_full_reach : LReach ws0 RelRfc ls_full.
Proof.
  assert (R0 : LReach ws0 RelRfc (l_of_c cs_full)).
  { apply rreach_to_lreach.
    apply (rreach_mono ws0 (rel_of_backend (be_spec lenient_req)) RelRfc).
    - intros x m rest H. exact (proj2 (rel_rfc_iff x m rest) H).
    - exact (rreach_of_creach ws0 (be_spec lenient_req) cs_full cs_full_reach). }
  assert (R1 : LReach ws0 RelRfc
                 (LS (length (xs ws0)) (length (xs ws0)) (length (xs ws0))
                     (length (xs ws0)) [length msg_cl; length (xs ws0)] true [0] 0)).
  { eapply RNext; [exact R0|].
    exact (LS_prov ws0 RelRfc (l_of_c cs_full) eq_refl ltac:(cbn; lia)). }
  assert (R2 : LReach ws0 RelRfc
                 (LS (length (xs ws0)) (length (xs ws0)) (length (xs ws0))
                     (length (xs ws0)) [length msg_cl; length (xs ws0)] true [0] 1)).
  { eapply RNext; [exact R1|].
    exact (LS_final ws0 RelRfc
             (LS (length (xs ws0)) (length (xs ws0)) (length (xs ws0))
                 (length (xs ws0)) [length msg_cl; length (xs ws0)] true [0] 0)
             eq_refl ltac:(cbn; lia)). }
  eapply RNext; [exact R2|].
  exact (LS_final ws0 RelRfc
           (LS (length (xs ws0)) (length (xs ws0)) (length (xs ws0))
               (length (xs ws0)) [length msg_cl; length (xs ws0)] true [0] 1)
           eq_refl ltac:(cbn; lia)).
Qed.

Definition t_life : lexec := LE 1 (fun _ => ws0) (fun _ => RelRfc) (fun _ => ls_full).

Theorem hs_resp_nonvacuous :
  LifeExec t_life /\ (forall k, k <= le_n t_life -> length (hr (lobs t_life k)) = 2) /\
  ~ ChainSmuggling (lobs t_life) (le_n t_life) /\
  l_fin ls_full = 2 /\ l_prov ls_full = [0].
Proof.
  assert (C : LifeExec t_life).
  { intros k _. cbn [le_ws le_R le_st t_life].
    split; [exact ws0_sends|]. split; [intros x m rest H; exact H|exact ls_full_reach]. }
  split; [exact C|]. destruct hs_h1v8_nonvacuous as (_ & Hlen & Hns).
  split; [exact Hlen|]. split; [exact Hns|]. split; reflexivity.
Qed.

(** ** HS-F50: the two execution domains observe the same hops

    HS-F42 gave this for HS-IV-B at the level of the observation sets of
    [ProtoExec] and [RelExec].  The same holds one level up, between
    [RelExec] and [LifeExec], and it is what "the response events do not
    change what SD 1.0 sees" means precisely: every lifecycle execution has
    a relation execution with the same hop count and the same observation
    at every hop, and conversely. *)
Definition rexec_of_life (t : lexec) : rexec :=
  RE (le_n t) (le_ws t) (le_R t) (fun k => c_of_l (le_st t k)).

Definition lexec_of_rel (t : rexec) : lexec :=
  LE (re_n t) (re_ws t) (re_R t) (fun k => l_of_c (re_st t k)).

Theorem life_in_rel t :
  LifeExec t ->
  RelExec (rexec_of_life t) /\ re_n (rexec_of_life t) = le_n t /\
  (forall k, robs (rexec_of_life t) k = lobs t k).
Proof.
  intros C. split; [|split; [reflexivity|intros k; reflexivity]].
  intros k Lk. destruct (C k Lk) as (Hws & HP & HR).
  cbn [re_ws re_R re_st rexec_of_life].
  split; [exact Hws|]. split; [exact HP|].
  exact (lreach_to_rreach (le_ws t k) (le_R t k) (le_st t k) HR).
Qed.

Theorem rel_in_life t :
  RelExec t ->
  LifeExec (lexec_of_rel t) /\ le_n (lexec_of_rel t) = re_n t /\
  (forall k, lobs (lexec_of_rel t) k = robs t k).
Proof.
  intros C. split; [|split; [reflexivity|intros k; reflexivity]].
  intros k Lk. destruct (C k Lk) as (Hws & HP & HR).
  cbn [le_ws le_R le_st lexec_of_rel].
  split; [exact Hws|]. split; [exact HP|].
  exact (rreach_to_lreach (re_ws t k) (re_R t k) (re_st t k) HR).
Qed.

(** The observation sets are therefore equal, in both directions. *)
Theorem life_rel_same_obs :
  (forall t, LifeExec t ->
     exists t', RelExec t' /\ re_n t' = le_n t /\ forall k, robs t' k = lobs t k) /\
  (forall t, RelExec t ->
     exists t', LifeExec t' /\ le_n t' = re_n t /\ forall k, lobs t' k = robs t k).
Proof.
  split; intros t C.
  - exists (rexec_of_life t). exact (life_in_rel t C).
  - exists (lexec_of_rel t). exact (rel_in_life t C).
Qed.
