(** * HS91-HS100 (file HSRel): the protocol relation as the admission condition

    HS-IV-A froze a protocol execution domain whose recipients are the
    members of the formalised RFC recipient family, i.e. the parsing
    functions [ReqFwd.be_spec q] (HS-F38).  That leaves a gap the report
    recorded as HS-O16: the family is built from the parsing algorithm
    [Exec.spec], while the formal protocol itself is the *relation*
    [Spec.Req].  This file asks what the relation alone admits.

    - [RelOf], [RelRfc] (HS91, HS94): the receiver is admitted when every
      commit it makes is a parse the relation permits - for [RelRfc], a
      parse permitted by *some* profile with the whitespace-before-colon
      switch off, chosen per commit.  No framing obligation, no remainder
      stability, no determinism, no state: [RelRfc] is a relation, not a
      function, and nothing in the admission condition mentions a safety
      property (the round's constraint forbids [BoundaryOn],
      [RfcFramesOn] and [RestStable] as admission conditions; they appear
      below only as derived theorems).
    - [rel_of_iff], [rel_rfc_iff] (HS91, HS92, HS93): the relation and the
      algorithm agree.  Soundness ([Main.spec_accept], no premise) and
      completeness ([Main.spec_complete], no premise, with the same remainder)
      give a pointwise equivalence between "the relation permits this
      method and this boundary" and "the parsing function returns them".
      So HS-O16 is answered on the method and the boundary, which is more
      than the observation needs: the SD observation [HSCons.cpi] reads the
      writer's anchors and the cumulative commit ends, not the method
      (HS-F44).  The relation and the function differ only in field values
      up to SP runs ([SpRun.req_sim]) and in the close flag.
    - [rel_rfc_unique] (HS93): two accepts of the relation, from any two
      profiles, agree on the committed method and on the remainder
      ([Ambiguity.req_unique]).  This is a fact about the relation, proved
      without the parsing function.
    - [rel_rfc_boundary] (HS97): the framing obligation H1-v8 assumed is a
      *consequence* of the relation on compliant writes, not an admission
      condition.
    - [proto_in_rel], [rel_in_proto], [proto_exec_in_rel] (HS96, HS98):
      the relational domain contains the frozen domain of HS-IV-A, with
      the same observation, and every relational execution maps back into
      it.  The observation map is literally [HSCons.cpi]; nothing is
      reinterpreted.
    - [hs_rel_no] (HS99): the safety theorem on the relational domain,
      again with no additional safety assumption.  Read it as
      [R subset RelRfc -> Safe R], transferred along the inclusion of
      reachable states; it is *not* a proof that every admitted relation
      satisfies [HSLife.RestStable] on its own (HS-F45).  Remainder
      stability is used once, for the representative function
      [ReqFwd.be_spec lenient_req], as a tool inside the proof.
    - [proto_rel_functional] (HS-F43): an admitted relation cannot offer
      two methods or two boundaries on one buffer, so after admission it is
      a partial function on that data; the non-determinism the framework
      allows is about *whether* to commit and about which profile's
      permission a commit rests on.
    - [rel_exec_in_proto], [proto_rel_same_obs] (HS-F42): the two domains
      have the same observations, chain length included.
    - [rel_excludes_be_half], [rel_model_permits_violation] (HS95): the
      relational execution model does not presuppose the conclusion
      either; a receiver that cuts every five bytes fits the model, is not
      admitted, and reaches an unsafe observation.

    Still open (HS100): the relation [Spec.Req] is the *formalised*
    relation, so HS-O6 and HS-O13 stand; the close flag and the response
    direction are outside this model (HS-O3, HS-O12); [RelRfc] quantifies
    over profiles with the whitespace-before-colon switch off, which is an
    instance condition carried over from HS-IV-A. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore INVCore HSDomain HSMain HSSend HSSpec HSRecv HSExec HSLife HSConn HSCons HSProto.
Import ListNotations.

(** ** HS91: what a receiver may commit

    [rrel x m rest]: on pending input [x] the receiver may commit a request
    whose method is [m] and leave [rest] unconsumed.  Only the data the
    observation reads appears here. *)
Definition rrel := bytes -> bytes -> bytes -> Prop.

Definition RelOf (q : Profile) : rrel :=
  fun x m rest => exists r close, Req q x r rest close /\ m = req_method r.

(** The union over the profiles RFC 9112 5.1 allows a server to use: the
    receiver may take a different profile's permission at every commit. *)
Definition RelRfc : rrel :=
  fun x m rest => exists q, ws_colon q = false /\ RelOf q x m rest.

Definition rel_of_backend (be : backend) : rrel :=
  fun x m rest => exists t b, be x = Some (m, t, b, rest).

(** ** HS92, HS93: the relation and the parsing function agree

    [Main.spec_accept] has no premise and holds for every profile and every
    input; [Main.spec_complete] likewise, and it returns the *same*
    remainder.  Those two quantifications are what make the equivalence
    below unconditional. *)
Theorem rel_of_sound q x m rest :
  rel_of_backend (be_spec q) x m rest -> RelOf q x m rest.
Proof.
  intros (t & b & He). unfold be_spec in He.
  destruct (spec q x) as [r rest0 close|s|] eqn:E; try discriminate.
  assert (Em : m = req_method r) by congruence.
  assert (Er : rest = rest0) by congruence.
  exists r, close. rewrite Er.
  split; [exact (spec_accept q x r rest0 close E)|exact Em].
Qed.

Theorem rel_of_complete q x m rest :
  RelOf q x m rest -> rel_of_backend (be_spec q) x m rest.
Proof.
  intros (r & close & HR & ->).
  destruct (spec_complete q x r rest close HR) as (r' & c' & E & (Hm & _ & _ & _ & _ & _)).
  exists (req_target r'), (req_body r'). unfold be_spec. rewrite E, Hm. reflexivity.
Qed.

Corollary rel_of_iff q x m rest :
  RelOf q x m rest <-> rel_of_backend (be_spec q) x m rest.
Proof. split; [apply rel_of_complete|apply rel_of_sound]. Qed.

(** The union over ws_colon-free profiles is the greatest of them read
    through the parsing function ([Mono.Req_mono], [Spec.lenient_req]). *)
Theorem rel_rfc_iff x m rest :
  RelRfc x m rest <-> rel_of_backend (be_spec lenient_req) x m rest.
Proof.
  split.
  - intros (q & Hw & (r & close & HR & Em)).
    apply (Req_mono q lenient_req (profile_le_lenient_req q Hw)) in HR.
    apply rel_of_complete. exists r, close. split; [exact HR|exact Em].
  - intros H. exists lenient_req. split; [reflexivity|exact (rel_of_sound _ _ _ _ H)].
Qed.

(** ** HS93: the relation itself fixes the boundary

    Proved from [Ambiguity.req_unique], without the parsing function: two
    accepts, from any two profiles, agree on the method and the remainder.
    So widening the receiver from one profile's function to any
    RFC-permitted parse adds no framing behaviour. *)
Theorem rel_rfc_unique x m1 rest1 m2 rest2 :
  RelRfc x m1 rest1 -> RelRfc x m2 rest2 -> m1 = m2 /\ rest1 = rest2.
Proof.
  intros (q1 & _ & r1 & c1 & HR1 & ->) (q2 & _ & r2 & c2 & HR2 & ->).
  destruct (req_unique q1 q2 x r1 rest1 c1 r2 rest2 c2 HR1 HR2) as ((Hm & _) & ->).
  split; [exact Hm|reflexivity].
Qed.

(** HS-F43: hence an *admitted* receiver is a partial function on the data
    the admission condition speaks about.  The execution framework below
    describes receivers by a relation, and each accept may rest on a
    different profile's permission, but once the relation is inside
    [RelRfc] it cannot offer two different methods or two different
    boundaries on one buffer.  What it may still do is not commit at all. *)
Corollary proto_rel_functional (R : rrel) :
  (forall x m rest, R x m rest -> RelRfc x m rest) ->
  forall x m1 rest1 m2 rest2, R x m1 rest1 -> R x m2 rest2 -> m1 = m2 /\ rest1 = rest2.
Proof.
  intros HP x m1 rest1 m2 rest2 H1 H2.
  exact (rel_rfc_unique x m1 rest1 m2 rest2 (HP _ _ _ H1) (HP _ _ _ H2)).
Qed.

(** ** HS97: the framing obligations are consequences, not admissions *)
Theorem rel_rfc_boundary x y m rest : SpecSends x -> RelRfc (x ++ y) m rest -> rest = y.
Proof.
  intros Hs H. apply rel_rfc_iff in H. destruct H as (t & b & He).
  destruct (be_spec_h1v8 lenient_req eq_refl) as ((_ & Hb) & _).
  exact (Hb x y m t b rest Hs He).
Qed.

Theorem rel_rfc_empty m rest : ~ RelRfc [] m rest.
Proof.
  intros H. apply rel_rfc_iff in H. destruct H as (t & b & He).
  destruct (be_spec_h1v8 lenient_req eq_refl) as ((H0 & _) & _).
  rewrite H0 in He. discriminate.
Qed.

(** ** HS94: the relational execution semantics

    The same states and the same events as H1-v8 ([HSCons]): written,
    delivered, physically read, logically consumed.  Only the commit rule
    changes: it fires on any parse the receiver's relation permits, so the
    receiver is non-deterministic and the rule mentions no function. *)
Inductive RStep (ws : list bytes) (R : rrel) : cst -> CEv -> cst -> Prop :=
| RS_write s n :
    c_open s = true -> c_sent s + n <= length (xs ws) ->
    RStep ws R s (CWrite n)
      (CS (c_sent s + n) (c_deliv s) (c_read s) (c_pos s) (c_ends s) true)
| RS_deliver s n :
    c_open s = true -> c_deliv s + n <= c_sent s ->
    RStep ws R s (CDeliver n)
      (CS (c_sent s) (c_deliv s + n) (c_read s) (c_pos s) (c_ends s) true)
| RS_read s n :
    c_open s = true -> c_read s + n <= c_deliv s ->
    RStep ws R s (CRead n)
      (CS (c_sent s) (c_deliv s) (c_read s + n) (c_pos s) (c_ends s) true)
| RS_commit s m rest :
    c_open s = true -> R (cbuf ws s) m rest ->
    RStep ws R s (CCommit m)
      (CS (c_sent s) (c_deliv s) (c_read s)
          (c_pos s + (length (cbuf ws s) - length rest))
          (c_ends s ++ [c_pos s + (length (cbuf ws s) - length rest)]) true)
| RS_abort s :
    c_open s = true ->
    RStep ws R s CAbort
      (CS (c_sent s) (c_deliv s) (c_read s) (c_pos s) (c_ends s) false)
| RS_close s :
    RStep ws R s CClose
      (CS (c_sent s) (c_deliv s) (c_read s) (c_pos s) (c_ends s) false).

Definition RReach (ws : list bytes) (R : rrel) : cst -> Prop :=
  Reach cst CEv CInit (RStep ws R).

(** ** HS95: the model before any protocol condition

    The four positions are ordered for an arbitrary relation: this needs
    nothing from the protocol, so it is not where the conclusion comes
    from. *)
Lemma rel_ord ws R s : RReach ws R s -> COrd ws s.
Proof.
  apply (ind_invariant cst CEv CInit (RStep ws R)). split.
  - intros s' ->. unfold COrd. cbn. lia.
  - intros s0 e s' H Hst. unfold COrd in *.
    destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 m rest Ho HRc|s1 Ho|s1];
      cbn [c_sent c_deliv c_read c_pos] in *; try lia.
    assert (Lb : length (cbuf ws s1) <= c_read s1 - c_pos s1).
    { unfold cbuf. rewrite length_skipn, length_firstn. lia. }
    lia.
Qed.

(** A receiver admitted by a larger relation is admitted by any relation
    containing it: the commit rule uses the relation positively. *)
Lemma rstep_mono ws (R R' : rrel) :
  (forall x m rest, R x m rest -> R' x m rest) ->
  forall s e s', RStep ws R s e s' -> RStep ws R' s e s'.
Proof.
  intros Hle s e s' Hst.
  destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 m rest Ho HRc|s1 Ho|s1].
  - exact (RS_write ws R' s1 n Ho L).
  - exact (RS_deliver ws R' s1 n Ho L).
  - exact (RS_read ws R' s1 n Ho L).
  - exact (RS_commit ws R' s1 m rest Ho (Hle _ _ _ HRc)).
  - exact (RS_abort ws R' s1 Ho).
  - exact (RS_close ws R' s1).
Qed.

Lemma rreach_mono ws (R R' : rrel) :
  (forall x m rest, R x m rest -> R' x m rest) ->
  forall s, RReach ws R s -> RReach ws R' s.
Proof.
  intros Hle s HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - apply RInit, Hi.
  - eapply RNext; [exact IH|exact (rstep_mono ws R R' Hle _ _ _ Hst)].
Qed.

(** ** HS96: the relational domain and the frozen domain of HS-IV-A

    For a function-driven receiver the two reachability relations are the
    same relation on the same states, so the observation is preserved by
    construction. *)
Theorem rreach_of_creach ws be s : CReach ws be s -> RReach ws (rel_of_backend be) s.
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - apply RInit, Hi.
  - eapply RNext; [exact IH|].
    destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 m t b rest Ho He|s1 Ho|s1].
    + exact (RS_write ws _ s1 n Ho L).
    + exact (RS_deliver ws _ s1 n Ho L).
    + exact (RS_read ws _ s1 n Ho L).
    + exact (RS_commit ws (rel_of_backend be) s1 m rest Ho (ex_intro _ t (ex_intro _ b He))).
    + exact (RS_abort ws _ s1 Ho).
    + exact (RS_close ws _ s1).
Qed.

Theorem creach_of_rreach ws be s : RReach ws (rel_of_backend be) s -> CReach ws be s.
Proof.
  intros HR. induction HR as [s0 Hi|s0 e s' HR IH Hst].
  - apply RInit, Hi.
  - eapply RNext; [exact IH|].
    destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 m rest Ho HRc|s1 Ho|s1].
    + exact (CS_write ws be s1 n Ho L).
    + exact (CS_deliver ws be s1 n Ho L).
    + exact (CS_read ws be s1 n Ho L).
    + destruct HRc as (t & b & He). exact (CS_commit ws be s1 m t b rest Ho He).
    + exact (CS_abort ws be s1 Ho).
    + exact (CS_close ws be s1).
Qed.

Corollary rreach_creach_iff ws be s :
  RReach ws (rel_of_backend be) s <-> CReach ws be s.
Proof. split; [apply creach_of_rreach|apply rreach_of_creach]. Qed.

(** Every state the frozen domain reaches, the relational domain reaches. *)
Theorem proto_in_rel ws q s :
  ws_colon q = false -> CReach ws (be_spec q) s -> RReach ws RelRfc s.
Proof.
  intros Hw HR. apply (rreach_mono ws (rel_of_backend (be_spec q)) RelRfc).
  - intros x m rest H. exists q. split; [exact Hw|exact (rel_of_sound q x m rest H)].
  - exact (rreach_of_creach ws (be_spec q) s HR).
Qed.

(** And back: a relational execution is an execution of the frozen domain,
    read through the greatest ws_colon-free profile. *)
Theorem rel_in_proto ws s : RReach ws RelRfc s -> CReach ws (be_spec lenient_req) s.
Proof.
  intros HR. apply creach_of_rreach.
  apply (rreach_mono ws RelRfc (rel_of_backend (be_spec lenient_req))); [|exact HR].
  intros x m rest H. exact (proj1 (rel_rfc_iff x m rest) H).
Qed.

(** ** HS94, HS99: the relational execution domain and the answer on it *)
Record rexec := RE {
  re_n : nat;
  re_ws : nat -> list bytes;
  re_R : nat -> rrel;
  re_st : nat -> cst }.

(** The admission condition: every commit the receiver may make is a parse
    the formal protocol relation permits.  Nothing else. *)
Definition ProtoRel (R : rrel) : Prop :=
  forall x m rest, R x m rest -> RelRfc x m rest.

Definition RelExec (t : rexec) : Prop :=
  forall k, k <= re_n t ->
    Forall SpecSends (re_ws t k) /\ ProtoRel (re_R t k) /\
    RReach (re_ws t k) (re_R t k) (re_st t k).

Definition robs (t : rexec) : forall k, hop nat := fun k => cpi (re_ws t k) (re_st t k).

Theorem hs_rel_no : HSNo RelExec re_n robs.
Proof.
  apply hs_no_of_boundary. intros t C k Lk.
  destruct (C k Lk) as (Hws & HP & HR).
  apply (rreach_mono (re_ws t k) (re_R t k) RelRfc HP) in HR.
  apply rel_in_proto in HR.
  destruct (be_spec_h1v8 lenient_req eq_refl) as (Hbd & Hrs).
  exact (cpi_boundary (re_ws t k) (be_spec lenient_req) SpecSends spec_sends_frames
           spec_sends_nonempty Hws Hbd Hrs (re_st t k) HR).
Qed.

Corollary hs_rel_not_yes : ~ HSYes RelExec re_n robs.
Proof. apply hs_no_iff. exact hs_rel_no. Qed.

(** ** HS98: the frozen domain is inside the relational one, observation included *)
Definition rexec_of (t : cexec) : rexec :=
  RE (ce_n t) (ce_ws t) (fun k => rel_of_backend (ce_be t k)) (ce_st t).

Lemma robs_rexec_of t : forall k, robs (rexec_of t) k = cobs t k.
Proof. reflexivity. Qed.

Theorem proto_exec_in_rel t : ProtoExec t -> RelExec (rexec_of t).
Proof.
  intros C k Lk. destruct (C k Lk) as (Hws & (q & Hw & Eb) & HR).
  cbn [re_ws re_R re_st rexec_of]. split; [exact Hws|]. split.
  - intros x m rest H. exists q. split; [exact Hw|].
    apply rel_of_sound. rewrite <- Eb. exact H.
  - exact (rreach_of_creach (ce_ws t k) (ce_be t k) (ce_st t k) HR).
Qed.

(** HS-F42: and back at the level of whole executions, not only per hop.
    Reading every hop through [be_spec lenient_req] turns a relational
    execution into an execution of the frozen domain with the same length
    and the same observation at every hop. *)
Definition cexec_of_rel (t : rexec) : cexec :=
  CE (re_n t) (re_ws t) (fun _ => be_spec lenient_req) (re_st t).

Theorem rel_exec_in_proto t :
  RelExec t -> ProtoExec (cexec_of_rel t) /\ forall k, cobs (cexec_of_rel t) k = robs t k.
Proof.
  intros C. split.
  - intros k Lk. destruct (C k Lk) as (Hws & HP & HR).
    cbn [ce_ws ce_be ce_st cexec_of_rel]. split; [exact Hws|].
    split; [exact proto_recv_lenient|].
    apply rel_in_proto. exact (rreach_mono (re_ws t k) (re_R t k) RelRfc HP (re_st t k) HR).
  - reflexivity.
Qed.

(** The two domains therefore have the same set of observations: chain
    length and every hop's SD observation.  Enlarging the receiver from a
    fixed parsing function to any RFC-permitted parse, chosen per commit,
    adds no observable behaviour. *)
Theorem proto_rel_same_obs :
  (forall t, ProtoExec t ->
     exists t', RelExec t' /\ re_n t' = ce_n t /\ forall k, robs t' k = cobs t k) /\
  (forall t, RelExec t ->
     exists t', ProtoExec t' /\ ce_n t' = re_n t /\ forall k, cobs t' k = robs t k).
Proof.
  split.
  - intros t C. exists (rexec_of t).
    split; [exact (proto_exec_in_rel t C)|split; reflexivity].
  - intros t C. destruct (rel_exec_in_proto t C) as (CP & Eo).
    exists (cexec_of_rel t). split; [exact CP|split; [reflexivity|exact Eo]].
Qed.

(** A relational execution whose receiver is the whole RFC-permitted
    relation, not a function: two hops, two requests each. *)
Definition t_rel : rexec := RE 1 (fun _ => ws0) (fun _ => RelRfc) (fun _ => cs_full).

Theorem hs_rel_nonvacuous :
  RelExec t_rel /\ (forall k, k <= re_n t_rel -> length (hr (robs t_rel k)) = 2) /\
  ~ ChainSmuggling (robs t_rel) (re_n t_rel).
Proof.
  assert (C : RelExec t_rel).
  { intros k _. cbn [re_ws re_R re_st t_rel].
    split; [exact ws0_sends|]. split; [intros x m rest H; exact H|].
    apply (rreach_mono ws0 (rel_of_backend (be_spec lenient_req)) RelRfc).
    - intros x m rest H. exact (proj2 (rel_rfc_iff x m rest) H).
    - exact (rreach_of_creach ws0 (be_spec lenient_req) cs_full cs_full_reach). }
  split; [exact C|]. destruct hs_h1v8_nonvacuous as (_ & Hlen & Hns).
  split; [exact Hlen|exact Hns].
Qed.

(** ** HS95: the relational model does not presuppose the conclusion

    The five-byte cutter of HS-IV-A is a relation like any other, so it
    fits [RStep]; what rules it out is the admission condition, and the
    reason it fails is the framing consequence [rel_rfc_boundary]. *)
Theorem rel_excludes_be_half : ~ ProtoRel (rel_of_backend be_half).
Proof.
  intros HP.
  assert (He : be_half (msg_get ++ msg_get) = Some ([], [], [], skipn 5 (msg_get ++ msg_get)))
    by (unfold be_half; replace (5 <=? length (msg_get ++ msg_get)) with true
         by (symmetry; apply Nat.leb_le; vm_compute; lia); reflexivity).
  pose proof (HP (msg_get ++ msg_get) [] (skipn 5 (msg_get ++ msg_get))
                (ex_intro _ [] (ex_intro _ [] He))) as Hr.
  pose proof (rel_rfc_boundary msg_get msg_get [] _ msg_get_sends Hr) as Er.
  apply (f_equal (@length byte)) in Er. rewrite length_skipn, length_app in Er.
  revert Er. vm_compute. lia.
Qed.

Theorem rel_model_permits_violation :
  Forall SpecSends ws1 /\ RReach ws1 (rel_of_backend be_half) cs_half /\
  ~ ProtoRel (rel_of_backend be_half) /\ ~ HopSI (cpi ws1 cs_half).
Proof.
  split; [exact ws1_sends|].
  split; [exact (rreach_of_creach ws1 be_half cs_half cs_half_reach)|].
  split; [exact rel_excludes_be_half|].
  rewrite cpi_cs_half. exact (proj2 (proj2 xpi_can_violate)).
Qed.
