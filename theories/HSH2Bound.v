(** * HS649: the observation's limit, stated as theorems (F299, F300, F301)

    Three things the review asked to close after HS648.

    F299.  [HSH2Line.frames_do_not_fix_origin] gave the two witnesses;
    [origin_not_from_conns] closes the step: there is no predicate at
    all - any proposition of the connection events, not only a
    computable one - that holds exactly of the reachable proxy
    executions whose handed-down response was made for the request it
    answers.  Both executions are reachable ([HFXH2PairEx.either_run]),
    in both the client reads that response whole
    ([HFXH2PairEx.either_there]), and their connection events are equal
    ([HFXH2PairEx.same_frames]).  The right words for this are "not
    determined by the connection observation": it is a shortage of
    information, not undecidability in the sense of computability.
    What it is about is the *proxy's* choice of an upstream response.
    Whether an origin server really computed a response from the
    request it answers is a different statement, about an endpoint's own
    processing, and HF-X has no witness either way: that one stays
    registered as a semantic gap, not as a negative result.

    F300.  HS646 said the two projections give the same verdict because
    their message halves agree.  That was wrong, and is withdrawn here:
    [XOneH2.ccq] and [XOneH2.ccr] read [XOneH2.reset], which only the
    projection with the control events can see.  [chrono_no_reset] says
    the message-only projection reports no reset ever;
    [gives_up_states] computes the difference on HF-X's [gives_up] -
    aborted against going, on the very stream that was reset; and
    [gives_up_obs_differ] shows the two observations are not equal.
    [no_reset_same_obs] is the equivalence that does hold: where no
    reset of those streams is recorded, the two observations are the
    same observation, so every verdict on them agrees.  So [obs_wire] is
    the projection the safety proofs use, and [obs_chrono] stays as the
    message-level interface of HS645's theorems.

    Also F300: [abort_is_recorded] was not a verdict.  [gives_up_open]
    says plainly that on that run neither observation is complete - with
    the server's own record the exchange on the reset stream is still
    going on its side - so a legal abort is *not* hereby shown to pass
    the full criterion.

    F301.  [HSH2Cond.Faithful]'s reset condition compares the server's
    own RST_STREAM with the client's own, so what it asks is that the
    two ends' sending of a reset agree - neither end sending satisfies
    it too (F304).  [sent_vs_heard] keeps the four notions apart,
    [reset_is_client_sent] says what the audit flag actually reads, and
    [gives_up_not_faithful] shows the condition does rule out HF-X's
    legal one-sided reset.  The field is renamed accordingly in
    [HSH2Cond].

    F303 (added after the review).  [gives_up_open] computes the
    booleans; [gives_up_not_complete] proves the proposition
    [~ Complete] for both observations, which the decision lemmas do not
    give, since [XOneDec.completeb_ok] only reads a computed [true].

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFH2AuditSession HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept HFXH2Into HFXH2Ends HFXH2Ex XOne XOneView XOneDec XOneH2 HSH2Origin HSH2Pair HSH2One HSH2Two HSH2Proj HSH2Both HSH2Stop HSH2Cond.
From FvHttp Require XH2 HFXProxy HFXH2Front HFXH2PairEx HFMultiEx HFXPairEx.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** F299: the proxy's choice is not determined by the connection events *)

(** The executions of HF-X's proxy pair, as a domain: reachable runs of
    that proxy. *)
Definition ProxyRun (t : list (HFXProxy.pev (HFXH2Front.h2_front HFXH2Ex.lim HFXH2Ex.top))) : Prop :=
  exists s, HFXProxy.PRun (F := (HFXH2Front.h2_front HFXH2Ex.lim HFXH2Ex.top)) HFXH2PairEx.turner HFXPairEx.cx
              HFMultiEx.origin2 HFXH2Front.hst0 t s.

Lemma story_runs n : n < 2 -> ProxyRun (HFXH2PairEx.story n).
Proof. intros L. exact (HFXH2PairEx.either_run n L). Qed.

(** No proposition of the connection events holds of exactly the runs
    whose handed-down response was made for the request it answers. *)
Theorem origin_not_from_conns :
  ~ exists D : _ -> Prop,
      forall t, ProxyRun t ->
        (D (HFXProxy.conns t) <->
         HFXH2Front.Right2 HFXH2Ex.lim HFXH2Ex.top t).
Proof.
  intros (D & H).
  assert (D0 : D (HFXProxy.conns (HFXH2PairEx.story 0))).
  { apply (H _ (story_runs 0 ltac:(lia))). exact HFXH2PairEx.stream_right. }
  rewrite HFXH2PairEx.same_frames in D0.
  exact (proj1 HFXH2PairEx.stream_wrong (proj1 (H _ (story_runs 1 ltac:(lia))) D0)).
Qed.

(** And the client is not short of the response in either: it reads it
    whole both times. *)
Theorem origin_hidden_from_a_served_client :
  HFXH2Front.DeliveredAs2 HFXH2Ex.lim HFXH2Ex.top (HFXH2PairEx.story 0) 1 0 HFXH2PairEx.ans /\
  HFXH2Front.DeliveredAs2 HFXH2Ex.lim HFXH2Ex.top (HFXH2PairEx.story 1) 1 0 HFXH2PairEx.ans /\
  HFXProxy.conns (HFXH2PairEx.story 0) = HFXProxy.conns (HFXH2PairEx.story 1).
Proof.
  split; [exact (HFXH2PairEx.either_there 0)|].
  split; [exact (HFXH2PairEx.either_there 1)|exact HFXH2PairEx.same_frames].
Qed.

(** ** F300: the two projections do not give the same verdict *)

(** The message-only projection never reports a reset. *)
Theorem chrono_no_reset t i : XOneH2.reset (obs_chrono t) i = false.
Proof.
  apply not_true_is_false. intros Hx. apply existsb_exists in Hx as (o & I & E).
  rewrite obs_chrono_from in I. apply in_flat_map in I as (e & _ & I).
  destruct e as [who n j x|who n j x k| |];
    try destruct who; try destruct x as [x| |g]; try destruct k;
    cbn in I; try contradiction; destruct I as [<-|[]]; discriminate E.
Qed.

(** On HF-X's [gives_up] the lifecycle states differ on the stream that
    was reset, and the two observations are not equal. *)
Theorem gives_up_states :
  XOneH2.ccr (obs_wire (told gives_up)) [1; 3] = [(1, Aborted); (3, Ended)] /\
  XOneH2.ccr (obs_chrono (told gives_up)) [1; 3] = [(1, Going); (3, Ended)] /\
  XOneH2.ssr (srv_of (told gives_up) [1; 3]) = [(1, Going); (3, Ended)].
Proof. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

Theorem gives_up_obs_differ :
  h2obs aid (obs_wire (told gives_up)) [1; 3] (srv_of (told gives_up) [1; 3]) <>
  h2obs aid (obs_chrono (told gives_up)) [1; 3] (srv_of (told gives_up) [1; 3]).
Proof. intros E. vm_compute in E. discriminate E. Qed.

(** Neither of them is complete there: with the server's own record the
    exchange on the reset stream is still going on its side.  So the
    legal abort is recorded ([HSH2Stop.abort_is_recorded]) and that is
    all - it does not pass the full criterion. *)
Theorem gives_up_open :
  wfb (h2obs aid (obs_wire (told gives_up)) [1; 3] (srv_of (told gives_up) [1; 3])) = true /\
  completeb1 (h2obs aid (obs_wire (told gives_up)) [1; 3] (srv_of (told gives_up) [1; 3])) = false /\
  completeb1 (h2obs aid (obs_chrono (told gives_up)) [1; 3] (srv_of (told gives_up) [1; 3])) = false.
Proof. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

(** What does hold: with no reset of those streams recorded, the two
    observations are the same observation, so every verdict agrees. *)
Theorem no_reset_same_obs att t ks sv :
  (forall i, In i ks -> XOneH2.reset (obs_wire t) i = false) ->
  h2obs att (obs_chrono t) ks sv = h2obs att (obs_wire t) ks sv.
Proof.
  intros N.
  assert (Eq : creq (obs_chrono t) ks = creq (obs_wire t) ks)
    by (unfold creq; apply flat_map_in; intros s _; rewrite wire_sreq; reflexivity).
  assert (Er : rw (obs_chrono t) ks = rw (obs_wire t) ks)
    by (unfold rw, rinsts; apply flat_map_in; intros s _; rewrite wire_srsp; reflexivity).
  assert (Ec : covers (obs_chrono t) ks = covers (obs_wire t) ks)
    by (unfold covers, astreams, obs_wire; rewrite !half_all, <- !obs_chrono_from; reflexivity).
  assert (Eq1 : ccq (obs_chrono t) ks = ccq (obs_wire t) ks).
  { unfold ccq. apply map_in. intros s S. rewrite wire_sreq, chrono_no_reset, (N s S). reflexivity. }
  assert (Er1 : ccr (obs_chrono t) ks = ccr (obs_wire t) ks).
  { unfold ccr. apply map_in. intros s S. rewrite wire_srsp, chrono_no_reset, (N s S). reflexivity. }
  unfold h2obs, creads. rewrite Eq, Er, Ec, Eq1, Er1. reflexivity.
Qed.

(** ** F301: which reset a condition is about *)

(** Four things that a reset can mean for one end and one stream. *)
Definition sent_rst (who : endpoint) (t : list wev) (i : nat) : bool := own_rst who t i.
Definition heard_rst (who : endpoint) (t : list wev) (i : nat) : bool :=
  existsb (fun u => (u_sid u =? i) && match u_item u with Rst => true | _ => false end)
          (read_units who t).

(** The audit's flag reads the first of them, for the client. *)
Theorem reset_is_client_sent t i :
  XOneH2.reset (obs_wire t) i = true <-> exists n, In (USay Client n i Rst) (units_of t).
Proof. apply reset_said. Qed.

(** They are not the same thing: on [gives_up] the client sent the
    reset on stream 1 and the server only heard it. *)
Theorem sent_vs_heard :
  sent_rst Client (told gives_up) 1 = true /\
  sent_rst Server (told gives_up) 1 = false /\
  heard_rst Server (told gives_up) 1 = true /\
  heard_rst Client (told gives_up) 1 = false.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.

(** So HS647's condition, which asks the two ends' own sending of a
    reset to agree, rules this run out.  What it compares is the sending
    on each side - neither end sending agrees as well - not whether the
    two ends agree that the stream is over (F304). *)
Theorem gives_up_not_faithful : ~ Faithful (told gives_up) [1; 3].
Proof.
  intros F. pose proof (f_both_reset _ _ F 1 (or_introl eq_refl)) as E.
  vm_compute in E. discriminate E.
Qed.

(** ** F303: not complete, as a proposition *)

(** [XOneDec.completeb_ok] only says that a computed [true] gives
    [Complete], so [gives_up_open]'s [completeb1 = false] is not yet
    [~ Complete].  Here is the proposition itself.  The reason is in
    [XOne.Finished]: an exchange the server has read must be over on
    both of the server's own records, and on that run the server's
    response record still says [Going]. *)
Lemma not_finished_going (o : @obs view1) :
  In 1 (wkeys (rqs o)) -> In 1 (rkeys (rqs o)) -> lookup (sr o) 1 = Some Going -> ~ Finished final1 o.
Proof.
  intros K R L (_ & _ & C3 & _).
  destruct (C3 1 K) as [(_ & _ & Cl)|(N & _)]; [|exact (N R)].
  destruct (Cl 1 (or_introl eq_refl)) as (s & L' & Cs).
  rewrite L in L'. injection L' as <-. discriminate Cs.
Qed.

Theorem gives_up_not_complete :
  ~ Complete vfull1 final1 (h2obs aid (obs_wire (told gives_up)) [1; 3] (srv_of (told gives_up) [1; 3])) /\
  ~ Complete vfull1 final1 (h2obs aid (obs_chrono (told gives_up)) [1; 3] (srv_of (told gives_up) [1; 3])).
Proof.
  split; intros (_ & F); revert F; apply not_finished_going.
  - vm_compute; tauto.
  - vm_compute; tauto.
  - vm_compute; reflexivity.
  - vm_compute; tauto.
  - vm_compute; tauto.
  - vm_compute; reflexivity.
Qed.
