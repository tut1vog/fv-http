(** * HS637 (first part): the response the client files is the one the
      server wrote, not merely one [SentAs] allows

    HS636 left the semantic half open on purpose (HS-F272):
    [HFDuplex.SentAs] gives the version, the status, the reason and the
    fields up to runs of spaces, but its content clause is
    [exists b, rsp_body r = rsp_body r' ++ b], and it says nothing about
    the trailers.  [HSFull.sentas_not_bodies] is the standing witness
    that the slack is real.

    The way out is not to strengthen [SentAs] but to avoid it: a step
    that reads at the front of a group the server wrote reads that
    group's first response up to runs of spaces
    ([HSPipe.group_first], itself [HFCut.classify_read]), and
    [Response.rsp_sim] does require equal content and similar trailers.
    This file joins that to a client step of a run, so the response the
    client files is pinned, content and trailers included.

    What is still open after this file: the run-level bridge that puts
    the group's text at the front of [c_in k] at the step that files the
    record.  [SORead.owner_start] places the texts of the groups the
    client has finished owning before [c_in k]; the group being read is
    not among them, so the remaining step needs the server's own layout
    (HS635) together with a delivery condition - the client has received
    at least the octets of that group.  Until that is done the statement
    here carries [c_in k = u ++ z] as a hypothesis.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFCut
  HFDuplexEx HFMultiEx SORead H1Joint
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSLayout HSProjReq HSProjResp HSPipe HSFull HSAfter HSXObs HSXViews HSXFirst HSXPipe HSXTile HSXMixed HSXJoin HSXPin.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** What [rsp_sim] gives that [SentAs] does not *)

Lemma sim_body r r' : rsp_sim r r' -> rsp_body r = rsp_body r'.
Proof. intros (_ & _ & _ & _ & E & _). exact E. Qed.

Lemma sim_trailers r r' : rsp_sim r r' -> fs_sim (rsp_trailers r) (rsp_trailers r').
Proof. intros (_ & _ & _ & _ & _ & E). exact E. Qed.

(** ** A step that reads at the front of a group *)

Theorem step_group_first c k k' q os ws u h z :
  KInv c k -> KStep c k k' -> c_got k' <> c_got k -> c_wait k = q :: os ->
  Wrote (req_method q) (offers_upgrade q) ws u false h -> c_in k = u ++ z ->
  exists r rs r', ws = r :: rs /\ c_got k' = c_got k ++ [(c_owner k, r')] /\ rsp_sim r r'.
Proof.
  intros KI H Dn Ew W Ein.
  destruct (kstep_got _ _ _ KI H)
    as [(Eg & _)|(r' & q1 & os1 & x' & ck & Rd & Ew1 & Cs & _ & _ & _ & Eg & _)];
    [exfalso; exact (Dn Eg)|].
  rewrite Ew in Ew1. injection Ew1 as <- <-.
  rewrite Ein in Cs.
  destruct (HSPipe.group_first _ _ _ _ _ _ _ _ _ _ W Cs) as (r & rs & Ews & S).
  exists r, rs, r'. split; [exact Ews|]. split; [exact Eg|exact S].
Qed.

(** The content and the trailers, which [SentAs] leaves open. *)
Corollary step_body_pinned c k k' q os ws u h z :
  KInv c k -> KStep c k k' -> c_got k' <> c_got k -> c_wait k = q :: os ->
  Wrote (req_method q) (offers_upgrade q) ws u false h -> c_in k = u ++ z ->
  exists r rs r', ws = r :: rs /\ c_got k' = c_got k ++ [(c_owner k, r')] /\
    rsp_body r = rsp_body r' /\ fs_sim (rsp_trailers r) (rsp_trailers r') /\
    rsp_status r = rsp_status r'.
Proof.
  intros KI H Dn Ew W Ein.
  destruct (step_group_first _ _ _ _ _ _ _ _ _ KI H Dn Ew W Ein) as (r & rs & r' & Ews & Eg & S).
  exists r, rs, r'. split; [exact Ews|]. split; [exact Eg|].
  split; [exact (sim_body _ _ S)|]. split; [exact (sim_trailers _ _ S)|].
  exact (proj1 (proj2 S)).
Qed.

(** ** The run-level bridge, under a stated delivery condition

    [SORead.owner_start] puts the texts of the groups the client has
    finished owning in front of [c_in k].  If the client has also
    received the octets of the group it is now reading, then those
    octets are what [c_in k] starts with - the uniqueness of the
    chain over the same groups and the same output
    ([SORead.begins_unique_gtexts]) is what makes "the texts before it"
    one and the same stretch.

    The hypothesis [Begins (v1 ++ u) (c_all k)] is the delivery
    condition: the client has received everything the server wrote
    through the group it is reading.  It is not derived here. *)

Theorem group_front c d k s u :
  Steady c d (k, s) -> Framings k s -> reads k ->
  (forall j r, In (j, r) (c_got k) -> j < c_owner k) ->
  (exists v1, GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) v1 /\
     Begins (v1 ++ u) (c_all k)) ->
  exists z, c_in k = u ++ z.
Proof.
  intros Sy F Rk Lt (v1 & G1 & B1).
  destruct (owner_start _ _ _ _ Sy F Rk Lt) as (v2 & G2 & Ea).
  assert (Bv1 : Begins v1 (c_all k)).
  { destruct B1 as (b & Eb). exists (u ++ b). rewrite Eb, app_assoc. reflexivity. }
  assert (Bv2 : Begins v2 (c_all k)) by (exists (c_in k); exact Ea).
  pose proof (begins_unique_gtexts _ _ _ _ _ G1 G2 Bv1 Bv2) as <-.
  destruct B1 as (b & Eb). exists b.
  rewrite Ea in Eb. rewrite <- app_assoc in Eb. exact (app_inv_head _ _ _ Eb).
Qed.

(** Joined with the step: on a run whose current group has been
    delivered, the response the client files has the content and the
    trailers of the one the server wrote. *)
Corollary run_step_pinned c d k s k' q os ws u h :
  Steady c d (k, s) -> Framings k s -> reads k ->
  (forall j r, In (j, r) (c_got k) -> j < c_owner k) ->
  (exists v1, GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) v1 /\
     Begins (v1 ++ u) (c_all k)) ->
  KInv c k -> KStep c k k' -> c_got k' <> c_got k -> c_wait k = q :: os ->
  Wrote (req_method q) (offers_upgrade q) ws u false h ->
  exists r rs r', ws = r :: rs /\ c_got k' = c_got k ++ [(c_owner k, r')] /\
    rsp_body r = rsp_body r' /\ fs_sim (rsp_trailers r) (rsp_trailers r') /\
    rsp_status r = rsp_status r'.
Proof.
  intros Sy F Rk Lt D KI H Dn Ew W.
  destruct (group_front _ _ _ _ _ Sy F Rk Lt D) as (z & Ein).
  exact (step_body_pinned _ _ _ _ _ _ _ _ _ KI H Dn Ew W Ein).
Qed.

(** ** Delivery as a count of octets

    The delivery condition above becomes a count: the client has
    received at least as many octets as the server wrote through the
    group it is reading.  Two prefixes of the same output are prefixes
    of one another in the order of their lengths ([begins_le]), so the
    count is enough. *)

Lemma begins_le x1 x2 y : Begins x1 y -> Begins x2 y -> length x1 <= length x2 -> Begins x1 x2.
Proof.
  intros (b1 & E1) (b2 & E2) L. subst y.
  revert x2 b2 L E2. induction x1 as [|a x1 IH]; intros x2 b2 L E2; [exists x2; reflexivity|].
  destruct x2 as [|a2 x2]; [cbn [length] in L; lia|].
  cbn [app] in E2. injection E2 as <- E2.
  destruct (IH x2 b2 ltac:(cbn [length] in L; lia) E2) as (t & Et).
  exists t. cbn [app]. rewrite Et. reflexivity.
Qed.

Theorem delivered_front c d k s u v1 :
  Steady c d (k, s) -> Framings k s -> reads k ->
  (forall j r, In (j, r) (c_got k) -> j < c_owner k) ->
  GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) v1 ->
  Begins (v1 ++ u) (s_out s) ->
  length v1 + length u <= length (c_all k) ->
  exists z, c_in k = u ++ z.
Proof.
  intros Sy F Rk Lt G1 Bs Ll.
  destruct (conn_ends _ _ _ _ (steady_run _ _ _ Sy)) as (_ & _ & _ & Bo).
  assert (B1 : Begins (v1 ++ u) (c_all k)).
  { apply (begins_le _ _ (s_out s) Bs Bo). rewrite length_app. exact Ll. }
  exact (group_front _ _ _ _ _ Sy F Rk Lt (ex_intro _ v1 (conj G1 B1))).
Qed.

(** HS-F272, closed on this domain: once the octets of the group have
    been delivered, the response the client files agrees with the one
    the server wrote in content and in trailers, not only in the parts
    [SentAs] fixes. *)
Theorem delivered_step_pinned c d k s k' q os ws u h v1 :
  Steady c d (k, s) -> Framings k s -> reads k ->
  (forall j r, In (j, r) (c_got k) -> j < c_owner k) ->
  GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) v1 ->
  Begins (v1 ++ u) (s_out s) ->
  length v1 + length u <= length (c_all k) ->
  KInv c k -> KStep c k k' -> c_got k' <> c_got k -> c_wait k = q :: os ->
  Wrote (req_method q) (offers_upgrade q) ws u false h ->
  exists r rs r', ws = r :: rs /\ c_got k' = c_got k ++ [(c_owner k, r')] /\
    rsp_body r = rsp_body r' /\ fs_sim (rsp_trailers r) (rsp_trailers r') /\
    rsp_status r = rsp_status r'.
Proof.
  intros Sy F Rk Lt G1 Bs Ll KI H Dn Ew W.
  destruct (delivered_front _ _ _ _ _ _ Sy F Rk Lt G1 Bs Ll) as (z & Ein).
  exact (step_body_pinned _ _ _ _ _ _ _ _ _ KI H Dn Ew W Ein).
Qed.
