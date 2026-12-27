(** * HS499: what [FullRead] asks, and how much of it follows

    F217: [HSSafe4.FullRead] asks two things of every covered group —
    the same number of records on both sides, and equal content at each
    position — so it is a cross-end premise, not merely "the client has
    read to the end".  The review accepted it for now and asked whether
    it follows from what HS already has.

    The answer, in three parts.

    - The *count* half follows outright: [HSParse.resp_span_parsed]
      already gives [Forall2 HFDuplex.SentAs] between the group the
      server wrote and the records the client kept, so the two have the
      same length ([full_read_counts]).
    - The *content* half does not follow from [SentAs]: that relation
      allows the reader to hold a prefix of the content
      ([HFDuplex.SentAs] ends in [exists b, rsp_body r = rsp_body r' ++ b]),
      and HF has a run where the suffix is not empty — the 414 whose
      content is the text of a 200, read by a client that asked with
      HEAD ([sentas_not_bodies], from [HSIdle]'s desync witness).  So no
      proof can discharge the content half from [SentAs] alone.
    - What does discharge it is [Response.rsp_sim], HF's "the same message,
      not a prefix of it": [full_read_from_sim] turns the per-group
      [rsp_sim] into [FullRead], and [sim_counts] shows the count half
      comes with it.  [SimRead] names that premise.

    So F217's premise is reduced to one HF-level fact per group: the
    client's reading of the group's octets is [rsp_sim] to what the
    server wrote.  For a self-delimited response that is what HF's own
    client step does (a [Response.Resp] parse of the same octets, unique by
    [HFOctets.rsp_one_cut]); exposing it from the client's step relation
    is the remaining work, and it is why [FullRead] is still a premise
    of HS490 rather than a consequence. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  H1Joint SORead SOResp
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSStrong HSProjResp HSProjIg HSProjRead HSProjMeet HSProjJoin HSFixed HSHccFix HSProjReq HSProjWf HSProjNone HSProjConn HSProjSeq.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The premise that does discharge the content half *)

Definition SimRead (k : cconn) (s : sconn) (n : nat) : Prop :=
  forall i ws, i < n -> nth_error (s_said s) i = Some ws ->
    Forall2 rsp_sim ws (got_of i (c_got k)).

Lemma sim_bodies ws got : Forall2 rsp_sim ws got ->
  Forall2 (fun r r' => rsp_body r = rsp_body r') ws got.
Proof.
  induction 1 as [|r r' l l' S _ IH]; [exact (Forall2_nil _)|].
  destruct S as (_ & _ & _ & _ & Eb & _).
  exact (Forall2_cons _ _ Eb IH).
Qed.

Theorem full_read_from_sim k s n : SimRead k s n -> FullRead k s n.
Proof. intros H i ws Li N. exact (sim_bodies ws _ (H i ws Li N)). Qed.

Lemma sim_counts k s n i ws : SimRead k s n -> i < n -> nth_error (s_said s) i = Some ws ->
  length (got_of i (c_got k)) = length ws.
Proof. intros H Li N. exact (eq_sym (Forall2_length (H i ws Li N))). Qed.

(** ** The count half follows from what HS already has *)

Theorem full_read_counts c d k s i ws : Steady c d (k, s) -> HeadKnown k s -> reads k ->
  i < c_owner k -> i < s_done s -> nth_error (s_said s) i = Some ws ->
  length (got_of i (c_got k)) = length ws.
Proof.
  intros Sy Hk Rk L Ld N.
  destruct (resp_span_parsed c d k s i Sy Hk Rk L Ld)
    as (a & b & w & q & ws' & _ & _ & _ & _ & _ & Nw & Fa).
  rewrite N in Nw. injection Nw as <-.
  exact (eq_sym (Forall2_length Fa)).
Qed.

(** ** The content half does not follow from [SentAs] *)

Theorem sentas_not_bodies : SentAs r414body r414head /\ rsp_body r414body <> rsp_body r414head.
Proof.
  split; [exact desync_sentas|].
  cbn [rsp_body r414body r414head]. intros E.
  assert (P : 0 < length smug_t) by (vm_compute; lia).
  rewrite E in P. cbn [length] in P. lia.
Qed.
