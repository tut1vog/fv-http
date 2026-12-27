(** * HS-V-C, HS561-HS565 (file HSFinal): what the domain gives of the status range

    [HSResolve.finalok_of_run] carries a premise about every response of
    every group: [100 <= status] and [status <> 101].  HF's answer to
    HS-F235 ([theories/HSRange.v]) lets part of that be discharged and
    says plainly where the rest comes from.

    - [finalok_of_run_lt]: the premise narrows to the groups the theorem
      actually reads, [j < i].  This is [HSResolve.finalok_of_run]'s proof
      with the premise weakened; HF asked for the narrowing first,
      because [HSRange.no101_before] covers a group only while another
      answered request follows it.
    - [no101_group]: on a steady state, [status <> 101] holds for every
      group with [S j < s_done s].  So the 101 half is discharged for
      every earlier request but possibly the last one, where
      [S j = s_done s].  That case is not closed here.
    - [dom_both_no_range]: the other half is not the domain's to give.
      The HF line's run with final status 042 ([HSStatus.below]) is in
      [HSBoth.DomBoth], so [100 <= status] does not follow from it, and
      the premise stays explicit.  [HCCv1] is not changed.
    - [DomRange]: a domain of its own, [HSBoth.DomBoth] with the range
      written in, kept separate from the frozen definitions and
      registered separately.  [dom_range_status] is what it gives, and
      [finalok_of_run_range] is [FinalOK] on it, with the 101 premise
      still named. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop5 RResp5 HCCv1
  HSIdle HSClose HSFixed HSHccFix HSProjRead SORead HSBoth HSResolve HSRange HSStatus.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations.

(** ** The 101 half, where the server's own run covers it *)

Lemma no101_group c d k s j ws r :
  Steady c d (k, s) -> nth_error (vgroups s) j = Some ws -> S j < s_done s -> In r ws ->
  rsp_status r <> 101.
Proof.
  intros Sy N L J.
  destruct (conn_ends _ _ _ _ (steady_run _ _ _ Sy)) as (_ & R2 & _).
  rewrite (vgroups_below s j (said_done _ _ R2) ltac:(lia)) in N.
  exact (no101_before d s j ws r R2 N L J).
Qed.

(** ** The premise narrowed to the groups the theorem reads *)

Theorem finalok_of_run_lt c d l k s (cpre : list (nat * (nat * nat))) (i : nat) (sp : nat * nat)
                          (sts : list ((nat * nat) * nat)) :
  STRun c d l (k, s) -> Framings k s -> reads k -> i <= c_owner k ->
  ic_ev l = cpre ++ [(i, sp)] ->
  (forall j sp' st, j < i -> lastr (RHccI.recs_at cpre j) = Some sp' -> In (sp', st) sts ->
     exists ws r n, nth_error (vgroups s) j = Some ws /\ nth_error ws n = Some r /\
       S n = length (RHccI.recs_at (ic_ev l) j) /\ st = rsp_status r) ->
  (forall j ws r n, j < i -> nth_error (vgroups s) j = Some ws -> nth_error ws n = Some r ->
     100 <= rsp_status r /\ rsp_status r <> 101) ->
  FinalOK cpre i sts.
Proof.
  intros T F Rk Lo Ec Ht Hr j sp' st Lj El I.
  assert (Ej : RHccI.recs_at cpre j = RHccI.recs_at (ic_ev l) j).
  { rewrite Ec, recs_at_snoc.
    destruct (Nat.eqb i j) eqn:Eb; [apply Nat.eqb_eq in Eb; lia|].
    rewrite app_nil_r. reflexivity. }
  destruct (Ht j sp' st Lj El I) as (ws & r & n & Nw & Nr & Ln & Est).
  rewrite Ej in El.
  destruct (last_record_final c d l k s j sp' T F Rk ltac:(lia) El)
    as (ws0 & r0 & n0 & Nw0 & Nr0 & Ln0 & Hi).
  rewrite Nw in Nw0. injection Nw0 as <-.
  assert (En : n = n0) by lia. subst n0.
  rewrite Nr in Nr0. injection Nr0 as <-.
  destruct (Hr j ws r n Lj Nw Nr) as (L1 & N1).
  rewrite Est. exact (final_status (rsp_status r) L1 N1 Hi).
Qed.

(** ** The range is not the domain's to give *)

(** The HF line's run: a complete execution of [HSBoth.DomBoth] whose one
    response has status 042. *)
Theorem dom_both_no_range :
  exists c d b ss r, DomBoth c d b ss /\ In (0, r) (c_got (fst b)) /\ rsp_status r < 100.
Proof.
  exists cl2, origin_idle, (k4 T42 R42, s4 T42 R42), [s4 T42 R42; s3 T42 R42; s2; s1; sfresh], R42.
  split; [exact below|]. split; [left; reflexivity|cbn; lia].
Qed.

(** ** A domain of its own, with the range written in *)

Definition DomRange (c : ccfg) (d : scfg) (b : cconn * sconn) (ss : list sconn) : Prop :=
  DomBoth c d b ss /\
  forall j ws r n, nth_error (vgroups (snd b)) j = Some ws -> nth_error ws n = Some r ->
    100 <= rsp_status r /\ rsp_status r <= 599.

Theorem dom_range_both c d b ss : DomRange c d b ss -> DomBoth c d b ss.
Proof. intros [D _]. exact D. Qed.

Theorem dom_range_status c d b ss j ws r n : DomRange c d b ss ->
  nth_error (vgroups (snd b)) j = Some ws -> nth_error ws n = Some r -> 100 <= rsp_status r.
Proof. intros [_ H] Nw Nr. exact (proj1 (H j ws r n Nw Nr)). Qed.

(** [FinalOK] on that domain: the range comes from the domain,
    the 101 condition is still named. *)
Corollary finalok_of_run_range c d l k s (cpre : list (nat * (nat * nat))) (i : nat) (sp : nat * nat)
                               (sts : list ((nat * nat) * nat)) ss :
  DomRange c d (k, s) ss ->
  STRun c d l (k, s) -> Framings k s -> reads k -> i <= c_owner k ->
  ic_ev l = cpre ++ [(i, sp)] ->
  (forall j sp' st, j < i -> lastr (RHccI.recs_at cpre j) = Some sp' -> In (sp', st) sts ->
     exists ws r n, nth_error (vgroups s) j = Some ws /\ nth_error ws n = Some r /\
       S n = length (RHccI.recs_at (ic_ev l) j) /\ st = rsp_status r) ->
  (forall j ws r n, j < i -> nth_error (vgroups s) j = Some ws -> nth_error ws n = Some r ->
     rsp_status r <> 101) ->
  FinalOK cpre i sts.
Proof.
  intros D T F Rk Lo Ec Ht H101.
  apply (finalok_of_run_lt c d l k s cpre i sp sts T F Rk Lo Ec Ht).
  intros j ws r n Lj Nw Nr.
  split; [exact (dom_range_status c d (k, s) ss j ws r n D Nw Nr)|exact (H101 j ws r n Lj Nw Nr)].
Qed.
