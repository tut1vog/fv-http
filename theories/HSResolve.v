(** * HS536 to HS540: the 408 exception's own condition, from a run

    [HSDomRun.dom_both_after] and [HSDomRun.dom_both_idle] discharge
    [RResolve.Resolves0] on two particular runs.  This file does it for
    any run of the shape the exception is about -- a connection whose
    last response is the connection's own, filed by the client under the
    request after the ones the server read -- and so settles the first of
    the five obligations of [HSPrefix.tail_safe], up to premises this
    file states and does not hide.

    [resolves_of_run] is the theorem.  What it needs of the run, beyond
    the shape, is [HFMulti.Framings] and [SORead.STRun]:

    - [HFMulti.Framings], because the only route from a run to the
      agreement the exception asks for between the client's archive and
      the server's groups ([HSProjSeq.gs_build], [HFMulti.received_recorded])
      goes through it.  [dom_both_framings_no] records that
      [HSBoth.DomBoth] does not give it: F223's witness is in that domain
      too.  So this obligation is now reduced, not discharged, and what
      it is reduced to is response attribution.
    - [SORead.STRun], which is [HFMulti.Steady] with the run's own
      labels.  [HSBoth.DomBoth] does not give that either: a joint path
      does not stop the server from writing a group for a request the
      client has not sent.

    Nothing here weakens [RResolve.Resolves0] and nothing here changes
    the candidate.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSShould HSBoth HSAfter HSPrefix HSDomRun.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** Two facts about the archive's last record *)

Lemma recs_at_snoc (c : list (nat * span)) (j i : nat) (sp : span) :
  RHccI.recs_at (c ++ [(j, sp)]) i
  = RHccI.recs_at c i ++ (if Nat.eqb j i then [sp] else []).
Proof.
  unfold RHccI.recs_at. rewrite filter_app, map_app. cbn [filter map fst snd].
  destruct (Nat.eqb j i); reflexivity.
Qed.

Lemma inst_at_none (g : list (span * option nat)) (sp : span) (j : nat) :
  RHccI.inst_at (g ++ [(sp, None)]) j = RHccI.inst_at g j.
Proof.
  unfold RHccI.inst_at. rewrite filter_app. cbn [filter snd].
  rewrite app_nil_r. reflexivity.
Qed.

(** ** HS536: the prefix of the server's table matches the archive

    [HSProjSeq.tables_of_run] asks that every record the client filed be
    under one of the first [n] requests, which is exactly what a
    connection-level response breaks.  Below [n] nothing of the kind is
    needed. *)

Theorem prefix_tables c d l k s n : STRun c d l (k, s) -> Framings k s -> reads k ->
  n <= c_owner k -> n <= s_done s ->
  exists gs, length gs = n /\
    (forall j, j < n -> RHccI.recs_at (ic_ev l) j = RHccI.inst_at (ig_of gs 0) j).
Proof.
  intros T F Rk Lo Ld.
  destruct (gs_build c d l k s T F Rk n Lo Ld) as (gs & Lg & _ & Hd & _ & _).
  exists gs. split; [exact Lg|]. intros j Lj.
  destruct (nth_error gs j) as [(a, us)|] eqn:N.
  - rewrite (Hd j a us N), <- (inst_at_ig_of gs 0 j a us N). reflexivity.
  - apply nth_error_None in N. lia.
Qed.

(** ** HS537: a request the client has finished has a record *)

Theorem prefix_nonempty c d l k s j : STRun c d l (k, s) -> Framings k s ->
  j < c_owner k -> RHccI.recs_at (ic_ev l) j <> [].
Proof.
  intros T F Lj.
  destruct (received_recorded c d k s j (strun_steady _ _ _ _ T) F Lj) as (r & I).
  intros E.
  assert (Ig : In r (got_of j (c_got k))).
  { unfold got_of. apply in_map_iff. exists (j, r). split; [reflexivity|].
    apply filter_In. split; [exact I|cbn [fst]; apply Nat.eqb_refl]. }
  pose proof (ic_ev_count c d l k s j T) as Lc. rewrite E in Lc. cbn [length] in Lc.
  destruct (got_of j (c_got k)) as [|x xs]; [destruct Ig|cbn [length] in Lc; lia].
Qed.

(** ** HS538 to HS540: the exception's condition, from the run

    The shape: the server read [i] requests, the client sent more than
    that, and the record the client filed under request [i] -- the
    connection's own response -- is the last one in its archive and the
    only one there.  [gtab] is the server's own table for the [i] groups
    it did answer; the observation's table is that one with the
    connection-level entry after it, tagged [None] because it answers no
    request. *)

Theorem resolves_of_run (cx : HFTargetUri.inbound) (g : request -> nat)
                        c d l k s (cpre : list (nat * span)) (i : nat) (sp : span) :
  STRun c d l (k, s) -> Framings k s -> reads k ->
  i = length (ir_of k s) -> i <= c_owner k -> i <= s_done s -> i < length (iw_of k) ->
  length (got_of i (c_got k)) = 1 ->
  ic_ev l = cpre ++ [(i, sp)] ->
  exists gtab,
    (forall j, j < i -> RHccI.inst_at gtab j <> [] /\ RHccI.recs_at cpre j = RHccI.inst_at gtab j) /\
    (forall o : @RHccI.iobs qview,
       RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)) ->
       RHccI.ir o = map (vrow (qvf cx g)) (ir_of k s) ->
       RHccI.ip o = None ->
       RHccI.ic o = cpre ++ [(i, sp)] ->
       RHccI.ig o = gtab ++ [(sp, None)] ->
       Resolves0 o true cpre i sp).
Proof.
  intros T F Rk Ei Lo Ld Lw Lg1 Ec.
  destruct (prefix_tables c d l k s i T F Rk Lo Ld) as (gs & _ & Hm).
  (* the record filed under [i] is the only one there *)
  assert (Hi : RHccI.recs_at cpre i = []).
  { pose proof (ic_ev_count c d l k s i T) as Lc.
    rewrite Ec, recs_at_snoc, Nat.eqb_refl, length_app, Lg1 in Lc.
    cbn [length] in Lc.
    destruct (RHccI.recs_at cpre i) as [|x xs]; [reflexivity|cbn [length] in Lc; lia]. }
  (* below [i] the archive and the server's table agree, and neither is empty *)
  assert (Hp : forall j, j < i ->
            RHccI.inst_at (ig_of gs 0) j <> [] /\
            RHccI.recs_at cpre j = RHccI.inst_at (ig_of gs 0) j).
  { intros j Lj.
    assert (Ej : RHccI.recs_at cpre j = RHccI.recs_at (ic_ev l) j).
    { rewrite Ec, recs_at_snoc.
      destruct (Nat.eqb i j) eqn:Eb; [apply Nat.eqb_eq in Eb; lia|].
      rewrite app_nil_r. reflexivity. }
    rewrite Ej, (Hm j Lj). split; [|reflexivity].
    rewrite <- (Hm j Lj).
    exact (prefix_nonempty c d l k s j T F ltac:(lia)). }
  exists (ig_of gs 0). split; [exact Hp|].
  intros o Ew Er Ep Eco Ego.
  split; [reflexivity|].
  split; [exists (ig_of gs 0); exact Ego|].
  split; [exact Eco|].
  split; [rewrite Er, length_map; exact Ei|].
  split; [exact Ep|].
  split; [intros w E; rewrite Ew in E; injection E as <-; rewrite length_map; exact Lw|].
  split; [exact Hi|].
  intros j Lj. rewrite Ego, inst_at_none. exact (Hp j Lj).
Qed.

(** ** HS541: the connection's own group is one 408, by HF's own rule

    [HFServerConn.Replied] leaves no choice for an [HFServerConn.Idled]
    entry: exactly one response, and its status is 408.  So the status
    side of the exception needs nothing of the client. *)

Theorem idled_is_408 c d k s i m : JRun c d jfresh (k, s) -> HFMulti.Written s i -> i < s_done s ->
  nth_error (s_log s) i = Some (Idled m) ->
  exists r, nth_error (s_said s) i = Some [r] /\ rsp_status r = 408.
Proof.
  intros R W Li N.
  destruct (conn_ends c d k s R) as (_ & Rs & _).
  destruct (written_out d s i Rs W Li) as (v0 & w & t & a & ws & h & _ & _ & Na & Nw & Rp).
  rewrite N in Na. injection Na as <-.
  destruct Rp as (r & dd & Ews & Est & _). exists r.
  rewrite Nw, Ews. split; [reflexivity|exact Est].
Qed.

(** [RResolve.StatOK] follows as soon as the status the table carries for
    that interval is the status of a response of that group. *)
Theorem statok_from_server c d k s i m (sp : span) (sts : list (span * nat)) :
  JRun c d jfresh (k, s) -> HFMulti.Written s i -> i < s_done s ->
  nth_error (s_log s) i = Some (Idled m) ->
  (forall st, In (sp, st) sts ->
     exists ws r, nth_error (s_said s) i = Some ws /\ In r ws /\ st = rsp_status r) ->
  StatOK sts sp.
Proof.
  intros R W Li N Ht st I.
  destruct (idled_is_408 c d k s i m R W Li N) as (r0 & N0 & E0).
  destruct (Ht st I) as (ws & r & Nw & Ir & Est).
  rewrite N0 in Nw. injection Nw as <-. cbn [In] in Ir.
  destruct Ir as [<-|[]]. rewrite Est. exact E0.
Qed.

(** ** HS542: the last record of a group carries that group's final
       response

    [RResolve.FinalOK] asks about the last record under each earlier
    request.  [SOResp.last_read_final] already says which response that
    record comes from, and that it is not interim; this states it in the
    form [RResolve.lastr] uses. *)

Lemma lastr_nth (l : list span) (x : span) : lastr l = Some x ->
  nth_error l (length l - 1) = Some x /\ 0 < length l.
Proof.
  unfold lastr. destruct (rev l) as [|y rest] eqn:E; [discriminate|].
  intros Ey. injection Ey as Ey'. subst y.
  assert (El : l = rev rest ++ [x])
    by (rewrite <- (rev_involutive l), E; cbn [rev]; reflexivity).
  rewrite El, length_app, length_rev. cbn [length].
  replace (length rest + 1 - 1) with (length (rev rest)) by (rewrite length_rev; lia).
  rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. cbn [nth_error].
  split; [reflexivity|lia].
Qed.

Theorem last_record_final c d l k s j (sp' : span) :
  STRun c d l (k, s) -> Framings k s -> reads k -> j < c_owner k ->
  lastr (RHccI.recs_at (ic_ev l) j) = Some sp' ->
  exists ws r n, nth_error (vgroups s) j = Some ws /\ nth_error ws n = Some r /\
    S n = length (RHccI.recs_at (ic_ev l) j) /\ interim (rsp_status r) = false.
Proof.
  intros T F Rk Lj El.
  destruct (lastr_nth _ _ El) as (Nn & Pos).
  destruct sp' as (a, e).
  rewrite ic_ev_recs in Nn, Pos |- *.
  destruct (last_read_final c d l k s T F Rk j (length (recs_at j l) - 1) a e Lj Nn)
    as (q & v0 & w & ws & r & p & t & _ & Nw & _ & Nr & _ & _ & _ & Hf & _).
  exists ws, r, (length (recs_at j l) - 1).
  split; [exact Nw|]. split; [exact Nr|]. split; [lia|apply Hf; lia].
Qed.

(** Not interim is not the same as final: [Response.interim] is false
    for a status below 100 and for 101 as well.  So the step from the
    run's own fact to [RResolve.FinalOK] needs the status to be a real
    status and not an upgrade. *)
Lemma final_status (st : nat) : 100 <= st -> st <> 101 -> interim st = false -> 200 <= st.
Proof.
  intros L N E. unfold interim in E.
  destruct (Nat.ltb_spec st 200) as [Lt|Ge]; [|exact Ge].
  rewrite (proj2 (Nat.leb_le 100 st) L) in E. cbn [andb] in E.
  destruct (Nat.eqb_spec st 101) as [Eq|Ne]; [exact (match N Eq with end)|].
  cbn [negb andb] in E. discriminate E.
Qed.

(** [RResolve.FinalOK], from the run and two conditions this file does
    not discharge: that the table's status for the last record of a group
    is that response's own status, and that the response's status is a
    status at all and not a 101. *)
Theorem finalok_of_run c d l k s (cpre : list (nat * span)) (i : nat) (sp : span)
                       (sts : list (span * nat)) :
  STRun c d l (k, s) -> Framings k s -> reads k -> i <= c_owner k ->
  ic_ev l = cpre ++ [(i, sp)] ->
  (forall j sp' st, j < i -> lastr (RHccI.recs_at cpre j) = Some sp' -> In (sp', st) sts ->
     exists ws r n, nth_error (vgroups s) j = Some ws /\ nth_error ws n = Some r /\
       S n = length (RHccI.recs_at (ic_ev l) j) /\ st = rsp_status r) ->
  (forall j ws r n, nth_error (vgroups s) j = Some ws -> nth_error ws n = Some r ->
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
  destruct (Hr j ws r n Nw Nr) as (L1 & N1).
  rewrite Est. exact (final_status (rsp_status r) L1 N1 Hi).
Qed.

(** The range condition is not an artefact of the arithmetic: the
    standard writes [Response.status_code] as 3DIGIT, so a status below
    100 is syntactically a status, and such a response is neither interim
    nor final in [RResolve.FinalOK]'s sense.  HCC v1's exception presumes
    something the grammar does not give. *)
Theorem final_status_needs_range :
  exists st, st < 1000 /\ matches status_code (st_bytes st) /\
             interim st = false /\ ~ (200 <= st).
Proof.
  exists 42. split; [lia|].
  split; [exact (proj1 (st_bytes_ok 42 ltac:(lia)))|].
  split; [vm_compute; reflexivity|lia].
Qed.

(** ** What this obligation is now reduced to

    [HSBoth.DomBoth] gives neither premise the theorem above needs.  For
    [HFMulti.Framings] the witness is F223's, which is in that domain;
    for [SORead.STRun] the domain says nothing at all. *)

Theorem dom_both_framings_no :
  ~ (forall c d k s ss, DomBoth c d (k, s) ss -> Framings k s).
Proof.
  intros H.
  destruct dom_should_not_framings as (c & d & k & s & ss & Ds & Oc & _ & Nf & _).
  exact (Nf (H c d k s ss (dom_should_both c d (k, s) ss Ds Oc))).
Qed.
