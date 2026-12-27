(** * HS460: the client's response records, with the intervals it read

    [RHccI.ic] is the writer's side of the response: one entry per response
    the client took, in the order it took them, each with the request it
    recorded it under and the interval of octets it read.

    The records themselves are [HFClientConn.c_got], but a record is not by
    itself a finished read, so nothing here treats it as one.  The
    intervals come from the group the client has **already moved past**:
    with [i < c_owner k] and [i < s_done s] (plus the HF-level conditions
    [HFMulti.Steady], [HSRefuse.HeadKnown] and [reads]), [HSParse.resp_span_parsed]
    gives the group's octets inside [HFClientConn.c_all] before the unread
    tail [HFClientConn.c_in], and says the responses the server wrote are,
    one by one and in order, the ones the client recorded under its [i]-th
    request ([Response.SentAs] -- the client's reading of a response, not
    equality, see [HSRead.sent_as_not_eq]).

    So the client's [j]-th record of request [i] gets the [j]-th instance
    interval of group [i] (HS458), the same interval the server's side
    carries, and [group_records_spans] proves the two sides agree there:
    [RHccI.recs_at] of the client's records and [RHccI.inst_at] of the
    server's instances are the same list, hence the [RHccI.Prefix] that
    [RHccI.LRespI] asks for at that index.  Each interval ends before the
    unread tail begins, so it is a read that happened, not a pending one.

    Only groups complete on both sides are covered; the group in flight is
    not, and neither is the whole connection's list.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer HSIdleFrozen HSIdlePre HSKeepStrict HSHccFix HSProjReq HSProjResp HSProjIg.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Import RHccI.

Lemma forall2_nth_l {X Y : Type} (R : X -> Y -> Prop) l1 l2 :
  Forall2 R l1 l2 -> forall i a, nth_error l1 i = Some a -> exists b, nth_error l2 i = Some b /\ R a b.
Proof.
  induction 1 as [|x y l1 l2 Hr F IH]; intros [|i] a E; cbn in E; try discriminate.
  - injection E as <-. exists y. split; [reflexivity|exact Hr].
  - exact (IH i a E).
Qed.

(** ** The client's records of one request, with their intervals *)
Definition tagged_ic (i : nat) (sps : list span) : list (nat * span) :=
  map (fun sp => (i, sp)) sps.

Lemma recs_at_tagged i sps : recs_at (tagged_ic i sps) i = sps.
Proof.
  unfold recs_at, tagged_ic. induction sps as [|sp sps IH]; [reflexivity|].
  cbn [map filter fst]. rewrite Nat.eqb_refl. cbn [map snd]. rewrite IH. reflexivity.
Qed.

Lemma recs_at_tagged_other i i' sps : i' <> i -> recs_at (tagged_ic i sps) i' = [].
Proof.
  intros Ne. unfold recs_at, tagged_ic. induction sps as [|sp sps IH]; [reflexivity|].
  cbn [map filter fst]. destruct (Nat.eqb i i') eqn:E.
  - apply Nat.eqb_eq in E. congruence.
  - exact IH.
Qed.

(** ** HS460: both sides carry the same intervals for a finished group *)
Theorem group_records_spans c d k s i : JRun c d jfresh (k, s) -> HeadKnown k s ->
  Steady c d (k, s) -> reads k -> i < c_owner k -> i < s_done s ->
  exists q ws sps,
    nth_error (c_sent k) i = Some q /\ nth_error (s_said s) i = Some ws /\
    Seq sps /\ length sps = length ws /\ length (got_of i (c_got k)) = length ws /\
    recs_at (tagged_ic i sps) i = inst_at (tagged i sps) i /\
    Prefix (recs_at (tagged_ic i sps) i) (inst_at (tagged i sps) i) /\
    (forall i', i' <> i -> recs_at (tagged_ic i sps) i' = [] /\ inst_at (tagged i sps) i' = []) /\
    (forall j sp, nth_error sps j = Some sp ->
       exists r r' u, nth_error ws j = Some r /\ nth_error (got_of i (c_got k)) j = Some r' /\
         SentAs r r' /\ RspText (req_method q) r u /\ snd sp - fst sp = length u /\
         snd sp + length (c_in k) <= length (c_all k) /\
         firstn (length u) (skipn (fst sp) (c_all k)) = u /\
         firstn (length u) (skipn (fst sp) (s_out s)) = u).
Proof.
  intros R Hk Sy Rk L Ld.
  destruct (resp_span_parsed c d k s i Sy Hk Rk L Ld)
    as (a & b & w & q & ws & S0 & Ebaw & Ec1 & Eo1 & Nq & Nw & F2).
  destruct (resp_instance_spans k s i a b S0) as (q0 & ws0 & us & Nq0 & Nw0 & Lu & Sq & Etile & Ht & Hsp).
  assert (Eq : q0 = q) by (rewrite Nq in Nq0; injection Nq0 as <-; reflexivity).
  assert (Ew : ws0 = ws) by (rewrite Nw in Nw0; injection Nw0 as <-; reflexivity).
  subst q0. subst ws0.
  pose proof S0 as (v0 & w1 & t1 & t1' & q1 & ent1 & ws1 & h1 & h1' & Ecall & _ & _ & _ & Nq1 & _ & Nw1 & _ & _ & Ea & Eb).
  assert (Lall : length (c_all k) = length v0 + length w1 + length t1 + length (c_in k)).
  { rewrite Ecall, !length_app. lia. }
  exists q, ws, (H1Joint.spans_of a (ilens us)).
  split; [exact Nq|]. split; [exact Nw|]. split; [exact Sq|].
  assert (Lsp : length (H1Joint.spans_of a (ilens us)) = length ws).
  { unfold ilens. rewrite H1Joint.length_spans_of, length_map. exact Lu. }
  split; [exact Lsp|].
  split; [symmetry; exact (Forall2_length F2)|].
  rewrite recs_at_tagged, inst_at_tagged.
  split; [reflexivity|]. split; [exact (prefix_refl _)|].
  split.
  { intros i' Ne. split; [exact (recs_at_tagged_other i i' _ Ne)|exact (inst_at_tagged_other i i' _ Ne)]. }
  intros j sp Ns.
  assert (Lj : j < length us).
  { assert (Lj0 : j < length (H1Joint.spans_of a (ilens us)))
      by (apply nth_error_Some; rewrite Ns; discriminate).
    rewrite H1Joint.length_spans_of in Lj0. unfold ilens in Lj0. rewrite length_map in Lj0. exact Lj0. }
  destruct (nth_error us j) as [u|] eqn:Nu;
    [|exfalso; apply nth_error_None in Nu; lia].
  destruct (nth_error ws j) as [r|] eqn:Nr;
    [|exfalso; apply nth_error_None in Nr; lia].
  destruct (forall2_nth_l SentAs ws (got_of i (c_got k)) F2 j r Nr) as (r' & Nr' & Sa).
  destruct (Hsp j u Nu) as (sp0 & Ns0 & Lb1 & Lb2 & Eba & Ecl & Eou).
  assert (Esp : sp0 = sp) by (rewrite Ns in Ns0; injection Ns0 as <-; reflexivity).
  subst sp0.
  exists r, r', u. split; [reflexivity|]. split; [exact Nr'|]. split; [exact Sa|].
  split; [exact (Ht j r u Nr Nu)|]. split; [exact Eba|].
  split; [rewrite Lall; rewrite Eb in Lb2; rewrite Ea in *; lia|].
  split; [exact Ecl|exact Eou].
Qed.

(** The two conjuncts [RHccI.LRespI] asks for, at that one index: the
    client's records are a prefix of the server's instances, and they are
    the whole list (so the "once the writer moved on" case is covered
    too).  [RHccI.LRespI] itself ranges over every request the client
    wrote, so it needs the whole connection's lists, not one group's. *)
Corollary group_lrespi_at c d k s i : JRun c d jfresh (k, s) -> HeadKnown k s ->
  Steady c d (k, s) -> reads k -> i < c_owner k -> i < s_done s ->
  exists sps, Prefix (recs_at (tagged_ic i sps) i) (inst_at (tagged i sps) i) /\
    (forall n sp, In (n, sp) (tagged_ic i sps) -> i < n ->
       recs_at (tagged_ic i sps) i = inst_at (tagged i sps) i).
Proof.
  intros R Hk Sy Rk L Ld.
  destruct (group_records_spans c d k s i R Hk Sy Rk L Ld)
    as (q & ws & sps & _ & _ & _ & _ & _ & Eqi & Pf & _ & _).
  exists sps. split; [exact Pf|]. intros n sp _ _. exact Eqi.
Qed.
