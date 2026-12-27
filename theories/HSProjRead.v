(** * HS468–HS469: the client's intervals from the client's own reads (F208)

    HS463 built the reader's side of the observation from the writer's:
    [HSProjConn.ic_of] takes only [ig], so [RHccI.recs_at (ic o) i =
    RHccI.inst_at (ig o) i] holds by construction and is no evidence that
    the client consumed those octets.  The review made this F208, the
    highest priority of HS-V-B.

    This file takes the reader's side from the reader.  [SORead.jlab]
    already labels each step of a run with the request a new record is
    under and the client's consumed position before and after it
    ([SORead.cpos]), so a labelled run carries the intervals the client
    actually read.  [ic_ev] is that list as an observation's [ic], and
    [ic_ev_spec] proves, from the client's events alone, what HS463
    assumed: as many records under a request as the server wrote
    responses in its group, each interval non-empty, in order, and inside
    the octets the client has received.

    What is still missing is HS470: that these intervals are the ones the
    server's side records, i.e. that [ic_ev l] agrees with
    [HSProjConn.ic_of (ig o)] on the restricted domain.  Until then the
    two sides are independent but not yet shown to meet. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  H1Joint SORead SOResp.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The reader's side of the observation, from the labelled run *)

Definition ic_ev (l : list jev) : list (nat * span) :=
  map (fun x => (fst (fst x), (snd (fst x), snd x))) (recs l).

Lemma recs_at_ev (r : list (nat * nat * nat)) i :
  RHccI.recs_at (map (fun x => (fst (fst x), (snd (fst x), snd x))) r) i
  = map (fun x => (snd (fst x), snd x)) (filter (fun x => Nat.eqb (fst (fst x)) i) r).
Proof.
  induction r as [|x r IH]; [reflexivity|]. destruct x as ((j, a), e).
  unfold RHccI.recs_at in *. cbn [map filter fst snd].
  destruct (Nat.eqb j i); cbn [map filter]; rewrite IH; reflexivity.
Qed.

(** The observation's records under request [i] are the run's own record
    events under [i], interval for interval. *)
Theorem ic_ev_recs l i : RHccI.recs_at (ic_ev l) i = recs_at i l.
Proof. unfold ic_ev, recs_at. apply recs_at_ev. Qed.

(** The labels are the client's own archive, in the same order. *)
Theorem ic_ev_labels c d l k s : STRun c d l (k, s) -> map fst (ic_ev l) = map fst (c_got k).
Proof.
  intros T. unfold ic_ev. rewrite map_map. cbn [fst].
  exact (recs_got _ _ _ _ T).
Qed.

Corollary ic_ev_count c d l k s i : STRun c d l (k, s) ->
  length (RHccI.recs_at (ic_ev l) i) = length (got_of i (c_got k)).
Proof. intros T. rewrite ic_ev_recs. exact (recs_at_count _ _ _ _ _ _ T). Qed.

(** ** HS469: what the client's own events give

    Everything HS463 took from the server's side, proven here from the
    reader's: the number of records under a request is the number of
    responses the server wrote in that group, and each interval is
    non-empty, ends before the next one starts, and lies inside the
    octets the client has received. *)

Theorem ic_ev_spec c d l k s : STRun c d l (k, s) -> Framings k s -> reads k ->
  forall i, i < c_owner k ->
  exists ws, nth_error (vgroups s) i = Some ws /\
    length (RHccI.recs_at (ic_ev l) i) = length ws /\
    (forall n sp, nth_error (RHccI.recs_at (ic_ev l) i) n = Some sp ->
       fst sp < snd sp /\ snd sp <= length (c_all k)) /\
    (forall n n' sp sp', nth_error (RHccI.recs_at (ic_ev l) i) n = Some sp ->
       nth_error (RHccI.recs_at (ic_ev l) i) n' = Some sp' -> n < n' -> snd sp <= fst sp').
Proof.
  intros T F Rk i L. pose proof (inst_attrib_rv _ _ _ _ _ T F Rk) as RV.
  destruct (RV i L) as (q & v0 & w & ws & h & _ & _ & Nw & _ & B1 & _ & Lc & Pc & _).
  rewrite ic_ev_recs. exists ws. split; [exact Nw|]. split; [exact Lc|]. split.
  - intros n sp N. destruct sp as (a, e). cbn [fst snd].
    destruct (Pc _ _ _ N) as (r & p & t & P & Ea & Ee).
    pose proof (piece_nonempty _ _ _ _ _ _ _ _ P) as Nt.
    destruct (piece_within _ _ _ _ _ _ _ _ P) as (z & Ez).
    destruct B1 as (b & Eb).
    assert (Lw : length w = length p + length t + length z) by (rewrite Ez, !length_app; lia).
    assert (La : length (c_all k) = length v0 + length w + length b) by (rewrite Eb, !length_app; lia).
    split; [destruct t as [|y t']; [contradiction|cbn [length] in Ee; lia]|lia].
  - intros n n' sp sp' N N' Lt. destruct sp as (a, e). destruct sp' as (a', e'). cbn [fst snd].
    exact (rv_increasing _ _ _ _ _ _ _ _ _ _ RV L N N' Lt).
Qed.
