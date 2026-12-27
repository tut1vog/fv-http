(** * HS490 (6): reading the group data off a run

    [dat_of] is the writer's datum for group [j] of a run: where its
    intervals start and the texts of its responses, from the projection's
    own groups; the method of the request the client sent as its [j]-th;
    and the responses the server decided for it.  [datr_of] is the
    reader's: the same intervals and method, and the responses the client
    itself recorded for request [j].  Neither looks at the candidate.

    [group_data] is the one fact the assembly needs about them: on a run
    of HS485–HS486's kind every group has as many responses as intervals,
    at least one response, and its two components' response lists pair up
    one by one under [HFDuplex.SentAs] — that last is HF's own
    ([HFMulti.conn_responses]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  H1Joint SORead SOResp
  RCore5 RField5 RResp5 HSQview HSRview HSRok HSVtab HSAsm HSSafe2
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSProjResp HSProjIg HSProjRead HSProjMeet HSProjJoin.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Definition dat_of (k : cconn) (s : sconn) (gs : list (nat * list bytes)) (j : nat) : gdat :=
  match nth_error gs j, nth_error (c_sent k) j, nth_error (s_said s) j with
  | Some (a, us), Some q, Some ws => ((a, us), (req_method q, ws))
  | _, _, _ => ((0, []), ([], []))
  end.

Definition datr_of (k : cconn) (s : sconn) (gs : list (nat * list bytes)) (j : nat) : gdat :=
  match nth_error gs j, nth_error (c_sent k) j with
  | Some (a, us), Some q => ((a, us), (req_method q, got_of j (c_got k)))
  | _, _ => ((0, []), ([], []))
  end.

Definition dw_of (k : cconn) (s : sconn) (gs : list (nat * list bytes)) : list gdat :=
  map (dat_of k s gs) (List.seq 0 (length gs)).
Definition dr_of (k : cconn) (s : sconn) (gs : list (nat * list bytes)) : list gdat :=
  map (datr_of k s gs) (List.seq 0 (length gs)).

Theorem group_data c d l k s gs n j :
  STRun c d l (k, s) -> Framings k s -> reads k -> n <= c_owner k -> n <= s_done s ->
  length gs = n -> j < n ->
  (forall j0 a us, nth_error gs j0 = Some (a, us) -> RHccI.recs_at (ic_ev l) j0 = spans_of a (ilens us)) ->
  exists a us q ws,
    nth_error gs j = Some (a, us) /\ nth_error (c_sent k) j = Some q /\ nth_error (s_said s) j = Some ws /\
    length us = length ws /\ ws <> [] /\
    RHccI.recs_at (ic_ev l) j = spans_of a (ilens us) /\
    Forall2 SentAs ws (got_of j (c_got k)) /\
    dat_of k s gs j = ((a, us), (req_method q, ws)) /\
    datr_of k s gs j = ((a, us), (req_method q, got_of j (c_got k))).
Proof.
  intros T F Rk Lo Ld Lg Lj Hd.
  pose proof (strun_steady _ _ _ _ T) as Sy. pose proof (steady_run _ _ _ Sy) as R.
  destruct (conn_ends _ _ _ _ R) as (_ & R2 & _ & _).
  pose proof (said_done _ _ R2) as Lsaid.
  (* the projection's own group *)
  destruct (nth_error gs j) as [(a, us)|] eqn:Ngs;
    [|exfalso; apply nth_error_None in Ngs; lia].
  (* the group of the run at the same place *)
  destruct (resp_group_span _ _ _ _ j Sy F Rk ltac:(lia) ltac:(lia)) as (a' & b' & RS & _).
  destruct (ic_meets_group c d l k s j a' b' T F Rk ltac:(lia) ltac:(lia) RS)
    as (q & ws & w & h & us' & Nq & Nws & _ & Gc & Eic & _).
  exists a, us, q, ws.
  assert (Erec : RHccI.recs_at (ic_ev l) j = spans_of a (ilens us)) by exact (Hd j a us Ngs).
  assert (Lu : length us = length ws).
  { assert (E1 : length (spans_of a (ilens us)) = length (spans_of a' (ilens us')))
      by (rewrite <- Erec, <- Eic; reflexivity).
    rewrite !length_spans_of in E1. unfold ilens in E1. rewrite !length_map in E1.
    transitivity (length us'); [exact E1|exact (proj1 (proj2 Gc))]. }
  assert (Nvg : nth_error (vgroups s) j = Some ws)
    by (unfold vgroups; rewrite nth_error_app1 by lia; exact Nws).
  split; [reflexivity|]. split; [exact Nq|]. split; [exact Nws|].
  split; [exact Lu|].
  split; [exact (vgroups_nonempty _ _ _ _ R2 Nvg)|].
  split; [exact Erec|].
  split.
  - destruct (proj2 (conn_responses _ _ _ _ Sy F) j ltac:(lia)) as (ws2 & Nvg2 & F2).
    rewrite Nvg in Nvg2. injection Nvg2 as <-. exact F2.
  - unfold dat_of, datr_of. rewrite Ngs, Nq, Nws. split; reflexivity.
Qed.
