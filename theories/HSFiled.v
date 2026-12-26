(** * HS-IV-S (third batch): HS395 to HS397, one branch closed at the level of runs

    HS392 to HS394 left two premises of [HSHeadTail.gotat_head_index]
    standing: how many records the client has at the index, and whether
    the clause survives once the server has stopped.  Both are settled
    here, and with them one branch of the separated induction is closed
    **at the level of runs**: a group of one response, read from its own
    start, by a method that carries no body of its own.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS395: how many records the client has at that index

    [HSStart.read_starts_at_group] asks for none and
    [HSHeadTail.gotat_single_head] asks for exactly one.  The step between
    them is the client's own filing, and it puts exactly one there. *)
Theorem filed_once n k k' r : got_of n (c_got k) = [] -> c_got k' = c_got k ++ [(n, r)] ->
  got_of n (c_got k') = [r].
Proof.
  intros Z Eg. rewrite Eg, got_of_snoc, Z, Nat.eqb_refl. reflexivity.
Qed.

(** And where the client files at an index other than that one, the count
    there does not move. *)
Theorem filed_elsewhere n j k k' r : j <> n -> c_got k' = c_got k ++ [(j, r)] ->
  got_of n (c_got k') = got_of n (c_got k).
Proof.
  intros Ne Eg. rewrite Eg, got_of_snoc.
  destruct (Nat.eqb_spec j n) as [E|_]; [destruct (Ne E)|].
  rewrite app_nil_r. reflexivity.
Qed.

(** ** HS396: the clause once the server has stopped

    A server that writes nothing more leaves the groups alone, so every
    clause stands ([HSKeepBut.GroupsKeep]). *)
Theorem groups_keep_quiet k s s' : s_said s' = s_said s -> s_pre s' = s_pre s -> GroupsKeep k s s'.
Proof.
  intros Es Ep. apply groups_keep_same. unfold vgroups. rewrite Es, Ep. reflexivity.
Qed.

(** HS-F166: a halted server may still answer a record already registered
    in [HFServerConn.s_pre].  That turns the virtual last group into a
    real one, so the groups are not left alone -- the last one grows.  It
    is still a [GroupsKeep], as long as the client has not passed that
    index: no earlier group moves, and the one that grows is one the
    client is not yet finished with. *)
Theorem groups_keep_answer k s s' ws : s_pre s <> [] -> s_pre s' = [] ->
  s_said s' = s_said s ++ [map fst (s_pre s) ++ ws] ->
  c_owner k <= length (s_said s) -> GroupsKeep k s s'.
Proof.
  intros Pn Ep Es Le i g N.
  assert (Ev : vgroups s = s_said s ++ [map fst (s_pre s)]).
  { unfold vgroups. destruct (s_pre s) as [|e l]; [destruct (Pn eq_refl)|reflexivity]. }
  assert (Ev' : vgroups s' = s_said s ++ [map fst (s_pre s) ++ ws]).
  { unfold vgroups. rewrite Ep, Es, app_nil_r. reflexivity. }
  rewrite Ev in N. rewrite Ev'.
  destruct (Nat.lt_ge_cases i (length (s_said s))) as [Lt|Ge].
  - rewrite nth_error_app1 in N by exact Lt.
    exists []. rewrite app_nil_r, nth_error_app1 by exact Lt. split; [exact N|reflexivity].
  - rewrite nth_error_app2 in N by exact Ge. rewrite nth_error_app2 by exact Ge.
    destruct (i - length (s_said s)) as [|z] eqn:Ez.
    + cbn in N |- *. injection N as <-. exists ws. split; [reflexivity|]. intros Lt. lia.
    + cbn in N. destruct z as [|z']; cbn in N; discriminate N.
Qed.

(** ** HS397: the branch, closed at the level of runs

    The client owns an index whose group is one response; it has filed
    nothing there; it has in the whole of what the server wrote for it;
    the method carries no body of its own; and the prefix around that
    index already satisfies the separated clause.  Then after it files,
    the whole of [HFMulti.GotInv] holds -- with no condition on framing,
    on the client's level, or on the execution domain. *)
Theorem run_file_gotinv c d k k' s q r r2 rq eof m2 x2 c2 :
  JRun c d jfresh (k, s) -> MInvC k s -> reads k ->
  nth_error (c_sent k) (c_owner k) = Some q -> got_of (c_owner k) (c_got k) = [] ->
  c_owner k < vdone s -> nth_error (vgroups s) (c_owner k) = Some [r] ->
  (forall w dd kk, Wrote (req_method q) (offers_upgrade q) [r] w dd kk -> exists z, c_in k = w ++ z) ->
  Resp rq eof m2 (c_in k) r2 x2 c2 ->
  tunnel m2 (rsp_status r2) = false -> no_body m2 (rsp_status r2) = true ->
  GotInvBut (c_owner k) k s ->
  c_got k' = c_got k ++ [(c_owner k, r2)] -> c_owner k' = c_owner k ->
  GotInv k' s.
Proof.
  intros R M Rd Q Eg Lt Nw Hin H2 Nt Nb B Eg' Eo.
  assert (G1 : got_of (c_owner k) (c_got k') = [r2]) by exact (filed_once (c_owner k) k k' r2 Eg Eg').
  assert (Bk : GotInvBut (c_owner k) k' s)
    by exact (gotinvbut_file (c_owner k) k k' s r2 B Eg' Eo ltac:(intros Ne; destruct (Ne eq_refl))).
  apply (gotinv_of_but (c_owner k) k' s Bk). intros _.
  exact (run_start_gotat c d k s k' q r r2 rq eof m2 x2 c2 R M Rd Q Eg Lt Nw Hin H2 Nt Nb G1 Eo).
Qed.

(** The same with the exempt index named, which is the form the induction
    uses: the prefix is carried by [HSKeepBut], the index is discharged
    here, and [HSIdle.gotinv_strict] turns the result into attribution. *)
Corollary run_file_strict c d k k' s q r r2 rq eof m2 x2 c2 :
  JRun c d jfresh (k, s) -> JRun c d jfresh (k', s) -> MInvC k s -> reads k ->
  nth_error (c_sent k) (c_owner k) = Some q -> got_of (c_owner k) (c_got k) = [] ->
  c_owner k < vdone s -> nth_error (vgroups s) (c_owner k) = Some [r] ->
  (forall w dd kk, Wrote (req_method q) (offers_upgrade q) [r] w dd kk -> exists z, c_in k = w ++ z) ->
  Resp rq eof m2 (c_in k) r2 x2 c2 ->
  tunnel m2 (rsp_status r2) = false -> no_body m2 (rsp_status r2) = true ->
  GotInvBut (c_owner k) k s ->
  c_got k' = c_got k ++ [(c_owner k, r2)] -> c_owner k' = c_owner k ->
  StrictAttrib k' s.
Proof.
  intros R R' M Rd Q Eg Lt Nw Hin H2 Nt Nb B Eg' Eo.
  exact (gotinv_strict c d k' s R'
           (run_file_gotinv c d k k' s q r r2 rq eof m2 x2 c2 R M Rd Q Eg Lt Nw Hin H2 Nt Nb B Eg' Eo)).
Qed.

(** And for a HEAD it is the method condition that is free: a HEAD carries
    no body of its own whatever the status, and the one status that makes
    a tunnel of any method is 101 ([HSHeadTail.head_no_body],
    [head_not_tunnel]). *)
Corollary run_file_strict_head c d k k' s q r r2 rq eof x2 c2 :
  JRun c d jfresh (k, s) -> JRun c d jfresh (k', s) -> MInvC k s -> reads k ->
  nth_error (c_sent k) (c_owner k) = Some q -> got_of (c_owner k) (c_got k) = [] ->
  c_owner k < vdone s -> nth_error (vgroups s) (c_owner k) = Some [r] ->
  (forall w dd kk, Wrote (req_method q) (offers_upgrade q) [r] w dd kk -> exists z, c_in k = w ++ z) ->
  Resp rq eof s_HEAD (c_in k) r2 x2 c2 -> rsp_status r2 <> 101 ->
  GotInvBut (c_owner k) k s ->
  c_got k' = c_got k ++ [(c_owner k, r2)] -> c_owner k' = c_owner k ->
  StrictAttrib k' s.
Proof.
  intros R R' M Rd Q Eg Lt Nw Hin H2 N1 B Eg' Eo.
  exact (run_file_strict c d k k' s q r r2 rq eof s_HEAD x2 c2 R R' M Rd Q Eg Lt Nw Hin H2
           (head_not_tunnel (rsp_status r2) N1) (head_no_body (rsp_status r2)) B Eg' Eo).
Qed.

(** What is still outside this branch: a group of more than one response,
    an index where a record is already filed, the case where the client
    has only part of what the server wrote in (all three from HS-IV-S's
    second batch), and the prefix clause [GotInvBut] itself, which
    [HSKeepBut] carries but does not create. *)
