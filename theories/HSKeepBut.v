(** * HS-IV-S (first batch): HS389 to HS391, the separated clause, kept along a run

    [HSTail.GotInvBut] splits [HFMulti.GotInv] into a normal prefix and one
    exempt index.  The split was stated there as an equivalence at a
    state; nothing said it survives a step.  This batch gives the two
    preservation statements the induction needs -- one for the server
    appending to the groups, one for the client filing a record and moving
    its owner -- and no more: neither of them closes the exempt index, and
    neither of them is about a particular execution domain.

    What the obligations look like once separated:

    - a server step may append a group or extend one, and the prefix
      survives as long as no index the client has already finished with is
      extended ([GroupsKeep]);
    - a client step files at most one record, at the index it owns, and may
      move the owner one place on; the clause at the index it leaves has to
      be established there and nowhere else.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS389: what a clause at one index needs of its group

    [HSTail.GotAt] matches the client's records against a prefix of the
    group, so the group is at least as long as the records.  That is what
    makes the match stable when the group grows: the prefix it is taken
    from does not move. *)
Lemma gotat_fits i k s : GotAt i k s ->
  exists ws, nth_error (vgroups s) i = Some ws /\ length (got_of i (c_got k)) <= length ws.
Proof.
  intros (ws & N & F2 & _). exists ws. split; [exact N|].
  pose proof (Forall2_length F2) as L.
  rewrite length_firstn in L. lia.
Qed.

(** The group unchanged: nothing to do. *)
Theorem gotat_same i k s s' : GotAt i k s -> nth_error (vgroups s') i = nth_error (vgroups s) i ->
  GotAt i k s'.
Proof. intros (ws & N & F2 & L) E. exists ws. rewrite E. auto. Qed.

(** The group longer: the records still match its prefix, and where the
    client has finished with that index the group may not have grown. *)
Theorem gotat_grow i k s s' ws ext : GotAt i k s -> nth_error (vgroups s) i = Some ws ->
  nth_error (vgroups s') i = Some (ws ++ ext) -> (i < c_owner k -> ext = []) ->
  GotAt i k s'.
Proof.
  intros G N N' Ne. pose proof G as (ws0 & N0 & F2 & L). rewrite N in N0. injection N0 as <-.
  destruct (gotat_fits i k s G) as (ws1 & N1 & Le). rewrite N in N1. injection N1 as <-.
  exists (ws ++ ext). split; [exact N'|].
  split; [rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) Le), firstn_O, app_nil_r; exact F2|].
  intros Lt. rewrite (Ne Lt), app_nil_r. exact (L Lt).
Qed.

(** ** HS390: the server side

    [GroupsKeep] is what a server step leaves of the groups: every group
    the client could be matching against is still there, possibly longer,
    and an index the client has finished with is untouched. *)
Definition GroupsKeep (k : cconn) (s s' : sconn) : Prop :=
  forall i ws, nth_error (vgroups s) i = Some ws ->
    exists ext, nth_error (vgroups s') i = Some (ws ++ ext) /\ (i < c_owner k -> ext = []).

Theorem groups_keep_same k s s' : vgroups s' = vgroups s -> GroupsKeep k s s'.
Proof. intros E i ws N. exists []. rewrite app_nil_r, E. split; [exact N|reflexivity]. Qed.

Theorem groups_keep_append k s s' g : vgroups s' = vgroups s ++ [g] -> GroupsKeep k s s'.
Proof.
  intros E i ws N. exists []. rewrite app_nil_r, E.
  split; [exact (grows_nth _ _ _ _ (grows_snoc _ g) N)|reflexivity].
Qed.

(** And that is enough to carry the separated clause over a server step. *)
Theorem gotinvbut_server n k s s' : GotInvBut n k s -> GroupsKeep k s s' -> GotInvBut n k s'.
Proof.
  intros B Gk i Ne Hi. pose proof (B i Ne Hi) as G.
  destruct (gotat_fits i k s G) as (ws & N & _).
  destruct (Gk i ws N) as (ext & N' & Nx).
  exact (gotat_grow i k s s' ws ext G N N' Nx).
Qed.

(** The whole of [HFMulti.GotInv] travels the same way, which is
    [HFMulti.gi_same] with the groups allowed to grow. *)
Corollary gotinv_server k s s' : GotInv k s -> GroupsKeep k s s' -> GotInv k s'.
Proof.
  intros G Gk. apply (proj2 (gotinv_at k s')). intros i Hi.
  exact (gotinvbut_server (S i) k s s' (gotinv_but (S i) k s G) Gk i ltac:(lia) Hi).
Qed.

(** ** HS391: the client side

    A client step files at most one record, at the index it owns.  For
    every other index the records are the same, so the clause travels; at
    the index it files, the clause has to be re-established, and that is
    the only obligation the step adds. *)
Theorem gotinvbut_file n k k' s r : GotInvBut n k s -> c_got k' = c_got k ++ [(c_owner k, r)] ->
  c_owner k' = c_owner k -> (c_owner k <> n -> GotAt (c_owner k) k' s) ->
  GotInvBut n k' s.
Proof.
  intros B Eg Eo Hn i Ne Hi.
  destruct (Nat.eq_dec i (c_owner k)) as [->|Nq]; [exact (Hn Ne)|].
  assert (Eq : got_of i (c_got k') = got_of i (c_got k)).
  { rewrite Eg, got_of_snoc.
    destruct (Nat.eqb_spec (c_owner k) i) as [E|_]; [destruct (Nq (eq_sym E))|].
    rewrite app_nil_r. reflexivity. }
  rewrite Eq, Eo in Hi.
  destruct (B i Ne Hi) as (ws & N & F2 & L). exists ws. rewrite Eq, Eo.
  split; [exact N|]. split; [exact F2|exact L].
Qed.

(** And it may move the owner one place on.  The index it leaves is the
    one whose clause now has to hold in full -- the records there must
    match the whole group, not a prefix of it. *)
Theorem gotinvbut_advance n k k' s : GotInvBut n k s -> c_got k' = c_got k ->
  c_owner k' = S (c_owner k) -> (c_owner k <> n -> GotAt (c_owner k) k' s) ->
  GotInvBut n k' s.
Proof.
  intros B Eg Eo Hn i Ne Hi.
  destruct (Nat.eq_dec i (c_owner k)) as [->|Nq]; [exact (Hn Ne)|].
  rewrite Eg, Eo in Hi.
  assert (Hi' : got_of i (c_got k) <> [] \/ i < c_owner k)
    by (destruct Hi as [H|H]; [left; exact H|right; lia]).
  destruct (B i Ne Hi') as (ws & N & F2 & L). exists ws. rewrite Eg, Eo.
  split; [exact N|]. split; [exact F2|]. intros Lt. apply L. lia.
Qed.

(** The two together: a step that both files and moves on. *)
Corollary gotinvbut_file_advance n k k' s r : GotInvBut n k s ->
  c_got k' = c_got k ++ [(c_owner k, r)] -> c_owner k' = S (c_owner k) ->
  (c_owner k <> n -> GotAt (c_owner k) k' s) -> GotInvBut n k' s.
Proof.
  intros B Eg Eo Hn i Ne Hi.
  destruct (Nat.eq_dec i (c_owner k)) as [->|Nq]; [exact (Hn Ne)|].
  assert (Eq : got_of i (c_got k') = got_of i (c_got k)).
  { rewrite Eg, got_of_snoc.
    destruct (Nat.eqb_spec (c_owner k) i) as [E|_]; [destruct (Nq (eq_sym E))|].
    rewrite app_nil_r. reflexivity. }
  rewrite Eq, Eo in Hi.
  assert (Hi' : got_of i (c_got k) <> [] \/ i < c_owner k)
    by (destruct Hi as [H|H]; [left; exact H|right; lia]).
  destruct (B i Ne Hi') as (ws & N & F2 & L). exists ws. rewrite Eq, Eo.
  split; [exact N|]. split; [exact F2|]. intros Lt. apply L. lia.
Qed.

(** ** What this batch leaves open

    The obligation at the index the client files at, and the obligation at
    the index it leaves, are hypotheses here, not conclusions: the clause
    has to come from somewhere.  Where that index is the exempt one it is
    not asked for at all, which is the point of the split; where it is not,
    this batch does not say where it comes from.  [HSHeadTail.gotat_head_index]
    is one source for it, and it has premises of its own that a run has to
    establish (HS-F177). *)
Theorem keepbut_obligations n k k' s s' r :
  (GotInvBut n k s -> GroupsKeep k s s' -> GotInvBut n k s') /\
  (GotInvBut n k s -> c_got k' = c_got k ++ [(c_owner k, r)] -> c_owner k' = S (c_owner k) ->
     (c_owner k <> n -> GotAt (c_owner k) k' s) -> GotInvBut n k' s).
Proof.
  split; [exact (gotinvbut_server n k s s')|exact (gotinvbut_file_advance n k k' s r)].
Qed.
