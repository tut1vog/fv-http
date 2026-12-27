(** * HS459: the whole connection's response intervals

    HS458 gave the responses of one group their own intervals.
    [RHccI.ig] is the list for the whole connection: every response the
    server wrote, in the order written, each tagged with the request it
    answers.  [HFMulti.GTexts] is exactly the right handle: it is the
    inductive account of the response stream over the groups already
    written, one [HFDuplex.Wrote] per group, so an induction over it
    builds the list group by group and fixes each group's offset without
    any arithmetic of ours.

    [IgSpec] says what the list has to satisfy, and [gtexts_ig] builds one
    for every [HFMulti.GTexts]:

    - no entry is tagged [None]: these are the responses of requests, and
      a connection-level response is not one of them (it is left to
      HS462);
    - every tag names a group that exists;
    - the intervals are a sequential use of the connection
      ([RHccI.Seq]) and stay inside the stream;
    - [RHccI.inst_at] returns one interval per response of that group, in
      the order written;
    - the octets at each interval really are that response's text.

    Nothing is tagged by guesswork: the tag is the group's own number, and
    the division inside a group is [HFDuplex.Wrote]'s
    ([HSProjResp.wrote_chunks]).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer HSIdleFrozen HSIdlePre HSKeepStrict HSHccFix HSProjReq HSProjResp.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Import RHccI.

(** ** Intervals of an appended list *)
Lemma inst_at_app g1 g2 i : inst_at (g1 ++ g2) i = inst_at g1 i ++ inst_at g2 i.
Proof. unfold inst_at. rewrite filter_app, map_app. reflexivity. Qed.

Lemma excl_app l1 l2 : H1Joint.Excl l1 -> H1Joint.Excl l2 ->
  (forall s1 s2, In s1 l1 -> In s2 l2 -> snd s1 <= fst s2) -> H1Joint.Excl (l1 ++ l2).
Proof.
  intros E1 E2 B i j Lij Lj. rewrite length_app in Lj.
  destruct (Nat.lt_ge_cases i (length l1)) as [Li|Li].
  - rewrite app_nth1 by exact Li.
    destruct (Nat.lt_ge_cases j (length l1)) as [Lj1|Lj1].
    + rewrite app_nth1 by exact Lj1. exact (E1 i j Lij Lj1).
    + rewrite app_nth2 by exact Lj1. apply B; apply nth_In; lia.
  - rewrite !app_nth2 by lia. apply E2; lia.
Qed.

Lemma nonempty_app l1 l2 : SMCore.NonEmptyReads l1 -> SMCore.NonEmptyReads l2 ->
  SMCore.NonEmptyReads (l1 ++ l2).
Proof.
  intros N1 N2 j L. rewrite length_app in L.
  destruct (Nat.lt_ge_cases j (length l1)) as [Lj|Lj].
  - rewrite app_nth1 by exact Lj. exact (N1 j Lj).
  - rewrite app_nth2 by exact Lj. apply N2. lia.
Qed.

Lemma spans_of_le : forall ls off sp, In sp (H1Joint.spans_of off ls) -> snd sp <= off + list_sum ls.
Proof.
  induction ls as [|l0 ls IH]; intros off sp I; cbn [H1Joint.spans_of In] in I; [destruct I|].
  replace (list_sum (l0 :: ls)) with (l0 + list_sum ls) by reflexivity.
  destruct I as [<-|I]; cbn [snd]; [lia|]. specialize (IH (off + l0) sp I). lia.
Qed.

Lemma spans_of_pos : forall ls off sp, Forall (fun l => 0 < l) ls ->
  In sp (H1Joint.spans_of off ls) -> fst sp < snd sp.
Proof.
  induction ls as [|l0 ls IH]; intros off sp P I; cbn [H1Joint.spans_of In] in I; [destruct I|].
  inversion P as [|x y Px Pl]; subst.
  destruct I as [<-|I]; cbn [fst snd]; [lia|exact (IH (off + l0) sp Pl I)].
Qed.

(** ** What the whole connection's [ig] has to satisfy *)
Definition IgSpec (qs : list request) (rs : list (list response)) (v : bytes)
                  (g : list (span * option nat)) : Prop :=
  (forall sp, ~ In (sp, None) g) /\
  (forall sp i, In (sp, Some i) g -> i < length rs) /\
  Seq (map fst g) /\
  (forall sp i, In (sp, Some i) g -> fst sp < snd sp /\ snd sp <= length v) /\
  (forall i ws, nth_error rs i = Some ws -> length (inst_at g i) = length ws) /\
  (forall i q ws j sp, nth_error qs i = Some q -> nth_error rs i = Some ws ->
     nth_error (inst_at g i) j = Some sp ->
     exists r u, nth_error ws j = Some r /\ RspText (req_method q) r u /\
       snd sp - fst sp = length u /\ firstn (length u) (skipn (fst sp) v) = u).

(** A span inside [v] keeps its octets when more is written after it. *)
Lemma slice_app (v w : bytes) (n : nat) (u : bytes) : n + length u <= length v ->
  firstn (length u) (skipn n v) = u -> firstn (length u) (skipn n (v ++ w)) = u.
Proof.
  intros L E. rewrite skipn_app.
  replace (n - length v) with 0 by lia. cbn [skipn].
  rewrite firstn_app, E.
  replace (length u - length (skipn n v)) with 0 by (rewrite length_skipn; lia).
  cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.

(** ** HS459: the list exists for every [HFMulti.GTexts] *)
Theorem gtexts_ig qs rs v : GTexts qs rs v -> exists g, IgSpec qs rs v g.
Proof.
  induction 1 as [|qs rs v q ws w h G IH W].
  - exists []. split; [intros sp []|].
    split; [intros sp i []|].
    split; [split; [intros i j L1 L2; cbn in L2; lia|intros j L; cbn in L; lia]|].
    split; [intros sp i []|].
    split; [intros [|i] ws N; discriminate|].
    intros i q ws j sp Nq Nr Ni. destruct i; discriminate.
  - destruct IH as (g & Nn & Tg & Sq & Bd & Ct & Oc).
    destruct (wrote_chunks _ _ _ _ _ _ W) as (us & Ew & Lu & Ht).
    pose proof (gtexts_length _ _ _ G) as Lg.
    assert (Pl : Forall (fun l => 0 < l) (ilens us)).
    { apply Forall_forall. intros l I. unfold ilens in I. apply in_map_iff in I.
      destruct I as (u & <- & Iu). apply In_nth_error in Iu. destruct Iu as (j & Nu).
      destruct (nth_error ws j) as [r|] eqn:Nr.
      - exact (rsptext_nonempty _ r u (Ht j r u Nr Nu)).
      - exfalso. apply nth_error_None in Nr.
        assert (Lj : j < length us) by (apply nth_error_Some; rewrite Nu; discriminate). lia. }
    assert (Esum : list_sum (ilens us) = length w).
    { rewrite Ew. unfold ilens. clear. induction us as [|u us IH]; [reflexivity|].
      cbn [concat map].
      replace (list_sum (length u :: map (@length byte) us))
        with (length u + list_sum (map (@length byte) us)) by reflexivity.
      rewrite length_app, IH. reflexivity. }
    pose (sps := H1Joint.spans_of (length v) (ilens us)).
    exists (g ++ tagged (length qs) sps).
    assert (Esp : forall i, i < length qs -> inst_at (g ++ tagged (length qs) sps) i = inst_at g i).
    { intros i Li. rewrite inst_at_app, (inst_at_tagged_other (length qs) i sps ltac:(lia)).
      rewrite app_nil_r. reflexivity. }
    assert (Ehd : inst_at (g ++ tagged (length qs) sps) (length qs) = sps).
    { rewrite inst_at_app, inst_at_tagged, (inst_at_out g (length rs) (length qs) Tg ltac:(lia)).
      reflexivity. }
    assert (Lsp : length sps = length ws).
    { unfold sps. unfold ilens. rewrite H1Joint.length_spans_of, length_map. exact Lu. }
    split.
    { intros sp I. apply in_app_iff in I. destruct I as [I|I]; [exact (Nn sp I)|].
      unfold tagged in I. apply in_map_iff in I. destruct I as (x & E & _). discriminate E. }
    split.
    { intros sp i I. rewrite length_app. cbn [length]. apply in_app_iff in I.
      destruct I as [I|I]; [pose proof (Tg sp i I); lia|].
      unfold tagged in I. apply in_map_iff in I. destruct I as (x & E & _).
      injection E as _ <-. lia. }
    split.
    { rewrite map_app. assert (Em : map fst (tagged (length qs) sps) = sps).
      { unfold tagged. rewrite map_map. cbn [fst]. apply map_id. }
      rewrite Em. split.
      - apply excl_app; [exact (proj1 Sq)|exact (H1Joint.spans_of_excl _ _)|].
        intros s1 s2 I1 I2. apply in_map_iff in I1. destruct I1 as ((sp1, t1) & <- & I1).
        destruct t1 as [i1|]; [|exfalso; exact (Nn sp1 I1)].
        pose proof (proj2 (Bd sp1 i1 I1)) as Lb.
        pose proof (H1Joint.spans_of_ge (length v) (ilens us) s2 I2) as Lge.
        cbn [fst snd] in Lb |- *. lia.
      - apply nonempty_app; [exact (proj2 Sq)|].
        intros j L. unfold sps in L |- *.
        assert (Ij : In (nth j (H1Joint.spans_of (length v) (ilens us)) (0, 0))
                        (H1Joint.spans_of (length v) (ilens us))) by (apply nth_In; exact L).
        exact (spans_of_pos (ilens us) (length v) _ Pl Ij). }
    split.
    { intros sp i I. rewrite length_app. apply in_app_iff in I.
      destruct I as [I|I].
      - pose proof (Bd sp i I) as (B1 & B2). split; [exact B1|lia].
      - unfold tagged in I. apply in_map_iff in I. destruct I as (sp0 & E & I0).
        injection E as <- _.
        pose proof (spans_of_pos (ilens us) (length v) sp0 Pl I0) as P1.
        pose proof (spans_of_le (ilens us) (length v) sp0 I0) as P2.
        split; [exact P1|rewrite Esum in P2; lia]. }
    split.
    { intros i ws0 N.
      destruct (Nat.lt_ge_cases i (length rs)) as [Li|Li].
      - rewrite nth_error_app1 in N by exact Li. rewrite (Esp i ltac:(lia)).
        exact (Ct i ws0 N).
      - rewrite nth_error_app2 in N by exact Li.
        destruct (i - length rs) as [|m] eqn:Em; [|destruct m; discriminate].
        cbn [nth_error] in N. injection N as <-.
        assert (Ei : i = length qs) by lia. rewrite Ei, Ehd. exact Lsp. }
    intros i q0 ws0 j sp Nq Nr Ni.
    destruct (Nat.lt_ge_cases i (length rs)) as [Li|Li].
    + rewrite nth_error_app1 in Nr by exact Li.
      rewrite nth_error_app1 in Nq by lia.
      rewrite (Esp i ltac:(lia)) in Ni.
      destruct (Oc i q0 ws0 j sp Nq Nr Ni) as (r & u & Nrj & Rt & Eba & Esl).
      exists r, u. split; [exact Nrj|]. split; [exact Rt|]. split; [exact Eba|].
      apply slice_app; [|exact Esl].
      pose proof (Bd sp i) as Bdi.
      assert (Ig : In (sp, Some i) g).
      { apply (nth_error_In (inst_at g i) j) in Ni. unfold inst_at in Ni.
        apply in_map_iff in Ni. destruct Ni as ((sp1, t1) & E1 & I1). cbn [fst] in E1. subst sp1.
        apply filter_In in I1. destruct I1 as (I1 & E2). cbn [snd] in E2.
        destruct t1 as [i1|]; [|discriminate]. apply Nat.eqb_eq in E2. subst i1. exact I1. }
      pose proof (Bdi Ig) as (B1 & B2). lia.
    + rewrite nth_error_app2 in Nr by exact Li.
      destruct (i - length rs) as [|m] eqn:Em; [|destruct m; discriminate].
      cbn [nth_error] in Nr. injection Nr as <-.
      assert (Ei : i = length qs) by lia. subst i.
      rewrite nth_error_app2 in Nq by lia. rewrite Nat.sub_diag in Nq.
      cbn [nth_error] in Nq. injection Nq as <-.
      rewrite Ehd in Ni. unfold sps in Ni.
      assert (Nl : exists u, nth_error us j = Some u /\ nth_error (ilens us) j = Some (length u)).
      { destruct (nth_error us j) as [u|] eqn:Nu.
        - exists u. split; [reflexivity|unfold ilens; exact (map_nth_error (@length byte) j us Nu)].
        - exfalso. apply nth_error_None in Nu.
          assert (Lj : j < length (H1Joint.spans_of (length v) (ilens us)))
            by (apply nth_error_Some; rewrite Ni; discriminate).
          rewrite H1Joint.length_spans_of in Lj. unfold ilens in Lj. rewrite length_map in Lj. lia. }
      destruct Nl as (u & Nu & Nil).
      assert (Nrj : exists r, nth_error ws j = Some r).
      { destruct (nth_error ws j) as [r|] eqn:Nr; [exists r; reflexivity|].
        exfalso. apply nth_error_None in Nr.
        assert (Lj : j < length us) by (apply nth_error_Some; rewrite Nu; discriminate). lia. }
      destruct Nrj as (r & Nrj).
      exists r, u. split; [exact Nrj|]. split; [exact (Ht j r u Nrj Nu)|].
      pose proof (spans_of_nth (ilens us) (length v) j (length u) Nil) as Ns.
      rewrite Ns in Ni. injection Ni as <-. cbn [fst snd].
      destruct (concat_split us j u Nu) as (before & after & Esp2 & Lb).
      split; [lia|].
      assert (Eb : v ++ w = (v ++ before) ++ u ++ after).
      { rewrite Ew, Esp2, <- !app_assoc. reflexivity. }
      assert (Lvb : length (v ++ before) = length v + list_sum (firstn j (ilens us))).
      { rewrite length_app, Lb. reflexivity. }
      rewrite <- Lvb. exact (span_block_at _ _ _ _ Eb).
Qed.

(** ** The groups a connection has already written

    [HSAnswer.RespSpan] carries exactly the [HFMulti.GTexts] of the groups
    before the one it is about, so those groups already have a faithful
    [RHccI.ig]: one interval per response, in the order written, tagged
    with the group's own number, the octets at each interval being that
    response's text in the server's written stream.  (The connection's
    remaining groups, and connection-level responses, are HS462's.) *)
Corollary resp_span_ig k s i a b : RespSpan k s i a b ->
  exists v0 rest g, length v0 = a /\ s_out s = v0 ++ rest /\
    IgSpec (firstn i (c_sent k)) (firstn i (s_said s)) v0 g.
Proof.
  intros (v0 & w & t & t' & q & ent & ws & h & h' & Ec & Eo & Gt & Rp & Nq & Ne & Nw & Wr & Rd & Ea & Eb).
  destruct (gtexts_ig _ _ _ Gt) as (g & Ig).
  exists v0, (w ++ t'), g. split; [symmetry; exact Ea|].
  split; [exact Eo|exact Ig].
Qed.
