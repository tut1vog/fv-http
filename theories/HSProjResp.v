(** * HS458: response instances get intervals of their own

    [HSAnswer.RespSpan] carries the interval of a whole response *group*,
    and HS-F96 recorded what was still missing: "a single response inside
    the group still has no interval of its own".  The candidate
    [RHccI.HCCI] is by response instance -- [ig] has one entry per
    response, in the order written -- so that gap has to be closed before
    the response side can be projected at all.

    It is closed here from the octets themselves.  [HFDuplex.Wrote] is
    inductive over the group: each interim response contributes its own
    text and the final one contributes the rest ([wrote_chunks]).  The
    intervals are then [H1Joint.spans_of] over those texts' lengths --
    consecutive by construction, and [Seq] because a response text is never
    empty ([HFExpect.rspoctets_nonempty], [byclose_nonempty]).

    [resp_instance_spans] puts the two together: inside a group's interval
    [(a, b)] each response of [HFServerConn.s_said] has an interval of its
    own, the intervals run in the order the responses were written, they
    tile [(a, b)] exactly, and the octets at each interval really are that
    response's text -- in the server's written stream and in what the
    client has taken in, the same interval in both.

    Nothing here is a choice of ours: the division is the one
    [HFDuplex.Wrote] already makes, and the request each interval answers
    is the group's own number.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer HSIdleFrozen HSIdlePre HSKeepStrict HSHccFix HSProjReq.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Import RHccI.

(** ** The text of one response instance *)
Definition RspText (m : bytes) (r : response) (u : bytes) : Prop :=
  (exists k0, RspOctets rstrict m u r k0) \/ ByClose rstrict m u r.

Lemma byclose_nonempty m u r : ByClose rstrict m u r -> u <> [].
Proof.
  intros (minor & st & rs & fs & h & _ & E & Nh & _). rewrite E.
  destruct h as [|x h]; [congruence|discriminate].
Qed.

Lemma rsptext_nonempty m r u : RspText m r u -> 0 < length u.
Proof.
  intros [(k0 & Ro)|Bc].
  - pose proof (rspoctets_nonempty rstrict m u r k0 Ro) as Nu. destruct u; [congruence|cbn; lia].
  - pose proof (byclose_nonempty m u r Bc) as Nu. destruct u; [congruence|cbn; lia].
Qed.

(** ** The group divides into its responses *)
Lemma wrote_chunks m up ws w d kk : Wrote m up ws w d kk ->
  exists us, w = concat us /\ length us = length ws /\
    (forall j r u, nth_error ws j = Some r -> nth_error us j = Some u -> RspText m r u).
Proof.
  induction 1 as [r u k0 Ro Ni Nu|r u Bc|r u k0 ws0 w0 d0 kk0 Ro Ni Nc W IH].
  - exists [u]. cbn [concat length]. split; [rewrite app_nil_r; reflexivity|].
    split; [reflexivity|]. intros [|j] r0 u0 Nr Nu0; cbn in Nr, Nu0; [|destruct j; cbn in Nr; discriminate].
    injection Nr as E1. injection Nu0 as E2. subst r0. subst u0. left. exists k0. exact Ro.
  - exists [u]. cbn [concat length]. split; [rewrite app_nil_r; reflexivity|].
    split; [reflexivity|]. intros [|j] r0 u0 Nr Nu0; cbn in Nr, Nu0; [|destruct j; cbn in Nr; discriminate].
    injection Nr as E1. injection Nu0 as E2. subst r0. subst u0. right. exact Bc.
  - destruct IH as (us & Ew & Lu & Ht). exists (u :: us). cbn [concat length].
    split; [rewrite Ew; reflexivity|]. split; [rewrite Lu; reflexivity|].
    intros [|j] r0 u0 Nr Nu0; cbn in Nr, Nu0.
    + injection Nr as E1. injection Nu0 as E2. subst r0. subst u0. left. exists k0. exact Ro.
    + exact (Ht j r0 u0 Nr Nu0).
Qed.

(** ** The intervals of a list of texts *)
Definition ilens (us : list bytes) : list nat := map (@length byte) us.

Lemma spans_of_nth : forall ls off j l, nth_error ls j = Some l ->
  nth_error (H1Joint.spans_of off ls) j =
    Some (off + list_sum (firstn j ls), off + list_sum (firstn j ls) + l).
Proof.
  induction ls as [|l0 ls IH]; intros off j l N; [destruct j; discriminate|].
  destruct j as [|j]; cbn [H1Joint.spans_of nth_error firstn list_sum] in N |- *.
  - injection N as <-. rewrite Nat.add_0_r. reflexivity.
  - rewrite (IH (off + l0) j l N).
    replace (list_sum (l0 :: firstn j ls)) with (l0 + list_sum (firstn j ls)) by reflexivity.
    rewrite !Nat.add_assoc. reflexivity.
Qed.

Lemma spans_of_nonempty off ls : Forall (fun l => 0 < l) ls ->
  SMCore.NonEmptyReads (H1Joint.spans_of off ls).
Proof.
  revert off. induction ls as [|l0 ls IH]; intros off P j L;
    rewrite H1Joint.length_spans_of in L; cbn [length] in L; [lia|].
  inversion P as [|x y Px Pl]; subst.
  destruct j as [|j]; cbn [H1Joint.spans_of nth fst snd]; [lia|].
  specialize (IH (off + l0) Pl j ltac:(rewrite H1Joint.length_spans_of; lia)).
  exact IH.
Qed.

Lemma spans_of_seq off ls : Forall (fun l => 0 < l) ls -> Seq (H1Joint.spans_of off ls).
Proof.
  intros P. split; [exact (H1Joint.spans_of_excl off ls)|exact (spans_of_nonempty off ls P)].
Qed.

(** ** A chunk sits where its interval says *)
Lemma concat_split (us : list bytes) : forall j u, nth_error us j = Some u ->
  exists before after, concat us = before ++ u ++ after /\
    length before = list_sum (firstn j (ilens us)).
Proof.
  induction us as [|u0 us IH]; intros j u N; [destruct j; discriminate|].
  destruct j as [|j]; cbn [nth_error concat ilens map firstn list_sum] in N |- *.
  - injection N as <-. exists [], (concat us). split; [reflexivity|reflexivity].
  - destruct (IH j u N) as (before & after & Ec & Lb).
    exists (u0 ++ before), after. split; [rewrite Ec, !app_assoc; reflexivity|].
    rewrite length_app, Lb. reflexivity.
Qed.

Lemma firstn_snoc {A : Type} (l : list A) : forall j x, nth_error l j = Some x ->
  firstn (S j) l = firstn j l ++ [x].
Proof.
  induction l as [|y l IH]; intros j x N; [destruct j; discriminate|].
  destruct j as [|j]; cbn [nth_error] in N.
  - injection N as <-. reflexivity.
  - rewrite !firstn_cons, (IH j x N). reflexivity.
Qed.

(** ** HS458: the instances of one group, with their own intervals *)
Theorem resp_instance_spans k s i a b : RespSpan k s i a b ->
  exists q ws us, nth_error (c_sent k) i = Some q /\ nth_error (s_said s) i = Some ws /\
    length us = length ws /\
    Seq (H1Joint.spans_of a (ilens us)) /\
    a + list_sum (ilens us) = b /\
    (forall j r u, nth_error ws j = Some r -> nth_error us j = Some u -> RspText (req_method q) r u) /\
    (forall j u, nth_error us j = Some u ->
      exists sp, nth_error (H1Joint.spans_of a (ilens us)) j = Some sp /\
        a <= fst sp /\ snd sp <= b /\ snd sp - fst sp = length u /\
        firstn (length u) (skipn (fst sp) (c_all k)) = u /\
        firstn (length u) (skipn (fst sp) (s_out s)) = u).
Proof.
  intros S0.
  pose proof S0 as (v0 & w & t & t' & q & ent & ws & h & h' & Ec & Eo & _ & _ & Nq & _ & Nw & Wr & _ & Ea & Eb).
  destruct (wrote_chunks _ _ _ _ _ _ Wr) as (us & Ew & Lu & Ht).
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
  exists q, ws, us.
  split; [exact Nq|]. split; [exact Nw|]. split; [exact Lu|].
  split; [exact (spans_of_seq a (ilens us) Pl)|].
  split; [rewrite Esum; lia|]. split; [exact Ht|].
  intros j u Nu.
  assert (Nl : nth_error (ilens us) j = Some (length u)).
  { unfold ilens. exact (map_nth_error (@length byte) j us Nu). }
  pose proof (spans_of_nth (ilens us) a j (length u) Nl) as Ns.
  destruct (concat_split us j u Nu) as (before & after & Esp & Lb).
  exists (a + list_sum (firstn j (ilens us)), a + list_sum (firstn j (ilens us)) + length u).
  cbn [fst snd]. split; [exact Ns|].
  assert (Lsum : list_sum (firstn j (ilens us)) + length u <= list_sum (ilens us)).
  { rewrite <- (firstn_skipn (S j) (ilens us)) at 2.
    rewrite list_sum_app.
    assert (Ef : firstn (S j) (ilens us) = firstn j (ilens us) ++ [length u]).
    { exact (firstn_snoc (ilens us) j (length u) Nl). }
    rewrite Ef, list_sum_app.
    replace (list_sum [length u]) with (length u + 0) by reflexivity. lia. }
  split; [lia|]. split; [rewrite Esum in Lsum; lia|]. split; [lia|].
  assert (Eb1 : c_all k = (v0 ++ before) ++ u ++ (after ++ t ++ c_in k)).
  { rewrite Ec, Ew, Esp, <- !app_assoc. reflexivity. }
  assert (Eb2 : s_out s = (v0 ++ before) ++ u ++ (after ++ t')).
  { rewrite Eo, Ew, Esp, <- !app_assoc. reflexivity. }
  assert (Lvb : length (v0 ++ before) = a + list_sum (firstn j (ilens us))).
  { rewrite length_app, Lb, Ea. reflexivity. }
  split.
  - rewrite <- Lvb. exact (span_block_at _ _ _ _ Eb1).
  - rewrite <- Lvb. exact (span_block_at _ _ _ _ Eb2).
Qed.

(** ** The tag is the group's own number

    [RHccI.ig] tags each interval with the request it answers.  For the
    instances of group [i] that tag is [Some i] and nothing else: the
    candidate's own accessor [RHccI.inst_at] then returns exactly those
    intervals, in the order written, one per response of the group.  This
    is what [RHcc.LResp] left open (SD-II F152): the number and order of
    the responses inside a group. *)
Definition tagged (i : nat) (sps : list span) : list (span * option nat) :=
  map (fun sp => (sp, Some i)) sps.

Lemma inst_at_tagged i sps : inst_at (tagged i sps) i = sps.
Proof.
  unfold inst_at, tagged. induction sps as [|sp sps IH]; [reflexivity|].
  cbn [map filter snd]. rewrite Nat.eqb_refl. cbn [map fst]. rewrite IH. reflexivity.
Qed.

Lemma inst_at_tagged_other i i' sps : i' <> i -> inst_at (tagged i sps) i' = [].
Proof.
  intros Ne. unfold inst_at, tagged. induction sps as [|sp sps IH]; [reflexivity|].
  cbn [map filter snd]. destruct (Nat.eqb i i') eqn:E.
  - apply Nat.eqb_eq in E. congruence.
  - exact IH.
Qed.

(** HS458, stated through the candidate's accessor: the group's intervals
    are one per response, in the order written. *)
Theorem group_inst_count k s i a b : RespSpan k s i a b ->
  exists ws g, nth_error (s_said s) i = Some ws /\
    length (inst_at g i) = length ws /\
    (forall i', i' <> i -> inst_at g i' = []) /\
    Seq (inst_at g i).
Proof.
  intros S0. destruct (resp_instance_spans k s i a b S0)
    as (q & ws & us & _ & Nw & Lu & Sq & _ & _ & _).
  exists ws, (tagged i (H1Joint.spans_of a (ilens us))).
  split; [exact Nw|].
  rewrite inst_at_tagged.
  split; [unfold ilens; rewrite H1Joint.length_spans_of, length_map; exact Lu|].
  split; [intros i' Ne; exact (inst_at_tagged_other i i' _ Ne)|exact Sq].
Qed.
