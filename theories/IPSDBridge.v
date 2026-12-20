(** * IP61-IP69 (file IPSDBridge): SD's request integrity as an instance of multi-message IP

    Intent Preservation (IP), phase IV-B.  A bridge: it imports the
    frozen SD definitions and changes nothing in them.  Every theorem
    here relates an SD notion to an abstract IP notion of IPOrigin3,
    IPSeqCSI or IPSeqIntent; no IP definition mentions SD.

    The attribution SD induces.  [Origin3 Hn s i j p := Own Hn p j /\ s j
    = Some i]: final commit [p] of the last hop is owned by the writer
    with id [j], which the source map [s] sends to the source commit [i]
    (the three identities of SDTransMulti, SD-R49).  [OriginP] is its
    binary projection (forgets [j]).

    IP61/IP63, the bridging lemmas.
    - [own_pos], [origin3_dst]: a final position is always valid (from
      [Own]); source validity and content existence are not automatic.
    - [origin_at]: [SDTrans.Origin] on the message at position [p] is
      [OriginP] at [p] (no hypothesis: [nth_error] is a function).
    - [linkt_attr]: IPBridge.LinkT is the content relation induced
      along [OriginP]; [pinf_linkt]: [PairsInF Pol] of [OriginP] is
      the relational part of IPBridge.csi_decompose.

    IP64, [E2EOrigin] against [OExists].
    - [e2e_origin_iff]: [E2EOrigin] is [OExistsIn _ Anch0 OriginP]
      (exact, no hypothesis): every final message has a source that is
      at the same time a valid source position whose reader message is
      owned on the source hop ([Anch0]); one witness for both.
    - [e2e_oexists]: it gives [OExists].
    - [oexists_e2e]: [OExists] gives [E2EOrigin] with [HopSI H0] and
      source validity ([SrcIn]); [e2e_unique_iff]: with [OUnique],
      [E2EOrigin] is [OExists] and [SrcIn Anch0]; [e2e_unique_si]: with
      [HopSI H0] as well, [Anch0] is validity.
    - [csi_e2e]: [CommitSemIntegrity] and [HopSI H0] give [E2EOrigin]
      (a converse of SDSemPolicy.commit_integrity's premise).
    The hypotheses are needed: IPInstance7.oexists_not_e2e_valid,
    [oexists_not_e2e_anch], [e2e_not_srcin].

    IP65, [e2e_exclusive_iff]: [E2EExclusive Hn s] is exactly [OExcl
    OriginP] (and [O3Excl Origin3]); no [Exclusive] or [WellAnchored]
    is needed, the step from messages to positions is [origin_at].

    IP66, double uniqueness.
    - [csi_o3unique]: [CommitSemIntegrity] gives [O3Unique Origin3];
    - [wa_wunique]: [WellAnchored] writers give [WUnique Origin3]
      (SDTransMulti.own_unique); [wa_lossless]: then [OUnique OriginP]
      is [O3Unique Origin3];
    - [origin3_srcfun]: the source is a function of the writer id ([s]
      is a function), so [wa_o3unique], [wa_ounique]: under
      [WellAnchored] both uniquenesses hold outright; SD's uniqueness
      clause is a writer-identity condition;
    - without it the projection loses (IPInstance7.proj_loss_sd).

    IP67, [csi_seqcsi_plus]: [CommitSemIntegrity Pol] is
    [SeqCSIPlus (length (hr H0)) (length (hr Hn)) Pol c0 cf Origin3]
    (via the pointwise form, [csi_seqcsi3]); [boundary_plus]: IPBridge's
    [Boundary] is the four structural conjuncts.

    IP68, [RequestIntegrity].
    - [ri_ternary] (no hypothesis): [Exclusive (hr Hn)] and [SeqRI] of
      [Origin3];
    - [ri_wunique]: under [WUnique Origin3], [Exclusive] and the binary
      properties of [OriginP];
    - [ri_seqri], [ri_binary]: under [WellAnchored], [SeqRI] of
      [Origin3], equivalently [OExists], [OUnique], [OExcl], source
      validity, content existence and [PairsInF Pol] of [OriginP]
      ([Exclusive] is derived, SDConsolidate.ri_anchored);
    - [ri_lists]: contents given by lists of the hops' lengths: [AttrWF],
      [OExists], [OUnique], [OExcl], [PairsIn Pol] of [OriginP];
      [ri_lists_min]: [OUnique] can be dropped there (it follows from
      [WellAnchored]); [ri_lists_seqcsi]: [AttrWF], IP-IV-A's [SeqCSI]
      and [OExcl].
    No [OCover], no [OrderPres] (IPInstance7.ri_not_cover,
    [ri_not_order]).  Necessity of each hypothesis: IPInstance7.

    IP69, [ri_identity]: under the same hypotheses as [ri_lists] and
    one content type, [RequestIntegrity] is [OUnique] and [OExcl] of
    [OriginP] (the identity part of the authorisation is a partial
    injection) and IP-III-B authorised soundness over identity-carrying
    intents ([IdASound Pol X Y OriginP]); [ri_identity_min]: [OExcl] and
    [IdASound] alone. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDTransMulti SDSemPolicy SDAudit SDConsolidate IPBridge.
From FvHttp Require Import IPSeq IPSeqAuth IPSeqBridge IPOrigin3 IPSeqCSI IPSeqIntent.
Import ListNotations.

Section Attribution.
  Context {UA : Type} (H0 : hop UA) (Hn : hop nat) (s : nat -> option nat).

  Definition Origin3 : Attr3 := fun i j p => Own Hn p j /\ s j = Some i.
  Definition OriginP : Attr := proj3 Origin3.

  (** The source reader message at [i] exists and is owned on the source hop. *)
  Definition Anch0 (i : nat) : Prop := exists ma wa, nth_error (hr H0) i = Some ma /\ In wa (hw H0) /\ Owns ma wa.

  (** ** IP61, IP63 *)
  Lemma own_pos p j : Own Hn p j -> p < length (hr Hn).
  Proof. intros (m & w & E & _). apply nth_error_Some. congruence. Qed.

  Theorem origin3_dst : DstIn (length (hr Hn)) OriginP.
  Proof. intros i p (j & O & _). exact (own_pos p j O). Qed.

  Theorem origin3_wf : Attr3WF (length (hr H0)) (length (hr Hn)) Origin3 <-> SrcIn (fun i => i < length (hr H0)) OriginP.
  Proof.
    rewrite attr3wf_proj, attrwf_split. pose proof origin3_dst. tauto.
  Qed.

  Theorem origin_at p m i : nth_error (hr Hn) p = Some m -> (Origin Hn s m i <-> OriginP i p).
  Proof.
    intros E. split.
    - intros (w & Iw & Ow & S). exists (w_id _ w). split; [exists m, w; auto|exact S].
    - intros (j & (m' & w & E' & Iw & <- & Ow) & S). rewrite E in E'. injection E' as <-. exists w. auto.
  Qed.

  Lemma anch0_valid i : Anch0 i -> i < length (hr H0).
  Proof. intros (ma & _ & E & _). apply nth_error_Some. congruence. Qed.

  Lemma hopsi_anch0 : HopSI H0 -> forall i, i < length (hr H0) -> Anch0 i.
  Proof.
    intros SI i L. destruct (nth_error (hr H0) i) as [ma|] eqn:E; [|apply nth_error_None in E; lia].
    destruct (SI ma (nth_error_In _ _ E)) as (wa & Iw & Ow). exists ma, wa. auto.
  Qed.

  (** ** IP64 *)
  Theorem e2e_origin_iff : E2EOrigin H0 Hn s <-> OExistsIn (length (hr Hn)) Anch0 OriginP.
  Proof.
    split.
    - intros H p L. destruct (nth_error (hr Hn) p) as [m|] eqn:E; [|apply nth_error_None in E; lia].
      destruct (H m (nth_error_In _ _ E)) as (i & ma & wa & O & Ema & Iwa & Owa).
      exists i. split; [exact (proj1 (origin_at p m i E) O)|]. exists ma, wa. auto.
    - intros H m Im. destruct (In_nth_error _ _ Im) as (p & E).
      assert (L : p < length (hr Hn)) by (apply nth_error_Some; congruence).
      destruct (H p L) as (i & O & ma & wa & Ema & Iwa & Owa). exists i, ma, wa.
      split; [exact (proj2 (origin_at p m i E) O)|]. auto.
  Qed.

  Theorem e2e_oexists : E2EOrigin H0 Hn s -> OExists (length (hr Hn)) OriginP.
  Proof. intros H. apply e2e_origin_iff in H. exact (oexistsin_oexists _ _ _ H). Qed.

  Theorem oexists_e2e :
    HopSI H0 -> SrcIn (fun i => i < length (hr H0)) OriginP -> OExists (length (hr Hn)) OriginP -> E2EOrigin H0 Hn s.
  Proof.
    intros SI V E. apply e2e_origin_iff, oexistsin_of; [exact E|].
    intros i p Rip. exact (hopsi_anch0 SI i (V i p Rip)).
  Qed.

  Theorem e2e_unique_iff :
    OUnique OriginP -> (E2EOrigin H0 Hn s <-> OExists (length (hr Hn)) OriginP /\ SrcIn Anch0 OriginP).
  Proof. intros U. rewrite e2e_origin_iff. exact (oexistsin_unique _ _ _ origin3_dst U). Qed.

  Theorem e2e_unique_si :
    HopSI H0 -> OUnique OriginP ->
    (E2EOrigin H0 Hn s <-> OExists (length (hr Hn)) OriginP /\ SrcIn (fun i => i < length (hr H0)) OriginP).
  Proof.
    intros SI U. rewrite (e2e_unique_iff U). split; intros (E & S); split; try exact E.
    - exact (srcin_mono _ _ _ anch0_valid S).
    - exact (srcin_mono _ _ _ (hopsi_anch0 SI) S).
  Qed.

  (** ** IP65 *)
  Theorem e2e_exclusive_iff : E2EExclusive Hn s <-> OExcl OriginP.
  Proof.
    split.
    - intros X i p p' A B.
      destruct A as (j & (m & w & E & Iw & Ew & Ow) & S). destruct B as (j' & (m' & w' & E' & Iw' & Ew' & Ow') & S').
      apply (X p p' m m' i E E'); [apply (origin_at p m i E)|apply (origin_at p' m' i E')].
      + exists j. split; [exists m, w; auto|exact S].
      + exists j'. split; [exists m', w'; auto|exact S'].
    - intros X k k' m m' i Ek Ek' O O'. apply (X i); [apply (origin_at k m i Ek)|apply (origin_at k' m' i Ek')]; assumption.
  Qed.

  Theorem e2e_exclusive_o3 : E2EExclusive Hn s <-> O3Excl Origin3.
  Proof. rewrite e2e_exclusive_iff, o3excl_proj. reflexivity. Qed.

  (** ** IP66 *)
  Theorem wa_wunique : WellAnchored _ (hw Hn) -> WUnique Origin3.
  Proof. intros WA i j p i' j' (O & _) (O' & _). exact (own_unique _ Hn WA p j' j O' O). Qed.

  Theorem origin3_srcfun : SrcFun Origin3.
  Proof. intros i i' j p p' (_ & S) (_ & S'). congruence. Qed.

  (** Under [WellAnchored] writers both uniquenesses are automatic. *)
  Theorem wa_o3unique : WellAnchored _ (hw Hn) -> O3Unique Origin3.
  Proof. intros WA. exact (wunique_srcfun _ (wa_wunique WA) origin3_srcfun). Qed.

  Theorem wa_ounique : WellAnchored _ (hw Hn) -> OUnique OriginP.
  Proof. intros WA. exact (o3unique_proj _ (wa_o3unique WA)). Qed.

  Theorem wa_lossless : WellAnchored _ (hw Hn) -> (OUnique OriginP <-> O3Unique Origin3).
  Proof. intros WA. exact (proj_lossless _ (wa_wunique WA)). Qed.

  Section Contents.
    Context {CA CF : Type} (c0 : nat -> option CA) (cf : nat -> option CF).

    (** ** IP67 *)
    Theorem csi_seqcsi3 Pol :
      CommitSemIntegrity _ _ _ H0 Hn s c0 cf Pol <-> SeqCSI3 (length (hr H0)) (length (hr Hn)) Pol c0 cf Origin3.
    Proof.
      split; intros H p L.
      - destruct (H p L) as (j & i & a & c & O & S & Li & A & C & P & U). exists j, i, a, c.
        split; [split; assumption|]. repeat (split; [assumption|]). intros j' i' (O' & S'). exact (U j' i' O' S').
      - destruct (H p L) as (j & i & a & c & (O & S) & Li & A & C & P & U). exists j, i, a, c.
        repeat (split; [assumption|]). intros j' i' O' S'. exact (U j' i' (conj O' S')).
    Qed.

    Theorem csi_seqcsi_plus Pol :
      CommitSemIntegrity _ _ _ H0 Hn s c0 cf Pol <-> SeqCSIPlus (length (hr H0)) (length (hr Hn)) Pol c0 cf Origin3.
    Proof. rewrite csi_seqcsi3. exact (seqcsi3_plus _ _ Pol c0 cf _ origin3_dst). Qed.

    Theorem csi_o3unique Pol : CommitSemIntegrity _ _ _ H0 Hn s c0 cf Pol -> O3Unique Origin3.
    Proof. intros H. apply csi_seqcsi_plus in H. exact (proj1 (proj2 H)). Qed.

    Theorem csi_wf Pol :
      CommitSemIntegrity _ _ _ H0 Hn s c0 cf Pol ->
      Attr3WF (length (hr H0)) (length (hr Hn)) Origin3 /\ CExists c0 cf OriginP.
    Proof. intros H. apply csi_seqcsi_plus in H as (_ & _ & S & C & _). split; [apply origin3_wf, S|exact C]. Qed.

    Theorem csi_e2e Pol : HopSI H0 -> CommitSemIntegrity _ _ _ H0 Hn s c0 cf Pol -> E2EOrigin H0 Hn s.
    Proof.
      intros SI H. apply csi_seqcsi_plus in H as (E & U & S & _). apply oexists_e2e; [exact SI|exact S|].
      apply o3exists_proj, E.
    Qed.

    Theorem linkt_attr a c : LinkT Hn s c0 cf a c <-> exists i p, OriginP i p /\ c0 i = Some a /\ cf p = Some c.
    Proof.
      split.
      - intros (p & j & i & _ & O & S & A & C). exists i, p. split; [exists j; split; assumption|split; assumption].
      - intros (i & p & (j & O & S) & A & C). exists p, j, i. split; [exact (own_pos p j O)|repeat split; assumption].
    Qed.

    Theorem pinf_linkt (Pol : CA -> CF -> Prop) : PairsInF Pol c0 cf OriginP <-> forall a c, LinkT Hn s c0 cf a c -> Pol a c.
    Proof.
      split.
      - intros P a c L. apply linkt_attr in L as (i & p & R & A & C). exact (P i p a c R A C).
      - intros H i p a c R A C. apply H, linkt_attr. exists i, p. auto.
    Qed.

    Theorem boundary_plus :
      Boundary H0 Hn s c0 cf <->
      O3Exists (length (hr Hn)) Origin3 /\ O3Unique Origin3 /\ SrcIn (fun i => i < length (hr H0)) OriginP /\ CExists c0 cf OriginP.
    Proof.
      unfold Boundary. rewrite csi_seqcsi_plus. unfold SeqCSIPlus.
      assert (T : PairsInF (fun _ _ => True) c0 cf OriginP) by (intros i p a c _ _ _; exact I). tauto.
    Qed.

    (** ** IP68 *)
    Theorem ri_ternary Pol :
      RequestIntegrity H0 Hn s c0 cf Pol <->
      Exclusive (hr Hn) /\ SeqRI (length (hr H0)) (length (hr Hn)) Pol c0 cf Origin3.
    Proof. rewrite ri_general, csi_seqcsi_plus, e2e_exclusive_o3. unfold SeqRI. tauto. Qed.

    Theorem ri_wunique Pol :
      WUnique Origin3 ->
      (RequestIntegrity H0 Hn s c0 cf Pol <->
       Exclusive (hr Hn) /\ OExists (length (hr Hn)) OriginP /\ OUnique OriginP /\ OExcl OriginP /\
       SrcIn (fun i => i < length (hr H0)) OriginP /\ CExists c0 cf OriginP /\ PairsInF Pol c0 cf OriginP).
    Proof. intros W. rewrite ri_ternary, (seqri_binary _ _ Pol c0 cf _ W). reflexivity. Qed.

    Theorem ri_seqri Pol :
      WellAnchored _ (hw Hn) ->
      (RequestIntegrity H0 Hn s c0 cf Pol <-> SeqRI (length (hr H0)) (length (hr Hn)) Pol c0 cf Origin3).
    Proof. intros WA. rewrite ri_anchored by exact WA. rewrite csi_seqcsi_plus, e2e_exclusive_o3. unfold SeqRI. tauto. Qed.

    Theorem ri_binary Pol :
      WellAnchored _ (hw Hn) ->
      (RequestIntegrity H0 Hn s c0 cf Pol <->
       OExists (length (hr Hn)) OriginP /\ OUnique OriginP /\ OExcl OriginP /\
       SrcIn (fun i => i < length (hr H0)) OriginP /\ CExists c0 cf OriginP /\ PairsInF Pol c0 cf OriginP).
    Proof. intros WA. rewrite (ri_seqri Pol WA). exact (seqri_binary _ _ Pol c0 cf _ (wa_wunique WA)). Qed.
  End Contents.

  Section Lists.
    Context {CA CF : Type} (X : list CA) (Y : list CF).
    Hypothesis LX : length X = length (hr H0).
    Hypothesis LY : length Y = length (hr Hn).

    Theorem ri_lists Pol :
      WellAnchored _ (hw Hn) ->
      (RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol <->
       AttrWF (length X) (length Y) OriginP /\ OExists (length Y) OriginP /\ OUnique OriginP /\ OExcl OriginP /\
       PairsIn Pol X Y OriginP).
    Proof.
      intros WA. rewrite (ri_binary _ _ Pol WA), <- LX, <- LY, cexists_lists, pinf_lists.
      pose proof (attrwf_split (length X) (length Y) OriginP). tauto.
    Qed.

    (** [OUnique] is redundant under [WellAnchored] ([wa_ounique]). *)
    Theorem ri_lists_min Pol :
      WellAnchored _ (hw Hn) ->
      (RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol <->
       AttrWF (length X) (length Y) OriginP /\ OExists (length Y) OriginP /\ OExcl OriginP /\ PairsIn Pol X Y OriginP).
    Proof. intros WA. rewrite (ri_lists Pol WA). pose proof (wa_ounique WA). tauto. Qed.

    Theorem ri_lists_seqcsi Pol :
      WellAnchored _ (hw Hn) ->
      (RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol <->
       AttrWF (length X) (length Y) OriginP /\ SeqCSI Pol X Y OriginP /\ OExcl OriginP).
    Proof.
      intros WA. rewrite (ri_lists Pol WA). split.
      - intros (W & E & U & Xc & P). split; [exact W|]. split; [apply (seqcsi_decompose Pol X Y _ W); auto|exact Xc].
      - intros (W & S & Xc). apply (seqcsi_decompose Pol X Y _ W) in S as (E & U & P). auto.
    Qed.
  End Lists.

  (** ** IP69 *)
  Theorem ri_identity {C} (Pol : C -> C -> Prop) (X Y : list C) :
    WellAnchored _ (hw Hn) -> length X = length (hr H0) -> length Y = length (hr Hn) ->
    (RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol <->
     OUnique OriginP /\ OExcl OriginP /\ IdASound Pol X Y OriginP).
  Proof.
    intros WA LX LY. rewrite (ri_seqri _ _ Pol WA), <- LX, <- LY.
    apply (seqri_identity Pol X Y Origin3); [rewrite LY; exact origin3_dst|exact (wa_wunique WA)].
  Qed.
  Theorem ri_identity_min {C} (Pol : C -> C -> Prop) (X Y : list C) :
    WellAnchored _ (hw Hn) -> length X = length (hr H0) -> length Y = length (hr Hn) ->
    (RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol <-> OExcl OriginP /\ IdASound Pol X Y OriginP).
  Proof. intros WA LX LY. rewrite (ri_identity Pol X Y WA LX LY). pose proof (wa_ounique WA). tauto. Qed.
End Attribution.

