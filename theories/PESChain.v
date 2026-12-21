(** * PES-IV-B (PES131 to PES138, PES140): the PC chain as a PES system

    [PCChain.JStepL] is the profile-level chain of the main line: a
    client, nginx reading hop 1 with its closing reader, the back end
    reading hop 2 with [mr2].  Hop 2 is a single-connection writer/reader
    pair, which is what the PES two-sided execution [PESJoint.JExec]
    describes: nginx is the writer, the back end is the reader.  This
    file reads the chain as a PES system and brings the PES guarantees
    to it through [PESCorrEntry.pes130_on].

    - PES133 [cin], [cout], [CSys]: the chain as a P3 system with
      ordered observations.  The input of a step is the request nginx
      forwards ([OFwd q _]), the input of the hop-2 writer; the output is
      the view [vw] of the back end's new commit on an [ORead2] step,
      computed from the hop-2 commit list before the step.  A forward is
      never an output: the back end commits only by reading
      ([cstep_got]).  Hop-1 events, deliveries and closes are silent.
    - PES134 [cstep_fwd], [cstep_got], [crun_counts]: what the projection
      keeps: the hop-2 writes are the [fwdf] images of the inputs, in
      order; the outputs are the views of the hop-2 commits, in order.
    - PES135 [P1c], [P2c], [Wc], [mu]: the reference pair of the chain.
      [P1c] passes a forwardable request on as the message, [P2c] answers
      a message with the view of its write; [mu q] is the hop-2 write in
      the "name:value" form whose [qw_bytes] are the bytes nginx writes
      ([ReqFwdSp.qw_bytes_sp_w]).  [KA] is the back-end acceptance
      condition on a forwarded write; it is a parameter.
    - PES137 [chain_aseq], [pes137]: on the domain [DKA] where every
      forwarded write meets [KA], the chain's ordered observations are
      observations of [aseq P1c P2c].  Premises: the back end's
      [faithful_tr] and [accept_stable] on hop 2 ([ChainTrace]'s
      hypotheses), and that its relation [Rb] keeps the view
      ([ViewAgree]).
    - PES138 [pes138]: with [SysC] for [Wc] and a PES reader [B] and the
      acceptance obligation [RAcc B P2c], [pes130_on] gives: on [DKA] the
      chain's ordered observations are observations of [JSys Wc B], and
      each satisfies [GuarE Wc] and [CausalE].
    - PES140 [pesh], [hreach_crun], [pes140_trace], [pes140_impl]: the
      same on [PCChain] traces, the form [PCCore.ConformsOn] gives for an
      implementation: an implementation whose observed traces on its
      domain are [JStepL] traces satisfies the guarantees on the
      projection [pesh] of each such trace, provided the requests it
      forwards meet [KA].

    Model only.  No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp InstH1 ChainTrace
  INVCore INVEvent PCCore PCChain.
From FvHttp Require Import Exec SpRun H1Infer Coverage FwdSer CompSpec CompInst.
From FvHttp Require Import ParserSpace PrefixSufficient ImplContract.
From FvHttp Require Import SDCorrespondence SDSyntax SDCarrier SDH1 SDMsg SDTrans SDGeneric SDGenericH1 SDTransChain SDAudit SDConsolidate.
From FvHttp Require Import ILCore ILExec ILSender ILSD PESH1 PESWriter P3Core P3Embed PESState PESJoint PESJointInstance PESObs.
From FvHttp Require Import P3Compose P3System P3Joint P3Async P3ADec P3Ord P3PC PESSys PESSysEntry PESCorr PESCorrEntry.
Import ListNotations.

Local Abbreviation Vw := (bytes * bytes * bytes)%type.

(** The view a back-end commit shows: method, target, content. *)
Definition vw (r : request) : Vw := (req_method r, req_target r, req_body r).

Definition cin (o : PCChain.obs) : option request := match o with PCChain.OFwd q _ => Some q | _ => None end.

Lemma forall2_snoc_inv {A B} (R : A -> B -> Prop) l1 x l2 y :
  Forall2 R (l1 ++ [x]) (l2 ++ [y]) -> Forall2 R l1 l2 /\ R x y.
Proof.
  intros F. apply Forall2_app_inv_l in F as (l2a & l2b & Fa & Fb & E).
  inversion Fb as [|x' y' l1' l2' Rxy Fn]; subst. inversion Fn; subst.
  apply app_inj_tail in E as (-> & ->). split; assumption.
Qed.

Lemma firstn_succ_map {A B} (g : A -> B) l m rest :
  firstn (Datatypes.S (length l)) (map g (l ++ m :: rest)) = map g l ++ [g m].
Proof. induction l as [|a l IH]; [reflexivity|cbn; f_equal; exact IH]. Qed.

Section Chain.
  Variables (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.

  Local Abbreviation CJ := ChainTrace.jst.
  Local Abbreviation JStepLM := (PCChain.JStepL lim early hostv buffering part mr2).
  Local Abbreviation JReachM := (ChainTrace.JReach lim early hostv buffering part mr2).
  Local Abbreviation Step2 := (CompTrace.Step byte qwrite request qw_bytes_sp qw_ok mr2).

  Definition fwdf (q : request) : qwrite := fwd_of hostv buffering part q.
  Definition g2 (S : CJ) : list request := s_got _ _ _ (ChainTrace.j2 S).
  Definition f2 (S : CJ) : list qwrite := s_fwd _ _ _ (ChainTrace.j2 S).

  (** ** PES133: the chain, observed at the hop-2 writer and reader *)
  Definition cout (S : CJ) (o : PCChain.obs) : option Vw :=
    match o with PCChain.ORead2 got _ => option_map vw (nth_error got (length (g2 S))) | _ => None end.

  Definition CSys : @SP (option request) (option Vw) :=
    mkSP CJ PCChain.JInit (fun S x y S' => exists o, JStepLM S o S' /\ x = cin o /\ y = cout S o).

  (** ** PES134: what the projection keeps *)
  Lemma read2_got s2 s2' : Step2 s2 (ERead qwrite) s2' ->
    s_got _ _ _ s2' = s_got _ _ _ s2 \/ exists r, s_got _ _ _ s2' = s_got _ _ _ s2 ++ [r].
  Proof. intros St. inversion St; subst; cbn; [right; eexists; reflexivity|left; reflexivity|left; reflexivity]. Qed.

  Theorem cstep_fwd S x y S' : sp_step CSys S x y S' ->
    f2 S' = f2 S ++ map fwdf (olist x) /\ (forall q, x = Some q -> ok_of hostv q = true).
  Proof.
    intros (o & St & -> & _). unfold f2.
    destruct St as [s1 s1' s2 w|s1 s1' s2 w k|s1 s1' s2 d|s1 s1' s2 s2' q S1 G Ok S2|s1 s1' s1'' s2 q|s1 s1' s2
                   |s1 s1' s2|s1 s2 s2' d S2|s1 s2 s2' S2|s1 s2 s2' S2]; cbn [cin olist map ChainTrace.j2];
      try (split; [rewrite app_nil_r; reflexivity|intros q0 E; discriminate E]).
    - split; [exact (step_write _ _ _ _ _ S2)|intros q0 E; injection E as <-; exact Ok].
    - split; [rewrite app_nil_r; exact (step_back _ _ _ _ _ S2 ltac:(intros w E; discriminate E) ltac:(intros w k E; discriminate E))|intros q0 E; discriminate E].
    - split; [rewrite app_nil_r; exact (step_back _ _ _ _ _ S2 ltac:(intros w E; discriminate E) ltac:(intros w k E; discriminate E))|intros q0 E; discriminate E].
    - split; [rewrite app_nil_r; exact (step_back _ _ _ _ _ S2 ltac:(intros w E; discriminate E) ltac:(intros w k E; discriminate E))|intros q0 E; discriminate E].
  Qed.

  Theorem cstep_got S x y S' : sp_step CSys S x y S' ->
    (y = None /\ g2 S' = g2 S) \/ (exists r, x = None /\ y = Some (vw r) /\ g2 S' = g2 S ++ [r]).
  Proof.
    intros (o & St & -> & ->). unfold g2.
    destruct St as [s1 s1' s2 w|s1 s1' s2 w k|s1 s1' s2 d|s1 s1' s2 s2' q S1 G Ok S2|s1 s1' s1'' s2 q|s1 s1' s2
                   |s1 s1' s2|s1 s2 s2' d S2|s1 s2 s2' S2|s1 s2 s2' S2]; cbn [cout ChainTrace.j2]; try (left; split; reflexivity).
    - left. split; [reflexivity|]. inversion S2; subst; reflexivity.
    - left. split; [reflexivity|]. inversion S2; subst; reflexivity.
    - unfold g2. cbn [ChainTrace.j2]. destruct (read2_got _ _ S2) as [E|(r & E)]; rewrite E.
      + left. rewrite (proj2 (nth_error_None _ _)) by lia. split; reflexivity.
      + right. exists r. rewrite nth_error_app2, Nat.sub_diag by lia. split; [reflexivity|split; reflexivity].
    - left. split; [reflexivity|]. inversion S2; subst; reflexivity.
  Qed.

  Lemma cstep_reach S x y S' : sp_step CSys S x y S' -> JReachM S -> JReachM S'.
  Proof. intros (o & St & _) R. exact (ChainTrace.JRStep _ _ _ _ _ _ _ _ R (jstepl_jstep _ _ _ _ _ _ _ _ _ St)). Qed.

  Theorem crun_counts S xs ys S' : SRunTo CSys S xs ys S' ->
    f2 S' = f2 S ++ map fwdf (flat xs) /\ exists G, g2 S' = g2 S ++ G /\ map vw G = flat ys.
  Proof.
    induction 1 as [S|S x y S1 xs ys S2 St _ (IHf & G & IHg & IHm)].
    - split; [rewrite app_nil_r; reflexivity|exists []; split; [rewrite app_nil_r; reflexivity|reflexivity]].
    - destruct (cstep_fwd _ _ _ _ St) as (Ef & _). split; [rewrite IHf, Ef, <- app_assoc, <- map_app; reflexivity|].
      destruct (cstep_got _ _ _ _ St) as [(-> & Eg)|(r & _ & -> & Eg)].
      + exists G. rewrite IHg, Eg. split; [reflexivity|exact IHm].
      + exists (r :: G). rewrite IHg, Eg, <- app_assoc. split; [reflexivity|cbn; rewrite IHm; reflexivity].
  Qed.

  (** ** PES135: the reference pair *)
  Variable KA : qwrite -> Prop.

  Definition mu (q : request) : qwrite := sp_w (fwdf q).
  Definition P1c : @SP request request := of_rel (fun q m => m = q /\ ok_of hostv q = true /\ KA (fwdf q)).
  Definition P2c : @SP request Vw := of_rel (fun m o => o = qw_view (mu m) /\ KA (fwdf m)).
  Definition Wc : @SP request qwrite := of_rel (fun q w => w = mu q /\ ok_of hostv q = true).

  Definition DKA (S : CJ) : Prop := Forall KA (f2 S).

  Theorem wsim_c : WSim Wc P1c mu (fun _ _ => True).
  Proof.
    split; [intros t1 _; exists tt; split; exact Logic.I|].
    intros t1 ws x m t1' _ (-> & Ok & _). exists tt. split; [split; [reflexivity|exact Ok]|exact Logic.I].
  Qed.

  Theorem view_c : P2View P2c mu.
  Proof. intros t2 m o t2' (E & _). exact E. Qed.

  (** ** PES137: the chain inside the buffered reference pair *)
  Variable Rb : request -> request -> Prop.
  Hypothesis Hf2 : faithful_tr qw_bytes_sp qw_full Rb qw_ok mr2.
  Hypothesis Hs2 : accept_stable mr2.

  Definition ViewAgree : Prop := forall r w, Rb r (qw_full w) -> vw r = qw_view (sp_w w).
  Hypothesis HV : ViewAgree.

  Definition CRelC (S : CJ) (c : sp_st (aseq P1c P2c)) : Prop :=
    let '(t1, qu, t2) := c in
    JReachM S /\ exists F, f2 S = map fwdf F /\ length (g2 S) <= length F /\ qu = skipn (length (g2 S)) F.

  Lemma inv2 S : JReachM S -> prefix_by Rb (g2 S) (map qw_full (f2 S)).
  Proof.
    intros R. destruct (chain_trace_safe lim early hostv buffering part mr2 Rb Hf2 Hs2 S R) as ((_ & (_ & P & _) & _) & _).
    exact P.
  Qed.

  Lemma csim S x y S' c : CRelC S c -> sp_step CSys S x y S' -> DKA S' ->
    exists c', OHStep (aseq P1c P2c) c x y c' /\ CRelC S' c'.
  Proof.
    destruct c as ((t1, qu), t2). intros (R & F & Ef & Lf & Eq) St Dk.
    pose proof (cstep_reach _ _ _ _ St R) as R'.
    destruct (cstep_fwd _ _ _ _ St) as (Ef' & Ok).
    destruct (cstep_got _ _ _ _ St) as [(-> & Eg)|(r & -> & -> & Eg)].
    - destruct x as [q|].
      + (* a forward: one left step *)
        cbn [olist map] in Ef'. rewrite Ef in Ef'. change [fwdf q] with (map fwdf [q]) in Ef'. rewrite <- map_app in Ef'.
        assert (Kq : KA (fwdf q)).
        { unfold DKA in Dk. rewrite Ef' in Dk. rewrite Forall_map in Dk. apply Forall_app in Dk as (_ & Dq).
          inversion Dq; assumption. }
        exists (tt, qu ++ [q], t2). split.
        * apply ohs_one. destruct t1. apply (ALeft P1c P2c tt qu t2 q q tt). split; [reflexivity|split; [exact (Ok q eq_refl)|exact Kq]].
        * split; [exact R'|]. exists (F ++ [q]). rewrite Eg. split; [exact Ef'|].
          split; [rewrite length_app; lia|]. rewrite Eq, skipn_app. replace (length (g2 S) - length F) with 0 by lia. reflexivity.
      + (* silent *)
        exists (t1, qu, t2). split; [apply ohs_stutter|]. split; [exact R'|].
        exists F. cbn [olist map] in Ef'. rewrite app_nil_r in Ef'. rewrite Ef', Eg. auto.
    - (* a back-end commit: one right step *)
      cbn [olist map] in Ef'. rewrite app_nil_r in Ef'.
      pose proof (inv2 S' R') as (n & Ln & Fr). rewrite Eg, Ef', Ef, map_map in Fr. rewrite Ef', Ef, !length_map in Ln.
      pose proof (Forall2_length Fr) as Lr. rewrite length_app, length_firstn, length_map in Lr. cbn in Lr.
      assert (Lk : length (g2 S) < length F) by lia.
      destruct (skipn (length (g2 S)) F) as [|m rest] eqn:Es.
      { exfalso. apply (f_equal (@length _)) in Es. rewrite length_skipn in Es. cbn in Es. lia. }
      assert (EF : F = firstn (length (g2 S)) F ++ m :: rest) by (rewrite <- Es; symmetry; apply firstn_skipn).
      assert (Ln1 : length (firstn (length (g2 S)) F) = length (g2 S)) by (rewrite length_firstn; lia).
      assert (Fm : firstn n (map (fun q => qw_full (fwdf q)) F) = map (fun q => qw_full (fwdf q)) (firstn (length (g2 S)) F) ++ [qw_full (fwdf m)]).
      { pose proof (firstn_succ_map (fun q => qw_full (fwdf q)) (firstn (length (g2 S)) F) m rest) as H.
        rewrite Ln1, <- EF in H. replace n with (Datatypes.S (length (g2 S))) by lia. exact H. }
      rewrite Fm in Fr. apply forall2_snoc_inv in Fr as (_ & Rr).
      assert (Km : KA (fwdf m)).
      { unfold DKA in Dk. rewrite Ef', Ef in Dk. rewrite Forall_map in Dk. rewrite EF in Dk.
        apply Forall_app in Dk as (_ & Dm). inversion Dm; assumption. }
      exists (t1, rest, tt). split.
      + apply ohs_one. destruct t2. subst qu. rewrite (HV r (fwdf m) Rr).
        apply (ARight P1c P2c t1 m rest tt (qw_view (sp_w (fwdf m))) tt). split; [reflexivity|exact Km].
      + split; [exact R'|]. exists F. rewrite Ef', Eg, length_app. cbn [length]. split; [exact Ef|]. split; [lia|].
        rewrite EF at 1. rewrite skipn_app, Ln1, skipn_all2 by lia.
        replace (length (g2 S) + 1 - length (g2 S)) with 1 by lia. reflexivity.
  Qed.

  Lemma crun_fwd S xs ys S' : SRunTo CSys S xs ys S' -> exists z, f2 S' = f2 S ++ z.
  Proof. intros T. destruct (crun_counts _ _ _ _ T) as (E & _). eexists. exact E. Qed.

  Lemma crun_sim S xs ys S' c : SRunTo CSys S xs ys S' -> CRelC S c -> DKA S' ->
    exists c', SRunTo (ohide (aseq P1c P2c)) c xs ys c'.
  Proof.
    intros T. revert c. induction T as [S|S x y S1 xs ys S2 St T IH]; intros c Rc Dk.
    - exists c. constructor.
    - destruct (crun_fwd _ _ _ _ T) as (z & Ez).
      assert (D1 : DKA S1) by (unfold DKA in *; rewrite Ez in Dk; apply Forall_app in Dk as (D & _); exact D).
      destruct (csim _ _ _ _ _ Rc St D1) as (c1 & H1 & R1). destruct (IH c1 R1 Dk) as (c' & T').
      exists c'. econstructor; [exact H1|exact T'].
  Qed.

  Theorem chain_aseq : OObsLeOn CSys (aseq P1c P2c) DKA.
  Proof.
    intros h (s & xs & ys & s' & Is & T & Ds & <-). cbn in Is. unfold PCChain.JInit in Is. subst s.
    assert (R0 : CRelC ChainTrace.jinit (tt, [], tt)).
    { split; [apply ChainTrace.JRInit|]. exists []. split; [reflexivity|]. split; reflexivity. }
    destruct (crun_sim _ _ _ _ _ T R0 Ds) as (c' & T').
    apply (proj1 (ohide_oobs (aseq P1c P2c) _)). exists xs, ys. split; [|reflexivity].
    exists (tt, [], tt). split; [split; [exact Logic.I|split; [reflexivity|exact Logic.I]]|].
    destruct (srun_runto _ _ _ _ (runto_srun _ _ _ _ _ T')) as (c'' & _). exact (runto_srun _ _ _ _ _ T').
  Qed.

  (** ** PES138: into [pes130_on] *)
  Theorem pes138 (B : HP3) Rr Lw prof b :
    RAcc B P2c mu Rr -> SysC Wc B Lw prof b ->
    OObsLeOn CSys (JSys Wc B) DKA /\ forall h, OObsOn CSys DKA h -> GuarE Wc h /\ CausalE h.
  Proof.
    intros Ra Sc.
    exact (pes130_on Wc B CSys DKA P1c P2c mu (fun _ _ => True) Rr Lw prof b chain_aseq wsim_c Ra view_c Sc).
  Qed.

  (** ** PES140: on chain traces *)
  Definition pstep (n : nat) (o : PCChain.obs) : list (request + Vw) :=
    match o with
    | PCChain.OFwd q _ => [inl q]
    | PCChain.ORead2 got _ => match nth_error got n with Some r => [inr (vw r)] | None => [] end
    | _ => []
    end.

  Definition pcnt (n : nat) (o : PCChain.obs) : nat :=
    match o with PCChain.ORead2 got _ => length got | _ => n end.

  Fixpoint peshn (n : nat) (t : list PCChain.obs) : list (request + Vw) :=
    match t with [] => [] | o :: t => pstep n o ++ peshn (pcnt n o) t end.

  Fixpoint pcntl (n : nat) (t : list PCChain.obs) : nat :=
    match t with [] => n | o :: t => pcntl (pcnt n o) t end.

  (** The PES observation of a chain trace: forwards in, new back-end
      commits out. *)
  Definition pesh (t : list PCChain.obs) : list (request + Vw) := peshn 0 t.

  Lemma peshn_snoc n t o : peshn n (t ++ [o]) = peshn n t ++ pstep (pcntl n t) o.
  Proof.
    revert n. induction t as [|o' t IH]; intros n; cbn; [rewrite !app_nil_r; reflexivity|].
    rewrite IH, app_assoc. reflexivity.
  Qed.

  Lemma pcntl_snoc n t o : pcntl n (t ++ [o]) = pcnt (pcntl n t) o.
  Proof. revert n. induction t as [|o' t IH]; intros n; [reflexivity|exact (IH _)]. Qed.

  Lemma jstepl_got S o S' : JStepLM S o S' -> pcnt (length (g2 S)) o = length (g2 S').
  Proof.
    unfold g2. destruct 1 as [s1 s1' s2 w|s1 s1' s2 w k|s1 s1' s2 d|s1 s1' s2 s2' q S1 G Ok S2|s1 s1' s1'' s2 q|s1 s1' s2
                   |s1 s1' s2|s1 s2 s2' d S2|s1 s2 s2' S2|s1 s2 s2' S2]; cbn [pcnt ChainTrace.j2]; try reflexivity.
    - inversion S2; subst; reflexivity.
    - inversion S2; subst; reflexivity.
    - inversion S2; subst; reflexivity.
  Qed.

  Lemma ev1_pstep S o S' : JStepLM S o S' -> ev1 (cin o, cout S o) = pstep (length (g2 S)) o.
  Proof.
    destruct o; intros _; cbn [cin cout pstep ev1 olist map app]; try reflexivity.
    destruct (nth_error got (length (g2 S))); reflexivity.
  Qed.

  Theorem hreach_crun hh S : HReach CJ PCChain.obs PCChain.JInit JStepLM hh S ->
    exists xs ys, SRunTo CSys ChainTrace.jinit xs ys S /\ oev (combine xs ys) = pesh (evs hh) /\
      pcntl 0 (evs hh) = length (g2 S).
  Proof.
    induction 1 as [S I0|hh S o S' _ (xs & ys & T & Eo & Ec) St].
    - unfold PCChain.JInit in I0. subst S. exists [], []. split; [constructor|split; reflexivity].
    - exists (xs ++ [cin o]), (ys ++ [cout S o]). split; [apply runto_snoc with (s1 := S); [exact T|exists o; auto]|].
      rewrite evs_app. change (evs [(S, o, S')]) with [o].
      rewrite combine_app by (exact (runto_len _ _ _ _ _ T)). rewrite oev_app. unfold pesh. rewrite peshn_snoc, pcntl_snoc.
      fold (pesh (evs hh)). rewrite Eo, Ec. cbn [combine oev flat_map]. rewrite app_nil_r, (ev1_pstep _ _ _ St).
      split; [reflexivity|exact (jstepl_got _ _ _ St)].
  Qed.

  Theorem pes140_trace (B : HP3) Rr Lw prof b :
    RAcc B P2c mu Rr -> SysC Wc B Lw prof b ->
    forall t, FinTrace CJ PCChain.obs PCChain.obs PCChain.JInit JStepLM (@Some PCChain.obs) t ->
      Forall (fun q => KA (fwdf q)) (ins (pesh t)) ->
      GuarE Wc (pesh t) /\ CausalE (pesh t).
  Proof.
    intros Ra Sc t (hh & S & H & Et) Kt. rewrite proj_some in Et. subst t.
    destruct (hreach_crun hh S H) as (xs & ys & T & Eo & _).
    apply (proj2 (pes138 B Rr Lw prof b Ra Sc)). exists ChainTrace.jinit, xs, ys, S.
    split; [reflexivity|]. split; [exact T|]. split; [|exact Eo].
    destruct (crun_counts _ _ _ _ T) as (Ef & _). unfold DKA. rewrite Ef. cbn. apply Forall_map.
    rewrite <- Eo, (ins_oev xs ys (runto_len _ _ _ _ _ T)) in Kt. exact Kt.
  Qed.

  (** An implementation whose observed traces, on its domain, are chain
      traces ([PCCore.ConformsOn] against [JStepL], observed in full). *)
  Theorem pes140_impl {SI EI : Type} (InitI : SI -> Prop) (StepI : SI -> EI -> SI -> Prop) (lab : EI -> option PCChain.obs)
      (Dom : list (tr SI EI) -> SI -> Prop) (B : HP3) Rr Lw prof b :
    PCCore.ConformsOn SI EI CJ PCChain.obs PCChain.obs InitI StepI lab PCChain.JInit JStepLM (@Some PCChain.obs) Dom ->
    RAcc B P2c mu Rr -> SysC Wc B Lw prof b ->
    forall hh c, HReach SI EI InitI StepI hh c -> Dom hh c ->
      Forall (fun q => KA (fwdf q)) (ins (pesh (INVEvent.proj PCChain.obs lab (evs hh)))) ->
      GuarE Wc (pesh (INVEvent.proj PCChain.obs lab (evs hh))) /\ CausalE (pesh (INVEvent.proj PCChain.obs lab (evs hh))).
  Proof. intros Co Ra Sc hh c H Dc Kt. exact (pes140_trace B Rr Lw prof b Ra Sc _ (Co hh c H Dc) Kt). Qed.
End Chain.
