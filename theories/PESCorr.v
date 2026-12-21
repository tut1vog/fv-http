(** * PES-IV-A (PES121 to PES127): constructing the correspondence
    between a buffered reference pair and the two-sided execution

    [PESSysEntry.pes119] takes the correspondence of a reference system
    with the two-sided execution ([PESSys.ObsCorr], [OrdCorr],
    [StateCorr]) as a hypothesis (PES-O39).  This file constructs it for
    the reference shape the P3 system theorems produce, the buffered
    pair [aseq P1 P2] (P3-III-D1), from local obligations of the two
    components and the system contract.

    - PES123 [WSim], [RAcc], [CRel], [crel_init]: the local obligations.
      [WSim]: a step simulation of the front profile [P1] by the PES
      writer [W], messages mapped to writes by [mu].  [RAcc]: on every
      message the back profile [P2] consumes, the PES reader [B], from a
      related live state, accepts exactly the bytes of that write and
      keeps the connection open.  [P2View]: [P2] outputs the view of the
      write of the message it consumes.  [CRel] relates a buffered state
      to a joint state: writer and reader states related, the sent writes
      are the committed ones followed by the buffer, everything committed
      is delivered and consumed, nothing is closed.
    - PES124 [crel_left], [crel_right]: one buffered step is matched by a
      finite two-sided run with the same ordered visible events: a left
      step by one write, a right step by a delivery and a read.
      [pes124]: every finite run of [aseq P1 P2] has a two-sided
      execution with the same inputs and commits, SD safe and attributed.
    - PES125 [pes125_state], [pes125]: [WSim], [RAcc], [P2View] and the
      system contract give [StateCorr (aseq P1 P2)], hence [OrdCorr].
      The proof is by induction on runs; nothing is enumerated.
    - PES126 [pes126_ord], [pes126_obs]: any reference system ordered
      (resp. visibly) included in [aseq P1 P2] gets [OrdCorr] (resp.
      [ObsCorr]).
    - PES127 [oseq_close_blind], [pes127_close], [crel_open]: closes.  The
      P3 observation drops them: a two-sided execution whose only
      observation is a back-end close has the observation of the initial
      state; the constructed correspondence only reaches executions in
      which neither side has closed.

    Where the premises come from: [WSim], [RAcc] are component
    obligations (the acceptance part of [RAcc] is a local
    acceptance-existence condition: from a related live state an
    accepting read that keeps the connection open exists; it says
    nothing about whether a run ever takes it, so it is not a liveness
    property (PES-F12, [docs/pes-v14.md]); the Profile contract does not
    give it, since a reader that refuses everything meets the contract,
    [PESH1.pes_vacuous]); [P2View] relates the two reference
    models; [SysC] is the system contract; the buffered shape [aseq] is
    system structure; the labels [jin], [jout] are the observation
    projection.  That real implementations behave as [W], [B] is
    implementation evidence, outside this file.

    Model only.  No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst.
From FvHttp Require Import ParserSpace PrefixSufficient ImplContract.
From FvHttp Require Import SDCorrespondence SDSyntax SDCarrier SDH1 SDMsg SDTrans SDGeneric SDGenericH1 SDTransChain SDAudit SDConsolidate.
From FvHttp Require Import ILCore ILExec ILSender ILSD PESH1 PESWriter INVCore P3Core P3Embed PESState PESJoint PESJointInstance PESObs.
From FvHttp Require Import P3Compose P3System P3Joint P3Async P3ADec P3Ord PESSys.
Import ListNotations.

Local Abbreviation Vw := (bytes * bytes * bytes)%type.
Local Abbreviation CSt := (@CompTrace.St byte qwrite Vw).

Lemma carrier_app (a b : list qwrite) : carrier qw_bytes (a ++ b) = carrier qw_bytes a ++ carrier qw_bytes b.
Proof. unfold carrier. apply flat_map_app. Qed.

Lemma skipn_len_app {A} (a b : list A) : skipn (length a) (a ++ b) = b.
Proof. induction a as [|x a IH]; [reflexivity|exact IH]. Qed.

Lemma firstn_len_app' {A} (a b : list A) : firstn (length a) (a ++ b) = a.
Proof. induction a as [|x a IH]; [reflexivity|cbn; f_equal; exact IH]. Qed.

Section Corr.
  Context {X Mid : Type}.
  Variables (W : @SP X qwrite) (B : HP3) (P1 : @SP X Mid) (P2 : @SP Mid Vw) (mu : Mid -> qwrite).

  Local Abbreviation JS := (JSt W B).

  (** ** PES123: the local obligations *)
  Record WSim (Rw : sp_st P1 -> sp_st W -> Prop) : Prop := {
    ws_init : forall t1, sp_init P1 t1 -> exists ws, sp_init W ws /\ Rw t1 ws;
    ws_step : forall t1 ws x m t1', Rw t1 ws -> sp_step P1 t1 x m t1' ->
      exists ws', sp_step W ws x (mu m) ws' /\ Rw t1' ws'
  }.

  Record RAcc (Rr : sp_st P2 -> sp_st B -> Prop) : Prop := {
    ra_init : forall t2, sp_init P2 t2 -> exists r, sp_init B r /\ Rr t2 r;
    ra_step : forall t2 r m o t2', Rr t2 r -> SLive B r -> sp_step P2 t2 m o t2' ->
      exists rq r', sp_step B r (qw_bytes (mu m)) (OAccept rq [] false) r' /\ Rr t2' r'
  }.

  Definition P2View : Prop := forall t2 m o t2', sp_step P2 t2 m o t2' -> o = qw_view (mu m).

  Variables (Rw : sp_st P1 -> sp_st W -> Prop) (Rr : sp_st P2 -> sp_st B -> Prop) (Lw : lang).

  Definition CRel (c : sp_st (aseq P1 P2)) (j : JS) : Prop :=
    let '(t1, q, t2) := c in
    Rw t1 (j_w W B j) /\ WReach W (j_w W B j) /\ Rr t2 (j_r W B j) /\ SLive B (j_r W B j) /\
    Forall (Sat Lw) (map mu q) /\
    exists done got, j_es W B j =
      CSt (done ++ map mu q) [] false (length (carrier qw_bytes done)) got (length (carrier qw_bytes done)) false.

  (** The labels of a constructed step. *)
  Lemma jlab j e j' a c : JStep W B j e j' -> j_ins W B j' = j_ins W B j ++ a -> length a <= 1 ->
    s_got _ _ _ (j_es W B j') = s_got _ _ _ (j_es W B j) ++ c -> length c <= 1 ->
    jin W B j j' = hd_error a /\ jout W B j j' = hd_error c.
  Proof.
    intros St Ea _ Ec _. destruct (xobs_counts W B j e j' St) as (Ei & Eg & _).
    rewrite Ea in Ei. apply app_inv_head in Ei. rewrite Ec in Eg. apply app_inv_head in Eg.
    unfold jin, jout. rewrite <- Ei, <- Eg. split; reflexivity.
  Qed.

  Lemma jsys_step_of j e j' x o : JStep W B j e j' -> jin W B j j' = x -> jout W B j j' = o ->
    sp_step (JSys W B) j x o j'.
  Proof. intros St <- <-. split; [exists e; exact St|split; reflexivity]. Qed.

  Theorem crel_init : WSim Rw -> RAcc Rr -> forall c, sp_init (aseq P1 P2) c ->
    exists j, sp_init (JSys W B) j /\ CRel c j.
  Proof.
    intros Ws Ra ((t1, q), t2) (I1 & -> & I2).
    destruct (ws_init _ Ws t1 I1) as (ws & Iw & Hw). destruct (ra_init _ Ra t2 I2) as (r & Ir & Hr).
    exists (mkJ W B (CompTrace.init byte qwrite Vw) ws r [] []). split; [exists ws, r; auto|].
    cbn. split; [exact Hw|]. split; [exact (RInit _ _ _ _ ws Iw)|]. split; [exact Hr|].
    split; [exact (RInit _ _ _ _ r Ir)|]. split; [constructor|]. exists [], []. reflexivity.
  Qed.

  (** ** PES124: one buffered step, one finite two-sided run *)
  Lemma crel_left Lw' prof b : SysC W B Lw' prof b -> Lw = Lw' -> WSim Rw ->
    forall t1 q t2 j x m t1', CRel (t1, q, t2) j -> sp_step P1 t1 x m t1' ->
      exists j', sp_step (JSys W B) j (Some x) None j' /\ CRel (t1', q ++ [m], t2) j'.
  Proof.
    intros (Cw & _ & _) <- Ws t1 q t2 j x m t1' (Hw & Rw' & Hr & Lr & Fq & done & got & Ej) S1.
    destruct (ws_step _ Ws t1 (j_w W B j) x m t1' Hw S1) as (ws' & Sw & Hw').
    destruct j as [es ws r ins outs]. cbn [j_es j_w j_r j_ins j_outs] in *. subst es.
    set (s := CSt (done ++ map mu q) [] false (length (carrier qw_bytes done)) got (length (carrier qw_bytes done)) false).
    assert (Sh : PESState.HStep AllW (fun _ => MMore) s (EWrite qwrite (mu m))
                   (CSt ((done ++ map mu q) ++ [mu m]) [] false (length (carrier qw_bytes done)) got (length (carrier qw_bytes done)) false))
      by (apply (SWrite byte qwrite Vw qw_bytes AllW (fun _ => MMore) s (mu m)); [exact Logic.I|reflexivity]).
    pose proof (JWrite W B s ws r ins outs x (mu m) ws' _ Sw Sh) as St.
    eexists. split.
    - split; [exists (EWrite qwrite (mu m)); exact St|].
      destruct (jlab _ _ _ [x] [] St eq_refl ltac:(cbn; lia) ltac:(rewrite app_nil_r; reflexivity) ltac:(cbn; lia)) as (E1 & E2).
      rewrite E1, E2. split; reflexivity.
    - cbn [j_es j_w j_r]. split; [exact Hw'|]. split; [exact (RNext _ _ _ _ ws (x, mu m) ws' Rw' Sw)|].
      split; [exact Hr|]. split; [exact Lr|]. split.
      + rewrite map_app. apply Forall_app. split; [exact Fq|]. constructor; [|constructor].
        exact (wscontract_live W Lw Cw ws x (mu m) ws' Rw' Sw).
      + exists done, got. rewrite map_app, app_assoc. reflexivity.
  Qed.

  Lemma avail_next (done rest : list qwrite) w got :
    avail byte qwrite Vw qw_bytes
      (CSt (done ++ w :: rest) [] false (length (carrier qw_bytes done) + length (qw_bytes w)) got (length (carrier qw_bytes done)) false)
    = qw_bytes w.
  Proof.
    unfold avail, wire. cbn [s_fwd s_tail s_dlv s_pos]. rewrite app_nil_r, carrier_app.
    change (carrier qw_bytes (w :: rest)) with (qw_bytes w ++ carrier qw_bytes rest).
    replace (length (carrier qw_bytes done) + length (qw_bytes w) - length (carrier qw_bytes done)) with (length (qw_bytes w)) by lia.
    rewrite skipn_len_app. apply firstn_len_app'.
  Qed.

  Lemma crel_right Lw' prof b : SysC W B Lw' prof b -> Lw = Lw' -> RAcc Rr -> P2View ->
    forall t1 n q t2 j o t2', CRel (t1, n :: q, t2) j -> sp_step P2 t2 n o t2' ->
      exists j', OHStep (JSys W B) j None (Some o) j' /\ CRel (t1, q, t2') j'.
  Proof.
    intros (Cw & Cr & Cb) <- Ra Pv t1 n q t2 j o t2' (Hw & Rw' & Hr & Lr & Fq & done & got & Ej) S2.
    destruct (ra_step _ Ra t2 (j_r W B j) n o t2' Hr Lr S2) as (rq & r' & Sr & Hr').
    cbn [map] in Fq. apply Forall_cons_iff in Fq as (Fn & Fq).
    destruct j as [es ws r ins outs]. cbn [j_es j_w j_r j_ins j_outs] in *. subst es.
    remember (length (carrier qw_bytes done)) as p eqn:Ep.
    remember (length (qw_bytes (mu n))) as k eqn:Ek.
    assert (Lwire : p + k <= length (wire byte qwrite Vw qw_bytes (CSt (done ++ mu n :: map mu q) [] false p got p false))).
    { unfold wire. cbn [s_fwd s_tail]. rewrite app_nil_r, carrier_app, length_app.
      change (carrier qw_bytes (mu n :: map mu q)) with (qw_bytes (mu n) ++ carrier qw_bytes (map mu q)).
      rewrite length_app. lia. }
    assert (Sh1 : PESState.HStep AllW (fun _ => MMore) (CSt (done ++ mu n :: map mu q) [] false p got p false)
                    (EDeliver qwrite (p + k)) (CSt (done ++ mu n :: map mu q) [] false (p + k) got p false)).
    { apply (SDeliver byte qwrite Vw qw_bytes AllW (fun _ => MMore) (CSt (done ++ mu n :: map mu q) [] false p got p false) (p + k));
        [cbn; lia|exact Lwire]. }
    assert (Ne : EDeliver qwrite (p + k) <> ERead qwrite) by discriminate.
    pose proof (JBack W B _ ws r ins outs (EDeliver qwrite (p + k)) _ r Logic.I
                  (SOther B AllW _ r _ _ Ne Sh1)) as St1.
    assert (Eav : avl (CSt (done ++ mu n :: map mu q) [] false (p + k) got p false) = qw_bytes (mu n))
      by (subst p k; apply avail_next).
    set (vq := (req_method rq, req_target rq, req_body rq)).
    assert (Sh2 : PESState.HStep AllW (omr (OAccept rq [] false)) (CSt (done ++ mu n :: map mu q) [] false (p + k) got p false)
                    (ERead qwrite) (CSt (done ++ mu n :: map mu q) [] false (p + k) (got ++ [vq]) (p + k) false)).
    { pose proof (SReadAcc byte qwrite Vw qw_bytes AllW (omr (OAccept rq [] false))
                    (CSt (done ++ mu n :: map mu q) [] false (p + k) got p false) vq [] false eq_refl eq_refl) as H.
      cbn [s_fwd s_tail s_fclosed s_dlv s_got s_pos] in H. unfold avl in Eav. rewrite Eav in H. cbn [length] in H.
      rewrite Nat.sub_0_r, <- Ek in H. exact H. }
    assert (Sr' : sp_step B r (avl (CSt (done ++ mu n :: map mu q) [] false (p + k) got p false)) (OAccept rq [] false) r')
      by (rewrite Eav; exact Sr).
    pose proof (JBack W B _ ws r ins outs (ERead qwrite) _ r' Logic.I (SRead B AllW _ r _ r' _ Sr' Sh2)) as St2.
    assert (Ev : vq = o).
    { rewrite (Pv _ _ _ _ S2). rewrite <- (app_nil_r (qw_bytes (mu n))) in Sr.
      exact (proj1 (live_reads B prof b (Sat Lw) r (mu n) [] rq [] false r' Cr (compatB_sat b Lw Cb) Lr Fn Sr)). }
    assert (Lr' : SLive B r').
    { apply (RNext _ _ _ _ r (avl (CSt (done ++ mu n :: map mu q) [] false (p + k) got p false), OAccept rq [] false) r' Lr).
      split; [exact Sr'|]. unfold hcont. cbn [snd]. discriminate. }
    destruct (jlab _ _ _ [] [] St1 ltac:(rewrite app_nil_r; reflexivity) ltac:(cbn; lia)
                ltac:(rewrite app_nil_r; reflexivity) ltac:(cbn; lia)) as (E1a & E1b).
    destruct (jlab _ _ _ [] [vq] St2 ltac:(rewrite app_nil_r; reflexivity) ltac:(cbn; lia)
                eq_refl ltac:(cbn; lia)) as (E2a & E2b).
    eexists. split.
    - exists [None; None], [None; Some vq]. split.
      + apply (STCons (JSys W B) _ _ _ _ _ _ _ (jsys_step_of _ _ _ _ _ St1 E1a E1b)).
        apply (STCons (JSys W B) _ _ _ _ _ _ _ (jsys_step_of _ _ _ _ _ St2 E2a E2b)). constructor.
      + rewrite Ev. reflexivity.
    - unfold CRel. split; [exact Hw|]. split; [exact Rw'|]. split; [exact Hr'|].
      split; [exact Lr'|].
      split; [exact Fq|]. exists (done ++ [mu n]), (got ++ [vq]).
      rewrite carrier_app, length_app, <- app_assoc. cbn [app]. subst p k.
      change (carrier qw_bytes [mu n]) with (qw_bytes (mu n) ++ []). rewrite app_nil_r. reflexivity.
  Qed.

  (** ** PES125 *)
  Theorem pes125_state prof b : SysC W B Lw prof b -> WSim Rw -> RAcc Rr -> P2View ->
    StateCorr W B (aseq P1 P2) CRel.
  Proof.
    intros Sc Ws Ra Pv. split.
    - exact (crel_init Ws Ra).
    - intros c j x o c' Hc St. destruct c as ((t1, q), t2).
      destruct (astep_inv P1 P2 t1 q t2 x o c' St) as
        [(a & m & t1' & -> & -> & S1 & ->)|(n & q' & o' & t2' & -> & -> & -> & S2 & ->)].
      + destruct (crel_left Lw prof b Sc eq_refl Ws t1 q t2 j a m t1' Hc S1) as (j' & Sj & Hj).
        exists j'. split; [exact (ohs_one _ _ _ _ _ Sj)|exact Hj].
      + exact (crel_right Lw prof b Sc eq_refl Ra Pv t1 n q' t2 j o' t2' Hc S2).
  Qed.

  Theorem pes125 prof b : SysC W B Lw prof b -> WSim Rw -> RAcc Rr -> P2View -> OrdCorr W B (aseq P1 P2).
  Proof. intros Sc Ws Ra Pv. exact (proj1 (pes118 W B _ CRel) (pes125_state prof b Sc Ws Ra Pv)). Qed.

  (** ** PES124: finite runs *)
  Theorem pes124 prof b : SysC W B Lw prof b -> WSim Rw -> RAcc Rr -> P2View ->
    forall c0 xs os c, sp_init (aseq P1 P2) c0 -> SRunTo (aseq P1 P2) c0 xs os c ->
      exists j t, CRel c j /\ JExec W B (j :: t) /\ j_ins W B j = flat xs /\ s_got _ _ _ (j_es W B j) = flat os /\
        SDSafeSt (j_es W B j) (map (j_es W B) (j :: t)) /\ Attr W B j.
  Proof.
    intros Sc Ws Ra Pv. exact (pes117_internal W B (aseq P1 P2) CRel Lw prof b (pes125_state prof b Sc Ws Ra Pv) Sc).
  Qed.

  (** ** PES126 *)
  Theorem pes126_ord prof b Q : SysC W B Lw prof b -> WSim Rw -> RAcc Rr -> P2View ->
    OObsLe Q (aseq P1 P2) -> OrdCorr W B Q.
  Proof. intros Sc Ws Ra Pv Le. exact (oobsle_trans _ _ _ Le (pes125 prof b Sc Ws Ra Pv)). Qed.

  Theorem pes126_obs prof b Q : SysC W B Lw prof b -> WSim Rw -> RAcc Rr -> P2View ->
    VObsLe Q (aseq P1 P2) -> ObsCorr W B Q.
  Proof.
    intros Sc Ws Ra Pv Le vi vo V. exact (oobsle_vobsle _ _ (pes125 prof b Sc Ws Ra Pv) _ _ (Le _ _ V)).
  Qed.

  (** ** PES127: the constructed correspondence never closes *)
  Theorem crel_open c j : CRel c j ->
    s_fclosed _ _ _ (j_es W B j) = false /\ s_bclosed _ _ _ (j_es W B j) = false.
  Proof. destruct c as ((t1, q), t2). intros (_ & _ & _ & _ & _ & done & got & ->). split; reflexivity. Qed.
End Corr.

(** ** PES127: the P3 observation does not see closes *)
Lemma oseq_close_blind {X : Type} (o : list (@xo X)) : oseq (o ++ [XBClose]) = oseq o /\ oseq (o ++ [XFClose]) = oseq o.
Proof. rewrite !oseq_app. split; apply app_nil_r. Qed.

Definition jc : JSt wh (two_req strict) := mkJ wh (two_req strict) (CSt [] [] false 0 [] 0 true) false false [] [].

Theorem pes127_close :
  JExec wh (two_req strict) [jc; j0] /\ ohist wh (two_req strict) [jc; j0] = [XBClose] /\
  oseq (ohist wh (two_req strict) [jc; j0]) = oseq (ohist wh (two_req strict) [j0]) /\
  bcl_of (ohist wh (two_req strict) [jc; j0]) <> bcl_of (ohist wh (two_req strict) [j0]).
Proof.
  assert (X0 : JExec wh (two_req strict) [j0]) by exact (JXInit wh (two_req strict) false false eq_refl eq_refl).
  assert (Ne : EBClose qwrite <> ERead qwrite) by discriminate.
  assert (St : JStep wh (two_req strict) j0 (EBClose qwrite) jc).
  { exact (JBack wh (two_req strict) t0 false false [] [] (EBClose qwrite) _ false Logic.I
             (SOther (two_req strict) AllW t0 false _ _ Ne (SBClose byte qwrite Vw qw_bytes AllW (fun _ => MMore) t0))). }
  split; [exact (JXStep _ _ j0 [] _ jc X0 St)|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|vm_compute; discriminate].
Qed.
