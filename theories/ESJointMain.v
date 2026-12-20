(** * ES180, INV70 (file ESJointMain): the HTTP/1.1 two-way end-to-end theorem

    ES-V-I, INV-VII.  One theorem as the entry point of ES-V and INV for
    HTTP/1.1, on one execution of [ESBytes.BStep] read from both sides
    ([ESJoint]).

    [es180_joint]: under the external contracts -- [Hf] (the request
    parser is faithful), [Hs] (acceptance is stable), [Hrd] (the response
    reader frames online, [ESBytes.RdOnline]) and [Hcx] (the reader's
    context is the request's, [ESTermRFC.hcx_of_ieq] for its IP form) --
    every reachable state, i.e. every finite execution prefix, satisfies:
    (a) [INVJLife.JInv] (INV70): six-state classification, one owner for
        every response (interim or final), one final response per
        submission, nothing delivered to a queued submission;
    (b) a completed submission has a final response that was parsed from
        the bytes, generated for its dispatch and delivered to the client
        that sent it;
    (c) every back-end commit names one dispatch, hence one submission;
    (d) along every continuation, every submission's state advances in
        [INVJoint.jadv] order (terminated is never completed).
    [ht_joint_main]: the same with every contract discharged, for HTTP/1.1
    requests written by the RFC serialiser and committed by the RFC
    parser, and responses written by [RSer.rser] and read by
    [Response.spec_resp].

    Safety on finite prefixes only: no response is promised.  Model only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDH1 SDMsg SDSpec
  ESRetry ESPool ESRes ESUnify ESResp INVCore INVEvent INVChain INVInterval INVOblig INVJoint ESGen ESBytes ESBytesRFC ESTerm ESLife
  ESTermRFC ESJoint INVJLife.
Import ListNotations.

Section Main.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Variable N : nat.
  Variable Rsp : Type.
  Variable fin : Rsp -> bool.
  Variables (B Ctx : Type) (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
  Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
  Variable eqv : Rsp -> Rsp -> Prop.
  Variables (qctx : Q' -> Ctx) (lctx : L -> Ctx).
  Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).
  Hypotheses (Hrd : RdOnline Rsp B Ctx ser wok cls rd eqv) (Hcx : forall q l, R q (view (fwd l)) -> qctx q = lctx l).

  Local Abbreviation bst := (bstate A W Q' L Rsp B Ctx).
  Local Abbreviation bevt := (bev W L Rsp).
  Local Abbreviation BSt := (BStep A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).
  Local Abbreviation BI := (fun b : bst => b = binit A W Q' L N Rsp B Ctx).
  Local Abbreviation BReach := (Reach bst bevt BI BSt).
  Local Abbreviation BRun := (BRun A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).
  Local Abbreviation bf := (b_f A W Q' L Rsp B Ctx).
  Local Abbreviation bdl := (b_dl A W Q' L Rsp B Ctx).
  Local Abbreviation fv := (f_v A W Q' L Rsp).
  Local Abbreviation vu := (v_u A W Q' L Rsp).
  Local Abbreviation vdl := (v_dl A W Q' L Rsp).
  Local Abbreviation jstat := (jstat A W Q' L Rsp B Ctx).
  Local Abbreviation jdisp := (jdisp A W Q' L Rsp B Ctx).

  Theorem es180_joint b : BReach b ->
    JInv A W Q' L Rsp B Ctx b /\
    (forall g p, dpos g (jdisp b) = Some p -> jstat b g = JDone ->
       exists m d x, nth_error (vdl (fv (bf b))) m = Some d /\ d_fin Rsp d = true /\ Owner A W Q' L Rsp B Ctx b d g /\
         GeneratedFor A W Q' L Rsp (bf b) m p /\ nth_error (bdl b) m = Some x /\ eqv x (d_rsp Rsp d)) /\
    (forall m le p, nth_error (u_log A W Q' L (vu (fv (bf b)))) m = Some le -> l_src Q' le = Some p ->
       exists g, JId A W Q' L Rsp B Ctx b g p (l_slot Q' le) (l_gen Q' le) (l_idx Q' le)) /\
    (forall es b' g, BRun b es b' -> jadv (jstat b g) (jstat b' g)).
  Proof.
    intros H. split; [exact (jinv A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H)|].
    split; [|split; [exact (fun m le p => id_commit A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b m le p H)|
                     intros es b' g Rn; exact (jstat_run A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b es b' g H Rn)]].
    intros g p D Dn. destruct (jstat_resp A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b g p H D) as (_ & Ej & _).
    assert (Lb : ESLife.blstat A W Q' L Rsp B Ctx b p = LDone) by (rewrite Ej in Dn; destruct (ESLife.blstat A W Q' L Rsp B Ctx b p); first [reflexivity|discriminate Dn]).
    destruct (done_e2e A W Q Q' L wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd eqv qctx lctx Hf Hs Hrd Hcx b p H Lb)
      as (m & d & x & Em & F & C & G & O & Ex & Eq & _).
    exists m, d, x. split; [exact Em|split; [exact F|split; [|split; [exact G|split; [exact Ex|exact Eq]]]]].
    exists p. split; [exact D|split; [exact C|]]. destruct O as (g' & r & Ed & Es).
    destruct (dpos_some g _ p D) as (r' & Ed'). unfold ESJoint.jdisp in Ed'. rewrite Ed in Ed'. injection Ed' as <- <-.
    exists r. exact Es.
  Qed.
End Main.

Section HTTP.
  Variable N : nat.
  Local Abbreviation Q3 := (bytes * bytes * bytes)%type.
  Local Abbreviation HB := (bstate byte qwrite Q3 qwrite response byte bytes).
  Local Abbreviation HReach := (Reach HB (bev qwrite qwrite response) (fun b => b = binit byte qwrite Q3 qwrite N response byte bytes)
    (BStep byte qwrite Q3 qwrite qw_bytes qw_ok (spec_view_mr strict) (fun w => w) response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx ht_lctx)).

  (** Every contract discharged: full HTTP/1.1 in both directions. *)
  Theorem ht_joint_main b : HReach b ->
    JInv byte qwrite Q3 qwrite response byte bytes b /\
    (forall g p, dpos g (jdisp byte qwrite Q3 qwrite response byte bytes b) = Some p ->
       jstat byte qwrite Q3 qwrite response byte bytes b g = JDone ->
       exists m d x, nth_error (v_dl _ _ _ _ _ (f_v _ _ _ _ _ (b_f _ _ _ _ _ _ _ b))) m = Some d /\ d_fin response d = true /\
         Owner byte qwrite Q3 qwrite response byte bytes b d g /\
         GeneratedFor _ _ _ _ _ (b_f _ _ _ _ _ _ _ b) m p /\ nth_error (b_dl _ _ _ _ _ _ _ b) m = Some x /\ rsp_sim x (d_rsp response d)) /\
    (forall m le p, nth_error (u_log _ _ _ _ (v_u _ _ _ _ _ (f_v _ _ _ _ _ (b_f _ _ _ _ _ _ _ b)))) m = Some le -> l_src Q3 le = Some p ->
       exists g, JId byte qwrite Q3 qwrite response byte bytes b g p (l_slot Q3 le) (l_gen Q3 le) (l_idx Q3 le)) /\
    (forall es b' g, BRun byte qwrite Q3 qwrite qw_bytes qw_ok (spec_view_mr strict) (fun w => w) response rfin byte bytes
                       ser_rfc rwok rcls rd_rfc ht_qctx ht_lctx b es b' ->
       jadv (jstat byte qwrite Q3 qwrite response byte bytes b g) (jstat byte qwrite Q3 qwrite response byte bytes b' g)).
  Proof.
    exact (es180_joint byte qwrite Q3 Q3 qwrite qw_bytes qw_view eq qw_ok (spec_view_mr strict) (fun w => w) N response rfin byte bytes
             ser_rfc rwok rcls rd_rfc rsp_sim ht_qctx ht_lctx (spec_view_faithful strict) (spec_view_stable strict) rfc_online ht_hcx b).
  Qed.
End HTTP.
