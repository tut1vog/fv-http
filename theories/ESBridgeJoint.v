(** * ES-VI-E1-C, part 2: the bridge to ES250 and to IP (ES261, ES266–ES270)

    [ESBridgeSim] simulates the concrete front end by ES240's full step on
    a frame sequence.  This file states the scope on [H2Chain]'s joint run,
    applies the simulation to it, lifts ES240's run to ES250's joint
    execution ([ESXJoint.x_lift2]), and relates its delivery log [xmap]
    to the concrete streams and to IP's commits.

    - ES261 [BridgeScope]: [ESBridgeRun.Scope] (every frame accepted,
      [glue] assembles them), no RST_STREAM, the unpadded DATA total at
      most ES's window [W], the concrete stream limit at most ES's [lim].
      [bscope_iff] (INV160): it is decided by [bscope_b] from the frame log
      [h_fr] and the four configuration numbers alone.
    - ES266 [es266]: on every reachable concrete state in the scope, the
      translated events run under [ESBi.brun] from [bi0], and the end
      state satisfies [Inv] with ES-VI-E1-B's receiver state, which is
      [RInv]-related to the concrete HPACK state and stream inputs
      ([SimR], INV151).  [es266_prefix] (INV159): the same at every
      prefix of the frame log.
    - ES267 [es267]: the ES250 joint state reached by submitting ES240's
      deliveries: its [xmap] is ES240's delivery log; each entry is the
      complete message of a concrete stream, renamed, whose header section
      and body are the concrete input's; each stream's accepted complete
      message is in [xmap] exactly once.
    - ES268 [es268]: every IP commit ([h_log], the input of IP's
      [ca2]) whose ES message was complete and accepted at the commit's
      prefix is in [xmap], under the renamed key of the same concrete
      stream.  The two source witnesses are related through the concrete
      stream id, which both carry; they are not assumed equal.
    - ES269 [es269]: the SD140 run in the scope, its ES250 joint state with
      both requests submitted; [es262_rename]: a run whose first stream is
      3, delivered by ES under key (0, 1, 1).
    - ES270 [es270]: IP's [ESBridgeIP.Concl] together with ES266, ES267,
      ES250's conclusions on the joint state, and ES268, on the SD140
      parameters.
    - Boundaries: [bound_rst] (an accepted RST_STREAM followed by DATA on
      the closed stream: the concrete connection accepts it, ES's run does
      not), [bound_win] (a DATA frame above ES's window), [bound_lim] (ES's
      stream limit 0). *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDH1 SDMsg SDSpec
  ESRetry ESPool ESRes ESUnify ESResp INVCore INVEvent INVChain INVInterval INVOblig INVJoint ESGen ESBytes ESBytesRFC ESTerm ESLife
  ESTermRFC ESJoint INVJLife ESJointMain.
From FvHttp Require H2Frame H2Msg H2Wire H2State Hpack H2Glue H2Run.
From FvHttp Require Import ESMux INVMux ESMuxTerm INVMuxTerm ESMuxMain ESFlow INVFlow
  ESFrame INVFrame ESFrameMain ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXHttp.
From FvHttp Require Import H2Chain ESBridgeRun ESBridgeSim.
From FvHttp Require ESBridgeIP ESMsgWitness RelayClose SDObsH23.
From FvHttp Require Import ChainTrace SpFull InstH1 SDObsJoint SDTransJoint SDTransH23 SDTransRun IPXUnify IPSDBridge.
Import ListNotations.

Local Abbreviation Q3 := (bytes * bytes * bytes)%type.

(** ** Prefixes of the translation *)
Section Pre.
Context {Q : Type}.
Variable cf : nat -> nat.
Variable qf : nat -> Q.

Lemma olf_app ol l1 l2 : olf ol (l1 ++ l2) = olf (olf ol l1) l2.
Proof. revert ol. induction l1 as [|f l1 IH]; intros ol; [reflexivity|]. cbn. apply IH. Qed.

Lemma trs_app ol l1 l2 : trs cf qf ol (l1 ++ l2) = trs cf qf ol l1 ++ trs cf qf (olf ol l1) l2.
Proof. revert ol. induction l1 as [|f l1 IH]; intros ol; [reflexivity|]. cbn. rewrite IH, app_assoc. reflexivity. Qed.

Lemma olf_ext ol l : exists r, olf ol l = ol ++ r.
Proof.
  revert ol. induction l as [|f l IH]; intros ol; [exists []; rewrite app_nil_r; reflexivity|].
  cbn. destruct (IH (ol_next ol f)) as (r & E). rewrite E. unfold ol_next.
  destruct (bnew ol f); [exists ([H2Wire.f_sid f] ++ r); rewrite app_assoc; reflexivity|exists r; reflexivity].
Qed.
End Pre.

Lemma olf_firstn ol l k : exists r, olf ol l = olf ol (firstn k l) ++ r.
Proof.
  pose proof (firstn_skipn k l) as E. set (a := firstn k l) in *. set (b := skipn k l) in *.
  rewrite <- E, olf_app. apply olf_ext.
Qed.

Lemma idx_ext ol r s : In s ol -> idx (ol ++ r) s = idx ol s.
Proof.
  induction ol as [|a l IH]; cbn; [intros []|]. intros I.
  destruct (Nat.eqb a s) eqn:E; [reflexivity|]. f_equal. apply IH.
  destruct I as [I|I]; [subst; rewrite Nat.eqb_refl in E; discriminate|exact I].
Qed.

Lemma no_rst_app l1 l2 : no_rst (l1 ++ l2) = no_rst l1 && no_rst l2.
Proof. unfold no_rst. apply forallb_app. Qed.

Lemma rsum_app l1 l2 : rsum (l1 ++ l2) = rsum l1 + rsum l2.
Proof. induction l1 as [|f l1 IH]; cbn; [reflexivity|]. fold (rsum l1). fold (rsum (l1 ++ l2)). rewrite IH. lia. Qed.

(** ** ES261: the scope on the concrete joint run *)
Section J.
Variables (pr : H2State.sprofile) (rl : H2State.role) (limit : nat) (early : bool).
Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
Variables (wb : qwrite -> bytes) (mr2 : CompStream.mreader request byte).
Context {Q D : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable p : H2Msg.mprofile.
Variable W : nat.
Variable cf : nat -> nat.
Variable qf : nat -> Q.

Local Abbreviation HR := (HReach pr rl limit early hostv buffering part hp ch wb mr2).
Local Abbreviation run := (ESBi.brun lim d0 dec info (Hpack.hstate0 hp) (hq hp) p W).
Local Abbreviation fs S := (map fst (h_fr S)).

(** ES261: only the input frames and the configuration. *)
Definition BridgeScope (S : hj) : Prop :=
  Scope S /\ no_rst (fs S) = true /\ rsum (fs S) <= W /\ limit <= lim.

Definition bscope_b (fr : list (H2Wire.frame * bool)) : bool :=
  forallb snd fr && match H2Wire.glue false (map fst fr) with H2Wire.GOk _ => true | _ => false end &&
  no_rst (map fst fr) && Nat.leb (rsum (map fst fr)) W && Nat.leb limit lim.

(** INV160 (audit): the scope is a decidable property of the frame log
    and the configuration; it names no ES state, no simulation relation
    and no source witness. *)
Theorem bscope_iff S : BridgeScope S <-> bscope_b (h_fr S) = true.
Proof.
  unfold BridgeScope, Scope, bscope_b. rewrite !andb_true_iff, !Nat.leb_le. split.
  - intros ((Ok & us & G) & Nr & Wu & Ll). rewrite G. auto.
  - intros ((((Ok & G) & Nr) & Wu) & Ll). split; [|auto]. split; [exact Ok|].
    destruct (H2Wire.glue false (map fst (h_fr S))) as [us| |]; try discriminate G. exists us. reflexivity.
Qed.

Lemma hreach_cok S : HR S -> forallb snd (h_fr S) = true -> cok pr rl limit H2State.conn0 (fs S) = Some (h_c S).
Proof.
  induction 1 as [|S S' H IH St]; [reflexivity|]. intros Ok.
  inversion St as [S0 f res c' hst' I' nw Er Sv Ei Fw Fc | S0 e s2' Be S2]; subst; cbn [h_fr h_c] in *; [|exact (IH Ok)].
  rewrite map_app in *. rewrite forallb_app in Ok. apply andb_true_iff in Ok as (Ok & Of). cbn in Of. rewrite andb_true_r in Of.
  cbn [map fst]. rewrite cok_app, (IH Ok). destruct (H2State.conn_recv pr rl limit (h_c S) f) as [c0| |]; cbn in Of, Sv; try discriminate Of.
  subst c0. reflexivity.
Qed.

(** INV151 on the concrete joint run: ES-VI-E1-B's receiver, related to
    the concrete inputs by [RInv], and ES240's state, related to it by
    [Inv], with the delivery log [DInv]. *)
Definition SimR (S : hj) (s : bstate Q D Hpack.hstate) (ls : list (blbl Q)) : Prop :=
  exists st, rrun hp (rinit hp) (fs S) = Some st /\ RInv (h_hp S, h_in S) st /\
    Inv d0 W cf qf (olf [] (fs S)) (h_c S) st (rsum (fs S)) s /\ DInv p (olf [] (fs S)) st ls.

(** ES266. *)
Theorem es266 S : HR S -> BridgeScope S ->
  exists s ls, run (bi0 d0 hp W) (bevs cf qf (fs S)) = Some (s, ls) /\ SimR S s ls.
Proof.
  intros H Bs. pose proof Bs as ((Ok & Gl) & Nr & Wu & Ll).
  destruct (b1_run pr rl limit early hostv buffering part hp ch wb mr2 S H (conj Ok Gl)) as (st & Rr & R).
  destruct (sim_bevs lim d0 dec info hp p W cf qf pr rl limit (fs S) (h_c S) st (hreach_cok S H Ok) Nr Rr Wu Ll)
    as (s & ls & Rn & I & Di).
  exists s, ls. split; [exact Rn|]. exists st. auto.
Qed.

Lemma cok_split c l1 l2 c' : cok pr rl limit c (l1 ++ l2) = Some c' ->
  exists c1, cok pr rl limit c l1 = Some c1 /\ cok pr rl limit c1 l2 = Some c'.
Proof.
  revert c. induction l1 as [|f l1 IH]; intros c H; [exists c; auto|]. cbn in H |- *.
  destruct (H2State.conn_recv pr rl limit c f); try discriminate H. exact (IH _ H).
Qed.

Lemma rrun_split st l1 l2 st' : rrun hp st (l1 ++ l2) = Some st' ->
  exists st1, rrun hp st l1 = Some st1 /\ rrun hp st1 l2 = Some st'.
Proof.
  revert st. induction l1 as [|f l1 IH]; intros st H; [exists st; auto|]. cbn in H |- *.
  destruct (rstep hp st f); [exact (IH _ H)|discriminate H].
Qed.

Lemma sim_prefix fs0 c st : cok pr rl limit H2State.conn0 fs0 = Some c -> no_rst fs0 = true -> rrun hp (rinit hp) fs0 = Some st ->
  rsum fs0 <= W -> limit <= lim -> forall k,
  exists ck stk sk lsk s ls rest, cok pr rl limit H2State.conn0 (firstn k fs0) = Some ck /\
    rrun hp (rinit hp) (firstn k fs0) = Some stk /\
    run (bi0 d0 hp W) (bevs cf qf (firstn k fs0)) = Some (sk, lsk) /\
    Inv d0 W cf qf (olf [] (firstn k fs0)) ck stk (rsum (firstn k fs0)) sk /\ DInv p (olf [] (firstn k fs0)) stk lsk /\
    run (bi0 d0 hp W) (bevs cf qf fs0) = Some (s, ls) /\ ls = lsk ++ rest.
Proof.
  intros Co Nr Rr Wu Ll k. rewrite <- (firstn_skipn k fs0) in Co, Nr, Rr, Wu.
  destruct (cok_split _ _ _ _ Co) as (ck & C1 & C2). destruct (rrun_split _ _ _ _ Rr) as (stk & R1 & R2).
  rewrite no_rst_app in Nr. apply andb_true_iff in Nr as (N1 & N2). rewrite rsum_app in Wu.
  destruct (sim_bevs lim d0 dec info hp p W cf qf pr rl limit _ ck stk C1 N1 R1 ltac:(lia) Ll) as (sk & lsk & Rk & Ik & Dk).
  destruct (sim_run lim d0 dec info hp p W cf qf pr rl limit (skipn k fs0) _ _ _ _ _ lsk c st Ik Dk C2 N2 R2 ltac:(lia) Ll)
    as (s & ls2 & Rs & _ & _).
  exists ck, stk, sk, lsk, s, (lsk ++ ls2), ls2. split; [exact C1|]. split; [exact R1|]. split; [exact Rk|].
  split; [exact Ik|]. split; [exact Dk|]. split; [|reflexivity].
  rewrite <- (firstn_skipn k fs0) at 1. unfold bevs. rewrite trs_app.
  change (xl0 (MOpen 0) :: trs cf qf [] (firstn k fs0) ++ trs cf qf (olf [] (firstn k fs0)) (skipn k fs0))
    with ((xl0 (MOpen 0) :: trs cf qf [] (firstn k fs0)) ++ trs cf qf (olf [] (firstn k fs0)) (skipn k fs0)).
  rewrite run_app. unfold bevs in Rk. rewrite Rk, Rs. reflexivity.
Qed.

(** INV159 on the concrete joint run: every prefix of the frame log. *)
Theorem es266_prefix S k : HR S -> BridgeScope S ->
  exists c stk sk lsk, in_run hp (in0 hp) (firstn k (h_fr S)) = Some c /\ rrun hp (rinit hp) (firstn k (fs S)) = Some stk /\
    RInv c stk /\ run (bi0 d0 hp W) (bevs cf qf (firstn k (fs S))) = Some (sk, lsk) /\
    (exists ck, cok pr rl limit H2State.conn0 (firstn k (fs S)) = Some ck /\
       Inv d0 W cf qf (olf [] (firstn k (fs S))) ck stk (rsum (firstn k (fs S))) sk) /\
    DInv p (olf [] (firstn k (fs S))) stk lsk.
Proof.
  intros H ((Ok & Gl) & Nr & Wu & Ll).
  destruct (b1_prefix pr rl limit early hostv buffering part hp ch wb mr2 S k H (conj Ok Gl)) as (c & st1 & Ec & R1 & Ri).
  destruct (b1_run pr rl limit early hostv buffering part hp ch wb mr2 S H (conj Ok Gl)) as (st & Rr & _).
  destruct (sim_prefix (fs S) (h_c S) st (hreach_cok S H Ok) Nr Rr Wu Ll k)
    as (ck & stk & sk & lsk & s & ls & rest & C1 & R2 & Rk & Ik & Dk & _).
  rewrite R1 in R2. injection R2 as <-.
  exists c, st1, sk, lsk. split; [exact Ec|]. split; [exact R1|]. split; [exact Ri|]. split; [exact Rk|].
  split; [exists ck; auto|exact Dk].
Qed.

(** ** ES267: ES250's joint state *)
Variables (t : tprofile) (N : nat) (hv1 : bytes) (buf1 : bool) (part1 : bytes -> list bytes).

Local Abbreviation XR := (@XReach Q D Hpack.hstate lim d0 dec info (Hpack.hstate0 hp) (hq hp) p W t byte qwrite Q3 qw_bytes qw_ok
                            (spec_view_mr strict) (fwdx hv1 buf1 part1) N response rfin byte bytes ser_rfc rwok rcls rd_rfc
                            ht_qctx (lctxx hv1 buf1 part1)).

(** The joint state reached by running ES240 and submitting each
    delivered request on its own step. *)
Definition jst (s : bstate Q D Hpack.hstate) (ls : list (blbl Q)) : @ESXJoint.xst Q D Hpack.hstate byte qwrite Q3 response byte bytes :=
  XS byte qwrite Q3 response byte bytes s
     (bsubs t byte qwrite Q3 response byte bytes (binit byte qwrite Q3 request N response byte bytes) 0 (dels ls)) (dels ls).

Lemma jst_reach es s ls : run (bi0 d0 hp W) es = Some (s, ls) -> XR (jst s ls).
Proof.
  intros Rn.
  assert (H0 : XR (XS byte qwrite Q3 response byte bytes (bi0 d0 hp W) (binit byte qwrite Q3 request N response byte bytes) []))
    by (apply RInit; split; [exact (bi0_init d0 hp W)|split; reflexivity]).
  exact (x_lift2 lim d0 dec info (Hpack.hstate0 hp) (hq hp) p W t byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict)
           (fwdx hv1 buf1 part1) N response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv1 buf1 part1)
           _ _ _ es s ls H0 Rn).
Qed.

Local Abbreviation xmapj := (@ESXJoint.xmap Q D Hpack.hstate byte qwrite Q3 response byte bytes).
Local Abbreviation xh2j := (@ESXJoint.xh2 Q D Hpack.hstate byte qwrite Q3 response byte bytes).
Local Abbreviation ol S := (olf [] (fs S)).

Lemma emsg_in ol c st u s s0 m : Inv d0 W cf qf ol c st u s -> emsg st s0 = (RDone, m) -> In s0 ol.
Proof.
  intros ((_ & _ & _ & _ & Hev & _) & _) M. destruct (in_dec Nat.eq_dec s0 ol) as [I|Ni]; [exact I|].
  unfold emsg in M. rewrite (Hev s0 Ni) in M. discriminate M.
Qed.

(** ES267 (INV156, INV157): ES250's delivery log is ES240's, and it is
    exactly the set of accepted complete messages of the concrete
    streams, under their renamed keys. *)
Theorem es267 S : HR S -> BridgeScope S ->
  exists st s ls, rrun hp (rinit hp) (fs S) = Some st /\ run (bi0 d0 hp W) (bevs cf qf (fs S)) = Some (s, ls) /\ SimR S s ls /\
    XR (jst s ls) /\ xh2j (jst s ls) = s /\ xmapj (jst s ls) = dels ls /\ NoDup (map fst (xmapj (jst s ls))) /\
    (forall g1 x q, nth_error (xmapj (jst s ls)) g1 = Some (x, q) ->
       exists i m, i < length (ol S) /\ x = ekey i /\ emsg st (nth i (ol S) 0) = (RDone, m) /\ req_of p m = Some q /\
         i_fs (h_in S (nth i (ol S) 0)) = Some (mhead m) /\ concat (i_data (h_in S (nth i (ol S) 0))) = mbody m) /\
    (forall s0 m q, emsg st s0 = (RDone, m) -> req_of p m = Some q ->
       In s0 (ol S) /\ exists g1, nth_error (xmapj (jst s ls)) g1 = Some (ekey (idx (ol S) s0), q)).
Proof.
  intros H Bs. destruct (es266 S H Bs) as (s & ls & Rn & Sr). pose proof Sr as (st & Rr & Ri & I & (Da & Db)).
  exists st, s, ls. split; [exact Rr|]. split; [exact Rn|]. split; [exact Sr|]. split; [exact (jst_reach _ s ls Rn)|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact (ESXJoint.dels_once lim d0 dec info (Hpack.hstate0 hp) (hq hp) p W _ _ s ls Rn)|]. split.
  - intros g1 x q E. cbn in E. apply nth_error_In in E. destruct (Da x q E) as (i & m & Li & -> & M & Rq).
    exists i, m. split; [exact Li|]. split; [reflexivity|]. split; [exact M|]. split; [exact Rq|].
    exact (b1_msg _ st _ m Ri M).
  - intros s0 m q M Rq. pose proof (emsg_in _ _ _ _ _ s0 m I M) as Is. split; [exact Is|].
    pose proof (Db (idx (ol S) s0) m q (idx_lt _ _ Is)) as B. rewrite idx_nth in B by exact Is.
    destruct (In_nth_error _ _ (B M Rq)) as (g1 & E). exists g1. exact E.
Qed.

(** ES268 (INV158): IP's commit log against ES250's delivery log.  For
    every commit IP records ([h_log], the attribution [ca2] of
    [ESBridgeIP.Concl]), ES's receiver at the commit's prefix has the
    commit's input; when the stream's message is complete and accepted
    there, the same request is in ES250's [xmap] under the renamed key of
    the committed stream. *)
Theorem es268 S : HR S -> BridgeScope S ->
  exists s ls, run (bi0 d0 hp W) (bevs cf qf (fs S)) = Some (s, ls) /\ XR (jst s ls) /\
    forall i sc x, nth_error (h_log S) i = Some (sc, x) ->
      exists k stk, k <= length (h_fr S) /\ rrun hp (rinit hp) (firstn k (fs S)) = Some stk /\
        fe x (sfold (r_ev stk sc)) /\
        forall m q, emsg stk sc = (RDone, m) -> req_of p m = Some q ->
          In sc (ol S) /\ i_fs x = Some (mhead m) /\ concat (i_data x) = mbody m /\
          exists g1, nth_error (xmapj (jst s ls)) g1 = Some (ekey (idx (ol S) sc), q).
Proof.
  intros H Bs. pose proof Bs as ((Ok & Gl) & Nr & Wu & Ll).
  destruct (b1_run pr rl limit early hostv buffering part hp ch wb mr2 S H (conj Ok Gl)) as (st & Rr & _).
  destruct (sim_prefix (fs S) (h_c S) st (hreach_cok S H Ok) Nr Rr Wu Ll 0) as (_ & _ & _ & _ & s & ls & _ & _ & _ & _ & _ & _ & Rn & _).
  exists s, ls. split; [exact Rn|]. split; [exact (jst_reach _ s ls Rn)|].
  intros i sc x El.
  destruct (b1_log pr rl limit early hostv buffering part hp ch wb mr2 S i sc x H (conj Ok Gl) El) as (k & stk & Lk & Rk & Fe & Ms).
  exists k, stk. split; [exact Lk|]. split; [exact Rk|]. split; [exact Fe|]. intros m q M Rq.
  destruct (sim_prefix (fs S) (h_c S) st (hreach_cok S H Ok) Nr Rr Wu Ll k)
    as (ck & stk' & sk & lsk & s' & ls' & rest & _ & Rk' & _ & Ik & (_ & Dk) & Rn' & Ls).
  rewrite Rk in Rk'. injection Rk' as <-. rewrite Rn in Rn'. injection Rn' as <- <-.
  pose proof (emsg_in _ _ _ _ _ sc m Ik M) as Is.
  assert (Ol : exists r, ol S = olf [] (firstn k (fs S)) ++ r).
  { apply olf_firstn. }
  destruct Ol as (r & Er).
  pose proof (Dk (idx (olf [] (firstn k (fs S))) sc) m q (idx_lt _ _ Is)) as B. rewrite idx_nth in B by exact Is.
  specialize (B M Rq). destruct (Ms m M) as (Fs & Bd).
  split; [rewrite Er; apply in_or_app; left; exact Is|]. split; [exact Fs|]. split; [exact Bd|].
  assert (Bi : In (ekey (idx (ol S) sc), q) (dels ls)).
  { rewrite Er, idx_ext by exact Is. rewrite Ls, ESXJoint.dels_app. apply in_or_app. left. exact B. }
  destruct (In_nth_error _ _ Bi) as (g1 & E). exists g1. exact E.
Qed.

End J.

Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** ES269: the SD140 run, bridged to ES250 *)
Local Abbreviation rn lim W fs := (ESBi.brun lim 0 ESMsgWitness.mdec ESMsgWitness.minfo_st (Hpack.hstate0 Hpack.p_std)
  (hq Hpack.p_std) ESBridgeIP.pm0 W (bi0 0 Hpack.p_std W) (bevs (fun i => i) (fun i => i) fs)).
Local Abbreviation HR0 := (HReach H2State.p_lenient H2State.RServer 100 false H2Run.hostv_h2 true H2Run.part_h2 Hpack.p_std
                             H2Run.ch_ex ReqFwdSp.qw_bytes_sp (spec_full_mr strict)).
Local Abbreviation XR0 t N := (@XReach nat nat Hpack.hstate 100 0 ESMsgWitness.mdec ESMsgWitness.minfo_st (Hpack.hstate0 Hpack.p_std)
  (hq Hpack.p_std) ESBridgeIP.pm0 100 t byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) (fwdx H2Run.hostv_h2 true H2Run.part_h2) N
  response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx H2Run.hostv_h2 true H2Run.part_h2)).

Definition v3 (r : request) : bytes * bytes * bytes := (req_method r, req_target r, req_body r).

(** ES269: the concrete SD140 run (streams 1 and 3, request of stream 3
    complete first) is in the scope; ES240's simulation delivers both
    requests, and the ES250 joint state submits them to the HTTP/1.1 side
    in delivery order, keyed by the renamed streams (here the renaming is
    the identity: 1 and 3 are the first and second streams). *)
Theorem es269 N : exists S s ls, HR0 S /\ BridgeScope 100 100 100 S /\
  rn 100 100 (map fst (h_fr S)) = Some (s, ls) /\ XR0 t_base N (jst t_base N s ls) /\
  map fst (ESXJoint.xmap _ _ _ _ _ _ (jst t_base N s ls)) = [ekey 1; ekey 0] /\
  map (fun d => v3 (h1_req t_base (snd d))) (ESXJoint.xmap _ _ _ _ _ _ (jst t_base N s ls)) =
    [(RelayClose.b2 "GET", RelayClose.b2 "/b", []); (RelayClose.b2 "POST", RelayClose.b2 "/a", RelayClose.b2 "hi")].
Proof.
  destruct H2Run.run_d_some as [S HS]. pose proof (H2Run.run_d_reach S HS) as HR. vm_compute in HS. injection HS as <-.
  match type of HR with HReach _ _ _ _ _ _ _ _ _ _ _ ?X => set (S := X) in * end.
  assert (E1 : option_map (fun x => map fst (ESXJoint.dels (snd x))) (rn 100 100 (map fst (h_fr S))) = Some [ekey 1; ekey 0])
    by (vm_compute; reflexivity).
  assert (E2 : option_map (fun x => map (fun d => v3 (h1_req t_base (snd d))) (ESXJoint.dels (snd x))) (rn 100 100 (map fst (h_fr S)))
               = Some [(RelayClose.b2 "GET", RelayClose.b2 "/b", []); (RelayClose.b2 "POST", RelayClose.b2 "/a", RelayClose.b2 "hi")])
    by (vm_compute; reflexivity).
  destruct (rn 100 100 (map fst (h_fr S))) as [(s, ls)|] eqn:Rn; [|discriminate E1].
  cbn [option_map snd] in E1, E2. injection E1 as E1. injection E2 as E2.
  exists S, s, ls. split; [exact HR|]. split.
  { split; [split; [vm_compute; reflexivity|eexists; vm_compute; reflexivity]|]. split; [vm_compute; reflexivity|]. split; vm_compute; lia. }
  split; [exact Rn|]. split.
  { eapply jst_reach. exact Rn. }
  split; [exact E1|exact E2].
Qed.

(** ** ES262: a renaming that is not the identity *)
Definition f3 : H2Wire.frame := H2Wire.mkFrame H2Wire.FT_HEADERS (H2Wire.FL_END_HEADERS + H2Wire.FL_END_STREAM) 3 H2Run.blk1.

(** The concrete connection opens stream 3 as its first stream; ES's
    simulation delivers its request under key (0, 1, 1). *)
Theorem es262_rename : exists c st s ls,
  cok H2State.p_lenient H2State.RServer 100 H2State.conn0 [f3] = Some c /\ rrun Hpack.p_std (rinit Hpack.p_std) [f3] = Some st /\
  rn 100 100 [f3] = Some (s, ls) /\ olf [] [f3] = [3] /\ ren [3] 3 = 1 /\ map fst (ESXJoint.dels ls) = [(0, 1, 1)].
Proof.
  assert (E : option_map (fun x => map fst (ESXJoint.dels (snd x))) (rn 100 100 [f3]) = Some [(0, 1, 1)]) by (vm_compute; reflexivity).
  destruct (rn 100 100 [f3]) as [(s, ls)|] eqn:Rn; [|discriminate E]. injection E as E.
  destruct (cok H2State.p_lenient H2State.RServer 100 H2State.conn0 [f3]) as [c|] eqn:Co; [|vm_compute in Co; discriminate Co].
  destruct (rrun Hpack.p_std (rinit Hpack.p_std) [f3]) as [st|] eqn:Rr; [|vm_compute in Rr; discriminate Rr].
  exists c, st, s, ls. repeat split; auto.
Qed.

(** ** Boundaries of the scope *)
Definition fh1 : H2Wire.frame := H2Wire.mkFrame H2Wire.FT_HEADERS (H2Wire.FL_END_HEADERS + H2Wire.FL_END_STREAM) 1 H2Run.blk1.
Definition frst1 : H2Wire.frame := H2Wire.mkFrame H2Frame.FT_RST_STREAM 0 1 [Byte.x00; Byte.x00; Byte.x00; Byte.x08].
Definition fdat1 : H2Wire.frame := H2Wire.mkFrame H2Wire.FT_DATA 0 1 [Byte.x78].

(** RST_STREAM: the client's complete request, a RST_STREAM, then DATA on
    the closed stream.  The concrete connection (lenient profile) accepts
    every frame and ES-VI-E1-B's receiver reads them, but ES240 has no run
    of the translation: ES's sender automaton refuses DATA after
    END_STREAM ([ESBi.qsend_after_end]). *)
Theorem bound_rst : (exists c, cok H2State.p_lenient H2State.RServer 100 H2State.conn0 [fh1; frst1; fdat1] = Some c) /\
  (exists st, rrun Hpack.p_std (rinit Hpack.p_std) [fh1; frst1; fdat1] = Some st) /\
  no_rst [fh1; frst1; fdat1] = false /\ rn 100 100 [fh1; frst1; fdat1] = None.
Proof. split; [eexists; vm_compute; reflexivity|]. split; [eexists; vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

(** The window: one DATA byte above ES's initial window. *)
Theorem bound_win : (exists c, cok H2State.p_lenient H2State.RServer 100 H2State.conn0 [H2Run.f_open1; H2Run.f_d1] = Some c) /\
  (exists st, rrun Hpack.p_std (rinit Hpack.p_std) [H2Run.f_open1; H2Run.f_d1] = Some st) /\
  rsum [H2Run.f_open1; H2Run.f_d1] = 1 /\ rn 100 0 [H2Run.f_open1; H2Run.f_d1] = None.
Proof. split; [eexists; vm_compute; reflexivity|]. split; [eexists; vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

(** The stream limit: ES's [lim] below the concrete limit. *)
Theorem bound_lim : (exists c, cok H2State.p_lenient H2State.RServer 100 H2State.conn0 [H2Run.f_open1] = Some c) /\
  rn 0 100 [H2Run.f_open1] = None.
Proof. split; [eexists; vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

(** ** ES270: ES240, ES250, ES260 and IP on one concrete run *)
Section Final.
Context {Q D : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable W : nat.
Variable cf : nat -> nat.
Variable qf : nat -> Q.
Variables (t : tprofile) (N : nat) (hv1 : bytes) (buf1 : bool) (part1 : bytes -> list bytes).
Variable pm : H2Msg.mprofile.

Local Abbreviation XR := (@XReach Q D Hpack.hstate lim d0 dec info (Hpack.hstate0 Hpack.p_std) (hq Hpack.p_std) pm W t byte qwrite Q3
                            qw_bytes qw_ok (spec_view_mr strict) (fwdx hv1 buf1 part1) N response rfin byte bytes ser_rfc rwok rcls rd_rfc
                            ht_qctx (lctxx hv1 buf1 part1)).
Local Abbreviation xmapj := (@ESXJoint.xmap Q D Hpack.hstate byte qwrite Q3 response byte bytes).
Local Abbreviation runj := (ESBi.brun lim d0 dec info (Hpack.hstate0 Hpack.p_std) (hq Hpack.p_std) pm W (bi0 d0 Hpack.p_std W)).

Theorem es270 K h :
  let fw := fwd_of H2Run.hostv_h2 true H2Run.part_h2 in
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false H2Run.hostv_h2 true H2Run.part_h2 Hpack.p_std H2Run.ch_ex
               ReqFwdSp.qw_bytes_sp (spec_full_mr strict) in
  ReachH _ (k0 hj (hinit Hpack.p_std)) (KStep hj Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h ->
  rt_ok (h_ws (fst K)) -> BridgeScope 100 lim W (fst K) ->
  let S := fst K in let ol := olf [] (map fst (h_fr S)) in
  (** IP (ipu_h2) with ES-VI-E1-B's bridge (ES260) *)
  ESBridgeIP.Concl H2State.p_lenient H2State.RServer 100 false H2Run.hostv_h2 true H2Run.part_h2 Hpack.p_std H2Run.ch_ex
    ReqFwdSp.qw_bytes_sp (spec_full_mr strict) me_sp ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) me_sp H2Run.hostv_h2 pm K h /\
  exists st s ls, rrun Hpack.p_std (rinit Hpack.p_std) (map fst (h_fr S)) = Some st /\
    (** ES266: ES240's full step simulates the run *)
    runj (bevs cf qf (map fst (h_fr S))) = Some (s, ls) /\ RInv (h_hp S, h_in S) st /\
    Inv d0 W cf qf ol (h_c S) st (rsum (map fst (h_fr S))) s /\ DInv pm ol st ls /\
    (** ES267: ES250's joint state and its delivery log *)
    XR (jst t N s ls) /\ xmapj (jst t N s ls) = dels ls /\ NoDup (map fst (xmapj (jst t N s ls))) /\
    (forall g1 x q, nth_error (xmapj (jst t N s ls)) g1 = Some (x, q) ->
       exists i m, i < length ol /\ x = ekey i /\ emsg st (nth i ol 0) = (RDone, m) /\ req_of pm m = Some q /\
         i_fs (h_in S (nth i ol 0)) = Some (mhead m) /\ concat (i_data (h_in S (nth i ol 0))) = mbody m) /\
    (** ES268: IP's commits against ES250's delivery log *)
    (forall i sc x, nth_error (h_log S) i = Some (sc, x) ->
      exists k stk, k <= length (h_fr S) /\ rrun Hpack.p_std (rinit Hpack.p_std) (firstn k (map fst (h_fr S))) = Some stk /\
        fe x (sfold (r_ev stk sc)) /\
        forall m q, emsg stk sc = (RDone, m) -> req_of pm m = Some q ->
          In sc ol /\ i_fs x = Some (mhead m) /\ concat (i_data x) = mbody m /\
          exists g1, nth_error (xmapj (jst t N s ls)) g1 = Some (ekey (idx ol sc), q)) /\
    (** ES250 on the joint state *)
    XInv lim pm W t byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) (fwdx hv1 buf1 part1) N response rfin byte bytes
      ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv1 buf1 part1) (jst t N s ls).
Proof.
  intros fw Stp HK Rt Bs S ol. pose proof Bs as (Sc & _).
  pose proof (ESBridgeIP.es259 pm K h HK Rt Sc) as C. split; [exact C|].
  pose proof C as C'. unfold ESBridgeIP.Concl in C'. destruct C' as (hx & t1 & t3 & Hx & _).
  assert (HRS : HReach H2State.p_lenient H2State.RServer 100 false H2Run.hostv_h2 true H2Run.part_h2 Hpack.p_std H2Run.ch_ex
                  ReqFwdSp.qw_bytes_sp (spec_full_mr strict) S)
    by (apply SDObsH23.h2_joint_iff; exists hx; exact Hx).
  destruct (es267 H2State.p_lenient H2State.RServer 100 false H2Run.hostv_h2 true H2Run.part_h2 Hpack.p_std H2Run.ch_ex
              ReqFwdSp.qw_bytes_sp (spec_full_mr strict) lim d0 dec info pm W cf qf t N hv1 buf1 part1 S HRS Bs)
    as (st & s & ls & Rr & Rn & (st' & Rr' & Ri & I & Di) & Xr & _ & Xm & Nd & Ea & _).
  rewrite Rr in Rr'. injection Rr' as <-.
  destruct (es268 H2State.p_lenient H2State.RServer 100 false H2Run.hostv_h2 true H2Run.part_h2 Hpack.p_std H2Run.ch_ex
              ReqFwdSp.qw_bytes_sp (spec_full_mr strict) lim d0 dec info pm W cf qf t N hv1 buf1 part1 S HRS Bs)
    as (s2 & ls2 & Rn2 & _ & Lg).
  rewrite Rn in Rn2. injection Rn2 as <- <-.
  exists st, s, ls. split; [exact Rr|]. split; [exact Rn|]. split; [exact Ri|]. split; [exact I|]. split; [exact Di|].
  split; [exact Xr|]. split; [exact Xm|]. split; [exact Nd|]. split; [exact Ea|]. split; [exact Lg|].
  exact (proj1 (hx_es250 lim d0 dec info (Hpack.hstate0 Hpack.p_std) (hq Hpack.p_std) pm W t N hv1 buf1 part1 _ Xr)).
Qed.

End Final.
