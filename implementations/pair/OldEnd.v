(** * DELTA-O92 (file OldEnd): an answered request that is never read whole

    [ServeTwo.may_end] is a step of one origin: it may close while the rest of
    a body that it throws away is still to come.  It says nothing of the
    others, and not why the origin closes.  nginx has a reason if the rest does
    not come: lingering_timeout, 5 s, and lingering_time, 30 s.  That takes
    time, so an execution in which no time passes does not show it.

    [end_by_timer] is one execution of [CacheWorld.qhist] with the defaults, from
    the start:
    - client 1 sends a POST; of the request that nginx writes, the last octet of
      the body does not arrive at the origin.  The origin answers, and client 1
      has the whole response.  This takes no time ([c]);
    - five seconds pass, and nobody does anything;
    - the worker of the origin reads its clock, and its timer is due;
    - it closes the connection, and the note names the timer ([d]).  The
      request is answered, and will never be read whole.  nginx has done nothing
      with the connection since it was kept, and has not seen the close.

    That no execution has such a note at time 0 is [LifeTime.timed_late].

    [keep_gap], [not_by_keep]: the other question of time in the older
    instances.  In those of [OldTwo] nginx closes the connection of client 0
    while the one to the origin stays idle; keepalive_timeout is not the
    reason if it is longer than 60 s.  [keep_gap_75], [not_by_keep_75] are for
    the default of 75 s, [keep_gap_65], [not_by_keep_65] for the 65 s of the
    configuration that comes with nginx.

    The octets, the loss and the durations are chosen; the steps are those of
    the model, and no program was run.  No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia.
From FvHttp Require NgxPassed.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RSer RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse NgxBodies NgxChunkNormal.
From DMNginx Require NgxChunk NgxServe NgxEnds.
From DMNgxProxy Require NgxProxy NgxProxyLife NgxProxyWide NgxProxyChunk.
From DMJoint Require Import PairRun PairTwo ServeRun.
From DMJoint Require ReqAgree ReqMade ChunkRun.
From IVPair Require Import PoolView PoolLoans PoolWorld WholeWit PoolTwo PoolRefuse RefuseWorld PoolChunk ChunkWorld ChunkFacts OuterClient OuterWorld OuterFacts OuterSides.
From IVPair Require Import TryBook TcpLine TcpWorld TcpFail TcpFacts TcpLift TcpWhen LifeWorld LifeTime LifeEnd LifeOld CapWorld CapTime CapOld CacheWorld CacheFacts CacheOld TcpOld OldKept OldOne Near.
From IVPair Require ChunkTwo TryRule TryConn TryFacts TryTwo ServeTwo TcpTwo.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zsb := (ReqLineStep.zs hostb).
Local Abbreviation len := List.length.
Module X := DMNgxProxy.NgxProxy.
Module NV := DMNginx.NgxServe.
Module NE := DMNginx.NgxEnds.
Module S2 := IVPair.ServeTwo.
Local Abbreviation returns := (fun c => In c (NV.codes_of NV.Returns)).

Lemma conn_dec (i j : conn) : {i = j} + {i <> j}. Proof. decide equality; apply Nat.eq_dec. Qed.

(** ** A close of nginx beside an idle connection to the origin *)
(** keepalive_timeout is [keep_ms] toward a client and 60 s toward an origin,
    and a worker handles the earlier deadline first.  So if it is that timer
    which closes the client's connection, each connection to the origin that is
    idle then was idle for [keep_ms] - 60 s less at least: 15 s with the default
    of 75 s ([keep_gap_75]), 5 s with the 65 s of the configuration that comes
    with nginx ([keep_gap_65]).  With 60 s or less it says nothing.  In the
    instances of [OldTwo] the connection to the origin is given back before the
    response of client 0 is finished: there nginx closes for another reason. *)
Theorem keep_gap {Tm : times} t W i c e x : Tidy t -> First_due t W (Slot i Back false) e -> e_kind e = KKeep -> qowner t (Slot (Up c) Front false) = Some W -> t_ent t (Slot (Up c) Front false) = Some x -> e_kind x = KIdle ->
  e_set e + keep_ms <= e_set x + 60 * 1000.
Proof.
  intros T (O & E & _ & Fi) K Ow Ex Kx. pose proof (Fi _ _ Ow Ex) as L. pose proof (td_right _ T (Slot i Back false)) as R. pose proof (td_right _ T (Slot (Up c) Front false)) as R'. unfold Right in R, R'. rewrite E in R. rewrite Ex in R'.
  destruct R as (_ & _ & _ & _ & R), R' as (_ & _ & _ & _ & R'). rewrite K in R. rewrite Kx in R'. specialize (R eq_refl). specialize (R' eq_refl). change (lo KKeep) with keep_ms in R. change (lo KIdle) with (60 * 1000) in R'. lia.
Qed.
Corollary not_by_keep {Tm : times} t W i c e x : 60 * 1000 < keep_ms -> Tidy t -> e_kind e = KKeep -> qowner t (Slot (Up c) Front false) = Some W -> t_ent t (Slot (Up c) Front false) = Some x -> e_kind x = KIdle -> e_set x <= e_set e -> ~ First_due t W (Slot i Back false) e.
Proof. intros Lg T K Ow Ex Kx L F. pose proof (keep_gap _ _ _ _ _ _ T F K Ow Ex Kx). lia. Qed.
Corollary keep_gap_75 t W i c e x : Tidy (Tm := keep75) t -> First_due t W (Slot i Back false) e -> e_kind e = KKeep -> qowner t (Slot (Up c) Front false) = Some W -> t_ent t (Slot (Up c) Front false) = Some x -> e_kind x = KIdle -> e_set e + 15 * 1000 <= e_set x.
Proof. intros T F K Ow Ex Kx. pose proof (keep_gap (Tm := keep75) _ _ _ _ _ _ T F K Ow Ex Kx) as Q. change (@keep_ms keep75) with (75 * 1000) in Q. lia. Qed.
Corollary keep_gap_65 t W i c e x : Tidy (Tm := keep65) t -> First_due t W (Slot i Back false) e -> e_kind e = KKeep -> qowner t (Slot (Up c) Front false) = Some W -> t_ent t (Slot (Up c) Front false) = Some x -> e_kind x = KIdle -> e_set e + 5 * 1000 <= e_set x.
Proof. intros T F K Ow Ex Kx. pose proof (keep_gap (Tm := keep65) _ _ _ _ _ _ T F K Ow Ex Kx) as Q. change (@keep_ms keep65) with (65 * 1000) in Q. lia. Qed.
Corollary not_by_keep_75 t W i c e x : Tidy (Tm := keep75) t -> e_kind e = KKeep -> qowner t (Slot (Up c) Front false) = Some W -> t_ent t (Slot (Up c) Front false) = Some x -> e_kind x = KIdle -> e_set x <= e_set e -> ~ First_due t W (Slot i Back false) e.
Proof. intros T K Ow Ex Kx L F. pose proof (keep_gap_75 _ _ _ _ _ _ T F K Ow Ex Kx). lia. Qed.
Corollary not_by_keep_65 t W i c e x : Tidy (Tm := keep65) t -> e_kind e = KKeep -> qowner t (Slot (Up c) Front false) = Some W -> t_ent t (Slot (Up c) Front false) = Some x -> e_kind x = KIdle -> e_set x <= e_set e -> ~ First_due t W (Slot i Back false) e.
Proof. intros T K Ow Ex Kx L F. pose proof (keep_gap_65 _ _ _ _ _ _ T F K Ow Ex Kx). lia. Qed.

(** ** Steps in which nothing is said, lent or read *)
Lemma still_within {Tm : times} ca ph c t' : CapWorld.Fact ca ph c -> (forall i, s_cur (back (t_w t') i) = s_cur (back (t_w (r_t c)) i)) -> (forall k d, ~ Ends (t_w (r_t c)) (t_w t') k d) -> (forall i, took (t_w t') i Back = took (t_w (r_t c)) i Back) ->
  (forall i x e, last_next ca ph c t' i = Some x -> t_ent t' (rs i) = Some e -> t_ent (r_t c) (rs i) = Some e) -> Within ca ph c t'.
Proof.
  intros F Cu En Tk Te. split.
  - intros i o o' E E' P So Ke. rewrite Cu, E in E'. injection E' as <-. destruct P as [P|P]; [congruence|]. destruct (fa_dn _ _ _ F i) as (_ & Fo). destruct (Fo o E) as (F1 & _). rewrite (F1 P) in Ke. discriminate Ke.
  - intros k d E. destruct (En k d E).
  - intros i x _ N. contradiction (N (Tk i)).
  - intros i x e L E _. left. exact (Te i x e L E).
Qed.

Section WIT.
Context {Tm : times}.
Variables (ro : rrole) (lv : level) (ph : nat).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation rfc := (fun k : nat => by_rfc (cc k)).
Local Abbreviation Cstep := (cstep dcaps ph rfc cdp cds hostb).
Local Abbreviation Tstep := (tstep rfc cdp cds hostb).
Local Abbreviation Reached := (CReach dcaps ph rfc cdp cds hostb).
Lemma ends_same w k d : ~ Ends w w k d. Proof. intros (A & B). congruence. Qed.
Lemma one_dec : 0 < cp_req dcaps /\ 0 < cu_req dcaps. Proof. cbn. lia. Qed.
Lemma reached_fact c : Reached c -> CapWorld.Fact dcaps ph c.
Proof. intros (h & M & H & <-). exact (fact_all _ _ _ _ _ _ (proj1 one_dec) (proj2 one_dec) h M M H (le_n M)). Qed.

(** With the queue *)
Local Abbreviation Qstep := (qstep dcaps ph rfc cdp cds hostb).
Definition QReach (q : qworld) : Prop := exists h N, qhist dcaps ph rfc cdp cds hostb h N /\ h N = q.
Lemma q_under q : QReach q -> Reached (z_c q).
Proof. intros (h & N & H & <-). exists (fun n => z_c (h n)), N. split; [exact (cache_under _ _ _ _ _ _ _ _ H)|reflexivity]. Qed.
Lemma q_rank q : QReach q -> Rank dcaps ph q.
Proof. intros (h & N & H & <-). exact (ranks dcaps ph rfc cdp cds hostb (proj1 one_dec) (proj2 one_dec) h N N H (le_n N)). Qed.
Lemma step_on q q' : QReach q -> Qstep q q' -> QReach q'.
Proof. intros (h & N & H & <-) S. exists (Hist.goes_on h N q'), (Datatypes.S N). split; [exact (Hist.hist_on _ _ _ _ _ H S)|apply Hist.goes_last]. Qed.
(** nginx does nothing as a proxy: the queues stay, and no room is made. *)
Lemma quiet_turns q t' : Rank dcaps ph q -> o_px (t_w t') = o_px (z_w q) -> (forall W, z_out q W = None) -> Turns dcaps q t' (fun _ => None).
Proof.
  intros R E O. split.
  - intros W k d _ (T & T'). unfold tx_of in *. rewrite E in T'. congruence.
  - intros W c I Q. apply (ra_in _ _ _ R) in I as (F & _). assert (Q' : quit (z_w q) (Up c) Front = true) by (cbn [quit] in *; unfold con_o in *; rewrite <- E; exact Q). rewrite (CapWorld.open_quit _ _ (proj1 F)) in Q'. discriminate Q'.
  - intros W. apply OuNone, O.
Qed.

(** ** The moment at which client 1 has its answer *)
Definition q_end : slot := rs (Up 0).
Record Early_at (z : qworld) (m : cst) (q : Q.req) (lh : list S.line) (tr : list call) : Prop := mkEarlyAt {
  ea_reach : QReach z; ea_out : forall W, z_out z W = None; ea_steady : Steady (r_t (z_c z)); ea_zero : At0 (r_t (z_c z));
  ea_ev : o_ev (t_w (r_t (z_c z))) 1 = S2.xdone; ea_made : made_by (shown (t_w (r_t (z_c z)))) 1 0 (Passed 0 0 0); ea_cs : m_cs (o_px (t_w (r_t (z_c z)))) = [S2.kept0];
  ea_or : o_or (t_w (r_t (z_c z))) 0 = S2.part_done m q lh tr; ea_run : NV.serve_run cds returns (o_or (t_w (r_t (z_c z))) 0);
  ea_there : arrived (t_l (r_t (z_c z))) (Up 0) Front = len upart; ea_none : forall i s, told (t_l (r_t (z_c z))) i s = None; ea_saw : forall k, l_saw (t_l (r_t (z_c z))) k = false;
  ea_tx : forall k, q_tx (m_cl (o_px (t_w (r_t (z_c z)))) k) = None; ea_bare : Forall (fun x => timed x = false) (l_log (t_l (r_t (z_c z)))) }.
Theorem early_at : exists c m q lh tr, Early_at c m q lh tr.
Proof.
  destruct (S2.early_there ro lv) as (h & M & m & q & lh & tr & H & Sv & E1 & Mb & Cs & Eo & Se & Cl & Co & Tx).
  assert (Ov : forall u, In u (m_cs (o_px (h M))) -> ~ Over u) by (rewrite Cs; intros u [<-|[]] (O & _); discriminate O).
  assert (Ca : Calm (h M)) by (apply calm_of; [exact Se|intros k; destruct (Cl k) as ((A & B & _) & _); auto|intros e; exact (proj1 (Co e))|exact Ov]).
  destruct (lift_at _ _ _ _ h M _ H Ca (as_read _ _ _ _ h M H)) as (g & N & f & G & Al). pose proof (al_end _ _ _ _ _ _ Al) as Fm.
  pose proof (al_same _ _ _ _ _ _ Al M (le_n M)) as Ew. pose proof (al_when _ _ _ _ _ _ Al M 0 (le_n M)) as Aw. cbv beta in Aw. pose proof (fun k => al_saw _ _ _ _ _ _ Al M k (le_n M)) as As. pose proof (fun i s => al_told _ _ _ _ _ _ Al M i s (le_n M)) as At_. rewrite Fm in *.
  destruct (one_enters rfc cdp cds hostb dcaps ph g N) as (d & K & f' & D & Fk & _ & A); try (cbn [dcaps cp_req cu_req c_drain cu_room]; lia); rewrite ?Ew.
  { exact G. }
  { rewrite Cs. cbn. lia. }
  { apply (shut_open _ _ _ _ g N G). rewrite Ew. unfold con_o. rewrite Cs. intros u E. injection E as <-. reflexivity. }
  { intros i. pose proof (lived_any _ _ _ _ h M M i H (le_n M)) as L. destruct i as [k|e]; cbn [back] in *; [pose proof (proj2 (Cl k))|pose proof (proj2 (Co e))]; cbn [dcaps cp_req]; lia. }
  { intros d0. unfold CapWorld.asks, PoolView.asked_on. rewrite Cs. destruct d0 as [|[|d0]]; cbn; lia. }
  destruct (A N (le_n N)) as (_ & El & Sy & Z & Ou). rewrite Fk in *. unfold z_t in *. assert (Wl : t_w (r_t (z_c (d K))) = h M) by (unfold t_w; rewrite El; exact Ew).
  exists (d K), m, q, lh, tr. split; rewrite ?Wl; auto.
  - exists d, K. split; [exact (go_hist _ _ _ _ _ _ _ _ D)|reflexivity].
  - unfold arrived in *. rewrite El. cbn [with_log l_dir]. rewrite Aw. cbn [took]. rewrite Eo. vm_compute. reflexivity.
  - intros i s. unfold told in *. rewrite El. cbn [with_log l_dir]. destruct (d_told (l_dir (g N) i s)) eqn:T; [|reflexivity]. destruct (At_ i s ltac:(rewrite T; discriminate)) as (_ & e & _ & _ & Q). cbn [quit] in Q. unfold con_o in Q. rewrite Cs in Q. destruct e as [|[|e]]; discriminate Q.
  - intros k. rewrite El. exact (As k).
  - rewrite El. cbn [with_log l_log]. apply Forall_forall. intros x I. apply in_map_iff in I as (y & <- & _). apply plain_untimed.
Qed.

(** ** Five seconds later *)
Record Ended (c d : cworld) : Prop := mkEnded {
  en_now : t_now (r_t d) = 5 * 1000 /\ t_clk (r_t d) (Or 0) = 5 * 1000;
  en_log : l_log (t_l (r_t d)) = l_log (t_l (r_t c)) ++ [NtShut (Up 0) (ReTimer TmDrain)];
  en_same : o_ev (t_w (r_t d)) = o_ev (t_w (r_t c)) /\ o_px (t_w (r_t d)) = o_px (t_w (r_t c)) /\ forall e, e <> 0 -> o_or (t_w (r_t d)) e = o_or (t_w (r_t c)) e;
  en_line : l_dir (t_l (r_t d)) = l_dir (t_l (r_t c));
  en_or : let o := o_or (t_w (r_t c)) 0 in let o' := o_or (t_w (r_t d)) 0 in NV.serves cds returns o o' /\ s_shut o' = true /\ NV.Answered o' 0 /\ NE.OriginRequestAbandoned o' 0 /\ NV.reading_of o' 0 = NV.RPart /\ s_got o' = s_got o }.
Theorem waits_out z m q lh tr : Early_at z m q lh tr -> exists z', star Qstep z z' /\ Ended (z_c z) (z_c z').
Proof.
  intros [Rz Ou Sy (Z1 & Z2 & Z3) Ev Mb Cs Eo Sv Ar No Sa Tx _]. pose proof (q_under _ Rz) as Rc. pose proof (reached_fact _ Rc) as Fc. set (c := z_c z) in *. set (t := r_t c) in *. pose proof (sy_tidy _ Sy) as Td.
  assert (U : Under cdp cds hostb (t_l t)) by (destruct Rc as (h & M & H & Eh); unfold t; rewrite <- Eh; exact (life_base _ _ _ _ _ _ M (cap_under _ _ _ _ _ _ _ _ H) (le_n M))).
  assert (Ac : t_acc t (Up 0) = Some (Or 0)).
  { destruct (sy_acc _ Sy (Up 0)) as [Q|Q]; [|exact Q]. exfalso. destruct Rc as (h & M & H & Eh). assert (B : back (t_w t) (Up 0) = s0) by (unfold t; rewrite <- Eh; apply (unaccepted _ _ _ _ _ _ M (Up 0) (cap_under _ _ _ _ _ _ _ _ H) (le_n M)); rewrite Eh; exact Q). cbn [back] in B. rewrite Eo in B. discriminate B. }
  assert (Pr : t_ph t (Or 0) = Run) by (destruct (sy_ph _ Sy (Up 0)) as [Q|Q]; [|exact Q]; exfalso; exact (td_off _ Td _ Q q_end Ac)).
  assert (Kd : forall l, o_or (l_w l) 0 = S2.part_done m q lh tr -> kind_of l q_end = Some KDrain) by (intros l E; unfold kind_of; cbn [q_end rs q_i q_s q_wr back]; rewrite E; vm_compute; reflexivity).
  assert (Ee : exists s0_, t_ent t q_end = Some (Ent KDrain s0_ (5 * 1000))).
  { pose proof (td_right _ Td q_end) as R. unfold Right, has, qowner, owner in R. cbn [q_end rs q_i q_s at_end] in R. rewrite Ac, Pr in R. cbn [alive] in R. rewrite (Kd _ Eo) in R. change (Slot (Up 0) Back false) with q_end in R.
    destruct (t_ent t q_end) as [[k s0_ d]|] eqn:E; [|discriminate R]. destruct R as (K & _). injection K as <-. pose proof (Z3 _ _ E) as Q. cbn [e_due e_kind] in Q. rewrite Q. exists s0_. reflexivity. }
  destruct Ee as (s0_ & Ee).
  (* the time passes *)
  set (t1 := TW (t_l t) (5 * 1000) (t_clk t) (t_ph t) (t_acc t) (t_own t) (t_ent t)). assert (T1 : Tstep t t1) by (apply TsTick; rewrite Z1; lia).
  set (zn := fun (z0 : qworld) t' => QW (next dcaps ph (z_c z0) t') (ord_next z0 t') (fun _ => None)).
  assert (C1 : Qstep z (zn z t1)) by (apply QsStep; [exact T1| |apply quiet_turns; [exact (q_rank _ Rz)|reflexivity|exact Ou]]; apply still_within; [exact Fc|reflexivity|intros k d; apply ends_same|reflexivity|intros i x e _ E; exact E]).
  set (z1 := zn z t1) in *. set (c1 := next dcaps ph c t1) in *. pose proof (step_on _ _ Rz C1) as R1. pose proof (reached_fact _ (q_under _ R1)) as F1. change (z_c z1) with c1 in F1.
  (* the worker knows *)
  set (t2 := TW (t_l t) (5 * 1000) (set_w (Or 0) (5 * 1000) (t_clk t)) (t_ph t) (t_acc t) (t_own t) (t_ent t)).
  assert (T2 : Tstep t1 t2).
  { apply (TsClock _ _ _ _ t1 (Or 0)); [cbn [t1 t_ph]; now rewrite Pr|]. intros q0 e _ E. cbn [t1 t_clk t_ph t_ent] in *. rewrite Z2, (Z3 _ _ E). split; [destruct (e_kind e); first [vm_compute; lia|pose proof keep_least; cbn [hi lo]; lia]|congruence]. }
  assert (C2 : Qstep z1 (zn z1 t2)) by (apply (QsStep dcaps ph rfc cdp cds hostb z1 t2); [exact T2| |apply quiet_turns; [exact (q_rank _ R1)|reflexivity|reflexivity]]; apply still_within; [exact F1|reflexivity|intros k d; apply ends_same|reflexivity|intros i x e _ E; exact E]).
  set (z2 := zn z1 t2) in *. set (c2 := next dcaps ph c1 t2) in *. pose proof (step_on _ _ R1 C2) as R2. pose proof (reached_fact _ (q_under _ R2)) as F2. change (z_c z2) with c2 in F2.
  (* and closes *)
  set (w := t_w t) in *. destruct (S2.may_end_so _ (S2.done_early m q lh tr) eq_refl) as (Ms & Ma & Mn & Mr & Mg). set (oa := S2.part_done m q lh tr) in *. set (oz := closes oa) in *.
  set (w' := OWorld (o_ev w) (o_px w) (put 0 oz (o_or w))). set (l' := LW w' (l_dir (t_l t)) (l_cut (t_l t)) (sent_next (t_l t) w') (l_saw (t_l t)) (l_log (t_l t) ++ [NtShut (Up 0) (ReTimer TmDrain)])).
  assert (Bk : forall i, i <> Up 0 -> back w' i = back w i) by (intros [k|[|e]] N; [reflexivity|contradiction N; reflexivity|cbn [back w' o_or]; apply put_off; discriminate]).
  assert (B0 : back w' (Up 0) = oz) by (cbn [back w' o_or]; apply put_at). assert (Bo : back w (Up 0) = oa) by exact Eo.
  assert (Cu : forall i, s_cur (back w' i) = s_cur (back w i)) by (intros i; destruct (conn_dec i (Up 0)) as [->|N]; [rewrite B0, Bo; reflexivity|now rewrite (Bk i N)]).
  assert (Tk : forall i, took w' i Back = took w i Back) by (intros i; destruct i as [k|[|e]]; [reflexivity| |]; cbn [took w' o_or]; [rewrite put_at, Eo; vm_compute; reflexivity|now rewrite put_off by discriminate]).
  assert (Ne : forall k d, ~ Ends w w' k d) by (intros k d; exact (ends_same w k d)).
  assert (L3 : lstep rfc cdp cds hostb (t_l t) l').
  { apply LsDo.
    - apply (OwOrigin rfc cdp cds hostb w 0 S2.kept0 oz); [rewrite Cs; reflexivity|rewrite Eo; exact (proj1 Ms)|]. exists up2. split; [apply starts_refl|]. split; [exists ulast; vm_compute; reflexivity|vm_compute; discriminate].
    - split.
      + intros i s. assert (Q : took w' i s = took w i s) by (destruct s; [destruct i; reflexivity|apply Tk]). rewrite Q. exact (fi_read _ (un_fit _ _ _ _ U) i s).
      + intros i s. left. destruct i as [k|[|e]], s; try reflexivity; cbn [wrote w' o_or]; first [rewrite put_at; change (o_or (l_w (t_l t)) 0) with (o_or w 0); rewrite Eo; reflexivity|rewrite put_off by discriminate; reflexivity].
      + intros k. left. reflexivity.
      + intros i G G' _. exfalso. change (l_w (t_l t)) with w in G. destruct (conn_dec i (Up 0)) as [->|N]; [rewrite B0 in G'; discriminate G'|rewrite (Bk i N) in G'; congruence].
      + intros k Q. rewrite Sa in Q. discriminate Q.
    - apply NsShut; [exact Ne| |]; change (l_w (t_l t)) with w; [split; [rewrite Bo; reflexivity|rewrite B0; reflexivity]|]. cbn [Shut_why]. change (l_w (t_l t)) with w. rewrite Bo. split; reflexivity. }
  set (t0 := fun E => TW l' (5 * 1000) (t_clk t2) (t_ph t) (t_acc t) (own_next (t_own t) (Or 0) w') E). set (E3 := fun q0 => set_to (clk_at (t0 (t_ent t)) q0) (t_ent t q0) (has (t0 (t_ent t)) q0)).
  assert (T3 : Tstep t2 (t0 E3)).
  { apply (TsWork rfc cdp cds hostb t2 (Or 0) (Some q_end) l' E3 L3).
    - intros i s. cbn [t0 owner at_end t_acc t_own]. destruct i as [k|[|e]], s; try (left; reflexivity); first [right; exact Ac|left; cbn [same_end]; exact (Bk (Up (Datatypes.S e)) ltac:(discriminate))].
    - intros k. left. split; [|reflexivity]. cbn [l' l_sent]. pose proof (un_sent _ _ _ _ U k) as F. unfold sent_next, tx_of in *. change (l_w (t_l t)) with w in *. rewrite (Tx k) in *. cbn in *. change (t_l t2) with (t_l t). destruct (l_sent (t_l t) k); [contradiction F; reflexivity|reflexivity].
    - unfold Obeys. cbn [t2 t_ph]. rewrite Pr. exact Logic.I.
    - exists (Ent KDrain s0_ (5 * 1000)). split; [|cbn; exists TmDrain; split; reflexivity]. split; [exact Ac|]. split; [exact Ee|]. split; [cbn [t2 t_clk]; rewrite set_w_at; apply le_n|]. intros p x Op Ex. cbn [e_due]. cbn [t2 t_ent] in Ex. rewrite (Z3 _ _ Ex).
      change (qowner t2 p) with (qowner t p) in Op. pose proof (td_right _ Td p) as R. unfold Right in R. rewrite Ex in R. destruct R as (R & _). unfold has in R. rewrite Op, Pr in R. cbn [alive] in R. destruct p as [i s wr]. unfold qowner, owner in Op. cbn [q_i q_s at_end] in Op.
      destruct s; [destruct i as [k|e]; [discriminate Op|]; cbn [at_end] in Op; destruct (ho_px _ Td e _ Op) as (g & Q); discriminate Q|].
      destruct i as [k|[|e]]; cbn [at_end] in Op; [destruct (sy_acc _ Sy (Dn k)) as [Q|Q]; rewrite Q in Op; discriminate Op| |]; unfold kind_of in R; cbn [q_i q_s q_wr back] in R.
      + change (o_or (l_w (t_l t)) 0) with (o_or w 0) in R. rewrite Eo in R. destruct x as [kx sx dx]. cbn [e_kind] in *. destruct wr; vm_compute in R; [discriminate R|injection R as <-; apply le_n].
      + assert (Z : o_or (l_w (t_l t)) (Datatypes.S e) = s0) by (refine (bo_none _ _ _ _ (un_base _ _ _ _ U) (Datatypes.S e) _); change (nth_error (m_cs (o_px w)) (Datatypes.S e) = None); rewrite Cs; destruct e; reflexivity).
        rewrite Z in R. destruct x as [kx sx dx]. cbn [e_kind] in *. destruct wr; vm_compute in R; [discriminate R|injection R as <-]. change (hi KHead) with (60 * 1000). lia.
    - intros q0. exact (set_to_reset _ _ _). }
  assert (W3 : Within dcaps ph c2 (t0 E3)).
  { apply still_within; [exact F2|exact Cu|exact Ne|exact Tk|]. intros i x e La Ex. cbn [t0 t_ent] in Ex. change (t_ent (r_t c2) (rs i)) with (t_ent t (rs i)). destruct (conn_dec i (Up 0)) as [->|N].
    - exfalso. unfold last_next in La. change (t_w (t0 E3)) with w' in La. rewrite B0 in La. discriminate La.
    - unfold E3 in Ex. assert (Hs : has (t0 (t_ent t)) (rs i) = has t (rs i)).
      { unfold has, qowner, owner. cbn [rs q_i q_s]. replace (at_end (t_acc (t0 (t_ent t))) (t_own (t0 (t_ent t))) i Back) with (at_end (t_acc t) (t_own t) i Back) by (destruct i; reflexivity). destruct (at_end (t_acc t) (t_own t) i Back) as [W|]; [|reflexivity]. change (t_ph (t0 (t_ent t)) W) with (t_ph t W). destruct (alive (t_ph t W)); [|reflexivity].
        assert (Q : forall l, kind_of l (Slot i Back false) = side_read (back (l_w l) i)) by (intros l; destruct i; reflexivity). rewrite !Q. change (l_w (t_l (t0 (t_ent t)))) with w'. now rewrite (Bk i N). }
      rewrite Hs in Ex. pose proof (td_right _ Td (rs i)) as R. unfold Right in R. destruct (t_ent t (rs i)) as [y|]; [destruct R as (R & _)|]; rewrite R in Ex; cbn [set_to] in Ex; [|discriminate Ex]. rewrite (proj2 (tkind_is _ _) eq_refl) in Ex. exact Ex. }
  pose proof (QsStep dcaps ph rfc cdp cds hostb z2 (t0 E3) (fun _ => None) T3 W3 (quiet_turns z2 (t0 E3) (q_rank _ R2) eq_refl (fun _ => eq_refl))) as C3. exists (zn z2 (t0 E3)). split; [exact (star_app _ _ _ _ (star_app _ _ _ _ (star_one _ _ _ C1) (star_one _ _ _ C2)) (star_one _ _ _ C3))|].
  change (z_c (zn z2 (t0 E3))) with (next dcaps ph c2 (t0 E3)). split; cbn [next r_t].
  - split; [reflexivity|cbn [t0 t2 t_clk]; apply set_w_at].
  - reflexivity.
  - do 2 (split; [reflexivity|]). intros e N. exact (put_off _ _ _ _ N).
  - reflexivity.
  - cbv zeta. change (o_or (t_w (t0 E3)) 0) with (back w' (Up 0)). rewrite B0. change (o_or (t_w (r_t c)) 0) with (o_or w 0). rewrite Eo. fold oa. repeat (split; [first [exact Ms|reflexivity|exact Ma|exact Mn|exact Mr]|]). exact Mg.
Qed.

(** All of it, from the start. *)
Theorem end_by_timer : exists z z' m q lh tr, Early_at z m q lh tr /\ let c := z_c z in let d := z_c z' in S2.Early (o_or (t_w (r_t c)) 0) /\ wrote (t_w (r_t c)) (Up 0) Front = Datatypes.S (arrived (t_l (r_t c)) (Up 0) Front) /\ star Qstep z z' /\ QReach z' /\ Ended c d.
Proof.
  destruct early_at as (c & m & q & lh & tr & A). destruct (waits_out _ _ _ _ _ A) as (d & S & B). exists c, d, m, q, lh, tr. split; [exact A|]. cbv zeta. split; [rewrite (ea_or _ _ _ _ _ A); apply S2.done_early|].
  split; [rewrite (ea_there _ _ _ _ _ A); cbn [wrote]; unfold con_o; rewrite (ea_cs _ _ _ _ _ A); vm_compute; reflexivity|]. split; [exact S|]. split; [|exact B].
  clear B. pose proof (ea_reach _ _ _ _ _ A) as R. clear A. induction S as [|x y Sx _ IH]; [exact R|]. exact (step_on _ _ IH Sx).
Qed.
End WIT.
