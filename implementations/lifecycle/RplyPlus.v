(** * IV952 to IV955: the run of IV-X with what its readers and writers do
      between two of its steps

    In [HccTwoSeen.tstep] HAProxy takes a whole response at once
    ([HapPtr.PResp]), and so does the client; what HAProxy generates is
    written at once; and nobody sees the end of a connection.  Here is the
    same run with these in between.  [plus] is a state [pl_t] of that run
    and six fields:
    - [pl_up]: how many of the octets that wait in HAProxy's input from
      nginx its parser looked at;
    - [pl_eof]: HAProxy saw the end of that input (recv gave 0: H1C_F_EOS);
    - [pl_out]: how much of what HAProxy generated for the client the kernel
      accepted (the rest stands in [h1c->obuf]);
    - [pl_shut]: HAProxy closed the client connection for writing;
    - [pl_cli], [pl_ceof]: the same as the first two, for the client.

    [pstep] has the steps of [tstep], with three conditions: a response is
    taken only when all of it was looked at (HAProxy and the client), and the
    client receives only what was written.  The other steps change nothing
    of [pl_t].  A parser does not look behind the end of the message it is
    in ([PLook], [PCLook]).

    Results:
    - [forgets] (IV951): without the six fields a run is one of
      [HccTwoSeen.trun], step by step, or no step;
    - [refines], [refine_run]: and each run of [trun] is one here: from any
      state of the bigger run, for each step of the smaller one, a few of the
      new steps and then that step;
    - [path_down], [path_up]: so the executions, as lists of the states of
      IV-X that they go through, are the same.  Nothing was lost or added;
    - [looked_first] (IV952): when a response is taken, its end was seen
      where the parser's functions say, not before;
    - [eof_closed] (IV955): HAProxy has seen the end only when nginx had
      closed for writing and all octets had arrived, and this stays so;
      [ceof_closed] for the client.

    Outside, as in IV-X: a response that HAProxy writes on before it has all
    of it; HAProxy giving up a connection with output left.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec H1Ser HFOctets.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct HapState.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require HapForward HapMany HapSafe HapOutput HapOptions HapRules HapReads.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapRelay HapRespSrc HapRespOut CloseRules HapClose HapPtr RespCut RespEvents HccExpand HapInterim NgxInterim HccInterim.
From IVLife Require Import HapFeed HapFeedOut HccFeed HapNums NgxFate HccEarly HccClient HccTwoSeen RplyLook NgxShut.
From FvHttp Require Import Response.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** What a step of HAProxy does for its input and its output *)
Section HAP.
Variables (K : Type) (Sg : HapInc.istages K) (kf : K -> N) (cap : nat) (x : HapDemux.dst K).
Local Abbreviation Sst1 := (sstep K Sg kf cap).
Local Abbreviation Nlog := (nlog K Sg kf cap x).
(** The method of the request that the parser of the connection to nginx is
    in a response for; none if it is not at work. *)
Definition reading (p : pst) : option bytes :=
  match p_bcur p, HapBack.b_cur (p_back p) with Some _, Some st => if p_res p then None else Some (meth_of (HapBack.s_h st)) | _, _ => None end.
Definition waits (p : pst) : bytes := skipn (p_pos p) (p_in p).
Record Moves (p p' : pst) : Prop := mkMoves {
  mv_in : exists a, p_in p' = p_in p ++ a;
  mv_out : exists b, p_out p' = p_out p ++ b /\ (p_fend p = true -> b = [] /\ p_fend p' = true);
  mv_pos : (p_pos p' = p_pos p /\ (reading p' = reading p \/ reading p' = None \/ (waits p = [] /\ p_in p' = p_in p))) \/
    exists m t rest, reading p = Some m /\ waits p = t ++ rest /\ done m t = Some (length t) /\ p_pos p' = p_pos p + length t /\ p_in p' = p_in p }.
Local Ltac flat := cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out s_f s_q q_p q_ic took gave with_heap with_stream] in *.
Lemma still_moves p p' : p_in p' = p_in p -> p_out p' = p_out p -> p_fend p' = p_fend p -> p_pos p' = p_pos p -> reading p' = reading p \/ reading p' = None -> Moves p p'.
Proof. intros E1 E2 E3 E4 E5. split; [exists []; rewrite E1; symmetry; apply app_nil_r|exists []; rewrite E2, E3, app_nil_r; auto|left; tauto]. Qed.
Theorem hap_moves s l n s' l' : Nlog s l n -> Sst1 s l s' l' -> Moves (p_of K s) (p_of K s').
Proof.
  intros R S. destruct (owned _ _ _ _ _ _ _ _ R) as (P & _ & _).
  assert (Fr : forall a, p_fcur (p_of K s) = Some a -> p_fend (p_of K s) = false) by (intros a E; exact (proj1 (proj2 (proj2 (pt_front _ _ _ _ _ _ P a E))))).
  destruct S as [f q l v y S E|f p ic l a0 kp G W Fc Fe Ha Md|f p ic l v y h h' z a0 ch G S Eh Eh' D Nz W Fc Ha|f p ic l v y h h' z a0 G S Eh Eh' D Nz Bc Fc Cu|f p ic l p' S Sil|f p ic l a0 st t rest why Ba A Cu Pu Ve Rs Sk Rd|f p ic l a0 why r Fa A Fs Ic|f q l m c0 d e c' w' G Fc Rc Lo A1 N1 A2 Le];
    unfold p_of in *; cbn [s_f s_q q_p] in *; try (apply still_moves; auto; fail).
  - (* more of the request behind it *) apply still_moves; auto. left. unfold with_heap, reading, more_back. flat. cbn [HapBack.b_cur]. rewrite Bc. destruct (HapBack.b_cur (p_back p)) as [st|] eqn:Eb; [|reflexivity]. cbn [option_map more HapBack.s_h]. destruct (p_res p); [reflexivity|]. f_equal.
    destruct (ptr_more K f p n _ _ v y h h' z a0 P G Eh Eh' ltac:(eapply ds_meth; eassumption) Bc Fc) as (P' & M). pose proof (pt_st _ _ _ _ _ _ P st Eb) as E1. destruct (M _ _ E1) as (g' & E2 & E3). cbn [snd] in E3. rewrite <- E3.
    pose proof (pt_st _ _ _ _ _ _ P' (more h' z st)) as E4. unfold with_heap, now_up, more_back in E4. flat. cbn [HapBack.b_cur HapBack.b_log more HapBack.s_p HapBack.s_h] in E4. rewrite Eb in E4. specialize (E4 eq_refl). unfold now_up in E2. rewrite last_len, E2 in E4. injection E4 as ->. reflexivity.
  - (* the program's own steps *) destruct S; flat; try (apply still_moves; auto; fail).
    + (* a server connection *) split; flat; [exists []; symmetry; apply app_nil_r|exists []; rewrite app_nil_r; auto|]. left. split; [reflexivity|]. right. right. split; [|reflexivity]. unfold waits. flat. apply skipn_all.
    + (* its steps *) apply still_moves; auto. unfold reading. flat. destruct (back_same _ _ _ H H0) as (_ & B2 & B3). destruct v; flat; auto; destruct bc; auto; left; destruct (HapBack.b_cur b') as [st'|] eqn:E1;
        first [destruct (B2 st' eq_refl) as (st0 & -> & _ & ->); reflexivity|rewrite (proj1 (proj1 B3) eq_refl); reflexivity].
    + (* octets *) split; flat; [eauto|exists []; rewrite app_nil_r; auto|]. left. auto.
    + (* a response *) split; flat; [exists []; symmetry; apply app_nil_r|exists []; rewrite app_nil_r; auto|]. right. exists (meth_of (HapBack.s_h st)), t, rest. unfold reading, waits. flat. rewrite H0. destruct (done_reads1 _ _ _ _ _ H4) as (Dn & _). auto.
    + (* to the client *) split; flat; [exists []; symmetry; apply app_nil_r| |left; auto]. eexists. split; [reflexivity|]. intros Fe. rewrite (Fr _ eq_refl) in Fe. discriminate Fe.
    + split; flat; [exists []; symmetry; apply app_nil_r| |left; auto]. eexists. split; [reflexivity|]. intros Fe. rewrite (Fr _ eq_refl) in Fe. discriminate Fe.
    + split; flat; [exists []; symmetry; apply app_nil_r|exists []; rewrite app_nil_r; auto|left; auto].
  - (* a 100 *) split; flat; [exists []; symmetry; apply app_nil_r|exists []; rewrite app_nil_r; auto|]. right. exists (meth_of (HapBack.s_h st)), t, rest. unfold reading, waits. flat. rewrite Ba, Cu, Rs. destruct (done_reads100 (meth_of (HapBack.s_h st)) _ _ _ Rd) as (Dn & _). auto.
  - split; flat; [exists []; symmetry; apply app_nil_r| |left; auto]. eexists. split; [reflexivity|]. intros Fe. rewrite (Fr _ Fa) in Fe. discriminate Fe.
Qed.
End HAP.

(** ** The client's reader, by the grammar that it reads with *)
Section CLI.
Variable rp : RProfile.
Definition c_end (m x : bytes) (k : nat) : Prop := exists v rest c, Response.Resp rp false m x v rest c /\ k + length rest = length x.
Lemma c_end_more m x y k : c_end m x k -> c_end m (x ++ y) k /\ 0 < k <= length x.
Proof.
  intros (v & rest & c & H & E). pose proof H as H0. apply rsp_octets in H0 as (u & Eu & U). destruct (U false) as (Nu & _). subst x. rewrite length_app in E. split; [|destruct u; [congruence|]; rewrite length_app; cbn in *; lia].
  exists v, (rest ++ y), c. split; [exact (resp_more _ _ _ _ _ _ y H)|]. rewrite !length_app. lia.
Qed.
Lemma c_end_one m x k k' : c_end m x k -> c_end m x k' -> k = k'.
Proof. intros (v & r & c & H & E) (v' & r' & c' & H' & E'). destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ H H') as (_ & ->). lia. Qed.
Lemma c_end_less m x z k : c_end m (x ++ z) k -> k <= length x -> c_end m x k.
Proof.
  intros (v & rest & c & H & E) L. apply rsp_octets in H as (u & Eu & U). pose proof (f_equal (@length _) Eu) as Lu. rewrite length_app in E, Lu. rewrite length_app in Lu.
  assert (Eq : x = u ++ skipn (length u) x).
  { rewrite <- (firstn_skipn (length u) x) at 1. f_equal. pose proof (f_equal (firstn (length u)) Eu) as F. rewrite !firstn_app, firstn_all, Nat.sub_diag, app_nil_r in F. replace (length u - length x) with 0 in F by lia. cbn [firstn] in F. rewrite app_nil_r in F. exact F. }
  exists v, (skipn (length u) x), c. split; [|rewrite length_skipn; lia]. rewrite Eq at 1. exact (proj2 (U false) _).
Qed.
End CLI.

(** ** The run with its readers *)
Section PLUS.
Variables (K : Type) (Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z) (rp : RProfile) (qs : list request).
Hypotheses (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation prog t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wire t := (i_wire (x_i (h_n K (t_e K t)))).
Local Abbreviation shut_n t := (Closed_w (h_n K (t_e K t))).
Local Abbreviation got t := (c_got (t_k K t)).

(** The request that the client's reader is in a response for. *)
Definition asks (t : two_st K) : option bytes :=
  match nth_error qs (c_here (t_k K t)) with Some q => if xlen (c_here (t_k K t)) (map ser qs) <? length (h_c K (t_e K t)) then Some (req_method q) else None | None => None end.
Definition cwaits (t : two_st K) : bytes := skipn (c_pos (t_k K t)) (got t).

Record plus := Pl { pl_t : two_st K; pl_up : nat; pl_eof : bool; pl_out : nat; pl_shut : bool; pl_cli : nat; pl_ceof : bool }.
Definition plus0 : plus := Pl (two0 K Kq C B) 0 false 0 false 0 false.
Inductive pstep : plus -> plus -> Prop :=
| PStep t t' up eof out sh cl ce : TStep t t' -> p_pos (prog t') <= p_pos (prog t) + up -> c_pos (t_k K t') <= c_pos (t_k K t) + cl -> length (got t') <= out ->
    pstep (Pl t up eof out sh cl ce) (Pl t' (p_pos (prog t) + up - p_pos (prog t')) eof out sh (c_pos (t_k K t) + cl - c_pos (t_k K t')) ce)
| PLook t up eof out sh cl ce m n : reading (prog t) = Some m -> up < n <= length (waits (prog t)) -> done m (firstn (pred n) (waits (prog t))) = None ->
    pstep (Pl t up eof out sh cl ce) (Pl t n eof out sh cl ce)
| PEof t up out sh cl ce : shut_n t -> p_in (prog t) = wire t -> pstep (Pl t up false out sh cl ce) (Pl t up true out sh cl ce)
| PSent t up eof out cl ce n : out < n <= length (p_out (prog t)) -> pstep (Pl t up eof out false cl ce) (Pl t up eof n false cl ce)
| PShut t up eof cl ce : p_fend (prog t) = true -> pstep (Pl t up eof (length (p_out (prog t))) false cl ce) (Pl t up eof (length (p_out (prog t))) true cl ce)
| PCLook t up eof out sh cl ce m n : asks t = Some m -> cl < n <= length (cwaits t) -> (forall k, ~ c_end rp m (firstn (pred n) (cwaits t)) k) ->
    pstep (Pl t up eof out sh cl ce) (Pl t up eof out sh n ce)
| PCEof t up eof out cl : got t = p_out (prog t) -> pstep (Pl t up eof out true cl false) (Pl t up eof out true cl true).
Inductive plrun : plus -> Prop :=
| PL0 : plrun plus0
| PLS p p' : plrun p -> pstep p p' -> plrun p'.
(** Some of the new steps: they leave the state of IV-X as it is. *)
Inductive quiet : plus -> plus -> Prop :=
| QT0 p : quiet p p
| QTS p p' p'' : quiet p p' -> pstep p' p'' -> pl_t p'' = pl_t p' -> quiet p p''.

(** *** Without the six fields *)
Theorem forgets p p' : pstep p p' -> TStep (pl_t p) (pl_t p') \/ pl_t p' = pl_t p.
Proof. intros S. destruct S; cbn [pl_t]; auto. Qed.
Theorem forgets_run p : plrun p -> TRun (pl_t p).
Proof. induction 1 as [|p p' _ IH S]; [constructor|]. destruct (forgets _ _ S) as [S'| ->]; [eapply TRS; [exact IH|exact S']|exact IH]. Qed.
Lemma quiet_run p p' : plrun p -> quiet p p' -> plrun p' /\ pl_t p' = pl_t p.
Proof. intros R Q. induction Q as [p|p p' p'' _ IH S E]; [auto|]. destruct (IH R) as (R' & E'). split; [exact (PLS _ _ R' S)|congruence]. Qed.

(** *** What holds in each state *)
Record Ahead (p : plus) : Prop := mkAhead {
  ah_up : pl_up p <= length (waits (prog (pl_t p)));
  ah_first : forall m, reading (prog (pl_t p)) = Some m -> done m (firstn (pred (pl_up p)) (waits (prog (pl_t p)))) = None;
  ah_eof : pl_eof p = true -> shut_n (pl_t p) /\ p_in (prog (pl_t p)) = wire (pl_t p);
  ah_out : length (got (pl_t p)) <= pl_out p <= length (p_out (prog (pl_t p)));
  ah_shut : pl_shut p = true -> p_fend (prog (pl_t p)) = true /\ pl_out p = length (p_out (prog (pl_t p)));
  ah_cli : pl_cli p <= length (cwaits (pl_t p));
  ah_cfirst : forall m, asks (pl_t p) = Some m -> forall k, ~ c_end rp m (firstn (pred (pl_cli p)) (cwaits (pl_t p))) k;
  ah_cnone : asks (pl_t p) = None -> pl_cli p = 0;
  ah_ceof : pl_ceof p = true -> pl_shut p = true /\ got (pl_t p) = p_out (prog (pl_t p)) }.
Lemma done_nil m : done m [] = None. Proof. reflexivity. Qed.
Lemma c_end_nil m k : ~ c_end rp m [] k. Proof. intros H. destruct (c_end_more rp m [] [] k H) as (_ & L). cbn in L. lia. Qed.
Lemma skipn_plus {T : Type} (l y : list T) n d : n <= length l -> skipn (n + d) (l ++ y) = skipn d (skipn n l ++ y).
Proof. intros L. rewrite Nat.add_comm, <- List.skipn_skipn. f_equal. apply skipn_less. exact L. Qed.
Lemma firstn_more {T : Type} (l y : list T) n : n <= length l -> firstn n (l ++ y) = firstn n l.
Proof. intros L. rewrite firstn_app. replace (n - length l) with 0 by lia. apply app_nil_r. Qed.
(** The step of the three programs, for the connection between two of them. *)
Lemma places t : TRun t -> p_pos (prog t) <= length (p_in (prog t)) /\ (exists z, wire t = p_in (prog t) ++ z) /\ c_pos (t_k K t) <= length (got t).
Proof.
  intros R. assert (Bs : Beside K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs t) by (eapply beside; exact R). destruct Bs as [Er Nl Ow _]. split; [exact (proj1 (proj2 (read_places _ _ _ _ _ _ _ _ Nl)))|]. split; [|exact (ro_pos _ _ _ _ Ow)].
  assert (Od : EOrder K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0 (gof K (t_e K t))) by (eapply early_order; eassumption). destruct Od as [_ _ _ _ _ Ow']. exact Ow'.
Qed.
Lemma prog_moves t t' : TRun t -> TStep t t' -> Moves (prog t) (prog t') /\ (shut_n t -> shut_n t' /\ wire t' = wire t) /\ (exists y, h_c K (t_e K t') = h_c K (t_e K t) ++ y).
Proof.
  intros R S. assert (Bs : Beside K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs t) by (eapply beside; exact R). destruct Bs as [Er Nl _ _].
  assert (Nz : forall z : bytes, exists y, z = z ++ y) by (intros z; exists []; symmetry; apply app_nil_r).
  assert (Mz : forall p, Moves p p) by (intros p0; apply still_moves; auto).
  destruct S as [e e' n k S|e n k x S|e n k k' S]; cbn [t_e] in *; auto. destruct S as [c s l r n0 x P0|c s l r n0 s' l' S P1 P2|c s l r n0 x P0|c s l r n0 n' S P1 P2]; cbn [h_c h_s h_n h_l] in *; auto.
  - split; [apply Mz|]. split; [auto|eauto].
  - split; [|auto]. eapply hap_moves; eassumption.
  - split; [apply Mz|]. split; [|apply Nz]. intros D.
    assert (Xr : xrun Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true n0) by (change n0 with (h_n K (Est K c s l r n0)); eapply early_order; eassumption).
    assert (X : i_wire (x_i n') = i_wire (x_i n0) /\ Closed_w n') by (eapply closed_quiet; eassumption). tauto.
Qed.
Lemma cli_moves t t' : TStep t t' -> (t_k K t' = t_k K t) \/ (h_c K (t_e K t') = h_c K (t_e K t) /\ exists x, t_k K t' = Cli (got t ++ x) (c_log (t_k K t)) /\ length (got t ++ x) <= length (p_out (prog t))) \/
  (h_c K (t_e K t') = h_c K (t_e K t) /\ got t' = got t /\ exists m k, asks t = Some m /\ c_end rp m (cwaits t) k /\ c_pos (t_k K t') = length (got t) - (length (cwaits t) - k)).
Proof.
  intros S. destruct S as [e e' n k S|e n k x S|e n k k' S]; cbn [t_k t_e]; auto; [right; left; split; [reflexivity|]; exists x; split; [reflexivity|]; destruct S as (z & Ez); unfold out_of in Ez; rewrite Ez, (length_app (c_got k ++ x)); cbn [c_got]; lia|]. right. right. destruct S as [got0 log q v rest c k0 Q L H]. subst k0. cbn [c_got] in *. split; [reflexivity|]. split; [reflexivity|].
  exists (req_method q), (length (skipn (c_pos (Cli got0 log)) got0) - length rest). unfold asks, cwaits. cbn [t_k t_e c_got]. rewrite Q, (proj2 (Nat.ltb_lt _ _) L). split; [reflexivity|].
  pose proof H as H0. apply rsp_octets in H0 as (u & Eu & _). pose proof (f_equal (@length _) Eu) as El. rewrite length_app in El. split; [exists v, rest, c; split; [exact H|lia]|].
  unfold c_pos at 1, c_evs, stop. cbn [c_log]. rewrite map_app, fold_left_app. cbn [map cr_ev fold_left ev_at snd]. lia.
Qed.
Theorem ahead p : plrun p -> Ahead p.
Proof.
  induction 1 as [|p p' R I S].
  { split; cbn [plus0 pl_t pl_up pl_eof pl_out pl_shut pl_cli pl_ceof]; try lia; try discriminate; auto. intros m _ k. change (cwaits _) with (@nil Byte.byte). cbn. apply c_end_nil. }
  pose proof (forgets_run _ R) as Rt. destruct I as [I1 I2 I3 I4 I5 I6 I7 I9 I8].
  destruct S as [t t' up eof out sh cl ce S U W G|t up eof out sh cl ce m n Rd L Dn|t up out sh cl ce Sh Ei|t up eof out cl ce n L|t up eof cl ce Fe|t up eof out sh cl ce m n As L Dn|t up eof out cl Eg]; cbn [pl_t pl_up pl_eof pl_out pl_shut pl_cli pl_ceof] in *.
  - (* a step of IV-X *)
    destruct (prog_moves _ _ Rt S) as ([(a & Ea) (b & Eb & Fb) Mp] & Sn & (y & Ey)). destruct (places _ Rt) as (Lp & (z & Ez) & Lc). assert (Rt' : TRun t') by (eapply TRS; eassumption). destruct (places _ Rt') as (Lp' & (z' & Ez') & Lc').
    assert (Up : p_pos (prog t) + up - p_pos (prog t') <= length (waits (prog t')) /\ forall m, reading (prog t') = Some m -> done m (firstn (pred (p_pos (prog t) + up - p_pos (prog t'))) (waits (prog t'))) = None).
    { unfold waits in *. rewrite length_skipn in *. destruct Mp as [(E & Q)|(m0 & u & rest & Rd & Eu & Dn & E & Ei)].
      - rewrite E, Ea in *. replace (p_pos (prog t) + up - p_pos (prog t)) with up by lia. split; [rewrite length_app; lia|]. intros m Em. rewrite skipn_less by lia. rewrite firstn_more by (rewrite length_skipn; lia).
        destruct Q as [Q|[Q|(Q & _)]]; [apply I2; congruence|congruence|]. rewrite Q. destruct (pred up); reflexivity.
      - pose proof (f_equal (@length _) Eu) as El. rewrite length_skipn, length_app in El. specialize (I2 _ Rd). rewrite E in *. replace (p_pos (prog t) + up - (p_pos (prog t) + length u)) with 0.
        + split; [lia|]. intros m _. reflexivity.
        + destruct (Nat.le_gt_cases up (length u)) as [Q|Q]; [lia|]. exfalso. rewrite Eu in I2. assert (Hu : firstn (pred up) (u ++ rest) = u ++ firstn (pred up - length u) rest) by (rewrite firstn_app, firstn_all2 by lia; reflexivity).
          rewrite Hu in I2. rewrite (proj1 (done_more _ _ _ _ Dn)) in I2. discriminate I2. }
    assert (Cl0 : c_pos (t_k K t) + cl - c_pos (t_k K t') <= length (cwaits t') /\ (forall m, asks t' = Some m -> forall k, ~ c_end rp m (firstn (pred (c_pos (t_k K t) + cl - c_pos (t_k K t'))) (cwaits t')) k) /\
      (asks t' = None -> c_pos (t_k K t) + cl - c_pos (t_k K t') = 0) /\ exists x, got t' = got t ++ x).
    { unfold cwaits in *. rewrite length_skipn in *.
      assert (Grow : forall x, got t' = got t ++ x -> c_pos (t_k K t') = c_pos (t_k K t) -> c_here (t_k K t') = c_here (t_k K t) ->
        c_pos (t_k K t) + cl - c_pos (t_k K t') <= length (got t') - c_pos (t_k K t') /\ (forall m, asks t' = Some m -> forall k, ~ c_end rp m (firstn (pred (c_pos (t_k K t) + cl - c_pos (t_k K t'))) (skipn (c_pos (t_k K t')) (got t'))) k) /\
        (asks t' = None -> c_pos (t_k K t) + cl - c_pos (t_k K t') = 0) /\ exists x, got t' = got t ++ x).
      { intros x E1 E2 E3. rewrite E1, E2. replace (c_pos (t_k K t) + cl - c_pos (t_k K t)) with cl by lia. split; [rewrite length_app; lia|].
        assert (Af : forall m, asks t = Some m -> asks t' = Some m).
        { unfold asks. rewrite E3, Ey, length_app. intros m. destruct (nth_error qs _) as [q|]; [|discriminate]. destruct (Nat.ltb_spec (xlen (c_here (t_k K t)) (map ser qs)) (length (h_c K (t_e K t)))) as [Q|Q]; [|discriminate]. rewrite (proj2 (Nat.ltb_lt _ _)) by lia. auto. }
        split; [|split; [|eauto]].
        - intros m Em k. rewrite skipn_less by lia. rewrite firstn_more by (rewrite length_skipn; lia). destruct (asks t) as [m0|] eqn:A0; [|rewrite (I9 eq_refl); apply c_end_nil]. apply I7. rewrite <- (Af m0 eq_refl). exact Em.
        - intros Em. apply I9. destruct (asks t) as [m0|]; [|reflexivity]. rewrite (Af m0 eq_refl) in Em. discriminate Em. }
      destruct (cli_moves _ _ S) as [E|[(_ & x & E & _)|(_ & Eg & m & k & As & En & E)]].
      - rewrite E in Grow |- *. apply (Grow []); auto. symmetry. apply app_nil_r.
      - rewrite E in Grow |- *. apply (Grow x); reflexivity.
      - unfold cwaits in *. destruct (c_end_more rp _ _ [] _ En) as (_ & Lk). rewrite length_skipn in *. assert (Lcl : cl <= k).
        { destruct (Nat.le_gt_cases cl k) as [Q|Q]; [exact Q|exfalso]. apply (I7 _ As k). rewrite <- (firstn_skipn (pred cl) (skipn (c_pos (t_k K t)) (got t))) in En. apply (c_end_less rp _ _ _ _ En). rewrite length_firstn, length_skipn. lia. }
        assert (Zz : c_pos (t_k K t) + cl - c_pos (t_k K t') = 0) by lia. rewrite Zz. split; [lia|]. split; [intros; cbn; apply c_end_nil|]. split; [reflexivity|]. exists []. rewrite Eg. symmetry. apply app_nil_r. }
    destruct Up as (U1 & U2), Cl0 as (C1 & C2 & C3 & (x & Ex)). split; cbn [pl_t pl_up pl_eof pl_out pl_shut pl_cli pl_ceof]; auto.
    + intros Q. destruct (I3 Q) as (Q1 & Q2). destruct (Sn Q1) as (Q3 & Q4). split; [exact Q3|]. rewrite Q4 in Ez' |- *. rewrite <- Q2, Ea in Ez'. rewrite <- Q2, Ea. rewrite <- app_assoc in Ez'. rewrite <- (app_nil_r (p_in (prog t))) in Ez' at 1. apply app_inv_head in Ez'. symmetry in Ez'. apply app_eq_nil in Ez' as (-> & _). apply app_nil_r.
    + rewrite Eb, length_app. lia.
    + intros Q. destruct (I5 Q) as (Q1 & Q2). destruct (Fb Q1) as (-> & Q3). rewrite Eb, app_nil_r. auto.
    + intros Q. destruct (I8 Q) as (Q1 & Q2). destruct (I5 Q1) as (Q3 & Q4). destruct (Fb Q3) as (-> & _). split; [exact Q1|]. rewrite Eb, app_nil_r. rewrite Ex, Q2 in G |- *. rewrite length_app in G. destruct x; [apply app_nil_r|cbn in G; lia].
  - split; cbn [pl_t pl_up pl_eof pl_out pl_shut pl_cli pl_ceof]; auto; [lia|]. intros m0 E. rewrite Rd in E. injection E as <-. exact Dn.
  - split; auto.
  - split; cbn [pl_t pl_up pl_eof pl_out pl_shut pl_cli pl_ceof]; auto; [lia|discriminate].
  - split; cbn [pl_t pl_up pl_eof pl_out pl_shut pl_cli pl_ceof]; auto. intros Q. split; [reflexivity|]. exact (proj2 (I8 Q)).
  - split; cbn [pl_t pl_up pl_eof pl_out pl_shut pl_cli pl_ceof]; auto; [lia| |congruence]. intros m0 E. rewrite As in E. injection E as <-. exact Dn.
  - split; cbn [pl_t pl_up pl_eof pl_out pl_shut pl_cli pl_ceof]; auto.
Qed.

(** *** Reading a response (IV952, IV953) *)
Theorem looked_first p p' : plrun p -> pstep p p' -> p_pos (prog (pl_t p')) <> p_pos (prog (pl_t p)) -> exists m t rest,
  reading (prog (pl_t p)) = Some m /\ waits (prog (pl_t p)) = t ++ rest /\ done m t = Some (length t) /\ pl_up p = length t /\ p_pos (prog (pl_t p')) = p_pos (prog (pl_t p)) + length t /\ pl_up p' = 0.
Proof.
  intros R S N. pose proof (ahead _ R) as I. pose proof (forgets_run _ R) as Rt. destruct S; cbn [pl_t pl_up] in *; try (destruct (N eq_refl)).
  destruct (prog_moves _ _ Rt H) as ([_ _ Mp] & _). destruct Mp as [(E & _)|(m & u & rest & Rd & Eu & Dn & E & _)]; [congruence|]. exists m, u, rest. split; [exact Rd|]. split; [exact Eu|]. split; [exact Dn|].
  assert (up = length u); [|split; [assumption|]; split; [exact E|lia]]. pose proof (ah_first _ I m Rd) as F. cbn [pl_t pl_up] in F. destruct (Nat.le_gt_cases up (length u)) as [Q|Q]; [lia|exfalso].
  rewrite Eu, firstn_app, firstn_all2 in F by lia. rewrite (proj1 (done_more _ _ _ _ Dn)) in F. discriminate F.
Qed.

(** *** The end of the connection (IV955) *)
Theorem eof_closed p : plrun p -> pl_eof p = true -> shut_n (pl_t p) /\ p_in (prog (pl_t p)) = wire (pl_t p).
Proof. intros R. exact (ah_eof _ (ahead _ R)). Qed.
Theorem eof_stays p p' : plrun p -> pstep p p' -> pl_eof p = true -> pl_eof p' = true /\ wire (pl_t p') = wire (pl_t p) /\ p_in (prog (pl_t p')) = p_in (prog (pl_t p)).
Proof.
  intros R S Q. destruct (eof_closed _ R Q) as (Q1 & Q2). assert (Q' : pl_eof p' = true) by (destruct S; cbn [pl_eof] in *; congruence). destruct (eof_closed _ (PLS _ _ R S) Q') as (_ & Q3). split; [exact Q'|].
  assert (W : wire (pl_t p') = wire (pl_t p)) by (destruct (forgets _ _ S) as [S'|E]; [exact (proj2 (proj1 (proj2 (prog_moves _ _ (forgets_run _ R) S')) Q1))|rewrite E; reflexivity]). split; [exact W|congruence].
Qed.
Theorem ceof_closed p : plrun p -> pl_ceof p = true -> pl_shut p = true /\ p_fend (prog (pl_t p)) = true /\ got (pl_t p) = p_out (prog (pl_t p)).
Proof. intros R Q. destruct (ah_ceof _ (ahead _ R) Q) as (Q1 & Q2). destruct (ah_shut _ (ahead _ R) Q1). auto. Qed.
(** HAProxy writes nothing more to the client either. *)
Theorem shut_stays p p' : plrun p -> pstep p p' -> pl_shut p = true -> pl_shut p' = true /\ p_out (prog (pl_t p')) = p_out (prog (pl_t p)) /\ pl_out p' = pl_out p.
Proof.
  intros R S Q. destruct (ah_shut _ (ahead _ R) Q) as (Q1 & Q2). assert (Q' : pl_shut p' = true) by (destruct S; cbn [pl_shut] in *; congruence). split; [exact Q'|].
  assert (W : p_out (prog (pl_t p')) = p_out (prog (pl_t p))).
  { destruct (forgets _ _ S) as [S'|E]; [|rewrite E; reflexivity]. destruct (proj1 (prog_moves _ _ (forgets_run _ R) S')) as [_ (b & Eb & Fb) _]. destruct (Fb Q1) as (-> & _). rewrite Eb. apply app_nil_r. }
  split; [exact W|]. rewrite (proj2 (ah_shut _ (ahead _ (PLS _ _ R S)) Q')), W. auto.
Qed.

(** *** Each run of IV-X is one of these *)
Theorem refines p t' : plrun p -> TStep (pl_t p) t' -> exists p1 p', quiet p p1 /\ pstep p1 p' /\ pl_t p' = t'.
Proof.
  intros R S. destruct p as [t up eof out sh cl ce]. cbn [pl_t] in S. pose proof (forgets_run _ R) as Rt. cbn [pl_t] in Rt. pose proof (ah_out _ (ahead _ R)) as Io. pose proof (ah_shut _ (ahead _ R)) as Is. cbn [pl_t pl_out pl_shut] in Io, Is.
  destruct (prog_moves _ _ Rt S) as ([_ _ Mp] & _). destruct (places _ Rt) as (Lp & _ & Lc).
  assert (A1 : exists up1, quiet (Pl t up eof out sh cl ce) (Pl t up1 eof out sh cl ce) /\ p_pos (prog t') <= p_pos (prog t) + up1).
  { destruct (Nat.le_gt_cases (p_pos (prog t')) (p_pos (prog t) + up)) as [Q|Q]; [exists up; split; [constructor|exact Q]|]. destruct Mp as [(E & _)|(m & u & rest & Rd & Eu & Dn & E & _)]; [lia|]. exists (length u). split; [|lia]. eapply QTS; [constructor| |reflexivity].
    apply (PLook _ _ _ _ _ _ _ m); [exact Rd|rewrite Eu, length_app; lia|]. rewrite Eu, firstn_more by lia. apply (done_first _ _ _ _ Dn). lia. }
  destruct A1 as (up1 & Q1 & L1).
  assert (A2 : exists cl1, quiet (Pl t up eof out sh cl ce) (Pl t up1 eof out sh cl1 ce) /\ c_pos (t_k K t') <= c_pos (t_k K t) + cl1).
  { destruct (Nat.le_gt_cases (c_pos (t_k K t')) (c_pos (t_k K t) + cl)) as [Q|Q]; [exists cl; auto|]. destruct (cli_moves _ _ S) as [E|[(_ & x & E & _)|(_ & Eg & m & k & As & En & E)]]; [rewrite E in Q; lia|assert (c_pos (t_k K t') = c_pos (t_k K t)) by (rewrite E; reflexivity); lia|].
    destruct (c_end_more rp _ _ [] _ En) as (_ & Lk). exists k. unfold cwaits in *. rewrite length_skipn in *. split; [|lia]. eapply QTS; [exact Q1| |reflexivity].
    apply (PCLook _ _ _ _ _ _ _ m); [exact As|unfold cwaits; rewrite length_skipn; lia|]. intros k' H'. destruct (c_end_more rp _ _ (skipn (pred k) (cwaits t)) _ H') as (H2 & L2). rewrite firstn_skipn in H2. rewrite length_firstn in L2. pose proof (c_end_one rp _ _ _ _ H2 En). lia. }
  destruct A2 as (cl1 & Q2 & L2).
  assert (A3 : exists out1, quiet (Pl t up eof out sh cl ce) (Pl t up1 eof out1 sh cl1 ce) /\ length (got t') <= out1).
  { destruct (Nat.le_gt_cases (length (got t')) out) as [Q|Q]; [exists out; auto|]. destruct (cli_moves _ _ S) as [E|[(_ & x & E & Lx)|(_ & Eg & _)]]; [rewrite E in Q; lia| |rewrite Eg in Q; lia]. rewrite E in *. cbn [c_got] in *.
    destruct sh; [destruct (Is eq_refl); lia|]. exists (length (got t ++ x)). split; [|lia]. eapply QTS; [exact Q2|apply PSent; lia|reflexivity]. }
  destruct A3 as (out1 & Q3 & L3). eexists _, _. split; [exact Q3|]. split; [apply PStep; [exact S|exact L1|exact L2|exact L3]|reflexivity].
Qed.
Theorem refine_run t : TRun t -> exists p, plrun p /\ pl_t p = t.
Proof.
  induction 1 as [|t t' _ (p & R & E) S]; [exists plus0; split; [constructor|reflexivity]|]. subst t. destruct (refines _ _ R S) as (p1 & p' & Q & S' & E'). exists p'. split; [|exact E']. exact (PLS _ _ (proj1 (quiet_run _ _ R Q)) S').
Qed.

(** *** Executions: the list of the states of IV-X that a run goes through *)
Inductive path : list (two_st K) -> two_st K -> Prop :=
| PT0 : path [two0 K Kq C B] (two0 K Kq C B)
| PTS l t t' : path l t -> TStep t t' -> path (l ++ [t']) t'.
Inductive plpath : list (two_st K) -> plus -> Prop :=
| QP0 : plpath [two0 K Kq C B] plus0
| QPS l p p' : plpath l p -> pstep p p' -> TStep (pl_t p) (pl_t p') -> plpath (l ++ [pl_t p']) p'
| QPQ l p p' : plpath l p -> pstep p p' -> pl_t p' = pl_t p -> plpath l p'.
Theorem path_down l p : plpath l p -> path l (pl_t p).
Proof. induction 1 as [|l p p' _ IH _ S|l p p' _ IH _ E]; [constructor|exact (PTS _ _ _ IH S)|rewrite E; exact IH]. Qed.
Lemma plpath_run l p : plpath l p -> plrun p.
Proof. induction 1 as [|l p p' _ IH S _|l p p' _ IH S _]; [constructor|exact (PLS _ _ IH S)|exact (PLS _ _ IH S)]. Qed.
Theorem path_up l t : path l t -> exists p, plpath l p /\ pl_t p = t.
Proof.
  induction 1 as [|l t t' _ (p & R & E) S]; [exists plus0; split; [constructor|reflexivity]|]. subst t. destruct (refines _ _ (plpath_run _ _ R) S) as (p1 & p' & Q & S' & E').
  assert (R1 : plpath l p1 /\ pl_t p1 = pl_t p) by (clear - R Q; induction Q as [p|p p1 p2 _ IH S1 E1]; [auto|]; destruct (IH R) as (R1 & E2); split; [exact (QPQ _ _ _ R1 S1 E1)|congruence]).
  destruct R1 as (R1 & E1). exists p'. split; [|exact E']. rewrite <- E'. apply (QPS _ _ _ R1 S'). rewrite E1, E'. exact S.
Qed.
End PLUS.
