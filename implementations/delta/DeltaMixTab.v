(** * IV1079 (file DeltaMixTab): the table of a run with responses under way
      and refusals

    [ext T x]: a table of [DeltaTable], with what the client was given last
    ([DeltaMixHap.tail]) behind its responses.  A response under way stands
    there as such ([r_go]), with the head that HAProxy goes by ([r_fr]) and
    the response of nginx that it is made of; a response of HAProxy's own is
    one more response, made of none.

    - [sound_ext], [on_ext]: when the table is in order, and goes on, so is
      this one, and does.  No program is named;
    - [tab_m]: the table of a state: that of [DeltaSeqTab] for the run of
      before that is in it, with [ext];
    - [sound_m], [on_m]: the tables are in order, and a step goes on.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From NginxFV Require SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget ImplDecide.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import HapFeedOut HapFeed.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxPartial.
From DMJoint Require Import NgxCorr NgxReadsAs ChunkReads RespAgree.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From FvHttp Require Import RRole HFSeq HFXOctets.
From IVLife Require Import RplyLook RplyPart RespEvents.
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid DeltaTable DeltaPend DeltaPendTab.
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut.
From DMJoint Require Import RespAgree.
From IVLife Require HapRespOut RespText.
From IVDelta Require Import DeltaSeqTab DeltaMixHap DeltaMixRead DeltaMixJoint.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := (map (@length byte)).
Local Abbreviation texts := NgxFacts.texts.


(** ** What was given last, behind a table *)
Definition tail_items (x : tail) : list item := match x with TOwn i e => [(i, true, e)] | _ => [] end.
Definition tail_src (x : tail) : list (option nat) := match x with TNone => [] | TNow n => [Some (n_rd n)] | TOwn _ _ => [None] end.
Definition tail_go (T : tab) (x : tail) : option going := match x with TNow n => Some (Going_ (length (r_l T Front)) (n_for n) (length (r_z T Front)) (n_t n) true (n_up n)) | _ => None end.
Definition tail_fr (x : tail) : option framing := match x with TNow n => Some (Framing (n_rd n) (n_no n) (n_at n) (oh_len (n_h n)) (oh_bound (n_h n)) (n_k n)) | _ => None end.
Definition ext (T : tab) (x : tail) : tab := Tab (a_us T) (a_z T) (a_c T) (a_n T)
  (fun c => match c with Front => r_l T Front ++ tail_items x | Back => r_l T Back end)
  (fun c => match c with Front => r_z T Front ++ tail_text x | Back => r_z T Back end)
  (fun c => match c with Front => r_z T Front ++ tail_text x | Back => r_c T Back end)
  (r_n T) (r_shut T) (tail_go T x) (tail_fr x) (t_fw T) (t_src T ++ tail_src x).
(** The table of a run without either. *)
Record Plain_t (T : tab) : Prop := mkPlainT { pl_go : r_go T = None; pl_z : length (r_z T Front) = length (concat (txs (r_l T Front))); pl_src : length (t_src T) = length (r_l T Front) }.
Definition Tail_t (T : tab) (x : tail) : Prop := match x with TNone => Logic.True | TOwn _ e => 0 < length e
  | TNow n => 0 < length (n_t n) /\ 0 < oh_len (n_h n) /\ nth_error (t_fw T) (n_no n) = Some (n_for n) /\ (exists y, nth_error (r_l T Back) (n_rd n) = Some (n_no n, true, y) /\ oh_len (n_h n) + n_k n <= length y) /\
      n_at n = at_us (txs (r_l T Back)) (n_rd n) /\ n_at n + oh_len (n_h n) + n_k n <= length (r_c T Back) end.
Lemma nth_app {T : Type} (l y : list T) p v : nth_error (l ++ y) p = Some v -> p < length l /\ nth_error l p = Some v \/ length l <= p /\ nth_error y (p - length l) = Some v.
Proof. intros E. destruct (Nat.lt_ge_cases p (length l)) as [L|L]; [left; rewrite nth_error_app1 in E by exact L; auto|right; rewrite nth_error_app2 in E by exact L; auto]. Qed.
Theorem sound_ext T x : Sound_t T -> Plain_t T -> Tail_t T x -> Sound_t (ext T x).
Proof.
  intros [S1 S2 S3 S4 S5 S6 S7 S8 S9 S10] [P1 P2 P3] X. constructor; cbn [ext a_us a_z a_c a_n r_l r_z r_c r_n r_shut r_go r_fr t_fw t_src]; auto.
  - intros [|] y I; [|exact (S4 Back y I)]. apply in_app_or in I as [I|I]; [exact (S4 Front y I)|]. destruct x as [|n|i e]; cbn in I; try contradiction. destruct I as [<-|[]]. exact X.
  - intros [|]; [apply le_n|exact (S5 Back)].
  - split; [exact (proj1 S6)|]. assert (E : length (concat (txs (r_l T Front ++ tail_items x))) = length (r_z T Front) + length (concat (txs (tail_items x)))) by (rewrite P2; unfold txs; rewrite map_app, concat_app; apply length_app).
    rewrite E, length_app. destruct x as [|n|i e]; cbn; rewrite ?app_nil_r; lia.
  - destruct x as [|n|i e]; try discriminate. intros g [= <-]. cbn [go_nth go_at go_text tail_items]. rewrite app_nil_r. split; [reflexivity|]. split; [exact P2|exact (proj1 X)].
  - destruct x as [|n|i e]; try discriminate. intros f [= <-]. destruct X as (_ & X1 & _ & (y & X2 & X3) & X4 & X5). cbn [f_m f_j f_a f_l f_b f_n]. split; [exact X1|]. exists y. auto.
  - intros p m i j b y Es Eu Hi. apply nth_app in Es as [(Lp & Es)|(Lp & Es)].
    + apply (S10 p m i j b y Es Eu). left. destruct Hi as [(b' & y' & Hi)|(g & G & G1 & _)].
      * apply nth_app in Hi as [(_ & Hi)|(Lq & _)]; [eauto|lia].
      * exfalso. destruct x as [|n|i0 e]; try discriminate G. injection G as <-. cbn in G1. lia.
    + destruct x as [|n|i0 e]; cbn [tail_src] in Es; destruct (p - length (t_src T)) as [|q] eqn:Eq; try discriminate Es; try (destruct q; discriminate Es). injection Es as <-. destruct X as (_ & _ & X0 & (y0 & X2 & _) & _). rewrite Eu in X2. injection X2 as -> _ _. rewrite X0. f_equal.
      destruct Hi as [(b' & y' & Hi)|(g & G & _ & <-)]; [|injection G as <-; reflexivity]. exfalso. cbn [tail_items] in Hi. rewrite app_nil_r in Hi. pose proof (nth_lt _ _ _ Hi). lia.
Qed.

(** *** Going on *)
Record Still (T T' : tab) : Prop := mkStill { st_l : r_l T' Front = r_l T Front; st_z : length (r_z T' Front) = length (r_z T Front); st_s : t_src T' = t_src T }.
Inductive Tail_on (T : tab) (x : tail) (T' : tab) (x' : tail) : Prop :=
| To_new : x = TNone -> (x' = TNone \/ r_shut T Front = false) -> Tail_on T x T' x'
| To_now n n' : x = TNow n -> x' = TNow n' -> Still T T' -> n_for n' = n_for n -> n_rd n' = n_rd n -> length (n_t n) <= length (n_t n') -> (n_up n = true -> n_up n' = true) -> (r_shut T Front = true -> length (n_t n') = length (n_t n)) -> Tail_on T x T' x'
| To_own : (exists i e, x = TOwn i e) -> x' = x -> Still T T' -> Tail_on T x T' x'
| To_done n y : x = TNow n -> x' = TNone -> n_up n = false -> r_shut T Front = false -> r_l T' Front = r_l T Front ++ [(n_for n, true, y)] -> length y = length (n_t n) -> length (r_z T' Front) = length (r_z T Front) + length (n_t n) ->
    t_src T' = t_src T ++ [Some (n_rd n)] -> Tail_on T x T' x'.
Theorem on_ext T x T' x' : On T T' -> Tail_on T x T' x' -> On (ext T x) (ext T' x').
Proof.
  intros [O1 O2 O3 O4 O5 O6 O7 O8] X. constructor; cbn [ext a_us a_z a_c a_n r_l r_z r_c r_n r_shut r_go r_fr t_fw t_src]; auto.
  - intros [|]; [|exact (O4 Back)]. destruct X as [-> _|n n' -> -> [St _ _] _ _ _ _ _|(i & e & ->) -> [St _ _]|n y -> -> _ _ E _ _ _]; cbn [tail_items]; rewrite ?app_nil_r.
    + destruct (O4 Front) as (y & ->). exists (y ++ tail_items x'). rewrite <- app_assoc. reflexivity.
    + rewrite St. exists []. rewrite app_nil_r. reflexivity.
    + rewrite St. exists []. rewrite app_nil_r. reflexivity.
    + rewrite E. eexists. reflexivity.
  - intros [|]; [|exact (O5 Back)]. destruct (O5 Front) as (L & Sh). rewrite !length_app. destruct X as [-> U|n n' -> -> [_ St _] _ _ Ln _ Lu|(i & e & ->) -> [_ St _]|n y -> -> _ F _ Ly E _]; cbn [tail_text length].
    + split; [lia|]. intros F. destruct (Sh F) as (E & F'). destruct U as [->|U]; [cbn; auto|congruence].
    + split; [lia|]. intros F. destruct (Sh F) as (E & F'). rewrite (Lu F). auto.
    + split; [lia|]. intros F. destruct (Sh F) as (E & F'). auto.
    + split; [lia|congruence].
  - intros g G. destruct X as [-> _|n n' -> -> [Sl Sz _] E1 E2 Ln Up _|(i & e & ->) -> _|n y -> -> Up _ E Ly _ _]; try discriminate G; injection G as <-; cbn [go_nth go_no go_at go_fin go_text go_up tail_go].
    + left. eexists. split; [reflexivity|]. cbn [go_nth go_no go_at go_fin go_text go_up]. rewrite Sl, Sz, E1. auto 8.
    + right. split; [exact Up|]. exists y. cbn [tail_items]. rewrite app_nil_r, E, nth_error_app2, Nat.sub_diag by apply le_n. split; [reflexivity|lia].
  - destruct X as [-> _|n n' -> -> [_ _ St] _ E2 _ _ _|(i & e & ->) -> [_ _ St]|n y -> -> _ _ _ _ _ E]; cbn [tail_src]; rewrite ?app_nil_r.
    + destruct O8 as (y & ->). exists (y ++ tail_src x'). rewrite <- app_assoc. reflexivity.
    + rewrite St, E2. exists []. rewrite app_nil_r. reflexivity.
    + rewrite St. exists []. rewrite app_nil_r. reflexivity.
    + rewrite E. exists []. rewrite app_nil_r. reflexivity.
Qed.

Section MIX.

Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Local Abbreviation cd := (ocd V Call Disp PCall KA IR BR CR K0 Expects).
Variables (Cl : bytes -> bytes -> bytes -> Prop) (B : octs).
Hypothesis LB : length B <= cap.
Local Abbreviation SeqP := (seq_proxy K Kq C kf cap B).
Local Abbreviation MixP := (mix_proxy K Kq C kf cap B).
Local Abbreviation J := (Compose.joint MixP (sq_origin cd)).
Local Abbreviation Run := (jo_run MixP (sq_origin cd) Cl B).
Local Abbreviation Step := (jo_step MixP (sq_origin cd) Cl).
Local Abbreviation px := (@jo_px MixP (sq_origin cd)).
Local Abbreviation ng := (@jo_or MixP (sq_origin cd)).
Local Abbreviation lowr := (low K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation RunS := (jo_run SeqP (sq_origin cd) Any_client B).
Local Abbreviation StepS := (jo_step SeqP (sq_origin cd) Any_client).
Local Abbreviation tab_l := (tab_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation way_l := (way_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation xp j := (h_p (hx_b K (fx_x K (px j)))).
Local Abbreviation xg j := (h_log (hx_b K (fx_x K (px j)))).
Definition tab_m (j : J) : tab := ext (tab_l (lowr j)) (fx_tail K (px j)).
Definition way_m (j : J) : way := way_l (lowr j).

(** ** The table is in order *)
Lemma low_of j : Run j -> RunS (lowr j) /\ Tail_ok K (px j) /\ In_dom K (fx_x K (px j)).
Proof. exact (mix_seq K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j). Qed.
Lemma low_seq j : Run j -> seq_run K Kq C kf cap B (fx_x K (px j)).
Proof. intros R. exact (proj1 (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B _ (proj1 (low_of j R)))). Qed.
Lemma low_sound j : Run j -> Sound_w (tab_l (lowr j)) (way_l (lowr j)).
Proof. intros R. exact (sound_s K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ (proj1 (low_of j R))). Qed.
Lemma plain_l j : Run j -> Plain_t (trim (tab_l (lowr j))).
Proof.
  intros R. pose proof (out_run K Kq C kf cap B LB _ (low_seq j R)) as Ou. destruct (out_places _ _ 0 (ou_at _ _ Ou)) as (O1 & O2 & _). rewrite Nat.sub_0_r in O2. split; cbn [trim tab_s r_go r_z r_l t_src low jo_px].
  - reflexivity.
  - rewrite O1, O2. reflexivity.
  - rewrite !length_map. reflexivity.
Qed.
Lemma text_there n x : Now_ok K x n -> 0 < length (n_t n).
Proof. intros A. exact (got_some _ _ (nk_got _ _ _ A)). Qed.
Lemma tail_l j : Run j -> Tail_t (trim (tab_l (lowr j))) (fx_tail K (px j)).
Proof.
  intros R. destruct (low_of j R) as (_ & T & _). pose proof (now_in K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j) as N. unfold Tail_ok, Tail_t in *.
  destruct (fx_tail K (px j)) as [|n|i e]; [exact Logic.I| |destruct T as (T & _); destruct e; [congruence|cbn; lia]]. destruct (N n R eq_refl) as (ev & N1 & N2 & N3 & N6 & N5 & _). pose proof (text_there _ _ T) as Tt. destruct T as [A1 A2 A6 _ _]. destruct (got_len _ _ A2) as (Lh & Lk).
  cbn [trim tab_s t_fw r_l r_c low jo_px jo_or]. split; [exact Tt|]. split; [exact Lh|]. split; [exact A6|]. split; [exists (D.e_text ev); rewrite (map_nth_error _ _ _ N1); unfold up_item; rewrite N2, N3; split; [reflexivity|exact N5]|]. split; [rewrite at_up; exact N6|].
  rewrite length_skipn in Lk. lia.
Qed.
Theorem sound_m j : Run j -> Sound_w (tab_m j) (way_m j).
Proof. intros R. destruct (low_sound j R) as [A1 A2 A3]. constructor; [exact (sound_ext _ _ A1 (plain_l j R) (tail_l j R))|exact A2|exact A3]. Qed.

(** ** One step *)
Lemma low_on j j' : Run j -> Step j j' -> On_w (tab_l (lowr j)) (way_l (lowr j)) (tab_l (lowr j')) (way_l (lowr j')).
Proof.
  intros R S. destruct (low_of j R) as (R1 & T & Dm).
  assert (O1 : forall a a', RunS a -> StepS a a' -> On_w (tab_l a) (way_l a) (tab_l a') (way_l a')) by (intros a a' Ra Sa; exact (on_s K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ _ Ra Sa)).
  destruct (low_step K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B j j' S T Dm) as [E|[S1|(a & S1 & S2)]].
  - rewrite E. apply on_w_refl.
  - exact (O1 _ _ R1 S1).
  - eapply on_w_trans; [exact (O1 _ _ R1 S1)|exact (O1 _ _ (JoStep _ _ _ _ _ _ R1 S1) S2)].
Qed.
(** Nothing more to the client: then no more is recorded either. *)
Lemma wr_same x x' : seq_run K Kq C kf cap B x -> seq_run K Kq C kf cap B x' -> More (g_wr (h_log (hx_b K x))) (g_wr (h_log (hx_b K x'))) -> p_out (h_p (hx_b K x')) = p_out (h_p (hx_b K x)) -> g_wr (h_log (hx_b K x')) = g_wr (h_log (hx_b K x)).
Proof.
  intros R R' (y & E) Eo. destruct (out_places _ _ 0 (ou_at _ _ (out_run K Kq C kf cap B LB _ R))) as (_ & L & _). destruct (out_places _ _ 0 (ou_at _ _ (out_run K Kq C kf cap B LB _ R'))) as (_ & L' & _ & F'). rewrite Eo in *. rewrite E in *. destruct y as [|w y]; [apply app_nil_r|exfalso].
  rewrite map_app, concat_app, length_app, L in L'. rewrite Forall_forall in F'. specialize (F' w ltac:(apply in_or_app; right; left; reflexivity)). cbn [map concat] in L'. rewrite length_app in L'. lia.
Qed.
Lemma still_x x x' j j' : fx_x K (px j) = x -> fx_x K (px j') = x' -> seq_run K Kq C kf cap B x -> seq_run K Kq C kf cap B x' -> hxstep K Q kf cap x x' -> p_out (h_p (hx_b K x')) = p_out (h_p (hx_b K x)) -> Still (trim (tab_l (lowr j))) (trim (tab_l (lowr j'))).
Proof.
  intros E E' R R' S Eo. destruct (in_on K Q kf cap _ _ S) as (_ & _ & _ & W). pose proof (wr_same _ _ R R' W Eo) as Ew. split; cbn [trim tab_s r_l r_z t_src low jo_px]; rewrite E, E', ?Ew, ?Eo; reflexivity.
Qed.
Lemma still_refl T : Still T T. Proof. split; reflexivity. Qed.
Theorem on_m j j' : Run j -> Step j j' -> On_w (tab_m j) (way_m j) (tab_m j') (way_m j').
Proof.
  intros R S. pose proof (low_on j j' R S) as [O1 O2 O3]. constructor; [|exact O2|exact O3]. change (On (ext (trim (tab_l (lowr j))) (fx_tail K (px j))) (ext (trim (tab_l (lowr j'))) (fx_tail K (px j')))). apply on_ext; [exact O1|]. clear O1 O2 O3.
  pose proof (low_seq _ R) as R1. pose proof (low_seq _ (JoStep _ _ _ _ _ _ R S)) as R2. pose proof (proj1 (proj2 (low_of j R))) as T.
  destruct S as [c p r o x H|c p r o p' (H & Dm) H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_px] in *.
  - destruct (fx_tail K p) as [|n|i e]; [apply To_new; auto|eapply To_now; try reflexivity; auto; split; reflexivity|apply To_own; eauto; split; reflexivity].
  - destruct H; cbn [fx_tail fx_x] in *.
    + apply To_new; auto.
    + apply To_new; [reflexivity|]. right. exact (proj2 (proj2 (rd_front _ _ _ H))).
    + apply To_new; [reflexivity|]. right. exact (proj2 (proj2 (rd_front _ _ _ H))).
    + destruct (nk_live _ _ _ T H) as (Rd & At & _). pose proof (nk_got _ _ _ T) as Gk. unfold Got_ok in Gk. rewrite H0 in Gk. destruct (lg_fits _ _ Gk) as (F1 & _). eapply To_now; try reflexivity; auto; [apply still_refl| |intros F; exfalso; pose proof (proj2 (proj2 (rd_front _ _ _ Rd))) as G; exact (Bool.diff_false_true (eq_trans (eq_sym G) F))].
      rewrite (lg_text _ _ Gk). unfold waits_in in *. rewrite At in *. cbn [given n_t]. rewrite !part_len by (first [exact F1|exact (proj1 H4)]). lia.
    + eapply To_now; try reflexivity; auto. apply still_refl.
    + destruct (nk_live _ _ _ T H) as (Rd & _). eapply To_now; try reflexivity; auto; [apply still_refl|cbn [gave n_t]; rewrite length_app; lia|intros F; exfalso; pose proof (proj2 (proj2 (rd_front _ _ _ Rd))) as G; exact (Bool.diff_false_true (eq_trans (eq_sym G) F))].
    + destruct (nk_live _ _ _ T H) as (Rd & _). eapply To_now; try reflexivity; auto. eapply still_x; try reflexivity; try eassumption. exact (sm_out _ _ H4).
    + destruct (finishes K Q kf cap s w t n s0 T H H0 H3) as (_ & _ & Fo & Fw & _). destruct (nk_live _ _ _ T H) as (Rd & _). pose proof (out_run K Kq C kf cap B LB _ R1) as Ou. cbn [hx_b] in Ou. set (y := at_place (p_out (h_p (finish K s n s0))) (length (p_out (h_p s)), length (p_out (h_p s)) + length (n_t n))).
      assert (Ly : length y = length (n_t n)) by (unfold y; rewrite DeltaCover.place_length by (cbn [snd]; rewrite Fo, length_app; split; [apply Nat.lt_add_pos_r; exact (text_there _ _ T)|apply le_n]); cbn [fst snd]; rewrite Nat.add_comm; apply Nat.add_sub).
      apply (To_done _ _ _ _ n y); try reflexivity; auto; cbn [trim tab_s r_l r_z r_shut t_src low jo_px fx_x hx_b].
      * exact (proj2 (proj2 (rd_front _ _ _ Rd))).
      * rewrite Fw. destruct (down_more (p_out (h_p s)) (p_out (h_p s) ++ n_t n) (g_wr (h_log s)) (g_wr (h_log s)) 0 (ou_at _ _ Ou) ltac:(eexists; reflexivity) ltac:(exists []; symmetry; apply app_nil_r)) as (z & Ez). assert (z = []) as -> by (apply (f_equal (@length _)) in Ez; rewrite length_app, !length_map in Ez; destruct z; [reflexivity|cbn in Ez; lia]).
        rewrite app_nil_r in Ez. rewrite map_app. unfold y. rewrite Fo, Ez. reflexivity.
      * rewrite Fo, length_app. reflexivity.
      * rewrite Fw, map_app. reflexivity.
    + destruct (nk_live _ _ _ T H) as (Rd & _). eapply To_now; try reflexivity; auto. eapply still_x; try reflexivity; try eassumption. exact (end_out K Q kf cap _ _ H0 (proj2 (proj2 (rd_front _ _ _ Rd))) H3).
    + eapply To_now; try reflexivity; auto. eapply still_x; try reflexivity; try eassumption. exact (proj1 (out_stop K Kq C kf cap B LB _ _ R1 H0 (nk_up _ _ _ T H))).
    + apply To_new; [reflexivity|]. right. exact (proj1 (proj2 (proj2 H))).
    + apply To_own; [eauto|reflexivity|]. eapply still_x; try reflexivity; try eassumption. exact (proj1 (out_stop K Kq C kf cap B LB _ _ R1 H (proj2 T))).
  - destruct (fx_tail K p) as [|n|i e]; [apply To_new; auto|eapply To_now; try reflexivity; auto; split; reflexivity|apply To_own; eauto; split; reflexivity].
  - destruct (fx_tail K p) as [|n|i e]; [apply To_new; auto|eapply To_now; try reflexivity; auto; split; reflexivity|apply To_own; eauto; split; reflexivity].
Qed.
End MIX.
