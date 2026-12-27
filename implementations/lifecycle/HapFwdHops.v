(** * IV517, IV527, IV528: the same execution with nginx, and examples

    - [hops_fwdc] (IV527): in every execution of [HapToNgx.Hops] the two
      requests that [HapToNgxFinal.request_direction] speaks of are the
      first two entries of the forwarding record: the same numbers on the
      client connection, the same requests of the client, and the values
      written are those that HF's server takes.  At least two of the
      messages have begun by what the kernel accepted, and this follows from
      nginx's acceptances ([HapToNgx.covers]).  Messages behind them stay in
      both records, whether nginx has read them or not; the record is made
      without nginx, and is not cut at two;
    - [twins], [twins_seen] (IV510, IV526, IV528): two equal requests: [ReqFwdC] with
      [FwdCorr], with two entries that only their numbers tell apart; not
      with equality, and not with HF's rules for the proxy [px0];
    - [three_cuts] (IV516, IV517): a run in which one message is attached and
      nothing of it is written, while of the one before it all is in the
      buffer and a part was accepted by the kernel: the three cuts differ,
      and the clauses hold at each;
    - [equal_case] (IV528): a request that HAProxy sends on as it is, field
      names and all.  So equality fails by the names, not always.

    Function models; no octet of these was sent to a real program.  No
    axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSRel HSObs H1Ser HFProxy.
From FvHttp Require Import RHccI RHop2.
From FvHttp Require Import HFContext HFPersist HFSeq HFServerConn HFClientConn HFConn.
From HapFV Require HapInc.
From FvHapBridge Require HeadSpec HapNext HapHtx HapEmit HapBack.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require HapForward HapBackConn HapOptions.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx HapToNgxHF HapToNgxRules HapToNgxFinal.
From IVLife Require Import HapFwdRec HapFwdObs HapFwdC.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section Hops.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (us : list bytes) (B : HapOct.octs) (t : hops K).
Hypothesis H : Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t.
Local Abbreviation e := (t_front K t).
Local Abbreviation s := (t_mid K t).
Local Abbreviation all := (length (HB.b_log (HO.x_back (t_mid K t)))).
Local Abbreviation Ent := (Entry K Kq C cap qs e s).

Lemma ents k : k < all -> exists n x q a, Ent k n x q a.
Proof. destruct H. eapply entry; try eassumption. exact (run_bound K _ _ ho_run). Qed.

(** What the server's two acceptances say of the record: at least two of the
    messages have an octet that the kernel accepted. *)
Theorem two_begun : 2 <= by_kernel s /\ 2 <= all.
Proof.
  destruct (covers K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as (x1 & x2 & l & El & Cv).
  assert (L : 2 <= all) by (rewrite El; cbn; lia). split; [|exact L].
  destruct (ho_net _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (y & En). unfold by_kernel. apply begun_iff; [unfold texts; rewrite length_map; lia|].
  assert (Ne : HC.text x2 <> []).
  { assert (F : Forall (fun u => u <> []) (texts s)) by (destruct H; eapply texts_ne; try eassumption; exact (run_bound K _ _ ho_run)). unfold texts in F. rewrite El in F. inversion_clear F as [|? ? _ F']. inversion_clear F'. assumption. }
  unfold Covers in Cv. rewrite En, length_app. unfold texts. rewrite El. unfold HSExec.xlen. cbn [map firstn]. rewrite xs_concat. cbn [concat]. rewrite app_nil_r. destruct (HC.text x2); [contradiction|cbn [length] in Cv; lia].
Qed.

(** [c0]: a number for the client connection; [j]: a cut, not less than the
    two that nginx accepted. *)
Record Seen (c0 : nat) (m1 m2 : nat) (q1 q2 a1 a2 : request) (e2 : @hop2 request) : Prop := mkSeen {
  sn_fwd : ReqFwdC HapForward.FwdCorr e2;
  sn_one : In ((c0, m1), 0) (fq e2);
  sn_two : In ((c0, m2), 1) (fq e2);
  sn_req : cval e2 c0 m1 = Some q1 /\ cval e2 c0 m2 = Some q2;
  sn_val : pval e2 0 = Some a1 /\ pval e2 1 = Some a2 }.
Theorem hops_fwdc c d : c_persist c = true -> k_proxy d = false -> exists m1 m2 q1 q2 a1 a2 k h,
  Direction K Kq C cap qs t c d m1 m2 q1 q2 a1 a2 k h /\
  forall c0 j e2, 2 <= j <= all -> Shows K qs e s c0 j e2 ->
    Seen c0 m1 m2 q1 q2 a1 a2 e2 /\ forall i, 2 <= i < j -> exists n x q a, Ent i n x q a /\ In ((c0, n), i) (fq e2) /\ pval e2 i = Some a.
Proof.
  intros Cp Px. destruct (request_direction K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H c d Cp Px) as (m1 & m2 & q1 & q2 & a1 & a2 & k & h & Di).
  exists m1, m2, q1, q2, a1, a2, k, h. split; [exact Di|]. intros c0 j e2 (L2 & Lj) Sh. destruct Di as [(x1 & x2 & later & [(l & El) (w & Ew) E1 E2 S1 S2 _ _ _ _ _ _]) _ _ _ _ _ _ _ _ _ _].
  pose proof (ho_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Rn. pose proof (run_bound K _ _ Rn) as Bd.
  assert (A : forall i m x q a, i < j -> nth_error (HB.b_log (HO.x_back s)) i = Some x -> nth_error (HO.x_who s) i = Some m -> nth_error qs m = Some q -> HC.Source K Kq C cap x q a -> cval e2 c0 m = Some q /\ pval e2 i = Some a /\ In ((c0, m), i) (fq e2)).
  { intros i m x q a L Ex Em Eq S0. destruct (ents i ltac:(lia)) as (m' & x' & q' & a' & En). pose proof En as [Ex' Em' Eq' _ S0'].
    rewrite Ex in Ex'. injection Ex' as <-. rewrite Em in Em'. injection Em' as <-. rewrite Eq in Eq'. injection Eq' as <-.
    rewrite (source_same K Kok Kq C OK QOK HR cap Hcap _ _ _ _ S0 S0'). split; [exact (at_client K qs e s c0 j e2 Sh _ _ Eq)|]. split; [exact (at_up K Kq C cap qs e s c0 j e2 Sh _ _ _ _ _ L En)|].
    apply (at_fq K qs e s c0 j e2 Sh). auto. }
  destruct (A 0 m1 x1 q1 a1 ltac:(lia) ltac:(rewrite El; reflexivity) ltac:(rewrite Ew; reflexivity) E1 S1) as (C1 & P1 & I1).
  destruct (A 1 m2 x2 q2 a2 ltac:(lia) ltac:(rewrite El; reflexivity) ltac:(rewrite Ew; reflexivity) E2 S2) as (C2 & P2 & I2). split.
  - split; auto. destruct H. eapply req_fwdc; eassumption.
  - intros i Li. destruct (ents i ltac:(lia)) as (n & x & q & a & En). exists n, x, q, a. split; [exact En|]. destruct En as [Ex Em Eq _ S0]. destruct (A i n x q a ltac:(lia) Ex Em Eq S0) as (_ & P & I). auto.
Qed.
End Hops.

(** ** Examples *)
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
From HapFV Require Import HapOct HapChunk HapState HapObs HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapServerWit HapMany HapSafe HapOrigin HapToNgxWit HapRulesWit.
Local Open Scope nat_scope.

(** Two equal requests, two equal messages, two entries (IV510). *)
Theorem twins : exists f s x, Front q_post h_post f /\ xrun unit f s /\ b_log (x_back s) = [x; x] /\
  fwds 0 s = [((0, 0), 0); ((0, 1), 1)] /\ (forall k k', In ((0, 0), k) (fwds 0 s) -> In ((0, 1), k') (fwds 0 s) -> k = 0 /\ k' = 1).
Proof.
  destruct front_post as (f & F). destruct (streams _ _ f 9 t_post F) as (s & R & W & _ & _ & El).
  { intros b1 E1. vm_compute in E1. injection E1 as <-. eexists. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. }
  exists f, s, (phi0, h_post). split; [exact F|]. split; [exact R|]. split; [exact El|]. unfold fwds. rewrite W. split; [reflexivity|].
  intros k k' I I'. cbn in I, I'. destruct I as [E|[E|[]]]; injection E; destruct I' as [E'|[E'|[]]]; injection E'; intros; subst; auto; discriminate.
Qed.

Section TWINS.
Variables (f : exec unit) (s : xst).
Hypotheses (F : Front q_post h_post f) (R : Bound unit f s).
Local Abbreviation qs := [q_post; q_post].
Local Abbreviation Ent := (Entry unit top CF 1024 qs f s).
Lemma twin_pre : Forall Plain qs /\ length qs = Datatypes.S (length (x_kept f)) /\ length (ser q_post ++ firstn 9 (ser q_post)) <= 1024.
Proof. split; [repeat constructor; try discriminate; vm_compute; reflexivity|]. split; [rewrite (fr_count _ _ _ F); reflexivity|le_c]. Qed.
Lemma twin_entry k : k < length (b_log (x_back s)) -> exists n x q a, Ent k n x q a.
Proof. destruct twin_pre as (P1 & P2 & P3). destruct F as [St _ X Ls Wr Fl _ _]. exact (entry unit top top CF kf cf_ok cf_quiet cf_init cf_reads 1024 ltac:(lia) qs _ f [] P1 P2 P3 St Ls X Wr Fl s R k). Qed.
Lemma twin_fwdc c j e2 : Shows unit qs f s c j e2 -> j <= length (b_log (x_back s)) -> ReqFwdC FwdCorr e2.
Proof. destruct twin_pre as (P1 & P2 & P3). destruct F as [St _ X Ls Wr Fl _ _]. exact (req_fwdc unit top top CF kf cf_ok cf_quiet cf_init cf_reads 1024 ltac:(lia) qs _ f [] P1 P2 P3 St Ls X Wr Fl s R c j e2). Qed.
Lemma twin_is k n x q a : Ent k n x q a -> q = q_post.
Proof. intros [_ _ E _ _]. destruct n as [|[|[|n]]]; cbn in E; congruence. Qed.
Lemma twin_not c j e2 lv : Shows unit qs f s c j e2 -> 0 < j <= length (b_log (x_back s)) -> ~ ReqFwdC eq e2 /\ ~ ReqFwdC (FwdReq lv px0) e2.
Proof.
  intros Sh (L0 & L). destruct (twin_entry 0 ltac:(lia)) as (n & x & q & a & En). pose proof (twin_is _ _ _ _ _ En) as ->.
  destruct twin_pre as (P1 & P2 & P3). destruct F as [St _ X Ls Wr Fl _ _]. split.
  - refine (equal_not unit top top CF kf cf_ok cf_quiet cf_init cf_reads 1024 ltac:(lia) qs _ f [] P1 P2 P3 St Ls X Wr Fl s R c j e2 Sh L _ _ _ _ _ (b "Host") (b "a.example") L0 En _ _ _); [left; vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; discriminate].
  - refine (rules_never unit top top CF kf cf_ok cf_quiet cf_init cf_reads 1024 ltac:(lia) qs _ f [] P1 P2 P3 St Ls X Wr Fl s R c j e2 Sh L lv px0 _ _ _ _ _ L0 En _). vm_compute. reflexivity.
Qed.
End TWINS.

Theorem twins_seen : exists f s e2, Front q_post h_post f /\ xrun unit f s /\ Shows unit [q_post; q_post] f s 0 2 e2 /\
  fq e2 = [((0, 0), 0); ((0, 1), 1)] /\ cval e2 0 0 = cval e2 0 1 /\ pval e2 0 = pval e2 1 /\ pval e2 0 <> None /\
  ReqFwdC FwdCorr e2 /\ ~ ReqFwdC eq e2 /\ forall lv, ~ ReqFwdC (FwdReq lv px0) e2.
Proof.
  destruct twins as (f & s & x & F & R & El & Ef & _). pose proof (run_bound unit f s R) as Bd.
  destruct (shows_any unit [q_post; q_post] f s 2 (IObs None [] None [] []) (IObs None [] None [] []) []) as (e2 & Sh & _). exists f, s, e2.
  split; [exact F|]. split; [exact R|]. split; [exact Sh|]. split; [rewrite (sh_fq _ _ _ _ _ _ _ Sh), Ef; reflexivity|].
  split; [rewrite !(at_client _ _ _ _ _ _ _ Sh _ q_post) by reflexivity; reflexivity|].
  assert (E : exists a, pval e2 0 = Some a /\ pval e2 1 = Some a).
  { destruct (twin_entry f s F Bd 0 ltac:(rewrite El; cbn; lia)) as (n & x1 & q & a & En). destruct (twin_entry f s F Bd 1 ltac:(rewrite El; cbn; lia)) as (n' & x2 & q' & a' & En').
    pose proof (twin_is _ _ _ _ _ _ _ En) as ->. pose proof (twin_is _ _ _ _ _ _ _ En') as ->. exists a. split; [exact (at_up unit top CF 1024 [q_post; q_post] f s 0 2 e2 Sh 0 _ _ _ _ ltac:(lia) En)|].
    rewrite (at_up unit top CF 1024 [q_post; q_post] f s 0 2 e2 Sh 1 _ _ _ _ ltac:(lia) En'). destruct En as [E1 _ _ _ S1], En' as [E2 _ _ _ S2]. rewrite El in E1, E2. injection E1 as <-. injection E2 as <-.
    f_equal. exact (source_same unit top top CF cf_ok cf_quiet cf_reads 1024 ltac:(lia) _ _ _ _ S2 S1). }
  destruct E as (a & E1 & E2). split; [congruence|]. split; [congruence|]. split; [apply (twin_fwdc f s F Bd _ _ _ Sh); rewrite El; cbn; lia|].
  assert (L : 0 < 2 <= length (b_log (x_back s))) by (rewrite El; cbn; lia).
  split; [exact (proj1 (twin_not f s F Bd _ _ _ Should Sh L))|intros lv; exact (proj2 (twin_not f s F Bd _ _ _ lv Sh L))].
Qed.

(** The first message is in the buffer whole and 30 of its octets are sent;
    the second is attached and nothing of it is written. *)
Theorem three_cuts : exists f s, Front q_post h_post f /\ xrun unit f s /\ by_kernel s = 1 /\ by_buffer s = 1 /\ by_stream s = 2 /\
  Phase (texts s) (b_sent (x_back s)) 0 Part_out /\ Phase (texts s) (b_put (x_back s)) 0 Whole_out /\ Phase (texts s) (b_put (x_back s)) 1 None_out /\
  forall j e2, j = by_kernel s \/ j = by_stream s -> Shows unit [q_post; q_post] f s 0 j e2 -> ReqFwdC FwdCorr e2.
Proof.
  destruct front_post as (f & F). pose proof (take f xs0 h_post (XR0 _ _) eq_refl (fr_one _ _ _ F) eq_refl eq_refl eq_refl) as R1.
  destruct (play (x_back (taken xs0 h_post 0)) first_out) as [b1|] eqn:E1; [|vm_compute in E1; discriminate E1].
  pose proof (play_on _ _ first_out b1 R1 eq_refl E1) as R2. cbn [taken xs0 x_got x_str x_who x_gone app] in R2.
  assert (I1 : b_ph b1 = CIdle /\ b_cur b1 = None /\ b_err b1 = false) by (vm_compute in E1; injection E1 as <-; auto). destruct I1 as (I1 & I2 & I3).
  pose proof (take f _ h_post R2 eq_refl (fr_two _ _ _ F) I1 I2 I3) as R3. eexists f, _. split; [exact F|]. split; [exact R3|]. vm_compute in E1. injection E1 as <-.
  assert (M : forall P Q0 : Prop, P -> (P -> Q0) -> P /\ Q0) by tauto.
  apply M; [vm_compute; reflexivity|intros K1]. apply M; [vm_compute; reflexivity|intros _]. apply M; [reflexivity|intros K2].
  split; [vm_compute; lia|]. split; [vm_compute; lia|]. split; [vm_compute; lia|].
  intros j e2 Ej Sh. apply (twin_fwdc f _ F (run_bound unit f _ R3) _ _ _ Sh). unfold by_stream in K2. unfold by_stream in Ej. rewrite K1, K2 in Ej. rewrite K2. lia.
Qed.

(** ** A request sent on as it is (IV528) *)
Definition q_low : request := mkRequest (b "GET") (b "/") (1, 1) [(b "host", b "a")] [] [].
Definition r_low := held q_low (req_fields q_low) 16.
Lemma d_low : Completes unit top CF 1024 (ser q_low ++ more) r_low more.
Proof. head_only q_low (req_fields q_low) 16%N. Qed.
Theorem equal_case : Goes_on q_low r_low 0 /\ out r_low 0 = q_low /\ out r_ge 0 <> q_get /\ Goes_on q_get r_ge 0.
Proof. split; [goes_w d_low|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|apply all_go]. Qed.
