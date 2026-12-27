(** * IV541 to IV549: what nginx read on the connection from HAProxy

    From an execution of [HapToNgx.Hops]:

    - [ngx_places] (IV542, IV543): for each request that nginx accepted,
      where it began and ended in what arrived, computed from its states;
      [ngx_places_reads]: the places that [NgxTwoSafe.readers] speaks of.
      What nginx holds of each is [HapToNgx.Takes]; [takes_one]: one value
      for each.  Neither HAProxy's texts nor its log occur in either;
    - [ngx_texts] (IV544): the two places are those of HAProxy's first two
      messages in its own record;
    - [ngx_values] (IV545): and each value held corresponds
      ([NgxHF.Corresponds]) to the value of that message;
    - [behind] (IV546 to IV548): the messages behind these two.  Of each, all
      of it, a part or nothing has arrived, and one of which the kernel has
      accepted nothing has not arrived either.  What arrived behind the two
      begins where the third begins.  nginx's states have no more than that:
      the execution ends when the second request is accepted, so there is no
      event for "nginx has begun to read the third" (IV549).

    No definition of SD-II.  No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec HSRel HSKeep HSObs HFOctets SDGeneric SDTrans SDAudit SDCore.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct.
From FvHapBridge Require HeadSpec HapNext HapHtx HapEmit HapBack.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require HapForward HapBackConn HapOptions HapMany HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require HapFwdC.
From IVLife Require Import HapFwdRec HapFwdObs HapReads.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The places (IV542) *)
Definition took_at (K : list Z) (a : nat) (s : cst) : list (nat * nat) :=
  match c_ph s with PEnd (EAcc _ p _) => [(a, a + (Z.to_nat p - length K))] | _ => [] end.
Definition ngx_places (e : NgxTwo.exec) : list (nat * nat) := took_at (e_k0 e) 0 (e_s1 e) ++ took_at (e_k e) (second_at e) (e_s2 e).
Theorem ngx_places_reads e : readers e = map as_reader (ngx_places e).
Proof.
  unfold readers, ngx_places. rewrite map_app. f_equal; unfold reader, took_at.
  - destruct (c_ph (e_s1 e)) as [| | | | | | |[]]; reflexivity.
  - destruct (c_ph (e_s2 e)) as [| | | | | | |[]]; reflexivity.
Qed.

(** ** One value for each (IV542) *)
Lemma agrees_one w w' s r o z r' o' z' : Agrees w s (RsAcc r o z) -> Agrees w' s (RsAcc r' o' z') -> r = r' /\ o = o'.
Proof.
  unfold Agrees. destruct (c_ph s) as [| | | | | | |[]]; try contradiction; try discriminate.
  all: try (intros (l & _ & E); discriminate E).
  intros (l & (f & a & e & Sp & ->) & E) (l' & (f' & a' & e' & Sp' & ->) & E'). destruct (ST.span_det _ _ _ _ _ _ _ Sp Sp') as (_ & -> & ->).
  injection E as -> -> _. injection E' as -> -> _. auto.
Qed.

Section Hops.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (us : list bytes) (B : HapOct.octs) (t : hops K).
Local Abbreviation e := (t_front K t).
Local Abbreviation s := (t_mid K t).
Local Abbreviation ts := (texts (t_mid K t)).
Local Abbreviation Ent := (Entry K Kq C cap qs e s).

Theorem takes_one i c c' : Takes K t i c -> Takes K t i c' -> c = c'.
Proof.
  destruct i as [|[|i]]; cbn [Takes]; [| |tauto].
  - intros (r & o & z & A & ->) (r' & o' & z' & A' & ->). destruct (agrees_one _ _ _ _ _ _ _ _ _ A A') as (-> & ->). reflexivity.
  - intros (r & o & r1 & o1 & z & z1 & _ & A & ->) (r' & o' & r1' & o1' & z' & z1' & _ & A' & ->). destruct (agrees_one _ _ _ _ _ _ _ _ _ A A') as (-> & ->). reflexivity.
Qed.
(** The record of nginx's reads: [ds] has what it holds of each. *)
Definition Holds (ds : list request) : Prop := length ds = length (ngx_places (t_ngx K t)) /\ forall i c, nth_error ds i = Some c -> Takes K t i c.
Definition ngx_ir (ds : list request) : list ((nat * nat) * request) := combine (ngx_places (t_ngx K t)) ds.

Hypothesis H : Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t.
Lemma ents_ k : k < length (HB.b_log (HO.x_back s)) -> exists n x q a, Ent k n x q a.
Proof. destruct H. eapply entry; try eassumption. exact (run_bound K _ _ ho_run). Qed.

(** ** The places are those of the first two messages (IV543, IV544) *)
Theorem ngx_texts : ngx_places (t_ngx K t) = [place ts 0; place ts 1] /\ 2 <= length ts.
Proof.
  destruct (boundaries K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as (x1 & x2 & l & later & El & _ & Rd & _).
  assert (F : Forall (fun u => u <> []) ts) by (destruct H; eapply texts_ne; try eassumption; exact (run_bound K _ _ ho_run)).
  unfold texts in *. rewrite El in *. cbn [map] in *. split; [|cbn; lia].
  inversion_clear F as [|? ? N1 F']. inversion_clear F' as [|? ? N2 _].
  assert (P0 : place (HC.text x1 :: HC.text x2 :: map HC.text l) 0 = (0, length (HC.text x1))).
  { unfold place. rewrite xlen_cons. unfold xlen. cbn. f_equal. lia. }
  assert (P1 : place (HC.text x1 :: HC.text x2 :: map HC.text l) 1 = (length (HC.text x1), length (HC.text x1) + length (HC.text x2))).
  { unfold place. rewrite !xlen_cons. unfold xlen. cbn. f_equal; lia. }
  rewrite P0, P1. rewrite ngx_places_reads in Rd. destruct (ngx_places (t_ngx K t)) as [|p1 [|p2 [|p3 ps]]]; try discriminate Rd. cbn [map] in Rd.
  assert (E1 : as_reader p1 = RM 0 (iv 0 (length (HC.text x1)))) by congruence. assert (E2 : as_reader p2 = RM (length (HC.text x1)) (iv (length (HC.text x1)) (length (HC.text x1) + length (HC.text x2)))) by congruence.
  assert (L1 : 0 < length (HC.text x1)) by (destruct (HC.text x1); [contradiction|cbn; lia]). assert (L2 : 0 < length (HC.text x2)) by (destruct (HC.text x2); [contradiction|cbn; lia]).
  rewrite (place_exact p1 (0, length (HC.text x1)) E1 L1), (place_exact p2 (length (HC.text x1), length (HC.text x1) + length (HC.text x2)) E2 ltac:(cbn; lia)). reflexivity.
Qed.

(** ** The values (IV545) *)
Theorem ngx_values : exists ds, Holds ds /\ forall i c, nth_error ds i = Some c -> exists n x q a, Ent i n x q a /\ NgxHF.Corresponds a c /\ Same q c.
Proof.
  destruct ngx_texts as (Pl & L2). destruct (two_requests K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as (m1 & m2 & q1 & q2 & a1 & a2 & x1 & x2 & later & P).
  destruct P as [(l & El) (w & Ew) E1 E2 S1 S2 Er J C1 C2 _ _]. destruct J as [[_ _ (r1 & o1 & A1 & K1) (r2 & o2 & A2 & K2) _] _ _ _].
  assert (Ex : t_rcv K t = xs (HC.text x1 :: HC.text x2 :: [later])) by (rewrite HapToNgx.xs_concat, Er; cbn [concat]; rewrite app_nil_r; reflexivity). rewrite <- Ex in A1.
  assert (Ln : length ts = length (HB.b_log (HO.x_back s))) by (unfold texts; apply length_map).
  exists [NgxHF.ngx_reads r1 o1; NgxHF.ngx_reads r2 o2]. split; [split; [rewrite Pl; reflexivity|]|].
  - intros [|[|i]] c E; [injection E as <-; exists r1, o1; eexists; split; [exact A1|reflexivity]|injection E as <-; exists r2, o2, r1, o1; do 2 eexists; split; [exact A1|split; [exact A2|reflexivity]]|destruct i; discriminate E].
  - assert (G : forall i m x q a c, i < 2 -> nth_error (HB.b_log (HO.x_back s)) i = Some x -> nth_error (HO.x_who s) i = Some m -> nth_error qs m = Some q -> HC.Source K Kq C cap x q a -> NgxHF.Corresponds a c -> exists n x q a, Ent i n x q a /\ NgxHF.Corresponds a c /\ Same q c).
    { intros i m x q a c Li Ex' Em Eq S0 Co. destruct (ents_ i ltac:(lia)) as (m' & x' & q' & a' & En). exists m', x', q', a'. split; [exact En|]. destruct En as [Ex2 Em' Eq' _ S0'].
      rewrite Ex' in Ex2. injection Ex2 as <-. rewrite Em in Em'. injection Em' as <-. rewrite Eq in Eq'. injection Eq' as <-.
      rewrite <- (HapFwdC.source_same K Kok Kq C OK QOK HR cap Hcap _ _ _ _ S0 S0'). split; [exact Co|exact (same_of _ _ _ (HapFwdC.source_corr K Kok Kq C OK QOK HR cap Hcap _ _ _ S0) Co)]. }
    intros [|[|i]] c E; [injection E as <-|injection E as <-|destruct i; discriminate E].
    + apply (G 0 m1 x1 q1 a1 _ ltac:(lia)); try assumption; [rewrite El; reflexivity|rewrite Ew; reflexivity].
    + apply (G 1 m2 x2 q2 a2 _ ltac:(lia)); try assumption; [rewrite El; reflexivity|rewrite Ew; reflexivity].
Qed.
(** So for whatever is held. *)
Theorem holds_values ds : Holds ds -> forall i c, nth_error ds i = Some c -> exists n x q a, Ent i n x q a /\ NgxHF.Corresponds a c /\ Same q c.
Proof.
  intros (L & T) i c E. destruct ngx_values as (ds' & (L' & T') & Vs). destruct (nth_error ds' i) as [c'|] eqn:E'.
  - rewrite (takes_one _ _ _ (T _ _ E) (T' _ _ E')). exact (Vs _ _ E').
  - apply nth_error_None in E'. assert (i < length ds) by (apply nth_error_Some; congruence). lia.
Qed.

(** ** Behind the two (IV546 to IV548) *)
Definition later : bytes := skipn (fst (place ts 2)) (t_rcv K t).
Theorem behind : (exists z, concat (skipn 2 ts) = later ++ z) /\
  forall k u, 2 <= k -> nth_error ts k = Some u ->
    (Phase ts (t_rcv K t) k Whole_out \/ Phase ts (t_rcv K t) k Part_out \/ Phase ts (t_rcv K t) k None_out) /\
    (by_kernel s <= k -> Phase ts (t_rcv K t) k None_out) /\
    ~ In (place ts k) (ngx_places (t_ngx K t)).
Proof.
  destruct (net_front K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H) as (r & E). change (concat ts = t_rcv K t ++ r) in E.
  assert (F : Forall (fun u => u <> []) ts) by (destruct H; eapply texts_ne; try eassumption; exact (run_bound K _ _ ho_run)).
  destruct ngx_texts as (Pl & L2). split.
  - destruct (boundaries K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as (x1 & x2 & l & y & El & Er & _).
    exists r. unfold later, place. cbn [fst]. unfold texts in *. rewrite El in *. cbn [map skipn concat] in *. rewrite Er in *. rewrite !xlen_cons. unfold xlen. cbn [firstn]. replace (length (xs [])) with 0 by reflexivity.
    rewrite Nat.add_0_r, app_assoc, skipn_app, <- length_app, List.skipn_all, Nat.sub_diag. cbn [app skipn]. rewrite <- !app_assoc in E. do 2 apply app_inv_head in E. exact E.
  - intros k u Lk Eu. split; [|split].
    + destruct (sent_phase ts (t_rcv K t) r E k u Eu) as [(P & _)|[(P & _)|(P & _)]]; auto.
    + intros Lb. assert (Lt : k < length ts) by (apply nth_error_Some; congruence). destruct (ho_net _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (y & En).
      pose proof (begun_iff ts (length (HB.b_sent (HO.x_back s))) k Lt) as I. unfold by_kernel in Lb. rewrite En, length_app in I. rewrite En, length_app in Lb. unfold Phase, place. cbn [fst]. lia.
    + rewrite Pl. assert (Lt : k < length ts) by (apply nth_error_Some; congruence). destruct (nth_error ts 1) as [u1|] eqn:E1; [|apply nth_error_None in E1; lia]. destruct (nth_error ts 0) as [u0|] eqn:E0; [|apply nth_error_None in E0; lia].
      rewrite Forall_forall in F. pose proof (F _ (nth_error_In _ _ E1)) as N1. pose proof (F _ (nth_error_In _ _ E0)) as N0.
      assert (0 < length u1) by (destruct u1; [contradiction|cbn; lia]). assert (0 < length u0) by (destruct u0; [contradiction|cbn; lia]).
      pose proof (HapOrigin.xlen_next _ _ _ E1). pose proof (HapOrigin.xlen_next _ _ _ E0). pose proof (HapOrigin.xlen_le ts 2 k ltac:(lia)). unfold place. intros [Q|[Q|[]]]; injection Q as Q1 Q2; lia.
Qed.
End Hops.
