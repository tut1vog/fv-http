(** * IV533 to IV554: the requests of both hops, consistent in one execution

    [ReqProj.ReqHCCI], [ReqHCC2]: the request part of SD-II's judgements.
    Here they are shown of observations read off one execution.

    - [first_hop] (IV540): client to HAProxy, for any number of requests,
      without a server: with the client's writes, whatever it wrote behind
      the requests read included, and HAProxy's reads, the requests of the
      hop are consistent if and only if the read that has begun, if one is
      recorded, is at the next message ([Fits]);
    - [second_hop] (IV550): the same from HAProxy to nginx, with the
      messages of which the kernel has accepted an octet, or more of them;
    - [Sees] (IV551, IV552): one observation of two hops: the writers, the
      readers and the forwarding, numbered by the same records of the same
      execution.  [ip] of both hops, and all of the responses, are left
      open; [sees_any]: whatever they are, there is such an observation;
    - [request_history] (IV553), the main result: every execution of
      [HapToNgx.Hops], under every [Sees], has [ReqHCC2] with the three
      relations [Held], [NgxHF.Corresponds] and [FwdCorr], if and only if
      the two begun reads fit;
    - [begun_client], [begun_server] (IV539, IV547): the model has no event
      for a begun read.  If one takes the octets that have arrived behind
      the last complete read for one, it fits;
    - [chain] (IV554, IV555): each request that nginx accepted has one
      request of the client, by the number in the forwarding record, and the
      content along all four records; [origin_chain]: with the origin of
      [HapToNgx.Traced] itself;
    - [whole_rest] (IV559): with the observation well-formed, what the whole
      [HCC2] still asks is [ReqProj.Answers].

    No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec HSRel HSKeep HSObs HFOctets SDGeneric SDTrans SDAudit SDCore.
From FvHttp Require Import RHccI RHop2.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct.
From FvHapBridge Require HeadSpec HapNext HapHtx HapEmit HapBack.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require ConnSafe HapForward HapBackConn HapOptions HapMany HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapFwdRec HapFwdObs HapFwdC HapReads NgxReads HapFwdHops HapFwdKeeps ReqProj.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** A read that has begun, if there is one, begins at the message number
    [n] and is no longer. *)
Definition Fits (w : list ((nat * nat) * request)) (n : nat) (p : option (nat * nat)) : Prop :=
  forall sp, p = Some sp -> exists sp0 v0, nth_error w n = Some (sp0, v0) /\ fst sp = fst sp0 /\ snd sp <= snd sp0.
Lemma fits_none w n : Fits w n None.
Proof. intros sp E. discriminate E. Qed.

(** What [Fits] leaves open, as [CompatRI] does: an interval that ends
    before it begins also fits. *)
Lemma fits_backwards w n sp0 v0 : nth_error w n = Some (sp0, v0) -> Fits w n (Some (fst sp0, 0)).
Proof. intros E sp Es. injection Es as <-. exists sp0, v0. cbn [fst snd]. split; [exact E|]. split; [reflexivity|lia]. Qed.

Lemma reads_fit (ok : request -> request -> Prop) (o : @iobs request) w : iw o = Some w -> Seq (map fst w) ->
  (forall i sp v, nth_error (ir o) i = Some (sp, v) -> exists v0, nth_error w i = Some (sp, v0) /\ ok v0 v) -> (ReqHCCI ok o <-> Fits w (length (ir o)) (ip o)).
Proof.
  intros Ew S R. rewrite (req_local ok o w Ew S). split; [intros ((_ & P) & _); exact P|]. intros P. split; [split; [|exact P]|].
  - intros j sp v N. destruct (R _ _ _ N) as (v0 & N0 & _). exists v0. exact N0.
  - intros j sp v sp0 v0 N N0. destruct (R _ _ _ N) as (v1 & N1 & O). rewrite N0 in N1. injection N1 as _ ->. exact O.
Qed.

Lemma texts_of_len us vs : ConnSafe.TextsOf us vs -> length vs = length us.
Proof. intros F. symmetry. exact (Forall2_length F). Qed.
Lemma texts_of_ne us vs : ConnSafe.TextsOf us vs -> Forall (fun u : bytes => u <> []) us.
Proof. induction 1 as [|u v us vs (c & O) F IH]; constructor; [exact (proj1 O)|exact IH]. Qed.

(** ** Client to HAProxy (IV540) *)
Section FIRST.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Variable cap : nat.
Hypothesis Hc : (Z.of_nat cap <= 2147483647)%Z.
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Variables (qs : list request) (B : HapOct.octs) (e : HapSafe.exec K) (us : list bytes).
Hypotheses (Pq : Forall HapMany.Plain qs) (Lq : length qs = Datatypes.S (length (HapSafe.x_kept e))) (LB : length B <= cap) (St : HapSafe.x_start e = HapMany.begin K Qs false B) (G : HapDemux.d_stat K (snd (HapSafe.x_end e)) = HapDemux.DBlk).
Hypotheses (X : HapSafe.Exe K Qs (HapDemuxSem.no_undo K) kf cap cap e) (W : HapSafe.Wrote K qs e us).
Variables (vs : list request) (o : @iobs request).
Hypotheses (Tv : ConnSafe.TextsOf us vs) (Ew : iw o = Some (client_all qs us vs)) (Er : ir o = hap_ir K e).

Theorem first_hop : ReqHCCI Held o <-> Fits (client_all qs us vs) (length qs) (ip o).
Proof.
  rewrite <- (hap_ir_len K Kok Kq C kf OK QOK IO HR cap Hc qs B e us Pq Lq LB St G X W), <- Er. apply reads_fit; [exact Ew|exact (client_all_seq qs us vs (texts_of_len _ _ Tv) Pq (texts_of_ne _ _ Tv))|].
  intros n sp v N. rewrite Er in N. assert (L : n < length qs) by (rewrite <- (hap_ir_len K Kok Kq C kf OK QOK IO HR cap Hc qs B e us Pq Lq LB St G X W); apply nth_error_Some; congruence).
  destruct (nth_error qs n) as [q|] eqn:E; [|apply nth_error_None in E; lia]. destruct (hap_reads K Kok Kq C kf OK QOK IO HR cap Hc qs B e us Pq Lq LB St G X W n q E) as (v' & N' & Hd).
  rewrite N in N'. injection N' as -> <-. exists q. split; [exact (client_all_nth _ _ _ _ _ E)|exact Hd].
Qed.

(** The octets in the buffer behind the last request read, as far as they
    belong to the client's next message, taken for a begun read (IV539). *)
Theorem begun_client : waiting K e <> [] -> exists u, nth_error us 0 = Some u /\
  let a := length (xs (map H1Ser.ser qs)) in Fits (client_all qs us vs) (length qs) (Some (a, Nat.min (a + length (waiting K e)) (a + length u))).
Proof.
  intros N. destruct (unread K Kok Kq C kf OK QOK IO HR cap Hc qs B e us Pq Lq LB St G X W) as (_ & z & E).
  destruct (nth_error us 0) as [u|] eqn:Eu.
  2: { exfalso. destruct us; [|discriminate Eu]. destruct (waiting K e); [contradiction|discriminate E]. }
  destruct (nth_error vs 0) as [v|] eqn:Ev; [|exfalso; apply nth_error_None in Ev; rewrite (texts_of_len _ _ Tv) in Ev; destruct us; [discriminate Eu|cbn in Ev; lia]].
  exists u. split; [reflexivity|]. intros a sp Es. injection Es as <-.
  eexists _, _. split; [exact (client_all_next qs _ _ u v Eu Ev)|]. cbn [fst snd]. split; [reflexivity|]. unfold a. lia.
Qed.
End FIRST.

(** ** Both hops *)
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
Local Abbreviation ts := (texts (t_mid K t)).
Local Abbreviation all := (length (HB.b_log (HO.x_back (t_mid K t)))).
Local Abbreviation Ent := (Entry K Kq C cap qs e s).

Lemma ups_seq j : Seq (map fst (firstn j (up_w K e s))).
Proof. destruct H. eapply up_seq; try eassumption. exact (run_bound K _ _ ho_run). Qed.
Lemma ups_at j i n x q a : i < j -> Ent i n x q a -> nth_error (firstn j (up_w K e s)) i = Some (place ts i, a).
Proof. intros L [_ _ _ Ev _]. rewrite nth_error_firstn. apply Nat.ltb_lt in L. rewrite L. exact Ev. Qed.
Lemma ngx_ir_len ds : Holds K t ds -> length (ngx_ir K t ds) = 2.
Proof.
  intros (L & _). destruct (ngx_texts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as (P & _).
  unfold ngx_ir. rewrite length_combine, L, Nat.min_id, P. reflexivity.
Qed.
(** One read of nginx, with the message it is of. *)
Lemma ngx_read ds i sp c : Holds K t ds -> nth_error (ngx_ir K t ds) i = Some (sp, c) -> i < 2 /\ sp = place ts i /\ exists n x q a, Ent i n x q a /\ NgxHF.Corresponds a c /\ Same q c.
Proof.
  intros Hd N. assert (L : i < 2) by (rewrite <- (ngx_ir_len ds Hd); apply nth_error_Some; congruence). split; [exact L|].
  destruct (ngx_texts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as (P & _).
  unfold ngx_ir in N. rewrite nth_combine, P in N. destruct (nth_error ds i) as [c'|] eqn:Ec; [|destruct (nth_error [place ts 0; place ts 1] i); discriminate N].
  assert (E : nth_error [place ts 0; place ts 1] i = Some (place ts i)) by (destruct i as [|[|i]]; [reflexivity|reflexivity|lia]). rewrite E in N. injection N as <- <-. split; [reflexivity|].
  exact (holds_values K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds Hd i c' Ec).
Qed.

(** *** HAProxy to nginx (IV550) *)
Theorem second_hop j ds (u : @iobs request) : 2 <= j -> Holds K t ds -> iw u = Some (firstn j (up_w K e s)) -> ir u = ngx_ir K t ds ->
  (ReqHCCI NgxHF.Corresponds u <-> Fits (firstn j (up_w K e s)) 2 (ip u)).
Proof.
  intros L2 Hd Ew Er. rewrite <- (ngx_ir_len ds Hd), <- Er. apply reads_fit; [exact Ew|exact (ups_seq j)|].
  intros i sp c N. rewrite Er in N. destruct (ngx_read ds i sp c Hd N) as (Li & -> & n & x & q & a & En & Co & _). exists a. split; [exact (ups_at j i _ _ _ _ ltac:(lia) En)|exact Co].
Qed.
(** The octets that arrived behind the second request, as far as they belong
    to the third message, taken for a begun read (IV547). *)
Theorem begun_server j : by_kernel s <= j -> later K t <> [] -> exists u, nth_error ts 2 = Some u /\ 2 < by_kernel s /\
  let a := fst (place ts 2) in Fits (firstn j (up_w K e s)) 2 (Some (a, Nat.min (a + length (later K t)) (a + length u))).
Proof.
  intros Lj N. destruct (behind K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as ((z & E) & Bh).
  destruct (nth_error ts 2) as [u|] eqn:Eu.
  2: { exfalso. apply nth_error_None in Eu. rewrite List.skipn_all2 in E by exact Eu. destruct (later K t); [contradiction|discriminate E]. }
  exists u. split; [reflexivity|]. destruct (Bh 2 u (le_n 2) Eu) as (_ & Nk & _). assert (Lk : 2 < by_kernel s).
  { destruct (Nat.le_gt_cases (by_kernel s) 2) as [Q|Q]; [|exact Q]. exfalso. apply N. apply List.skipn_all2. exact (Nk Q). }
  split; [exact Lk|]. intros a sp Es. injection Es as <-. assert (La : 2 < all) by (unfold texts in Eu; rewrite <- (length_map HC.text); apply nth_error_Some; congruence).
  destruct (ents_ K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H 2 La) as (n & x & q & a' & En).
  exists (place ts 2), a'. split; [exact (ups_at j 2 _ _ _ _ ltac:(lia) En)|]. cbn [fst snd]. split; [reflexivity|]. unfold a, place. cbn [fst snd]. rewrite (HapOrigin.xlen_next _ _ _ Eu). lia.
Qed.

(** *** One observation (IV551, IV552)

    [vs]: the requests that the texts [us] are, which the client wrote
    behind those that HAProxy read.  [ds]: what nginx holds. *)
Record Sees (j : nat) (vs ds : list request) (o : @iobs request) (e2 : @hop2 request) : Prop := mkSees {
  se_one : cs e2 = [o];
  se_behind : ConnSafe.TextsOf us vs;
  se_wrote : iw o = Some (client_all qs us vs);
  se_read : ir o = hap_ir K e;
  se_sent : iw (up e2) = Some (firstn j (up_w K e s));
  se_holds : Holds K t ds;
  se_took : ir (up e2) = ngx_ir K t ds;
  se_fwd : fq e2 = firstn j (fwds 0 s) }.
(** Whatever has begun to be read, whatever was answered. *)
Theorem sees_any j vs (o1 o2 : @iobs request) rel : ConnSafe.TextsOf us vs -> exists ds o e2, Sees j vs ds o e2 /\ fr e2 = rel /\
  ip o = ip o1 /\ ig o = ig o1 /\ ic o = ic o1 /\ ip (up e2) = ip o2 /\ ig (up e2) = ig o2 /\ ic (up e2) = ic o2.
Proof.
  intros T. destruct (ngx_values K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as (ds & Hd & _). set (o := IObs (Some (client_all qs us vs)) (hap_ir K e) (ip o1) (ig o1) (ic o1)).
  exists ds, o, (Hop2 [o] (IObs (Some (firstn j (up_w K e s))) (ngx_ir K t ds) (ip o2) (ig o2) (ic o2)) (firstn j (fwds 0 s)) rel). split; [split; auto|]. cbn. auto 10.
Qed.

Section OBS.
Variables (j : nat) (vs ds : list request) (o : @iobs request) (e2 : @hop2 request).
Hypotheses (Se : Sees j vs ds o e2) (L2 : 2 <= j) (Lj : j <= all).
Lemma sees_shows : Shows K qs e s 0 j e2.
Proof.
  destruct Se as [E1 T Ew _ Eu _ _ Ef]. split; [|exact Eu|exact Ef]. destruct (client_all_front qs us vs (texts_of_len _ _ T)) as (w & Q). exists o, w. rewrite E1, Ew, Q. split; reflexivity.
Qed.
Lemma sees_fwd : ReqFwdC HapForward.FwdCorr e2.
Proof. pose proof sees_shows as Sh. destruct H. eapply req_fwdc; try eassumption. exact (run_bound K _ _ ho_run). Qed.
(** The same for the stronger relation of IV558. *)
Theorem sees_more : ReqFwdC FwdMore e2.
Proof.
  pose proof sees_shows as Sh. assert (R : ReqFwdC FwdMore e2 <-> forall k n x q a, k < j -> Ent k n x q a -> FwdMore q a) by (destruct H; eapply relation_iff; try eassumption; exact (run_bound K _ _ ho_run)).
  apply R. intros k n x q a _ [_ _ _ _ S0]. destruct (HapOptions.source_sent K Kok Kq C cap OK QOK HR Hcap _ _ _ S0) as (c & _ & S). exact (sent_more _ _ _ _ S).
Qed.
Lemma sees_first : ReqHCCI Held o <-> Fits (client_all qs us vs) (length qs) (ip o).
Proof. destruct Se as [_ T Ew Er _ _ _ _]. destruct H. eapply first_hop; eassumption. Qed.

(** *** The main result (IV553) *)
Theorem request_history : ReqHCC2 Held NgxHF.Corresponds HapForward.FwdCorr e2 <-> Fits (client_all qs us vs) (length qs) (ip o) /\ Fits (firstn j (up_w K e s)) 2 (ip (up e2)).
Proof.
  pose proof sees_fwd as F. pose proof sees_first as F1. destruct Se as [E1 T Ew Er Eu Hd Et Ef]. pose proof (second_hop j ds (up e2) L2 Hd Eu Et) as F2.
  assert (Wr : Writers e2).
  { split; [|exists (firstn j (up_w K e s)); split; [exact Eu|exact (ups_seq j)]]. intros [|c] o' N; rewrite E1 in N; [|destruct c; discriminate N]. injection N as <-. exists (client_all qs us vs). split; [exact Ew|].
    apply (client_all_seq qs us vs (texts_of_len _ _ T) (ho_plain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) (texts_of_ne _ _ T)). }
  rewrite (req2_local Held NgxHF.Corresponds HapForward.FwdCorr e2 Wr), F2. rewrite <- F1, E1. split.
  - intros (A & A2 & _). split; [exact (A 0 o eq_refl)|exact A2].
  - intros (A & A2). split; [|split; [exact A2|exact F]]. intros [|c] o' N; [injection N as <-; exact A|destruct c; discriminate N].
Qed.
(** With [HCC2]'s own conditions on the observation, the answers are what is
    left of it (IV559). *)
Theorem whole_rest : Known2 e2 -> Fits (client_all qs us vs) (length qs) (ip o) -> Fits (firstn j (up_w K e s)) 2 (ip (up e2)) ->
  (HCC2 Held NgxHF.Corresponds HapForward.FwdCorr e2 <-> Answers e2).
Proof. intros Kn F1 F2. rewrite (hcc2_split _ _ _ e2 Kn), request_history. tauto. Qed.

(** *** One request, along all records (IV554, IV555) *)
Theorem chain i sp c : nth_error (ir (up e2)) i = Some (sp, c) -> exists n q v a,
  In ((0, n), i) (fq e2) /\ (forall x, In (x, i) (fq e2) -> x = (0, n)) /\ (forall m, Traced K qs t i m -> m = n) /\
  cval e2 0 n = Some q /\ nth_error (ir o) n = Some (HO.span qs n, v) /\ nth_error (wof (up e2)) i = Some (sp, a) /\
  Held q v /\ HapForward.FwdCorr q a /\ NgxHF.Corresponds a c /\ Same q c.
Proof.
  intros N. pose proof sees_shows as Sh. pose proof (proj1 (proj2 sees_fwd)) as One. destruct Se as [E1 T Ew Er Eu Hd Et Ef]. rewrite Et in N. destruct (ngx_read ds i sp c Hd N) as (Li & -> & n & x & q & a & En & Co & Sm).
  pose proof En as [_ Em Eq _ S0]. assert (I : In ((0, n), i) (fq e2)) by (apply (at_fq K qs e s 0 j e2 Sh); split; [reflexivity|split; [lia|exact Em]]).
  assert (Rd : exists v, nth_error (hap_ir K e) n = Some (HO.span qs n, v) /\ Held q v) by (clear - OK QOK IO HR Hcap H Eq; destruct H; eapply hap_reads; eassumption). destruct Rd as (v & Nv & Hv).
  exists n, q, v, a. split; [exact I|]. split; [intros y Iy; exact (One _ _ _ Iy I)|]. split; [intros m [_ Tm _]; congruence|].
  split; [exact (at_client K qs e s 0 j e2 Sh n q Eq)|]. split; [rewrite Er; exact Nv|]. split; [unfold wof; rewrite Eu; exact (ups_at j i _ _ _ _ ltac:(lia) En)|].
  split; [exact Hv|]. split; [exact (HapFwdC.source_corr K Kok Kq C OK QOK HR cap Hcap _ _ _ S0)|auto].
Qed.
(** The same with the origin itself, and that there is no other. *)
Corollary origin_chain i sp c : nth_error (ir (up e2)) i = Some (sp, c) -> exists n q v a,
  Traced K qs t i n /\ (forall m, Traced K qs t i m -> m = n) /\ In ((0, n), i) (fq e2) /\ (forall x, In (x, i) (fq e2) -> x = (0, n)) /\
  cval e2 0 n = Some q /\ nth_error (ir o) n = Some (HO.span qs n, v) /\ nth_error (wof (up e2)) i = Some (sp, a) /\
  Held q v /\ HapForward.FwdCorr q a /\ NgxHF.Corresponds a c /\ Same q c.
Proof.
  intros N. destruct (chain i sp c N) as (n & q & v & a & I & U & T & Rest).
  assert (Li : i < 2) by (destruct Se as [_ _ _ _ _ Hd Et _]; rewrite Et in N; exact (proj1 (ngx_read ds i sp c Hd N))).
  destruct (origins K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as (m1 & m2 & T1 & T2 & _).
  assert (Ti : exists m, Traced K qs t i m) by (destruct i as [|[|i]]; [exists m1; exact T1|exists m2; exact T2|lia]). destruct Ti as (m & Ti).
  exists n, q, v, a. split; [rewrite <- (T m Ti); exact Ti|]. auto.
Qed.
End OBS.

(** The cut that the kernel's record gives satisfies the two bounds. *)
Theorem kernel_cut : 2 <= by_kernel s <= all.
Proof.
  destruct (two_begun K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as (L & _). split; [exact L|].
  unfold by_kernel. pose proof (begun_le ts (length (HB.b_sent (HO.x_back s)))) as Bl. unfold texts in Bl at 2. rewrite length_map in Bl. exact Bl.
Qed.
End Hops.
