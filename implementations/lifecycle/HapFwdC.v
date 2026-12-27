(** * IV521 to IV528: what HAProxy forwarded, and SD-II's [FwdC]

    [RHop2.FwdC] is taken as SD-II-R-II has it (IV501).  Its first three
    clauses speak of the request direction ([ReqFwdC]), the fourth of
    relayed responses ([RelayC]); [fwdc_split] is that and no more.

    [Shows c j e2]: the observation [e2] of two hops has the client's writes
    on connection [c], the first [j] of HAProxy's messages on the server
    connection, and the first [j] entries of the forwarding record.  All
    else of [e2], which is what both sides read and every response, is left
    open and nothing is said of it (IV521); [shows_any]: whatever it is,
    there is such an observation.  [j] may be the number of messages
    attached, or of those with an octet in the output buffer, or with an
    octet accepted by the kernel ([HapFwdObs.cuts_order]).

    - [req_fwdc] (IV522 to IV526), the main result: for any number of
      requests, an execution of [HapOrigin] gives [ReqFwdC FwdCorr] for
      every [e2] that shows it, at every cut [j].  Nothing of a server is
      among the premises;
    - [cut_together]: with the two records cut at [j] and [j'], the clauses
      hold if and only if [j = j'].  So the record of what was forwarded may
      not be left at all attached messages when the writes are cut, nor the
      other way round;
    - [relation_iff], [equal_iff], [rules_never] (IV528): which relation can
      stand for [fwdok].  Equality needs that each request forwarded has
      lower-case names only ([equal_names]); HF's [FwdReq] never holds,
      since HAProxy writes no Via, unless the client's request already names
      the proxy there; [FwdCorr] holds always;
    - [corr_omits]: what [FwdCorr] says nothing of;
    - [known_rest], [hcc2_rest] (IV520): what [Known2] and [HCC2] still ask
      for once the writes and the forwarding are there.

    [HapFwdHops] ties this to the execution with nginx, and computes
    examples.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFOctets H1Ser HFProxy.
From FvHttp Require Import RHccI RHop2.
From HapFV Require Import HapOct HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVLife Require Import HapOutput HapForward HapMany HapSafe HapBackConn HapOrigin HapOptions HapRules HapFwdRec HapFwdObs.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The first three clauses (IV521) *)
Section SPLIT.
Context {V : Type}.
Implicit Type h : @hop2 V.
Definition Values (R : V -> V -> Prop) h : Prop := forall c i k, In ((c, i), k) (fq h) -> exists v v', cval h c i = Some v /\ pval h k = Some v' /\ R v v'.
Definition OneSource h : Prop := forall a b k, In (a, k) (fq h) -> In (b, k) (fq h) -> a = b.
Definition Covered h : Prop := forall k, k < length (wof (up h)) -> exists a, In (a, k) (fq h).
Definition ReqFwdC (R : V -> V -> Prop) h : Prop := Values R h /\ OneSource h /\ Covered h.
Definition RelayC h : Prop := forall a k, In (a, k) (fr h) -> In (a, k) (fq h).
Theorem fwdc_split R h : FwdC R h <-> ReqFwdC R h /\ RelayC h.
Proof. unfold FwdC, ReqFwdC, RelayC, Values, OneSource, Covered. tauto. Qed.
End SPLIT.

(** ** Names (IV528) *)
Lemma lower_fixed (l : list field) : map lower_hdr l = l -> Forall (fun f => lower (fst f) = fst f) l.
Proof. induction l as [|[n v] l IH]; intros E; constructor; cbn [map] in E; injection E as En E; [exact En|exact (IH E)]. Qed.
(** A request that is its own forwarded form has lower-case names, for all
    the fields that [FwdCorr] speaks of. *)
Theorem equal_names q : FwdCorr q q -> Forall (fun f => lower (fst f) = fst f) (filter kept (req_fields q)).
Proof. intros C. exact (lower_fixed _ (eq_sym (fc_fields _ _ C))). Qed.
Corollary not_equal q a n v : FwdCorr q a -> In (n, v) (req_fields q) -> kept (n, v) = true -> lower n <> n -> q <> a.
Proof.
  intros C I K N <-. pose proof (equal_names q C) as F. rewrite Forall_forall in F. exact (N (F (n, v) (proj2 (filter_In _ _ _) (conj I K)))).
Qed.
(** The options that HAProxy itself decides on, and the names with "_", can
    differ in two requests that [FwdCorr] accepts for the same [q]. *)
Theorem corr_omits q a n v : FwdCorr q a -> kept (n, v) = false -> lower n <> s_transfer_encoding ->
  FwdCorr q (mkRequest (req_method a) (req_target a) (req_version a) (req_fields a ++ [(n, v)]) (req_body a) (req_trailers a)).
Proof.
  intros [M T Vr Bo F Te Tr] K N. split; cbn [req_method req_target req_version req_fields req_body req_trailers]; try assumption.
  - rewrite filter_app, F. cbn [filter]. rewrite K. apply app_nil_r.
  - rewrite HFField.fv_app, Te. unfold field_values. cbn [filter fst]. rewrite eqb_no by exact N. reflexivity.
Qed.

(** ** One client's request, one form (for IV527) *)
Lemma sent_same p c c' q a a' : Sent p c q a -> Sent p c' q a' -> a = a'.
Proof.
  intros S S'. pose proof (se_corr _ _ _ _ S) as [M T Vr Bo _ _ Tr]. pose proof (se_corr _ _ _ _ S') as [M' T' Vr' Bo' _ _ Tr'].
  assert (F : req_fields a = req_fields a').
  { rewrite (se_out _ _ _ _ S), (se_out _ _ _ _ S'). cbn [fwd_request req_fields]. f_equal.
    destruct (se_index _ _ _ _ S) as (s & I), (se_index _ _ _ _ S') as (s' & I'). rewrite I in I'. injection I' as <- Eh.
    destruct (se_flags _ _ _ _ S) as (_ & s1 & o1 & I1 & _ & _ & _ & U1 & H1), (se_flags _ _ _ _ S') as (_ & s2 & o2 & I2 & _ & _ & _ & U2 & H2).
    rewrite I in I1, I2. injection I1 as <- _. injection I2 as <- _.
    assert (D : d_hdrs_out c = d_hdrs_out c') by (unfold d_hdrs_out, post_hdrs; rewrite U1, U2, H1, H2, Eh; reflexivity).
    unfold fwd_fields. rewrite D. reflexivity. }
  destruct a, a'. cbn in *. congruence.
Qed.

Section DOMAIN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hc : (Z.of_nat cap <= 2147483647)%Z.
Variables (qs : list request) (B : octs) (e : exec K) (us : list bytes).
Hypotheses (Pq : Forall Plain qs) (Lq : length qs = S (length (x_kept e))) (LB : length B <= cap) (St : x_start e = begin K Q false B) (G : d_stat K (snd (x_end e)) = DBlk).
Hypotheses (X : Exe K Q (no_undo K) kf cap cap e) (W : Wrote K qs e us) (Fl : FlagsRead K qs e).
Variable s : xst.
Hypothesis R : Bound K e s.
Local Abbreviation all := (length (b_log (x_back s))).
Local Abbreviation Ent := (Entry K Kq C cap qs e s).
Local Abbreviation Src := (Source K Kq C cap).

Lemma source_corr x q a : Src x q a -> FwdCorr q a.
Proof. intros S. exact (proj2 (proj2 (proj2 (source_text K Kok Kq C cap OK QOK HR Hc _ _ _ S)))). Qed.
Lemma source_same x q a a' : Src x q a -> Src x q a' -> a = a'.
Proof.
  intros S S'. destruct (source_sent K Kok Kq C cap OK QOK HR Hc _ _ _ S) as (c & _ & H). destruct (source_sent K Kok Kq C cap OK QOK HR Hc _ _ _ S') as (c' & _ & H').
  exact (sent_same _ _ _ _ _ _ H H').
Qed.

(** ** The observation (IV521, IV522) *)
Record Shows (c j : nat) (e2 : @hop2 request) : Prop := mkShows {
  sh_client : exists o w, nth_error (cs e2) c = Some o /\ iw o = Some (client_w qs ++ w);
  sh_up : iw (up e2) = Some (firstn j (up_w K e s));
  sh_fq : fq e2 = firstn j (fwds c s) }.

(** Whatever the sides read, whatever was answered. *)
Theorem shows_any j (o1 o2 : @iobs request) rel : exists e2, Shows 0 j e2 /\ fr e2 = rel /\
  ir (up e2) = ir o2 /\ ip (up e2) = ip o2 /\ ig (up e2) = ig o2 /\ ic (up e2) = ic o2 /\
  exists o, cs e2 = [o] /\ ir o = ir o1 /\ ip o = ip o1 /\ ig o = ig o1 /\ ic o = ic o1.
Proof.
  exists (Hop2 [IObs (Some (client_w qs)) (ir o1) (ip o1) (ig o1) (ic o1)] (IObs (Some (firstn j (up_w K e s))) (ir o2) (ip o2) (ig o2) (ic o2)) (firstn j (fwds 0 s)) rel).
  split; [split; [do 2 eexists; split; [reflexivity|]; cbn [iw]; rewrite app_nil_r; reflexivity|reflexivity|reflexivity]|]. cbn. repeat (split; [reflexivity|]). eexists. repeat split.
Qed.

Section OBS.
Variables (c j : nat) (e2 : @hop2 request).
Hypotheses (Sh : Shows c j e2) (Lj : j <= all).

Lemma up_length : length (wof (up e2)) = j.
Proof. unfold wof. rewrite (sh_up _ _ _ Sh), length_firstn, (up_len K e s R). lia. Qed.
Lemma at_client n q : nth_error qs n = Some q -> cval e2 c n = Some q.
Proof.
  intros E. destruct (sh_client _ _ _ Sh) as (o & w & Eo & Ew). unfold cval, wof. rewrite Eo, Ew, nth_error_app1; [rewrite (client_nth _ _ _ E); reflexivity|].
  rewrite client_len. apply nth_error_Some. congruence.
Qed.
Lemma at_up k n x q a : k < j -> Ent k n x q a -> pval e2 k = Some a.
Proof.
  intros L [_ _ _ Ev _]. unfold pval, wof. rewrite (sh_up _ _ _ Sh), nth_error_firstn. apply Nat.ltb_lt in L. rewrite L, Ev. reflexivity.
Qed.
Lemma at_fq a n k : In ((a, n), k) (fq e2) <-> a = c /\ k < j /\ nth_error (x_who s) k = Some n.
Proof.
  rewrite (sh_fq _ _ _ Sh). unfold fwds. rewrite entries_firstn, entries_in, nth_error_firstn. destruct (Nat.ltb_spec k j) as [L|L]; [tauto|]. split; [intros (_ & E); discriminate|]. intros (_ & L' & _). destruct (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ L' L)).
Qed.
Lemma ent k : k < j -> exists n x q a, Ent k n x q a.
Proof. intros L. apply (entry K Kok Kq C kf OK QOK IO HR cap Hc qs B e us Pq Lq LB St G X W Fl s R). lia. Qed.

(** ** Any relation (IV528) *)
Theorem relation_iff T : ReqFwdC T e2 <-> forall k n x q a, k < j -> Ent k n x q a -> T q a.
Proof.
  split.
  - intros (V & _ & _) k n x q a L En. assert (I : In ((c, n), k) (fq e2)) by (apply at_fq; split; [reflexivity|]; split; [exact L|exact (en_who _ _ _ _ _ _ _ _ _ _ _ _ En)]).
    destruct (V _ _ _ I) as (v & v' & E1 & E2 & H). rewrite (at_client _ _ (en_req _ _ _ _ _ _ _ _ _ _ _ _ En)) in E1. rewrite (at_up _ _ _ _ _ L En) in E2. injection E1 as <-. injection E2 as <-. exact H.
  - intros H. split; [|split].
    + intros a n k I. apply at_fq in I as (-> & L & Ew). destruct (ent k L) as (n' & x & q & a & En). pose proof En as [_ Ew' Eq _ _]. rewrite Ew in Ew'. injection Ew' as <-.
      exists q, a. split; [exact (at_client _ _ Eq)|]. split; [exact (at_up _ _ _ _ _ L En)|exact (H _ _ _ _ _ L En)].
    + intros [a n] [a' n'] k I I'. apply at_fq in I as (-> & _ & E). apply at_fq in I' as (-> & _ & E'). congruence.
    + intros k L. rewrite up_length in L. destruct (ent k L) as (n & x & q & a & En). exists (c, n). apply at_fq. split; [reflexivity|]. split; [exact L|exact (en_who _ _ _ _ _ _ _ _ _ _ _ _ En)].
Qed.

(** ** The main result (IV523 to IV526) *)
Theorem req_fwdc : ReqFwdC FwdCorr e2.
Proof. apply relation_iff. intros k n x q a _ En. exact (source_corr _ _ _ (en_src _ _ _ _ _ _ _ _ _ _ _ _ En)). Qed.
Corollary fwdc_iff : FwdC FwdCorr e2 <-> RelayC e2.
Proof. rewrite fwdc_split. split; [tauto|]. intros H. split; [exact req_fwdc|exact H]. Qed.

(** ** Equality, and HF's rules (IV528) *)
Theorem equal_iff : ReqFwdC eq e2 <-> forall k n x q a, k < j -> Ent k n x q a -> q = a.
Proof. apply relation_iff. Qed.
Theorem equal_not k n x q a m v : k < j -> Ent k n x q a -> In (m, v) (req_fields q) -> kept (m, v) = true -> lower m <> m -> ~ ReqFwdC eq e2.
Proof. intros L En I Kp N H. exact (not_equal _ _ _ _ (source_corr _ _ _ (en_src _ _ _ _ _ _ _ _ _ _ _ _ En)) I Kp N (proj1 equal_iff H _ _ _ _ _ L En)). Qed.
Theorem rules_never lv px k n x q a : k < j -> Ent k n x q a -> seen_by px (req_fields q) = false -> ~ ReqFwdC (FwdReq lv px) e2.
Proof.
  intros L En N H. destruct (source_sent K Kok Kq C cap OK QOK HR Hc _ _ _ (en_src _ _ _ _ _ _ _ _ _ _ _ _ En)) as (r & _ & S).
  exact (never_forwarded _ _ _ _ px S lv N (proj1 (relation_iff _) H _ _ _ _ _ L En)).
Qed.
End OBS.

(** ** The two records are cut together *)
Theorem cut_together T c j j' o w (rest : list (@iobs request)) (u : @iobs request) rel : j <= all -> j' <= all -> (forall k n x q a, k < j -> Ent k n x q a -> T q a) ->
  nth_error rest c = Some o -> iw o = Some (client_w qs ++ w) -> iw u = Some (firstn j (up_w K e s)) ->
  (ReqFwdC T (Hop2 rest u (firstn j' (fwds c s)) rel) <-> j = j').
Proof.
  intros L L' H Eo Ew Eu. set (e2 := Hop2 rest u (firstn j' (fwds c s)) rel). split.
  - intros (V & _ & Cv). assert (Lu : length (wof (up e2)) = j) by (cbn [up e2]; unfold wof; rewrite Eu, length_firstn, (up_len K e s R); lia).
    assert (F : forall a k, In (a, k) (fq e2) -> k < j').
    { intros [a n] k I. cbn [fq e2] in I. unfold fwds in I. rewrite entries_firstn in I. apply entries_in in I as (_ & E). rewrite nth_error_firstn in E. destruct (Nat.ltb_spec k j'); [assumption|discriminate]. }
    destruct (Nat.lt_trichotomy j j') as [Q1|[Q1|Q1]]; [exfalso|exact Q1|exfalso].
    + destruct (up_cut K Kok Kq C kf OK QOK IO HR cap Hc qs B e us Pq Lq LB St G X W Fl s R c j' j L' Q1) as (n & _ & _ & _ & _ & I & _).
      destruct (V c n j I) as (_ & v' & _ & Ev & _). unfold pval in Ev. destruct (nth_error (wof (up e2)) j) eqn:E; [|discriminate]. assert (j < length (wof (up e2))) by (apply nth_error_Some; congruence). lia.
    + destruct (Cv j' ltac:(lia)) as (a & I). pose proof (F _ _ I). lia.
  - intros <-. apply (relation_iff c j e2); [|exact L|exact H]. split; [exists o, w; auto|exact Eu|reflexivity].
Qed.

(** ** What is left of [Known2] and [HCC2] (IV520)

    The client's writes end here with the requests that HAProxy read. *)
Record Rest (j : nat) (o : @iobs request) (e2 : @hop2 request) : Prop := mkRest {
  re_reads : Seq (map fst (ir o)) /\ Seq (map fst (ir (up e2)));
  re_answers : Seq (map fst (ig o)) /\ Seq (map snd (ic o)) /\ Seq (map fst (ig (up e2))) /\ Seq (map snd (ic (up e2)));
  re_client : (forall sp i, In (sp, Some i) (ig o) -> i < length qs) /\ (forall i sp, In (i, sp) (ic o) -> i < length qs);
  re_server : (forall sp k, In (sp, Some k) (ig (up e2)) -> k < j) /\ (forall k sp, In (k, sp) (ic (up e2)) -> k < j) }.
Theorem known_rest j o e2 : j <= all -> Shows 0 j e2 -> cs e2 = [o] -> iw o = Some (client_w qs) -> (Known2 e2 <-> Rest j o e2).
Proof.
  intros L Sh Eo Ew. pose proof (sh_up _ _ _ Sh) as Eu.
  assert (Lu : length (firstn j (up_w K e s)) = j) by (rewrite length_firstn, (up_len K e s R); lia).
  pose proof (up_seq K Kok Kq C kf OK QOK IO HR cap Hc qs B e us Pq Lq LB St G X W Fl s R j) as Su. pose proof (client_seq qs Pq) as Sc.
  unfold Known2. rewrite Eo. split.
  - intros (Kc & (w2 & E2 & (_ & U1 & U2 & U3) & Kn2)). destruct (Kc 0 o eq_refl) as (w & E & (_ & O1 & O2 & O3) & Kn). rewrite Ew in E. injection E as <-. rewrite Eu in E2. injection E2 as <-.
    unfold Known in Kn, Kn2. rewrite client_len in Kn. rewrite Lu in Kn2. split; auto.
  - intros [(O1 & U1) (O2 & O3 & U2 & U3) Kn Kn2]. split.
    + intros [|c] o' E; [|destruct c; discriminate E]. injection E as <-. exists (client_w qs). split; [exact Ew|]. split; [split; [|auto]|unfold Known; rewrite client_len; exact Kn].
      intros w E. rewrite Ew in E. injection E as <-. exact Sc.
    + eexists. split; [exact Eu|]. split; [split; [|auto]|unfold Known; rewrite Lu; exact Kn2]. intros w E. rewrite Eu in E. injection E as <-. exact Su.
Qed.
(** With that, SD-II's judgement of both hops is what each hop asks alone,
    and the relayed responses. *)
Theorem hcc2_rest ok1 ok2 j o e2 : j <= all -> Shows 0 j e2 -> cs e2 = [o] -> iw o = Some (client_w qs) -> Rest j o e2 ->
  (HCC2 ok1 ok2 FwdCorr e2 <-> HCCI ok1 o /\ HCCI ok2 (up e2) /\ RelayC e2).
Proof.
  intros L Sh Eo Ew Re. rewrite (hcc2_local ok1 ok2 FwdCorr e2 (proj2 (known_rest j o e2 L Sh Eo Ew) Re)), (fwdc_iff 0 j e2 Sh L), Eo.
  split; intros (H1 & H2 & H3); split; auto; [exact (H1 0 o eq_refl)|]. intros [|c] o' E; [injection E as <-; exact H1|destruct c; discriminate E].
Qed.
End DOMAIN.
