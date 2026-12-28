(** * IV864, IV867, IV872: where the requests of nginx lie, for any number
      of requests

    For a run of [NgxEarly.elog] on the front part of a stream of whole
    messages [os]:

    - [lives_le]: nginx has not finished more requests than there are
      messages;
    - [life_span]: the finished request number [n], from where its line was
      read to where its body ends, is the place of message number [n];
    - [reading_in]: what nginx has taken of the request it is reading begins
      where message number [length lives] begins, is not empty, and does not
      go past the end of this message;
    - [answered]: every response of nginx has the number of a finished
      request, or that of a request of which nginx has taken octets.

    - [number_method]: the object with the number of a response shows a
      method, and it is that of the message.

    The places are computed from the state of nginx alone ([life_at],
    [NgxPartial.ngx_ip]).  That they are the places of the messages is
    proved, not asked.  [HccEarlyRun] and [NgxPartial.ngx_ip_in] have this
    for one run and for the third request.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxOctets NgxPlace HccWhose HccEarlyRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The number of an event: a finished request, or the one at hand, that a
    handler has. *)
Definition Taken (j : jst) (k : nat) : Prop := k < length (j_lives j) \/ k = length (j_lives j) /\ exists o, j_cur j = Some o /\ o_left o = true /\ o_hand o = true.

Section OF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Klog := (klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Elog := (elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).

(** ** The numbers *)
Lemma now_taken j o : j_cur j = Some o -> o_hand o = true -> (o_left o = false -> j_lives j <> []) -> Taken j (now j).
Proof. intros E Oh H. unfold now, Taken. rewrite E. destruct (o_left o) eqn:L; [right; eauto|left]. specialize (H eq_refl). destruct (j_lives j); [congruence|cbn; lia]. Qed.
Theorem taken_number i E x : Elog i E -> In x E -> Taken (i_j i) (t_no x).
Proof.
  induction 1 as [|j j1 t w y E R IH S Ex|j w o1 E R IH O1 Ov Oh O2 X]; intros I; [destruct I| |].
  2:{ apply in_app_or in I as [I|[<-|[]]]; [exact (IH I)|]. exact (now_taken j o1 O1 Oh (left_lives _ _ _ _ _ _ _ _ _ _ _ _ _ _ R O1)). }
  assert (Mv : forall k, Taken j k -> Taken j1 k).
  { intros k [Lk|(-> & o & Eo & Lo & Ho)].
    - left. destruct S as [ja jb [jc jd S|]|]; [destruct S| |]; cbn [j_lives] in *; rewrite ?length_app; cbn; lia.
    - destruct S as [ja jb [jc jd S|]|]; [destruct S| |]; cbn [j_cur j_lives] in *; try discriminate Eo; try (injection Eo as <-; cbn [o_left o_hand] in *; try discriminate Lo; try discriminate Ho); try (right; split; [reflexivity|eexists; split; [first [exact Eo|reflexivity]|split; first [assumption|reflexivity]]]); left; cbn [j_lives]; rewrite length_app; cbn; lia. }
  cbn [i_j] in *. apply in_app_or in I as [I|I]; [exact (Mv _ (IH I))|]. unfold head_of in I. destruct (j_cur j) as [o|] eqn:Eo; [|destruct I]. destruct (j_cur j1) as [o'|] eqn:Eo'; [|destruct I]. destruct (negb (o_sent o) && o_sent o') eqn:Hs; [|destruct I]. destruct I as [<-|[]]. cbn [t_no]. apply Mv.
  refine (now_taken j o Eo _ (left_lives _ _ _ _ _ _ _ _ _ _ _ _ _ _ R Eo)). apply andb_true_iff in Hs as (H1 & H2). apply negb_true_iff in H1.
  destruct S as [ja jb [jc jd S|]|]; [destruct S| |]; cbn [j_cur] in *; try discriminate Eo'; try discriminate Eo; try (rewrite Eo in Eo'; injection Eo' as <-; congruence); injection Eo as <-; injection Eo' as <-; cbn [o_sent o_hand] in *; congruence.
Qed.

(** ** The places *)
Variables (os : list bytes) (qs : list request).
Hypotheses (Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs) (Sh : NgxHF.Short (concat os)).
Local Abbreviation At := (begins_at on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh).
Lemma xlen_skip (ts : list bytes) n : length (concat ts) = xlen n ts + length (concat (skipn n ts)).
Proof. unfold xlen. rewrite xs_concat, <- (firstn_skipn n ts) at 1. rewrite concat_app, length_app. reflexivity. Qed.
Lemma len_enc (b : bytes) : length (enc b) = length b. Proof. unfold ReqLineStep.zs. apply length_map. Qed.
(** The start of a request object, in the numbers of the connection. *)
Lemma start_at i E z n K R0 q tb D : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> K0 ++ j_got (i_j i) = tb ++ D -> enc (concat (skipn n os)) = R0 ++ D ++ z ->
  (base K0 tb (start_in K R0 q) + PL.blen K)%Z = Z.of_nat (xlen n os).
Proof.
  intros _ Ew Ed Er. unfold base. cbn [start_in c_ph got CL.c_w]. unfold PL.blen. pose proof (xlen_skip os n) as X. apply (f_equal (@length _)) in Ew, Ed, Er. rewrite len_enc in Ew, Er. rewrite ?length_app in *. lia.
Qed.
Lemma none_here K R0 q s d z : [] = R0 ++ d ++ z -> Q.Fresh q -> Star (start_in K R0 q) s -> got (c_ph s) = (K ++ R0) ++ d -> ~ accepted s.
Proof.
  intros N Fq St G (W & pos & out & Ac). symmetry in N. apply app_eq_nil in N as (-> & N). apply app_eq_nil in N as (-> & _). rewrite !app_nil_r in G.
  destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & Rl). pose proof (srel_got _ _ _ Rl) as Gt. rewrite G in Gt. rewrite <- (app_nil_r K) in Gt at 1. apply app_inv_head in Gt.
  pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Ac in Pr. destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr. cbn [got] in Gt. subst W'.
  assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR [] t) by (exists [], q; split; [exact Fq|]; split; [exact St'|]; exists []; rewrite Et; reflexivity).
  destruct (accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn Et) as (hd & bd & lat & z' & EW & _ & _ & Pp & Lp & _). symmetry in EW. rewrite app_assoc in EW. apply app_eq_nil in EW as (EW & _). rewrite EW in Lp. cbn in Lp. lia.
Qed.
Theorem lives_le i E z : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> length (j_lives (i_j i)) <= length os.
Proof.
  intros R Ew. assert (X : forall n, n < length (j_lives (i_j i)) -> n < length os).
  { induction n as [|n IH]; intros L.
    1: destruct os as [|o0 os'] eqn:Eos; [|cbn; lia]. 2: specialize (IH ltac:(lia)); destruct (Nat.eq_dec (S n) (length os)) as [Q|]; [|lia].
    all: exfalso; destruct (nth_some _ _ L) as (l & El); pose proof (begun_life _ _ _ El) as Bn.
    1: rewrite <- Eos in *; pose proof (At i E z R Ew 0 _ _ ltac:(lia) Bn) as X. 2: pose proof (At i E z R Ew (S n) _ _ ltac:(lia) Bn) as X.
    all: destruct X as (K & R0 & q & D & Eb & Fq & Ed & Er); destruct (life_facts V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E _ l R El) as (St & Ac & d & d2 & G & Te & Eg).
    all: rewrite skipn_all2 in Er by (rewrite ?Eos; cbn; lia); cbn [concat] in Er; change (enc []) with (@nil Z) in Er; rewrite Eb in St, G; cbn [start_in c_ph got CL.c_w] in G.
    all: assert (ED : D = d ++ d2) by (apply (app_inv_head (l_tb l)); rewrite <- Ed, Eg, Te, <- app_assoc; reflexivity); rewrite ED, <- app_assoc in Er; exact (none_here _ _ _ _ _ _ Er Fq St G Ac). }
  destruct (length (j_lives (i_j i))) as [|n]; [lia|]. specialize (X n ltac:(lia)). lia.
Qed.
Theorem life_span i E z n l : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> nth_error (j_lives (i_j i)) n = Some l -> life_at K0 l = place os n.
Proof.
  intros R Ew El. pose proof (lives_le i E z R Ew) as Le. pose proof (nth_lt _ _ _ El) as Ln. destruct (nth_some os n ltac:(lia)) as (u & Eu). destruct (os_at os qs Os n u Eu) as (a & c & _ & U).
  destruct (At i E z R Ew n _ _ ltac:(lia) (begun_life _ _ _ El)) as (K & R0 & q & D & Eb & Fq & Ed & Er). pose proof (start_at i E z n K R0 q _ D R Ew Ed Er) as Sa.
  destruct (life_facts V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E n l R El) as (St & (W & pos & out & Ac) & d & d2 & G & Te & Eg). pose proof (short_from os Sh n) as Su. rewrite (from_cons os n u Eu) in Er, Su.
  rewrite Eb in St, G. cbn [start_in c_ph got CL.c_w] in G. assert (ED : D = d ++ d2) by (apply (app_inv_head (l_tb l)); rewrite <- Ed, Eg, Te, <- app_assoc; reflexivity).
  destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & Rl). pose proof (srel_got _ _ _ Rl) as Gt. rewrite G, <- app_assoc in Gt. apply app_inv_head in Gt.
  assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR (enc (u ++ concat (skipn (S n) os))) t) by (exists R0, q; split; [exact Fq|]; split; [exact St'|]; exists (d2 ++ z); rewrite Er, <- Gt, ED, <- !app_assoc; reflexivity).
  pose proof (sr_ph _ _ _ Rl) as Pr. pose proof (srel_scan _ _ _ Rl) as Sc. unfold scan in Sc at 1. rewrite Ac in Pr, Sc. destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr.
  unfold scan in Sc. rewrite Et in Sc. cbn [option_map] in Sc. injection Sc as Sc. destruct (whole_in on V Call Disp PCall KR CS u a c _ t W' pos' out' U Su Rn Et) as (Lu & _).
  unfold life_at, place. rewrite Eb, start_scan. f_equal; [rewrite Sa; apply Nat2Z.id|]. unfold stands. rewrite Ac, Sc, Z.add_assoc, Sa. unfold xlen. rewrite (firstn_at _ _ _ Eu), xs_app, length_app. cbn [xs flat_map]. rewrite app_nil_r. lia.
Qed.

(** ** The request at hand *)
Lemma at_hand i E z o : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> j_cur (i_j i) = Some o -> o_left o = true -> Going (i_j i) ->
  exists K R0 q d t a, o_beg o = start_in K R0 q /\ Q.Fresh q /\ got (c_ph (o_req o)) = K ++ R0 ++ d /\ enc (concat (skipn (length (j_lives (i_j i))) os)) = (R0 ++ d) ++ z /\
    Star (start R0 q) t /\ srel K (o_req o) t /\ scan t = Some a /\ taken o = Z.to_nat a /\ given o = length (R0 ++ d) /\ length (j_got (i_j i)) = xlen (length (j_lives (i_j i))) os + given o.
Proof.
  intros R Ew Eo Lo Go. pose proof (lives_le i E z R Ew) as Le. assert (Bn : begun (i_j i) (length (j_lives (i_j i))) (o_beg o) (o_tb o)) by (right; split; [reflexivity|]; exists o; auto).
  destruct (At i E z R Ew _ _ _ Le Bn) as (K & R0 & q & D & Eb & Fq & Ed & Er). destruct (Go o Eo Lo) as (Sn & _).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo in Iv.
  pose proof (ob_run _ _ _ _ _ _ _ _ _ _ _ _ Iv) as St. destruct (ob_read _ _ _ _ _ _ _ _ _ _ _ _ Iv) as (d & G & Rd). rewrite (sm_got _ _ Sm), Ed in Rd. apply app_inv_head in Rd. subst d. rewrite Eb in St, G. cbn [start_in c_ph got CL.c_w] in G. rewrite <- app_assoc in G.
  destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & Rl). pose proof (srel_scan _ _ _ Rl) as Sc. destruct (scan t) as [a|] eqn:Ea; [|rewrite Sc in Sn; destruct (Sn eq_refl)]. cbn [option_map] in Sc.
  assert (Gn : given o = length (R0 ++ D)) by (unfold given; rewrite Eb, start_scan, G, length_app; unfold PL.blen; lia).
  exists K, R0, q, D, t, a. split; [exact Eb|]. split; [exact Fq|]. split; [exact G|]. split; [rewrite Er; apply app_assoc|]. split; [exact St'|]. split; [exact Rl|]. split; [exact Ea|].
  split; [unfold taken; rewrite Eb, start_scan, Sc; f_equal; lia|]. split; [exact Gn|]. rewrite Gn. pose proof (xlen_skip os (length (j_lives (i_j i)))) as X. apply (f_equal (@length _)) in Ew, Er. rewrite len_enc in Ew, Er. rewrite !length_app in *. lia.
Qed.
Theorem reading_in i E z sp : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> Going (i_j i) -> ngx_ip (i_j i) = Some sp ->
  let n := length (j_lives (i_j i)) in n < length os /\ fst sp = fst (place os n) /\ fst sp < snd sp /\ snd sp <= snd (place os n) /\ snd sp <= length (j_got (i_j i)).
Proof.
  intros R Ew Go Ei n. unfold ngx_ip in Ei. destruct (j_cur (i_j i)) as [o|] eqn:Eo; [|discriminate Ei]. destruct (o_left o) eqn:Lo; [|discriminate Ei]. destruct (Nat.eqb_spec (taken o) 0) as [|T0]; [discriminate Ei|].
  destruct (at_hand i E z o R Ew Eo Lo Go) as (K & R0 & q & d & t & a & Eb & Fq & G & Er & St & Rl & Ea & Tk & Gn & Lj). fold n in Er, Lj. pose proof (lives_le i E z R Ew) as Le. fold n in Le. destruct (Go o Eo Lo) as (_ & Ct).
  pose proof (srel_got _ _ _ Rl) as Gt. rewrite G in Gt. apply app_inv_head in Gt.
  assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR (enc (concat (skipn n os))) t) by (exists R0, q; split; [exact Fq|]; split; [exact St|]; exists z; rewrite <- Gt; exact Er).
  assert (Ct' : Counted t). { pose proof (counted_srel _ _ _ Rl Ct) as X. unfold Counted in *. destruct (c_ph t); exact X. }
  destruct (Nat.eq_dec n (length os)) as [Q|Q].
  - exfalso. rewrite Q, skipn_all in Er. cbn [concat] in Er. change (enc []) with (@nil Z) in Er. symmetry in Er. apply app_eq_nil in Er as (E0 & _). rewrite E0 in Gt.
    pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ St (at_start _ _ _ _ _ _ R0 q Fq)) as I0. destruct (is_end (c_ph t)) eqn:En.
    + unfold scan in Ea. destruct (c_ph t) as [| | | | | | |[| | | | | | |W pos out|]] eqn:Et; try discriminate Ea; try discriminate En. injection Ea as ->. cbn [got] in Gt.
      destruct (accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn Et) as (hd & bd & lat & z' & EW & _ & _ & Pp & Lp & _). rewrite <- Gt in EW. symmetry in EW. rewrite app_assoc in EW. apply app_eq_nil in EW as (EW & _). rewrite EW in Lp. cbn in Lp. lia.
    + pose proof (scan_in Q.conf_default V Call Disp PCall KR t a I0 En Ea) as B. rewrite <- Gt in B. cbn in B. lia.
  - assert (Ln : n < length os) by lia. split; [exact Ln|]. destruct (nth_some os n Ln) as (u & Eu). destruct (os_at os qs Os n u Eu) as (a3 & c3 & _ & U3). pose proof (short_from os Sh n) as Sn. rewrite (from_cons os n u Eu) in Rn, Sn.
    destruct (partial_in on V Call Disp PCall KR CS u a3 c3 _ t a U3 Sn Rn Ct' Ea) as (A1 & A2 & _). rewrite <- Gt in A2. unfold PL.blen in A2. rewrite <- Gn in A2.
    injection Ei as <-. unfold place. cbn [fst snd]. assert (Xs : xlen (S n) os = xlen n os + length u) by (unfold xlen; rewrite (firstn_at _ _ _ Eu), xs_app, length_app; cbn [xs flat_map]; rewrite app_nil_r; reflexivity). rewrite Xs, Tk in *. lia.
Qed.
Theorem begun_read i E z o : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> Going (i_j i) -> j_cur (i_j i) = Some o -> o_left o = true -> o_hand o = true -> ngx_ip (i_j i) <> None.
Proof.
  intros R Ew Go Eo Lo Ho. destruct (at_hand i E z o R Ew Eo Lo Go) as (K & R0 & q & d & t & a & Eb & Fq & G & Er & St & Rl & Ea & Tk & _).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo in Iv.
  destruct (ob_hand _ _ _ _ _ _ _ _ _ _ _ _ Iv Ho) as (s0 & _ & _ & _ & _ & Ib & _).
  pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ St (at_start _ _ _ _ _ _ R0 q Fq)) as I0.
  assert (T : In CaPrh (c_tr t)).
  { assert (Tb : forall ls (tr : list call), tr = before ls ++ [CaPrh; CaClose] -> In CaPrh tr) by (intros ls tr ->; apply in_or_app; right; left; reflexivity).
    assert (Rt : CallerRun Q.conf_default V Call Disp PCall KR (got (c_ph t)) t) by (exists R0, q; split; [exact Fq|]; split; [exact St|]; exists []; symmetry; apply app_nil_r).
    pose proof (proj2 (caller_order _ _ _ _ _ _ _ t Rt)) as Od. destruct Rl as [P _ _ _]. destruct Ib as (_ & Ib). unfold scan in Ea. destruct t as [p q1 ls tr]. unfold IVNgxCallerRun.At in I0. cbn [c_ph c_rq c_ls c_tr] in *.
    destruct (c_ph (o_req o)) as [| | | | | | |e], p as [| | | | | | |e']; cbn [prel] in P; try contradiction.
    - destruct I0 as (h & kh & _ & _ & _ & _ & Et). exact (Tb _ _ Et).
    - destruct I0 as (h & kh & _ & _ & _ & Et). exact (Tb _ _ Et).
    - destruct e'; try discriminate Ea. exact (Tb _ _ Od). }
  assert (A0 : (0 < a)%Z) by (refine (head_pos _ _ _ _ _ _ _ _ St (at_start _ _ _ _ _ _ R0 q Fq) _ T a Ea); intros []).
  unfold ngx_ip. rewrite Eo, Lo, Tk. destruct (Nat.eqb_spec (Z.to_nat a) 0); [lia|discriminate].
Qed.

(** ** The method of the request at hand

    It is there as soon as a handler has the request. *)
Lemma method_there i E z o : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> Going (i_j i) -> j_cur (i_j i) = Some o -> o_left o = true -> o_hand o = true -> length (j_lives (i_j i)) < length os -> exists m, Meth (o_req o) m.
Proof.
  intros R Ew Go Eo Lo Ho Ln. set (n := length (j_lives (i_j i))) in *. destruct (nth_some os n Ln) as (u & Eu). destruct (os_at os qs Os n u Eu) as (a & c & _ & U). pose proof (short_from os Sh n) as Su. rewrite (from_cons os n u Eu) in Su.
  destruct (at_hand i E z o R Ew Eo Lo Go) as (K & R0 & q & d & t & a0 & Eb & Fq & G & Er & _). fold n in Er. rewrite (from_cons os n u Eu) in Er. destruct (Go o Eo Lo) as (Sn & Ct).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo in Iv. pose proof (ob_run _ _ _ _ _ _ _ _ _ _ _ _ Iv) as St. rewrite Eb in St.
  assert (Et : K ++ enc (u ++ concat (skipn (S n) os)) = got (c_ph (o_req o)) ++ z) by (rewrite Er, G, <- !app_assoc; reflexivity).
  pose proof (reader_in V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E o (late_runs _ _ _ _ _ _ _ _ _ _ _ _ _ R) Eo Lo) as Li.
  destruct (ob_hand _ _ _ _ _ _ _ _ _ _ _ _ Iv Ho) as (_ & _ & _ & _ & _ & (_ & Ib) & _). unfold Counted, scan in Ct, Sn. destruct (o_req o) as [ph rq lh tr]. cbn [c_ph] in *. destruct ph as [| | | | |c0| |e]; try contradiction.
  - destruct Li as (Li & R1). cbn [got] in Et. set (m := Z.to_nat (BSC.l_d c0 + BSC.l_p c0 + BSC.l_rest c0 - PL.blen (BSC.l_w c0 ++ z))).
    assert (Lz : (PL.blen (BSC.l_w c0 ++ z) = PL.blen K + Z.of_nat (length (u ++ concat (skipn (S n) os))))%Z) by (rewrite <- Et, blen_app; unfold PL.blen at 2, ReqLineStep.zs; rewrite length_map; reflexivity).
    destruct (body_out V Call Disp PCall KR c0 rq lh tr (z ++ enc (repeat x00 m)) Li R1) as (o1 & Sx).
    { rewrite app_assoc, blen_app. unfold PL.blen at 2. unfold ReqLineStep.zs. rewrite length_map, repeat_length. lia. }
    destruct (accepted_request on V Call Disp PCall KR CS K R0 q _ u a c (concat (skipn (S n) os) ++ repeat x00 m) [] U ltac:(
      pose proof (blen_pos K); unfold NgxHF.Short in *; rewrite app_assoc, length_app, repeat_length; subst m; set (T := (SpecChunked.MAXOFF - 9)%Z) in *; clearbody T; lia) Fq (cstar_trans _ _ _ _ _ _ _ _ _ St Sx) ltac:(do 3 eexists; reflexivity)) as (d1 & H & _).
    + cbn [c_ph got]. rewrite app_nil_r, (app_assoc _ z), <- Et. unfold ReqLineStep.zs. rewrite !map_app, <- !app_assoc. reflexivity.
    + exists (req_method d1). refine (meth_same _ _ _ _ (held_meth _ _ H)). reflexivity.
  - destruct e as [| | | | | | |W pos out|]; try congruence. destruct (accepted_request on V Call Disp PCall KR CS K R0 q _ u a c _ z U Su Fq St ltac:(do 3 eexists; reflexivity) Et) as (d1 & H & _). exists (req_method d1). exact (held_meth _ _ H).
Qed.

(** ** The same, with responses ahead of a body *)
Lemma ip_same j j' : j_got j' = j_got j -> match j_cur j with None => j_cur j' = None | Some o => exists o', j_cur j' = Some o' /\ o_req o' = o_req o /\ o_left o' = o_left o /\ o_hand o' = o_hand o /\ o_beg o' = o_beg o /\ o_tb o' = o_tb o /\ o_at o' = o_at o end ->
  ngx_ip j' = ngx_ip j /\ (Going j -> Going j').
Proof.
  intros G C. unfold ngx_ip, Going. destruct (j_cur j) as [o|]; [|rewrite C; split; [reflexivity|intros _ o' Q; discriminate Q]]. destruct C as (o' & -> & A1 & A2 & A3 & A4 & _). unfold taken, given. rewrite A1, A2, A4, G. split; [reflexivity|].
  intros H o1 Q. injection Q as <-. rewrite A1, A2. exact (H o eq_refl).
Qed.
Section EARLY.
Variables (i : ist) (E : list tev) (z : list Z).
Hypotheses (R : Elog i E) (Ew : enc (concat os) = j_got (i_j i) ++ z).
Theorem lives_few : length (j_lives (i_j i)) <= length os.
Proof. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & _). rewrite <- Gt in Ew. rewrite <- Ls. exact (lives_le i' E' z L Ew). Qed.
Theorem life_place n l : nth_error (j_lives (i_j i)) n = Some l -> life_at K0 l = place os n.
Proof. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & _). rewrite <- Gt in Ew. rewrite <- Ls. exact (life_span i' E' z n l L Ew). Qed.
(** All of it has been received. *)
Theorem life_got n l : nth_error (j_lives (i_j i)) n = Some l -> snd (place os n) <= length (j_got (i_j i)).
Proof.
  intros El. rewrite <- (life_place n l El). destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & _). rewrite <- Ls in El. rewrite <- Gt.
  destruct (life_facts V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' n l L El) as (_ & (W & pos & out & Ac) & d & d2 & G & Te & Eg).
  assert (Lp : (pos <= PL.blen W)%Z).
  { destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' L) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (Ch & _).
    destruct (nth_some os n ltac:(pose proof (nth_lt _ _ _ El); pose proof lives_few; rewrite Ls in *; lia)) as (u & Eu). destruct (os_at os qs Os n u Eu) as (a & c & _ & U). pose proof (short_from os Sh n) as Su.
    pose proof Ew as Ew'. rewrite <- Gt in Ew'. destruct (At i' E' z L Ew' n _ _ ltac:(pose proof (nth_lt _ _ _ Eu); lia) (begun_life _ _ _ El)) as (K & R0 & q & D & Eb & Fq & Ed & Er). rewrite (from_cons os n u Eu) in Er, Su.
    destruct (life_facts V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' n l L El) as (St & _). rewrite Eb in St, G. cbn [start_in c_ph got CL.c_w] in G. assert (ED : D = d ++ d2) by (apply (app_inv_head (l_tb l)); rewrite <- Ed, Eg, Te, <- app_assoc; reflexivity).
    destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & Rl). pose proof (srel_got _ _ _ Rl) as Gt1. rewrite G, <- app_assoc in Gt1. apply app_inv_head in Gt1.
    assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR (enc (u ++ concat (skipn (S n) os))) t) by (exists R0, q; split; [exact Fq|]; split; [exact St'|]; exists (d2 ++ z); rewrite Er, <- Gt1, ED, <- !app_assoc; reflexivity).
    pose proof (sr_ph _ _ _ Rl) as Pr. pose proof (srel_scan _ _ _ Rl) as Sc. unfold scan in Sc at 1. rewrite Ac in Pr, Sc, G. destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr.
    unfold scan in Sc. rewrite Et in Sc. cbn [option_map] in Sc. injection Sc as Sc. destruct (whole_in on V Call Disp PCall KR CS u a c _ t W' pos' out' U Su Rn Et) as (_ & Lp). cbn [got] in *. rewrite Sc, G, <- app_assoc, blen_app, Gt1. lia. }
  unfold life_at, base, stands. cbn [snd]. rewrite Ac. apply (f_equal (@length _)) in G, Te, Eg. rewrite Ac in G. cbn [got] in G. rewrite !length_app in *. unfold PL.blen in Lp. lia.
Qed.
Hypothesis Go : Going (i_j i).
Theorem ip_place sp : ngx_ip (i_j i) = Some sp -> let n := length (j_lives (i_j i)) in n < length os /\ fst sp = fst (place os n) /\ fst sp < snd sp /\ snd sp <= snd (place os n) /\ snd sp <= length (j_got (i_j i)).
Proof.
  destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & Cu). destruct (ip_same _ _ Gt Cu) as (Ip & Gi). rewrite <- Gt in Ew. rewrite <- Ls, <- Ip, <- Gt. exact (reading_in i' E' z sp L Ew (Gi Go)).
Qed.
Theorem answered x : In x E -> t_no x < length (j_lives (i_j i)) \/ t_no x = length (j_lives (i_j i)) /\ ngx_ip (i_j i) <> None.
Proof.
  intros I. destruct (taken_number i E x R I) as [L|(N & o & Eo & Lo & Ho)]; [left; exact L|right; split; [exact N|]].
  destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & Cu). destruct (ip_same _ _ Gt Cu) as (Ip & Gi). rewrite <- Gt in Ew. rewrite Eo in Cu. destruct Cu as (o' & Eo' & _ & A2 & A3 & _). rewrite <- Ip.
  exact (begun_read i' E' z o' L Ew (Gi Go) Eo' ltac:(congruence) ltac:(congruence)).
Qed.
(** Request number [n] as nginx holds it is the one of message [n]. *)
Theorem life_holds n l a : nth_error (j_lives (i_j i)) n = Some l -> nth_error qs n = Some a -> exists d, Held (l_end l) d /\ NgxHF.Corresponds a d.
Proof. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & _). rewrite <- Gt in Ew. rewrite <- Ls. exact (life_request on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh i' E' z n l a L Ew). Qed.
(** The method of the object that an event is numbered with: it is there,
    and it is the one of the message. *)
Theorem number_method k a : Taken (i_j i) k -> nth_error qs k = Some a ->
  (exists m, (exists l, nth_error (j_lives (i_j i)) k = Some l /\ Meth (l_end l) m) \/ k = length (j_lives (i_j i)) /\ exists o, j_cur (i_j i) = Some o /\ o_left o = true /\ Meth (o_req o) m) /\
  forall m, (exists l, nth_error (j_lives (i_j i)) k = Some l /\ Meth (l_end l) m) \/ (k = length (j_lives (i_j i)) /\ exists o, j_cur (i_j i) = Some o /\ o_left o = true /\ Meth (o_req o) m) -> m = req_method a.
Proof.
  intros T Ea. pose proof (nth_lt _ _ _ Ea) as La. rewrite <- (Forall2_length Os) in La.
  destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & Cu). destruct (ip_same _ _ Gt Cu) as (_ & Gi). pose proof Ew as Ew'. rewrite <- Gt in Ew'.
  destruct (method_is on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh i' E' z L Ew') as (M1 & M2). rewrite Ls in M1, M2. split.
  - destruct T as [Lk|(-> & o & Eo & Lo & Ho)].
    + destruct (nth_some _ _ Lk) as (l & El). destruct (life_holds k l a El Ea) as (d & H & _). exists (req_method d). left. exists l. split; [exact El|exact (held_meth _ _ H)].
    + rewrite Eo in Cu. destruct Cu as (o' & Eo' & A1 & A2 & A3 & _). destruct (method_there i' E' z o' L Ew' (Gi Go) Eo' ltac:(congruence) ltac:(congruence) ltac:(rewrite Ls; exact La)) as (m & M). exists m. right. split; [reflexivity|]. exists o. rewrite <- A1. auto.
  - intros m [(l & El & M)|(-> & o & Eo & Lo & M)]; [exact (M1 _ _ _ _ El Ea M)|]. destruct T as [Lk|(_ & o1 & Eo1 & _ & Ho)]; [lia|]. rewrite Eo in Eo1. injection Eo1 as <-. rewrite Eo in Cu. destruct Cu as (o' & Eo' & A1 & A2 & A3 & _). destruct (Go o Eo Lo) as (Sn & Ct).
    apply (M2 o' m a Eo'); rewrite ?A1; congruence || assumption.
Qed.
End EARLY.
End OF.
