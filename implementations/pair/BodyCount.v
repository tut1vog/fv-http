(** * IV1241 to IV1243 (file BodyCount): how far a body goes, with no bound
      on the count

    [NgxPartial], [NgxSpans] and [NgxReadsAs] say where the request that
    nginx is reading lies, and which it is.  When its body is still arriving
    they ask that the end of the body, by nginx's own count, is within 63
    bits ([NgxPartial.Counted]).  This was a premise of every step of the
    chain (IV-O600).  It is not needed:

    - [length_ends] (IV1241): the body that nginx reads by its length ends
      where the text of the client's request ends.  The proof fills the body
      up, by as many octets as nginx still wants, to a request that is
      complete, and there [WireLen.request_len] asks for no bound;
    - [ip_place] (IV1242), [hand_klog] (IV1243): the theorems of the same
      names, for any count.  [Goes] is what is left of the premise: nginx
      did not refuse the request, and does not read it as chunked.

    The proofs of the last part are those of the three files, with
    [length_ends] for the premise.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From NginxFV Require SpecBodyEnd SpecJoin SpecRequestInit SpecChunked SpecTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxOctets NgxPlace HccWhose HccEarlyRun.
From IVLife Require NgxSpans.
From IVPair Require WireLen.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** A request that is complete *)
Local Open Scope Z_scope.
Theorem first_len on V Call Disp PCall KR u q cl later s W pos out :
  Calls on V Call Disp PCall ST.TargetP KR -> ReqOctets strict u q cl -> let ws := u :: later in Q.rq_ch (c_rq s) <> 1%Z ->
  CallerRun Q.conf_default V Call Disp PCall KR (enc (xs ws)) s -> c_ph s = PEnd (EAcc W pos out) ->
  Z.to_nat pos = length u /\ exists r, Agrees (enc (xs ws)) s (RsAcc r out (enc (xs later))) /\ NgxHF.Corresponds q (NgxHF.ngx_reads r out).
Proof.
  intros CS U ws Sh Rn E. assert (Ex : xs ws = u ++ xs later) by reflexivity.
  assert (B : Forall ST.isb (enc (xs ws))).
  { apply Forall_forall. intros z I. apply in_map_iff in I as (b & <- & _). destruct b; vm_compute; split; congruence. }
  destruct (caller_refines Q.conf_default V Call Disp PCall ST.TargetP KR _ s Rn ltac:(unfold Done; rewrite E; exact Logic.I) B (cs_target _ _ _ _ _ _ _ CS)) as (r & Wr & A).
  { intros H. exists (ST.target_history (enc (xs ws))). exact (ST.target_total _ B H). }
  unfold Agrees in A. rewrite E in A. destruct A as (l & Sl & ->). match goal with X : WRun _ _ _ _ _ _ _ _ _ (RsAcc ?r1 _ _) |- _ => set (r0 := r1) in * end.
  pose proof (proj2 U (xs later)) as Rd. cbv beta in Rd. rewrite <- Ex in Rd.
  destruct (WireLen.request_len on Q.any_srv V Call Disp PCall ST.TargetP KR CS _ _ r0 _ _ _ _ _ NgxHF.strict_reader Sh Rd Wr) as (Co & Er).
  destruct (NgxLife.accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn E) as (hd & bd & lat & z & EW & Ew & _ & Pp & Lp & _).
  assert (Pw : 0 <= pos <= PL.blen W) by (rewrite EW, app_assoc, blen_app, Lp; pose proof (blen_pos lat); lia).
  assert (Lpos : Z.to_nat pos = length u).
  { apply (f_equal (@length _)) in Er. rewrite length_skipn, Ex in Er. unfold ReqLineStep.zs in Er. rewrite !length_map, length_app in Er.
    apply (f_equal (@length _)) in Ew. unfold ReqLineStep.zs in Ew. rewrite length_map, Ex, !length_app in Ew. unfold PL.blen in Pw. lia. }
  assert (Ez : xs ws = dec W ++ dec z).
  { rewrite <- (NgxHF.D.bs_zs (xs ws)), Ew. unfold NgxHF.D.bs. apply map_app. }
  split; [exact Lpos|]. exists r0. split; [|exact Co]. unfold Agrees. rewrite E. exists l. split; [exact Sl|rewrite <- Er; reflexivity].
Qed.
Local Close Scope Z_scope.

Section OF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Local Abbreviation Run := (CallerRun Q.conf_default V Call Disp PCall KR).
Local Open Scope Z_scope.
Lemma whole_len u q cl y s W pos out : ReqOctets strict u q cl -> Q.rq_ch (c_rq s) <> 1%Z -> Run (enc (u ++ y)) s -> c_ph s = PEnd (EAcc W pos out) -> Z.of_nat (length u) = pos /\ pos <= PL.blen W.
Proof.
  intros U Sh Rn E. assert (Ex : u ++ y = xs [u; y]) by (cbn; rewrite app_nil_r; reflexivity). rewrite Ex in Rn.
  destruct (first_len on V Call Disp PCall KR u q cl [y] s W pos out CS U Sh Rn E) as (L & _).
  destruct (accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn E) as (hd & bd & lat & z & EW & _ & _ & Pp & Lp & _).
  split; [lia|]. rewrite EW, app_assoc, blen_app, Lp. pose proof (blen_pos lat). lia.
Qed.
Local Close Scope Z_scope.
Lemma accepted_len K R0 q s u a c y z : ReqOctets strict u a c -> Q.rq_ch (c_rq s) <> 1%Z -> Q.Fresh q -> Star (start_in K R0 q) s -> accepted s -> K ++ enc (u ++ y) = got (c_ph s) ++ z -> exists d, Held s d /\ NgxHF.Corresponds a d.
Proof.
  intros U Su Fq St (W & pos & out & Ac) Ew. destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & Rl). pose proof (srel_got _ _ _ Rl) as Gt. rewrite Gt, <- app_assoc in Ew. apply app_inv_head in Ew.
  assert (Ex : u ++ y = xs [u; y]) by (cbn; rewrite app_nil_r; reflexivity). rewrite Ex in Ew.
  assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR (enc (xs [u; y])) t) by (exists R0, q; split; [exact Fq|]; split; [exact St'|]; exists z; exact Ew).
  pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Ac in Pr. destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr.
  destruct (first_len on V Call Disp PCall KR u a c [y] t W' pos' out' CS U ltac:(destruct (sr_rq _ _ _ Rl) as (_ & _ & _ & _ & _ & Qc & _); rewrite Qc; exact Su) Rn Et) as (_ & r & Ag & Co).
  pose proof (shows_same K _ _ _ _ _ _ _ s t _ Rn Rl ltac:(apply Forall_forall; intros v I; apply in_map_iff in I as (b & <- & _); destruct b; vm_compute; split; congruence) Ag) as Ag'.
  exists (NgxHF.ngx_reads r out'). split; [do 4 eexists; split; [exact Ag'|reflexivity]|exact Co].
Qed.
(** ** A body that is arriving *)
Lemma at_len K R0 q s : Q.Fresh q -> Star (start_in K R0 q) s -> match c_ph s with PLen _ => Q.rq_ch (c_rq s) <> 1%Z | _ => True end.
Proof.
  intros Fq St. destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & [Pr Rq _ _]). pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ St' (at_start _ _ _ _ _ _ R0 q Fq)) as I0.
  destruct (c_ph s); try exact Logic.I. unfold IVNgxCallerRun.At in I0. destruct (c_ph t); cbn [prel] in Pr; try contradiction. destruct I0 as (h & kh & _ & N & _). destruct Rq as (_ & _ & _ & _ & _ & <- & _). exact N.
Qed.
(** IV1241 *)
Theorem length_ends u q cl y s c : ReqOctets strict u q cl -> Run (enc (u ++ y)) s -> c_ph s = PLen c -> (BSC.l_d c + BSC.l_p c + BSC.l_rest c = Z.of_nat (length u))%Z.
Proof.
  intros U Rn Ep. pose proof Rn as (w1 & q0 & F & Sr & z & Ez). pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ Sr (at_start _ _ _ _ _ _ w1 q0 F)) as I0.
  destruct s as [p q1 ls tr]. cbn [c_ph] in Ep. subst p. unfold IVNgxCallerRun.At in I0. cbn [c_ph c_rq c_ls c_tr got] in *. destruct I0 as (h & kh & (q4 & r4 & Hd & _) & Nc & Cl & Sb & _).
  destruct (headed_in _ _ _ _ _ _ _ _ _ Hd) as (Hi & Ek). pose proof (len_in _ _ _ _ _ Hi Ek Sb) as Li. pose proof (rest_pos _ _ _ _ _ Sb Cl) as R0. set (n := Z.to_nat (BSC.l_d c + BSC.l_p c + BSC.l_rest c)).
  destruct (body_out V Call Disp PCall KR c q1 ls tr (z ++ enc (repeat x00 n)) Li R0) as (out & Sx).
  { rewrite !blen_app. pose proof (blen_pos (BSC.l_w c)). pose proof (blen_pos z). unfold PL.blen at 3. unfold ReqLineStep.zs. rewrite length_map, repeat_length. subst n. lia. }
  assert (Rx : Run (enc (u ++ (y ++ repeat x00 n))) (St (PEnd (EAcc (BSC.l_w c ++ z ++ enc (repeat x00 n)) (BSC.l_d c + BSC.l_p c + BSC.l_rest c) out)) q1 ls tr)).
  { exists w1, q0. split; [exact F|]. split; [exact (cstar_trans _ _ _ _ _ _ _ _ _ Sr Sx)|]. exists []. cbn [c_ph got]. rewrite app_nil_r, !app_assoc, <- Ez. unfold ReqLineStep.zs. rewrite (map_app _ (u ++ y)). reflexivity. }
  destruct (whole_len u q cl (y ++ repeat x00 n) (St (PEnd (EAcc (BSC.l_w c ++ z ++ enc (repeat x00 n)) (BSC.l_d c + BSC.l_p c + BSC.l_rest c) out)) q1 ls tr) _ _ out U Nc Rx eq_refl) as (Eu & _). lia.
Qed.

(** ** The request at hand *)
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Klog := (klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Elog := (elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Variables (os : list bytes) (qs : list request).
Hypotheses (Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs) (Sh : NgxHF.Short (concat os)).
Local Abbreviation At := (begins_at on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh).
Local Abbreviation lives_le := (NgxSpans.lives_le on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh).
Local Abbreviation xlen_skip := NgxSpans.xlen_skip.
Local Abbreviation len_enc := NgxSpans.len_enc.
(** What is asked of the request that is read: no number. *)
Definition Goes (j : jst) : Prop := forall o, j_cur j = Some o -> o_left o = true -> scan (o_req o) <> None /\ match c_ph (o_req o) with PChunk _ => False | _ => True end.
Lemma at_hand i E z o : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> j_cur (i_j i) = Some o -> o_left o = true -> Goes (i_j i) ->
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
Theorem reading_in i E z sp : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> Goes (i_j i) -> ngx_ip (i_j i) = Some sp ->
  let n := length (j_lives (i_j i)) in n < length os /\ fst sp = fst (place os n) /\ fst sp < snd sp /\ snd sp <= snd (place os n) /\ snd sp <= length (j_got (i_j i)).
Proof.
  intros R Ew Go Ei n. unfold ngx_ip in Ei. destruct (j_cur (i_j i)) as [o|] eqn:Eo; [|discriminate Ei]. destruct (o_left o) eqn:Lo; [|discriminate Ei]. destruct (Nat.eqb_spec (taken o) 0) as [|T0]; [discriminate Ei|].
  destruct (at_hand i E z o R Ew Eo Lo Go) as (K & R0 & q & d & t & a & Eb & Fq & G & Er & St & Rl & Ea & Tk & Gn & Lj). fold n in Er, Lj. pose proof (lives_le i E z R Ew) as Le. fold n in Le. destruct (Go o Eo Lo) as (_ & Ct).
  pose proof (srel_got _ _ _ Rl) as Gt. rewrite G in Gt. apply app_inv_head in Gt.
  assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR (enc (concat (skipn n os))) t) by (exists R0, q; split; [exact Fq|]; split; [exact St|]; exists z; rewrite <- Gt; exact Er).
  destruct (Nat.eq_dec n (length os)) as [Q|Q].
  - exfalso. rewrite Q, skipn_all in Er. cbn [concat] in Er. change (enc []) with (@nil Z) in Er. symmetry in Er. apply app_eq_nil in Er as (E0 & _). rewrite E0 in Gt.
    pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ St (at_start _ _ _ _ _ _ R0 q Fq)) as I0. destruct (is_end (c_ph t)) eqn:En.
    + unfold scan in Ea. destruct (c_ph t) as [| | | | | | |[| | | | | | |W pos out|]] eqn:Et; try discriminate Ea; try discriminate En. injection Ea as ->. cbn [got] in Gt.
      destruct (accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn Et) as (hd & bd & lat & z' & EW & _ & _ & Pp & Lp & _). rewrite <- Gt in EW. symmetry in EW. rewrite app_assoc in EW. apply app_eq_nil in EW as (EW & _). rewrite EW in Lp. cbn in Lp. lia.
    + pose proof (scan_in Q.conf_default V Call Disp PCall KR t a I0 En Ea) as B. rewrite <- Gt in B. cbn in B. lia.
  - assert (Ln : n < length os) by lia. split; [exact Ln|]. destruct (nth_some os n Ln) as (u & Eu). destruct (os_at os qs Os n u Eu) as (a3 & c3 & _ & U3). pose proof (short_from os Sh n) as Sn. rewrite (from_cons os n u Eu) in Rn, Sn.
    assert (Ct' : Counted t).
    { destruct Rl as [Pr _ _ _]. unfold Counted. destruct (c_ph t) as [| | | | |c5| |] eqn:Et; try exact Logic.I; [|destruct (c_ph (o_req o)); cbn [prel] in Pr; contradiction].
      rewrite (length_ends u a3 c3 _ t c5 U3 Rn Et). unfold NgxHF.Short in Sn. rewrite length_app in Sn. set (T := (SpecChunked.MAXOFF - 9)%Z) in *. clearbody T. lia. }
    destruct (partial_in on V Call Disp PCall KR CS u a3 c3 _ t a U3 Sn Rn Ct' Ea) as (A1 & A2 & _). rewrite <- Gt in A2. unfold PL.blen in A2. rewrite <- Gn in A2.
    injection Ei as <-. unfold place. cbn [fst snd]. assert (Xs : xlen (S n) os = xlen n os + length u) by (unfold xlen; rewrite (firstn_at _ _ _ Eu), xs_app, length_app; cbn [xs flat_map]; rewrite app_nil_r; reflexivity). rewrite Xs, Tk in *. lia.
Qed.
Theorem begun_read i E z o : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> Goes (i_j i) -> j_cur (i_j i) = Some o -> o_left o = true -> o_hand o = true -> ngx_ip (i_j i) <> None.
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
Lemma ip_same j j' : j_got j' = j_got j -> match j_cur j with None => j_cur j' = None | Some o => exists o', j_cur j' = Some o' /\ o_req o' = o_req o /\ o_left o' = o_left o /\ o_hand o' = o_hand o /\ o_beg o' = o_beg o /\ o_tb o' = o_tb o /\ o_at o' = o_at o end ->
  ngx_ip j' = ngx_ip j /\ (Goes j -> Goes j').
Proof.
  intros G C. unfold ngx_ip, Goes. destruct (j_cur j) as [o|]; [|rewrite C; split; [reflexivity|intros _ o' Q; discriminate Q]]. destruct C as (o' & -> & A1 & A2 & A3 & A4 & _). unfold taken, given. rewrite A1, A2, A4, G. split; [reflexivity|].
  intros H o1 Q. injection Q as <-. rewrite A1, A2. exact (H o eq_refl).
Qed.
(** IV1242 *)
Theorem ip_place i E z sp : Elog i E -> enc (concat os) = j_got (i_j i) ++ z -> Goes (i_j i) -> ngx_ip (i_j i) = Some sp -> let n := length (j_lives (i_j i)) in n < length os /\ fst sp = fst (place os n) /\ fst sp < snd sp /\ snd sp <= snd (place os n) /\ snd sp <= length (j_got (i_j i)).
Proof.
  intros R Ew Go.
  destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & Cu). destruct (ip_same _ _ Gt Cu) as (Ip & Gi). rewrite <- Gt in Ew. rewrite <- Ls, <- Ip, <- Gt. exact (reading_in i' E' z sp L Ew (Gi Go)).
Qed.
(** IV1243 *)
Lemma hand_klog i E z0 o : Klog i E -> enc (concat os) = j_got (i_j i) ++ z0 -> Goes (i_j i) -> j_cur (i_j i) = Some o -> o_left o = true -> o_hand o = true ->
  exists a s2 d, nth_error qs (length (j_lives (i_j i))) = Some a /\ Held s2 d /\ NgxHF.Corresponds a d /\ c_rq s2 = c_rq (o_req o) /\ c_ls s2 = c_ls (o_req o).
Proof.
 intros R Ew Go Eo Lo Ho. set (n := length (j_lives (i_j i))) in *.
  assert (Ln : n < length os).
  { destruct (ngx_ip (i_j i)) as [sp|] eqn:Ip; [|destruct (begun_read i E z0 o R Ew Go Eo Lo Ho Ip)].
    exact (proj1 (reading_in i E z0 sp R Ew Go Ip)). }
  destruct (nth_some os n Ln) as (u & Eu). destruct (os_at os qs Os n u Eu) as (a & c & Ea & U).
  destruct (at_hand i E z0 o R Ew Eo Lo Go) as (K & R0 & q & d & t & a0 & Eb & Fq & G & Er & _). fold n in Er. rewrite (from_cons os n u Eu) in Er. destruct (Go o Eo Lo) as (Sn & Ct).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo in Iv. pose proof (ob_run _ _ _ _ _ _ _ _ _ _ _ _ Iv) as St. rewrite Eb in St.
  assert (Et : K ++ enc (u ++ concat (skipn (S n) os)) = got (c_ph (o_req o)) ++ z0) by (rewrite Er, G, <- !app_assoc; reflexivity).
  pose proof (reader_in V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E o (late_runs _ _ _ _ _ _ _ _ _ _ _ _ _ R) Eo Lo) as Li.
  destruct (ob_hand _ _ _ _ _ _ _ _ _ _ _ _ Iv Ho) as (_ & _ & _ & _ & _ & (_ & Ib) & _). unfold scan in Sn. exists a. destruct (o_req o) as [ph rq lh tr]. cbn [c_ph c_rq c_ls] in *. destruct ph as [| | | | |c0| |e]; try contradiction.
  - assert (Nc : Q.rq_ch rq <> 1%Z) by (pose proof (at_len _ _ _ _ Fq St) as X; exact X).
    destruct Li as (Li & R1). cbn [got] in Et. set (m := Z.to_nat (BSC.l_d c0 + BSC.l_p c0 + BSC.l_rest c0 - PL.blen (BSC.l_w c0 ++ z0))).
    assert (Lz : (PL.blen (BSC.l_w c0 ++ z0) = PL.blen K + Z.of_nat (length (u ++ concat (skipn (S n) os))))%Z) by (rewrite <- Et, blen_app; unfold PL.blen at 2, ReqLineStep.zs; rewrite length_map; reflexivity).
    destruct (body_out V Call Disp PCall KR c0 rq lh tr (z0 ++ enc (repeat x00 m)) Li R1) as (o1 & Sx).
    { rewrite app_assoc, blen_app. unfold PL.blen at 2. unfold ReqLineStep.zs. rewrite length_map, repeat_length. lia. }
    destruct (accepted_len K R0 q (IVNgxCaller.St (PEnd (EAcc (BSC.l_w c0 ++ z0 ++ enc (repeat x00 m)) (BSC.l_d c0 + BSC.l_p c0 + BSC.l_rest c0)%Z o1)) rq lh tr) u a c (concat (skipn (S n) os) ++ repeat x00 m) [] U Nc Fq (cstar_trans _ _ _ _ _ _ _ _ _ St Sx) ltac:(do 3 eexists; reflexivity)) as (d1 & H & Co).
    + cbn [c_ph got]. rewrite app_nil_r, (app_assoc _ z0), <- Et. unfold ReqLineStep.zs. rewrite !map_app, <- !app_assoc. reflexivity.
    + do 2 eexists. split; [exact Ea|]. split; [exact H|]. split; [exact Co|]. split; reflexivity.
  - pose proof (short_from os Sh n) as Su. rewrite (from_cons os n u Eu) in Su. destruct e as [| | | | | | |W pos out|]; try congruence. destruct (accepted_request on V Call Disp PCall KR CS K R0 q _ u a c _ z0 U Su Fq St ltac:(do 3 eexists; reflexivity) Et) as (d1 & H & Co).
    do 2 eexists. split; [exact Ea|]. split; [exact H|]. split; [exact Co|]. split; reflexivity.
Qed.
End OF.
