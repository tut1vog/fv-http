(** * IV1241 to IV1243, DELTA-O13-B (file BodyCount): how far a body goes,
      with no bound on the count, and where the requests lie, with none on
      the octets of the connection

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

    Where a request lies depended on all the requests before it, and so on
    the octets of the whole connection ([NgxPlace.begins_at] and what rests
    on it ask for [NgxHF.Short]).  Here each request answers for itself:

    - [Fits]: its body was not read as chunked, or the octets from its first
      one on are fewer than nginx can count.  [Fit]: so for each request;
    - [begins_at], [lives_le], [life_ends], [life_holds]: the theorems of
      [NgxPlace] and [NgxSpans] from [Fit].

    So a connection whose requests are all read by their length may be of any
    length.  The proofs are those of the files named, with [length_ends] and
    [whole_fit] for the premises.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From NginxFV Require SpecBodyEnd SpecJoin SpecRequestInit SpecChunked SpecTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxOctets NgxPlace HccWhose HccEarlyRun.
From IVLife Require NgxSpans.
From IVLife Require WireLen.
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

(** ** One request, whichever way its body is read (DELTA-O13-B)

    [Fits x s]: the body of the request that [s] has was not read as
    chunked, or the octets [x], from the first of the request on, are fewer
    than nginx can count in a chunked body.  Of a body that is read by its
    length nothing is asked. *)
Definition Fits (x : bytes) (s : cst) : Prop := Q.rq_ch (c_rq s) <> 1%Z \/ NgxHF.Short x.
Lemma fits_srel K s t x : srel K s t -> Fits x s -> Fits x t.
Proof. intros Rl. unfold Fits. destruct (sr_rq _ _ _ Rl) as (_ & _ & _ & _ & _ & Qc & _). rewrite Qc. auto. Qed.
Lemma whole_fit u q cl y s W pos out : ReqOctets strict u q cl -> Fits (u ++ y) s -> Run (enc (u ++ y)) s -> c_ph s = PEnd (EAcc W pos out) -> (Z.of_nat (length u) = pos /\ pos <= PL.blen W)%Z.
Proof. intros U [N|Sh] Rn E; [exact (whole_len u q cl y s W pos out U N Rn E)|exact (whole_in on V Call Disp PCall KR CS u q cl y s W pos out U Sh Rn E)]. Qed.
Lemma accepted_fit K R0 q s u a c y z : ReqOctets strict u a c -> Fits (u ++ y) s -> Q.Fresh q -> Star (start_in K R0 q) s -> accepted s -> K ++ enc (u ++ y) = got (c_ph s) ++ z -> exists d, Held s d /\ NgxHF.Corresponds a d.
Proof. intros U [N|Sh]; [exact (accepted_len K R0 q s u a c y z U N)|exact (accepted_request on V Call Disp PCall KR CS K R0 q s u a c y z U Sh)]. Qed.
(** The same behind other octets [K]. *)
Lemma ends_at K R0 q s u a c y z W pos out : ReqOctets strict u a c -> Fits (u ++ y) s -> Q.Fresh q -> Star (start_in K R0 q) s -> c_ph s = PEnd (EAcc W pos out) -> K ++ enc (u ++ y) = got (c_ph s) ++ z ->
  (pos = PL.blen K + Z.of_nat (length u) /\ pos <= PL.blen W)%Z.
Proof.
  intros U Ft Fq St Ac Ew. destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & Rl). pose proof (srel_got _ _ _ Rl) as Gt. rewrite Gt, <- app_assoc in Ew. apply app_inv_head in Ew.
  assert (Rn : Run (enc (u ++ y)) t) by (exists R0, q; split; [exact Fq|]; split; [exact St'|]; exists z; exact Ew).
  pose proof (sr_ph _ _ _ Rl) as Pr. pose proof (srel_scan _ _ _ Rl) as Sc. unfold scan in Sc at 1. rewrite Ac in Pr, Sc, Gt. destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr.
  unfold scan in Sc. rewrite Et in Sc. cbn [option_map] in Sc. injection Sc as Sc. destruct (whole_fit u a c y t W' pos' out' U (fits_srel _ _ _ _ Rl Ft) Rn Et) as (Lu & Lp). cbn [got] in Gt. rewrite Gt, blen_app. lia.
Qed.
(** [NgxPartial.partial_in] so. *)
Local Open Scope Z_scope.
Theorem partial_fit u q cl y s a : ReqOctets strict u q cl -> (accepted s -> Fits (u ++ y) s) -> Run (enc (u ++ y)) s -> match c_ph s with PChunk _ => False | _ => True end -> scan s = Some a ->
  0 <= a <= Z.of_nat (length u) /\ a <= PL.blen (got (c_ph s)) /\ (in_head s -> a < Z.of_nat (length u)).
Proof.
  intros U Ft Rn Ct Sc. pose proof Rn as (w1 & q0 & F & Sr & z & Ez).
  pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ Sr (at_start _ _ _ _ _ _ w1 q0 F)) as I0.
  destruct (text_z u q cl U) as (x & r & Ex & Fi). unfold ReqLineStep.zs in Ez. rewrite map_app in Ez. fold (enc u) in Ez. fold (enc y) in Ez.
  assert (Fg : Firm (got (c_ph s))) by (apply (firm_front _ z); rewrite <- Ez; apply Fi).
  assert (Ez' : got (c_ph s) ++ z = x ++ eol ++ (r ++ enc y)) by (rewrite <- Ez, Ex, <- !app_assoc; reflexivity).
  assert (Lx : Z.of_nat (length u) >= Z.of_nat (length x) + 3).
  { apply (f_equal (@length _)) in Ex. unfold ReqLineStep.zs in Ex. rewrite length_map, !length_app in Ex. cbn [length eol] in Ex. lia. }
  assert (B : is_end (c_ph s) = false -> 0 <= a <= PL.blen (got (c_ph s))) by (intros E; exact (scan_in Q.conf_default V Call Disp PCall KR s a I0 E Sc)).
  destruct s as [p q1 ls tr]. unfold scan, in_head, IVNgxCallerRun.At in *. cbn [c_ph c_rq c_ls c_tr got] in *.
  assert (H1 : Open (cut a (got p)) -> is_end p = false -> 0 <= a <= Z.of_nat (length u) /\ a <= PL.blen (got p) /\ a < Z.of_nat (length u)).
  { intros O E. specialize (B E). pose proof (cut_open _ _ _ _ _ B Ez' O). lia. }
  assert (H2 : (exists p0, cut a (got p) = p0 ++ [10] /\ Open p0) -> is_end p = false -> 0 <= a <= Z.of_nat (length u) /\ a <= PL.blen (got p)).
  { intros (p0 & E0 & O) E. specialize (B E). pose proof (cut_len a _ B) as L. rewrite E0, length_app in L. cbn [length] in L.
    assert (E' : p0 ++ ([10] ++ skipn (Z.to_nat a) (got p) ++ z) = x ++ eol ++ (r ++ enc y)).
    { rewrite <- Ez'. rewrite <- (firstn_skipn (Z.to_nat a) (got p)) at 2. fold (cut a (got p)). rewrite E0, <- !app_assoc. reflexivity. }
    pose proof (open_short _ _ _ _ O E'). lia. }
  destruct p as [c|c k|h|h k|h k|c|c|e]; cbn [got] in *.
  - injection Sc as <-. destruct I0 as (Sl & _). pose proof (proj1 (line_scan c (line_inv c Sl) Fg)) as N.
    destruct (H1 (fun x0 y0 E => N ltac:(rewrite E; apply in_or_app; right; left; reflexivity)) eq_refl). tauto.
  - injection Sc as <-. destruct I0 as (ver & q2 & (Sl & Rc & Rp & _) & _). destruct (proj2 (line_scan c (line_inv c Sl) Fg) k Rc Rp) as (a1 & b & Ew & Na & Ek).
    assert (O : Open (cut (CL.c_d c + k) (CL.c_w c))).
    { rewrite Ek, Ew. unfold cut. rewrite at_front. apply open_snoc; [intros x0 y0 ->; apply Na, in_or_app; right; left; reflexivity|intros ((x0 & ->) & _); apply Na, in_or_app; right; left; reflexivity]. }
    destruct (H1 O eq_refl). tauto.
  - injection Sc as <-. destruct I0 as (c & k & ver & Hg & _). pose proof Hg as [L _ _ Sh1 _ _ _].
    assert (Fc : Firm (CL.c_w c)). { destruct (loop_stream c k ver h L Sh1) as (_ & _ & _ & _ & _ & (m1 & E) & _). rewrite E in Fg. exact (firm_front _ _ Fg). }
    destruct (H1 (proj1 (head_scan c k ver h L Fc Sh1)) eq_refl). tauto.
  - injection Sc as <-. destruct I0 as (c & k1 & ver & m & Hg & Dl & _). pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof Hg as [L _ _ Sh1 _ _ _].
    assert (Fc : Firm (CL.c_w c)). { destruct (loop_stream c k1 ver h L Sh1) as (_ & _ & _ & _ & _ & (m1 & E) & _). rewrite E in Fg. exact (firm_front _ _ Fg). }
    destruct (H2 (head_end h k m Hi (head_scan c k1 ver h L Fc Sh1) Dl) eq_refl). tauto.
  - injection Sc as <-. destruct I0 as ((c & k1 & ver & m & q3 & o & Hg & Dl & _) & _). pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof Hg as [L _ _ Sh1 _ _ _].
    assert (Fc : Firm (CL.c_w c)). { destruct (loop_stream c k1 ver h L Sh1) as (_ & _ & _ & _ & _ & (m1 & E) & _). rewrite E in Fg. exact (firm_front _ _ Fg). }
    destruct (H2 (head_end h k m Hi (head_scan c k1 ver h L Fc Sh1) Dl) eq_refl). tauto.
  - injection Sc as <-. specialize (B eq_refl). pose proof (length_ends u q cl y _ c U Rn eq_refl) as Le. destruct I0 as (h & kh & _ & _ & Cl & Sb & _).
    pose proof (rest_pos _ _ _ _ _ Sb Cl) as R0. split; [lia|]. split; [apply B|intros []].
  - destruct Ct.
  - destruct e as [| | | | | | |W pos out|]; try discriminate Sc. injection Sc as <-. destruct (whole_fit u q cl y _ W pos out U (Ft ltac:(do 3 eexists; reflexivity)) Rn eq_refl) as (<- & Lp). cbn [got]. split; [lia|]. split; [exact Lp|intros []].
Qed.
Local Close Scope Z_scope.

(** ** The request at hand *)
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Klog := (klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Elog := (elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Variables (os : list bytes) (qs : list request).
Hypothesis Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs.
Local Abbreviation xlen_skip := NgxSpans.xlen_skip.
Local Abbreviation len_enc := NgxSpans.len_enc.

(** ** The requests of a connection (DELTA-O13-B)

    [Fit]: so for each request that was read whole, with the octets of the
    connection from its first one on.  [NgxPlace.begins_at],
    [NgxSpans.lives_le], [NgxSpans.life_span] and those that rest on them
    follow from that; that the connection has fewer octets than nginx can
    count ([fit_short]) is one way to have it. *)
Definition Fit (j : jst) : Prop := (forall n l, nth_error (j_lives j) n = Some l -> Fits (concat (skipn n os)) (l_end l)) /\
  forall o, j_cur j = Some o -> o_left o = true -> accepted (o_req o) -> Fits (concat (skipn (length (j_lives j)) os)) (o_req o).
Lemma fit_short j : NgxHF.Short (concat os) -> Fit j.
Proof. intros Sh. assert (X : forall n, NgxHF.Short (concat (skipn n os))) by (intros n; rewrite <- (firstn_skipn n os), concat_app in Sh; exact (short_tail _ _ Sh)). split; intros; right; apply X. Qed.
Lemma exchange_len i E n l s tb K R0 q u a cl y z : Klog i E -> nth_error (j_lives (i_j i)) n = Some l -> begun (i_j i) (S n) s tb -> l_beg l = start_in K R0 q -> Q.Fresh q ->
  ReqOctets strict u a cl -> Fits (u ++ y) (l_end l) ->
  (forall D, l_te l = l_tb l ++ D -> enc (u ++ y) = (R0 ++ D) ++ z) ->
  exists D K' R1 q', l_te l = l_tb l ++ D /\ tb = l_te l /\ s = start_in K' R1 q' /\ Q.Fresh q' /\ R0 ++ D = enc u ++ R1 /\ enc y = R1 ++ z.
Proof.
  intros R El Bn Eb Fq U Ft Ew. destruct (exchange V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E n l s tb R El Bn) as (K1 & R0' & q1 & D & M & K' & R1 & q' & out & t & E1 & _ & Te & Etb & Ep & Es & Fq' & X & _ & _).
  pose proof E1 as E0. rewrite Eb in E1. unfold start_in in E1. injection E1 as E1 E2 _ E3. assert (K1 = K /\ R0' = R0) as (-> & ->).
  { assert (Ln : length K1 = length K) by (unfold PL.blen in *; lia). pose proof (f_equal (firstn (length K)) E1) as Y. pose proof (f_equal (skipn (length K)) E1) as Y'. rewrite <- Ln in Y at 2. rewrite <- Ln in Y' at 2.
    rewrite !firstn_app, !firstn_all, !Nat.sub_diag, !firstn_O, !app_nil_r in Y. rewrite !skipn_app, !skipn_all, !Nat.sub_diag in Y'. cbn [app skipn] in Y'. auto. }
  specialize (Ew D Te). destruct (life_facts V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E n l R El) as (St & _). rewrite Eb in St.
  destruct (ends_at K R0 q (l_end l) u a cl y z _ _ _ U Ft Fq St Ep) as (Lu & _). { rewrite Ep, Ew. cbn [got]. rewrite <- !app_assoc. reflexivity. }
  rewrite blen_app in Lu. assert (Mu : M = enc u /\ enc y = R1 ++ z).
  { rewrite X, <- app_assoc in Ew. unfold ReqLineStep.zs in Ew |- *. rewrite map_app in Ew.
    match type of Ew with ?p ++ ?q0 = ?m ++ ?w => assert (Ln : length p = length m) by (rewrite length_map; unfold PL.blen in Lu; lia); pose proof (f_equal (firstn (length p)) Ew) as Y; pose proof (f_equal (skipn (length p)) Ew) as Y'; rewrite Ln in Y at 2; rewrite Ln in Y' at 2 end.
    rewrite !firstn_app, !firstn_all, !Nat.sub_diag, !firstn_O, !app_nil_r in Y. rewrite !skipn_app, !skipn_all, !Nat.sub_diag in Y'. cbn [app skipn] in Y'. auto. }
  destruct Mu as (-> & Ey). exists D, K', R1, q'. auto 10.
Qed.
Theorem begins_at i E z : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> Fit (i_j i) -> forall n s tb, n <= length os -> begun (i_j i) n s tb ->
  exists K R0 q D, s = start_in K R0 q /\ Q.Fresh q /\ K0 ++ j_got (i_j i) = tb ++ D /\ enc (concat (skipn n os)) = R0 ++ D ++ z.
Proof.
  intros R Ew Ft. induction n as [|n IH]; intros s tb Ln Bn.
  - destruct (begun_facts V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E 0 s tb R Bn) as (F & D & Ed). destruct (F eq_refl) as (w & q & -> & Fq & ->). exists K0, w, q, D. split; [reflexivity|]. split; [exact Fq|]. split; [exact Ed|]. rewrite <- app_assoc in Ed. apply app_inv_head in Ed. rewrite skipn_O, Ew, Ed, <- app_assoc. reflexivity.
  - destruct (begun_before _ _ _ _ Bn) as (l & El). destruct (IH _ _ ltac:(lia) (begun_life _ _ _ El)) as (K & R0 & q & D & Eb & Fq & Ed & Er). destruct (nth_some os n Ln) as (o & Eo). destruct (os_at os qs Os n o Eo) as (a & c & _ & U).
    destruct (begun_facts V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E (S n) s tb R Bn) as (_ & D2 & Ed2). pose proof (proj1 Ft n l El) as Sn. rewrite (from_cons os n o Eo) in Er, Sn.
    destruct (exchange_len i E n l s tb K R0 q o a c _ (D2 ++ z) R El Bn Eb Fq U Sn) as (D1 & K' & R1 & q' & Te & Etb & Es & Fq' & _ & Ey).
    { intros D1 Te. rewrite Er. assert (Q0 : D = D1 ++ D2); [|rewrite Q0, <- !app_assoc; reflexivity]. apply (app_inv_head (l_tb l)). rewrite <- Ed, app_assoc, <- Te.
      destruct (exchange V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E n l s tb R El Bn) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & Etb & _). rewrite <- Etb. exact Ed2. }
    exists K', R1, q', D2. auto.
Qed.
(** A finished request: from where, and in which octets. *)
Lemma life_run i E z n l : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> Fit (i_j i) -> n <= length os -> nth_error (j_lives (i_j i)) n = Some l ->
  exists K R0 q d d2 W pos out, l_beg l = start_in K R0 q /\ Q.Fresh q /\ Star (start_in K R0 q) (l_end l) /\ c_ph (l_end l) = PEnd (EAcc W pos out) /\ W = (K ++ R0) ++ d /\ l_te l = l_tb l ++ d /\ K0 ++ j_got (i_j i) = l_tb l ++ d ++ d2 /\ enc (concat (skipn n os)) = R0 ++ d ++ d2 ++ z.
Proof.
  intros R Ew Ft Ln El. destruct (begins_at i E z R Ew Ft n _ _ Ln (begun_life _ _ _ El)) as (K & R0 & q & D & Eb & Fq & Ed & Er).
  destruct (life_facts V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E n l R El) as (St & (W & pos & out & Ac) & d & d2 & G & Te & Eg). rewrite Eb in St, G. rewrite Ac in G. cbn [start_in c_ph got CL.c_w] in G.
  assert (ED : D = d ++ d2) by (apply (app_inv_head (l_tb l)); rewrite <- Ed, Eg, Te, <- app_assoc; reflexivity). subst D. rewrite <- app_assoc in Er. exists K, R0, q, d, d2, W, pos, out. auto 12.
Qed.
Theorem lives_le i E z : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> Fit (i_j i) -> length (j_lives (i_j i)) <= length os.
Proof.
  intros R Ew Ft. destruct (Nat.le_gt_cases (length (j_lives (i_j i))) (length os)) as [L|L]; [exact L|exfalso]. destruct (nth_some _ _ L) as (l & El).
  destruct (life_run i E z _ l R Ew Ft (Nat.le_refl _) El) as (K & R0 & q & d & d2 & W & pos & out & Eb & Fq & St & Ac & G & _ & _ & Er). rewrite skipn_all in Er. cbn [concat] in Er. change (enc []) with (@nil Z) in Er.
  refine (NgxSpans.none_here V Call Disp PCall KR K R0 q (l_end l) d (d2 ++ z) Er Fq St _ _); [rewrite Ac; exact G|do 3 eexists; exact Ac].
Qed.
Lemma life_ends i E z n l : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> Fit (i_j i) -> nth_error (j_lives (i_j i)) n = Some l -> life_at K0 l = place os n /\ snd (life_at K0 l) <= length (j_got (i_j i)).
Proof.
  intros R Ew Ft El. pose proof (lives_le i E z R Ew Ft) as Le. pose proof (nth_lt _ _ _ El) as Ln. destruct (nth_some os n ltac:(lia)) as (u & Eu). destruct (os_at os qs Os n u Eu) as (a & c & _ & U).
  destruct (life_run i E z n l R Ew Ft ltac:(lia) El) as (K & R0 & q & d & d2 & W & pos & out & Eb & Fq & St & Ac & G & Te & Ed & Er).
  pose proof (NgxSpans.start_at V Call Disp PCall KR IR BR CR K0 Expects os i E z n K R0 q _ (d ++ d2) R Ew Ed ltac:(rewrite Er, <- !app_assoc; reflexivity)) as Sa.
  pose proof (proj1 Ft n l El) as Su. rewrite (from_cons os n u Eu) in Er, Su. destruct (ends_at K R0 q (l_end l) u a c _ (d2 ++ z) W pos out U Su Fq St Ac) as (Lu & Lp). { rewrite Er, Ac. cbn [got]. rewrite G, <- !app_assoc. reflexivity. }
  assert (Q : life_at K0 l = place os n).
  { unfold life_at, place. rewrite Eb, start_scan. f_equal; [rewrite Sa; apply Nat2Z.id|]. unfold stands. rewrite Ac, Lu, Z.add_assoc, Sa. unfold xlen. rewrite (firstn_at _ _ _ Eu), xs_app, length_app. cbn [xs flat_map]. rewrite app_nil_r. lia. }
  split; [exact Q|]. unfold life_at, base, stands. cbn [snd]. rewrite Ac, Eb. cbn [start_in c_ph got CL.c_w]. apply (f_equal (@length _)) in G, Ed. unfold PL.blen in *. rewrite !length_app in *. lia.
Qed.
(** ** The same, with responses ahead of a body *)
Lemma fit_same j j' : j_lives j' = j_lives j -> match j_cur j with None => j_cur j' = None | Some o => exists o', j_cur j' = Some o' /\ o_req o' = o_req o /\ o_left o' = o_left o /\ o_hand o' = o_hand o /\ o_beg o' = o_beg o /\ o_tb o' = o_tb o /\ o_at o' = o_at o end -> Fit j -> Fit j'.
Proof.
  intros L C (H1 & H2). split; [rewrite L; exact H1|]. rewrite L. destruct (j_cur j) as [o|]; [|rewrite C; discriminate]. destruct C as (o' & -> & A1 & A2 & _). intros o1 Q. injection Q as <-. rewrite A1, A2. exact (H2 o eq_refl).
Qed.
Section EARLY.
Variables (i : ist) (E : list tev) (z : list Z).
Hypotheses (R : Elog i E) (Ew : enc (concat os) = j_got (i_j i) ++ z) (Ft : Fit (i_j i)).
Lemma early_klog : exists i' E', Klog i' E' /\ enc (concat os) = j_got (i_j i') ++ z /\ Fit (i_j i') /\ j_lives (i_j i') = j_lives (i_j i) /\ j_got (i_j i') = j_got (i_j i).
Proof. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & Cu). exists i', E'. split; [exact L|]. split; [rewrite Gt; exact Ew|]. split; [exact (fit_same _ _ Ls Cu Ft)|]. auto. Qed.
Theorem lives_few : length (j_lives (i_j i)) <= length os.
Proof. destruct early_klog as (i' & E' & L & W & F & <- & _). exact (lives_le i' E' z L W F). Qed.
Theorem life_place n l : nth_error (j_lives (i_j i)) n = Some l -> life_at K0 l = place os n.
Proof. destruct early_klog as (i' & E' & L & W & F & <- & _). intros El. exact (proj1 (life_ends i' E' z n l L W F El)). Qed.
Theorem life_got n l : nth_error (j_lives (i_j i)) n = Some l -> snd (place os n) <= length (j_got (i_j i)).
Proof. destruct early_klog as (i' & E' & L & W & F & <- & <-). intros El. destruct (life_ends i' E' z n l L W F El) as (<- & X). exact X. Qed.
Theorem life_holds n l a : nth_error (j_lives (i_j i)) n = Some l -> nth_error qs n = Some a -> exists d, Held (l_end l) d /\ NgxHF.Corresponds a d.
Proof.
  destruct early_klog as (i' & E' & L & W & F & <- & _). intros El Ea. destruct (forall2_nth_l _ _ _ Os n a Ea) as (u & Eu & c & U). pose proof (nth_lt _ _ _ Eu) as Ln.
  destruct (life_run i' E' z n l L W F ltac:(lia) El) as (K & R0 & q & d & d2 & W1 & pos & out & Eb & Fq & St & Ac & G & _ & _ & Er). pose proof (proj1 F n l El) as Su. rewrite (from_cons os n u Eu) in Er, Su.
  refine (accepted_fit K R0 q _ u a c _ (d2 ++ z) U Su Fq St ltac:(do 3 eexists; exact Ac) _). rewrite Er, Ac. cbn [got]. rewrite G, <- !app_assoc. reflexivity.
Qed.
End EARLY.

(** ** The request that is read *)
(** What is asked of the request that is read: no number. *)
Definition Goes (j : jst) : Prop := forall o, j_cur j = Some o -> o_left o = true -> scan (o_req o) <> None /\ match c_ph (o_req o) with PChunk _ => False | _ => True end.
Lemma at_hand i E z o : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> Fit (i_j i) -> j_cur (i_j i) = Some o -> o_left o = true -> Goes (i_j i) ->
  exists K R0 q d t a, o_beg o = start_in K R0 q /\ Q.Fresh q /\ got (c_ph (o_req o)) = K ++ R0 ++ d /\ enc (concat (skipn (length (j_lives (i_j i))) os)) = (R0 ++ d) ++ z /\
    Star (start R0 q) t /\ srel K (o_req o) t /\ scan t = Some a /\ taken o = Z.to_nat a /\ given o = length (R0 ++ d) /\ length (j_got (i_j i)) = xlen (length (j_lives (i_j i))) os + given o.
Proof.
  intros R Ew Ft Eo Lo Go. pose proof (lives_le i E z R Ew Ft) as Le. assert (Bn : begun (i_j i) (length (j_lives (i_j i))) (o_beg o) (o_tb o)) by (right; split; [reflexivity|]; exists o; auto).
  destruct (begins_at i E z R Ew Ft _ _ _ Le Bn) as (K & R0 & q & D & Eb & Fq & Ed & Er). destruct (Go o Eo Lo) as (Sn & _).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo in Iv.
  pose proof (ob_run _ _ _ _ _ _ _ _ _ _ _ _ Iv) as St. destruct (ob_read _ _ _ _ _ _ _ _ _ _ _ _ Iv) as (d & G & Rd). rewrite (sm_got _ _ Sm), Ed in Rd. apply app_inv_head in Rd. subst d. rewrite Eb in St, G. cbn [start_in c_ph got CL.c_w] in G. rewrite <- app_assoc in G.
  destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & Rl). pose proof (srel_scan _ _ _ Rl) as Sc. destruct (scan t) as [a|] eqn:Ea; [|rewrite Sc in Sn; destruct (Sn eq_refl)]. cbn [option_map] in Sc.
  assert (Gn : given o = length (R0 ++ D)) by (unfold given; rewrite Eb, start_scan, G, length_app; unfold PL.blen; lia).
  exists K, R0, q, D, t, a. split; [exact Eb|]. split; [exact Fq|]. split; [exact G|]. split; [rewrite Er; apply app_assoc|]. split; [exact St'|]. split; [exact Rl|]. split; [exact Ea|].
  split; [unfold taken; rewrite Eb, start_scan, Sc; f_equal; lia|]. split; [exact Gn|]. rewrite Gn. pose proof (xlen_skip os (length (j_lives (i_j i)))) as X. apply (f_equal (@length _)) in Ew, Er. rewrite len_enc in Ew, Er. rewrite !length_app in *. lia.
Qed.
Theorem reading_in i E z sp : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> Fit (i_j i) -> Goes (i_j i) -> ngx_ip (i_j i) = Some sp ->
  let n := length (j_lives (i_j i)) in n < length os /\ fst sp = fst (place os n) /\ fst sp < snd sp /\ snd sp <= snd (place os n) /\ snd sp <= length (j_got (i_j i)).
Proof.
  intros R Ew Ft Go Ei n. unfold ngx_ip in Ei. destruct (j_cur (i_j i)) as [o|] eqn:Eo; [|discriminate Ei]. destruct (o_left o) eqn:Lo; [|discriminate Ei]. destruct (Nat.eqb_spec (taken o) 0) as [|T0]; [discriminate Ei|].
  destruct (at_hand i E z o R Ew Ft Eo Lo Go) as (K & R0 & q & d & t & a & Eb & Fq & G & Er & St & Rl & Ea & Tk & Gn & Lj). fold n in Er, Lj. pose proof (lives_le i E z R Ew Ft) as Le. fold n in Le. destruct (Go o Eo Lo) as (_ & Ct).
  pose proof (srel_got _ _ _ Rl) as Gt. rewrite G in Gt. apply app_inv_head in Gt.
  assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR (enc (concat (skipn n os))) t) by (exists R0, q; split; [exact Fq|]; split; [exact St|]; exists z; rewrite <- Gt; exact Er).
  destruct (Nat.eq_dec n (length os)) as [Q|Q].
  - exfalso. rewrite Q, skipn_all in Er. cbn [concat] in Er. change (enc []) with (@nil Z) in Er. symmetry in Er. apply app_eq_nil in Er as (E0 & _). rewrite E0 in Gt.
    pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ St (at_start _ _ _ _ _ _ R0 q Fq)) as I0. destruct (is_end (c_ph t)) eqn:En.
    + unfold scan in Ea. destruct (c_ph t) as [| | | | | | |[| | | | | | |W pos out|]] eqn:Et; try discriminate Ea; try discriminate En. injection Ea as ->. cbn [got] in Gt.
      destruct (accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn Et) as (hd & bd & lat & z' & EW & _ & _ & Pp & Lp & _). rewrite <- Gt in EW. symmetry in EW. rewrite app_assoc in EW. apply app_eq_nil in EW as (EW & _). rewrite EW in Lp. cbn in Lp. lia.
    + pose proof (scan_in Q.conf_default V Call Disp PCall KR t a I0 En Ea) as B. rewrite <- Gt in B. cbn in B. lia.
  - assert (Ln : n < length os) by lia. split; [exact Ln|]. destruct (nth_some os n Ln) as (u & Eu). destruct (os_at os qs Os n u Eu) as (a3 & c3 & _ & U3). rewrite (from_cons os n u Eu) in Rn.
    assert (Sn : accepted t -> Fits (u ++ concat (skipn (S n) os)) t).
    { intros (W & p & x & Et). rewrite <- (from_cons os n u Eu). apply (fits_srel _ _ _ _ Rl), (proj2 Ft o Eo Lo). pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Et in Pr. destruct (c_ph (o_req o)) as [| | | | | | |e] eqn:Ep; cbn [prel] in Pr; try contradiction Pr. destruct e; try discriminate Pr. do 3 eexists. exact Ep. }
    assert (Ct' : match c_ph t with PChunk _ => False | _ => True end) by (pose proof (sr_ph _ _ _ Rl) as Pr; destruct (c_ph t); try exact Logic.I; destruct (c_ph (o_req o)); cbn [prel] in Pr; contradiction).
    destruct (partial_fit u a3 c3 _ t a U3 Sn Rn Ct' Ea) as (A1 & A2 & _). rewrite <- Gt in A2. unfold PL.blen in A2. rewrite <- Gn in A2.
    injection Ei as <-. unfold place. cbn [fst snd]. assert (Xs : xlen (S n) os = xlen n os + length u) by (unfold xlen; rewrite (firstn_at _ _ _ Eu), xs_app, length_app; cbn [xs flat_map]; rewrite app_nil_r; reflexivity). rewrite Xs, Tk in *. lia.
Qed.
Theorem begun_read i E z o : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> Fit (i_j i) -> Goes (i_j i) -> j_cur (i_j i) = Some o -> o_left o = true -> o_hand o = true -> ngx_ip (i_j i) <> None.
Proof.
  intros R Ew Ft Go Eo Lo Ho. destruct (at_hand i E z o R Ew Ft Eo Lo Go) as (K & R0 & q & d & t & a & Eb & Fq & G & Er & St & Rl & Ea & Tk & _).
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
Theorem ip_place i E z sp : Elog i E -> enc (concat os) = j_got (i_j i) ++ z -> Fit (i_j i) -> Goes (i_j i) -> ngx_ip (i_j i) = Some sp -> let n := length (j_lives (i_j i)) in n < length os /\ fst sp = fst (place os n) /\ fst sp < snd sp /\ snd sp <= snd (place os n) /\ snd sp <= length (j_got (i_j i)).
Proof.
  intros R Ew Ft Go.
  destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & Cu). destruct (ip_same _ _ Gt Cu) as (Ip & Gi). rewrite <- Gt in Ew. pose proof (fit_same _ _ Ls Cu Ft) as Ft'. rewrite <- Ls, <- Ip, <- Gt. exact (reading_in i' E' z sp L Ew Ft' (Gi Go)).
Qed.
(** IV1243 *)
Lemma hand_klog i E z0 o : Klog i E -> enc (concat os) = j_got (i_j i) ++ z0 -> Fit (i_j i) -> Goes (i_j i) -> j_cur (i_j i) = Some o -> o_left o = true -> o_hand o = true ->
  exists a s2 d, nth_error qs (length (j_lives (i_j i))) = Some a /\ Held s2 d /\ NgxHF.Corresponds a d /\ c_rq s2 = c_rq (o_req o) /\ c_ls s2 = c_ls (o_req o).
Proof.
 intros R Ew Ft Go Eo Lo Ho. set (n := length (j_lives (i_j i))) in *.
  assert (Ln : n < length os).
  { destruct (ngx_ip (i_j i)) as [sp|] eqn:Ip; [|destruct (begun_read i E z0 o R Ew Ft Go Eo Lo Ho Ip)].
    exact (proj1 (reading_in i E z0 sp R Ew Ft Go Ip)). }
  destruct (nth_some os n Ln) as (u & Eu). destruct (os_at os qs Os n u Eu) as (a & c & Ea & U).
  destruct (at_hand i E z0 o R Ew Ft Eo Lo Go) as (K & R0 & q & d & t & a0 & Eb & Fq & G & Er & _). fold n in Er. rewrite (from_cons os n u Eu) in Er. destruct (Go o Eo Lo) as (Sn & Ct).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo in Iv. pose proof (ob_run _ _ _ _ _ _ _ _ _ _ _ _ Iv) as St. rewrite Eb in St.
  assert (Et : K ++ enc (u ++ concat (skipn (S n) os)) = got (c_ph (o_req o)) ++ z0) by (rewrite Er, G, <- !app_assoc; reflexivity).
  pose proof (reader_in V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E o (late_runs _ _ _ _ _ _ _ _ _ _ _ _ _ R) Eo Lo) as Li.
  destruct (ob_hand _ _ _ _ _ _ _ _ _ _ _ _ Iv Ho) as (_ & _ & _ & _ & _ & (_ & Ib) & _). unfold scan in Sn. exists a. pose proof (proj2 Ft o Eo Lo) as Su. fold n in Su. rewrite (from_cons os n u Eu) in Su. destruct (o_req o) as [ph rq lh tr]. cbn [c_ph c_rq c_ls] in *. destruct ph as [| | | | |c0| |e]; try contradiction.
  - assert (Nc : Q.rq_ch rq <> 1%Z) by (pose proof (at_len _ _ _ _ Fq St) as X; exact X).
    destruct Li as (Li & R1). cbn [got] in Et. set (m := Z.to_nat (BSC.l_d c0 + BSC.l_p c0 + BSC.l_rest c0 - PL.blen (BSC.l_w c0 ++ z0))).
    assert (Lz : (PL.blen (BSC.l_w c0 ++ z0) = PL.blen K + Z.of_nat (length (u ++ concat (skipn (S n) os))))%Z) by (rewrite <- Et, blen_app; unfold PL.blen at 2, ReqLineStep.zs; rewrite length_map; reflexivity).
    destruct (body_out V Call Disp PCall KR c0 rq lh tr (z0 ++ enc (repeat x00 m)) Li R1) as (o1 & Sx).
    { rewrite app_assoc, blen_app. unfold PL.blen at 2. unfold ReqLineStep.zs. rewrite length_map, repeat_length. lia. }
    destruct (accepted_len K R0 q (IVNgxCaller.St (PEnd (EAcc (BSC.l_w c0 ++ z0 ++ enc (repeat x00 m)) (BSC.l_d c0 + BSC.l_p c0 + BSC.l_rest c0)%Z o1)) rq lh tr) u a c (concat (skipn (S n) os) ++ repeat x00 m) [] U Nc Fq (cstar_trans _ _ _ _ _ _ _ _ _ St Sx) ltac:(do 3 eexists; reflexivity)) as (d1 & H & Co).
    + cbn [c_ph got]. rewrite app_nil_r, (app_assoc _ z0), <- Et. unfold ReqLineStep.zs. rewrite !map_app, <- !app_assoc. reflexivity.
    + do 2 eexists. split; [exact Ea|]. split; [exact H|]. split; [exact Co|]. split; reflexivity.
  - destruct e as [| | | | | | |W pos out|]; try congruence. destruct (accepted_fit K R0 q _ u a c _ z0 U (Su ltac:(do 3 eexists; reflexivity)) Fq St ltac:(do 3 eexists; reflexivity) Et) as (d1 & H & Co).
    do 2 eexists. split; [exact Ea|]. split; [exact H|]. split; [exact Co|]. split; reflexivity.
Qed.
End OF.
