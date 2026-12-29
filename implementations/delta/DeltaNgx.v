(** * IV-XII-A, IV945 and IV946 (file DeltaNgx): what nginx has done only
      grows

    [NgxSpans] says where the requests of nginx are at one state.  Here is
    how this moves, and how far its responses are written:

    - [hand_head] (IV945): when a handler has the request that is still
      read, the header section of its message was taken;
    - [one_grows], [step_one], [reach_on] (IV945): a step appends to what nginx has
      read, finished, answered and written; and in one and the same request
      it goes forward, and a handler that has it keeps it;
    - [texts_out] (IV946): of the responses of nginx, all but the last are
      written to the kernel to their end;
    - [closing_last] (IV946): nothing follows a response that is not to be
      followed by another one.

    [os] are whole messages, of which nginx may have a front part.  Nothing
    here is about HF-X.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxOctets NgxPlace HccWhose HccEarlyRun NgxSpans.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** How far nginx is in the messages: to the end of the last finished one,
    or inside the one it reads. *)
Definition reached (os : list bytes) (j : jst) : nat := match ngx_ip j with Some s => snd s | None => xlen (length (j_lives j)) os end.

Section OF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Klog := (klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Elog := (elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Local Abbreviation Step := (CStep Q.conf_default V Call Disp PCall KR).
Local Abbreviation One := (i1 Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Xstep := (xstep Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true).
Local Abbreviation Xrun := (xrun Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true).

(** ** The responses on the wire (IV946) *)
Lemma texts_klog i E : Klog i E -> texts E = i_wire i ++ pend (i_j i) /\ (pend (i_j i) = [] \/ exists E0 x, E = E0 ++ [x] /\ t_fin x = true /\ length (pend (i_j i)) <= length (t_txt x)) /\
  forall m x, nth_error E m = Some x -> t_fin x = true -> exists b, AnsL (j_lives (i_j i)) (t_no x) b (t_txt x) /\ (b = false -> S m = length E /\ exists o, j_cur (i_j i) = Some o /\ o_sent o = true).
Proof.
  intros R. destruct (brought _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ R) as (j' & L & Sm). pose proof (good _ _ _ _ _ _ _ _ _ _ _ _ L) as G. cbn [i_j i_wire i_test] in G.
  assert (P : pend j' = pend (i_j i)) by (unfold pend; rewrite (sm_out _ _ Sm), (sm_cur _ _ Sm); reflexivity). split; [rewrite <- P; exact (gd_all _ _ _ _ G)|]. split; [rewrite <- P; exact (gd_last _ _ _ _ G)|].
  intros m x N F. destruct (gd_ans _ _ _ _ G m x N F) as (b & A & Q). exists b. split; [exact (proj1 (same_ans _ _ _ _ _ Sm) A)|]. intros B. destruct (Q B) as (La & o & Eo & So & _). split; [exact La|]. exists o. rewrite <- (sm_cur _ _ Sm). auto.
Qed.
Theorem texts_out i E : Elog i E -> exists p, texts E = i_wire i ++ p /\ (p = [] \/ exists E0 x, E = E0 ++ [x] /\ length p <= length (t_txt x)).
Proof.
  intros R. pose proof (beside_inv _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf i E R) as X. unfold EInv in X. destruct (early (i_j i)).
  - destruct X as (o & j' & w' & E' & m & r & u & [L Eo _ Ej _ _ _ Tx _ (_ & W) ->]). destruct (texts_klog _ _ L) as (T & _). cbn [i_j i_wire] in T. rewrite Ej in T. unfold pend in T. cbn [j_out j_cur o_rest app] in T. rewrite app_nil_r in T.
    exists (j_out (i_j i) ++ o_rest o). split; [|right; exists E', (Tev (length (j_lives (i_j i))) true (ngx_text m r)); split; [reflexivity|cbn [t_txt]; rewrite Tx, !length_app; lia]].
    unfold texts in *. rewrite map_app, concat_app, T. cbn [map concat t_txt]. rewrite app_nil_r, W, Tx, <- !app_assoc. reflexivity.
  - destruct (texts_klog _ _ X) as (T & [P|(E0 & x & -> & _ & P)] & _); eexists; (split; [exact T|]); [left; exact P|right; eauto].
Qed.
(** The final responses: for a finished request, or for the one at hand.
    One with [nr_keep r = false] is the last event. *)
Theorem closing_last i E m x : Elog i E -> nth_error E m = Some x -> t_fin x = true -> exists md r, nresp_ok r /\ t_txt x = ngx_text md r /\ (nr_keep r = false -> S m = length E) /\
  ((exists l d, nth_error (j_lives (i_j i)) (t_no x) = Some l /\ Held (l_end l) d /\ md = req_method d) \/ (t_no x = length (j_lives (i_j i)) /\ exists o, j_cur (i_j i) = Some o /\ o_left o = true /\ o_hand o = true /\ Meth (o_req o) md)).
Proof.
  intros R N F. pose proof (beside_inv _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf i E R) as X. unfold EInv in X. destruct (early (i_j i)).
  - destruct X as (o & j' & w' & E' & m0 & r & u & [L Eo (Oh & Ol & _) Ej M Ok _ _ _ _ ->]). apply nth_snoc in N as [N|(-> & ->)].
    + destruct (texts_klog _ _ L) as (_ & _ & A). cbn [i_j] in A. destruct (A m x N F) as (b & (l & d & r1 & El & H & Ok1 & Tx & Kp) & Q). exists (req_method d), r1. split; [exact Ok1|]. split; [exact Tx|]. rewrite Ej in *. cbn [j_lives j_cur] in *. split; [|left; eauto].
      intros K. rewrite K in Kp. destruct (Q (eq_sym Kp)) as (_ & o1 & Eo1 & So). injection Eo1 as <-. discriminate So.
    + exists m0, r. split; [exact Ok|]. split; [reflexivity|]. split; [intros _; rewrite length_app; cbn; lia|]. right. split; [reflexivity|]. exists o. auto.
  - destruct (texts_klog _ _ X) as (_ & _ & A). destruct (A m x N F) as (b & (l & d & r1 & El & H & Ok1 & Tx & Kp) & Q). exists (req_method d), r1. split; [exact Ok1|]. split; [exact Tx|]. split; [|left; eauto]. intros K. rewrite K in Kp. exact (proj1 (Q (eq_sym Kp))).
Qed.

(** ** A step (IV945) *)
Lemma one_grows i E i' E' : One i E i' E' -> (exists L, j_lives (i_j i') = j_lives (i_j i) ++ L) /\ (exists d, j_got (i_j i') = j_got (i_j i) ++ d) /\ (exists w, i_wire i' = i_wire i ++ w) /\ (exists X, E' = E ++ X) /\
  (length (j_lives (i_j i')) = length (j_lives (i_j i)) -> forall o, j_cur (i_j i) = Some o -> o_left o = true ->
    j_cur (i_j i') <> None -> exists o', j_cur (i_j i') = Some o' /\ o_left o' = true /\ o_beg o' = o_beg o /\ (o_hand o = true -> o_hand o' = true) /\ (o_req o' = o_req o \/ Step (o_req o) (o_req o'))).
Proof.
  assert (Nl : forall {A : Type} (l : list A), exists z, l = l ++ z) by (intros A l; exists []; symmetry; apply app_nil_r).
  intros S. destruct S as [j j' t w x E S _|j w o E Eo _ _ _ _]; cbn [i_j i_wire].
  - destruct S as [j j' [j1 j2 S|a s bg s0 tb nx g w1 ls y d]|a s kp bg at0 tb nx out g w1 ls h b m r]; [destruct S|..]; cbn [j_lives j_got j_cur];
      (split; [eauto|]; split; [eauto|]; split; [eauto|]; split; [eauto|]); intros Ln o1 Eo1 Lo1 Nn; try discriminate Eo1; try (rewrite length_app in Ln; cbn in Ln; lia); try (destruct (Nn eq_refl)).
    all: try (injection Eo1 as <-); cbn [o_left o_beg o_hand o_req] in *; try discriminate Lo1; try (eexists; split; [first [reflexivity|eassumption]|]; cbn [o_left o_beg o_hand o_req]; auto; fail).
    eexists. split; [reflexivity|]. cbn [o_left o_beg o_hand o_req]. split; [exact Lo1|]. split; [reflexivity|]. split; [auto|]. right. constructor. assumption.
  - split; [eauto|]. split; [eauto|]. split; [eauto|]. split; [eauto|]. intros _ o1 Eo1 Lo1 _. exists o1. split; [exact Eo1|]. auto 8.
Qed.
(** The object of a request that is not at its end is given up only with
    the connection, or not at all: [XRaw] cannot happen (IV-O419). *)
Theorem step_one x x' : Xrun x -> Xstep x x' -> (x_i x' = x_i x /\ x_e x' = x_e x) \/ One (x_i x) (x_e x) (x_i x') (x_e x').
Proof.
  intros R S. pose proof (proj2 (fields _ _ _ _ _ _ _ _ _ _ _ x R)) as I. destruct S; cbn [x_i x_e]; auto. exfalso.
  unfold FInv, x_j in I. cbn [x_i x_k i_j j_cur o_hand] in I. pose proof (keep_left _ _ I H H0 H1) as Q. discriminate Q.
Qed.
Lemma one_left i E i' E' o : One i E i' E' -> j_cur (i_j i) = Some o -> o_left o = true -> j_cur (i_j i') <> None.
Proof.
  intros S Eo Lo. destruct S as [j j' t w x E S _|j w o1 E Eo1 _ _ _ _]; cbn [i_j] in *; [|congruence].
  destruct S as [j j' [j1 j2 S|a s bg s0 tb nx g w1 ls y d]|a s kp bg at0 tb nx out g w1 ls h b m r]; [destruct S|..]; cbn [j_cur] in *; try discriminate; try congruence; injection Eo as <-; discriminate Lo.
Qed.

(** What was taken for one request object never gets less. *)
Lemma taken_mono i E o o' : Elog i E -> j_cur (i_j i) = Some o -> o_left o = true -> Step (o_req o) (o_req o') -> o_beg o' = o_beg o -> scan (o_req o') <> None -> taken o <= taken o'.
Proof.
  intros R Eo Lo X Eb Sn. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & _ & _ & Cu). rewrite Eo in Cu. destruct Cu as (o1 & Eo1 & A1 & A2 & _ & A3 & _).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ L) as (j & Rj & Sm). rewrite <- (sm_cur _ _ Sm) in Eo1. destruct (beg_form V Call Disp PCall KR IR K0 IRm j o1 Rj Eo1 ltac:(congruence)) as (K & R0 & q & t & Bg & Fq & St & Rl).
  rewrite A1 in Rl. rewrite A3 in Bg. pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ St (at_start _ _ _ _ _ _ R0 q Fq)) as I0.
  destruct (sim_step K Q.conf_default V Call Disp PCall KR _ _ _ I0 Rl X) as (t' & X' & Rl'). pose proof (srel_scan _ _ _ Rl) as S1. pose proof (srel_scan _ _ _ Rl') as S2.
  unfold taken. rewrite Eb, Bg, start_scan, S1, S2. destruct (scan t) as [a|] eqn:Ea; cbn [option_map]; [|lia]. destruct (scan t') as [b|] eqn:Eb'; [|rewrite S2 in Sn; destruct (Sn eq_refl)]. cbn [option_map].
  pose proof (scan_mono Q.conf_default V Call Disp PCall KR _ _ _ _ I0 X' Ea Eb'). lia.
Qed.

(** *** With the messages *)
Variables (os : list bytes) (qs : list request).
Hypotheses (Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs) (Sh : NgxHF.Short (concat os)).
Theorem reach_on i E z i' E' z' : Elog i E -> Elog i' E' -> One i E i' E' -> enc (concat os) = j_got (i_j i) ++ z -> enc (concat os) = j_got (i_j i') ++ z' -> Going (i_j i) -> Going (i_j i') ->
  length (j_lives (i_j i')) = length (j_lives (i_j i)) -> (working (i_j i) = true -> working (i_j i') = true) /\ reached os (i_j i) <= reached os (i_j i').
Proof.
  intros R R' S Ew Ew' Go Go' Ln. destruct (one_grows _ _ _ _ S) as (_ & _ & _ & _ & H). specialize (H Ln). split.
  - unfold working. destruct (j_cur (i_j i)) as [o|] eqn:Eo; [|discriminate]. intros W. apply andb_true_iff in W as (Ho & Lo). destruct (H o eq_refl Lo (one_left _ _ _ _ _ S Eo Lo)) as (o' & -> & Lo' & _ & Hh & _). rewrite Lo', (Hh Ho). reflexivity.
  - pose proof (fun sp => ip_place on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh i E z R Ew Go sp) as P. pose proof (fun sp => ip_place on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh i' E' z' R' Ew' Go' sp) as P'.
    cbv zeta in P, P'. rewrite Ln in P'. unfold reached. rewrite Ln. destruct (ngx_ip (i_j i)) as [sp|] eqn:Ip.
    + destruct (P sp eq_refl) as (_ & F & Lt & _). unfold place in F. cbn [fst] in F. unfold ngx_ip in Ip. destruct (j_cur (i_j i)) as [o|] eqn:Eo; [|discriminate Ip]. destruct (o_left o) eqn:Lo; [|discriminate Ip]. destruct (Nat.eqb_spec (taken o) 0) as [|T0]; [discriminate Ip|].
      destruct (H o eq_refl Lo (one_left _ _ _ _ _ S Eo Lo)) as (o' & Eo' & Lo' & Bg & _ & X). destruct (Go' o' Eo' Lo') as (Sn & _).
      assert (T : taken o <= taken o') by (destruct X as [X|X]; [unfold taken; rewrite X, Bg; lia|exact (taken_mono i E o o' R Eo Lo X Bg Sn)]).
      destruct (ngx_ip (i_j i')) as [sp'|] eqn:Ip'.
      * destruct (P' sp' eq_refl) as (_ & F' & _). unfold place in F'. cbn [fst] in F'. unfold ngx_ip in Ip'. rewrite Eo', Lo' in Ip'. destruct (Nat.eqb_spec (taken o') 0); [discriminate Ip'|]. injection Ip as <-. injection Ip' as <-. cbn [fst snd] in *. lia.
      * exfalso. unfold ngx_ip in Ip'. rewrite Eo', Lo' in Ip'. destruct (Nat.eqb_spec (taken o') 0); [lia|discriminate Ip'].
    + destruct (ngx_ip (i_j i')) as [sp'|]; [|apply le_n]. destruct (P' sp' eq_refl) as (_ & F' & Lt & _). unfold place in F'. cbn [fst] in F'. lia.
Qed.

(** *** The header section of the request at hand *)
Lemma body_out_len c q ls tr more : LI c -> (0 <= BSC.l_rest c)%Z -> (BSC.l_d c + BSC.l_p c + BSC.l_rest c <= PL.blen (BSC.l_w c ++ more))%Z ->
  exists out, CStar Q.conf_default V Call Disp PCall KR (St (PLen c) q ls tr) (St (PEnd (EAcc (BSC.l_w c ++ more) (BSC.l_d c + BSC.l_p c + BSC.l_rest c) out)) q ls tr) /\ (BSC.l_rest c <= Z.of_nat (length out))%Z.
Proof.
  intros (D & P0) R B. set (c1 := BSC.LC (BSC.l_w c ++ more) (BSC.l_d c) (BSC.l_p c) (BSC.l_rest c) (BSC.l_out c)).
  assert (Lb : BSC.blen (BSC.lbuf c1) = (PL.blen (BSC.l_w c ++ more) - BSC.l_d c)%Z). { unfold BSC.lbuf, c1. cbn [BSC.l_w BSC.l_d]. rewrite blen_app in *. pose proof (blen_pos more). change BSC.blen with PL.blen. rewrite blen_skip; rewrite blen_app; lia. }
  assert (S1 : CStar Q.conf_default V Call Disp PCall KR (St (PLen c) q ls tr) (St (PLen c1) q ls tr)) by (apply cstar_one, SLen, BSC.LRead).
  destruct (Z.eq_dec (BSC.l_rest c) 0) as [Z0|N].
  - eexists. split; [eapply cstar_trans; [exact S1|]; rewrite Z0, Z.add_0_r; exact (cstar_one _ _ _ _ _ _ _ _ (SLenEnd _ _ _ _ _ _ c1 q ls tr Z0))|lia].
  - eexists. split.
    + eapply cstar_trans; [exact S1|]. eapply CS1; [apply SLen; apply (BSC.LTake c1 (BSC.l_rest c)); [cbn; lia|rewrite Lb; cbn; lia]|]. cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out c1].
      match goal with |- CStar _ _ _ _ _ _ (St (PLen ?k) _ _ _) _ => pose proof (SLenEnd Q.conf_default V Call Disp PCall KR k q ls tr ltac:(cbn; lia)) as X end.
      cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out] in X. rewrite Z.add_assoc in X. exact (cstar_one _ _ _ _ _ _ _ _ X).
    + cbn [BSC.l_out c1]. rewrite length_app. unfold BSC.seg. rewrite length_firstn, length_skipn. unfold BSC.blen in Lb. cbn [BSC.l_p]. unfold PL.blen in *. lia.
Qed.
(** At its end: the place, and the length of the content. *)
Lemma accepted_end K R0 q s u a c y z W pos out : ReqOctets strict u a c -> NgxHF.Short (u ++ y) -> Q.Fresh q -> Star (start_in K R0 q) s -> c_ph s = PEnd (EAcc W pos out) -> K ++ enc (u ++ y) = got (c_ph s) ++ z ->
  (pos = PL.blen K + Z.of_nat (length u))%Z /\ length out = length (req_body a).
Proof.
  intros U Su Fq St Ac Ew. destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & Rl). pose proof (srel_got _ _ _ Rl) as Gt. rewrite Gt, <- app_assoc in Ew. apply app_inv_head in Ew.
  assert (Ex : u ++ y = xs [u; y]) by (cbn; rewrite app_nil_r; reflexivity). pose proof Su as Su0. rewrite Ex in Su.
  assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR (enc (xs [u; y])) t) by (exists R0, q; split; [exact Fq|]; split; [exact St'|]; exists z; rewrite <- Ex; exact Ew).
  pose proof (sr_ph _ _ _ Rl) as Pr. pose proof (srel_scan _ _ _ Rl) as Sc. unfold scan in Sc at 1. rewrite Ac in Pr, Sc. destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr.
  unfold scan in Sc. rewrite Et in Sc. cbn [option_map] in Sc. injection Sc as Sc. injection Pr as _ _ Eo. destruct (ngx_first_text on V Call Disp PCall KR u a c [y] t W' pos' out' CS U Su Rn Et) as (_ & _ & _ & r & _ & Co).
  destruct (whole_in on V Call Disp PCall KR CS u a c y t W' pos' out' U Su0 ltac:(rewrite Ex; exact Rn) Et) as (Lu & _). split; [lia|].
  pose proof (NgxHF.co_body _ _ Co) as Bo. apply (f_equal (@length _)) in Bo. unfold NgxHF.ngx_reads, NgxHF.ows_free, NgxHF.ngx_request in Bo. cbn [req_body] in Bo. unfold NgxHF.D.bs in Bo. rewrite length_map in Bo. congruence.
Qed.
Theorem hand_head i E z o u a : Elog i E -> enc (concat os) = j_got (i_j i) ++ z -> Going (i_j i) -> j_cur (i_j i) = Some o -> o_left o = true -> o_hand o = true ->
  nth_error os (length (j_lives (i_j i))) = Some u -> nth_error qs (length (j_lives (i_j i))) = Some a -> length u <= taken o + length (req_body a).
Proof.
  intros R Ew Go Eo Lo Ho Eu Ea. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & Cu). destruct (ip_same _ _ Gt Cu) as (_ & Gi). specialize (Gi Go). rewrite <- Gt in Ew. rewrite <- Ls in Eu, Ea.
  rewrite Eo in Cu. destruct Cu as (o' & Eo' & A1 & A2 & A3 & A4 & _). assert (Tk0 : taken o = taken o') by (unfold taken; rewrite A1, A4; reflexivity). rewrite Tk0. rewrite <- A2 in Lo. rewrite <- A3 in Ho. clear R Go Gt Ls Eo A1 A2 A3 A4 Tk0 o i E. rename i' into i, E' into E, o' into o, L into R, Gi into Go, Eo' into Eo.
  set (n := length (j_lives (i_j i))) in *. destruct (os_at os qs Os n u Eu) as (a' & c & Ea' & U). rewrite Ea in Ea'. injection Ea' as <-. pose proof (short_from os Sh n) as Su. rewrite (from_cons os n u Eu) in Su.
  destruct (at_hand on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh i E z o R Ew Eo Lo Go) as (K & R0 & q & d & t & a0 & Eb & Fq & G & Er & _ & Rl & Sa & Tk & _). fold n in Er. rewrite (from_cons os n u Eu) in Er. destruct (Go o Eo Lo) as (Sn & Ct).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo in Iv. pose proof (ob_run _ _ _ _ _ _ _ _ _ _ _ _ Iv) as St. rewrite Eb in St.
  assert (Et : K ++ enc (u ++ concat (skipn (S n) os)) = got (c_ph (o_req o)) ++ z) by (rewrite Er, G, <- !app_assoc; reflexivity).
  pose proof (reader_in V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E o (late_runs _ _ _ _ _ _ _ _ _ _ _ _ _ R) Eo Lo) as Li. pose proof (srel_scan _ _ _ Rl) as Sc. rewrite Sa in Sc. cbn [option_map] in Sc.
  destruct (ob_hand _ _ _ _ _ _ _ _ _ _ _ _ Iv Ho) as (_ & _ & _ & _ & _ & (_ & Ib) & _). rewrite Tk. unfold Counted, scan in Ct, Sn, Sc. destruct (o_req o) as [ph rq lh tr]. cbn [c_ph] in *. destruct ph as [| | | | |c0| |e]; try contradiction.
  - destruct Li as (Li & R1). cbn [got] in Et. injection Sc as Sc. set (m := Z.to_nat (BSC.l_d c0 + BSC.l_p c0 + BSC.l_rest c0 - PL.blen (BSC.l_w c0 ++ z))).
    assert (Lz : (PL.blen (BSC.l_w c0 ++ z) = PL.blen K + Z.of_nat (length (u ++ concat (skipn (S n) os))))%Z) by (rewrite <- Et, blen_app; unfold PL.blen at 2, ReqLineStep.zs; rewrite length_map; reflexivity).
    destruct (body_out_len c0 rq lh tr (z ++ enc (repeat x00 m)) Li R1) as (o1 & Sx & Lo1).
    { rewrite app_assoc, blen_app. unfold PL.blen at 2. unfold ReqLineStep.zs. rewrite length_map, repeat_length. lia. }
    destruct (accepted_end K R0 q _ u a c (concat (skipn (S n) os) ++ repeat x00 m) [] _ _ _ U ltac:(
      pose proof (blen_pos K); unfold NgxHF.Short in *; rewrite app_assoc, length_app, repeat_length; subst m; set (T := (SpecChunked.MAXOFF - 9)%Z) in *; clearbody T; lia) Fq (cstar_trans _ _ _ _ _ _ _ _ _ St Sx) eq_refl) as (H1 & H2); [|lia].
    cbn [c_ph got]. rewrite app_nil_r, (app_assoc _ z), <- Et. unfold ReqLineStep.zs. rewrite !map_app, <- !app_assoc. reflexivity.
  - destruct e as [| | | | | | |W pos out|]; try congruence. injection Sc as Sc. destruct (accepted_end K R0 q _ u a c _ z _ _ _ U Su Fq St eq_refl Et) as (H1 & _). lia.
Qed.
End OF.
