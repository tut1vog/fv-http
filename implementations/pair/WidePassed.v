(** * IV1305, IV1306 (file WidePassed): the client reads what the proxy gave
      it, also where the proxy itself refuses

    The client of RFC 9112 ([FrontRun]) before a proxy that may refuse it and
    an origin that may refuse the proxy.

    - [wide_no_nine] (IV1305): the proxy never reads a request of this client
      in the form of HTTP/0.9.  It is a consequence of what the client writes,
      so [WideTwin.twins] and [WideLined] hold without that premise;
    - [wide_reads] (IV1306): each text that the client is given is one of a
      response to a request that it made, by the method of that request; the
      page of a refusal by the proxy too, also where the request was not read
      to the end of its line.  And the client reads the texts one by one, and
      counts each for the request that the proxy gave it for.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require PassOn RoleRun.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PairFacts Refused RefusedReads BothRefuse.
From IVPair Require Import ClientRun GoodText ClientOwn RefusedFacts RefusedLined JoinLined FrontRun RefusedPassed PageAfter WideTwin WideLined.
From IVPair Require RefusalSeen FrontReads PairInst.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).

(** ** The page, among the texts *)
Lemma hundreds_proxy cd host p : X.prun cd host p -> Hundreds (X.p_n p).
Proof.
  intros R. enough (H : Hundreds (X.p_n p) /\ Rows (X.p_n p)) by exact (proj1 H). induction R as [|p p' R IH S]; [split; [|split]; intros [|i] e E; discriminate E|].
  destruct (XL.pstep_moves _ _ _ _ S) as [->|M]; [exact IH|exact (rows_moves _ _ _ M (XL.px_turns _ _ _ R) IH)].
Qed.
Lemma rows_after cd hostv p p' : After cd hostv p p' -> Rows (X.p_n p').
Proof.
  intros A. pose proof (af_run _ _ _ _ A) as R. destruct (af_page _ _ _ _ A) as (e & E & Pg). destruct (pg_refused _ _ _ Pg) as (o & s2 & z & hd & nine & r & Eo & Lo & So & _). pose proof (XL.px_turns _ _ _ R) as T.
  refine (rows_add _ _ e E _ (whole_before _ o T (hundreds_proxy _ _ _ R) Eo So) (rows_proxy _ _ _ R)). rewrite (nfin_given _ T), (pg_no _ _ _ Pg). unfold XL.given, D.now. rewrite Eo, So, Lo. reflexivity.
Qed.
(** Its text is that of a response to the request that the client made. *)
Lemma page_fine cd hostv p e os qs z : Contracts cd -> X.prun cd (zs hostv) p -> Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs -> octz (concat os) = D.s_got (X.p_n p) ++ z -> Page cd (X.p_n p) e -> Fine qs e.
Proof.
  intros Ct R Os Ew [No Fi Wh _ (o & s2 & y & hd & nine & r & Eo & Lo & _ & Rf & Ok & Cd & Tx)]. destruct (RefusalSeen.page_method cd (zs hostv) p os qs z o Ct R Os Ew Eo Lo s2 y hd nine Rf) as (q & Eq & -> & ->).
  exists q. rewrite No, Fi. split; [exact Eq|]. exists r, []. rewrite app_nil_r, Tx. split; [exact Ok|]. split; [apply no_tunnel; [lia|left; lia]|]. split; [symmetry; exact (refusal_is (req_method q) r)|]. split; [reflexivity|]. rewrite Wh. congruence.
Qed.

Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Definition wide_steps : X.pst -> X.pst -> Prop := W.pwide cd1 (zs hostv).
Local Abbreviation Ws := wide_steps.
Local Abbreviation Os := (refusing_steps cd2).
Local Abbreviation seen := (seen Ws Os).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
Local Abbreviation Jw := (joint (wide_proxy cd1 (zs hostv)) (refusing_origin cd2)).
Variables (h : nat -> seen) (M : nat).
Hypothesis H : front_hist c Ws Os h M.
Definition hj (k : nat) : Jw := f_j (h k).
Local Abbreviation px k := (jo_px (hj k)).
Local Abbreviation nx k := (X.p_n (px k)).
Local Abbreviation tr k := (f_t (h k)).
Local Abbreviation cl k := (f_k (h k)).
Local Abbreviation own k K := (front_owns c Ws Os h M k H K).
Lemma hj_hist : jo_hist (wide_proxy cd1 (zs hostv)) (refusing_origin cd2) Free [] hj M. Proof. exact (front_joint c Ws Os h M H). Qed.
Lemma hj_client k : k <= M -> jo_client (hj k) = c_out (cl k). Proof. intros K. exact (fo_out _ _ _ (own k K)). Qed.
(** The proxy has of the client what the client wrote. *)
Lemma covered k : k <= M -> D.covers_down (nx k) (jo_client (hj k)).
Proof.
  pose proof hj_hist as J. induction k as [|k IH]; intros K.
  - destruct (hi_start _ _ _ _ J) as (p & o & Ip & Io & Cv & E). rewrite E. cbn [jo_px jo_client]. exact Cv.
  - specialize (IH ltac:(lia)). pose proof (hi_step _ _ _ _ J k ltac:(lia)) as S. destruct S as [b p r o x _|b p r o p' _ Cv _|b p r o x _|b p r o o' _ _]; cbn [jo_px jo_client] in *; try exact IH; [|exact Cv].
    destruct IH as ((z & E) & L). split; [exists (z ++ octz x); unfold D.octz in *; rewrite map_app, E, app_assoc; reflexivity|rewrite length_app; lia].
Qed.
Local Abbreviation os k := (map text_at (starts_of (tr k))).
Lemma w_octets k : k <= M -> exists z, octz (concat (os k)) = D.s_got (nx k) ++ z.
Proof. intros K. destruct (covered k K) as ((z & Ez) & _). rewrite (hj_client k K) in Ez. rewrite (ow_line _ _ (fo_own _ _ _ (own k K))). unfold D.octz in *. rewrite map_app, Ez, <- app_assoc. eauto. Qed.
Lemma w_texts k : k <= M -> Forall2 (fun o a => exists b, ReqOctets strict o a b) (os k) (c_sent (cl k)).
Proof. intros K. destruct (own k K) as [_ [_ S T _ _]]. rewrite <- S. clear S. induction T as [|x l Q _ IH]; cbn; constructor; [exact Q|exact IH]. Qed.
(** IV1305 *)
Theorem wide_no_nine k : k <= M -> Prun (px k) -> NoNine (nx k).
Proof. intros K R o v Eo Lo. destruct (w_octets k K) as (z & Ez). exact (RefusalSeen.not_nine cd1 (zs hostv) (px k) (os k) (c_sent (cl k)) z o Ct1 R (w_texts k K) Ez Eo Lo v). Qed.

Section TWIN.
Variables (h1 : nat -> joint (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2)) (M1 : nat) (at_ : nat -> nat).
Hypotheses (T : Twins cd1 cd2 hostv [] hj M h1 M1 at_) (Do : RDom cd1 cd2 hostv Free [] (h1 M1)).
Local Abbreviation bes k K := (be cd1 cd2 hostv [] hj M h1 M1 at_ T k K).
Local Abbreviation runs k K := (run1 cd1 cd2 hostv [] hj M h1 M1 at_ T Do k K).
Lemma dom1 k : k <= M -> RDom cd1 cd2 hostv Free [] (h1 (at_ k)).
Proof. intros K. exact (r_dom_at cd1 cd2 hostv Free [] h1 M1 (tw_hist _ _ _ _ _ _ _ _ _ T) Do (at_ k) (at_in cd1 cd2 hostv [] hj M h1 M1 at_ T k K)). Qed.
Lemma w_rows k : k <= M -> Rows (nx k).
Proof. intros K. destruct (bs_px _ _ _ _ _ (bes k K)) as [(_ & R)|A]; [exact (rows_proxy _ _ _ R)|exact (rows_after _ _ _ _ A)]. Qed.
Lemma w_text k : k <= M -> exists w, texts (D.s_resp (nx k)) = D.s_wire (nx k) ++ w.
Proof. intros K. destruct (bs_px _ _ _ _ _ (bes k K)) as [(_ & R)|A]; [exact (ex_intro _ _ (proj1 (prun_text _ _ _ R)))|exact (ex_intro _ _ (proj1 (af_text _ _ _ _ A)))]. Qed.
Lemma w_full k : k <= M -> PairInst.Full (nx k). Proof. intros K. exact (b_full _ _ _ _ _ (bes k K) (runs k K)). Qed.
Lemma got_same k : k <= M -> D.s_got (nx k) = D.s_got (X.p_n (jo_px (h1 (at_ k)))).
Proof. intros K. destruct (bs_px _ _ _ _ _ (bes k K)) as [(-> & _)|A]; [reflexivity|exact (tw_got _ _ (af_twin _ _ _ _ A))]. Qed.
Lemma w_fine_step k : S k <= M -> c_sent (cl (S k)) = c_sent (cl k) -> os (S k) = os k -> AllFine (c_sent (cl k)) (nx k) -> wide_steps (px k) (px (S k)) -> AllFine (c_sent (cl k)) (nx (S k)).
Proof.
  intros K Es Eo Al St. pose proof (w_texts k ltac:(lia)) as Tx. destruct (w_octets k ltac:(lia)) as (z & Oz). pose proof (w_octets (S k) K) as (z' & Oz'). rewrite Eo in Oz'.
  destruct (bs_px _ _ _ _ _ (bes k ltac:(lia))) as [(Ep & R)|A].
  - destruct (refuse_or cd1 hostv _ _ R (wide_no_nine k ltac:(lia) R) St) as [P|A].
    + destruct (bs_px _ _ _ _ _ (bes (S k) K)) as [(Ep' & _)|A']; [|destruct (old_open cd1 hostv _ (X.PRS _ _ _ _ R P) (proj1 (af_ref _ _ _ _ A')))].
      rewrite <- Ep in Oz, P, Al. rewrite <- Ep' in Oz', P. rewrite <- Ep'. exact (r_fine_step cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex _ _ Tx _ _ z (dom1 k ltac:(lia)) (dom1 (S k) K) Oz (ex_intro _ _ Oz') P Al).
    + destruct (af_page _ _ _ _ A) as (e & Er & Pg). intros i x E. rewrite Er in E. destruct (Nat.lt_ge_cases i (len (D.s_resp (nx k)))) as [L|L]; [rewrite nth_error_app1 in E by exact L; exact (Al _ _ E)|]. rewrite nth_error_app2 in E by exact L. destruct (i - _) as [|n]; [|destruct n; discriminate E]. injection E as <-.
      exact (page_fine cd1 hostv _ e _ _ z Ct1 R Tx Oz Pg).
  - destruct (W.refusal_stays _ _ _ _ St (af_ref _ _ _ _ A)) as (_ & _ & F & _). unfold AllFine. rewrite (NR.fr_resp _ _ F). exact Al.
Qed.
(** IV1306 *)
Theorem wide_reads k : k <= M -> Reads (tr k) (cl k) (nx k).
Proof.
  induction k as [|k IH]; intros K.
  - destruct (hi_start _ _ _ _ H) as (A & B & (p & o & Ip & _ & _ & E)). cbn in Ip. subst p. unfold hj. rewrite A, B, E. cbn [jo_px X.p_n X.p0]. split; try discriminate; try reflexivity; try contradiction.
    + exists []. reflexivity.
    + exact (fine_start _).
    + intros [|i] x Q; discriminate Q.
    + exists []. split; reflexivity.
  - specialize (IH ltac:(lia)). pose proof (hi_step _ _ _ _ H k ltac:(lia)) as S. pose proof (w_shows cd1 cd2 hostv [] hj M hj_hist wide_no_nine h1 M1 at_ T k ltac:(lia)) as Sh. pose proof (w_fine_step k K) as Fs. pose proof (w_rows k ltac:(lia)) as Ro. pose proof (w_text k ltac:(lia)) as Tx. pose proof (ow_waits _ _ (fo_own _ _ _ (own k ltac:(lia)))) as Wt. unfold hj in *.
    destruct S as [e k' Kst Bg Fr|j' S]; cbn [f_t f_k f_j] in *; [exact (reads_client c _ _ _ e IH Ro Tx Wt Kst Bg)|].
    refine (reads_server _ _ _ _ (sh_resp _ _ Sh) (sh_wire _ _ Sh) _ IH). specialize (Fs eq_refl eq_refl (rr_fine _ _ _ IH)). destruct S as [b p r o x []|b p r o p' P _ _|b p r o x _|b p r o o' _ _]; cbn [jo_px] in *; try exact (rr_fine _ _ _ IH). exact (Fs P).
Qed.
(** What the proxy took for a request is of the text with that number. *)
Lemma w_asked k i a z g fin : k <= M -> req_at cd1 (nx k) i = Some (a, z, g, fin) ->
  exists x, nth_error (starts_of (tr k)) i = Some x /\ a = snd x /\ a < z /\ z <= a + len (text_at x) /\ z <= len (c_out (cl k)) /\ fin = true /\ (g = Complete -> z = a + len (text_at x)).
Proof.
  intros K Gt. destruct (b_got cd1 cd2 hostv _ _ (bes k K) from_client i a z g fin Gt) as (g0 & G0 & Eg). change (req_at cd1 (X.p_n (jo_px (h1 (at_ k)))) i = Some (a, z, g0, fin)) in G0.
  destruct (w_octets k K) as (z0 & Oz). destruct (covered k K) as ((z1 & Ez) & _). rewrite (hj_client k K) in Ez. rewrite (got_same k K) in Oz, Ez. pose proof (ow_place _ _ (fo_own _ _ _ (own k K))) as Pl.
  destruct (FrontReads.span_in cd1 (zs hostv) _ _ _ z0 Ct1 (runs k K) (w_texts k K) Oz i a z g0 fin G0) as (u & Eu & Ea & L1 & L2 & L3 & L4 & L5).
  rewrite nth_error_map in Eu. destruct (nth_error (starts_of (tr k)) i) as [x|] eqn:Exx; [|discriminate Eu]. injection Eu as <-. exists x. split; [reflexivity|]. split; [rewrite Ea, firstn_map; symmetry; exact (Pl _ _ Exx)|]. split; [exact L1|]. split; [exact L2|]. split; [|auto].
  apply (f_equal (@length _)) in Ez. unfold D.octz in Ez. rewrite length_map, length_app in Ez. rewrite Ez. lia.
Qed.
End TWIN.
End FRONT.
