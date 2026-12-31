(** * IV1390-IV1392 (file RefusePage): what a page of the proxy is made of

    [RefuseTaken] says of the octets of a response that the proxy made itself
    that nothing was taken from upstream for them.  That is not read off the
    record.  Here is where the values are from instead (IV-F609):

    - [part], [ann_page]: the text of such a response, octet by octet:
      [Fixed], the letters that are the same in each (the version, the
      separators, the names Content-Length and Connection and the value of the
      latter, which is one of two words); [Status], the code and its reason;
      [Counted], the length, worked out from the body; [Field], the other
      fields, as Server, Date and Content-Type, names and values; [Body], the
      body.  [ann_text] (IV1390): with the marks taken off it is the text;
    - [Self]: how such a response comes in.  [st_apart]: the same step, with
      the same page, is there whatever connections to the origin there are
      and whatever came on them.  So no value in it can be a copy of what came
      from upstream; nothing here rests on what is on record;
    - [self_step] (IV1391): each step of the proxy in which such a response
      comes in is one of those, whether it refuses the request, has no
      connection, or gives up on one;
    - [self_page] (IV1392): along an execution of the two, for each response
      that the proxy made itself: its text is a page with those marks; each
      octet of it was made in that one step, and was taken from nothing; it is
      on record as taken from nothing.

    The values of [Field] and [Body] are any that the C code may have; the
    model does not say how it finds them.  So this says that they are not from
    upstream; it does not say that nothing of the request of the client is in
    them.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import H1Ser RSer.
From FvHttp Require TROrigin TRRelay TRLink TRLinks TRMade1 TRPart1 TRLinkReal TRHop TRDesync QARead QABound HFXInst HFXOctets.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD PartRead Refused RefusedReads BothRefuse.
From IVPair Require Import PairLined ClientRun GoodText ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed RefusedWhole PageAfter WideTwin WideLined WidePassed WideWhole ConnSide PledgeSame OneConn OverConn OverText OverNgx PartRun PartSeen PartFull PartText PartConn PartHeld RefuseRun RefuseConn RefuseTurn RefuseFirm RefuseSeen ConnDrawn PartLink RefuseNgx TakenFrom.
From IVPair Require PartWhole.
From IVPair Require Import RefuseTaken.
Module X := DMNgxProxy.NgxProxy.
Module W := DMNgxProxy.NgxProxyWide.
Module NR := DMNginx.NgxRefuse.
Module V := FvHttp.TRPart1.
Module Hp := FvHttp.TRHop.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation to_client := (Line Down ToClient).


(** ** The text of a page *)
Inductive part := Fixed | Status | Counted | Field | Body.
Definition marks (w : part) (t : bytes) : list (byte * part) := map (fun y => (y, w)) t.
Definition ann_line (f : field) : list (byte * part) := marks Field (fst f) ++ marks Fixed [COLON; SP] ++ marks Field (snd f) ++ marks Fixed CRLF_b.
Definition ann_page (nine : bool) (m : bytes) (r : O.resp) : list (byte * part) :=
  if nine then marks Body (O.r_body r) else
  marks Fixed (s_HTTP11 ++ [SP]) ++ marks Status (st_bytes (O.r_code r)) ++ marks Fixed [SP] ++ marks Status (O.r_why r) ++ marks Fixed CRLF_b ++
  flat_map ann_line (O.r_pre r) ++ flat_map (fun f => marks Fixed (fst f ++ [COLON; SP]) ++ marks Counted (snd f) ++ marks Fixed CRLF_b) (O.len_field r) ++ flat_map ann_line (O.r_mid r) ++
  marks Fixed (field_line (O.n_connection, if O.r_keep r then O.v_keep else O.v_close)) ++ flat_map ann_line (O.r_post r) ++ marks Fixed CRLF_b ++ marks Body (O.resp_body m r).
Definition letters (a : list (byte * part)) : bytes := map fst a.
Lemma letters_app a b : letters (a ++ b) = letters a ++ letters b. Proof. apply map_app. Qed.
Lemma letters_marks w t : letters (marks w t) = t. Proof. unfold letters, marks. rewrite map_map. apply map_id. Qed.
Lemma letters_lines (g : field -> list (byte * part)) l : (forall f, letters (g f) = field_line f) -> letters (flat_map g l) = flat_map field_line l.
Proof. intros H. induction l as [|f l IH]; [reflexivity|]. cbn [flat_map]. rewrite letters_app, H, IH. reflexivity. Qed.
(** IV1390 *)
Theorem ann_text nine m r : letters (ann_page nine m r) = if nine then O.r_body r else O.resp_text m r.
Proof.
  unfold ann_page. destruct nine; [apply letters_marks|]. rewrite !letters_app, !letters_marks. rewrite !(letters_lines ann_line) by (intros f; unfold ann_line; rewrite !letters_app, !letters_marks; unfold field_line; reflexivity).
  rewrite (letters_lines _ (O.len_field r)) by (intros f; rewrite !letters_app, !letters_marks, <- !app_assoc; reflexivity).
  unfold O.resp_text, msg_text, O.resp_fields. rewrite !flat_map_app. cbn [flat_map]. rewrite app_nil_r, <- !app_assoc. reflexivity.
Qed.
(** The text of [e] is a page, with these marks. *)
Definition Page_of (e : D.out_ev) (a : list (byte * part)) : Prop := D.e_final e = true /\ D.e_upto e = D.Whole /\ D.e_text e = letters a /\ a <> [] /\ exists nine m r, O.resp_ok r /\ 400 <= O.r_code r /\ a = ann_page nine m r.

(** ** One step *)
Section PROXY.
Variables (cd : D.code) (hostv : bytes).
Local Abbreviation host := (zs hostv).
Local Abbreviation wide := (W.pwide cd host).
Local Abbreviation octs p := (texts (D.s_resp (X.p_n p))).
Record Self (p p' : X.pst) (i : nat) : Prop := mkSelf {
  st_new : i = len (D.s_resp (X.p_n p));
  st_page : exists e a, D.s_resp (X.p_n p') = D.s_resp (X.p_n p) ++ [e] /\ Page_of e a;
  st_made : forall x, octs p' = octs p ++ x -> wide_wrote cd hostv p p' 0 0 (own_ x);
  st_none : drawn p p' = [];
  st_apart : forall cs sr, (forall k, X.tx_on (X.p_tx p) = Some k -> k < len cs) -> exists cs' sr', wide (X.P (X.p_n p) cs (X.p_tx p) sr) (X.P (X.p_n p') cs' (X.p_tx p') sr') }.
Lemma own_page_of n n' : X.own n n' -> exists e a, D.s_resp n' = D.s_resp n ++ [e] /\ Page_of e a.
Proof.
  intros (h & b & m & r & A & Ok & Cd & Tx & _). destruct (XL.answer_at _ _ _ _ _ A) as (y & Er).
  assert (Q : D.s_resp n' = D.s_resp n ++ [D.OutEv (D.now n) true (h ++ b) D.Whole] /\ h <> []) by (destruct A; subst a; cbn [D.s_resp]; auto). destruct Q as (Q & Nh). exists (D.OutEv (D.now n) true (h ++ b) D.Whole), (ann_page false m r). split; [exact Q|]. split; [reflexivity|]. split; [reflexivity|].
  pose proof (ann_text false m r) as T. cbv iota in T. split; [cbn [D.e_text]; congruence|]. split; [|exists false, m, r; auto]. intros Z0. rewrite Z0 in T. rewrite <- Tx in T. destruct h; [exact (Nh eq_refl)|discriminate T].
Qed.
Lemma last_page_of n n' : NR.last cd n n' -> ~ NE.Nine n -> exists e a, D.s_resp n' = D.s_resp n ++ [e] /\ Page_of e a.
Proof.
  intros L Nn. destruct L as [s s2 z hd nine kp bg at0 tb nx out g w t ls E F h b r H1 H2 H3 H4 H5 H6 H7|s v kp bg at0 tb nx out g w t ls E F h b H]; [|exfalso; apply Nn; do 2 eexists; split; [reflexivity|split; [reflexivity|exact H]]].
  eexists _, (ann_page nine (if hd then s_HEAD else []) r). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. assert (T : letters (ann_page nine (if hd then s_HEAD else []) r) = h ++ b) by (rewrite ann_text, H6; reflexivity).
  split; [symmetry; exact T|]. split; [|do 3 eexists; split; [exact H2|split; [lia|reflexivity]]]. intros Z0. rewrite Z0 in T. destruct h; [exact (H7 eq_refl)|discriminate T].
Qed.
Lemma drawn_closed n n' cs k u t t' sr sr' : nth_error cs k = Some u -> drawn (X.P n cs t sr) (X.P n' (X.setn k (X.closed u) cs) t' sr') = [].
Proof.
  intros E. destruct (drawn _ _) as [|(j & y & q) l] eqn:Q; [reflexivity|exfalso]. assert (I : In (j, (y, q)) (drawn (X.P n cs t sr) (X.P n' (X.setn k (X.closed u) cs) t' sr'))) by (rewrite Q; left; reflexivity). apply in_drawn in I. cbn [X.p_cs] in I.
  rewrite (used_set _ _ _ _ _ E) in I. destruct (Nat.eqb_spec j k) as [->|_]; [rewrite (used_is _ _ _ E) in I; cbn in I; lia|lia].
Qed.
(** IV1391 *)
Theorem self_step p p' i : (X.prun cd host p /\ NoNine (X.p_n p)) \/ W.Refusal p -> wide p p' -> ~ In (i, None) (X.p_src p) -> In (i, None) (X.p_src p') -> Self p p' i.
Proof.
  intros H S Old Is. pose proof (at_version _ _ _ H) as V0. assert (New : forall sr j o, In (i, None) (sr ++ [(j, o)]) -> ~ In (i, None) sr -> i = j /\ o = @None (nat * nat)) by (intros sr j o I N; apply in_app_or in I as [I|[I|[]]]; [destruct (N I)|injection I as -> ->; auto]).
  assert (Nv : forall n n', X.pstep cd host n n' -> (forall q, W.ServesNine q -> q = X.p_n n -> False) -> wide n n') by (intros n n' St N; apply W.WBase; [exact St|intros Q; destruct (N _ Q eq_refl)]).
  assert (V1 : forall q, W.ServesNine q -> q = X.p_n p -> False) by (intros q Q ->; exact (V0 Q)).
  destruct S as [s s' S _|n n' cs sr L N|n cs sr a b C Sh _ _ _|n n' cs sr N|n n' cs sr no x p k ca u h d m o1 l c1 fr mk N|n n' cs sr N O|n n' cs sr no x p k ca u N E O|n n' cs sr no x p N O]; try contradiction; cbn [X.p_n X.p_src X.p_cs X.p_tx] in *; try contradiction.
  - pose proof S as S0. destruct S; cbn [X.p_src] in *; try contradiction; try (exfalso; destruct (New _ _ _ Is Old) as (_ & Q); discriminate Q); destruct (New _ _ _ Is Old) as (-> & _); (split; cbn [X.p_n X.p_cs X.p_tx]; [reflexivity|eapply own_page_of; eassumption|intros x0 Ex0; apply VBase; [exact S0|apply WOwn; [left; assumption|exact Ex0]]| |]).
    + apply drawn_same. reflexivity.
    + intros cs2 sr2 _. do 2 eexists. apply Nv; [apply X.POwn; assumption|exact V1].
    + eapply drawn_closed. eassumption.
    + intros cs2 sr2 L. destruct (nth_error cs2 k) as [u2|] eqn:E2; [|apply nth_error_None in E2; specialize (L k eq_refl); lia]. do 2 eexists. apply Nv; [eapply X.PFail; eassumption|exact V1].
    + apply drawn_same. reflexivity.
    + intros cs2 sr2 _. do 2 eexists. apply Nv; [apply X.PNone; assumption|exact V1].
  - destruct (New _ _ _ Is Old) as (-> & _). split; cbn [X.p_n X.p_cs X.p_tx]; [reflexivity|exact (last_page_of _ _ L N)| |apply drawn_same; reflexivity|].
    { destruct (last_page_of _ _ L N) as (e & _ & Er & _). intros x0 Ex0. rewrite Er, NgxFacts.texts_app in Ex0. apply app_inv_head in Ex0. assert (x0 = D.e_text e) as -> by (rewrite <- Ex0; unfold texts; cbn; apply app_nil_r). exact (VPage _ _ _ _ _ _ _ L Er). }
    intros cs2 sr2 _. do 2 eexists. exact (W.WRefuse _ _ _ _ _ _ L N).
Qed.
End PROXY.

(** ** Along an execution of the two *)
Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Local Abbreviation seen := (seen Ws Os).
Local Abbreviation px h k := (jo_px (WidePassed.hj cd1 cd2 hostv h k)).
Local Abbreviation octs h k := (texts (D.s_resp (X.p_n (px h k)))).
Variables (h : nat -> seen) (M : nat).
Hypotheses (H : front_hist c Ws Os h M).
Local Abbreviation px_ k := (px h k).
Local Abbreviation nx k := (X.p_n (px_ k)).
Local Abbreviation Hj := (hj_hist c cd1 cd2 hostv h M H).
Local Abbreviation dom := (domain c cd1 cd2 hostv Ct1 h M H).
Lemma self_moment k i : k <= M -> In (i, None) (X.p_src (px_ k)) -> exists k0, S k0 <= k /\ Self cd1 hostv (px_ k0) (px_ (S k0)) i.
Proof.
  induction k as [|k IH]; intros K I.
  - exfalso. destruct (hi_start _ _ _ _ Hj) as (p & o & Ip & _ & _ & E). rewrite E in I. cbn in *. subst p. destruct I.
  - assert (Dc : {In (i, None) (X.p_src (px_ k))} + {~ In (i, None) (X.p_src (px_ k))}) by (apply in_dec; repeat decide equality). destruct Dc as [I0|No]; [destruct (IH ltac:(lia) I0) as (k0 & L & S0); exists k0; split; [lia|exact S0]|].
    exists k. split; [apply le_n|]. destruct (px_step c cd1 cd2 hostv h M H k ltac:(lia)) as [E|St]; [rewrite E in I; contradiction|]. exact (self_step _ _ _ _ _ (dom k ltac:(lia)) St No I).
Qed.
Lemma resp_stays j k i e : j <= k -> k <= M -> nth_error (D.s_resp (nx j)) i = Some e -> D.e_upto e = D.Whole -> nth_error (D.s_resp (nx k)) i = Some e.
Proof.
  intros L K E W0. induction L as [|k L IH]; [exact E|]. specialize (IH ltac:(lia)). destruct (px_step c cd1 cd2 hostv h M H k ltac:(lia)) as [Q|St]; [rewrite Q; exact IH|].
  pose proof (sh_resp _ _ (wide_shows cd1 hostv _ _ (dom k ltac:(lia)) St)) as [_ Ea _]. destruct (Ea _ _ IH) as (e' & E' & _ & Op). destruct (Op ltac:(rewrite W0; discriminate)) as (-> & _). exact E'.
Qed.
(** IV1392 *)
Theorem self_page i : In (i, None) (X.p_src (px_ M)) -> exists k e a, S k <= M /\ Self cd1 hostv (px_ k) (px_ (S k)) i /\ nth_error (D.s_resp (nx M)) i = Some e /\ Page_of e a /\
  forall j y w, nth_error a j = Some (y, w) -> let p := upto (D.s_resp (nx M)) i + j in nth_error (octs h M) p = Some y /\ Account_b cd1 cd2 hostv h (S k) p 0 0 y Own /\
    taken_b cd1 cd2 hostv h M p = Some [] /\ forall u q, ~ real_took_b c cd1 cd2 hostv h M tt p u tt q.
Proof.
  intros I. destruct (self_moment M i (le_n _) I) as (k & K & S0). pose proof S0 as [Ei (e & a & Er & Pg) Mk Dr _]. pose proof Pg as (_ & Wh & Tx & _).
  assert (Ee : nth_error (D.s_resp (nx (S k))) i = Some e) by (rewrite Er, Ei, nth_error_app2, Nat.sub_diag by apply le_n; reflexivity).
  exists k, e, a. split; [exact K|]. split; [exact S0|]. split; [exact (resp_stays (S k) M i e K (le_n _) Ee Wh)|]. split; [exact Pg|]. intros j y w Aj p.
  assert (Up : upto (D.s_resp (nx M)) i = len (octs h k)).
  { assert (Gen : forall k', S k <= k' -> k' <= M -> upto (D.s_resp (nx k')) i = len (octs h k)).
    { induction 1 as [|k' L IH]; intros K'; [rewrite Er, Ei, upto_more by apply le_n; unfold upto; rewrite firstn_all; reflexivity|]. specialize (IH ltac:(lia)). destruct (px_step c cd1 cd2 hostv h M H k' ltac:(lia)) as [Q|St]; [rewrite Q; exact IH|]. rewrite <- IH.
      pose proof (resp_stays (S k) k' i e L ltac:(lia) Ee Wh) as E1. assert (Q : exists z g fin, resp_at (nx k') i = Some (upto (D.s_resp (nx k')) i, z, g, fin)) by (unfold resp_at; rewrite E1; do 3 eexists; reflexivity). destruct Q as (z & g & fin & Q).
      destruct (sh_long _ _ (wide_shows cd1 hostv _ _ (dom k' ltac:(lia)) St) _ _ _ _ _ Q) as (z' & g' & Q' & _). unfold resp_at in Q'. destruct (nth_error (D.s_resp (nx (S k'))) i); [injection Q' as Q' _ _ _; exact Q'|discriminate Q']. }
    exact (Gen M K (le_n _)). }
  assert (Oc : octs h (S k) = octs h k ++ letters a) by (rewrite Er, NgxFacts.texts_app, <- Tx; f_equal; unfold texts; cbn; apply app_nil_r).
  assert (Lj : j < len a) by (apply nth_error_Some; congruence). assert (Yj : nth_error (own_ (letters a)) j = Some (y, Own)) by (unfold own_, letters; rewrite map_map, nth_error_map, Aj; reflexivity).
  assert (Ac : Account_b cd1 cd2 hostv h (S k) p 0 0 y Own).
  { exists (own_ (letters a)), j. split; [exact (Mk _ Oc)|]. split; [unfold p; rewrite Up; reflexivity|exact Yj]. }
  split; [exact (account_says c cd1 cd2 hostv Ct1 h M H _ _ _ _ _ _ K Ac)|]. split; [exact Ac|]. assert (T : taken_b cd1 cd2 hostv h M p = Some []) by (unfold taken_b; rewrite (account_first c cd1 cd2 hostv Ct1 h M H _ _ _ _ _ _ K Ac); cbn [option_map drawn_b]; rewrite Dr; reflexivity).
  split; [exact T|]. intros u q (_ & k1 & b & y1 & f & q' & K1 & A1 & I1 & _). destruct (took_taken_b c cd1 cd2 hostv Ct1 h M H _ _ _ _ _ _ _ K1 A1 I1) as (l0 & El0 & J). rewrite T in El0. injection El0 as <-. destruct J.
Qed.
End FRONT.
