(** * IV1222, IV1223 (file WholeLined): the facts of the client, the proxy and
      the origin satisfy the conditions of [PairLined.Lined]

    [ClientRun.Upto_w h M k f]: at the moment [k] of the execution, [f] is so,
    by the account of the two nginx ([PairFacts.jsays]) or by that of the
    client ([ClientRun.client_facts]).  Neither account looks into the other.

    - [took_is], [paired_is] (IV1222): each message that the client took, in
      part or whole, is the text of that number of the proxy; and the request
      that it counted it for is the one that the proxy answered with it;
    - [asked_is]: each request that the proxy took, in part or whole, is the
      one of that number that the client made;
    - [whole_lined] (IV1223): both accounts together are [Lined].  So a line
      of which only the reader was known has its writer now, and the other
      way about.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Server.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require RoleRun.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn.
From IVPair Require PairInst FrontReads PairCover.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

Lemma octets_some p u q cl : ReqOctets p u q cl -> 0 < len u.
Proof. intros (N & _). destruct u; [now destruct N|cbn; lia]. Qed.

Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Local Abbreviation Joined := (Joined cd1 cd2 hostv).
Local Abbreviation Dom := (Domain_w cd1 cd2 hostv).
Local Abbreviation Nx w := (X.p_n (jo_px (w_j (w : whole)))).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).

(** ** In one state *)
Section STATE.
Variable w : whole.
Hypotheses (Jo : Joined w) (Do : Dom w) (Rd : Reads_w cd1 cd2 hostv w).
Local Abbreviation csays := (client_facts c (w_t w) (w_k w)).
Local Abbreviation E := (D.s_resp (Nx w)).
Lemma wire_made : len (c_all (w_k w)) <= len (D.s_wire (Nx w)) /\ len (D.s_wire (Nx w)) <= len (texts E).
Proof. destruct (rr_front _ _ _ Rd) as (v & Q). rewrite Q, length_app. split; [lia|]. rewrite (XF.px_text _ _ _ (dom_proxy _ _ _ _ Do)), !length_app, Q, length_app. lia. Qed.
Lemma seen_now : c_in (w_k w) <> [] -> exists e q os, nth_error E (len (taken_of (w_t w))) = Some e /\ c_wait (w_k w) = q :: os /\ D.e_no e = c_owner (w_k w) /\ Sees (w_k w) e q.
Proof. exact (look _ _ _ Rd (rows_proxy _ _ _ (dom_proxy _ _ _ _ Do)) (ex_intro _ _ (XF.px_text _ _ _ (dom_proxy _ _ _ _ Do))) (ow_waits _ _ (jn_own _ _ _ _ Jo))). Qed.
(** A response of which it has the head only is a proper front part of the
    proxy's text, and the client is right about whether it is final. *)
Lemma half_is a z g fin : Halfway c (w_k w) a z g fin -> exists e y y1, nth_error E (len (taken_of (w_t w))) = Some e /\ D.e_no e = c_owner (w_k w) /\ fin = D.e_final e /\ a = upto E (len (taken_of (w_t w))) /\ z = a + len (c_in (w_k w)) /\ z = len (c_all (w_k w)) /\ a < z /\
  D.e_text e = c_in (w_k w) ++ y1 /\ y <> [] /\ g <> Complete /\ exists q full code, Text (req_method q) full code /\ full = c_in (w_k w) ++ y.
Proof.
  intros (q & os & v & minor & st & rs & fs & x1 & Ew & Ne & Cs & Hv & _ & Hd & -> & -> & -> & Hg). destruct (seen_now Ne) as (e & q' & os' & Ee & Ew' & No & full & code & Tf & Fe & V). rewrite Ew in Ew'. injection Ew' as <- <-.
  assert (Ps : kpos (w_k w) + len (c_in (w_k w)) = len (c_all (w_k w))) by (destruct (rr_in _ _ _ Rd) as (u & Al & _); unfold kpos; rewrite Al, length_app; lia).
  destruct V as [(y & Wh & -> & Ey)|(y & y1 & Ny & Ey & Et)].
  - exfalso. rewrite Ey in Cs at 1. destruct (read_whole _ _ _ _ _ Tf y _ Cs) as (r0 & c0 & Q & _). destruct Hv as [Hv|Hv]; rewrite Hv in Q; discriminate Q.
  - exists e, y, y1. split; [exact Ee|]. split; [exact No|]. split; [rewrite Fe, (front_code _ _ _ Tf _ y _ _ _ _ _ Ey Hd); reflexivity|]. split; [exact (pos_is _ _ _ Rd)|]. split; [lia|]. split; [reflexivity|]. split; [destruct (c_in (w_k w)); [destruct (Ne eq_refl)|cbn in *; lia]|].
    split; [exact Et|]. split; [exact Ny|]. split; [destruct Hg as [(-> & _)|(-> & _)]; discriminate|]. exists q, full, code. auto.
Qed.
(** IV1222 *)
Theorem took_is i a z g fin : csays (Got to_client i a z g fin) -> exists e, nth_error E i = Some e /\ fin = D.e_final e /\ a = upto E i /\ a < z /\ z <= upto E (S i) /\ z <= len (c_all (w_k w)) /\ (g = Complete -> D.e_upto e = D.Whole /\ z = upto E (S i)) /\ csays (Paired Down i (D.e_no e)).
Proof.
  intros [(-> & j & Tk)|(-> & Hf)].
  - destruct (rr_rows _ _ _ Rd _ _ Tk) as (e & Ee & Wh & Q). injection Q as -> -> -> ->. exists e. split; [exact Ee|]. split; [reflexivity|]. split; [reflexivity|].
    pose proof (PairInst.full_proxy _ _ _ (dom_proxy _ _ _ _ Do)) as Fu. unfold PairInst.Full in Fu. rewrite Forall_forall in Fu. specialize (Fu _ (nth_error_In _ _ Ee)). rewrite (upto_next _ _ _ Ee) in *.
    split; [destruct (D.e_text e); [destruct (Fu eq_refl)|cbn; lia]|]. split; [apply le_n|]. split; [|split; [auto|left; do 3 eexists; exact Tk]].
    destruct (rr_in _ _ _ Rd) as (u & Al & Lu). rewrite <- (upto_next _ _ _ Ee), Al, length_app, Lu. assert (i < len (taken_of (w_t w))) by (apply nth_error_Some; congruence). pose proof (upto_le E (S i) (len (taken_of (w_t w))) ltac:(lia)). lia.
  - destruct (half_is _ _ _ _ Hf) as (e & y & y1 & Ee & No & Ff & Ea & Ez & Ez' & Lz & Et & _ & Ng & _). exists e. split; [exact Ee|]. split; [exact Ff|]. split; [exact Ea|]. split; [exact Lz|]. split; [rewrite (upto_next _ _ _ Ee), Et, length_app; lia|]. split; [lia|]. split; [intros ->; destruct (Ng eq_refl)|].
    right. split; [reflexivity|]. split; [exact No|]. eauto.
Qed.
Theorem paired_is i j : csays (Paired Down i j) -> exists e, nth_error E i = Some e /\ j = D.e_no e.
Proof.
  intros [(a & z & fin & Tk)|(-> & -> & a & z & g & fin & Hf)].
  - destruct (rr_rows _ _ _ Rd _ _ Tk) as (e & Ee & _ & Q). injection Q as -> _ _ _. eauto.
  - destruct (half_is _ _ _ _ Hf) as (e & y & y1 & Ee & No & _). eauto.
Qed.
Lemma proxy_put i e : nth_error E i = Some e -> jsays (w_j w) (Put to_client i (upto E i) (upto E (S i)) (grade_of (D.e_upto e)) (D.e_final e)) /\ jsays (w_j w) (Answer Down i (D.e_no e)).
Proof. intros Ee. unfold PairFacts.jsays. cbn [says put gave_for]. unfold resp_at. rewrite Ee. auto. Qed.
Theorem asked_is i a z g fin : jsays (w_j w) (Got from_client i a z g fin) -> exists x, nth_error (starts_of (w_t w)) i = Some x /\ a = snd x /\ a < z /\ z <= a + len (text_at x) /\ z <= len (c_out (w_k w)) /\ fin = true /\ (g = Complete -> z = a + len (text_at x)).
Proof.
  intros G. destruct (its_octets _ _ _ _ Jo Do) as (z0 & Oz). pose proof Jo as [Jc [Li _ _ Pl _] Sm].
  destruct (FrontReads.span_in cd1 (zs hostv) (jo_px (w_j w)) _ _ z0 Ct1 (dom_proxy _ _ _ _ Do) (its_texts _ _ _ _ Jo) ltac:(rewrite Li; exact (proj2 Do)) Oz Sm i a z g fin G) as (u & Eu & Ea & L1 & L2 & L3 & L4 & L5).
  rewrite nth_error_map in Eu. destruct (nth_error (starts_of (w_t w)) i) as [x|] eqn:Exx; [|discriminate Eu]. injection Eu as <-. exists x. split; [reflexivity|]. split; [rewrite Ea, firstn_map; symmetry; exact (Pl _ _ Exx)|]. split; [exact L1|]. split; [exact L2|]. split; [|auto].
  destruct (RR.nginx_nginx _ _ _ _ _ _ (sized_joined _ _ _ _ _ _ (proj1 (proj1 Do)))) as (((z1 & Ez) & _) & _). cbn [jo_client jo_px] in Ez. rewrite Jc in Ez. apply (f_equal (@length _)) in Ez. unfold D.octz in Ez. rewrite length_map, length_app in Ez. rewrite Ez. lia.
Qed.
End STATE.

(** ** Along an execution *)
Section HISTORY.
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Dom (h M)).
Local Abbreviation F := (Upto cd1 cd2 hostv (fun k => w_j (h k)) M).
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M).
Local Abbreviation csays k := (client_facts c (w_t (h k)) (w_k (h k))).
Lemma jo_k k : k <= M -> Joined (h k). Proof. exact (whole_joined _ _ _ _ h M k H). Qed.
Lemma do_k k : k <= M -> Dom (h k). Proof. exact (domain_all _ _ _ _ h M H Do k). Qed.
Lemma rd_k k : k <= M -> Reads_w cd1 cd2 hostv (h k). Proof. exact (reads_all _ _ _ _ Ct1 Ct2 Nh Ex h M H Do k). Qed.
Lemma pl : Lined F.
Proof. exact (PairInst.pair_lined cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (fun k => w_j (h k)) M (wrun_joint _ _ _ _ h M H) (proj1 Do)). Qed.
(** What the client made and wrote stays, and after it closed nothing is added. *)
Lemma step_client w w' : wstep c cd1 cd2 hostv w w' -> (exists x, starts_of (w_t w') = starts_of (w_t w) ++ x) /\ len (c_out (w_k w)) <= len (c_out (w_k w')) /\ (c_mode (w_k w) = MClosed -> c_out (w_k w') = c_out (w_k w) /\ c_mode (w_k w') = MClosed).
Proof.
  intros S. destruct S as [e k' K _ _|j' _ _]; cbn [w_t w_k]; [|split; [exists []; symmetry; apply app_nil_r|auto]]. destruct (kapply_grows _ _ _ K) as ((x & Ex1) & _ & _ & Cl). split; [rewrite starts_snoc; eauto|]. split; [unfold k'; rewrite Ex1, length_app; lia|exact Cl].
Qed.
Lemma client_along k k' : k <= k' -> k' <= M -> (exists x, starts_of (w_t (h k')) = starts_of (w_t (h k)) ++ x) /\ len (c_out (w_k (h k))) <= len (c_out (w_k (h k'))) /\ (c_mode (w_k (h k)) = MClosed -> c_out (w_k (h k')) = c_out (w_k (h k)) /\ c_mode (w_k (h k')) = MClosed).
Proof.
  induction 1 as [|k' L IH]; intros B; [split; [exists []; symmetry; apply app_nil_r|auto]|]. destruct (IH ltac:(lia)) as ((x & A1) & A2 & A3). destruct (step_client _ _ (hi_step _ _ _ _ H k' ltac:(lia))) as ((y & B1) & B2 & B3).
  split; [exists (x ++ y); rewrite B1, A1, app_assoc; reflexivity|]. split; [lia|]. intros C. destruct (A3 C) as (<- & C1). exact (B3 C1).
Qed.
Lemma starts_last k i x : k <= M -> nth_error (starts_of (w_t (h k))) i = Some x -> nth_error (starts_of (w_t (h M))) i = Some x.
Proof. intros K Ei. destruct (client_along k M K (le_n M)) as ((y & ->) & _). exact (more_nth _ _ _ _ (more_app _ _) Ei). Qed.

(** *** Whose fact it is *)
Lemma put_whose k l i a z g fin : G k (Put l i a z g fin) -> F k (Put l i a z g fin) /\ l <> from_client \/ l = from_client /\ g = Complete /\ fin = true /\ k <= M /\ exists x, nth_error (starts_of (w_t (h M))) i = Some x /\ a = snd x /\ z = a + len (text_at x).
Proof.
  intros (K & [J|C]).
  - left. split; [split; [exact K|exact J]|]. intros ->. discriminate J.
  - right. cbn [client_facts] in C. destruct l as [[|u] []]; try contradiction. destruct C as (-> & -> & x & Ei & Q). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact K|]. exists x. split; [exact (starts_last k i x K Ei)|exact Q].
Qed.
Lemma put_client k i x : k <= M -> nth_error (starts_of (w_t (h k))) i = Some x -> G k (Put from_client i (snd x) (snd x + len (text_at x)) Complete true).
Proof. intros K Ei. split; [exact K|]. right. cbn. eauto 7. Qed.
Lemma lift k f : F k f -> G k f. Proof. intros (K & J). split; [exact K|left; exact J]. Qed.
Lemma written_whose k l n : G k (Written l n) -> F k (Written l n) /\ l <> from_client \/ l = from_client /\ k <= M /\ n <= len (c_out (w_k (h k))).
Proof.
  intros (K & W). destruct l as [[|u] []]; destruct W as [W|W]; try contradiction W; try (left; split; [split; [exact K|exact W]|discriminate]); right; (split; [reflexivity|]); (split; [exact K|]); [|exact W].
  unfold PairFacts.jsays in W. cbn [says wrote] in W. rewrite (jn_out _ _ _ _ (jo_k k K)) in W. exact W.
Qed.
Lemma shuts_whose k l : G k (Shuts l) -> F k (Shuts l) /\ l <> from_client \/ l = from_client /\ c_mode (w_k (h k)) = MClosed.
Proof. intros (K & W). destruct l as [[|u] []]; destruct W as [W|W]; try contradiction W; try discriminate W; try (left; split; [split; [exact K|exact W]|discriminate]). right. auto. Qed.
Lemma answer_whose k d i j : G k (Answer d i j) -> F k (Answer d i j). Proof. intros (K & [J|[]]). split; assumption. Qed.
Lemma source_whose k i u m : G k (Source i u m) -> F k (Source i u m). Proof. intros (K & [J|[]]). split; assumption. Qed.
Lemma behalf_whose k u j n : G k (Behalf u j n) -> F k (Behalf u j n). Proof. intros (K & [J|[]]). split; assumption. Qed.
Lemma apart_starts i m x y : i < m -> nth_error (starts_of (w_t (h M))) i = Some x -> nth_error (starts_of (w_t (h M))) m = Some y -> snd x + len (text_at x) <= snd y.
Proof.
  intros L Ei Em. pose proof (ow_place _ _ (jn_own _ _ _ _ (jo_k M (le_n M)))) as Pl. rewrite (Pl _ _ Ei), (Pl _ _ Em). set (l := starts_of (w_t (h M))) in *.
  replace m with (S i + (m - S i)) by lia. rewrite <- (firstn_skipn (S i) (firstn (S i + (m - S i)) l)), firstn_firstn, Nat.min_l, (NgxFacts.firstn_snoc _ _ _ Ei) by lia. rewrite !map_app, !concat_app, !length_app. cbn. rewrite app_nil_r. lia.
Qed.
(** Each message that was got was put, whoever got it. *)
Lemma got_was_put k l i a z g fin : G k (Got l i a z g fin) -> exists z' g', G k (Put l i a z' g' fin) /\ a < z /\ z <= z' /\ G k (Written l z) /\ (g = Complete -> g' = Complete /\ z = z').
Proof.
  intros (K & [J|C]).
  - destruct (PairInst.got_put cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (w_j (h k)) l i a z g fin (proj1 (do_k k K)) J) as [->|(z' & P & L & W & Q)].
    + destruct (asked_is _ (jo_k k K) (do_k k K) _ _ _ _ _ J) as (x & Ei & -> & L1 & L2 & L3 & -> & L5). exists (snd x + len (text_at x)), Complete. split; [exact (put_client k i x K Ei)|]. split; [exact L1|]. split; [exact L2|]. split; [split; [exact K|right; exact L3]|]. auto.
    + exists z', Complete. split; [split; [exact K|left; exact P]|]. split; [exact (PairCover.got_nonempty cd1 cd2 hostv Free [] Ct1 Ct2 (w_j (h k)) l i a z g fin (proj1 (do_k k K)) J)|]. split; [exact L|]. split; [split; [exact K|left; exact W]|]. auto.
  - destruct l as [[|u] []]; try contradiction C. destruct (took_is _ (jo_k k K) (do_k k K) (rd_k k K) _ _ _ _ _ C) as (e & Ee & -> & -> & L1 & L2 & L3 & L4 & _). destruct (proxy_put (h k) i e Ee) as (P & _).
    exists (upto (D.s_resp (Nx (h k))) (S i)), (grade_of (D.e_upto e)). split; [split; [exact K|left; exact P]|]. split; [exact L1|]. split; [exact L2|]. split; [|intros Q; destruct (L4 Q) as (-> & ->); auto].
    split; [exact K|]. left. unfold PairFacts.jsays. cbn [says wrote]. pose proof (wire_made _ (do_k k K) (rd_k k K)) as (W & _). cbv beta in *. lia.
Qed.
(** IV1223 *)
Theorem whole_lined : Lined G.
Proof.
  pose proof pl as L. constructor.
  - intros k k' l i a z g fin a' z' g' fin' P P'. destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & N)|(-> & -> & -> & _ & x & Ei & -> & ->)], (put_whose _ _ _ _ _ _ _ P') as [(Q' & N')|(E' & -> & -> & _ & x' & Ei' & -> & ->)]; try congruence; [|split; congruence]. exact (li_start _ L _ _ _ _ _ _ _ _ _ _ _ _ Q Q').
  - intros k k' l i m a z g fin a' z' g' fin' Li P P'. destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & N)|(-> & -> & -> & _ & x & Ei & -> & ->)], (put_whose _ _ _ _ _ _ _ P') as [(Q' & N')|(E' & -> & -> & _ & x' & Ei' & -> & ->)]; try congruence; [|exact (apart_starts _ _ _ _ Li Ei Ei')]. exact (li_apart _ L _ _ _ _ _ _ _ _ _ _ _ _ _ Li Q Q').
  - intros k l i a z g fin P. destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & _)|(-> & -> & -> & _ & x & Ei & -> & ->)]; [exact (li_some _ L _ _ _ _ _ _ _ Q)|]. pose proof (ow_text _ _ (jn_own _ _ _ _ (jo_k M (le_n M)))) as T. rewrite Forall_forall in T. destruct (T _ (nth_error_In _ _ Ei)) as (cl & O0). apply octets_some in O0. lia.
  - intros k k' l i a z fin a' z' g' fin' P P'. destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & N)|(-> & _ & -> & _ & x & Ei & -> & ->)], (put_whose _ _ _ _ _ _ _ P') as [(Q' & N')|(E' & -> & -> & _ & x' & Ei' & -> & ->)]; try congruence; [exact (li_full _ L _ _ _ _ _ _ _ _ _ _ _ Q Q')|]. assert (x = x') as -> by congruence. split; [apply le_n|discriminate].
  - intros k k' l i a z g fin a' z' fin' (P & Br) P' W. destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & N)|(-> & -> & -> & K & x & Ei & -> & ->)], (put_whose _ _ _ _ _ _ _ P') as [(Q' & N')|(E' & _ & -> & K' & x' & Ei' & -> & ->)]; try congruence.
    + destruct (written_whose _ _ _ W) as [(W0 & _)|(-> & _)]; [|exact (N eq_refl)]. refine (li_broke _ L _ _ _ _ _ _ _ _ _ _ _ _ Q' W0). split; [exact Q|]. destruct Br as [Br|(Sh & Br)]; [left; exact Br|right]. destruct (shuts_whose _ _ Sh) as [(Sh' & _)|(-> & _)]; [|destruct (N eq_refl)]. split; [exact Sh'|]. destruct Br as [Br|Br]; [left; exact Br|right]. intros X0. exact (Br (lift _ _ X0)).
    + assert (x = x') as -> by congruence. destruct Br as [Br|(Sh & [Br|Br])]; try discriminate Br. destruct (shuts_whose _ _ Sh) as [(_ & N)|(_ & Cl)]; [exact (N eq_refl)|]. destruct (written_whose _ _ _ W) as [(_ & N)|(_ & _ & W')]; [exact (N eq_refl)|]. apply Br. split; [exact K|]. right. cbn.
      destruct (Nat.le_ge_cases k k') as [Lk|Lk]; [destruct (client_along k k' Lk K') as (_ & _ & A); destruct (A Cl) as (<- & _); exact W'|destruct (client_along k' k Lk K) as (_ & A & _); lia].
  - intros k l i a z g fin Go. right. destruct (got_was_put _ _ _ _ _ _ _ Go) as (z' & g' & P & _ & Le & W & Q). exists z', g'. auto.
  - intros k k' l i a z g fin i' a' z' g' fin' Ba Go _ _. destruct (got_was_put _ _ _ _ _ _ _ Go) as (z1 & g1 & P & _). destruct (Ba _ _ _ _ _ _ P).
  - intros k k' l i a z g fin a' z' g' fin' Go Go'. destruct (got_was_put _ _ _ _ _ _ _ Go) as (z1 & g1 & P & _), (got_was_put _ _ _ _ _ _ _ Go') as (z2 & g2 & P' & _).
    destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & N)|(-> & -> & -> & _ & x & Ei & -> & ->)], (put_whose _ _ _ _ _ _ _ P') as [(Q' & N')|(E' & -> & -> & _ & x' & Ei' & -> & ->)]; try congruence. exact (proj1 (li_start _ L _ _ _ _ _ _ _ _ _ _ _ _ Q Q')).
  - intros k k' d i j j' A A'. exact (li_answer _ L _ _ _ _ _ _ (answer_whose _ _ _ _ A) (answer_whose _ _ _ _ A')).
  - intros k d i a z g fin P. destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & _)|(E' & _)]; [|discriminate E']. destruct (li_gave _ L _ _ _ _ _ _ _ Q) as (j & A). exists j. exact (lift _ _ A).
  - intros k d i a z g fin (K & [J|C]); [destruct (li_took _ L k d i a z g fin (conj K J)) as (j & A); exists j; exact (lift _ _ A)|]. destruct d as [|u]; [|contradiction C]. destruct (took_is _ (jo_k k K) (do_k k K) (rd_k k K) _ _ _ _ _ C) as (e & _ & _ & _ & _ & _ & _ & _ & Pr). exists (D.e_no e). split; [exact K|right; exact Pr].
  - intros k d i j (K & [J|C]); [exact (lift _ _ (li_paired _ L k d i j (conj K J)))|]. destruct d as [|u]; [|contradiction C]. destruct (paired_is _ (jo_k k K) (do_k k K) (rd_k k K) _ _ C) as (e & Ee & ->). split; [exact K|left; exact (proj2 (proxy_put (h k) i e Ee))].
  - intros k k1 k2 k3 i u m j n n' S A Bh A'. exact (li_chain _ L _ _ _ _ _ _ _ _ _ _ (source_whose _ _ _ _ S) (answer_whose _ _ _ _ A) (behalf_whose _ _ _ _ Bh) (answer_whose _ _ _ _ A')).
  - intros k l n m (K & W) Le. split; [exact K|]. destruct W as [W|W]; [left; exact (proj2 (li_written _ L k l n m (conj K W) Le))|right]. destruct l as [[|u] []]; try contradiction W. cbn in *. lia.
  - intros k l n (K & A). destruct A as [A|A]; [exact (lift _ _ (li_made _ L k l n (conj K A)))|]. split; [exact K|left]. destruct l as [[|u] []]; try contradiction A. cbn [client_facts] in A. unfold PairFacts.jsays. cbn [says gen]. pose proof (wire_made _ (do_k k K) (rd_k k K)) as (W1 & W2). cbv beta in *. lia.
Qed.
End HISTORY.
End WHOLE.
