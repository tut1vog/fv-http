(** * IV1282, IV1283 (file JoinLined): a client put before any account of a
      proxy that is [Lined]

    [WholeLined] joins the facts of a client that runs by itself to those of
    nginx before nginx.  That proof looks at the two nginx only through a few
    facts.  Here those few are the premises, so the same proof serves for an
    origin that refuses and for a proxy that refuses, too.

    What is asked of the proxy, at each moment ([JOIN]): the client reads its
    texts ([ClientOwn.Reads], proved for each composition by itself); they are
    in order ([GoodText.Rows]), none is empty, and what was sent is of them;
    its account without the client is [Lined]; what it says was read was put,
    but for what the client writes; and what it read of the client is of the
    texts that the client wrote.

    - [took_is], [paired_is] (IV1282): in one state, what the client took is
      the text of that number of the proxy, and it is for the request that the
      proxy gave it for;
    - [join_lined] (IV1283): along a history, both accounts are [Lined]
      together.

    Nothing is assumed of how the states come about but that the client goes
    on by its own steps.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Server.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn.
From IVPair Require PairInst.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

Lemma octets_some p u q cl : ReqOctets p u q cl -> 0 < len u.
Proof. intros (N & _). destruct u; [now destruct N|cbn; lia]. Qed.

(** ** In one state *)
Section STATE.
Variables (c : ccfg) (t : list xev) (k : cconn) (n : D.st).
Hypotheses (Rd : Reads t k n) (Ro : Rows n) (Tx : exists w, texts (D.s_resp n) = D.s_wire n ++ w) (Fu : PairInst.Full n) (Wt : exists done, c_sent k = done ++ c_wait k).
Local Abbreviation csays := (client_facts c t k).
Local Abbreviation E := (D.s_resp n).
Lemma wire_made : len (c_all k) <= len (D.s_wire n) /\ len (D.s_wire n) <= len (texts E).
Proof. destruct (rr_front _ _ _ Rd) as (v & Q). rewrite Q, length_app. split; [lia|]. destruct Tx as (w & ->). rewrite !length_app, Q, length_app. lia. Qed.
Lemma seen_now : c_in k <> [] -> exists e q os, nth_error E (len (taken_of t)) = Some e /\ c_wait k = q :: os /\ D.e_no e = c_owner k /\ Sees k e q.
Proof. exact (look _ _ _ Rd Ro Tx Wt). Qed.
(** A response of which it has the head only is a proper front part of the
    proxy's text, and the client is right about whether it is final. *)
Lemma half_is a z g fin : Halfway c k a z g fin -> exists e y y1, nth_error E (len (taken_of t)) = Some e /\ D.e_no e = c_owner k /\ fin = D.e_final e /\ a = upto E (len (taken_of t)) /\ z = a + len (c_in k) /\ z = len (c_all k) /\ a < z /\
  D.e_text e = c_in k ++ y1 /\ y <> [] /\ g <> Complete /\ exists q full code, Text (req_method q) full code /\ full = c_in k ++ y.
Proof.
  intros (q & os & v & minor & st & rs & fs & x1 & Ew & Ne & Cs & Hv & _ & Hd & -> & -> & -> & Hg). destruct (seen_now Ne) as (e & q' & os' & Ee & Ew' & No & full & code & Tf & Fe & V). rewrite Ew in Ew'. injection Ew' as <- <-.
  assert (Ps : kpos k + len (c_in k) = len (c_all k)) by (destruct (rr_in _ _ _ Rd) as (u & Al & _); unfold kpos; rewrite Al, length_app; lia).
  destruct V as [(y & Wh & -> & Ey)|(y & y1 & Ny & Ey & Et)].
  - exfalso. rewrite Ey in Cs at 1. destruct (read_whole _ _ _ _ _ Tf y _ Cs) as (r0 & c0 & Q & _). destruct Hv as [Hv|Hv]; rewrite Hv in Q; discriminate Q.
  - exists e, y, y1. split; [exact Ee|]. split; [exact No|]. split; [rewrite Fe, (front_code _ _ _ Tf _ y _ _ _ _ _ Ey Hd); reflexivity|]. split; [exact (pos_is _ _ _ Rd)|]. split; [lia|]. split; [reflexivity|]. split; [destruct (c_in k); [destruct (Ne eq_refl)|cbn in *; lia]|].
    split; [exact Et|]. split; [exact Ny|]. split; [destruct Hg as [(-> & _)|(-> & _)]; discriminate|]. exists q, full, code. auto.
Qed.
(** IV1282 *)
Theorem took_is i a z g fin : csays (Got to_client i a z g fin) -> exists e, nth_error E i = Some e /\ fin = D.e_final e /\ a = upto E i /\ a < z /\ z <= upto E (S i) /\ z <= len (c_all k) /\ (g = Complete -> D.e_upto e = D.Whole /\ z = upto E (S i)) /\ csays (Paired Down i (D.e_no e)).
Proof.
  intros [(-> & j & Tk)|(-> & Hf)].
  - destruct (rr_rows _ _ _ Rd _ _ Tk) as (e & Ee & Wh & Q). injection Q as -> -> -> ->. exists e. split; [exact Ee|]. split; [reflexivity|]. split; [reflexivity|].
    pose proof Fu as Fu'. unfold PairInst.Full in Fu'. rewrite Forall_forall in Fu'. specialize (Fu' _ (nth_error_In _ _ Ee)). rewrite (upto_next _ _ _ Ee) in *.
    split; [destruct (D.e_text e); [destruct (Fu' eq_refl)|cbn; lia]|]. split; [apply le_n|]. split; [|split; [auto|left; do 3 eexists; exact Tk]].
    destruct (rr_in _ _ _ Rd) as (u & Al & Lu). rewrite <- (upto_next _ _ _ Ee), Al, length_app, Lu. assert (i < len (taken_of t)) by (apply nth_error_Some; congruence). pose proof (upto_le E (S i) (len (taken_of t)) ltac:(lia)). lia.
  - destruct (half_is _ _ _ _ Hf) as (e & y & y1 & Ee & No & Ff & Ea & Ez & Ez' & Lz & Et & _ & Ng & _). exists e. split; [exact Ee|]. split; [exact Ff|]. split; [exact Ea|]. split; [exact Lz|]. split; [rewrite (upto_next _ _ _ Ee), Et, length_app; lia|]. split; [lia|]. split; [intros ->; destruct (Ng eq_refl)|].
    right. split; [reflexivity|]. split; [exact No|]. eauto.
Qed.
Theorem paired_is i j : csays (Paired Down i j) -> exists e, nth_error E i = Some e /\ j = D.e_no e.
Proof.
  intros [(a & z & fin & Tk)|(-> & -> & a & z & g & fin & Hf)].
  - destruct (rr_rows _ _ _ Rd _ _ Tk) as (e & Ee & _ & Q). injection Q as -> _ _ _. eauto.
  - destruct (half_is _ _ _ _ Hf) as (e & y & y1 & Ee & No & _). eauto.
Qed.
End STATE.
Lemma proxy_put cd1 cd2 o p r s i e : nth_error (D.s_resp (X.p_n p)) i = Some e -> says cd1 cd2 o p r s (Put to_client i (upto (D.s_resp (X.p_n p)) i) (upto (D.s_resp (X.p_n p)) (S i)) (grade_of (D.e_upto e)) (D.e_final e)) /\ says cd1 cd2 o p r s (Answer Down i (D.e_no e)).
Proof. intros Ee. cbn [says put gave_for]. unfold resp_at. rewrite Ee. auto. Qed.
(** What the client made and wrote stays, and after it closed nothing is added. *)
Definition Client_goes (c : ccfg) (t t' : list xev) (k k' : cconn) : Prop := (t' = t /\ k' = k) \/ exists e, Kstep c e k /\ t' = t ++ [e] /\ k' = kapply e k.
Lemma goes_on_client c t t' k k' : Client_goes c t t' k k' -> (exists x, starts_of t' = starts_of t ++ x) /\ len (c_out k) <= len (c_out k') /\ (c_mode k = MClosed -> c_out k' = c_out k /\ c_mode k' = MClosed).
Proof.
  intros [(-> & ->)|(e & K & -> & ->)]; [split; [exists []; symmetry; apply app_nil_r|auto]|]. destruct (kapply_grows _ _ _ K) as ((x & Ex1) & _ & _ & Cl). split; [rewrite starts_snoc; eauto|]. split; [rewrite Ex1, length_app; lia|exact Cl].
Qed.

(** ** Along an execution *)
Section JOIN.
Variables (c : ccfg) (cd1 cd2 : D.code) (Tr : nat -> list xev) (Kc : nat -> cconn) (Px : nat -> X.pst) (Nt : nat -> bytes) (Os : nat -> D.st) (M : nat).
Local Abbreviation nx k := (X.p_n (Px k)).
Local Abbreviation jsays k := (says cd1 cd2 (c_out (Kc k)) (Px k) (Nt k) (Os k)).
Local Abbreviation csays k := (client_facts c (Tr k) (Kc k)).
Definition Bare_upto (k : nat) (f : cfact) : Prop := k <= M /\ jsays k f.
Definition Join_upto (k : nat) (f : cfact) : Prop := k <= M /\ (jsays k f \/ csays k f).
Local Abbreviation F := Bare_upto.
Local Abbreviation G := Join_upto.
Hypotheses (Ow : forall k, k <= M -> Own (Tr k) (Kc k)) (Gs : forall k, k < M -> Client_goes c (Tr k) (Tr (S k)) (Kc k) (Kc (S k))).
Hypotheses (Rd : forall k, k <= M -> Reads (Tr k) (Kc k) (nx k)) (Ro : forall k, k <= M -> Rows (nx k)) (Tx : forall k, k <= M -> exists w, texts (D.s_resp (nx k)) = D.s_wire (nx k) ++ w) (Fu : forall k, k <= M -> PairInst.Full (nx k)).
Hypothesis Ln : Lined F.
Hypothesis Gp : forall k l i a z g fin, F k (Got l i a z g fin) -> l = from_client \/ exists z', F k (Put l i a z' Complete fin) /\ z <= z' /\ F k (Written l z) /\ (g = Complete -> z = z').
Hypothesis As : forall k i a z g fin, F k (Got from_client i a z g fin) -> exists x, nth_error (starts_of (Tr k)) i = Some x /\ a = snd x /\ a < z /\ z <= a + len (text_at x) /\ z <= len (c_out (Kc k)) /\ fin = true /\ (g = Complete -> z = a + len (text_at x)).
Lemma client_along k k' : k <= k' -> k' <= M -> (exists x, starts_of (Tr k') = starts_of (Tr k) ++ x) /\ len (c_out (Kc k)) <= len (c_out (Kc k')) /\ (c_mode (Kc k) = MClosed -> c_out (Kc k') = c_out (Kc k) /\ c_mode (Kc k') = MClosed).
Proof.
  induction 1 as [|k' L IH]; intros B; [split; [exists []; symmetry; apply app_nil_r|auto]|]. destruct (IH ltac:(lia)) as ((x & A1) & A2 & A3). destruct (goes_on_client _ _ _ _ _ (Gs k' ltac:(lia))) as ((y & B1) & B2 & B3).
  split; [exists (x ++ y); rewrite B1, A1, app_assoc; reflexivity|]. split; [lia|]. intros C. destruct (A3 C) as (<- & C1). exact (B3 C1).
Qed.
Lemma starts_last k i x : k <= M -> nth_error (starts_of (Tr k)) i = Some x -> nth_error (starts_of (Tr M)) i = Some x.
Proof. intros L Ei. destruct (client_along k M L (le_n M)) as ((y & ->) & _). exact (more_nth _ _ _ _ (more_app _ _) Ei). Qed.
Lemma took k : k <= M -> forall i a z g fin, csays k (Got to_client i a z g fin) -> exists e, nth_error (D.s_resp (nx k)) i = Some e /\ fin = D.e_final e /\ a = upto (D.s_resp (nx k)) i /\ a < z /\ z <= upto (D.s_resp (nx k)) (S i) /\ z <= len (c_all (Kc k)) /\ (g = Complete -> D.e_upto e = D.Whole /\ z = upto (D.s_resp (nx k)) (S i)) /\ csays k (Paired Down i (D.e_no e)).
Proof. intros L. exact (took_is c _ _ _ (Rd k L) (Ro k L) (Tx k L) (Fu k L) (ow_waits _ _ (Ow k L))). Qed.

(** *** Whose fact it is *)
Lemma put_whose k l i a z g fin : G k (Put l i a z g fin) -> F k (Put l i a z g fin) /\ l <> from_client \/ l = from_client /\ g = Complete /\ fin = true /\ k <= M /\ exists x, nth_error (starts_of (Tr M)) i = Some x /\ a = snd x /\ z = a + len (text_at x).
Proof.
  intros (K & [J|C]).
  - left. split; [split; [exact K|exact J]|]. intros ->. discriminate J.
  - right. cbn [client_facts] in C. destruct l as [[|u] []]; try contradiction. destruct C as (-> & -> & x & Ei & Q). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact K|]. exists x. split; [exact (starts_last k i x K Ei)|exact Q].
Qed.
Lemma put_client k i x : k <= M -> nth_error (starts_of (Tr k)) i = Some x -> G k (Put from_client i (snd x) (snd x + len (text_at x)) Complete true).
Proof. intros K Ei. split; [exact K|]. right. cbn. eauto 7. Qed.
Lemma lift k f : F k f -> G k f. Proof. intros (K & J). split; [exact K|left; exact J]. Qed.
Lemma written_whose k l n : G k (Written l n) -> F k (Written l n) /\ l <> from_client \/ l = from_client /\ k <= M /\ n <= len (c_out (Kc k)).
Proof.
  intros (K & W). destruct l as [[|u] []]; destruct W as [W|W]; try contradiction W; try (left; split; [split; [exact K|exact W]|discriminate]); right; (split; [reflexivity|]); (split; [exact K|]); [|exact W].
  exact W.
Qed.
Lemma shuts_whose k l : G k (Shuts l) -> F k (Shuts l) /\ l <> from_client \/ l = from_client /\ c_mode (Kc k) = MClosed.
Proof. intros (K & W). destruct l as [[|u] []]; destruct W as [W|W]; try contradiction W; try discriminate W; try (left; split; [split; [exact K|exact W]|discriminate]). right. auto. Qed.
Lemma answer_whose k d i j : G k (Answer d i j) -> F k (Answer d i j). Proof. intros (K & [J|[]]). split; assumption. Qed.
Lemma source_whose k i u m : G k (Source i u m) -> F k (Source i u m). Proof. intros (K & [J|[]]). split; assumption. Qed.
Lemma behalf_whose k u j n : G k (Behalf u j n) -> F k (Behalf u j n). Proof. intros (K & [J|[]]). split; assumption. Qed.
Lemma apart_starts i m x y : i < m -> nth_error (starts_of (Tr M)) i = Some x -> nth_error (starts_of (Tr M)) m = Some y -> snd x + len (text_at x) <= snd y.
Proof.
  intros L Ei Em. pose proof (ow_place _ _ (Ow M (le_n M))) as Pl. rewrite (Pl _ _ Ei), (Pl _ _ Em). set (l := starts_of (Tr M)) in *.
  replace m with (S i + (m - S i)) by lia. rewrite <- (firstn_skipn (S i) (firstn (S i + (m - S i)) l)), firstn_firstn, Nat.min_l, (NgxFacts.firstn_snoc _ _ _ Ei) by lia. rewrite !map_app, !concat_app, !length_app. cbn. rewrite app_nil_r. lia.
Qed.
(** Each message that was got was put, whoever got it. *)
Lemma got_was_put k l i a z g fin : G k (Got l i a z g fin) -> exists z' g', G k (Put l i a z' g' fin) /\ z <= z' /\ G k (Written l z) /\ (g = Complete -> g' = Complete /\ z = z').
Proof.
  intros (K & [J|C]).
  - destruct (Gp _ _ _ _ _ _ _ (conj K J)) as [->|(z' & Pu & L & W & Q)].
    + destruct (As _ _ _ _ _ _ (conj K J)) as (x & Ei & -> & L1 & L2 & L3 & -> & L5). exists (snd x + len (text_at x)), Complete. split; [exact (put_client k i x K Ei)|]. split; [exact L2|]. split; [split; [exact K|right; exact L3]|]. auto.
    + exists z', Complete. split; [exact (lift _ _ Pu)|]. split; [exact L|]. split; [exact (lift _ _ W)|]. auto.
  - destruct l as [[|u] []]; try contradiction C. destruct (took k K _ _ _ _ _ C) as (e & Ee & -> & -> & L1 & L2 & L3 & L4 & _). destruct (proxy_put cd1 cd2 (c_out (Kc k)) (Px k) (Nt k) (Os k) i e Ee) as (Pu & _).
    exists (upto (D.s_resp (nx k)) (S i)), (grade_of (D.e_upto e)). split; [split; [exact K|left; exact Pu]|]. split; [exact L2|]. split; [|intros Q; destruct (L4 Q) as (-> & ->); auto].
    split; [exact K|]. left. cbn [says wrote]. pose proof (wire_made _ _ _ (Rd k K) (Tx k K)) as (W & _). cbv beta in *. lia.
Qed.
(** IV1283 *)
Theorem join_lined : Lined G.
Proof.
  pose proof Ln as L. constructor.
  - intros k k' l i a z g fin a' z' g' fin' P P'. destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & N)|(-> & -> & -> & _ & x & Ei & -> & ->)], (put_whose _ _ _ _ _ _ _ P') as [(Q' & N')|(E' & -> & -> & _ & x' & Ei' & -> & ->)]; try congruence; [|split; congruence]. exact (li_start _ L _ _ _ _ _ _ _ _ _ _ _ _ Q Q').
  - intros k k' l i m a z g fin a' z' g' fin' Li P P'. destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & N)|(-> & -> & -> & _ & x & Ei & -> & ->)], (put_whose _ _ _ _ _ _ _ P') as [(Q' & N')|(E' & -> & -> & _ & x' & Ei' & -> & ->)]; try congruence; [|exact (apart_starts _ _ _ _ Li Ei Ei')]. exact (li_apart _ L _ _ _ _ _ _ _ _ _ _ _ _ _ Li Q Q').
  - intros k l i a z g fin P. destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & _)|(-> & -> & -> & _ & x & Ei & -> & ->)]; [exact (li_some _ L _ _ _ _ _ _ _ Q)|]. pose proof (ow_text _ _ (Ow M (le_n M))) as T. rewrite Forall_forall in T. destruct (T _ (nth_error_In _ _ Ei)) as (cl & O0). apply octets_some in O0. lia.
  - intros k k' l i a z fin a' z' g' fin' P P'. destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & N)|(-> & _ & -> & _ & x & Ei & -> & ->)], (put_whose _ _ _ _ _ _ _ P') as [(Q' & N')|(E' & -> & -> & _ & x' & Ei' & -> & ->)]; try congruence; [exact (li_full _ L _ _ _ _ _ _ _ _ _ _ _ Q Q')|]. assert (x = x') as -> by congruence. split; [apply le_n|discriminate].
  - intros k k' l i a z g fin a' z' fin' (P & Br) P' W. destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & N)|(-> & -> & -> & K & x & Ei & -> & ->)], (put_whose _ _ _ _ _ _ _ P') as [(Q' & N')|(E' & _ & -> & K' & x' & Ei' & -> & ->)]; try congruence.
    + destruct (written_whose _ _ _ W) as [(W0 & _)|(-> & _)]; [|exact (N eq_refl)]. refine (li_broke _ L _ _ _ _ _ _ _ _ _ _ _ _ Q' W0). split; [exact Q|]. destruct Br as [Br|(Sh & Br)]; [left; exact Br|right]. destruct (shuts_whose _ _ Sh) as [(Sh' & _)|(-> & _)]; [|destruct (N eq_refl)]. split; [exact Sh'|]. destruct Br as [Br|Br]; [left; exact Br|right]. intros X0. exact (Br (lift _ _ X0)).
    + assert (x = x') as -> by congruence. destruct Br as [Br|(Sh & [Br|Br])]; try discriminate Br. destruct (shuts_whose _ _ Sh) as [(_ & N)|(_ & Cl)]; [exact (N eq_refl)|]. destruct (written_whose _ _ _ W) as [(_ & N)|(_ & _ & W')]; [exact (N eq_refl)|]. apply Br. split; [exact K|]. right. cbn.
      destruct (Nat.le_ge_cases k k') as [Lk|Lk]; [destruct (client_along k k' Lk K') as (_ & _ & A); destruct (A Cl) as (<- & _); exact W'|destruct (client_along k' k Lk K) as (_ & A & _); lia].
  - intros k l i a z g fin Go. right. destruct (got_was_put _ _ _ _ _ _ _ Go) as (z' & g' & P & Le & W & Q). exists z', g'. auto.
  - intros k k' l i a z g fin i' a' z' g' fin' Ba Go _ _. destruct (got_was_put _ _ _ _ _ _ _ Go) as (z1 & g1 & P & _). destruct (Ba _ _ _ _ _ _ P).
  - intros k k' l i a z g fin a' z' g' fin' Go Go'. destruct (got_was_put _ _ _ _ _ _ _ Go) as (z1 & g1 & P & _), (got_was_put _ _ _ _ _ _ _ Go') as (z2 & g2 & P' & _).
    destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & N)|(-> & -> & -> & _ & x & Ei & -> & ->)], (put_whose _ _ _ _ _ _ _ P') as [(Q' & N')|(E' & -> & -> & _ & x' & Ei' & -> & ->)]; try congruence. exact (proj1 (li_start _ L _ _ _ _ _ _ _ _ _ _ _ _ Q Q')).
  - intros k k' d i j j' A A'. exact (li_answer _ L _ _ _ _ _ _ (answer_whose _ _ _ _ A) (answer_whose _ _ _ _ A')).
  - intros k d i a z g fin P. destruct (put_whose _ _ _ _ _ _ _ P) as [(Q & _)|(E' & _)]; [|discriminate E']. destruct (li_gave _ L _ _ _ _ _ _ _ Q) as (j & A). exists j. exact (lift _ _ A).
  - intros k d i a z g fin (K & [J|C]); [destruct (li_took _ L k d i a z g fin (conj K J)) as (j & A); exists j; exact (lift _ _ A)|]. destruct d as [|u]; [|contradiction C]. destruct (took k K _ _ _ _ _ C) as (e & _ & _ & _ & _ & _ & _ & _ & Pr). exists (D.e_no e). split; [exact K|right; exact Pr].
  - intros k d i j (K & [J|C]); [exact (lift _ _ (li_paired _ L k d i j (conj K J)))|]. destruct d as [|u]; [|contradiction C]. destruct (paired_is c _ _ _ (Rd k K) (Ro k K) (Tx k K) (ow_waits _ _ (Ow k K)) _ _ C) as (e & Ee & ->). split; [exact K|left; exact (proj2 (proxy_put cd1 cd2 (c_out (Kc k)) (Px k) (Nt k) (Os k) i e Ee))].
  - intros k k1 k2 k3 i u m j n n' S A Bh A'. exact (li_chain _ L _ _ _ _ _ _ _ _ _ _ (source_whose _ _ _ _ S) (answer_whose _ _ _ _ A) (behalf_whose _ _ _ _ Bh) (answer_whose _ _ _ _ A')).
  - intros k l n m (K & W) Le. split; [exact K|]. destruct W as [W|W]; [left; exact (proj2 (li_written _ L k l n m (conj K W) Le))|right]. destruct l as [[|u] []]; try contradiction W. cbn in *. lia.
  - intros k l n (K & A). destruct A as [A|A]; [exact (lift _ _ (li_made _ L k l n (conj K A)))|]. split; [exact K|left]. destruct l as [[|u] []]; try contradiction A. cbn [client_facts] in A. cbn [says gen]. pose proof (wire_made _ _ _ (Rd k K) (Tx k K)) as (W1 & W2). cbv beta in *. lia.
Qed.
End JOIN.
