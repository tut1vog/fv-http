(** * HFX123 (file HXGrowStd): under HF's own rules any content may follow

    What [HXGrow.IS_append] asks is that the response can still be
    completed.  Under HF's rule for responses ([HXReply.sstd]) that is no
    condition on the content:

    - [any_length]: of a response with a length, if one content completes
      it then any other of as many octets does;
    - [any_close]: of one that ends with the connection, any content does.

    So one that has begun, with what it has so far, can go on to each. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFOctets HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QARecv HXWrite HXReply HXPledge HXGrow.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Lemma tail_eq (h h' b : bytes) : h ++ b = h' ++ b -> h = h'.
Proof. apply app_inv_tail. Qed.
Lemma length_swap rp m r h b b' k : field_values s_transfer_encoding (rsp_fields r) = [] -> len b' = len b ->
  RspOctets rp m (h ++ b) (with_body r b) k -> RspOctets rp m (h ++ b') (with_body r b') k.
Proof.
  intros T L O. pose proof (proj2 (O false) []) as R. rewrite app_nil_r in R. unfold with_body in *. inversion R as [x maj minor st rs fs x1 bd tr x2 c0 c1 Hh Mj Bd K E1 E2]; subst.
  destruct r as [ver st0 rs0 fs0 b0 tr0]. cbn in *. subst ver.
  destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (u & Eu & Nu & G).
  assert (Z : b = [] -> RspOctets rp m (h ++ b') (mkResponse (1, minor) st0 rs0 fs0 b' []) k) by (intros ->; destruct b'; [exact O|discriminate L]).
  inversion Bd as [y Tn|y Tn Nb|y Tn Nb Tc Eo|y Tn Nb F1 F2 Eo|y bd0 tr0' y' forced Tn Nb F B0]; subst; try (apply Z; reflexivity); try discriminate.
  inversion B0 as [y1 bd1 tr1 y1' N1|y1 n bd1 y1' N1 N2 N3 N4 N5 E Ln|y1 N1 N2]; subst; [destruct (N1 T)| |apply Z; reflexivity].
  rewrite app_nil_r in *. apply tail_eq in Eu. subst u. destruct (proj1 (rsp_octets rp m (h ++ b') (mkResponse (1, minor) st0 rs0 fs0 b' []) [] k)) as (u & E & W); [|rewrite app_nil_r in E; now subst u].
  econstructor; [exact (G b')|reflexivity| |exact K]. apply (RB_framed _ _ _ _ _ _ _ _ _ _ false); [exact Tn|exact Nb|exact F|]. apply (B_length _ _ _ _ (len b)); auto. now rewrite app_nil_r.
Qed.
Lemma close_swap rp m r h b b' : ByClose rp m (h ++ b) (with_body r b) -> ByClose rp m (h ++ b') (with_body r b').
Proof.
  intros (minor & st & rs & fs & h0 & Hh & Ex & N & E & T & Nb & F). cbn in *. apply tail_eq in Ex. subst h0. destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (u & Eu & Nu & G). apply tail_eq in Eu. subst u.
  exists minor, st, rs, fs, h. cbn. unfold with_body in *. injection E as E1 E2 E3 E4. rewrite E1, E2, E3, E4. repeat split; auto.
Qed.
Lemma no_length_octets rp m r t k : tunnel m (rsp_status r) = false -> no_body m (rsp_status r) = false -> field_values s_transfer_encoding (rsp_fields r) = [] -> field_values s_content_length (rsp_fields r) = [] ->
  ~ RspOctets rp m t r k.
Proof.
  intros Tn Nb T C O. pose proof (proj2 (O false) []) as R. inversion R as [x maj minor st rs fs x1 bd tr x2 c0 c1 Hh Mj Bd K E1 E2]; subst. cbn in *. inversion Bd; subst; try congruence. destruct H1 as [H1|H1]; [exact (H1 T)|exact (H1 C)].
Qed.

Lemma length_body rp m r t b k : field_values s_transfer_encoding (rsp_fields r) = [] -> RspOctets rp m t (with_body r b) k -> len b <= len t.
Proof.
  intros T O. pose proof (proj2 (O false) []) as R. rewrite app_nil_r in R. unfold with_body in *. inversion R as [x maj minor st rs fs x1 bd tr x2 c0 c1 Hh Mj Bd K E1 E2]; subst.
  destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (u & -> & _ & _). rewrite length_app. inversion Bd as [y Tn|y Tn Nb|y Tn Nb Tc Eo|y Tn Nb F1 F2 Eo|y bd0 tr0' y' forced Tn Nb F B0]; subst; cbn; try lia; try discriminate.
  inversion B0; subst; [contradiction|rewrite length_app; lia|cbn; lia].
Qed.

(** One content for another, in all that HF says of a response. *)
Section Swap.
Variables (m : bytes) (r : response) (b b' : bytes).
Hypothesis H1 : forall h k, RspOctets rstrict m (h ++ b) (with_body r b) k -> RspOctets rstrict m (h ++ b') (with_body r b') k.
Hypothesis H2 : forall h, ByClose rstrict m (h ++ b) (with_body r b) -> ByClose rstrict m (h ++ b') (with_body r b').
Lemma cut_swap h : HFXRun.Cut m [with_body r b] [h ++ b] -> HFXRun.Cut m [with_body r b'] [h ++ b'].
Proof.
  intros C. inversion C as [|x u B|x u k1 ws us O C']; subst; [apply Cut_close; exact (H2 _ B)|]. apply (Cut_cons _ _ _ k1); [exact (H1 _ _ O)|constructor].
Qed.
Hypothesis Le : forall h k, RspOctets rstrict m h (with_body r b) k -> len b <= len h.
Lemma wrote_swap up ws w dd k : Wrote m up ws w dd k -> forall pre h, ws = pre ++ [with_body r b] -> w = h ++ b -> Wrote m up (pre ++ [with_body r b']) (h ++ b') dd k.
Proof.
  assert (One : forall pre x, [x] = pre ++ [with_body r b] -> pre = [] /\ x = with_body r b).
  { intros [|y pre] x E; [now injection E|]. injection E as _ E. now destruct pre. }
  assert (Lw : forall ws w dd k, Wrote m up ws w dd k -> forall pre, ws = pre ++ [with_body r b] -> len b <= len w).
  { clear H1 H2. induction 1 as [x u k1 O F U|x u B|x u k0 ws1 w1 dd1 k1 O F N W IH]; intros pre E.
    - destruct (One _ _ E) as (_ & ->). exact (Le _ _ O).
    - destruct (One _ _ E) as (_ & ->). destruct B as (mi & st & rs & fs & h & _ & -> & _). cbn. rewrite length_app. lia.
    - destruct pre as [|y pre]; [injection E as _ ->; destruct (wrote_some _ _ _ _ _ _ W eq_refl)|]. injection E as _ ->. specialize (IH _ eq_refl). rewrite length_app. lia. }
  induction 1 as [x u k1 O F U|x u B|x u k0 ws1 w1 dd1 k1 O F N W IH]; intros pre h E Ew.
  - destruct (One _ _ E) as (-> & ->). subst u. apply W_final; [exact (H1 _ _ O)|exact F|exact U].
  - destruct (One _ _ E) as (-> & ->). subst u. apply W_close. exact (H2 _ B).
  - destruct pre as [|y pre]; [injection E as _ ->; destruct (wrote_some _ _ _ _ _ _ W eq_refl)|]. injection E as -> ->. pose proof (Lw _ _ _ _ W _ eq_refl) as L. assert (Lh : len h + len b = len u + len w1) by (rewrite <- !length_app; congruence).
    assert (Q : exists h', h = u ++ h' /\ w1 = h' ++ b).
    { exists (firstn (len w1 - len b) w1). assert (S : w1 = firstn (len w1 - len b) w1 ++ skipn (len w1 - len b) w1) by (symmetry; apply firstn_skipn).
      assert (S' : skipn (len w1 - len b) w1 = b).
      { apply (f_equal (skipn (len u + (len w1 - len b)))) in Ew. rewrite skipn_app in Ew. rewrite skipn_all2 in Ew by lia. replace (len u + (len w1 - len b) - len u) with (len w1 - len b) in Ew by lia. cbn [app] in Ew. rewrite Ew.
        apply skipn_cut. lia. }
      rewrite S' in S. split; [|exact S]. rewrite S in Ew at 1. rewrite app_assoc in Ew. exact (eq_sym (tail_eq _ _ _ Ew)). }
    destruct Q as (h' & -> & ->). cbn [app]. rewrite <- app_assoc. eapply W_interim; [exact O|exact F|exact N|]. apply IH; reflexivity.
Qed.
Lemma replied_swap a pre h k : amethod a = m -> Replied a (pre ++ [with_body r b]) (h ++ b) k -> Replied a (pre ++ [with_body r b']) (h ++ b') k.
Proof.
  intros A. destruct a as [q|st m0|m0]; cbn in A |- *; rewrite A.
  - intros (dd & W). exists dd. exact (wrote_swap _ _ _ _ _ W _ _ eq_refl eq_refl).
  - intros (x & dd & E & St & W). rewrite <- E in W. pose proof (wrote_swap _ _ _ _ _ W _ _ eq_refl eq_refl) as W'. destruct pre as [|y pre]; [|injection E as _ E; now destruct pre]. injection E as <-. exists (with_body r b'), dd. auto.
  - intros (x & dd & E & St & W). rewrite <- E in W. pose proof (wrote_swap _ _ _ _ _ W _ _ eq_refl eq_refl) as W'. destruct pre as [|y pre]; [|injection E as _ E; now destruct pre]. injection E as <-. exists (with_body r b'), dd. auto.
Qed.
Lemma answer_swap d v a h cl : amethod a = m -> sr_answer (sstd d) v a [(with_body r b, h ++ b)] cl -> sr_answer (sstd d) v a [(with_body r b', h ++ b')] cl.
Proof.
  intros A. cbn. rewrite A, !app_nil_r. intros (C & k & Rp & T & Cl & Du & To & Sy & P). split; [exact (cut_swap _ C)|]. exists k. rewrite last_last in *. unfold Told in *. rewrite last_last in *.
  split; [rewrite app_assoc in *; exact (replied_swap _ _ _ _ A Rp)|]. split; [exact T|]. split; [exact Cl|]. split; [exact Du|]. split; [exact To|]. split; [exact Sy|]. intros X. destruct (P X) as (E & _). discriminate E.
Qed.
Lemma early_swap d v q h cl : req_method q = m -> sr_early (sstd d) v q (with_body r b, h ++ b) cl -> sr_early (sstd d) v q (with_body r b', h ++ b') cl.
Proof.
  intros A. cbn. rewrite A. intros (C & P & k & O & T & I & Cl & X). split; [exact (cut_swap _ C)|]. split; [exact P|]. exists k. split; [exact (H1 _ _ O)|]. split; [exact T|]. split; [exact I|]. split; [exact Cl|].
  intros E. destruct (X E) as (X1 & X2). split; [|exact X2]. unfold Told in *. rewrite last_last in *. exact X1.
Qed.
End Swap.
Definition op_method (op : opening) : bytes := match op_place op with At a => amethod a | Before q _ => req_method q end.
Section Std.
Variables (g : rules) (d : scfg).
Hypotheses (Ans : R_reply g = sstd d) (Lst : lr_early (R_last g) = lr_early lstd).
Lemma completes_swap op u u' : (forall h k, RspOctets rstrict (op_method op) (h ++ op_body op ++ u) (with_body (op_rsp op) (op_body op ++ u)) k -> RspOctets rstrict (op_method op) (h ++ op_body op ++ u') (with_body (op_rsp op) (op_body op ++ u')) k) ->
  (forall h, ByClose rstrict (op_method op) (h ++ op_body op ++ u) (with_body (op_rsp op) (op_body op ++ u)) -> ByClose rstrict (op_method op) (h ++ op_body op ++ u') (with_body (op_rsp op) (op_body op ++ u'))) ->
  (forall h k, RspOctets rstrict (op_method op) h (with_body (op_rsp op) (op_body op ++ u)) k -> len (op_body op ++ u) <= len h) ->
  Fits (op_frame op) (op_cl op) (op_body op ++ u') -> Completes g op u -> Completes g op u'.
Proof.
  intros S1 S2 S3 F (_ & C). split; [exact F|]. unfold op_method in *. destruct (op_place op) as [a|q f]; cbn [op_inst ri_rsp ri_text] in *; unfold op_text in *; rewrite <- app_assoc in *; rewrite Ans in *.
  - exact (answer_swap _ _ _ _ S1 S2 S3 _ _ _ _ _ eq_refl C).
  - destruct C as (C & L). split; [exact (early_swap _ _ _ _ S1 S2 _ _ _ _ _ eq_refl C)|]. rewrite Lst in *. exact L.
Qed.
Theorem any_length op n u u' : op_frame op = FLen n -> field_values s_transfer_encoding (rsp_fields (op_rsp op)) = [] -> len u' = len u -> Completes g op u -> Completes g op u'.
Proof.
  intros Fr T L C. pose proof (proj1 C) as F. rewrite Fr in F. cbn in F. assert (L' : len (op_body op ++ u') = len (op_body op ++ u)) by (rewrite !length_app; lia). apply (completes_swap op u u'); [| | |rewrite Fr; cbn; lia|exact C].
  - intros h k. apply length_swap; assumption.
  - intros h. apply close_swap.
  - intros h k. now apply length_body.
Qed.
Theorem any_close op u u' : op_frame op = FClose -> field_values s_transfer_encoding (rsp_fields (op_rsp op)) = [] -> field_values s_content_length (rsp_fields (op_rsp op)) = [] ->
  tunnel (op_method op) (rsp_status (op_rsp op)) = false -> no_body (op_method op) (rsp_status (op_rsp op)) = false -> Completes g op u -> Completes g op u'.
Proof.
  intros Fr T Cl Tn Nb C. pose proof (proj1 C) as F. rewrite Fr in F. cbn in F. apply (completes_swap op u u'); [| | |rewrite Fr; exact F|exact C].
  - intros h k O. exfalso. revert O. now apply no_length_octets.
  - intros h. apply close_swap.
  - intros h k O. exfalso. revert O. now apply no_length_octets.
Qed.
End Std.
