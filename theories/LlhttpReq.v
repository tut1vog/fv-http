(** * llhttp 9.5.0 and RFC 9112: framing agreement

    [node_req_agree]: whenever llhttp (as Node.js 26.15.0 configures it)
    accepts a request and some RFC profile also accepts the same bytes,
    both read the same method, target, version, field section and body,
    and the next request starts at the same byte.  So every deviation of
    [NodeReq] is accept-versus-reject (or a persistence choice), never a
    different message boundary. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Exec Mono Complete Main Deviation
  HapReqLine HapHeaders Llhttp LlhttpHeaders.
From FvHttp Require HapReq.
Import ListNotations.

(** ** The field section, across profiles *)

Lemma node_det q tlr : forall x fsN r, XFields rfc_hdev node_profile (lpos tlr) x fsN r ->
  forall cur first fs' r', Fields q (lpos tlr) cur first x fs' r' ->
  exists o, flush q (lpos tlr) cur = Some o /\ fs' = o ++ fsN /\ r' = r.
Proof.
  induction 1 as [x x' E | x x1 n r0 fs x' E Hn Hv HX IH | ? ? ? ? ? ? ? ? Hxd _ _ _ _ _ _]; try discriminate Hxd; intros cur first fs' r' HF.
  - pose proof (pline_node_inv tlr x [] x' E) as ->.
    inversion HF as [cur0 first0 x0 x0' o E' Ho | cur0 first0 x0 x1' n' r'' o fs0 x0' E' Hn' Ho _
                    | cur0 first0 x0 x1' n' w r'' o fs0 x0' _ E' Hn' _ _ Ho _
                    | x0 x1' b c fs0 x0' _ E' _ _ | first0 x0 x1' n' r'' b c k fs0 x0' _ E' _ _]; subst;
      destruct (HapReq.pline_any _ _ [] crlf2 x' (Forall_nil _) (or_introl eq_refl) _ _ E') as [Ec Ey]; try discriminate.
    + subst. eexists. split; [eassumption|]. rewrite app_nil_r. auto.
    + destruct n'; discriminate.
    + destruct n', w; discriminate.
  - rewrite xline_rfc in E. assert (Hn0 : matches field_name n) by exact Hn.
    apply name_iff in Hn. apply (value_ok_node tlr) in Hv.
    pose proof (fline_nocrlf n r0 (proj2 Hn) Hv) as Hnc.
    pose proof (pline_node_inv tlr x _ x1 E) as ->.
    change ((if name_kept rfc_hdev n then [(n, vtrim rfc_hdev node_profile (lpos tlr) r0)] else []) ++ fs)
      with ([(n, vtrim rfc_hdev node_profile (lpos tlr) r0)] ++ fs). rewrite vtrim_node.
    inversion HF as [cur0 first0 x0 x0' o E' Ho | cur0 first0 x0 x1' n' r'' o fs0 x0' E' Hn' Ho HF'
                    | cur0 first0 x0 x1' n' w r'' o fs0 x0' _ E' Hn' Hw Hwf Ho HF'
                    | x0 x1' b c fs0 x0' _ E' Hb _ | first0 x0 x1' n' r'' b c k fs0 x0' _ E' Hb _]; subst;
      destruct (HapReq.pline_any _ _ _ crlf2 x1 Hnc (or_introl eq_refl) _ _ E') as [Ec Ey].
    + destruct n; discriminate.
    + subst x1'. destruct (HapReq.colon_split n' r'' n r0 (alpha_ok_sound _ _ _ HapReq.colf_name Hn') (alpha_ok_sound _ _ _ HapReq.colf_name Hn0) Ec) as [-> ->].
      destruct (IH _ _ _ _ HF') as (o' & Ho' & -> & ->). exists o. split; [exact Ho|split; [|reflexivity]].
      simpl in Ho'. rewrite (HapReq.fvalue_vb q _ r0 Hv) in Ho'. destruct (matchb (frule q (lpos tlr)) r0); [|discriminate].
      injection Ho' as <-. reflexivity.
    + exfalso. subst x1'. rewrite app_assoc in Ec.
      assert (Hcw : Forall (fun b => HapReq.colf b = true) (n' ++ w)).
      { apply Forall_app. split; [exact (alpha_ok_sound _ _ _ HapReq.colf_name Hn')|].
        apply Forall_forall. intros b Hb. eapply forallb_forall in Hwf; [|exact Hb].
        unfold HapReq.colf. destruct (byte_eqb b COLON) eqn:Eb; [|reflexivity].
        apply byte_eqb_eq in Eb. subst b. discriminate Hwf. }
      destruct (HapReq.colon_split _ _ _ _ Hcw (alpha_ok_sound _ _ _ HapReq.colf_name Hn0) Ec) as [En _].
      pose proof (alpha_ok_sound _ _ _ token_not_sp_htab Hn0) as Hnw. rewrite <- En in Hnw.
      apply Forall_app in Hnw as [_ Hnw]. destruct w as [|b w]; [congruence|].
      inversion Hnw as [|? ? Hb _]; subst. simpl in Hwf. apply andb_true_iff in Hwf as [Hb' _].
      unfold not_sp_htab in Hb. rewrite Hb' in Hb. discriminate.
    + rewrite (HapReq.name_head_not_ws n r0 b c Hn0 Ec) in Hb. discriminate.
    + rewrite (HapReq.name_head_not_ws n r0 b c Hn0 Ec) in Hb. discriminate.
Qed.

(** ** The request line, backwards *)

Definition crlfb (b : byte) : bool := byte_eqb b CR || byte_eqb b LF.
Definition urlb (b : byte) : bool := rng 33 126 b.
Definition spb (b : byte) : bool := byte_eqb b SP.
Definition proto_ok (q : bytes) : bool := bytes_eqb q s_HTTP || bytes_eqb q s_RTSP || bytes_eqb q s_ICE.

(** What llhttp has consumed in each state. *)
Definition Pre (lead m w1 : bytes) : Prop := all crlfb lead /\ mem m m_all = true /\ ne_all spb w1.

Definition RInv (st : rst) (pre : bytes) : Prop :=
  match st with
  | RStart => all crlfb pre
  | RMeth m => exists lead, pre = lead ++ rev m /\ all crlfb lead
  | RSps m => exists lead w1, pre = lead ++ rev m ++ w1 /\ Pre lead (rev m) w1
  | RUrl m _ u => exists lead w1, pre = lead ++ rev m ++ w1 ++ rev u /\ Pre lead (rev m) w1 /\ ne_all urlb u
  | R09 m u => exists lead w1, pre = lead ++ rev m ++ w1 ++ rev u ++ [CR] /\ Pre lead (rev m) w1 /\ all urlb u
  | RHttpStart m u => exists lead w1 w2, pre = lead ++ rev m ++ w1 ++ rev u ++ w2 /\ Pre lead (rev m) w1 /\
      ne_all urlb u /\ ne_all spb w2
  | RProto m u p => exists lead w1 w2, pre = lead ++ rev m ++ w1 ++ rev u ++ w2 ++ rev p /\ Pre lead (rev m) w1 /\
      ne_all urlb u /\ ne_all spb w2
  | RSlash m u p => exists lead w1 w2, pre = lead ++ rev m ++ w1 ++ rev u ++ w2 ++ rev p /\ Pre lead (rev m) w1 /\
      ne_all urlb u /\ ne_all spb w2 /\ proto_ok (rev p) = true
  | RMajor m u p => exists lead w1 w2, pre = lead ++ rev m ++ w1 ++ rev u ++ w2 ++ rev p ++ [x2f] /\
      Pre lead (rev m) w1 /\ ne_all urlb u /\ ne_all spb w2 /\ proto_ok (rev p) = true
  | RDot m u p maj => exists lead w1 w2 d1, pre = lead ++ rev m ++ w1 ++ rev u ++ w2 ++ rev p ++ [x2f; d1] /\
      Pre lead (rev m) w1 /\ ne_all urlb u /\ ne_all spb w2 /\ proto_ok (rev p) = true /\ is_digit d1 = true /\ maj = dval d1
  | RMinor m u p maj => exists lead w1 w2 d1, pre = lead ++ rev m ++ w1 ++ rev u ++ w2 ++ rev p ++ [x2f; d1; x2e] /\
      Pre lead (rev m) w1 /\ ne_all urlb u /\ ne_all spb w2 /\ proto_ok (rev p) = true /\ is_digit d1 = true /\ maj = dval d1
  | RComplete m u p maj mn => exists lead w1 w2 d1 d2,
      pre = lead ++ rev m ++ w1 ++ rev u ++ w2 ++ rev p ++ [x2f; d1; x2e; d2] /\
      Pre lead (rev m) w1 /\ ne_all urlb u /\ ne_all spb w2 /\ proto_ok (rev p) = true /\
      is_digit d1 = true /\ maj = dval d1 /\ is_digit d2 = true /\ mn = dval d2
  | RCompleteLF m u p maj mn => exists lead w1 w2 d1 d2,
      pre = lead ++ rev m ++ w1 ++ rev u ++ w2 ++ rev p ++ [x2f; d1; x2e; d2; CR] /\
      Pre lead (rev m) w1 /\ ne_all urlb u /\ ne_all spb w2 /\ proto_ok (rev p) = true /\
      is_digit d1 = true /\ maj = dval d1 /\ is_digit d2 = true /\ mn = dval d2
  | RPri _ => True
  end.

(** The line llhttp has read, in RFC terms. *)
Definition LLRL (x m u : bytes) (v : lver) (y : bytes) : Prop :=
  exists lead w1 t, x = lead ++ m ++ w1 ++ u ++ t ++ [CR; LF] ++ y /\ Pre lead m w1 /\ all urlb u /\
    ((v = None /\ t = []) \/
     exists w2 p d1 d2, v = Some (p, dval d1, dval d2) /\ t = w2 ++ p ++ [x2f; d1; x2e; d2] /\ u <> [] /\ ne_all spb w2 /\
       proto_ok p = true /\ is_digit d1 = true /\ is_digit d2 = true).

Lemma ustep_cases m st u c st' : ustep m st u c = RNx st' ->
  (urlb c = true /\ exists s, st' = RUrl m s (c :: u)) \/ (c = SP /\ st' = RHttpStart m u) \/ (c = CR /\ st' = R09 m u).
Proof.
  destruct st; try destruct at_seen; destruct c; intros H; vm_compute in H;
    first [discriminate H
          | injection H as <-; first [left; split; [reflexivity|eexists; reflexivity]
                                   | right; left; split; reflexivity | right; right; split; reflexivity]].
Qed.

Lemma ustep_line m st u c m' u' v : ustep m st u c <> RLine m' u' v.
Proof. destruct st; try destruct at_seen; destruct c; vm_compute; discriminate. Qed.

Lemma proto_step_cases m u p c st' : proto_step m u p c = RNx st' ->
  (st' = RSlash m u (c :: p) /\ proto_ok (rev (c :: p)) = true) \/ st' = RProto m u (c :: p).
Proof.
  unfold proto_step, proto_ok.
  destruct (bytes_eqb (rev (c :: p)) s_HTTP) eqn:E1;
    [destruct (mem (rev m) m_http); [intros H; injection H as <-; left; split; [reflexivity|reflexivity]|discriminate]|].
  destruct (bytes_eqb (rev (c :: p)) s_RTSP) eqn:E2;
    [destruct (mem (rev m) m_rtsp); [intros H; injection H as <-; left; split; [reflexivity|reflexivity]|discriminate]|].
  destruct (bytes_eqb (rev (c :: p)) s_ICE) eqn:E3;
    [destruct (mem (rev m) m_ice); [intros H; injection H as <-; left; split; [reflexivity|reflexivity]|discriminate]|].
  destruct (_ || _ || _); [intros H; injection H as <-; right; reflexivity|discriminate].
Qed.

Lemma proto_step_line m u p c m' u' v : proto_step m u p c <> RLine m' u' v.
Proof.
  unfold proto_step.
  repeat match goal with |- context [if ?e then _ else _] => destruct e end; discriminate.
Qed.

Lemma all_snoc P u c : all P u -> P c = true -> all P (u ++ [c]).
Proof. intros H1 H2. apply all_app. split; [exact H1|constructor; [exact H2|constructor]]. Qed.

Lemma ne_snoc P u c : all P u -> P c = true -> ne_all P (u ++ [c]).
Proof. intros H1 H2. split; [destruct u; discriminate|apply all_snoc; assumption]. Qed.

Lemma all_rev_iff P u : all P (rev u) <-> all P u.
Proof. unfold all. rewrite !Forall_forall. setoid_rewrite <- in_rev. tauto. Qed.

Lemma all_cons_rev P c u : P c = true -> all P u -> all P (c :: u).
Proof. intros. constructor; assumption. Qed.

Ltac app_norm := repeat (rewrite <- ?app_assoc; cbn [rev app]).

Lemma rstep_inv st pre c st' : RInv st pre -> rstep st c = RNx st' -> RInv st' (pre ++ [c]).
Proof.
  destruct st as [|m|m|m s u|m u|m u|m u p|m u p|m u p|m u p maj|m u p maj|m u p maj mn|m u p maj mn|k];
    cbn [RInv rstep]; intros Hi H.
  - destruct (crlfb c) eqn:Ec.
    + unfold crlfb in Ec. rewrite Ec in H. injection H as <-. apply all_snoc; assumption.
    + unfold crlfb in Ec. rewrite Ec in H. destruct (meth_prefix [c]); [|discriminate].
      injection H as <-. cbn [RInv]. exists pre. split; [reflexivity|exact Hi].
  - destruct Hi as (lead & -> & Hl). destruct (byte_eqb c SP) eqn:Ec.
    + destruct (mem (rev m) m_all) eqn:Em; [|discriminate]. injection H as <-. cbn [RInv].
      exists lead, [c]. split; [rewrite app_assoc; reflexivity|]. split; [exact Hl|split; [exact Em|]].
      split; [discriminate|constructor; [exact Ec|constructor]].
    + destruct (meth_prefix (rev (c :: m))); [|discriminate]. injection H as <-. cbn [RInv].
      exists lead. split; [cbn [rev]; rewrite app_assoc; reflexivity|exact Hl].
  - destruct Hi as (lead & w1 & -> & Hp). destruct (byte_eqb c SP) eqn:Ec.
    + injection H as <-. cbn [RInv]. exists lead, (w1 ++ [c]). split; [app_norm; reflexivity|].
      destruct Hp as (Hl & Hm & Hw). split; [exact Hl|split; [exact Hm|apply ne_snoc; [exact (proj2 Hw)|exact Ec]]].
    + destruct (ustep_cases _ _ _ _ _ H) as [(Hc & s' & ->)|[(-> & ->)|(-> & ->)]].
      * cbn [RInv]. exists lead, w1. split; [app_norm; reflexivity|split; [exact Hp|]]. split; [discriminate|constructor; [exact Hc|constructor]].
      * discriminate.
      * cbn [RInv]. exists lead, w1. split; [app_norm; reflexivity|split; [exact Hp|constructor]].
  - destruct Hi as (lead & w1 & -> & Hp & Hu).
    destruct (ustep_cases _ _ _ _ _ H) as [(Hc & s' & ->)|[(-> & ->)|(-> & ->)]].
    + cbn [RInv]. exists lead, w1. split; [app_norm; reflexivity|split; [exact Hp|split; [discriminate|constructor; [exact Hc|exact (proj2 Hu)]]]].
    + cbn [RInv]. exists lead, w1, [SP]. split; [app_norm; reflexivity|split; [exact Hp|split; [exact Hu|]]].
      split; [discriminate|constructor; [reflexivity|constructor]].
    + cbn [RInv]. exists lead, w1. split; [app_norm; reflexivity|split; [exact Hp|exact (proj2 Hu)]].
  - destruct (byte_eqb c LF); discriminate.
  - destruct Hi as (lead & w1 & w2 & -> & Hp & Hu & Hw). destruct (byte_eqb c SP) eqn:Ec.
    + injection H as <-. cbn [RInv]. exists lead, w1, (w2 ++ [c]). split; [app_norm; reflexivity|].
      split; [exact Hp|split; [exact Hu|apply ne_snoc; [exact (proj2 Hw)|exact Ec]]].
    + destruct (proto_step_cases _ _ _ _ _ H) as [(-> & Hpr)| ->].
      * cbn [RInv]. exists lead, w1, w2. split; [app_norm; reflexivity|]. auto.
      * cbn [RInv]. exists lead, w1, w2. split; [app_norm; reflexivity|]. auto.
  - destruct Hi as (lead & w1 & w2 & -> & Hp & Hu & Hw).
    destruct (proto_step_cases _ _ _ _ _ H) as [(-> & Hpr)| ->].
    + cbn [RInv]. exists lead, w1, w2. split; [app_norm; reflexivity|]. auto.
    + cbn [RInv]. exists lead, w1, w2. split; [app_norm; reflexivity|]. auto.
  - destruct Hi as (lead & w1 & w2 & -> & Hp & Hu & Hw & Hpr). destruct (byte_eqb c x2f) eqn:Ec; [|discriminate].
    apply byte_eqb_eq in Ec. subst c. injection H as <-. cbn [RInv]. exists lead, w1, w2.
    split; [app_norm; reflexivity|]. auto.
  - destruct Hi as (lead & w1 & w2 & -> & Hp & Hu & Hw & Hpr). destruct (is_digit c) eqn:Ec; [|discriminate].
    injection H as <-. cbn [RInv]. exists lead, w1, w2, c. split; [app_norm; reflexivity|]. auto 8.
  - destruct Hi as (lead & w1 & w2 & d1 & -> & Hp & Hu & Hw & Hpr & Hd1 & Em). destruct (byte_eqb c x2e) eqn:Ec; [|discriminate].
    apply byte_eqb_eq in Ec. subst c. injection H as <-. cbn [RInv]. exists lead, w1, w2, d1.
    split; [app_norm; reflexivity|]. auto 8.
  - destruct Hi as (lead & w1 & w2 & d1 & -> & Hp & Hu & Hw & Hpr & Hd1 & Em).
    destruct (is_digit c && version_ok maj (dval c)) eqn:Ec; [|discriminate].
    apply andb_true_iff in Ec as [Ec _].
    destruct (bytes_eqb (rev m) s_PRI); injection H as <-; cbn [RInv]; [exact I|].
    exists lead, w1, w2, d1, c. split; [app_norm; reflexivity|]. auto 10.
  - destruct Hi as (lead & w1 & w2 & d1 & d2 & -> & Hp & Hu & Hw & Hpr & Hd1 & Em & Hd2 & En).
    destruct (byte_eqb c CR) eqn:Ec; [|discriminate]. apply byte_eqb_eq in Ec. subst c.
    injection H as <-. cbn [RInv]. exists lead, w1, w2, d1, d2. split; [app_norm; reflexivity|]. auto 10.
  - destruct (byte_eqb c LF); discriminate.
  - destruct (_ && _); [injection H as <-; exact I|discriminate].
Qed.

Lemma rstep_done st pre c m u v y : RInv st pre -> rstep st c = RLine m u v -> LLRL (pre ++ c :: y) (rev m) (rev u) v y.
Proof.
  destruct st as [|m0|m0|m0 s u0|m0 u0|m0 u0|m0 u0 p|m0 u0 p|m0 u0 p|m0 u0 p maj|m0 u0 p maj|m0 u0 p maj mn|m0 u0 p maj mn|k];
    cbn [RInv rstep]; intros Hi H.
  - destruct (_ || _); [discriminate|destruct (meth_prefix [c]); discriminate].
  - destruct (byte_eqb c SP); [destruct (mem _ _); discriminate|destruct (meth_prefix _); discriminate].
  - destruct (byte_eqb c SP); [discriminate|exfalso; eapply ustep_line; exact H].
  - exfalso; eapply ustep_line; exact H.
  - destruct Hi as (lead & w1 & -> & Hp & Hu). destruct (byte_eqb c LF) eqn:Ec; [|discriminate].
    apply byte_eqb_eq in Ec. subst c. injection H as <- <- <-.
    exists lead, w1, []. split; [app_norm; reflexivity|]. split; [exact Hp|split; [apply all_rev_iff, Hu|left; auto]].
  - destruct (byte_eqb c SP); [discriminate|exfalso; eapply proto_step_line; exact H].
  - exfalso; eapply proto_step_line; exact H.
  - destruct (byte_eqb c x2f); discriminate.
  - destruct (is_digit c); discriminate.
  - destruct (byte_eqb c x2e); discriminate.
  - destruct (_ && _); [destruct (bytes_eqb _ _); discriminate|discriminate].
  - destruct (byte_eqb c CR); discriminate.
  - destruct Hi as (lead & w1 & w2 & d1 & d2 & -> & Hp & Hu & Hw & Hpr & Hd1 & Em & Hd2 & En).
    destruct (byte_eqb c LF) eqn:Ec; [|discriminate]. apply byte_eqb_eq in Ec. subst c.
    injection H as <- <- <-.
    exists lead, w1, (w2 ++ rev p ++ [x2f; d1; x2e; d2]). split; [app_norm; reflexivity|].
    split; [exact Hp|split; [apply all_rev_iff, (proj2 Hu)|right]].
    exists w2, (rev p), d1, d2. subst. split; [reflexivity|split; [reflexivity|split]]; [|auto 8].
    destruct Hu as [Hu _]. intros E. apply Hu. rewrite <- (rev_involutive u0), E. reflexivity.
  - destruct (_ && _); discriminate.
Qed.

Lemma rrun_back f : forall st pre x m u v y, RInv st pre -> rrun f st x = QDone m u v y -> LLRL (pre ++ x) m u v y.
Proof.
  induction f as [|f IH]; intros st pre x m u v y Hi H; [discriminate|].
  destruct x as [|c x]; [discriminate|]. cbn [rrun] in H.
  destruct (rstep st c) as [st'|m0 u0 v0|] eqn:E; [|injection H as <- <- <- <-|discriminate].
  - replace (pre ++ c :: x) with ((pre ++ [c]) ++ x) by (rewrite <- app_assoc; reflexivity).
    exact (IH _ _ _ _ _ _ _ (rstep_inv _ _ _ _ Hi E) H).
  - exact (rstep_done _ _ _ _ _ _ _ Hi E).
Qed.

Theorem ll_reqline_back x m u v y : ll_reqline x = QDone m u v y -> LLRL x m u v y.
Proof. intros H. exact (rrun_back _ RStart [] x m u v y (Forall_nil _) H). Qed.

(** ** The same line, read by the RFC *)

Definition tcharb (b : byte) : bool := matchb tchar [b].

Lemma tch_nlws b : tcharb b = true -> is_lenient_ws b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma sp_lws b : spb b = true -> is_lenient_ws b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma url_nlws b : urlb b = true -> is_lenient_ws b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma url_nocrlf b : urlb b = true -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma tch_nocrlf b : tcharb b = true -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma sp_nocrlf b : spb b = true -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma digit_url b : is_digit b = true -> urlb b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma meth_names : Forall (fun n => ne_all tcharb n) m_all.
Proof.
  apply Forall_forall. intros n Hn. vm_compute in Hn.
  repeat destruct Hn as [<-|Hn]; try contradiction; split; try discriminate;
    unfold all; repeat constructor.
Qed.

Lemma mem_meth m : mem m m_all = true -> ne_all tcharb m.
Proof.
  intros H. unfold mem in H. apply existsb_exists in H as (n & Hn & E). apply bytes_eqb_eq in E. subst n.
  exact (proj1 (Forall_forall _ _) meth_names m Hn).
Qed.

Lemma proto_url p : proto_ok p = true -> ne_all urlb p.
Proof.
  unfold proto_ok. intros H. repeat (apply orb_true_iff in H as [H|H]); apply bytes_eqb_eq in H; subst p;
    split; try discriminate; unfold all; repeat constructor.
Qed.

Lemma hd_cond (sp P : byte -> bool) u v : ne_all P u -> (forall b, P b = true -> sp b = false) ->
  match u ++ v with [] => True | b :: _ => sp b = false end.
Proof. intros [Hn Ha] H. destruct u as [|b u]; [congruence|]. inversion Ha; subst. simpl. auto. Qed.

Lemma all_neg (P sp : byte -> bool) u : all P u -> (forall b, P b = true -> sp b = false) ->
  Forall (fun b => negb (sp b) = true) u.
Proof. intros Ha H. eapply Forall_impl; [|exact Ha]. intros b Hb. simpl. rewrite (H b Hb). reflexivity. Qed.

Lemma all_pos (P sp : byte -> bool) u : all P u -> (forall b, P b = true -> sp b = true) ->
  Forall (fun b => sp b = true) u.
Proof. intros Ha H. eapply Forall_impl; [|exact Ha]. exact H. Qed.

Lemma nlws_neg b : is_lenient_ws b = true -> not_lws b = false.
Proof. unfold not_lws. intros ->. reflexivity. Qed.

Lemma method_of m : ne_all tcharb m -> matchb method_r m = true.
Proof. intros [Hn Ha]. apply matchb_spec, plus_of; [exact Hn|exact Ha]. Qed.

Lemma lws_plus w : ne_all spb w -> matchb (RPlus lenient_ws) w = true.
Proof. intros [Hn Ha]. apply matchb_spec, plus_of; [exact Hn|]. eapply Forall_impl; [|exact Ha]. exact sp_lws. Qed.

(** An HTTP/0.9 line (no version): no profile reads it. *)
Lemma rl_exec_none w0 m w1 u : all is_lenient_ws w0 -> ne_all tcharb m -> ne_all spb w1 -> all urlb u ->
  reqline_exec lenient (w0 ++ m ++ w1 ++ u) = None.
Proof.
  intros H0 Hm Hw Hu. unfold reqline_exec.
  rewrite (span_app is_lenient_ws w0 (m ++ w1 ++ u) H0 (hd_cond _ _ _ _ Hm tch_nlws)).
  rewrite (span_app not_lws m (w1 ++ u) (all_neg _ _ _ (proj2 Hm) tch_nlws)
             (hd_cond _ _ _ _ Hw (fun b Hb => nlws_neg b (sp_lws b Hb)))).
  rewrite (span_app is_lenient_ws w1 u (all_pos _ _ _ (proj2 Hw) sp_lws)
             (ltac:(destruct u as [|b u]; [exact I|inversion Hu; subst; apply url_nlws; assumption]))).
  rewrite <- (app_nil_r u).
  rewrite (span_app not_lws u [] (all_neg _ _ _ Hu url_nlws) I).
  cbn. rewrite !andb_false_r. reflexivity.
Qed.

Lemma rl_exec_some w0 m w1 u w2 v : all is_lenient_ws w0 -> ne_all tcharb m -> ne_all spb w1 -> ne_all urlb u ->
  ne_all spb w2 -> ne_all urlb v ->
  reqline_exec lenient (w0 ++ m ++ w1 ++ u ++ w2 ++ v) =
  if matchb request_target u && matchb HTTP_version v then Some (m, u, version_of v) else None.
Proof.
  intros H0 Hm Hw Hu Hw2 Hv.
  replace (w0 ++ m ++ w1 ++ u ++ w2 ++ v) with (w0 ++ m ++ w1 ++ u ++ w2 ++ v ++ []) by (rewrite app_nil_r; reflexivity).
  unfold reqline_exec.
  rewrite (span_app is_lenient_ws w0 _ H0 (hd_cond _ _ _ _ Hm tch_nlws)).
  rewrite (span_app not_lws m _ (all_neg _ _ _ (proj2 Hm) tch_nlws)
             (hd_cond _ _ _ _ Hw (fun b Hb => nlws_neg b (sp_lws b Hb)))).
  rewrite (span_app is_lenient_ws w1 _ (all_pos _ _ _ (proj2 Hw) sp_lws) (hd_cond _ _ _ _ Hu url_nlws)).
  rewrite (span_app not_lws u _ (all_neg _ _ _ (proj2 Hu) url_nlws)
             (hd_cond _ _ _ _ Hw2 (fun b Hb => nlws_neg b (sp_lws b Hb)))).
  rewrite (span_app is_lenient_ws w2 _ (all_pos _ _ _ (proj2 Hw2) sp_lws) (hd_cond _ _ _ _ Hv url_nlws)).
  rewrite (span_app not_lws v [] (all_neg _ _ _ (proj2 Hv) url_nlws) I).
  cbn [span is_nil andb]. rewrite (method_of m Hm), (lws_plus w1 Hw), (lws_plus w2 Hw2).
  destruct (matchb request_target u), (matchb HTTP_version v); reflexivity.
Qed.

Lemma digit_cases d : is_digit d = true ->
  In d [x30; x31; x32; x33; x34; x35; x36; x37; x38; x39].
Proof. destruct d; vm_compute; intros H; first [discriminate H | tauto]. Qed.

Lemma version_node p d1 d2 : proto_ok p = true -> is_digit d1 = true -> is_digit d2 = true ->
  matchb HTTP_version (p ++ [x2f; d1; x2e; d2]) = true ->
  p = s_HTTP /\ version_of (p ++ [x2f; d1; x2e; d2]) = (dval d1, dval d2).
Proof.
  unfold proto_ok. intros Hp H1 H2. apply digit_cases in H1, H2.
  repeat (apply orb_true_iff in Hp as [Hp|Hp]); apply bytes_eqb_eq in Hp; subst p;
    repeat destruct H1 as [<-|H1]; try contradiction; repeat destruct H2 as [<-|H2]; try contradiction;
    vm_compute; first [intros; split; reflexivity | discriminate].
Qed.

(** Leading CR and LF.  llhttp skips any mix of them; for the RFC a run of
    CR ended by LF is an empty line (one CR) or a line of whitespace (more
    CRs, read as SP only under [bare_cr_start]), and CRs before the
    request line become leading whitespace of that line. *)

Lemma crlf_split lead : all crlfb lead ->
  lead = repeat CR (length lead) \/ exists k lead', lead = repeat CR k ++ LF :: lead' /\ all crlfb lead'.
Proof.
  induction 1 as [|b l Hb Hl IH]; [left; reflexivity|].
  unfold crlfb in Hb. apply orb_true_iff in Hb as [Hb|Hb]; apply byte_eqb_eq in Hb; subst b.
  - destruct IH as [E|(k & l' & -> & Hl')].
    + left. simpl. rewrite <- E. reflexivity.
    + right. exists (S k), l'. auto.
  - right. exists 0, l. auto.
Qed.

Lemma split_lf_nolf c y : Forall (fun b => byte_eqb b LF = false) c -> split_lf (c ++ LF :: y) = Some (c, y).
Proof. induction 1 as [|b c Hb _ IH]; [reflexivity|]. simpl. rewrite Hb, IH. reflexivity. Qed.

Lemma repeat_cr_nolf k : Forall (fun b => byte_eqb b LF = false) (repeat CR k).
Proof. induction k; constructor; [reflexivity|assumption]. Qed.

Lemma nocrlf_nolf c : all nocrlf c -> Forall (fun b => byte_eqb b LF = false) c.
Proof.
  intros H. eapply Forall_impl; [|exact H]. intros b Hb. destruct b; vm_compute in Hb |- *; first [reflexivity | discriminate Hb].
Qed.

Lemma repeat_snoc (b : byte) k : repeat b (S k) = repeat b k ++ [b].
Proof. induction k; [reflexivity|]. simpl in *. rewrite IHk. reflexivity. Qed.

Lemma map_sub_cr k : map (sub_byte CR SP) (repeat CR k) = repeat SP k.
Proof. induction k; [reflexivity|]. simpl. rewrite IHk. reflexivity. Qed.

Lemma repeat_lws (b : byte) k : is_lenient_ws b = true -> all is_lenient_ws (repeat b k).
Proof. intros H. induction k; constructor; assumption. Qed.

Lemma pline_lead_line p k L y c z : all nocrlf L ->
  pline p PStart (repeat CR k ++ L ++ CR :: LF :: y) = LOk c z ->
  z = y /\ exists w0, c = w0 ++ L /\ all is_lenient_ws w0.
Proof.
  intros HL H. unfold pline, line, next_line in H. cbn [bare_lf bare_cr] in H.
  replace (repeat CR k ++ L ++ CR :: LF :: y) with ((repeat CR k ++ L ++ [CR]) ++ LF :: y) in H
    by (rewrite <- !app_assoc; reflexivity).
  rewrite split_lf_nolf in H.
  2: { apply Forall_app. split; [apply repeat_cr_nolf|]. apply Forall_app. split; [apply nocrlf_nolf, HL|].
       constructor; [reflexivity|constructor]. }
  rewrite app_assoc, strip_cr_app' in H. injection H as <- <-. split; [reflexivity|].
  destruct (bare_cr_start p).
  - exists (repeat SP k). rewrite map_app, map_sub_cr, map_sub_nocr by exact HL. split; [reflexivity|].
    apply repeat_lws. reflexivity.
  - exists (repeat CR k). split; [reflexivity|]. apply repeat_lws. reflexivity.
Qed.

Lemma pline_lead_empty p k z c z' :
  pline p PStart (repeat CR k ++ LF :: z) = LOk c z' -> z' = z /\ all is_lenient_ws c.
Proof.
  intros H. unfold pline, line, next_line in H. cbn [bare_lf bare_cr] in H.
  rewrite split_lf_nolf in H by apply repeat_cr_nolf.
  destruct k as [|k].
  - cbn in H. destruct (bare_lf_start p); [|discriminate]. injection H as <- <-. split; [reflexivity|].
    destruct (bare_cr_start p); constructor.
  - rewrite repeat_snoc, strip_cr_app' in H. injection H as <- <-. split; [reflexivity|].
    destruct (bare_cr_start p); [rewrite map_sub_cr|]; apply repeat_lws; reflexivity.
Qed.

Lemma reqline_ws p c rl : all is_lenient_ws c -> ~ ReqLine p c rl.
Proof.
  intros Hc Hr. apply (ReqLine_mono p lenient (profile_le_lenient p)) in Hr.
  apply reqline_exec_complete in Hr. unfold reqline_exec in Hr.
  rewrite (span_all _ c Hc) in Hr. vm_compute in Hr. discriminate.
Qed.

Lemma head_node p : forall n lead L y rl fs x2, length lead < n -> all crlfb lead -> all nocrlf L -> L <> [] ->
  Head p (lead ++ L ++ CR :: LF :: y) rl fs x2 ->
  exists w0, all is_lenient_ws w0 /\ ReqLine p (w0 ++ L) rl /\ Fields p PFields None true y fs x2.
Proof.
  induction n as [|n IH]; intros lead L y rl fs x2 Hn Hl HL Hne H; [lia|].
  destruct (crlf_split lead Hl) as [E|(k & l' & -> & Hl')].
  - rewrite E in H.
    inversion H as [x0 x1 rl0 fs0 x0' _ E0 _ | x0 c x1 rl0 fs0 x0' E0 Hr HF]; subst.
    + destruct (pline_lead_line p _ L y _ _ HL E0) as (_ & w0 & Ew & _).
      destruct L; [congruence|]. destruct w0; discriminate.
    + destruct (pline_lead_line p _ L y _ _ HL E0) as (-> & w0 & -> & Hw). eauto.
  - rewrite <- app_assoc in H. cbn [app] in H.
    inversion H as [x0 x1 rl0 fs0 x0' _ E0 Hh | x0 c x1 rl0 fs0 x0' E0 Hr HF]; subst.
    + destruct (pline_lead_empty p k _ _ _ E0) as (-> & _).
      apply (IH l' L y rl fs x2); [rewrite length_app in Hn; simpl in Hn; lia|exact Hl'|exact HL|exact Hne|exact Hh].
    + destruct (pline_lead_empty p k _ _ _ E0) as (_ & Hc). exfalso. exact (reqline_ws p c rl Hc Hr).
Qed.

(** ** Chunked, backwards *)

Definition hdnh (r : bytes) : Prop := match r with [] => True | c :: _ => is_hexdig c = false end.
Definition ExtOk (ext : bytes) : Prop := all nocrlf ext /\ hdnh ext.
Definition HS (hs : bytes) (n : N) : Prop := ne_all is_hexdig hs /\ n = N.of_nat (hex_value hs).
Definition EInv (n : N) (pre : bytes) : Prop := exists hs ext, pre = hs ++ ext /\ HS hs n /\ ExtOk ext /\ ext <> [].

Definition CInv (st : cst) (pre : bytes) : Prop :=
  match st with
  | CSizeDigit => pre = []
  | CSize n => HS pre n
  | CAlmost n => exists hs ext, pre = hs ++ ext ++ [CR] /\ HS hs n /\ ExtOk ext
  | CExts n | CExtName n | CExtVal n | CQuoted n | CQPair n | CQDone n => EInv n pre
  end.

Definition ext_n (st : cst) : option N :=
  match st with
  | CExts n | CExtName n | CExtVal n | CQuoted n | CQPair n | CQDone n => Some n
  | _ => None
  end.

Lemma cinv_ext st n pre : ext_n st = Some n -> CInv st pre = EInv n pre.
Proof. destruct st; cbn; intros H; try discriminate; injection H as ->; reflexivity. Qed.

Lemma hexval_spec c d : hexval c = Some d -> is_hexdig c = true /\ d = N.of_nat (hex_digit_value c).
Proof. destruct c; vm_compute; intros H; first [discriminate H | injection H as <-; split; reflexivity]. Qed.

Lemma hex_add_spec n d n' : hex_add n d = Some n' -> n' = (n * 16 + d)%N.
Proof. unfold hex_add. destruct (_ <? _)%N; [discriminate|]. destruct (_ <? _)%N; [discriminate|]. congruence. Qed.

Lemma hex_value_snoc u c : hex_value (u ++ [c]) = hex_value u * 16 + hex_digit_value c.
Proof. unfold hex_value. rewrite fold_left_app. reflexivity. Qed.

Lemma cstep_ext_cases st n c st' : ext_n st = Some n -> cstep st c = CNx st' ->
  (nocrlf c = true /\ ext_n st' = Some n) \/ (c = CR /\ st' = CAlmost n).
Proof.
  destruct st; cbn [ext_n]; intros Hn; try discriminate; injection Hn as ->;
    destruct c; intros H; vm_compute in H;
    first [discriminate H
          | injection H as <-; first [left; split; reflexivity | right; split; reflexivity]].
Qed.

Lemma cstep_line st c n : cstep st c = CLine n -> exists m, st = CAlmost m /\ c = LF /\ n = m.
Proof.
  destruct st as [| n0 | n0 | n0 | n0 | n0 | n0 | n0 | n0]; cbn [cstep]; unfold size_other; intros H.
  9: { destruct (byte_eqb c LF) eqn:E; [|discriminate]. injection H as <-. apply byte_eqb_eq in E. eauto. }
  all: exfalso; repeat match type of H with context [match ?e with _ => _ end] => destruct e end; discriminate.
Qed.

Lemma ext_snoc ext c : ExtOk ext -> ext <> [] -> nocrlf c = true -> ExtOk (ext ++ [c]) /\ ext ++ [c] <> [].
Proof.
  intros [Ha Hh] Hne Hc. split; [split|].
  - apply all_snoc; assumption.
  - destruct ext; [congruence|exact Hh].
  - destruct ext; discriminate.
Qed.

Lemma hs_snoc pre n c d n' : HS pre n -> hexval c = Some d -> hex_add n d = Some n' -> HS (pre ++ [c]) n'.
Proof.
  intros [[Hne Ha] ->] Hv Hadd. apply hexval_spec in Hv as [Hc ->]. apply hex_add_spec in Hadd as ->.
  split; [split; [destruct pre; discriminate|apply all_snoc; assumption]|].
  rewrite hex_value_snoc, Nat2N.inj_add, Nat2N.inj_mul. reflexivity.
Qed.

Lemma cstep_inv st pre c st' : CInv st pre -> cstep st c = CNx st' -> CInv st' (pre ++ [c]).
Proof.
  destruct (ext_n st) as [n|] eqn:En.
  - rewrite (cinv_ext _ _ _ En). intros (hs & ext & -> & Hh & He & Hne) H.
    destruct (cstep_ext_cases _ _ _ _ En H) as [(Hc & En')|(-> & ->)].
    + rewrite (cinv_ext _ _ _ En'). destruct (ext_snoc ext c He Hne Hc) as [He' Hne'].
      exists hs, (ext ++ [c]). rewrite <- app_assoc. auto.
    + cbn [CInv]. exists hs, ext. rewrite <- app_assoc. auto.
  - destruct st; cbn [ext_n] in En; try discriminate; cbn [CInv cstep]; intros Hi H.
    + subst pre. destruct (hexval c) as [d|] eqn:Ev; [|discriminate].
      destruct (hex_add 0 d) as [n|] eqn:Ea; [|discriminate]. injection H as <-. cbn [CInv].
      apply hexval_spec in Ev as [Hc ->]. apply hex_add_spec in Ea as ->.
      split; [split; [discriminate|constructor; [exact Hc|constructor]]|]. unfold hex_value. cbn. reflexivity.
    + destruct (hexval c) as [d|] eqn:Ev.
      * destruct (hex_add n d) as [n'|] eqn:Ea; [|discriminate]. injection H as <-. cbn [CInv].
        exact (hs_snoc _ _ _ _ _ Hi Ev Ea).
      * unfold size_other in H. destruct (byte_eqb c CR) eqn:Ec.
        -- apply byte_eqb_eq in Ec. subst c. injection H as <-. cbn [CInv]. exists pre, [].
           split; [reflexivity|split; [exact Hi|split; [constructor|exact I]]].
        -- destruct (byte_eqb c x3b) eqn:Es; [|discriminate]. apply byte_eqb_eq in Es. subst c.
           injection H as <-. cbn [CInv]. exists pre, [x3b]. split; [reflexivity|split; [exact Hi|]].
           split; [split; [constructor; [reflexivity|constructor]|reflexivity]|discriminate].
    + destruct (byte_eqb c LF); discriminate.
Qed.

Lemma csrun_back f : forall st pre x n y, CInv st pre -> csrun f st x = LnOk n y ->
  exists hs ext, pre ++ x = hs ++ ext ++ CR :: LF :: y /\ HS hs n /\ ExtOk ext.
Proof.
  induction f as [|f IH]; intros st pre x n y Hi H; [discriminate|].
  destruct x as [|c x]; [discriminate|]. cbn [csrun] in H.
  destruct (cstep st c) as [st'|m|] eqn:E; [|injection H as <- <-|discriminate].
  - replace (pre ++ c :: x) with ((pre ++ [c]) ++ x) by (rewrite <- app_assoc; reflexivity).
    exact (IH _ _ _ _ _ (cstep_inv _ _ _ _ Hi E) H).
  - destruct (cstep_line _ _ _ E) as (m' & -> & -> & ->). cbn [CInv] in Hi.
    destruct Hi as (hs & ext & -> & Hh & He). exists hs, ext. split; [app_norm; reflexivity|auto].
Qed.

Lemma chunk_line_back' x n y : chunk_line x = LnOk n y ->
  exists hs ext, x = hs ++ ext ++ CR :: LF :: y /\ HS hs n /\ ExtOk ext.
Proof. intros H. exact (csrun_back _ CSizeDigit [] x n y eq_refl H). Qed.

(** ** Chunked, against the RFC *)

Lemma line_any blf bcr c y : all nocrlf c ->
  forall c' y', line blf bcr (c ++ CR :: LF :: y) = LOk c' y' -> c' = c /\ y' = y.
Proof.
  intros Hc c' y' H. unfold line, next_line in H.
  change (c ++ CR :: LF :: y) with (c ++ [CR; LF] ++ y) in H.
  rewrite (no_crlf_split c [CR; LF] y Hc (or_introl eq_refl)) in H. cbn in H.
  rewrite strip_cr_app' in H. injection H as <- <-. split; [|reflexivity].
  destruct bcr; [apply map_sub_nocr; exact Hc|reflexivity].
Qed.

Lemma hex_split hs r hs' r' : NgxChunked.all_hex hs -> NgxChunked.all_hex hs' -> hdnh r -> hdnh r' ->
  hs ++ r = hs' ++ r' -> hs = hs' /\ r = r'.
Proof.
  intros H. revert hs' r'. induction H as [|a hs Ha _ IH]; intros hs' r' H' Hr Hr' E.
  - destruct H' as [|b hs' Hb _]; [auto|]. simpl in E. subst r. simpl in Hr. congruence.
  - destruct H' as [|b hs' Hb H']; simpl in E.
    + subst r'. simpl in Hr'. congruence.
    + injection E as <- E. destruct (IH _ _ H' Hr Hr' E) as [-> ->]. auto.
Qed.

Lemma hex_nocrlf c : is_hexdig c = true -> nocrlf c = true.
Proof. destruct c; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma hdnh_cr ext z : ExtOk ext -> hdnh (ext ++ CR :: z).
Proof. intros [_ H]. destruct ext; [reflexivity|exact H]. Qed.

(** The chunk-size line: when llhttp and the RFC both read one, they read
    the same size, and the data starts at the same byte. *)
Lemma chunk_line_agree q x n y c' y' : chunk_line x = LnOk n y ->
  line false (bare_cr_chunk q) x = LOk c' y' -> forall hs' ext', c' = hs' ++ ext' ->
  matches chunk_size hs' -> matches chunk_ext ext' ->
  y' = y /\ n = N.of_nat (hex_value hs').
Proof.
  intros H1 H2 hs' ext' -> Hs He.
  destruct (chunk_line_back' _ _ _ H1) as (hs & ext & -> & [[Hne Hh] ->] & Hx).
  assert (Hnc : all nocrlf (hs ++ ext)).
  { apply all_app. split; [eapply all_impl; [exact hex_nocrlf|exact Hh]|exact (proj1 Hx)]. }
  rewrite app_assoc in H2. destruct (line_any _ _ _ _ Hnc _ _ H2) as [Ec ->]. split; [reflexivity|].
  destruct (HapChunked.hex_of_size hs' Hs) as [_ Hh'].
  assert (E : hs ++ ext ++ CR :: [] = hs' ++ ext' ++ CR :: []) by (rewrite !app_assoc, Ec; reflexivity).
  assert (Hd' : hdnh (ext' ++ [CR])).
  { pose proof (HapChunked.ext_head ext' [] He) as X. destruct (ext' ++ [CR]); [destruct X|exact X]. }
  destruct (hex_split _ _ _ _ Hh Hh' (hdnh_cr ext [] Hx) Hd' E) as [-> _].
  reflexivity.
Qed.

Lemma skipn_app_len (d y : bytes) : skipn (length d) (d ++ y) = y.
Proof. induction d; simpl; auto. Qed.
Lemma firstn_app_len (d y : bytes) : firstn (length d) (d ++ y) = d.
Proof. induction d; simpl; f_equal; auto. Qed.

Theorem ll_chunked_agree q f : forall s x s' b tr r b' tr' r',
  crun f s x = CDone s' b tr r -> Chunked q x b' tr' r' -> b' = b /\ tr' = tr /\ r' = r.
Proof.
  induction f as [|f IH]; intros s x s' b tr r b' tr' r' H HC; [discriminate|]. cbn [crun] in H.
  destruct (chunk_line x) as [n y| |] eqn:El; try discriminate.
  inversion HC as [x0 x1 zs ext tr0 x0' E Hz He HF | x0 x1 hs ext d x2 data tr0 x0' E Hs He Hpos Hd Ex HC']; subst.
  - destruct (chunk_line_agree q x n y _ _ El E zs ext eq_refl (HapChunked.zeros_size zs Hz) He) as [-> Hn].
    rewrite (HapChunked.zeros_value zs Hz) in Hn. subst n.
    replace ((N.of_nat 0 =? 0)%N) with true in H by reflexivity.
    destruct (ll_headers s y) as [s1 tr1 r1| |] eqn:Eh; cbn iota in H; try discriminate. injection H as <- <- <- <-.
    unfold ll_headers in Eh. destruct (ll_fields_back true _ _ _ _ _ _ _ Eh) as (fs0 & HX & _ & Efs).
    cbn in Efs. subst tr1.
    destruct (node_det q true _ _ _ HX _ _ _ _ HF) as (o & Ho & -> & ->). cbn in Ho. injection Ho as <-. auto.
  - destruct (chunk_line_agree q x n y _ _ El E hs ext eq_refl Hs He) as [Ey ->]. subst y.
    replace (N.of_nat (hex_value hs) =? 0)%N with false in H by (symmetry; apply N.eqb_neq; lia).
    rewrite Nat2N.id, <- Hd, skipn_app_len in H.
    replace (length (d ++ CR :: LF :: x2) <? length d + 2) with false in H
      by (symmetry; apply Nat.ltb_ge; rewrite length_app; simpl; lia).
    cbn [is_prefix byte_eqb andb] in H.
    replace (skipn (length d + 2) (d ++ CR :: LF :: x2)) with x2 in H
      by (rewrite Nat.add_comm, <- skipn_skipn, skipn_app_len; reflexivity).
    rewrite firstn_app_len in H.
    destruct (crun f s x2) as [s1 b1 tr1 r1| |] eqn:Er; try discriminate. injection H as <- <- <- <-.
    destruct (IH _ _ _ _ _ _ _ _ _ Er HC') as (-> & -> & ->). auto.
Qed.

(** ** The framing flags llhttp sets, in RFC terms *)

Lemma te_name : s_transfer_encoding_l = s_transfer_encoding. Proof. reflexivity. Qed.
Lemma cl_name : s_content_length_l = s_content_length. Proof. reflexivity. Qed.
Lemma connect_name : s_CONNECT_m = s_CONNECT. Proof. reflexivity. Qed.


Ltac lcases H :=
  unfold option_map in H;
  repeat match type of H with context [match ?e with _ => _ end] => let E := fresh "E" in destruct e eqn:E end;
  try discriminate H; injection H as <-;
  cbn [set_cl set_te set_conn set_upg lx_te lx_cl lx_chunked] in *.

Lemma te_cl_names n : bytes_eqb (lower n) s_transfer_encoding_l = true -> bytes_eqb (lower n) s_content_length_l = true -> False.
Proof. intros E1 E2. apply bytes_eqb_eq in E1, E2. rewrite E1 in E2. vm_compute in E2. discriminate. Qed.

Lemma lindex_te s n v s1 : lindex s (n, v) = Some s1 ->
  lx_te s1 = lx_te s || bytes_eqb (lower n) s_transfer_encoding.
Proof.
  intros H. rewrite <- te_name. unfold lindex in H.
  destruct (bytes_eqb (lower n) s_transfer_encoding_l) eqn:Et; destruct (bytes_eqb (lower n) s_content_length_l) eqn:Ec.
  - exfalso. exact (te_cl_names n Et Ec).
  - lcases H; rewrite ?orb_true_r, ?orb_false_r; congruence.
  - lcases H; rewrite ?orb_true_r, ?orb_false_r; congruence.
  - lcases H; rewrite ?orb_true_r, ?orb_false_r; congruence.
Qed.

Lemma lindex_chunked s n v s1 : lindex s (n, v) = Some s1 ->
  (lx_chunked s = true -> lx_te s = true) -> lx_chunked s1 = true -> lx_te s1 = true.
Proof. intros H. unfold lindex in H. lcases H; intuition congruence. Qed.

Lemma lindex_cl s n v s1 : lindex s (n, v) = Some s1 ->
  if bytes_eqb (lower n) s_content_length
  then lx_cl s = None /\ v <> [] /\ exists k, cl_scan 0 v = Some k /\ lx_cl s1 = Some k
  else lx_cl s1 = lx_cl s.
Proof.
  intros H. rewrite <- cl_name. unfold lindex in H.
  destruct (bytes_eqb (lower n) s_content_length_l) eqn:Ec.
  - lcases H. split; [reflexivity|split; [destruct v; discriminate|eauto]].
  - lcases H; reflexivity.
Qed.

Lemma lindex_all_te fs : forall s s', lindex_all s fs = Some s' ->
  lx_te s' = lx_te s || negb (is_nil_list (field_values s_transfer_encoding fs)).
Proof.
  induction fs as [|[n v] fs IH]; intros s s' H; cbn [lindex_all] in H.
  - injection H as <-. rewrite orb_false_r. reflexivity.
  - destruct (lindex s (n, v)) as [s1|] eqn:Ei; [|discriminate].
    rewrite (IH _ _ H), (lindex_te _ _ _ _ Ei). unfold field_values. cbn [filter map fst].
    destruct (bytes_eqb (lower n) s_transfer_encoding), (lx_te s); reflexivity.
Qed.

Lemma lindex_all_chunked fs : forall s s', lindex_all s fs = Some s' ->
  (lx_chunked s = true -> lx_te s = true) -> lx_chunked s' = true -> lx_te s' = true.
Proof.
  induction fs as [|[n v] fs IH]; intros s s' H; cbn [lindex_all] in H.
  - injection H as <-. auto.
  - destruct (lindex s (n, v)) as [s1|] eqn:Ei; [|discriminate].
    intros Hi. apply (IH _ _ H). exact (lindex_chunked _ _ _ _ Ei Hi).
Qed.

Lemma lindex_all_cl fs : forall s s', lindex_all s fs = Some s' ->
  match lx_cl s with
  | Some k => field_values s_content_length fs = [] /\ lx_cl s' = Some k
  | None => (field_values s_content_length fs = [] /\ lx_cl s' = None) \/
            exists v k, field_values s_content_length fs = [v] /\ v <> [] /\ cl_scan 0 v = Some k /\ lx_cl s' = Some k
  end.
Proof.
  induction fs as [|[n v] fs IH]; intros s s' H; cbn [lindex_all] in H.
  - injection H as <-. destruct (lx_cl s); auto.
  - destruct (lindex s (n, v)) as [s1|] eqn:Ei; [|discriminate].
    specialize (IH _ _ H). pose proof (lindex_cl _ _ _ _ Ei) as Hc.
    unfold field_values in *. cbn [filter map fst snd].
    destruct (bytes_eqb (lower n) s_content_length).
    + destruct Hc as (-> & Hne & k & Hk & Ek). rewrite Ek in IH. destruct IH as [E1 E2].
      right. exists v, k. cbn [map]. rewrite E1. auto.
    + rewrite Hc in IH. exact IH.
Qed.

Lemma cl_scan_spec v : forall acc k, cl_scan acc v = Some k ->
  Forall (fun b => is_digit b = true) v /\ N.to_nat k = fold_left (fun a b => a * 10 + (bnat b - 48)) v (N.to_nat acc).
Proof.
  induction v as [|c v IH]; intros acc k H; cbn [cl_scan] in H.
  - injection H as <-. split; [constructor|reflexivity].
  - destruct (is_digit c) eqn:Ed; [|discriminate].
    destruct (u64_max / 10 <? acc)%N; [discriminate|]. destruct (u64_max - acc * 10 <? N.of_nat (dval c))%N; [discriminate|].
    destruct (IH _ _ H) as [Hd ->]. split; [constructor; assumption|]. cbn [fold_left]. f_equal.
    rewrite N2Nat.inj_add, N2Nat.inj_mul, Nat2N.id. reflexivity.
Qed.

Lemma digit_nsp b : is_digit b = true -> is_sp_htab b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma digit_ncomma b : is_digit b = true -> byte_eqb b COMMA = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma cl_elems_digits (v : bytes) : v <> [] -> Forall (fun b => is_digit b = true) v -> cl_elems (@cons bytes v nil) = [v].
Proof.
  intros Hne Hd. unfold cl_elems, cl_pieces. cbn [flat_map]. rewrite app_nil_r.
  rewrite HapReq.split_on_none by (eapply Forall_impl; [|exact Hd]; exact digit_ncomma).
  pose proof (HapReq.trim_mid [] v [] (Forall_nil _) (Forall_nil _) Hne
    (ltac:(eapply Forall_impl; [|exact Hd]; exact digit_nsp))) as T.
  rewrite app_nil_r in T. cbn [app] in T. cbn [map]. rewrite T.
  destruct v; [congruence|reflexivity].
Qed.

(** ** Framing agreement *)


Lemma ver_url p d1 d2 : proto_ok p = true -> is_digit d1 = true -> is_digit d2 = true ->
  ne_all urlb (p ++ [x2f; d1; x2e; d2]).
Proof.
  intros Hp H1 H2. destruct (proto_url p Hp) as [Hn Ha]. split; [destruct p; [congruence|discriminate]|].
  apply all_app. split; [exact Ha|]. repeat constructor; auto using digit_url.
Qed.

Lemma lpos_fields : lpos false = PFields. Proof. reflexivity. Qed.

(** When llhttp accepts a request and any RFC profile accepts the same
    bytes, both read the same method, target, version and field section.
    Unless llhttp took its early upgrade exit (an Upgrade request with no
    body by llhttp's count, other than CONNECT), they also read the same
    body and trailers, and the next request starts at the same byte.  The
    early exit is a real disagreement: see [node_dev_upgrade_chunked]. *)
Ltac head4 := refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl _)))).

Theorem node_req_agree q x m u v fs s b tr r e rq r' c' :
  ll_req x = LAccept m u v fs s b tr r e -> Req q x rq r' c' ->
  req_method rq = m /\ req_target rq = u /\ v = Some (s_HTTP, fst (req_version rq), snd (req_version rq)) /\
  req_fields rq = fs /\
  (e <> MUpgrade \/ m = s_CONNECT -> req_body rq = b /\ req_trailers rq = tr /\ r' = r).
Proof.
  intros H HR. unfold ll_req in H.
  destruct (ll_reqline x) as [m0 u0 v0 x1| |] eqn:Erl; try discriminate.
  destruct (ll_headers lx0 x1) as [s0 fs0 x2| |] eqn:Eh; try discriminate.
  apply ll_reqline_back in Erl as (lead & w1 & t & -> & Hp & Hu & Hv).
  inversion HR as [x0 mq tq maj minor fsq x1q body trq x' forced close Hhead Hmaj Ht Hh _ Hb0 Hcl]; subst.
  destruct Hp as (Hl & Hm & Hw). apply mem_meth in Hm.
  assert (HL : all nocrlf (m0 ++ w1 ++ u0 ++ t)).
  { repeat (apply all_app; split).
    - eapply all_impl; [exact tch_nocrlf|exact (proj2 Hm)].
    - eapply all_impl; [exact sp_nocrlf|exact (proj2 Hw)].
    - eapply all_impl; [exact url_nocrlf|exact Hu].
    - destruct Hv as [[_ ->]|(w2 & p & d1 & d2 & _ & -> & _ & Hw2 & Hpr & H1 & H2)]; [constructor|].
      apply all_app. split; [eapply all_impl; [exact sp_nocrlf|exact (proj2 Hw2)]|].
      eapply all_impl; [exact url_nocrlf|exact (proj2 (ver_url p d1 d2 Hpr H1 H2))]. }
  assert (HL0 : m0 ++ w1 ++ u0 ++ t <> []) by (destruct Hm as [Hm0 _]; destruct m0; [congruence|discriminate]).
  replace (lead ++ m0 ++ w1 ++ u0 ++ t ++ [CR; LF] ++ x1) with (lead ++ (m0 ++ w1 ++ u0 ++ t) ++ CR :: LF :: x1) in Hhead
    by (rewrite <- !app_assoc; reflexivity).
  destruct (head_node q (S (length lead)) lead _ x1 _ _ _ (Nat.lt_succ_diag_r _) Hl HL HL0 Hhead) as (w0 & Hw0 & Hr & HF).
  apply (ReqLine_mono q lenient (profile_le_lenient q)) in Hr. apply reqline_exec_complete in Hr.
  destruct Hv as [[-> ->]|(w2 & p & d1 & d2 & -> & -> & Hu0 & Hw2 & Hpr & H1 & H2)].
  { rewrite app_nil_r, rl_exec_none in Hr by assumption. discriminate. }
  rewrite rl_exec_some in Hr by first [assumption | split; assumption | exact (ver_url p d1 d2 Hpr H1 H2)].
  destruct (matchb request_target u0 && matchb HTTP_version (p ++ [x2f; d1; x2e; d2])) eqn:Em; [|discriminate].
  apply andb_true_iff in Em as [_ Em].
  destruct (version_node p d1 d2 Hpr H1 H2 Em) as [Ep Ev']. rewrite Ev' in Hr. subst p.
  injection Hr as <- <- Emaj <-. rewrite Emaj in H.
  unfold ll_headers in Eh. destruct (ll_fields_back false _ _ _ _ _ _ _ Eh) as (fs1 & HX & Hi & Efs).
  cbn [rev app] in Efs. subst fs0.
  rewrite <- lpos_fields in HF.
  destruct (node_det q false _ _ _ HX _ _ _ _ HF) as (o & Ho & -> & ->). cbn in Ho. injection Ho as <-.
  change ([] ++ fs1) with fs1 in *.
  cbn [app req_method req_target req_version req_fields req_body req_trailers fst snd].
  pose proof (lindex_all_te _ _ _ Hi) as Ete. cbn [lx_te lx0 orb] in Ete.
  pose proof (lindex_all_cl _ _ _ Hi) as Ecl. cbn [lx_cl lx0] in Ecl.
  pose proof (lindex_all_chunked _ _ _ Hi (fun E => E)) as Ech.
  unfold ReqBody in Hb0. rewrite <- connect_name in Hb0.
  destruct (bytes_eqb m0 s_CONNECT_m) eqn:Ecn.
  - (* CONNECT: no content on both sides *)
    destruct Hb0 as (-> & -> & -> & _).
    replace ((lx_upg s0 && lx_cupg s0) || true) with true in H by (rewrite orb_true_r; reflexivity).
    cbn [andb orb] in H. injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
    repeat split; auto.
  - rename Hb0 into Hb. cbv zeta in H.
    rewrite orb_false_r in H.
    destruct (lx_upg s0 && lx_cupg s0) eqn:Eup.
    + (* an Upgrade request *)
      cbn [andb orb negb] in H.
      destruct (lx_chunked s0 || (0 <? match lx_cl s0 with Some n => n | None => 0 end)%N) eqn:Ehb.
      2: { injection H as <- <- <- <- <- <- <- <- <-.
           split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
           intros [C|C]; [congruence|]. subst m0. vm_compute in Ecn. discriminate. }
      cbn [negb andb] in H.
      destruct (lx_chunked s0) eqn:Ec.
      * destruct (ll_chunked s0 x2) as [s1 b1 tr1 r1| |] eqn:Ec2; try discriminate.
        injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
        inversion Hb as [? ? ? ? Hte1 _ _ _ _ _ _ _ _ Hch | ? ? ? ? Hte1 | ? Hte1 _]; subst.
        -- destruct (ll_chunked_agree q _ _ _ _ _ _ _ _ _ _ Ec2 Hch) as (-> & -> & ->). auto.
        -- rewrite Hte1, (Ech eq_refl) in Ete. discriminate.
        -- rewrite Hte1, (Ech eq_refl) in Ete. discriminate.
      * destruct (lx_te s0) eqn:Et; [discriminate|].
        assert (Hte : field_values s_transfer_encoding fs1 = []) by
          (destruct (field_values s_transfer_encoding fs1); [reflexivity|discriminate]).
        clear Ehb.
        destruct (lx_cl s0) as [k|] eqn:Ek.
        -- destruct Ecl as [[_ E]|(v1 & k' & Hcv & Hne & Hk & E)]; [discriminate|]. injection E as <-.
           destruct ((k =? 0)%N) eqn:Ek0.
           { apply N.eqb_eq in Ek0. subst k. injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
             destruct (cl_scan_spec _ _ _ Hk) as [Hd Hv1].
             inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 _ Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst.
             - congruence.
             - rewrite Hcv, (cl_elems_digits v1 Hne Hd) in Hdec. inversion Hdec as [|? ? He1 _]; subst.
               unfold decimal_value in He1. change (N.to_nat 0) with 0 in Hv1. rewrite <- Hv1 in He1.
               destruct body; [auto|discriminate].
             - rewrite Hcv in Hcl1. discriminate. }
           destruct (length x2 <? N.to_nat k) eqn:Elen; [discriminate|].
           injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
           destruct (cl_scan_spec _ _ _ Hk) as [Hd Hv1].
           inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 _ Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst.
           ++ congruence.
           ++ rewrite Hcv, (cl_elems_digits v1 Hne Hd) in Hdec. inversion Hdec as [|? ? He1 _]; subst.
              unfold decimal_value in He1. change (N.to_nat 0) with 0 in Hv1. rewrite <- Hv1 in He1.
              rewrite He1, firstn_app_len, skipn_app_len. auto.
           ++ rewrite Hcv in Hcl1. discriminate.
        -- destruct Ecl as [[Hcv _]|(v1 & k' & _ & _ & _ & E)]; [|discriminate].
           replace ((0 =? 0)%N) with true in H by reflexivity.
           injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
           inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 | ? Hte1 Hcl1]; subst.
           ++ congruence.
           ++ rewrite Hcv in Hcl1. exfalso. apply Hcl1. reflexivity.
           ++ auto.
    + (* no Upgrade *)
      cbn [andb orb negb] in H.
      destruct (lx_chunked s0) eqn:Ec.
      * destruct (ll_chunked s0 x2) as [s1 b1 tr1 r1| |] eqn:Ec2; try discriminate.
        injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
        inversion Hb as [? ? ? ? Hte1 _ _ _ _ _ _ _ _ Hch | ? ? ? ? Hte1 | ? Hte1 _]; subst.
        -- destruct (ll_chunked_agree q _ _ _ _ _ _ _ _ _ _ Ec2 Hch) as (-> & -> & ->). auto.
        -- rewrite Hte1, (Ech eq_refl) in Ete. discriminate.
        -- rewrite Hte1, (Ech eq_refl) in Ete. discriminate.
      * destruct (lx_te s0) eqn:Et; [discriminate|].
        assert (Hte : field_values s_transfer_encoding fs1 = []) by
          (destruct (field_values s_transfer_encoding fs1); [reflexivity|discriminate]).
        destruct (lx_cl s0) as [k|] eqn:Ek.
        -- destruct Ecl as [[_ E]|(v1 & k' & Hcv & Hne & Hk & E)]; [discriminate|]. injection E as <-.
           destruct (cl_scan_spec _ _ _ Hk) as [Hd Hv1].
           destruct ((k =? 0)%N) eqn:Ek0.
           { apply N.eqb_eq in Ek0. subst k. injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
             inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 _ Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst.
             - congruence.
             - rewrite Hcv, (cl_elems_digits v1 Hne Hd) in Hdec. inversion Hdec as [|? ? He1 _]; subst.
               unfold decimal_value in He1. change (N.to_nat 0) with 0 in Hv1. rewrite <- Hv1 in He1.
               destruct body; [auto|discriminate].
             - rewrite Hcv in Hcl1. discriminate. }
           destruct (length x2 <? N.to_nat k) eqn:Elen; [discriminate|].
           injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
           inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 _ Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst.
           ++ congruence.
           ++ rewrite Hcv, (cl_elems_digits v1 Hne Hd) in Hdec. inversion Hdec as [|? ? He1 _]; subst.
              unfold decimal_value in He1. change (N.to_nat 0) with 0 in Hv1. rewrite <- Hv1 in He1.
              rewrite He1, firstn_app_len, skipn_app_len. auto.
           ++ rewrite Hcv in Hcl1. discriminate.
        -- destruct Ecl as [[Hcv _]|(v1 & k' & _ & _ & _ & E)]; [|discriminate].
           replace ((0 =? 0)%N) with true in H by reflexivity.
           injection H as <- <- <- <- <- <- <- <- _. head4; intros _.
           inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 | ? Hte1 Hcl1]; subst.
           ++ congruence.
           ++ rewrite Hcv in Hcl1. exfalso. apply Hcl1. reflexivity.
           ++ auto.
Qed.
