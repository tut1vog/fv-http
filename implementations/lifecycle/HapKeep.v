(** * HAProxy's output on a server connection that is used again (IV445 to IV447)

    A request that is not the last one on a server connection must leave
    that connection open: HF's server ([HFSeq.MayGoOn]) takes nothing behind
    one that does not persist.  This is not assumed of HAProxy's text.  It
    follows from the condition under which the connection is used again
    ([HapBack.keeps]), which looks at the mode of the stream and not at the
    text:

    - [left_clean]: what [h1_parse_connection_header] leaves of a Connection
      value has no element "close" or "keep-alive", as RFC 9110 §5.6.1
      splits it;
    - [persists_iff_own], [persists_open]: so the request that HAProxy writes
      persists if and only if HAProxy adds no "close" of its own, and it adds
      none if the message leaves the mode open;
    - [Open], [open_done]: the mode at the end of a message, read off the
      message; a stream that is written out has that mode;
    - [reused_open]: on every run of the server connection each message but
      the last is [Open];
    - [reused_persists]: so the request that a strict reader takes from the
      text of such a message persists.

    That a "close" that HAProxy wanted may stay unwritten ([p_fake_ka], an
    upgrade) does no harm here: such a message is the last one.  No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer HSSend HFOctets HapReqLine HapHeaders HapReq HapConn.
From FvHttp Require HapResp HFField HFNegotiate HFPersist HFClientRead.
From HapFV Require HapInc HapFinal.
From FvHapBridge Require Import HeadSpec HapHtx HapEmit HapBack.
From IVHF Require HapHF.
From IVLife Require Import HapOutput HapForward HapBackConn.
Import ListNotations.
Local Open Scope list_scope.
Local Abbreviation E := HapResp.E.

(** ** Elements of a list value *)

(** Inside a quoted string after [x], and right after a backslash there. *)
Fixpoint st (q e : bool) (x : bytes) : bool * bool :=
  match x with
  | [] => (q, e)
  | b :: x' =>
      if q then if e then st true false x' else if byte_eqb b x5c then st true true x' else if byte_eqb b x22 then st false false x' else st true false x'
      else if byte_eqb b x22 then st true false x' else st false false x'
  end.
Definition shut (x : bytes) : bool := negb (fst (st false false x)).

Lemma st_app a : forall q e b, st q e (a ++ b) = st (fst (st q e a)) (snd (st q e a)) b.
Proof.
  induction a as [|c a IH]; intros q e b; [reflexivity|]. cbn [app st].
  destruct q; [destruct e; [apply IH|]; destruct (byte_eqb c x5c); [apply IH|]|]; destruct (byte_eqb c x22); apply IH.
Qed.
Lemma cons_hd_app b l m : l <> [] -> cons_hd b (l ++ m) = cons_hd b l ++ m.
Proof. destruct l; [contradiction|reflexivity]. Qed.
Lemma aux_app a : forall q e b, fst (st q e a) = false -> split_list_aux q e (a ++ COMMA :: b) = split_list_aux q e a ++ split_list b.
Proof.
  induction a as [|c a IH]; intros q e b H; [cbn in H; subst q; reflexivity|]. cbn [app st] in *. cbn [split_list_aux].
  assert (G : forall q' e', fst (st q' e' a) = false -> cons_hd c (split_list_aux q' e' (a ++ COMMA :: b)) = cons_hd c (split_list_aux q' e' a) ++ split_list b)
    by (intros q' e' H'; rewrite (IH _ _ _ H'); apply cons_hd_app, HapResp.split_ne).
  destruct q; [destruct e; [apply G, H|]; destruct (byte_eqb c x5c); [apply G, H|]; destruct (byte_eqb c x22); apply G, H|].
  destruct (byte_eqb c COMMA) eqn:Ec.
  - apply byte_eqb_eq in Ec. subst c. change (byte_eqb COMMA x22) with false in H. cbv iota in H. rewrite (IH _ _ _ H). reflexivity.
  - destruct (byte_eqb c x22); apply G, H.
Qed.
Lemma E_app a b : shut a = true -> E (a ++ COMMA :: b) = E a ++ E b.
Proof. intros H. apply negb_true_iff in H. unfold HapResp.E, split_list at 1. rewrite (aux_app _ _ _ _ H), map_app, filter_app. reflexivity. Qed.

(** Blanks before a value, and behind it, change nothing. *)
Lemma sp_cases c : is_sp_htab c = true -> c = SP \/ c = HTAB. Proof. destruct c; vm_compute; intros H; try discriminate H; auto. Qed.
Lemma E_lead o x : Forall (fun b => is_sp_htab b = true) o -> E (o ++ x) = E x.
Proof.
  induction 1 as [|c o Hc _ IH]; [reflexivity|]. rewrite <- IH. cbn [app]. unfold HapResp.E, split_list. cbn [split_list_aux].
  replace (byte_eqb c COMMA) with false by (destruct (sp_cases c Hc) as [->| ->]; reflexivity). replace (byte_eqb c x22) with false by (destruct (sp_cases c Hc) as [->| ->]; reflexivity).
  destruct (split_list_aux false false (o ++ x)) as [|w l] eqn:Es; [exfalso; exact (HapResp.split_ne _ _ _ Es)|]. cbn [cons_hd map].
  replace (trim (c :: w)) with (trim w) by (symmetry; exact (trim_lead [c] w (Forall_cons _ Hc (Forall_nil _)))). reflexivity.
Qed.
Lemma aux_blank x : forall q e o, Forall (fun b => is_sp_htab b = true) o -> exists l w, split_list_aux q e x = l ++ [w] /\ split_list_aux q e (x ++ o) = l ++ [w ++ o].
Proof.
  induction x as [|c x IH]; intros q e o Ho.
  - exists [], []. split; [reflexivity|]. cbn [app]. revert q e. induction Ho as [|b o Hb _ IHo]; intros q e; [reflexivity|]. cbn [split_list_aux].
    assert (B : byte_eqb b COMMA = false /\ byte_eqb b x22 = false /\ byte_eqb b x5c = false) by (destruct (sp_cases b Hb) as [->| ->]; auto). destruct B as (-> & -> & ->).
    destruct q, e; rewrite IHo; reflexivity.
  - assert (G : forall q' e', exists l w, cons_hd c (split_list_aux q' e' x) = l ++ [w] /\ cons_hd c (split_list_aux q' e' (x ++ o)) = l ++ [w ++ o]).
    { intros q' e'. destruct (IH q' e' o Ho) as ([|a l] & w & -> & ->); [exists [], (c :: w)|exists ((c :: a) :: l), w]; split; reflexivity. }
    cbn [app split_list_aux]. destruct q; [destruct e; [apply G|]; destruct (byte_eqb c x5c); [apply G|]; destruct (byte_eqb c x22); apply G|].
    destruct (byte_eqb c COMMA); [|destruct (byte_eqb c x22); apply G]. destruct (IH false false o Ho) as (l & w & -> & ->). exists ([] :: l), w. split; reflexivity.
Qed.
Lemma E_trail x o : Forall (fun b => is_sp_htab b = true) o -> E (x ++ o) = E x.
Proof.
  intros Ho. unfold HapResp.E, split_list. destruct (aux_blank x false false o Ho) as (l & w & -> & ->). rewrite !map_app, !filter_app. cbn [map].
  rewrite (HFNegotiate.trim_more w o Ho). reflexivity.
Qed.
Lemma E_trim u : E (trim u) = E u.
Proof. destruct (HFSyntax.trim_parts u) as (o1 & o2 & H1 & H2 & Eu). rewrite Eu at 2. rewrite (E_lead _ _ H1), (E_trail _ _ H2). reflexivity. Qed.

(** One element as HAProxy cuts it. *)
Lemma fve_one x : forall q e, (q = false -> e = false) -> split_list_aux q e (fst (fve q e x)) = [fst (fve q e x)] /\ (snd (fve q e x) <> [] -> fst (st q e (fst (fve q e x))) = false /\ exists r, snd (fve q e x) = COMMA :: r).
Proof.
  induction x as [|b x IH]; intros q e H; [split; [reflexivity|intros N; contradiction]|]. cbn [fve].
  destruct q; [destruct e|rewrite (H eq_refl) in *].
  - destruct (IH true false ltac:(discriminate)) as (A & B). cbn [cons1 fst snd split_list_aux st]. rewrite A. split; [reflexivity|exact B].
  - destruct (byte_eqb b x5c) eqn:E1; [destruct (IH true true ltac:(discriminate)) as (A & B); cbn [cons1 fst snd split_list_aux st]; rewrite E1, A; split; [reflexivity|exact B]|].
    destruct (byte_eqb b x22) eqn:E2; [destruct (IH false false ltac:(reflexivity)) as (A & B)|destruct (IH true false ltac:(discriminate)) as (A & B)]; cbn [cons1 fst snd split_list_aux st]; rewrite E1, E2, A; (split; [reflexivity|exact B]).
  - destruct (byte_eqb b x22) eqn:E2.
    + destruct (IH true false ltac:(discriminate)) as (A & B). cbn [cons1 fst snd split_list_aux st]. rewrite E2, A.
      replace (byte_eqb b COMMA) with false by (apply byte_eqb_eq in E2; subst b; reflexivity). split; [reflexivity|exact B].
    + destruct (byte_eqb b COMMA) eqn:E3; [apply byte_eqb_eq in E3; subst b; cbn; split; [reflexivity|intros _; split; [reflexivity|exists x; reflexivity]]|].
      destruct (IH false false ltac:(reflexivity)) as (A & B). cbn [cons1 fst snd split_list_aux st]. rewrite E2, E3, A. split; [reflexivity|exact B].
Qed.
Lemma E_word x : E (fst (fve false false x)) = if is_nil (trim (fst (fve false false x))) then [] else [trim (fst (fve false false x))].
Proof. unfold HapResp.E, split_list. rewrite (proj1 (fve_one x false false (fun _ => eq_refl))). cbn [map filter]. destruct (is_nil _); reflexivity. Qed.

Lemma shut_app a b : shut a = true -> shut (a ++ b) = shut b.
Proof.
  unfold shut. intros H. apply negb_true_iff in H. rewrite st_app, H. destruct b as [|c b]; [reflexivity|]. cbn [st]. reflexivity.
Qed.
Lemma st_blank o : Forall (fun b => is_sp_htab b = true) o -> forall q e, fst (st q e o) = q.
Proof.
  induction 1 as [|b o Hb _ IH]; intros q e; [reflexivity|]. cbn [st].
  assert (B : byte_eqb b x22 = false /\ byte_eqb b x5c = false) by (destruct (sp_cases b Hb) as [->| ->]; auto). destruct B as (-> & ->). destruct q, e; apply IH.
Qed.
Lemma shut_blank o : Forall (fun b => is_sp_htab b = true) o -> shut o = true.
Proof. intros H. unfold shut. rewrite (st_blank o H). reflexivity. Qed.
Lemma shut_trim u : shut u = true -> shut (trim u) = true.
Proof.
  destruct (HFSyntax.trim_parts u) as (o1 & o2 & H1 & H2 & Eu). rewrite Eu at 1. rewrite (shut_app _ _ (shut_blank _ H1)). unfold shut. rewrite st_app, (st_blank _ H2). auto.
Qed.

(** ** What the rewriting leaves (IV445) *)
Section Rewrite.
Variables (keep : bytes -> bool) (orig : bytes).
Hypothesis keep_nil : keep [] = true.
Hypothesis Plain : all nocrlf orig.
Local Abbreviation Kept u := (Forall (fun w => keep w = true) (E u)).
Local Abbreviation Bl o := (Forall (fun b => is_sp_htab b = true) o).

(** [pre]: what has been looked at.  Either nothing was taken out and [out]
    lies at the front, or [out] is shorter than what it came from. *)
Definition Front (pre out : bytes) : Prop := exists gap, pre = out ++ gap /\ (out = [] /\ Bl gap \/ exists g, gap = COMMA :: g /\ Bl g).

Lemma rw_kept f : forall pre p out x, orig = pre ++ x -> length x < f -> (x <> [] -> shut out = true) -> Kept out ->
  (x <> [] -> length out = p /\ Front pre out \/ length out < p < length pre) -> Kept (list_rw keep orig f (length pre) p out x).
Proof.
  induction f as [|f IH]; intros pre p out x Eo Lf Sh Ko Pl; [lia|]. destruct x as [|c x]; [exact Ko|]. specialize (Sh ltac:(discriminate)). specialize (Pl ltac:(discriminate)).
  cbn [list_rw]. pose proof Plain as Pn. rewrite Eo in Pn. assert (Hx : all nocrlf (c :: x)) by exact (HapResp.all_app_r _ _ _ Pn).
  pose proof (Forall_inv Hx) as Hc. pose proof (Forall_inv_tail Hx) as Hx'. cbv beta in Hc. cbn [length] in Lf. destruct (hap_lws c) eqn:El.
  - pose proof (HapResp.nocrlf_spht c Hc El) as Bc. replace (S (length pre)) with (length (pre ++ [c])) by (rewrite length_app; cbn; lia).
    apply IH; [rewrite <- app_assoc; exact Eo|lia|auto|exact Ko|]. intros _. destruct Pl as [(L & gap & Eg & G)|(L1 & L2)]; [left|right; rewrite length_app; cbn; lia].
    split; [exact L|]. exists (gap ++ [c]). split; [rewrite Eg, <- app_assoc; reflexivity|]. destruct G as [(-> & G)|(g & -> & G)]; [left; split; [reflexivity|]|right; exists (g ++ [c]); split; [reflexivity|]]; (apply Forall_app; split; [exact G|constructor; [exact Bc|constructor]]).
  - pose proof (HapResp.fve_app (c :: x) false false) as Ea. pose proof (E_word (c :: x)) as Ew. destruct (fve_one (c :: x) false false (fun _ => eq_refl)) as (_ & Sw).
    destruct (fve false false (c :: x)) as [w r]. cbn [fst snd] in Ea, Ew, Sw.
    assert (Hw : rtrim_lws w = trim w).
    { destruct w as [|c0 w']; [reflexivity|]. injection Ea as Ec0 Ea'. subst c0. symmetry. apply HapResp.trim_rtrim_lws; [exact Hc|exact El|]. rewrite <- Ea' in Hx'. exact (HapResp.all_app_l _ _ _ Hx'). }
    rewrite Hw. cbv zeta. set (n := length pre + length w).
    match goal with |- context [if keep (trim w) then ?a else ?b] => set (out' := if keep (trim w) then a else b) end.
    assert (Eo2 : orig = (pre ++ w) ++ r) by (rewrite Eo, <- Ea, app_assoc; reflexivity).
    assert (Ln : length (pre ++ w) = n) by (unfold n; apply length_app).
    assert (Fn : firstn n orig = pre ++ w) by (rewrite Eo2, <- Ln, List.firstn_app, List.firstn_all, Nat.sub_diag, firstn_O; apply app_nil_r).
    assert (Kw : keep (trim w) = true -> Kept w) by (intros Q; rewrite Ew; destruct (is_nil (trim w)); [constructor|constructor; [exact Q|constructor]]).
    (* the three cases *)
    assert (Hout : Kept out' /\ (r <> [] -> shut out' = true) /\ (r <> [] -> length out' = n /\ out' = pre ++ w \/ length out' < n)).
    { unfold out'. destruct (keep (trim w)) eqn:Kp.
      - specialize (Kw eq_refl). destruct Pl as [(L & gap & Eg & G)|(L1 & L2)].
        + rewrite L, Nat.eqb_refl, Fn. assert (Ep : Kept (pre ++ w) /\ shut pre = true).
          { rewrite Eg. destruct G as [(-> & G)|(g & -> & G)].
            - cbn [app]. rewrite (E_lead _ _ G). split; [exact Kw|exact (shut_blank _ G)].
            - rewrite <- app_assoc. cbn [app]. rewrite (E_app _ _ Sh), (E_lead _ _ G). split; [apply Forall_app; auto|]. rewrite (shut_app _ _ Sh). exact (shut_blank g G). }
          destruct Ep as (Ep & Sp). split; [exact Ep|]. split; [|intros _; left; auto]. intros N. rewrite (shut_app _ _ Sp). unfold shut. rewrite (proj1 (Sw N)). reflexivity.
        + replace (length out =? p) with false by (symmetry; apply Nat.eqb_neq; lia). pose proof (trim_length w) as Lt.
          assert (Kt : Kept (trim w)) by (rewrite E_trim; exact Kw).
          assert (St : r <> [] -> shut (trim w) = true) by (intros N; apply shut_trim; unfold shut; rewrite (proj1 (Sw N)); reflexivity).
          destruct out as [|b out]; cbn [is_nil app].
          * split; [exact Kt|]. split; [exact St|]. intros _. right. unfold n. lia.
          * split; [change (Kept ((b :: out) ++ COMMA :: trim w)); rewrite (E_app _ _ Sh); apply Forall_app; auto|]. split.
            -- intros N. change (shut ((b :: out) ++ COMMA :: trim w) = true). rewrite (shut_app _ _ Sh). exact (St N).
            -- intros _. right. cbn [length] in *. rewrite length_app. cbn [length]. unfold n. lia.
      - split; [exact Ko|]. split; [auto|]. intros _. right. assert (Nw : w <> []) by (intros ->; change (trim []) with (@nil byte) in Kp; rewrite keep_nil in Kp; discriminate). assert (0 < length w) by (destruct w; [contradiction|cbn; lia]).
        destruct Pl as [(L & gap & Eg & _)|(L1 & L2)]; [apply (f_equal (@length _)) in Eg; rewrite length_app in Eg|]; unfold n; lia. }
    clearbody out'. destruct Hout as (K1 & S1 & P1). destruct r as [|b r].
    + cbn [tl]. destruct f; exact K1.
    + destruct (proj2 (Sw ltac:(discriminate))) as (r0 & Er). injection Er as -> <-. cbn [tl]. replace (S n) with (length ((pre ++ w) ++ [COMMA])) by (rewrite (length_app (pre ++ w)), Ln; cbn; lia).
      apply IH; [rewrite <- (app_assoc (pre ++ w)); exact Eo2| |intros _; apply S1; discriminate|exact K1|].
      * apply (f_equal (@length _)) in Ea. rewrite length_app in Ea. cbn [length] in Ea. lia.
      * intros _. rewrite (length_app (pre ++ w)), Ln. cbn [length]. destruct (P1 ltac:(discriminate)) as [(L & Q)|L]; [left|right; lia]. split; [exact L|].
        exists [COMMA]. split; [rewrite Q; reflexivity|]. right. exists []. auto.
Qed.
End Rewrite.

(** No element "close" is left, nor "keep-alive". *)
Theorem left_clean v : all nocrlf v -> Forall (fun w => conn_keep true w = true) (E (conn_left v)).
Proof.
  intros H. unfold conn_left, conn_parse. cbn [snd]. change 0 with (length (@nil byte)) at 1. apply (rw_kept (conn_keep true) v eq_refl H); [reflexivity|lia|reflexivity|constructor|].
  intros _. left. split; [reflexivity|]. exists []. split; [reflexivity|]. left. auto.
Qed.

(** ** Whether the request that is written persists (IV446) *)

Lemma conn_values_plain r : Good r -> Forall (all nocrlf) (field_values s_connection (d_hdrs_out r)).
Proof.
  intros [Gl _ _ _]. pose proof (lower_ok _ (post_ok (hr_flags r) _ Gl)) as H. unfold d_hdrs_out. rewrite forallb_forall in H. apply Forall_forall. intros v Hv.
  unfold field_values in Hv. apply in_map_iff in Hv as (f & <- & Hf). apply filter_In in Hf as [Hf _]. specialize (H f Hf). unfold xfield_ok in H. apply andb_true_iff in H as [_ H].
  apply matchb_spec, flr_iff in H. unfold all in *. eapply Forall_impl; [|exact H]. intros b. destruct b; vm_compute; congruence.
Qed.
Lemma no_close vs : Forall (fun v => Forall (fun w => conn_keep true w = true) (E v)) vs -> existsb (bytes_eqb s_close) (map lower (list_elems vs)) = false.
Proof.
  induction 1 as [|v vs H _ IH]; [reflexivity|]. rewrite HapResp.list_elems_cons, map_app, existsb_app, IH, orb_false_r. induction H as [|w l Hw _ IHl]; [reflexivity|]. cbn [map existsb]. rewrite IHl, orb_false_r.
  destruct (bytes_eqb s_close (lower w)) eqn:Q; [|reflexivity]. apply bytes_eqb_eq in Q. unfold conn_keep, ieq in Hw. rewrite <- Q in Hw. discriminate Hw.
Qed.
Theorem closes_iff_own p r : Good r -> HFClientRead.says_close (req_fields (fwd_request p r)) = match own_conn p (d_hdrs_out r) with [] => false | _ => true end.
Proof.
  intros G. unfold HFClientRead.says_close, conn_options, fwd_request. cbn [req_fields]. rewrite fv_trimf, fwd_connection, map_app, HFField.elems_app, map_app, existsb_app, no_close.
  - unfold own_conn. destruct (_ && _ && _); reflexivity.
  - pose proof (conn_values_plain r G) as H. induction H as [|v vs Hv _ IH]; [constructor|]. cbn [map filter]. destruct (nonempty (conn_left v)); [|exact IH]. cbn [map]. constructor; [|exact IH].
    rewrite E_trim. exact (left_clean v Hv).
Qed.
Theorem persists_iff_own p r : Good r -> (HFPersist.ReqPersists false (fwd_request p r) <-> own_conn p (d_hdrs_out r) = []).
Proof.
  intros G. pose proof (closes_iff_own p r G) as C. unfold HFPersist.ReqPersists. rewrite HFPersist.persists_iff. unfold persistent. fold (HFClientRead.says_close (req_fields (fwd_request p r))). rewrite C.
  cbn [fwd_request req_version snd Nat.leb orb]. rewrite andb_true_r. destruct (own_conn p (d_hdrs_out r)); cbn; split; intros H; auto; [destruct H; discriminate|discriminate].
Qed.
Corollary persists_open p r : Good r -> closes p (d_hdrs_out r) = false -> HFPersist.ReqPersists false (fwd_request p r).
Proof. intros G H. apply (persists_iff_own p r G). unfold own_conn. rewrite H, andb_false_r. reflexivity. Qed.

(** ** The mode of a stream whose message is written (IV447) *)

(** H1S_F_WANT_CLO behind the header section, if the blocks [bs] are still
    to be written from [s] on. *)
Fixpoint want (p : phi) (e : bool) (s : wst) (bs : list hblk) : bool :=
  match bs with
  | [] => w_want_clo s
  | b :: bs' =>
      match w_ph s, b with
      | PReq, BSl m u v f => match make_reqline s v f with Some s' => want p e s' bs' | None => false end
      | PHdr, BHdr n v => match make_hdr s n v with HWrite _ s' | HSkip s' => want p e s' bs' | HFail => false end
      | PHdr, BEoh => w_want_clo (snd (eoh_conn p (no_more bs' && e) (snd (eoh_len s))))
      | _, _ => w_want_clo s
      end
  end.
(** The message leaves the mode at keep-alive. *)
Definition Open (x : phi * htx) : Prop := want (fst x) (hx_eom (snd x)) w0 (hx_blks (snd x)) = false.

Definition late (q : wph) : Prop := match q with PReq | PHdr => False | _ => True end.
Lemma want_late p e s bs : late (w_ph s) -> want p e s bs = w_want_clo s.
Proof. destruct bs as [|b bs]; [reflexivity|]. cbn [want]. destruct (w_ph s); cbn; intros H; try contradiction; reflexivity. Qed.
Lemma after_late l : late (after l). Proof. destruct l; exact I. Qed.

Lemma want_step p e c o c' r : wstep p e c o c' -> wrest p e (fst c) (snd c) = Some r -> want p e (fst c') (snd c') = want p e (fst c) (snd c).
Proof.
  intros S W0. destruct S as [s m u v f bs s' P Q|s n v bs v' s' P Q|s n v bs s' P Q|s bs P Q|s bs P Q D|s bs P Q D|s bs P Q D Nw|s x1 x2 bs P L N1 N2 B|s x bs o' s' P Q|s b bs P Q]; cbn [fst snd] in *.
  - cbn [want]. rewrite P, Q. reflexivity.
  - cbn [want]. rewrite P, Q. reflexivity.
  - cbn [want]. rewrite P, Q. reflexivity.
  - cbn [want]. rewrite P. assert (X : w_ph (snd (eoh_len s)) = PHdr /\ w_hclen (snd (eoh_len s)) = true) by (unfold eoh_len; rewrite Q; split; [exact P|reflexivity]). destruct X as (-> & X).
    rewrite (eoh_len_have _ X). reflexivity.
  - cbn [want]. change (w_ph (set_mode p (no_more bs && e) s)) with (w_ph s). rewrite P, (eoh_len_have s Q), (eoh_len_have (set_mode p _ s) Q). cbn [snd]. rewrite (eoh_conn_not _ _ s D), (eoh_conn_not _ _ (set_mode p _ s) D), set_mode_twice. reflexivity.
  - cbn [want]. rewrite P, (eoh_len_have s Q). cbn [snd]. rewrite (eoh_conn_not _ _ s D). cbn [snd]. set (s1 := set_hconn _). change (w_ph s1) with (w_ph s). rewrite P, (eoh_len_have s1 Q). cbn [snd]. rewrite (eoh_conn_have _ _ s1 eq_refl). reflexivity.
  - rewrite (want_late p e (set_ph s (after _)) bs (after_late _)). cbn [want]. rewrite P, (eoh_len_have s Q). cbn [snd]. rewrite (eoh_conn_have _ _ s D). reflexivity.
  - rewrite !want_late by (cbn; try rewrite P; exact I). reflexivity.
  - rewrite (want_late p e s) by (rewrite P; exact I). unfold make_data in Q. destruct (w_less s); [|destruct (_ <=? _)%N; [|discriminate]]; injection Q as _ <-; (rewrite want_late by exact (after_late _)); reflexivity.
  - exfalso. cbn [wrest] in W0. destruct Q as [(n & v & -> & Q)|(x & -> & L & B)]; destruct (w_ph s); try discriminate; [rewrite Q in W0; discriminate|].
    unfold make_data in W0. rewrite L in W0. replace (N.of_nat (length x) <=? w_curr s)%N with false in W0 by (symmetry; apply N.leb_gt; exact B). discriminate.
Qed.
Lemma want_run p e c o c' r : wrun p e c o c' -> wrest p e (fst c) (snd c) = Some r -> want p e (fst c') (snd c') = want p e (fst c) (snd c).
Proof.
  intros R H. induction R as [|o c1 o1 c2 R IH S]; [reflexivity|]. destruct (run_rest _ _ _ _ _ _ R H) as (r1 & H1 & _). rewrite (want_step _ _ _ _ _ _ S H1). exact IH.
Qed.
Theorem open_done p h o w : Has_text (p, h) -> Written p h o (w, []) -> w_want_clo w = false -> Open (p, h).
Proof. intros (r & T) Wr N. unfold Open. rewrite <- N. symmetry. exact (want_run _ _ _ _ _ _ Wr T). Qed.

(** What an open mode says of the header list. *)
Lemma want_hdrs p e ds hs : Forall (fun f => lower (fst f) = fst f) hs -> forall s, w_ph s = PHdr -> w_hconn s = false -> wrest p e s (map blk hs ++ BEoh :: ds) <> None -> want p e s (map blk hs ++ BEoh :: ds) = false ->
  w_clo s = false /\ conn_has s_close hs = false /\ (w_kal s || conn_has s_keep_alive hs = true \/ p_fe_scl p || p_be_scl p || p_be_clo p = false) /\ p_stopped p = false.
Proof.
  induction 1 as [|[n v] hs Ln _ IH]; intros s P Hc Wr Wa.
  - cbn [map app want] in Wa. rewrite P in Wa. assert (X : w_hconn (snd (eoh_len s)) = false /\ w_clo (snd (eoh_len s)) = w_clo s /\ w_kal (snd (eoh_len s)) = w_kal s) by (unfold eoh_len; destruct (w_hclen s); auto). destruct X as (X & Xc & Xk).
    rewrite (eoh_conn_not _ _ _ X) in Wa. cbn [snd set_hconn set_mode w_want_clo] in Wa. rewrite Xc, Xk in Wa. rewrite !orb_false_iff in Wa. destruct Wa as [[[_ A] B] D]. split; [exact A|]. split; [reflexivity|]. split; [|exact D].
    cbn [conn_has existsb]. rewrite orb_false_r. destruct (w_kal s); [left; reflexivity|right; exact B].
  - cbn [map app] in Wr, Wa. change (blk (n, v)) with (BHdr n v) in Wr, Wa. cbn [wrest] in Wr. cbn [want] in Wa. rewrite P in Wr, Wa. unfold conn_has. cbn [existsb fst snd].
    assert (Go : forall s1, w_ph s1 = PHdr -> w_hconn s1 = false -> wrest p e s1 (map blk hs ++ BEoh :: ds) <> None -> want p e s1 (map blk hs ++ BEoh :: ds) = false ->
      w_clo s1 = w_clo s || (bytes_eqb n s_connection && existsb (fun w => ieq w s_close) (list_words (S (length v)) v)) ->
      w_kal s1 = w_kal s || (bytes_eqb n s_connection && existsb (fun w => ieq w s_keep_alive) (list_words (S (length v)) v)) ->
      w_clo s = false /\ bytes_eqb n s_connection && existsb (fun w => ieq w s_close) (list_words (S (length v)) v) || conn_has s_close hs = false /\
      (w_kal s || (bytes_eqb n s_connection && existsb (fun w => ieq w s_keep_alive) (list_words (S (length v)) v) || conn_has s_keep_alive hs) = true \/ p_fe_scl p || p_be_scl p || p_be_clo p = false) /\ p_stopped p = false).
    { intros s1 P1 H1 W1 W2 E1 E2. destruct (IH s1 P1 H1 W1 W2) as (A & B & D & F). rewrite E1 in A. rewrite E2 in D. apply orb_false_iff in A as [A A']. rewrite A', B. split; [exact A|]. split; [reflexivity|]. split; [|exact F]. rewrite orb_assoc. exact D. }
    assert (Pn : forall o' r', pre o' r' <> None -> r' <> None) by (intros o' [r'|] N; [discriminate|exact N]).
    unfold make_hdr in Wr, Wa. destruct (match n with c :: _ => byte_eqb c COLON | [] => false end) eqn:Nc.
    { assert (En : bytes_eqb n s_connection = false) by (destruct n as [|c n]; [reflexivity|apply byte_eqb_eq in Nc; subst c; reflexivity]). apply (Go s P Hc Wr Wa); rewrite En, orb_false_r; reflexivity. }
    destruct (bytes_eqb n s_transfer_encoding) eqn:E1; [apply bytes_eqb_eq in E1; subst n; apply (Go s P Hc Wr Wa); change (bytes_eqb s_transfer_encoding s_connection) with false; rewrite orb_false_r; reflexivity|].
    destruct (bytes_eqb n s_content_length) eqn:E2.
    { apply bytes_eqb_eq in E2. subst n. change (bytes_eqb s_content_length s_connection) with false in *. destruct (cl_parse _ v) as [[[cl w] b]|]; [|contradiction].
      destruct (w_hclen s); [apply (Go s P Hc Wr Wa)|apply (Go (set_len_st s cl (w_less s)) P Hc (Pn _ _ Wr) Wa)]; rewrite orb_false_r; reflexivity. }
    destruct (bytes_eqb n s_connection) eqn:E3.
    { destruct (conn_parse true ix0 v) as [i v'] eqn:Ec. assert (Ei : ix_clo i = existsb (fun w => ieq w s_close) (list_words (S (length v)) v) /\ ix_kal i = existsb (fun w => ieq w s_keep_alive) (list_words (S (length v)) v)) by (unfold conn_parse in Ec; injection Ec as <- _; split; reflexivity). destruct Ei as (Ei1 & Ei2).
      destruct (is_nil v'); [apply (Go (set_conn_st s i) P Hc Wr Wa)|apply (Go (set_conn_st s i) P Hc (Pn _ _ Wr) Wa)]; cbn [set_conn_st w_clo w_kal andb]; rewrite ?Ei1, ?Ei2; reflexivity. }
    destruct (bytes_eqb n HapHeaders.s_upgrade).
    { destruct (upg_parse true ix0 v) as [i v']. destruct (is_nil v'); [apply (Go (set_ws_st s i) P Hc Wr Wa)|apply (Go (set_ws_st s i) P Hc (Pn _ _ Wr) Wa)]; cbn [set_ws_st w_clo w_kal]; rewrite orb_false_r; reflexivity. }
    destruct (bytes_eqb n s_ws_key); [apply (Go (set_wskey_st s) P Hc (Pn _ _ Wr) Wa); cbn [set_wskey_st w_clo w_kal]; rewrite orb_false_r; reflexivity|].
    destruct (bytes_eqb n s_te); [destruct (te_trailers v)|]; [apply (Go s P Hc (Pn _ _ Wr) Wa)|apply (Go s P Hc Wr Wa)|apply (Go s P Hc (Pn _ _ Wr) Wa)]; rewrite orb_false_r; reflexivity.
Qed.

Theorem open_closes p r h : D r = DFwd h -> Has_text (p, h) -> Open (p, h) -> closes p (d_hdrs_out r) = false.
Proof.
  intros HD (o & T) Op. destruct (d_message _ _ HD) as (_ & _ & He & Hb). unfold Open in Op. unfold W in T. cbn [fst snd] in *. rewrite He, Hb in *. cbn [wrest want w0 w_ph] in T, Op.
  destruct (make_reqline _ _ _) as [s1|] eqn:Q; [|discriminate]. unfold make_reqline in Q. destruct (_ || _ || _) in Q; [discriminate|]. injection Q as Q.
  change (map (fun f => BHdr (fst f) (snd f)) (d_hdrs_out r)) with (map blk (d_hdrs_out r)) in *.
  destruct (want_hdrs p true _ (d_hdrs_out r) (lower_all _) s1 ltac:(subst s1; reflexivity) ltac:(subst s1; reflexivity) ltac:(intros N; rewrite N in T; discriminate T) Op) as (_ & A & B & F).
  unfold closes. rewrite A, F, orb_false_r. cbn [orb]. replace (w_kal s1) with false in B by (subst s1; reflexivity). cbn [orb] in B. destruct B as [-> | ->]; [reflexivity|apply andb_false_r].
Qed.

(** ** Every message but the last (IV447) *)
Definition OpenBut (b : bst) : Prop := exists l tl, b_log b = l ++ tl /\ Forall Open l /\ (tl = [] \/ b_ph b <> CIdle /\ exists x, tl = [x]).

Lemma but_step b v b' : bstep b v b' -> Forall Has_text (b_log b') -> Inv b -> OpenBut b -> OpenBut b'.
Proof.
  intros S T Iv (l & tl & El & Fo & Tl). destruct S as [b p h Ph Cu Er|b s o c Cu Er Ph Sw|b x y Bu Nx Er Ph|b|b Er|b s Cu|b s r Cu|b Ph|b Ph Bu Er]; unfold OpenBut; cbn [b_log b_ph] in *; try (exists l, tl; auto; fail).
  - destruct Tl as [->|(N & _)]; [|contradiction]. rewrite app_nil_r in El. exists l, [(p, h)]. rewrite El. split; [reflexivity|]. split; [exact Fo|]. right. split; [discriminate|]. eauto.
  - exists l, tl. split; [exact El|]. split; [exact Fo|]. destruct Tl as [->|(N & X)]; [left; reflexivity|right]. split; [apply closing_not|exact X].
  - destruct (keeps b s r) eqn:Kp.
    + destruct Iv as [_ _ _ _ (done & tl' & part & El' & _ & It)]. unfold Tail in It. rewrite Cu in It. destruct It as (-> & -> & Wr).
      assert (Tx : Has_text (s_p s, s_h s)) by (rewrite El' in T; apply Forall_app in T as [_ T]; exact (Forall_inv T)).
      unfold keeps in Kp. rewrite !andb_true_iff in Kp. destruct Kp as [[[[[_ Dn] _] Nc] _] _]. apply negb_true_iff in Nc.
      assert (Pd : w_ph (fst (s_c s)) = PDone) by (destruct (w_ph (fst (s_c s))); try discriminate Dn; reflexivity).
      pose proof (run_done _ _ _ _ Wr Pd) as Bs. destruct (s_c s) as [w bs]. cbn [fst snd] in *. subst bs. pose proof (open_done _ _ _ _ Tx Wr Nc) as Op.
      exists (b_log b), []. split; [symmetry; apply app_nil_r|]. split; [|left; reflexivity]. rewrite El'. destruct Tl as [->|(_ & x & ->)].
      * rewrite app_nil_r in El. rewrite <- El', El. exact Fo.
      * rewrite El in El'. apply app_inj_tail in El' as (-> & _). apply Forall_app. auto.
    + exists l, tl. split; [exact El|]. split; [exact Fo|]. destruct Tl as [->|(N & X)]; [left; reflexivity|right]. split; [apply closing_not|exact X].
  - exists l, tl. split; [exact El|]. split; [exact Fo|]. destruct Tl as [->|(N & X)]; [left; reflexivity|contradiction].
  - exists l, tl. split; [exact El|]. split; [exact Fo|]. destruct Tl as [->|(N & X)]; [left; reflexivity|right]. split; [discriminate|exact X].
Qed.
Theorem open_but es b : brun b0 es b -> Forall Has_text (b_log b) -> OpenBut b.
Proof.
  induction 1 as [|es b1 v b2 R IH S]; intros T; [exists [], []; auto|]. destruct (step_log _ _ _ S) as (l & El). pose proof T as T'. rewrite El in T'. apply Forall_app in T' as [T' _].
  exact (but_step _ _ _ S T (inv _ _ R T') (IH T')).
Qed.
Theorem reused_open es b i x : brun b0 es b -> Forall Has_text (b_log b) -> nth_error (b_log b) i = Some x -> S i < length (b_log b) -> Open x.
Proof.
  intros R T N L. destruct (open_but _ _ R T) as (l & tl & El & Fo & Tl). rewrite El in N, L. assert (Lt : i < length l) by (rewrite length_app in L; destruct Tl as [->|(_ & y & ->)]; cbn in L; lia).
  rewrite nth_error_app1 in N by exact Lt. rewrite Forall_forall in Fo. exact (Fo x (nth_error_In _ _ N)).
Qed.

Section Source.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (HR : HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Theorem source_persists x q a : Source K Kq C cap x q a -> Open x -> HFPersist.ReqPersists false a.
Proof.
  intros S Op. pose proof (proj1 (source_text K Kok Kq C cap OK QOK HR Hcap _ _ _ S)) as Tx. destruct S as [Ok Nc (y & r & rest & len & A & F & HD & ->)].
  destruct (d_message _ _ HD) as (Dom & _). assert (B : body_whole_b (rec_from r len) = true) by (unfold in_dom in Dom; apply andb_true_iff in Dom as [_ Dom]; exact Dom).
  destruct (client_good K Kok Kq C cap OK QOK HR Hcap _ _ _ _ _ Ok Nc A F B) as (G & _ & _). destruct x as [p h]. exact (persists_open p _ G (open_closes _ _ _ HD Tx Op)).
Qed.
(** The request in the text of a message behind which another one was
    attached. *)
Theorem reused_persists es b rs i x r : brun b0 es b -> Sourced K Kq C cap (b_log b) rs -> nth_error (b_log b) i = Some x -> nth_error rs i = Some r -> S i < length (b_log b) ->
  HFPersist.ReqPersists false (snd r).
Proof.
  intros R So Nx Nr L. exact (source_persists _ _ _ (sourced_each K Kq C cap _ _ So _ _ _ Nx Nr) (reused_open _ _ _ _ R (sourced_text K Kok Kq C cap OK QOK HR Hcap _ _ So) Nx L)).
Qed.
End Source.
