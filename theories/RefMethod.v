(** REF-X02. The method for which a refusal is framed.

    [HFLimits.RefusalEntry] asks that a refusal be framed for the method
    that the octets received leave fixed, if there is one, and
    [HFDuplex.AnswersFor] that it be a method the server may assume.
    [refusal_method]: for every input there is a method that meets both,
    and it is found by looking at the input.  A complete request-line names
    it; a partial one does when whitespace has ended the method and some
    continuation is still a request-line ([Viable.viable] decides that). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Viable Grammar Spec Mono Sound Complete Prefix Dead Response HFContext HFServerRead HFDuplex HFSeq HFLimits.
Import ListNotations.

Definition ws1 := Forall (fun b => is_lenient_ws b = true).
Definition tch := Forall (fun b => is_tchar b = true).
Lemma ws_not_tchar b : is_lenient_ws b = true -> is_tchar b = false.
Proof. destruct b; vm_compute; intros; congruence. Qed.
Lemma ws_of w : matches (RStar lenient_ws) w -> ws1 w.
Proof. apply (star_charclass lenient_ws). reflexivity. Qed.
Lemma ws_plus w : matches (RPlus lenient_ws) w -> exists s r, w = s :: r /\ is_lenient_ws s = true.
Proof.
  intros H. apply seq_inv in H as (u & v & <- & U & V). destruct u as [|s u].
  - apply nullable_complete in U. discriminate U.
  - exists s,(u ++ v). split; [reflexivity|]. eapply (first_ok_sound is_lenient_ws); [|exact U]. reflexivity.
Qed.
Lemma method_tokens m : matches method_r m -> m <> [] /\ tch m.
Proof. apply (plus_charclass tchar). reflexivity. Qed.

(** What ends the method is the first octet that is no part of it. *)
Lemma method_one w m s r w' m' s' r' : ws1 w -> ws1 w' -> m <> [] -> m' <> [] -> tch m -> tch m' ->
  is_lenient_ws s = true -> is_tchar s' = false -> w ++ m ++ s :: r = w' ++ m' ++ s' :: r' -> m = m'.
Proof.
  intros W W' N N' M M' S S' E.
  assert (A : forall w m x, ws1 w -> m <> [] -> tch m -> span is_lenient_ws (w ++ m ++ x) = (w, m ++ x)).
  { intros v [|a n] x V Z T; [congruence|]. apply span_app; [exact V|]. cbn [app]. inversion T as [|? ? Ta _]; subst.
    destruct (is_lenient_ws a) eqn:L; [|reflexivity]. rewrite (ws_not_tchar _ L) in Ta. discriminate Ta. }
  pose proof (A w m (s :: r) W N M) as P. rewrite E, (A w' m' (s' :: r') W' N' M') in P. injection P as _ P.
  pose proof (span_app is_tchar m (s :: r) M (ws_not_tchar _ S)) as Q. rewrite <- P, (span_app is_tchar m' (s' :: r') M' S') in Q. congruence.
Qed.

(** A request-line in this form, whatever its profile. *)
Lemma line_method p c m t v : ReqLine p c (m,t,v) -> exists w s r, c = w ++ m ++ s :: r /\ ws1 w /\ m <> [] /\ tch m /\ is_lenient_ws s = true.
Proof.
  intros H. inversion H as [m0 t0 v0 M T V|w0 m0 w1 t0 w2 v0 w3 L W0 W1 W2 W3 M T V]; subst; destruct (method_tokens _ M) as [N K].
  - exists [],SP,(t ++ SP :: v0). repeat split; auto. constructor.
  - destruct (ws_plus _ W1) as (s & r & -> & S). exists w0,s,(r ++ t ++ w2 ++ v0 ++ w3). cbn [app]. repeat split; auto. now apply ws_of.
Qed.
Lemma rule_line c : matches rl_rule c -> exists m t v, ReqLine lenient_req c (m,t,v).
Proof.
  intros H. unfold rl_rule in H.
  apply seq_inv in H as (w0 & c1 & <- & W0 & H). apply seq_inv in H as (m & c2 & <- & M & H). apply seq_inv in H as (w1 & c3 & <- & W1 & H).
  apply seq_inv in H as (t & c4 & <- & T & H). apply seq_inv in H as (w2 & c5 & <- & W2 & H). apply seq_inv in H as (v & w3 & <- & V & W3).
  exists m,t,(version_of v). apply RL_lenient; auto.
Qed.

Definition line_byte b := negb (byte_eqb b LF).
Lemma rule_nolf c : matches rl_rule c -> ~ In LF c.
Proof.
  intros H I. pose proof (alpha_ok_sound line_byte rl_rule c ltac:(vm_compute; reflexivity) H) as F.
  rewrite Forall_forall in F. discriminate (F _ I).
Qed.
Lemma split_lf_none_in u : split_lf u = None -> ~ In LF u.
Proof.
  induction u as [|a u IH]; intros H; [intros []|]. cbn in H. destruct (byte_eqb a LF) eqn:E; [discriminate|].
  destruct (split_lf u) as [[]|]; [discriminate|]. intros [->|I]; [discriminate E|exact (IH eq_refl I)].
Qed.
Lemma split_lf_in u z : ~ In LF u -> split_lf (u ++ LF :: z) = Some (u,z).
Proof.
  induction u as [|a u IH]; intros H; [reflexivity|]. cbn. destruct (byte_eqb a LF) eqn:E; [apply byte_eqb_eq in E; subst; destruct H; now left|].
  rewrite IH; [reflexivity|]. intros I. apply H. now right.
Qed.
Definition shown := map (sub_byte CR SP).
Lemma shown_app u v : shown (u ++ v) = shown u ++ shown v.
Proof. apply map_app. Qed.
Lemma shown_twice u : shown (shown u) = shown u.
Proof. unfold shown. rewrite map_map. apply map_ext. exact sub_idem. Qed.
Lemma shown_tokens m : tch m -> shown m = m.
Proof.
  intros T. unfold shown. rewrite <- (map_id m) at 2. apply map_ext_in. intros b I. apply sub_byte_id. intros ->.
  unfold tch in T. rewrite Forall_forall in T. discriminate (T _ I).
Qed.

(** A partial line that some rule-word extends is the start of a
    request-line. *)
Lemma can_complete w z : split_lf w = None -> matches rl_rule (shown w ++ z) ->
  exists y m t v x1, ReqStart lenient_req (w ++ y) (m,t,v) x1 /\ ReqLine lenient_req (shown w ++ shown z ++ [SP]) (m,t,v).
Proof.
  intros L M.
  assert (M' : matches rl_rule (shown w ++ shown z ++ [SP])).
  { apply (cr_sp_map _ _ cr_sp_rl) in M. rewrite map_app in M.
    replace (map (sub_byte CR SP) (shown w)) with (shown w) in M by (unfold shown; rewrite map_map; symmetry; apply map_ext; exact sub_idem).
    change (map (sub_byte CR SP) z) with (shown z) in M.
    rewrite app_assoc. unfold rl_rule in M |- *.
    apply seq_inv in M as (w0 & c1 & <- & W0 & H). apply seq_inv in H as (m & c2 & <- & Mt & H). apply seq_inv in H as (w1 & c3 & <- & W1 & H).
    apply seq_inv in H as (t & c4 & <- & T & H). apply seq_inv in H as (w2 & c5 & <- & W2 & H). apply seq_inv in H as (v & w3 & <- & V & W3).
    rewrite <- !app_assoc. repeat (apply MSeq; [assumption|]).
    apply matches_star_app; [exact W3|]. apply matchb_spec. reflexivity. }
  destruct (rule_line _ M') as (m & t & v & R). exists (z ++ [SP;LF]),m,t,v,[]. split; [|exact R]. apply RS_line with (c := shown w ++ shown z ++ [SP]); [|exact R].
  assert (N : ~ In LF (w ++ z ++ [SP])).
  { intros I. apply in_app_iff in I as [I|I].
    - pose proof (split_lf_none_in _ L). auto.
    - apply in_app_iff in I as [I|[I|[]]]; [|discriminate I]. apply (rule_nolf _ M). apply in_app_iff. auto. }
  unfold pline, line, next_line. replace (w ++ z ++ [SP;LF]) with ((w ++ z ++ [SP]) ++ LF :: []) by now rewrite <- !app_assoc.
  rewrite (split_lf_in _ _ N). rewrite app_assoc, strip_cr_snoc. cbn [byte_eqb]. change (byte_eqb SP CR) with false. cbn [bare_lf bare_lf_start lenient_req bare_cr bare_cr_start].
  unfold shown. rewrite !map_app, <- app_assoc. reflexivity.
Qed.

(** Every completion of a partial line starts with it; or it ended in the
    CR of the line end. *)
Lemma completed w y c x1 : split_lf w = None -> pline lenient_req PStart (w ++ y) = LOk c x1 ->
  (exists z, shown c = shown w ++ z) \/ shown w = shown c ++ [SP].
Proof.
  intros L P. unfold pline, line, next_line in P. cbn [bare_lf bare_lf_start lenient_req bare_cr bare_cr_start] in P.
  destruct (split_lf (w ++ y)) as [[raw r]|] eqn:E; [|discriminate]. destruct (split_lf_none_app _ _ _ _ L E) as (v & -> & _).
  destruct (strip_cr (w ++ v)) as [d|] eqn:S; injection P as <- _; fold shown; rewrite shown_twice.
  - apply strip_cr_some in S. destruct v as [|b v _] using rev_ind.
    + right. rewrite app_nil_r in S. subst w. apply shown_app.
    + left. rewrite app_assoc in S. apply app_inj_tail in S as [<- _]. exists (shown v). apply shown_app.
  - left. exists (shown v). apply shown_app.
Qed.
Lemma shown_line c m t v : ReqLine lenient_req c (m,t,v) -> exists w s r, shown c = w ++ m ++ s :: r /\ ws1 w /\ m <> [] /\ tch m /\ is_lenient_ws s = true.
Proof.
  intros R. destruct (line_method _ _ _ _ _ R) as (w & s & r & -> & W & N & T & S).
  pose proof (shown_tokens _ T) as K.
  exists (shown w),(sub_byte CR SP s),(shown r). split; [unfold shown in *; rewrite !map_app; cbn [map]; now rewrite K|].
  assert (Sb : forall b, is_lenient_ws b = true -> is_lenient_ws (sub_byte CR SP b) = true) by (intros b B; unfold sub_byte; destruct (byte_eqb b CR); auto).
  repeat split; auto. unfold ws1, shown in *. rewrite Forall_map. eapply Forall_impl; [|exact W]. exact Sb.
Qed.

(** What is asked of the method. *)
Definition frames x m := (forall m' t v x1, ReqStart lenient_req x (m',t,v) x1 -> m = m') /\
  ((forall m' t v x1, ~ ReqStart lenient_req x (m',t,v) x1) -> (m <> s_HEAD /\ m <> s_CONNECT) \/ MethodFixed x m) /\
  forall f, MethodFixed x f -> m = f.

Lemma no_line_nil m t v : ~ ReqLine lenient_req [] (m,t,v).
Proof.
  intros R. destruct (line_method _ _ _ _ _ R) as (w & s & r & E & _). apply (f_equal (@length _)) in E. rewrite !length_app in E. cbn in E. lia.
Qed.
Lemma pline_later x y c x1 : pline lenient_req PStart x = LOk c x1 -> pline lenient_req PStart (x ++ y) = LOk c (x1 ++ y).
Proof. apply line_app_ok. Qed.
Lemma start_skip x x1 m t v z : pline lenient_req PStart x = LOk [] x1 -> ReqStart lenient_req x (m,t,v) z <-> ReqStart lenient_req x1 (m,t,v) z.
Proof.
  intros P. split; [|now apply RS_skip].
  intros S. inversion S as [? x2 ? ? _ Q T|? c x2 ? Q R]; subst; rewrite P in Q; [injection Q as <-; exact T|injection Q as <- _; destruct (no_line_nil _ _ _ R)].
Qed.
Lemma start_line x c x1 m t v z : pline lenient_req PStart x = LOk c x1 -> c <> [] -> ReqStart lenient_req x (m,t,v) z -> ReqLine lenient_req c (m,t,v).
Proof. intros P N S. inversion S as [? x2 ? ? _ Q T|? c' x2 ? Q R]; subst; rewrite P in Q; [injection Q as -> _; congruence|injection Q as <- _; exact R]. Qed.

(** The partial line that is only the beginning of a method: two ways on. *)
Lemma two_ways w w0 m : split_lf w = None -> shown w = w0 ++ m -> ws1 w0 -> tch m -> forall f, ~ MethodFixed w f.
Proof.
  intros L E W T f [_ F].
  assert (C : forall k, tch k -> k <> [] -> exists y t v x1, ReqStart lenient_req (w ++ y) (m ++ k,t,v) x1).
  { intros k K N. destruct (can_complete w (k ++ [SP;x2f;SP;x48;x54;x54;x50;x2f;x31;x2e;x31]) L) as (y & m' & t & v & x1 & S & R).
    - rewrite E. rewrite <- app_assoc.
      apply (ReqLine_rule lenient_req _ (m ++ k,[x2f],version_of [x48;x54;x54;x50;x2f;x31;x2e;x31])).
      replace (w0 ++ m ++ k ++ _) with (w0 ++ (m ++ k) ++ [SP] ++ [x2f] ++ [SP] ++ [x48;x54;x54;x50;x2f;x31;x2e;x31] ++ []) by now rewrite <- !app_assoc.
      apply RL_lenient; try reflexivity; try (apply matchb_spec; vm_compute; reflexivity).
      + now apply lws_star.
      + apply plus_of; [|now apply Forall_app]. intros Z. apply app_eq_nil in Z as [_ Z]. contradiction.
    - exists y,t,v,x1. replace (m ++ k) with m'; [exact S|].
      destruct (shown_line _ _ _ _ R) as (w' & s & r & E' & W' & N' & T' & S').
      assert (Eq : w' ++ m' ++ s :: r = w0 ++ (m ++ k) ++ SP :: [x2f;SP;x48;x54;x54;x50;x2f;x31;x2e;x31;SP]).
      { rewrite <- E', !shown_app, !shown_twice, (shown_tokens _ K), E, <- !app_assoc. reflexivity. }
      refine (method_one w' m' s r w0 (m ++ k) SP _ W' W N' _ T' _ S' eq_refl Eq); [|now apply Forall_app].
      intros Z. apply app_eq_nil in Z as [_ Z]. contradiction. }
  destruct (C [x58] ltac:(repeat constructor) ltac:(discriminate)) as (y1 & t1 & v1 & z1 & S1).
  destruct (C [x58;x58] ltac:(repeat constructor) ltac:(discriminate)) as (y2 & t2 & v2 & z2 & S2).
  pose proof (F _ _ _ _ _ S1) as A. rewrite <- (F _ _ _ _ _ S2) in A. apply app_inv_head in A. discriminate A.
Qed.

(** ** The method *)
Lemma nothing_fixed x : (forall f, ~ MethodFixed x f) -> (forall m t v x1, ~ ReqStart lenient_req x (m,t,v) x1) -> frames x [].
Proof.
  intros N S. split; [intros m' t v x1 R; destruct (S _ _ _ _ R)|]. split; [intros _; left; split; discriminate|]. intros f F. destruct (N _ F).
Qed.
Lemma partial_method w : split_lf w = None -> exists m, frames w m.
Proof.
  intros L.
  assert (Ns : forall m t v x1, ~ ReqStart lenient_req w (m,t,v) x1).
  { intros m t v x1 R. assert (Q : pline lenient_req PStart w = LMore) by now apply line_of_split. inversion R; congruence. }
  destruct (viable rl_rule (shown w)) eqn:V.
  - apply viable_sound in V as (z & M). destruct (can_complete _ _ L M) as (y & m & t & v & x1 & S & R).
    destruct (span is_lenient_ws (shown w)) as [w0 u] eqn:S0. destruct (span is_tchar u) as [n r] eqn:S1.
    pose proof (span_spec _ _ _ _ S0) as E0. pose proof (span_spec _ _ _ _ S1) as E1. subst u.
    pose proof (span_fst_all _ _ _ _ S0) as W0. pose proof (span_fst_all _ _ _ _ S1) as T1.
    destruct r as [|b r].
    + exists []. apply nothing_fixed; [|exact Ns]. apply (two_ways w w0 n L); auto. now rewrite app_nil_r in E0.
    + pose proof (span_rest _ _ _ _ S1) as Tb.
      assert (All : forall y m' t' v' x1', ReqStart lenient_req (w ++ y) (m',t',v') x1' -> n = [] \/ m' = n).
      { intros y' m' t' v' x1' S'. destruct n as [|a n]; [auto|]. right.
        assert (Nn : a :: n <> []) by discriminate.
        inversion S' as [? x2 ? ? _ P T|? c x2 ? P R']; subst.
        - exfalso. destruct (completed _ _ _ _ L P) as [(z' & Z)|Z]; rewrite E0 in Z; [destruct w0; discriminate Z|].
          assert (length (w0 ++ (a :: n) ++ b :: r) = length (shown [] ++ [SP])) as Le by now rewrite Z. rewrite !length_app in Le. cbn in Le. lia.
        - destruct (shown_line _ _ _ _ R') as (w' & s & r' & Ec & W' & N' & T' & S2).
          destruct (completed _ _ _ _ L P) as [(z' & Z)|Z]; rewrite E0, Ec in Z.
          + eapply (method_one w' m' s r' w0 (a :: n) b (r ++ z')); eauto. rewrite Z, <- !app_assoc. reflexivity.
          + eapply (method_one w' m' s (r' ++ [SP]) w0 (a :: n) b r); eauto. rewrite Z, <- !app_assoc. reflexivity. }
      destruct n as [|a n].
      * exfalso. destruct (shown_line _ _ _ _ R) as (w' & s & r' & Ec & W' & N' & T' & S2).
        rewrite !shown_app, !shown_twice in Ec. rewrite E0 in Ec. cbn [app] in Ec.
        assert (B : is_lenient_ws b = false) by (apply (span_rest _ _ _ _ S0)).
        pose proof (span_app is_lenient_ws w0 (b :: r ++ (shown z ++ shown [SP])) W0 B) as X.
        replace (w0 ++ b :: r ++ shown z ++ shown [SP]) with ((w0 ++ b :: r) ++ shown z ++ shown [SP]) in X by now rewrite <- app_assoc.
        rewrite Ec in X. destruct m as [|a m]; [congruence|]. inversion T' as [|? ? Ta _]; subst.
        assert (A : is_lenient_ws a = false) by (destruct (is_lenient_ws a) eqn:Q; [rewrite (ws_not_tchar _ Q) in Ta; discriminate Ta|reflexivity]).
        pose proof (span_app is_lenient_ws w' ((a :: m) ++ s :: r') W' A) as Y. cbn [app] in Y. cbn [app] in X. rewrite Y in X. injection X as _ -> _. congruence.
      * exists m. destruct (All _ _ _ _ _ S) as [Z| ->]; [discriminate Z|].
        assert (F : MethodFixed w (a :: n)).
        { split; [exists y,t,v,x1; exact S|]. intros y' m' t' v' x' S'. destruct (All _ _ _ _ _ S') as [Z|Z]; [discriminate Z|exact Z]. }
        split; [intros m' t' v' x' S'; destruct (Ns _ _ _ _ S')|]. split; [auto|]. intros f [_ G]. symmetry. rewrite (G _ _ _ _ _ S). reflexivity.
  - exists []. apply nothing_fixed; [|exact Ns]. intros f [(y & t & v & x1 & S) _].
    assert (D : forall c z, matches rl_rule c -> shown c = shown w ++ z -> False).
    { intros c z M E. rewrite (dead_viable rl_rule (shown w) c z cr_sp_rl M E) in V. discriminate V. }
    inversion S as [? x2 ? ? _ P T|? c x2 ? P R']; subst.
    + destruct (completed _ _ _ _ L P) as [(z' & Z)|Z].
      * destruct (shown w); [rewrite viable_rl_nil in V; discriminate V|discriminate Z].
      * rewrite Z in V. vm_compute in V. discriminate V.
    + destruct (completed _ _ _ _ L P) as [(z' & Z)|Z]; [exact (D _ _ (ReqLine_rule _ _ _ R') Z)|].
      destruct (rule_line _ (ReqLine_rule _ _ _ R')) as (m & t' & v' & R2).
      assert (M : matches rl_rule (c ++ [SP])).
      { inversion R2; subst; [|].
        - apply (ReqLine_rule lenient_req _ (m,t',version_of v0)). replace ((m ++ SP :: t' ++ SP :: v0) ++ [SP]) with ([] ++ m ++ [SP] ++ t' ++ [SP] ++ v0 ++ [SP]) by (cbn; rewrite <- !app_assoc; cbn; now rewrite <- !app_assoc).
          apply RL_lenient; auto; apply matchb_spec; reflexivity.
        - apply (ReqLine_rule lenient_req _ (m,t',version_of v0)). rewrite <- !app_assoc. apply RL_lenient; auto. apply matches_star_app; [assumption|]. apply matchb_spec; reflexivity. }
      apply (D _ [] M). rewrite app_nil_r, shown_app, Z. reflexivity.
Qed.

Theorem some_frames : forall n x, length x <= n -> exists m, frames x m.
Proof.
  induction n as [|n IH]; intros x Le.
  - destruct x; [|cbn in Le; lia]. now apply partial_method.
  - destruct (pline lenient_req PStart x) as [c x1| |] eqn:P.
    + destruct c as [|a c].
      * destruct (IH x1) as (m & M1 & M2 & M3); [pose proof (line_length _ _ _ _ _ P); lia|].
        assert (Fx : forall f, MethodFixed x f <-> MethodFixed x1 f).
        { intros f. unfold MethodFixed. split; intros [(y & t & v & z & S) F]; (split; [exists y,t,v,z; apply (start_skip _ _ _ _ _ _ (pline_later _ y _ _ P)); exact S|]);
            intros y' m' t' v' z' S'; eapply F; apply (start_skip _ _ _ _ _ _ (pline_later _ y' _ _ P)); exact S'. }
        exists m. split; [intros m' t v z S; apply (M1 m' t v z); now apply (start_skip _ _ _ _ _ _ P)|]. split.
        -- intros N. destruct M2 as [M2|M2]; [|auto|right; now apply Fx].
           intros m' t v z S. apply (N m' t v z). now apply (start_skip _ _ _ _ _ _ P).
        -- intros f F. apply M3. now apply Fx.
      * destruct (answers_for x) as (m & A1 & A2). exists m. split; [exact A1|]. split; [intros N; destruct (A2 N) as [X|[_ X]]; auto|].
        intros f [(y & t & v & z & S) _]. pose proof (start_line _ _ _ _ _ _ _ (pline_later _ y _ _ P) ltac:(discriminate) S) as R.
        apply (A1 f t v x1). now apply RS_line with (c := a :: c).
    + exfalso. unfold pline, line, next_line in P. destruct (split_lf x) as [[raw r]|]; [|discriminate P]. destruct (strip_cr raw); discriminate P.
    + apply partial_method. eapply line_more_split. exact P.
Qed.

(** For every input and status there is a method that the server may frame
    its refusal for, and it is the one already fixed, if one is. *)
Theorem refusal_method x st : exists m, AnswersFor x m /\ RefusalEntry x (Refused st m).
Proof.
  destruct (blank x) eqn:B.
  - exists []. split; [split|].
    + intros m' t v x1 R. destruct (blank_no_start _ _ _ _ B R).
    + intros _. left. split; discriminate.
    + intros N. congruence.
  - destruct (some_frames _ x (le_n _)) as (m & M1 & M2 & M3). exists m. split; [split; [exact M1|]|].
    + intros N. destruct (M2 N) as [X|X]; auto.
    + intros _ f F. exact (M3 _ F).
Qed.
