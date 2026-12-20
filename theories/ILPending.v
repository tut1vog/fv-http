(** * Waiting and the prefix closure of the accepted language (IL141–IL150)

    [ILWeak] reduced membership in [ILw fam_spec] to one question about
    [spec lenient]: on an input where it answers [ONeedMore], is there an
    extension that it accepts with nothing left ([Extendable])?  This file
    asks how far [ONeedMore] reflects the prefix closure of the accepted
    language.

    - IL141 (audit): [spec] maps both [More] and [OutOfFuel] to
      [ONeedMore]; with the fuel [spec] gives, [OutOfFuel] never occurs
      ([Dead.exec_fuel_no_oof]), so [ONeedMore] is exactly [More]
      ([spec_pending_more]).  With fuel 0 the executor does run out
      ([oof_zero]): the two are distinct results, and only fuel separates
      them.
    - IL142 (fuel): no fuel makes a pending input accepted
      ([pending_never_accepts]); a smaller fuel never decides it
      ([pending_low_fuel]); a settled result stays the same under more
      fuel ([settled_fuel]).
    - IL143–IL144: the accepted language [LAcc p] is defined by the RFC
      relation [Req], not the executor; [Extendable p] is its prefix
      closure ([extendable_rel]); semantic waiting [SemWait p] is a proper
      prefix of an accepted message.
    - IL146 (completeness of waiting): every proper prefix of an accepted
      message is reported [ONeedMore] ([semwait_pending]).
    - IL145 (soundness of waiting) fails: [ONeedMore] does not imply
      [Extendable].  A partial Connection field line whose value already
      contains a control octet other than NUL, CR, LF and HTAB is pending,
      yet no extension is accepted at all, under every profile
      ([conn_doomed]); [x_conn] is such an input for [lenient] and
      [strict] ([x_conn_pending]).  The executor's early checks
      ([Dead.exec_wait_not_dead]: [HeadDead], [BodyDead]) judge partial
      request-lines, field names and chunk lines, and complete lines, but
      not a partial field value; [x_conn] is neither [HeadDead] nor
      [BodyDead] ([x_conn_not_dead]).
    - IL147: on a pending input, [SemWait] coincides with [Extendable] and
      its failure with [Doomed] ([pending_char]); [LiveP lenient] and
      [LiveP strict] are false ([not_live_lenient], [not_live_strict]).
    - IL148: restricted to the inputs that are [qw_bytes] of a write, the
      two-way reduction holds at the HTTP level: [ILw fam_spec] is
      decidable on writes iff deadness is decidable on the pending
      [qw_bytes] ([ilw_dec_of_dead], [dead_dec_of_ilw]); [qw_bytes] is not
      onto ([qw_bytes_not_onto]), so this is weaker than the abstract
      statement.
    - IL149: [ILWeak.ilw_b] with a sound deadness test is a sound
      under-approximation, with a complete one a complete
      over-approximation ([ilw_b_sound], [ilw_b_complete]);
      [conn_b] is a sound, decidable deadness test ([conn_b_doomed]).
    - IL150: [pending_closure].

    No axioms; SD untouched; observation and profiles unchanged. *)

From Stdlib Require Import List Bool Arith Lia Strings.Byte.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec SpecStructure ReqFwd Main ILCore ILProfile ILWeak.
From FvHttp Require Prefix Sound Dead.
Import ListNotations.

(** ** IL141: what [ONeedMore] stands for *)

Theorem spec_pending_more p x : spec p x = ONeedMore <-> exec_fuel p (S (length x)) x = More.
Proof.
  unfold spec. destruct (exec_fuel p (S (length x)) x) as [[r c] rest| s | |] eqn:E;
    split; intros H; try discriminate H; try reflexivity.
  exfalso. exact (Dead.exec_fuel_no_oof p x E).
Qed.

Theorem oof_zero p x : exec_fuel p 0 x = OutOfFuel.
Proof. reflexivity. Qed.

(** ** IL142: fuel *)

Lemma extend_nil {A} (r : res A) : Prefix.extend [] r = r.
Proof. destruct r; cbn; try rewrite app_nil_r; reflexivity. Qed.

Theorem settled_fuel p n m x : n <= m -> Prefix.settled (exec_fuel p n x) -> exec_fuel p m x = exec_fuel p n x.
Proof.
  intros Hle Hs. pose proof (Prefix.exec_fuel_prefix p n m x [] Hle Hs) as E.
  rewrite app_nil_r, extend_nil in E. exact E.
Qed.

Theorem pending_never_accepts p x : spec p x = ONeedMore ->
  forall n r c rest, exec_fuel p n x <> Ok (r, c) rest.
Proof.
  intros P n r c rest E. apply Sound.exec_fuel_sound in E.
  destruct (spec_complete _ _ _ _ _ E) as (r' & c' & E' & _). congruence.
Qed.

Theorem pending_low_fuel p x n : spec p x = ONeedMore -> n <= S (length x) ->
  exec_fuel p n x = More \/ exec_fuel p n x = OutOfFuel.
Proof.
  intros P Hle. apply spec_pending_more in P.
  destruct (exec_fuel p n x) as [a rest|s| |] eqn:E; auto; exfalso.
  - assert (Hs : Prefix.settled (exec_fuel p n x)) by (rewrite E; exact I).
    rewrite (settled_fuel p n _ x Hle Hs), E in P. discriminate P.
  - assert (Hs : Prefix.settled (exec_fuel p n x)) by (rewrite E; exact I).
    rewrite (settled_fuel p n _ x Hle Hs), E in P. discriminate P.
Qed.

(** ** IL143–IL144: the accepted language and its prefixes, from [Req] *)

Definition LAcc (p : Profile) (z : bytes) : Prop := exists r c, Req p z r [] c.

Definition SemWait (p : Profile) (x : bytes) : Prop := PrefL (LAcc p) x /\ ~ LAcc p x.

Theorem lacc_spec p z : LAcc p z <-> exists r c, spec p z = OAccept r [] c.
Proof.
  split.
  - intros (r & c & H). destruct (spec_complete _ _ _ _ _ H) as (r' & c' & E & _). eauto.
  - intros (r & c & E). exists r, c. exact (spec_accept _ _ _ _ _ E).
Qed.

Theorem extendable_rel p x : Extendable p x <-> PrefL (LAcc p) x.
Proof.
  split.
  - intros (y & r & c & E). exists y. apply lacc_spec. eauto.
  - intros (y & H). apply lacc_spec in H as (r & c & E). exists y, r, c. exact E.
Qed.

(** ** IL146: every proper prefix of an accepted message waits *)

Theorem semwait_pending p x : SemWait p x -> spec p x = ONeedMore.
Proof.
  intros (He & Hn). apply extendable_rel, extendable_ext in He.
  assert (Hf : ~ Full (f_spec p) x).
  { intros (v & E). unfold f_spec, tri_of in E. apply Hn, lacc_spec.
    destruct (spec p x) as [r rest c| |]; try discriminate. injection E as _ ->. eauto. }
  pose proof (ext_pending _ (f_spec_acc p) (f_spec_rej p) x He Hf) as P.
  unfold Pending, f_spec, tri_of in P. destruct (spec p x); congruence.
Qed.

Lemma pending_not_lacc p x : spec p x = ONeedMore -> ~ LAcc p x.
Proof. intros P H. apply lacc_spec in H as (r & c & E). congruence. Qed.

(** ** IL147: waiting = semantic waiting or doomed *)

Theorem pending_char p x : spec p x = ONeedMore ->
  (SemWait p x <-> Extendable p x) /\ (~ Extendable p x <-> Doomed (f_spec p) x).
Proof.
  intros P. split.
  - rewrite extendable_rel. split; [intros [H _]; exact H|]. intros H. split; [exact H|exact (pending_not_lacc p x P)].
  - assert (Pe : Pending (f_spec p) x) by (unfold Pending, f_spec, tri_of; rewrite P; reflexivity).
    rewrite extendable_ext. exact (pending_dead_doomed _ (f_spec_acc p) (f_spec_sfx p) (f_spec_trim p) x Pe).
Qed.

(** *** A pending input that no extension can complete *)

(** "GET / HTTP/1.1" *)
Definition rl11 : bytes := [x47; x45; x54; x20; x2f; x20; x48; x54; x54; x50; x2f; x31; x2e; x31].
(** "Connection" *)
Definition s_Conn : bytes := [x43; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e].

(** A request line, then a Connection field line not yet ended. *)
Definition conn_pre (r : bytes) : bytes := rl11 ++ CR :: LF :: s_Conn ++ COLON :: r.

Lemma not_in_lit (u : bytes) b : forallb (fun a => negb (byte_eqb a b)) u = true -> ~ In b u.
Proof.
  intros H Hi. rewrite forallb_forall in H. specialize (H b Hi).
  rewrite (proj2 (byte_eqb_eq b b) eq_refl) in H. discriminate H.
Qed.

Lemma pline_rl p z : pline p PStart (rl11 ++ CR :: LF :: z) = LOk rl11 z.
Proof.
  unfold pline, line, next_line.
  replace (rl11 ++ CR :: LF :: z) with ((rl11 ++ [CR]) ++ LF :: z) by (rewrite <- app_assoc; reflexivity).
  rewrite split_lf_cut by (apply not_in_lit; reflexivity).
  cbn. destruct (bare_cr_start p); reflexivity.
Qed.

Lemma head_rl p z rl fs x' : Head p (rl11 ++ CR :: LF :: z) rl fs x' -> Fields p PFields None true z fs x'.
Proof.
  intros H. remember (rl11 ++ CR :: LF :: z) as u eqn:Eu.
  destruct H as [x x1 rl0 fs0 x0 _ Hp _|x c x1 rl0 fs0 x0 Hp _ Hf]; subst x; rewrite pline_rl in Hp.
  - discriminate Hp.
  - injection Hp as _ <-. exact Hf.
Qed.

Lemma split_lf_none u : ~ In LF u -> split_lf u = None.
Proof.
  induction u as [|a u IH]; intros H; [reflexivity|]. cbn.
  destruct (byte_eqb a LF) eqn:E; [apply byte_eqb_eq in E; subst; exfalso; apply H; left; reflexivity|].
  rewrite IH; [reflexivity|]. intros Hi. apply H. right. exact Hi.
Qed.

Lemma sb_lit bcr h z : ~ In CR h -> Dead.sb bcr (h ++ z) = h ++ Dead.sb bcr z.
Proof.
  intros Hh. unfold Dead.sb. destruct bcr; [|reflexivity]. rewrite map_app. f_equal.
  induction h as [|a h IH]; [reflexivity|]. cbn. rewrite Viable.sub_byte_id.
  - rewrite IH; [reflexivity|]. intros Hi. apply Hh. right. exact Hi.
  - intros E. apply Hh. left. exact E.
Qed.

Lemma sb_in bcr b z : In b z -> b <> CR -> In b (Dead.sb bcr z).
Proof.
  intros Hi Hb. unfold Dead.sb. destruct bcr; [|exact Hi].
  rewrite <- (Viable.sub_byte_id b Hb). apply in_map. exact Hi.
Qed.

Lemma conn_line p pos r y c x1 : ~ In LF r ->
  pline p pos ((s_Conn ++ COLON :: r) ++ y) = LOk c x1 ->
  exists s, c = s_Conn ++ COLON :: s /\ (forall b, In b r -> b <> CR -> In b s).
Proof.
  intros HL Hp. unfold pline in Hp.
  assert (Hn : split_lf (s_Conn ++ COLON :: r) = None).
  { apply split_lf_none. intros Hi. apply in_app_iff in Hi as [Hi|[Hi|Hi]].
    - exact (not_in_lit s_Conn LF eq_refl Hi).
    - discriminate Hi.
    - exact (HL Hi). }
  apply (Dead.line_app_more _ _ _ _ _ _ Hn) in Hp as (x' & w & Hx & ->).
  assert (HCR : ~ In CR (s_Conn ++ [COLON])) by (apply not_in_lit; reflexivity).
  destruct Hx as [->|Hx].
  - exists (Dead.sb (bare_cr p pos) (r ++ w)). split.
    + replace ((s_Conn ++ COLON :: r) ++ w) with ((s_Conn ++ [COLON]) ++ (r ++ w))
        by (rewrite <- !app_assoc; reflexivity).
      rewrite sb_lit by exact HCR. rewrite <- app_assoc. reflexivity.
    + intros b Hb Hc. apply sb_in; [apply in_or_app; left; exact Hb|exact Hc].
  - revert HL Hx. destruct r as [|a r0] using rev_ind; intros HL Hx.
    + exfalso. change (s_Conn ++ [COLON]) with ((s_Conn ++ []) ++ [COLON]) in Hx.
      rewrite app_nil_r in Hx. apply app_inj_tail in Hx as [_ Hx]. discriminate Hx.
    + replace (s_Conn ++ COLON :: r0 ++ [a]) with ((s_Conn ++ COLON :: r0) ++ [a]) in Hx
        by (rewrite <- app_assoc; reflexivity).
      apply app_inj_tail in Hx as [<- ->].
      exists (Dead.sb (bare_cr p pos) (r0 ++ w)). split.
      * replace ((s_Conn ++ COLON :: r0) ++ w) with ((s_Conn ++ [COLON]) ++ (r0 ++ w))
          by (rewrite <- !app_assoc; reflexivity).
        rewrite sb_lit by exact HCR. rewrite <- app_assoc. reflexivity.
      * intros b Hb Hc. apply sb_in; [|exact Hc]. apply in_or_app. left.
        apply in_app_iff in Hb as [Hb|[Hb|[]]]; [exact Hb|]. subst b. contradiction.
Qed.

Lemma ltrim_in b u : is_sp_htab b = false -> In b u -> In b (ltrim u).
Proof.
  intros Hs. induction u as [|a u IH]; [intros []|]. cbn. destruct (is_sp_htab a) eqn:E.
  - intros [<-|H]; [congruence|exact (IH H)].
  - exact (fun H => H).
Qed.

Lemma rtrim_in b u : is_sp_htab b = false -> In b u -> In b (rtrim u).
Proof. intros Hs H. unfold rtrim. apply -> in_rev. apply ltrim_in; [exact Hs|]. apply -> in_rev. exact H. Qed.

Lemma trim_in b u : is_sp_htab b = false -> In b u -> In b (trim u).
Proof. intros Hs H. unfold trim. apply rtrim_in; [exact Hs|]. apply ltrim_in; assumption. Qed.

Lemma fvalue_in p pos b r : b <> x00 -> In b r -> In b (fvalue p pos r).
Proof.
  intros H0 H. unfold fvalue. destruct (nul_sp p pos); [|exact H].
  apply in_map_iff. exists b. split; [|exact H]. unfold sub_byte.
  destruct (byte_eqb b x00) eqn:E; [apply byte_eqb_eq in E; contradiction|reflexivity].
Qed.

Lemma flush_inv p pos n r o : flush p pos (Some (n, r)) = Some o -> o = [(n, trim (fvalue p pos r))].
Proof. unfold flush. destruct (matchb _ _); congruence. Qed.

(** A byte that survives trimming and NUL replacement, once in the
    pending value, is in the value of the field that is flushed. *)
Lemma fields_keep p pos b : b <> x00 -> is_sp_htab b = false ->
  forall cur first x fs x', Fields p pos cur first x fs x' ->
  forall n r, cur = Some (n, r) -> In b r -> exists v, In (n, v) fs /\ In b v.
Proof.
  intros H0 Hs cur first x fs x' H.
  induction H as [cur first x x' o Hp Hf|cur first x x1 n0 r0 o fs x' Hp Hn Hf HF IH
                 |cur first x x1 n0 w r0 o fs x' Hw Hp Hn Hne Hwf Hf HF IH|x x1 b0 c fs x' Hc Hp Hb HF IH
                 |first x x1 n0 r0 b0 c k fs x' Hu Hp Hb HF IH]; intros n r Ec Hr.
  - subst cur. apply flush_inv in Hf. subst o. exists (trim (fvalue p pos r)).
    split; [left; reflexivity|apply trim_in, fvalue_in; assumption].
  - subst cur. apply flush_inv in Hf. subst o. exists (trim (fvalue p pos r)).
    split; [apply in_or_app; left; left; reflexivity|apply trim_in, fvalue_in; assumption].
  - subst cur. apply flush_inv in Hf. subst o. exists (trim (fvalue p pos r)).
    split; [apply in_or_app; left; left; reflexivity|apply trim_in, fvalue_in; assumption].
  - discriminate Ec.
  - injection Ec as <- <-. apply (IH n0 _ eq_refl). apply in_or_app. left. apply rtrim_in; assumption.
Qed.

Lemma field_name_nocolon n : matches field_name n -> ~ In COLON n.
Proof.
  intros H Hi. assert (A : alpha_ok (fun b => negb (byte_eqb b COLON)) field_name = true) by (vm_compute; reflexivity).
  pose proof (alpha_ok_sound _ _ _ A H) as F. rewrite Forall_forall in F. specialize (F _ Hi).
  rewrite (proj2 (byte_eqb_eq COLON COLON) eq_refl) in F. discriminate F.
Qed.

Lemma colon_split n r n' r' : ~ In COLON n -> ~ In COLON n' ->
  n' ++ COLON :: r' = n ++ COLON :: r -> n' = n /\ r' = r.
Proof.
  revert n. induction n' as [|a n' IH]; intros [|c n] Hn Hn' E; cbn [app] in E.
  - injection E as ->. auto.
  - injection E as <- _. exfalso. apply Hn. left. reflexivity.
  - injection E as -> _. exfalso. apply Hn'. left. reflexivity.
  - injection E as -> E. destruct (IH n (fun H => Hn (or_intror H)) (fun H => Hn' (or_intror H)) E) as [-> ->]. auto.
Qed.

Lemma sp_htab_no_ctl b : is_sp_htab b = true -> no_ctl b = true.
Proof.
  unfold is_sp_htab. intros H. apply orb_true_iff in H as [H|H]; apply byte_eqb_eq in H; subst; reflexivity.
Qed.

Lemma fields_conn p r y fs x' b : ~ In LF r -> In b r -> b <> x00 -> b <> CR -> is_sp_htab b = false ->
  Fields p PFields None true ((s_Conn ++ COLON :: r) ++ y) fs x' -> exists v, In (s_Conn, v) fs /\ In b v.
Proof.
  intros HL Hb H0 HCR Hs H. remember ((s_Conn ++ COLON :: r) ++ y) as u eqn:Eu.
  remember (@None (bytes * bytes)) as cur eqn:Ec.
  destruct H as [cur first x x' o Hp Hf|cur first x x1 n r0 o fs x' Hp Hn Hf HF
                |cur first x x1 n w r0 o fs x' Hw Hp Hn Hne Hwf Hf HF|x x1 b0 c fs x' Hc Hp Hb0 HF
                |first x x1 n r0 b0 c k fs x' Hu Hp Hb0 HF]; subst x.
  - apply conn_line in Hp as (s & Es & _); [|exact HL]. discriminate Es.
  - apply conn_line in Hp as (s & Es & Hin); [|exact HL].
    apply colon_split in Es as [-> ->]; [|apply not_in_lit; reflexivity|exact (field_name_nocolon _ Hn)].
    subst cur. cbn in Hf. injection Hf as <-. cbn [app].
    exact (fields_keep _ _ _ H0 Hs _ _ _ _ _ HF _ _ eq_refl (Hin b Hb HCR)).
  - rewrite app_assoc in Hp. apply conn_line in Hp as (s & Es & _); [|exact HL].
    apply colon_split in Es as [Ew _]; [|apply not_in_lit; reflexivity|].
    + exfalso. destruct (exists_last Hne) as (w0 & a & ->).
      rewrite app_assoc in Ew. change s_Conn with ([x43; x6f; x6e; x6e; x65; x63; x74; x69; x6f] ++ [x6e]) in Ew.
      apply app_inj_tail in Ew as [_ ->]. rewrite forallb_app in Hwf. apply andb_true_iff in Hwf as [_ Hwf].
      discriminate Hwf.
    + intros Hi. apply in_app_iff in Hi as [Hi|Hi]; [exact (field_name_nocolon _ Hn Hi)|].
      rewrite forallb_forall in Hwf. specialize (Hwf _ Hi). discriminate Hwf.
  - apply conn_line in Hp as (s & Es & _); [|exact HL]. injection Es as -> _. discriminate Hb0.
  - discriminate Ec.
Qed.

(** IL145 fails: under every profile, no extension of [conn_pre r] is
    accepted when the pending Connection value [r] holds a control octet
    other than NUL and CR (and no LF). *)
Theorem conn_doomed p r b : ~ In LF r -> In b r -> no_ctl b = false -> b <> x00 -> b <> CR ->
  forall y rq rest c, spec p (conn_pre r ++ y) <> OAccept rq rest c.
Proof.
  intros HL Hb Hc H0 HCR y rq rest c E. apply spec_accept in E.
  assert (Hs : is_sp_htab b = false)
    by (apply not_true_iff_false; intros H; rewrite (sp_htab_no_ctl _ H) in Hc; discriminate Hc).
  remember (conn_pre r ++ y) as z eqn:Ez.
  destruct E as [x m t maj minor fs x1 body tr x' forced close Hh _ _ _ Hconn _ _]. subst x.
  replace (conn_pre r ++ y) with (rl11 ++ CR :: LF :: (s_Conn ++ COLON :: r) ++ y) in Hh
    by (unfold conn_pre; rewrite <- app_assoc; reflexivity).
  apply head_rl, (fields_conn _ _ _ _ _ b HL Hb H0 HCR Hs) in Hh as (v & Hv & Hbv).
  unfold conn_noctl in Hconn. rewrite forallb_forall in Hconn.
  assert (Hin : In v (field_values s_connection fs)).
  { unfold field_values. apply in_map_iff. exists (s_Conn, v). split; [reflexivity|].
    apply filter_In. split; [exact Hv|reflexivity]. }
  specialize (Hconn v Hin). rewrite forallb_forall in Hconn. rewrite (Hconn b Hbv) in Hc. discriminate Hc.
Qed.

Corollary conn_not_extendable p r b : ~ In LF r -> In b r -> no_ctl b = false -> b <> x00 -> b <> CR ->
  Doomed (f_spec p) (conn_pre r) /\ ~ Extendable p (conn_pre r).
Proof.
  intros HL Hb Hc H0 HCR.
  assert (D : Doomed (f_spec p) (conn_pre r)).
  { intros y v rest E. unfold f_spec, tri_of in E.
    destruct (spec p (conn_pre r ++ y)) as [rq rr c| |] eqn:S; try discriminate.
    exact (conn_doomed p r b HL Hb Hc H0 HCR y rq rr c S). }
  split; [exact D|]. rewrite extendable_ext. exact (doomed_dead _ _ D).
Qed.

(** "GET / HTTP/1.1" CRLF "Connection: " 0x01 *)
Definition x_conn : bytes := conn_pre [x20; x01].

Theorem x_conn_pending : spec lenient x_conn = ONeedMore /\ spec strict x_conn = ONeedMore.
Proof. split; vm_compute; reflexivity. Qed.

Theorem x_conn_doomed p : Doomed (f_spec p) x_conn /\ ~ Extendable p x_conn.
Proof.
  apply (conn_not_extendable p _ x01).
  - apply not_in_lit. reflexivity.
  - right. left. reflexivity.
  - reflexivity.
  - discriminate.
  - discriminate.
Qed.

(** The executor's own liveness guarantee does not exclude it. *)
Theorem x_conn_not_dead : ~ HeadDead x_conn /\ ~ BodyDead x_conn.
Proof. apply (Dead.exec_wait_not_dead lenient). apply spec_pending_more. exact (proj1 x_conn_pending). Qed.

Theorem not_live_lenient : ~ LiveP lenient.
Proof. intros H. exact (proj2 (x_conn_doomed lenient) (H _ (proj1 x_conn_pending))). Qed.

Theorem not_live_strict : ~ LiveP strict.
Proof. intros H. exact (proj2 (x_conn_doomed strict) (H _ (proj2 x_conn_pending))). Qed.

(** ** IL148: the reduction on writes *)

Lemma bytes_dec (u v : bytes) : {u = v} + {u <> v}.
Proof. apply list_eq_dec, Byte.byte_eq_dec. Qed.

Definition PendW (w : qwrite) : Prop := spec lenient (qw_bytes w) = ONeedMore.

Theorem ilw_dec_of_dead :
  (forall w, PendW w -> {~ Extendable lenient (qw_bytes w)} + {~ ~ Extendable lenient (qw_bytes w)}) ->
  forall w, {ILw fam_spec w} + {~ ILw fam_spec w}.
Proof.
  intros dd w. pose proof (ilw_cases w) as H. unfold PendW in dd.
  destruct (spec lenient (qw_bytes w)) as [rq r c|s|] eqn:E.
  - destruct (bytes_dec (req_method rq) (qw_m w)) as [H1|H1];
      [|right; intros W; apply H in W as (W & _); exact (H1 W)].
    destruct (bytes_dec (req_target rq) (qw_t w)) as [H2|H2];
      [|right; intros W; apply H in W as (_ & W & _); exact (H2 W)].
    destruct (bytes_dec (req_body rq) (qw_body w)) as [H3|H3];
      [|right; intros W; apply H in W as (_ & _ & W & _); exact (H3 W)].
    destruct r as [|a r]; [left; apply H; auto|right; intros W; apply H in W as (_ & _ & _ & W); discriminate W].
  - left. apply H. exact I.
  - destruct (dd w E) as [D|D]; [left; apply H; exact D|right; intros W; exact (D (proj1 H W))].
Qed.

Theorem dead_dec_of_ilw :
  (forall w, {ILw fam_spec w} + {~ ILw fam_spec w}) ->
  forall w, PendW w -> {~ Extendable lenient (qw_bytes w)} + {~ ~ Extendable lenient (qw_bytes w)}.
Proof.
  intros wd w P. pose proof (ilw_cases w) as H. unfold PendW in P. rewrite P in H.
  destruct (wd w) as [W|W]; [left; exact (proj1 H W)|right; intros D; exact (W (proj2 H D))].
Qed.

(** [qw_bytes] is not onto: the abstract [ILWeak.dead_dec_of] does not
    transfer by itself. *)
Theorem qw_bytes_not_onto : forall w, qw_bytes w <> [].
Proof.
  intros w E. apply (f_equal (@length byte)) in E. revert E.
  unfold qw_bytes, qser. rewrite !length_app. cbn [length]. lia.
Qed.

(** ** IL149: bridging to [ilw_b] *)

Theorem ilw_b_sound dd :
  (forall x, spec lenient x = ONeedMore -> dd x = true -> ~ Extendable lenient x) ->
  forall w, ilw_b dd w = true -> ILw fam_spec w.
Proof.
  intros Hd w. rewrite ilw_cases. unfold ilw_b. destruct (spec lenient (qw_bytes w)) as [rq r c| |] eqn:E.
  - rewrite !andb_true_iff, !bytes_eqb_eq. intros (((-> & ->) & ->) & Hr). destruct r; [auto|discriminate Hr].
  - auto.
  - exact (Hd _ E).
Qed.

Theorem ilw_b_complete dd :
  (forall x, spec lenient x = ONeedMore -> ~ Extendable lenient x -> dd x = true) ->
  forall w, ILw fam_spec w -> ilw_b dd w = true.
Proof.
  intros Hd w. rewrite ilw_cases. unfold ilw_b. destruct (spec lenient (qw_bytes w)) as [rq r c| |] eqn:E.
  - rewrite !andb_true_iff, !bytes_eqb_eq. intros (-> & -> & -> & ->). auto.
  - auto.
  - exact (Hd _ E).
Qed.

(** A decidable, sound deadness test: the [conn_pre] family. *)
Fixpoint pref_rest (pre x : bytes) : option bytes :=
  match pre, x with
  | [], _ => Some x
  | a :: pre', b :: x' => if byte_eqb a b then pref_rest pre' x' else None
  | _ :: _, [] => None
  end.

Lemma pref_rest_some pre : forall x r, pref_rest pre x = Some r -> x = pre ++ r.
Proof.
  induction pre as [|a pre IH]; intros x r H; cbn in H; [injection H as ->; reflexivity|].
  destruct x as [|b x]; [discriminate|]. destruct (byte_eqb a b) eqn:E; [|discriminate].
  apply byte_eqb_eq in E. subst b. rewrite (IH _ _ H). reflexivity.
Qed.

Definition bad_ctl (b : byte) : bool := negb (no_ctl b) && negb (byte_eqb b x00) && negb (byte_eqb b CR).

Definition conn_b (x : bytes) : bool :=
  match pref_rest (rl11 ++ CR :: LF :: s_Conn ++ [COLON]) x with
  | Some r => forallb (fun a => negb (byte_eqb a LF)) r && existsb bad_ctl r
  | None => false
  end.

Theorem conn_b_doomed p x : conn_b x = true -> Doomed (f_spec p) x /\ ~ Extendable p x.
Proof.
  unfold conn_b. destruct (pref_rest _ x) as [r|] eqn:E; [|discriminate].
  apply pref_rest_some in E. intros H. apply andb_true_iff in H as [HL Hb].
  apply existsb_exists in Hb as (b & Hb & Hc). unfold bad_ctl in Hc.
  rewrite !andb_true_iff, !negb_true_iff in Hc. destruct Hc as [[Hc H0] HCR].
  replace x with (conn_pre r) by (rewrite E; unfold conn_pre; rewrite <- app_assoc; reflexivity).
  apply (conn_not_extendable p r b).
  - exact (not_in_lit r LF HL).
  - exact Hb.
  - exact Hc.
  - exact (Dead.byte_eqb_neq _ _ H0).
  - exact (Dead.byte_eqb_neq _ _ HCR).
Qed.

Corollary ilw_conn_sound w : ilw_b conn_b w = true -> ILw fam_spec w.
Proof. apply ilw_b_sound. intros x _ H. exact (proj2 (conn_b_doomed lenient x H)). Qed.

(** [ILw fam_spec] lies between two decidable languages that differ only
    on writes whose bytes [lenient] leaves pending. *)
Theorem ilw_sandwich w :
  (ilw_b (fun _ => false) w = true -> ILw fam_spec w) /\
  (ILw fam_spec w -> ilw_b (fun _ => true) w = true) /\
  (~ PendW w -> (ilw_b (fun _ => false) w = ilw_b (fun _ => true) w)).
Proof.
  split; [apply ilw_b_sound; discriminate|]. split; [apply ilw_b_complete; reflexivity|].
  intros P. unfold PendW in P. unfold ilw_b. destruct (spec lenient (qw_bytes w)); [reflexivity|reflexivity|contradiction].
Qed.

(** ** IL150: summary *)

Theorem pending_closure :
  (* audit and fuel *)
  (forall p x, spec p x = ONeedMore <-> exec_fuel p (S (length x)) x = More) /\
  (forall p x, exec_fuel p 0 x = OutOfFuel) /\
  (forall p x, spec p x = ONeedMore -> forall n r c rest, exec_fuel p n x <> Ok (r, c) rest) /\
  (* semantic waiting is waiting *)
  (forall p x, Extendable p x <-> PrefL (LAcc p) x) /\
  (forall p x, SemWait p x -> spec p x = ONeedMore) /\
  (forall p x, spec p x = ONeedMore ->
     (SemWait p x <-> Extendable p x) /\ (~ Extendable p x <-> Doomed (f_spec p) x)) /\
  (* waiting is not semantic waiting *)
  (forall p r b, ~ In LF r -> In b r -> no_ctl b = false -> b <> x00 -> b <> CR ->
     forall y rq rest c, spec p (conn_pre r ++ y) <> OAccept rq rest c) /\
  (spec lenient x_conn = ONeedMore /\ ~ Extendable lenient x_conn /\ ~ HeadDead x_conn /\ ~ BodyDead x_conn) /\
  ~ LiveP lenient /\ ~ LiveP strict /\
  (* on writes (the decidability reductions are [ilw_dec_of_dead] and
     [dead_dec_of_ilw], stated with [sumbool] outside this conjunction) *)
  (forall w, qw_bytes w <> []) /\
  (forall w, ilw_b conn_b w = true -> ILw fam_spec w).
Proof.
  split; [exact spec_pending_more|]. split; [exact oof_zero|]. split; [exact pending_never_accepts|].
  split; [exact extendable_rel|]. split; [exact semwait_pending|]. split; [exact pending_char|].
  split; [exact conn_doomed|].
  split; [split; [exact (proj1 x_conn_pending)|split; [exact (proj2 (x_conn_doomed lenient))|exact x_conn_not_dead]]|].
  split; [exact not_live_lenient|]. split; [exact not_live_strict|].
  split; [exact qw_bytes_not_onto|]. exact ilw_conn_sound.
Qed.
