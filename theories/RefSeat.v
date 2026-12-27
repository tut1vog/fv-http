(** The origin server behind the proxy, one step at a time.

    [RefOriginRun.run_walking] says that behind every run of the server
    there is a run of HF's machine. Among peers more is needed: when the
    server goes on, that same run goes on. A server that sends a 100 cannot
    have this from its own octets alone, because HF's machine names the
    whole request there, with content that has not come yet. The proxy
    forwards no request that expects one, and none that asks for another
    protocol ([calm]), and then every step of the controller extends the
    run that is there ([seat_decides], [seat_writes], [seat_reads],
    [seat_ends]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Exec Response RSer SpRun Mono H1Ser Ambiguity HFContext HFOctets HFServerRead HFDuplex HFPersist HFSeq HFServerConn HFLimits HFStatus HFRequestFields HFExpectConn HFProxy.
From FvHttp Require HFH1Lifetime HFRelay.
From FvHttp Require Import RefPolicy RefServer RefRender RefLife RefTimed RefVerdict RefTrace RefWalk RefProxy RefOriginRun RefDesk.
Import ListNotations.

(** ** What the proxy sends upstream *)
Definition still q := expects_continue q = false /\ req_method q <> s_CONNECT /\ ~ In s_upgrade (conn_options (req_fields q)).
Definition calm u := exists a, ser_ok a = true /\ u = ser a /\ still a.
(** All that one upstream connection ever carries. *)
Definition tame u := u = [] \/ calm u.

Lemma elems_sim nm n fs fs' : ~ In SP n -> fs_sim fs fs' -> In n (elems_lower nm fs) -> In n (elems_lower nm fs').
Proof.
  intros N F I. apply (field_values_sim nm) in F. unfold elems_lower in *.
  assert (E : map sq (map lower (list_elems (field_values nm fs))) = map sq (map lower (list_elems (field_values nm fs')))).
  { assert (G : forall l, map sq (map lower l) = map lower (map sq l)) by (intros l; rewrite !map_map; apply map_ext; intros u; apply sq_lower).
    rewrite !G, <- !list_elems_sq, F. reflexivity. }
  apply (in_map sq) in I. rewrite E in I. apply in_map_iff in I as (v & V & I).
  rewrite (sq_eq_nosp n n v N (eq_sym V) eq_refl) in I. exact I.
Qed.
Lemma expects_in q : expects_continue q = true <-> In s_100_continue (elems_lower s_expect (req_fields q)).
Proof.
  unfold expects_continue, mem. rewrite existsb_exists. split.
  - intros (x & I & E). apply bytes_eqb_eq in E. now subst.
  - intros I. exists s_100_continue. split; [exact I|now apply bytes_eqb_eq].
Qed.
Ltac no_space := let H := fresh in intros H; vm_compute in H; intuition discriminate.
Lemma still_sim q a : req_method q = req_method a -> fs_sim (req_fields q) (req_fields a) -> still a -> still q.
Proof.
  intros M F (E & C & U). split; [|split].
  - destruct (expects_continue q) eqn:X; [|reflexivity]. exfalso. apply expects_in in X. apply (elems_sim s_expect s_100_continue _ _ ltac:(no_space) F) in X.
    apply expects_in in X. congruence.
  - congruence.
  - intros X. apply U. exact (elems_sim s_connection s_upgrade _ _ ltac:(no_space) F X).
Qed.
Lemma ser_req a y : ser_ok a = true -> Req lenient_req (ser a ++ y) a y (negb (persistent 1 (req_fields a))).
Proof. intros S. exact (Req_mono _ _ (profile_le_strict lenient_req) _ _ _ _ (ser_roundtrip a y S)). Qed.
Lemma headof_still x y q : calm (x ++ y) -> HeadOf x q -> still q.
Proof.
  intros (a & S & E & A) H. apply (head_of_more _ _ y) in H. rewrite E in H. destruct H as (d & H & _).
  pose proof (ser_req a [] S) as R. rewrite app_nil_r in R. inversion R; subst.
  match goal with G : Head lenient_req (ser _) _ _ _ |- _ => destruct (head_one _ _ _ _ _ _ _ _ H G) as (L & F & _) end.
  match type of A with still ?a => refine (still_sim q a _ F A) end. cbn [req_method]. congruence.
Qed.
Lemma nothing_read e q z c : server_says reader e [] <> SRead q z c.
Proof. destruct e; discriminate. Qed.
Lemma tame_head x y q : tame (x ++ y) -> HeadOf x q -> still q.
Proof.
  intros [E|C] H; [|exact (headof_still _ _ _ C H)]. apply app_eq_nil in E as [-> ->].
  destruct H as (d & H & _). apply head_found in H as (gs & H). discriminate H.
Qed.
Lemma tame_read e x y q z c : tame (x ++ y) -> server_says reader e x = SRead q z c -> still q /\ z ++ y = [].
Proof.
  intros T E. split; [exact (tame_head _ _ _ T (read_headof _ _ _ _ _ E))|].
  destruct T as [X|(a & S & X & _)]; [apply app_eq_nil in X as [-> ->]; destruct (nothing_read _ _ _ _ E)|].
  pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as R. rewrite E in R.
  apply (server_keeps _ _ e EOpen _ _ _ _ y) in R. rewrite X in R. assert (R' : Req lenient_req (ser a) q (z ++ y) c) by (inversion R; assumption).
  pose proof (ser_req a [] S) as R2. rewrite app_nil_r in R2. exact (proj2 (req_unique _ _ _ _ _ _ _ _ _ R' R2)).
Qed.
Lemma still_quiet x q : still q -> ~ expecting x q.
Proof. intros (E & _) (X & _). congruence. Qed.
Lemma still_stays q cl r u : still q -> reply q cl <> (r,u,CTunnel).
Proof.
  intros (_ & C & U). unfold reply. destruct (policy q); [destruct cl; discriminate|].
  destruct (bytes_eqb (req_method q) s_CONNECT) eqn:M; [now apply bytes_eqb_eq in M|].
  destruct (can_upgrade q) eqn:K.
  - exfalso. apply U. unfold can_upgrade in K. rewrite !andb_true_iff in K. destruct K as [[[_ K] _] _].
    unfold mem in K. apply existsb_exists in K as (v & I & V). apply bytes_eqb_eq in V. rewrite V. exact I.
  - intros E. apply (f_equal snd) in E. cbn zeta in E. unfold plain in E. destruct (bytes_eqb (req_method q) s_HEAD); [destruct cl; discriminate E|].
    match type of E with snd (if ?b then _ else _) = _ => destruct b end; destruct cl; discriminate E.
Qed.

(** ** The machine behind a seat *)
Inductive seated (full : bytes) (t : list desk_event) : desk -> sconn -> list sconn -> Prop :=
| ST_look x e l g past rest : all_taken l -> tended (cursor (in_of t) x e l g (out_of t) None :: past) -> in_of t ++ rest = full -> tame (x ++ rest) ->
    seated full t (Look e x None) (cursor (in_of t) x e l g (out_of t) None) past
| ST_wait x l g past rest : all_taken l -> tended (cursor (in_of t) x EOpen l g (out_of t) None :: past) -> in_of t ++ rest = full -> tame (x ++ rest) ->
    drive EOpen x None = Pull -> seated full t (Await x None) (cursor (in_of t) x EOpen l g (out_of t) None) past
| ST_back w x e l g past rest : all_taken l -> tended (putting (in_of t) e (out_of t) x l g w None :: past) -> in_of t ++ rest = full -> tame (x ++ rest) ->
    seated full t (Putting w (Back e x None)) (putting (in_of t) e (out_of t) x l g w None) past
| ST_last w s past : tended (s :: past) -> s_all s = in_of t -> s_out s = out_of t -> s_left s = w -> s_write s = WLast ->
    seated full t (Putting w Leave) s past
| ST_over s past : tended (s :: past) -> s_all s = in_of t -> s_out s = out_of t -> s_write s = WShut -> seated full t Over s past.
Lemma seated_facts full t k s past : seated full t k s past -> tended (s :: past) /\ s_all s = in_of t /\ s_out s = out_of t /\ (desk_next k = DRead -> s_end s = EOpen) /\ (k = Over -> s_write s = WShut).
Proof. destruct 1 as [| |w| |]; (split; [assumption|]); (split; [auto|]); (split; [auto|]); split; intros N; try discriminate N; auto; destruct w; discriminate N. Qed.
Lemma seated_open full : tame full -> seated full [] desk_open sfresh [].
Proof. intros T. exact (ST_look full [] [] EOpen [] [] [] full (Forall_nil _) tended_fresh eq_refl T). Qed.

(** The run goes on, with [new] states. *)
Definition onward s past s' past' := (exists new, s' :: past' = new ++ s :: past) /\ s_all s' = s_all s /\ s_end s' = s_end s.
Lemma onward_refl s past : onward s past s past.
Proof. split; [now exists []|auto]. Qed.

Theorem seat_decides full t k s past d : seated full t k s past -> exists s' past', seated full t (desk_decide d k) s' past' /\ onward s past s' past'.
Proof.
  destruct 1 as [x e l g past rest At T I Ta|x l g past rest At T I Ta D|w x e l g past rest At T I Ta|w s past T A O L W|s past T A O W]; cbn [desk_decide].
  - unfold run_server. destruct (drive_with (timestamp d) e x None) as [|w n|] eqn:D.
    + pose proof (timed_end _ _ _ _ D). subst e. exists (cursor (in_of t) x EOpen l g (out_of t) None),past. split; [|apply onward_refl]. econstructor; eauto. now apply (pull_independent (timestamp d)).
    + destruct (push_does _ _ _ _ _ _ D) as [q _ X|q _ E Pr U|q z c r u E Ow cl A|q z c r u _ E Ow A|st E]; cbn [whole then_].
      * exfalso. apply (still_quiet x q); [|exact X]. exact (tame_head _ _ _ Ta (proj2 (proj1 (proj2 (proj2 X))))).
      * destruct (preview_sound _ _ Pr) as [Hd _].
        destruct (tend_head _ _ _ _ _ _ _ _ At T q eq_refl Hd) as [T1 _].
        assert (O : rser_ok (req_method q) early413 = true).
        { unfold early_upload in U. apply andb_true_iff in U as [_ M]. apply bytes_eqb_eq in M. rewrite M. reflexivity. }
        assert (O' : RspOctets rstrict (req_method q) (rser early413) early413 CClose).
        { pose proof (octets_of _ _ O) as Z. unfold tunnel in Z. destruct (bytes_eqb _ s_CONNECT); exact Z. }
        destruct (early_final (timestamp d) _ _ q early413 (rser early413) T1 eq_refl eq_refl eq_refl eq_refl eq_refl O' eq_refl eq_refl) as (s & T2 & (S1 & S2 & S3 & S4 & S5 & S6 & S7) & _).
        { left. exists q,(timestamp d). auto. }
        eexists _,_. split; [exact (ST_last full t _ _ _ T2 S1 S4 S5 S6)|]. split; [eexists [s;_]; reflexivity|split; [exact S1|exact S3]].
      * destruct (emit_answer (timestamp d) _ _ _ _ _ _ _ _ q z c r u At T (or_introl eq_refl) E A) as (s & ss' & g' & T1 & Sh & _ & P). fold cl in Sh, P. subst ss'.
        destruct (tame_read _ _ _ _ _ _ Ta E) as [_ Z].
        destruct cl.
        { destruct Sh as (S1 & S2 & S3 & S4 & S5 & S6 & S7). eexists _,_. split; [exact (ST_last full t _ _ _ T1 S1 S4 S5 S6)|]. split; [eexists [s;_]; reflexivity|split; [exact S1|exact S3]]. }
        subst s. eexists _,_. split; [eapply ST_back; [|exact T1|exact I|rewrite Z; now left]|].
        { apply Forall_app. split; [exact At|]. repeat constructor. eauto. }
        split; [eexists [_;_]; reflexivity|split; reflexivity].
      * exfalso. exact (still_stays _ _ _ _ (proj1 (tame_read _ _ _ _ _ _ Ta E)) A).
      * destruct (emit_refusal (timestamp d) _ _ _ _ _ _ _ st At T E) as (s & ss' & m & T1 & (S1 & S2 & S3 & S4 & S5 & S6 & S7) & _ & t0 & ->).
        eexists _,_. split; [exact (ST_last full t _ _ _ T1 S1 S4 S5 S6)|]. split; [exists [s;t0]; reflexivity|split; [exact S1|exact S3]].
    + destruct (close_now _ _ T ltac:(discriminate)) as [T1 _]. eexists _,_. split; [exact (ST_over full t _ _ T1 eq_refl eq_refl eq_refl)|split; [eexists [_]; reflexivity|split; reflexivity]].
  - eexists _,_. split; [econstructor; eauto|apply onward_refl].
  - destruct w as [|b w]; cbn [settle]; (eexists _,_; split; [econstructor; eauto|apply onward_refl]).
  - destruct w as [|b w]; cbn [settle]; [|eexists _,_; split; [econstructor; eauto|apply onward_refl]].
    destruct (close_now _ _ T ltac:(congruence)) as [T1 _]. eexists _,_. split; [exact (ST_over full t _ _ T1 A O eq_refl)|split; [eexists [_]; reflexivity|split; reflexivity]].
  - eexists _,_. split; [econstructor; eauto|apply onward_refl].
Qed.

Lemma in_out t b : in_of (t ++ [EvOut b]) = in_of t /\ out_of (t ++ [EvOut b]) = out_of t ++ b.
Proof. rewrite in_snoc, out_snoc, app_nil_r. auto. Qed.
Theorem seat_writes full t k s past w n : seated full t k s past -> desk_next k = DWrite w ->
  exists s' past', seated full (t ++ [EvOut (firstn n w)]) (desk_did k (DWrote n)) s' past' /\ onward s past s' past'.
Proof.
  intros H N. destruct (in_out t (firstn n w)) as [Ei Eo].
  destruct H as [x e l g past rest At T I Ta|x l g past rest At T I Ta D|v x e l g past rest At T I Ta|v s past T A O L W|s past T A O W]; try discriminate; destruct v as [|b v]; try discriminate; injection N as <-; cbn [desk_did].
  - destruct (write_part _ _ (firstn n (b :: v)) (skipn n (b :: v)) T (eq_sym (firstn_skipn _ _)) (or_introl eq_refl)) as [T1 _].
    eexists _,_. split.
    { pose proof (ST_back full (t ++ [EvOut (firstn n (b :: v))]) (skipn n (b :: v)) x e l g) as X. rewrite Ei, Eo in X. eapply X; [exact At|exact T1|exact I|exact Ta]. }
    split; [eexists [_]; reflexivity|split; reflexivity].
  - destruct (write_part _ _ (firstn n (b :: v)) (skipn n (b :: v)) T (eq_trans L (eq_sym (firstn_skipn _ _))) (or_intror (or_introl W))) as [T1 _].
    eexists _,_. split.
    { apply ST_last; [exact T1|rewrite Ei; exact A|rewrite Eo, <- O; reflexivity|reflexivity|exact W]. }
    split; [eexists [_]; reflexivity|split; reflexivity].
Qed.
Theorem seat_reads full t k s past y : seated full t k s past -> desk_next k = DRead -> (exists rest, full = (in_of t ++ y) ++ rest) ->
  exists s' past', seated full (t ++ [EvIn y]) (desk_did k (DCame y)) s' past' /\ (exists new, s' :: past' = new ++ s :: past) /\ s_end s' = s_end s.
Proof.
  intros H N (z & Z). destruct H as [x e l g past rest At T I Ta|x l g past rest At T I Ta D|v x e l g past rest At T I Ta|v s past T A O L W|s past T A O W]; try discriminate; try (destruct v; discriminate).
  cbn [desk_did]. rewrite <- I, <- app_assoc in Z. apply app_inv_head in Z. subst rest.
  pose proof (tend_read _ _ _ _ _ _ _ _ T y eq_refl D) as T1.
  eexists _,_. split.
  { pose proof (ST_look full (t ++ [EvIn y]) (x ++ y) EOpen l g) as X. rewrite in_snoc, out_snoc, app_nil_r in X.
    eapply X; [exact At|exact T1|rewrite <- app_assoc; exact I|rewrite <- app_assoc; exact Ta]. }
  split; [eexists [_]; reflexivity|reflexivity].
Qed.
Theorem seat_ends full t k s past e : seated full t k s past -> desk_next k = DRead -> e <> EOpen ->
  exists s' past', seated full (t ++ [EvEnd e]) (desk_did k (DGone e)) s' past' /\ (exists new, s' :: past' = new ++ s :: past) /\ s_all s' = s_all s /\ s_end s' = e.
Proof.
  intros H N Ne. destruct H as [x e0 l g past rest At T I Ta|x l g past rest At T I Ta D|v x e0 l g past rest At T I Ta|v s past T A O L W|s past T A O W]; try discriminate; try (destruct v; discriminate).
  pose proof (tend_end _ _ _ _ _ _ _ _ T e eq_refl Ne) as T1.
  eexists _,_. split.
  { pose proof (ST_look full (t ++ [EvEnd e]) x e l g) as X. rewrite in_snoc, out_snoc, !app_nil_r in X.
    replace (desk_did (Await x None) (DGone e)) with (Look e x None) by (destruct e; [congruence|reflexivity|reflexivity]).
    eapply X; [exact At|exact T1|exact I|exact Ta]. }
  split; [eexists [_]; reflexivity|split; reflexivity].
Qed.
