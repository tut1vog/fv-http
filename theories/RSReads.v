(** What the two ends of an HTTP/1.1 connection have of each other's
    messages, exactly.

    HF says of a connection that the request in the server's log is the one
    the client sent, and the response in the client's record one of those
    the server wrote for that request, up to runs of spaces
    ([HFConn.conn_requests], [HFMulti.conn_responses],
    [RefRefusals.brief_responses]).  By [RSExact] the spaces are the same
    too: [taken_exact], [got_exact].  One case is left where the client can
    have less than was written: a response that ends with the connection
    ([ByClose]) and was cut.  [measured] excludes it.

    [got_prefix]: on the connection as a whole, what the client has read is
    in order the beginning of what the server has written, each response
    with the request it was written for. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun Response RRole HFContext HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti RefRefusals RSExact.
From FvHttp Require XOne.
Import ListNotations.
Set Default Goal Selector "!".

Definition written s i h r := exists g, nth_error (vgroups s) i = Some g /\ nth_error g h = Some r.
Definition Whole m r r' := r' = r \/ (SentAs r r' /\ exists x, ByClose rstrict m x r).
Lemma whole_sent m r r' : Whole m r r' -> SentAs r r'.
Proof. intros [->|[S _]]; [|exact S]. do 3 (split; [reflexivity|]). split; [apply fs_sim_refl|]. exists []. now rewrite app_nil_r. Qed.

Theorem taken_exact c d k s i q' : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some (Took q') -> nth_error (c_sent k) i = Some q'.
Proof.
  intros R N. destruct (conn_requests _ _ _ _ _ _ R N) as (q & Q & _). rewrite Q.
  destruct (conn_request_text _ _ _ _ _ _ _ R N Q) as (u & ui & y & r & cl & c' & _ & _ & U & A & ->).
  f_equal. symmetry. exact (request_exact _ _ _ _ (proj2 U r) _ _ _ _ A).
Qed.

(** ** A response at the front of what has come *)
Lemma front_exact ro e m u r k v xs b r' x' k' : RspOctets rstrict m u r k -> u ++ v = xs ++ b -> ClientSays ro e m xs (CRead r' x' k') -> r' = r.
Proof.
  intros U E H. pose proof (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) U) as U'.
  destruct (client_reads _ _ _ _ _ _ _ H) as [(u' & -> & W)|(_ & B & _ & _)].
  - rewrite <- app_assoc in E. pose proof (proj2 (W false) (x' ++ b)) as R. pose proof (proj2 (U false) v) as R0. cbv beta in R, R0. rewrite E in R0.
    exact (response_exact _ _ _ _ _ _ R0 _ _ _ _ R).
  - exfalso. destruct (byclose_more _ _ _ _ b B) as (r2 & B2). rewrite <- E in B2. exact (byclose_only _ _ _ _ _ _ B2 (proj2 (U' false) v)).
Qed.
Lemma skipn_at {A} (l : list A) n a t : skipn n l = a :: t -> nth_error l n = Some a.
Proof. revert n. induction l as [|b l IH]; intros [|n] E; cbn in *; try discriminate; [injection E as -> _; reflexivity|exact (IH _ E)]. Qed.
Lemma next_read c k s bb q r' x' ck : MInv k s -> nth_error (c_sent k) (c_owner k) = Some q -> reads k -> s_out s ++ s_left s = c_all k ++ bb ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r' x' ck) -> length (s_said s) = s_done s ->
  exists r, written s (c_owner k) (length (got_of (c_owner k) (c_got k))) r /\ Whole (req_method q) r r'.
Proof.
  intros (G & Po & _ & P) Q Rd B Hr Lsd. destruct (P Rd) as (cons & T & E1 & E2 & A). rewrite B, E1, <- app_assoc in E2. apply app_inv_head in E2.
  destruct A as [(J & Lg & ET)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET)].
  - symmetry in E2. destruct (read_open _ _ _ _ _ _ _ _ _ Q Po J Hr E2 ET) as (r & t & rest & Sk & Eo & Ed & _ & _ & _ & Ec & ET').
    pose proof (skipn_at _ _ _ _ Sk) as N. rewrite Eo in N.
    assert (Ne : s_pre s <> []) by (intros X; rewrite X, nth_error_nil in N; discriminate N).
    exists r. split.
    + exists (map fst (s_pre s)). split; [|rewrite nth_error_map, N; reflexivity]. rewrite J, Ed. unfold vgroups. rewrite nth_error_app2, Lsd, Nat.sub_diag by lia. now destruct (s_pre s).
    + left. destruct (Po Ne) as (q0 & Q0 & W0). rewrite J, Ed, Q0 in Q. injection Q as <-.
      assert (Pr : pre_final (s_pre s) = false) by (destruct (pre_final (s_pre s)) eqn:X; [|reflexivity]; unfold vopen in Eo; rewrite X in Eo; congruence).
      pose proof (prewell_open _ _ W0 Pr) as Fo. rewrite Forall_forall in Fo. destruct (Fo _ (nth_error_In _ _ N)) as ((k0 & U) & _). cbn [fst snd] in U.
      refine (front_exact _ _ _ _ _ _ (pre_text rest) _ bb _ _ _ U _ Hr). congruence.
  - rewrite Q in Q1. injection Q1 as <-. rewrite <- E2 in ET.
    assert (At : forall r t, rest = r :: t -> written s (c_owner k) (length (got_of (c_owner k) (c_got k))) r).
    { intros r t ->. exists ws. split; [exact W|]. rewrite Eq. pose proof (Forall2_length (gi_prefix _ _ _ _ G W)) as Lp. rewrite nth_error_app2 by lia. now rewrite Lp, Nat.sub_diag. }
    inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
    + exists r. split; [exact (At _ _ eq_refl)|]. left. exact (front_exact _ _ _ _ _ _ _ _ _ _ _ _ U (eq_sym ET) Hr).
    + exists r. split; [exact (At _ _ eq_refl)|]. right. destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo _]. rewrite Eo in ET. cbn in ET. rewrite app_nil_r in ET.
      split; [|eauto]. rewrite <- ET in C. exact (proj1 (cut_read _ _ _ _ _ _ _ _ _ C Hr)).
    + exists r. split; [exact (At _ _ eq_refl)|]. left. rewrite <- app_assoc in ET. exact (front_exact _ _ _ _ _ _ _ _ _ _ _ _ U (eq_sym ET) Hr).
Qed.

(** ** Along the connection *)
Lemma written_later d s s' i h r : SRun d sfresh s -> SStep d s s' -> written s i h r -> written s' i h r.
Proof.
  intros R H (g & G & N). pose proof (said_done _ _ R) as L.
  assert (Same : s_said s' = s_said s -> s_pre s' = s_pre s -> written s' i h r) by (intros A B; exists g; unfold vgroups in *; rewrite A, B; auto).
  assert (Ans : forall ws, s_said s' = s_said s ++ [map fst (s_pre s) ++ ws] -> s_pre s' = [] -> written s' i h r).
  { intros ws A B. unfold written, vgroups. rewrite A, B, app_nil_r. unfold vgroups in G. destruct (Nat.lt_ge_cases i (length (s_said s))) as [Lt|Ge].
    - exists g. rewrite nth_error_app1 in G |- * by exact Lt. auto.
    - rewrite nth_error_app2 in G by exact Ge. destruct (s_pre s) as [|e l] eqn:E; [destruct (i - _); discriminate G|].
      destruct (i - length (s_said s)) as [|j] eqn:Ei; [|destruct j; discriminate G]. injection G as <-.
      exists (map fst (e :: l) ++ ws). split; [rewrite nth_error_app2, Ei by exact Ge; reflexivity|]. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. cbn [map] in *. congruence. }
  destruct H; try (apply Same; reflexivity); try (eapply Ans; reflexivity).
  unfold written, vgroups in *. cbn [s_said s_pre]. destruct (Nat.lt_ge_cases i (length (s_said s))) as [Lt|Ge].
  - exists g. rewrite nth_error_app1 in G |- * by exact Lt. auto.
  - rewrite nth_error_app2 in G by exact Ge. destruct (s_pre s) as [|e l] eqn:E; [destruct (i - _); discriminate G|].
    destruct (i - length (s_said s)) as [|j] eqn:Ei; [|destruct j; discriminate G]. injection G as <-.
    exists (map fst ((e :: l) ++ [(r0, t)])). split; [rewrite nth_error_app2, Ei by exact Ge; reflexivity|]. rewrite map_app, nth_error_app1; [exact N|]. apply nth_error_Some. cbn [map] in *. congruence.
Qed.
Definition Got k s := forall i n r', nth_error (got_of i (c_got k)) n = Some r' -> exists r q, written s i n r /\ nth_error (c_sent k) i = Some q /\ Whole (req_method q) r r'.
Lemma got_grow k s j r' k' : Got k s -> c_got k' = c_got k ++ [(j, r')] -> Grows (c_sent k) (c_sent k') -> (exists r q, written s j (length (got_of j (c_got k))) r /\ nth_error (c_sent k) j = Some q /\ Whole (req_method q) r r') -> Got k' s.
Proof.
  intros G E Gr X i n r0 N. rewrite E, got_of_snoc in N. destruct (Nat.lt_ge_cases n (length (got_of i (c_got k)))) as [Lt|Ge]; [rewrite nth_error_app1 in N by exact Lt; destruct (G _ _ _ N) as (r & q & W & Q & Wh); exists r, q; split; [exact W|split; [exact (grows_nth _ _ _ _ Gr Q)|exact Wh]]|].
  rewrite nth_error_app2 in N by exact Ge. destruct (Nat.eqb_spec j i) as [->|_]; [|destruct (n - _); discriminate N].
  destruct (n - length (got_of i (c_got k))) as [|m] eqn:Em; [|destruct m; discriminate N]. injection N as <-. replace n with (length (got_of i (c_got k))) by lia. destruct X as (r & q & W & Q & Wh). exists r, q. split; [exact W|split; [exact (grows_nth _ _ _ _ Gr Q)|exact Wh]].
Qed.
Theorem got_exact c d b : Steady c d b -> plainly (snd b) -> NoIdled (s_log (snd b)) -> Got (fst b) (snd b).
Proof.
  induction 1 as [|b b' Sy IH H Dn]; intros P N; [intros i n r' X; destruct n; discriminate X|]. pose proof (steady_run _ _ _ Sy) as R. pose proof (brief_minv _ _ _ Sy) as M. destruct b as [k s].
  inversion H as [k0 k' s0 S1 B Fk|k0 s0 s' S1 B Fs]; subst; cbn [fst snd] in *.
  - specialize (IH P N). specialize (M P N). destruct (conn_ends _ _ _ _ R) as (R1 & R2 & _ & (b0 & Eb)). destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv c) R1)) as (done & Wd).
    assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite (owner_at _ _ Wd), Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
    pose proof (kstep_grows _ _ _ S1) as Gr.
    assert (Same : c_got k' = c_got k -> Got k' s) by (intros E i n r' X; rewrite E in X; destruct (IH _ _ _ X) as (r & q & W & Q & Wh); exists r, q; split; [exact W|split; [exact (grows_nth _ _ _ _ Gr Q)|exact Wh]]).
    destruct S1; try (apply Same; reflexivity); try (destruct (interim_up _ _); apply Same; reflexivity).
    all: eapply got_grow; [exact IH|reflexivity|exact Gr|]; match goal with W : c_wait _ = ?q :: _ |- _ => assert (X : forall r', (exists r, written s (c_owner k) (length (got_of (c_owner k) (c_got k))) r /\ Whole (req_method q) r r') -> exists r q0, written s (c_owner k) (length (got_of (c_owner k) (c_got k))) r /\ nth_error (c_sent k) (c_owner k) = Some q0 /\ Whole (req_method q0) r r') by (intros r1 (r2 & A1 & A2); exists r2, q; split; [exact A1|split; [exact (Hq _ _ W)|exact A2]]) end; apply X; eapply (next_read c k s (b0 ++ s_left s)); [exact M|eapply Hq; eassumption|assumption|rewrite Eb, <- app_assoc; reflexivity|eassumption|exact (said_done _ _ R2)].
  - destruct (conn_ends _ _ _ _ R) as (_ & R2 & _). assert (G : Got k s).
    { apply IH; [exact (plainly_back _ _ _ S1 P)|]. intros i m X. exact (N i m (grows_nth _ _ _ _ (proj1 (sstep_grows _ _ _ S1)) X)). }
    intros i n r' X. destruct (G i n r' X) as (r & q & W & Wh). exists r, q. split; [exact (written_later _ _ _ _ _ _ R2 S1 W)|exact Wh].
Qed.

(** ** In order *)
Definition tagged (gs : list (list response)) : list (nat * response) := concat (map (fun p => map (fun r => (fst p, r)) (snd p)) (XOne.indexed gs)).
Record Ordered (k : cconn) : Prop := {
  or_below : forall i r, In (i, r) (c_got k) -> i <= c_owner k;
  or_sorted : c_got k = concat (map (fun i => map (fun r => (i, r)) (got_of i (c_got k))) (seq 0 (S (c_owner k))));
  or_final : forall i, length (filter (fun r => 200 <=? rsp_status r) (got_of i (c_got k))) <= 1 }.
Lemma got_above i l n : (forall j r, In (j, r) l -> j <= n) -> n < i -> got_of i l = [].
Proof. intros H L. apply got_of_none. intros j r I. specialize (H _ _ I). lia. Qed.
Lemma chunks_more l n m : (forall i r, In (i, r) l -> i <= n) -> n <= m ->
  concat (map (fun i => map (fun r => (i, r)) (got_of i l)) (seq 0 (S m))) = concat (map (fun i => map (fun r => (i, r)) (got_of i l)) (seq 0 (S n))).
Proof.
  intros B L. replace (S m) with (S n + (m - n)) by lia. rewrite seq_app, map_app, concat_app.
  assert (Z : forall a k, n < a -> concat (map (fun i => map (fun r => (i, r)) (got_of i l)) (seq a k)) = []) by (intros a k; revert a; induction k as [|k IH]; intros a La; [reflexivity|]; cbn; rewrite (got_above _ _ _ B La); cbn; apply IH; lia).
  rewrite (Z (0 + S n)) by lia. apply app_nil_r.
Qed.
Theorem got_ordered c k : KRun c cfresh k -> Ordered k.
Proof.
  intros R. induction R as [|k k' R IH H]; [constructor; [intros i r []|reflexivity|cbn; lia]|].
  pose proof (krun_inv _ _ _ (cfresh_inv c) R) as KI. destruct (kstep_owner _ _ _ H) as [Lo _]. destruct IH as [B S F].
  assert (Same : c_got k' = c_got k -> Ordered k').
  { intros Eg. constructor; rewrite Eg; [intros i r I; specialize (B _ _ I); lia| |exact F]. rewrite (chunks_more _ _ _ B Lo). exact S. }
  assert (One : forall q r, c_got k' = c_got k ++ [(c_owner k, r)] -> nth_error (c_sent k) (c_owner k) = Some q -> Ordered k').
  { intros q r Eg Q. constructor; rewrite Eg.
    - intros i r0 I. apply in_app_iff in I as [I|[I|[]]]; [specialize (B _ _ I); lia|injection I as <- _; exact Lo].
    - assert (B' : forall i r0, In (i, r0) (c_got k ++ [(c_owner k, r)]) -> i <= c_owner k) by (intros i r0 I; apply in_app_iff in I as [I|[I|[]]]; [exact (B _ _ I)|injection I as <- _; lia]).
      rewrite (chunks_more _ _ _ B' Lo). rewrite S at 1. rewrite !seq_S, !map_app, !concat_app. cbn [map concat Nat.add]. rewrite !app_nil_r, got_of_snoc, Nat.eqb_refl, map_app, app_assoc. cbn [map]. f_equal. f_equal.
      f_equal. apply map_ext_in. intros i I. apply in_seq in I. rewrite got_of_snoc. destruct (Nat.eqb_spec (c_owner k) i); [lia|]. now rewrite app_nil_r.
    - intros i. rewrite got_of_snoc. destruct (Nat.eqb_spec (c_owner k) i) as [<-|_]; [|rewrite app_nil_r; apply F]. rewrite filter_app, length_app.
      assert (Z : filter (fun r0 => 200 <=? rsp_status r0) (got_of (c_owner k) (c_got k)) = []).
      { destruct (filter _ _) as [|x l] eqn:Ef; [reflexivity|exfalso]. assert (I : In x (filter (fun r0 => 200 <=? rsp_status r0) (got_of (c_owner k) (c_got k)))) by (rewrite Ef; left; reflexivity). apply filter_In in I as [I St]. apply in_got_of in I. assert (Fi : is_final q x = true).
        { apply Nat.leb_le in St. unfold is_final, interim_up, interim. rewrite (proj2 (Nat.ltb_ge _ _) St), (proj2 (Nat.eqb_neq (rsp_status x) 101)) by lia. now rewrite !andb_false_r. }
        pose proof (ki_final _ _ KI _ _ _ I Q Fi). lia. }
      rewrite Z. cbn [length filter Nat.add]. destruct (200 <=? rsp_status r); cbn; lia. }
  destruct (ki_waits _ _ KI) as (done & Wd).
  assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite (owner_at _ _ Wd), Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct H; try (apply Same; reflexivity); try (destruct (interim_up _ _); apply Same; reflexivity); (eapply One; [reflexivity|eapply Hq; eassumption]).
Qed.

(** *** The whole of it *)
(** Every response that the server has written on the connection, in order,
    with the request it is for. *)
Fixpoint tag a (gs : list (list response)) : list (nat * response) := match gs with [] => [] | g :: gs => map (fun r => (a, r)) g ++ tag (S a) gs end.
(** The length of [r], as an answer to a request with method [m], can be told
    from its head: it has no content, or a Content-Length, or it is chunked. *)
Definition framed m r := tunnel m (rsp_status r) = true \/ no_body m (rsp_status r) = true \/ field_values s_content_length (rsp_fields r) <> [] \/
  map sq (field_values s_transfer_encoding (rsp_fields r)) = [s_chunked].
Lemma framed_sim m r r' : rsp_status r = rsp_status r' -> fs_sim (rsp_fields r) (rsp_fields r') -> framed m r -> framed m r'.
Proof.
  intros St F [H|[H|[H|H]]]; unfold framed; rewrite <- St; [auto|auto| |].
  - right. right. left. intros X. apply H. pose proof (field_values_sim s_content_length _ _ F) as V. rewrite X in V. now destruct (field_values s_content_length (rsp_fields r)).
  - do 3 right. rewrite <- (field_values_sim s_transfer_encoding _ _ F). exact H.
Qed.
Lemma sq_tight : forall v, Forall (fun b => isSP b = false) (sq v) -> sq v = v.
Proof.
  apply (sq_ind (fun v => Forall (fun b => isSP b = false) (sq v) -> sq v = v)); [reflexivity|intros r _ H; rewrite sq_sp in H; inversion H; discriminate|].
  intros b r Hb IH H. rewrite sq_nsp in * by exact Hb. inversion H; subst. f_equal. auto.
Qed.
Lemma framed_not_close m x r : framed m r -> ~ ByClose rstrict m x r.
Proof.
  intros M (mi & st & rs & fs & h & _ & _ & _ & E & T & N & D). unfold framed in M. rewrite E in M. cbn [rsp_status rsp_fields] in M.
  destruct M as [M|[M|[M|M]]]; [congruence|congruence| |].
  - apply M. destruct D as [(_ & _ & _ & _ & D & _)|[_ D]]; [|exact D]. destruct (field_values s_content_length fs); [reflexivity|]. discriminate (D ltac:(discriminate)).
  - destruct D as [(_ & _ & _ & L & _)|[D _]]; [|rewrite D in M; discriminate M]. destruct (field_values s_transfer_encoding fs) as [|v [|]]; try discriminate M. injection M as M.
    assert (v = s_chunked) as -> by (rewrite <- M; symmetry; apply sq_tight; rewrite M; repeat constructor). apply L. reflexivity.
Qed.
(** Each response that the client has read is such a one. *)
Definition measured k := forall i r q, In (i, r) (c_got k) -> nth_error (c_sent k) i = Some q -> framed (req_method q) r.
Lemma measured_whole m r r' : Whole m r r' -> framed m r' -> r' = r.
Proof.
  intros [->|[(_ & St & _ & F & _) (x & C)]] M; [reflexivity|exfalso].
  assert (Bk : fs_sim (rsp_fields r') (rsp_fields r)) by (clear - F; induction F as [|a b l l' [H1 H2] _ IH]; constructor; [split; congruence|exact IH]).
  exact (framed_not_close _ _ _ (framed_sim _ _ _ (eq_sym St) Bk M) C).
Qed.
Lemma tag_prefix (G : nat -> list response) n : forall a gs, (forall j, j < n -> nth_error gs j = Some (G (a + j))) ->
  tag a gs = concat (map (fun i => map (fun r => (i, r)) (G i)) (seq a n)) ++ tag (a + n) (skipn n gs).
Proof.
  induction n as [|n IH]; intros a gs H; [now rewrite Nat.add_0_r|]. pose proof (H 0 ltac:(lia)) as N. destruct gs as [|g gs]; [discriminate N|]. injection N as ->. rewrite Nat.add_0_r.
  cbn [tag skipn seq map concat]. rewrite (IH (S a) gs), <- app_assoc.
  - do 3 f_equal. lia.
  - intros j L. replace (S a + j) with (a + S j) by lia. exact (H (S j) ltac:(lia)).
Qed.
Lemma same_firstn {A} (g h : list A) : (forall n b, nth_error h n = Some b -> nth_error g n = Some b) -> firstn (length h) g = h.
Proof.
  revert g. induction h as [|b h IH]; intros g H; [reflexivity|]. pose proof (H 0 b eq_refl) as N. destruct g as [|a g]; [discriminate N|]. injection N as ->. cbn. f_equal. apply IH. intros n c X. exact (H (S n) c X).
Qed.
Lemma skipn_nth {A} (l : list A) n a : nth_error l n = Some a -> exists t, skipn n l = a :: t.
Proof. revert n. induction l as [|b l IH]; intros [|n] N; try discriminate N; [injection N as ->; cbn; eauto|exact (IH _ N)]. Qed.
Theorem got_prefix k s : MInv k s -> Got k s -> measured k -> Ordered k -> exists rest, tag 0 (vgroups s) = c_got k ++ rest.
Proof.
  intros (GI & _) G Cn [_ Srt _].
  assert (E : forall i g, nth_error (vgroups s) i = Some g -> firstn (length (got_of i (c_got k))) g = got_of i (c_got k)).
  { intros i g N. apply same_firstn. intros n r' M. destruct (G _ _ _ M) as (r & q & W & Q & Wh). pose proof W as (g' & N' & M'). rewrite N in N'. injection N' as <-.
    now rewrite (measured_whole _ _ _ Wh (Cn _ _ _ (proj2 (in_got_of _ _ _) (nth_error_In _ _ M)) Q)). }
  assert (Full : forall j, j < c_owner k -> nth_error (vgroups s) j = Some (got_of j (c_got k))).
  { intros j L. destruct (GI j (or_intror L)) as (g & N & _ & Le). specialize (Le L). rewrite N. f_equal. rewrite <- (E _ _ N), Le. symmetry. apply firstn_all. }
  pose proof (tag_prefix (fun i => got_of i (c_got k)) (c_owner k) 0 (vgroups s) Full) as T. cbn [Nat.add] in T.
  assert (X : exists rest, tag 0 (vgroups s) = concat (map (fun i => map (fun r => (i, r)) (got_of i (c_got k))) (seq 0 (S (c_owner k)))) ++ rest).
  { rewrite T, seq_S, map_app, concat_app. cbn [map concat Nat.add]. rewrite app_nil_r.
    destruct (got_of (c_owner k) (c_got k)) as [|r l] eqn:Eg; [cbn [map]; rewrite app_nil_r; eexists; reflexivity|].
    destruct (GI (c_owner k)) as (g & N & _); [left; rewrite Eg; discriminate|]. pose proof (E _ _ N) as Eq. rewrite Eg in Eq.
    destruct (skipn_nth _ _ _ N) as (t & Sk). rewrite Sk. cbn [tag]. rewrite <- (firstn_skipn (length (r :: l)) g), Eq, map_app. eexists. rewrite <- !app_assoc. reflexivity. }
  destruct X as (rest & X). exists rest. rewrite X. f_equal. symmetry. exact Srt.
Qed.
