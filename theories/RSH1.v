(** One HTTP/1.1 connection as its two ends have it, and what HCC-X1 says.

    An instance is a message by its place on the connection, counted in its
    direction: the client's record says where it read a response, not whose
    answer it is; that it attributes the response to the request for which
    the server wrote it is what is checked ([h1_agrees]).  The exchanges are
    the client's requests, by number.  A message that the server refused is
    on its record as a request read of which nothing is known.  That is for
    messages only: a server that has read nothing and answers all the same
    (a 408 on an idle connection, [Idled] in HF) has no request on its
    record.  No server of the REF system does so, which is a theorem
    ([RefClosed.never_idle]) and part of [Joined], not a convention.

    [h1_agrees]: at any moment the two records are well-formed and without
    conflict, whether or not HCC-X1 calls them safe.
    [h1_verdict]: when it does. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response HFContext HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti.
From FvHttp Require RefRefusals RefClosed.
From FvHttp Require Import RSExact RSReads XOne XOneView RSLedger RSRows.
From FvHttp Require XOneH13 RefWalk RHop4.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The records *)
Definition req_view (q : request) := h1req XOneH13.cx1 q.
(** A request of which nothing is known. *)
Definition blank : view1 := V1 QReq None None None None None.
Fixpoint of_exchange (n i : nat) (l : list (nat * response)) : list (iid * view1) :=
  match l with [] => [] | (j, r) :: l => (if j =? i then [((0, n), h1rsp r)] else []) ++ of_exchange (S n) i l end.
Definition closed_down k := match c_mode k with MClosed => true | _ => false end.
Definition has_final := XOneH13.has_final.

Definition asked_line p := Line (fst p) [((0, fst p), req_view (snd p))] Ended.
Definition heard_line k i := Line i (of_exchange 0 i (c_got k)) (far (closed_down k) (has_final (got_of i (c_got k)))).
Definition client_book k := Book (map asked_line (indexed (c_sent k))) (map (heard_line k) (seq 0 (length (c_sent k)))).

Definition taken_line (p : nat * entry) := match snd p with
  | Took q => Line (fst p) [((0, fst p), req_view q)] Ended
  | Refused _ _ => Line (fst p) [((0, fst p), blank)] Aborted
  | Idled _ => Line (fst p) [] Aborted end.
(** A request that the server has begun to read and works on, or has
    answered, before it has been read whole. *)
Definition begun s := match s_mode s with Bodying _ => true | _ => false end || match s_pre s with [] => false | _ => s_done s =? length (s_log s) end.
Definition begun_line s := if begun s then
  [Line (length (s_log s)) [((0, length (s_log s)), blank)] (match s_mode s with Halted => Aborted | _ => Going end)] else [].
Definition said_line s i := Line i (of_exchange 0 i (tag 0 (vgroups s))) (far (RefWalk.shut (s_write s)) (has_final (nth i (vgroups s) []))).
Definition server_book s := Book (map (said_line s) (seq 0 (length (vgroups s)))) (map taken_line (indexed (s_log s)) ++ begun_line s).
Definition h1_seen k s := observed (client_book k) (server_book s).

(** ** Places *)
Lemma indexed_keys {A} (l : list A) : map fst (indexed l) = seq 0 (length l).
Proof. unfold indexed. generalize 0. induction l as [|a l IH]; intros n; [reflexivity|]. cbn. now rewrite IH. Qed.
Lemma asked_keys k : map key (out (client_book k)) = seq 0 (length (c_sent k)).
Proof. cbn [out client_book]. rewrite map_map. exact (indexed_keys _). Qed.
Lemma heard_keys k : map key (into (client_book k)) = seq 0 (length (c_sent k)).
Proof. cbn [into client_book]. rewrite map_map. apply map_id. Qed.
Lemma taken_keys s : map key (into (server_book s)) = seq 0 (length (s_log s) + if begun s then 1 else 0).
Proof.
  cbn [into server_book]. rewrite map_app, map_map, seq_app. f_equal; [|unfold begun_line; now destruct (begun s)].
  rewrite <- indexed_keys. apply map_ext. intros [i [q|st m|m]]; reflexivity.
Qed.
Lemma said_keys s : map key (out (server_book s)) = seq 0 (length (vgroups s)).
Proof. cbn [out server_book]. rewrite map_map. apply map_id. Qed.

Lemma exchange_in n i l m : In m (of_exchange n i l) -> exists d r, nth_error l d = Some (i, r) /\ m = ((0, n + d), h1rsp r).
Proof.
  revert n. induction l as [|[j r] l IH]; intros n I; [destruct I|]. cbn [of_exchange] in I. apply in_app_iff in I as [I|I].
  - destruct (Nat.eqb_spec j i) as [->|_]; [|destruct I]. destruct I as [<-|[]]. exists 0, r. rewrite Nat.add_0_r. auto.
  - destruct (IH _ I) as (d & r0 & N & ->). exists (S d), r0. rewrite <- Nat.add_succ_comm. auto.
Qed.
Lemma in_exchange n i l d r : nth_error l d = Some (i, r) -> In ((0, n + d), h1rsp r) (of_exchange n i l).
Proof.
  revert n d. induction l as [|[j r0] l IH]; intros n [|d] N; try discriminate N; cbn [of_exchange]; apply in_or_app.
  - injection N as -> ->. left. rewrite Nat.eqb_refl, Nat.add_0_r. now left.
  - right. rewrite <- Nat.add_succ_comm. exact (IH _ _ N).
Qed.
Lemma exchange_nodup n i l : NoDup (map fst (of_exchange n i l)).
Proof.
  revert n. induction l as [|[j r] l IH]; intros n; [constructor|]. cbn [of_exchange]. destruct (j =? i); [|exact (IH _)]. cbn. constructor; [|exact (IH _)].
  intros I. apply in_map_iff in I as (m & E & I). destruct (exchange_in _ _ _ _ I) as (d & r0 & _ & ->). injection E as E. lia.
Qed.
Lemma exchange_app n i l l' : of_exchange n i (l ++ l') = of_exchange n i l ++ of_exchange (n + length l) i l'.
Proof. revert n. induction l as [|[j r] l IH]; intros n; cbn [app of_exchange length]; [now rewrite Nat.add_0_r|]. rewrite IH, <- app_assoc. do 2 f_equal. f_equal. lia. Qed.
Lemma final_role r : final1 (h1rsp r) = (200 <=? rsp_status r).
Proof.
  unfold final1, h1rsp. cbn [vrole]. destruct (Nat.ltb_spec (rsp_status r) 200) as [L|L]; symmetry; [exact (proj2 (Nat.leb_gt _ _) L)|exact (proj2 (Nat.leb_le _ _) L)].
Qed.
Lemma exchange_finals n i l : length (filter (fun m : iid * view1 => final1 (snd m)) (of_exchange n i l)) = length (filter (fun r => 200 <=? rsp_status r) (got_of i l)).
Proof.
  revert n. induction l as [|[j r] l IH]; intros n; [reflexivity|]. unfold got_of in *. cbn [of_exchange filter fst]. destruct (j =? i); [|exact (IH _)].
  cbn [app filter map snd]. rewrite final_role. destruct (200 <=? rsp_status r); cbn [length]; now rewrite IH.
Qed.
Lemma final_there i l : has_final (got_of i l) = true -> exists n r, nth_error l n = Some (i, r) /\ 200 <= rsp_status r.
Proof. intros H. apply existsb_exists in H as (r & I & S). apply in_got_of, In_nth_error in I as (n & N). exists n, r. split; [exact N|now apply Nat.leb_le]. Qed.

Lemma ids_lines (f : nat -> line) l : ids (map f l) = flat_map (fun i => map fst (msgs (f i))) l.
Proof. unfold ids, entries. induction l as [|a l IH]; [reflexivity|]. cbn. rewrite map_app, IH, map_map. reflexivity. Qed.
Lemma nodup_parts {A B} (f : A -> list B) l : NoDup l -> (forall a, In a l -> NoDup (f a)) -> (forall a b x, In a l -> In b l -> In x (f a) -> In x (f b) -> a = b) -> NoDup (flat_map f l).
Proof.
  induction l as [|a l IH]; intros N F D; [constructor|]. inversion N as [|? ? N1 N2]; subst. cbn. apply NoDup_app; [apply F; now left| |].
  - apply IH; [exact N2|intros b I; apply F; now right|intros b c x I J; apply D; now right].
  - intros x I J. apply in_flat_map in J as (b & Ib & J). apply N1. rewrite (D a b x (or_introl eq_refl) (or_intror Ib) I J). exact Ib.
Qed.
Lemma ids_responses t (f : nat -> line) l n : (forall i, msgs (f i) = of_exchange 0 i t) -> l = seq 0 n -> NoDup (ids (map f l)).
Proof.
  intros F ->. rewrite ids_lines. apply nodup_parts; [apply seq_NoDup|intros i _; rewrite F; apply exchange_nodup|].
  intros i j x _ _ I J. rewrite F in I, J. apply in_map_iff in I as (m & <- & I), J as (m' & E & J).
  destruct (exchange_in _ _ _ _ I) as (d & r & N & ->), (exchange_in _ _ _ _ J) as (d' & r' & N' & ->). cbn [fst Nat.add] in E. injection E as ->. rewrite N in N'. now injection N'.
Qed.
Definition single (x : line) := exists v, msgs x = [((0, key x), v)].
Lemma ids_single l : (forall x, In x l -> single x) -> NoDup (map key l) -> NoDup (ids l).
Proof.
  intros H N. assert (E : ids l = map (fun k => (0, k)) (map key l)).
  { unfold ids, entries. clear N. induction l as [|x l IH]; [reflexivity|]. cbn. destruct (H x (or_introl eq_refl)) as (v & ->). cbn. f_equal. apply IH. intros y I. apply H. now right. }
  rewrite E. clear E H. induction (map key l) as [|a m IH]; [constructor|]. inversion N as [|? ? N1 N2]; subst. cbn. constructor; [|exact (IH N2)].
  intros I. apply in_map_iff in I as (b & X & I). injection X as ->. exact (N1 I).
Qed.
Lemma asked_in k x : In x (out (client_book k)) <-> exists i q, nth_error (c_sent k) i = Some q /\ x = asked_line (i, q).
Proof.
  cbn [out client_book]. rewrite in_map_iff. split.
  - intros ([i q] & <- & I). apply indexed_nth in I. eauto.
  - intros (i & q & N & ->). exists (i, q). split; [reflexivity|exact (index_of _ _ _ N)].
Qed.
Lemma taken_in s x : In x (into (server_book s)) <-> (exists i a, nth_error (s_log s) i = Some a /\ x = taken_line (i, a)) \/ In x (begun_line s).
Proof.
  cbn [into server_book]. rewrite in_app_iff, in_map_iff. split; (intros [H|H]; [left|right; exact H]).
  - destruct H as ([i a] & <- & I). apply indexed_nth in I. eauto.
  - destruct H as (i & a & N & ->). exists (i, a). split; [reflexivity|exact (index_of _ _ _ N)].
Qed.
Lemma taken_single s x : NoIdled (s_log s) -> In x (into (server_book s)) -> single x.
Proof.
  intros Aw I. apply taken_in in I as [(i & a & N & ->)|I]; [destruct a; [eexists; reflexivity..|destruct (Aw _ _ N)]|]. unfold begun_line in I. destruct (begun s); [|destruct I].
  destruct I as [<-|[]]. eexists. reflexivity.
Qed.

Lemma nth_lt {A} (l : list A) n a : nth_error l n = Some a -> n < length l.
Proof. intros H. apply nth_error_Some. congruence. Qed.
Lemma got_of_tag gs : forall a i, got_of (a + i) (tag a gs) = nth i gs [].
Proof.
  assert (Z : forall b c (l : list response), got_of b (map (fun r => (c, r)) l) = if Nat.eqb c b then l else []).
  { intros b c l. unfold got_of. induction l as [|r l IH]; cbn [map filter fst]; [now destruct (c =? b)|]. destruct (c =? b); cbn [map snd]; now rewrite IH. }
  assert (App : forall i l l', got_of i (l ++ l') = got_of i l ++ got_of i l') by (intros; unfold got_of; now rewrite filter_app, map_app).
  assert (Y : forall gs a b, a < b -> got_of a (tag b gs) = []).
  { clear gs. induction gs as [|g gs IH]; intros a b L; [reflexivity|]. cbn [tag]. rewrite App, Z, IH by lia. destruct (Nat.eqb_spec b a); [lia|reflexivity]. }
  induction gs as [|g gs IH]; intros a i; [now destruct i|]. cbn [tag]. rewrite App, Z. destruct i as [|i].
  - rewrite Nat.add_0_r, Nat.eqb_refl, Y by lia. apply app_nil_r.
  - destruct (Nat.eqb_spec a (a + S i)); [lia|]. cbn [app nth]. rewrite <- (IH (S a) i). f_equal. lia.
Qed.

(** ** What one end has of the other's *)
Record Joined k s : Prop := {
  jo_taken : forall i q, nth_error (s_log s) i = Some (Took q) -> nth_error (c_sent k) i = Some q;
  jo_logged : length (s_log s) <= length (c_sent k);
  jo_early : begun s = true -> length (s_log s) < length (c_sent k);
  jo_done : length (s_said s) = s_done s /\ s_done s <= length (s_log s);
  jo_read : exists rest, tag 0 (vgroups s) = c_got k ++ rest;
  jo_below : forall i r, In (i, r) (c_got k) -> i < length (c_sent k);
  jo_final : forall i, length (filter (fun r => 200 <=? rsp_status r) (got_of i (c_got k))) <= 1;
  (** once the client has the final response, it has them all *)
  jo_whole : forall i, has_final (got_of i (c_got k)) = true -> nth_error (vgroups s) i = Some (got_of i (c_got k));
  (** every answer is to something that was read *)
  jo_awake : NoIdled (s_log s) }.

Theorem connection_joined c d k s : (forall x, ~ k_late d x) -> JRun c d jfresh (k, s) -> RefRefusals.plainly s -> measured k -> Joined k s.
Proof.
  intros La R P Cn. pose proof (RefClosed.steady_awake _ _ _ La R) as Sy. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & _). pose proof (RefClosed.never_idle _ _ La R2) as Ni.
  pose proof (RefRefusals.brief_minv _ _ _ Sy P Ni) as M. pose proof (got_exact _ _ _ Sy P Ni) as G. cbn [fst snd] in *. pose proof (got_ordered _ _ R1) as O.
  pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI. destruct (got_prefix _ _ M G Cn O) as (rest & E). pose proof (si_done _ _ (run_inv _ _ _ (fresh_inv d) R2)) as Ld.
  assert (As : forall i a, nth_error (s_log s) i = Some a -> i < length (c_sent k)).
  { intros i a N. refine (conn_asked _ _ _ _ _ _ R N _). destruct a; try reflexivity. destruct (Ni _ _ N). }
  constructor.
  - intros i q N. exact (taken_exact _ _ _ _ _ _ R N).
  - destruct (length (s_log s)) as [|n] eqn:El; [lia|]. destruct (nth_error (s_log s) n) as [a|] eqn:N; [exact (As _ _ N)|apply nth_error_None in N; lia].
  - unfold begun. intros Bg. apply orb_true_iff in Bg as [Bg|Bg].
    { destruct (s_mode s) eqn:Md; try discriminate Bg. destruct (conn_head _ _ _ _ _ R Md) as (q0 & Q0 & _). exact (nth_lt _ _ _ Q0). }
    revert Bg. destruct (s_pre s) as [|e l] eqn:Ep; [discriminate|]. intros D. apply Nat.eqb_eq in D. destruct (proj1 (proj2 M)) as (q & Q & _); [rewrite Ep; discriminate|]. rewrite <- D. exact (nth_lt _ _ _ Q).
  - split; [exact (said_done _ _ R2)|exact Ld].
  - eauto.
  - intros i r I. destruct (ki_owns _ _ KI _ _ I) as [Ow _]. destruct Ow as (q & ? & ? & ? & ? & Q & _). exact (nth_lt _ _ _ Q).
  - exact (or_final _ O).
  - intros i F. destruct (final_there _ _ F) as (n & r & N & St). apply nth_error_In in N. destruct (ki_owns _ _ KI _ _ N) as [Ow _]. destruct Ow as (q & ? & ? & ? & ? & Q & _).
    assert (Fi : is_final q r = true) by (unfold is_final, interim_up, interim; rewrite (proj2 (Nat.ltb_ge _ _) St), (proj2 (Nat.eqb_neq (rsp_status r) 101)) by lia; now rewrite !andb_false_r).
    pose proof (ki_final _ _ KI _ _ _ N Q Fi) as Lt. destruct (proj1 M i (or_intror Lt)) as (g & V & _ & Le). specialize (Le Lt). rewrite V. f_equal.
    rewrite <- (firstn_all g), <- Le. apply same_firstn. intros m r' X. destruct (G _ _ _ X) as (r0 & q0 & W & Q0 & Wh). pose proof W as (g' & V' & W'). rewrite V in V'. injection V' as <-.
    now rewrite (measured_whole _ _ _ Wh (Cn _ _ _ (proj2 (in_got_of _ _ _) (nth_error_In _ _ X)) Q0)).
  - exact Ni.
Qed.

(** ** No conflict *)
Lemma blank_ok v : vrole v = QReq -> vok1 v blank.
Proof. intros R. unfold vok1, RHop4.agree. cbn. repeat split; try exact R; intros x y _ E; discriminate E. Qed.
Lemma begun_at s x : In x (begun_line s) -> begun s = true /\ key x = length (s_log s) /\ msgs x = [((0, length (s_log s)), blank)] /\ stage x <> Ended.
Proof. unfold begun_line. destruct (begun s); [|intros []]. intros [<-|[]]. cbn. destruct (s_mode s); repeat split; discriminate. Qed.
Lemma same_msgs l : Forall2 same_msg l l.
Proof. induction l as [|m l IH]; constructor; [split; [reflexivity|apply vok1_refl]|exact IH]. Qed.
Theorem joined_links k s : Joined k s -> Linked (client_book k) (server_book s).
Proof.
  intros [Tk Lg Ea [Sd Dn] (rest & Rd) Be Fi Wh Aw].
  assert (Vl : length (vgroups s) <= length (s_log s) + if begun s then 1 else 0).
  { unfold vgroups, begun. rewrite length_app, Sd. destruct (s_pre s); [cbn; lia|]. cbn [length]. destruct (Nat.eqb_spec (s_done s) (length (s_log s))); rewrite ?orb_true_r; [lia|]. destruct (_ || _); lia. }
  assert (Tl : length (s_log s) + (if begun s then 1 else 0) <= length (c_sent k)) by (destruct (begun s) eqn:E; [specialize (Ea eq_refl)|]; lia).
  assert (Ks : NoDup (map key (into (server_book s)))) by (rewrite taken_keys; apply seq_NoDup).
  constructor.
  - rewrite asked_keys, heard_keys, said_keys. repeat split; first [apply seq_NoDup|exact Ks].
  - split; intros x I; [apply asked_in in I as (i & q & _ & ->); discriminate|destruct (taken_single _ _ Aw I) as (v & ->); discriminate].
  - rewrite asked_keys, heard_keys, said_keys, taken_keys. split; [apply incl_refl|]. intros i I. apply in_seq in I. apply in_seq. lia.
  - split; [|split; [|split]].
    + apply ids_single; [intros x I; apply asked_in in I as (i & q & _ & ->); eexists; reflexivity|rewrite asked_keys; apply seq_NoDup].
    + apply ids_single; [intros x; now apply taken_single|exact Ks].
    + eapply ids_responses; [intros i; reflexivity|reflexivity].
    + eapply ids_responses; [intros i; reflexivity|reflexivity].
  - intros x I _. apply taken_in in I as [(i & a & N & ->)|I].
    + assert (L : i < length (c_sent k)) by (pose proof (nth_lt _ _ _ N); lia).
      destruct (nth_error (c_sent k) i) as [q|] eqn:Q; [|apply nth_error_None in Q; lia]. exists (asked_line (i, q)). split; [apply asked_in; eauto|].
      destruct a as [q'|st m|m]; [..|destruct (Aw _ _ N)]; (split; [reflexivity|split; [|intros E; first [reflexivity|discriminate E]]]); eexists _, []; (split; [rewrite app_nil_r; reflexivity|]); constructor; try constructor; try reflexivity.
      * cbn. rewrite (Tk _ _ N) in Q. injection Q as ->. apply vok1_refl.
      * now apply blank_ok.
    + apply begun_at in I as (E & K & M & St). specialize (Ea E). destruct (nth_error (c_sent k) (length (s_log s))) as [q|] eqn:Q; [|apply nth_error_None in Q; lia].
      exists (asked_line (length (s_log s), q)). split; [apply asked_in; eauto|]. rewrite K, M. split; [reflexivity|]. split; [|intros X; contradiction].
      eexists _, []. split; [rewrite app_nil_r; reflexivity|]. constructor; [|constructor]. split; [reflexivity|now apply blank_ok].
  - intros x I H. cbn [into client_book] in I. apply in_map_iff in I as (i & <- & I). cbn [msgs stage key heard_line] in *.
    assert (Lv : i < length (vgroups s) /\ (has_final (got_of i (c_got k)) = true -> has_final (nth i (vgroups s) []) = true)).
    { split.
      - assert (T : forall gs a j r, In (j, r) (tag a gs) -> j < a + length gs).
        { induction gs as [|g gs IH]; intros a j r J; [destruct J|]. cbn [tag] in J. apply in_app_iff in J as [J|J]; [apply in_map_iff in J as (? & E & _); injection E as <- _; cbn; lia|specialize (IH _ _ _ J); cbn; lia]. }
        assert (X : exists r, In (i, r) (c_got k)).
        { destruct H as [H|H]; [|apply far_ended in H; destruct (final_there _ _ H) as (n & r & N & _); exists r; exact (nth_error_In _ _ N)].
          destruct (of_exchange 0 i (c_got k)) as [|m l] eqn:E; [contradiction|]. destruct (exchange_in 0 i (c_got k) m) as (d & r & N & _); [rewrite E; now left|]. exists r. exact (nth_error_In _ _ N). }
        destruct X as (r & X). apply (T _ 0 i r). rewrite Rd. apply in_or_app. now left.
      - intros F. now rewrite (nth_error_nth _ _ [] (Wh _ F)). }
    exists (said_line s i). split; [cbn [out server_book]; apply in_map, in_seq; lia|]. split; [reflexivity|]. split.
    + cbn [msgs said_line]. rewrite Rd, exchange_app. eexists _, _. split; [reflexivity|]. apply same_msgs.
    + intros E. apply far_yes, (proj2 Lv). exact (far_ended _ _ E).
  - intros x I. cbn [into client_book] in I. apply in_map_iff in I as (i & <- & I). cbn [msgs heard_line]. rewrite exchange_finals. apply Fi.
Qed.
Theorem h1_agrees k s : Joined k s -> Agrees (h1_seen k s).
Proof. intros J. exact (linked_agrees _ _ (joined_links _ _ J)). Qed.

(** ** When it is safe *)
Definition target_known (q : request) := vfull1 (req_view q).
(** Each request was read whole and has a target that HCC-X knows; each has
    its final response on the server's record, or the server has closed;
    and the client has it, or has closed. *)
Definition Served k s := forall i, i < length (c_sent k) ->
  (exists q, nth_error (s_log s) i = Some (Took q) /\ target_known q) /\
  i < length (vgroups s) /\ (has_final (nth i (vgroups s) []) = true \/ RefWalk.shut (s_write s) = true) /\
  (has_final (got_of i (c_got k)) = true \/ closed_down k = true).
Lemma full_response r : vfull1 (h1rsp r).
Proof. split; [discriminate|]. split; [intros E; unfold h1rsp in E; cbn [vrole] in E; destruct (_ <? _); discriminate E|]. repeat split; discriminate. Qed.
Lemma far_over d f : far d f <> Going <-> f = true \/ d = true.
Proof. destruct d, f; cbn; intuition congruence. Qed.
Theorem h1_verdict k s : Joined k s -> (Fulfils (h1_seen k s) <-> Served k s).
Proof.
  intros J. pose proof (joined_links _ _ J) as Ln. rewrite (fulfils_settled _ _ Ln). destruct J as [Tk Lg Ea [Sd Dn] (rest & Rd) Be Fi Wh Aw]. split.
  - intros [(_ & K2 & _ & _) (_ & _ & O3 & O4) Me _ _] i L. destruct (nth_error (c_sent k) i) as [q|] eqn:Q; [|apply nth_error_None in Q; lia].
    destruct (Me (asked_line (i, q))) as [(h & Ih & Kh) [(y & z & (Iy & Ky) & (Iz & Kz))|[X _]]]; [apply asked_in; eauto| |discriminate X].
    cbn [key asked_line fst] in Kh, Ky, Kz. split; [|split; [|split]].
    + pose proof Iy as Iy'. apply taken_in in Iy as [(j & a & N & ->)|Iy].
      * assert (j = i) as -> by (destruct a; exact Ky). destruct a as [q'|st m|m].
        -- exists q'. split; [exact N|]. exact (K2 _ _ Iy' (or_introl eq_refl)).
        -- destruct (K2 _ _ Iy' (or_introl eq_refl)) as [X _]. now destruct X.
        -- destruct (Aw _ _ N).
      * apply begun_at in Iy as (_ & _ & M & _). destruct (K2 y _ Iy' ltac:(rewrite M; now left)) as [X _]. now destruct X.
    + cbn [out server_book] in Iz. apply in_map_iff in Iz as (j & <- & Iz). apply in_seq in Iz. cbn in Kz. lia.
    + pose proof (O3 _ Iz) as X. cbn [out server_book] in Iz. apply in_map_iff in Iz as (j & <- & Iz). cbn in Kz. subst j. exact (proj1 (far_over _ _) X).
    + pose proof (O4 _ Ih) as X. cbn [into client_book] in Ih. apply in_map_iff in Ih as (j & <- & Ih). cbn in Kh. subst j. exact (proj1 (far_over _ _) X).
  - intros S.
    assert (Tq : forall i a, nth_error (s_log s) i = Some a -> exists q, a = Took q /\ target_known q).
    { intros i a N. destruct (S i) as ((q & N' & T) & _); [pose proof (nth_lt _ _ _ N); lia|]. rewrite N in N'. injection N' as ->. eauto. }
    assert (Ne : forall x, ~ In x (begun_line s)).
    { intros x I. apply begun_at in I as (E & _). destruct (S _ (Ea E)) as ((q & N & _) & _). pose proof (nth_lt _ _ _ N). lia. }
    assert (Al : forall i q, nth_error (c_sent k) i = Some q -> nth_error (s_log s) i = Some (Took q) /\ target_known q).
    { intros i q Q. destruct (S i (nth_lt _ _ _ Q)) as ((q' & N & T) & _). rewrite (Tk _ _ N) in Q. injection Q as ->. auto. }
    assert (Vr : length (vgroups s) <= length (c_sent k)).
    { unfold vgroups. rewrite length_app, Sd. destruct (s_pre s) as [|e l] eqn:Ep; [cbn; lia|]. cbn [length]. destruct (Nat.eq_dec (s_done s) (length (s_log s))) as [X|X]; [|lia].
      assert (E : begun s = true) by (unfold begun; rewrite Ep, (proj2 (Nat.eqb_eq _ _) X); apply orb_true_r). specialize (Ea E). lia. }
    constructor.
    + split; [|split; [|split]]; intros x m I M.
      * apply asked_in in I as (i & q & Q & ->). destruct M as [<-|[]]. exact (proj2 (Al _ _ Q)).
      * apply taken_in in I as [(i & a & N & ->)|I]; [|destruct (Ne _ I)]. destruct (Tq _ _ N) as (q & -> & T). destruct M as [<-|[]]. exact T.
      * cbn [out server_book] in I. apply in_map_iff in I as (i & <- & I). destruct (exchange_in _ _ _ _ M) as (d & r & _ & ->). apply full_response.
      * cbn [into client_book] in I. apply in_map_iff in I as (i & <- & I). destruct (exchange_in _ _ _ _ M) as (d & r & _ & ->). apply full_response.
    + split; [|split; [|split]]; intros x I.
      * apply asked_in in I as (i & q & Q & ->). discriminate.
      * apply taken_in in I as [(i & a & N & ->)|I]; [|destruct (Ne _ I)]. destruct (Tq _ _ N) as (q & -> & T). discriminate.
      * cbn [out server_book] in I. apply in_map_iff in I as (i & <- & I). apply in_seq in I. apply far_over. destruct (S i) as (_ & _ & X & _); [lia|exact X].
      * cbn [into client_book] in I. apply in_map_iff in I as (i & <- & I). apply in_seq in I. apply far_over. destruct (S i) as (_ & _ & _ & X); [lia|exact X].
    + intros x I. apply asked_in in I as (i & q & Q & ->). destruct (Al _ _ Q) as [N _]. pose proof (nth_lt _ _ _ Q) as L. destruct (S i L) as (_ & V & _). split.
      * exists (heard_line k i). split; [cbn [into client_book]; apply in_map, in_seq; lia|reflexivity].
      * left. exists (taken_line (i, Took q)), (said_line s i). split; (split; [|reflexivity]); [apply taken_in; left; eauto|cbn [out server_book]; apply in_map, in_seq; lia].
    + split; intros x m I M.
      * apply asked_in in I as (i & q & Q & ->). left. apply in_ids. exists (taken_line (i, Took q)). eexists. split; [apply taken_in; left; exists i, (Took q); split; [exact (proj1 (Al _ _ Q))|reflexivity]|]. split; [now left|]. destruct M as [<-|[]]. reflexivity.
      * cbn [out server_book] in I. apply in_map_iff in I as (i & <- & I). apply in_seq in I. destruct (S i) as (_ & _ & _ & C); [lia|].
        destruct (has_final (got_of i (c_got k))) eqn:F.
        -- left. cbn [msgs said_line] in M. rewrite Rd, exchange_app in M. apply in_app_iff in M as [M|M].
           ++ apply in_ids. exists (heard_line k i), m. split; [cbn [into client_book]; apply in_map, in_seq; lia|auto].
           ++ exfalso. pose proof (got_of_tag (vgroups s) 0 i) as G. cbn [Nat.add] in G. rewrite (nth_error_nth _ _ [] (Wh _ F)), Rd in G.
              unfold got_of in G. rewrite filter_app, map_app in G. rewrite <- (app_nil_r (map snd (filter _ (c_got k)))) in G at 2. apply app_inv_head in G.
              destruct (exchange_in _ _ _ _ M) as (d & r & N & _). apply nth_error_In in N.
              assert (Y : In r (map snd (filter (fun p => Nat.eqb (fst p) i) rest))) by (apply in_map_iff; exists (i, r); split; [reflexivity|]; apply filter_In; split; [exact N|apply Nat.eqb_refl]). rewrite G in Y. destruct Y.
        -- destruct C as [C|C]; [discriminate C|]. right. right. exists (heard_line k i). split; [split; [cbn [into client_book]; apply in_map, in_seq; lia|reflexivity]|]. cbn. unfold far. now rewrite F, C.
    + intros x I E. cbn [into client_book] in I. apply in_map_iff in I as (i & <- & I). apply far_ended in E. destruct (final_there _ _ E) as (n & r & N & St).
      exists ((0, 0 + n), h1rsp r). split; [exact (in_exchange 0 _ _ _ _ N)|]. cbn [snd]. rewrite final_role. now apply Nat.leb_le.
Qed.
