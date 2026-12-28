(** * RT-I: what holds of every execution

    [RTEx] judges seven runs.  Here the schedule, the cuts and the
    gateway's choices are arbitrary.

    - [same_places]: on the HTTP/1.1 connection the two ends place every
      message alike: the origin's j-th take is the interval of the j-th
      request sent, and the gateway's n-th read is the interval of the
      n-th answer written, given to request n.
    - [source_found]: so the source that [RTObs] computes for a relayed
      response is always there, and it is the instance that the origin
      wrote for the request of that number.
    - [assoc_mispaired], [mispaired_assoc]: an association conflict of the
      observation is a relay to a stream whose request was not the one
      answered; [dup_twice]: a doubled relay is one response settled on
      two streams.
    - [no_unrelayed], [no_orphan], [no_dangling], [no_boundary]: these
      conflicts do not occur, whatever the gateway chooses.
    - [paired_no_assoc]: a gateway that answers each stream with the
      response to that stream's own request has no conflict of the
      association kind in any execution, at any moment.

    Not shown here: that the two ends of the HTTP/2 hop agree frame by
    frame, and that every conversion is one that HCC-X allows.  So this is
    not yet "safe for every execution of a right gateway"; [RTEx] has
    those two by computation on its runs. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec SpRun Response HFClientConn HFDuplex HFOctets HFAssoc HFServerConn HFSeq HFConn RefClient RefServer
  XOne XOneView XOneH1B XOneH2 XTwo XTwoHF HFH2AuditSession RefH2Watch RefH2Run RTSys RTObs.
From FvHttp Require HFH2State HFH2Frames HFH2Message XH2 RefH2Duo HFReceive HFClientRead HFAssoc XOneH1Ex XOneH13 RefRelay RefLife.
Import ListNotations.

(** ** Intervals *)
Definition full_spans (l : list (nat * span)) := forall j a b, In (j, (a, b)) l -> a < b.
Lemma chain_after l : forall a c, chain a l c -> full_spans l -> forall j x y, In (j, (x, y)) l -> a <= x /\ y <= c.
Proof.
  induction l as [|[i [u v]] l IH]; intros a c C F j x y I; [destruct I|]. destruct C as (-> & L & C).
  assert (F' : full_spans l) by (intros ? ? ? I'; apply (F _ _ _ (or_intror I'))). destruct I as [E|I].
  - injection E as -> -> ->. split; [lia|]. clear -C. revert y C. induction l as [|[i [u v]] l IH]; intros y C; cbn in C; [lia|]. destruct C as (-> & L & C). specialize (IH _ C). lia.
  - destruct (IH _ _ C F' _ _ _ I). lia.
Qed.
Lemma chain_once l : forall a c, chain a l c -> full_spans l -> NoDup (map snd l).
Proof.
  induction l as [|[i [u v]] l IH]; intros a c C F; [constructor|]. destruct C as (-> & L & C).
  assert (F' : full_spans l) by (intros ? ? ? I'; apply (F _ _ _ (or_intror I'))). cbn [map snd]. constructor; [|exact (IH _ _ C F')].
  intros I. apply in_map_iff in I as ([j [x y]] & E & I). cbn in E. injection E as -> ->. destruct (chain_after _ _ _ C F' _ _ _ I). pose proof (F _ _ _ (or_introl eq_refl)). lia.
Qed.
Lemma chain_split l m : forall a c, chain a (l ++ m) c -> exists b, chain a l b /\ chain b m c.
Proof.
  induction l as [|[i [u v]] l IH]; intros a c C; [exists a; split; [reflexivity|exact C]|]. cbn [Datatypes.app chain] in C. destruct C as (-> & L & C).
  destruct (IH _ _ C) as (b & A & B). exists b. split; [split; [reflexivity|split; [exact L|exact A]]|exact B].
Qed.
Lemma chain_same l : forall a b c, chain a l b -> chain a l c -> b = c.
Proof. induction l as [|[i [u v]] l IH]; intros a b c A B; cbn in *; [congruence|]. destruct A as (_ & _ & A), B as (_ & _ & B). eauto. Qed.
Lemma seq_split l m (n : nat) : map fst (l ++ m : list (nat * span)) = seq 0 n -> forall k, map fst l = seq 0 k -> forall x m', m = x :: m' -> fst x = k.
Proof.
  intros E k K x m' ->. rewrite map_app, K in E. cbn [map] in E. apply (f_equal (fun l => nth_error l k)) in E. rewrite nth_error_app2, length_seq, Nat.sub_diag in E by (rewrite length_seq; lia). cbn [nth_error] in E.
  assert (L : k < n). { destruct (Nat.lt_ge_cases k n) as [L|L]; [exact L|]. rewrite (proj2 (nth_error_None _ _)) in E by (rewrite length_seq; lia). discriminate. }
  rewrite (nth_error_nth' _ 0) in E by (rewrite length_seq; exact L). rewrite seq_nth in E by exact L. now injection E.
Qed.
(** The octets from the place where a chain ends. *)
Lemma cut_tail a b x : within (a, b) x -> skipn a x = cut_at (a, b) x ++ skipn b x.
Proof.
  unfold within, cut_at. cbn [fst snd]. intros [L M]. rewrite <- (firstn_skipn (b - a) (skipn a x)) at 1. f_equal. rewrite skipn_skipn. f_equal. lia.
Qed.
Lemma cut_len a b x : within (a, b) x -> length (cut_at (a, b) x) = b - a.
Proof. unfold within, cut_at. cbn [fst snd]. intros [L M]. rewrite length_firstn, length_skipn. lia. Qed.

(** ** Both ends place every message alike *)
Lemma fwd_event t j s : In (j, s) (fwds t) -> exists i, In (EFwd i j (fst s) (snd s)) t.
Proof. unfold fwds. intros I. apply in_flat_map in I as (e & I & J). destruct e; cbn in J; first [destruct J as [J|[]]|destruct J]. injection J as <- <-. eauto. Qed.
Lemma take_event t j s : In (j, s) (takes t) -> In (ETake j (fst s) (snd s)) t.
Proof. unfold takes. intros I. apply in_flat_map in I as (e & I & J). destruct e; cbn in J; first [destruct J as [J|[]]|destruct J]. injection J as <- <-. exact I. Qed.
Lemma said_event t j s : In (j, s) (saids t) -> In (ESaid j (fst s) (snd s)) t.
Proof. unfold saids. intros I. apply in_flat_map in I as (e & I & J). destruct e; cbn in J; first [destruct J as [J|[]]|destruct J]. injection J as <- <-. exact I. Qed.
Lemma got_event t j s : In (j, s) (gots t) -> In (EGot j (fst s) (snd s)) t.
Proof. unfold gots. intros I. apply in_flat_map in I as (e & I & J). destruct e; cbn in J; first [destruct J as [J|[]]|destruct J]. injection J as <- <-. exact I. Qed.
Lemma cut_some a b x : within (a, b) x -> cut_at (a, b) x <> [] -> a < b.
Proof. intros W N. pose proof (cut_len _ _ _ W) as E. destruct (Nat.lt_ge_cases a b) as [L|L]; [exact L|]. destruct (cut_at (a, b) x); [contradiction|cbn in E; lia]. Qed.
Lemma fwds_full t y : Facts t y -> full_spans (fwds t).
Proof.
  intros F j a b I. apply fwd_event in I as [i I]. apply (fa_true _ _ F) in I. cbn [true_of fst snd] in I. destruct I as (W & fs & bd & q & _ & U & _). apply (cut_some _ _ _ W).
  apply up_of_ok in U as (c & N & _). exact N.
Qed.
Lemma takes_full t y : Facts t y -> full_spans (takes t).
Proof. intros F j a b I. apply take_event, (fa_true _ _ F) in I. cbn [true_of fst snd] in I. destruct I as (W & q & _ & N & _). exact (cut_some _ _ _ W N). Qed.
Lemma answer_text q r w : reply q false = (r, w, CKeep) -> RspOctets rstrict (req_method q) w r CKeep /\ HFAssoc.is_final q r = true /\ (rsp_status r = 101 -> offers_upgrade q = true) /\ interim (rsp_status r) = false.
Proof.
  intros E. pose proof (reply_good _ _ _ _ _ E) as [W _]. inversion W as [r0 u k A B C| |r0 u k0 ws w0 d k A B C D]; subst; [|inversion D].
  split; [exact A|]. split; [|auto]. unfold HFAssoc.is_final, interim_up. rewrite B. cbn [orb]. destruct (Nat.eqb_spec (rsp_status r) 101) as [X|X]; [rewrite (C X); reflexivity|now rewrite andb_false_r].
Qed.
Lemma saids_full t y : Facts t y -> full_spans (saids t).
Proof.
  intros F j a b I. apply said_event, (fa_true _ _ F) in I. cbn [true_of fst snd] in I. destruct I as (W & q & r & _ & _ & R). apply (cut_some _ _ _ W).
  destruct (answer_text _ _ _ R) as (O & _). exact (proj1 (O true)).
Qed.
Lemma gots_full t y : Facts t y -> full_spans (gots t).
Proof. intros F j a b I. apply got_event, (fa_true _ _ F) in I. cbn [true_of fst snd] in I. destruct I as (W & k & q & r & c & _ & _ & O). exact (cut_some _ _ _ W (proj1 (O true))). Qed.

Lemma up_poll_wait k k' : up_poll k = Some k' -> exists q os r, c_wait k = q :: os /\ c_got k' = c_got k ++ [(c_owner k, r)] /\ c_sent k' = c_sent k /\ c_wait k' = if HFAssoc.is_final q r then os else c_wait k.
Proof.
  unfold up_poll. destruct (c_mode k), (c_wait k) as [|q os] eqn:W; try discriminate; destruct (HFClientRead.client_says _ _ _ _) as [r z c| | | |]; try discriminate; intros [= <-]; exists q, os, r; cbn [RefClient.answer c_got c_sent c_wait]; rewrite ?W; auto.
Qed.
(** One text read at the same place by two readers ends at one place. *)
Lemma same_end (x y rest : bytes) a b b' : x = y ++ rest -> within (a, b) y -> within (a, b') x -> skipn b y ++ rest = skipn b' x -> b = b'.
Proof.
  unfold within. cbn [fst snd]. intros -> W W' E. apply (f_equal (@length _)) in E. rewrite length_app, !length_skipn in E. rewrite length_app in *. lia.
Qed.
Lemma skip_more (y rest : bytes) a b : within (a, b) y -> skipn a (y ++ rest) = cut_at (a, b) y ++ skipn b y ++ rest.
Proof. intros W. rewrite skipn_app. replace (a - length y) with 0 by (unfold within in W; cbn in W; lia). cbn [skipn]. rewrite (cut_tail _ _ _ W), <- app_assoc. reflexivity. Qed.
Record level (t : list event) (y : core) : Prop := {
  lv_q : exists z, fwds t = takes t ++ z;
  lv_r : exists z, saids t = gots t ++ z;
  lv_own : c_owner (g_up (y_g y)) = length (c_got (g_up (y_g y)));
  lv_got : forall n j r, nth_error (c_got (g_up (y_g y))) n = Some (j, r) -> j = n /\ exists r0, nth_error (s_said (y_o y)) n = Some [r0] /\ rsp_sim r0 r /\ interim (rsp_status r) = false }.

(** The next message of the reader is the next of the writer. *)
Lemma next_place (W R : list (nat * span)) z j a b N e : W = R ++ z -> map fst W = seq 0 N -> map fst R = seq 0 j -> chain 0 W e -> chain 0 R a -> a < b -> b <= e ->
  exists b' z', z = (j, (a, b')) :: z'.
Proof.
  intros -> E K C D L M. destruct z as [|[i [u v]] z'].
  - rewrite app_nil_r in C. pose proof (chain_same _ _ _ _ C D). lia.
  - pose proof (seq_split _ _ _ E _ K _ _ eq_refl) as Q. cbn in Q. subst i. apply chain_split in C as (c & C1 & C2). pose proof (chain_same _ _ _ _ C1 D). subst c. destruct C2 as (<- & Le & _).
    exists v, z'. reflexivity.
Qed.

Theorem same_places jobs t y : Exec jobs t y -> level t y.
Proof.
  induction 1 as [y S|t y m y' es X [(zq & Lq) (zr & Lr) Lo Lg] S].
  - unfold start in S. destruct (mux_client jobs); [|discriminate]. destruct gate_link; [|discriminate]. injection S as <-.
    constructor; cbn; try (exists []; reflexivity); [reflexivity|]. intros [|n] j r E; discriminate E.
  - destruct (exec_facts _ _ _ X) as [F P]. pose proof (X_step _ _ _ _ _ _ X S) as X'. destruct (exec_facts _ _ _ X') as [F' P']. pose proof (step_grows _ _ _ _ _ _ X S) as G.
    pose proof (exec_h1 _ _ _ X) as J. destruct (conn_ends _ _ _ _ J) as (Kr & _). pose proof (krun_inv _ _ _ (cfresh_inv _) Kr) as [_ (dn & Wt) _ _ _ _ _ _].
    pose proof (exec_h1 _ _ _ X') as J'. destruct (conn_ends _ _ _ _ J') as (_ & _ & Bu & Bd).
    assert (Keep : fwds es = [] -> takes es = [] -> saids es = [] -> gots es = [] -> c_owner (g_up (y_g y')) = c_owner (g_up (y_g y)) -> c_got (g_up (y_g y')) = c_got (g_up (y_g y)) -> level (t ++ es) y').
    { intros E1 E2 E3 E4 E5 E6. constructor; unfold fwds, takes, saids, gots in *; rewrite ?flat_map_app, ?E1, ?E2, ?E3, ?E4, ?app_nil_r, ?E5, ?E6; eauto.
      intros n j r N. destruct (Lg _ _ _ N) as (-> & r0 & A & B). split; [reflexivity|]. exists r0. split; [exact (longer_nth _ _ _ _ (gr_said _ _ G) A)|exact B]. }
    destruct m as [n|n| |n|n| | |i|n|n| |i n|i st|i n st| |n|n]; try (apply Keep; stepped S; reflexivity).
    + (* a request sent: one more to be taken *)
      stepped S. match goal with E : ready _ = true |- _ => apply ready_left in E as Lf end.
      constructor; unfold fwds, takes, saids, gots in *; rewrite ?flat_map_app; cbn [flat_map set_up y_g y_o g_up enqueue]; rewrite ?app_nil_r; eauto.
      * eexists. rewrite Lq, <- app_assoc. reflexivity.
      * unfold c_owner in *. cbn [enqueue c_sent c_wait c_got]. rewrite <- Lo, Wt, !length_app. cbn [length]. lia.
    + (* a response read: the answer that stands there *)
      stepped S. match goal with E : up_poll _ = Some ?k' |- _ => destruct (up_poll_reads _ _ E (pl_open _ P) (ex_intro _ dn Wt)) as (_ & q1 & r1 & c1 & w1 & N1 & N2 & I1 & R1); rename k' into kk; rename E into Ep end.
      destruct (fa_gots _ _ F) as [G1 G2]. destruct (fa_saids _ _ F) as [D1 D2]. set (a := length (c_all (g_up (y_g y))) - length (c_in (g_up (y_g y)))) in *. set (b := length (c_all kk) - length (c_in kk)) in *.
      set (n := length (c_got (g_up (y_g y)))) in *.
      assert (Ig : In (n, (a, b)) (gots (t ++ [EGot n a b]))) by (unfold gots; rewrite flat_map_app; apply in_or_app; right; left; reflexivity).
      pose proof (gots_full _ _ F' _ _ _ Ig) as Lab. pose proof (fa_true _ _ F' _ (in_elt _ _ _)) as Tg. cbn [true_of set_up y_g y_o g_up] in Tg.
      destruct Tg as (Wg & j2 & q2 & r2 & c2 & M1 & M2 & M3). cbn [set_up y_g y_o g_up] in Bd.
      assert (Bl : Begins (c_all kk) (said_o (y_o y))) by (unfold said_o; exact (begins_more _ _ _ Bd)). destruct Bl as (rest & Bl).
      destruct (next_place _ _ zr n a b _ _ Lr D1 G1 D2 G2 Lab ltac:(rewrite Bl, length_app; destruct Wg as [_ Wg]; cbn [snd] in Wg; lia)) as (b' & z' & Ez).
      assert (Is : In (n, (a, b')) (saids t)) by (rewrite Lr, Ez; apply in_or_app; right; left; reflexivity).
      apply said_event, (fa_true _ _ F) in Is. cbn [true_of fst snd] in Is. destruct Is as (Ws & q3 & r3 & A1 & A2 & A3).
      destruct (answer_text _ _ _ A3) as (O3 & Fi & Up & Ni).
      rewrite N2 in M1. rewrite nth_error_app2, Nat.sub_diag in M1 by (unfold n; lia). injection M1 as <- <-.
      assert (Q : req_sim q1 q3).
      { destruct (conn_requests _ _ _ _ _ _ J A1) as (q4 & B1 & B2 & _). rewrite Lo in N1. fold n in N1. congruence. }
      destruct (up_poll_wait _ _ Ep) as (q4 & os & r4 & V1 & V2 & V3 & V4). rewrite V3, N1 in M2. injection M2 as <-.
      assert (r4 = r1) as -> by (rewrite N2 in V2; apply app_inj_tail in V2 as [_ V2]; congruence).
      assert (q4 = q1) as ->.
      { unfold c_owner in N1. rewrite Wt, V1, length_app in N1. replace (length dn + length (q4 :: os) - length (q4 :: os)) with (length dn) in N1 by lia. rewrite nth_error_app2, Nat.sub_diag in N1 by lia. now injection N1. }
      pose proof (proj2 (O3 true) (skipn b' (said_o (y_o y)))) as Z1. rewrite <- (cut_tail _ _ _ Ws) in Z1. rewrite Bl, (skip_more _ _ _ _ Wg) in Z1 at 1. rewrite <- (proj1 Q) in Z1.
      destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ Z1 (proj2 (M3 true) (skipn b (c_all kk) ++ rest))) as [Sim Re].
      assert (b = b') as <- by exact (same_end _ _ _ _ _ _ Bl Wg Ws (eq_sym Re)).
      assert (Fn : HFAssoc.is_final q1 r1 = true) by (revert Fi; unfold HFAssoc.is_final; now rewrite (HFReceive.offers_sim _ _ Q), (proj1 (proj2 Sim))).
      rewrite Fn in V4. constructor; unfold fwds, takes, saids, gots in *; rewrite ?flat_map_app; cbn [flat_map set_up y_g y_o g_up]; rewrite ?app_nil_r; eauto.
      * exists z'. rewrite Lr, Ez, <- app_assoc. reflexivity.
      * unfold c_owner in *. rewrite V3, V4, N2, length_app. cbn [length]. rewrite Wt, V1, length_app in Lo |- *. cbn [length] in Lo |- *. unfold n in *. lia.
      * intros k j r N. destruct (Nat.lt_ge_cases k n) as [Lk|Lk].
        -- rewrite N2, nth_error_app1 in N by exact Lk. exact (Lg _ _ _ N).
        -- rewrite N2, nth_error_app2 in N by exact Lk. destruct (k - length (c_got (g_up (y_g y)))) as [|d] eqn:Dk; [|destruct d; discriminate N]. cbn [nth_error] in N. injection N as <- <-.
           assert (k = n) as -> by (unfold n in *; lia). split; [exact Lo|]. exists r3. split; [exact A2|]. split; [exact Sim|]. rewrite <- (proj1 (proj2 Sim)). exact Ni.
    + (* the origin takes a request: the one that stands there *)
      stepped S. match goal with E : serve _ = Some (?s', ?q0, ?w0) |- _ => destruct (serve_more _ _ _ _ E) as (r1 & B1 & v1 & B2 & B3 & B4); destruct (proj2 (serve_run _ _ _ _ E)) as (A1 & A2 & A3 & A4 & A5 & A6); rename s' into ss; rename q0 into qq; rename w0 into ww end.
      destruct (fa_fwds _ _ F) as [G1 G2]. destruct (fa_takes _ _ F) as [D1 D2]. set (a := length (s_all (y_o y)) - length (s_in (y_o y))) in *. set (b := length (s_all ss) - length (s_in ss)) in *.
      set (n := length (s_log (y_o y))) in *.
      match goal with |- level (t ++ [?e; ?f]) _ => pose proof (fa_true _ _ F' e (in_elt _ _ _)) as Tg;
        assert (Ig : In (n, (a, b)) (takes (t ++ [e; f]))) by (unfold takes; rewrite flat_map_app; apply in_or_app; right; left; reflexivity) end.
      pose proof (takes_full _ _ F' _ _ _ Ig) as Lab. cbn [true_of set_o y_g y_o] in Tg. destruct Tg as (Wg & q2 & M1 & M2). cbn [set_o y_g y_o] in Bu.
      assert (Bl : Begins (s_all ss) (said_up (g_up (y_g y)))) by (unfold said_up; exact (begins_more _ _ _ Bu)). destruct Bl as (rest & Bl).
      destruct (next_place _ _ zq n a b _ _ Lq G1 D1 G2 D2 Lab ltac:(rewrite Bl, length_app; destruct Wg as [_ Wg]; cbn [snd] in Wg; lia)) as (b' & z' & Ez).
      assert (Is : In (n, (a, b')) (fwds t)) by (rewrite Lq, Ez; apply in_or_app; right; left; reflexivity).
      apply fwd_event in Is as [i Is]. apply (fa_true _ _ F) in Is. cbn [true_of fst snd] in Is. destruct Is as (Ws & fs & bd & q3 & _ & U3 & _). apply up_of_ok in U3 as (c3 & O3).
      pose proof (proj2 O3 (skipn b' (said_up (g_up (y_g y))))) as Z1. cbv beta in Z1. rewrite <- (cut_tail _ _ _ Ws) in Z1. rewrite Bl, (skip_more _ _ _ _ Wg) in Z1 at 1.
      destruct (req_one_cut _ _ _ _ _ _ _ _ _ Z1 (proj2 M2 (skipn b (s_all ss) ++ rest))) as [Re _].
      assert (b = b') as <- by exact (same_end _ _ _ _ _ _ Bl Wg Ws (eq_sym Re)).
      constructor; unfold fwds, takes, saids, gots in *; rewrite ?flat_map_app; cbn [flat_map set_o y_g y_o]; rewrite ?app_nil_r; eauto.
      * rewrite Lq, Ez. exists z'. now rewrite <- app_assoc.
      * eexists. rewrite Lr, <- app_assoc. reflexivity.
      * intros k j r N. destruct (Lg _ _ _ N) as (-> & r0 & A & B). split; [reflexivity|]. exists r0. split; [exact (longer_nth _ _ _ _ (gr_said _ _ G) A)|exact B].
Qed.

(** ** The records of the HTTP/1.1 hop, by place *)
Definition at_ (x : span * option nat * hv) := (bkey x, bsp x).
Definition key_of (x : nat * span) := (Some (fst x), snd x).
Lemma rows_of (f : event -> list (span * option nat * hv)) (g : event -> list (nat * span)) t : (forall e, In e t -> map at_ (f e) = map key_of (g e)) -> map at_ (flat_map f t) = map key_of (flat_map g t).
Proof. induction t as [|e t IH]; intros H; [reflexivity|]. cbn [flat_map]. rewrite !map_app, IH by (intros e' I; apply H; now right). now rewrite (H e (or_introl eq_refl)). Qed.
Lemma rows_sent t y : Facts t y -> map at_ (sentq t (g_up (y_g y))) = map key_of (fwds t).
Proof. intros F. apply rows_of. intros e I. apply (fa_true _ _ F) in I. destruct e; try reflexivity. cbn [true_of] in I. destruct I as (_ & ? & ? & q & _ & _ & E). now rewrite E. Qed.
Lemma rows_took t y : Facts t y -> map at_ (tookq t (y_o y)) = map key_of (takes t).
Proof. intros F. apply rows_of. intros e I. apply (fa_true _ _ F) in I. destruct e; try reflexivity. cbn [true_of] in I. destruct I as (_ & q & E & _). now rewrite E. Qed.
Lemma rows_said t y : Facts t y -> map at_ (saidr t (y_o y)) = map key_of (saids t).
Proof. intros F. apply rows_of. intros e I. apply (fa_true _ _ F) in I. destruct e; try reflexivity. cbn [true_of] in I. destruct I as (_ & q & r & E & E' & _). now rewrite E, E'. Qed.
Lemma rows_got t y : Facts t y -> level t y -> map at_ (gotr t (g_up (y_g y))) = map key_of (gots t).
Proof.
  intros F L. apply rows_of. intros e I. apply (fa_true _ _ F) in I. destruct e; try reflexivity. cbn [true_of] in I. destruct I as (_ & j & q & r & c & E & _). rewrite E.
  now destruct (lv_got _ _ L _ _ _ E) as (-> & _).
Qed.
Lemma spans_of l m : map at_ l = map key_of m -> map bsp l = map snd m.
Proof. intros E. apply (f_equal (map snd)) in E. rewrite !map_map in E. exact E. Qed.
Lemma keys_of l m : map at_ l = map key_of m -> map bkey l = map (fun x => Some (fst x)) m.
Proof. intros E. apply (f_equal (map fst)) in E. rewrite !map_map in E. exact E. Qed.
Lemma nth_place (l : list (nat * span)) n s N : map fst l = seq 0 N -> In (n, s) l -> nth_error l n = Some (n, s).
Proof.
  intros E I. apply In_nth_error in I as [m M]. pose proof (map_nth_error fst _ _ M) as K. rewrite E in K. cbn [fst] in K.
  assert (L : m < N) by (rewrite <- (length_seq N 0), <- E; apply nth_error_Some; rewrite E, K; discriminate).
  rewrite (nth_error_nth' _ 0), seq_nth in K by (rewrite ?length_seq; exact L). injection K as <-. exact M.
Qed.
Lemma indexed_has {A} (l : list A) k x : nth_error l k = Some x -> In (k, x) (indexed l).
Proof.
  unfold indexed. assert (G : forall b, nth_error l k = Some x -> In (b + k, x) (combine (seq b (length l)) l)); [|exact (G 0)].
  revert k. induction l as [|a l IH]; intros k b E; [destruct k; discriminate E|]. cbn [length seq combine]. destruct k as [|k]; cbn in E.
  - injection E as ->. left. now rewrite Nat.add_0_r.
  - right. rewrite Nat.add_succ_r. exact (IH _ (S b) E).
Qed.
Lemma source_at (l : list (span * option nat * hv)) (m : list (nat * span)) N n s : map bsp l = map snd m -> map fst m = seq 0 N -> NoDup (map snd m) -> In (n, s) m -> srcof l s = Some (0, n).
Proof.
  intros E K D I. pose proof (nth_place _ _ _ _ K I) as M. pose proof (map_nth_error snd _ _ M) as M'. cbn [snd] in M'. rewrite <- E in M'.
  unfold srcof. destruct (find _ _) as [[k x]|] eqn:F.
  - apply find_some in F as [I' Q]. cbn [snd fst] in *. apply span_eqb_ok in Q. apply indexed_nth in I'. apply (map_nth_error bsp) in I'. rewrite Q in I'. f_equal. f_equal.
    rewrite <- E in D. apply (proj1 (NoDup_nth_error _) D); [apply nth_error_Some; intros Z0; pose proof (eq_trans (eq_sym Z0) I') as Z1; discriminate Z1|exact (eq_trans I' (eq_sym M'))].
  - exfalso. apply nth_error_In, in_map_iff in M' as (x & Q & J). apply In_nth_error in J as [k J].
    assert (H : In (k, x) (indexed l)).
    { exact (indexed_has _ _ _ J). }
    pose proof (find_none _ _ F _ H) as W. cbn [snd] in W. rewrite (proj2 (span_eqb_ok _ _) Q) in W. discriminate.
Qed.

(** Every response that the gateway has read has its source: the instance
    that the origin wrote for the request with this number. *)
Lemma got_span t y n : Facts t y -> n < length (c_got (g_up (y_g y))) -> exists s, In (n, s) (gots t) /\ read_at t n = Some s.
Proof.
  intros F L. destruct (fa_gots _ _ F) as [E _]. unfold read_at. match goal with |- context [find ?f ?l] => destruct (find f l) as [[k s]|] eqn:Q end.
  - apply find_some in Q as [I Q]. cbn in Q. apply Nat.eqb_eq in Q as ->. exists s. split; [exact I|reflexivity].
  - exfalso. assert (I : In n (map fst (gots t))) by (rewrite E; apply in_seq; lia). apply in_map_iff in I as (x & <- & I). pose proof (find_none _ _ Q _ I) as K. cbn in K. now rewrite Nat.eqb_refl in K.
Qed.
Lemma got_said t y s n : level t y -> In (n, s) (gots t) -> In (n, s) (saids t).
Proof. intros L I. destruct (lv_r _ _ L) as [z ->]. apply in_or_app. now left. Qed.
Lemma src_said jobs t y n s : Exec jobs t y -> In (n, s) (gots t) -> srcof (saidr t (y_o y)) s = Some (0, n).
Proof.
  intros X I. destruct (exec_facts _ _ _ X) as [F _]. pose proof (same_places _ _ _ X) as L. destruct (fa_saids _ _ F) as [E C].
  exact (source_at _ _ _ _ _ (spans_of _ _ (rows_said _ _ F)) E (chain_once _ _ _ C (saids_full _ _ F)) (got_said _ _ _ _ L I)).
Qed.
Theorem source_found jobs t y n j r : Exec jobs t y -> nth_error (c_got (g_up (y_g y))) n = Some (j, r) ->
  origin_of t y n = Some (0, n) /\ j = n /\ exists r0, nth_error (s_said (y_o y)) n = Some [r0] /\ rsp_sim r0 r.
Proof.
  intros X N. destruct (exec_facts _ _ _ X) as [F _]. pose proof (same_places _ _ _ X) as L.
  destruct (got_span _ _ n F) as (s & I & E); [apply nth_error_Some; congruence|]. split; [unfold origin_of; rewrite E; exact (src_said _ _ _ _ _ X I)|].
  destruct (lv_got _ _ L _ _ _ N) as (-> & r0 & A & B & _). eauto.
Qed.

(** ** Forwarding and relaying *)
Lemma fwd_pair_in t i j : In (i, j) (fwd_pairs t) <-> exists a b, In (EFwd i j a b) t.
Proof.
  unfold fwd_pairs. rewrite in_flat_map. split.
  - intros (e & I & J). destruct e; cbn in J; first [destruct J as [J|[]]|destruct J]. injection J as <- <-. eauto.
  - intros (a & b & I). eexists. split; [exact I|now left].
Qed.
Lemma pairs_fwds t : map snd (fwd_pairs t) = map fst (fwds t).
Proof. unfold fwd_pairs, fwds. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map]. rewrite !map_app, IH. now destruct e. Qed.
Definition relays (t : list event) i n := In (ERelay i n) t.
Lemma source_relay jobs t y (w : @wrec view1) b : Exec jobs t y -> In (wi w, Relayed b) (provenance t y) -> wk w = Some (fst (wi w)) ->
  exists i n, relays t i n /\ wi w = (i, 0) /\ wk w = Some i /\ b = (0, n) /\ n < length (c_got (g_up (y_g y))).
Proof.
  intros X I K. unfold provenance in I. apply in_flat_map in I as (w' & _ & I). destruct (wi w') as [i [|o]]; [|destruct I]. destruct (src_of t y i) as [s|] eqn:S; [|destruct I].
  destruct I as [I|[]]. injection I as I ->. unfold src_of in S. destruct (find (settled_by i) t) as [e|] eqn:F; [|discriminate]. apply find_some in F as [F Q].
  destruct e as [| | | |i' n|i'|i' n]; try discriminate. cbn in Q. apply Nat.eqb_eq in Q as ->.
  destruct (exec_facts _ _ _ X) as [Fa _]. pose proof (fa_true _ _ Fa _ F) as T. cbn [true_of] in T. destruct T as (q & r & a & T & _). unfold fetched in T.
  destruct (nth_error (c_got (g_up (y_g y))) n) as [[j r']|] eqn:N; [|discriminate]. destruct (source_found _ _ _ _ _ _ X N) as (O & _). rewrite O in S. injection S as <-.
  exists i, n. rewrite <- I in *. split; [exact F|]. split; [reflexivity|]. split; [exact K|]. split; [reflexivity|]. apply nth_error_Some. congruence.
Qed.
(** The reads of the gateway on the HTTP/1.1 hop. *)
Lemma read_row jobs t y x : Exec jobs t y -> In x (r (rsp (xone (hopB t y)))) -> exists n, rk x = Some n /\ rs x = Some (0, n) /\ n < length (c_got (g_up (y_g y))).
Proof.
  intros X I. destruct (exec_facts _ _ _ X) as [F _]. pose proof (same_places _ _ _ X) as L. cbn in I. rewrite app_nil_r in I. apply in_map_iff in I as ([m w] & <- & I). cbn [rk rs fst snd].
  apply indexed_nth in I. pose proof (map_nth_error at_ _ _ I) as M. rewrite (rows_got _ _ F L) in M. apply nth_error_In, in_map_iff in M as ([n s] & E & M). injection E as E1 E2. cbn [fst snd] in *.
  exists n. rewrite <- E1, <- E2. split; [reflexivity|]. split; [exact (src_said _ _ _ _ _ X M)|].
  destruct (fa_gots _ _ F) as [K _]. assert (M1 : In n (map fst (gots t))) by exact (in_map fst _ _ M). rewrite K in M1. apply in_seq in M1. lia.
Qed.
Lemma row_read jobs t y n : Exec jobs t y -> n < length (c_got (g_up (y_g y))) -> exists x, In x (r (rsp (xone (hopB t y)))) /\ rk x = Some n /\ rs x = Some (0, n).
Proof.
  intros X L0. destruct (exec_facts _ _ _ X) as [F _]. pose proof (same_places _ _ _ X) as L. destruct (got_span _ _ _ F L0) as (s & I & _).
  apply (in_map key_of) in I as M. rewrite <- (rows_got _ _ F L) in M. apply in_map_iff in M as (w & E & M). injection E as E1 E2. cbn [fst snd] in *.
  apply In_nth_error in M as [m M]. eexists. split; [cbn; rewrite app_nil_r; apply in_map_iff; exists (m, w); split; [reflexivity|exact (indexed_has _ _ _ M)]|]. cbn [rk rs fst snd]. rewrite E2. split; [exact E1|]. exact (src_said _ _ _ _ _ X I).
Qed.
Lemma gate_write y w : In w (swrites (gw_srv y)) -> wk w = Some (fst (wi w)).
Proof. intros I. destruct (rw_id _ _ _ I) as (s & _ & K & E & _). now rewrite E. Qed.

(** A relay to a stream whose request is not the one answered. *)
Definition mispaired (t : list event) i n := relays t i n /\ ~ In (i, n) (fwd_pairs t).
Theorem assoc_mispaired jobs t y : Exec jobs t y -> Assoc J21 (observed_as t y) -> exists i n, mispaired t i n.
Proof.
  intros X (_ & w & b & x & kA & kB & Y & K & I & R & S & L & N). destruct (source_relay _ _ _ _ _ X I (gate_write _ _ Y)) as (i & n & A & _ & B & -> & _).
  destruct (read_row _ _ _ _ X R) as (n' & R1 & R2 & _). exists i, n. split; [exact A|]. rewrite S in R2. injection R2 as <-. rewrite L in R1. injection R1 as <-. rewrite K in B. injection B as <-. exact N.
Qed.
(** The converse: as soon as the response is on its way to the client. *)
Lemma settled_once t : NoDup (settles t) -> forall i e, In e t -> settles [e] = [i] -> find (settled_by i) t = Some e.
Proof.
  induction t as [|a t IH]; intros D i e I S; [destruct I|]. change (a :: t) with ([a] ++ t) in D. unfold settles in D. rewrite flat_map_app in D. cbn [find].
  destruct I as [->|I].
  - destruct e; cbn in S; try discriminate; injection S as ->; cbn; now rewrite Nat.eqb_refl.
  - assert (J : In i (settles t)) by (unfold settles; apply in_flat_map; exists e; split; [exact I|]; unfold settles in S; cbn [flat_map] in S; rewrite app_nil_r in S; rewrite S; now left).
    assert (Q : settled_by i a = false).
    { destruct a; try reflexivity; cbn in D |- *; inversion D as [|? ? D1 D2]; subst; apply Nat.eqb_neq; intros ->; contradiction. }
    rewrite Q. apply IH; [|exact I|exact S]. destruct a; cbn in D; try exact D; inversion D; assumption.
Qed.
Theorem mispaired_assoc jobs t y i n v : Exec jobs t y -> mispaired t i n -> In v (w (rsp (hopA y))) -> wi v = (i, 0) -> Assoc J21 (observed_as t y).
Proof.
  intros X [A N] W I. destruct (exec_facts _ _ _ X) as [F _]. pose proof (fa_true _ _ F _ A) as T. cbn [true_of] in T. destruct T as (q & r & a & T & _). unfold fetched in T.
  destruct (nth_error (c_got (g_up (y_g y))) n) as [[j r']|] eqn:Q; [|discriminate]. destruct (source_found _ _ _ _ _ _ X Q) as (O & _).
  destruct (row_read _ _ _ n X) as (x & X1 & X2 & X3); [apply nth_error_Some; congruence|].
  split. { unfold observed_as. cbn [fqc]. unfold all_in. apply Nat.eqb_eq. rewrite <- (length_map snd), pairs_fwds, (proj1 (fa_fwds _ _ F)). apply length_seq. }
  exists v, (0, n), x, i, n. split; [exact W|]. split; [rewrite (gate_write _ _ W), I; reflexivity|]. split.
  { cbn [observed_as fr]. unfold provenance. apply in_flat_map. exists v. split; [exact W|]. rewrite I. unfold src_of. rewrite (settled_once _ (fa_once _ _ F) i (ERelay i n) A eq_refl), O. now left. }
  split; [exact X1|]. split; [exact X3|]. split; [exact X2|exact N].
Qed.

(** ** Conflicts that no choice of the gateway can cause *)
Theorem no_unrelayed jobs t y : Exec jobs t y -> ~ Unrelayed J21 (observed_as t y).
Proof.
  intros X (_ & v & b & Y & I & N). destruct (source_relay _ _ _ _ _ X I (gate_write _ _ Y)) as (i & n & _ & _ & _ & -> & L).
  destruct (row_read _ _ _ n X L) as (x & X1 & _ & X3). apply N. exists x. split; [exact X1|exact X3].
Qed.
Lemma sent_keys jobs t y k : Exec jobs t y -> In k (wkeys (rqs (xone (hopB t y)))) <-> exists i, In (i, k) (fwd_pairs t).
Proof.
  intros X. destruct (exec_facts _ _ _ X) as [F _]. unfold wkeys. rewrite somes_in. cbn. rewrite map_map. cbn.
  assert (E : map (fun p => bkey (snd p)) (indexed (sentq t (g_up (y_g y)))) = map (fun x => Some (fst x)) (fwds t)).
  { transitivity (map bkey (sentq t (g_up (y_g y)))); [|exact (keys_of _ _ (rows_sent _ _ F))]. unfold indexed. generalize 0. induction (sentq t (g_up (y_g y))) as [|x l IH]; intros b; [reflexivity|]. cbn. now rewrite IH. }
  split.
  - intros I. assert (I' : In (Some k) (map (fun x => Some (fst x)) (fwds t))) by (rewrite <- E; exact I). apply in_map_iff in I' as (x & [= <-] & I'). apply (in_map fst) in I'.
    assert (J : In (fst x) (map snd (fwd_pairs t))) by (rewrite pairs_fwds; exact I'). apply in_map_iff in J as ([i j] & <- & J). exists i. exact J.
  - intros [i I]. apply (in_map snd) in I. rewrite pairs_fwds in I. apply in_map_iff in I as (x & Q & I). cbn in Q. rewrite <- Q.
    assert (J : In (Some (fst x)) (map (fun x => Some (fst x)) (fwds t))) by exact (in_map (fun x => Some (fst x)) _ _ I). rewrite <- E in J. exact J.
Qed.
Theorem no_orphan jobs t y : Exec jobs t y -> ~ Orphan J21 (observed_as t y).
Proof. intros X (_ & _ & k & K & N & _). apply (sent_keys _ _ _ _ X) in K as [i I]. apply N. exact (in_map snd _ _ I). Qed.
Theorem no_boundary jobs t y : Exec jobs t y -> ~ Boundary (hq (hopB t y)) /\ ~ Boundary (hr (hopB t y)).
Proof.
  intros X. destruct (exec_facts _ _ _ X) as [F _]. pose proof (same_places _ _ _ X) as L.
  assert (S : forall l l' m m', map at_ l = map key_of m -> map at_ l' = map key_of m' -> (exists z, m' = m ++ z) -> forall x, In x l -> In (bsp x) (map bsp l')).
  { intros l l' m m' E E' [z ->] x I. rewrite (spans_of _ _ E'), map_app. apply in_or_app. left. rewrite <- (spans_of _ _ E). now apply in_map. }
  split; intros (_ & [(x & I & N)|(p & P & _)]); try discriminate P; apply N; cbn [hopB hq hr br bw] in *.
  - exact (S _ _ _ _ (rows_took _ _ F) (rows_sent _ _ F) (lv_q _ _ L) _ I).
  - exact (S _ _ _ _ (rows_got _ _ F L) (rows_said _ _ F) (lv_r _ _ L) _ I).
Qed.

(** *** What the gateway forwards it has read *)
Lemma mirror_half os : half HFH2State.Local (mirror os) = half HFH2State.Remote os.
Proof. unfold half, mirror. induction os as [|o os IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. destruct o as [[] ? ?|[] ? ?|?|? ? ?]; reflexivity. Qed.
Lemma goes_frame who i e : forall os s u, goes who s os = Some u -> In (i, e) (half HFH2State.Remote os) -> i <> 0.
Proof.
  induction os as [|o os IH]; intros s u G I; [destruct I|]. cbn [goes] in G. destruct (go who s o) as [v|] eqn:Q; [|discriminate].
  change (o :: os) with ([o] ++ os) in I. unfold half in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [|exact (IH _ _ G I)].
  destruct o as [[] j e'|? ? ?|?|? ? ?]; cbn in I; try contradiction. destruct I as [I|[]]. injection I as -> ->.
  cbn [go] in Q. destruct (message_op e) as [op|]; [|discriminate]. destruct (_ && _); [discriminate|]. unfold book_move in Q. destruct (HFH2State.advance _ _ _ _); [|discriminate].
  intros ->. cbn in Q. discriminate.
Qed.
Lemma forwarded_read jobs t y i j : Exec jobs t y -> In (i, j) (fwd_pairs t) -> In i (rkeys (rqs (hopA y))).
Proof.
  intros X I. apply fwd_pair_in in I as (a & b & I). destruct (exec_facts _ _ _ X) as [F _]. apply (fa_true _ _ F) in I. cbn [true_of] in I. destruct I as (_ & fs & bd & q & W & _).
  unfold whole in W. destruct (RefH2Duo.ended _) eqn:En; [|discriminate]. destruct (h2heads (asked (y_g y) i)) as [|gs l] eqn:H; [discriminate|].
  assert (E0 : XH2.sreq (gw_seen y) i = asked (y_g y) i) by (unfold XH2.sreq, gw_seen, asked, request_of; cbn [asking]; now rewrite mirror_half).
  assert (E : XH2.sreq (wholes (gw_seen y)) i = asked (y_g y) i).
  { unfold XH2.sreq in *. rewrite wholes_on. unfold done_on. rewrite E0. now rewrite En. }
  assert (O : In i (ones (wholes (gw_seen y)))).
  { unfold ones. apply nodup_In. unfold astreams. apply filter_In.
    assert (P : exists e, In (i, e) (half HFH2State.Local (wholes (gw_seen y)))).
    { rewrite <- E in H. unfold XH2.sreq in H. unfold HFH2Frames.project in H. destruct (flat_map _ _) as [|z zs] eqn:Z; [discriminate H|]. assert (J : In z (z :: zs)) by now left. rewrite <- Z in J.
      apply in_flat_map in J as ([k e] & J & J'). unfold HFH2Frames.for_stream in J'. cbn [fst snd] in J'. destruct (Nat.eqb_spec i k) as [->|]; [|destruct J']. eauto. }
    destruct P as [e P]. split.
    - rewrite map_app. apply in_or_app. left. exact (in_map fst _ _ P).
    - apply negb_true_iff, Nat.eqb_neq. rewrite half_wholes in P. apply filter_In in P as [P _]. unfold gw_seen in P. rewrite mirror_half in P. exact (goes_frame _ _ _ _ _ _ (linked_goes _ _ (h2_gate _ _ (exec_h2 _ _ _ X))) P). }
  assert (C : In (Wr (i, 0) (Some i) (rqview gs (HFH2Message.body (asked (y_g y) i)) (flat_map regular l))) (creq (wholes (gw_seen y)) (ones (wholes (gw_seen y))))).
  { unfold creq. apply in_flat_map. exists i. split; [exact O|]. rewrite E. unfold h2req. rewrite H. now left. }
  unfold rkeys. rewrite somes_in. cbn [hopA h2obs rqs r gw_srv sreads]. unfold delivered. rewrite map_map. cbn [rk]. apply In_nth_error in C as [k C]. apply indexed_has in C.
  apply (in_map (fun p => wk (snd p))) in C. exact C.
Qed.
Theorem no_dangling jobs t y : Exec jobs t y -> ~ Dangling J21 (observed_as t y).
Proof.
  intros X (i & j & I & [(_ & N)|(_ & N)]); apply N.
  - apply (sent_keys _ _ _ _ X). exists i. exact I.
  - exact (forwarded_read _ _ _ _ _ X I).
Qed.

(** ** The association kind, decided by the relays alone *)
Theorem dup_twice jobs t y : Exec jobs t y -> DupRelay J21 (observed_as t y) -> exists i i' n, i <> i' /\ relays t i n /\ relays t i' n.
Proof.
  intros X (v & v' & b & Y & Y' & N & I & I'). destruct (source_relay _ _ _ _ _ X I (gate_write _ _ Y)) as (i & n & A & B & _ & -> & _).
  destruct (source_relay _ _ _ _ _ X I' (gate_write _ _ Y')) as (i' & n' & A' & B' & _ & [= <-] & _). exists i, i', n. split; [intros ->; apply N; congruence|auto].
Qed.
Lemma fwd_pair_once jobs t y i i' j : Exec jobs t y -> In (i, j) (fwd_pairs t) -> In (i', j) (fwd_pairs t) -> i = i'.
Proof.
  intros X. destruct (exec_facts _ _ _ X) as [F _]. pose proof (proj1 (fa_fwds _ _ F)) as E. rewrite <- pairs_fwds in E.
  assert (D : NoDup (map snd (fwd_pairs t))) by (rewrite E; apply seq_NoDup). clear -D. induction (fwd_pairs t) as [|[a b] l IH]; intros I I'; [destruct I|]. cbn [map snd] in D. inversion D as [|? ? D1 D2]; subst.
  destruct I as [I|I], I' as [I'|I'].
  - congruence.
  - injection I as -> ->. destruct D1. exact (in_map snd _ _ I').
  - injection I' as -> ->. destruct D1. exact (in_map snd _ _ I).
  - auto.
Qed.
(** A gateway that answers each stream with the response to that stream's
    request: no association conflict of any of the five sorts, in any
    execution, at any moment, whatever the cuts and the order of the
    streams. *)
Theorem paired_no_assoc jobs t y : Exec jobs t y -> (forall i n, relays t i n -> In (i, n) (fwd_pairs t)) -> ~ KAssoc J21 (observed_as t y).
Proof.
  intros X P [A|[A|[A|[A|A]]]].
  - destruct (assoc_mispaired _ _ _ X A) as (i & n & R & N). exact (N (P _ _ R)).
  - exact (no_unrelayed _ _ _ X A).
  - exact (no_dangling _ _ _ X A).
  - exact (no_orphan _ _ _ X A).
  - destruct (dup_twice _ _ _ X A) as (i & i' & n & N & R & R'). exact (N (fwd_pair_once _ _ _ _ _ _ X (P _ _ R) (P _ _ R'))).
Qed.
