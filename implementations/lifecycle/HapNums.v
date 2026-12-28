(** * IV832, IV833, IV837: which client request a message and a response
      belong to, while the request is still arriving

    [HapInterim.owner] says this for runs in which each request was read to
    its end, and [HapFeed.projection] takes a run of [HapFeed] there only
    when the current request is complete.  Here it is proved for the runs of
    [HapFeed] themselves, at any moment, also in the middle of a body.  No
    octet that did not arrive is mentioned, and no complete request is made
    up.

    [note] is the history: when a stream is made, the number of the request
    that the client connection reads goes with its address; when a stream
    gets the server connection, its number is put behind the numbers of the
    messages before.  Both are read off the step ([nlog_any]: nothing is
    added to a run).  A response has no number there.

    - [owned]: the invariant;
    - [forwarded]: message [k] on the server connection was made from
      request [n_att n] at [k], as far as that request is there now
      ([Of]); the numbers grow;
    - [relayed_unfinished]: a response written for request [i] was read
      as an answer to a message that was made from request [i], and its text
      is made from what was read there.

    [Of f i h]: what the client connection has of its request number [i]
    gives the message [h].  For the request that is being read this is a
    message without its end.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec HapHeaders.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HapNext HapHtx HapEmit HapBack.
From IVLife Require Import HapReuse HapMany HapSafe HapOrigin HapFwdRec HapFwdObs HapRelay HapRespSrc HapRespObs RespText HapRespOut CloseRules HapClose HapPtr RespCut RespEvents HccExpand HapInterim HapFeed HapFeedOut.
From FvHttp Require HapResp HapReq.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The numbers *)
Record num := Num { n_att : list nat; n_of : nat -> nat }.
Definition n0 : num := Num [] (fun _ => 0).
(** [i]: the number of the request that the client connection reads. *)
Definition note (i : nat) (p p' : pst) (n : num) : num :=
  Num (if length (b_log (p_back p')) =? length (b_log (p_back p)) then n_att n else match p_wait p with Some a => n_att n ++ [n_of n a] | None => n_att n end)
      (if p_got p' =? p_got p then n_of n else match p_fcur p' with Some a => upd (n_of n) a i | None => n_of n end).
Lemma note_same i p p' n : length (b_log (p_back p')) = length (b_log (p_back p)) -> p_got p' = p_got p -> note i p p' n = n.
Proof. intros E F. unfold note. rewrite E, F, !Nat.eqb_refl. destruct n; reflexivity. Qed.

(** ** What a response was read as *)
Definition Read_as (p : pst) (R : list ev) (m : nat) (r : resp) : Prop :=
  exists e q11 g, nth_error R m = Some e /\ ev_fin e = true /\ nth_error (b_log (p_back p)) (ev_no e) = Some g /\ Reads1 q11 (meth_of (snd g)) (at_place (p_in p) (ev_at e)) [] r.
Definition Read_100 (p : pst) (R : list ev) (m : nat) (why : bytes) : Prop :=
  exists e, nth_error R m = Some e /\ ev_fin e = false /\ Reads100 (at_place (p_in p) (ev_at e)) [] why.

Section RUN.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (x : dst K).
Local Abbreviation Slog := (slog K Sg kf cap x).
Local Abbreviation Sstep := (sstep K Sg kf cap).
Inductive nlog : sst K -> lst -> num -> Prop :=
| NL0 : nlog (Sst K (front0 K x) q0) l0 n0
| NLS s l n s' l' : nlog s l n -> Sstep s l s' l' -> nlog s' l' (note (nreq K (s_f K s)) (p_of K s) (p_of K s') n).
Theorem nlog_any s l : Slog s l <-> exists n, nlog s l n.
Proof.
  split; [induction 1 as [|s l s' l' _ (n & IH) S]; [exists n0; constructor|eexists; eapply NLS; eassumption]|]. intros (n & R). induction R; [constructor|eapply SLS; eassumption].
Qed.

(** The requests that the client connection has read, and the one at hand. *)
Definition seen (f : front K) : list (dst K) := map i_end (f_kept K f) ++ [cur K f].
Definition Of (f : front K) (i : nat) (h : htx) : Prop := exists w, nth_error (seen f) i = Some w /\ so_far K w = Some h.
Lemma seen_len f : length (seen f) = S (nreq K f). Proof. unfold seen, nreq. rewrite length_app, length_map. cbn. lia. Qed.
Lemma seen_last f : nth_error (seen f) (nreq K f) = Some (cur K f). Proof. unfold seen, nreq. rewrite <- (length_map i_end). apply nth_new. Qed.
Lemma of_now f h : so_far K (cur K f) = Some h -> Of f (nreq K f) h. Proof. intros E. exists (cur K f). split; [apply seen_last|exact E]. Qed.
Lemma of_now_inv f h : Of f (nreq K f) h -> so_far K (cur K f) = Some h. Proof. intros (w & E & H). rewrite seen_last in E. injection E as <-. exact H. Qed.
Lemma of_move f v y i h : i < nreq K f \/ so_far K (snd y) = so_far K (cur K f) -> Of f i h -> Of (move K f v y) i h.
Proof.
  intros Q (w & E & H). destruct (Nat.lt_ge_cases i (nreq K f)) as [L|L].
  - exists w. split; [|exact H]. unfold seen, nreq in *. cbn [move f_kept]. rewrite nth_error_app1 in E |- * by (rewrite length_map; exact L). exact E.
  - destruct Q as [Q|Q]; [lia|]. assert (i = nreq K f) as -> by (pose proof (nth_lt _ _ _ E) as X; rewrite seen_len in X; lia). rewrite seen_last in E. injection E as <-.
    exists (snd y). split; [exact (seen_last (move K f v y))|]. rewrite Q. exact H.
Qed.
Lemma of_next f m d w' i h : Of f i h -> Of (Fr K (f_from K f) (f_kept K f ++ [Item K (f_tr K f) (cur K f) m d w']) w' [] (LOut, w')) i h.
Proof. intros (w & E & H). exists w. split; [|exact H]. unfold seen in *. cbn [f_kept cur f_at snd]. rewrite map_app. cbn [map i_end]. exact (nth_old _ _ _ _ E). Qed.

(** ** The pointers and the messages

    [nR], [nW]: how many final responses were read, and written. *)
Record Ptr (f : front K) (p : pst) (n : num) (nR nW : nat) : Prop := mkPtr {
  pt_up : StronglySorted lt (n_att n); pt_low : Forall (fun i => i < p_got p) (n_att n); pt_len : length (n_att n) = length (b_log (p_back p));
  pt_got : p_got p = nreq K f \/ p_got p = S (nreq K f);
  pt_new : forall a, p_heap p a <> None -> n_of n a < p_got p;
  pt_one : forall a b, p_heap p a <> None -> p_heap p b <> None -> n_of n a = n_of n b -> a = b;
  pt_front : forall a, p_fcur p = Some a -> p_heap p a <> None /\ p_got p = S (n_of n a) /\ p_fend p = false /\ nW = (if p_fsent p then p_got p else n_of n a);
  pt_off : p_fcur p = None -> p_fend p = false -> nW = p_got p;
  pt_cu : p_bcur p = None <-> b_cur (p_back p) = None;
  pt_back : forall a, p_bcur p = Some a -> p_heap p a <> None /\ nth_error (n_att n) (now_up p) = Some (n_of n a) /\ nR = (if p_res p then S (now_up p) else now_up p);
  pt_idle : p_bcur p = None -> b_ph (p_back p) = CIdle -> nR = length (n_att n);
  pt_wait : forall a, p_wait p = Some a -> exists h ch, p_heap p a = Some (Strm_obj (Some h) ch) /\ Forall (fun i => i < n_of n a) (n_att n) /\ Of f (n_of n a) h;
  pt_msgs : forall k g, nth_error (b_log (p_back p)) k = Some g -> exists i, nth_error (n_att n) k = Some i /\ Of f i (snd g);
  pt_st : forall st, b_cur (p_back p) = Some st -> nth_error (b_log (p_back p)) (now_up p) = Some (s_p st, s_h st) }.

Local Ltac flat := cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out] in *.
Lemma now_last {T : Type} (l : list T) k y : nth_error l (pred (length l)) = Some y -> k = pred (length l) -> S k = length l.
Proof. intros E ->. pose proof (nth_lt _ _ _ E). lia. Qed.
Lemma back_same b v b' : bstep b v b' -> ~ attaches v -> b_log b' = b_log b /\ (forall st, b_cur b' = Some st -> exists st0, b_cur b = Some st0 /\ s_p st0 = s_p st /\ s_h st0 = s_h st) /\
  match v with EDetach r => b_cur b' = None /\ (b_ph b' = CIdle -> rs_done r = true) | _ => (b_cur b' = None <-> b_cur b = None) /\ (b_ph b' = CIdle -> b_ph b = CIdle) end.
Proof.
  intros S N. destruct S as [| |b x0 y _ _ _ _|b|b _|b s E|b s r E|b _|b P _ _]; cbn [b_log b_cur b_ph]; try (exfalso; exact (N I)); (split; [reflexivity|]); (split; [try (intros st Q; eauto; fail)|]).
  - intros st Q. injection Q as <-. eauto.
  - split; [split; [discriminate|congruence]|auto].
  - split; [tauto|auto].
  - split; [tauto|auto].
  - split; [tauto|auto].
  - split; [tauto|]. destruct (b_ph b); discriminate.
  - discriminate.
  - split; [reflexivity|]. destruct (keeps b s r) eqn:Q; [|destruct (b_ph b); discriminate]. intros _. unfold keeps in Q. rewrite !andb_true_iff in Q. tauto.
  - split; [tauto|discriminate].
  - split; [tauto|discriminate].
Qed.
Lemma ptr_other f p p' n nR nW : Ptr f p n nR nW -> pstep true K (noreq K Sg) p p' ->
  Ptr f p' (note (nreq K f) p p' n) (nR + if p_pos p' =? p_pos p then 0 else 1) (nW + if length (p_out p') =? length (p_out p) then 0 else 1).
Proof.
  intros P S. pose proof (none_step K Sg p p' S) as Ge. pose proof P as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14]. destruct S; unfold now_up in *; flat;
    try (rewrite note_same by reflexivity); rewrite ?Nat.eqb_refl, ?Nat.add_0_r; try (split; unfold now_up; flat; auto; fail).
  - exfalso. lia.
  - (* the server connection *) inversion H0 as [b0 p0 h0 A1 A2 A3 X1 X2 X3| | | | | | | |]; subst. unfold note. flat. cbn [b_log]. rewrite Nat.eqb_refl.
    replace (length (b_log bk ++ [(p, h)]) =? length (b_log bk)) with false by (symmetry; apply Nat.eqb_neq; rewrite length_app; cbn; lia).
    destruct (P12 a eq_refl) as (h1 & ch1 & E1 & Lo & O1). rewrite H in E1. injection E1 as <- <-. assert (Al : hp a <> None) by congruence.
    split; unfold now_up; flat; cbn [n_att n_of b_log b_cur b_ph]; auto; try discriminate.
    + apply RespEvents.sorted_snoc; assumption.
    + apply Forall_app. split; [exact P2|]. constructor; [exact (P5 a Al)|constructor].
    + rewrite !length_app, P3. reflexivity.
    + split; discriminate.
    + intros b Eb. injection Eb as <-. split; [exact Al|]. rewrite length_app. cbn [length]. rewrite Nat.add_1_r. cbn [pred]. split; [rewrite <- P3; apply nth_new|]. rewrite <- P3. apply P11; [apply P9; exact A2|exact A1].
    + intros k g0 E. apply nth_snoc in E as [E|(-> & ->)]; [destruct (P13 k g0 E) as (j0 & Ei & Oi); exists j0; split; [exact (nth_old _ _ _ _ Ei)|exact Oi]|]. exists (n_of n a). split; [rewrite <- P3; apply nth_new|exact O1].
    + intros st E. injection E as <-. cbn [s_p s_h]. rewrite length_app. cbn [length]. rewrite Nat.add_1_r. apply nth_new.
  - split; unfold now_up; flat; auto; discriminate.
  - (* the server connection's own steps *) destruct (back_same _ _ _ H H0) as (Lg & St & Q). rewrite note_same by (flat; rewrite ?Lg; reflexivity). split; unfold now_up; flat; rewrite ?Lg; auto.
    + destruct v; try (rewrite P9; symmetry; exact (proj1 Q)). destruct Q as (-> & _). tauto.
    + destruct v; try exact P10. discriminate.
    + destruct v; try (intros En Ph; exact (P11 En (proj2 Q Ph))). intros _ Ph. destruct Q as (_ & Q). destruct H1 as (H1 & _). specialize (H1 (Q Ph)). subst rs. destruct bc as [a|]; [|exfalso; inversion H; subst; pose proof (proj1 P9 eq_refl); congruence].
      destruct (P10 a eq_refl) as (_ & E & ->). apply nth_lt in E. lia.
    + intros st Es. destruct (St st Es) as (st0 & E0 & <- & <-). exact (P14 st0 E0).
  - (* a final response is read *) destruct (P10 a eq_refl) as (Al & At & Nr). assert (Lt : 0 < length t) by (destruct t; [congruence|cbn; lia]). replace (pos + length t =? pos) with false by (symmetry; apply Nat.eqb_neq; lia).
    assert (Hp : forall b, upd hp a (Some (Strm_obj (so_req o) (Some (r, why)))) b <> None <-> hp b <> None) by (intros b; destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at; split; congruence|rewrite upd_off by exact Q; tauto]).
    split; unfold now_up; flat; auto.
    + intros b Hb. apply P5, Hp, Hb.
    + intros b c Hb Hc. apply P6; apply Hp; assumption.
    + intros b Eb. rewrite Hp. exact (P7 b Eb).
    + intros b Eb. injection Eb as <-. split; [apply Hp; exact Al|]. split; [exact At|lia].
    + discriminate.
    + intros b Eb. destruct (P12 b Eb) as (h & ch & E1 & E2). destruct (Nat.eq_dec b a) as [->|Q]; [|rewrite upd_off by exact Q; eauto]. rewrite upd_at. rewrite H in E1. injection E1 as ->. cbn [so_req]. eauto.
  - (* and written *) destruct (P7 a eq_refl) as (Al & Go & Fe & Nw). assert (Lt : (length (z ++ hap_text kp why r) =? length z) = false). { apply Nat.eqb_neq. rewrite length_app. pose proof (text_some kp why r). destruct (hap_text kp why r); [congruence|cbn; lia]. } rewrite Lt.
    assert (Hp : forall b, upd hp a (Some (Strm_obj rq None)) b <> None <-> hp b <> None) by (intros b; destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at; split; congruence|rewrite upd_off by exact Q; tauto]).
    split; unfold now_up; flat; auto.
    + intros b Hb. apply P5, Hp, Hb.
    + intros b c Hb Hc. apply P6; apply Hp; assumption.
    + intros b Eb. injection Eb as <-. split; [apply Hp; exact Al|]. split; [exact Go|]. split; [exact Fe|lia].
    + discriminate.
    + intros b Eb. rewrite Hp. exact (P10 b Eb).
    + intros b Eb. destruct (P12 b Eb) as (h & ch & E1 & E2). destruct (Nat.eq_dec b a) as [->|Q]; [|rewrite upd_off by exact Q; eauto]. rewrite upd_at. rewrite H in E1. injection E1 as -> _. eauto.
  - destruct (P7 a eq_refl) as (Al & Go & Fe & Nw). assert (Lt : (length (z ++ t) =? length z) = false) by (apply Nat.eqb_neq; rewrite length_app; destruct t; [congruence|cbn; lia]). rewrite Lt. split; unfold now_up; flat; auto.
    + intros b Eb. injection Eb as <-. split; [exact Al|]. split; [exact Go|]. split; [exact Fe|lia].
    + discriminate.
  - destruct (P7 a eq_refl) as (Al & Go & Fe & Nw). split; unfold now_up; flat; auto. discriminate.
  - split; unfold now_up; flat; auto; discriminate.
  - (* a stream is freed *) destruct (H eq_refl) as (N1 & N2 & N3).
    assert (Hp : forall b, upd hp a None b <> None -> hp b <> None /\ b <> a) by (intros b; destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at; congruence|rewrite upd_off by exact Q; auto]).
    split; unfold now_up; flat; auto.
    + intros b Hb. apply P5, Hp, Hb.
    + intros b c Hb Hc. apply P6; apply Hp; assumption.
    + intros b Eb. rewrite upd_off by congruence. exact (P7 b Eb).
    + intros b Eb. rewrite upd_off by congruence. exact (P10 b Eb).
    + intros b Eb. rewrite upd_off by congruence. exact (P12 b Eb).
Qed.

(** The client connection's own steps. *)
Lemma ptr_ext f f' p n nR nW : Ptr f p n nR nW -> (p_got p = nreq K f' \/ p_got p = S (nreq K f')) -> (forall i h, i < p_got p -> Of f i h -> Of f' i h) -> Ptr f' p n nR nW.
Proof.
  intros [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14] G E. split; auto.
  - intros a Ea. destruct (P12 a Ea) as (h & ch & Eh & Lo & O). exists h, ch. split; [exact Eh|]. split; [exact Lo|]. apply E; [apply P5; congruence|exact O].
  - intros k g Eg. destruct (P13 k g Eg) as (i & Ei & O). exists i. split; [exact Ei|]. apply E; [|exact O]. rewrite Forall_forall in P2. exact (P2 i (nth_error_In _ _ Ei)).
Qed.
Lemma ptr_read f p n nR nW a kp : Ptr f p n nR nW -> p_got p = nreq K f -> p_wait p = None -> p_fcur p = None -> p_fend p = false -> p_heap p a = None ->
  let p' := with_stream p a (so_far K (cur K f)) kp in Ptr f p' (note (nreq K f) p p' n) nR nW.
Proof.
  intros [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14] G W Fc Fe Ha p'. set (n' := note (nreq K f) p p' n).
  assert (En : n_att n' = n_att n) by (unfold n', note; cbn; rewrite Nat.eqb_refl; reflexivity).
  assert (Eo : n_of n' = upd (n_of n) a (nreq K f)) by (unfold n', note; cbn; replace (match p_got p with 0 => false | S m' => p_got p =? m' end) with false; [reflexivity|]; symmetry; destruct (p_got p) as [|g0]; [reflexivity|]; apply Nat.eqb_neq; lia).
  assert (Low : forall i, In i (n_att n) -> i < nreq K f) by (intros i I; rewrite <- G; exact (proj1 (Forall_forall _ _) P2 i I)).
  assert (Off : forall b, p_heap p b <> None -> n_of n' b = n_of n b) by (intros b Hb; rewrite Eo, upd_off by congruence; reflexivity).
  assert (Hp : forall b, p_heap p' b <> None -> b = a \/ b <> a /\ p_heap p b <> None) by (intros b; unfold p'; cbn; destruct (Nat.eq_dec b a) as [->|Q]; [auto|rewrite upd_off by exact Q; auto]).
  split; unfold now_up in *; rewrite ?En; unfold p', with_stream; flat; auto.
  - eapply Forall_impl; [|exact P2]. cbn. lia.
  - intros b Hb. destruct (Hp b Hb) as [->|(_ & H)]; [rewrite Eo, upd_at; lia|rewrite (Off b H); specialize (P5 b H); lia].
  - intros b c Hb Hc. destruct (Hp b Hb) as [->|(Nb & H)], (Hp c Hc) as [->|(Nc & H')]; auto; rewrite ?(Off _ H), ?(Off _ H'); rewrite ?Eo, ?upd_at; try (specialize (P5 _ H)); try (specialize (P5 _ H')); try lia. apply P6; assumption.
  - intros b Eb. injection Eb as <-. rewrite upd_at, Eo, upd_at. split; [discriminate|]. split; [lia|]. split; [reflexivity|]. rewrite (P8 Fc Fe). exact G.
  - discriminate.
  - intros b Eb. destruct (P10 b Eb) as (Al & At & Nr). rewrite (Off b Al). split; [|auto]. destruct (Nat.eq_dec b a) as [->|Q]; [congruence|rewrite upd_off by exact Q; exact Al].
  - intros b Eb. destruct (so_far K (cur K f)) as [h|] eqn:Eh; [|discriminate Eb]. injection Eb as <-. rewrite Eo, !upd_at. exists h, None. split; [reflexivity|]. split; [apply Forall_forall; exact Low|exact (of_now f h Eh)].
Qed.
Lemma ptr_wait f p n nR nW v y h h' a ch : Ptr f p n nR nW -> p_got p = S (nreq K f) -> so_far K (snd y) = Some h' -> p_wait p = Some a -> p_fcur p = Some a -> p_heap p a = Some (Strm_obj (Some h) ch) ->
  Ptr (move K f v y) (with_heap p (upd (p_heap p) a (Some (Strm_obj (Some h') ch))) (p_back p)) n nR nW.
Proof.
  intros P G Eh W Fc Ha. pose proof P as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14]. destruct (P7 a Fc) as (_ & Na & _).
  assert (Hp : forall b, upd (p_heap p) a (Some (Strm_obj (Some h') ch)) b <> None <-> p_heap p b <> None) by (intros b; destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at; split; congruence|rewrite upd_off by exact Q; tauto]).
  destruct (P12 a W) as (_ & _ & _ & Lo & _). assert (Na' : n_of n a = nreq K f) by lia. rewrite Na' in Lo.
  split; unfold now_up in *; unfold with_heap; flat; auto.
  - intros b Hb. apply P5, Hp, Hb.
  - intros b c Hb Hc. apply P6; apply Hp; assumption.
  - intros b Eb. rewrite Hp. exact (P7 b Eb).
  - intros b Eb. rewrite Hp. exact (P10 b Eb).
  - intros b Eb. rewrite W in Eb. injection Eb as <-. rewrite upd_at, Na'. exists h', ch. split; [reflexivity|]. split; [exact Lo|]. exact (of_now (move K f v y) h' Eh).
  - intros k g Eg. destruct (P13 k g Eg) as (j0 & Ei & O). exists j0. split; [exact Ei|]. apply of_move; [|exact O]. left. exact (proj1 (Forall_forall _ _) Lo j0 (nth_error_In _ _ Ei)).
Qed.
Lemma last_split {T : Type} (l : list T) y : nth_error l (pred (length l)) = Some y -> exists l0, l = l0 ++ [y].
Proof. destruct l as [|z l] using rev_ind; [discriminate|]. rewrite length_app. cbn [length]. rewrite Nat.add_1_r. cbn [pred]. rewrite nth_new. intros E. injection E as ->. eauto. Qed.
Lemma last_len (h' : htx) l : length (last_msg h' l) = length l.
Proof. destruct l as [|(p, h) l] using rev_ind; [reflexivity|]. rewrite last_put, !length_app. reflexivity. Qed.
(** The message that is written on: its method, its place and its number stay. *)
Lemma ptr_more f p n nR nW v y h h' z a : Ptr f p n nR nW -> p_got p = S (nreq K f) -> so_far K (cur K f) = Some h -> so_far K (snd y) = Some h' -> meth_of h' = meth_of h ->
  p_bcur p = Some a -> p_fcur p = Some a ->
  Ptr (move K f v y) (with_heap p (p_heap p) (more_back h' z (p_back p))) n nR nW /\
  forall k g, nth_error (b_log (p_back p)) k = Some g -> exists g', nth_error (last_msg h' (b_log (p_back p))) k = Some g' /\ meth_of (snd g') = meth_of (snd g).
Proof.
  intros P G Eh Eh' Me Bc Fc. pose proof P as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14]. destruct (P7 a Fc) as (_ & Na & _). destruct (P10 a Bc) as (Al & At & Nr). unfold now_up in *.
  assert (Na' : n_of n a = nreq K f) by lia. rewrite Na' in At. rewrite <- P3 in At. destruct (last_split _ _ At) as (t0 & Et).
  assert (L0 : exists l0 q h0, b_log (p_back p) = l0 ++ [(q, h0)]) by (destruct (b_log (p_back p)) as [|(q, h0) l0] using rev_ind; [exfalso; rewrite Et, length_app in P3; cbn in P3; lia|eauto]).
  destruct L0 as (l0 & q & h0 & El). assert (Ll : length t0 = length l0) by (rewrite Et, El, !length_app in P3; cbn in P3; lia).
  assert (h0 = h) as ->.
  { destruct (P13 (length l0) (q, h0) ltac:(rewrite El; apply nth_new)) as (j0 & Ei & O). rewrite Et, <- Ll, nth_new in Ei. injection Ei as <-. pose proof (of_now_inv f h0 O). congruence. }
  assert (So : Forall (fun i => i < nreq K f) t0). { rewrite Et in P1. exact (proj2 (sorted_last _ _ P1)). }
  assert (Mg : forall k g, nth_error (last_msg h' (b_log (p_back p))) k = Some g -> (k < length l0 /\ nth_error (b_log (p_back p)) k = Some g) \/ (k = length l0 /\ g = (q, h'))).
  { intros k g E. rewrite El, last_put in E. rewrite El. destruct (nth_snoc _ _ _ _ E) as [E'|(-> & ->)]; [left; split; [exact (nth_lt _ _ _ E')|exact (nth_old _ _ _ _ E')]|right; auto]. }
  split.
  - split; unfold now_up; unfold with_heap; flat; cbn [more_back b_log b_cur b_ph]; rewrite ?last_len; auto.
    + rewrite P9. destruct (b_cur (p_back p)); cbn [option_map]; split; intros Q; first [discriminate Q|reflexivity].
    + intros b Eb. destruct (P12 b Eb) as (h1 & ch & E1 & Lo & O). exfalso. rewrite Forall_forall in Lo. pose proof (Lo (nreq K f) ltac:(rewrite Et; apply in_or_app; right; left; reflexivity)). pose proof (P5 b ltac:(congruence)). lia.
    + intros k g E. destruct (Mg k g E) as [(Lk & E')|(-> & ->)].
      * destruct (P13 k g E') as (j0 & Ei & O). exists j0. split; [exact Ei|]. apply of_move; [|exact O]. left. rewrite Et, nth_error_app1 in Ei by lia. exact (proj1 (Forall_forall _ _) So j0 (nth_error_In _ _ Ei)).
      * exists (nreq K f). split; [rewrite Et, <- Ll; apply nth_new|]. exact (of_now (move K f v y) h' Eh').
    + intros st0 E0. destruct (b_cur (p_back p)) as [st|] eqn:Cu; [|discriminate E0]. injection E0 as <-. cbn [more s_p s_h]. specialize (P14 st eq_refl). rewrite El in P14 |- *. rewrite length_app in P14 |- *. cbn [length] in *. rewrite Nat.add_1_r in *. cbn [pred] in *. rewrite nth_new in P14. injection P14 as <- _. rewrite last_put. apply nth_new.
  - intros k g E. rewrite El, last_put. rewrite El in E. destruct (nth_snoc _ _ _ _ E) as [E'|(-> & ->)]; [exists g; split; [exact (nth_old _ _ _ _ E')|reflexivity]|]. exists (q, h'). split; [apply nth_new|exact Me].
Qed.

(** ** The octets *)
Definition Src (p : pst) (R : list ev) (m : nat) (e : ev) : Prop := if ev_fin e then exists r, Read_as p R m r else exists why, Read_100 p R m why.
Definition Put (p : pst) (R : list ev) (x : wev) : Prop :=
  if ev_fin (fst x) then forall m, snd x = Some m -> exists r kp why, Read_as p R m r /\ Out_ok r /\ at_place (p_out p) (ev_at (fst x)) = hap_text kp why r
  else exists m why, snd x = Some m /\ Read_100 p R m why /\ at_place (p_out p) (ev_at (fst x)) = text100 why.
Definition Chan (p : pst) (R : list ev) (o : strm_obj) (lf : option nat) : Prop :=
  match so_ch o, lf with None, None => True | Some (r, _), Some m => Read_as p R m r | _, _ => False end.
Record Txs (p : pst) (ic : nat -> list bytes) (l : lst) : Prop := mkTxs {
  ts_runR : HapRelay.Run 0 (map ev_at (l_R l)) (p_pos p); ts_pos : p_pos p <= length (p_in p); ts_runW : HapRelay.Run 0 (map ev_at (evs (l_W l))) (length (p_out p));
  ts_dead : forall a, p_heap p a = None -> ic a = [] /\ l_lab l a = [] /\ l_fin l a = None;
  ts_lab : forall a, Forall2 (Read_100 p (l_R l)) (l_lab l a) (ic a);
  ts_ch : forall a o, p_heap p a = Some o -> Chan p (l_R l) o (l_fin l a);
  ts_src : forall m e, nth_error (l_R l) m = Some e -> Src p (l_R l) m e;
  ts_put : forall q y, nth_error (l_W l) q = Some y -> Put p (l_R l) y }.
(** The messages keep their places and their methods. *)
Definition Kept_log (p p' : pst) : Prop := forall k g, nth_error (b_log (p_back p)) k = Some g -> exists g', nth_error (b_log (p_back p')) k = Some g' /\ meth_of (snd g') = meth_of (snd g).
Lemma kept_refl p p' : p_back p' = p_back p -> Kept_log p p'. Proof. intros E k g H. rewrite E. eauto. Qed.
Section MORE.
Variables (p p' : pst) (R Rx : list ev) (z : bytes).
Hypotheses (Rr : HapRelay.Run 0 (map ev_at R) (p_pos p)) (Lp : p_pos p <= length (p_in p)) (Ei : p_in p' = p_in p ++ z) (Lg : Kept_log p p').
Lemma place_kept m e : nth_error R m = Some e -> at_place (p_in p') (ev_at e) = at_place (p_in p) (ev_at e).
Proof. intros E. rewrite Ei. apply place_app. pose proof (run_le _ _ _ Rr (ev_at e) (in_map ev_at _ _ (nth_error_In _ _ E))). lia. Qed.
Lemma as_more m r : Read_as p R m r -> Read_as p' (R ++ Rx) m r.
Proof. intros (e & q11 & g & E & F & Eg & Rd). destruct (Lg _ _ Eg) as (g' & Eg' & Me). exists e, q11, g'. split; [exact (nth_old _ _ _ _ E)|]. split; [exact F|]. split; [exact Eg'|]. rewrite Me, (place_kept _ _ E). exact Rd. Qed.
Lemma i_more m why : Read_100 p R m why -> Read_100 p' (R ++ Rx) m why.
Proof. intros (e & E & F & Rd). exists e. split; [exact (nth_old _ _ _ _ E)|]. split; [exact F|]. rewrite (place_kept _ _ E). exact Rd. Qed.
Lemma src_more m e : Src p R m e -> Src p' (R ++ Rx) m e.
Proof. unfold Src. destruct (ev_fin e); intros (r & X); exists r; [apply as_more|apply i_more]; exact X. Qed.
Lemma chan_more_ o lf : Chan p R o lf -> Chan p' (R ++ Rx) o lf.
Proof. unfold Chan. destruct (so_ch o) as [(r & why)|], lf; auto. apply as_more. Qed.
End MORE.
Lemma txs_step p ic l p' ic' l' z t Rx Wx : Txs p ic l -> p_in p' = p_in p ++ z -> p_out p' = p_out p ++ t -> l_R l' = l_R l ++ Rx -> l_W l' = l_W l ++ Wx -> p_pos p' <= length (p_in p') -> Kept_log p p' ->
  (Rx = [] /\ p_pos p' = p_pos p \/ exists r, Rx = [r] /\ ev_at r = (p_pos p, p_pos p') /\ p_pos p < p_pos p' /\ Src p' (l_R l') (length (l_R l)) r) ->
  (Wx = [] /\ t = [] \/ exists y, Wx = [y] /\ ev_at (fst y) = (length (p_out p), length (p_out p')) /\ t <> [] /\ Put p' (l_R l') y) ->
  (forall a, p_heap p' a = None -> ic' a = [] /\ l_lab l' a = [] /\ l_fin l' a = None) ->
  (forall a, (l_lab l' a = l_lab l a /\ ic' a = ic a) \/ (l_lab l' a = [] /\ ic' a = []) \/ (l_lab l' a = tl (l_lab l a) /\ ic' a = tl (ic a)) \/
     (exists why, l_lab l' a = l_lab l a ++ [length (l_R l)] /\ ic' a = ic a ++ [why] /\ Read_100 p' (l_R l') (length (l_R l)) why)) ->
  (forall a o, p_heap p' a = Some o -> Chan p' (l_R l') o (l_fin l' a)) -> Txs p' ic' l'.
Proof.
  intros [T1 T2 T3 T4 T5 T6 T7 T8] Ei Eo ER EW Lp Lg HR HW Dd Lb Ch. split; auto.
  - rewrite ER, map_app. destruct HR as [(-> & ->)|(r & -> & Er & Lr0 & _)]; [cbn; rewrite app_nil_r; exact T1|]. cbn [map]. rewrite Er. apply (run_more _ (p_pos p, p_pos p') _ _ T1); [exact Lr0|reflexivity].
  - rewrite EW, evs_app, map_app. destruct HW as [(-> & ->)|(y & -> & Er & Lr1 & _)]; [cbn; rewrite app_nil_r; rewrite Eo, app_nil_r; exact T3|]. change (map ev_at (evs [y])) with [ev_at (fst y)]. rewrite Er. apply (run_more _ (length (p_out p), length (p_out p')) _ _ T3); [|reflexivity]. cbn. rewrite Eo, length_app. destruct t; [congruence|cbn; lia].
  - intros a. assert (Old : Forall2 (Read_100 p' (l_R l')) (l_lab l a) (ic a)) by (eapply Forall2_impl; [|exact (T5 a)]; intros m why X; rewrite ER; exact (i_more p p' _ Rx z T1 T2 Ei m why X)).
    destruct (Lb a) as [(-> & ->)|[(-> & ->)|[(-> & ->)|(why & -> & -> & Rd)]]]; [exact Old|constructor|destruct Old; [constructor|assumption]|]. apply Forall2_app; [exact Old|]. constructor; [exact Rd|constructor].
  - intros m e E. rewrite ER in E. destruct HR as [(-> & _)|(r & -> & _ & _ & Sr)]; [rewrite app_nil_r in E; rewrite ER; exact (src_more p p' _ [] z T1 T2 Ei Lg m e (T7 m e E))|].
    destruct (nth_snoc _ _ _ _ E) as [E'|(-> & ->)]; [rewrite ER; exact (src_more p p' _ [r] z T1 T2 Ei Lg m e (T7 m e E'))|exact Sr].
  - assert (Old : forall q y, nth_error (l_W l) q = Some y -> Put p' (l_R l') y).
    { intros q y E. pose proof (T8 q y E) as X. unfold Put in *. assert (Pl : at_place (p_out p') (ev_at (fst y)) = at_place (p_out p) (ev_at (fst y))).
      { rewrite Eo. apply place_app. pose proof (run_le _ _ _ T3 (ev_at (fst y)) (in_map ev_at _ _ (in_map fst _ _ (nth_error_In _ _ E)))). lia. }
      rewrite Pl, ER. destruct (ev_fin (fst y)).
      - intros m Em. destruct (X m Em) as (r & kp & why & A & B). exists r, kp, why. split; [exact (as_more p p' _ Rx z T1 T2 Ei Lg m r A)|exact B].
      - destruct X as (m & why & Em & A & B). exists m, why. split; [exact Em|]. split; [exact (i_more p p' _ Rx z T1 T2 Ei m why A)|exact B]. }
    intros q y E. rewrite EW in E. destruct HW as [(-> & _)|(y0 & -> & _ & _ & Py)]; [rewrite app_nil_r in E; exact (Old q y E)|]. destruct (nth_snoc _ _ _ _ E) as [E'|(_ & ->)]; [exact (Old q y E')|exact Py].
Qed.

Definition Own (s : sst K) (l : lst) (n : num) : Prop := let p := p_of K s in
  Ptr (s_f K s) p n (length (finals (l_R l))) (length (finals (evs (l_W l)))) /\ Core (l_R l) (l_W l) (n_att n) (fun a => p_heap p a <> None) (n_of n) (pend l) /\ Txs p (q_ic (s_q K s)) l.
Lemma same_core l l' n (hp hp' : nat -> option strm_obj) : Core (l_R l) (l_W l) (n_att n) (fun a => hp a <> None) (n_of n) (pend l) -> l_R l' = l_R l -> l_W l' = l_W l -> (forall a, hp' a <> None -> hp a <> None /\ pend l' a = pend l a) ->
  Core (l_R l') (l_W l') (n_att n) (fun a => hp' a <> None) (n_of n) (pend l').
Proof.
  intros C -> -> H. apply (core_quiet _ _ _ _ _ _ C); [exact (co_nd _ _ _ _ _ _ C)|exists []; symmetry; apply app_nil_r|]. intros a A. destruct (H a A). auto.
Qed.
(** Nothing final waits for a stream whose response was not read. *)
Lemma fin_none f p n l ic a : Ptr f p n (length (finals (l_R l))) (length (finals (evs (l_W l)))) -> Core (l_R l) (l_W l) (n_att n) (fun a => p_heap p a <> None) (n_of n) (pend l) -> Txs p ic l ->
  p_bcur p = Some a -> p_res p = false -> l_fin l a = None.
Proof.
  intros P C T B R. destruct (pt_back _ _ _ _ _ P a B) as (A & At & Rd). rewrite R in Rd. destruct (l_fin l a) as [m|] eqn:Fm; [exfalso|reflexivity].
  destruct (p_heap p a) as [o|] eqn:Ha; [|congruence]. pose proof (ts_ch _ _ _ T a o Ha) as Ch. unfold Chan in Ch. rewrite Fm in Ch. destruct (so_ch o) as [(r0 & w0)|]; [|destruct Ch]. destruct Ch as (r & _ & _ & Er & Fr & _).
  destruct (pend_no _ _ _ _ _ _ C a m ltac:(cbn; congruence)) as (k & Ek & I); [unfold pend; rewrite Fm; apply in_or_app; right; left; reflexivity|]. apply idx_in in I as (r' & Er' & <-). rewrite Er in Er'. injection Er' as <-.
  pose proof (proj2 (counted_below _ (co_R _ _ _ _ _ _ C) m r Er) Fr) as L. rewrite Rd in L.
  assert (ev_no r = now_up p); [|lia]. apply (proj1 (NoDup_nth_error _) (co_nd _ _ _ _ _ _ C)); [exact (nth_lt _ _ _ Ek)|congruence].
Qed.
Lemma gave_text p p' a o r why : pstep true K (noreq K Sg) p p' -> p_fcur p = Some a -> p_fsent p = false -> p_fsent p' = true -> p_heap p a = Some o -> so_ch o = Some (r, why) -> exists kp, Out_ok r /\ p_out p' = p_out p ++ hap_text kp why r.
Proof.
  intros S Fa Fs Fs' Ho Hc. destruct S; flat; try congruence.
  - injection Fa as <-. rewrite H in Ho. injection Ho as <-. cbn [so_ch] in Hc. injection Hc as <- <-. eauto.
  - injection Fa as <-. rewrite H in Ho. injection Ho as <-. discriminate Hc.
Qed.
Lemma log_kept p p' : pstep true K (noreq K Sg) p p' -> Kept_log p p'.
Proof. intros S k g E. destruct (back_grows K _ _ _ S) as (l0 & ->). exists g. split; [exact (nth_old _ _ _ _ E)|reflexivity]. Qed.
Lemma att_grows i p p' n : exists y, n_att (note i p p' n) = n_att n ++ y.
Proof. unfold note. cbn [n_att]. destruct (_ =? _); [exists []; symmetry; apply app_nil_r|]. destruct (p_wait p); [eauto|exists []; symmetry; apply app_nil_r]. Qed.
Lemma own_other f p p' ic l n : Own (Sst K f (Q p ic)) l n -> pstep true K (noreq K Sg) p p' -> (p_fsent p = false -> p_fsent p' = true -> forall a, p_fcur p = Some a -> ic a = []) ->
  Own (Sst K f (Q p' (live p' ic))) (base_l p p' l) (note (nreq K f) p p' n).
Proof.
  intros (P & C & T) S Sil. unfold Own, p_of in *. cbn [s_f s_q q_p q_ic] in *. pose proof (ptr_other f p p' n _ _ P S) as P'. pose proof (none_step K Sg p p' S) as Ge.
  assert (Fin : length (finals (l_R (base_l p p' l))) = length (finals (l_R l)) + (if p_pos p' =? p_pos p then 0 else 1)) by (cbn [base_l l_R]; rewrite finals_app, length_app; destruct (p_pos p' =? p_pos p); reflexivity).
  assert (Fiw : length (finals (evs (l_W (base_l p p' l)))) = length (finals (evs (l_W l))) + (if length (p_out p') =? length (p_out p) then 0 else 1)) by (cbn [base_l l_W]; rewrite evs_app, finals_app, length_app; destruct (length (p_out p') =? length (p_out p)); reflexivity).
  rewrite <- Fin, <- Fiw in P'. split; [exact P'|]. pose proof T as [T1 T2 T3 T4 T5 T6 T7 T8].
  assert (No : n_of (note (nreq K f) p p' n) = n_of n) by (unfold note; rewrite Ge, Nat.eqb_refl; reflexivity). pose proof (att_grows (nreq K f) p p' n) as Ag.
  pose proof (log_kept p p' S) as Lg.
  destruct (kind K _ p p' S) as [Kp Ko (z & Ki) Kh|a o o' t Ba Rs Ho Ho' Oth Hc Kp Nt Ki Ko Kb (st & q11 & rst & v0 & Kc & Ks & Kr)|a o o' t Fa Fs Fs' Ho Ho' Oth Hc Ko Nt Kp Ki Kb].
  - (* no octets *)
    assert (ER : l_R (base_l p p' l) = l_R l ++ []) by (cbn; rewrite Kp, Nat.eqb_refl; reflexivity). assert (EW : l_W (base_l p p' l) = l_W l ++ []) by (cbn; rewrite Ko, Nat.eqb_refl; reflexivity).
    assert (Kh' : forall a o', p_heap p' a = Some o' -> exists o, p_heap p a = Some o /\ (so_ch o' = None <-> so_ch o = None)) by (intros a o' E; destruct (Kh a o' E) as [H|(_ & _ & _ & H & _)]; [exact H|lia]).
    assert (Fe : forall a o', p_heap p' a = Some o' -> l_fin (base_l p p' l) a = l_fin l a).
    { intros a o' Ea. destruct (Kh' a o' Ea) as (o & Eo & Q). cbn. rewrite Ea, Kp, Nat.eqb_refl. destruct (so_ch o') eqn:Eo'; [reflexivity|]. pose proof (T6 a o Eo) as X. unfold Chan in X. rewrite (proj1 Q eq_refl) in X. destruct (l_fin l a); [destruct X|reflexivity]. }
    split.
    + rewrite ER, EW, !app_nil_r, No. apply (core_quiet _ _ _ _ _ _ C); [apply sorted_nodup; exact (pt_up _ _ _ _ _ P')|exact Ag|]. intros a A. destruct (p_heap p' a) as [o'|] eqn:Ea; [|congruence]. destruct (Kh' a o' Ea) as (o & Eo & _).
      left. split; [congruence|]. split; [reflexivity|]. unfold pend. rewrite (Fe a o' Ea). cbn. rewrite live_l by congruence. reflexivity.
    + eapply (txs_step p ic l p' _ _ z [] [] [] T); auto.
      * rewrite Ko, app_nil_r. reflexivity.
      * rewrite Kp, Ki, length_app. lia.
      * intros a E. cbn. rewrite !dead_l, E by exact E. auto.
      * intros a. cbn. unfold live. destruct (p_heap p' a); auto.
      * intros a o' Ea. rewrite (Fe a o' Ea), ER. destruct (Kh' a o' Ea) as (o & Eo & Q). pose proof (chan_more_ p p' _ [] z T1 T2 Ki Lg o _ (T6 a o Eo)) as X. unfold Chan in *.
        destruct S; flat; rewrite ?Eo in Ea; try (injection Ea as <-; exact X); try congruence.
        all: destruct (Nat.eq_dec a a0) as [->|Qa]; rewrite ?upd_at, ?upd_off in Ea by assumption; try discriminate Ea; try (rewrite Eo in Ea; injection Ea as <-; exact X).
        all: exfalso; first [congruence|match goal with t : bytes, H : ?t0 <> [] |- _ => destruct t0; [congruence|cbn in Kp; lia] end|apply (f_equal (@length _)) in Ko; rewrite ?length_app in Ko;
          match goal with H : context [hap_text ?k ?w ?v] |- _ => pose proof (text_some k w v); destruct (hap_text k w v); [congruence|cbn in Ko; lia] end].
  - (* a final response is read *)
    assert (Lt : 0 < length t) by (destruct t; [congruence|cbn; lia]). assert (Ne : (p_pos p' =? p_pos p) = false) by (apply Nat.eqb_neq; lia).
    set (r := Ev (now_up p) true (p_pos p, p_pos p')). assert (ER : l_R (base_l p p' l) = l_R l ++ [r]) by (cbn; rewrite Ne; reflexivity). assert (EW : l_W (base_l p p' l) = l_W l ++ []) by (cbn; rewrite Ko, Nat.eqb_refl; reflexivity).
    assert (Pt : at_place (p_in p') (ev_at r) = t). { unfold at_place. cbn [fst snd ev_at r]. rewrite Ki, Ks, Kp. replace (p_pos p + length t - p_pos p) with (length t) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. apply app_nil_r. }
    destruct (pt_back _ _ _ _ _ P a Ba) as (A & At & Rd). rewrite Rs in Rd. pose proof (fin_none f p n l ic a P C T Ba Rs) as Fo.
    assert (Al : forall b, p_heap p' b <> None <-> p_heap p b <> None). { intros b. destruct (Nat.eq_dec b a) as [->|Q]; [split; congruence|rewrite (Oth b Q); tauto]. }
    assert (Pb : forall b, p_heap p b <> None -> pend (base_l p p' l) b = if b =? a then pend l a ++ [length (l_R l)] else pend l b).
    { intros b Hb. unfold pend. cbn. rewrite live_l by (apply Al; exact Hb). rewrite Ne, Ba. destruct (Nat.eqb_spec b a) as [->|Q].
      - rewrite Ho'. destruct (so_ch o'); [|congruence]. rewrite Nat.eqb_refl, Fo. cbn. rewrite app_nil_r. reflexivity.
      - rewrite (Oth b Q). destruct (p_heap p b) as [ob|] eqn:Eb; [|congruence]. destruct (Nat.eqb_spec a b) as [Q'|_]; [congruence|]. pose proof (T6 b ob Eb) as X. unfold Chan in X. destruct (so_ch ob) as [(? & ?)|] eqn:Ec; [reflexivity|]. destruct (l_fin l b); [destruct X|reflexivity]. }
    assert (Ra : Read_as p' (l_R l ++ [r]) (length (l_R l)) v0).
    { exists r, q11, (s_p st, s_h st). split; [apply nth_new|]. split; [reflexivity|]. split; [cbn [ev_no r]; rewrite Kb; exact (pt_st _ _ _ _ _ P st Kc)|]. rewrite Pt. exact Kr. }
    split.
    + rewrite ER, EW, app_nil_r, No. set (pd := fun b => if b =? a then pend l a ++ [length (l_R l)] else pend l b).
      assert (C' : Core (l_R l ++ [r]) (l_W l) (n_att n) (fun b => p_heap p b <> None) (n_of n) pd).
      { apply (core_push _ _ _ _ _ _ C a r); [exact A|intros b Hb Q; exact (pt_one _ _ _ _ _ P b a Hb A Q)|exact At|cbn; symmetry; exact Rd|unfold pd; rewrite Nat.eqb_refl; reflexivity|intros b Q; unfold pd; apply Nat.eqb_neq in Q; rewrite Q; reflexivity]. }
      apply (core_quiet _ _ _ _ _ _ C'); [apply sorted_nodup; exact (pt_up _ _ _ _ _ P')|exact Ag|]. intros b Hb. apply Al in Hb. left. split; [exact Hb|]. split; [reflexivity|]. exact (Pb b Hb).
    + eapply (txs_step p ic l p' _ _ [] [] [r] [] T); auto.
      * rewrite Ki, app_nil_r. reflexivity.
      * rewrite Ko, app_nil_r. reflexivity.
      * rewrite Ki, Kp. apply (f_equal (@length _)) in Ks. rewrite length_skipn, length_app in Ks. lia.
      * right. exists r. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. rewrite ER. exists v0. exact Ra.
      * intros b E. cbn. rewrite !dead_l, E by exact E. auto.
      * intros b. cbn. unfold live. destruct (p_heap p' b); auto.
      * intros b ob Eb. rewrite ER. destruct (Nat.eq_dec b a) as [->|Q].
        -- unfold Chan. cbn. rewrite Eb, Ne, Ba, Nat.eqb_refl. destruct S; flat; try congruence; try (exfalso; lia); try (exfalso; apply (f_equal (@length _)) in Kp; lia).
           injection Ba as <-. rewrite upd_at in Eb. injection Eb as <-. cbn [so_ch]. rewrite H0 in Kc. injection Kc as <-. exists r, q0, (s_p st0, s_h st0). split; [apply nth_new|]. split; [reflexivity|]. split; [exact (pt_st _ _ _ _ _ P st0 H0)|]. cbn [p_in] in Pt |- *. rewrite Pt.
           rewrite H2 in Ks. assert (t0 = t) as -> by (assert (Lq : length t0 = length t) by lia; pose proof (f_equal (firstn (length t)) Ks) as Q; rewrite <- Lq in Q at 1; rewrite !firstn_app, !firstn_all, !Nat.sub_diag, !firstn_O, !app_nil_r in Q; exact Q). exact (reads1_cut _ _ _ _ _ [] H4).
        -- pose proof Eb as Eb0. rewrite (Oth b Q) in Eb0. replace (l_fin (base_l p p' l) b) with (l_fin l b); [exact (chan_more_ p p' _ [r] [] T1 T2 ltac:(rewrite app_nil_r; exact Ki) Lg ob _ (T6 b ob Eb0))|].
           cbn. rewrite Eb, Ne, Ba. destruct (Nat.eqb_spec a b) as [Q'|_]; [congruence|]. pose proof (T6 b ob Eb0) as X. unfold Chan in X. destruct (so_ch ob) as [(? & ?)|]; [reflexivity|]. destruct (l_fin l b); [destruct X|reflexivity].
  - (* a final response is written *)
    assert (Lt : 0 < length t) by (destruct t; [congruence|cbn; lia]). assert (Ne : (length (p_out p') =? length (p_out p)) = false) by (apply Nat.eqb_neq; rewrite Ko, length_app; lia).
    set (y := Ev (now_cl p) true (length (p_out p), length (p_out p'))). assert (ER : l_R (base_l p p' l) = l_R l ++ []) by (cbn; rewrite Kp, Nat.eqb_refl; reflexivity). assert (EW : l_W (base_l p p' l) = l_W l ++ [(y, l_fin l a)]) by (cbn; rewrite Ne, Fa; reflexivity).
    destruct (pt_front _ _ _ _ _ P a Fa) as (A & Go & _ & Wr). rewrite Fs in Wr. assert (Nc : now_cl p = n_of n a) by (unfold now_cl; rewrite Go; reflexivity).
    assert (La : l_lab l a = []) by (pose proof (T5 a) as X; rewrite (Sil Fs Fs' a Fa) in X; inversion X; reflexivity).
    assert (Al : forall b, p_heap p' b <> None <-> p_heap p b <> None). { intros b. destruct (Nat.eq_dec b a) as [->|Q]; [split; congruence|rewrite (Oth b Q); tauto]. }
    assert (Pb : forall b, p_heap p b <> None -> pend (base_l p p' l) b = if b =? a then [] else pend l b).
    { intros b Hb. unfold pend. cbn. rewrite live_l by (apply Al; exact Hb). rewrite Kp, Nat.eqb_refl. destruct (Nat.eqb_spec b a) as [->|Q].
      - rewrite Ho', Hc, La. reflexivity.
      - rewrite (Oth b Q). destruct (p_heap p b) as [ob|] eqn:Eb; [|congruence]. pose proof (T6 b ob Eb) as X. unfold Chan in X. destruct (so_ch ob) as [(? & ?)|] eqn:Ec; [reflexivity|]. destruct (l_fin l b); [destruct X|reflexivity]. }
    assert (Pt : at_place (p_out p') (ev_at y) = t) by (cbn [ev_at y]; rewrite Ko, length_app; apply at_new). pose proof (T6 a o Ho) as Cho.
    assert (Fq : forall s, l_fin l a = Some s -> exists r, nth_error (l_R l) s = Some r /\ ev_fin r = ev_fin y).
    { intros s Es. unfold Chan in Cho. rewrite Es in Cho. destruct (so_ch o) as [(r0 & w0)|]; [|destruct Cho]. destruct Cho as (e & _ & _ & E & Fe & _). eauto. }
    split.
    + rewrite ER, EW, app_nil_r, No. set (pd := fun b => if b =? a then [] else pend l b).
      assert (C' : Core (l_R l) (l_W l ++ [(y, l_fin l a)]) (n_att n) (fun b => p_heap p b <> None) (n_of n) pd).
      { apply (core_pop _ _ _ _ _ _ C a y); [exact A|intros b Hb Q; exact (pt_one _ _ _ _ _ P b a Hb A Q)|exact Nc|cbn; rewrite Nc; symmetry; exact Wr|unfold pd, pend; rewrite Nat.eqb_refl, La, app_nil_r; reflexivity|intros b Q; unfold pd; apply Nat.eqb_neq in Q; rewrite Q; reflexivity|exact Fq]. }
      apply (core_quiet _ _ _ _ _ _ C'); [apply sorted_nodup; exact (pt_up _ _ _ _ _ P')|exact Ag|]. intros b Hb. apply Al in Hb. left. split; [exact Hb|]. split; [reflexivity|]. exact (Pb b Hb).
    + assert (Ki' : p_in p' = p_in p ++ []) by (rewrite Ki, app_nil_r; reflexivity). eapply (txs_step p ic l p' _ _ [] t [] [(y, l_fin l a)] T); auto.
      * rewrite Ki, Kp. exact T2.
      * right. exists (y, l_fin l a). split; [reflexivity|]. split; [reflexivity|]. split; [exact Nt|]. unfold Put. cbn [fst snd ev_fin y]. intros m Em. fold y. rewrite Pt, ER. pose proof Cho as X. unfold Chan in X. rewrite Em in X. destruct (so_ch o) as [(r & why)|] eqn:Ec; [|destruct X].
        destruct (gave_text p p' a o r why S Fa Fs Fs' Ho Ec) as (kp & Ok & Et). rewrite Ko in Et. apply app_inv_head in Et. exists r, kp, why. split; [exact (as_more p p' _ [] [] T1 T2 Ki' Lg m r X)|]. auto.
      * intros b E. cbn. rewrite !dead_l, E by exact E. auto.
      * intros b. cbn. unfold live. destruct (p_heap p' b); auto.
      * intros b ob Eb. rewrite ER. destruct (Nat.eq_dec b a) as [->|Q].
        -- rewrite Ho' in Eb. injection Eb as <-. unfold Chan. cbn. rewrite Ho', Hc. exact I.
        -- pose proof Eb as Eb0. rewrite (Oth b Q) in Eb0. replace (l_fin (base_l p p' l) b) with (l_fin l b); [exact (chan_more_ p p' _ [] [] T1 T2 Ki' Lg ob _ (T6 b ob Eb0))|].
           cbn. rewrite Eb, Kp, Nat.eqb_refl. pose proof (T6 b ob Eb0) as X. unfold Chan in X. destruct (so_ch ob) as [(? & ?)|]; [reflexivity|]. destruct (l_fin l b); [destruct X|reflexivity].
Qed.
(** The message is replaced by a longer one, or a waiting stream's is: the
    octets that were read and written stay. *)
Lemma put_kept p p' R w : p_in p' = p_in p -> p_out p' = p_out p -> HapRelay.Run 0 (map ev_at R) (p_pos p) -> p_pos p <= length (p_in p) -> Kept_log p p' -> Put p R w -> Put p' R w.
Proof.
  intros Ei Eo Ru Lp Lg X. assert (Ei' : p_in p' = p_in p ++ []) by (rewrite app_nil_r; exact Ei). unfold Put in *. rewrite Eo. rewrite <- (app_nil_r R). destruct (ev_fin (fst w)).
  - intros m Em. destruct (X m Em) as (r & kp & why & A & B). exists r, kp, why. split; [exact (as_more p p' R [] [] Ru Lp Ei' Lg m r A)|exact B].
  - destruct X as (m & why & Em & A & B). exists m, why. split; [exact Em|]. split; [exact (i_more p p' R [] [] Ru Lp Ei' m why A)|exact B].
Qed.
Lemma txs_kept p p' ic l : Txs p ic l -> p_in p' = p_in p -> p_out p' = p_out p -> p_pos p' = p_pos p -> Kept_log p p' ->
  (forall a, p_heap p' a = None -> p_heap p a = None) -> (forall a o', p_heap p' a = Some o' -> exists o, p_heap p a = Some o /\ so_ch o' = so_ch o) -> Txs p' ic l.
Proof.
  intros [T1 T2 T3 T4 T5 T6 T7 T8] Ei Eo Ep Lg Hn Hs. assert (Ei' : p_in p' = p_in p ++ []) by (rewrite app_nil_r; exact Ei). split; rewrite ?Ep, ?Ei, ?Eo; auto.
  - intros a. eapply Forall2_impl; [|exact (T5 a)]. intros m why X. rewrite <- (app_nil_r (l_R l)). exact (i_more p p' _ [] [] T1 T2 Ei' m why X).
  - intros a o' E. destruct (Hs a o' E) as (o & Ea & Q). pose proof (chan_more_ p p' _ [] [] T1 T2 Ei' Lg o _ (T6 a o Ea)) as X. rewrite app_nil_r in X. unfold Chan in *. rewrite Q. exact X.
  - intros m e E. rewrite <- (app_nil_r (l_R l)). exact (src_more p p' _ [] [] T1 T2 Ei' Lg m e (T7 m e E)).
  - intros q y E. exact (put_kept p p' _ y Ei Eo T1 T2 Lg (T8 q y E)).
Qed.
Lemma headed_meth pre d e d' e' : Headed pre -> meth_of (shape pre d e) = meth_of (shape pre d' e').
Proof. intros (_ & m & u & v & fl & t & ->). reflexivity. Qed.
Lemma ds_meth f v y h h' z : DStep K Sg (no_undo K) cap (f_at K f) v y -> so_far K (cur K f) = Some h -> so_far K (snd y) = Some h' -> d_data K (snd y) = d_data K (cur K f) ++ z -> z <> [] -> meth_of h' = meth_of h.
Proof. intros S H H' E N. destruct (body_step K Sg cap _ _ _ _ _ _ S H H' E N) as (pre & d & e & Hd & -> & ->). apply headed_meth, Hd. Qed.

Lemma own_read f p ic l n a kp : Own (Sst K f (Q p ic)) l n -> p_got p = nreq K f -> p_wait p = None -> p_fcur p = None -> p_fend p = false -> p_heap p a = None ->
  let p' := with_stream p a (so_far K (cur K f)) kp in Own (Sst K f (Q p' (live p' ic))) (base_l p p' l) (note (nreq K f) p p' n).
Proof.
  intros (P & C & T) G W Fc Fe Ha p'. unfold Own, p_of in *. cbn [s_f s_q q_p q_ic] in *. pose proof (ptr_read f p n _ _ a kp P G W Fc Fe Ha) as P'. cbv zeta in P'. fold p' in P'.
  assert (Kp : p_pos p' = p_pos p) by reflexivity. assert (Ko : length (p_out p') = length (p_out p)) by reflexivity.
  assert (ER : l_R (base_l p p' l) = l_R l) by (cbn [base_l l_R]; rewrite Kp, Nat.eqb_refl; apply app_nil_r). assert (EW : l_W (base_l p p' l) = l_W l) by (cbn [base_l l_W]; rewrite Ko, Nat.eqb_refl; apply app_nil_r).
  rewrite ER, EW. split; [exact P'|]. pose proof T as [T1 T2 T3 T4 T5 T6 T7 T8].
  assert (En : n_att (note (nreq K f) p p' n) = n_att n) by (unfold note; cbn; rewrite Nat.eqb_refl; reflexivity).
  assert (Eo : n_of (note (nreq K f) p p' n) = upd (n_of n) a (nreq K f)) by (unfold note; cbn; replace (match p_got p with 0 => false | S m' => p_got p =? m' end) with false; [reflexivity|]; symmetry; destruct (p_got p) as [|g0]; [reflexivity|]; apply Nat.eqb_neq; lia).
  assert (Hb : forall b, b <> a -> p_heap p' b = p_heap p b) by (intros b Q; unfold p'; cbn; apply upd_off; exact Q).
  destruct (T4 a Ha) as (Ia & La & Fa).
  assert (Fn : forall b, l_fin (base_l p p' l) b = if b =? a then None else l_fin l b).
  { intros b. cbn [base_l l_fin]. rewrite Kp, Nat.eqb_refl. destruct (Nat.eqb_spec b a) as [->|Q]; [unfold p'; cbn; rewrite upd_at; reflexivity|]. rewrite (Hb b Q). destruct (p_heap p b) as [o|] eqn:Eb; [|symmetry; exact (proj2 (proj2 (T4 b Eb)))].
    destruct (so_ch o) eqn:Ec; [reflexivity|]. pose proof (T6 b o Eb) as X. unfold Chan in X. rewrite Ec in X. destruct (l_fin l b); [destruct X|reflexivity]. }
  assert (Lb : forall b, l_lab (base_l p p' l) b = l_lab l b).
  { intros b. cbn [base_l l_lab]. unfold live. destruct (Nat.eq_dec b a) as [->|Q]; [destruct (p_heap p' a); auto|]. rewrite (Hb b Q). destruct (p_heap p b) eqn:Eb; [reflexivity|]. symmetry. exact (proj1 (proj2 (T4 b Eb))). }
  assert (Lic : forall b, live p' ic b = ic b).
  { intros b. unfold live. destruct (Nat.eq_dec b a) as [->|Q]; [destruct (p_heap p' a); auto|]. rewrite (Hb b Q). destruct (p_heap p b) eqn:Eb; [reflexivity|]. symmetry. exact (proj1 (T4 b Eb)). }
  split.
  - rewrite En, Eo. apply (core_quiet _ _ _ _ _ _ C); [apply sorted_nodup; exact (pt_up _ _ _ _ _ P)|exists []; symmetry; apply app_nil_r|]. intros b A. destruct (Nat.eq_dec b a) as [->|Q].
    + right. split; [unfold pend; rewrite Lb, Fn, Nat.eqb_refl, La; reflexivity|]. rewrite upd_at. intros I. pose proof (proj1 (Forall_forall _ _) (pt_low _ _ _ _ _ P) _ I). cbn in H. lia.
    + left. rewrite (Hb b Q) in A. split; [exact A|]. split; [apply upd_off; exact Q|]. unfold pend. rewrite Lb, Fn. apply Nat.eqb_neq in Q. rewrite Q. reflexivity.
  - split; rewrite ?ER, ?EW; auto.
    + intros b E. assert (Q : b <> a) by (intros ->; unfold p' in E; cbn in E; rewrite upd_at in E; discriminate E). rewrite (Hb b Q) in E. rewrite Lic, Lb, Fn. pose proof (T4 b E). apply Nat.eqb_neq in Q. rewrite Q. exact H.
    + intros b. rewrite Lic, Lb. exact (T5 b).
    + intros b o E. rewrite Fn. destruct (Nat.eqb_spec b a) as [->|Q]; [unfold p' in E; cbn in E; rewrite upd_at in E; injection E as <-; exact I|]. rewrite (Hb b Q) in E. exact (T6 b o E).
Qed.
Lemma own_100r f p ic l n a t rest why : Own (Sst K f (Q p ic)) l n -> p_bcur p = Some a -> p_heap p a <> None -> p_res p = false -> skipn (p_pos p) (p_in p) = t ++ rest -> Reads100 t rest why ->
  Own (Sst K f (Q (took p (length t)) (upd ic a (ic a ++ [why])))) (read_l p a (length t) l) n.
Proof.
  intros (P & C & T) Ba A Rs Sk Rd. unfold Own, p_of in *. cbn [s_f s_q q_p q_ic] in *. destruct (pt_back _ _ _ _ _ P a Ba) as (_ & At & Rx). rewrite Rs in Rx. pose proof (fin_none f p n l ic a P C T Ba Rs) as Fo. set (r := Ev (now_up p) false (p_pos p, p_pos p + length t)).
  assert (Lt : 0 < length t) by (pose proof (reads100_some _ _ _ Rd); destruct t; [congruence|cbn; lia]).
  assert (Pt : at_place (p_in p) (ev_at r) = t). { unfold at_place. cbn [fst snd ev_at r]. rewrite Sk. replace (p_pos p + length t - p_pos p) with (length t) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. apply app_nil_r. }
  assert (R1 : Read_100 (took p (length t)) (l_R l ++ [r]) (length (l_R l)) why) by (exists r; split; [apply nth_new|]; split; [reflexivity|]; cbn [took p_in]; rewrite Pt; exact (reads100_any _ _ _ _ Rd)).
  split; [|split].
  - cbn [read_l l_R l_W]. rewrite finals_app, length_app. cbn [finals filter ev_fin length]. rewrite Nat.add_0_r. destruct P; split; auto.
  - apply (core_push _ _ _ _ _ _ C a r); [exact A|intros b Hb Q; exact (pt_one _ _ _ _ _ P b a Hb A Q)|exact At|cbn; symmetry; exact Rx| |].
    + unfold pend. cbn. rewrite upd_at, Fo. cbn. rewrite !app_nil_r. reflexivity.
    + intros b Q. unfold pend. cbn. rewrite upd_off by exact Q. reflexivity.
  - pose proof T as [T1 T2 T3 T4 T5 T6 T7 T8]. assert (Ei : p_in (took p (length t)) = p_in p ++ []) by (rewrite app_nil_r; reflexivity). assert (Lg : Kept_log p (took p (length t))) by (apply kept_refl; reflexivity).
    eapply (txs_step p ic l (took p (length t)) _ _ [] [] [r] [] T); auto; try (cbn; rewrite app_nil_r; reflexivity).
    + cbn. apply (f_equal (@length _)) in Sk. rewrite length_skipn, length_app in Sk. lia.
    + right. exists r. split; [reflexivity|]. split; [reflexivity|]. split; [cbn; lia|]. exists why. exact R1.
    + intros b Eb. cbn in *. assert (Q : b <> a) by congruence. rewrite !upd_off by exact Q. exact (T4 b Eb).
    + intros b. cbn. destruct (Nat.eq_dec b a) as [->|Q]; [|rewrite !upd_off by exact Q; auto]. rewrite !upd_at. right. right. right. exists why. auto.
    + intros b o E. exact (chan_more_ p _ _ [r] [] T1 T2 Ei Lg o _ (T6 b o E)).
Qed.
Lemma own_100w f p ic l n a why r : Own (Sst K f (Q p ic)) l n -> p_fcur p = Some a -> p_heap p a <> None -> p_fsent p = false -> ic a = why :: r ->
  Own (Sst K f (Q (gave p (text100 why)) (upd ic a r))) (write_l p a (length (text100 why)) l) n.
Proof.
  intros (P & C & T) Fa A Fs Ic. unfold Own, p_of in *. cbn [s_f s_q q_p q_ic] in *. destruct (pt_front _ _ _ _ _ P a Fa) as (_ & Go & _ & Wr). rewrite Fs in Wr. assert (Nc : now_cl p = n_of n a) by (unfold now_cl; rewrite Go; reflexivity).
  pose proof T as [T1 T2 T3 T4 T5 T6 T7 T8]. pose proof (T5 a) as La. rewrite Ic in La. destruct (l_lab l a) as [|m ms] eqn:El; [inversion La|]. inversion La as [|? ? ? ? Rd La']; subst. clear La'. pose proof Rd as (r0 & Er0 & Fr0 & _).
  set (x0 := Ev (now_cl p) false (length (p_out p), length (p_out p) + length (text100 why))). assert (Pt : at_place (p_out p ++ text100 why) (ev_at x0) = text100 why) by apply at_new.
  assert (Nt : text100 why <> []) by discriminate. unfold write_l. rewrite El. cbn [hd_error tl]. split; [|split].
  - cbn [l_R l_W]. rewrite evs_app, finals_app, length_app. cbn [evs map fst finals filter ev_fin length]. rewrite Nat.add_0_r. destruct P; split; auto.
  - apply (core_pop _ _ _ _ _ _ C a x0 (Some m)); [exact A|intros b Hb Q; exact (pt_one _ _ _ _ _ P b a Hb A Q)|exact Nc|cbn; rewrite Nc; symmetry; exact Wr| | |].
    + unfold pend. cbn. rewrite upd_at, El. reflexivity.
    + intros b Q. unfold pend. cbn. rewrite upd_off by exact Q. reflexivity.
    + intros s0 Q. injection Q as <-. exists r0. auto.
  - assert (Ei : p_in (gave p (text100 why)) = p_in p ++ []) by (rewrite app_nil_r; reflexivity). assert (Lg : Kept_log p (gave p (text100 why))) by (apply kept_refl; reflexivity).
    eapply (txs_step p ic l (gave p (text100 why)) _ _ [] (text100 why) [] [(x0, Some m)] T); auto; try (cbn; rewrite app_nil_r; reflexivity).
    + right. exists (x0, Some m). split; [reflexivity|]. split; [cbn [fst ev_at x0 gave p_out]; rewrite length_app; reflexivity|]. split; [exact Nt|]. exists m, why. split; [reflexivity|]. split; [|exact Pt].
      cbn [l_R]. exact Rd.
    + intros b Eb. cbn in *. assert (Q : b <> a) by congruence. rewrite !upd_off by exact Q. exact (T4 b Eb).
    + intros b. cbn. destruct (Nat.eq_dec b a) as [->|Q]; [|rewrite !upd_off by exact Q; auto]. rewrite !upd_at, El, Ic. auto.
Qed.
Theorem owned s l n : nlog s l n -> Own s l n.
Proof.
  induction 1 as [|s l n s' l' _ IH St].
  - split; [|split].
    + split; cbn; try (intros; discriminate); try (intros; congruence); auto; try (constructor; fail); try tauto. intros [|k] g; discriminate.
    + apply core0.
    + split; cbn; auto; try (intros; discriminate); try (constructor; fail); intros [|k]; discriminate.
  - destruct St as [f q l v y S E|f p ic l a kp G W Fc Fe Ha Md|f p ic l v y h h' z a ch G S Eh Eh' D Nz W Fc Ha|f p ic l v y h h' z a G S Eh Eh' D Nz Bc Fc Cu|f p ic l p' S Sil|f p ic l a st t rest why Ba A Cu Pu Ve Rs Sk Rd|f p ic l a why r Fa A Fs Ic|f q l m c d e c' w' G Fc Rc Lo A1 N1 A2 Le].
    + unfold p_of. cbn [s_f s_q]. rewrite note_same by reflexivity. destruct IH as (P & CT). split; [|exact CT]. unfold p_of in *. cbn [s_f s_q] in *. apply (ptr_ext f _ _ _ _ _ P); [exact (pt_got _ _ _ _ _ P)|]. intros i h Li O. apply of_move; [|exact O]. destruct E as [E|E]; [left; lia|right; exact E].
    + apply (own_read f p ic l n a kp IH G W Fc Fe Ha).
    + unfold p_of. cbn [s_f s_q q_p]. rewrite note_same by reflexivity. destruct IH as (P & C & T). unfold Own, p_of in *. cbn [s_f s_q q_p q_ic] in *.
      assert (Hp : forall b, upd (p_heap p) a (Some (Strm_obj (Some h') ch)) b <> None <-> p_heap p b <> None) by (intros b; destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at; split; congruence|rewrite upd_off by exact Q; tauto]).
      split; [exact (ptr_wait f p n _ _ v y h h' a ch P G Eh' W Fc Ha)|]. split.
      * apply (same_core l l n (p_heap p)); auto. intros b B. split; [apply Hp; exact B|reflexivity].
      * apply (txs_kept p _ _ _ T); auto; [apply kept_refl; reflexivity| |]; cbn.
        -- intros b E. destruct (p_heap p b) eqn:Eb; [|reflexivity]. exfalso. apply (proj2 (Hp b)); [congruence|exact E].
        -- intros b o' E. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in E; injection E as <-; eauto|rewrite upd_off in E by exact Q; eauto].
    + unfold p_of. cbn [s_f s_q q_p]. rewrite note_same by (cbn [with_heap p_back more_back b_log]; first [apply last_len|reflexivity]). destruct IH as (P & C & T). unfold Own, p_of in *. cbn [s_f s_q q_p q_ic] in *.
      destruct (ptr_more f p n _ _ v y h h' z a P G Eh Eh' (ds_meth _ _ _ _ _ _ S Eh Eh' D Nz) Bc Fc) as (P' & Lg). split; [exact P'|]. split; [exact C|].
      apply (txs_kept p _ _ _ T); auto. cbn. eauto.
    + exact (own_other f p p' ic l n IH S Sil).
    + unfold p_of. cbn [s_f s_q q_p]. rewrite note_same by reflexivity. exact (own_100r f p ic l n a t rest why IH Ba A Rs Sk Rd).
    + unfold p_of. cbn [s_f s_q q_p]. rewrite note_same by reflexivity. exact (own_100w f p ic l n a why r IH Fa A Fs Ic).
    + unfold p_of. cbn [s_f s_q]. rewrite note_same by reflexivity. destruct IH as (P & CT). split; [|exact CT]. unfold p_of in *. cbn [s_f s_q] in *. apply (ptr_ext f _ _ _ _ _ P).
      * left. rewrite G. unfold nreq. cbn [f_kept]. rewrite length_app. cbn. lia.
      * intros i h _ O. apply of_next. exact O.
Qed.

(** ** The results *)
(** IV833: each message on the server connection was made from one client
    request, as far as this one is there, and the numbers grow.  Hence no
    two messages come from one request. *)
Theorem forwarded s l n : nlog s l n -> length (n_att n) = length (b_log (p_back (p_of K s))) /\ StronglySorted lt (n_att n) /\
  forall k g, nth_error (b_log (p_back (p_of K s))) k = Some g -> exists i, nth_error (n_att n) k = Some i /\ i < length (seen (s_f K s)) /\ Of (s_f K s) i (snd g).
Proof.
  intros R. destruct (owned _ _ _ R) as (P & _). split; [exact (pt_len _ _ _ _ _ P)|]. split; [exact (pt_up _ _ _ _ _ P)|]. intros k g E. destruct (pt_msgs _ _ _ _ _ P k g E) as (i & Ei & O). exists i. split; [exact Ei|]. split; [|exact O].
  destruct O as (w & Ew & _). exact (nth_lt _ _ _ Ew).
Qed.
(** IV832: the message that is being written is the last one. *)
Theorem writing s l n st : nlog s l n -> b_cur (p_back (p_of K s)) = Some st -> exists i, nth_error (n_att n) (now_up (p_of K s)) = Some i /\ S (now_up (p_of K s)) = length (n_att n) /\ Of (s_f K s) i (s_h st).
Proof.
  intros R C. destruct (owned _ _ _ R) as (P & _). pose proof (pt_st _ _ _ _ _ P st C) as E. destruct (pt_msgs _ _ _ _ _ P _ _ E) as (i & Ei & O). exists i. split; [exact Ei|]. split; [|exact O]. rewrite (pt_len _ _ _ _ _ P). exact (now_last _ _ _ E eq_refl).
Qed.
(** IV837: a response that is written for request [ev_no x] and has a source
    was read as an answer to a message that was made from this request.
    The messages and requests may be unfinished. *)
Theorem relayed_unfinished s l n q x0 m : nlog s l n -> nth_error (l_W l) q = Some (x0, Some m) ->
  exists r, nth_error (l_R l) m = Some r /\ ev_fin r = ev_fin x0 /\ nth_error (n_att n) (ev_no r) = Some (ev_no x0) /\
    (exists g, nth_error (b_log (p_back (p_of K s))) (ev_no r) = Some g /\ Of (s_f K s) (ev_no x0) (snd g)) /\ Put (p_of K s) (l_R l) (x0, Some m).
Proof.
  intros R E. destruct (owned _ _ _ R) as (P & C & T). destruct (co_src _ _ _ _ _ _ C _ _ _ E) as (r & Er & Fr & At). exists r. split; [exact Er|]. split; [exact Fr|]. split; [exact At|]. split; [|exact (ts_put _ _ _ T _ _ E)].
  destruct (nth_error (b_log (p_back (p_of K s))) (ev_no r)) as [g|] eqn:Eg.
  - exists g. split; [reflexivity|]. destruct (pt_msgs _ _ _ _ _ P _ _ Eg) as (i & Ei & O). congruence.
  - apply nth_error_None in Eg. rewrite <- (pt_len _ _ _ _ _ P) in Eg. pose proof (nth_lt _ _ _ At). lia.
Qed.
(** IV838: the source is one event, not one content.  Two written responses
    have two sources, in the same order; and the sources of responses to two
    requests were read as answers to two messages. *)
Theorem apart s l n q q' x0 x1 m m' : nlog s l n -> nth_error (l_W l) q = Some (x0, Some m) -> nth_error (l_W l) q' = Some (x1, Some m') -> q < q' -> m < m'.
Proof. intros R. destruct (owned _ _ _ R) as (P & C & T). apply (core_inc _ _ _ _ _ _ C). exact (pt_up _ _ _ _ _ P). Qed.
Theorem apart_no s l n q q' x0 x1 m m' r r' : nlog s l n -> nth_error (l_W l) q = Some (x0, Some m) -> nth_error (l_W l) q' = Some (x1, Some m') -> nth_error (l_R l) m = Some r -> nth_error (l_R l) m' = Some r' -> (ev_no r = ev_no r' <-> ev_no x0 = ev_no x1).
Proof.
  intros R E E' Er Er'. destruct (relayed_unfinished _ _ _ _ _ _ R E) as (r0 & Er0 & _ & A & _), (relayed_unfinished _ _ _ _ _ _ R E') as (r1 & Er1 & _ & A' & _). rewrite Er in Er0. injection Er0 as <-. rewrite Er' in Er1. injection Er1 as <-.
  destruct (owned _ _ _ R) as (P & _). split; [congruence|]. intros Q. apply (proj1 (NoDup_nth_error _) (sorted_nodup _ (pt_up _ _ _ _ _ P))); [exact (nth_lt _ _ _ A)|congruence].
Qed.
(** Every event that was read: its text, for the message it is counted for. *)
Theorem read_text s l n m e : nlog s l n -> nth_error (l_R l) m = Some e -> Src (p_of K s) (l_R l) m e.
Proof. intros R. destruct (owned _ _ _ R) as (_ & _ & T). apply (ts_src _ _ _ T). Qed.
Theorem read_places s l n : nlog s l n -> HapRelay.Run 0 (map ev_at (l_R l)) (p_pos (p_of K s)) /\ p_pos (p_of K s) <= length (p_in (p_of K s)) /\ Counted (l_R l) /\ Counted (evs (l_W l)) /\ (forall r, In r (l_R l) -> ev_no r < length (n_att n)).
Proof. intros R. destruct (owned _ _ _ R) as (_ & C & T). split; [exact (ts_runR _ _ _ T)|]. split; [exact (ts_pos _ _ _ T)|]. split; [exact (co_R _ _ _ _ _ _ C)|]. split; [exact (co_W _ _ _ _ _ _ C)|exact (co_att _ _ _ _ _ _ C)]. Qed.
End RUN.
