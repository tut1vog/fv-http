(** * IV-XI, IV934 to IV936 (file DeltaHop): one HTTP/1.1 connection of
      HF-X, carried to its end, is safe for HCC-X

    [HSXNormal.normal_safe] says what a connection has to look like for
    the candidate to judge it safe; that an execution looks like it was
    open (HS-F261, third layer).  This file proves it for the executions
    of [HFXRun.XRun] whose events are ordinary ([Ordinary]) and that are
    settled ([Settled]).  Nothing in it knows of an implementation, of an
    intermediary, or of a safety definition before [hop_safe].

    - [Ordinary t]: only requests are taken (no refusal, no idle entry),
      nothing is skipped, passed over or dropped, no switch, no response
      before the content is in; requests and responses carry no trailers;
      each response is framed for the method of the request it is
      generated for and does not end with the connection.
    - [ordinary_inv]: then the takes are the first requests begun, octet
      for octet and field for field, and the reads are the first responses
      generated, under the request each was generated for.  The fields are
      equal, not alike up to runs of spaces ([DeltaExact]).
    - [Settled t b]: no request waits for its answer, and every request
      begun was taken, every response generated was read.
    - [hop_safe]: the projection [UHfx.hx] of such an execution is
      [XOneH1B.HSafe], for requests whose view is full. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXHops.
From IVDelta Require Import DeltaExact.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Ordinary executions *)
Definition calm (e : xev) : Prop :=
  match e with
  | XcSkip _ _ _ _ _ _ | XcExtra _ _ | XsPass _ _ _ | XsDrop _ _ | XsSwitch _ _ | XsEarly _ _ => False
  | XcStart _ q _ _ => req_trailers q = []
  | XsTake _ en _ _ _ _ => exists q, en = Took q
  | XsAnswer _ gs _ => Forall (fun g => rsp_trailers (ri_rsp g) = [] /\ 100 <= rsp_status (ri_rsp g) /\ rsp_status (ri_rsp g) <> 101) gs
  | _ => True
  end.
(** The response is written for the method the server took under its
    number, and its end is in its text. *)
Definition FramedBy (M : nat -> bytes) (t : list xev) : Prop :=
  (forall x, In x (takes t) -> amethod (tk_entry x) = M (tk_num x)) /\
  (forall g, In g (gens t) -> exists k, RspOctets rstrict (M (ri_group g)) (ri_text g) (ri_rsp g) k).
Definition Ordinary (t : list xev) : Prop := Forall calm t /\ exists M, FramedBy M t.

(** ** Lists *)
Lemma firstn_keep {A : Type} n (l m : list A) : n <= length l -> firstn n (l ++ m) = firstn n l.
Proof. intros L. rewrite firstn_app. replace (n - length l) with 0 by lia. cbn. apply app_nil_r. Qed.
Lemma firstn_more {A : Type} n (l : list A) x : nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof. revert n. induction l as [|y l IH]; intros [|n] N; try discriminate N; cbn in *; [injection N as ->; reflexivity|]. f_equal. apply IH. exact N. Qed.
Lemma skipn_nth {A : Type} n (l : list A) x : nth_error l n = Some x -> skipn n l = x :: skipn (S n) l.
Proof. revert n. induction l as [|y l IH]; intros [|n] N; try discriminate N; cbn in *; [injection N as ->; reflexivity|]. apply IH. exact N. Qed.
Lemma nth_firstn {A : Type} n (l : list A) i : i < n -> nth_error (firstn n l) i = nth_error l i.
Proof. revert n i. induction l as [|y l IH]; intros [|n] [|i] L; try lia; try reflexivity. cbn. apply IH. lia. Qed.
Lemma tiles_nth a l n m : Tiles a l -> nth_error l n = Some m -> mi_at m = a + length (texts (firstn n l)).
Proof.
  revert a n. induction l as [|x l IH]; intros a [|n] T N; try discriminate N; destruct T as [E T]; cbn in N.
  - injection N as <-. cbn. lia.
  - rewrite (IH _ _ T N). cbn [firstn]. unfold texts, mi_end. cbn [map concat]. rewrite length_app. lia.
Qed.
Lemma mades_begun t : mades ToServer t = map IReq (begun t).
Proof. unfold mades, begun. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map made]. rewrite map_app, IH. reflexivity. Qed.
Lemma mades_gens t : mades ToClient t = map IRsp (gens t).
Proof. unfold mades, gens. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map made]. rewrite map_app, IH. reflexivity. Qed.

(** ** Final responses *)
Definition fin_g (g : rinst) : bool := 200 <=? rsp_status (ri_rsp g).
Definition fins (l : list rinst) : nat := length (filter fin_g l).
Lemma fins_none l : Forall (fun g => fin_g g = false) l -> fins l = 0.
Proof. unfold fins. induction 1 as [|g l E _ IH]; [reflexivity|]. cbn [filter]. rewrite E. exact IH. Qed.
Lemma fins_app l m : fins (l ++ m) = fins l + fins m.
Proof. unfold fins. rewrite filter_app. apply length_app. Qed.
Lemma fin_interim g : 100 <= rsp_status (ri_rsp g) -> rsp_status (ri_rsp g) <> 101 -> fin_g g = negb (interim (rsp_status (ri_rsp g))).
Proof.
  intros A B. unfold fin_g, interim. rewrite (proj2 (Nat.leb_le _ _) A), (proj2 (Nat.eqb_neq _ _) B), andb_true_l, andb_true_r. apply Nat.leb_antisym.
Qed.
Lemma fin_client g q : 100 <= rsp_status (ri_rsp g) -> rsp_status (ri_rsp g) <> 101 -> is_final q (ri_rsp g) = fin_g g.
Proof.
  intros A B. rewrite (fin_interim _ A B). destruct (interim (rsp_status (ri_rsp g))) eqn:I.
  - exact (interim_not_final q _ I).
  - apply final_interim; [exact I|]. congruence.
Qed.
Lemma wrote_last m up ws w d k : Wrote m up ws w d k -> exists l r, ws = l ++ [r] /\ Forall (fun r => interim (rsp_status r) = true) l /\ interim (rsp_status r) = false.
Proof.
  induction 1 as [r u k U I _|r u C|r u k0 ws w d k U I _ _ (l & r0 & -> & F & E)].
  - exists [], r. auto.
  - exists [], r. split; [reflexivity|]. split; [constructor|]. exact (proj1 (byclose_final _ _ _ C)).
  - exists (r :: l), r0. auto.
Qed.

(** ** What an ordinary execution keeps *)
Definition took (x : qinst) : taking := mkTaking (qi_num x) (Took (qi_req x)) (qi_at x) (qi_at x + length (qi_text x)).
Definition readof (g : rinst) : reading := mkReading (ri_group g) (ri_rsp g) (ri_at g) (ri_at g + length (ri_text g)) (fin_g g).
Definition qpos (n : nat) (t : list xev) : nat := length (texts (firstn n (mades ToServer t))).
Definition rpos (n : nat) (t : list xev) : nat := length (texts (firstn n (mades ToClient t))).

Record Kept (t : list xev) (k : cconn) (s : sconn) : Prop := {
  kp_takes : takes t = map took (firstn (length (takes t)) (begun t));
  kp_spos : spos s = qpos (length (takes t)) t;
  kp_pre : s_pre s = [];
  kp_done : s_done s = fins (gens t);
  kp_said : forall g, In g (gens t) -> ri_group g < length (takes t);
  kp_group : forall m g, nth_error (gens t) m = Some g -> ri_group g = fins (firstn m (gens t));
  kp_plain : Forall (fun g => rsp_trailers (ri_rsp g) = [] /\ 100 <= rsp_status (ri_rsp g) /\ rsp_status (ri_rsp g) <> 101) (gens t);
  kp_whole : Forall (fun x => req_trailers (qi_req x) = []) (begun t);
  kp_reads : reads_in t = map readof (firstn (length (reads_in t)) (gens t));
  kp_kpos : kpos k = rpos (length (reads_in t)) t;
  kp_owner : c_owner k = fins (firstn (length (reads_in t)) (gens t)) }.

Lemma kept_le_takes t k s : Kept t k s -> length (takes t) <= length (begun t).
Proof. intros K. pose proof (f_equal (@length _) (kp_takes _ _ _ K)) as E. rewrite length_map, length_firstn in E. lia. Qed.
Lemma kept_le_reads t k s : Kept t k s -> length (reads_in t) <= length (gens t).
Proof. intros K. pose proof (f_equal (@length _) (kp_reads _ _ _ K)) as E. rewrite length_map, length_firstn in E. lia. Qed.

(** What stands before the reader is what the writer has from there on. *)
Lemma server_front c d t k s n : XRun c d t (k, s) -> spos s = qpos n t -> exists z, texts (skipn n (mades ToServer t)) = s_in s ++ z.
Proof.
  intros R P. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & Rs & _). destruct (srun_suffix _ _ Rs) as (v & Ev).
  destruct (mades_tile ToServer _ _ _ _ R) as (_ & T). destruct (ins_outs ToServer _ _ _ _ R) as (y & Ey).
  rewrite <- (ins_state ToServer _ _ _ _ R) in Ey. cbn [r_side snd] in Ey. rewrite <- (firstn_skipn n (mades ToServer t)), texts_app, Ey, Ev, <- !app_assoc in T.
  exists (y ++ to_go ToServer (k, s)). unfold spos, qpos in P. rewrite Ev, length_app in P.
  apply (f_equal (skipn (length v))) in T. rewrite (skipn_cut v) in T by reflexivity. rewrite skipn_cut in T by lia. exact T.
Qed.
Lemma client_front c d t k s n : XRun c d t (k, s) -> kpos k = rpos n t -> exists z, texts (skipn n (mades ToClient t)) = c_in k ++ z.
Proof.
  intros R P. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (Rk & _). destruct (ki_suffix _ _ (krun_inv _ _ _ (cfresh_inv c) Rk)) as (v & Ev).
  destruct (mades_tile ToClient _ _ _ _ R) as (_ & T). destruct (ins_outs ToClient _ _ _ _ R) as (y & Ey).
  rewrite <- (ins_state ToClient _ _ _ _ R) in Ey. cbn [r_side fst] in Ey. rewrite <- (firstn_skipn n (mades ToClient t)), texts_app, Ey, Ev, <- !app_assoc in T.
  exists (y ++ to_go ToClient (k, s)). unfold kpos, rpos in P. rewrite Ev, length_app in P.
  apply (f_equal (skipn (length v))) in T. rewrite (skipn_cut v) in T by reflexivity. rewrite skipn_cut in T by lia. exact T.
Qed.

(** The next request, taken: it is the one begun there. *)
Lemma take_next c d t k s n x z q r cl : XRun c d t (k, s) -> nth_error (begun t) n = Some x -> texts (skipn n (mades ToServer t)) = s_in s ++ z ->
  req_trailers (qi_req x) = [] -> Req lenient_req (s_in s) q r cl -> q = qi_req x /\ s_in s = qi_text x ++ r.
Proof.
  intros R N T Tr Rq. rewrite mades_begun in T. rewrite (skipn_nth n _ (IReq x)) in T by (rewrite nth_error_map, N; reflexivity).
  unfold texts in T. cbn [map concat mi_text] in T. fold (texts (skipn (S n) (map IReq (begun t)))) in T.
  destruct (begun_sent _ _ _ _ _ R) as (us & L & Eb & _ & F).
  assert (U : exists cl0, ReqOctets strict (qi_text x) (qi_req x) cl0).
  { revert N. rewrite Eb. clear -F. generalize 0 at 1 as i. generalize 0 as a. revert n. induction F as [|q0 u0 qs us (cl0 & H) F IH]; intros [|n] a i N; try discriminate N; cbn in N; [injection N as <-; eauto|exact (IH _ _ _ N)]. }
  destruct U as (cl0 & Nu & U). pose proof (req_more _ _ _ _ _ z Rq) as Rq'. rewrite <- T in Rq'.
  destruct (req_text_exact _ _ _ _ _ _ _ _ (U _) Rq' Tr) as [-> E]. split; [reflexivity|]. rewrite <- E, app_assoc in T. exact (eq_sym (app_inv_tail _ _ _ T)).
Qed.
(** The next response, read: it is the one generated there. *)
Lemma read_next c d t k s m g z ro e me r x' ck kk : XRun c d t (k, s) -> nth_error (gens t) m = Some g -> texts (skipn m (mades ToClient t)) = c_in k ++ z ->
  rsp_trailers (ri_rsp g) = [] -> RspOctets rstrict me (ri_text g) (ri_rsp g) kk -> ClientSays ro e me (c_in k) (CRead r x' ck) -> r = ri_rsp g /\ c_in k = ri_text g ++ x'.
Proof.
  intros R N T Tr U Cs. rewrite mades_gens in T. rewrite (skipn_nth m _ (IRsp g)) in T by (rewrite nth_error_map, N; reflexivity).
  unfold texts in T. cbn [map concat mi_text] in T. fold (texts (skipn (S m) (map IRsp (gens t)))) in T.
  destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U T Cs) as (_ & E & (u' & Eu)). rewrite E, Eu, <- app_assoc in T. apply app_inv_tail in T. subst u'.
  split; [|exact Eu]. inversion Cs as [? ? ? Rr| | | | |]; subst. rewrite Eu in Rr. exact (proj1 (rsp_text_exact _ _ _ _ _ _ _ _ _ _ (proj2 (U _) x') Rr Tr)).
Qed.

Lemma framed_app M t t' : FramedBy M (t ++ t') -> FramedBy M t.
Proof.
  intros [A B]. unfold takes, gens in *. rewrite !flat_map_app in *. split.
  - intros x I. apply A. apply in_or_app. auto.
  - intros g I. apply B. apply in_or_app. auto.
Qed.

Lemma kept_same t e k s k' s' : Kept t k s -> ev_begun e = [] -> ev_takes e = [] -> ev_gens e = [] -> ev_reads e = [] ->
  spos s' = spos s -> s_pre s' = s_pre s -> s_done s' = s_done s -> kpos k' = kpos k -> c_owner k' = c_owner k -> Kept (t ++ [e]) k' s'.
Proof.
  intros [A B C D E F G H I J K] Eb Et Eg Er. intros. unfold begun, takes, gens, reads_in in *.
  assert (Ms : forall w, mades w (t ++ [e]) = mades w t) by (intros w; unfold mades; rewrite flat_snoc; destruct w; cbn [made]; rewrite ?Eb, ?Eg; apply app_nil_r).
  constructor; unfold begun, takes, gens, reads_in, qpos, rpos in *; rewrite ?flat_snoc, ?Eb, ?Et, ?Eg, ?Er, ?app_nil_r, ?Ms; try assumption; congruence.
Qed.

Theorem ordinary_kept c d t b M : XRun c d t b -> Forall calm t -> FramedBy M t -> Kept t (fst b) (snd b).
Proof.
  induction 1 as [|t [k s] e b' R IH S]; intros Cm Fr.
  { constructor; try reflexivity; try constructor; cbn; [intros g []|intros m g N; destruct m; discriminate N]. }
  apply Forall_app in Cm as [Cm Ce]. apply Forall_inv in Ce. pose proof (framed_app _ _ _ Fr) as Fr0. specialize (IH Cm Fr0). cbn [fst snd] in IH.
  pose proof IH as Kp. destruct S as (Oc & -> & Fa). unfold xapply. cbn [fst snd] in *.
  assert (Same : forall k' s', ev_begun e = [] -> ev_takes e = [] -> ev_gens e = [] -> ev_reads e = [] ->
    spos s' = spos s -> s_pre s' = s_pre s -> s_done s' = s_done s -> kpos k' = kpos k -> c_owner k' = c_owner k -> Kept (t ++ [e]) k' s') by (intros; eapply kept_same; eassumption).
  destruct e as [y|y|i q u a|v|i r a e fin m|i st a e fin m|a e| | |y|y|i en a e m due|i q|i q|a e m|i gs cl|i gs|g cl|v| |]; cbn [calm] in Ce; try contradiction; unfold Occurs in Oc; cbn [server_ev KOccurs SOccurs xfacts fst snd] in Oc, Fa;
    try (apply Same; try reflexivity; unfold spos, kpos; cbn [sapply kapply with_mode s_all s_in c_all c_in]; rewrite ?length_app; lia).
  - (* a request begun *)
    destruct Fa as (Ei & Ea & Lf & cl & U). clear Same. pose proof (kept_le_takes _ _ _ Kp) as Lt. destruct Kp as [A B C D E F G H I J K].
    assert (Mg : mades ToClient (t ++ [XcStart i q u a]) = mades ToClient t) by (unfold mades; rewrite flat_snoc; apply app_nil_r).
    assert (Mq : mades ToServer (t ++ [XcStart i q u a]) = mades ToServer t ++ [IReq (mkQinst i q u a)]) by (unfold mades; rewrite flat_snoc; reflexivity).
    unfold begun, takes, gens, reads_in, qpos, rpos in *. constructor; unfold begun, takes, gens, reads_in, qpos, rpos; rewrite ?flat_snoc; cbn [ev_begun ev_takes ev_gens ev_reads]; rewrite ?app_nil_r; try assumption.
    + rewrite firstn_keep by exact Lt. exact A.
    + rewrite Mq, firstn_keep by (rewrite mades_begun, length_map; exact Lt). exact B.
    + apply Forall_app. split; [exact H|]. constructor; [exact Ce|constructor].
    + rewrite Mg. exact J.
    + unfold c_owner in *. cbn [kapply c_sent c_wait]. rewrite !length_app. cbn [length]. rewrite <- K. lia.
  - (* a response read *)
    clear Same. pose proof (kept_le_reads _ _ _ Kp) as Lr. pose proof Kp as [A B C D E F G H I J K]. destruct Fa as (-> & -> & Le & q & os & W & ->).
    destruct Oc as ((_ & q0 & os0 & ck & W0 & Cs & _) & _). rewrite W in W0. injection W0 as <- <-.
    destruct (client_front _ _ _ _ _ _ R J) as (z & Tz). set (n := length (reads_in t)) in *.
    destruct (nth_error (gens t) n) as [g|] eqn:Ng.
    2:{ exfalso. apply nth_error_None in Ng. rewrite mades_gens, skipn_all2 in Tz by (rewrite length_map; exact Ng). cbn in Tz. symmetry in Tz. apply app_eq_nil in Tz as [Tz _].
        destruct (client_takes_read _ _ _ _ _ _ _ Cs) as (u & Eu & Nu). rewrite Tz in Eu. symmetry in Eu. apply app_eq_nil in Eu as [Eu _]. contradiction. }
    pose proof (nth_error_In _ _ Ng) as Ig. pose proof (proj1 (Forall_forall _ _) G _ Ig) as (Tr & S1 & S2).
    destruct (proj2 Fr0 _ Ig) as (kk & U). pose proof (E _ Ig) as Lg. pose proof (F _ _ Ng) as Eg. rewrite <- K in Eg.
    assert (Em : M (ri_group g) = req_method q).
    { destruct (nth_error (takes t) (ri_group g)) as [x|] eqn:Nx; [|apply nth_error_None in Nx; lia]. pose proof (proj1 Fr0 _ (nth_error_In _ _ Nx)) as Em.
      rewrite A, nth_error_map, nth_firstn in Nx by exact Lg. destruct (nth_error (begun t) (ri_group g)) as [y|] eqn:Ny; [|discriminate Nx]. injection Nx as <-.
      destruct (begun_back _ _ _ _ _ _ _ R Ny) as [Ns En]. cbn in Em. rewrite En in Em. rewrite <- Em. f_equal.
      destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (Rk & _). destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv c) Rk)) as (dn & Ed).
      rewrite Eg, (owner_at _ _ Ed), Ed, W, nth_error_app2, Nat.sub_diag in Ns by lia. injection Ns as ->. reflexivity. }
    rewrite Em in U. destruct (read_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R Ng Tz Tr U Cs) as (-> & Ei).
    assert (P : ri_at g = kpos k) by (rewrite J; change (ri_at g) with (mi_at (IRsp g)); rewrite (tiles_nth 0 _ n (IRsp g) (proj1 (mades_tile ToClient _ _ _ _ R))); [reflexivity|rewrite mades_gens, nth_error_map, Ng; reflexivity]).
    assert (Lc : length (c_in k) = length (c_all k) - kpos k).
    { destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (Rk & _). destruct (ki_suffix _ _ (krun_inv _ _ _ (cfresh_inv c) Rk)) as (v & Ev). unfold kpos. rewrite Ev, length_app. lia. }
    pose proof (f_equal (@length _) Ei) as Ll. rewrite length_app, length_skipn in Ll.
    assert (Le2 : e - kpos k = length (ri_text g)) by lia.
    assert (Re : mkReading (c_owner k) (ri_rsp g) (kpos k) e (is_final q (ri_rsp g)) = readof g) by (unfold readof; rewrite Eg, P, (fin_client _ q S1 S2); f_equal; lia).
    assert (Mk : forall w, mades w (t ++ [XcRead (c_owner k) (ri_rsp g) (kpos k) e (is_final q (ri_rsp g)) m]) = mades w t) by (intros w; unfold mades; rewrite flat_snoc; destruct w; apply app_nil_r).
    assert (Rr : reads_in (t ++ [XcRead (c_owner k) (ri_rsp g) (kpos k) e (is_final q (ri_rsp g)) m]) = reads_in t ++ [readof g]) by (unfold reads_in; rewrite flat_snoc; cbn [ev_reads]; rewrite Re; reflexivity).
    assert (Gs : gens (t ++ [XcRead (c_owner k) (ri_rsp g) (kpos k) e (is_final q (ri_rsp g)) m]) = gens t) by (unfold gens; rewrite flat_snoc; apply app_nil_r).
    unfold qpos, rpos in *. constructor; unfold qpos, rpos; rewrite ?Mk, ?Rr, ?Gs; try assumption; try (unfold begun, takes in *; rewrite !flat_snoc; cbn [ev_begun ev_takes]; rewrite !app_nil_r; assumption).
    + rewrite length_app. cbn [length]. rewrite Nat.add_1_r; fold n; rewrite (firstn_more _ _ _ Ng), map_app, <- I. reflexivity.
    + rewrite length_app. cbn [length]. rewrite Nat.add_1_r; fold n; rewrite (firstn_more _ _ (IRsp g)) by (rewrite mades_gens, nth_error_map, Ng; reflexivity).
      rewrite texts_app, length_app. fold n. rewrite <- J. unfold texts. cbn [map concat mi_text]. rewrite app_nil_r. unfold kpos at 1. cbn [kapply c_all c_in]. rewrite length_skipn, Le2. lia.
    + rewrite length_app. cbn [length]. rewrite Nat.add_1_r; fold n; rewrite (firstn_more _ _ _ Ng), fins_app. fold n. rewrite <- K. unfold fins. cbn [filter].
      rewrite (fin_client _ q S1 S2). unfold c_owner. cbn [kapply c_sent c_wait]. rewrite W.
      assert (Lw : S (length os) <= length (c_sent k)).
      { destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (Rk & _). destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv c) Rk)) as (dn & Ed). rewrite Ed, W, length_app. cbn. lia. }
      destruct (fin_g g); cbn [tl length]; lia.
  - (* a request taken *)
    clear Same. destruct Ce as (q & ->). pose proof (kept_le_takes _ _ _ Kp) as Lt. pose proof Kp as [A B C D E F G H I J K]. destruct Fa as (-> & -> & Le).
    destruct Oc as ((_ & Rd & _) & _). destruct (server_front _ _ _ _ _ _ R B) as (z & Tz). set (n := length (takes t)) in *.
    assert (Rq : exists c0, Req lenient_req (s_in s) q (skipn (e - spos s) (s_in s)) c0) by (inversion Rd; subst; eauto). destruct Rq as (c0 & Rq).
    destruct (nth_error (begun t) n) as [x|] eqn:Nx.
    2:{ exfalso. apply nth_error_None in Nx. rewrite mades_begun, skipn_all2 in Tz by (rewrite length_map; exact Nx). cbn in Tz. symmetry in Tz. apply app_eq_nil in Tz as [Tz _].
        apply req_octets in Rq as (u & Eu & Nu & _). rewrite Tz in Eu. symmetry in Eu. apply app_eq_nil in Eu as [Eu _]. contradiction. }
    pose proof (proj1 (Forall_forall _ _) H _ (nth_error_In _ _ Nx)) as Tr. cbn beta in Tr.
    destruct (take_next _ _ _ _ _ _ _ _ _ _ _ R Nx Tz Tr Rq) as (-> & Ei).
    assert (P : qi_at x = spos s) by (rewrite B; change (qi_at x) with (mi_at (IReq x)); rewrite (tiles_nth 0 _ n (IReq x) (proj1 (mades_tile ToServer _ _ _ _ R))); [reflexivity|rewrite mades_begun, nth_error_map, Nx; reflexivity]).
    assert (Ls : length (s_in s) = length (s_all s) - spos s).
    { destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & Rs & _). destruct (srun_suffix _ _ Rs) as (v & Ev). unfold spos. rewrite Ev, length_app. lia. }
    pose proof (f_equal (@length _) Ei) as Ll. rewrite length_app, length_skipn in Ll.
    assert (Le2 : e - spos s = length (qi_text x)) by lia.
    assert (En : length (s_log s) = qi_num x) by (rewrite <- (proj1 (takes_log _ _ _ _ _ R)), length_map; symmetry; exact (proj2 (begun_back _ _ _ _ _ _ _ R Nx))).
    set (ev := XsTake (length (s_log s)) (Took (qi_req x)) (spos s) e m due).
    assert (Rt : takes (t ++ [ev]) = takes t ++ [took x]) by (unfold takes; rewrite flat_snoc; cbn [ev_takes ev]; unfold took; rewrite En, P; do 3 f_equal; lia).
    assert (Mk : forall w, mades w (t ++ [ev]) = mades w t) by (intros w; unfold mades; rewrite flat_snoc; destruct w; apply app_nil_r).
    assert (Bs : begun (t ++ [ev]) = begun t) by (unfold begun; rewrite flat_snoc; apply app_nil_r).
    assert (Gs : gens (t ++ [ev]) = gens t) by (unfold gens; rewrite flat_snoc; apply app_nil_r).
    assert (Is : reads_in (t ++ [ev]) = reads_in t) by (unfold reads_in; rewrite flat_snoc; apply app_nil_r).
    unfold qpos, rpos in *. constructor; unfold qpos, rpos; rewrite ?Mk, ?Rt, ?Gs, ?Bs, ?Is; try assumption.
    + rewrite length_app. cbn [length]. rewrite Nat.add_1_r; fold n; rewrite (firstn_more _ _ _ Nx), map_app, <- A. reflexivity.
    + rewrite length_app. cbn [length]. rewrite Nat.add_1_r; fold n; rewrite (firstn_more _ _ (IReq x)) by (rewrite mades_begun, nth_error_map, Nx; reflexivity).
      rewrite texts_app, length_app. fold n. rewrite <- B. unfold texts. cbn [map concat mi_text]. rewrite app_nil_r. unfold spos at 1. cbn [sapply s_all s_in ev]. rewrite length_skipn, Le2. lia.
    + intros g Ig. rewrite length_app. specialize (E g Ig). lia.
  - (* a group answered *)
    clear Same. pose proof (kept_le_reads _ _ _ Kp) as Lr. pose proof Kp as [A B C D E F G H I J K]. destruct Fa as (_ & -> & Eg & en & Ne & _).
    destruct Oc as ((_ & _ & a & kk & Na & Rp & _) & _). rewrite C in Rp. cbn [map app] in Rp.
    assert (Gr : forall g, In g gs -> ri_group g = s_done s) by (intros g Ig; rewrite Eg in Ig; exact (insts_group _ _ _ _ _ _ Ig)).
    assert (Sh : exists l r, news gs = l ++ [r] /\ Forall (fun r => interim (rsp_status r) = true) l /\ interim (rsp_status r) = false).
    { destruct a as [q|st m|m]; [destruct Rp as (dd & W); exact (wrote_last _ _ _ _ _ _ W)|destruct Rp as (r & dd & -> & _ & W); exact (wrote_last _ _ _ _ _ _ W)..]. }
    destruct Sh as (l & r & En & Fl & Fi).
    assert (Sg : exists gl g, gs = gl ++ [g] /\ Forall (fun g => fin_g g = false) gl /\ fin_g g = true).
    { unfold news in En. apply map_eq_app in En as (gl & gr & -> & <- & Er). destruct gr as [|g [|? ?]]; try discriminate Er. injection Er as <-. exists gl, g. split; [reflexivity|].
      apply Forall_app in Ce as [Cl Cg]. apply Forall_inv in Cg as (_ & S1 & S2). split; [|rewrite (fin_interim _ S1 S2), Fi; reflexivity].
      apply Forall_forall. intros y Iy. pose proof (proj1 (Forall_forall _ _) Cl _ Iy) as (_ & T1 & T2). rewrite (fin_interim _ T1 T2).
      rewrite (proj1 (Forall_forall _ _) Fl _ (in_map ri_rsp _ _ Iy)). reflexivity. }
    destruct Sg as (gl & g & Es & Fg & Ff).
    assert (F0 : fins gl = 0) by exact (fins_none _ Fg).
    assert (F1 : fins gs = 1) by (rewrite Es, fins_app, F0; unfold fins; cbn [filter]; rewrite Ff; reflexivity).
    set (ev := XsAnswer (s_done s) gs cl).
    assert (Gs : gens (t ++ [ev]) = gens t ++ gs) by (unfold gens; rewrite flat_snoc; reflexivity).
    assert (Mr : mades ToClient (t ++ [ev]) = mades ToClient t ++ map IRsp gs) by (unfold mades; rewrite flat_snoc; reflexivity).
    assert (Mq : mades ToServer (t ++ [ev]) = mades ToServer t) by (unfold mades; rewrite flat_snoc; apply app_nil_r).
    assert (Bs : begun (t ++ [ev]) = begun t) by (unfold begun; rewrite flat_snoc; apply app_nil_r).
    assert (Ts : takes (t ++ [ev]) = takes t) by (unfold takes; rewrite flat_snoc; apply app_nil_r).
    assert (Is : reads_in (t ++ [ev]) = reads_in t) by (unfold reads_in; rewrite flat_snoc; apply app_nil_r).
    unfold qpos, rpos in *. constructor; unfold qpos, rpos; rewrite ?Mr, ?Mq, ?Ts, ?Gs, ?Bs, ?Is; try assumption.
    + reflexivity.
    + rewrite fins_app, F1, <- D. cbn. lia.
    + intros x Ix. apply in_app_or in Ix as [Ix|Ix]; [exact (E _ Ix)|]. rewrite (Gr _ Ix). rewrite <- (length_map tk_entry), (proj1 (takes_log _ _ _ _ _ R)). apply nth_error_Some. congruence.
    + intros m x Nx. destruct (Nat.lt_ge_cases m (length (gens t))) as [L|L].
      * rewrite nth_error_app1 in Nx by exact L. rewrite firstn_keep by lia. exact (F _ _ Nx).
      * rewrite nth_error_app2 in Nx by exact L. rewrite (Gr _ (nth_error_In _ _ Nx)), firstn_app, fins_app, firstn_all2, <- D by exact L.
        assert (Lm : m - length (gens t) < length gs) by (apply nth_error_Some; congruence). rewrite Es, length_app in Lm. cbn [length] in Lm.
        rewrite Es, firstn_keep by lia. rewrite <- (firstn_skipn (m - length (gens t)) gl), fins_app in F0. lia.
    + apply Forall_app. split; assumption.
    + rewrite firstn_keep by exact Lr. exact I.
    + rewrite firstn_keep by (rewrite mades_gens, length_map; exact Lr). exact J.
    + rewrite firstn_keep by exact Lr. exact K.
Qed.
