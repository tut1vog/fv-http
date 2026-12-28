(** * HF-X-II, HFX13 to HFX17 (file HFXHops): who a response was made for,
      which one the intermediary took, and whom it reached

    On an execution of an intermediary ([HFXProxy.PRun]) with HTTP/1.1 on
    both sides, four relations, each read off the events of a different
    party:

    - [GeneratedFor c g j]: the server upstream generated the response [g]
      in answer to request [j] of connection [c];
    - [SelectedByProxy c g x]: the intermediary made the response [x] of
      the one it had read from the octets where [g] stands;
    - [DeliveredAs x i]: the client downstream read [x] from its octets
      and recorded it under its request [i];
    - [SentFor i c j]: the intermediary made request [j] of connection [c]
      of request [i] that it had received.

    No definition mentions another.  That [DeliveredAs x i] and
    [SentFor i c j] have the same [i] is a property that an execution may
    have or not ([HFXPairEx] has one of each kind).

    [SelectedByProxy c g x] finds [g] by its connection and its first octet
    and [DeliveredAs x i] finds [x] by its interval: neither says that such
    an instance was generated.  They are to be used with [GeneratedFor],
    and with [x] among the responses given ([SelectedByProxy] has that).
    [Paired] is the property to be proved of an intermediary, on top of
    these.

    - [sent_once]: a request upstream was sent for at most one request
      downstream;
    - [one_origin], [one_client]: the first two are functions of the
      octets: a response in hand has at most one origin, and what the
      client read has at most one generated instance;
    - [hold_begun]: a request in hand is one that the client began;
    - [arriving_read]: a response taken in hand by its header section is,
      if it is ever read whole, read for the same request and with that
      header section;
    - [cut_off], [never_answered], [shut_gives]: what a connection that
      ends leaves unfinished stays so (HFX17). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFInterleave HFXRun HFXInst HFXProxy.
Import ListNotations.

Set Default Goal Selector "!".

(** ** One connection: the generated responses lie apart *)
Lemma cut_full m ws us : Cut m ws us -> Forall (fun u => u <> []) us.
Proof.
  induction 1 as [|r u C|r u k ws us U _ IH]; constructor; auto.
  - destruct C as (? & ? & ? & ? & h & _ & E & Nh & _). rewrite E. destruct h; [destruct (Nh eq_refl)|discriminate].
  - exact (proj1 (U false)).
Qed.
Lemma insts_span i o a ws us g : length ws = length us -> In g (insts i o a ws us) -> a <= ri_at g /\ ri_at g + length (ri_text g) <= a + length (concat us) /\ In (ri_text g) us.
Proof.
  revert o a us. induction ws as [|r ws IH]; intros o a [|u us] L; try discriminate L; [intros []|]. cbn [insts concat]. rewrite length_app.
  intros [<-|I]; [cbn; split; [lia|split; [lia|auto]]|]. assert (L' : length ws = length us) by (cbn in L; lia). destruct (IH _ _ _ L' I) as (A & B & C). split; [lia|]. split; [lia|right; exact C].
Qed.
(** Before and after, no octet in common. *)
Definition Before (g g' : rinst) : Prop := ri_at g + length (ri_text g) <= ri_at g'.
Lemma insts_apart i o a ws us : length ws = length us -> ForallOrdPairs Before (insts i o a ws us).
Proof.
  revert o a us. induction ws as [|r ws IH]; intros o a [|u us] L; try discriminate L; [constructor|]. assert (L' : length ws = length us) by (cbn in L; lia).
  cbn [insts]. constructor; [|exact (IH _ _ _ L')]. apply Forall_forall. intros g I. unfold Before. cbn [ri_at ri_text]. exact (proj1 (insts_span _ _ _ _ _ _ L' I)).
Qed.
Lemma ordpairs_app {A : Type} (R : A -> A -> Prop) l m : ForallOrdPairs R l -> ForallOrdPairs R m -> (forall x y, In x l -> In y m -> R x y) -> ForallOrdPairs R (l ++ m).
Proof.
  induction 1 as [|x l Fx _ IH]; intros M H; [exact M|]. cbn [app]. constructor; [|apply IH; [exact M|intros ? ? ? ?; apply H; [right|]; assumption]].
  apply Forall_app. split; [exact Fx|]. apply Forall_forall. intros y I. exact (H _ _ (or_introl eq_refl) I).
Qed.
Lemma glay_apart gs Ts : (forall j ws us, nth_error gs j = Some ws -> nth_error Ts j = Some us -> length ws = length us) -> forall i a,
  ForallOrdPairs Before (glay i a gs Ts) /\ forall g, In g (glay i a gs Ts) -> a <= ri_at g.
Proof.
  revert Ts. induction gs as [|ws gs IH]; intros [|us Ts] H i a; cbn [glay]; try (split; [constructor|intros g []]; fail).
  assert (L : length ws = length us) by exact (H 0 _ _ eq_refl eq_refl). destruct (IH Ts (fun j => H (S j)) (S i) (a + length (concat us))) as [A B].
  split.
  - apply ordpairs_app; [exact (insts_apart _ _ _ _ _ L)|exact A|]. intros x y Ix Iy. unfold Before. pose proof (insts_span _ _ _ _ _ _ L Ix). pose proof (B _ Iy). lia.
  - intros g I. apply in_app_or in I as [I|I]; [exact (proj1 (insts_span _ _ _ _ _ _ L I))|pose proof (B _ I); lia].
Qed.
Lemma glay_text gs Ts : (forall j ws us, nth_error gs j = Some ws -> nth_error Ts j = Some us -> length ws = length us) -> forall i a g, In g (glay i a gs Ts) ->
  exists j ws us, nth_error gs j = Some ws /\ nth_error Ts j = Some us /\ In (ri_text g) us.
Proof.
  revert Ts. induction gs as [|ws gs IH]; intros [|us Ts] H i a g I; try contradiction I. cbn [glay] in I. apply in_app_or in I as [I|I].
  - exists 0, ws, us. split; [reflexivity|]. split; [reflexivity|]. exact (proj2 (proj2 (insts_span _ _ _ _ _ _ (H 0 _ _ eq_refl eq_refl) I))).
  - destruct (IH Ts (fun j => H (S j)) _ _ _ I) as (j & ws' & us' & X). exists (S j), ws', us'. exact X.
Qed.
Theorem gens_apart c d t b : XRun c d t b -> ForallOrdPairs Before (gens t) /\ forall g, In g (gens t) -> ri_text g <> [].
Proof.
  destruct b as [k s]. intros R. destruct (gens_layout _ _ _ _ _ R) as (Ts & _ & E & _ & C).
  assert (L : forall j ws us, nth_error (vgroups s) j = Some ws -> nth_error Ts j = Some us -> length ws = length us) by (intros j ws us A B; destruct (C _ _ _ A B) as (m & X & _); exact (cut_len _ _ _ X)).
  rewrite E. split; [exact (proj1 (glay_apart _ _ L 0 0))|]. intros g I. destruct (glay_text _ _ L _ _ _ I) as (j & ws & us & A & B & T).
  destruct (C _ _ _ A B) as (m & X & _). pose proof (cut_full _ _ _ X) as F. rewrite Forall_forall in F. exact (F _ T).
Qed.
(** Two generated responses that begin at one place are one. *)
Theorem gens_at c d t b g g' : XRun c d t b -> In g (gens t) -> In g' (gens t) -> ri_at g = ri_at g' -> g = g'.
Proof.
  intros R I I' E. destruct (gens_apart _ _ _ _ R) as [A N]. pose proof (N _ I) as Ng. pose proof (N _ I') as Ng'.
  destruct (ForallOrdPairs_In A _ _ I I') as [X|[X|X]]; [exact X|..]; exfalso; unfold Before in X; [destruct (ri_text g)|destruct (ri_text g')]; cbn [length] in X; try congruence; lia.
Qed.

Lemma glay_count gs Ts : (forall j ws us, nth_error gs j = Some ws -> nth_error Ts j = Some us -> length ws = length us) -> length gs = length Ts -> forall i a, length (glay i a gs Ts) = length (concat gs).
Proof.
  revert Ts. induction gs as [|ws gs IH]; intros [|us Ts] H L i a; try discriminate L; [reflexivity|]. cbn [glay concat]. rewrite !length_app, (IH Ts (fun j => H (S j))) by (cbn in L; lia). f_equal.
  pose proof (H 0 _ _ eq_refl eq_refl) as E. rewrite <- (length_map ri_rsp). fold (news (insts i 0 a ws us)). rewrite (insts_rsp _ _ _ _ _ E). reflexivity.
Qed.
Lemma gens_count c d t b : XRun c d t b -> length (gens t) = length (concat (vgroups (snd b))).
Proof.
  destruct b as [k s]. intros R. destruct (gens_layout _ _ _ _ _ R) as (Ts & L & E & _ & C). rewrite E. apply glay_count; [|exact L].
  intros j ws us A B. destruct (C _ _ _ A B) as (m & X & _). exact (cut_len _ _ _ X).
Qed.
Lemma begun_nth c d t k s i q : XRun c d t (k, s) -> nth_error (c_sent k) i = Some q -> exists x, nth_error (begun t) i = Some x /\ qi_num x = i /\ qi_req x = q.
Proof.
  intros R N. destruct (begun_sent _ _ _ _ _ R) as (us & L & E & _). rewrite E. clear E R.
  assert (X : forall qs us i0 a j, length qs = length us -> nth_error qs j = Some q -> exists x, nth_error (qinsts i0 a qs us) j = Some x /\ qi_num x = i0 + j /\ qi_req x = q).
  { induction qs as [|q0 qs IH]; intros [|u us0] i0 a [|j] L0 N0; try discriminate; cbn [qinsts nth_error] in *; [injection N0 as ->; eexists; split; [reflexivity|]; cbn; auto using Nat.add_0_r|].
    destruct (IH us0 (S i0) (a + length u) j ltac:(cbn in L0; lia) N0) as (x & A & B & C). exists x. split; [exact A|]. split; [lia|exact C]. }
  exact (X _ _ 0 0 _ L N).
Qed.
Lemma begun_back c d t k s j x : XRun c d t (k, s) -> nth_error (begun t) j = Some x -> nth_error (c_sent k) j = Some (qi_req x) /\ qi_num x = j.
Proof.
  intros R N. destruct (nth_error (c_sent k) j) as [q|] eqn:E.
  - destruct (begun_nth _ _ _ _ _ _ _ R E) as (x' & N' & A & B). rewrite N in N'. injection N' as <-. rewrite B. auto.
  - exfalso. destruct (begun_sent _ _ _ _ _ R) as (us & L & Eb & _). apply nth_error_None in E. rewrite Eb in N. apply (f_equal (fun o => match o with Some _ => true | None => false end)) in N.
    assert (Q : forall qs us i a, length qs = length us -> length (qinsts i a qs us) = length qs).
    { induction qs as [|q qs IH]; intros [|u us0] i a L0; try discriminate L0; [reflexivity|]. cbn. f_equal. apply IH. cbn in L0. lia. }
    rewrite (proj2 (nth_error_None _ _)) in N by (rewrite Q by exact L; exact E). discriminate N.
Qed.

(** ** The relations *)
Section Hops.
Variables (cd cu : ccfg) (sd su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Implicit Types (t : list (pev F)) (g : rinst).

Definition GeneratedFor t (c : nat) g (j : nat) : Prop := In g (gens (up_ev c t)) /\ ri_group g = j.
Definition SelectedByProxy t (c : nat) g (x : rinst) : Prop := exists k h, In (x, OfHand k) (gives t) /\ nth_error (picks t) k = Some h /\ h_conn h = c /\ h_at h = ri_at g.
Definition DeliveredAs t (x : rinst) (i : nat) : Prop := exists y, In y (reads_in (down_ev t)) /\ (rd_from y, rd_to y) = ri_span x /\ rd_owner y = i.
Definition SentFor t (i c j : nat) : Prop := exists (r : sending) k v, In r (sends t) /\ sd_conn r = c /\ qi_num (sd_inst r) = j /\ sd_src r = Some k /\ nth_error (holds t) k = Some (i, v).

Local Abbreviation Run := (PRun G cu su jfresh).

Theorem one_origin t s c g g' x k h : Run t s -> In g (gens (up_ev c t)) -> In g' (gens (up_ev c t)) ->
  nth_error (picks t) k = Some h -> In (x, OfHand k) (gives t) -> h_at h = ri_at g -> h_at h = ri_at g' -> g = g'.
Proof.
  intros R I I' _ _ E E'. destruct (nth_error (p_up s) c) as [b|] eqn:N.
  - exact (gens_at _ _ _ _ _ _ (proj1 (up_proj _ _ _ _ _ _ _ R) _ _ N) I I' ltac:(congruence)).
  - apply nth_error_None in N. rewrite (proj2 (up_proj _ _ _ _ _ _ _ R) _ N) in I. destruct I.
Qed.
Theorem one_client t s (x x' : rinst) y : Run t s -> In x (gens (down_ev t)) -> In x' (gens (down_ev t)) -> (rd_from y, rd_to y) = ri_span x -> (rd_from y, rd_to y) = ri_span x' -> x = x'.
Proof. intros R I I' E E'. apply (gens_at _ _ _ _ _ _ (h1_down _ _ _ _ _ _ _ R) I I'). rewrite E in E'. injection E' as E' _. exact E'. Qed.

(** A request upstream is made of one request in hand: so there is at most
    one request downstream that it was sent for. *)
Theorem sent_once t s c j i i' : Run t s -> SentFor t i c j -> SentFor t i' c j -> i = i'.
Proof.
  intros R (r & k & v & I & Ec & Ej & Es & N) (r' & k' & v' & I' & Ec' & Ej' & Es' & N').
  pose proof (sends_begun _ _ _ _ _ _ _ c R) as Eb.
  assert (P : forall y, In y (sends t) -> sd_conn y = c -> qi_num (sd_inst y) = j -> nth_error (filter (fun x => sd_conn x =? c) (sends t)) j = Some y).
  { intros y Iy Cy Jy. assert (If : In y (filter (fun x => sd_conn x =? c) (sends t))) by (apply filter_In; split; [exact Iy|apply Nat.eqb_eq; exact Cy]).
    apply In_nth_error in If as (n & Nn). pose proof (map_nth_error sd_inst _ _ Nn) as Nb. rewrite Eb in Nb.
    destruct (nth_error (p_up s) c) as [[kc sc]|] eqn:Nc.
    - pose proof (proj2 (begun_back _ _ _ _ _ _ _ (proj1 (up_proj _ _ _ _ _ _ _ R) _ _ Nc) Nb)) as En. rewrite Jy in En. subst n. exact Nn.
    - apply nth_error_None in Nc. rewrite (proj2 (up_proj _ _ _ _ _ _ _ R) _ Nc) in Nb. destruct n; discriminate Nb. }
  pose proof (P _ I Ec Ej) as A. rewrite (P _ I' Ec' Ej') in A. injection A as ->. congruence.
Qed.

(** What the two connections and the intermediary's own choice should give
    together: whoever gets a response is the one it was generated for.  It
    is no part of an execution. *)
Definition Paired t : Prop := forall c g j x i, GeneratedFor t c g j -> SelectedByProxy t c g x -> DeliveredAs t x i -> SentFor t i c j.

(** A response in hand was read for a request that was begun there. *)
Theorem pick_sent t s k h : Run t s -> nth_error (picks t) k = Some h -> exists x, nth_error (begun (up_ev (h_conn h) t)) (h_for h) = Some x /\ qi_num x = h_for h /\ qi_req x = h_req h.
Proof.
  intros R N. destruct (pick_cause _ _ _ _ _ _ _ _ _ R N) as (t1 & t2 & s1 & -> & _ & R1 & (k0 & s0 & Nc & Nq & _)).
  destruct (begun_nth _ _ _ _ _ _ _ (proj1 (up_proj _ _ _ _ _ _ _ R1) _ _ Nc) Nq) as (x & Nx & En & Eq). exists x.
  destruct (records_kept F t1 (PPick h :: t2)) as (_ & _ & _ & _ & _ & E). rewrite E. unfold begun in *. rewrite flat_map_app. split; [exact (nth_kept _ _ _ _ Nx)|auto].
Qed.

(** ** Requests in hand (HFX17) *)

(** A request in hand is one that the client began, with its method,
    target and version; also when only its header section was there. *)
Theorem hold_begun t s k i v : Run t s -> nth_error (holds t) k = Some (i, v) ->
  exists x, nth_error (begun (down_ev t)) i = Some x /\ qi_num x = i /\ same_start (qi_req x) (match v with Headed q | Whole q => q end).
Proof.
  intros R N. destruct (hold_cause _ _ _ _ _ _ _ _ _ _ R N) as (t1 & t2 & [d ups] & -> & _ & R1 & Sh). pose proof (h1_down _ _ _ _ _ _ _ R1) as D1. destruct d as [kd sd1]. cbn [p_dn] in *.
  assert (X : exists q0, nth_error (c_sent kd) i = Some q0 /\ same_start q0 (match v with Headed q | Whole q => q end)).
  { destruct v as [q|q]; cbn [f_shows h1_front shown snd] in Sh.
    - destruct Sh as [-> M]. exact (conn_head _ _ _ _ _ (xrun_jrun _ _ _ _ D1) M).
    - destruct (conn_requests _ _ _ _ _ _ (xrun_jrun _ _ _ _ D1) Sh) as (q0 & Nq & (A & B & C & _) & _). exists q0. split; [exact Nq|]. split; [exact A|split; [exact B|exact C]]. }
  destruct X as (q0 & Nq & S). destruct (begun_nth _ _ _ _ _ _ _ D1 Nq) as (x & Nx & En & Eq). exists x.
  destruct (records_kept F t1 (PHold i v :: t2)) as (_ & _ & _ & _ & E & _). rewrite E. unfold begun in *. rewrite flat_map_app. split; [exact (nth_kept _ _ _ _ Nx)|]. rewrite Eq. auto.
Qed.
End Hops.

(** ** A response in hand by its header section (HFX17) *)
Lemma read_facts c d b i r a e fin m b' : XStep c d b (XcRead i r a e fin m) b' ->
  i = c_owner (fst b) /\ a = kpos (fst b) /\ exists q os k0, c_wait (fst b) = q :: os /\ ClientSays (c_role c) (c_end (fst b)) (req_method q) (c_in (fst b)) (CRead r (skipn (e - a) (c_in (fst b))) k0).
Proof.
  destruct b as [k s]. intros (((_ & q & os & k0 & W & Cs & _) & _) & _ & Fa). cbn [xfacts fst snd] in *. destruct Fa as (-> & -> & _).
  split; [reflexivity|]. split; [reflexivity|]. exists q, os, k0. auto.
Qed.
Lemma skipped_some m x st x' : Skipped m x st x' -> length x' < length x.
Proof.
  intros (minor & rs & fs & x1 & b & tr & Hh & B & P). destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (v & -> & Nv & _).
  assert (Sk : Skipped m (v ++ x1) st x') by (exists minor, rs, fs, x1, b, tr; auto).
  assert (L : length x' <= length x1).
  { clear -B. remember CKeep as ck eqn:Ek. destruct B as [? _|? _ _|? _ _ _ _|? _ _ _ _ _|? ? ? ? f _ _ _ Bd]; try discriminate Ek; [lia|]. destruct (body_cut _ _ _ _ _ _ _ _ Bd) as (w & -> & _). rewrite length_app. lia. }
  rewrite length_app. destruct v; [congruence|cbn [length]; lia].
Qed.

(** Where the client stands only moves on; and while it stands, the
    request it reads for is the same, and its input only grows. *)
Definition Stands (k k' : cconn) : Prop :=
  kpos k < kpos k' \/ (kpos k' = kpos k /\ c_owner k' = c_owner k /\ Grows (c_sent k) (c_sent k') /\ exists y, c_in k' = c_in k ++ y).
Lemma kpos_cut k u x : (exists v, c_all k = v ++ c_in k) -> c_in k = u ++ x -> length (c_all k) - length x = kpos k + length u.
Proof. intros (v & E) Eu. unfold kpos. rewrite E, Eu, !length_app. lia. Qed.
Lemma stands_step c k0 k k' : KInv c k -> c_owner k0 < length (c_sent k0) -> KStep c k k' -> Stands k0 k -> Stands k0 k'.
Proof.
  intros KI Lt H S. pose proof (ki_suffix _ _ KI) as Sx. pose proof Sx as (v & Ev). assert (Le : length (c_in k) <= length (c_all k)) by (rewrite Ev, length_app; lia).
  assert (Mono : kpos k <= kpos k' /\ (kpos k' = kpos k -> c_wait k <> [] -> c_owner k' = c_owner k /\ exists y, c_in k' = c_in k ++ y)).
  { assert (N : c_in k = c_in k ++ []) by (symmetry; apply app_nil_r).
    destruct H as [y E G|e E Ne|q u cl M L Ee U Sa J|w u Rd L|q os r x' kk Rd Ew Cs Ff|q os r x' kk Rd Ew Cs Ff|q os st x' Rd Ew Cs Sk|n Rd Ew U N0|M|]; unfold kpos, c_owner in *; cbn [c_all c_in c_sent c_wait] in *;
      try (split; [lia|intros _ _; split; [reflexivity|eauto]]; fail).
    - rewrite !length_app. split; [lia|]. intros _ _. split; [reflexivity|eauto].
    - split; [lia|]. intros _ W. split; [|eauto]. destruct (ki_waits _ _ KI) as (dn & Ed). rewrite Ed, !length_app. cbn [length]. lia.
    - destruct (client_takes_read _ _ _ _ _ _ _ Cs) as (u & Eu & Nu). assert (length u > 0) by (destruct u; [congruence|cbn; lia]). rewrite Eu, length_app in *. split; [lia|]. intros X. exfalso. lia.
    - destruct (client_takes_read _ _ _ _ _ _ _ Cs) as (u & Eu & Nu). assert (length u > 0) by (destruct u; [congruence|cbn; lia]). rewrite Eu, length_app in *. split; [lia|]. intros X. exfalso. lia.
    - pose proof (skipped_some _ _ _ _ Sk). destruct (interim_up _ _); cbn [c_all c_in]; (split; [lia|]; intros X; exfalso; lia).
    - split; [cbn; lia|]. intros _ X. congruence. }
  destruct Mono as [M1 M2]. destruct S as [S|(P & O & Gr & y & Y)]; [left; lia|].
  destruct (Nat.eq_dec (kpos k') (kpos k)) as [E|E]; [|left; lia].
  assert (W : c_wait k <> []).
  { intros W. unfold c_owner in O at 1. rewrite W in O. cbn [length] in O. destruct Gr as (z & Gr). rewrite Gr, length_app in O. lia. }
  destruct (M2 E W) as (O' & y' & Y'). right. split; [congruence|]. split; [congruence|]. split; [exact (grows_trans _ _ _ Gr (kstep_grows _ _ _ H))|]. exists (y ++ y'). rewrite Y', Y, app_assoc. reflexivity.
Qed.
Lemma stands_run c d t t' b b' : XRun c d t b -> c_wait (fst b) <> [] -> XRun c d (t ++ t') b' -> Stands (fst b) (fst b').
Proof.
  intros R W R'. destruct (xrun_split _ _ _ _ _ R') as (b0 & R0 & J). rewrite (xrun_state _ _ _ _ R0), <- (xrun_state _ _ _ _ R) in J.
  destruct b as [k s]. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (Rk & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Rk) as KI. cbn [fst] in *.
  assert (Lt : c_owner k < length (c_sent k)).
  { destruct (ki_waits _ _ KI) as (dn & Ed). unfold c_owner. rewrite Ed, length_app. destruct (c_wait k); [congruence|cbn [length]; lia]. }
  induction (proj2 (jrun_srun _ _ _ _ J)) as [|k1 k2 Kr IH H]; cbn [fst] in *.
  - right. split; [reflexivity|]. split; [reflexivity|]. split; [apply grows_refl|exists []; symmetry; apply app_nil_r].
  - exact (stands_step _ _ _ _ (krun_inv _ _ _ KI Kr) Lt H IH).
Qed.

(** What the header section said, and who it was for, is so when the
    response is read. *)
Definition headed (hd : shead) (r : response) : Prop :=
  let '(minor, st, rs, fs) := hd in rsp_version r = (1, minor) /\ rsp_status r = st /\ rsp_reason r = rs /\ fs_sim fs (rsp_fields r).
Lemma reads_after c d t y b' : XRun c d t b' -> In y (reads_in t) -> exists t1 b1 m b2 t2, t = t1 ++ XcRead (rd_owner y) (rd_rsp y) (rd_from y) (rd_to y) (rd_final y) m :: t2 /\ XRun c d t1 b1 /\
  XStep c d b1 (XcRead (rd_owner y) (rd_rsp y) (rd_from y) (rd_to y) (rd_final y) m) b2.
Proof.
  induction 1 as [|t b e b2 R IH S]; [intros []|]. unfold reads_in in *. rewrite flat_snoc. intros I. apply in_app_or in I as [I|I].
  - destruct (IH I) as (t1 & b1 & m & b3 & t2 & -> & X). exists t1, b1, m, b3, (t2 ++ [e]). split; [rewrite <- app_assoc; reflexivity|exact X].
  - destruct e; cbn [ev_reads] in I; try contradiction I. destruct I as [<-|[]]. cbn [rd_owner rd_rsp rd_from rd_to rd_final]. eauto 10.
Qed.
Theorem arriving_read c d t t' b b' q hd y : XRun c d t b -> c_wait (fst b) <> [] -> nth_error (c_sent (fst b)) (c_owner (fst b)) = Some q -> RspPart (req_method q) (c_in (fst b)) hd [] ->
  XRun c d (t ++ t') b' -> In y (reads_in t') -> rd_from y = kpos (fst b) -> rd_owner y = c_owner (fst b) /\ headed hd (rd_rsp y).
Proof.
  intros R W Nq P R' I E. unfold reads_in in I. apply in_flat_map in I as (e & Ie & Iy). destruct e; try contradiction Iy. destruct Iy as [<-|[]]. cbn [rd_owner rd_rsp rd_from] in *. subst a.
  apply in_split in Ie as (t1 & t2 & ->).
  assert (X : exists b1 b2, XRun c d (t ++ t1) b1 /\ XStep c d b1 (XcRead i r (kpos (fst b)) e fin m) b2).
  { clear - R'. revert b' R'. induction t2 as [|x t2 IH] using rev_ind; intros b' R'.
    - rewrite app_assoc in R'. destruct (xrun_last _ _ _ _ _ R') as (b1 & R1 & S). eauto.
    - rewrite app_comm_cons, !app_assoc in R'. destruct (xrun_last _ _ _ _ _ R') as (b1 & R1 & _). rewrite <- !app_assoc in R1. exact (IH _ R1). }
  destruct X as (b1 & b2 & R1 & S). destruct (read_facts _ _ _ _ _ _ _ _ _ _ S) as (-> & Ek & q1 & os & k0 & Ew & Cs).
  destruct (stands_run _ _ _ _ _ _ R W R1) as [L|(_ & O & Gr & z & Z)]; [lia|]. split; [exact O|].
  assert (q1 = q) as ->.
  { destruct b1 as [k1 s1]. cbn [fst] in *. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R1)) as (Rk & _). destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv c) Rk)) as (dn & Ed).
    pose proof (owner_at _ _ Ed) as Eo. pose proof (grows_nth _ _ _ _ Gr Nq) as N1. rewrite <- O, Eo, Ed, nth_error_app2, Nat.sub_diag, Ew in N1 by lia. injection N1 as ->. reflexivity. }
  rewrite Z in Cs. inversion Cs as [r0 x0 c0 Rs| | | | |]; subst. destruct hd as [[[minor st] rs] fs]. destruct (rsp_part_final _ _ _ _ _ _ _ _ _ _ _ _ P Rs) as (A & B & C & D & _). cbn. auto.
Qed.

(** ** What a connection that ends leaves (HFX17) *)
Section Ends.
Variable F : front.
Variables (G : program F) (cu : ccfg) (su : scfg) (d0 : f_st F).
Implicit Types t : list (pev F).
Local Abbreviation Run := (PRun G cu su d0).

(** Connection [c] is closed, or switched, at the intermediary's end. *)
Definition UpOver t (c : nat) : Prop := exists b, XRun cu su (up_ev c t) b /\ (c_mode (fst b) = MClosed \/ c_mode (fst b) = MSwitched).
(** A response in hand that is not read to its end; a request with no
    final response. *)
Definition Unfinished t (h : hand) : Prop := forall y, In y (reads_in (up_ev (h_conn h) t)) -> rd_from y <> h_at h.
Definition Unanswered t (c j : nat) : Prop := forall y, In y (reads_in (up_ev c t)) -> rd_owner y = j -> rd_final y = false.

Theorem closed_reads t t' s c : UpOver t c -> Run (t ++ t') s -> reads_in (up_ev c (t ++ t')) = reads_in (up_ev c t) /\ begun (up_ev c (t ++ t')) = begun (up_ev c t).
Proof.
  intros (b & R & M) R'. destruct (up_proj _ _ _ _ _ _ _ R') as [P1 P2]. destruct (records_kept F t t') as (_ & _ & _ & _ & _ & E). rewrite E in *.
  destruct (nth_error (p_up s) c) as [b'|] eqn:N.
  - pose proof (P1 _ _ N) as X. rewrite E in X. destruct (over_rest _ _ _ _ _ _ R M X) as (A & B & _). split; [exact A|].
    destruct b as [k0 s0], b' as [k1 s1]. cbn [fst] in B. destruct (begun_sent _ _ _ _ _ R) as (u0 & L0 & E0 & _). destruct (begun_sent _ _ _ _ _ X) as (u1 & L1 & E1 & _).
    assert (Q : forall qs us i a, length qs = length us -> length (qinsts i a qs us) = length qs).
    { induction qs as [|q qs IH]; intros [|u us] i a L; try discriminate L; [reflexivity|]. cbn. f_equal. apply IH. cbn in L. lia. }
    unfold begun in *. rewrite prefix_events in *. apply (f_equal (@length _)) in E0, E1. rewrite Q in E0, E1 by assumption. rewrite length_app, E0, B in E1.
    destruct (flat_map ev_begun (up_ev c t')) as [|x l]; [apply app_nil_r|cbn in E1; lia].
  - apply nth_error_None in N. pose proof (P2 _ N) as X. rewrite E in X. apply app_eq_nil in X as [X _]. rewrite X in R. inversion R as [Q|l ? ? ? ? ? Q]; [subst b; destruct M; discriminate|destruct l; discriminate Q].
Qed.
(** A response that was being read when the connection was closed is never
    whole; a request that had no final response never gets one there. *)
Corollary cut_off t t' s h : UpOver t (h_conn h) -> Unfinished t h -> Run (t ++ t') s -> Unfinished (t ++ t') h.
Proof. intros O U R y. rewrite (proj1 (closed_reads _ _ _ _ O R)). apply U. Qed.
Corollary never_answered t t' s c j : UpOver t c -> Unanswered t c j -> Run (t ++ t') s -> Unanswered (t ++ t') c j.
Proof. intros O U R y. rewrite (proj1 (closed_reads _ _ _ _ O R)). apply U. Qed.
End Ends.

(** Once the intermediary has shut its writing side downstream, or
    switched, or closes after the last text, no response is generated:
    whatever it reads upstream or takes in hand has nobody to go to. *)
Lemma shut_step d s s' : SStep d s s' -> s_write s <> WOpen -> s_write s' <> WOpen /\ vgroups s' = vgroups s.
Proof. destruct 1; intros N; cbn [s_write] in *; try congruence; (split; [try exact N; discriminate|unfold vgroups; reflexivity]). Qed.
Lemma sums (a z g h : nat) : a + z = g + h -> a = g -> g = g + h -> z = 0.
Proof. lia. Qed.
Theorem shut_gives cd sd G cu su t t' b s : XRun cd sd (down_ev (F := h1_front cd sd) t) b -> s_write (snd b) <> WOpen ->
  PRun (F := h1_front cd sd) G cu su jfresh (t ++ t') s -> gives (t ++ t') = gives t.
Proof.
  intros R N R'. pose proof (h1_down _ _ _ _ _ _ _ R') as D. pose proof (h1_gives _ _ _ _ _ _ _ R') as Eg.
  destruct (records_kept (h1_front cd sd) t t') as (_ & _ & _ & E4 & E5 & _). rewrite E4, E5 in *.
  destruct (xrun_split _ _ _ _ _ D) as (b0 & R0 & J). rewrite (xrun_state _ _ _ _ R0), <- (xrun_state _ _ _ _ R) in J.
  assert (V : vgroups (snd (p_dn s)) = vgroups (snd b)).
  { pose proof (proj1 (jrun_srun _ _ _ _ J)) as S. clear - S N. assert (X : s_write (snd (p_dn s)) <> WOpen /\ vgroups (snd (p_dn s)) = vgroups (snd b)); [|exact (proj2 X)].
    induction S as [|s1 s2 _ [IH1 IH2] H]; [auto|]. destruct (shut_step _ _ _ H IH1). split; [assumption|congruence]. }
  assert (L : length (gens (down_ev t)) = length (gens (down_ev t ++ down_ev t'))) by (rewrite (gens_count _ _ _ _ R), (gens_count _ _ _ _ D), V; reflexivity).
  destruct (prun_app _ _ _ _ _ _ _ _ R') as (s0 & Rt). pose proof (h1_gives _ _ _ _ _ _ _ Rt) as Et.
  apply (f_equal (@length _)) in Eg, Et. rewrite length_map in Eg, Et. unfold gens in Eg, Et, L. rewrite flat_map_app in Eg, L. rewrite !length_app in Eg. rewrite length_app in L.
  assert (Z : length (gives t') = 0) by exact (sums _ _ _ _ Eg Et L). destruct (gives t'); [apply app_nil_r|discriminate Z].
Qed.
