(** * SD-2.0-V: the core, of what was done and of nothing else
      (SD2-44 to SD2-48)

    An execution of a gateway: events of any number of connections
    upstream, each by any rule for reading requests; what the gateway
    commits to and writes to the client; what the client files.  A
    response may be passed over, surplus octets thrown away and a request
    refused untouched: nothing is left out.

    - [Run_]: the executions.  [SafeE]: the conditions, each of the events
      ([TRBook], [TREnds]) or of what the gateway and the client did.  The
      octet machine of [TRGround] is not used.
    - [safe_right]: under [SafeE] the client files no octet of an origin's
      that rests on anything but its own request.
    - [safe_stays]: once it fails it fails for good.
    - [safe_core]: where [TRLine] has a history, [SafeE] is [CoreN] of
      it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXHops XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRFree TRServe TRServeStay TRReader TRStory TRMend QARead QAKeep TRLine TREnds TRBook.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** What is read off a history of wires *)
(** For which exchange the gateway sent its requests on connection [c]. *)
Definition wrote_for (c : nat) (a : act) : list nat := match a with Write i c' _ => if c' =? c then [i] else [] | _ => [] end.
Definition asked_on (c : nat) (h : hist) : list nat := flat_map (wrote_for c) (deeds h).
(** How far the gateway has read on a connection. *)
Definition reach (t : list xev) : nat := fold_left (fun p e => match e with XcRead _ _ _ z _ _ | XcSkip _ _ _ z _ _ | XcExtra _ z => z | _ => p end) t 0.
(** Octet [p] of the way back on [c] rests on requests for exchange [i],
    and on some. *)
Definition RestsFor (h : hist) (c p i : nat) : Prop := exists a n, nth_error (bk_back (book_of (wire c h))) p = Some (Some (a, n)) /\
  forall q, a <= q < a + Nat.max 1 n -> exists k, Of_req (wire c h) q k /\ nth_error (asked_on c h) k = Some i.
Record UpE (h : hist) : Prop := { ue_bound : forall c, BoundaryB (wire c h); ue_hop : forall c, HopB (wire c h); ue_level : forall c, Level (wire c h) }.

Section Safe.
Context {B : Type}.
Variable ref : nat -> list B -> option (bool * nat).
Local Abbreviation ev := (@ev B).
Definition PutsE (t : list ev) : Prop := forall i c x bs vs, In (EPut i (From c x) bs vs) t -> forall p, x <= p < x + len bs -> RestsFor (ups t) c p i.
Definition MadeE (t : list ev) : Prop := forall i o bs vs v, In (EPut i o bs vs) t -> In v vs -> exists y, nth_error (reads_in (wire (fst (cv_key v)) (ups t))) (snd (cv_key v)) = Some y /\ nth_error (asked_on (fst (cv_key v)) (ups t)) (rd_owner y) = Some i.
Definition NamedE (t : list ev) : Prop := forall i l c k, In (ECommit (Open i l (Some (c, k)))) t -> exists y, nth_error (reads_in (wire c (ups t))) k = Some y /\ nth_error (asked_on c (ups t)) (rd_owner y) = Some i /\ (l = true -> rd_final y = true).
Record SafeE (t : list ev) : Prop := {
  se_up : UpE (ups t); se_puts : PutsE t; se_made : MadeE t; se_named : NamedE t; se_living : Living (tale_of t); se_down : Consistent ref (story_of t) }.

(** ** Whose octets the client has *)
Definition from_of (e : ev) : list (nat * option (nat * nat)) := match e with EPut i o bs _ => map (fun q => (i, match o with From c x => Some (c, x + q) | Mine => None end)) (seq 0 (len bs)) | _ => [] end.
Definition whence (t : list ev) : list (nat * option (nat * nat)) := flat_map from_of t.
(** The client files under its request [j] an octet of an origin's that
    does not rest on a request sent for it. *)
Definition ForeignE (t : list ev) : Prop := exists k j f n p i c q, nth_error (files t) k = Some (j, f, n) /\ gone (firstn k (files t)) <= p < gone (firstn k (files t)) + n /\ nth_error (whence t) p = Some (i, Some (c, q)) /\ ~ RestsFor (ups t) c q j.
Lemma whence_owners t : map fst (whence t) = owners (story_of t).
Proof.
  unfold whence, owners, story_of. induction t as [|e t IH]; [reflexivity|]. cbn [map flat_map]. rewrite map_app, IH. f_equal. destruct e as [x|s|i o bs vs|j f n]; try reflexivity. cbn. rewrite map_map. cbn. rewrite map_const, length_seq. reflexivity.
Qed.
Lemma whence_put t : forall p i c q, nth_error (whence t) p = Some (i, Some (c, q)) -> exists x bs vs, In (EPut i (From c x) bs vs) t /\ x <= q < x + len bs.
Proof.
  intros p i c q E. apply nth_error_In in E. apply in_flat_map in E as (e & I & J). destruct e as [x|s|i0 o bs vs|j f n]; try destruct J. cbn in J. apply in_map_iff in J as (y & E & J). apply in_seq in J. destruct o as [c0 x|]; [|discriminate E]. injection E as <- <- <-. exists x, bs, vs. split; [exact I|lia].
Qed.
Theorem owned_right t : PutsE t -> Owned (story_of t) -> ~ ForeignE t.
Proof.
  intros P O (k & j & f & n & p & i & c & q & E & Lp & W & N). apply N. destruct (whence_put _ _ _ _ _ W) as (x & bs & vs & I & Lq). destruct (story_reads t) as (_ & Fi & _).
  assert (i = j) as <-; [|exact (P _ _ _ _ _ I _ Lq)]. apply (O k j f n p i); [now rewrite Fi|unfold from_; now rewrite Fi|]. rewrite <- whence_owners, nth_error_map, W. reflexivity.
Qed.
Theorem safe_right t : SafeE t -> ~ ForeignE t.
Proof. intros [_ P _ _ _ D]. apply (owned_right _ P). exact (proj1 (proj1 (consistent_iff ref _) D)). Qed.
End Safe.

Lemma source_more h h' v : SourceF h v -> SourceF (h ++ h') v.
Proof. unfold SourceF. destruct (cv_key v) as [c k]. intros (y & q & N & R & Z). exists y, q. rewrite wire_app. split; [unfold reads_in; rewrite flat_map_app; now apply nth_old|]. split; [now apply request_stays|exact Z]. Qed.

(** ** One connection *)
Section Wire.
Variables (r : rule) (cc : ccfg) (sc : scfg).
(** Where a header section is read there is something to read. *)
Hypothesis Rhead : forall v q, r_head r v q -> v_in v <> [].
(** *** What an account can still become *)
Lemma enter_back b e : exists z, bk_back (enter b e) = bk_back b ++ z.
Proof. destruct b as [i p g en w bk]. destruct e as [ | | | | | | | | | | |j x a z m due| | | | | | | | | ]; try (exists []; symmetry; apply app_nil_r); try (eexists; reflexivity). cbn [enter]. destruct w; [|destruct (p <? z); [|destruct (_ && _)]]; exists []; symmetry; apply app_nil_r. Qed.
Lemma back_more t t' : exists z, bk_back (book_of (t ++ t')) = bk_back (book_of t) ++ z.
Proof. induction t' as [|e t' (z & IH)] using rev_ind; [exists []; now rewrite !app_nil_r|]. rewrite app_assoc, book_snoc. destruct (enter_back (book_of (t ++ t')) e) as (z' & ->). rewrite IH, <- app_assoc. eauto. Qed.
Definition in_reach (b : book) (x : nat * nat) : Prop := fst x + Nat.max 1 (snd x) <= bk_in b.
Record Sound (t : list xev) (b : cconn * sconn) : Prop := {
  sd_len : len (bk_back (book_of t)) = len (s_out (snd b)) + len (s_left (snd b));
  sd_in : bk_in (book_of t) = len (s_all (snd b)); sd_pos : bk_pos (book_of t) = spos (snd b); sd_le : len (s_in (snd b)) <= len (s_all (snd b));
  sd_got : forall a n f, In (a, n, f) (bk_got (book_of t)) -> in_reach (book_of t) (a, n);
  sd_back : forall a n, In (Some (a, n)) (bk_back (book_of t)) -> in_reach (book_of t) (a, n);
  sd_at : bk_at (book_of t) = true -> exists l, bk_got (book_of t) = l ++ [(bk_pos (book_of t), 0, false)] }.
Lemma told_len b o gs : len (told_ b o gs) = len (text_of gs).
Proof. unfold told_, text_of. induction gs as [|g gs IH]; [reflexivity|]. cbn. now rewrite !length_app, repeat_length, IH. Qed.
Lemma told_in b o gs a n : In (Some (a, n)) (told_ b o gs) -> exists f, In (a, n, f) (bk_got b).
Proof. intros I. apply in_flat_map in I as (g & _ & I). apply repeat_spec in I. destruct o as [j|]; [|discriminate I]. cbn in I. destruct (nth_error (bk_got b) j) as [[[a' n'] f]|] eqn:E; [|discriminate I]. injection I as -> ->. exists f. exact (nth_error_In _ _ E). Qed.
Lemma removelast_in {A} (l : list A) x : In x (removelast l) -> In x l.
Proof. induction l as [|y [|z l] IH]; [auto|intros []|]. intros [->|I]; [now left|right; exact (IH I)]. Qed.
Theorem sound t b : QARead.Run r cc sc t b -> Sound t b.
Proof.
  induction 1 as [|t b e b' R [L0 L1 L2 L3 L4 L5 L6] S]; [constructor; first [reflexivity|apply Nat.le_refl|discriminate|intros * []]|]. destruct S as (A & -> & Fa). destruct b as [k v]. cbn [xapply fst snd] in *.
  destruct (book_of t) as [i p g en w bk] eqn:Bt. cbn [bk_in bk_pos bk_got bk_at bk_back] in *. unfold in_reach in *. cbn [bk_in fst snd] in *.
  assert (Plain : enter (Bk i p g en w bk) e = Bk i p g en w bk -> len (s_out (sapply e v)) + len (s_left (sapply e v)) = len (s_out v) + len (s_left v) -> s_all (sapply e v) = s_all v -> s_in (sapply e v) = s_in v -> Sound (t ++ [e]) (kapply e k, sapply e v)).
  { intros E E1 E2 E3. constructor; rewrite ?book_snoc, ?Bt, ?E; cbn [snd bk_in bk_pos bk_got bk_at bk_back]; unfold in_reach, spos in *; rewrite ?E1, ?E2, ?E3; auto. }
  assert (Said : forall o gs, enter (Bk i p g en w bk) e = Bk i p g en w (bk ++ told_ (Bk i p g en w bk) o gs) -> s_left v = [] -> s_out (sapply e v) = s_out v -> s_left (sapply e v) = text_of gs -> s_all (sapply e v) = s_all v -> s_in (sapply e v) = s_in v -> Sound (t ++ [e]) (kapply e k, sapply e v)).
  { intros o gs E Lf E0 E1 E2 E3. constructor; rewrite ?book_snoc, ?Bt, ?E; cbn [snd bk_in bk_pos bk_got bk_at bk_back]; unfold in_reach, spos in *; rewrite ?E0, ?E1, ?E2, ?E3; auto.
    - rewrite length_app, L0, Lf, told_len. cbn. lia.
    - intros a n I. apply in_app_or in I as [I|I]; [exact (L5 _ _ I)|]. apply told_in in I as (f & I). exact (L4 _ _ _ I). }
  destruct e as [y|e|j q y a|y|j r0 a z fin m|j st a z fin m|a z| | |y|e|j x a z m due|j q|j q|a z m|j gs cl|j gs|x cl|y| |]; try (apply Plain; reflexivity).
  - (* octets come in *)
    constructor; rewrite ?book_snoc, ?Bt; cbn [snd xapply enter sapply s_all s_in s_out s_left bk_in bk_pos bk_got bk_at bk_back]; unfold in_reach, spos in *; cbn [bk_in fst snd s_all s_in]; rewrite ?length_app; try assumption; try lia.
    + intros a n f I. specialize (L4 _ _ _ I). lia.
    + intros a n I. specialize (L5 _ _ I). lia.
  - (* taken *)
    cbn in Fa. destruct Fa as (_ & Ea & Le). rewrite <- L2 in Ea. subst a.
    assert (Go : forall g' en' w', enter (Bk i p g en w bk) (XsTake j x p z m due) = Bk i z g' en' w' bk -> (forall a n f, In (a, n, f) g' -> In (a, n, f) g \/ a + Nat.max 1 n <= i) -> (w' = true -> exists l, g' = l ++ [(z, 0, false)]) -> Sound (t ++ [XsTake j x p z m due]) (k, sapply (XsTake j x p z m due) v)).
    { intros g' en' w' E H1 H2. constructor; rewrite ?book_snoc, ?Bt, ?E; cbn [snd sapply s_all s_in s_out s_left bk_in bk_pos bk_got bk_at bk_back]; unfold in_reach, spos in *; cbn [bk_in fst snd s_all s_in]; rewrite ?length_skipn; auto; try lia. intros a n f I. destruct (H1 _ _ _ I) as [J|J]; [exact (L4 _ _ _ J)|exact J]. }
    cbn [kapply]. destruct w.
    + destruct (L6 eq_refl) as (l & El). apply (Go (removelast g ++ [(p, z - p, took x)]) (en ++ [Some (len g - 1)]) false); [reflexivity| |discriminate]. intros a n f I. apply in_app_or in I as [I|[[= <- <- _]|[]]]; [left; now apply removelast_in|right]. assert (p + Nat.max 1 0 <= i) by (apply (L4 p 0 false); rewrite El; apply in_elt). change (Nat.max 1 0) with 1 in *. rewrite L1 in *. lia.
    + destruct (p <? z) eqn:Z.
      * apply (Go (g ++ [(p, z - p, took x)]) (en ++ [Some (len g)]) false); [cbn [enter]; now rewrite Z| |discriminate]. intros a n f I. apply in_app_or in I as [I|[[= <- <- _]|[]]]; [now left|right]. apply Nat.ltb_lt in Z. lia.
      * destruct (refused x && (p <? i)) eqn:W.
        -- apply (Go (g ++ [(p, 0, false)]) (en ++ [Some (len g)]) true); [cbn [enter]; now rewrite Z, W| |].
          ++ intros a n f I. apply in_app_or in I as [I|[[= <- <- _]|[]]]; [now left|right]. apply andb_true_iff in W as [_ W]. apply Nat.ltb_lt in W. change (Nat.max 1 0) with 1. lia.
          ++ intros _. apply Nat.ltb_ge in Z. exists g. do 4 f_equal. lia.
        -- apply (Go g (en ++ [None]) false); [cbn [enter]; now rewrite Z, W|auto|discriminate].
  - (* a header section *)
    unfold Asks, SAsks in A. cbn in A. destruct A as ((_ & T) & _). apply Rhead in T. cbn [view v_in] in T.
    constructor; rewrite ?book_snoc, ?Bt; cbn [snd xapply enter sapply s_all s_in s_out s_left bk_in bk_pos bk_got bk_at bk_back]; unfold in_reach, spos in *; cbn [bk_in fst snd s_all s_in]; auto; [|eauto].
    intros a n f I. apply in_app_or in I as [I|[[= <- <- _]|[]]]; [exact (L4 _ _ _ I)|]. change (Nat.max 1 0) with 1. destruct (s_in v); [now destruct T|cbn in *; lia].
  - (* passed over *)
    cbn in Fa. destruct Fa as (Ea & Le & _). rewrite <- L2 in Ea. subst a. constructor; rewrite ?book_snoc, ?Bt; cbn [snd xapply enter sapply s_all s_in s_out s_left bk_in bk_pos bk_got bk_at bk_back]; unfold in_reach, spos in *; cbn [bk_in fst snd s_all s_in]; rewrite ?length_skipn; auto; try lia.
    intros W. apply andb_true_iff in W as [W1 W2]. destruct (L6 W1) as (l & ->). exists l. apply negb_true_iff, Nat.ltb_ge in W2. do 4 f_equal. lia.
  - cbn in Fa. apply (Said (nth j en None) gs); try reflexivity. apply Fa.
  - cbn in Fa. apply (Said (nth j en None) gs); try reflexivity. apply Fa.
  - cbn in Fa. apply (Said (Some (len g - 1)) [x]); try reflexivity; [apply Fa|]. cbn. unfold text_of. cbn. now rewrite app_nil_r.
  - cbn in Fa. destruct Fa as (u & Lf). apply Plain; try reflexivity. cbn. rewrite Lf, skipn_app, skipn_all, Nat.sub_diag, !length_app. cbn. lia.
Qed.

(** *** What is wrong stays wrong *)
Lemma whole_front t t' b' : QARead.Run r cc sc (t ++ t') b' -> exists b, QARead.Run r cc sc t b.
Proof. revert b'. induction t' as [|e t' IH] using rev_ind; intros b' R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. destruct (QAKeep.run_last _ _ _ _ _ _ R) as (b0 & R0 & _). eauto. Qed.
Lemma in_sent t b : QARead.Run r cc sc t b -> bk_in (book_of t) <= list_sum (map (fun y => len (qi_text y)) (begun t)).
Proof.
  intros R. rewrite <- (proj1 (begun_place _ _ _ _ _ R)), (sd_in _ _ (sound _ _ R)). pose proof (QAKeep.ins_begin _ _ _ ToServer _ _ R) as G. pose proof (QAKeep.state_ins _ _ _ ToServer _ _ R) as E1. pose proof (QAKeep.state_outs _ _ _ ToServer _ _ R) as E2. cbn in E1, E2. rewrite <- E1, <- E2 in G. destruct G as (z & ->). rewrite length_app. lia.
Qed.
Lemma begun_app t t' : begun (t ++ t') = begun t ++ begun t'.
Proof. apply flat_map_app. Qed.
Lemma early_req t t' b' q i : QARead.Run r cc sc (t ++ t') b' -> q < bk_in (book_of t) -> Of_req (t ++ t') q i -> Of_req t q i.
Proof.
  intros R L (y & E & Q). destruct (whole_front _ _ _ R) as (b & R0). pose proof (in_sent _ _ R0) as In_. destruct (proj2 (begun_place _ _ _ _ _ R) _ _ E) as (_ & At & _). exists y. split; [|exact Q]. rewrite begun_app in E, At.
  destruct (Nat.lt_ge_cases i (len (begun t))) as [Li|Li]; [now rewrite nth_error_app1 in E|]. exfalso. rewrite firstn_app, (firstn_all2 _ Li), map_app, list_sum_app in At. lia.
Qed.
Lemma got_more t e b : QARead.Run r cc sc t b -> forall a n f, In (a, n, f) (bk_got (book_of t)) -> In (a, n, f) (bk_got (book_of (t ++ [e]))) \/ n = 0 /\ f = false /\ exists n' f', In (a, n', f') (bk_got (book_of (t ++ [e]))).
Proof.
  intros R a n f I. pose proof (sd_at _ _ (sound _ _ R)) as At. rewrite book_snoc. destruct (book_of t) as [i p g en w bk]. cbn [bk_got bk_at bk_pos] in *. destruct e as [ | | | | | | | | | | |j x a0 z m due| | | | | | | | | ]; try (left; exact I); [|left; cbn; apply in_or_app; now left]. cbn [enter]. destruct w.
  - destruct (At eq_refl) as (l & ->). rewrite removelast_last. cbn [bk_got]. apply in_app_or in I as [I|[[= <- <- <-]|[]]]; [left; apply in_or_app; now left|]. right. split; [reflexivity|]. split; [reflexivity|]. exists (z - p), (took x). apply in_elt.
  - left. destruct (p <? z); [|destruct (_ && _)]; cbn [bk_got]; try exact I; apply in_or_app; now left.
Qed.
Lemma got_later t t' b' : QARead.Run r cc sc (t ++ t') b' -> forall a n f, In (a, n, f) (bk_got (book_of t)) -> In (a, n, f) (bk_got (book_of (t ++ t'))) \/ n = 0 /\ f = false /\ exists n' f', In (a, n', f') (bk_got (book_of (t ++ t'))).
Proof.
  revert b'. induction t' as [|e t' IH] using rev_ind; intros b' R a n f I; [rewrite app_nil_r; now left|]. rewrite app_assoc in *. destruct (QAKeep.run_last _ _ _ _ _ _ R) as (b0 & R0 & _). destruct (IH _ R0 _ _ _ I) as [J|(-> & -> & n' & f' & J)].
  - exact (got_more _ _ _ R0 _ _ _ J).
  - right. split; [reflexivity|]. split; [reflexivity|]. destruct (got_more _ e _ R0 _ _ _ J) as [K|(_ & _ & K)]; eauto.
Qed.
Theorem boundary_back t t' b' : QARead.Run r cc sc (t ++ t') b' -> BoundaryB (t ++ t') -> BoundaryB t.
Proof.
  intros R H a n f I. destruct (whole_front _ _ _ R) as (b & R0). pose proof (sd_got _ _ (sound _ _ R0) _ _ _ I) as Q. unfold in_reach in Q. cbn [fst snd] in Q.
  assert (G : exists y, In y (begun (t ++ t')) /\ qi_at y = a /\ n <= len (qi_text y) /\ (f = true -> n = len (qi_text y))).
  { destruct (got_later _ _ _ R _ _ _ I) as [J|(-> & -> & n' & f' & J)]; [exact (H _ _ _ J)|]. destruct (H _ _ _ J) as (y & Y & At & _). exists y. split; [exact Y|]. split; [exact At|]. split; [lia|discriminate]. }
  destruct G as (y & Y & At & G). apply In_nth_error in Y as (j & Y). destruct (proj2 (begun_place _ _ _ _ _ R) _ _ Y) as (_ & _ & Ps). destruct (early_req _ _ _ a j R ltac:(lia) ltac:(exists y; split; [exact Y|lia])) as (y' & Y' & _).
  assert (y' = y) as -> by (rewrite begun_app, nth_error_app1 in Y by (apply nth_error_Some; congruence); congruence). exists y. split; [exact (nth_error_In _ _ Y')|auto].
Qed.
Lemma reach_all t b : QARead.Run r cc sc t b -> reach t <= len (c_all (fst b)).
Proof.
  induction 1 as [|t b e b' R IH (_ & -> & Fa)]; [apply Nat.le_refl|]. unfold reach in *. rewrite fold_left_app. cbn [fold_left]. destruct b as [k v]. cbn [xapply fst snd] in *.
  destruct e; cbn [kapply c_all with_mode] in *; try exact IH; try (rewrite length_app; lia); cbn in Fa; lia.
Qed.
Lemma reach_far t b : QARead.Run r cc sc t b -> reach t <= len (bk_back (book_of t)) /\ forall i a z, In (i, a, z) (took_in t) -> z <= len (bk_back (book_of t)).
Proof.
  intros R. rewrite (sd_len _ _ (sound _ _ R)). pose proof (reach_all _ _ R) as L. pose proof (QAKeep.ins_begin _ _ _ ToClient _ _ R) as G. pose proof (QAKeep.state_ins _ _ _ ToClient _ _ R) as E1. pose proof (QAKeep.state_outs _ _ _ ToClient _ _ R) as E2. cbn in E1, E2. rewrite <- E1, <- E2 in G. destruct G as (x & G). apply (f_equal (@List.length _)) in G. rewrite length_app in G. split; [lia|].
  intros i a z I. assert (O : In (a, z) (overs ToClient t)). { unfold took_in, overs in *. apply in_flat_map in I as (e & I & J). apply in_flat_map. exists e. split; [exact I|]. destruct e; cbn in J |- *; try contradiction; destruct J as [[= <- <- <-]|[]]; now left. }
  pose proof (QAKeep.over_there _ _ _ _ _ _ _ _ R O) as [_ Z]. rewrite <- E1 in Z. lia.
Qed.
Lemma label_back t t' p o : p < len (bk_back (book_of t)) -> nth_error (bk_back (book_of (t ++ t'))) p = Some o -> nth_error (bk_back (book_of t)) p = Some o.
Proof. intros L E. destruct (back_more t t') as (z & Z). rewrite Z, nth_error_app1 in E by exact L. exact E. Qed.
Theorem hop_back t t' b' : QARead.Run r cc sc (t ++ t') b' -> HopB (t ++ t') -> HopB t.
Proof.
  intros R H i a z p I Lp. destruct (whole_front _ _ _ R) as (b & R0). pose proof (proj2 (reach_far _ _ R0) _ _ _ I) as Z. destruct (H i a z p) as (a0 & n & E & Al); [unfold took_in in *; rewrite flat_map_app; apply in_or_app; now left|exact Lp|].
  apply label_back in E; [|lia]. exists a0, n. split; [exact E|]. intros q Lq. pose proof (sd_back _ _ (sound _ _ R0) _ _ (nth_error_In _ _ E)) as Q. unfold in_reach in Q. cbn [fst snd] in Q. apply (early_req _ _ _ _ _ R); [lia|exact (Al _ Lq)].
Qed.
Theorem level_back t t' b' : QARead.Run r cc sc (t ++ t') b' -> Level (t ++ t') -> Level t.
Proof. intros R H. destruct (whole_front _ _ _ R) as (b & R0). apply (level_exact _ _ _ _ _ R0). intros N. apply (level_exact _ _ _ _ _ R) in H. exact (H (bad_switch_stays _ _ N)). Qed.
End Wire.

(** ** The executions *)
Section Runs.
Context {B U : Type}.
(** How the client files is left open here: [files_ t j f n] says that after
    [t] it may file [n] octets under [j]. *)
Variables (files_ : list (@ev B) -> nat -> bool -> nat -> Prop) (ref : nat -> list B -> option (bool * nat)) (u0 : U) (ustep : U -> turn -> U -> Prop).
Variables (r : rule) (cc : ccfg) (sc : scfg).
(** Each connection is one of HF-X with the rule [r], and the gateway says
    for whom it sends each request. *)
Hypothesis Uwire : forall u h, URun u0 ustep u h -> forall c, exists b, QARead.Run r cc sc (wire c h) b.
Hypothesis Uasks : forall u h, URun u0 ustep u h -> forall c, len (asked_on c h) = len (begun (wire c h)).
(** Where a header section is read there is something to read. *)
Hypothesis Rhead : forall v q, r_head r v q -> v_in v <> [].
Local Abbreviation ev := (@ev B).
Definition HeldE (h : hist) (o : origin) (n : nat) : Prop := match o with Mine => True | From c x => x + n <= reach (wire c h) end.
Inductive Run_ : list ev -> U -> Prop :=
| N_start : Run_ [] u0
| N_up t u x u' : Run_ t u -> ustep u x u' -> Run_ (t ++ [EUp x]) u'
| N_commit t u s : Run_ t u -> Run_ (t ++ [ECommit s]) u
| N_put t u i o bs vs : Run_ t u -> bs <> [] -> HeldE (ups t) o (len bs) -> (forall v, In v vs -> cv_to v = i /\ SourceF (ups t) v) -> Run_ (t ++ [EPut i o bs vs]) u
| N_file t u j f n : Run_ t u -> files_ t j f n -> Run_ (t ++ [EFile j f n]) u.
Lemma run_up t u : Run_ t u -> URun u0 ustep u (ups t).
Proof. induction 1; rewrite ?ups_app; cbn [ups flat_map app]; rewrite ?app_nil_r; [constructor|econstructor; eassumption|assumption..]. Qed.
Lemma run_front t t' u : Run_ (t ++ t') u -> exists u', Run_ t u'.
Proof. revert u. induction t' as [|e t' IH] using rev_ind; intros u X; [rewrite app_nil_r in X; eauto|]. rewrite app_assoc in X. remember ((t ++ t') ++ [e]) as z eqn:Z. destruct X; [now destruct (t ++ t')|..]; apply app_inj_tail in Z as [-> _]; eauto. Qed.

Lemma asked_app c h h' : asked_on c (h ++ h') = asked_on c h ++ asked_on c h'.
Proof. unfold asked_on. rewrite deeds_app. apply flat_map_app. Qed.
Lemma upstream_front h h' u : URun u0 ustep u (h ++ h') -> exists u', URun u0 ustep u' h.
Proof. revert u. induction h' as [|x h' IH] using rev_ind; intros u X; [rewrite app_nil_r in X; eauto|]. rewrite app_assoc in X. remember ((h ++ h') ++ [x]) as z eqn:Z. destruct X; [now destruct (h ++ h')|]. apply app_inj_tail in Z as [-> _]; eauto. Qed.
Theorem up_back h h' u : URun u0 ustep u (h ++ h') -> UpE (h ++ h') -> UpE h.
Proof. intros X [H1 H2 H3]. constructor; intros c; specialize (H1 c); specialize (H2 c); specialize (H3 c); destruct (Uwire _ _ X c) as (b & R); rewrite wire_app in *; [exact (boundary_back _ _ _ Rhead _ _ _ R H1)|exact (hop_back _ _ _ Rhead _ _ _ R H2)|exact (level_back _ _ _ _ _ _ R H3)]. Qed.
Lemma asked_back h h' u c k i : URun u0 ustep u (h ++ h') -> k < len (begun (wire c h)) -> nth_error (asked_on c (h ++ h')) k = Some i -> nth_error (asked_on c h) k = Some i.
Proof. intros X L E. destruct (upstream_front _ _ _ X) as (u' & X'). rewrite asked_app, nth_error_app1 in E by (rewrite (Uasks _ _ X' c); exact L). exact E. Qed.
Theorem rests_back h h' u c p i : URun u0 ustep u (h ++ h') -> p < len (bk_back (book_of (wire c h))) -> RestsFor (h ++ h') c p i -> RestsFor h c p i.
Proof.
  intros X L (a & n & E & Al). destruct (Uwire _ _ X c) as (b & R). destruct (upstream_front _ _ _ X) as (u' & X'). destruct (Uwire _ _ X' c) as (b0 & R0). rewrite wire_app in *. apply (label_back _ _ _ _ L) in E. exists a, n. split; [exact E|]. intros q Lq. destruct (Al _ Lq) as (k & Q & Ak).
  pose proof (sd_back _ _ (sound _ _ _ Rhead _ _ R0) _ _ (nth_error_In _ _ E)) as Z. unfold in_reach in Z. cbn [fst snd] in Z. apply (early_req _ _ _ Rhead _ _ _ _ _ R) in Q; [|lia]. exists k. split; [exact Q|]. apply (asked_back _ _ _ _ _ _ X); [|exact Ak]. destruct Q as (y & Y & _). apply nth_error_Some. congruence.
Qed.
Lemma put_far t u : Run_ t u -> forall i c x bs vs, In (EPut i (From c x) bs vs) t -> x + len bs <= len (bk_back (book_of (wire c (ups t)))).
Proof.
  assert (Gr : forall (t : list ev) e c, len (bk_back (book_of (wire c (ups t)))) <= len (bk_back (book_of (wire c (ups (t ++ [e])))))) by (intros t0 e c; rewrite ups_app, wire_app; destruct (back_more (wire c (ups t0)) (wire c (ups [e]))) as (z & ->); rewrite length_app; lia).
  induction 1 as [|t u x u' X IH St|t u s X IH|t u i o bs vs X IH N H V|t u j f n X IH P]; intros i0 c0 x0 b0 v0 I; [destruct I|..]; (apply in_app_or in I as [I|[I|[]]]; [eapply Nat.le_trans; [exact (IH _ _ _ _ _ I)|apply Gr]|]); try discriminate I. injection I as -> -> -> ->. cbn in H. destruct (Uwire _ _ (run_up _ _ X) c0) as (b & R). pose proof (proj1 (reach_far _ _ _ Rhead _ _ R)) as F. specialize (Gr t (EPut i0 (From c0 x0) b0 v0) c0). lia.
Qed.
Lemma put_made t u : Run_ t u -> forall i o bs vs v, In (EPut i o bs vs) t -> In v vs -> SourceF (ups t) v.
Proof.
  pose proof source_more as G.
  induction 1 as [|t u x u' X IH St|t u s X IH|t u i o bs vs X IH N H V|t u j f n X IH P]; intros i1 o1 b1 v1 v I J; [destruct I|..]; rewrite ups_app; (apply in_app_or in I as [I|[I|[]]]; [apply G; exact (IH _ _ _ _ _ I J)|]); try discriminate I. injection I as -> -> -> ->. apply G. exact (proj2 (V _ J)).
Qed.
(** A message that names a response names one that was read by then. *)
Definition Read_by (t : list ev) : Prop := forall i l c k, In (ECommit (Open i l (Some (c, k)))) t -> exists y q, nth_error (reads_in (wire c (ups t))) k = Some y /\ request_at (wire c (ups t)) (rd_owner y) q.
Theorem safe_back t t' u : Run_ (t ++ t') u -> Read_by t -> SafeE ref (t ++ t') -> SafeE ref t.
Proof.
  intros X T [H1 H2 H3 H4 H5 H6]. destruct (run_front _ _ _ X) as (u1 & X1). pose proof (run_up _ _ X) as Y. rewrite ups_app in *.
  assert (Old : forall c k y y' q, nth_error (reads_in (wire c (ups t))) k = Some y -> request_at (wire c (ups t)) (rd_owner y) q -> nth_error (reads_in (wire c (ups t ++ ups t'))) k = Some y' -> y' = y /\ rd_owner y < len (begun (wire c (ups t)))).
  { intros c k y y' q E Q E'. rewrite wire_app in E'. unfold reads_in in *. rewrite flat_map_app, (nth_old _ _ _ _ E) in E'. injection E' as <-. split; [reflexivity|]. unfold request_at in Q. rewrite nth_error_map in Q. apply nth_error_Some. intros N. rewrite N in Q. discriminate Q. }
  constructor.
  - exact (up_back _ _ _ Y H1).
  - intros i c x bs vs I p Lp. pose proof (put_far _ _ X1 _ _ _ _ _ I). apply (rests_back _ (ups t') _ _ _ _ Y); [lia|]. rewrite <- ups_app. apply (H2 i c x bs vs); [apply in_or_app; now left|exact Lp].
  - intros i o bs vs v I J. destruct (H3 i o bs vs v ltac:(apply in_or_app; now left) J) as (y' & E' & Ak). pose proof (put_made _ _ X1 _ _ _ _ _ I J) as Sr. unfold SourceF in Sr. destruct (cv_key v) as [c k]. cbn [fst snd] in *. rewrite ups_app in *. destruct Sr as (y & q & E & Q & _). destruct (Old _ _ _ _ _ E Q E') as [-> L]. exists y. split; [exact E|exact (asked_back _ _ _ _ _ _ Y L Ak)].
  - intros i l c k I. destruct (H4 i l c k ltac:(apply in_or_app; now left)) as (y' & E' & Ak & F). rewrite ups_app in *. destruct (T _ _ _ _ I) as (y & q & E & Q). destruct (Old _ _ _ _ _ E Q E') as [-> L]. exists y. split; [exact E|]. split; [exact (asked_back _ _ _ _ _ _ Y L Ak)|exact F].
  - rewrite tale_app in H5. exact (living_prefix _ _ H5).
  - rewrite story_app in H6. unfold Consistent in *. destruct (mend_app ref (story_of t) (story_of t')) as (z & Z). rewrite Z in H6. destruct H6 as [O H6]. split; [exact (owned_before _ _ O)|]. intros d0 d1 E S. apply (H6 d0 (d1 ++ z)); [now rewrite E, app_assoc|exact S].
Qed.
Corollary safe_stays t t' u : Run_ (t ++ t') u -> Read_by t -> ~ SafeE ref t -> ~ SafeE ref (t ++ t').
Proof. intros X T N H. exact (N (safe_back _ _ _ X T H)). Qed.
(** Of the way up nothing need be asked of how responses end. *)
Theorem ends_free t u : Run_ t u -> EndGrounded (ups t).
Proof. intros X c. destruct (Uwire _ _ (run_up _ _ X) c) as (b & R). exact (run_no_bad _ _ _ _ _ R). Qed.
End Runs.
