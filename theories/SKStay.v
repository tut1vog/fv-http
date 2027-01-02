(** * SK-Q7-E4-A (file SKStay): what a client has of a response stays what it
      is when the connection or the stream ends (T152 to T155, T157)

    HTTP/1.1 and HTTP/2; [SKStop3] is of HTTP/3.

    Over HTTP/1.1 (T154):
    - [hand_still]: only four events of the client touch what it has in hand
      (octets come; it reads a response, passes one over, drops octets);
      [cut1_still], [grounded1_still]: without them the beginning of a
      response, and whose it is, are as before, whatever else is done to the
      connection at either end;
    - [ended_still]: when the client has seen an end, no octet comes any more;
    - [read_needs_end]: with nothing more in hand, the beginning is read as a
      whole only when a clean end was seen, and only if it is a response that
      ends with the connection; [lost_unread]: after a loss, never.
      [HFXEnds.fin_made] has the other half: a clean end that is seen was
      made by the server, and all that it wrote has come.

    Over HTTP/2 (T153, T155):
    - [rst_said]: a reset that the client reads was said by the server;
    - [rst_last]: after it nothing of the stream is read.  So
      [cut2_reset], [whole2_reset], [octs2_reset], [grounded2_reset]: what the
      client has of the response, a beginning or all of it, and whose it is,
      are as before;
    - [unread_dropped]: a frame that is read and not kept is one that came
      after a reset that the client itself has said.

    Four facts told apart (T157).  [Come1], [Read1], [Dropped1] and the like
    for HTTP/2: [read1_come], [used1_come], [dropped1_come], [dropped1_gone]:
    what is dropped is in no response that is read, before or after, and not
    in hand again.  Over HTTP/2 [HFXH2Free.iread] has the frames that were
    read and not kept as well, so [SKCut.cut2] may count them:
    [kept_all] has that there are none at a moment at which the client has
    not reset the stream.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFReceive HFSeq HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun HFXInst HFXEnds QARead QABound TRHop TRMade1 TRLevel TRLinks TRStandard FSJoin SKReuse SKCacheLink SKCut SKCutOne SKCutLink.
From FvHttp Require HFContext HFGiven HFSeq FSH3Msg HFH2Control HFH2State HFXH2Unit HFXH2Wire HFXH2Free HFXH2Into FSH2Local FSH2Msg FSH2Push TRFreeTwo TRFreeRun TRUnits2 TRMade2 FS23H2 FS23Nine SKH2Push SKH2Push23 SKReuseSD TRLink FSJoin.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Any version: whose it is *)
Theorem grounded_more (g : TRLink.engine) (R : reads g) : (forall t t' s p k, Oct R t s p k -> Oct R (t ++ t') s p k) -> (forall t t' k n t0, Mk R t k n t0 -> Mk R (t ++ t') k n t0) ->
  forall t u n, (forall s p, Octs R (t ++ u) n s p -> Octs R t n s p) -> Grounded g R t n -> Grounded g R (t ++ u) n.
Proof. intros A B t u n H G s p O. destruct (G _ _ (H _ _ O)) as (k & t0 & O1 & M & Bg). exists k, t0. split; [now apply A|]. split; [now apply B|exact Bg]. Qed.

(** ** HTTP/1.1 *)
Definition on_hand (e : xev) : bool := match e with XcArrive _ | XcRead _ _ _ _ _ _ | XcSkip _ _ _ _ _ _ | XcExtra _ _ => true | _ => false end.
Record Same_hand (k k' : cconn) : Prop := { sh_all : c_all k' = c_all k; sh_in : c_in k' = c_in k; sh_own : c_owner k' = c_owner k; sh_sent : exists x, c_sent k' = c_sent k ++ x }.
Lemma same_refl k : Same_hand k k. Proof. constructor; auto. exists []. now rewrite app_nil_r. Qed.
Lemma hand_one e k : on_hand e = false -> Same_hand k (kapply e k).
Proof.
  intros H. destruct e; try discriminate H; try (constructor; cbn; auto; exists []; now rewrite app_nil_r).
  constructor; cbn; auto; [unfold c_owner; cbn; rewrite !length_app; cbn; lia|eauto].
Qed.
Lemma replay_hand t u : (forall e, In e u -> on_hand e = false) -> Same_hand (fst (replay t)) (fst (replay (t ++ u))).
Proof.
  induction u as [|e u IH] using rev_ind; intros H; [rewrite app_nil_r; apply same_refl|]. destruct IH as [A B C (x & D)]; [intros e' I; apply H, in_or_app; now left|]. rewrite app_assoc, replay_snoc. cbn [xapply fst].
  destruct (hand_one e (fst (replay (t ++ u))) (H e ltac:(apply in_or_app; right; now left))) as [A' B' C' (x' & D')]. constructor; [congruence..|]. exists (x ++ x'). now rewrite app_assoc, <- D.
Qed.
Theorem hand_still t u : (forall e, In e (conn u) -> on_hand e = false) -> Same_hand (at_client t) (at_client (t ++ u)).
Proof. intros H. unfold at_client. rewrite conn_app. now apply replay_hand. Qed.
Theorem hand1_still t u i s p : (forall e, In e (conn u) -> on_hand e = false) -> hand1 (t ++ u) i s p <-> hand1 t i s p.
Proof. intros H. destruct (hand_still t u H) as [A B C _]. unfold hand1, kpos. now rewrite A, B, C. Qed.
Theorem cut1_still t u i m a : (forall e, In e (conn u) -> on_hand e = false) -> cut1 t i m a -> cut1 (t ++ u) i m a.
Proof.
  intros H (q & mi & st & rs & fs & d & E & N & P & L & U & Q). destruct (hand_still t u H) as [A B C (x & D)]. exists q, mi, st, rs, fs, d. rewrite B, C, D. split; [exact E|]. split; [|auto]. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
Qed.
Theorem grounded1_still r cc sc scheme t u i : Solid r -> (forall e, In e (conn u) -> on_hand e = false) -> Grounded _ (reads1_cut r cc sc scheme) t i -> Grounded _ (reads1_cut r cc sc scheme) (t ++ u) i.
Proof.
  intros So H. pose proof (right1 r cc sc So scheme) as RR. apply grounded_more; [exact (rr_more _ _ RR)|exact (rr_stays _ _ RR)|]. intros s p O. exact (proj1 (hand1_still t u i s p H) O).
Qed.
Section One.
Variables (c : ccfg) (d : scfg).
(** After an end is seen no octet comes. *)
Theorem ended_still t u b : XRun c d (t ++ u) b -> c_end (fst (replay t)) <> EOpen -> c_end (fst (replay (t ++ u))) = c_end (fst (replay t)) /\ forall y, ~ In (XcArrive y) u.
Proof.
  revert b. induction u as [|e u IH] using rev_ind; intros b R N; [rewrite app_nil_r; split; [reflexivity|intros y []]|]. rewrite app_assoc in R. destruct (xrun_last _ _ _ _ _ R) as (b0 & R0 & (O & _ & _)). destruct (IH _ R0 N) as [E A]. rewrite (xrun_state _ _ _ _ R0) in O.
  rewrite app_assoc, replay_snoc. cbn [xapply fst]. rewrite <- E in N.
  assert (K : c_end (kapply e (fst (replay (t ++ u)))) = c_end (fst (replay (t ++ u))) /\ forall y, e <> XcArrive y).
  { destruct e; cbn; split; try reflexivity; try discriminate; destruct O as ((Q & _) & _); now destruct N. }
  destruct K as [K1 K2]. split; [congruence|]. intros y I. apply in_app_or in I as [I|[I|[]]]; [exact (A _ I)|exact (K2 _ I)].
Qed.
(** With nothing more in hand the beginning is a whole only by a clean end. *)
Theorem read_needs_end t u i r a z f md b q : XRun c d (t ++ u ++ [XcRead i r a z f md]) b -> (forall e, In e u -> on_hand e = false) -> let k := fst (replay t) in
  nth_error (c_sent k) (c_owner k) = Some q -> Unended (req_method q) (c_in k) -> c_end (fst (replay (t ++ u))) = EFin /\ ByClose rlenient (req_method q) (c_in k) r.
Proof.
  intros R H k N U. rewrite app_assoc in R. destruct (xrun_last _ _ _ _ _ R) as (b0 & R0 & ((O & _) & _ & _)). destruct (replay_hand t u H) as [A B C (x & D)]. fold k in A, B, C, D.
  pose proof (xrun_jrun _ _ _ _ R0) as J. destruct b0 as [k0 s0]. destruct (conn_ends _ _ _ _ J) as (Rk & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Rk) as KI. pose proof (xrun_state _ _ _ _ R0) as E0. cbn [fst] in O.
  assert (Ek : k0 = fst (replay (t ++ u))) by now rewrite <- E0. rewrite <- Ek in *. destruct O as (_ & q' & os & ck & W & Cs & _). destruct (ki_waits _ _ KI) as (dn & Ed). pose proof (owner_at _ _ Ed) as Ow.
  assert (q' = q) as ->.
  { assert (N' : nth_error (c_sent k0) (c_owner k) = Some q) by (rewrite D, nth_error_app1; [exact N|apply nth_error_Some; congruence]). rewrite <- C, Ow, Ed, W, nth_error_app2, Nat.sub_diag in N' by lia. now injection N'. }
  rewrite B in Cs. destruct (client_reads _ _ _ _ _ _ _ Cs) as [(v & Ev & Ro)|(Ef & Bc & _)]; [destruct (U _ _ _ _ Ev Ro)|auto].
Qed.
Corollary lost_unread t u i r a z f md b m x : XRun c d (conn t ++ u ++ [XcRead i r a z f md]) b -> cut1 t (c_owner (at_client t)) m x -> c_end (at_client t) = ELost -> exists e, In e u /\ on_hand e = true.
Proof.
  intros R (q & mi & st & rs & fs & dd & _ & N & _ & _ & U & _) L. destruct (existsb on_hand u) eqn:Ex; [apply existsb_exists in Ex as (e & I & H); eauto|exfalso].
  assert (H : forall e, In e u -> on_hand e = false) by (intros e I; destruct (on_hand e) eqn:Q; [|reflexivity]; rewrite (proj2 (existsb_exists _ _) (ex_intro _ e (conj I Q))) in Ex; discriminate Ex).
  destruct (read_needs_end _ _ _ _ _ _ _ _ _ _ R H N U) as [F _]. rewrite app_assoc in R. destruct (xrun_last _ _ _ _ _ R) as (b0 & R0 & _). destruct (ended_still _ _ _ R0) as [E _]; unfold at_client in L; rewrite L in *; [discriminate|congruence].
Qed.

(** *** Come, read, dropped *)
Definition gone_by (e : xev) : option (nat * nat) := match e with XcRead _ _ a z _ _ | XcSkip _ _ a z _ _ | XcExtra a z => Some (a, z) | _ => None end.
Lemma kpos_up t e b b' : XRun c d t b -> XStep c d b e b' -> kpos (fst b) <= kpos (fst b') /\ forall a z, gone_by e = Some (a, z) -> a = kpos (fst b) /\ z = kpos (fst b') /\ a <= z <= len (c_all (fst b)).
Proof.
  intros R (_ & -> & Fa). destruct b as [k s]. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (Rk & _). destruct (ki_suffix _ _ (krun_inv _ _ _ (cfresh_inv c) Rk)) as (v & Ev). assert (L : len (c_all k) = len v + len (c_in k)) by (now rewrite Ev, length_app).
  cbn [xapply fst]. unfold kpos. destruct e; cbn [kapply gone_by with_mode c_all c_in]; rewrite ?length_skipn, ?length_app; cbn [xfacts fst snd] in Fa; (split; [lia|]); try discriminate; intros a0 z0 [= <- <-]; unfold kpos in Fa.
  - destruct Fa as (_ & -> & Lz & _). lia.
  - destruct Fa as (_ & -> & Lz & _). lia.
  - destruct Fa as (-> & -> & _). lia.
Qed.
Lemma passed_low t b : XRun c d t b -> kpos (fst b) <= len (c_all (fst b)) /\ forall e a z, In e t -> gone_by e = Some (a, z) -> z <= kpos (fst b).
Proof.
  induction 1 as [|t b e b' R [IH1 IH2] S]; [split; [cbn; lia|intros e a z []]|]. destruct (kpos_up _ _ _ _ R S) as [Up P]. split.
  - unfold kpos. lia.
  - intros e' a z I E. apply in_app_or in I as [I|[<-|[]]]; [specialize (IH2 _ _ _ I E); lia|]. destruct (P _ _ E) as (_ & -> & _). lia.
Qed.
Lemma all_up t u b b' : XRun c d t b -> XRun c d (t ++ u) b' -> len (c_all (fst b)) <= len (c_all (fst b')).
Proof.
  intros R. revert b'. induction u as [|e u IH] using rev_ind; intros b' R'; [rewrite app_nil_r in R'; rewrite (xrun_state _ _ _ _ R), (xrun_state _ _ _ _ R'); lia|]. rewrite app_assoc in R'. destruct (xrun_last _ _ _ _ _ R') as (b0 & R0 & (_ & -> & _)). specialize (IH _ R0). destruct e; cbn; rewrite ?length_app; lia.
Qed.
Lemma passed_at t e u b a z : XRun c d (t ++ e :: u) b -> gone_by e = Some (a, z) -> exists b0, XRun c d t b0 /\ a = kpos (fst b0) /\ a <= z <= kpos (fst b) /\ z <= len (c_all (fst b)).
Proof.
  intros R E. pose proof (passed_low _ _ R) as [L0 Lo]. specialize (Lo e a z ltac:(apply in_elt) E). change (e :: u) with ([e] ++ u) in R. rewrite app_assoc in R. destruct (xrun_split _ _ _ _ _ R) as (b1 & R1 & _). destruct (xrun_last _ _ _ _ _ R1) as (b0 & R0 & S).
  destruct (kpos_up _ _ _ _ R0 S) as [_ P]. destruct (P _ _ E) as (Ea & _ & Lz). exists b0. split; [exact R0|]. split; [exact Ea|]. lia.
Qed.
Definition Come1 (t : list rev1) (p : nat) : Prop := p < len (c_all (at_client t)).
Definition Read1 (t : list rev1) (i p : nat) : Prop := octs1 t i tt p \/ (exists m a, cut1 t i m a) /\ hand1 t i tt p.
Definition Dropped1 (t : list rev1) (p : nat) : Prop := exists e a z, In e (conn t) /\ gone_by e = Some (a, z) /\ (forall i r a z f m, e <> XcRead i r a z f m) /\ a <= p < z.
Lemma run1 t b : RRun (std d) c d t b -> XRun c d (conn t) b /\ at_client t = fst b.
Proof. intros R. pose proof (proj1 (run_std c d _ _) (rrun_x _ _ _ _ _ R)) as X. split; [exact X|]. unfold at_client. now rewrite (xrun_state _ _ _ _ X). Qed.
Lemma passed_come t b e a z p : RRun (std d) c d t b -> In e (conn t) -> gone_by e = Some (a, z) -> a <= p < z -> Come1 t p.
Proof. intros R I E L. destruct (run1 _ _ R) as [X Q]. destruct (passed_low _ _ X) as [L1 L2]. specialize (L2 _ _ _ I E). unfold Come1. rewrite Q. lia. Qed.
Theorem read1_come t b i p : RRun (std d) c d t b -> Read1 t i p -> Come1 t p.
Proof.
  intros R [(w & a & z & m & I & L)|(_ & _ & L)]; [exact (passed_come _ _ _ _ _ _ R I eq_refl L)|]. destruct (run1 _ _ R) as [X Q]. destruct b as [k s]. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X)) as (Rk & _). destruct (ki_suffix _ _ (krun_inv _ _ _ (cfresh_inv c) Rk)) as (v & Ev).
  unfold Come1. rewrite Q in *. cbn [fst] in *. unfold kpos in L. rewrite Ev, length_app in *. lia.
Qed.
Theorem used1_come t b p n : RRun (std d) c d t b -> In (RTake p n) t -> Come1 t p.
Proof.
  intros R I. destruct (takes_ok _ _ _ _ _ _ _ R I) as [(i & a & z & f & s & J & L) _]. unfold files_ in J. apply in_flat_map in J as (e & Ie & J). apply (passed_come _ _ e a z _ R Ie); [|exact L]. destruct e; try (destruct J; fail); destruct J as [J|[]]; injection J; intros; subst; reflexivity.
Qed.
Theorem dropped1_come t b p : RRun (std d) c d t b -> Dropped1 t p -> Come1 t p.
Proof. intros R (e & a & z & I & E & _ & L). exact (passed_come _ _ _ _ _ _ R I E L). Qed.
(** What is dropped is in nothing that is read, before or after. *)
Theorem dropped1_gone t u b i p : RRun (std d) c d (t ++ u) b -> Dropped1 t p -> ~ Read1 (t ++ u) i p.
Proof.
  intros R (e & a & z & I & E & N & L). destruct (run1 _ _ R) as [X Q]. intros [(w & a' & z' & m & J & L')|(_ & _ & L')].
  - assert (I' : In e (conn (t ++ u))) by (rewrite conn_app; apply in_or_app; now left). set (e' := XcRead i w a' z' true m) in *. assert (Ne : e <> e') by (apply N). apply in_split in I' as (x1 & x2 & Es). rewrite Es in J, X. apply in_app_or in J as [J|[J|J]]; [|now destruct Ne|].
    + destruct (passed_at _ _ _ _ _ _ X E) as (b0 & R0 & -> & _). destruct (passed_low _ _ R0) as [_ Lo]. specialize (Lo _ _ _ J eq_refl). lia.
    + apply in_split in J as (y1 & y2 & ->). change (e :: y1 ++ e' :: y2) with ((e :: y1) ++ e' :: y2) in X. rewrite app_assoc in X. destruct (passed_at _ _ _ _ a' z' X eq_refl) as (b0 & R0 & -> & _). destruct (passed_low _ _ R0) as [_ Lo]. specialize (Lo e a z ltac:(apply in_elt) E). lia.
  - destruct (passed_low _ _ X) as [_ Lo]. rewrite Q in L'. specialize (Lo e a z ltac:(rewrite conn_app; apply in_or_app; now left) E). lia.
Qed.
End One.

(** ** HTTP/2 *)
Section Two.
Import HFH2Control HFXH2Unit HFXH2Wire HFXH2Free HFXH2Into TRFreeTwo TRFreeRun FS23H2 SKH2Push.
Local Abbreviation ownt := FSH2Local.own.
Local Abbreviation Reset_ i := (Some (i, HFXH2Unit.Rst)).
Lemma on_kind i x : FSH2Msg.on_ i x <> [] -> exists k, kind_of x = Some (i, k).
Proof.
  intros N. destruct x as [[j [[[f|q] fs|f d z|]| |g]]|]; cbn in N; try (now destruct N); (destruct (j =? i) eqn:E; [|now destruct N]); apply Nat.eqb_eq in E as ->; cbn; eauto.
Qed.
(** No frame of a message of stream [i], and no reset of it, is read. *)
Definition Quiet2 (i : nat) (c : list iev) : Prop := forall txt x k, In (txt, x) (iread Client c) -> kind_of x <> Some (i, k).
Lemma quiet_heard i c : Quiet2 i c -> FSH2Msg.heard_on Client i c = [].
Proof.
  unfold Quiet2, FSH2Msg.heard_on. intros H. induction (iread Client c) as [|[txt x] l IH]; [reflexivity|]. cbn [flat_map snd]. rewrite IH by (intros txt' x' k I; apply (H txt' x' k); now right).
  destruct (FSH2Msg.on_ i x) eqn:E; [reflexivity|]. destruct (on_kind i x) as (k & K); [congruence|]. destruct (H txt x k ltac:(now left) K).
Qed.
Lemma quiet_own i c : Quiet2 i c -> forall a, TRFreeTwo.own i (frames_of a (iread Client c)) = [].
Proof.
  unfold Quiet2. intros H. induction (iread Client c) as [|[txt x] l IH]; intros a; [reflexivity|]. cbn [frames_of]. assert (T : TRFreeTwo.own i (frames_of (a + len txt) l) = []) by (apply IH; intros txt' x' k I; apply (H txt' x' k); now right).
  destruct txt as [|b txt]; [exact T|]. destruct (kind_of x) as [[j k]|] eqn:K; [|exact T]. cbn [TRFreeTwo.own flat_map]. destruct (j =? i) eqn:E; [|exact T]. apply Nat.eqb_eq in E as ->. destruct (H _ x k ltac:(now left) K).
Qed.
Theorem quiet_held i c c' p : Quiet2 i c' -> TRUnits2.Held (took2 (c ++ c') false) false i p <-> TRUnits2.Held (took2 c false) false i p.
Proof.
  intros H. assert (E : TRFreeTwo.own i (took2 (c ++ c') false) = TRFreeTwo.own i (took2 c false)); [|unfold TRUnits2.Held; now rewrite E].
  unfold took2. rewrite iread_app, frames_app, TRFreeTwo.own_app. change (other (from_ false)) with Client. rewrite (quiet_own _ _ H). apply app_nil_r.
Qed.

Section Conform.
Variables (v : endpoint -> FSH2Local.level) (r : endpoint -> FSH2Local.reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> BinInt.Z).
Local Abbreviation PCo := (PConf v r pol limit).
Lemma read_said c txt x kp : Consistent Client c -> In (IRead Client txt x kp) c -> In (ISay Server txt x) c.
Proof.
  intros C I. assert (J : In (txt, x) (iread Client c)) by (unfold iread; apply in_flat_map; exists (IRead Client txt x kp); split; [exact I|now left]). unfold Consistent in C. change (other Client) with Server in C. rewrite C in J.
  assert (K : In (txt, x) (isaid Server c)) by (rewrite <- (firstn_skipn (len (iread Client c)) (isaid Server c)); apply in_or_app; now left). unfold isaid in K. apply in_flat_map in K as (e & Ie & K). destruct e as [w tx y| | | | | | |]; try destruct K. destruct w; [destruct K|]. destruct K as [[= -> ->]|[]]. exact Ie.
Qed.
(** T153: the reset that the client reads was said by the server. *)
Theorem rst_said c i txt kp : PCo c -> In (IRead Client txt (Reset_ i) kp) c -> In (ISay Server txt (Reset_ i)) c.
Proof. intros C. exact (read_said _ _ _ _ (pconf_consistent _ _ _ _ _ C Client)). Qed.
(** T155: after it nothing of the stream is read. *)
Theorem rst_last a i txt kp b : PCo (a ++ IRead Client txt (Reset_ i) kp :: b) -> Quiet2 i b.
Proof.
  intros C txt' x k I K. pose proof (pconf_consistent _ _ _ _ _ C Client) as Co. set (c := a ++ IRead Client txt (Reset_ i) kp :: b) in *. unfold Consistent in Co. change (other Client) with Server in Co.
  assert (Ec : iread Client c = iread Client a ++ (txt, Reset_ i) :: iread Client b) by (unfold c; rewrite iread_app; reflexivity).
  assert (Es : isaid Server c = iread Client a ++ (txt, Reset_ i) :: iread Client b ++ skipn (len (iread Client c)) (isaid Server c)).
  { rewrite <- (firstn_skipn (len (iread Client c)) (isaid Server c)) at 1. rewrite <- Co, Ec. rewrite <- app_assoc. reflexivity. }
  rewrite <- FSH2Msg.isaid_own in Es. apply TRMade2.said_at in Es as Sp. destruct Sp as (c1 & c2 & E & E1). destruct C as (_ & C). destruct (C Server) as ((q & B) & _). rewrite E in B, Es. rewrite isaid_app, E1 in Es. apply app_inv_head in Es. cbn in Es. injection Es as Es.
  assert (J : In (txt', x) (isaid Server c2)) by (rewrite Es; apply in_or_app; now left). unfold isaid in J. apply in_flat_map in J as (e & Ie & J). destruct e as [w tx y| | | | | | |]; try destruct J. destruct w; [destruct J|]. destruct J as [[= -> ->]|[]].
  exact (FSH2Push.cut_quiet _ _ _ _ _ _ _ B (or_introl (ex_intro _ txt eq_refl)) _ _ k Ie K).
Qed.
(** The same, for an execution that goes on. *)
Lemma rst_rest c c' i txt kp : PCo (c ++ c') -> In (IRead Client txt (Reset_ i) kp) c -> Quiet2 i c'.
Proof.
  intros C I. apply in_split in I as (a & b & ->). rewrite <- app_assoc in C. cbn [app] in C. pose proof (rst_last _ _ _ _ _ C) as Q. intros tx x k J. apply (Q tx x k). rewrite iread_app. apply in_or_app. now right.
Qed.
Section Reset.
Variables (h u : list hev) (i : nat) (txt : bytes) (kp : bool).
Hypothesis C : PCo (hconn (h ++ u)).
Hypothesis Rst : In (IRead Client txt (Reset_ i) kp) (hconn h).
Let Q : Quiet2 i (hconn u). Proof. rewrite hconn_app in C. exact (rst_rest _ _ _ _ _ C Rst). Qed.
Lemma heard_reset : FSH2Msg.heard_on Client i (hconn (h ++ u)) = FSH2Msg.heard_on Client i (hconn h).
Proof. rewrite hconn_app, FSH2Msg.heard_on_app, (quiet_heard _ _ Q). apply app_nil_r. Qed.
Theorem cut2_reset m a : cut2 (h ++ u) (code2 (SKH2Push23.lane i)) m a <-> cut2 h (code2 (SKH2Push23.lane i)) m a.
Proof.
  split; intros (j & st & gs & infos & es & E & H & R); exists j, st, gs, infos, es; (split; [exact E|]; split; [|exact R]); apply code2_inj, SKH2Push23.lane_inj in E as <-; [now rewrite <- heard_reset|now rewrite heard_reset].
Qed.
(** END_STREAM, and then a reset (RFC 9113 §8.1): all of it still. *)
Theorem whole2_reset m a : ans2 (h ++ u) (code2 (SKH2Push23.lane i)) m a <-> ans2 h (code2 (SKH2Push23.lane i)) m a.
Proof.
  split; intros (j & st & gs & E & H & A); exists j, st, gs; (split; [exact E|]); apply code2_inj, SKH2Push23.lane_inj in E as <-; [rewrite heard_reset in H, A|rewrite heard_reset]; now split.
Qed.
Theorem octs2_reset s p : octs2 (h ++ u) (code2 (SKH2Push23.lane i)) s p <-> octs2 h (code2 (SKH2Push23.lane i)) s p.
Proof.
  split; intros (j & E & O); exists j; (split; [exact E|]); apply code2_inj, SKH2Push23.lane_inj in E as <-; unfold SKReuseSD.Octs2 in *; rewrite hconn_app in *; now apply (quiet_held _ _ _ _ Q).
Qed.
Theorem grounded2_reset rl cc sc : Grounded _ (reads2_cut rl cc sc) h (code2 (SKH2Push23.lane i)) -> Grounded _ (reads2_cut rl cc sc) (h ++ u) (code2 (SKH2Push23.lane i)).
Proof. pose proof (right2_cut rl cc sc) as RR. apply grounded_more; [exact (rr_more _ _ RR)|exact (rr_stays _ _ RR)|]. intros s p. exact (proj1 (octs2_reset s p)). Qed.
End Reset.

(** *** Read and not kept *)
Lemma rst_own pl lm t l i : PBehaves pl lm Client t l -> In i (p_rst (l_peer l)) -> exists txt, In (ISay Client txt (Reset_ i)) t.
Proof.
  intros B. assert (Le : forall p j x kept q, PLearns Client p j x kept q -> p_rst q = p_rst p) by (intros p j x kept q [k0 q0 _ [t0 _|_ _|g _ _ _]|q0 fs _ _ _ _ _]; reflexivity).
  induction B as [|t l pc k c x q B IH F Sz U [_ Sp]|t l pc k c x kept q B IH F Sz U [_ Ln]|t l B IH|t l B IH|t l e B IH N]; cbn [l_peer]; intros I.
  - destruct I.
  - assert (K : In i (p_rst (l_peer l)) \/ x = Reset_ i).
    { destruct x as [[j y]|]; [|subst q; now left]. destruct Sp as [q [st _ _|g _ _]|q fs _ _ _ _ _]; cbn [moved p_rst] in I; auto. destruct y; auto. destruct I as [->|I]; auto. }
    destruct K as [K| ->]; [destruct (IH K) as (txt & J); exists txt; apply in_or_app; now left|exists (pc_text pc); apply in_or_app; right; now left].
  - assert (K : In i (p_rst (l_peer l))) by (destruct x as [[j y]|]; [now rewrite <- (Le _ _ _ _ _ Ln)|destruct Ln as [-> _]; exact I]). destruct (IH K) as (txt & J). exists txt. apply in_or_app. now left.
  - destruct (IH I) as (txt & J). exists txt. apply in_or_app. now left.
  - destruct (IH I) as (txt & J). exists txt. apply in_or_app. now left.
  - destruct (IH I) as (txt & J). exists txt. apply in_or_app. now left.
Qed.
Theorem unread_dropped a i txt y b : PCo (a ++ IRead Client txt (Some (i, y)) false :: b) -> y = HFXH2Unit.Rst \/ exists txt', In (ISay Client txt' (Reset_ i)) a.
Proof.
  intros C. change (IRead Client txt (Some (i, y)) false :: b) with ([IRead Client txt (Some (i, y)) false] ++ b) in C. rewrite app_assoc in C. apply pconf_front in C. destruct C as (_ & C). destruct (C Client) as ((q & B) & _).
  unfold FSH2Local.own in B. rewrite filter_app in B. cbn [filter by_ is_end] in B. apply pbehaves_last in B as (l & B & D). cbn [PDid is_end] in D. destruct D as (c & q' & [_ L] & _). inversion L as [k0 q0 Np [| Cl [[In_ _]|E]|]|]; subst; [|now left]. right.
  destruct (rst_own _ _ _ _ _ B In_) as (txt' & J). exists txt'. apply filter_In in J. tauto.
Qed.
(** At a moment at which the client has not reset the stream, all that it has
    read of it was kept. *)
Corollary kept_all t i txt y kp : PCo t -> (forall txt', ~ In (ISay Client txt' (Reset_ i)) t) -> In (IRead Client txt (Some (i, y)) kp) t -> y <> HFXH2Unit.Rst -> kp = true.
Proof. intros C N I Y. destruct kp; [reflexivity|]. apply in_split in I as (a & b & ->). destruct (unread_dropped _ _ _ _ _ C) as [E|(txt' & J)]; [contradiction|]. destruct (N txt'). apply in_or_app. now left. Qed.
End Conform.

(** *** Come, read, used *)
Definition Come2 (s : ist) (p : nat) : Prop := p < i_come s Server.
Theorem read2_come h s i p : HRun h s -> SKReuseSD.Octs2 h i p -> Come2 s p.
Proof.
  intros R H. pose proof (carried_there _ _ (hrun_i _ _ R) Client) as [_ T _ _]. apply TRUnits2.held_there in H. change (iread (other (from_ false))) with (iread Client) in H. assert (L : i_took s Client <= i_come s Server).
  { clear H T. apply hrun_i in R. induction R as [|t s e s' R IH S]; [cbn; lia|]. destruct S as [w tx x P|w m P M L|w m P N M L|w tx x k P L F|w y P|w P|w c P N Q|w P]; cbn [i_took i_come]; try exact IH; unfold at_end; destruct w; cbn in *; lia. }
  unfold Come2. cbn in T. lia.
Qed.
Theorem used2_read h s p n : HRun h s -> In (HTake p n) h -> exists i, SKReuseSD.Octs2 h i p.
Proof.
  intros R I. apply in_split in I as (a & b & ->). change (HTake p n :: b) with ([HTake p n] ++ b) in *. rewrite app_assoc in R |- *. destruct (hrun_front _ _ _ R) as (s1 & R1). inversion R1 as [E|? ? ? ? ? E|? ? ? ? ? ? ? ? ? E|? ? ? ? ? ? ? E|t0 s0 p0 n0 R0 L (j & H) Nm E]; [destruct a; discriminate E|..]; apply app_inj_tail in E as [-> E]; try discriminate E. injection E as -> ->.
  exists j. unfold SKReuseSD.Octs2. rewrite !hconn_app. do 2 apply held_more. exact H.
Qed.
End Two.
