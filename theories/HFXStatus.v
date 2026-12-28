(** * HF-X-III, HFX30 (file HFXStatus): facts for those who judge

    Predicates that a verdict on an exchange cut short may refer to.  Each
    is a fact of the execution; none says that the exchange is safe.

    On one connection, of the server and one request:

    - [Unconsumed]: written whole; the server has read nothing of it, not
      the header section either, and gone over none of its octets; and it
      reads no more;
    - [GivenUp]: the server read the header section, decided not to read
      the rest ([XsDrop]), has not taken the request, reads no more, and
      has written its final response whole.

    Both are final ([unconsumed_stays], [given_up_stays]).  [Unread] of
    [HFXEnds] is weaker than the first: the header section may have been
    read.  The server of HF takes the content of a request at once, so no
    count of the octets of the content read is given.

    Of an intermediary and one request in hand ([Section
    Disposed]): it was taken in hand ([Held]), sent on ([Sent]), answered
    ([Replied]), given up ([Left]).  "Neither sent on nor answered"
    ([Idle]) and "nothing begun with it" ([Unhandled]) are different
    ([idle_or_not]).  None says that the request was received whole:
    HTTP/1.1 shows one in hand also by its header section alone.  That is
    [HFXWhole.Complete], and with it [HFXWhole.Forsaken].  Each of the
    four stays ([disposed_stays]); that the
    request will not be sent on follows from having given it up, and from
    keeping to it ([left_unsent]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXHops HFXOctets HFXEnds HFXFate.
Import ListNotations.

Set Default Goal Selector "!".

(** ** One connection *)
Section One.
Variables (c : ccfg) (d : scfg).
(** The header section of the [i]-th request was read; its content was
    given up. *)
Definition Headed (t : list xev) (i : nat) : Prop := exists q, In (XsHead i q) t.
Definition Dropped (t : list xev) (i : nat) : Prop := exists q, In (XsDrop i q) t.
(** Some octet of the message was gone over. *)
Definition Touched w (t : list xev) (m : minst) : Prop := exists a z, In (a, z) (overs w t) /\ a < z /\ a < mi_end m /\ mi_at m < z.
Lemma headed_begun t i : Headed t i -> forall t', Headed (t ++ t') i.
Proof. intros (q & I) t'. exists q. apply in_or_app. auto. Qed.
Section Facts.
Variables (t : list xev) (b : cconn * sconn).
Hypothesis R : XRun c d t b.
Theorem never_headed i : Over (Reads ToServer) b -> ~ Headed t i -> Never c d t (fun u => Headed u i).
Proof.
  intros O N t' b' R' (q & I). apply in_app_or in I as [I|I]; [apply N; exists q; exact I|]. pose proof (proj2 (over_run _ _ _ _ _ _ _ R O R') _ I) as X. discriminate X.
Qed.
Theorem never_touched w m : Over (Reads w) b -> ~ Touched w t m -> Never c d t (fun u => Touched w u m).
Proof.
  intros O N t' b' R' (a & z & I & L & X). destruct (no_overs _ _ _ _ _ _ R R' w O _ _ I) as [I0|E]; [|lia]. apply N. exists a, z. auto.
Qed.
End Facts.
Theorem dropped_headed t b i : XRun c d t b -> Dropped t i -> Headed t i.
Proof.
  intros R. assert (G : (forall q, s_mode (snd b) = Bodying q -> Headed t (length (s_log (snd b)))) /\ (Dropped t i -> Headed t i)); [|exact (proj2 G)].
  induction R as [|t [k s] e b' _ [IH D] S]; [split; [intros q X; discriminate X|intros (q & [])]|]. destruct (xstep_parts _ _ _ _ _ S) as (_ & -> & Fa). split.
  - intros q M. destruct e; cbn [xapply sapply kapply snd fst s_mode s_log] in *; try (apply headed_begun; eapply IH; eassumption); try discriminate M.
    all: try (destruct Fa as [-> _]; exists q0; apply in_or_app; right; left; reflexivity).
    all: try (destruct cl; [discriminate M|]; apply headed_begun; eapply IH; eassumption).
    + destruct S as ((O & _) & _). cbn [SOccurs snd] in O. destruct O as (_ & O & _). rewrite M in O. clear -O. inversion O; subst; firstorder discriminate.
    + destruct S as ((O & _) & _). cbn [SOccurs snd] in O. destruct O as (_ & [(_ & _ & O)|(_ & _ & O)]); rewrite O in M; discriminate M.
  - intros (q & I). apply in_app_or in I as [I|[->|[]]]; [apply headed_begun; apply D; exists q; exact I|]. apply headed_begun. destruct Fa as [-> M]. exact (IH q M).
Qed.

(** *** Sent whole, nothing of it read, and nothing more is read *)
Record Unconsumed (t : list xev) (x : qinst) : Prop := {
  uc_sent : WrittenWhole ToServer t (IReq x);
  uc_head : ~ Headed t (qi_num x);
  uc_take : ~ Taken t (qi_num x);
  uc_octets : ~ Touched ToServer t (IReq x);
  uc_over : exists b, XRun c d t b /\ Over (Reads ToServer) b }.
Theorem unconsumed_stays t t' b' x : Unconsumed t x -> XRun c d (t ++ t') b' -> Unconsumed (t ++ t') x.
Proof.
  intros [A H N O (b & R & Ov)] R'. constructor.
  - exact (proj1 (proj2 (stages_kept ToServer t t' _)) A).
  - exact (never_headed _ _ R _ Ov H _ _ R').
  - exact (never_taken _ _ _ _ R _ Ov N _ _ R').
  - exact (never_touched _ _ R _ _ Ov O _ _ R').
  - exists b'. split; [exact R'|exact (proj1 (over_run _ _ _ _ _ _ _ R Ov R'))].
Qed.
Theorem unconsumed_unread t x : Unconsumed t x -> Unread c d t x.
Proof. intros [A _ N _ O]. constructor; assumption. Qed.

(** *** Read in part, given up, and answered *)
Record GivenUp (t : list xev) (i : nat) : Prop := {
  gu_drop : Dropped t i;
  gu_not : ~ Taken t i;
  gu_over : exists b, XRun c d t b /\ Over (Reads ToServer) b;
  gu_said : exists g, In g (gens t) /\ ri_group g = i /\ interim (rsp_status (ri_rsp g)) = false /\ WrittenWhole ToClient t (IRsp g) }.
Theorem given_up_head t i : GivenUp t i -> Headed t i.
Proof. intros [D _ (b & R & _) _]. exact (dropped_headed _ _ _ R D). Qed.
Theorem given_up_stays t t' b' i : GivenUp t i -> XRun c d (t ++ t') b' -> GivenUp (t ++ t') i.
Proof.
  intros [(q & D) N (b & R & Ov) (g & Ig & Gg & F & W)] R'. constructor.
  - exists q. apply in_or_app. auto.
  - exact (never_taken _ _ _ _ R _ Ov N _ _ R').
  - exists b'. split; [exact R'|exact (proj1 (over_run _ _ _ _ _ _ _ R Ov R'))].
  - exists g. split; [unfold gens in *; rewrite flat_map_app; apply in_or_app; auto|]. split; [exact Gg|]. split; [exact F|exact (proj1 (proj2 (stages_kept ToClient t t' _)) W)].
Qed.
(** The two exclude each other. *)
Theorem given_up_consumed t x : GivenUp t (qi_num x) -> ~ Unconsumed t x.
Proof. intros G [_ H _ _ _]. exact (H (given_up_head _ _ G)). Qed.
End One.

(** ** An intermediary, and one request received *)
Section Disposed.
Variable F : front.
Variables (G : program F) (cu : ccfg) (su : scfg) (d0 : f_st F).
Implicit Types h : list (lev F).
Local Abbreviation done := (does_ F).
Definition Held h (i : nat) : Prop := exists v, In (i, v) (holds (done h)).
(** A request begun upstream is made of it. *)
Definition Sent h (i : nat) : Prop := exists x k v, In x (sends (done h)) /\ sd_src x = Some k /\ nth_error (holds (done h)) k = Some (i, v).
(** A response to it is generated: made of one received, or not. *)
Definition Replied h (i : nat) : Prop := exists x src, In (x, src) (gives (done h)) /\ fst (f_at F x) = i.
Definition RepliedOwn h (i : nat) : Prop := exists x, In (x, Own) (gives (done h)) /\ fst (f_at F x) = i.
Definition Left h (i : nat) : Prop := exists k v, In k (leaves F h) /\ nth_error (holds (done h)) k = Some (i, v).
(** Taken in hand, and neither sent on nor answered; not even taken in
    hand, nor answered. *)
Definition Idle h i : Prop := Held h i /\ ~ Sent h i /\ ~ Replied h i.
Definition Unhandled h i : Prop := ~ Held h i /\ ~ Replied h i.
Theorem sent_held h i : Sent h i -> Held h i.
Proof. intros (x & k & v & _ & _ & N). exists v. exact (nth_error_In _ _ N). Qed.
Theorem left_held h i : Left h i -> Held h i.
Proof. intros (k & v & _ & N). exists v. exact (nth_error_In _ _ N). Qed.
Theorem idle_or_not h i : (Idle h i -> ~ Unhandled h i) /\ (Unhandled h i -> ~ Sent h i /\ ~ Left h i).
Proof. split; [intros (H & _) (N & _); exact (N H)|]. intros (N & _). split; intros X; apply N; [exact (sent_held _ _ X)|exact (left_held _ _ X)]. Qed.
Theorem disposed_stays h h' i : (Held h i -> Held (h ++ h') i) /\ (Sent h i -> Sent (h ++ h') i) /\ (Replied h i -> Replied (h ++ h') i) /\ (Left h i -> Left (h ++ h') i).
Proof.
  unfold Held, Sent, Replied, Left. rewrite does_app. destruct (records_kept F (done h) (done h')) as (E1 & _ & E3 & E4 & _). rewrite E1, E3, E4.
  split; [intros (v & I); exists v; apply in_or_app; auto|]. split; [intros (x & k & v & I & S & N); exists x, k, v; split; [apply in_or_app; auto|]; split; [exact S|apply nth_kept; exact N]|].
  split; [intros (x & src & I & E); exists x, src; split; [apply in_or_app; auto|exact E]|]. intros (k & v & I & N). exists k, v. split; [unfold leaves in *; rewrite flat_map_app; apply in_or_app; auto|apply nth_kept; exact N].
Qed.
(** Given up without having been sent on: it never is, in any later
    execution that keeps to what was given up. *)
Theorem left_unsent h h' s i : LRun F G cu su d0 (h ++ h') s -> Left h i -> ~ Sent h i -> Kept F (h ++ h') -> ~ Sent (h ++ h') i.
Proof.
  intros R (k & v & Ik & N) Ns K (x & k' & v' & Ix & Es & N'). unfold leaves in Ik. apply in_flat_map in Ik as (e & Ie & Ik). destruct e as [e|k0|k0 i0]; try contradiction Ik. destruct Ik as [->|[]].
  apply in_split in Ie as (a & b & ->). rewrite <- app_assoc in *. cbn [app] in *. pose proof (K a (LLeave F k) (b ++ h') eq_refl) as Kk. cbn beta iota in Kk.
  assert (Nk : nth_error (holds (done (a ++ LLeave F k :: b ++ h'))) k = Some (i, v)).
  { change (a ++ LLeave F k :: b ++ h') with (a ++ (LLeave F k :: b) ++ h'). rewrite app_assoc, does_app, (proj1 (records_kept F _ _)). apply nth_kept. exact N. }
  rewrite does_app in Ix. destruct (records_kept F (done a) (done (LLeave F k :: b ++ h'))) as (E1 & _ & E3 & _). rewrite E3 in Ix. apply in_app_or in Ix as [Ix|Ix].
  - (* sent before it was given up *)
    apply Ns. apply In_nth_error in Ix as (n & Nx). pose proof (l_prefix _ _ _ _ _ _ _ _ R) as (s0 & R0). destruct (send_cause _ _ _ _ _ _ _ _ _ (l_erase _ _ _ _ _ _ _ R0) Nx) as (t1 & e & t2 & Et & _ & _ & M). rewrite Es in M. destruct M as (i1 & v1 & N1 & _).
    assert (Na : nth_error (holds (done a)) k' = Some (i1, v1)) by (rewrite Et, (proj1 (records_kept F _ _)); apply nth_kept; exact N1).
    rewrite does_app, E1, (nth_kept _ _ _ _ Na) in N'. injection N' as -> ->. exists x, k', v'. rewrite does_app. destruct (records_kept F (done a) (done (LLeave F k :: b))) as (F1 & _ & F3 & _). rewrite F1, F3.
    split; [apply in_or_app; left; exact (nth_error_In _ _ Nx)|]. split; [exact Es|apply nth_kept; exact Na].
  - apply Kk. exists x, k'. split; [exact Ix|]. split; [exact Es|]. exists i, v, v'. auto.
Qed.
End Disposed.
(** With HTTP/1.1 downstream: once the intermediary generates no more on
    that connection, a request without an answer stays without. *)
Theorem unreplied_stays cd sd (G : program (h1_front cd sd)) cu su h h' s s' i : LRun _ G cu su jfresh h s -> Over Generates (p_dn s) -> ~ Replied _ h i -> LRun _ G cu su jfresh (h ++ h') s' -> ~ Replied _ (h ++ h') i.
Proof.
  intros R O N R' (x & src & I & E). apply N. pose proof (h1_down _ _ _ _ _ _ _ (l_erase _ _ _ _ _ _ _ R)) as D. pose proof (h1_down _ _ _ _ _ _ _ (l_erase _ _ _ _ _ _ _ R')) as D'.
  assert (Ed : down_ev (does_ _ (h ++ h')) = down_ev (does_ _ h) ++ down_ev (does_ _ h')) by (rewrite does_app; unfold down_ev; apply flat_map_app). pose proof (h1_gives _ _ _ _ _ _ _ (l_erase _ _ _ _ _ _ _ R')) as Ew.
  rewrite Ed in D', Ew. pose proof (eq_trans Ew (eq_trans (no_gens _ _ _ _ _ _ D D' O) (eq_sym (h1_gives _ _ _ _ _ _ _ (l_erase _ _ _ _ _ _ _ R))))) as Ew'. clear Ew. rename Ew' into Ew.
  apply (in_map fst) in I. rewrite Ew in I. apply in_map_iff in I as ([y src'] & Ey & I). cbn in Ey. subst y. exists x, src'. auto.
Qed.
