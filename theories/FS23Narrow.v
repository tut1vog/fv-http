(** * FS-VI-C, FS117 (file FS23Narrow): a stricter account under the one that
      the verdict uses

    An intermediary can take octets of the response to a request upstream
    which it has opened and not begun.  To see that ([FSFinal.Early]), SD 2.2
    has two accounts of an HTTP/3 connection: [TRSides.side3], by which a
    request is there once a frame of a message is, and [FSH3Side.side3o], by
    which it is there once any frame is.  The candidate of FS-VI-B has the
    second alone ([FSH3Push23.wider23h]), and so [Early] is empty there.

    Here the first is made from the second, for any connection:
    - [narrow a P Q]: the requests are those of [a] that have [P]; an octet
      is for its request if it has [Q] besides, and else for none;
    - [fair_narrow], [same_narrow]: it is [Fair], with the same desync by
      the messages;
    - [lawful_narrow], [wider_narrow]: what [TRLink] asks for, and what
      [FSFinal.Wider] does.

    [engine3p]: HTTP/3 with pushes, in the reading [RUse], over the stricter
    account.  A promised request is begun by its promise, so only requests
    of the client are told apart.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith ZifyNat.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFXH3Free HFXH3Units HFXBackH3 HFXH3End TRCommon TRGate TRDesync TRUnits TRUnits3 TRSpots TRRelay TRLink FSJoin FSJoinGap FSFinal FSH3Push FSH3Push23 FSH3PushMsg.
From FvHttp Require TRConn3 HXMade3 TRMade3 TRLinks.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** For any connection *)
Inductive Asked_with {L} (E : deed L -> Prop) (P : nat -> Prop) : deed L -> Prop :=
| AW_asked q j : E (Asked q j) -> P j -> Asked_with E P (Asked q j)
| AW_else d : (forall q j, d <> Asked q j) -> E d -> Asked_with E P d.
Lemma asked_with {L} (E : deed L -> Prop) P q j : Asked_with E P (Asked q j) <-> E (Asked q j) /\ P j.
Proof. split; [intros H; inversion H as [q0 j0 A B|d N A]; subst; [auto|destruct (N q j eq_refl)]|intros [A B]; now constructor]. Qed.
Lemma asked_less {L} (E : deed L -> Prop) P d : Asked_with E P d -> E d.
Proof. intros [q j A _|e _ A]; exact A. Qed.
Lemma asked_same {L} (E : deed L -> Prop) P : (forall d, E d -> plain d) -> (Desync (Asked_with E P) <-> Desync E).
Proof.
  intros Pl. split; [exact (desync_more _ _ (asked_less E P))|]. rewrite (wire_only _ Pl), (wire_only (Asked_with E P)) by (intros d H; exact (Pl _ (asked_less _ _ _ H))).
  assert (K : forall d, E d -> match d with Asked _ _ => True | _ => Asked_with E P d end) by (intros d H; destruct d; try exact I; (apply AW_else; [discriminate|exact H])). intros [D|(m & x & y & A & B & N)]; [left|right].
  - destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; apply K in O, G;
      [exact (DM_inside _ _ _ _ _ _ _ _ O G M)|exact (DM_across _ _ _ _ _ _ _ _ O G M1 M2)|exact (DM_short _ _ _ _ _ _ O G M)|exact (DM_long _ _ _ _ _ _ O G M)|exact (DM_cut _ _ _ _ _ O G M)].
  - exists m, x, y. split; [exact (K _ A)|]. split; [exact (K _ B)|exact N].
Qed.
Section Narrow.
Context {L X : Type}.
Variables (a : side L X) (P : nat -> Prop) (Q : X -> nat -> Prop).
Definition narrow : side L X := Side _ _ (s_facts a) (Asked_with (s_deeds a) P) (s_takes a) (fun x p q => s_for a x p q /\ Q x p) (fun x p => s_none a x p \/ (exists q, s_for a x p q) /\ ~ Q x p) (s_took a) (s_unsent a).
Hypothesis F : Fair a.
Hypothesis Dq : forall x p, (exists q, s_for a x p q) -> Q x p \/ ~ Q x p.
Hypothesis Qp : forall x p q j, s_for a x p q -> Q x p -> s_deeds a (Asked q j) -> P j.
Lemma same_narrow : Desync (s_deeds narrow) <-> Desync (s_deeds a).
Proof. exact (asked_same _ _ (f_plain _ F)). Qed.
Lemma made_narrow x p : Is_made narrow x p <-> Is_made a x p.
Proof.
  unfold Is_made. cbn [narrow s_for s_none]. split.
  - intros [(q & H & _)|[H|[(q & H) _]]]; [left; eauto|now right|left; eauto].
  - intros [(q & H)|H]; [|now right; left]. destruct (Dq x p ltac:(eauto)) as [Y|N]; [left; eauto|right; right; eauto].
Qed.
Lemma stray_narrow : Stray_on a -> Stray_on narrow.
Proof.
  intros (x & p & n & T & [Z|(q & j & H & A & N)]); exists x, p, n; (split; [exact T|]); [left; now left|]. destruct (Dq x p ltac:(eauto)) as [Y|Y]; [right; exists q, j; split; [split; assumption|]; split; [apply asked_with; split; [exact A|exact (Qp _ _ _ _ H Y A)]|exact N]|left; right; eauto].
Qed.
Theorem fair_narrow : Fair narrow.
Proof.
  constructor; cbn [narrow s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - exact (f_in _ F).
  - intros d H. exact (f_plain _ F _ (asked_less _ _ _ H)).
  - rewrite (asked_same _ _ (f_plain _ F)). exact (f_exact _ F).
  - intros x p q (H & Y). destruct (f_req _ F _ _ _ H) as (j & A & U & C). exists j. split; [apply asked_with; split; [exact A|exact (Qp _ _ _ _ H Y A)]|]. split; [|exact C]. intros n B. apply asked_with in B as [B _]. exact (U _ B).
  - exact (f_one _ F).
  - intros N x p n n' T T'. destruct (f_once _ F N _ _ _ _ T T') as [E|[D|S]]; [now left|right; left; now apply (asked_same _ _ (f_plain _ F))|right; right; exact (stray_narrow S)].
  - intros N x p n T. apply made_narrow. exact (f_cause _ F N _ _ _ T).
  - intros x p q q' (H & _) (H' & _). exact (f_for _ F _ _ _ _ H H').
  - intros x p q (H & Y) [Z|[_ N]]; [exact (f_not _ F _ _ _ H Z)|exact (N Y)].
  - intros q q' j A B. apply asked_with in A as [A _], B as [B _]. exact (f_place _ F _ _ _ A B).
  - intros q i j A B. apply asked_with in A as [A _], B as [B _]. exact (f_owner _ F _ _ _ A B).
  - intros q j c A. apply asked_with in A as [A _]. exact (f_last _ F _ _ _ A).
Qed.
End Narrow.

Section Engine.
Variables (g : engine) (P : list (g_ev g) -> nat -> Prop) (Q : list (g_ev g) -> g_X g -> nat -> Prop).
Hypothesis Lg : Lawful g.
Hypothesis Dp : forall t j, g_run g t -> P t j \/ ~ P t j.
Hypothesis Dq : forall t x p, g_run g t -> (exists q, s_for (g_side g t) x p q) -> Q t x p \/ ~ Q t x p.
Hypothesis Qp : forall t x p q j, g_run g t -> s_for (g_side g t) x p q -> Q t x p -> s_deeds (g_side g t) (Asked q j) -> P t j.
Hypothesis Pm : forall t t' j, g_run g (t ++ t') -> P t j -> P (t ++ t') j.
Hypothesis Qm : forall t t' x p, g_run g (t ++ t') -> (exists q, s_for (g_side g t) x p q) -> (Q (t ++ t') x p <-> Q t x p).
Definition under (t : list (g_ev g)) : side (g_L g) (g_X g) := narrow (g_side g t) (P t) (Q t).
Definition narrowed : engine := with_side g under.
Theorem lawful_narrow : Lawful narrowed.
Proof.
  constructor; unfold narrowed; cbn [with_side g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run].
  - exact (g_here _ Lg).
  - intros j (q & H). apply asked_with in H as [H _]. apply (g_none_yet _ Lg j). now exists q.
  - intros x p H. apply (g_unmade_yet _ Lg x p). apply made_narrow in H; [exact H|]. intros y n. exact (Dq [] y n (g_here _ Lg)).
  - exact (g_front _ Lg).
  - exact (g_good_front _ Lg).
  - intros t R G. apply fair_narrow; [exact (g_fair _ Lg _ R G)|intros x p; exact (Dq t x p R)|intros x p q j; exact (Qp t x p q j R)].
  - intros t t' R. pose proof (g_grows _ Lg _ _ R) as W. constructor; cbn [under narrow s_facts s_deeds s_takes s_for s_none s_took s_unsent].
    + exact (gr_facts _ _ W).
    + intros q j H. apply asked_with in H as [H Hp]. apply asked_with. split; [exact (gr_asked _ _ W _ _ H)|now apply Pm].
    + exact (gr_takes _ _ W).
    + intros x p q (H & Y). split; [exact (gr_for _ _ W _ _ _ H)|apply (Qm t t' x p R); eauto].
    + intros x p [H|[(q & H) N]]; [left; exact (gr_none _ _ W _ _ H)|right]. split; [exists q; exact (gr_for _ _ W _ _ _ H)|]. intros Y. apply N. apply (Qm t t' x p R); eauto.
    + exact (gr_took _ _ W).
    + exact (gr_unsent _ _ W).
  - intros t j R. destruct (g_asked_dec _ Lg t j R) as [(q & A)|N]; [|right; intros (q & H); apply asked_with in H as [H _]; apply N; now exists q].
    destruct (Dp t j R) as [Y|Y]; [left; exists q; now apply asked_with|right; intros (q' & H); apply asked_with in H as [_ H]; exact (Y H)].
  - intros t x p R. unfold under. rewrite !(made_narrow (g_side g t) (P t) (Q t)) by (intros y n; exact (Dq t y n R)). exact (g_made_dec _ Lg t x p R).
  - intros t x p R G N C. apply made_narrow; [intros y n; exact (Dq t y n R)|]. exact (g_known _ Lg t x p R G N C).
  - exact (g_came_stays _ Lg).
  - intros t t' R G D. unfold under in *. cbn [narrow s_deeds] in *. apply (asked_same _ _ (f_plain _ (g_fair _ Lg _ R G))). apply (asked_same _ _ (f_plain _ (g_fair _ Lg _ (g_front _ Lg _ _ R) (g_good_front _ Lg _ _ G)))) in D. exact (g_desync_stays _ Lg _ _ R G D).
  - exact (g_based _ Lg).
  - exact (g_nothing _ Lg).
  - exact (g_follow _ Lg).
Qed.
Theorem wider_narrow : (forall t, g_run g t -> exists l, forall x p, Is_made (g_side g t) x p -> In (x, p) l) -> Wider narrowed (g_side g).
Proof.
  intros Few. constructor; unfold narrowed; cbn [with_side g_ev g_L g_X g_run g_side].
  - intros t q j H. now apply asked_with in H as [H _].
  - intros t x p q (H & _). exact H.
  - intros t x p H. now left.
  - reflexivity.
  - intros t x p R H. apply made_narrow; [intros y n; exact (Dq t y n R)|exact H].
  - intros t x p R H. apply made_narrow in H; [exact H|intros y n; exact (Dq t y n R)].
  - intros t R. destruct (Few t R) as (l & H). exists l. intros x p M. apply H. apply made_narrow in M; [exact M|intros y n; exact (Dq t y n R)].
Qed.
End Engine.

(** ** HTTP/3 with pushes *)
Local Abbreviation conn := FSH3Push.conn.
Local Abbreviation Octet := FSH3Push.Octet.
Local Abbreviation Made := FSH3Push.Made.
Local Abbreviation Begun := TRMade3.Begun.
(** The request of number [n] is begun: a frame of its message is there. *)
Definition Begun_code (t : list qev) (n : nat) : Prop := forall j, n = code (TReq j) -> Begun j (conn t).
(** Octet [p] of stream [i] was not made for a request of the client that
    was opened and not begun. *)
Definition On_begun (t : list qev) (i p : nat) : Prop := forall k j t0, Octet t i p k -> Made t k (Some (TReq j)) t0 -> Begun j (conn t0).
Local Ltac arith := PreOmega.zify; PreOmega.Z.to_euclidean_division_equations; lia.
Lemma begun_code_dec t n : Begun_code t n \/ ~ Begun_code t n.
Proof.
  assert (D : (exists j, n = xl j) \/ ~ exists j, n = xl j).
  { assert (B : forall j, n = xl j -> j <= n) by (intros j ->; destruct (xl_cases j) as [[A H]|[[A H]|(A & A' & H)]]; rewrite H; clear H; arith).
    assert (K : forall m, (exists j, j <= m /\ n = xl j) \/ ~ exists j, j <= m /\ n = xl j).
    { induction m as [|m [(j & L & E)|N]]; [destruct (Nat.eq_dec n (xl 0)) as [E|E]; [left; exists 0; auto|right; intros (j & L & E'); replace j with 0 in E' by lia; auto]|left; exists j; split; [lia|exact E]|].
      destruct (Nat.eq_dec n (xl (S m))) as [E|E]; [left; exists (S m); auto|right; intros (j & L & E')]. destruct (Nat.eq_dec j (S m)) as [->|]; [auto|]. apply N. exists j. split; [lia|exact E']. }
    destruct (K n) as [(j & _ & E)|N]; [left; eauto|right; intros (j & E); apply N; exists j; split; [now apply B|exact E]]. }
  destruct D as [(j & ->)|N]; [|left; intros j E; destruct N; now exists j]. destruct (TRMade3.begun_dec j (conn t)) as [B|B]; [left|right; intros H; exact (B (H j eq_refl))]. intros j' E. apply xl_inj in E as <-. exact B.
Qed.
Lemma for_octet r t i p : (exists q, s_for (side23 r t) i p q) -> exists k x t0, Octet t i p k /\ Made t k (Some x) t0.
Proof. intros (q & x & k & t0 & O & M & _). eauto. Qed.
Lemma on_begun_is t i p k x t0 : Octet t i p k -> Made t k (Some x) t0 -> (On_begun t i p <-> forall j, x = TReq j -> Begun j (conn t0)).
Proof.
  intros O M. split; [intros H j ->; exact (H k j t0 O M)|]. intros H k' j t1 O' M'. rewrite <- (octet_one _ _ _ _ _ O O') in M'. destruct (FSH3Push.made_one _ _ _ _ _ _ M M') as [E <-]. injection E as ->. exact (H _ eq_refl).
Qed.
Lemma on_begun_dec r t i p : (exists q, s_for (side23 r t) i p q) -> On_begun t i p \/ ~ On_begun t i p.
Proof.
  intros H. apply for_octet in H as (k & x & t0 & O & M). rewrite (on_begun_is _ _ _ _ _ _ O M). destruct x as [j|q]; [|left; discriminate]. destruct (TRMade3.begun_dec j (conn t0)) as [B|B]; [left; now intros j' [= <-]|right; intros K; exact (B (K _ eq_refl))].
Qed.
Lemma on_begun_code t i p q n : s_for (side23 RUse t) i p q -> On_begun t i p -> s_deeds (side23 RUse t) (Asked q n) -> Begun_code t n.
Proof.
  intros (x & k & t0 & O & M & _ & ->) H A j ->. cbn [side23 s_deeds] in A. apply askq_is in A as [(j' & E & E' & _)|(q & _ & E & _)]; [|apply code_inj in E; discriminate E].
  destruct x as [i0|q0]; [|discriminate E]. cbn [spot code] in E, E'. injection E as E. rewrite <- E in E'. apply xl_inj in E' as ->. pose proof (H _ _ _ O M) as B. destruct M as (b & -> & _). rewrite conn_app. now apply TRMade3.begun_stays.
Qed.
Lemma begun_code_more t t' n : Begun_code t n -> Begun_code (t ++ t') n.
Proof. intros H j E. rewrite conn_app. apply TRMade3.begun_stays. auto. Qed.
Lemma on_begun_more r t t' i p : (exists q, s_for (side23 r t) i p q) -> (On_begun (t ++ t') i p <-> On_begun t i p).
Proof. intros H. apply for_octet in H as (k & x & t0 & O & M). now rewrite (on_begun_is _ _ _ _ _ _ O M), (on_begun_is _ _ _ _ _ _ (octet_more _ t' _ _ _ O) (made_more _ t' _ _ _ M)). Qed.
Definition engine3n : engine := narrowed (engine23 RUse) Begun_code On_begun.
Theorem lawful3n : Lawful engine3n.
Proof.
  apply lawful_narrow.
  - exact (lawful23 RUse).
  - intros t j _. apply begun_code_dec.
  - intros t i p _. apply on_begun_dec.
  - intros t i p q j _. apply on_begun_code.
  - intros t t' j _. apply begun_code_more.
  - intros t t' i p _. apply on_begun_more.
Qed.
Theorem wider3n : Wider engine3n (side23 RUse).
Proof. apply (wider_narrow (engine23 RUse) Begun_code On_begun); [intros t i p _; apply on_begun_dec|exact (few23 RUse)]. Qed.

(** An intermediary may hand on what has come to it.  [FSH3Push.CameQ] asks
    besides that the octet has its source on record.  SD 2.2 does not, and an
    octet that nobody wrote may come.  So what is asked here is only that, if
    it was written, its source is there: an octet of a pushed response whose
    promise is not there yet is not handed on. *)
Definition Came3 (t : list qev) (i p : nat) : Prop := reply_lane i = true /\ In_message (heard AtClient i (xs (conn t))) p /\ ((exists k, Octet t i p k) -> Is_made (side23 RUse t) i p).
Lemma heard_past t s i p : QRun t s -> reply_lane i = true -> In_message (heard AtClient i (xs (conn t))) p -> p < HXMade3.at_octet i (conn t).
Proof.
  intros R L I. destruct (lw_run _ _ R) as (s' & _ & _ & C & _). rewrite <- heard_wc in I. rewrite <- octet_wc. apply reply_req in L.
  exact (took_written _ _ (xl i, false) p (xl i) C (conj L (conj eq_refl I))).
Qed.
Lemma octet3_old t t' i p k : p < HXMade3.at_octet i (conn t) -> Octet (t ++ t') i p k -> exists k0, Octet t i p k0.
Proof.
  intros L (a & txt & u & fs & b & E & Lp). symmetry in E. apply app_eq_app in E as (z & [[A B]|[A B]]).
  - subst a. rewrite conn_app, HXMade3.at_octet_app in Lp. lia.
  - destruct z as [|e z].
    + rewrite app_nil_r in A. subst a. lia.
    + injection B as <- _. exists k, a, txt, u, fs, z. auto.
Qed.
Definition engine3p : engine := Engine qev (TRConn3.line3 + nat)%type nat (g_run engine3n) (g_good engine3n) (g_side engine3n) Came3 (g_base engine3n) (g_conn engine3n) (g_base_run engine3n).
Theorem lawful3p : Lawful engine3p.
Proof.
  pose proof lawful3n as L. constructor; unfold engine3p; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run].
  - exact (g_here _ L). - exact (g_none_yet _ L). - exact (g_unmade_yet _ L). - exact (g_front _ L). - exact (g_good_front _ L). - exact (g_fair _ L). - exact (g_grows _ L). - exact (g_asked_dec _ L). - exact (g_made_dec _ L).
  - intros t i p (s & R) _ Nu (Li & I & H). apply made_narrow; [intros j n; apply on_begun_dec|]. apply H. apply (heard_put _ _ _ _ R); [|exact Li|exact I]. intros (l & q & n & A & B). apply Nu. now exists (inl l), q, n.
  - intros t t' i p (s & R) (Li & I & H). destruct (qrun_front _ _ _ R) as (s0 & R0). pose proof (heard_past _ _ _ _ R0 Li I) as P. split; [exact Li|]. split; [refine (heard_more _ _ _ _ _ _ I); apply conn_app|]. intros (k & O).
    pose proof (H (octet3_old _ _ _ _ _ P O)) as M. pose proof (grows23 RUse t t') as G. destruct M as [(l & F)|F]; [left; exists l; exact (gr_for _ _ G _ _ _ F)|right; exact (gr_none _ _ G _ _ F)].
  - exact (g_desync_stays _ L). - exact (g_based _ L). - exact (g_nothing _ L). - exact (g_follow _ L).
Qed.
Theorem lawful3s : Lawful (with_side engine3p (side23 RUse)).
Proof.
  pose proof (lawful23 RUse) as L. pose proof lawful3p as L'. constructor; unfold with_side; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run engine3p].
  - exact (g_here _ L). - exact (g_none_yet _ L). - exact (g_unmade_yet _ L). - exact (g_front _ L). - exact (g_good_front _ L). - exact (g_fair _ L). - exact (g_grows _ L). - exact (g_asked_dec _ L). - exact (g_made_dec _ L).
  - intros t i p (s & R) _ Nu (Li & I & H). apply H. apply (heard_put _ _ _ _ R); [|exact Li|exact I]. intros (l & q & n & A & B). apply Nu. now exists (inl l), q, n.
  - exact (g_came_stays _ L').
  - exact (g_desync_stays _ L). - exact (g_based _ L). - exact (g_nothing _ L). - exact (g_follow _ L).
Qed.
Theorem wider3p : Wider engine3p (side23 RUse).
Proof. destruct wider3n as [A B C D E F G]. constructor; assumption. Qed.
(** The requests that are there by it: those begun, and those promised. *)
Theorem asked3p t n : Is_asked (g_side engine3p t) n <-> (exists j, reply_lane j = true /\ n = code (TReq j) /\ Begun j (conn t)) \/ exists q, n = code (TPush q) /\ Promised q (conn t).
Proof.
  unfold Is_asked. split.
  - intros (l & H). apply asked_with in H as [H B]. apply askq_is in H as [(m & -> & -> & Rq & O)|(q & -> & -> & P)]; [left|right; now exists q].
    destruct (lane_or_none t AtClient m) as [(i & ->)|[E _]]; [|destruct (O E)]. exists i. split; [rewrite <- xl_req; now apply Nat.eqb_eq|]. split; [reflexivity|exact (B i eq_refl)].
  - intros [(j & Rl & -> & B)|(q & -> & P)]; eexists; apply asked_with.
    + split; [apply askq_is; left; exists (xl j); split; [reflexivity|]; split; [reflexivity|]; split; [now apply reply_req|apply opened_wc; now apply begun_opened]|]. intros j' E. apply code_inj in E. injection E as <-. exact B.
    + split; [apply askq_is; right; now exists q|]. intros j' E. apply code_inj in E. discriminate E.
Qed.
