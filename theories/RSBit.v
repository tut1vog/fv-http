(** * RS-VI: how much the origin servers have to add (RS51 to RS53) *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require TRObs.
From FvHttp Require Import Bytes Response HFClientRead HFServerConn HFClientConn HFProxy HFDuplex HFConn.
From FvHttp Require Import RefTransport RefDesk RefProxy RefRelaySession RefRelay RefRelayJoint RefClosed.
From FvHttp Require RefUser RefRelayConform.
From FvHttp Require Import RSRelay RSFate RSFacts RSApart RSBlind RSEarly.
Import ListNotations.
Set Default Goal Selector "!".

(** ** One bit for the whole execution *)
(** Whether there is, among the connections on which the proxy has read
    nothing, one where the origin server answered a request that it had not
    read whole. *)
Definition any_hurried e := existsb (fun b => b) (unheard_bits e).
Definition heard_well e := forall c i k n r, nth_error (w_ups (r_world e)) c = Some (i, k) -> In (n, r) (c_got k) -> hasty_answer r = false.
Theorem ok_one_bit e : Real e -> (ok e <-> heard_well e /\ any_hurried e = false).
Proof.
  intros R. rewrite (ok_bits _ R). apply and_iff_compat_l. unfold any_hurried. rewrite <- not_true_iff_false, existsb_exists. split; [intros N (b & I & ->); exact (N I)|intros N I; apply N; eauto].
Qed.
Theorem one_bit_enough : TRObs.Enough Real ok st (fun e => (near_run e, any_hurried e)).
Proof.
  intros e f De Df Q. injection Q as Q1 Q2 Q3 B. assert (N : near_run e = near_run f) by (unfold near_run; congruence).
  split; [|split; [exact (near_st _ _ N)|exact (near_st _ _ (eq_sym N))]]. rewrite (ok_one_bit _ De), (ok_one_bit _ Df), B. unfold heard_well. now rewrite Q3.
Qed.
(** Nothing less will do: whatever is added, it has to take two values. *)
Theorem one_bit_least {T} (more : run -> T) : TRObs.Enough Real ok st (fun e => (near_run e, more e)) -> exists e f, Real e /\ Real f /\ near_run e = near_run f /\ more e <> more f.
Proof.
  intros E. destruct blind_pair as (w & s1 & p1 & s2 & p2 & R1 & R2 & N & _ & _ & K1 & K2). eexists. eexists. split; [exact R1|]. split; [exact R2|]. split; [exact N|].
  intros M. apply K2, (proj1 (E _ _ R1 R2 (f_equal2 pair N M))), K1.
Qed.

(** ** Which connection it was *)
Lemma refusal_closes m st0 : says_close (rsp_fields (reject_response m st0)) = true.
Proof. vm_compute. reflexivity. Qed.
(** A response that says that the connection closes is the last that the
    server gives. *)
Lemma closing_last c s i g r : SRun c sfresh s -> nth_error (s_said s) i = Some g -> In r g -> says_close (rsp_fields r) = true ->
  s_write s <> WOpen /\ s_pre s = [] /\ S i = length (s_said s).
Proof.
  intros R N I C. destruct (si_said _ _ (run_inv _ _ _ (fresh_inv c) R)) as (k & u & _ & P & K). destruct (replies_nth _ _ _ _ _ _ P N) as (a & v & k' & _ & Rp & K1 & K2).
  assert (L : length (firstn (s_done s) (s_log s)) = length (s_said s)) by (clear - P; induction P; [reflexivity|rewrite !length_app; cbn; congruence]).
  assert (Ne : k' <> CKeep) by (destruct a as [q|st0 m|m]; [destruct Rp as (d & W)|destruct Rp as (r0 & d & -> & _ & W)..]; exact (wrote_says_close _ _ _ _ _ _ _ W I C)).
  assert (Li : i < length (s_said s)) by (apply nth_error_Some; congruence). rewrite L in *.
  assert (E : S i = length (s_said s)) by (destruct (Nat.eq_dec (S i) (length (s_said s))); [assumption|destruct Ne; apply K1; lia]). split; [intros W; apply Ne; rewrite (K2 E); auto|].
  split; [|exact E]. destruct (s_pre s) as [|x l] eqn:X; [reflexivity|]. destruct Ne. rewrite (K2 E). apply K. right. discriminate.
Qed.
(** The proxy uses its upstream connections one after another, and when one
    brings no final response it says 502, with close.  So there is at most
    one such connection. *)
Theorem one_unheard y svs w c i k c' i' k' : stands y svs w -> Kept w -> nth_error (w_ups w) c = Some (i, k) -> nth_error (w_ups w) c' = Some (i', k') -> c_got k = [] -> c_got k' = [] -> c = c'.
Proof.
  intros S Kp N N' G G'. destruct (Nat.eq_dec c c') as [|Ne]; [assumption|exfalso]. destruct (stands_joined _ _ _ S) as (Jr & _). destruct (conn_ends _ _ _ _ Jr) as (_ & Sr & _).
  destruct S as (_ & R & _). pose proof (lk_once _ (relays_linked _ (RefRelayConform.rr_world _ _ _ R))) as O.
  assert (Ni : i <> i') by (intros <-; apply Ne; apply (proj1 (NoDup_nth_error _) O); [rewrite length_map; apply nth_error_Some; congruence|]; now rewrite !nth_error_map, N, N').
  assert (Sd : forall c0 i0 k0, nth_error (w_ups w) c0 = Some (i0, k0) -> c_got k0 = [] -> c_mode k0 = MClosed -> exists g r, nth_error (vgroups (w_srv w)) i0 = Some g /\ In r g /\ says_close (rsp_fields r) = true).
  { intros c0 i0 k0 N0 G0 M. destruct (Kp _ _ _ N0 M) as [pre u h r X|pre u q' _ X|q' e _ _ _ _ (h & q & (g & Hg & Hr) & _)]; [rewrite G0 in X; now destruct pre|rewrite G0 in X; now destruct pre|].
    exists g. eexists. split; [exact Hg|]. split; [exact (nth_error_In _ _ Hr)|apply refusal_closes]. }
  assert (Said : forall i0 g r, nth_error (vgroups (w_srv w)) i0 = Some g -> i0 < length (s_said (w_srv w)) -> In r g -> says_close (rsp_fields r) = true -> s_write (w_srv w) <> WOpen /\ length (vgroups (w_srv w)) = S i0).
  { intros i0 g r Hg L I C. unfold vgroups in Hg. rewrite nth_error_app1 in Hg by exact L. destruct (closing_last _ _ _ _ _ Sr Hg I C) as (W & P & E). split; [exact W|]. unfold vgroups. rewrite P, app_nil_r. now rewrite E. }
  assert (Both : s_write (w_srv w) = WOpen -> forall c0 i0 k0, nth_error (w_ups w) c0 = Some (i0, k0) -> c_got k0 = [] -> c_mode k0 = MClosed -> i0 < length (s_said (w_srv w)) -> False).
  { intros W c0 i0 k0 N0 G0 M L. destruct (Sd _ _ _ N0 G0 M) as (g & r & Hg & I & C). now destruct (Said _ _ _ Hg L I C). }
  pose proof (co_tracks _ _ _ (RefRelayConform.rr_same _ _ _ R)) as T. destruct T as [x e w0 a l g o past ups org Lg _ [_ Rt] _|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c0 u0 cb Lg _ [_ Rt] _ _ _ _ _ _ _ _ _ _ _|r w _ Rt _ _ _]; cbn [w_ups w_srv] in *.
  - destruct (Rt _ _ (nth_error_In _ _ N)) as [L M]. apply (Both eq_refl _ _ _ N G M). cbn. lia.
  - assert (Z : exists c0 i0 k0, nth_error (ups ++ [(length l, mkCconn all ux ue [b] [b] got v left m)]) c0 = Some (i0, k0) /\ c_got k0 = [] /\ c0 < length ups).
    { pose proof (nth_error_Some (ups ++ [(length l, mkCconn all ux ue [b] [b] got v left m)]) c) as L1. pose proof (nth_error_Some (ups ++ [(length l, mkCconn all ux ue [b] [b] got v left m)]) c') as L2.
      rewrite length_app in L1, L2. cbn in L1, L2. assert (A1 : c < length ups + 1) by (apply L1; congruence). assert (A2 : c' < length ups + 1) by (apply L2; congruence).
      destruct (Nat.lt_ge_cases c (length ups)); [exists c, i, k; auto|exists c', i', k'; repeat split; auto; lia]. }
    destruct Z as (c1 & i1 & k1 & N1 & G1 & L1). pose proof N1 as N1'. rewrite nth_error_app1 in N1' by exact L1. destruct (Rt _ _ (nth_error_In _ _ N1')) as [L M]. apply (Both eq_refl _ _ _ N1 G1 M). cbn. lia.
  - destruct (Rt _ _ (nth_error_In _ _ N)) as [_ M], (Rt _ _ (nth_error_In _ _ N')) as [_ M']. destruct (Sd _ _ _ N G M) as (g & r1 & Hg & I & C), (Sd _ _ _ N' G' M') as (g' & r2 & Hg' & I' & C').
    assert (Lv : length (vgroups (w_srv w)) <= S (length (s_said (w_srv w)))) by (unfold vgroups; rewrite length_app; destruct (s_pre _); cbn; lia).
    assert (L1 : i < length (vgroups (w_srv w))) by (apply nth_error_Some; congruence). assert (L2 : i' < length (vgroups (w_srv w))) by (apply nth_error_Some; congruence).
    destruct (Nat.lt_ge_cases i (length (s_said (w_srv w)))) as [Li|Li]; [destruct (Said _ _ _ Hg Li I C) as [_ E]|].
    + destruct (Nat.lt_ge_cases i' (length (s_said (w_srv w)))) as [Li'|Li']; [destruct (Said _ _ _ Hg' Li' I' C') as [_ E']; lia|lia].
    + destruct (Nat.lt_ge_cases i' (length (s_said (w_srv w)))) as [Li'|Li']; [destruct (Said _ _ _ Hg' Li' I' C') as [_ E']; lia|lia].
Qed.
(** So in REF the one bit tells where, too: the near side knows on which
    connection it heard nothing. *)
Definition Kept_run e := Real e /\ Kept (r_world e).
Theorem bit_locates e f : Kept_run e -> Kept_run f -> near_run e = near_run f -> any_hurried e = any_hurried f ->
  forall c i k p p', nth_error (w_ups (r_world e)) c = Some (i, k) -> c_got k = [] -> nth_error (y_desks (r_sys e)) c = Some p -> nth_error (y_desks (r_sys f)) c = Some p' -> hurried p = hurried p'.
Proof.
  intros [Re Ke] [Rf Kf] Q B c i k p p' N G D D'. assert (E : w_ups (r_world f) = w_ups (r_world e)) by (unfold near_run in Q; congruence).
  assert (One : forall e0 p0, Kept_run e0 -> nth_error (w_ups (r_world e0)) c = Some (i, k) -> nth_error (y_desks (r_sys e0)) c = Some p0 -> any_hurried e0 = hurried p0).
  { intros e0 p0 [R0 K0] N0 D0. pose proof R0 as (_ & S & _). unfold any_hurried, unheard_bits. apply eq_true_iff_eq. rewrite existsb_exists. split.
    - intros (b & I & ->). apply in_map_iff in I as ([[i1 k1] p1] & X & I). cbn [fst snd] in X. apply In_nth_error in I as (c1 & I). rewrite nth_combine in I.
      destruct (nth_error (w_ups _) c1) as [u|] eqn:N1; [|discriminate I]. destruct (nth_error (y_desks _) c1) as [z|] eqn:D1; [|discriminate I]. injection I as -> ->.
      destruct (c_got k1) eqn:G1; [|discriminate X]. pose proof (one_unheard _ _ _ _ _ _ _ _ _ S K0 N0 N1 G G1) as <-. congruence.
    - intros H. exists true. split; [|reflexivity]. apply in_map_iff. exists ((i, k), p0). cbn [fst snd]. rewrite G. split; [exact H|]. apply (nth_error_In _ c). now rewrite nth_combine, N0, D0. }
  rewrite <- (One e p (conj Re Ke) N D), <- (One f p' (conj Rf Kf) ltac:(now rewrite E) D'). exact B.
Qed.

(** ** What [early_enough] does not say *)
(** On [Real] a verdict that says yes to everything is as good: every
    verdict true of all of it has the same Safe, Viol and Pending. *)
Theorem yes_as_good (V : run -> Prop) : (forall e, Real e -> V e) -> TRObs.Enough Real V st near_run /\ (forall e, Real e -> (V e <-> eok e)) /\
  forall e, Real e -> (TRObs.Safe Real V st near_run (near_run e) <-> TRObs.Safe Real eok st near_run (near_run e)) /\ (TRObs.Viol Real V near_run (near_run e) <-> TRObs.Viol Real eok near_run (near_run e)).
Proof.
  intros A. assert (E : TRObs.Enough Real V st near_run) by (intros e f De Df Q; split; [split; intros _; now apply A|split; apply near_st; congruence]).
  split; [exact E|]. split; [intros e D; split; [intros _; now apply early_ok|intros _; now apply A]|]. intros e D. destruct (TRObs.enough _ _ _ _ e E D) as (S1 & V1 & _), (TRObs.enough _ _ _ _ e early_enough D) as (S2 & V2 & _).
  pose proof (A _ D). pose proof (proj1 (early_ok _ D)). rewrite S1, S2, V1, V2. tauto.
Qed.
Corollary always_yes : TRObs.Enough Real (fun _ => True) st near_run.
Proof. now apply yes_as_good. Qed.
