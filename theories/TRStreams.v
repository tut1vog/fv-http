(** * SD-2.0-VI: HTTP/2 streams, seen by the common core

    A test of [TRCommon.Core], not yet the HTTP/2 instance: requests and
    responses on the streams of one connection, as the two ends of HF-X's
    HTTP/2 execution have said and kept them.  Each stream is a line each
    way, a unit is one of HF-X's, and both ends name the exchange: it is
    the stream.  There is no counting and no order among exchanges, and
    streams may be interleaved at will.

    A stream may be reset.  Then its sender's last message there, if it is
    not whole, is [Broken].  An end that wants no more of what the other
    sends does not say anything of how far that goes.

    - [streams_core]: every execution keeps to the core, whatever was
      reset and when;
    - [early_fine]: so does the one in which a whole final response is
      followed by a reset with NO_ERROR (RFC 9113 Section 8.1), and the
      response stays whole at both ends;
    - [as_given_up]: [TRDown.Living] has no place for that reset if it is
      written down as the exchange given up;
    - [dropped_answer]: were the client to take the response for broken off,
      the core would be broken. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes HFH2Push HFH2Control HFH2State HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Ex HFXH2Front XOneH2 HSH2Proj HSH2Src HSH2Core TRCommon.
From FvHttp Require TRDown HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation span_ := (nat * nat * bool * bool)%type.

(** ** Messages of one line *)
(** Where each begins and ends, whether it is a final one, whether it is
    whole.  Only responses have interim ones before the last. *)
Fixpoint spans (ans : bool) (a : nat) (us : list uinst) : list span_ := match us with [] => []
  | u :: us' => if ans && interim_unit u then (a, S a, false, true) :: spans ans (S a) us' else [(a, a + len us, true, EndsStream us)] end.
Lemma spans_low ans us : forall a f z l w, In (f, z, l, w) (spans ans a us) -> a <= f < z.
Proof.
  induction us as [|u us IH]; intros a f z l w; [intros []|]. cbn [spans]. destruct (_ && _).
  - intros [[= <- <- _ _]|I]; [lia|]. apply IH in I. lia.
  - intros [[= <- <- _ _]|[]]. cbn [List.length]. lia.
Qed.
Lemma spans_meet ans v w : (EndsStream v = true -> w = []) -> forall a f z l h f' z' l' h', In (f, z, l, h) (spans ans a v) -> In (f', z', l', h') (spans ans a (v ++ w)) -> Nat.max f f' < Nat.min z z' ->
  f = f' /\ l = l' /\ z <= z' /\ (h = true -> z = z' /\ h' = true).
Proof.
  induction v as [|u v IH]; intros E a f z l h f' z' l' h' I I' M; [destruct I|]. cbn [app spans] in I, I'. destruct (ans && interim_unit u) eqn:J.
  - assert (E' : EndsStream v = true -> w = []) by (intros Q; destruct v as [|x v]; [discriminate Q|]; apply E; rewrite (ends_cons u (x :: v)) by discriminate; exact Q).
    destruct I as [[= <- <- <- <-]|I], I' as [[= <- <- <- <-]|I']; [auto|apply spans_low in I'; lia|apply spans_low in I; lia|exact (IH E' _ _ _ _ _ _ _ _ _ I I' M)].
  - destruct I as [[= <- <- <- <-]|[]], I' as [[= <- <- <- <-]|[]]. split; [reflexivity|]. split; [reflexivity|]. rewrite length_app. cbn [List.length]. split; [lia|]. intros Q. rewrite (E Q), app_nil_r in *. cbn. split; [lia|exact Q].
Qed.
Lemma spans_last ans v w : forall a f z h f' z' l' h', (In (f, z, true, h) (spans ans a v) /\ In (f', z', l', h') (spans ans a (v ++ w)) \/ In (f, z, true, h) (spans ans a (v ++ w)) /\ In (f', z', l', h') (spans ans a v)) -> f' <= f.
Proof.
  induction v as [|u v IH]; intros a f z h f' z' l' h' H; [destruct H as [[[] _]|[_ []]]|]. cbn [app spans] in H. destruct (ans && interim_unit u) eqn:J.
  - destruct H as [[[[=]|I] [[= <- _ _ _]|I']]|[[[=]|I] [[= <- _ _ _]|I']]]; try (apply spans_low in I; lia); apply (IH (S a) f z h f' z' l' h'); auto.
  - destruct H as [[[[= <- _ _]|[]] [[= <- _ _ _]|[]]]|[[[= <- _ _]|[]] [[= <- _ _ _]|[]]]]; lia.
Qed.

Local Abbreviation Claim_ := (@Claim nat (nat * bool)).
Local Abbreviation fact_ := (@fact nat (nat * bool)).
Definition sender (up : bool) : endpoint := if up then Client else Server.
Inductive Streams (t : list wev) : fact_ -> Prop :=
| T_said up i v w f z l h : said_units (sender up) i t = v ++ w -> In (f, z, l, h) (spans (negb up) 0 v) -> Streams t (Says (Claim_ (Some i) (i, up) f z (if h then Whole else Part) l))
| T_kept up i v w f z l h : kept_units (other (sender up)) i t = v ++ w -> In (f, z, l, h) (spans (negb up) 0 v) -> Streams t (Says (Claim_ (Some i) (i, up) f z (if h then Whole else Part) l))
| T_reset up i f z l : own_rst (sender up) t i = true -> In (f, z, l, false) (spans (negb up) 0 (said_units (sender up) i t)) -> Streams t (Says (Claim_ (Some i) (i, up) f z Broken l))
| T_for i f z l h : In (f, z, l, h) (spans true 0 (said_units Server i t)) -> Streams t (Answers ((i, false), f) ((i, true), 0)).

Section Run.
Variables (pol : HFHpack.policy) (limit : Z).
(** All of it is of what the sender said there. *)
Definition Of_said (t : list wev) (c : @claim nat (nat * bool)) : Prop := exists up i v w f z l h, said_units (sender up) i t = v ++ w /\ In (f, z, l, h) (spans (negb up) 0 v) /\
  c_who c = Some i /\ c_line c = (i, up) /\ c_from c = f /\ c_to c = z /\ c_last c = l /\ (c_ext c = Whole -> h = true) /\ (c_ext c = Broken -> w = [] /\ h = false).
Lemma of_said t s c : WRun pol limit t s -> Streams t (Says c) -> Of_said t c.
Proof.
  intros R T. inversion T as [up i v w f z l h E I|up i v w f z l h E I|up i f z l O I|]; subst c.
  - exists up, i, v, w, f, z, l, h. cbn. repeat split; auto; destruct h; congruence.
  - destruct (kept_said _ _ _ _ (other (sender up)) i R) as (x & X). assert (Oo : other (other (sender up)) = sender up) by (now destruct up). rewrite Oo, E in X. exists up, i, v, (w ++ x), f, z, l, h. cbn. split; [rewrite X; now rewrite app_assoc|]. repeat split; auto; destruct h; congruence.
  - exists up, i, (said_units (sender up) i t), [], f, z, l, false. cbn. rewrite app_nil_r. repeat split; auto; discriminate.
Qed.
Lemma ends_all t s who i v w : WRun pol limit t s -> said_units who i t = v ++ w -> EndsStream v = true -> w = [].
Proof.
  intros R E H. destruct v as [|x v _] using rev_ind; [discriminate H|]. unfold EndsStream in H. rewrite rev_app_distr in H. cbn in H. rewrite <- app_assoc in E. exact (said_fin _ _ _ _ _ _ _ _ _ R E H).
Qed.
Lemma prefix_either {A} (v w v' w' : list A) : v ++ w = v' ++ w' -> (exists x, v' = v ++ x) \/ exists x, v = v' ++ x.
Proof.
  revert v'. induction v as [|a v IH]; intros v' E; [left; exists v'; reflexivity|]. destruct v' as [|b v']; [right; exists (a :: v); reflexivity|]. injection E as <- E. destruct (IH _ E) as [(x & ->)|(x & ->)]; [left|right]; exists x; reflexivity.
Qed.
Theorem streams_core t s : WRun pol limit t s -> Core (Streams t).
Proof.
  intros R.

  constructor.
  - intros c d Sc Sd [ML M]. destruct (of_said _ _ _ R Sc) as (up & i & v & w & f & z & l & h & E & I & W & L & F & Z & La & Ex & Br). destruct (of_said _ _ _ R Sd) as (up' & i' & v' & w' & f' & z' & l' & h' & E' & I' & W' & L' & F' & Z' & La' & Ex' & Br').
    rewrite L, L' in ML. injection ML as <- <-. rewrite F, F', Z, Z' in M. rewrite E in E'. unfold Agree, Within. rewrite W, W', F, F', Z, Z', La, La'.
    split; [congruence|]. destruct (prefix_either _ _ _ _ E') as [(x & ->)|(x & ->)].
    + destruct (spans_meet _ _ _ (fun Q => proj1 (app_eq_nil _ _ (ends_all _ _ _ _ v (x ++ w') R ltac:(rewrite E, E'; symmetry; apply app_assoc) Q))) _ _ _ _ _ _ _ _ _ I I' M) as (-> & -> & Le & Wh). split; [reflexivity|]. split; [reflexivity|]. split; intros Q.
      * destruct (Wh (Ex Q)) as [-> ->]. split; [lia|]. intros B. destruct (Br' B). discriminate.
      * split; [exact Le|]. intros B. destruct (Br B) as [-> ->]. rewrite app_nil_r in E'. rewrite <- app_assoc in E'. assert (x = []) as -> by (rewrite <- (app_nil_r v) in E' at 1; apply app_inv_head in E'; symmetry in E'; exact (proj1 (app_eq_nil _ _ E'))).
        rewrite app_nil_r in I'. destruct (spans_meet (negb up) v [] (fun _ => eq_refl) _ _ _ _ _ _ _ _ _ I' ltac:(rewrite app_nil_r; exact I) ltac:(lia)) as (_ & _ & _ & K). destruct (K (Ex' Q)). discriminate.
    + destruct (spans_meet _ _ _ (fun Q => proj1 (app_eq_nil _ _ (ends_all _ _ _ _ v' (x ++ w) R ltac:(rewrite E; symmetry; apply app_assoc) Q))) _ _ _ _ _ _ _ _ _ I' I ltac:(lia)) as (-> & -> & Le & Wh). split; [reflexivity|]. split; [reflexivity|]. split; intros Q.
      * split; [exact Le|]. intros B. destruct (Br' B) as [-> ->]. rewrite app_nil_r in E'. rewrite <- app_assoc in E'. assert (x = []) as -> by (rewrite <- (app_nil_r v') in E' at 2; apply app_inv_head in E'; exact (proj1 (app_eq_nil _ _ E'))).
        rewrite app_nil_r in I. destruct (spans_meet (negb up) v' [] (fun _ => eq_refl) _ _ _ _ _ _ _ _ _ I ltac:(rewrite app_nil_r; exact I') ltac:(lia)) as (_ & _ & _ & K). destruct (K (Ex Q)). discriminate.
      * destruct (Wh (Ex' Q)) as [-> ->]. split; [lia|]. intros B. destruct (Br B). discriminate.
  - intros m q c d x y A Sc Sd Ec Ed _ _ Wc Wd. destruct (of_said _ _ _ R Sc) as (up & i & _ & _ & _ & _ & _ & _ & _ & _ & W & L & _). destruct (of_said _ _ _ R Sd) as (up' & i' & _ & _ & _ & _ & _ & _ & _ & _ & W' & L' & _).
    assert (X : exists j, fst (fst m) = j /\ fst (fst q) = j) by (inversion A; subst; cbn; eauto). destruct X as (j & X1 & X2). rewrite <- Ec in X1. rewrite <- Ed in X2. unfold c_at in *. cbn [fst] in *. rewrite L in X1. rewrite L' in X2. cbn in *. congruence.
  - intros m q r q' _ Re. inversion Re.
  - intros m c St. inversion St.
  - intros m r c d Re. inversion Re.
  - intros c d x Sc Sd Wc Wd ML _ _ Lc. destruct (of_said _ _ _ R Sc) as (up & i & v & w & f & z & l & h & E & I & W & L & F & Z & La & _). destruct (of_said _ _ _ R Sd) as (up' & i' & v' & w' & f' & z' & l' & h' & E' & I' & W' & L' & F' & Z' & La' & _).
    rewrite L, L' in ML. injection ML as <- <-. rewrite F, F'. rewrite Lc in La. subst l. rewrite E in E'. destruct (prefix_either _ _ _ _ E') as [(x0 & ->)|(x0 & ->)]; eapply (spans_last (negb up)); [left|right]; split; eassumption.
  - intros m b b' O. inversion O.
Qed.
End Run.

(** ** An answer in full, and then a reset *)
Definition answer_of (h : bool) : fact_ := Says (Claim_ (Some 1) (1, false) 0 2 (if h then Whole else Broken) true).
Theorem early_fine : Core (Streams (told early)) /\ Streams (told early) (answer_of true) /\ kept_units Client 1 (told early) = said_units Server 1 (told early) /\ own_rst Server (told early) 1 = true.
Proof.
  split; [exact (streams_core _ _ _ _ early_is_a_run)|]. split; [|split; vm_compute; reflexivity].
  refine (T_said _ false 1 (said_units Server 1 (told early)) [] 0 2 true true _ _); [symmetry; apply app_nil_r|]. vm_compute. now left.
Qed.
Theorem as_given_up : ~ TRDown.Living (map TRDown.Sub (said_subs Server 1 (told early) ++ [TRDown.Abort 1])).
Proof.
  intros H. apply (H 1). rewrite <- sub_phase_tale. unfold sub_phase. rewrite sub_phase_app. pose proof (proj2 (proj2 early_final_then_reset)) as E. unfold sub_phase in E. rewrite E. exact (nothing_after_final_here 1 (TRDown.Abort 1) eq_refl).
Qed.
Theorem dropped_answer P : (forall f, Streams (told early) f -> P f) -> P (answer_of false) -> ~ Core P.
Proof.
  intros H D C. destruct (k_line _ C _ _ (H _ (proj1 (proj2 early_fine))) D) as (_ & _ & _ & W & _); [split; [reflexivity|cbn; lia]|]. exact (proj2 (W eq_refl) eq_refl).
Qed.
