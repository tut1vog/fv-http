(** GOAWAY is audited at emission even when the reader is behind. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2State
 HFH2EnvelopeSignals HFXH2Unit HFXH2Accept HFXH2FreeEx.
From FvHttp Require HFGoaway.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Lemma extend l i x : Descends l ->
  (forall g, i = 0 -> x = Bye g -> (0 <= last g <= limit_of (last_bye l))%Z) ->
  Descends (l ++ [(i,x)]).
Proof.
  intros D G a g b E. destruct b as [|y b] using rev_ind.
  - apply app_inj_tail in E as [<- H]. injection H as H K. exact (G g H K).
  - rewrite app_comm_cons,app_assoc in E. apply app_inj_tail in E as [H _]. exact (D _ _ _ H).
Qed.
Definition seen w t := map fst (hears w t).
Definition send_rule t := forall a w n g b, t = a ++ USay w n 0 (Bye g) :: b ->
  (0 <= last g <= limit_of (last_bye (says w a)))%Z.
Lemma nil_ok : Descends [].
Proof. intros [|y l] g b E;discriminate. Qed.

Theorem sending t : send_rule t -> forall w, Descends (says w t).
Proof.
  induction t as [|e t IH] using rev_ind; intros R w; [exact nil_ok|].
  assert (P : send_rule t).
  { intros a j n g b E. apply (R a j n g (b ++ [e])). rewrite E, <- app_assoc. reflexivity. }
  specialize (IH P w). rewrite says_app. destruct e as [j n i x| | |]; try now rewrite app_nil_r.
  unfold says at 2. cbn [flat_map]. destruct (is_end j w) eqn:H; [|now rewrite app_nil_r].
  apply is_end_eq in H as ->. apply extend; [exact IH|].
  intros g -> ->. exact (R t w n g [] eq_refl).
Qed.
Theorem receiving t s : URun t s -> forall w, Descends (seen w t).
Proof.
  induction 1 as [|t s e r R IH S]; intros w; [exact nil_ok|].
  unfold seen. rewrite hears_app,map_app. specialize (IH w).
  destruct e as [|j n i x k| |]; try now rewrite app_nil_r.
  unfold hears at 2. cbn [flat_map]. destruct (is_end j w) eqn:H; [|now rewrite app_nil_r].
  apply is_end_eq in H as ->. apply extend; [exact IH|]. intros g -> ->.
  inversion S as [| |z i x q P N (op & Q & _)|z i x P N V L|z h P N L| |]; subst;
    [discriminate Q|destruct L as [[_ L]|L];discriminate L|].
  rewrite (proj1 (proj2 (proj2 (read_said _ _ w R)))).
  destruct (books _ _ R) as [B _]. specialize (B w).
  unfold got_ in B. rewrite <- (iv_bye _ _ _ _ _ B). exact L.
Qed.

Theorem necessary t : (forall w, Descends (says w t)) -> send_rule t.
Proof.
  intros H a w n g b ->. specialize (H w). rewrite says_app in H.
  apply (H (says w a) g (says w b)). destruct w;reflexivity.
Qed.
Theorem next_read t s w i x :
  URun t s -> send_rule t -> p_hears (u_end s w) = true ->
  nth_error (u_said s (other w)) (u_read s w) = Some (i,x) ->
  exists k r, UStep s (URead w (u_read s w) i x k) r.
Proof.
  intros R S. apply (can_read t s w i x R).
  rewrite <- (proj1 (read_said _ _ _ R)). exact (sending _ S _).
Qed.

Theorem separation : exists t s, URun t s /\ Descends (seen Client t) /\
  ~ send_rule t /\ nth_error (u_said s Server) (u_read s Client) = Some (0,says_last 3) /\
  forall k r, ~ UStep s (URead Client (u_read s Client) 0 (says_last 3) k) r.
Proof.
  destruct last_goes_up as (t & s & R & _ & N & D & X).
  exists t,s. split; [exact R|]. split; [exact (receiving _ _ R _)|].
  split; [|auto]. intros S. apply D. rewrite <- (proj1 (read_said _ _ _ R)). exact (sending _ S _).
Qed.
Definition flight := [USay Server 0 0 (says_last 3); URead Client 0 0 (says_last 3) true;
                      USay Server 1 0 (says_last 1)].
Theorem proper : send_rule flight /\ exists s, URun flight s /\
  last_bye (seen Client flight) = Some (Notice 3 0 []) /\
  last_bye (says Server flight) = Some (Notice 1 0 []) /\
  exists k r, UStep s (URead Client 1 0 (says_last 1) k) r.
Proof.
  assert (P : send_rule flight).
  { apply necessary. intros [|]; [exact nil_ok|].
    intros [|a [|b [|c l]]] g r E; try discriminate E; injection E; intros; subst; cbn; lia. }
  split; [exact P|].
  pose proof (US_bye ust0 Server (Notice 3 0 []) eq_refl) as A.
  pose proof (UR_step _ _ _ _ UR_here A) as B.
  match type of B with URun _ ?s =>
    pose proof (US_told s Client (Notice 3 0 []) eq_refl eq_refl ltac:(cbn;lia)) as C end.
  pose proof (UR_step _ _ _ _ B C) as D.
  match type of D with URun _ ?s =>
    pose proof (US_bye s Server (Notice 1 0 []) eq_refl) as E end.
  pose proof (UR_step _ _ _ _ D E) as F.
  eexists. split; [exact F|]. split; [reflexivity|]. split; [reflexivity|].
  exact (next_read flight _ Client 0 (says_last 1) F P eq_refl eq_refl).
Qed.
Theorem equality i :
  ~ guarantees (Goaway i) i /\ guarantees (Goaway i) (S i) /\ HFGoaway.refused i i.
Proof. unfold guarantees,HFGoaway.refused. lia. Qed.
