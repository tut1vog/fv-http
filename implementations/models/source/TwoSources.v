(** * DELTA-IV (D): two sources, one theorem

    Node.js and Tomcat go on differently after an early response: Node.js
    lets the parser run and, by default, answers an error that it meets;
    Tomcat drops the rest of the body itself and answers nothing.  The strong
    form ([begun], [once]) is what Tomcat and Node.js with a listener that
    only closes have in common, and [right_once] needs no more.

    - [same_good]: one history that is of both, with early responses and the
      connection used again;
    - [apart]: the history that goes wrong with Node.js is not of Tomcat;
    - [cut_run]: the same start with Tomcat: request 1 is lost and gets no
      response.  It is not answered wrongly.  So the theorem says nothing of
      requests that are lost.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe EarlyExact EarlyPool NodeSource EarlyCases TomcatSource.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Lemma upto_tomcat t s : trun t s -> forall h, upto t h -> tomcat h.
Proof. intros R h U. apply (tom_front h (skipn (length h) t) s). assert (Q : h ++ skipn (length h) t = t) by (rewrite <- (firstn_skipn (length h) t) at 2; f_equal; exact U). rewrite Q. exact R. Qed.
Lemma good_tomcat : exists s, trun good_t s.
Proof.
  pose proof (TRS _ _ _ _ TR0 (TRead t0 (Piece 0 Headed) _ eq_refl Logic.I eq_refl)) as H. cbn in H.
  pose proof (TRS _ _ _ _ H (TInter (Tst (Some (Piece 0 Headed)) (Serves 0 false)) 0 eq_refl)) as H1. clear H. cbn in H1.
  pose proof (TRS _ _ _ _ H1 (TPart (Tst (Some (Piece 0 Headed)) (Serves 0 false)) 0 false eq_refl)) as H. clear H1. cbn in H.
  pose proof (TRS _ _ _ _ H (TFin (Tst (Some (Piece 0 Headed)) (Serves 0 true)) 0 true eq_refl)) as H1. clear H. cbn in H1.
  assert (Ng : Last <> Early) by discriminate.
  pose proof (TRS _ _ _ _ H1 (TRead (Tst (Some (Piece 0 Headed)) (Swallows 0)) (Piece 0 Last) _ eq_refl Logic.I (conj eq_refl Ng))) as H. clear H1. cbn in H.
  pose proof (TRS _ _ _ _ H (TRead (Tst (Some (Piece 0 Last)) Idle) (Piece 1 Headed) _ eq_refl Logic.I eq_refl)) as H1. clear H. cbn in H1.
  pose proof (TRS _ _ _ _ H1 (TFin (Tst (Some (Piece 1 Headed)) (Serves 1 false)) 1 false eq_refl)) as H. clear H1. cbn in H.
  pose proof (TRS _ _ _ _ H (TRead (Tst (Some (Piece 1 Headed)) (Swallows 1)) (Piece 1 Last) _ eq_refl Logic.I (conj eq_refl Ng))) as H1. clear H. cbn in H1.
  pose proof (TRS _ _ _ _ H1 (TShut (Tst (Some (Piece 1 Last)) Idle))) as H. cbn in H. eexists. exact H.
Qed.
Theorem same_good : node true false good_t /\ node false false good_t /\ tomcat good_t.
Proof. split; [exact (good_node true)|split; [exact (good_node false)|exact good_tomcat]]. Qed.
Theorem apart : node true false sh1 /\ ~ tomcat sh1.
Proof.
  split; [exists (Nst (Some (Piece 0 Headed)) None [] false Dead); exact sh1_node|]. intros (s & R).
  assert (T : tomcat ([Take (Piece 0 Headed); Emit (Item (Some 0) Fin)] ++ [Emit (Item (Some 0) Fin)])) by (apply (tom_front _ [Shut] s); exact R).
  destruct (tom_item _ _ T) as (_ & N). apply (N 0 eq_refl). left. reflexivity.
Qed.
Definition cut_t : list sev := [Take (Piece 0 Headed); Emit (Item (Some 0) Fin); Shut].
Example cut_run : exists ph, joint (pool false) tomcat ph cut_t /\ In (Piece 1 Last) (puts ph) /\ claims ph = [0] /\ right ph cut_t.
Proof.
  assert (R : trun cut_t (Tst (Some (Piece 0 Headed)) Over)).
  { change cut_t with ((([] ++ [Take (Piece 0 Headed)]) ++ [Emit (Item (Some 0) Fin)]) ++ [Shut]). eapply TRS; [|apply (TShut (Tst (Some (Piece 0 Headed)) (Swallows 0)))]. eapply TRS; [|apply (TFin (Tst (Some (Piece 0 Headed)) (Serves 0 false)) 0 false); reflexivity].
    eapply TRS; [apply TR0|apply (TRead t0); [reflexivity|exact Logic.I|reflexivity]]. }
  assert (J : exists ph, joint (pool false) tomcat ph cut_t /\ In (Piece 1 Last) (puts ph) /\ claims ph = [0]).
  { eexists. split; [eapply (play_run false cut_t [inl (Put (Piece 0 Headed)); inr (Take (Piece 0 Headed)); inr (Emit (Item (Some 0) Fin)); inl (Come Fin); inl (Got 0 Fin); inl (Put (Piece 0 Last)); inl (Put (Piece 1 Last)); inr Shut; inl Leave]); [exact (upto_tomcat _ _ R)|vm_compute; reflexivity]|split; [cbn; auto|reflexivity]]. }
  destruct J as (ph & J & I & C). exists ph. split; [exact J|]. split; [exact I|split; [exact C|]]. exact (tomcat_right _ _ _ (pool_orderly _) J).
Qed.
