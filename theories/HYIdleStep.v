(** Recover the generation cut without a quiet interval hypothesis. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Mono Response RRole H1Ser
 HFContext HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist
 HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXPairEx
 HYIdle HYTimeout.
Import ListNotations String.StringSyntax.
From FvHttp Require Import HY408Run.
(** Even a halt recorded as a Pass consumes no bytes. *)
Lemma halted_event c d a e b z :
  XRun c d (a ++ e :: b) z -> s_mode (snd (replay a)) = Halted ->
  s_mode (snd (replay (a ++ [e]))) = Halted /\
  unread (a ++ [e]) = unread a ++ arrival e.
Proof.
  intros R H. destruct (occurs_before _ _ _ _ _ _ R) as [O _].
  unfold unread. rewrite replay_snoc. destruct e;
    cbn [xapply snd sapply s_mode s_in arrival] in *;
    rewrite ?app_nil_r, ?H; try solve [auto].
  all: cbn [Occurs server_ev] in O; destruct O as [O _]; cbn [SOccurs] in O; rewrite ?H in O.
  all: try solve [intuition discriminate].
  all: try match goal with
    | O : _ /\ Reads1 _ _ _ Halted _ (Some _) _ _ /\ _ |- _ =>
      destruct O as (_ & A & _); inversion A
    end.
  all: try (destruct O as [_ [[D _]|[_ [E F]]]]; [discriminate|subst;rewrite Nat.sub_diag;auto]).
  all: try (destruct cl;auto).
Qed.

Lemma halted_gap c d a u b z :
  XRun c d (a ++ u ++ b) z -> s_mode (snd (replay a)) = Halted ->
  unread (a ++ u) = unread a ++ flat_map arrival u.
Proof.
  revert a. induction u as [|e u IH]; intros a R H; [now rewrite !app_nil_r|].
  destruct (halted_event c d a e (u ++ b) z R H) as [M E].
  change (e :: u) with ([e] ++ u). rewrite app_assoc, IH, E; auto.
  - cbn. now rewrite app_assoc.
  - now rewrite <- app_assoc.
Qed.

Theorem at_generation c d a u b i m lo hi mode due gs cl z :
  let mark := XsTake i (Idled m) lo hi mode due in
  XRun c d (a ++ mark :: u ++ XsAnswer i gs cl :: b) z ->
  blank (unread a) = true /\
  unread ((a ++ [mark]) ++ u) = unread a ++ flat_map arrival u /\
  Answers (snd (replay ((a ++ [mark]) ++ u))) i gs.
Proof.
  intros mark R.
  destruct (recover_idle _ _ _ _ _ _ _ _ _ _ _ R) as (B & _ & _ & _ & M & _).
  split; [exact B|]. split.
  - rewrite (halted_gap c d _ _ (XsAnswer i gs cl :: b) z).
    + unfold unread. rewrite replay_snoc.
      destruct (occurs_before _ _ _ _ _ _ R) as [[[_ [L _]] _] _].
      unfold mark in *. cbn [xapply snd sapply s_in]. inversion L; subst; congruence.
    + now rewrite <- app_assoc.
    + rewrite replay_snoc. exact M.
  - rewrite <- (app_assoc a [mark] u). change ([mark] ++ u) with (mark :: u).
    refine (proj2 (occurs_before c d (a ++ mark :: u) (XsAnswer i gs cl) b z _)).
    now rewrite <- app_assoc.
Qed.

Theorem in_flight :
  exec (used [x47]) /\ unread (before [x47]) = unread start ++ [x47] /\
  Answers (snd (replay (before [x47]))) 0 [packet].
Proof.
  pose proof (proj1 (proj2 two_times)) as R. split; [exact R|].
  exact (proj2 (at_generation cl2 origin_idle start [XsArrive [x47]]
    [XsWrite text; XcArrive text; XcRead 0 timeout 0 (length text) true MClosed]
    0 (B "GET") 0 0 Halted true [packet] true (replay (used [x47])) R)).
Qed.

Definition pause := XsPass 0 0 Halted.
Theorem nonquiet :
  exec ((idle ++ [pause]) ++ [XsAnswer 0 [packet] true]) /\
  ~ Forall quiet [pause] /\ unread (idle ++ [pause]) = [].
Proof.
  split; [|split; [intros H; inversion H; contradiction|reflexivity]].
  apply extend.
  - apply extend; [exact marked|].
    split; [|split; [reflexivity|repeat split; try discriminate; vm_compute; lia]].
    split; [|split; [exists (ser query);reflexivity|apply fin_same]].
    split; [reflexivity|]. right. repeat split. discriminate.
  - pose proof (answered [] (ex_intro _ (ser query) eq_refl)) as R.
    destruct (xrun_last _ _ _ _ _ R) as (w & P & O & F & E).
    rewrite (xrun_state _ _ _ _ P) in *.
    split; [exact O|]. split; [reflexivity|exact E].
Qed.
