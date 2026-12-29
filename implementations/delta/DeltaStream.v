(** * IV980 (file DeltaStream): what HF-X can carry of a response that is
      passed on while it comes

    In an execution of HF-X the server generates a response with its whole
    text ([XsAnswer], [XsEarly]) and writes that text in parts of any size
    ([XsWrite]).  For a streaming proxy the two are apart: when the first
    part is written the rest is not known yet.

    What HF-X can carry:
    - [front_run], [front_shut]: once a text is generated, there is an
      execution that has written any front part of it, and one that then
      shuts the connection.  So each history that is over, with its whole or
      cut response, has an execution, when the text is known.

    What it cannot:
    - [next_fixed]: when a part of a text is written and a part is not, the
      next octet is the same in all executions that go on from there;
    - [no_follower]: so one execution with the octets written so far, and
      with something generated that is not written ([Unwritten]), cannot go
      on to both of two contents [a] and [b] that the functions of the
      streaming program ([opens], [part]) allow.  Not shown: that both come
      after one reachable state of the two programs together.

    What is missing is one event of the server that starts a response (head
    and delimiter) and one that adds content to it, with the text of the
    message known when it ends.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Mono SpRun Response RRole HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets.
From IVLife Require Import RplyLook RplyPart.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section OF.
Variables (c : ccfg) (d : scfg).
Local Abbreviation Run := (XRun c d).

(** Some of what was generated is not written. *)
Definition Unwritten (t : list xev) : Prop := length (outs ToClient t) < length (texts (mades ToClient t)).
Lemma outs_front t b : Run t b -> texts (mades ToClient t) = outs ToClient t ++ to_go ToClient b.
Proof. intros R. exact (proj2 (mades_tile _ _ _ _ _ R)). Qed.
Theorem next_fixed t t1 t2 b b1 b2 x y : Run t b -> Unwritten t -> Run (t ++ t1) b1 -> Run (t ++ t2) b2 ->
  nth_error (outs ToClient (t ++ t1)) (length (outs ToClient t)) = Some x -> nth_error (outs ToClient (t ++ t2)) (length (outs ToClient t)) = Some y -> x = y.
Proof.
  intros R U R1 R2 H1 H2. unfold Unwritten in U.
  assert (G : forall t' b' z, Run (t ++ t') b' -> nth_error (outs ToClient (t ++ t')) (length (outs ToClient t)) = Some z -> nth_error (texts (mades ToClient t)) (length (outs ToClient t)) = Some z).
  { intros t' b' z R' H. assert (E : nth_error (texts (mades ToClient (t ++ t'))) (length (outs ToClient t)) = Some z).
    { rewrite (outs_front _ _ R'). rewrite nth_error_app1; [exact H|]. apply nth_error_Some. congruence. }
    unfold mades in *. rewrite flat_map_app, texts_app, nth_error_app1 in E by exact U. exact E. }
  pose proof (G _ _ _ R1 H1) as Q1. pose proof (G _ _ _ R2 H2) as Q2. congruence.
Qed.

(** ** What can be carried: any front part, and the end after it *)
Theorem front_run t b v u : Run t b -> s_left (snd b) = v ++ u -> s_write (snd b) = WOpen \/ s_write (snd b) = WLast ->
  exists b', Run (t ++ [XsWrite v]) b' /\ outs ToClient (t ++ [XsWrite v]) = outs ToClient t ++ v /\ s_left (snd b') = u /\ s_write (snd b') = s_write (snd b).
Proof.
  intros R L W. pose proof (xrun_jrun _ _ _ _ R) as J. exists (xapply (XsWrite v) b). split; [|split; [|split]].
  - eapply XR_step; [exact R|]. destruct b as [k s]. destruct (conn_ends _ _ _ _ J) as (_ & _ & A & B). split; [|split; [reflexivity|]]; cbn [xfacts fst snd] in *; [|eauto].
    split; [cbn [SOccurs]; split; [eauto|tauto]|]. cbn. split; [exact A|]. intros Q1 Q2; congruence.
  - unfold outs. rewrite snoc_flat. reflexivity.
  - cbn. rewrite L. apply skipn_cut. reflexivity.
  - reflexivity.
Qed.
Theorem front_shut t b : Run t b -> s_write (snd b) <> WGone -> exists b', Run (t ++ [XsShut]) b' /\ outs ToClient (t ++ [XsShut]) = outs ToClient t /\ s_left (snd b') = s_left (snd b) /\ s_write (snd b') = WShut.
Proof.
  intros R W. pose proof (xrun_jrun _ _ _ _ R) as J. exists (xapply XsShut b). split; [|split; [|split; reflexivity]].
  - eapply XR_step; [exact R|]. destruct b as [k s]. destruct (conn_ends _ _ _ _ J) as (_ & _ & A & B). split; [|split; [reflexivity|exact I]].
    split; [exact W|]. cbn. split; [exact A|]. intros Q1 Q2; congruence.
  - unfold outs. rewrite snoc_flat. apply app_nil_r.
Qed.

(** ** No execution with something unwritten goes on to two contents *)
Theorem no_follower m x h ka a b (E : bytes -> list xev) : opens m x = Some h -> a <> b ->
  (forall y, y = [] \/ y = [a] \/ y = [b] -> (exists s, Run (E y) s) /\ (exists u, E y = E [] ++ u) /\
    outs ToClient (E y) = part ka h (x ++ y) (length (content h (x ++ y)))) ->
  Unwritten (E []) -> False.
Proof.
  intros O Ne H U. destruct (H [] ltac:(auto)) as ((s0 & R0) & _ & W0). destruct (H [a] ltac:(auto)) as ((s1 & R1) & (u1 & E1) & W1). destruct (H [b] ltac:(auto)) as ((s2 & R2) & (u2 & E2) & W2).
  rewrite E1 in *. rewrite E2 in *. rewrite app_nil_r in W0.
  assert (N : forall z, nth_error (part ka h (x ++ [z]) (length (content h (x ++ [z])))) (length (outs ToClient (E []))) = Some z).
  { intros z. destruct (opens_more _ _ _ [z] O) as (_ & _ & C). rewrite W0. unfold part. rewrite C, !firstn_all, app_assoc, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  apply Ne. eapply next_fixed; [exact R0|exact U|exact R1|exact R2|rewrite W1; apply N|rewrite W2; apply N].
Qed.
End OF.
