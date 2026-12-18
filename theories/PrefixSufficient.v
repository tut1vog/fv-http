(** * Consumed-prefix sufficiency: when acceptance decides the boundary (BC02, BC03, BC05).

    [ParserSpace.wellformed_cannot_decide_boundary] uses a parser that
    needs two bytes to accept but consumes one: it looks ahead past the
    end of the message.  [ConsumedPrefixSufficient] forbids that: the
    consumed prefix on its own is accepted with the same request and close
    flag and nothing left.

    - BC02: [ConsumedPrefixSufficient] is independent of [Stable]:
      [take1] is stable but not consumed-prefix sufficient
      ([take1_not_cps]); [stub] is consumed-prefix sufficient but not
      stable ([stub_not_stable]).
    - BC03: [cps_boundary]: two parsers with [Suffix], [Stable] (accept
      half) and [ConsumedPrefixSufficient], with the same acceptance on
      every input, stop at the same boundary wherever both accept.  Nothing
      here is about HTTP.  [spec_wellformed_plus]: every profile satisfies
      all four constraints (SpecStructure.v), so [profile_boundary] gives
      equal framing from equal acceptance without [Ambiguity.req_unique].
    - BC05: [boundary_not_reading], [boundary_not_close]: the boundary is
      all that these constraints fix; two such parsers with the same
      acceptance and boundaries may read different requests or close
      differently. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Prefix SpRun H1Infer Coverage ParserSpace SpecStructure.
From FvHttp Require Stream.
Import ListNotations.

Definition ConsumedPrefixSufficient (I : parser) : Prop :=
  forall x r rest c u, I x = OAccept r rest c -> x = u ++ rest -> I u = OAccept r [] c.

Definition WellFormedPlus (I : parser) : Prop := WellFormed I /\ ConsumedPrefixSufficient I.

(** ** Profiles *)

Theorem spec_wellformed q : WellFormed (spec q).
Proof.
  split; [|split; [apply spec_progress|apply spec_stable]].
  intros x r rest c E. exact (spec_suffix _ _ _ _ _ E).
Qed.

Theorem spec_wellformed_plus q : WellFormedPlus (spec q).
Proof. split; [apply spec_wellformed|intros x r rest c u E Hx; exact (spec_cps _ _ _ _ _ _ E Hx)]. Qed.

(** ** BC02: independent of stability *)

Lemma take1_not_cps r0 : ~ ConsumedPrefixSufficient (take1 r0).
Proof. intros H. discriminate (H [x41; x41] r0 [x41] false [x41] eq_refl eq_refl). Qed.

(** Accepts exactly one byte, nothing longer. *)
Definition stub (r0 : request) : parser := fun x =>
  match x with [a] => OAccept r0 [] false | [] => ONeedMore | _ => OReject 400 end.

Lemma stub_cps r0 : ConsumedPrefixSufficient (stub r0).
Proof.
  intros [|a [|b x]] r rest c u E Hx; try discriminate. injection E as <- <- <-.
  rewrite app_nil_r in Hx. subst u. reflexivity.
Qed.

Lemma stub_not_stable r0 : ~ Stable (stub r0).
Proof. intros [SA _]. discriminate (SA [x41] [x41] r0 [] false eq_refl). Qed.

(** ** BC03: acceptance decides the boundary *)

Lemma skipn_len_app (a s : bytes) : skipn (length a) (a ++ s) = s.
Proof. induction a as [|b a IH]; [reflexivity|exact IH]. Qed.

Lemma suffix_eq (x a b s1 s2 : bytes) : x = a ++ s1 -> x = b ++ s2 -> length s1 = length s2 -> s1 = s2.
Proof.
  intros H1 H2 Hl. assert (length a = length b) by (apply (f_equal (@length byte)) in H1, H2;
    rewrite length_app in H1, H2; lia).
  rewrite <- (skipn_len_app a s1), <- (skipn_len_app b s2), <- H1, <- H2. congruence.
Qed.

(** One half: the boundary of [I1] is not past that of [I2]. *)
Lemma cps_half I1 I2 x r1 s1 c1 r2 s2 c2 :
  Suffix I1 -> ConsumedPrefixSufficient I1 -> Stable I2 -> (forall x, acc (I1 x) = acc (I2 x)) ->
  I1 x = OAccept r1 s1 c1 -> I2 x = OAccept r2 s2 c2 -> length s1 <= length s2.
Proof.
  intros Hs Hc [SA _] Ha E1 E2. destruct (Hs _ _ _ _ E1) as [u ->].
  pose proof (Hc _ _ _ _ u E1 eq_refl) as Eu. pose proof (Ha u) as Hu. unfold acc in Hu. rewrite Eu in Hu.
  destruct (I2 u) as [r' s' c'| |] eqn:E2u; try discriminate.
  pose proof (SA _ s1 _ _ _ E2u) as E. rewrite E2 in E. injection E as _ -> _.
  rewrite length_app. lia.
Qed.

Theorem cps_boundary I1 I2 x r1 s1 c1 r2 s2 c2 :
  Suffix I1 -> Suffix I2 -> Stable I1 -> Stable I2 ->
  ConsumedPrefixSufficient I1 -> ConsumedPrefixSufficient I2 ->
  (forall x, acc (I1 x) = acc (I2 x)) ->
  I1 x = OAccept r1 s1 c1 -> I2 x = OAccept r2 s2 c2 -> s1 = s2.
Proof.
  intros Hs1 Hs2 St1 St2 Hc1 Hc2 Ha E1 E2.
  pose proof (cps_half I1 I2 _ _ _ _ _ _ _ Hs1 Hc1 St2 Ha E1 E2) as L1.
  pose proof (cps_half I2 I1 _ _ _ _ _ _ _ Hs2 Hc2 St1 (fun x => eq_sym (Ha x)) E2 E1) as L2.
  destruct (Hs1 _ _ _ _ E1) as [a Ha1]. destruct (Hs2 _ _ _ _ E2) as [b Hb2].
  apply (suffix_eq x a b); [exact Ha1|exact Hb2|lia].
Qed.

Corollary wellformed_plus_boundary I1 I2 x r1 s1 c1 r2 s2 c2 :
  WellFormedPlus I1 -> WellFormedPlus I2 -> (forall x, acc (I1 x) = acc (I2 x)) ->
  I1 x = OAccept r1 s1 c1 -> I2 x = OAccept r2 s2 c2 -> s1 = s2.
Proof.
  intros [(S1 & _ & T1) C1] [(S2 & _ & T2) C2]. apply cps_boundary; assumption.
Qed.

(** For profiles: equal acceptance gives equal boundaries, by structure
    alone. *)
Corollary profile_boundary p q x r1 s1 c1 r2 s2 c2 :
  (forall x, facc p x = facc q x) ->
  spec p x = OAccept r1 s1 c1 -> spec q x = OAccept r2 s2 c2 -> s1 = s2.
Proof.
  intros He. apply (wellformed_plus_boundary (spec p) (spec q)); [apply spec_wellformed_plus..|exact He].
Qed.

(** ** BC05: the boundary is all *)

Definition take_one (r0 : request) (c0 : bool) : parser := fun x =>
  match x with a :: rest => OAccept r0 rest c0 | [] => ONeedMore end.

Lemma take_one_wfp r0 c0 : WellFormedPlus (take_one r0 c0).
Proof.
  split; [split; [|split; [|split]]|].
  - intros [|a rest] r rest' c E; try discriminate. injection E as _ <- _. exists [a]. reflexivity.
  - intros [|a rest] r rest' c E; try discriminate. injection E as _ <- _. cbn. lia.
  - intros [|a rest] y r rest' c E; try discriminate. injection E as <- <- <-. reflexivity.
  - intros [|a rest] y s E; discriminate.
  - intros [|a rest] r rest' c u E Hx; try discriminate. injection E as <- <- <-.
    destruct u as [|b u]; [cbn in Hx; apply (f_equal (@length byte)) in Hx; cbn in Hx; lia|].
    injection Hx as -> Hu. destruct u as [|b' u]; [reflexivity|].
    apply (f_equal (@length byte)) in Hu. cbn in Hu. rewrite length_app in Hu. lia.
Qed.

Definition req_a : request := mkRequest [] [] (1, 1) [] [] [].
Definition req_b : request := mkRequest [x41] [] (1, 1) [] [] [].

Lemma req_a_b : ~ req_sim req_a req_b.
Proof. intros (H & _). discriminate H. Qed.

Theorem boundary_not_reading :
  WellFormedPlus (take_one req_a false) /\ WellFormedPlus (take_one req_b false) /\
  (forall x, acc (take_one req_a false x) = acc (take_one req_b false x)) /\
  (forall x r1 s1 c1 r2 s2 c2, take_one req_a false x = OAccept r1 s1 c1 ->
     take_one req_b false x = OAccept r2 s2 c2 -> s1 = s2 /\ c1 = c2 /\ ~ req_sim r1 r2).
Proof.
  split; [apply take_one_wfp|]. split; [apply take_one_wfp|]. split; [intros [|a x]; reflexivity|].
  intros [|a x] r1 s1 c1 r2 s2 c2 E1 E2; try discriminate.
  injection E1 as <- <- <-. injection E2 as <- <- <-. split; [reflexivity|split; [reflexivity|apply req_a_b]].
Qed.

Theorem boundary_not_close r0 :
  WellFormedPlus (take_one r0 false) /\ WellFormedPlus (take_one r0 true) /\
  (forall x, acc (take_one r0 false x) = acc (take_one r0 true x)) /\
  (forall x r1 s1 c1 r2 s2 c2, take_one r0 false x = OAccept r1 s1 c1 ->
     take_one r0 true x = OAccept r2 s2 c2 -> s1 = s2 /\ r1 = r2 /\ c1 <> c2).
Proof.
  split; [apply take_one_wfp|]. split; [apply take_one_wfp|]. split; [intros [|a x]; reflexivity|].
  intros [|a x] r1 s1 c1 r2 s2 c2 E1 E2; try discriminate.
  injection E1 as <- <- <-. injection E2 as <- <- <-. split; [reflexivity|split; [reflexivity|discriminate]].
Qed.
