(** * SD-2.0-VI: what happened, and what can be told of it (SD2-F16)

    [Bad] is what is asked about an execution, here
    [TRActual.ActualDesync]; an observation has the executions that match
    it.  Three answers about an observation, none of them about how an
    interface is written:

    - [Certified]: no execution that matches is bad; [Detected]: every one
      is; [Unsettled]: neither.  Each of them asks that one matches; where
      none does the observation is [Invalid], and that is a fourth answer
      ([invalid_apart]).
    - [answers_apart], [certified_sound], [detected_sound].
    - [blind_unsettled], [blind_judge]: two executions that look the same
      and differ in this leave it unsettled, for every judge.
      [settled_or]: and unless there are such two, it is not unsettled.
    - [finer]: seeing more settles no less.
    - [whole_settled]: with the whole execution in view nothing is
      unsettled.  So an [Unsettled] given to an execution that is known in
      full is a shortcoming of the interface. *)
From Stdlib Require Import List.
Set Default Goal Selector "!".
Section Observe.
Context {E O : Type}.
Variables (Reach : E -> Prop) (Matches : E -> O -> Prop) (Bad : E -> Prop).
Definition Gamma (o : O) (e : E) : Prop := Reach e /\ Matches e o.
Definition Certified (o : O) : Prop := (exists e, Gamma o e) /\ forall e, Gamma o e -> ~ Bad e.
Definition Detected (o : O) : Prop := (exists e, Gamma o e) /\ forall e, Gamma o e -> Bad e.
Definition Unsettled (o : O) : Prop := (exists e, Gamma o e) /\ ~ Certified o /\ ~ Detected o.
Definition Invalid (o : O) : Prop := ~ exists e, Gamma o e.
Theorem invalid_apart o : Invalid o -> ~ Certified o /\ ~ Detected o /\ ~ Unsettled o.
Proof. intros N. repeat split; intros (Ex & _); exact (N Ex). Qed.
Theorem answers_apart o : ~ (Certified o /\ Detected o) /\ ~ (Certified o /\ Unsettled o) /\ ~ (Detected o /\ Unsettled o).
Proof. split; [intros (((e & G) & A) & (_ & B)); exact (A e G (B e G))|]. unfold Unsettled. tauto. Qed.
Theorem certified_sound o e : Gamma o e -> Certified o -> ~ Bad e.
Proof. intros G (_ & A). exact (A e G). Qed.
Theorem detected_sound o e : Gamma o e -> Detected o -> Bad e.
Proof. intros G (_ & A). exact (A e G). Qed.
Definition Blind (o : O) : Prop := exists e e', Gamma o e /\ Gamma o e' /\ Bad e /\ ~ Bad e'.
Theorem blind_unsettled o : Blind o -> Unsettled o.
Proof. intros (e & e' & G & G' & B & N). split; [eauto|]. split; [intros (_ & A); exact (A e G B)|intros (_ & A); exact (N (A e' G'))]. Qed.
Theorem blind_judge : (exists o, Blind o) -> ~ exists judge : O -> Prop, forall o e, Gamma o e -> (judge o <-> Bad e).
Proof. intros (o & e & e' & G & G' & B & N) (j & J). apply N, (J _ _ G'), (J _ _ G), B. Qed.
Theorem settled_or o : (forall e, Bad e \/ ~ Bad e) -> Unsettled o -> ~ ~ Blind o.
Proof.
  intros D (Ex & A & B) N. apply A. split; [exact Ex|]. intros e G Be. apply B. split; [exact Ex|]. intros e' G'. destruct (D e') as [H|H]; [exact H|]. destruct N. exists e, e'. auto.
Qed.
End Observe.
Theorem finer {E O O'} (Reach : E -> Prop) (M : E -> O -> Prop) (M' : E -> O' -> Prop) Bad o o' : (exists e, Gamma Reach M' o' e) -> (forall e, M' e o' -> M e o) ->
  (Certified Reach M Bad o -> Certified Reach M' Bad o') /\ (Detected Reach M Bad o -> Detected Reach M' Bad o').
Proof. intros Ex H. split; intros (_ & A); (split; [exact Ex|]); intros e (R & Q); apply A; split; auto. Qed.
Theorem whole_settled {E} (Reach Bad : E -> Prop) e : Reach e -> (Certified Reach eq Bad e <-> ~ Bad e) /\ (Detected Reach eq Bad e <-> Bad e) /\ ~ Unsettled Reach eq Bad e.
Proof.
  intros R. assert (Ex : exists e0, Gamma Reach eq e e0) by (exists e; split; auto). assert (C : Certified Reach eq Bad e <-> ~ Bad e) by (split; [intros (_ & A); apply A; split; auto|intros N; split; [exact Ex|intros e0 (_ & ->); exact N]]).
  assert (D : Detected Reach eq Bad e <-> Bad e) by (split; [intros (_ & A); apply A; split; auto|intros N; split; [exact Ex|intros e0 (_ & ->); exact N]]). split; [exact C|]. split; [exact D|]. intros (_ & A & B). rewrite C in A. rewrite D in B. exact (A B).
Qed.
