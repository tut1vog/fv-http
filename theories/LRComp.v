(** * LR-III-C: partial theories that complement each other

    Built on [LRHet].  The region of a part is any set of objects on which it
    has something to say: where it answers ([LRHet.Answers]), where it says
    yes, where it says no.  No candidate is proposed.

    - LR51.  [status], [status_spec], [status_iff]: outside, silent, yes and no are four
      different states of a family at an object; sound parts have no fifth,
      a conflict.
    - LR52, LR53.  [gain_iff]: the union says strictly more than every part
      exactly when there is a part and for every part some other says something that it does not.
      [top_no_gain], [gain_or_top]: there is no gain when one part has it
      all, and on a finite domain one of the two holds and it is decided.
    - LR54.  [redundant_iff]: a part can go exactly when the others cover it.
      [dominated_redundant], [redundant_not_dominated]: no single one need.
      [not_both]: two parts can each go and not both.  [prune]: some part of
      the list has it all with nothing redundant, not always the smallest
      ([irreducible_not_smallest]).  [remove_ask]: the answers
      stay the same.  [http_redundancy]: the relation table and the joint
      observation both answer both targets; only one keeps where the bytes
      come from, only the other can be continued.
    - LR55, LR56.  [levels], [pairwise_not_all]: separate, compatible and
      realised explanations; for three theories, a common object for every
      two is not one for all, nor in a chain ([weak_chain]) unless what is
      shared takes the same values on both sides ([strong_chain]).
      [certain_vacuous].  [http_interface],
      [http_coarse]: writer and reader of one legal execution: the total
      length written is interface enough, nothing is not.
    - LR57.  [recognised]: a test that finds only some of the objects where a
      part applies is enough.  [switch_iff]: when a union goes on.
    - LR58, LN-14.  [nerode_stages]: with operations, extraction in two
      stages is extraction at once.  [partial_coarsest]: with operations
      that are not always enabled, there is a coarsest observation if it has
      to tell which are; [LRAbs.no_coarsest] is without that.
    - LR59.  [d1_no_gain]: for the two targets on single executions T1
      answers all, so that no family that has it says more.
      [d1_questions], [d1_gain]: over four questions (the targets, where the
      bytes come from, the targets after more reads) T1 with the joint
      observation says more than each, and the relation table adds nothing.
      [d1_one_number]: T1 with where consumption ended keeps all four alone;
      it is not the least that does ([d1_not_coarsest]), and none is
      ([no_coarsest_four]) unless which reads are legal is told as well
      ([coarsest_enabled]).  [three_abilities]: which observations tell that
      and can be updated.  [guar_exec]: what TD-alpha guarantees, on each
      execution.  [contract_probe]: for "safe with every
      writer of the language" a contract only says yes and a run only says
      no; each is sound, and in one synthetic instance neither is complete and
      together they say more. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes PSRealize JDDomain JDLift JCLocal JCComp TDContext TDLayer TDContract TDJoint TDBeta TDAlphaDef TDAlphaReach LRCorr LRAbs LRHet.
Import ListNotations.

(** ** LR51 *)
Inductive state : Type := Outside | Silent | Says_yes | Says_no.
Section Status.
  Variables (D I : Type) (O : I -> Type) (App : D -> I -> Prop) (al : forall i, D -> O i) (Q : D -> Prop) (V : forall i, O i -> option bool).
  Variable (app_dec : forall d i, {App d i} + {~ App d i}).
  Definition status (js : list I) (d : D) : state :=
    match ask D I O App al V app_dec js d with
    | Some true => Says_yes | Some false => Says_no
    | None => if existsb (fun i => if app_dec d i then true else false) js then Silent else Outside
    end.
  Theorem status_spec js d : (forall i, In i js -> Sound D I O App al Q V i) ->
    match status js d with
    | Outside => ~ CoveredDomain D I App js d
    | Silent => CoveredDomain D I App js d /\ ~ CoveredAnswer D I O App al V js d
    | Says_yes => Q d /\ CoveredAnswer D I O App al V js d
    | Says_no => ~ Q d /\ CoveredAnswer D I O App al V js d
    end.
  Proof.
    intros S. pose proof (ask_sound D I O App al Q V app_dec js d S) as H. pose proof (ask_some D I O App al V app_dec js d) as K. unfold status.
    destruct (ask D I O App al V app_dec js d) as [[|]|]; [split; [exact H|apply K; discriminate]|split; [exact H|apply K; discriminate]|].
    destruct (existsb _ js) eqn:E.
    - split; [|intros C; apply (proj2 K C); reflexivity]. apply existsb_exists in E as (i & J & A). exists i. split; [exact J|]. destruct (app_dec d i); [assumption|discriminate A].
    - intros (i & J & A). rewrite <- not_true_iff_false in E. apply E, existsb_exists. exists i. split; [exact J|]. destruct (app_dec d i); [reflexivity|contradiction].
  Qed.

  Theorem status_iff js d : (forall i, In i js -> Sound D I O App al Q V i) ->
    (status js d = Outside <-> ~ CoveredDomain D I App js d) /\
    (status js d = Silent <-> CoveredDomain D I App js d /\ ~ CoveredAnswer D I O App al V js d) /\
    (status js d = Says_yes <-> Q d /\ CoveredAnswer D I O App al V js d) /\
    (status js d = Says_no <-> ~ Q d /\ CoveredAnswer D I O App al V js d).
  Proof.
    intros S. pose proof (status_spec js d S) as H.
    assert (C : CoveredAnswer D I O App al V js d -> CoveredDomain D I App js d) by (intros (i & J & A & _); exists i; auto).
    destruct (status js d); cbn in H; repeat split; intros; try discriminate; try reflexivity; tauto.
  Qed.

  (** LR57.  A test that says yes only where the part applies. *)
  Theorem recognised (App' : D -> I -> Prop) i : (forall d, App' d i -> App d i) -> Sound D I O App al Q V i -> Sound D I O App' al Q V i.
  Proof. intros L S d A. exact (S d (L d A)). Qed.
End Status.

(** ** LR52 to LR54: regions *)
Section Regions.
  Variables (D I : Type) (A : I -> D -> Prop).
  Definition total_region (js : list I) (d : D) : Prop := exists i, In i js /\ A i d.
  Definition within_region (X Y : D -> Prop) : Prop := forall d, X d -> Y d.
  Definition strictly (X Y : D -> Prop) : Prop := within_region X Y /\ exists d, Y d /\ ~ X d.
  (** Of at least one part: of none, the second half holds of itself. *)
  Definition Gain (js : list I) : Prop := js <> [] /\ forall i, In i js -> strictly (A i) (total_region js).

  Lemma part_within js i : In i js -> within_region (A i) (total_region js).
  Proof. intros J d H. exists i. auto. Qed.
  Theorem gain_iff js : Gain js <-> js <> [] /\ forall i, In i js -> exists j d, In j js /\ A j d /\ ~ A i d.
  Proof.
    split; intros (Ne & H); (split; [exact Ne|]); intros i J.
    - destruct (H i J) as (_ & d & (j & Jj & B) & N). exists j, d. auto.
    - destruct (H i J) as (j & d & Jj & B & N). split; [exact (part_within js i J)|]. exists d. split; [exists j; auto|exact N].
  Qed.
  Corollary gain_two i j : Gain [i; j] <-> (exists d, A j d /\ ~ A i d) /\ (exists d, A i d /\ ~ A j d).
  Proof.
    rewrite gain_iff. split.
    - intros (_ & H). split; [destruct (H i) as (k & d & K & B & N)|destruct (H j) as (k & d & K & B & N)]; cbn in *; auto;
        exists d; destruct K as [<-|[<-|[]]]; auto; contradiction.
    - intros ((d & B & N) & (d' & B' & N')). split; [discriminate|]. intros k [<-|[<-|[]]]; [exists j, d|exists i, d']; cbn; auto.
  Qed.
  Theorem top_no_gain js i : In i js -> within_region (total_region js) (A i) -> ~ Gain js.
  Proof. intros J T (_ & G). destruct (G i J) as (_ & d & B & N). exact (N (T d B)). Qed.

  Hypothesis (A_dec : forall i d, {A i d} + {~ A i d}).
  Lemma total_dec js d : {total_region js d} + {~ total_region js d}.
  Proof.
    destruct (Exists_dec (fun i => A i d) js (fun i => A_dec i d)) as [E|N]; rewrite Exists_exists in *; [left; exact E|right; exact N].
  Qed.
  Theorem gain_or_top (ds : list D) js : js <> [] -> (forall d, In d ds) -> {exists i, In i js /\ within_region (total_region js) (A i)} + {Gain js}.
  Proof.
    intros Ne F. set (P := fun i => Forall (fun d => total_region js d -> A i d) ds).
    assert (Pd : forall i, {P i} + {~ P i}).
    { intros i. apply Forall_dec. intros d. destruct (A_dec i d) as [Y|N]; [left; auto|]. destruct (total_dec js d) as [Y|N']; [right; auto|left; contradiction]. }
    destruct (Exists_dec P js Pd) as [E|N].
    - left. apply Exists_exists in E as (i & J & H). exists i. split; [exact J|]. intros d. exact (proj1 (Forall_forall _ _) H d (F d)).
    - right. split; [exact Ne|]. intros i J. split; [exact (part_within js i J)|]. assert (NP : ~ P i) by (intros H; apply N, Exists_exists; exists i; auto).
      apply neg_Forall_Exists_neg in NP; [|intros d; destruct (A_dec i d) as [Y|N1]; [left; auto|]; destruct (total_dec js d) as [Y|N2]; [right; auto|left; contradiction]].
      apply Exists_exists in NP as (d & _ & H). exists d. destruct (total_dec js d) as [T|T]; [|destruct H; contradiction]. split; [exact T|]. intros Y. apply H. auto.
  Qed.

  Hypothesis (I_dec : forall i j : I, {i = j} + {i <> j}).
  Definition Redundant (i : I) (js : list I) : Prop := within_region (A i) (total_region (remove I_dec i js)).
  Lemma in_remove_iff i j js : In j (remove I_dec i js) <-> In j js /\ j <> i.
  Proof. split; [apply in_remove|intros (J & N); apply in_in_remove; assumption]. Qed.
  Theorem redundant_iff i js : In i js -> (Redundant i js <-> forall d, total_region js d <-> total_region (remove I_dec i js) d).
  Proof.
    intros J. split.
    - intros R d. split; intros (j & Jj & B).
      + destruct (I_dec j i) as [->|N]; [exact (R d B)|]. exists j. split; [apply in_remove_iff; auto|exact B].
      + exists j. split; [exact (proj1 (proj1 (in_remove_iff i j js) Jj))|exact B].
    - intros H d B. apply H. exists i. auto.
  Qed.
  Theorem dominated_redundant i j js : In j js -> j <> i -> within_region (A i) (A j) -> Redundant i js.
  Proof. intros J N L d B. exists j. split; [apply in_remove_iff; auto|exact (L d B)]. Qed.

  (** Take redundant parts away, one at a time.  What is left cannot lose a
      part; it need not be the smallest ([irreducible_not_smallest]). *)
  Theorem prune : (forall i js, {Redundant i js} + {~ Redundant i js}) -> forall js, exists ks, incl ks js /\
    (forall d, total_region js d <-> total_region ks d) /\ forall i, In i ks -> ~ Redundant i ks.
  Proof.
    intros Rd js. remember (length js) as n eqn:L. revert js L. induction n as [n IH] using lt_wf_ind. intros js ->.
    destruct (Exists_dec (fun i => Redundant i js) js (fun i => Rd i js)) as [E|N].
    - apply Exists_exists in E as (i & J & R). destruct (IH (length (remove I_dec i js)) (remove_length_lt I_dec js i J) _ eq_refl) as (ks & S & T & M).
      exists ks. split; [intros k K; exact (proj1 (proj1 (in_remove_iff i k js) (S k K)))|]. split; [|exact M].
      intros d. rewrite <- T. exact (proj1 (redundant_iff i js J) R d).
    - exists js. split; [apply incl_refl|]. split; [reflexivity|]. intros i J R. apply N, Exists_exists. exists i. auto.
  Qed.
End Regions.

(** The third part is covered by the first two together, by neither alone. *)
Theorem redundant_not_dominated : let A := fun (i d : nat) => i = 2 \/ i = d in
  (forall d : bool, let r := fun i (b : bool) => A i (if b then 1 else 0) in total_region bool nat r [0; 1; 2] d <-> total_region bool nat r [0; 1] d) /\
  ~ within_region bool (fun b => A 2 (if b then 1 else 0)) (fun b => A 0 (if b then 1 else 0)) /\
  ~ within_region bool (fun b => A 2 (if b then 1 else 0)) (fun b => A 1 (if b then 1 else 0)).
Proof.
  cbn zeta. split; [|split].
  - intros d. split; [intros _|intros (i & J & B); exists i; split; [cbn in *; tauto|exact B]]. destruct d; [exists 1|exists 0]; cbn; auto.
  - intros H. destruct (H true (or_introl eq_refl)) as [E|E]; discriminate E.
  - intros H. destruct (H false (or_introl eq_refl)) as [E|E]; discriminate E.
Qed.
Theorem not_both : let A := fun (_ : bool) (_ : unit) => True in
  Redundant unit bool A bool_dec true [true; false] /\ Redundant unit bool A bool_dec false [true; false] /\
  total_region unit bool A [true; false] tt /\ ~ total_region unit bool A (remove bool_dec false (remove bool_dec true [true; false])) tt.
Proof.
  cbn. repeat split.
  - intros d _. exists false. cbn. auto.
  - intros d _. exists true. cbn. auto.
  - exists true. cbn. auto.
  - intros (i & [] & _).
Qed.

(** Three parts that each cover one object, and one that covers all. *)
Theorem irreducible_not_smallest : let A := fun (i d : nat) => d < 3 /\ (i = 3 \/ i = d) in
  (forall d, total_region nat nat A [3; 0; 1; 2] d <-> total_region nat nat A [0; 1; 2] d) /\
  (forall i, In i [0; 1; 2] -> ~ Redundant nat nat A Nat.eq_dec i [0; 1; 2]) /\
  (forall d, total_region nat nat A [3; 0; 1; 2] d <-> total_region nat nat A [3] d).
Proof.
  cbn zeta. split; [|split].
  - intros d. split; [|intros (i & J & B); exists i; split; [right; exact J|exact B]].
    intros (_ & _ & L & _). exists d. split; [cbn; lia|]. split; [exact L|right; reflexivity].
  - intros i J R. destruct (R i) as (j & K & _ & [E|E]); [cbn in J; split; [lia|right; reflexivity]| |];
      apply in_remove_iff in K as (K & N); [cbn in K; lia|congruence].
  - intros d. split; [intros (_ & _ & L & _); exists 3; cbn; auto|intros (i & J & B); exists i; split; [cbn in *; tauto|exact B]].
Qed.

(** The answers of the family do not change. *)
Theorem remove_ask (D I : Type) (O : I -> Type) (App : D -> I -> Prop) (al : forall i, D -> O i) (Q : D -> Prop) (V : forall i, O i -> option bool)
  (app_dec : forall d i, {App d i} + {~ App d i}) (I_dec : forall i j : I, {i = j} + {i <> j}) i js :
  (forall j, In j js -> Sound D I O App al Q V j) -> In i js -> Redundant D I (Answers D I O App al V) I_dec i js ->
  forall d, ask D I O App al V app_dec js d = ask D I O App al V app_dec (remove I_dec i js) d.
Proof.
  intros S J R d. set (ks := remove I_dec i js). assert (L : incl ks js) by (intros k K; exact (proj1 (in_remove _ _ _ _ K))).
  destruct (ask D I O App al V app_dec ks d) as [b|] eqn:E; [exact (ask_more D I O App al Q V app_dec ks js d b L S E)|].
  destruct (ask D I O App al V app_dec js d) as [b|] eqn:E'; [|reflexivity]. exfalso.
  assert (C : CoveredAnswer D I O App al V js d) by (apply (ask_some D I O App al V app_dec); congruence).
  apply (proj1 (redundant_iff D I (Answers D I O App al V) I_dec i js J) R d) in C. apply (ask_some D I O App al V app_dec) in C. exact (C E).
Qed.

(** Two observations of legal executions.  Both answer both targets. *)
Theorem http_redundancy :
  (forall e e', Legal e -> Legal e' -> table e = table e' -> (QCross e <-> QCross e') /\ (QEnd e <-> QEnd e')) /\
  (forall e e', Legal e -> Legal e' -> joint e = joint e' -> (QCross e <-> QCross e') /\ (QEnd e <-> QEnd e')) /\
  (forall e e', table e = table e' -> origin e = origin e') /\
  (exists e e', Legal e /\ Legal e' /\ joint e = joint e' /\ origin e <> origin e') /\
  (forall e e' x, joint e = joint e' -> joint (ext e x) = joint (ext e' x)) /\
  (exists e e' x, Legal e /\ Legal e' /\ table e = table e' /\ Legal (ext e x) /\ Legal (ext e' x) /\ ~ QEnd (ext e x) /\ QEnd (ext e' x)).
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - intros e e' _ _ E. rewrite <- !table_cross, <- !table_end, E. split; reflexivity.
  - intros e e' L L' E. rewrite <- !qcrossb_spec, <- !qendb_spec. pose proof (flags_spec e L) as F. pose proof (flags_spec e' L') as F'.
    rewrite E, F' in F. injection F as -> ->. split; reflexivity.
  - intros e e' E. rewrite !table_origin, E. reflexivity.
  - destruct joint_no_origin as (L1 & L2 & _ & E & N). exists eo1, eo2. auto.
  - intros e e' x E. rewrite !joint_ext, E. reflexivity.
  - exists ex1, ex2, (2, 2). split; [legal|]. split; [legal|]. split; [reflexivity|]. split; [legal|]. split; [legal|]. rewrite <- !qendb_spec. split; [discriminate|reflexivity].
Qed.

(** ** LR55, LR56 *)
Theorem levels (D1 D2 S D : Type) (s1 : D1 -> S) (s2 : D2 -> S) (p1 : D -> D1) (p2 : D -> D2) P1 P2 : (forall d, s1 (p1 d) = s2 (p2 d)) ->
  (realized D1 D2 D p1 p2 P1 P2 -> glued D1 D2 S s1 s2 P1 P2) /\ (glued D1 D2 S s1 s2 P1 P2 -> (exists d1, P1 d1) /\ exists d2, P2 d2).
Proof. intros C. split; [exact (realized_glued D1 D2 S s1 s2 D p1 p2 P1 P2 C)|]. intros (d1 & d2 & _ & A & B). split; [exists d1; exact A|exists d2; exact B]. Qed.
(** Every two of three descriptions fit one object, and no object fits all. *)
Theorem pairwise_not_all : exists P : nat -> nat -> Prop,
  (forall i j, i < 3 -> j < 3 -> exists d, P i d /\ P j d) /\ ~ exists d, forall i, i < 3 -> P i d.
Proof.
  exists (fun i d => d < 3 /\ d <> i). split.
  - intros i j Hi Hj. destruct (Nat.eq_dec 0 i), (Nat.eq_dec 0 j), (Nat.eq_dec 1 i), (Nat.eq_dec 1 j); try (exists 0; lia); try (exists 1; lia); exists 2; lia.
  - intros (d & H). destruct (H 0 ltac:(lia)) as (L & _). destruct (H d L) as (_ & N). exact (N eq_refl).
Qed.
(** Three descriptions in a chain: the first and the second share [b], the
    second and the third share [c], the ends share nothing.  A pair of values
    that agree for each two is not enough. *)
Theorem weak_chain : exists (R1 : unit -> bool -> Prop) (R2 : bool -> bool -> Prop) (R3 : bool -> unit -> Prop),
  (exists a b c, R1 a b /\ R2 b c) /\ (exists b c d, R2 b c /\ R3 c d) /\ (exists a b c d, R1 a b /\ R3 c d) /\
  ~ exists a b c d, R1 a b /\ R2 b c /\ R3 c d.
Proof.
  exists (fun _ b => b = false), (fun b c => b = c), (fun c _ => c = true).
  split; [exists tt, false, false; auto|]. split; [exists true, true, tt; auto|]. split; [exists tt, false, true, tt; auto|].
  intros (a & b & c & d & E1 & E2 & E3). congruence.
Qed.
(** With the same values on what is shared, it is: every part of the middle
    one extends to all three. *)
Theorem strong_chain (A B C D : Type) (R1 : A -> B -> Prop) (R2 : B -> C -> Prop) (R3 : C -> D -> Prop) :
  (forall b, (exists a, R1 a b) <-> exists c, R2 b c) -> (forall c, (exists b, R2 b c) <-> exists d, R3 c d) ->
  (forall a b, R1 a b -> exists c d, R2 b c /\ R3 c d) /\ (forall b c, R2 b c -> exists a d, R1 a b /\ R3 c d) /\ (forall c d, R3 c d -> exists a b, R1 a b /\ R2 b c).
Proof.
  intros H K. split; [|split].
  - intros a b r. destruct (proj1 (H b) (ex_intro _ a r)) as (c & s). destruct (proj1 (K c) (ex_intro _ b s)) as (d & t). eauto.
  - intros b c s. destruct (proj2 (H b) (ex_intro _ c s)) as (a & r). destruct (proj1 (K c) (ex_intro _ b s)) as (d & t). eauto.
  - intros c d t. destruct (proj2 (K c) (ex_intro _ d t)) as (b & s). destruct (proj2 (H b) (ex_intro _ c s)) as (a & r). eauto.
Qed.
(** "All common explanations agree" is empty without one. *)
Theorem certain_vacuous {D : Type} (P Q : D -> Prop) : (forall d, P d -> Q d) /\ (forall d, P d -> ~ Q d) <-> ~ exists d, P d.
Proof. split; [intros (A & B) (d & H); exact (B d H (A d H))|]. intros N. split; intros d H; destruct N; exists d; exact H. Qed.

(** The two sides of one connection: what was written, and what was read with
    the number of bytes that there were. *)
Definition wside : Type := {w : list (nat * nat) | WChain 0 w}.
Definition rside : Type := {x : list (nat * nat * nat) * nat | RChain 0 (fst x) /\ forall s m c, In (s, m, c) (fst x) -> c <= snd x}.
Definition lexec : Type := {e : exec | Legal e}.
Definition to_w (e : lexec) : wside := exist _ (wr (proj1_sig e)) (proj1 (proj2_sig e)).
Definition to_r (e : lexec) : rside := exist _ (rd (proj1_sig e), wend (wr (proj1_sig e))) (proj2 (proj2_sig e)).
(** Compatible sides are the sides of one legal execution. *)
Theorem http_interface (w : wside) (r : rside) : wend (proj1_sig w) = snd (proj1_sig r) ->
  exists e : lexec, proj1_sig (to_w e) = proj1_sig w /\ proj1_sig (to_r e) = proj1_sig r.
Proof.
  destruct w as (w & Hw), r as ((r, t) & Hr & Hc). cbn. intros <-. exists (exist _ (Ex w r) (conj Hw (conj Hr Hc))). split; reflexivity.
Qed.
(** With no interface they need not be. *)
Theorem http_coarse : exists (w : wside) (r : rside), ~ exists e : lexec, wr (proj1_sig e) = proj1_sig w /\ rd (proj1_sig e) = fst (proj1_sig r).
Proof.
  assert (Hw : WChain 0 [(0, 1)]) by (cbn; lia).
  assert (Hr : RChain 0 (fst ([(0, 2, 2)], 2)) /\ forall s m c, In (s, m, c) (fst ([(0, 2, 2)], 2)) -> c <= snd ([(0, 2, 2)], 2)).
  { split; [cbn; lia|]. intros s m c [E|[]]. injection E as <- <- <-. cbn. lia. }
  exists (exist (fun w => WChain 0 w) _ Hw), (exist (fun x => RChain 0 (fst x) /\ forall s m c, In (s, m, c) (fst x) -> c <= snd x) ([(0, 2, 2)], 2) Hr). intros ((e & (C1 & C2 & C)) & E1 & E2). cbn [proj1_sig fst] in E1, E2. clear C1 C2. specialize (C 0 2 2). rewrite E1, E2 in C. specialize (C (or_introl eq_refl)). cbn in C. lia.
Qed.

(** ** LR57 *)
Theorem switch_iff (D I O : Type) (op : D -> D) (sel : D -> I) (al : I -> D -> O) : let u := fun d => (sel d, al (sel d) d) in
  Continues op u <-> (forall x y, u x = u y -> sel (op x) = sel (op y)) /\ (forall x y, u x = u y -> al (sel (op x)) (op x) = al (sel (op x)) (op y)).
Proof.
  cbn zeta. split.
  - intros C. split; intros x y E; pose proof (C x y E) as H; injection H as H1 H2; [exact H1|]. rewrite H2, H1. reflexivity.
  - intros (L & N) x y E. cbn beta. rewrite (N x y E), (L x y E). reflexivity.
Qed.

(** ** LR58 *)
Theorem nerode_stages (X A K J : Type) (f : X -> A) (opX : K -> X -> X) (opA : K -> A -> A) (Qf : J -> A -> Prop) : (forall k x, f (opX k x) = opA k (f x)) ->
  forall x y, Nerode X K opX J (fun j x => Qf j (f x)) x y <-> Nerode A K opA J Qf (f x) (f y).
Proof.
  intros H. assert (R : forall ks x, f (ops X K opX ks x) = ops A K opA ks (f x)).
  { induction ks as [|k ks IH]; intros x; [reflexivity|]. change (f (ops X K opX ks (opX k x)) = ops A K opA ks (opA k (f x))). rewrite IH, H. reflexivity. }
  intros x y. unfold Nerode. split; intros N ks j; specialize (N ks j); rewrite !R in *; exact N.
Qed.

(** Operations that are not always enabled. *)
Section Partial.
  Variables (X K B : Type) (op : K -> X -> option X) (ans : X -> B).
  Fixpoint goes_on (ks : list K) (x : X) : option X := match ks with [] => Some x | k :: ks => match op k x with Some y => goes_on ks y | None => None end end.
  Definition Alike (x y : X) : Prop := forall ks, option_map ans (goes_on ks x) = option_map ans (goes_on ks y).
  (** [R] tells the answer and what is enabled, and holds after each step. *)
  Definition Tells (R : X -> X -> Prop) : Prop := forall x y, R x y -> ans x = ans y /\
    forall k, match op k x, op k y with Some x', Some y' => R x' y' | None, None => True | _, _ => False end.
  Theorem partial_coarsest : Equiv Alike /\ Tells Alike /\ forall R, Tells R -> forall x y, R x y -> Alike x y.
  Proof.
    split; [|split].
    - split; [intros x ks; reflexivity|]. split; [intros x y H ks; symmetry; apply H|intros x y z H H' ks; rewrite H; apply H'].
    - intros x y H. split; [pose proof (H []) as E; injection E as E; exact E|]. intros k. pose proof (H [k]) as E. cbn in E.
      destruct (op k x) as [x'|] eqn:Ex, (op k y) as [y'|] eqn:Ey; try discriminate E; [|exact Logic.I]. intros ks. pose proof (H (k :: ks)) as G. cbn in G. rewrite Ex, Ey in G. exact G.
    - intros R T x y r ks. revert x y r. induction ks as [|k ks IH]; intros x y r; destruct (T x y r) as (E & N); cbn; [rewrite E; reflexivity|].
      specialize (N k). destruct (op k x), (op k y); try contradiction; [exact (IH _ _ N)|reflexivity].
  Qed.
End Partial.

(** A part that only says yes and a part that only says no. *)
Section Sides.
  Variables (D : Type) (Q : D -> Prop) (yes no : D -> option bool).
  Hypotheses (Sy : forall d, says (yes d) (Q d)) (Sn : forall d, says (no d) (Q d)) (Y : forall d, yes d <> Some false) (N : forall d, no d <> Some true).
  (** Together they answer everywhere exactly when one finds every yes and
      the other every no. *)
  Theorem sides_complete : (forall d, yes d <> None \/ no d <> None) <-> (forall d, Q d -> yes d = Some true) /\ (forall d, ~ Q d -> no d = Some false) /\ forall d, Q d \/ ~ Q d.
  Proof.
    split.
    - intros C. split; [|split]; intros d; specialize (Sy d); specialize (Sn d); specialize (Y d); specialize (N d); specialize (C d);
        destruct (yes d) as [[|]|], (no d) as [[|]|]; cbn in *; intuition congruence.
    - intros (A & B & E) d. destruct (E d) as [q|q]; [left; rewrite (A d q)|right; rewrite (B d q)]; discriminate.
  Qed.
  (** Neither can do it alone where both a yes and a no occur. *)
  Theorem sides_alone : (exists d, Q d) -> (exists d, ~ Q d) -> (exists d, yes d = None) /\ (exists d, no d = None).
  Proof.
    intros (a & q) (b & n). split; [exists b; specialize (Sy b); specialize (Y b); destruct (yes b) as [[|]|]|exists a; specialize (Sn a); specialize (N a); destruct (no a) as [[|]|]];
      cbn in *; first [reflexivity|contradiction|congruence].
  Qed.
End Sides.

(** ** LR59: D1 *)
Definition no_target (e : exec) : Prop := ~ QCross e /\ ~ QEnd e.
Definition t1_says (o : list (nat * nat) * list (nat * nat)) : option bool := Some (negb (t1_cross o || t1_end o)).
Lemma t1_answers e : says (t1_says (t1_obs e)) (no_target e).
Proof.
  destruct (t1_exact e) as (C & E). unfold t1_says, no_target. destruct (t1_cross (t1_obs e)), (t1_end (t1_obs e)); cbn; intuition discriminate.
Qed.
(** Any family that has T1 among its parts, with any other parts. *)
Theorem d1_no_gain (I : Type) (O : I -> Type) (App : exec -> I -> Prop) (al : forall i, exec -> O i) (V : forall i, O i -> option bool) (js : list I) i :
  In i js -> (forall e, App e i /\ V i (al i e) = t1_says (t1_obs e)) -> ~ Gain exec I (Answers exec I O App al V) js.
Proof. intros J H. apply (top_no_gain _ _ _ js i J). intros e _. destruct (H e) as (A & E). split; [exact A|]. rewrite E. discriminate. Qed.

(** What an observation of legal executions still settles. *)
Inductive question : Type := KCross | KEnd | KOrigin | KLater.
Definition settles {O : Type} (o : exec -> O) (k : question) : Prop :=
  match k with
  | KCross => forall e e', Legal e -> Legal e' -> o e = o e' -> (QCross e <-> QCross e')
  | KEnd => forall e e', Legal e -> Legal e' -> o e = o e' -> (QEnd e <-> QEnd e')
  | KOrigin => forall e e', Legal e -> Legal e' -> o e = o e' -> origin e = origin e'
  | KLater => ExtSuff o QCross /\ ExtSuff o QEnd
  end.
Inductive asset : Type := AT1 | ATable | AJoint.
Definition asset_dec (a b : asset) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition keeps_q (a : asset) (k : question) : Prop := match a with AT1 => settles t1_obs k | ATable => settles table k | AJoint => settles joint k end.
Lemma settles_finer {O O' : Type} (o : exec -> O) (o' : exec -> O') : Finer Legal o o' -> forall k, settles o' k -> settles o k.
Proof.
  intros F [| | |]; cbn; try (intros S e e' L L' E; apply (S e e' L L'), (F e e' L L' E)).
  intros (A & B). split; intros e e' xs L L' M M' E; [apply (A e e' xs L L' M M')|apply (B e e' xs L L' M M')]; exact (F e e' L L' E).
Qed.
Theorem d1_questions :
  (forall k, keeps_q AT1 k <-> k <> KLater) /\ (forall k, keeps_q ATable k <-> k <> KLater) /\ (forall k, keeps_q AJoint k <-> k <> KOrigin).
Proof.
  destruct http_redundancy as (T & J & R & (e & e' & L & L' & E & N) & _ & (x & x' & y & Lx & Lx' & Ex' & Ly & Ly' & N1 & N2)).
  assert (TT : forall k, k <> KLater -> keeps_q ATable k).
  { intros [| | |] K; [intros a a' A A' H; apply (T a a' A A' H)|intros a a' A A' H; apply (T a a' A A' H)|intros a a' _ _ H; exact (R a a' H)|congruence]. }
  assert (TN : ~ keeps_q ATable KLater) by (intros (_ & H); apply N1, (H x x' [y] Lx Lx' Ly Ly' Ex'), N2).
  split; [|split]; intros k; split.
  - intros H ->. destruct H as (H & _). destruct t1_not_ext as (A & B & C & A' & B' & P & P'). apply P', (H ec ed [(2, 2)] A B A' B' C), P.
  - intros K. exact (settles_finer t1_obs table (proj1 table_below_t1) k (TT k K)).
  - intros H ->. exact (TN H).
  - apply TT.
  - intros H ->. exact (N (H e e' L L' E)).
  - destruct k; intros K; [intros a a' A A' H; apply (J a a' A A' H)|intros a a' A A' H; apply (J a a' A A' H)|congruence|exact joint_extsuff].
Qed.
Theorem d1_gain : Gain question asset keeps_q [AT1; AJoint] /\ (forall k, total_region question asset keeps_q [AT1; AJoint] k) /\
  Redundant question asset keeps_q asset_dec ATable [AT1; ATable; AJoint] /\ Redundant question asset keeps_q asset_dec AT1 [AT1; ATable; AJoint] /\
  ~ Redundant question asset keeps_q asset_dec AJoint [AT1; ATable; AJoint] /\ ~ total_region question asset keeps_q [AJoint] KOrigin.
Proof.
  destruct d1_questions as (T & B & J). split; [|split; [|split; [|split; [|split]]]].
  - apply gain_two. split; [exists KLater|exists KOrigin]; rewrite T, J; split; try discriminate; intros H; apply H; reflexivity.
  - intros [| | |]; [exists AT1|exists AT1|exists AT1|exists AJoint]; (split; [cbn; auto|]); [apply T|apply T|apply T|apply J]; discriminate.
  - intros k K. exists AT1. split; [cbn; auto|]. apply T, B, K.
  - intros k K. exists ATable. split; [cbn; auto|]. apply B, T, K.
  - intros R. destruct (R KLater (proj2 (J KLater) ltac:(discriminate))) as (i & [<-|[<-|[]]] & K); [exact (proj1 (T _) K eq_refl)|exact (proj1 (B _) K eq_refl)].
  - intros (i & [<-|[]] & K). exact (proj1 (J _) K eq_refl).
Qed.
Definition with_end (e : exec) : (list (nat * nat) * list (nat * nat)) * nat := (t1_obs e, rend (rd e)).
(** One number more, and one observation does what the family does. *)
Theorem d1_one_number k : settles with_end k.
Proof.
  destruct d1_questions as (T & _ & J).
  assert (F : Finer Legal with_end t1_obs) by (intros e e' _ _ E; injection E; intros; unfold t1_obs; congruence).
  assert (G : Finer Legal with_end joint).
  { intros e e' L L' E. apply (joint_of e e' L L'); [exact (f_equal fst E)|exact (f_equal snd E)]. }
  destruct k; [apply (settles_finer _ _ F KCross), T|apply (settles_finer _ _ F KEnd), T|apply (settles_finer _ _ F KOrigin), T|apply (settles_finer _ _ G KLater), J]; discriminate.
Qed.

(** It is not the least that does: where the bytes come from, with the joint
    observation, does too and tells fewer executions apart. *)
Theorem d1_not_coarsest : (forall k, settles (fun e => (origin e, joint e)) k) /\
  Finer Legal with_end (fun e => (origin e, joint e)) /\ ~ Finer Legal (fun e => (origin e, joint e)) with_end.
Proof.
  destruct d1_questions as (_ & _ & J).
  assert (F : Finer Legal (fun e => (origin e, joint e)) joint) by (intros e e' _ _ E; exact (f_equal snd E)).
  split; [|split].
  - intros [| | |]; [apply (settles_finer _ _ F KCross), J|apply (settles_finer _ _ F KEnd), J|intros e e' _ _ E; exact (f_equal fst E)|apply (settles_finer _ _ F KLater), J]; discriminate.
  - intros e e' L L' E. f_equal; [exact (d1_one_number KOrigin e e' L L' E)|apply (joint_of e e' L L'); [exact (f_equal fst E)|exact (f_equal snd E)]].
  - intros G. assert (L : Legal (Ex [(0, 1)] [(0, 1, 1)])) by legal. assert (L' : Legal (Ex [(0, 2)] [(0, 2, 2)])) by legal. discriminate (G _ _ L L' eq_refl).
Qed.

(** Three different things that "it can be continued" may say: the targets
    after reads legal for both ([KLater]), which reads are legal, and the
    next value of the observation. *)
Definition Enables {O : Type} (o : exec -> O) : Prop := forall e e' x, Legal e -> Legal e' -> o e = o e' -> (Legal (ext e x) <-> Legal (ext e' x)).
Definition Updates {O : Type} (o : exec -> O) : Prop := forall e e' x, Legal e -> Legal e' -> Legal (ext e x) -> Legal (ext e' x) -> o e = o e' -> o (ext e x) = o (ext e' x).
Lemma ext_legal e x : Legal e -> (Legal (ext e x) <-> okr (total (snd (joint e))) [x]).
Proof. intros L. exact (exts_ok [x] e L). Qed.
Lemma enables_finer {O O' : Type} (o : exec -> O) (o' : exec -> O') : Finer Legal o o' -> Enables o' -> Enables o.
Proof. intros F S e e' x L L' E. exact (S e e' x L L' (F e e' L L' E)). Qed.
Lemma joint_enables : Enables joint.
Proof. intros e e' x L L' E. rewrite (ext_legal e x L), (ext_legal e' x L'), E. reflexivity. Qed.
Lemma rend_ext e x : rend (rd (ext e x)) = rend (rd e) + snd x.
Proof. destruct x as (m, c). unfold rend, ext. cbn [rd fst snd]. rewrite map_app. cbn [map snd]. apply last_last. Qed.
Theorem three_abilities :
  (~ Enables t1_obs /\ ~ Updates t1_obs) /\ (~ Enables table /\ ~ Updates table) /\ (Enables joint /\ Updates joint) /\ (Enables with_end /\ Updates with_end).
Proof.
  split; [|split; [|split]].
  - destruct t1_not_ext as (A & B & C & A' & B' & _). split; intros H.
    + assert (N : ~ Legal (ext ed (3, 3))) by (rewrite (ext_legal ed (3, 3) B); vm_compute; intuition lia).
      apply N, (H ec ed (3, 3) A B C). apply (ext_legal ec (3, 3) A). vm_compute. intuition lia.
    + pose proof (H ec ed (2, 2) A B A' B' C) as E. vm_compute in E. discriminate E.
  - destruct table_not_ext as (A & B & C & A' & B' & P & P'). split; intros H.
    + assert (N : ~ Legal (ext ex1 (3, 3))) by (rewrite (ext_legal ex1 (3, 3) A); vm_compute; intuition lia).
      apply N, (H ex1 ex2 (3, 3) A B C). apply (ext_legal ex2 (3, 3) B). vm_compute. intuition lia.
    + apply P. rewrite <- table_end, (H ex1 ex2 (2, 2) A B A' B' C), table_end. exact P'.
  - split; [exact joint_enables|]. intros e e' x _ _ _ _ E. rewrite !joint_ext, E. reflexivity.
  - split.
    + apply (enables_finer _ joint); [|exact joint_enables]. intros e e' L L' E. apply (joint_of e e' L L'); [exact (f_equal fst E)|exact (f_equal snd E)].
    + intros e e' x _ _ _ _ E. unfold with_end in *. injection E as Ew Em Er. rewrite !rend_ext, Er. f_equal.
      destruct x as (m, c). unfold t1_obs, ext, marks. cbn [wr rd fst snd]. rewrite !map_app. unfold marks in Em. rewrite Ew, Em, Er. reflexivity.
Qed.

(** LN-16.  The first of the three alone has no coarsest observation, also
    with the origin to be told. *)
Lemma merge_settles e : rd e = [] -> forall k, settles (merge e) k.
Proof.
  intros R. assert (Z : ~ QCross (Ex [] []) /\ ~ QEnd (Ex [] [])) by (apply none_read; reflexivity). pose proof (none_read e R) as N.
  assert (C : ExtSuff (merge e) QCross) by (apply merge_suff; [exact R|apply N|apply Z]).
  assert (E : ExtSuff (merge e) QEnd) by (apply merge_suff; [exact R|apply N|apply Z]).
  intros [| | |]; [intros x y L L' H; exact (C x y [] L L' L L' H)|intros x y L L' H; exact (E x y [] L L' L L' H)| |split; assumption].
  assert (O : forall x, origin (merge e x) = origin x).
  { intros x. unfold merge. destruct (exec_dec x e) as [->|_]; [|reflexivity]. unfold origin. rewrite R. reflexivity. }
  intros x y _ _ H. rewrite <- (O x), <- (O y), H. reflexivity.
Qed.
Theorem no_coarsest_four : ~ exists (O : Type) (o : exec -> O), (forall k, settles o k) /\
  forall o' : exec -> exec, (forall k, settles o' k) -> Finer Legal o' o.
Proof.
  intros [O [o (S & H)]]. apply (no_coarsest_gen QCross O o (proj1 (S KLater))); [rewrite <- !qcrossb_spec; intros X; discriminate (proj2 X eq_refl)|].
  intros e R. apply H, merge_settles, R.
Qed.
(** The first does not give the second. *)
Theorem later_not_enables : (forall k, settles (merge e_two) k) /\ ~ Enables (merge e_two).
Proof.
  split; [apply merge_settles; reflexivity|]. intros H. assert (Lt : Legal e_two) by legal. assert (Lz : Legal (Ex [] [])) by legal.
  assert (N : ~ Legal (ext (Ex [] []) (1, 1))) by (rewrite (ext_legal _ (1, 1) Lz); vm_compute; intuition lia).
  apply N, (H e_two (Ex [] []) (1, 1) Lt Lz (merge_same _)). apply (ext_legal _ (1, 1) Lt). vm_compute. intuition lia.
Qed.
(** With which reads are legal to be told as well, there is one. *)
Definition can_read (e : lexec) (x : nat * nat) : {Legal (ext (proj1_sig e) x)} + {~ Legal (ext (proj1_sig e) x)}.
Proof.
  destruct e as (e, L), x as (m, c). cbn [proj1_sig]. set (t := total (snd (joint e))).
  destruct (lt_dec 0 m) as [A|A], (le_dec m c) as [B|B], (le_dec c t) as [C|C]; [left; apply (ext_legal e (m, c) L); cbn; auto|right..];
    intros H; apply (ext_legal e (m, c) L) in H; cbn in H; tauto.
Defined.
Definition read_op (x : nat * nat) (e : lexec) : option lexec := match can_read e x with Specif.left L => Some (exist _ _ L) | Specif.right _ => None end.
Definition now (e : lexec) : (bool * bool) * list (list bool) := (fst (joint (proj1_sig e)), origin (proj1_sig e)).
Theorem coarsest_enabled : let R := Alike lexec (nat * nat) _ read_op now in
  Equiv R /\ Tells lexec (nat * nat) _ read_op now R /\ forall R', Tells lexec (nat * nat) _ read_op now R' -> forall x y, R' x y -> R x y.
Proof. exact (partial_coarsest lexec (nat * nat) _ read_op now). Qed.

(** What the guarantee of TD-alpha gives on every execution of its system. *)
Theorem guar_exec F W R : GuarR F W R -> forall e, Sys W R e -> Legal e /\ ~ QCross e /\ ~ QEnd e.
Proof.
  intros G e Y. split; [|exact (guarR_sound F W R G e Y)]. destruct G as (S & M & _ & L & Hw & _), Y as (w & hr & Ww & Rh & ->).
  exact (sys_legal w _ (writes_ok M w L (Hw w Ww)) (proj1 (fix_scope hr (concat w) (S hr Rh)))).
Qed.

(** One reader and every writer of [M]. *)
Section Readers.
  Variables (M : bytes -> Prop) (Syn : Type) (den : Syn -> rdesc) (known : Syn -> bool) (ws : list (list bytes)).
  Hypotheses (ML : Lang M) (dv : forall s, Valid (den s)) (dt : forall s, Tight (den s)).
  Hypothesis (known_ok : forall s, known s = true -> Reads M (den s)).
  Hypothesis (ws_ok : forall w, In w ws -> Writes M w).
  Definition all_safe (s : Syn) : Prop := forall w, Writes M w -> Safe w (den s).
  Definition by_contract (s : Syn) : option bool := if known s then Some true else None.
  Definition by_run (s : Syn) : option bool := if existsb (fun w => qcrossb (sys w (den s)) || qendb (sys w (den s))) ws then Some false else None.
  Theorem contract_says s : says (by_contract s) (all_safe s).
  Proof. unfold by_contract. destruct (known s) eqn:E; [|exact Logic.I]. intros w W. exact (contract_sound M w (den s) ML (dv s) (dt s) W (known_ok s E)). Qed.
  Theorem run_says s : says (by_run s) (all_safe s).
  Proof.
    unfold by_run. destruct (existsb _ ws) eqn:E; [|exact Logic.I]. intros H. apply existsb_exists in E as (w & J & B). destruct (H w (ws_ok w J)) as (NC & NE).
    apply orb_true_iff in B as [B|B]; [apply NC, qcrossb_spec, B|apply NE, qendb_spec, B].
  Qed.
  (** A contract never says no and a run never says yes. *)
  Theorem one_way s : by_contract s <> Some false /\ by_run s <> Some true.
  Proof. unfold by_contract, by_run. split; [destruct (known s)|destruct (existsb _ ws)]; discriminate. Qed.
End Readers.

(** Lines with one delimiter, and three readers: [None] refuses all. *)
Definition three_readers (s : option bool) : rdesc := match s with Some true => interp (Delim dx) | Some false => lenb | None => fun _ => None end.
Definition c_says (s : option bool) : option bool := by_contract (option bool) (fun s => match s with Some true => true | _ => false end) s.
Definition r_says (s : option bool) : option bool := by_run (option bool) three_readers [[[one; ax; dx]]] s.
Theorem contract_probe : let Q := all_safe (Line dx) (option bool) three_readers in let A := fun (i : bool) s => (if i then c_says s else r_says s) <> None in
  (forall s, says (c_says s) (Q s) /\ says (r_says s) (Q s)) /\ (Q (Some true) /\ ~ Q (Some false) /\ Q None) /\
  Gain (option bool) bool A [true; false] /\ ~ total_region (option bool) bool A [true; false] None.
Proof.
  assert (L : Lang (Line dx)) by apply line_reads. assert (R : Reads (Line dx) (interp (Delim dx))) by apply line_reads.
  assert (V : forall s, Valid (three_readers s)) by (intros [[|]|]; [apply dsl_valid|apply lenb_valid|intros ? ? ? ? E; discriminate E]).
  assert (T : forall s, Tight (three_readers s)) by (intros [[|]|]; [apply dsl_tight|apply lenb_tight|intros ? ? ? ? E; discriminate E]).
  assert (B : forall s, says (r_says s) (all_safe (Line dx) (option bool) three_readers s)).
  { intros s. apply run_says. intros w [<-|[]]. constructor; [|constructor]. exists [one; ax]. split; [intros [E|[E|[]]]; discriminate E|reflexivity]. }
  cbn zeta. split; [|split; [|split]].
  - intros s. split; [|exact (B s)]. apply (contract_says _ _ _ _ L V T). intros [[|]|] K; try discriminate K. exact R.
  - split; [|split].
    + intros w W. exact (contract_sound _ w _ L (V (Some true)) (T (Some true)) W R).
    + exact (B (Some false)).
    + intros w W. refine (contract_sound _ w _ L (V None) (T None) W _). intros x ts _ _. exact Logic.I.
  - apply gain_two. split; [exists (Some false)|exists (Some true)]; (split; [vm_compute; discriminate|intros H; apply H; vm_compute; reflexivity]).
  - intros (i & _ & H). apply H. destruct i; vm_compute; reflexivity.
Qed.
