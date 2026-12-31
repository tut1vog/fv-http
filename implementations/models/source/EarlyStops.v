(** * DELTA-IV (B1): a side that has closed does nothing more

    [joint] lets a side go on after [Leave] or [Shut], so it has more runs
    than a connection can have.  For the sufficient conditions this only
    says more.  For the exact line, and for the runs that are not right, one
    must ask if they need such steps.  They do not:

    - [halt_p], [halt_s]: the runs of a side where the closing is its last
      step.  What the two sides promise is kept: [halt_orderly],
      [halt_eager], [halt_bare], [halt_gives];
    - [reuse_halts], [exact_halts]: the exact line for sources, and for
      proxies, that stop when they close;
    - [node_wrong_halts]: the run with Node.js that is not right stops.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe EarlyExact EarlyPool NodeSource EarlyCases.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition last_only {E} (e : E) (h : list E) : Prop := forall a b, h = a ++ e :: b -> b = [].
Definition halt_p (P : proxy) : proxy := fun h => P h /\ last_only Leave h.
Definition halt_s (S : source) : source := fun h => S h /\ last_only Shut h.
Definition halts (S : source) : Prop := forall h, S h -> last_only Shut h.

Lemma last_cut {E} (e : E) h x : last_only e (h ++ [x]) -> ~ In e h.
Proof. intros L I. apply in_split in I as (a & b & ->). specialize (L a (b ++ [x]) ltac:(rewrite <- app_assoc; reflexivity)). destruct b; discriminate L. Qed.
Lemma last_no {E} (e : E) h x : ~ In e h -> last_only e (h ++ [x]).
Proof. intros N a b Q. destruct (snoc_split _ _ _ _ _ Q) as [(-> & _)|(b' & _ & ->)]; [reflexivity|]. exfalso. apply N, in_or_app. right. left. reflexivity. Qed.
Lemma last_none {E} (e : E) h : ~ In e h -> last_only e h.
Proof. intros N a b ->. exfalso. apply N, in_or_app. right. left. reflexivity. Qed.

(** ** The promises are kept *)
Lemma halt_orderly P : orderly P -> orderly (halt_p P).
Proof.
  intros O. split.
  - intros h e (H & L). destruct (or_cut _ O _ _ H) as [->|H']; [left; reflexivity|right]. split; [exact H'|exact (last_none _ _ (last_cut _ _ _ L))].
  - intros h (H & _). exact (or_row _ O _ H).
  - intros h p (H & _). exact (or_turn _ O _ _ H).
  - intros h j k (H & _). exact (or_order _ O _ _ _ H).
  - intros h j k (H & _). exact (or_wait _ O _ _ _ H).
Qed.
Lemma halt_eager P : eager P -> eager (halt_p P).
Proof.
  intros E. assert (N : forall h p, last_only Leave (h ++ [Put p]) -> ~ In Leave (h ++ [Put p])) by (intros h p L I; apply in_app_or in I as [I|[I|[]]]; [exact (last_cut _ _ _ L I)|discriminate I]). split.
  - intros h p k (H & L). split; [exact (ea_come _ E _ _ _ H)|]. apply last_no. auto.
  - intros h p r k (H & L) R F C. split; [exact (ea_use _ E _ _ _ _ H R F C)|]. apply last_no. destruct R as [->|(k' & ->)]; [rewrite app_nil_r in *; auto|]. pose proof (last_cut _ _ _ L) as N1. intros I. apply in_app_or in I as [I|[I|[]]]; [auto|discriminate I].
Qed.
Lemma halt_bare P : bare P -> bare (halt_p P). Proof. intros B h p n (H & _). exact (B _ _ _ H). Qed.
Lemma halt_gives Q S : gives Q S -> gives Q (halt_s S). Proof. intros G h i (H & _). exact (G _ _ H). Qed.
Lemma halt_weak S : weak S -> weak (halt_s S). Proof. intros (A & B). split; apply halt_gives; assumption. Qed.
Lemma halt_halts S : halts (halt_s S). Proof. intros h (_ & L). exact L. Qed.

(** ** The exact line *)
(** A run of [wrun], without its closing: the proxy does the same, and the
    same is read and given. *)
Lemma drop_shut P t ph sh : joint P (wrun t) ph sh -> exists s, joint P (halt_s (wrun t)) ph s /\ takes s = takes sh /\ emits s = emits sh /\ ~ In Shut s.
Proof.
  assert (Nx : forall s e, ~ In Shut s -> e <> Shut -> ~ In Shut (s ++ [e])) by (intros s e N Ne I; apply in_app_or in I as [I|[I|[]]]; [auto|congruence]).
  assert (Rn : forall ph s, joint P (halt_s (wrun t)) ph s -> wrun t s) by (intros p s J; destruct (proj2 (joint_said _ _ _ _ J)) as [->|(W & _)]; [constructor|exact W]).
  assert (Go : forall s s' e, wrun t (s ++ [e]) -> e <> Shut -> emits s' = emits s -> ~ In Shut s' -> going t s').
  { intros s s' e W Ne E N. assert (G : going t s) by (inversion W as [Q|h' p' _ G _ Q|h' i' _ G _ _ Q|h' _ Q]; try (destruct s; discriminate Q); apply app_inj_tail in Q as (<- & Q); [exact G|exact G|congruence]). unfold going in *. destruct t; [|exact Logic.I]. rewrite E. tauto. }
  induction 1 as [|ph sh p J IH X|ph sh i J IH X N|ph sh j k J IH X N|ph sh J IH X|ph sh p J IH X N|ph sh i J IH X|ph sh J IH X]; try destruct IH as (s & A & T & E & Ns).
  - exists []. repeat split; auto. constructor.
  - exists s. split; [constructor; auto|auto].
  - exists s. split; [constructor; auto; rewrite E; exact N|auto].
  - exists s. split; [constructor; auto|auto].
  - exists s. split; [constructor; auto|auto].
  - assert (Ne : Take p <> Shut) by discriminate. exists (s ++ [Take p]). rewrite !takes_app, !emits_app, T, E. split; [|auto]. constructor; [exact A| |rewrite T; exact N]. split; [|exact (last_none _ _ (Nx _ _ Ns Ne))].
    constructor; [exact (Rn _ _ A)|exact (Go _ _ _ X Ne E Ns)|]. rewrite T. inversion X as [Q|h' p' _ _ R Q|h' i' _ _ _ _ Q|h' _ Q]; try (destruct sh; discriminate Q); apply app_inj_tail in Q as (<- & Q); try discriminate Q. injection Q as ->. exact R.
  - assert (Ne : Emit i <> Shut) by discriminate. exists (s ++ [Emit i]). rewrite !takes_app, !emits_app, T, E. split; [|auto]. constructor; [exact A|]. split; [|exact (last_none _ _ (Nx _ _ Ns Ne))].
    destruct (wrun_emit _ _ _ X) as (B & L). constructor; [exact (Rn _ _ A)|exact (Go _ _ _ X Ne E Ns)|unfold begun in *; rewrite T; exact B|unfold late, ended in *; rewrite T, E; exact L].
  - exists s. rewrite takes_app, emits_app. cbn. rewrite !app_nil_r. auto.
Qed.
Theorem reuse_halts P t : orderly P -> eager P -> (forall ph sh, joint P (halt_s (wrun t)) ph sh -> right ph sh) -> forall ph sh, joint P (wrun t) ph sh -> bare_on ph.
Proof.
  intros O E Rt. apply (reuse_wrong P t O E). intros ph sh J. destruct (drop_shut _ _ _ _ J) as (s & A & _ & Q & _). specialize (Rt _ _ A). unfold right in *. rewrite Q in Rt. exact Rt.
Qed.
Theorem exact_halts P : orderly P -> eager P ->
  ((forall S, weak S -> halts S -> forall ph sh, joint P S ph sh -> right ph sh) <-> (forall S, weak S -> halts S -> forall ph sh, joint P S ph sh -> bare_on ph)).
Proof.
  intros O E. split.
  - intros Rt S W H ph sh J. apply (reuse_halts P false O E (Rt _ (halt_weak _ (wrun_weak false)) (halt_halts _)) ph sh). exact (weak_wrun _ _ O W (Rt _ W H) _ _ J).
  - intros B S (Sb & Sl) H ph sh J. exact (right_late _ _ O Sb Sl (B _ (conj Sb Sl) H) _ _ J).
Qed.
(** For a proxy that stops too: it is one more orderly and eager proxy. *)
Corollary exact_halts_both P : orderly P -> eager P ->
  ((forall S, weak S -> halts S -> forall ph sh, joint (halt_p P) S ph sh -> right ph sh) <-> (forall S, weak S -> halts S -> forall ph sh, joint (halt_p P) S ph sh -> bare_on ph)).
Proof. intros O E. exact (exact_halts _ (halt_orderly _ O) (halt_eager _ E)). Qed.

(** ** Runs *)
Lemma joint_less P (P' : proxy) (S S' : source) ph sh : (forall a b, ph = a ++ b -> P a -> P' a) -> (forall a b, sh = a ++ b -> S a -> S' a) -> joint P S ph sh -> joint P' S' ph sh.
Proof.
  intros Mp Ms J.
  assert (Fr : forall E (Q Q' : list E -> Prop) h e, (forall a b, h ++ [e] = a ++ b -> Q a -> Q' a) -> (forall a b, h = a ++ b -> Q a -> Q' a) /\ (Q (h ++ [e]) -> Q' (h ++ [e]))).
  { intros E Q Q' h e M. split; [intros a b ->; apply (M a (b ++ [e])); rewrite app_assoc; reflexivity|apply (M _ []); rewrite app_nil_r; reflexivity]. }
  induction J as [|ph sh p J IH X|ph sh i J IH X N|ph sh j k J IH X N|ph sh J IH X|ph sh p J IH X N|ph sh i J IH X|ph sh J IH X]; [constructor| | | | | | |];
    first [destruct (Fr _ _ _ _ _ Mp) as (M1 & M2)|destruct (Fr _ _ _ _ _ Ms) as (M1 & M2)]; constructor; auto.
Qed.
Lemma last_front {E} (e : E) a b : last_only e (a ++ b) -> last_only e a.
Proof. intros L c d ->. specialize (L c (d ++ b) ltac:(rewrite <- app_assoc; reflexivity)). apply app_eq_nil in L. tauto. Qed.
Theorem node_wrong_halts : joint (halt_p (pool false)) (halt_s (node true false)) ph1 sh1 /\ ~ right ph1 sh1.
Proof.
  destruct node_run as (J & _ & _ & N). split; [|exact N].
  assert (Lp : last_only Leave ph1) by (apply (last_no Leave [_; _; _; _; _; _; _] Leave); cbn; intuition discriminate).
  assert (Ls : last_only Shut sh1) by (apply (last_no Shut [_; _; _] Shut); cbn; intuition discriminate).
  refine (joint_less _ _ _ _ _ _ _ _ J); intros a b Q H; (split; [exact H|]); [rewrite Q in Lp; exact (last_front _ _ _ Lp)|rewrite Q in Ls; exact (last_front _ _ _ Ls)].
Qed.
