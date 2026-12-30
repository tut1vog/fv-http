(** * DELTA32, DELTA38: executions with their moments

    [Compose.jo_run] says which states can be reached.  A fact of
    communication also has a time.  Here an execution is what it was at each
    moment: [h 0], ..., [h M], each the step after the one before ([Hist]).

    - [run_hist], [hist_run]: a state can be reached exactly if it is the last
      one of such a history;
    - [Known says h M f]: at some moment up to [M] the state said [f].  This
      is what an observer has who kept all he saw.  It looks at the states up
      to [M] only, so it can not change when the history goes on
      ([known_more], [known_same]);
    - [known_now]: of facts that only grow it is what the last state says;
    - [Since says h k f]: [k] is the first moment at which [f] is said.  There
      is at most one ([since_one]); there is one for a fact that can be decided
      ([since_some]); it is the same in each longer history ([since_same]);
    - [since_le]: if in no state [f] is said without [g], then [g] was there
      not later than [f].  This is how an invariant becomes an order in time.
    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Bytes.
From DMCommon Require Import Facts Compose.

Section HIST.
Context {T F : Type}.
Variables (init : T -> Prop) (step : T -> T -> Prop).
Implicit Types (h : nat -> T) (says : T -> F -> Prop).
Record Hist h (M : nat) : Prop := mkHist { hi_start : init (h 0); hi_step : forall k, k < M -> step (h k) (h (S k)) }.
Definition Same h h' (M : nat) : Prop := forall k, k <= M -> h k = h' k.
Lemma hist_front h M N : N <= M -> Hist h M -> Hist h N.
Proof. intros L [A B]. split; [exact A|]. intros k K. apply B. lia. Qed.
Lemma hist_same h h' M : Same h h' M -> Hist h M -> Hist h' M.
Proof. intros E [A B]. split; [rewrite <- (E 0) by lia; exact A|]. intros k K. rewrite <- (E k), <- (E (S k)) by lia. exact (B _ K). Qed.
(** A history goes on by one step, and what was stays. *)
Definition goes_on h (M : nat) (s : T) : nat -> T := fun k => if k <=? M then h k else s.
Lemma goes_same h M s : Same h (goes_on h M s) M.
Proof. intros k K. unfold goes_on. destruct (Nat.leb_spec k M); [reflexivity|lia]. Qed.
Lemma goes_last h M s : goes_on h M s (S M) = s.
Proof. unfold goes_on. destruct (Nat.leb_spec (S M) M); [lia|reflexivity]. Qed.
Theorem hist_on h M s : Hist h M -> step (h M) s -> Hist (goes_on h M s) (S M).
Proof.
  intros H St. pose proof (hist_same _ _ _ (goes_same h M s) H) as [A B]. split; [exact A|]. intros k K. destruct (Nat.eq_dec k M) as [->|N]; [|apply B; lia].
  rewrite goes_last, <- (goes_same h M s M (le_n M)). exact St.
Qed.
(** Something that holds of the first state and is kept by each step. *)
Lemma hist_all (Q : T -> Prop) h M : (forall s, init s -> Q s) -> (forall s s', Q s -> step s s' -> Q s') -> Hist h M -> forall k, k <= M -> Q (h k).
Proof. intros I St [A B] k. induction k as [|k IH]; intros K; [exact (I _ A)|]. apply (St (h k)); [apply IH; lia|apply B; lia]. Qed.

(** ** What was said up to a moment *)
Definition Known says h (M : nat) (f : F) : Prop := exists k, k <= M /\ says (h k) f.
Lemma known_more says h M N f : M <= N -> Known says h M f -> Known says h N f.
Proof. intros L (k & K & S). exists k. split; [lia|exact S]. Qed.
Lemma known_same says h h' M f : Same h h' M -> Known says h M f <-> Known says h' M f.
Proof. intros E. split; intros (k & K & X); exists k; (split; [exact K|]); [rewrite <- (E k K)|rewrite (E k K)]; exact X. Qed.
Theorem known_kept says h h' M N f : Same h h' M -> M <= N -> Known says h M f -> Known says h' N f.
Proof. intros E L K. apply (known_more _ _ M); [exact L|]. apply (known_same _ h); assumption. Qed.
Lemma grows_along says h M f : (forall s s', step s s' -> says s f -> says s' f) -> Hist h M -> forall i k, i <= k -> k <= M -> says (h i) f -> says (h k) f.
Proof. intros G [_ B] i k L. induction L as [|k L IH]; intros K X; [exact X|]. apply (G (h k)); [apply B; lia|apply IH; [lia|exact X]]. Qed.
Theorem known_now says h M f : (forall s s', step s s' -> says s f -> says s' f) -> Hist h M -> Known says h M f <-> says (h M) f.
Proof. intros G H. split; [intros (k & K & X); exact (grows_along _ _ _ _ G H _ _ K (le_n M) X)|intros X; exists M; auto]. Qed.

(** ** The first moment *)
Definition Since says h (k : nat) (f : F) : Prop := says (h k) f /\ forall i, i < k -> ~ says (h i) f.
Lemma since_one says h k k' f : Since says h k f -> Since says h k' f -> k = k'.
Proof. intros [A B] [A' B']. destruct (Nat.lt_trichotomy k k') as [L|[E|L]]; [destruct (B' _ L A)|exact E|destruct (B _ L A')]. Qed.
Lemma since_some says h M f : (forall s, says s f \/ ~ says s f) -> Known says h M f -> exists k, k <= M /\ Since says h k f.
Proof.
  intros D (k & K & X). revert M K X. induction k as [k IH] using lt_wf_ind. intros M K X.
  assert (W : forall n, (exists i, i < n /\ says (h i) f) \/ forall i, i < n -> ~ says (h i) f).
  { induction n as [|n [(i & L & Y)|N]]; [right; intros i L; lia|left; exists i; split; [lia|exact Y]|]. destruct (D (h n)) as [Y|Y]; [left; exists n; auto|].
    right. intros i L Z. destruct (Nat.eq_dec i n) as [->|Ne]; [exact (Y Z)|exact (N i ltac:(lia) Z)]. }
  destruct (W k) as [(i & L & Y)|N]; [exact (IH i L M ltac:(lia) Y)|]. exists k. split; [exact K|]. split; assumption.
Qed.
Lemma since_same says h h' M k f : Same h h' M -> k <= M -> Since says h k f -> Since says h' k f.
Proof. intros E K [A B]. split; [rewrite <- (E k K); exact A|]. intros i L. rewrite <- (E i ltac:(lia)). exact (B i L). Qed.
(** Before a first moment there was a step, and it made the fact. *)
Lemma since_step says h M k f : Hist h M -> k <= M -> Since says h k f -> (k = 0 /\ init (h 0)) \/ exists i, k = S i /\ step (h i) (h (S i)) /\ ~ says (h i) f /\ says (h (S i)) f.
Proof. intros [A B] K [X N]. destruct k as [|i]; [left; auto|]. right. exists i. split; [reflexivity|]. split; [apply B; lia|]. split; [apply N; lia|exact X]. Qed.
Theorem since_le says h M f g k k' : (forall i, i <= M -> says (h i) f -> says (h i) g) -> k <= M -> Since says h k f -> Since says h k' g -> k' <= k.
Proof. intros I K [A _] [_ B]. destruct (Nat.le_gt_cases k' k) as [L|L]; [exact L|]. destruct (B _ L (I _ K A)). Qed.
End HIST.

(** ** Reachable states and histories *)
Section JOINT.
Variables (P : proxy) (O : origin) (Cl : Bytes.bytes -> Bytes.bytes -> Bytes.bytes -> Prop) (B : Bytes.bytes).
Definition jo_start (j : joint P O) : Prop := exists p o, px_init P p /\ or_init O o /\ covers (px_down P) p B /\ j = Joint B p nil o.
Definition jo_hist : (nat -> joint P O) -> nat -> Prop := Hist jo_start (jo_step P O Cl).
Theorem hist_run h M : jo_hist h M -> forall k, k <= M -> jo_run P O Cl B (h k).
Proof. apply hist_all; [intros j (p & o & I & J & C & ->); exact (JoInit _ _ _ _ _ _ I J C)|intros s s1 R X; exact (JoStep _ _ _ _ _ _ R X)]. Qed.
Theorem run_hist j : jo_run P O Cl B j -> exists h M, jo_hist h M /\ h M = j.
Proof.
  induction 1 as [p o I J C|j j1 _ (h & M & H & <-) X]; [exists (fun _ => Joint B p nil o), 0; split; [split; [exists p, o; auto|intros k K; lia]|reflexivity]|].
  exists (goes_on h M j1), (S M). split; [exact (hist_on _ _ _ _ _ H X)|apply goes_last].
Qed.
(** Each role goes its own way in it: a step of the whole is a step of one
    role, or of none. *)
Theorem hist_proxy h M : jo_hist h M -> forall k, k < M -> Maybe (px_step P) (jo_px (h k)) (jo_px (h (S k))).
Proof. intros [_ H] k K. destruct (H k K) as [c p r o x C|c p r o p' C C1 C2|c p r o x C|c p r o o' C C1]; cbn; [left; reflexivity|right; exact C|left; reflexivity|left; reflexivity]. Qed.
Theorem hist_origin h M : jo_hist h M -> forall k, k < M -> Maybe (or_step O) (jo_or (h k)) (jo_or (h (S k))).
Proof. intros [_ H] k K. destruct (H k K) as [c p r o x C|c p r o p' C C1 C2|c p r o x C|c p r o o' C C1]; cbn; [left; reflexivity|left; reflexivity|left; reflexivity|right; exact C]. Qed.
End JOINT.
