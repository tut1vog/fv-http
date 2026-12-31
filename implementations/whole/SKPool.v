(** SK-II-B. A response position used by a client, an annotated write in
    the same world history, and a loan. Only the two local interpretations
    of response boundaries are hypotheses. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFClientConn.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import Facts CommFacts.
From DMNginx Require Import NgxSide NgxFacts.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyOctets.
From DMJoint Require Import RespAgree PairTwo.
From DMJoint Require PairFacts.
From IVPair Require Import PoolView PoolWorld PoolLoans ConnDrawn.
From IVPair Require ClientRun PoolDraw PoolNgx PoolJoin PoolOne PoolTwo WholeWit TakenFrom.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module C := IVPair.ClientRun.
Module T := IVPair.TakenFrom.

Definition Used (cfg : ccfg) (w : world) (k i p : nat) : Prop :=
  exists j a z g fin, C.took_msg cfg (w_ev w k) (w_cl w k) j a z g fin /\
    a <= p < z /\ C.client_facts cfg (w_ev w k) (w_cl w k) (Paired Down j i).

Definition DownAgree cfg w k := forall i p j e,
  Used cfg w k i p -> In_resp (q_n (m_cl (w_px w) k)) j p ->
  nth_error (s_resp (q_n (m_cl (w_px w) k))) j = Some e -> e_no e = i.

Definition Answers w c q m :=
  In_resp (w_or w c) m q /\ exists e,
    nth_error (s_resp (w_or w c)) m = Some e /\ e_no e = m.

(** No client identity or loan appears here. All positions held by final response records
    need to be covered. The origin in DELTA-V is the sized origin. *)
Definition UpAgree (h : nat -> world) M c := forall n u r q,
  n <= M -> nth_error (m_cs (w_px (h n))) c = Some u ->
  In r (u_rd u) -> r_fin r = true -> Holds u r q ->
  Answers (h M) c q (r_for r).

Section RUN.
Variables (cc : nat -> ccfg) (cd co : code) (host : bytes)
          (h : nat -> world) (M : nat).
Hypothesis H : phist_w cc cd co host h M.

(** Read the actual step and its output offset, not just the input
    interval consumed during the step. Includes transformed fields. *)
Definition Took k p c q := exists n b t i y f d,
  n < M /\
  pstep cd (ReqLineStep.zs host) (as_one (w_px (h n)) k) (as_one (w_px (h (S n))) k) /\
  Alone (w_px (h n)) k (as_one (w_px (h (S n))) k) /\
  w_px (h (S n)) = after (w_px (h n)) k (as_one (w_px (h (S n))) k) /\
  T.wrote cd (as_one (w_px (h n)) k) (as_one (w_px (h (S n))) k) c b t /\
  p = length (texts (s_resp (q_n (m_cl (w_px (h n)) k)))) + i /\
  nth_error t i = Some (y,f) /\ In d (T.srcs f) /\ q = b + d.

Lemma onward n : n <= M ->
  PoolJoin.Later (fun j => w_px (h j)) n M.
Proof.
  intros B. destruct (world_pool _ _ _ _ _ _ H) as (g & N & f & G & E & Mo & A).
  pose proof (PoolJoin.later _ _ _ _ G (f n) (f M) (Mo n M B (le_n M)) ltac:(lia)) as J.
  destruct J as [X Y Z V]. rewrite (A n B), (A M (le_n M)) in X, Y, Z, V.
  now split.
Qed.

(** A fact at any prefix survives all subsequent steps, even if the
    downstream connection closes and the upstream loan changes hands. *)
Theorem retained n L L' c m tx :
  n <= M -> lrun cd (ReqLineStep.zs host) (w_px (h n)) L ->
  lrun cd (ReqLineStep.zs host) (w_px (h M)) L' ->
  nth_error (loans c L) m = Some tx -> nth_error (loans c L') m = Some tx.
Proof.
  destruct tx as [k i]. intros B R R' F.
  apply (loan_request _ _ _ _ _ _ _ _ R').
  apply (loan_request _ _ _ _ _ _ _ _ R) in F as (Y & u & a & U & A & I).
  destruct (onward n B) as [X W _ _]. destruct (X _ _ U) as (v & V & O).
  split; [exact (more_nth _ _ _ _ (W c) Y)|].
  exists v, a. split; [exact V|]. split; [exact (more_nth _ _ _ _ (uo_att _ _ O) A)|exact I].
Qed.

Variables (L : list deal).
Hypothesis R : lrun cd (ReqLineStep.zs host) (w_px (h M)) L.

Theorem delivered_for k i p c q :
  DownAgree (cc k) (h M) k -> UpAgree h M c ->
  Used (cc k) (h M) k i p -> Took k p c q ->
  exists m, Answers (h M) c q m /\ nth_error (loans c L) m = Some (k,i) /\
    exists u a, nth_error (m_cs (w_px (h M))) c = Some u /\
      nth_error (u_att u) m = Some a /\ a_no a = i /\
      Asked (ReqLineStep.zs host) (q_n (m_cl (w_px (h M)) k)) i (a_text a).
Proof.
  intros D U Use (n & b & t & j & y & f & d & B & S0 & Al & E & W & P & At & I & ->).
  pose proof (T.wrote_in _ _ _ _ _ _ _ _ _ _ W At I) as Draw.
  pose proof (T.wrote_text _ _ _ _ _ _ W) as Text.
  cbn [as_one p_n] in Text.
  assert (Bounds : length (texts (s_resp (q_n (m_cl (w_px (h n)) k)))) <= p <
    length (texts (s_resp (q_n (m_cl (w_px (h (S n))) k))))).
  { rewrite Text, length_app. unfold T.plain. rewrite length_map.
    assert (j < length t) by (apply nth_error_Some; congruence). lia. }
  destruct (PoolDraw.pool_drawn _ _ _ _ _ _ _ _ _
    (ba_px _ _ _ _ (basic_all _ _ _ _ _ _ n H ltac:(lia))) S0 Al Bounds Draw)
    as (l & e & u & r & a & O & Ip & Q & F & Fi & Ho & Who & A & No).
  cbn [as_one p_n p_cs] in O, Ip, Q. rewrite <- E in Who.
  destruct (onward (S n) B) as [X Y Z V].
  destruct (X _ _ Q) as (v & Q' & On).
  destruct (PairFacts.ro_each _ _ (Z k) _ _ O) as (e' & O' & N & _).
  pose proof (D _ _ _ _ Use (V _ _ _ Ip) O') as Eq.
  assert (Ai : a_no a = i) by congruence.
  pose proof (more_nth _ _ _ _ (uo_att _ _ On) A) as A'.
  pose proof (more_nth _ _ _ _ (Y c) Who) as Y'.
  exists (r_for r). split; [exact (U _ _ _ _ B Q F Fi Ho)|]. split.
  - apply (loan_request _ _ _ _ _ _ _ _ R). split; [exact Y'|]. exists v,a. auto.
  - exists v,a. split; [exact Q'|]. split; [exact A'|]. split; [exact Ai|].
    destruct (pool_request _ _ _ _ _ _ _ (lrun_run _ _ _ _ R) Q' A') as (k' & K & Ask).
    assert (k' = k) as -> by congruence. now rewrite Ai in Ask.
Qed.

Definition Contributes k i c m := exists p q,
  Used (cc k) (h M) k i p /\ Took k p c q /\ In_resp (w_or (h M) c) m q.

Lemma owner k i c m :
  DownAgree (cc k) (h M) k -> UpAgree h M c ->
  Contributes k i c m -> nth_error (loans c L) m = Some (k,i).
Proof.
  intros D U (p & q & A & B & I).
  destruct (delivered_for k i p c q D U A B) as (r & (J & _) & F & _).
  now rewrite (PoolNgx.same_resp _ _ _ _ I J).
Qed.

Theorem isolation k i k' i' c m :
  DownAgree (cc k) (h M) k -> DownAgree (cc k') (h M) k' -> UpAgree h M c ->
  Contributes k i c m -> Contributes k' i' c m -> k = k' /\ i = i'.
Proof.
  intros D D' U A B. pose proof (owner _ _ _ _ D U A) as X.
  pose proof (owner _ _ _ _ D' U B) as Y. split; congruence.
Qed.

(** The converse needs uniqueness of the attempt, e.g. no retries.
    This condition only mentions loans and can be checked without reads. *)
Theorem one_response k i c m m' :
  DownAgree (cc k) (h M) k -> UpAgree h M c ->
  (forall x y, nth_error (loans c L) x = Some (k,i) ->
     nth_error (loans c L) y = Some (k,i) -> x = y) ->
  Contributes k i c m -> Contributes k i c m' -> m = m'.
Proof.
  intros D U Once A B. exact (Once _ _ (owner _ _ _ _ D U A) (owner _ _ _ _ D U B)).
Qed.
End RUN.

(** An old connection can only be taken from Free. The old loans are
    unchanged and the new borrower gets the next attempt index. *)
Theorem reloan cd host s L k p' c u :
  lrun cd host s L -> pstep cd host (as_one s k) p' -> Alone s k p' ->
  tx_on (q_tx (m_cl s k)) = None -> tx_on (p_tx p') = Some c ->
  nth_error (m_cs s) c = Some u ->
  book c New L = Some Free /\ u_open u = true /\ there u = [] /\
  (forall j, tx_on (q_tx (m_cl s j)) <> Some c) /\
  loans c (L ++ deals k (as_one s k) p') =
    loans c L ++ [(k, no_of (p_tx p'))].
Proof.
  intros R P A B E Q. destruct (book_right _ _ _ _ c R) as (a & Book & State).
  destruct (book_step _ _ _ _ _ _ _ (lrun_run _ _ _ _ R) P A State) as (b & Ok & _).
  assert (D : lent k (as_one s k) p' = [Takes c k (no_of (p_tx p'))]).
  { unfold lent. cbn [as_one p_tx]. now rewrite B, E. }
  rewrite deals_book, D in Ok. cbn [book next] in Ok. rewrite Nat.eqb_refl in Ok.
  destruct a; try discriminate Ok.
  - cbn in State. congruence.
  - destruct State as ((v & V & Open & Empty) & Nobody).
    assert (v = u) as -> by congruence. split; [exact Book|].
    split; [exact Open|]. split; [exact Empty|]. split; [exact Nobody|].
    unfold deals. rewrite loans_app, loans_app, loans_idles, D.
    cbn [loans flat_map loan_of]. now rewrite Nat.eqb_refl.
Qed.

(** A valid segment between two takes contains a matching return.
    Shutting the connection cannot serve as that return. *)
Lemma returned c k i tail b :
  book c (Lent k i) tail = Some b ->
  b = Free \/ b = New -> In (Backs c k i) tail.
Proof.
  assert (Dead : forall l, book c Gone l = Some b -> b = Gone).
  { induction l as [|[d x y|d x y|d x y|d] l IH]; cbn [book next];
      try congruence; destruct (d =? c); try discriminate; apply IH. }
  induction tail as [|[d x y|d x y|d x y|d] l IH]; cbn [book next].
  - intros F [->| ->]; discriminate.
  - destruct (d =? c); [discriminate|]. intros F G. right. auto.
  - destruct (Nat.eqb_spec d c) as [->|N]; [|intros F G; right; auto].
    destruct (Nat.eqb_spec k x), (Nat.eqb_spec i y); cbn; try discriminate.
    subst. intros. left. reflexivity.
  - destruct (d =? c); [|intros F G; right; auto].
    destruct ((k =? x) && (i =? y)); [|discriminate].
    intros F G. specialize (Dead l F). destruct G; congruence.
  - destruct (d =? c); [discriminate|]. intros F G. right. auto.
Qed.

(** No need to re-establish the first client's interpretation after it
    has disconnected. Use the original prefix for its delivery. *)
Theorem across_close cc cd co host h n M k i j l c m :
  n <= M -> phist_w cc cd co host h n -> phist_w cc cd co host h M ->
  DownAgree (cc k) (h n) k -> UpAgree h n c ->
  DownAgree (cc j) (h M) j -> UpAgree h M c ->
  Contributes cc cd host h n k i c m ->
  Contributes cc cd host h M j l c m -> k = j /\ i = l.
Proof.
  intros B H G D U D' U' X Y.
  destruct (world_loans _ _ _ _ _ _ H) as (L & R & _).
  destruct (world_loans _ _ _ _ _ _ G) as (L' & R' & _).
  pose proof (owner _ _ _ _ _ _ H _ R _ _ _ _ D U X) as F.
  pose proof (retained _ _ _ _ _ _ G _ _ _ _ _ _ B R R' F) as F'.
  pose proof (owner _ _ _ _ _ _ G _ R' _ _ _ _ D' U' Y) as Z. split; congruence.
Qed.

(** Both clients actually read a nonempty final response. This witnesses
    reuse, separately from the universal conditional theorem. *)
Theorem two_reads_detailed ro lv : exists h M n L,
  phist_w (fun _ => WholeWit.cw ro lv) cdp cdr PairRun.hostb h M /\ PoolTwo.snapshots h M n /\
  n <= M /\ w_ev (h n) 1 = [] /\ s_shut (q_n (m_cl (w_px (h n)) 0)) = true /\
  m_cs (w_px (h n)) = [PoolTwo.first_] /\ u_open PoolTwo.first_ = true /\
  PoolTwo.Twice_used (h M) PoolTwo.tB /\
  lrun cdp (ReqLineStep.zs PairRun.hostb) (w_px (h M)) L /\
  loans 0 L = [(0,0);(1,0)] /\
  Used (WholeWit.cw ro lv) (h M) 0 0 9 /\ Used (WholeWit.cw ro lv) (h M) 1 0 9.
Proof.
  destruct (PoolTwo.two_snapshots ro lv) as (h & M & n & L & H & Snap & T0 & B & E & Shut & Cs & Op & R & Loans).
  exists h,M,n,L. repeat (split; [assumption|]).
  destruct T0 as [_ _ (_ & _ & A) (_ & _ & B') _ _].
  split.
  - exists 0,0,n1,Complete,true. split.
    + left. split; [reflexivity|exists 0; rewrite A; reflexivity].
    + split; [vm_compute; lia|]. left. exists 0,n1,true. rewrite A. reflexivity.
  - exists 0,0,n2,Complete,true. split.
    + left. split; [reflexivity|exists 0; rewrite B'; reflexivity].
    + split; [vm_compute; lia|]. left. exists 0,n2,true. rewrite B'. reflexivity.
Qed.

Theorem two_reads ro lv : exists h M n L,
  phist_w (fun _ => WholeWit.cw ro lv) cdp cdr PairRun.hostb h M /\
  n <= M /\ w_ev (h n) 1 = [] /\ s_shut (q_n (m_cl (w_px (h n)) 0)) = true /\
  m_cs (w_px (h n)) = [PoolTwo.first_] /\ u_open PoolTwo.first_ = true /\
  PoolTwo.Twice_used (h M) PoolTwo.tB /\
  lrun cdp (ReqLineStep.zs PairRun.hostb) (w_px (h M)) L /\
  loans 0 L = [(0,0);(1,0)] /\
  Used (WholeWit.cw ro lv) (h M) 0 0 9 /\ Used (WholeWit.cw ro lv) (h M) 1 0 9.
Proof.
  destruct (two_reads_detailed ro lv) as (h & M & n & L & H & _ & T0).
  exists h,M,n,L. auto.
Qed.

(** Single active client. Projection of the conditional theorem, for the
    ordinary sized-origin histories embedded by DELTA-V. *)
Theorem single cfg cd co host h M :
  C.whist cfg cd co host h M ->
  exists g N, phist_w (fun _ => cfg) cd co host g N /\
    PoolOne.Same cd co host (h M) (g N) /\
    forall i j c m, DownAgree cfg (g N) 0 -> UpAgree g N c ->
      Contributes (fun _ => cfg) cd host g N 0 i c m ->
      Contributes (fun _ => cfg) cd host g N 0 j c m -> i = j.
Proof.
  intros H. destruct (PoolOne.one_client cfg (fun _ => cfg) cd co host eq_refl h M H)
    as (g & N & f & G & E & _ & Same).
  exists g,N. split; [exact G|]. split; [rewrite <- E; apply Same; apply le_n|].
  intros i j c m D U A B. destruct (world_loans _ _ _ _ _ _ G) as (L & R & _).
  exact (proj2 (isolation _ _ _ _ _ _ G _ R 0 i 0 j c m D D U A B)).
Qed.

(** Empty after return need not mean empty before return. In particular
    the bare-response path may discard the remaining buffer. *)
Theorem open_return cd host p p' c v :
  pstep cd host p p' -> tx_on (p_tx p) = Some c -> tx_on (p_tx p') = None ->
  nth_error (p_cs p') c = Some v -> u_open v = true ->
  (exists no x, p_tx p = Some (Tx no x (length x) (TDone c false))) /\
  there v = [] /\
  exists u, nth_error (p_cs p) c = Some u /\
    ((there u = [] /\ v = u) \/ (bare_last u /\ v = emptied u)).
Proof.
  intros P B E V O. destruct P; cbn [p_tx p_cs] in B,E,V;
    try congruence; try discriminate B; try discriminate E.
  all: cbn [p_tx p_cs]; try (cbn in B,E; congruence).
  all: try (cbn in E; destruct (over f); discriminate E).
  all: try (cbn in E; destruct (over f'); discriminate E).
  all: try (injection B as Eq; subst c).
  all: try (rewrite (setn_at _ _ _ _ H) in V; injection V as Eq;
    subst v; discriminate O).
  - split; [exists no,x; reflexivity|]. assert (v = u) as -> by congruence. split; [assumption|].
    exists u. auto.
  - split; [exists no,x; reflexivity|]. rewrite (setn_at _ _ _ _ H) in V. injection V as <-.
    split; [apply emptied_there|]. exists u. auto.
  - destruct (H0 c B) as (u & X & Y). congruence.
Qed.

Corollary between_loans c k i j l pre gap post a :
  book c New (pre ++ Takes c k i :: gap ++ Takes c j l :: post) = Some a ->
  In (Backs c k i) gap.
Proof.
  rewrite book_app. destruct (book c New pre) as [s|]; [|discriminate].
  cbn [book next]. rewrite Nat.eqb_refl. destruct s; try discriminate;
    rewrite book_app; destruct (book c (Lent k i) gap) as [b|] eqn:E;
    try discriminate; cbn [book next]; rewrite Nat.eqb_refl;
    destruct b; try discriminate; intros; eapply returned; eauto.
Qed.
