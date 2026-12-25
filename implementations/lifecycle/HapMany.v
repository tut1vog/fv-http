(** * IV301-IV306: any number of requests on one HAProxy connection

    [ConnHS.hap_two_next] is about two requests.  A connection has any
    number, and the path from one to the next is always the same
    ([HapNext.Next]), so this is an induction on the requests that were
    kept behind, and not a second argument about a pair.

    - [Conn] (IV301): what one connection did: the caller's steps for a
      request, the stream detached, octets while the connection waits, a
      new stream, and so on; the last request is in the state [y].  It
      holds the caller's steps and the C structures at the detaching, and
      says nothing of the client, of HTTP or of positions;
    - [conn_runs]: each request of it is a run of [HapDemux] on the octets
      that the one before it left, with those that came in between;
    - [conn_allowed] (IV306): what every request that another one followed
      has in common;
    - [hap_conn] (IV303-IV305): the client writes [ser q] for each request
      of [qs], then anything.  Every request of the connection holds what
      the client's request of the same number says; the octets received
      are the client's requests, whole and in order, and what is left in
      the buffer; and HS has one execution with a commit for each, whose
      spans are the client's writes, end to end.

    That a request was received whole is no premise ([LifeHS.hap_whole]).
    The requests have no Transfer-Encoding and are not CONNECT; no waiting
    call rewrote the buffer ([quiet_stages]).  The role is the one of a
    frontend: HAProxy reads what a client wrote.  What it writes to a
    server is not here: [hap_conn] gives the requests as HAProxy holds
    them, which is where a theorem about its writing would begin.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser SDCorrespondence INVCore HSExec HSRel HSKeep HSObs.
From FvHttp Require SFOrigin SFDiscard.
From HapFV Require Import HapOct HapState HapObs HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode.
From IVHF Require HapHF.
From IVLife Require Import HapLife HapReuse LifeHS ConnHS.
Import ListNotations.

(** ** The connection (IV301) *)
Section CONN.
Variables (K : Type) (C : istages K) (rk : N -> option K) (kf : K -> N) (cap2 : nat).

(** [cap]: the room in the buffer for the request that [x] is about;
    [cap2]: for those after it.  The list: the states in which the requests
    before the last one were when their streams were detached.  The octets:
    all that was received from [x] on. *)
Inductive Conn (cap : nat) (x : dloc * dst K) : list (dst K) -> octs -> dloc * dst K -> Prop :=
| CLast tr y : DStar K C rk cap x tr y -> Conn cap x [] (d_recvd K tr) y
| CKeep tr w c d e c' w' l r y : DStar K C rk cap x tr (LOut, w) -> At K kf c w -> Next cap c d e c' -> At K kf c' w' ->
    length (d_buf K w ++ d) <= cap2 -> Conn cap2 (LOut, w') l r y -> Conn cap x (w :: l) (d_recvd K tr ++ d ++ r) y.

(** IV306.  Every request that another one followed was read to its end,
    with the peer's side open, and by its own flags and by those of every
    response to it allowed another ([HapMode.goes_on]).  The part about the
    flags is for every [History] of the stream, and [Conn] does not ask that
    there is one; [HapServer.ConnM] does, with the evidence (IV311). *)
Theorem conn_allowed cap x l r y : Conn cap x l r y ->
  Forall (fun w => d_st K w = MDone /\ d_eos K w = false /\ exists c s, At K kf c w /\ c_h1s c = Some s /\ keeps c s = true /\
    forall h, History s h -> req_keeps (d_flags K w) = true /\ forall p, In (PRes p) h -> res_keeps p = true) l.
Proof.
  induction 1 as [|cap x tr w c d e c' w' l r y _ A N _ _ _ IH]; constructor; [|exact IH].
  destruct (next_c _ _ _ _ _ N) as (s & old & Es & Ke & Eo & _). pose proof A as [Ab Ae _ (s0 & Es0 & (M1 & _) & _)]. rewrite Es in Es0. injection Es0 as <-.
  split; [|split; [congruence|]].
  - rewrite <- M1. unfold keeps in Ke. rewrite !andb_true_iff in Ke. destruct Ke as [[_ D] _]. destruct (m_state (s_req s)); try discriminate D; reflexivity.
  - exists c, s. split; [exact A|]. split; [exact Es|]. split; [exact Ke|]. intros h H. destruct (goes_on K kf cap c w d e c' s h A N Es H) as (_ & _ & _ & _ & Rk & Rs).
    split; [exact Rk|]. intros p Hp. apply in_split in Hp as (a & b & E). exact (proj1 (Rs a p b E)).
Qed.

(** Where a new stream begins: [B] in the buffer; [e]: the peer's end was
    seen. *)
Definition begin (e : bool) (B : octs) : dst K := if e then set_eos K (set_buf K (dst0 K C) B) else set_buf K (dst0 K C) B.

Lemma begin_run cap e B tr y : length B <= cap -> DStar K C rk cap (LOut, begin e B) tr y -> exists tr', DRun K C rk cap B tr' y /\ d_recvd K tr' = d_recvd K tr.
Proof.
  intros L S. pose proof (DRun0 K C rk cap B L) as R. destruct e.
  - exists ([DEos K] ++ tr). split; [|reflexivity]. eapply star_run; [|exact S]. apply (DRunS _ _ _ _ _ [] _ _ _ R). apply XEos. reflexivity.
  - exists tr. split; [exact (star_run _ _ _ _ _ [] _ _ _ R S)|reflexivity].
Qed.

(** Every request is a run of [HapDemux] of its own: [B]: what it found. *)
Inductive Runs (cap : nat) (B : octs) : list (dst K) -> octs -> dloc * dst K -> Prop :=
| RLast tr y : DRun K C rk cap B tr y -> Runs cap B [] (d_recvd K tr) y
| RKeep tr w1 w l r y : DRun K C rk cap B tr (LOut, w1) -> d_stat K w1 = DBlk -> same_request K w w1 -> length (d_buf K w1) <= cap2 ->
    Runs cap2 (d_buf K w1) l r y -> Runs cap B (w :: l) (d_recvd K tr ++ r) y.

Theorem conn_runs (IO : InitOk K C kf) cap x l r y : Conn cap x l r y -> forall e B, x = (LOut, begin e B) -> length B <= cap -> Runs cap B l r y.
Proof.
  induction 1 as [cap x tr y S|cap x tr w c d e c' w' l r y S A N A' Lc _ IH]; intros e0 B -> L.
  - destruct (begin_run _ _ _ _ _ L S) as (tr' & R & <-). constructor. exact R.
  - destruct (begin_run _ _ _ _ _ L S) as (tr' & R & <-). destruct (reuse_derived K C kf rk cap B tr' w c d e c' w' IO R A N A') as (tr1 & w1 & x' & R1 & V1 & B1 & Sm & (w0 & E0 & G & _) & _).
    injection E0 as <-. rewrite app_assoc, <- V1. apply (RKeep cap B tr1 w1); try assumption; rewrite B1; [exact Lc|].
    apply (IH e); [|exact Lc]. f_equal. destruct (next_start K C kf IO cap c w d e c' w' A N A') as (_ & _ & _ & _ & ->). reflexivity.
Qed.
End CONN.

(** ** Against the client's requests, HF and HS (IV303-IV305) *)
Section CLIENT.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).

(** The requests that this is about, and what HAProxy holds of one: where a
    theorem about what it writes on would begin. *)
Definition Plain (q : request) : Prop := ser_ok q = true /\ req_method q <> m_connect /\ field_values s_transfer_encoding (req_fields q) = [].
Definition Holds (q : request) (w : dst K) : Prop :=
  exists l, d_line K w = Some l /\ HapHF.HapCorresponds q (HapHF.hap_request (HReqd l (d_hdrs K w) (d_flags K w) (d_data K w) (d_tlrs K w))).

Lemma holds_same q w w1 : same_request K w w1 -> Holds q w1 -> Holds q w.
Proof. unfold Holds. intros (-> & -> & -> & -> & ->) H. exact H. Qed.

Variables (strictd : bool) (ws : list bytes).
(** The first [i] writes are read; the spans of the next [n]. *)
Definition spans (i n : nat) : list (nat * nat) := map (fun j => (xlen j ws, xlen (S j) ws)) (seq i n).

(** One request, wherever it begins in the client's octets. *)
Lemma one cap i es ss q tl B tr o w z : (Z.of_nat cap <= 2147483647)%Z -> Plain q -> nth_error ws i = Some (ser q) ->
  DRun K Q (no_undo K) cap B tr (o, w) -> d_stat K w = DBlk -> skipn (xlen i ws) (xs ws) = ser q ++ tl -> (B ++ d_recvd K tr) ++ z = ser q ++ tl -> xlen i ws <= length (xs ws) ->
  B ++ d_recvd K tr = ser q ++ left K (o, w) /\ tl = left K (o, w) ++ z /\ Holds q w /\ 0 < length (ser q) /\
  ND.OStar strictd ws RelRfc (reading_at (xlen i ws) es ss (length B) 0) (hap_hs_at K (xlen i ws) es ss (length (B ++ d_recvd K tr)) (o, w)) /\
  hap_hs_at K (xlen i ws) es ss (length (B ++ d_recvd K tr)) (o, w) = committed_at (xlen i ws) es ss (length (B ++ d_recvd K tr)) (length (ser q)).
Proof.
  intros Hc (O & Nc & NT) Ni R G Es Ez Li. destruct (hap_whole _ _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hc O Nc NT R G Ez) as (E & T).
  destruct (hap_first _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hc O Nc NT R G E) as (_ & P & Ad & Co).
  split; [exact E|]. split; [exact T|]. split; [exact Co|]. split; [exact P|]. split.
  - apply (hap_star_at K Kok Q (no_undo K) cap (quiet_ok K Kok Kq C OK) ltac:(discriminate) strictd ws RelRfc); [exact Li|exact R|right; exact G|exists z; rewrite Es, <- Ez; reflexivity|exact (fun _ => Ad)].
  - unfold hap_hs_at. cbn [snd]. rewrite G. f_equal. rewrite E, length_app. lia.
Qed.

Lemma combine_app {X Y} (a : list X) (b : list Y) a' b' : length a = length b -> combine (a ++ a') (b ++ b') = combine a b ++ combine a' b'.
Proof. revert b. induction a as [|x a IH]; intros [|y b] L; try discriminate L; [reflexivity|]. injection L as L. cbn. rewrite (IH b L). reflexivity. Qed.
Lemma xs_app a b : xs (a ++ b) = xs a ++ xs b. Proof. unfold xs. apply flat_map_app. Qed.
Lemma skip_writes i w tl : skipn i ws = w :: tl -> skipn (xlen i ws) (xs ws) = w ++ xs tl /\ xlen (S i) ws = xlen i ws + length w /\ nth_error ws i = Some w /\ skipn (S i) ws = tl /\ xlen i ws <= length (xs ws).
Proof.
  intros E. pose proof (firstn_skipn i ws) as F. rewrite E in F.
  assert (Li : i < length ws) by (destruct (Nat.lt_ge_cases i (length ws)) as [L|L]; [exact L|rewrite skipn_all2 in E by exact L; discriminate E]).
  assert (S1 : firstn (S i) ws = firstn i ws ++ [w]).
  { rewrite <- F at 1. rewrite firstn_app, length_firstn, Nat.min_l by lia. replace (S i - i) with 1 by lia. rewrite firstn_firstn, Nat.min_r by lia. reflexivity. }
  split; [|split; [|split; [|split]]].
  - rewrite <- F at 2. rewrite xs_app. unfold xlen. rewrite skipn_app, skipn_all, Nat.sub_diag, xs_cons. reflexivity.
  - unfold xlen. rewrite S1, xs_app, length_app, xs_cons, app_nil_r. reflexivity.
  - rewrite <- F, nth_error_app2; rewrite length_firstn, Nat.min_l by lia; [|lia]. rewrite Nat.sub_diag. reflexivity.
  - rewrite <- (firstn_skipn (S i) ws) in F at 2. rewrite S1, <- app_assoc in F. apply app_inv_head in F. injection F as F. symmetry. exact F.
  - rewrite <- F, xs_app, length_app. unfold xlen. rewrite F. lia.
Qed.

Lemma runs_client cap2 (Hc2 : (Z.of_nat cap2 <= 2147483647)%Z) cap B l r y : Runs K Q (no_undo K) cap2 cap B l r y -> (Z.of_nat cap <= 2147483647)%Z ->
  forall i es ss qs later o w z, y = (o, w) -> d_stat K w = DBlk -> length qs = S (length l) -> Forall Plain qs -> skipn i ws = map ser qs ++ later -> length es = length ss ->
  skipn (xlen i ws) (xs ws) = (B ++ r) ++ z ->
  B ++ r = xs (map ser qs) ++ left K (o, w) /\ xs later = left K (o, w) ++ z /\ Forall2 Holds qs (l ++ [w]) /\ Forall (fun q => 0 < length (ser q)) qs /\
  exists b es' ss' n, let h := hap_hs_at K b es' ss' n (o, w) in ND.OStar strictd ws RelRfc (reading_at (xlen i ws) es ss (length B) 0) h /\ ND.ospans h = combine ss es ++ spans i (length qs).
Proof.
  intros R. induction R as [cap B tr y R|cap B tr w1 w0 l r y R G1 Sm L1 _ IH]; intros Hc i es ss qs later o w z -> G Lq Pq Ews Les Ez;
    (destruct qs as [|q qs]; [discriminate Lq|]); injection Lq as Lq; inversion_clear Pq as [|? ? Pl Pq']; cbn [map app] in Ews; destruct (skip_writes i _ _ Ews) as (Sk & X1 & Ni & Sk1 & Li); rewrite Sk in Ez.
  - destruct qs; [|discriminate Lq]. cbn [map app] in *.
    destruct (one cap i es ss q (xs later) B tr o w z Hc Pl Ni R G Sk (eq_sym Ez) Li) as (E & T & Co & P & St & Eh).
    split; [rewrite xs_cons, app_nil_r; exact E|]. split; [exact T|]. split; [constructor; [exact Co|constructor]|]. split; [auto|].
    do 4 eexists. split; [exact St|]. rewrite Eh. unfold ND.ospans. cbn [committed_at o_starts o_k k_ends]. rewrite combine_app by (symmetry; exact Les). cbn [spans seq map length combine]. rewrite X1. reflexivity.
  - assert (Ez' : (B ++ d_recvd K tr) ++ (r ++ z) = ser q ++ xs (map ser qs ++ later)) by (rewrite Ez, <- !app_assoc; reflexivity).
    destruct (one cap i es ss q _ B tr LOut w1 (r ++ z) Hc Pl Ni R G1 Sk Ez' Li) as (E & T & Co & P & St & Eh). change (left K (LOut, w1)) with (d_buf K w1) in *.
    assert (Es2 : skipn (xlen (S i) ws) (xs ws) = (d_buf K w1 ++ r) ++ z).
    { rewrite X1, <- app_assoc, <- T, Nat.add_comm, <- skipn_skipn, Sk, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
    destruct (IH Hc2 (S i) (es ++ [xlen (S i) ws]) (ss ++ [xlen i ws]) qs later o w z eq_refl G Lq Pq' Sk1 ltac:(rewrite !length_app; cbn; lia) Es2) as (E2 & T2 & Co2 & P2 & b & es' & ss' & n & St2 & Sp2).
    split; [cbn [map]; rewrite xs_cons, app_assoc, E, <- !app_assoc, E2; reflexivity|]. split; [exact T2|].
    split; [cbn [app]; constructor; [exact (holds_same _ _ _ Sm Co)|exact Co2]|]. split; [auto|]. exists b, es', ss', n. split.
    + refine (star_trans strictd ws RelRfc _ _ _ St _). rewrite Eh.
      assert (Er : committed_at (xlen i ws) es ss (length (B ++ d_recvd K tr)) (length (ser q)) = reading_at (xlen (S i) ws) (es ++ [xlen (S i) ws]) (ss ++ [xlen i ws]) (length (d_buf K w1)) 0).
      { unfold committed_at, reading_at. rewrite E, X1, !length_app. cbn [length]. rewrite !Nat.add_assoc, Nat.add_0_r. reflexivity. }
      rewrite Er. exact St2.
    + rewrite Sp2, combine_app by (symmetry; exact Les). rewrite <- app_assoc. reflexivity.
Qed.
End CLIENT.

(** The connection from its beginning.  [y]: the last request is complete.
    [l ++ [w]]: the requests, in the order in which they were read. *)
Theorem hap_conn K Kok Kq C kf cap cap2 strictd qs later B l r o w :
  IncOk K Kok C -> QuietOk K Kok C Kq -> InitOk K C kf -> HeadReads (whole0 K C) -> (Z.of_nat cap <= 2147483647)%Z -> (Z.of_nat cap2 <= 2147483647)%Z ->
  Forall Plain qs -> length qs = S (length l) ->
  let ws := map ser qs ++ later in let Q := quiet_stages K Kq C in
  length B <= cap -> Conn K Q (no_undo K) kf cap2 cap (LOut, begin K Q false B) l r (o, w) -> d_stat K w = DBlk ->
  (exists z, xs ws = (B ++ r) ++ z) ->
  B ++ r = xs (map ser qs) ++ left K (o, w) /\ Forall2 (Holds K) qs (l ++ [w]) /\
  exists b es ss n, let h := hap_hs_at K b es ss n (o, w) in
    OReach strictd ws RelRfc h /\ ND.ospans h = spans ws 0 (length qs) /\ ND.ProcOrigin ws h.
Proof.
  intros OK QOK IO HR Hc Hc2 Pq Lq ws Q LB Cn G (z & Ez).
  assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption).
  pose proof (conn_runs K Q (no_undo K) kf cap2 IO' _ _ _ _ _ Cn false B eq_refl LB) as R.
  destruct (runs_client K Kok Kq C OK QOK HR strictd ws cap2 Hc2 cap B l r _ R Hc 0 [] [] qs later o w z eq_refl G Lq Pq eq_refl eq_refl Ez) as (E & _ & Co & P & b & es & ss & n & St & Sp).
  split; [exact E|]. split; [exact Co|]. exists b, es, ss, n. cbn [combine app] in Sp.
  assert (LB' : 0 + length B <= length (xs ws)) by (rewrite Ez, !length_app; lia).
  split; [|split; [exact Sp|]].
  - exact (proj1 (ND.ostar_ext _ _ _ _ _ (hs_start strictd ws RelRfc) (star_trans strictd ws RelRfc _ _ _ (hs_grow strictd ws RelRfc 0 (length B) 0 LB') St))).
  - apply (own_writes ws _ (length qs)); [unfold ws; rewrite length_app, length_map; lia| |exact Sp].
    intros i Li. destruct (nth_error qs i) as [q|] eqn:Eq; [|apply nth_error_None in Eq; lia].
    assert (Eq' : skipn i ws = ser q :: skipn (S i) ws).
    { unfold ws. destruct (nth_error_split _ _ Eq) as (a & c & -> & <-). rewrite map_app, <- app_assoc. cbn [map app].
      change (S (length a)) with (1 + length a). rewrite <- skipn_skipn, <- (length_map ser a), skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
    destruct (skip_writes ws i _ _ Eq') as (_ & -> & _). rewrite Forall_forall in P. pose proof (P q (nth_error_In _ _ Eq)). lia.
Qed.
