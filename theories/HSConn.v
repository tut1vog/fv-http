(** * HS61-HS70 (file HSConn): the request lifecycle against the RFC's own
    obligations

    HS-III-B proved the dynamic boundary invariant from one obligation,
    [HSLife.CommitsComplete]: when a commit happens, the bytes it consumes
    are exactly one complete request of the domain and the remainder is
    kept.  That obligation bundles two different things, and HS-O10 asked
    where each comes from.  This file splits them, gives each its own
    normative source, and derives the bundled obligation from the two.

    - [zreader] (HS62): the recipient announces, on the bytes that have
      been delivered and not consumed, the *bytes it attributes* to a
      received request ([c]) and *how many bytes it consumes* ([n]).  Those
      are two different numbers in the model, and no step forces them to
      agree.  Processing is a separate relation, as in HS-III-B.
    - [ClaimsComplete] (HS61, A): what a recipient attributes to a received
      request is a complete request of the domain, and it is a prefix of
      what has arrived.  Normative source: RFC 9110 6.1 - a message is
      complete once the bytes its framing indicates are available, and a
      received request *is* a message.
    - [ConsumesClaim] (HS61, B): a commit consumes exactly the bytes it
      attributed.  Normative source, as far as it goes: RFC 9112 9.3 says
      a server must read the complete request body or close the connection
      after responding, which bears on the "no fewer" direction but is an
      obligation on the connection's lifecycle, not on a single commit.
      The "no more" direction has *no* direct clause: RFC 9112 9.3.2
      allows a server to process pipelined safe-method requests in
      parallel and only requires the responses to be sent in the order the
      requests were received, so response ordering gives neither
      sequential processing nor the upper bound (HS-F28).  Both directions
      stay open (HS-O10b, HS-O10c).  A commit may not consume bytes that
      have not arrived ([n <= length (z_in ws s)] in the step); that is not
      a normative assumption but what "consume" means.
    - [ZStep] (HS63): writing, *delivery* (a separate step: bytes written
      are not bytes arrived, HS66), processing, committing, aborting and
      closing.  [ZAbort] is the abstract form of a recipient that stops
      without committing; it is *not* a model of RFC 9112 9.3's "close the
      connection after responding", because this file has no response
      event at all, so [ZAbort] and [ZClose] differ only in their label
      and premise (HS-F31).
    - [claims_commits_complete] (HS68): (A) and (B) give
      [HSLife.CommitsComplete] for the recipient read as an HS-III-B
      recipient.  With [z_to_y] (HS67) every H1-v7 execution is an H1-v6
      execution, so the boundary invariant and NO transfer
      ([z_boundary], [hs_h1v7_no], HS69).
    - [claim_without_consume_violates] (HS68, the negative half): (A)
      alone does not establish the boundary invariant.  A recipient that
      attributes the right request and consumes one byte too many reaches
      a state whose observation has no structural integrity.  What this
      proves is exactly (A) -/-> safety; it does not prove that safety
      requires (B), and the witness is not claimed to be RFC-compliant in
      every other respect.  (B) is *a* condition that completes the present
      proof; its necessity and its normative source are open (HS-F29).
    - [zpi] (HS64, HS66): write messages are counted on bytes *written*,
      read messages on commits; delivery sits in between
      ([xfull_mono] is what makes the two comparable). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore INVCore HSDomain HSMain HSSend HSSpec HSRecv HSExec HSLife.
Import ListNotations.

(** ** HS66: written, delivered, consumed

    The write observation counts messages against the bytes written; the
    recipient reads the bytes delivered.  Delivery lags behind writing, so
    the two are compared by monotonicity. *)
Lemma xfull_mono ws n n' : n <= n' -> xfull ws n <= xfull ws n'.
Proof.
  revert n n'. induction ws as [|w ws IH]; intros n n' L; cbn [xfull]; [lia|].
  destruct (Nat.leb_spec (length w) n) as [Hn|Hn].
  - replace (length w <=? n') with true by (symmetry; apply Nat.leb_le; lia).
    apply le_n_S. apply IH. lia.
  - destruct (length w <=? n'); lia.
Qed.

Section Conn.
Variable St : Type.

(** ** HS62: the recipient announces a request and a consumption *)
Record zreader := ZR {
  rz_process : St -> bytes -> St -> Prop;
  rz_commit : St -> bytes -> bytes -> nat -> St -> Prop }.

(** (A) RFC 9110 6.1: what is attributed to a received request is a
    complete request, and it has arrived. *)
Definition ClaimsComplete (P : bytes -> Prop) (rz : zreader) : Prop :=
  forall st u c n st', Arrival P u -> rz_commit rz st u c n st' ->
    P c /\ exists y, u = c ++ y.

(** (B) RFC 9112 9.3: a commit consumes exactly what it attributed.

    [ConsumesClaim] is the *global* form: it constrains every internal
    state and every input, including states that are not reachable and
    inputs that are not produced by a compliant sender.  [ClaimsComplete]
    constrains only inputs in [Arrival P], so the two quantify over
    different ranges.  [ConsumesClaimOn] is the obligation restricted to
    the same range as (A); the boundary results below are proved from the
    restricted form, and the global form is the special case
    ([consumes_claim_on]).  Which of the two a real recipient satisfies,
    and whether either is normatively required, is HS-O10b/HS-O10c. *)
Definition ConsumesClaim (rz : zreader) : Prop :=
  forall st u c n st', rz_commit rz st u c n st' -> n = length c.

Definition ConsumesClaimOn (P : bytes -> Prop) (rz : zreader) : Prop :=
  forall st u c n st', Arrival P u -> rz_commit rz st u c n st' -> n = length c.

Lemma consumes_claim_on (P : bytes -> Prop) rz :
  ConsumesClaim rz -> ConsumesClaimOn P rz.
Proof. intros H st u c n st' _ Hco. exact (H st u c n st' Hco). Qed.

(** The state.  [z_pos] is the *logical consumption* position: the
    cumulative number of bytes that commit events have removed from the
    pending protocol input.  It is deliberately not the physical read
    position and not the parsing progress - a recipient may read ahead
    into later requests, or parse further than it commits, and this model
    says nothing about either (HS-F30; registered as HS-O14). *)
Record zst := ZS {
  z_sent : nat; z_deliv : nat; z_pos : nat;
  z_ends : list nat; z_open : bool; z_rd : St }.

Inductive ZEv := ZWrite (n : nat) | ZDeliver (n : nat) | ZProcess | ZCommit (c : bytes) | ZAbort | ZClose.

Definition z_in (ws : list bytes) (s : zst) : bytes := skipn (z_pos s) (firstn (z_deliv s) (xs ws)).

Inductive ZStep (ws : list bytes) (rz : zreader) : zst -> ZEv -> zst -> Prop :=
| ZS_write s n :
    z_open s = true -> z_sent s + n <= length (xs ws) ->
    ZStep ws rz s (ZWrite n)
      (ZS (z_sent s + n) (z_deliv s) (z_pos s) (z_ends s) true (z_rd s))
| ZS_deliver s n :
    z_open s = true -> z_deliv s + n <= z_sent s ->
    ZStep ws rz s (ZDeliver n)
      (ZS (z_sent s) (z_deliv s + n) (z_pos s) (z_ends s) true (z_rd s))
| ZS_process s st' :
    z_open s = true -> rz_process rz (z_rd s) (z_in ws s) st' ->
    ZStep ws rz s ZProcess
      (ZS (z_sent s) (z_deliv s) (z_pos s) (z_ends s) true st')
| ZS_commit s c n st' :
    z_open s = true -> n <= length (z_in ws s) ->
    rz_commit rz (z_rd s) (z_in ws s) c n st' ->
    ZStep ws rz s (ZCommit c)
      (ZS (z_sent s) (z_deliv s) (z_pos s + n) (z_ends s ++ [z_pos s + n]) true st')
| ZS_abort s :
    z_open s = true ->
    ZStep ws rz s ZAbort (ZS (z_sent s) (z_deliv s) (z_pos s) (z_ends s) false (z_rd s))
| ZS_close s :
    ZStep ws rz s ZClose (ZS (z_sent s) (z_deliv s) (z_pos s) (z_ends s) false (z_rd s)).

Definition ZInit (s0 : St) (s : zst) : Prop := s = ZS 0 0 0 [] true s0.
Definition ZReach (ws : list bytes) (rz : zreader) (s0 : St) : zst -> Prop :=
  Reach zst ZEv (ZInit s0) (ZStep ws rz).

(** ** HS68: (A) and (B) give the HS-III-B obligation *)
Definition y_of_zr (rz : zreader) : reader St :=
  RD (rz_process rz)
     (fun st u m t b rest st' => exists c n, rz_commit rz st u c n st' /\ rest = skipn n u).

Theorem claims_commits_complete_on (P : bytes -> Prop) rz :
  ClaimsComplete P rz -> ConsumesClaimOn P rz -> CommitsComplete P (y_of_zr rz).
Proof.
  intros HA HB st u m t b rest st' Har (c & n & Hco & Er).
  destruct (HA st u c n st' Har Hco) as (Hc & y & Ey).
  pose proof (HB st u c n st' Har Hco) as En.
  exists c. split; [exact Hc|].
  rewrite Er, En, Ey, skipn_app, Nat.sub_diag, skipn_all. cbn [skipn app]. reflexivity.
Qed.

Corollary claims_commits_complete (P : bytes -> Prop) rz :
  ClaimsComplete P rz -> ConsumesClaim rz -> CommitsComplete P (y_of_zr rz).
Proof. intros HA HB. exact (claims_commits_complete_on P rz HA (consumes_claim_on P rz HB)). Qed.
End Conn.

Arguments ZR {St}.
Arguments rz_process {St}.
Arguments rz_commit {St}.
Arguments ClaimsComplete {St}.
Arguments ConsumesClaim {St}.
Arguments ConsumesClaimOn {St}.
Arguments consumes_claim_on {St}.
Arguments ZS {St}.
Arguments z_sent {St}.
Arguments z_deliv {St}.
Arguments z_pos {St}.
Arguments z_ends {St}.
Arguments z_open {St}.
Arguments z_rd {St}.
Arguments z_in {St}.
Arguments ZStep {St}.
Arguments ZInit {St}.
Arguments ZReach {St}.
Arguments y_of_zr {St}.
Arguments claims_commits_complete {St}.
Arguments claims_commits_complete_on {St}.

(** ** HS63, HS67: the positions, and the execution read as an HS-III-B one

    [ZOrd] needs no obligation: consumed <= delivered <= written <= the
    stream.  It is what makes the translation below arithmetically sound. *)
Definition ZOrd {St} (ws : list bytes) (s : zst St) : Prop :=
  z_pos s <= z_deliv s /\ z_deliv s <= z_sent s /\ z_sent s <= length (xs ws).

Lemma z_ord ws {St} (rz : zreader St) s0 s :
  ZReach ws rz s0 s -> ZOrd ws s.
Proof.
  apply (ind_invariant (zst St) ZEv (ZInit s0) (ZStep ws rz)).
  split.
  - intros s1 ->. repeat split; cbn; lia.
  - intros s1 e s' (Hpd & Hds & Hsl) Hstep.
    destruct Hstep as [s1 n Ho Hn|s1 n Ho Hn|s1 st' Ho Hpr|s1 c n st' Ho Hn Hco|s1 Ho|s1];
      cbn [z_sent z_deliv z_pos]; repeat split; cbn [z_sent z_deliv z_pos]; try lia.
    pose proof (length_skipn (z_pos s1) (firstn (z_deliv s1) (xs ws))) as Lu.
    rewrite length_firstn, Nat.min_l in Lu by lia.
    unfold z_in in Hn. rewrite Lu in Hn. lia.
Qed.

Definition y_of_zs {St} (s : zst St) : yst St :=
  YS (z_deliv s) (z_pos s) (z_ends s) (z_open s) (z_rd s).

Lemma z_to_y ws {St} (rz : zreader St) s0 s :
  ZReach ws rz s0 s -> YReach ws (y_of_zr rz) s0 (y_of_zs s).
Proof.
  intros HR. induction HR as [s Hi|s e s' HR IH Hstep].
  - apply RInit. unfold ZInit in Hi. subst s. reflexivity.
  - pose proof (z_ord ws rz s0 s HR) as (Hpd & Hds & Hsl).
    destruct Hstep as [s n Ho Hn|s n Ho Hn|s st' Ho Hpr|s c n st' Ho Hn Hco|s Ho|s].
    + unfold y_of_zs in *. cbn [z_sent z_deliv z_pos z_ends z_open z_rd].
      rewrite Ho in IH. exact IH.
    + eapply RNext; [exact IH|].
      exact (YS_write St ws (y_of_zr rz) (y_of_zs s) n Ho ltac:(cbn [y_sent y_of_zs]; lia)).
    + eapply RNext; [exact IH|].
      exact (YS_process St ws (y_of_zr rz) (y_of_zs s) st' Ho Hpr).
    + eapply RNext; [exact IH|].
      assert (Lu : length (z_in ws s) = z_deliv s - z_pos s).
      { unfold z_in. rewrite length_skipn, length_firstn, Nat.min_l by lia. reflexivity. }
      assert (E : ZS (z_sent s) (z_deliv s) (z_pos s + n) (z_ends s ++ [z_pos s + n]) true st'
                  = ZS (z_sent s) (z_deliv s)
                       (z_deliv s - length (skipn n (z_in ws s)))
                       (z_ends s ++ [z_deliv s - length (skipn n (z_in ws s))]) true st').
      { rewrite length_skipn, Lu.
        replace (z_deliv s - (z_deliv s - z_pos s - n)) with (z_pos s + n)
          by (rewrite Lu in Hn; lia).
        reflexivity. }
      rewrite E.
      refine (YS_commit St ws (y_of_zr rz) (y_of_zs s) [] [] [] (skipn n (z_in ws s)) st' Ho _).
      cbn [rd_commit y_of_zr]. exists c, n. split; [exact Hco|reflexivity].
    + eapply RNext; [exact IH|]. exact (YS_close St ws (y_of_zr rz) (y_of_zs s)).
    + eapply RNext; [exact IH|]. exact (YS_close St ws (y_of_zr rz) (y_of_zs s)).
Qed.

(** HS67: the boundary invariant of the normative execution. *)
Theorem z_boundary_on ws {St} (rz : zreader St) (P : bytes -> Prop) s0 :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> ClaimsComplete P rz -> ConsumesClaimOn P rz ->
  forall s, ZReach ws rz s0 s ->
    z_ends s = firstn (length (z_ends s)) (xc ws) /\
    z_pos s = xlen (length (z_ends s)) ws /\
    length (z_ends s) <= length ws.
Proof.
  intros HPf HPne Hws HA HB s HR.
  destruct (y_boundary ws (y_of_zr rz) P s0 HPf HPne Hws
              (claims_commits_complete_on P rz HA HB) (y_of_zs s) (z_to_y ws rz s0 s HR))
    as (Ee & Ep & Lk & _).
  cbn [y_ends y_pos y_of_zs] in Ee, Ep, Lk. auto.
Qed.

Corollary z_boundary ws {St} (rz : zreader St) (P : bytes -> Prop) s0 :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> ClaimsComplete P rz -> ConsumesClaim rz ->
  forall s, ZReach ws rz s0 s ->
    z_ends s = firstn (length (z_ends s)) (xc ws) /\
    z_pos s = xlen (length (z_ends s)) ws /\
    length (z_ends s) <= length ws.
Proof.
  intros HPf HPne Hws HA HB.
  exact (z_boundary_on ws rz P s0 HPf HPne Hws HA (consumes_claim_on P rz HB)).
Qed.

(** ** HS64: the observation

    Write messages count the requests *written* in full, read messages the
    commits.  Delivery lies between the two, which is why [xfull_mono] is
    needed to compare them. *)
Definition zpi {St} (ws : list bytes) (s : zst St) : hop nat :=
  Hop (h1_w (firstn (xfull ws (z_sent s)) (xc ws))) (h1_r (z_ends s) (z_ends s)).

Lemma zpi_reads {St} ws (s : zst St) : length (hr (zpi ws s)) = length (z_ends s).
Proof. unfold zpi, h1_r. cbn [hr]. rewrite length_map, List.length_seq. reflexivity. Qed.

Theorem zpi_boundary_on ws {St} (rz : zreader St) (P : bytes -> Prop) s0 :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> ClaimsComplete P rz -> ConsumesClaimOn P rz ->
  forall s, ZReach ws rz s0 s -> HopSI (zpi ws s) /\ Exclusive (hr (zpi ws s)).
Proof.
  intros HPf HPne Hws HA HB s HR.
  destruct (z_boundary_on ws rz P s0 HPf HPne Hws HA HB s HR) as (Ee & Ep & Lk).
  pose proof (z_ord ws rz s0 s HR) as (Hpd & Hds & Hsl).
  assert (Hne' : Forall (fun w : bytes => 0 < length w) ws)
    by (apply (Forall_impl _ HPne Hws)).
  assert (Lkf : length (z_ends s) <= xfull ws (z_sent s))
    by (apply xfull_ge; [rewrite <- Ep; lia|exact Lk]).
  pose proof (xfull_le ws (z_sent s)) as Lf.
  unfold zpi. rewrite Ee.
  replace (firstn (length (z_ends s)) (xc ws))
    with (firstn (length (z_ends s)) (firstn (xfull ws (z_sent s)) (xc ws)))
    by (rewrite firstn_firstn, Nat.min_l by lia; reflexivity).
  apply hop_firstn_boundary.
  - apply incr_firstn, xc_incr, Hne'.
  - rewrite length_firstn, xc_length. lia.
Qed.

Corollary zpi_boundary ws {St} (rz : zreader St) (P : bytes -> Prop) s0 :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> ClaimsComplete P rz -> ConsumesClaim rz ->
  forall s, ZReach ws rz s0 s -> HopSI (zpi ws s) /\ Exclusive (hr (zpi ws s)).
Proof.
  intros HPf HPne Hws HA HB.
  exact (zpi_boundary_on ws rz P s0 HPf HPne Hws HA (consumes_claim_on P rz HB)).
Qed.

Section ZChain.
Variable St : Type.

Record zexec := ZE {
  ze_n : nat;
  ze_ws : nat -> list bytes;
  ze_rz : nat -> zreader St;
  ze_s0 : nat -> St;
  ze_st : nat -> zst St }.

Definition ZCompliant (P : bytes -> Prop) (t : zexec) : Prop :=
  forall k, k <= ze_n t ->
    Forall P (ze_ws t k) /\ ClaimsComplete P (ze_rz t k) /\ ConsumesClaim (ze_rz t k) /\
    ZReach (ze_ws t k) (ze_rz t k) (ze_s0 t k) (ze_st t k).

(** HS-F32: the same domain with (B) required only on arrivals.  It is
    wider ([z_compliant_on]) and the safety theorem still holds on it. *)
Definition ZCompliantOn (P : bytes -> Prop) (t : zexec) : Prop :=
  forall k, k <= ze_n t ->
    Forall P (ze_ws t k) /\ ClaimsComplete P (ze_rz t k) /\ ConsumesClaimOn P (ze_rz t k) /\
    ZReach (ze_ws t k) (ze_rz t k) (ze_s0 t k) (ze_st t k).

Lemma z_compliant_on (P : bytes -> Prop) t : ZCompliant P t -> ZCompliantOn P t.
Proof.
  intros C k Lk. destruct (C k Lk) as (Hws & HA & HB & HR).
  split; [exact Hws|]. split; [exact HA|].
  split; [exact (consumes_claim_on P (ze_rz t k) HB)|exact HR].
Qed.

Definition zobs (t : zexec) : forall k, hop nat := fun k => zpi (ze_ws t k) (ze_st t k).

Theorem hs_conn_reduction_on (P : bytes -> Prop) :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  HSNo (ZCompliantOn P) ze_n zobs.
Proof.
  intros HPf HPne. apply hs_no_of_boundary. intros t C k Lk.
  destruct (C k Lk) as (Hws & HA & HB & HR).
  exact (zpi_boundary_on (ze_ws t k) (ze_rz t k) P (ze_s0 t k) HPf HPne Hws HA HB
           (ze_st t k) HR).
Qed.

Corollary hs_conn_reduction (P : bytes -> Prop) :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  HSNo (ZCompliant P) ze_n zobs.
Proof.
  intros HPf HPne t C. apply (hs_conn_reduction_on P HPf HPne t (z_compliant_on P t C)).
Qed.

Definition H1v7 : zexec -> Prop := ZCompliant SpecSends.
Definition H1v7On : zexec -> Prop := ZCompliantOn SpecSends.

Theorem hs_h1v7_on_no : HSNo H1v7On ze_n zobs.
Proof. apply hs_conn_reduction_on; [exact spec_sends_frames|exact spec_sends_nonempty]. Qed.

Corollary hs_h1v7_on_not_yes : ~ HSYes H1v7On ze_n zobs.
Proof. apply hs_no_iff. exact hs_h1v7_on_no. Qed.

Theorem hs_h1v7_no : HSNo H1v7 ze_n zobs.
Proof. apply hs_conn_reduction; [exact spec_sends_frames|exact spec_sends_nonempty]. Qed.

Corollary hs_h1v7_not_yes : ~ HSYes H1v7 ze_n zobs.
Proof. apply hs_no_iff. exact hs_h1v7_no. Qed.
End ZChain.

Arguments ZE {St}.
Arguments ze_n {St}.
Arguments ze_ws {St}.
Arguments ze_rz {St}.
Arguments ze_s0 {St}.
Arguments ze_st {St}.
Arguments ZCompliant {St}.
Arguments ZCompliantOn {St}.
Arguments z_compliant_on {St}.
Arguments zobs {St}.
Arguments H1v7 {St}.

(** ** HS68, the negative half: (A) without (B)

    This recipient attributes the right request and consumes one byte too
    many.  It satisfies (A) and reaches a state whose observation has no
    structural integrity, so (A) alone is not enough and (B) is carrying
    real weight - and (B)'s source is RFC 9112 9.3, not RFC 9110 6.1. *)
Definition zr_greedy : zreader unit :=
  ZR (fun _ _ _ => False)
     (fun _ u c n _ => c = msg_get /\ n = S (length msg_get) /\ exists y, u = msg_get ++ y).

Lemma zr_greedy_claims : ClaimsComplete SpecSends zr_greedy.
Proof.
  intros st u c n st' _ (Ec & _ & y & Ey). subst c.
  split; [exact msg_get_sends|exists y; exact Ey].
Qed.

Lemma zr_greedy_not_consumes : ~ ConsumesClaim zr_greedy.
Proof.
  intros HB.
  assert (Hco : rz_commit zr_greedy tt (xs ws1) msg_get (S (length msg_get)) tt).
  { cbn [rz_commit zr_greedy]. split; [reflexivity|].
    split; [reflexivity|]. exists msg_get. unfold ws1. cbn [xs flat_map]. rewrite app_nil_r. reflexivity. }
  pose proof (HB tt (xs ws1) msg_get (S (length msg_get)) tt Hco) as E. lia.
Qed.

Definition s_greedy : zst unit :=
  ZS (length (xs ws1)) (length (xs ws1)) (S (length msg_get)) [S (length msg_get)] true tt.

Lemma s_greedy_reach : ZReach ws1 zr_greedy tt s_greedy.
Proof.
  assert (LN : 10 <= length (xs ws1)) by (vm_compute; lia).
  assert (LG : S (length msg_get) <= length (xs ws1)) by (vm_compute; lia).
  assert (R1 : ZReach ws1 zr_greedy tt (ZS (length (xs ws1)) 0 0 [] true tt)).
  { eapply RNext; [apply RInit; reflexivity|].
    exact (ZS_write unit ws1 zr_greedy (ZS 0 0 0 [] true tt) (length (xs ws1))
             eq_refl ltac:(cbn [z_sent]; lia)). }
  assert (R2 : ZReach ws1 zr_greedy tt
                 (ZS (length (xs ws1)) (length (xs ws1)) 0 [] true tt)).
  { eapply RNext; [exact R1|].
    exact (ZS_deliver unit ws1 zr_greedy (ZS (length (xs ws1)) 0 0 [] true tt)
             (length (xs ws1)) eq_refl ltac:(cbn [z_deliv z_sent]; lia)). }
  assert (Ein : z_in ws1 (ZS (length (xs ws1)) (length (xs ws1)) 0 [] true tt) = xs ws1)
    by (unfold z_in; cbn [z_pos z_deliv]; rewrite firstn_all; reflexivity).
  eapply RNext; [exact R2|].
  assert (E : s_greedy = ZS (length (xs ws1)) (length (xs ws1))
                            (0 + S (length msg_get)) ([] ++ [0 + S (length msg_get)]) true tt)
    by reflexivity.
  rewrite E.
  apply (ZS_commit unit ws1 zr_greedy
           (ZS (length (xs ws1)) (length (xs ws1)) 0 [] true tt) msg_get (S (length msg_get)) tt).
  - reflexivity.
  - rewrite Ein. exact LG.
  - rewrite Ein. cbn [rz_commit zr_greedy]. split; [reflexivity|]. split; [reflexivity|].
    exists msg_get. unfold ws1. cbn [xs flat_map]. rewrite app_nil_r. reflexivity.
Qed.

Theorem claim_without_consume_violates :
  ClaimsComplete SpecSends zr_greedy /\ ~ ConsumesClaim zr_greedy /\
  ZReach ws1 zr_greedy tt s_greedy /\ ~ HopSI (zpi ws1 s_greedy).
Proof.
  split; [exact zr_greedy_claims|]. split; [exact zr_greedy_not_consumes|].
  split; [exact s_greedy_reach|].
  unfold zpi, s_greedy. cbn [z_sent z_ends].
  replace (firstn (xfull ws1 (length (xs ws1))) (xc ws1)) with (xc ws1)
    by (vm_compute; reflexivity).
  unfold HopSI. cbn [hw hr]. intros HSI.
  assert (Ne : forall j, j < length [S (length msg_get)] ->
                 ms [S (length msg_get)] j < nth j [S (length msg_get)] 0)
    by (intros j Lj; cbn [length] in Lj; destruct j as [|j]; [vm_compute; lia|lia]).
  apply (proj1 (h1_si_formula (xc ws1) [S (length msg_get)] [S (length msg_get)] Ne)) in HSI.
  destruct (HSI 0 ltac:(cbn [length]; lia)) as (i & Li & Ea & Lv).
  rewrite xc_length in Li. unfold ws1 in Li. cbn [length] in Li.
  destruct i as [|[|i]]; [revert Lv; vm_compute; lia
                         |revert Ea; vm_compute; discriminate|lia].
Qed.

(** ** HS69: H1-v7 is not empty

    The recipients of the formalisation are in the domain: read a request
    with [be_spec], attribute to it the bytes it consumed, and consume
    exactly those. *)
Definition zr_of_backend (be : backend) : zreader unit :=
  ZR (fun _ _ _ => False)
     (fun _ u c n _ => exists m t b rest, be u = Some (m, t, b, rest) /\
                         c = firstn (length u - length rest) u /\
                         n = length u - length rest).

Lemma zr_of_backend_consumes be : ConsumesClaim (zr_of_backend be).
Proof.
  intros st u c n st' (m & t & b & rest & He & Ec & En).
  subst c n. rewrite length_firstn, Nat.min_l by lia. reflexivity.
Qed.

Lemma zr_of_backend_claims (P : bytes -> Prop) be :
  (forall x, P x -> 0 < length x) -> BoundaryOn P be -> RestStable be ->
  ClaimsComplete P (zr_of_backend be).
Proof.
  intros HPne Hbd Hrs st u c n st' Har (m & t & b & rest & He & Ec & En).
  destruct (reader_commits_complete P be HPne Hbd Hrs st u m t b rest st' Har He)
    as (x & Hx & Eu).
  assert (Lx : length u - length rest = length x) by (rewrite Eu, length_app; lia).
  subst c. rewrite Lx, Eu, firstn_app, Nat.sub_diag, firstn_all. cbn [firstn].
  rewrite app_nil_r. split; [exact Hx|exists rest; reflexivity].
Qed.

Definition zs_full : zst unit :=
  ZS (length (xs ws0)) (length (xs ws0)) (length (xs ws0))
     [length msg_cl; length (xs ws0)] true tt.

Lemma xs_ws0 : xs ws0 = msg_cl ++ msg_ch.
Proof. unfold ws0. cbn [xs flat_map]. rewrite app_nil_r. reflexivity. Qed.

Lemma zs_full_reach : ZReach ws0 (zr_of_backend (be_spec lenient_req)) tt zs_full.
Proof.
  pose proof xs_ws0 as Exs.
  assert (LN : length (xs ws0) = length msg_cl + length msg_ch)
    by (rewrite Exs, length_app; reflexivity).
  destruct (be_spec_lenient_accepts msg_cl msg_ch msg_cl_sends) as (m1 & t1 & b1 & He1).
  destruct (be_spec_lenient_accepts msg_ch [] msg_ch_sends) as (m2 & t2 & b2 & He2).
  rewrite app_nil_r in He2.
  assert (R1 : ZReach ws0 (zr_of_backend (be_spec lenient_req)) tt
                 (ZS (length (xs ws0)) 0 0 [] true tt)).
  { eapply RNext; [apply RInit; reflexivity|].
    exact (ZS_write unit ws0 (zr_of_backend (be_spec lenient_req)) (ZS 0 0 0 [] true tt)
             (length (xs ws0)) eq_refl ltac:(cbn [z_sent]; lia)). }
  assert (R2 : ZReach ws0 (zr_of_backend (be_spec lenient_req)) tt
                 (ZS (length (xs ws0)) (length (xs ws0)) 0 [] true tt)).
  { eapply RNext; [exact R1|].
    exact (ZS_deliver unit ws0 (zr_of_backend (be_spec lenient_req))
             (ZS (length (xs ws0)) 0 0 [] true tt) (length (xs ws0)) eq_refl
             ltac:(cbn [z_deliv z_sent]; lia)). }
  assert (Ein2 : z_in ws0 (ZS (length (xs ws0)) (length (xs ws0)) 0 [] true tt)
                 = msg_cl ++ msg_ch)
    by (unfold z_in; cbn [z_pos z_deliv]; rewrite firstn_all; exact Exs).
  assert (R3 : ZReach ws0 (zr_of_backend (be_spec lenient_req)) tt
                 (ZS (length (xs ws0)) (length (xs ws0)) (length msg_cl)
                     [length msg_cl] true tt)).
  { eapply RNext; [exact R2|].
    assert (E : ZS (length (xs ws0)) (length (xs ws0)) (length msg_cl) [length msg_cl] true tt
                = ZS (length (xs ws0)) (length (xs ws0))
                     (0 + (length (msg_cl ++ msg_ch) - length msg_ch))
                     ([] ++ [0 + (length (msg_cl ++ msg_ch) - length msg_ch)]) true tt).
    { rewrite length_app. replace (length msg_cl + length msg_ch - length msg_ch)
        with (length msg_cl) by lia. reflexivity. }
    rewrite E.
    apply (ZS_commit unit ws0 (zr_of_backend (be_spec lenient_req))
             (ZS (length (xs ws0)) (length (xs ws0)) 0 [] true tt)
             (firstn (length (msg_cl ++ msg_ch) - length msg_ch) (msg_cl ++ msg_ch))
             (length (msg_cl ++ msg_ch) - length msg_ch) tt).
    - reflexivity.
    - rewrite Ein2, length_app. lia.
    - rewrite Ein2. cbn [rz_commit zr_of_backend].
      exists m1, t1, b1, msg_ch. split; [exact He1|split; reflexivity]. }
  assert (Ein3 : z_in ws0 (ZS (length (xs ws0)) (length (xs ws0)) (length msg_cl)
                             [length msg_cl] true tt) = msg_ch).
  { unfold z_in. cbn [z_pos z_deliv]. rewrite firstn_all, Exs, skipn_app, skipn_all,
      Nat.sub_diag. reflexivity. }
  eapply RNext; [exact R3|].
  assert (E : zs_full = ZS (length (xs ws0)) (length (xs ws0))
                           (length msg_cl + (length msg_ch - length (@nil byte)))
                           ([length msg_cl] ++ [length msg_cl + (length msg_ch - length (@nil byte))])
                           true tt).
  { unfold zs_full. cbn [length app]. rewrite LN. reflexivity. }
  rewrite E.
  apply (ZS_commit unit ws0 (zr_of_backend (be_spec lenient_req))
           (ZS (length (xs ws0)) (length (xs ws0)) (length msg_cl) [length msg_cl] true tt)
           (firstn (length msg_ch - length (@nil byte)) msg_ch)
           (length msg_ch - length (@nil byte)) tt).
  - reflexivity.
  - rewrite Ein3. cbn [length]. lia.
  - rewrite Ein3. cbn [rz_commit zr_of_backend].
    exists m2, t2, b2, []. split; [exact He2|split; reflexivity].
Qed.

Definition t_v7 : zexec unit :=
  ZE 1 (fun _ => ws0) (fun _ => zr_of_backend (be_spec lenient_req))
     (fun _ => tt) (fun _ => zs_full).

Theorem hs_h1v7_nonvacuous :
  H1v7 t_v7 /\ (forall k, k <= ze_n t_v7 -> length (hr (zobs t_v7 k)) = 2) /\
  ~ ChainSmuggling (zobs t_v7) (ze_n t_v7).
Proof.
  assert (Hbd : BoundaryOn SpecSends (be_spec lenient_req))
    by exact (proj1 (be_spec_xreader lenient_req eq_refl)).
  assert (C : H1v7 t_v7).
  { intros k _. cbn [ze_ws ze_rz ze_s0 ze_st t_v7].
    split; [exact ws0_sends|].
    split; [exact (zr_of_backend_claims SpecSends (be_spec lenient_req)
                     spec_sends_nonempty Hbd (be_spec_rest_stable lenient_req))|].
    split; [exact (zr_of_backend_consumes (be_spec lenient_req))|exact zs_full_reach]. }
  split; [exact C|]. split.
  - intros k _. unfold zobs. cbn [ze_ws ze_st t_v7]. rewrite zpi_reads. reflexivity.
  - exact (hs_h1v7_no unit t_v7 C).
Qed.

(** ** HS65: the consumed bytes are exactly the complete requests already read

    [z_boundary] says that the consumption offsets are a prefix of the
    message ends.  Spelled out on the byte stream: what the recipient has
    consumed is the concatenation of the first [k] complete requests, and
    what is left is the concatenation of the remaining ones.  No partial
    request is ever left behind, and none is ever skipped. *)
Lemma xs_take_firstn ws k : firstn (xlen k ws) (xs ws) = xs (firstn k ws).
Proof.
  assert (E : xs ws = xs (firstn k ws) ++ xs (skipn k ws))
    by (rewrite <- xs_app, firstn_skipn; reflexivity).
  unfold xlen. rewrite E at 1. rewrite firstn_app, Nat.sub_diag, firstn_all.
  cbn [firstn]. apply app_nil_r.
Qed.

Corollary z_consumed_exact ws {St} (rz : zreader St) (P : bytes -> Prop) s0 :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> ClaimsComplete P rz -> ConsumesClaimOn P rz ->
  forall s, ZReach ws rz s0 s ->
    firstn (z_pos s) (xs ws) = xs (firstn (length (z_ends s)) ws) /\
    skipn (z_pos s) (xs ws) = xs (skipn (length (z_ends s)) ws).
Proof.
  intros HPf HPne Hws HA HB s HR.
  destruct (z_boundary_on ws rz P s0 HPf HPne Hws HA HB s HR) as (_ & Ep & _).
  rewrite Ep. split; [apply xs_take_firstn|apply xs_skip_firstn].
Qed.
