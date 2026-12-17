(** * HTTP/3 over a concrete QPACK connection (fifth external review, 5.1 and 5.2)

    [H3Msg.h3_outcome_q] reads a request stream through an abstract
    three-way decoder [bytes -> qdec], and its stability theorem
    [H3Msg.h3_q_final_stable] assumes [H3Msg.dec_later]: every answer of
    the earlier decoder other than "blocked" is kept by the later one.
    [Qpack] has the concrete pieces -- the dynamic table, the section
    verdict [qsection_verdict], the connection-wide scheduler
    [qsch_step] -- but nothing connected them to that assumption.  The
    fifth external review (5.1) asked for the connection: a machine proof
    of [dec_later] from concrete QPACK transitions, with the two readings
    of "the decoder later on" kept apart:

    - re-decoding the same bytes against the later dynamic table, and
    - the result decoded once, when the section was delivered, and kept.

    This file settles both.

    Part 1, re-decoding.  [qdec_sec] decodes a section against a table.
    Tables only move forward ([tbl_later]: inserts, capacity changes,
    acknowledgements), and an entry keeps its content at its absolute
    index for as long as it is in the table.  So a section that was not
    blocked decodes later to the same result *or to QdErr*
    ([qdec_sec_later_or_err]), to the same result exactly when none of
    its references has been evicted ([qdec_sec_later],
    [qdec_sec_changes_only_by_eviction]), and the change does happen on
    a reachable table ([redecode_breaks_dec_later]).  [dec_later] is
    therefore *false* for a decoder that re-decodes: it needs the
    context condition that no referenced entry is evicted.

    Part 2, decode once.  [qconn] is a decoder connection: the table, the
    scheduler [qsched] of [Qpack], the sections as they arrived, and the
    results of the sections delivered so far.  Its events are encoder
    stream instructions (insert, set capacity), the decoder's own
    acknowledgements and field sections arriving on request streams.  A
    section is decoded exactly when [qsch_step] delivers it, against the
    table at that moment, and the result is stored.  Then:

    - the scheduler of the connection runs [qsch_run] on the projected
      events ([qc_run_sched]), so every [Qpack] scheduling theorem
      (order, conservation, blocked-stream limit, counts) holds of it;
    - each stored result is the concrete decoding of the section's bytes
      at its delivery, never "blocked", and re-decoding it now gives the
      same or QdErr ([qc_stored_vs_redecode]);
    - the H3 view of the connection, [dq_conn], satisfies [dec_later]
      between any two states of a run ([qc_dec_later]) -- the assumption
      of [h3_q_final_stable] is now a theorem -- so the HTTP/3 outcome
      of a request stream, once decided, never changes as the connection
      goes on ([h3_qpack_final_stable]).

    Part 3, progress (review 5.2).  The scheduler keeps a stream waiting
    only behind a section whose Required Insert Count is not reached
    ([qs_head_blocked], an invariant of every reachable state).  So:

    - if every waiting section of stream k has its Required Insert Count
      reached, stream k has nothing waiting ([qsch_stream_clear]);
    - after further events that bring no new section of stream k and
      raise the Insert Count to every Required Insert Count stream k was
      waiting for, stream k has nothing waiting ([qsch_run_clear]); such
      events exist -- inserts alone, which the scheduler always accepts
      ([qsch_inserts_clear]);
    - at the HTTP/3 level: an ended request stream whose field sections
      arrived on the connection is decided -- neither OWait nor OBlocked
      -- once those inserts have happened ([h3_qpack_decides]).

    Scope: the encoded Required Insert Count is decoded once, on arrival
    (§4.5.1.1 makes it relative to the Insert Count at that moment), so a
    section here carries the decoded value.  Section acknowledgements
    are sent on delivery (§4.4.1); Insert Count Increments are an event
    of their own.  The table is the decoder's; the encoder side is
    [H3Send].  This file proves properties of the model; it reproduces
    no implementation. *)

From Stdlib Require Import List Bool Arith Lia Permutation.
From FvHttp Require Import Bytes Spec H2Msg Hpack Qpack H3Wire H3Msg.
Import ListNotations.

(** ** Part 1: the dynamic table moves forward *)

(** The entry at absolute index [a], if it is still in the table. *)
Definition dq_get (t : dqtable) (a : nat) : option field :=
  if Nat.ltb a (dq_inserted t) then nth_error (dq_entries t) (dq_inserted t - 1 - a) else None.

(** §3.2.3: setting the capacity evicts what no longer fits. *)
Definition do_set_capacity (t : dqtable) (v : nat) : dqtable :=
  mkDQTable (dq_max_capacity t) v (fit v (dq_entries t)) (dq_inserted t) (dq_acked t).

(** The decoder's Known Received Count after it acknowledged up to [n]
    (Section Acknowledgment, Insert Count Increment; §4.4). *)
Definition do_acked (t : dqtable) (n : nat) : dqtable :=
  mkDQTable (dq_max_capacity t) (dq_capacity t) (dq_entries t) (dq_inserted t)
            (Nat.max (dq_acked t) n).

(** [t'] is [t] later on: no fewer inserts, no fewer evictions, and every
    entry of [t] still in [t'] is the same entry. *)
Definition tbl_later (t t' : dqtable) : Prop :=
  dq_inserted t <= dq_inserted t'
  /\ dq_dropped t <= dq_dropped t'
  /\ forall a, dq_dropped t' <= a -> a < dq_inserted t -> dq_get t' a = dq_get t a.

Lemma tbl_later_refl t : tbl_later t t.
Proof. split; [lia|]. split; [lia|]. reflexivity. Qed.

Lemma tbl_later_trans t1 t2 t3 : tbl_later t1 t2 -> tbl_later t2 t3 -> tbl_later t1 t3.
Proof.
  intros (I1 & D1 & G1) (I2 & D2 & G2). split; [lia|]. split; [lia|].
  intros a D A. rewrite (G2 a D ltac:(lia)). apply G1; lia.
Qed.

Lemma fit_prefix m l : exists u, l = fit m l ++ u.
Proof.
  revert m. induction l as [|f l IH]; intros m; [exists []; reflexivity|].
  cbn [fit]. destruct (Nat.leb (entry_size f) m).
  - destruct (IH (m - entry_size f)) as [u E]. exists u. cbn. rewrite <- E. reflexivity.
  - exists (f :: l). reflexivity.
Qed.

Lemma fit_length m l : length (fit m l) <= length l.
Proof. destruct (fit_prefix m l) as [u E]. rewrite E at 2. rewrite length_app. lia. Qed.

Lemma nth_fit m l i : i < length (fit m l) -> nth_error (fit m l) i = nth_error l i.
Proof.
  intros H. destruct (fit_prefix m l) as [u E].
  transitivity (nth_error (fit m l ++ u) i); [symmetry; apply nth_error_app1; exact H|].
  rewrite <- E. reflexivity.
Qed.

Theorem do_insert_later t f : tbl_later t (do_insert t f).
Proof.
  unfold tbl_later, dq_dropped, dq_get, do_insert. cbn [dq_inserted dq_entries].
  pose proof (fit_length (dq_capacity t) (f :: dq_entries t)) as L. cbn [length] in L.
  set (ins := dq_inserted t) in *. set (E := dq_entries t) in *.
  split; [lia|]. split; [lia|].
  intros a D A.
  rewrite (proj2 (Nat.ltb_lt a (S ins)) ltac:(lia)), (proj2 (Nat.ltb_lt a ins) A).
  replace (S ins - 1 - a) with (S (ins - 1 - a)) by lia.
  rewrite nth_fit by lia. reflexivity.
Qed.

Theorem do_set_capacity_later t v : tbl_later t (do_set_capacity t v).
Proof.
  unfold tbl_later, dq_dropped, dq_get, do_set_capacity. cbn [dq_inserted dq_entries].
  pose proof (fit_length v (dq_entries t)) as L.
  split; [lia|]. split; [lia|].
  intros a D A. rewrite (proj2 (Nat.ltb_lt a _) A). apply nth_fit. lia.
Qed.

Theorem do_acked_later t n : tbl_later t (do_acked t n).
Proof. unfold tbl_later, do_acked, dq_dropped, dq_get. cbn. split; [lia|]. split; [lia|]. reflexivity. Qed.

(** ** Field sections with their values

    [Qpack.qline] keeps what the verdicts read; a decoder also needs the
    literal values.  [qfline] is a field line as it is on the wire
    (§4.5.2 - §4.5.6), [to_qline] forgets the values. *)
Inductive qfline :=
| FStatic (i : nat) (v : option bytes)               (** indexed ([None]) or name reference *)
| FDynamic (post : bool) (i : nat) (v : option bytes)
| FLiteral (n v : bytes).

Record qsec := mkQSec { sc_ric : nat; sc_base : nat; sc_lines : list qfline }.

Definition to_qline (l : qfline) : qline :=
  match l with
  | FStatic i _ => LStatic i
  | FDynamic post i _ => LDynamic post i
  | FLiteral _ _ => LLiteral
  end.

Definition with_value (f : field) (v : option bytes) : field :=
  match v with None => f | Some w => (fst f, w) end.

(** [sget] is the static table (RFC 9204 Appendix A), a parameter as in
    [Qpack]. *)
Definition dec_line (sget : nat -> option field) (t : dqtable) (base : nat) (l : qfline)
  : option field :=
  match l with
  | FStatic i v => option_map (fun f => with_value f v) (sget i)
  | FDynamic post i v =>
      match field_ref_abs post base i with
      | Some a => option_map (fun f => with_value f v) (dq_get t a)
      | None => None
      end
  | FLiteral n v => Some (n, v)
  end.

Fixpoint dec_lines (sget : nat -> option field) (t : dqtable) (base : nat) (ls : list qfline)
  : option (list field) :=
  match ls with
  | [] => Some []
  | l :: ls' =>
      match dec_line sget t base l, dec_lines sget t base ls' with
      | Some f, Some fs => Some (f :: fs)
      | _, _ => None
      end
  end.

(** The concrete three-way decoder of one field section against a table:
    [Qpack.qsection_verdict] decides blocked / error / ok, and an ok
    section is decoded line by line. *)
Definition qdec_sec (qpf : qprofile) (sget : nat -> option field) (t : dqtable) (s : qsec) : qdec :=
  match qsection_verdict qpf t (sc_ric s) (sc_base s) (map to_qline (sc_lines s)) with
  | SecBlocked => QdBlocked
  | SecErr _ => QdErr
  | SecOk =>
      match dec_lines sget t (sc_base s) (sc_lines s) with
      | Some fs => QdOk fs
      | None => QdErr
      end
  end.

Theorem qdec_sec_blocked_iff qpf sget t s :
  qdec_sec qpf sget t s = QdBlocked <-> dq_inserted t < sc_ric s.
Proof.
  rewrite <- (qsection_blocked_iff qpf t (sc_ric s) (sc_base s) (map to_qline (sc_lines s))).
  unfold qdec_sec.
  destruct (qsection_verdict qpf t (sc_ric s) (sc_base s) (map to_qline (sc_lines s))).
  - split; [destruct (dec_lines sget t (sc_base s) (sc_lines s)); discriminate|discriminate].
  - split; reflexivity.
  - split; discriminate.
Qed.

(** Every dynamic reference of the section is at or above [d]. *)
Definition refs_above (d base : nat) (ls : list qfline) : Prop :=
  forall post i v a, In (FDynamic post i v) ls -> field_ref_abs post base i = Some a -> d <= a.

Definition refs_above_b (d base : nat) (ls : list qfline) : bool :=
  forallb (fun l => match l with
                    | FDynamic post i _ =>
                        match field_ref_abs post base i with Some a => Nat.leb d a | None => true end
                    | _ => true
                    end) ls.

Lemma refs_above_b_true d base ls : refs_above_b d base ls = true -> refs_above d base ls.
Proof.
  unfold refs_above_b. intros H post i v a I F.
  apply forallb_forall with (x := FDynamic post i v) in H; [|exact I].
  rewrite F in H. apply Nat.leb_le, H.
Qed.

Lemma refs_above_b_false d base ls :
  refs_above_b d base ls = false ->
  exists post i v a, In (FDynamic post i v) ls /\ field_ref_abs post base i = Some a /\ a < d.
Proof.
  induction ls as [|l ls IH]; [discriminate|]. cbn [refs_above_b forallb].
  fold (refs_above_b d base ls). intros H. apply andb_false_iff in H as [H|H].
  - destruct l as [i v|post i v|n v]; try discriminate.
    destruct (field_ref_abs post base i) as [a|] eqn:F; [|discriminate].
    exists post, i, v, a. split; [left; reflexivity|]. split; [exact F|]. apply Nat.leb_gt, H.
  - destruct (IH H) as (post & i & v & a & I & F & L).
    exists post, i, v, a. split; [right; exact I|]. split; [exact F|exact L].
Qed.

Lemma lines_verdict_later t t' ric base ls :
  dq_dropped t <= dq_dropped t' -> refs_above (dq_dropped t') base ls ->
  lines_verdict t' ric base (map to_qline ls) = lines_verdict t ric base (map to_qline ls).
Proof.
  intros D. induction ls as [|l ls IH]; intros R; [reflexivity|].
  assert (R' : refs_above (dq_dropped t') base ls)
    by (intros post i v a I F; exact (R post i v a (or_intror I) F)).
  destruct l as [i v|post i v|n v]; cbn [map to_qline lines_verdict].
  - destruct (static_ref_verdict false i); [reflexivity|exact (IH R')].
  - unfold field_ref_verdict. destruct (field_ref_abs post base i) as [a|] eqn:F; [|reflexivity].
    pose proof (R post i v a (or_introl eq_refl) F) as Ra.
    unfold dynamic_ref_verdict, dynamic_ref_ok.
    rewrite (proj2 (Nat.leb_le (dq_dropped t') a) Ra),
            (proj2 (Nat.leb_le (dq_dropped t) a) ltac:(lia)).
    cbn [andb]. destruct (Nat.ltb a ric); [exact (IH R')|reflexivity].
  - exact (IH R').
Qed.

(** A section whose lines all pass references only entries at or above
    [dq_dropped t] and below its Required Insert Count. *)
Lemma lines_verdict_refs t ric base ls :
  lines_verdict t ric base (map to_qline ls) = None ->
  refs_above (dq_dropped t) base ls
  /\ forall post i v a, In (FDynamic post i v) ls -> field_ref_abs post base i = Some a -> a < ric.
Proof.
  intros V.
  assert (K : forall post i v a, In (FDynamic post i v) ls -> field_ref_abs post base i = Some a ->
                dq_dropped t <= a /\ a < ric).
  { intros post i v a I F.
    pose proof (lines_verdict_dynamic t ric base (map to_qline ls) post i V
                  (in_map to_qline _ _ I)) as G.
    unfold field_ref_verdict in G. rewrite F in G. unfold dynamic_ref_verdict in G.
    destruct (dynamic_ref_ok (dq_dropped t) ric a) eqn:Ok; [|discriminate].
    apply andb_prop in Ok as [O1 O2]. apply Nat.leb_le in O1. apply Nat.ltb_lt in O2. lia. }
  split; intros post i v a I F; destruct (K post i v a I F); assumption.
Qed.

Lemma dec_lines_later sget t t' ric base ls :
  tbl_later t t' -> ric <= dq_inserted t ->
  (forall post i v a, In (FDynamic post i v) ls -> field_ref_abs post base i = Some a -> a < ric) ->
  refs_above (dq_dropped t') base ls ->
  dec_lines sget t' base ls = dec_lines sget t base ls.
Proof.
  intros (Li & Ld & Lg) Ri. induction ls as [|l ls IH]; intros Bel R; [reflexivity|].
  cbn [dec_lines].
  rewrite IH by (intros post i v a I F; first [exact (Bel post i v a (or_intror I) F)
                                              |exact (R post i v a (or_intror I) F)]).
  destruct l as [i v|post i v|n v]; cbn [dec_line]; [reflexivity| |reflexivity].
  destruct (field_ref_abs post base i) as [a|] eqn:F; [|reflexivity].
  pose proof (Bel post i v a (or_introl eq_refl) F) as B.
  pose proof (R post i v a (or_introl eq_refl) F) as Ra.
  rewrite (Lg a Ra ltac:(lia)). reflexivity.
Qed.

(** Re-decoding a section that was not blocked, against a later table
    that still holds every entry it references, gives the same result. *)
Theorem qdec_sec_later qpf sget t t' s :
  tbl_later t t' -> qdec_sec qpf sget t s <> QdBlocked ->
  refs_above (dq_dropped t') (sc_base s) (sc_lines s) ->
  qdec_sec qpf sget t' s = qdec_sec qpf sget t s.
Proof.
  intros L N R.
  assert (I : sc_ric s <= dq_inserted t)
    by (destruct (Nat.le_gt_cases (sc_ric s) (dq_inserted t)) as [H|H];
        [exact H|exfalso; apply N; apply qdec_sec_blocked_iff; exact H]).
  pose proof L as (Li & Ld & Lg).
  unfold qdec_sec, qsection_verdict.
  rewrite (proj2 (Nat.ltb_ge (dq_inserted t') (sc_ric s)) ltac:(lia)),
          (proj2 (Nat.ltb_ge (dq_inserted t) (sc_ric s)) I).
  rewrite (lines_verdict_later t t' _ _ _ Ld R).
  destruct (lines_verdict t (sc_ric s) (sc_base s) (map to_qline (sc_lines s))) eqn:V;
    [reflexivity|].
  destruct (qsection_refs (sc_base s) (map to_qline (sc_lines s))); [|reflexivity].
  rewrite (ric_verdict_unblocks qpf (dq_inserted t') (dq_inserted t) _ (sc_ric s) ltac:(lia) I).
  destruct (ric_verdict qpf (dq_inserted t) _ (sc_ric s)); try reflexivity.
  rewrite (dec_lines_later sget t t' (sc_ric s)); [reflexivity|exact L|exact I| |exact R].
  exact (proj2 (lines_verdict_refs _ _ _ _ V)).
Qed.

(** Without that condition: the same result, or QdErr -- never a
    different list of fields, and never blocked again. *)
Theorem qdec_sec_later_or_err qpf sget t t' s :
  tbl_later t t' -> qdec_sec qpf sget t s <> QdBlocked ->
  qdec_sec qpf sget t' s = qdec_sec qpf sget t s \/ qdec_sec qpf sget t' s = QdErr.
Proof.
  intros L N.
  assert (I : sc_ric s <= dq_inserted t)
    by (destruct (Nat.le_gt_cases (sc_ric s) (dq_inserted t)) as [H|H];
        [exact H|exfalso; apply N; apply qdec_sec_blocked_iff; exact H]).
  destruct (lines_verdict t' (sc_ric s) (sc_base s) (map to_qline (sc_lines s))) as [e|] eqn:V.
  - right. unfold qdec_sec, qsection_verdict.
    destruct L as (Li & _ & _).
    rewrite (proj2 (Nat.ltb_ge (dq_inserted t') (sc_ric s)) ltac:(lia)), V. reflexivity.
  - left. apply qdec_sec_later; [exact L|exact N|].
    exact (proj1 (lines_verdict_refs _ _ _ _ V)).
Qed.

(** And when the result does change, it is because an entry the section
    references has been evicted. *)
Theorem qdec_sec_changes_only_by_eviction qpf sget t t' s :
  tbl_later t t' -> qdec_sec qpf sget t s <> QdBlocked ->
  qdec_sec qpf sget t' s <> qdec_sec qpf sget t s ->
  qdec_sec qpf sget t' s = QdErr
  /\ exists post i v a, In (FDynamic post i v) (sc_lines s)
       /\ field_ref_abs post (sc_base s) i = Some a /\ a < dq_dropped t'.
Proof.
  intros L N C. split.
  - destruct (qdec_sec_later_or_err qpf sget t t' s L N) as [E|E]; [contradiction|exact E].
  - destruct (refs_above_b (dq_dropped t') (sc_base s) (sc_lines s)) eqn:B.
    + exfalso. apply C. apply qdec_sec_later; [exact L|exact N|]. apply refs_above_b_true, B.
    + apply refs_above_b_false, B.
Qed.

(** The change happens.  One entry of 34 bytes in a table of capacity
    40, acknowledged; a second insert evicts it (§2.1.1 allows that:
    it is acknowledged).  A section referencing it decodes before the
    insert and is QPACK_DECOMPRESSION_FAILED after.  So a decoder that
    re-decodes does not satisfy [dec_later]. *)
Definition ex_t0 : dqtable := mkDQTable 100 40 [([x61], [x62])] 1 1.
Definition ex_f : field := ([x63], [x64]).
Definition ex_sec : qsec := mkQSec 1 1 [FDynamic false 0 None].

Example ex_insert_allowed : insert_verdict ex_t0 ex_f = None.
Proof. vm_compute. reflexivity. Qed.

Theorem redecode_breaks_dec_later :
  tbl_later ex_t0 (do_insert ex_t0 ex_f)
  /\ qdec_sec q_impatient (fun _ => None) ex_t0 ex_sec = QdOk [([x61], [x62])]
  /\ qdec_sec q_impatient (fun _ => None) (do_insert ex_t0 ex_f) ex_sec = QdErr
  /\ ~ dec_later (fun _ _ => qdec_sec q_impatient (fun _ => None) ex_t0 ex_sec)
                 (fun _ _ => qdec_sec q_impatient (fun _ => None) (do_insert ex_t0 ex_f) ex_sec).
Proof.
  split; [apply do_insert_later|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  intros D. specialize (D 0 [] ltac:(vm_compute; discriminate)). vm_compute in D. discriminate.
Qed.

(** ** Part 2: a decoder connection that decodes each section once *)

Definition qpend_eqb (a b : qpend) : bool :=
  Nat.eqb (qp_sid a) (qp_sid b) && Nat.eqb (qp_ric a) (qp_ric b) && Nat.eqb (qp_tag a) (qp_tag b).

Lemma qpend_eqb_eq a b : qpend_eqb a b = true -> a = b.
Proof.
  destruct a as [s1 r1 g1], b as [s2 r2 g2]. unfold qpend_eqb. cbn.
  intros H. apply andb_prop in H as [H G]. apply andb_prop in H as [S R].
  apply Nat.eqb_eq in S, R, G. subst. reflexivity.
Qed.

Lemma qpend_eqb_refl a : qpend_eqb a a = true.
Proof. unfold qpend_eqb. rewrite !Nat.eqb_refl. reflexivity. Qed.

(** The content recorded for a section on arrival. *)
Definition find_sec (secs : list (qpend * qsec)) (k : qpend) : option qsec :=
  option_map snd (find (fun e => qpend_eqb (fst e) k) secs).

Lemma find_app {A} (f : A -> bool) l1 l2 :
  find f (l1 ++ l2) = match find f l1 with Some x => Some x | None => find f l2 end.
Proof. induction l1 as [|x l1 IH]; [reflexivity|]. cbn. destruct (f x); [reflexivity|exact IH]. Qed.

Lemma find_sec_in secs k s : find_sec secs k = Some s -> In (k, s) secs.
Proof.
  unfold find_sec. destruct (find (fun e => qpend_eqb (fst e) k) secs) as [[k' s']|] eqn:F;
    [|discriminate].
  intros E. injection E as <-. apply find_some in F as [I B]. cbn in B.
  apply qpend_eqb_eq in B. subst. exact I.
Qed.

Lemma find_sec_app secs secs' k :
  find_sec secs k <> None -> find_sec (secs ++ secs') k <> None.
Proof.
  unfold find_sec. rewrite find_app.
  destruct (find (fun e => qpend_eqb (fst e) k) secs); [discriminate|tauto].
Qed.

Lemma find_sec_last secs k s : find_sec (secs ++ [(k, s)]) k <> None.
Proof.
  unfold find_sec. rewrite find_app.
  destruct (find (fun e => qpend_eqb (fst e) k) secs); [discriminate|].
  cbn. rewrite qpend_eqb_refl. discriminate.
Qed.

(** Results by tag. *)
Definition res_of (res : list (nat * qdec)) (tag : nat) : option qdec :=
  option_map snd (find (fun e => Nat.eqb (fst e) tag) res).

Lemma res_of_app_some res x tag r : res_of res tag = Some r -> res_of (res ++ x) tag = Some r.
Proof.
  unfold res_of. rewrite find_app.
  destruct (find (fun e => Nat.eqb (fst e) tag) res); [tauto|discriminate].
Qed.

Lemma res_of_in res tag r : res_of res tag = Some r -> In (tag, r) res.
Proof.
  unfold res_of. destruct (find (fun e => Nat.eqb (fst e) tag) res) as [[g r']|] eqn:F;
    [|discriminate].
  intros E. injection E as <-. apply find_some in F as [I B]. cbn in B.
  apply Nat.eqb_eq in B. subst. exact I.
Qed.

Lemma res_of_present res tag : In tag (map fst res) -> exists r, res_of res tag = Some r.
Proof.
  unfold res_of. intros I.
  destruct (find (fun e => Nat.eqb (fst e) tag) res) as [e|] eqn:F; [exists (snd e); reflexivity|].
  exfalso. apply in_map_iff in I as [e [E I]].
  pose proof (find_none _ _ F e I) as B. cbn in B. rewrite E, Nat.eqb_refl in B. discriminate.
Qed.

Record qconn := mkQConn {
  qc_tbl : dqtable;
  qc_sch : qsched;
  qc_secs : list (qpend * qsec);     (** every section, as it arrived *)
  qc_res : list (nat * qdec);        (** tag -> result, decoded once on delivery *)
}.

Definition qc0 (t : dqtable) : qconn := mkQConn t (qsc0 (dq_inserted t)) [] [].

Inductive qcev :=
| CSection (sid tag : nat) (s : qsec)   (** a field section on request stream [sid] *)
| CInsert (f : field)                    (** an insertion on the encoder stream (§4.3.2-§4.3.4) *)
| CCapacity (v : nat)                    (** Set Dynamic Table Capacity (§4.3.1) *)
| CAcked (n : nat).                      (** the decoder sent an Insert Count Increment (§4.4.3) *)

Definition qpend_of (sid tag : nat) (s : qsec) : qpend := mkQPend sid (sc_ric s) tag.

(** The scheduler's view of the events. *)
Definition qevs_of (evs : list qcev) : list qev :=
  flat_map (fun e => match e with
                     | CSection sid tag s => [QSection (qpend_of sid tag s)]
                     | CInsert _ => [QInsert]
                     | _ => []
                     end) evs.

Definition decode_now (qpf : qprofile) (sget : nat -> option field) (t : dqtable)
  (secs : list (qpend * qsec)) (k : qpend) : nat * qdec :=
  (qp_tag k, match find_sec secs k with Some s => qdec_sec qpf sget t s | None => QdErr end).

(** Section Acknowledgments for the sections just decoded (§4.4.1). *)
Definition ack_fresh (t : dqtable) (fresh : list qpend) : dqtable :=
  do_acked t (list_max (map qp_ric fresh)).

Definition fresh_of (st st' : qsched) : list qpend := skipn (length (qs_done st)) (qs_done st').

(** A tag names one section of the connection: a section that comes
    with a tag already in use is refused (the decoder names sections
    freshly; see [qc_tags_unique]). *)
Definition tag_used (c : qconn) (tag : nat) : bool :=
  existsb (fun e => Nat.eqb (qp_tag (fst e)) tag) (qc_secs c).

Definition qc_step (qpf : qprofile) (sget : nat -> option field) (promised : nat)
  (c : qconn) (ev : qcev) : option qconn :=
  match ev with
  | CSection sid tag s =>
      if tag_used c tag then None else
      let k := qpend_of sid tag s in
      let secs' := qc_secs c ++ [(k, s)] in
      match qsch_step promised (qc_sch c) (QSection k) with
      | None => None                              (** QPACK_DECOMPRESSION_FAILED *)
      | Some st' =>
          let fresh := fresh_of (qc_sch c) st' in
          Some (mkQConn (ack_fresh (qc_tbl c) fresh) st' secs'
                  (qc_res c ++ map (decode_now qpf sget (qc_tbl c) secs') fresh))
      end
  | CInsert f =>
      match insert_verdict (qc_tbl c) f with
      | Some _ => None                            (** QPACK_ENCODER_STREAM_ERROR *)
      | None =>
          let t1 := do_insert (qc_tbl c) f in
          match qsch_step promised (qc_sch c) QInsert with
          | None => None
          | Some st' =>
              let fresh := fresh_of (qc_sch c) st' in
              Some (mkQConn (ack_fresh t1 fresh) st' (qc_secs c)
                      (qc_res c ++ map (decode_now qpf sget t1 (qc_secs c)) fresh))
          end
      end
  | CCapacity v =>
      match set_capacity_verdict (qc_tbl c) v with
      | Some _ => None                            (** QPACK_ENCODER_STREAM_ERROR *)
      | None => Some (mkQConn (do_set_capacity (qc_tbl c) v) (qc_sch c) (qc_secs c) (qc_res c))
      end
  | CAcked n => Some (mkQConn (do_acked (qc_tbl c) n) (qc_sch c) (qc_secs c) (qc_res c))
  end.

Fixpoint qc_run qpf sget promised (c : qconn) (evs : list qcev) : option qconn :=
  match evs with
  | [] => Some c
  | ev :: evs' =>
      match qc_step qpf sget promised c ev with
      | Some c' => qc_run qpf sget promised c' evs'
      | None => None
      end
  end.

(** What HTTP/3 sees.  A field section is named by where it is, not by
    its bytes: the [ord]-th field section that arrived on request stream
    [sid] ([CompSpec.IdSec]).  Its tag is read off the connection's own
    record of arrivals ([sec_tags]); a section not decoded yet, or not
    arrived, is blocked.  The bytes [y] the request stream carries play
    no part in choosing the decoding: two sections with the same bytes,
    on two streams or at two places of one stream, are two sections
    ([bytes_binding_conflates]). *)
Definition sec_tags (c : qconn) (sid : nat) : list nat :=
  map qp_tag (of_stream sid (map fst (qc_secs c))).

Definition dq_conn (sid : nat) (c : qconn) (ord : nat) (y : bytes) : qdec :=
  match nth_error (sec_tags c sid) ord with
  | Some tag => match res_of (qc_res c) tag with Some r => r | None => QdBlocked end
  | None => QdBlocked
  end.

(** *** The scheduler of the connection is [Qpack]'s *)

Lemma skipn_length_app {A} (l x : list A) : skipn (length l) (l ++ x) = x.
Proof. induction l as [|a l IH]; [reflexivity|exact IH]. Qed.

Lemma qsch_step_parts promised st ev st' :
  qsch_step promised st ev = Some st' ->
  exists fresh, qs_done st' = qs_done st ++ fresh
    /\ (forall x, In x fresh \/ In x (qs_pend st') -> In x (qs_pend st) \/ ev = QSection x)
    /\ (forall x, In x fresh -> qp_ric x <= qs_ins st')
    /\ qs_ins st' = match ev with QInsert => S (qs_ins st) | QSection _ => qs_ins st end.
Proof.
  destruct ev as [s|]; cbn [qsch_step].
  - destruct (decodable_now st s) eqn:D.
    + intros E. injection E as <-. exists [s]. cbn [qs_done qs_pend qs_ins].
      split; [reflexivity|]. split; [|split; [|reflexivity]].
      * intros x [[<-|[]]|I]; [right; reflexivity|left; exact I].
      * intros x [<-|[]]. unfold decodable_now in D. apply andb_prop in D as [D _].
        apply Nat.leb_le, D.
    + destruct (block_section promised (qs_pend st) s) as [p|] eqn:B; [|discriminate].
      intros E. injection E as <-.
      assert (Ep : p = qs_pend st ++ [s])
        by (unfold block_section in B; destruct (blocked_verdict _ _); [discriminate|];
            injection B as <-; reflexivity).
      subst p. exists []. cbn [qs_done qs_pend qs_ins]. rewrite app_nil_r.
      split; [reflexivity|]. split; [|split; [intros x []|reflexivity]].
      intros x [[]|I]. apply in_app_or in I as [I|[<-|[]]]; [left; exact I|right; reflexivity].
  - unfold unblock.
    pose proof (unblock_from_parts (S (qs_ins st)) [] (qs_pend st)) as Pa.
    pose proof (unblock_from_released (S (qs_ins st)) [] (qs_pend st)) as Re.
    destruct (unblock_from (S (qs_ins st)) [] (qs_pend st)) as [r w]. cbn [fst snd] in *.
    intros E. injection E as <-. exists r. cbn [qs_done qs_pend qs_ins].
    split; [reflexivity|]. split; [|split; [exact Re|reflexivity]].
    intros x H. left. apply Pa. exact H.
Qed.

Lemma qc_step_sched qpf sget promised c ev c' :
  qc_step qpf sget promised c ev = Some c' ->
  qsch_run promised (qc_sch c) (qevs_of [ev]) = Some (qc_sch c').
Proof.
  destruct ev as [sid tag s|f|v|n]; cbn [qc_step qevs_of flat_map app qsch_run].
  - destruct (tag_used c tag); [discriminate|].
    destruct (qsch_step promised (qc_sch c) (QSection (qpend_of sid tag s))); [|discriminate].
    intros E. injection E as <-. reflexivity.
  - destruct (insert_verdict (qc_tbl c) f); [discriminate|].
    destruct (qsch_step promised (qc_sch c) QInsert); [|discriminate].
    intros E. injection E as <-. reflexivity.
  - destruct (set_capacity_verdict (qc_tbl c) v); [discriminate|].
    intros E. injection E as <-. reflexivity.
  - intros E. injection E as <-. reflexivity.
Qed.

Lemma qsch_run_app promised st e1 e2 :
  qsch_run promised st (e1 ++ e2)
  = match qsch_run promised st e1 with Some st1 => qsch_run promised st1 e2 | None => None end.
Proof.
  revert st. induction e1 as [|e e1 IH]; intros st; [reflexivity|].
  cbn [app qsch_run]. destruct (qsch_step promised st e); [apply IH|reflexivity].
Qed.

Lemma qevs_of_app e1 e2 : qevs_of (e1 ++ e2) = qevs_of e1 ++ qevs_of e2.
Proof. apply flat_map_app. Qed.

Lemma qevs_of_cons e evs : qevs_of (e :: evs) = qevs_of [e] ++ qevs_of evs.
Proof. apply (qevs_of_app [e] evs). Qed.

Theorem qc_run_sched qpf sget promised c evs c' :
  qc_run qpf sget promised c evs = Some c' ->
  qsch_run promised (qc_sch c) (qevs_of evs) = Some (qc_sch c').
Proof.
  revert c. induction evs as [|ev evs IH]; intros c H.
  - cbn in H. injection H as <-. reflexivity.
  - cbn [qc_run] in H. destruct (qc_step qpf sget promised c ev) as [c1|] eqn:S; [|discriminate].
    rewrite qevs_of_cons, qsch_run_app, (qc_step_sched _ _ _ _ _ _ S). exact (IH c1 H).
Qed.

Lemma qc_run_app qpf sget promised c e1 e2 :
  qc_run qpf sget promised c (e1 ++ e2)
  = match qc_run qpf sget promised c e1 with Some c1 => qc_run qpf sget promised c1 e2 | None => None end.
Proof.
  revert c. induction e1 as [|e e1 IH]; intros c; [reflexivity|].
  cbn [app qc_run]. destruct (qc_step qpf sget promised c e); [apply IH|reflexivity].
Qed.

(** *** The invariant of a decoder connection *)

Definition qc_inv (qpf : qprofile) (sget : nat -> option field) (c : qconn) : Prop :=
  qs_ins (qc_sch c) = dq_inserted (qc_tbl c)
  /\ (forall k s, In (k, s) (qc_secs c) -> qp_ric k = sc_ric s)
  /\ (forall k, In k (qs_pend (qc_sch c)) -> find_sec (qc_secs c) k <> None)
  /\ map fst (qc_res c) = map qp_tag (qs_done (qc_sch c))
  /\ (forall tag r, In (tag, r) (qc_res c) ->
        exists k s t0, qp_tag k = tag /\ In (k, s) (qc_secs c) /\ tbl_later t0 (qc_tbl c)
          /\ sc_ric s <= dq_inserted t0 /\ r = qdec_sec qpf sget t0 s).

Lemma qc0_inv qpf sget t : qc_inv qpf sget (qc0 t).
Proof.
  split; [reflexivity|]. split; [intros k s []|]. split; [intros k []|].
  split; [reflexivity|]. intros tag r [].
Qed.

Lemma ack_fresh_later t fresh : tbl_later t (ack_fresh t fresh).
Proof. apply do_acked_later. Qed.

Lemma ack_fresh_inserted t fresh : dq_inserted (ack_fresh t fresh) = dq_inserted t.
Proof. reflexivity. Qed.

Lemma decode_now_fst qpf sget t secs : forall k, fst (decode_now qpf sget t secs k) = qp_tag k.
Proof. reflexivity. Qed.

Lemma deliver_ok qpf sget t secs fresh :
  (forall x, In x fresh -> find_sec secs x <> None) ->
  (forall x, In x fresh -> qp_ric x <= dq_inserted t) ->
  (forall k s, In (k, s) secs -> qp_ric k = sc_ric s) ->
  forall tag r, In (tag, r) (map (decode_now qpf sget t secs) fresh) ->
    exists k s, qp_tag k = tag /\ In (k, s) secs /\ sc_ric s <= dq_inserted t
      /\ r = qdec_sec qpf sget t s.
Proof.
  intros F R S tag r I. apply in_map_iff in I as [x [E I]].
  unfold decode_now in E. destruct (find_sec secs x) as [s|] eqn:Fx; [|exfalso; exact (F x I Fx)].
  injection E as <- <-. exists x, s. apply find_sec_in in Fx.
  split; [reflexivity|]. split; [exact Fx|]. split; [|reflexivity].
  rewrite <- (S x s Fx). exact (R x I).
Qed.

Lemma qc_step_inv qpf sget promised c ev c' :
  qc_inv qpf sget c -> qc_step qpf sget promised c ev = Some c' -> qc_inv qpf sget c'.
Proof.
  intros (I1 & I2 & I3 & I4 & I5).
  destruct ev as [sid tag s|f|v|n]; cbn [qc_step].
  - destruct (tag_used c tag); [discriminate|].
    set (k := qpend_of sid tag s). set (secs' := qc_secs c ++ [(k, s)]).
    destruct (qsch_step promised (qc_sch c) (QSection k)) as [st'|] eqn:St; [|discriminate].
    intros E. injection E as <-.
    destruct (qsch_step_parts _ _ _ _ St) as (fresh & Dn & Pn & Rn & In').
    unfold fresh_of. rewrite Dn, skipn_length_app.
    assert (S2 : forall k0 s0, In (k0, s0) secs' -> qp_ric k0 = sc_ric s0).
    { intros k0 s0 H. apply in_app_or in H as [H|[H|[]]]; [exact (I2 _ _ H)|].
      injection H as <- <-. reflexivity. }
    assert (F2 : forall x, In x fresh \/ In x (qs_pend st') -> find_sec secs' x <> None).
    { intros x H. destruct (Pn x H) as [P|P].
      - apply find_sec_app. exact (I3 x P).
      - injection P as <-. apply find_sec_last. }
    unfold qc_inv. cbn [qc_tbl qc_sch qc_secs qc_res].
    split; [rewrite ack_fresh_inserted, In'; exact I1|].
    split; [exact S2|]. split; [intros x H; exact (F2 x (or_intror H))|].
    split.
    + rewrite map_app, map_map, I4, Dn, map_app. reflexivity.
    + intros g r H. apply in_app_or in H as [H|H].
      * destruct (I5 g r H) as (k0 & s0 & t0 & G & Is & L & Ri & Er).
        exists k0, s0, t0. split; [exact G|]. split; [apply in_or_app; left; exact Is|].
        split; [exact (tbl_later_trans _ _ _ L (ack_fresh_later _ _))|]. split; assumption.
      * destruct (deliver_ok qpf sget (qc_tbl c) secs' fresh
                    (fun x H => F2 x (or_introl H))
                    (fun x H => eq_ind _ (fun n => qp_ric x <= n) (Rn x H) _ (eq_trans In' I1))
                    S2 g r H) as (k0 & s0 & G & Is & Ri & Er).
        exists k0, s0, (qc_tbl c). split; [exact G|]. split; [exact Is|].
        split; [apply ack_fresh_later|]. split; assumption.
  - destruct (insert_verdict (qc_tbl c) f); [discriminate|].
    set (t1 := do_insert (qc_tbl c) f).
    destruct (qsch_step promised (qc_sch c) QInsert) as [st'|] eqn:St; [|discriminate].
    intros E. injection E as <-.
    destruct (qsch_step_parts _ _ _ _ St) as (fresh & Dn & Pn & Rn & In').
    unfold fresh_of. rewrite Dn, skipn_length_app.
    assert (P2 : forall x, In x fresh \/ In x (qs_pend st') -> In x (qs_pend (qc_sch c)))
      by (intros x H; destruct (Pn x H) as [P|P]; [exact P|discriminate]).
    assert (Ins : qs_ins st' = dq_inserted t1) by (rewrite In', I1; reflexivity).
    unfold qc_inv. cbn [qc_tbl qc_sch qc_secs qc_res].
    split; [rewrite ack_fresh_inserted; exact Ins|].
    split; [exact I2|]. split; [intros x H; exact (I3 x (P2 x (or_intror H)))|].
    split.
    + rewrite map_app, map_map, I4, Dn, map_app. reflexivity.
    + intros g r H. apply in_app_or in H as [H|H].
      * destruct (I5 g r H) as (k0 & s0 & t0 & G & Is & L & Ri & Er).
        exists k0, s0, t0. split; [exact G|]. split; [exact Is|].
        split; [|split; assumption].
        exact (tbl_later_trans _ _ _ L (tbl_later_trans _ _ _ (do_insert_later _ f)
                                         (ack_fresh_later _ _))).
      * destruct (deliver_ok qpf sget t1 (qc_secs c) fresh
                    (fun x H => I3 x (P2 x (or_introl H)))
                    (fun x H => eq_ind _ (fun n => qp_ric x <= n) (Rn x H) _ Ins)
                    I2 g r H) as (k0 & s0 & G & Is & Ri & Er).
        exists k0, s0, t1. split; [exact G|]. split; [exact Is|].
        split; [apply ack_fresh_later|]. split; assumption.
  - destruct (set_capacity_verdict (qc_tbl c) v); [discriminate|].
    intros E. injection E as <-. unfold qc_inv. cbn [qc_tbl qc_sch qc_secs qc_res].
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
    intros g r H. destruct (I5 g r H) as (k0 & s0 & t0 & G & Is & L & Ri & Er).
    exists k0, s0, t0. split; [exact G|]. split; [exact Is|]. split; [|split; assumption].
    exact (tbl_later_trans _ _ _ L (do_set_capacity_later _ v)).
  - intros E. injection E as <-. unfold qc_inv. cbn [qc_tbl qc_sch qc_secs qc_res].
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
    intros g r H. destruct (I5 g r H) as (k0 & s0 & t0 & G & Is & L & Ri & Er).
    exists k0, s0, t0. split; [exact G|]. split; [exact Is|]. split; [|split; assumption].
    exact (tbl_later_trans _ _ _ L (do_acked_later _ n)).
Qed.

Theorem qc_run_inv qpf sget promised c evs c' :
  qc_inv qpf sget c -> qc_run qpf sget promised c evs = Some c' -> qc_inv qpf sget c'.
Proof.
  revert c. induction evs as [|ev evs IH]; intros c I H.
  - cbn in H. injection H as <-. exact I.
  - cbn [qc_run] in H. destruct (qc_step qpf sget promised c ev) as [c1|] eqn:S; [|discriminate].
    exact (IH c1 (qc_step_inv _ _ _ _ _ _ I S) H).
Qed.

(** Results are only ever added, and the table only moves forward. *)
Lemma qc_step_grows qpf sget promised c ev c' :
  qc_step qpf sget promised c ev = Some c' ->
  (exists x, qc_res c' = qc_res c ++ x) /\ tbl_later (qc_tbl c) (qc_tbl c').
Proof.
  destruct ev as [sid tag s|f|v|n]; cbn [qc_step].
  - destruct (tag_used c tag); [discriminate|].
    destruct (qsch_step promised (qc_sch c) _); [|discriminate].
    intros E. injection E as <-. cbn. split; [eexists; reflexivity|apply ack_fresh_later].
  - destruct (insert_verdict (qc_tbl c) f); [discriminate|].
    destruct (qsch_step promised (qc_sch c) QInsert); [|discriminate].
    intros E. injection E as <-. cbn. split; [eexists; reflexivity|].
    exact (tbl_later_trans _ _ _ (do_insert_later _ f) (ack_fresh_later _ _)).
  - destruct (set_capacity_verdict (qc_tbl c) v); [discriminate|].
    intros E. injection E as <-. cbn. split; [exists []; rewrite app_nil_r; reflexivity|].
    apply do_set_capacity_later.
  - intros E. injection E as <-. cbn. split; [exists []; rewrite app_nil_r; reflexivity|].
    apply do_acked_later.
Qed.

Theorem qc_run_grows qpf sget promised c evs c' :
  qc_run qpf sget promised c evs = Some c' ->
  (exists x, qc_res c' = qc_res c ++ x) /\ tbl_later (qc_tbl c) (qc_tbl c').
Proof.
  revert c. induction evs as [|ev evs IH]; intros c H.
  - cbn in H. injection H as <-. split; [exists []; rewrite app_nil_r; reflexivity|apply tbl_later_refl].
  - cbn [qc_run] in H. destruct (qc_step qpf sget promised c ev) as [c1|] eqn:S; [|discriminate].
    destruct (qc_step_grows _ _ _ _ _ _ S) as ([x Ex] & L1).
    destruct (IH c1 H) as ([y Ey] & L2).
    split; [exists (x ++ y); rewrite Ey, Ex, app_assoc; reflexivity|exact (tbl_later_trans _ _ _ L1 L2)].
Qed.

(** *** 5.1: the stored results, and [dec_later] *)

(** A stored result is the concrete decoding of the section's bytes at
    its delivery; it is never "blocked"; and re-decoding the section
    against the table of now gives the same result, or QdErr -- the
    same as long as no entry it references was evicted since. *)
Theorem qc_stored_vs_redecode qpf sget promised t evs c tag r :
  qc_run qpf sget promised (qc0 t) evs = Some c -> In (tag, r) (qc_res c) ->
  exists k s, qp_tag k = tag /\ In (k, s) (qc_secs c) /\ r <> QdBlocked
    /\ (qdec_sec qpf sget (qc_tbl c) s = r \/ qdec_sec qpf sget (qc_tbl c) s = QdErr)
    /\ (refs_above (dq_dropped (qc_tbl c)) (sc_base s) (sc_lines s) ->
        qdec_sec qpf sget (qc_tbl c) s = r).
Proof.
  intros H I. destruct (qc_run_inv _ _ _ _ _ _ (qc0_inv qpf sget t) H) as (_ & _ & _ & _ & I5).
  destruct (I5 tag r I) as (k & s & t0 & G & Is & L & Ri & ->).
  assert (N : qdec_sec qpf sget t0 s <> QdBlocked)
    by (intros B; apply qdec_sec_blocked_iff in B; lia).
  exists k, s. split; [exact G|]. split; [exact Is|]. split; [exact N|].
  split; [exact (qdec_sec_later_or_err _ _ _ _ _ L N)|].
  intros R. exact (qdec_sec_later _ _ _ _ _ L N R).
Qed.

(** The assumption of [H3Msg.h3_q_final_stable], from the connection:
    whatever the events, the view of HTTP/3 at the later state keeps
    every answer of the earlier one other than "blocked". *)
Lemma qc_step_secs qpf sget promised c ev c' :
  qc_step qpf sget promised c ev = Some c' ->
  map fst (qc_secs c') = map fst (qc_secs c) ++ arrivals (qevs_of [ev]).
Proof.
  destruct ev as [sid tag s|f|v|n]; cbn [qc_step].
  - destruct (tag_used c tag); [discriminate|].
    destruct (qsch_step promised (qc_sch c) _); [|discriminate].
    intros E. injection E as <-. cbn. rewrite map_app. reflexivity.
  - destruct (insert_verdict (qc_tbl c) f); [discriminate|].
    destruct (qsch_step promised (qc_sch c) QInsert); [|discriminate].
    intros E. injection E as <-. cbn. rewrite app_nil_r. reflexivity.
  - destruct (set_capacity_verdict (qc_tbl c) v); [discriminate|].
    intros E. injection E as <-. cbn. rewrite app_nil_r. reflexivity.
  - intros E. injection E as <-. cbn. rewrite app_nil_r. reflexivity.
Qed.

(** The connection's record of sections is the arrivals, in order. *)
Theorem qc_run_secs qpf sget promised c evs c' :
  qc_run qpf sget promised c evs = Some c' ->
  map fst (qc_secs c') = map fst (qc_secs c) ++ arrivals (qevs_of evs).
Proof.
  revert c. induction evs as [|ev evs IH]; intros c H.
  - cbn in H. injection H as <-. cbn. rewrite app_nil_r. reflexivity.
  - cbn [qc_run] in H. destruct (qc_step qpf sget promised c ev) as [c1|] eqn:S; [|discriminate].
    rewrite (IH c1 H), (qc_step_secs _ _ _ _ _ _ S), <- app_assoc. f_equal.
    rewrite (qevs_of_cons ev evs). unfold arrivals. rewrite flat_map_app. reflexivity.
Qed.

Lemma qc_run_grows_secs qpf sget promised c evs c' :
  qc_run qpf sget promised c evs = Some c' -> exists x, qc_secs c' = qc_secs c ++ x.
Proof.
  revert c. induction evs as [|ev evs IH]; intros c H.
  - cbn in H. injection H as <-. exists []. rewrite app_nil_r. reflexivity.
  - cbn [qc_run] in H. destruct (qc_step qpf sget promised c ev) as [c1|] eqn:S; [|discriminate].
    destruct (IH c1 H) as [y Ey].
    assert (E1 : exists x, qc_secs c1 = qc_secs c ++ x).
    { destruct ev as [sid tag s|f|v|n]; cbn [qc_step] in S.
      - destruct (tag_used c tag); [discriminate|].
        destruct (qsch_step promised (qc_sch c) _); [|discriminate].
        injection S as <-. eexists. reflexivity.
      - destruct (insert_verdict (qc_tbl c) f); [discriminate|].
        destruct (qsch_step promised (qc_sch c) QInsert); [|discriminate].
        injection S as <-. exists []. rewrite app_nil_r. reflexivity.
      - destruct (set_capacity_verdict (qc_tbl c) v); [discriminate|].
        injection S as <-. exists []. rewrite app_nil_r. reflexivity.
      - injection S as <-. exists []. rewrite app_nil_r. reflexivity. }
    destruct E1 as [x Ex]. exists (x ++ y). rewrite Ey, Ex, app_assoc. reflexivity.
Qed.

Lemma sec_tags_app qpf sget promised c evs c' sid :
  qc_run qpf sget promised c evs = Some c' ->
  sec_tags c' sid = sec_tags c sid ++ map qp_tag (of_stream sid (arrivals (qevs_of evs))).
Proof.
  intros H. unfold sec_tags. rewrite (qc_run_secs _ _ _ _ _ _ H). unfold of_stream.
  rewrite filter_app, map_app. reflexivity.
Qed.

(** The assumption of [H3Msg.h3_q_final_stable], from the connection:
    whatever the events, the view of HTTP/3 at the later state keeps
    every answer of the earlier one other than "blocked". *)
Theorem qc_dec_later qpf sget promised sid c evs c' :
  qc_run qpf sget promised c evs = Some c' ->
  dec_later (dq_conn sid c) (dq_conn sid c').
Proof.
  intros H o y N. destruct (qc_run_grows _ _ _ _ _ _ H) as ([x Ex] & _).
  unfold dq_conn in *. rewrite (sec_tags_app _ _ _ _ _ _ sid H), Ex.
  destruct (nth_error (sec_tags c sid) o) as [tag|] eqn:T; [|exfalso; apply N; reflexivity].
  rewrite (nth_error_app1 _ _ (proj1 (nth_error_Some _ _) ltac:(rewrite T; discriminate))), T.
  destruct (res_of (qc_res c) tag) as [r|] eqn:R; [|exfalso; apply N; reflexivity].
  rewrite (res_of_app_some _ x _ _ R). reflexivity.
Qed.

(** Whatever an ended or open request stream's outcome is at one state of
    the connection, if it is not "blocked" it stays that outcome. *)
Theorem h3_qpack_final_stable reject mp qpf sget promised sid c evs c' ended x :
  qc_run qpf sget promised c evs = Some c' ->
  h3_outcome_q reject (dq_conn sid c) mp ended x <> OBlocked ->
  h3_outcome_q reject (dq_conn sid c') mp ended x = h3_outcome_q reject (dq_conn sid c) mp ended x.
Proof. intros H. apply h3_q_final_stable. exact (qc_dec_later _ _ _ sid _ _ _ H). Qed.

(** A delivered section is never blocked in the HTTP/3 view. *)
Theorem dq_conn_delivered qpf sget promised t evs c sid ord tag y :
  qc_run qpf sget promised (qc0 t) evs = Some c ->
  nth_error (sec_tags c sid) ord = Some tag ->
  In tag (map qp_tag (qs_done (qc_sch c))) ->
  dq_conn sid c ord y <> QdBlocked.
Proof.
  intros H T I. destruct (qc_run_inv _ _ _ _ _ _ (qc0_inv qpf sget t) H) as (_ & _ & _ & I4 & I5).
  rewrite <- I4 in I. destruct (res_of_present _ _ I) as [r R].
  unfold dq_conn. rewrite T, R. apply res_of_in in R.
  destruct (I5 _ _ R) as (k & s & t0 & _ & _ & _ & Ri & ->).
  intros B. apply qdec_sec_blocked_iff in B. lia.
Qed.

(** The decoding is chosen by the section's name alone. *)
Theorem dq_conn_by_name sid c ord y1 y2 : dq_conn sid c ord y1 = dq_conn sid c ord y2.
Proof. reflexivity. Qed.

(** The old binding by bytes cannot be right.  A reachable connection:
    stream 0's header section is decoded on arrival; an insertion then
    evicts the entry it referenced; stream 4's header section, the same
    bytes, arrives after and fails to decode (RFC 9204 §2.2.3).  The two
    sections have different results, so a decoder that sees only the
    bytes gives at least one of the two streams the wrong one. *)
Definition conflate_evs : list qcev :=
  [CSection 0 0 ex_sec; CInsert ex_f; CSection 4 1 ex_sec].

Theorem bytes_binding_conflates :
  exists c, qc_run q_impatient (fun _ => None) 1 (qc0 ex_t0) conflate_evs = Some c /\
    dq_conn 0 c 0 [] = QdOk [([x61], [x62])] /\ dq_conn 4 c 0 [] = QdErr /\
    forall dq : bytes -> qdec, dq [] <> dq_conn 0 c 0 [] \/ dq [] <> dq_conn 4 c 0 [].
Proof.
  eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. intros dq. vm_compute.
  destruct (dq []) as [fs| |]; [|left; discriminate|left; discriminate].
  destruct fs; [left; discriminate|right; discriminate].
Qed.

(** *** Section identity: tags, occurrences, bindings

    Three notions, kept apart (review R06):
    - *tag membership*: a tag is among those of the sections that arrived
      on stream [k] (the old premise [bound_to] of [h3_qpack_decides]);
    - *occurrence identity*: the section is the [ord]-th that arrived on
      stream [k] ([dq_conn]);
    - *injective binding*: distinct sections get distinct names.

    Occurrence identity is injective on every reachable connection
    ([qc_tags_unique], [occurrence_injective]) and implies membership
    ([occurrence_is_member]).  Membership does not give occurrence
    identity: on a reachable connection where one stream's header and
    trailer sections carry the same bytes but decode differently, every
    binding from bytes satisfies membership for every byte string, and
    every such binding gives both sections the same answer
    ([membership_not_occurrence]). *)
Lemma qc_step_tags qpf sget promised c ev c' :
  qc_step qpf sget promised c ev = Some c' ->
  NoDup (map qp_tag (map fst (qc_secs c))) -> NoDup (map qp_tag (map fst (qc_secs c'))).
Proof.
  intros St N. rewrite (qc_step_secs _ _ _ _ _ _ St).
  destruct ev as [sid tag s|f|v|n]; cbn [qevs_of flat_map arrivals app]; try (rewrite app_nil_r; exact N).
  cbn [qc_step] in St. destruct (tag_used c tag) eqn:U; [discriminate St|].
  rewrite map_app. cbn. apply NoDup_app; [exact N|repeat constructor; intros []|].
  intros x Ix [<-|[]]. unfold tag_used in U.
  apply in_map_iff in Ix as (k & Ek & Ik). apply in_map_iff in Ik as ([k' s'] & <- & Ik).
  assert (H : existsb (fun e => Nat.eqb (qp_tag (fst e)) tag) (qc_secs c) = true).
  { apply existsb_exists. exists (k', s'). split; [exact Ik|]. cbn in *. rewrite Ek. apply Nat.eqb_refl. }
  congruence.
Qed.

Theorem qc_tags_unique qpf sget promised t evs c :
  qc_run qpf sget promised (qc0 t) evs = Some c -> NoDup (map qp_tag (map fst (qc_secs c))).
Proof.
  assert (G : forall c0 evs c, NoDup (map qp_tag (map fst (qc_secs c0))) ->
            qc_run qpf sget promised c0 evs = Some c -> NoDup (map qp_tag (map fst (qc_secs c)))).
  { intros c0 evs0. revert c0. induction evs0 as [|ev evs0 IH]; intros c0 c1 N R.
    - cbn in R. injection R as <-. exact N.
    - cbn [qc_run] in R. destruct (qc_step qpf sget promised c0 ev) as [c2|] eqn:S; [|discriminate].
      exact (IH c2 c1 (qc_step_tags _ _ _ _ _ _ S N) R). }
  intros R. exact (G (qc0 t) evs c ltac:(constructor) R).
Qed.

Lemma NoDup_map_filter {X Y} (g : X -> Y) (f : X -> bool) l :
  NoDup (map g l) -> NoDup (map g (filter f l)).
Proof.
  induction l as [|x l IH]; intros N; cbn; [constructor|]. inversion N as [|? ? Hn N']; subst.
  destruct (f x); [|exact (IH N')]. cbn. constructor; [|exact (IH N')].
  intros I. apply Hn. apply in_map_iff in I as (y & Ey & Iy). apply filter_In in Iy as [Iy _].
  rewrite <- Ey. apply in_map. exact Iy.
Qed.

Theorem occurrence_injective qpf sget promised t evs c sid o1 o2 tag :
  qc_run qpf sget promised (qc0 t) evs = Some c ->
  nth_error (sec_tags c sid) o1 = Some tag -> nth_error (sec_tags c sid) o2 = Some tag -> o1 = o2.
Proof.
  intros R E1 E2. pose proof (qc_tags_unique _ _ _ _ _ _ R) as N.
  assert (N' : NoDup (sec_tags c sid)) by (unfold sec_tags, of_stream; apply NoDup_map_filter; exact N).
  rewrite NoDup_nth_error in N'. apply N'; [apply nth_error_Some; congruence|congruence].
Qed.

Theorem occurrence_is_member c sid ord tag :
  nth_error (sec_tags c sid) ord = Some tag -> In tag (sec_tags c sid).
Proof. apply nth_error_In. Qed.

(** The decoder with a binding from bytes, as [dq_conn] was before. *)
Definition dq_bytes (bind : bytes -> nat) (c : qconn) (y : bytes) : qdec :=
  match res_of (qc_res c) (bind y) with Some r => r | None => QdBlocked end.

Definition same_stream_evs : list qcev :=
  [CSection 0 0 ex_sec; CInsert ex_f; CSection 0 1 ex_sec].

Theorem membership_not_occurrence :
  exists c, qc_run q_impatient (fun _ => None) 1 (qc0 ex_t0) same_stream_evs = Some c /\
    dq_conn 0 c 0 [] <> dq_conn 0 c 1 [] /\
    (exists bind : bytes -> nat, forall y, In (bind y) (sec_tags c 0)) /\
    forall bind : bytes -> nat, (forall y, In (bind y) (sec_tags c 0)) ->
      dq_bytes bind c [] <> dq_conn 0 c 0 [] \/ dq_bytes bind c [] <> dq_conn 0 c 1 [].
Proof.
  eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|].
  split; [exists (fun _ => 0); intros y; vm_compute; left; reflexivity|].
  intros bind _. unfold dq_bytes. vm_compute.
  destruct (bind []) as [|[|n]]; cbn.
  - right. discriminate.
  - left. discriminate.
  - left. destruct n; discriminate.
Qed.

(** *** Section correspondence: the bytes on the request stream and the
    section on the connection

    [dq_conn] picks a section by position and does not look at the bytes
    [y] the request stream carries.  What ties the two together is a
    correspondence: the [ord]-th section registered on stream [sid] is
    the structured form of [y].  The wire parser that turns bytes into a
    [qsec] (the validation driver's [parse_qsec], which decodes the
    Required Insert Count against the table at arrival) is a parameter
    [secof]. *)
Definition sec_at (c : qconn) (sid ord : nat) : option (qpend * qsec) :=
  nth_error (filter (fun e => Nat.eqb (qp_sid (fst e)) sid) (qc_secs c)) ord.

Definition SectionCorrespondence (secof : bytes -> qsec -> Prop) (c : qconn) (sid ord : nat) (y : bytes) : Prop :=
  exists k s, sec_at c sid ord = Some (k, s) /\ secof y s.

Lemma filter_map_fst {X Y} (f : X -> bool) (l : list (X * Y)) :
  filter f (map fst l) = map fst (filter (fun e => f (fst e)) l).
Proof. induction l as [|[x y] l IH]; cbn; [reflexivity|]. destruct (f x); cbn; rewrite IH; reflexivity. Qed.

Lemma sec_tags_at c sid ord :
  nth_error (sec_tags c sid) ord = option_map (fun e => qp_tag (fst e)) (sec_at c sid ord).
Proof.
  unfold sec_tags, sec_at, of_stream. rewrite filter_map_fst, map_map, nth_error_map. reflexivity.
Qed.

(** One position, one section: the correspondence names a single
    registered section, and with a functional parser a single one for
    the bytes too. *)
Theorem section_correspondence_unique c sid ord k1 s1 k2 s2 :
  sec_at c sid ord = Some (k1, s1) -> sec_at c sid ord = Some (k2, s2) -> (k1, s1) = (k2, s2).
Proof. congruence. Qed.

Theorem section_correspondence_bytes (secof : bytes -> qsec -> Prop) c sid ord y1 y2 :
  (forall y1 y2 s, secof y1 s -> secof y2 s -> y1 = y2) ->
  SectionCorrespondence secof c sid ord y1 -> SectionCorrespondence secof c sid ord y2 -> y1 = y2.
Proof.
  intros Inj (k1 & s1 & E1 & H1) (k2 & s2 & E2 & H2). rewrite E1 in E2. injection E2 as <- <-.
  exact (Inj _ _ _ H1 H2).
Qed.

(** And one registered section sits at one position of its stream. *)
Theorem section_position_unique qpf sget promised t evs c sid o1 o2 e :
  qc_run qpf sget promised (qc0 t) evs = Some c ->
  sec_at c sid o1 = Some e -> sec_at c sid o2 = Some e -> o1 = o2.
Proof.
  intros R E1 E2. apply (occurrence_injective qpf sget promised t evs c sid o1 o2 (qp_tag (fst e)) R);
    rewrite sec_tags_at; [rewrite E1|rewrite E2]; reflexivity.
Qed.

(** The connection only appends sections: a correspondence stays. *)
Theorem section_correspondence_preserved secof qpf sget promised c evs c' sid ord y :
  qc_run qpf sget promised c evs = Some c' ->
  SectionCorrespondence secof c sid ord y -> SectionCorrespondence secof c' sid ord y.
Proof.
  intros R (k & s & E & H). exists k, s. split; [|exact H].
  destruct (qc_run_grows_secs _ _ _ _ _ _ R) as [x Ex]. unfold sec_at in *. rewrite Ex, filter_app.
  rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence.
Qed.

Lemma in_nodup_map_eq {X Y} (f : X -> Y) l a b :
  NoDup (map f l) -> In a l -> In b l -> f a = f b -> a = b.
Proof.
  intros N Ia Ib E. destruct (In_nth _ _ a Ia) as (i & Li & Ei). destruct (In_nth _ _ a Ib) as (j & Lj & Ej).
  rewrite (NoDup_nth (map f l) (f a)), length_map in N.
  assert (i = j) as <- by (apply N; [exact Li|exact Lj|rewrite !map_nth, Ei, Ej; exact E]). congruence.
Qed.

(** Soundness: when the section at [(sid, ord)] corresponds to [y] and
    HTTP/3 gets an answer, the answer is the decoding of that section,
    against a table at or before the current one -- the section the
    request stream carries, not another section with the same tag. *)
Theorem dq_conn_sound secof qpf sget promised t evs c sid ord y r :
  qc_run qpf sget promised (qc0 t) evs = Some c ->
  SectionCorrespondence secof c sid ord y ->
  dq_conn sid c ord y = r -> r <> QdBlocked ->
  exists s t0, secof y s /\ tbl_later t0 (qc_tbl c) /\ sc_ric s <= dq_inserted t0 /\ r = qdec_sec qpf sget t0 s.
Proof.
  intros R (k & s & E & H) D N.
  destruct (qc_run_inv _ _ _ _ _ _ (qc0_inv qpf sget t) R) as (_ & _ & _ & _ & I5).
  pose proof (qc_tags_unique _ _ _ _ _ _ R) as U. rewrite map_map in U.
  unfold dq_conn in D. rewrite sec_tags_at, E in D. cbn in D.
  destruct (res_of (qc_res c) (qp_tag k)) as [r'|] eqn:Rs; [|subst r; exfalso; apply N; reflexivity].
  subst r'. apply res_of_in in Rs.
  destruct (I5 _ _ Rs) as (k' & s' & t0 & Tg & Is' & L & Ri & ->).
  assert (Is : In (k, s) (qc_secs c)).
  { unfold sec_at in E. apply nth_error_In in E. apply filter_In in E. exact (proj1 E). }
  assert (Eq : (k', s') = (k, s)) by (exact (in_nodup_map_eq (fun e => qp_tag (fst e)) _ _ _ U Is' Is Tg)).
  injection Eq as -> ->. exists s, t0. auto.
Qed.

(** For a request stream: a decided header section is the decoding of
    the header section the stream carries. *)
Corollary h3_header_sound secof qpf sget promised t evs c reject ended x m hs :
  qc_run qpf sget promised (qc0 t) evs = Some c ->
  h3_front reject ended x = NOk m ->
  forall sid, SectionCorrespondence secof c sid 0 (n_header m) ->
  dq_conn sid c 0 (n_header m) = QdOk hs ->
  exists s t0, secof (n_header m) s /\ tbl_later t0 (qc_tbl c) /\ qdec_sec qpf sget t0 s = QdOk hs.
Proof.
  intros R _ sid C D.
  destruct (dq_conn_sound secof qpf sget promised t evs c sid 0 (n_header m) _ R C D ltac:(discriminate))
    as (s & t0 & H & L & _ & E). exists s, t0. auto.
Qed.

(** ** Part 3: progress (review 5.2)

    The scheduler keeps a stream waiting only behind a section whose
    Required Insert Count is above the Insert Count: the first waiting
    section of every stream is blocked by its own count. *)
Definition qs_head_blocked (st : qsched) : Prop :=
  forall k, match of_stream k (qs_pend st) with
            | x :: _ => qs_ins st < qp_ric x
            | [] => True
            end.

Lemma of_stream_nil_existsb k l :
  of_stream k l = [] -> existsb (Nat.eqb k) (map qp_sid l) = false.
Proof.
  induction l as [|x l IH]; [reflexivity|]. unfold of_stream. cbn [filter map existsb].
  destruct (Nat.eqb (qp_sid x) k) eqn:E; [discriminate|].
  intros H. rewrite Nat.eqb_sym, E. exact (IH H).
Qed.

Lemma unblock_from_head ins held pend k :
  ~ In k held ->
  match of_stream k (snd (unblock_from ins held pend)) with
  | x :: _ => ins < qp_ric x
  | [] => True
  end.
Proof.
  revert held. induction pend as [|x pend IH]; intros held N; [exact I|].
  cbn [unblock_from].
  destruct (Nat.leb (qp_ric x) ins && negb (existsb (Nat.eqb (qp_sid x)) held)) eqn:B.
  - specialize (IH held N). destruct (unblock_from ins held pend) as [r w]. exact IH.
  - destruct (Nat.eqb (qp_sid x) k) eqn:E.
    + apply Nat.eqb_eq in E. subst k.
      destruct (unblock_from ins (qp_sid x :: held) pend) as [r w]. cbn [snd].
      unfold of_stream. cbn [filter]. rewrite Nat.eqb_refl.
      apply andb_false_iff in B as [B|B]; [apply Nat.leb_gt, B|].
      exfalso. apply negb_false_iff in B. apply existsb_exists in B as [h [Ih Eh]].
      apply Nat.eqb_eq in Eh. subst h. exact (N Ih).
    + assert (N' : ~ In k (qp_sid x :: held))
        by (intros [Ek|Ik]; [subst k; rewrite Nat.eqb_refl in E; discriminate|exact (N Ik)]).
      specialize (IH _ N'). destruct (unblock_from ins (qp_sid x :: held) pend) as [r w].
      cbn [snd] in *. unfold of_stream in *. cbn [filter]. rewrite E. exact IH.
Qed.

Lemma qsch_step_head promised st ev st' :
  qs_head_blocked st -> qsch_step promised st ev = Some st' -> qs_head_blocked st'.
Proof.
  intros H. destruct ev as [s|]; cbn [qsch_step].
  - destruct (decodable_now st s) eqn:D.
    + intros E. injection E as <-. exact H.
    + destruct (block_section promised (qs_pend st) s) as [p|] eqn:B; [|discriminate].
      intros E. injection E as <-.
      assert (Ep : p = qs_pend st ++ [s])
        by (unfold block_section in B; destruct (blocked_verdict _ _); [discriminate|];
            injection B as <-; reflexivity).
      subst p. intros k. cbn [qs_pend qs_ins]. specialize (H k).
      rewrite of_stream_app. unfold of_stream at 2. cbn [filter].
      destruct (of_stream k (qs_pend st)) as [|x xs] eqn:Ok; [|exact H].
      cbn [app]. destruct (Nat.eqb (qp_sid s) k) eqn:E; [|exact I].
      apply Nat.eqb_eq in E. subst k.
      unfold decodable_now in D. rewrite (of_stream_nil_existsb _ _ Ok) in D.
      cbn [negb] in D. rewrite andb_true_r in D. apply Nat.leb_gt, D.
  - unfold unblock. intros E. pose proof (fun k => unblock_from_head (S (qs_ins st)) [] (qs_pend st) k
                                                     (fun F => F)) as Hd.
    destruct (unblock_from (S (qs_ins st)) [] (qs_pend st)) as [r w].
    injection E as <-. intros k. exact (Hd k).
Qed.

Theorem qsch_run_head promised st evs st' :
  qs_head_blocked st -> qsch_run promised st evs = Some st' -> qs_head_blocked st'.
Proof.
  revert st. induction evs as [|ev evs IH]; intros st H R.
  - cbn in R. injection R as <-. exact H.
  - cbn [qsch_run] in R. destruct (qsch_step promised st ev) as [st1|] eqn:S; [|discriminate].
    exact (IH st1 (qsch_step_head _ _ _ _ H S) R).
Qed.

Lemma qsc0_head ins : qs_head_blocked (qsc0 ins).
Proof. intros k. exact I. Qed.

(** In every reachable state: a stream all of whose waiting sections
    have their Required Insert Count reached has nothing waiting. *)
Theorem qsch_stream_clear promised ins evs st k :
  qsch_run promised (qsc0 ins) evs = Some st ->
  (forall x, In x (of_stream k (qs_pend st)) -> qp_ric x <= qs_ins st) ->
  of_stream k (qs_pend st) = [].
Proof.
  intros R A. pose proof (qsch_run_head _ _ _ _ (qsc0_head ins) R k) as H.
  destruct (of_stream k (qs_pend st)) as [|x xs]; [reflexivity|].
  exfalso. specialize (A x (or_introl eq_refl)). lia.
Qed.

Lemma qsch_run_done_grows promised st evs st' :
  qsch_run promised st evs = Some st' -> exists y, qs_done st' = qs_done st ++ y.
Proof.
  revert st. induction evs as [|ev evs IH]; intros st R.
  - cbn in R. injection R as <-. exists []. rewrite app_nil_r. reflexivity.
  - cbn [qsch_run] in R. destruct (qsch_step promised st ev) as [st1|] eqn:S; [|discriminate].
    destruct (qsch_step_parts _ _ _ _ S) as (f & Df & _).
    destruct (IH st1 R) as [y Ey]. exists (f ++ y). rewrite Ey, Df, app_assoc. reflexivity.
Qed.

Lemma qsch_run_ins_mono promised st evs st' :
  qsch_run promised st evs = Some st' -> qs_ins st <= qs_ins st'.
Proof.
  revert st. induction evs as [|ev evs IH]; intros st R.
  - cbn in R. injection R as <-. lia.
  - cbn [qsch_run] in R. destruct (qsch_step promised st ev) as [st1|] eqn:S; [|discriminate].
    destruct (qsch_step_parts _ _ _ _ S) as (_ & _ & _ & _ & Ei).
    specialize (IH st1 R). destruct ev; lia.
Qed.

(** The event form of 5.2: from a reachable state, after events that
    bring no new section of stream [k], if the Insert Count has reached
    the Required Insert Count of every section stream [k] was waiting
    for, stream [k] has nothing waiting. *)
Theorem qsch_run_clear promised ins evs1 st1 evs2 st2 k :
  qsch_run promised (qsc0 ins) evs1 = Some st1 ->
  qsch_run promised st1 evs2 = Some st2 ->
  of_stream k (arrivals evs2) = [] ->
  (forall x, In x (of_stream k (qs_pend st1)) -> qp_ric x <= qs_ins st2) ->
  of_stream k (qs_pend st2) = [].
Proof.
  intros R1 R2 N A.
  assert (R : qsch_run promised (qsc0 ins) (evs1 ++ evs2) = Some st2)
    by (rewrite qsch_run_app, R1; exact R2).
  apply (qsch_stream_clear _ _ _ _ _ R). intros x Ix. apply A.
  pose proof (qsch_run_stream_order _ _ _ _ k R1) as O1.
  pose proof (qsch_run_stream_order _ _ _ _ k R) as O.
  unfold arrivals in O. rewrite flat_map_app in O. fold (arrivals evs1) (arrivals evs2) in O.
  rewrite of_stream_app, N, app_nil_r, O1 in O.
  destruct (qsch_run_done_grows _ _ _ _ R2) as [y Ey].
  rewrite Ey, of_stream_app, <- app_assoc in O. apply app_inv_head in O.
  rewrite O. apply in_or_app. right. exact Ix.
Qed.

(** Inserts alone are always accepted by the scheduler and count one
    each. *)
Lemma qsch_run_inserts promised st m :
  exists st', qsch_run promised st (repeat QInsert m) = Some st' /\ qs_ins st' = qs_ins st + m.
Proof.
  revert st. induction m as [|m IH]; intros st; [exists st; split; [reflexivity|lia]|].
  cbn [repeat qsch_run].
  destruct (qsch_step promised st QInsert) as [st1|] eqn:S.
  - destruct (qsch_step_parts _ _ _ _ S) as (_ & _ & _ & _ & Ei).
    destruct (IH st1) as [st' [R E]]. exists st'. split; [exact R|]. rewrite E, Ei. lia.
  - exfalso. cbn [qsch_step] in S. destruct (unblock _ _). discriminate.
Qed.

(** So from every reachable state, finitely many inserts clear a stream. *)
Theorem qsch_inserts_clear promised ins evs st k :
  qsch_run promised (qsc0 ins) evs = Some st ->
  exists m st', qsch_run promised st (repeat QInsert m) = Some st'
    /\ of_stream k (qs_pend st') = [].
Proof.
  intros R. set (m := list_max (map qp_ric (of_stream k (qs_pend st)))).
  destruct (qsch_run_inserts promised st m) as [st' [R' E]].
  exists m, st'. split; [exact R'|].
  apply (qsch_run_clear promised ins evs st (repeat QInsert m) st' k R R').
  - clear. induction m as [|m IH]; [reflexivity|exact IH].
  - intros x Ix. rewrite E.
    assert (qp_ric x <= m); [|lia].
    pose proof (proj1 (list_max_le (map qp_ric (of_stream k (qs_pend st))) m) (Nat.le_refl _)) as F.
    rewrite Forall_forall in F. apply F. apply in_map. exact Ix.
Qed.

(** *** 5.2 at the HTTP/3 level

    A request stream that has ended, whose field sections (header, and
    trailer if any) are sections that arrived on stream [k] of the
    connection, is decided -- neither waiting for its own bytes nor for
    the encoder stream -- once the connection has gone on with events
    that bring no new section of stream [k] and raise the Insert Count
    to every Required Insert Count stream [k] was waiting for. *)
Theorem h3_qpack_decides reject mp qpf sget promised t evs1 c1 evs2 c2 k x :
  qc_run qpf sget promised (qc0 t) evs1 = Some c1 ->
  qc_run qpf sget promised c1 evs2 = Some c2 ->
  of_stream k (arrivals (qevs_of evs2)) = [] ->
  (forall s, In s (of_stream k (qs_pend (qc_sch c1))) -> qp_ric s <= dq_inserted (qc_tbl c2)) ->
  (forall m, h3_front reject true x = NOk m ->
     let n := length (of_stream k (arrivals (qevs_of evs1))) in
     0 < n /\ (n_trailer m <> None -> 1 < n)) ->
  h3_outcome_q reject (dq_conn k c2) mp true x <> OWait
  /\ h3_outcome_q reject (dq_conn k c2) mp true x <> OBlocked.
Proof.
  intros R1 R2 N A Bd.
  assert (R : qc_run qpf sget promised (qc0 t) (evs1 ++ evs2) = Some c2)
    by (rewrite qc_run_app, R1; exact R2).
  pose proof (qc_run_sched _ _ _ _ _ _ R1) as S1.
  pose proof (qc_run_sched _ _ _ _ _ _ R2) as S2.
  pose proof (qc_run_sched _ _ _ _ _ _ R) as S. rewrite qevs_of_app in S.
  destruct (qc_run_inv _ _ _ _ _ _ (qc0_inv qpf sget t) R) as (I1 & _).
  assert (Clear : of_stream k (qs_pend (qc_sch c2)) = []).
  { apply (qsch_run_clear promised (dq_inserted t) (qevs_of evs1) (qc_sch c1)
             (qevs_of evs2) (qc_sch c2) k S1 S2 N).
    intros s Is. rewrite I1. exact (A s Is). }
  assert (Del : forall o y, o < length (of_stream k (arrivals (qevs_of evs1))) ->
                  dq_conn k c2 o y <> QdBlocked).
  { intros o y Lo.
    assert (Tg : sec_tags c2 k = map qp_tag (of_stream k (arrivals (qevs_of evs1)))).
    { rewrite (sec_tags_app _ _ _ _ _ _ k R). unfold sec_tags. cbn [qc_secs qc0 map].
      unfold of_stream at 1. cbn [filter map app]. rewrite qevs_of_app. unfold arrivals.
      rewrite flat_map_app. fold (arrivals (qevs_of evs1)) (arrivals (qevs_of evs2)).
      rewrite of_stream_app, N, app_nil_r. reflexivity. }
    destruct (nth_error (sec_tags c2 k) o) as [tag|] eqn:T;
      [|apply nth_error_None in T; rewrite Tg, length_map in T; lia].
    apply (dq_conn_delivered qpf sget promised t (evs1 ++ evs2) c2 k o tag y R T).
    pose proof (nth_error_In _ _ T) as By. rewrite Tg in By.
    apply in_map_iff in By as [s [Es Is]]. rewrite <- Es. apply in_map.
    pose proof (qsch_run_stream_order _ _ _ _ k S) as O.
    unfold arrivals in O. rewrite flat_map_app in O.
    fold (arrivals (qevs_of evs1)) (arrivals (qevs_of evs2)) in O.
    rewrite of_stream_app, Clear, app_nil_r in O.
    assert (Ik : In s (of_stream k (qs_done (qc_sch c2))))
      by (rewrite <- O; apply in_or_app; left; exact Is).
    unfold of_stream in Ik. apply filter_In in Ik. exact (proj1 Ik). }
  apply h3_q_unblocked_decides. intros m F. destruct (Bd m F) as [Bh Bt]. split.
  - exact (Del _ _ Bh).
  - intros tr T. apply Del, Bt. rewrite T. discriminate.
Qed.
