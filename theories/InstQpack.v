(** * I03: QPACK field sections -- arrival, decode and current tables

    Protocol instantiation, item I03.  [QpackH3.dq_conn_sound] relates
    a decoded result to the bytes a request stream carries through a
    parameter [secof : bytes -> qsec -> Prop], and bounds the table the
    section was decoded against only by [tbl_later t0 (qc_tbl c)].  Two
    things were left open (review of round seven):

    - the wire parser is table-dependent: the validation driver's
      [parse_qsec] decodes the encoded Required Insert Count against the
      Insert Count and the maximum capacity *at arrival* (RFC 9204
      §4.5.1.1);
    - [t0] was not shown to occur in the same execution.

    This file separates the three tables and closes both points.

    - [qsec_of_raw t r]: the table-dependent half of the parser, in Rocq:
      a section prefix as it is on the wire (encoded Required Insert
      Count, sign, delta) and its field lines become a [qsec] by
      [Qpack.decode_insert_count] and [Qpack.base_of], against the table
      [t].  It reads only [dq_max_capacity t] and [dq_inserted t]
      ([qsec_of_raw_dims]), and the same prefix gives different sections
      at different tables ([raw_depends_on_arrival]).  The remaining
      parameter [rawof : bytes -> qraw -> Prop] is table-independent
      (prefixed integers and string literals, §4.1).
    - [HRun]: a decoder connection run that records its history: the
      table in force at every event ([H]) and, for every section, the
      table at its arrival ([A]).  It is [QpackH3.qc_run] with the
      record added ([hrun_qc_run], [qc_run_hrun]).
    - [dq_conn_sound_arrival]: when the section at [(sid, ord)] is the
      one the stream's bytes parse to *against the table at its
      arrival*, a result HTTP/3 reads is the decoding of that section
      against a table [td] of the same history, with
      T_arrival ⊑ T_decode ⊑ T_current ([tbl_later]).
    - [three_tables_differ]: a computed run in which the three are
      pairwise different, and decoding against the arrival table instead
      of the decode table would block.

    The connection model is [QpackH3]'s, unchanged.  What stays outside
    is [rawof] and the assumption that a real decoder parses the prefix
    once, on arrival (I05, [docs/assurance-e2e.md] row E4). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Qpack H3Msg QpackH3.
Import ListNotations.

(** ** The table-dependent half of the wire parser *)

(** An encoded field section prefix and its lines (RFC 9204 §4.5.1). *)
Record qraw := mkQRaw { rw_enc : nat; rw_sign : bool; rw_delta : nat; rw_lines : list qfline }.

(** §4.5.1.1: MaxEntries = floor(MaxTableCapacity / 32). *)
Definition max_entries (t : dqtable) : nat := dq_max_capacity t / 32.

Definition qsec_of_raw (t : dqtable) (r : qraw) : option qsec :=
  match decode_insert_count (max_entries t) (rw_enc r) (dq_inserted t) with
  | None => None
  | Some ric =>
      match base_of (rw_sign r) ric (rw_delta r) with
      | None => None
      | Some base => Some (mkQSec ric base (rw_lines r))
      end
  end.

(** The parser, table-dependent: [rawof] (table-independent) followed
    by [qsec_of_raw] against the given table. *)
Definition secof_at (rawof : bytes -> qraw -> Prop) (t : dqtable) (y : bytes) (s : qsec) : Prop :=
  exists r, rawof y r /\ qsec_of_raw t r = Some s.

(** It reads two numbers of the table and nothing else. *)
Theorem qsec_of_raw_dims t t' r :
  dq_max_capacity t = dq_max_capacity t' -> dq_inserted t = dq_inserted t' ->
  qsec_of_raw t r = qsec_of_raw t' r.
Proof. intros M I. unfold qsec_of_raw, max_entries. rewrite M, I. reflexivity. Qed.

(** And it does depend on them: one prefix, two Insert Counts, two
    Required Insert Counts (MaxEntries 2, encoded 2: 1 at an Insert
    Count of 1, 5 at 5). *)
Definition ex_raw : qraw := mkQRaw 2 false 0 [FDynamic false 0 None].
Definition ex_ta : dqtable := mkDQTable 64 64 [] 1 0.
Definition ex_tc : dqtable := mkDQTable 64 64 [] 5 0.

Theorem raw_depends_on_arrival :
  qsec_of_raw ex_ta ex_raw = Some (mkQSec 1 1 [FDynamic false 0 None]) /\
  qsec_of_raw ex_tc ex_raw = Some (mkQSec 5 5 [FDynamic false 0 None]).
Proof. split; vm_compute; reflexivity. Qed.

(** ** A decoder connection run with its history *)

(** The table in force while an event is processed: the one a section
    delivered by the event is decoded against. *)
Definition tin (c : qconn) (ev : qcev) : dqtable :=
  match ev with CInsert f => do_insert (qc_tbl c) f | _ => qc_tbl c end.

(** The arrival a section event records. *)
Definition arr (c : qconn) (ev : qcev) : list (nat * dqtable) :=
  match ev with CSection _ tag _ => [(tag, qc_tbl c)] | _ => [] end.

Section Hist.
  Variables (qpf : qprofile) (sget : nat -> option field) (promised : nat) (t : dqtable).

  (** [HRun evs c H A]: [evs] from [qc0 t] reach [c]; [H] lists the tables
      of the run in order, [A] the arrival table of every section. *)
  Inductive HRun : list qcev -> qconn -> list dqtable -> list (nat * dqtable) -> Prop :=
  | H0 : HRun [] (qc0 t) [t] []
  | HS evs c H A ev c' : HRun evs c H A -> qc_step qpf sget promised c ev = Some c' ->
      HRun (evs ++ [ev]) c' (H ++ [tin c ev; qc_tbl c']) (A ++ arr c ev).

  Lemma hrun_qc_run evs c H A : HRun evs c H A -> qc_run qpf sget promised (qc0 t) evs = Some c.
  Proof.
    induction 1 as [|evs c H A ev c' R IH S]; [reflexivity|].
    rewrite qc_run_app, IH. cbn. rewrite S. reflexivity.
  Qed.

  Lemma hrun_extend evs : forall pre c0 H A c,
    HRun pre c0 H A -> qc_run qpf sget promised c0 evs = Some c ->
    exists H' A', HRun (pre ++ evs) c H' A'.
  Proof.
    induction evs as [|ev evs IH]; intros pre c0 H A c R E; cbn in E.
    - injection E as <-. exists H, A. rewrite app_nil_r. exact R.
    - destruct (qc_step qpf sget promised c0 ev) as [c1|] eqn:S; [|discriminate E].
      destruct (IH _ _ _ _ _ (HS _ _ _ _ _ _ R S) E) as (H' & A' & R').
      exists H', A'. rewrite <- app_assoc in R'. exact R'.
  Qed.

  (** Every run of [QpackH3] has a history. *)
  Theorem qc_run_hrun evs c :
    qc_run qpf sget promised (qc0 t) evs = Some c -> exists H A, HRun evs c H A.
  Proof. intros E. exact (hrun_extend evs [] _ _ _ _ H0 E). Qed.

  Definition HInv (c : qconn) (H : list dqtable) (A : list (nat * dqtable)) : Prop :=
    qc_inv qpf sget c
    /\ In (qc_tbl c) H
    /\ (forall x, In x H -> tbl_later x (qc_tbl c))
    /\ map fst A = map (fun e => qp_tag (fst e)) (qc_secs c)
    /\ (forall tag ta, In (tag, ta) A -> In ta H)
    /\ (forall tag r, In (tag, r) (qc_res c) ->
          exists k s ta td, qp_tag k = tag /\ In (k, s) (qc_secs c) /\ In (tag, ta) A
            /\ In td H /\ tbl_later ta td /\ sc_ric s <= dq_inserted td /\ r = qdec_sec qpf sget td s).

  Lemma tin_later c ev c' : qc_step qpf sget promised c ev = Some c' ->
    tbl_later (qc_tbl c) (tin c ev) /\ tbl_later (tin c ev) (qc_tbl c').
  Proof.
    destruct ev as [sid tag s|f|v|n]; cbn [qc_step tin].
    - destruct (tag_used c tag); [discriminate|].
      destruct (qsch_step promised (qc_sch c) (QSection (qpend_of sid tag s))); [|discriminate].
      intros E. injection E as <-. split; [apply tbl_later_refl|apply ack_fresh_later].
    - destruct (insert_verdict (qc_tbl c) f); [discriminate|].
      destruct (qsch_step promised (qc_sch c) QInsert); [|discriminate].
      intros E. injection E as <-. split; [apply do_insert_later|apply ack_fresh_later].
    - destruct (set_capacity_verdict (qc_tbl c) v); [discriminate|].
      intros E. injection E as <-. split; [apply tbl_later_refl|apply do_set_capacity_later].
    - intros E. injection E as <-. split; [apply tbl_later_refl|apply do_acked_later].
  Qed.

  (** What a step adds to the results: decodings against [tin c ev] of
      sections registered by then. *)
  Lemma step_res c ev c' : qc_inv qpf sget c -> qc_step qpf sget promised c ev = Some c' ->
    exists fresh, qc_res c' = qc_res c ++ map (decode_now qpf sget (tin c ev) (qc_secs c')) fresh
      /\ (forall x, In x fresh -> find_sec (qc_secs c') x <> None)
      /\ (forall x, In x fresh -> qp_ric x <= dq_inserted (tin c ev)).
  Proof.
    intros (I1 & I2 & I3 & I4 & I5). destruct ev as [sid tag s|f|v|n]; cbn [qc_step tin].
    - destruct (tag_used c tag); [discriminate|].
      destruct (qsch_step promised (qc_sch c) (QSection (qpend_of sid tag s))) as [st'|] eqn:St; [|discriminate].
      intros E. injection E as <-.
      destruct (qsch_step_parts _ _ _ _ St) as (fresh & Dn & Pn & Rn & In').
      exists fresh. unfold fresh_of. rewrite Dn, skipn_length_app. cbn [qc_res qc_secs].
      split; [reflexivity|]. split.
      + intros x H. destruct (Pn x (or_introl H)) as [P|P].
        * apply find_sec_app. exact (I3 x P).
        * injection P as <-. apply find_sec_last.
      + intros x H. rewrite <- I1, <- In'. exact (Rn x H).
    - destruct (insert_verdict (qc_tbl c) f); [discriminate|].
      destruct (qsch_step promised (qc_sch c) QInsert) as [st'|] eqn:St; [|discriminate].
      intros E. injection E as <-.
      destruct (qsch_step_parts _ _ _ _ St) as (fresh & Dn & Pn & Rn & In').
      exists fresh. unfold fresh_of. rewrite Dn, skipn_length_app. cbn [qc_res qc_secs].
      split; [reflexivity|]. split.
      + intros x H. destruct (Pn x (or_introl H)) as [P|P]; [exact (I3 x P)|discriminate].
      + intros x H. pose proof (Rn x H) as R. rewrite In', I1 in R. exact R.
    - destruct (set_capacity_verdict (qc_tbl c) v); [discriminate|].
      intros E. injection E as <-. exists []. cbn. rewrite app_nil_r. split; [reflexivity|]. split; intros x [].
    - intros E. injection E as <-. exists []. cbn. rewrite app_nil_r. split; [reflexivity|]. split; intros x [].
  Qed.

  Lemma step_secs c ev c' : qc_step qpf sget promised c ev = Some c' ->
    qc_secs c' = qc_secs c ++ match ev with CSection sid tag s => [(qpend_of sid tag s, s)] | _ => [] end
    /\ match ev with CSection _ tag _ => tag_used c tag = false | _ => True end.
  Proof.
    destruct ev as [sid tag s|f|v|n]; cbn [qc_step].
    - destruct (tag_used c tag); [discriminate|].
      destruct (qsch_step promised (qc_sch c) (QSection (qpend_of sid tag s))); [|discriminate].
      intros E. injection E as <-. auto.
    - destruct (insert_verdict (qc_tbl c) f); [discriminate|].
      destruct (qsch_step promised (qc_sch c) QInsert); [|discriminate].
      intros E. injection E as <-. cbn. rewrite app_nil_r. auto.
    - destruct (set_capacity_verdict (qc_tbl c) v); [discriminate|].
      intros E. injection E as <-. cbn. rewrite app_nil_r. auto.
    - intros E. injection E as <-. cbn. rewrite app_nil_r. auto.
  Qed.

  Lemma arr_secs c ev c' : qc_step qpf sget promised c ev = Some c' ->
    map fst (arr c ev) = map (fun e => qp_tag (fst e))
      (match ev with CSection sid tag s => [(qpend_of sid tag s, s)] | _ => [] end).
  Proof. intros _. destruct ev; reflexivity. Qed.

  Theorem hrun_inv evs c H A : HRun evs c H A -> HInv c H A.
  Proof.
    induction 1 as [|evs c H A ev c' R IH S].
    - split; [apply qc0_inv|]. split; [left; reflexivity|]. split; [intros x [<-|[]]; apply tbl_later_refl|].
      split; [reflexivity|]. split; [intros tag ta []|]. intros tag r [].
    - destruct IH as (Q & Hc & Hl & Hm & Ha & Hr).
      destruct (tin_later _ _ _ S) as [L1 L2].
      destruct (step_secs _ _ _ S) as [Es Fr].
      destruct (step_res _ _ _ Q S) as (fresh & Er & Ff & Rf).
      pose proof (qc_step_inv _ _ _ _ _ _ Q S) as Q'.
      assert (InH : forall x, In x H -> In x (H ++ [tin c ev; qc_tbl c'])) by (intros x I; apply in_or_app; left; exact I).
      assert (Itin : In (tin c ev) (H ++ [tin c ev; qc_tbl c'])) by (apply in_or_app; right; left; reflexivity).
      (* every arrival table is at or before the table in force *)
      assert (Arr : forall tag ta, In (tag, ta) (A ++ arr c ev) ->
                 In ta (H ++ [tin c ev; qc_tbl c']) /\ tbl_later ta (tin c ev)).
      { intros tag ta I. apply in_app_or in I as [I|I].
        - pose proof (Ha _ _ I) as Ht. split; [exact (InH _ Ht)|]. exact (tbl_later_trans _ _ _ (Hl _ Ht) L1).
        - destruct ev; cbn in I; try contradiction. destruct I as [E|[]]. injection E as <- <-.
          split; [exact (InH _ Hc)|exact L1]. }
      split; [exact Q'|]. split; [apply in_or_app; right; right; left; reflexivity|].
      split.
      + intros x I. apply in_app_or in I as [I|[<-|[<-|[]]]].
        * exact (tbl_later_trans _ _ _ (Hl x I) (tbl_later_trans _ _ _ L1 L2)).
        * exact L2.
        * apply tbl_later_refl.
      + split; [rewrite Es, !map_app, Hm, (arr_secs _ _ _ S); reflexivity|].
        split; [intros tag ta I; exact (proj1 (Arr _ _ I))|].
        intros tag r I. rewrite Er in I. apply in_app_or in I as [I|I].
        * destruct (Hr _ _ I) as (k & s & ta & td & Tg & Is & Ia & Id & Lt & Ri & ->).
          exists k, s, ta, td. split; [exact Tg|]. split; [rewrite Es; apply in_or_app; left; exact Is|].
          split; [apply in_or_app; left; exact Ia|]. split; [exact (InH _ Id)|]. auto.
        * destruct (deliver_ok qpf sget (tin c ev) (qc_secs c') fresh Ff Rf (proj1 (proj2 Q')) tag r I)
            as (k & s & Tg & Is & Ri & ->).
          (* the section has an arrival entry *)
          assert (Ma : In tag (map fst (A ++ arr c ev))).
          { rewrite map_app, Hm, (arr_secs _ _ _ S), <- map_app, <- Es, <- Tg.
            apply in_map_iff. exists (k, s). auto. }
          apply in_map_iff in Ma as ([tg ta] & Etg & Ia). cbn in Etg. subst tg.
          exists k, s, ta, (tin c ev). split; [exact Tg|]. split; [exact Is|]. split; [exact Ia|].
          split; [exact Itin|]. split; [exact (proj2 (Arr _ _ Ia))|]. split; [exact Ri|reflexivity].
  Qed.

  (** The arrival record names one table per section. *)
  Theorem arrival_functional evs c H A tag ta1 ta2 :
    HRun evs c H A -> In (tag, ta1) A -> In (tag, ta2) A -> ta1 = ta2.
  Proof.
    intros R I1 I2. destruct (hrun_inv _ _ _ _ R) as (_ & _ & _ & Hm & _).
    pose proof (qc_tags_unique _ _ _ _ _ _ (hrun_qc_run _ _ _ _ R)) as U.
    rewrite map_map, <- Hm in U.
    assert (E : (tag, ta1) = (tag, ta2)) by exact (in_nodup_map_eq fst A _ _ U I1 I2 eq_refl).
    congruence.
  Qed.

  (** ** Content correspondence against the arrival table *)
  Definition ArrivalCorrespondence (secof : dqtable -> bytes -> qsec -> Prop) (A : list (nat * dqtable))
    (c : qconn) (sid ord : nat) (y : bytes) : Prop :=
    exists k s ta, sec_at c sid ord = Some (k, s) /\ In (qp_tag k, ta) A /\ secof ta y s.

  Theorem dq_conn_sound_arrival secof evs c H A sid ord y r :
    HRun evs c H A -> ArrivalCorrespondence secof A c sid ord y ->
    dq_conn sid c ord y = r -> r <> QdBlocked ->
    exists s ta td,
      secof ta y s                                  (** parsed against T_arrival *)
      /\ In ta H /\ In td H                         (** both in this run's history *)
      /\ tbl_later ta td /\ tbl_later td (qc_tbl c)  (** T_arrival ⊑ T_decode ⊑ T_current *)
      /\ sc_ric s <= dq_inserted td
      /\ r = qdec_sec qpf sget td s.                (** decoded against T_decode *)
  Proof.
    intros R (k & s & ta & E & Ia & Hs) D N.
    destruct (hrun_inv _ _ _ _ R) as ((_ & _ & _ & _ & _) & _ & Hl & _ & Ha & Hr).
    pose proof (qc_tags_unique _ _ _ _ _ _ (hrun_qc_run _ _ _ _ R)) as U. rewrite map_map in U.
    unfold dq_conn in D. rewrite sec_tags_at, E in D. cbn in D.
    destruct (res_of (qc_res c) (qp_tag k)) as [r'|] eqn:Rs; [|subst r; exfalso; apply N; reflexivity].
    subst r'. apply res_of_in in Rs.
    destruct (Hr _ _ Rs) as (k' & s' & ta' & td & Tg & Is' & Ia' & Id & Lt & Ri & ->).
    assert (Is : In (k, s) (qc_secs c)).
    { unfold sec_at in E. apply nth_error_In in E. apply filter_In in E. exact (proj1 E). }
    assert (Eq : (k', s') = (k, s)) by exact (in_nodup_map_eq (fun e => qp_tag (fst e)) _ _ _ U Is' Is Tg).
    injection Eq as -> ->.
    rewrite (arrival_functional _ _ _ _ _ _ _ R Ia Ia') in Hs.
    exists s, ta', td. split; [exact Hs|]. split; [exact (Ha _ _ Ia')|]. split; [exact Id|].
    split; [exact Lt|]. split; [exact (Hl _ Id)|]. split; [exact Ri|reflexivity].
  Qed.

  (** The old, table-free correspondence is the special case of a parser
      that ignores the table. *)
  Corollary dq_conn_sound_free (secof : bytes -> qsec -> Prop) evs c H A sid ord y r :
    HRun evs c H A -> ArrivalCorrespondence (fun _ => secof) A c sid ord y ->
    dq_conn sid c ord y = r -> r <> QdBlocked ->
    exists s td, secof y s /\ In td H /\ tbl_later td (qc_tbl c) /\ r = qdec_sec qpf sget td s.
  Proof.
    intros R C D N. destruct (dq_conn_sound_arrival _ _ _ _ _ _ _ _ _ R C D N) as (s & _ & td & Hs & _ & Id & _ & L & _ & E).
    exists s, td. auto.
  Qed.

  (** A section has an arrival entry, so an [ArrivalCorrespondence]
      reduces to the parser on the recorded arrival table. *)
  Lemma sec_has_arrival evs c H A sid ord k s :
    HRun evs c H A -> sec_at c sid ord = Some (k, s) -> exists ta, In (qp_tag k, ta) A /\ In ta H.
  Proof.
    intros R E. destruct (hrun_inv _ _ _ _ R) as (_ & _ & _ & Hm & Ha & _).
    assert (Is : In (k, s) (qc_secs c)).
    { unfold sec_at in E. apply nth_error_In in E. apply filter_In in E. exact (proj1 E). }
    assert (M : In (qp_tag k) (map fst A)) by (rewrite Hm; apply in_map_iff; exists (k, s); auto).
    apply in_map_iff in M as ([tg ta] & Etg & Ia). cbn in Etg. subst tg. exists ta. split; [exact Ia|exact (Ha _ _ Ia)].
  Qed.
End Hist.

(** ** Three different tables

    A section with Required Insert Count 1 arrives at an Insert Count of
    0 (it is blocked); an insertion unblocks it and it is decoded; then
    the encoder lowers the capacity.  The table at arrival, the table it
    was decoded against and the current table are pairwise different,
    and decoding against the arrival table would still be blocked. *)
Definition ex3_t : dqtable := mkDQTable 100 100 [] 0 0.
Definition ex3_s : qsec := mkQSec 1 1 [FDynamic false 0 None].
Definition ex3_f : field := ([x61], [x62]).
Definition ex3_evs : list qcev := [CSection 0 0 ex3_s; CInsert ex3_f; CCapacity 50].
Definition ex3_sget : nat -> option field := fun _ => None.

Fixpoint hrun_f qpf sget promised (c : qconn) (H : list dqtable) (A : list (nat * dqtable)) (evs : list qcev)
  : option (qconn * list dqtable * list (nat * dqtable)) :=
  match evs with
  | [] => Some (c, H, A)
  | ev :: evs' =>
      match qc_step qpf sget promised c ev with
      | Some c' => hrun_f qpf sget promised c' (H ++ [tin c ev; qc_tbl c']) (A ++ arr c ev) evs'
      | None => None
      end
  end.

Lemma hrun_f_sound qpf sget promised t evs : forall pre c H A c' H' A',
  HRun qpf sget promised t pre c H A -> hrun_f qpf sget promised c H A evs = Some (c', H', A') ->
  HRun qpf sget promised t (pre ++ evs) c' H' A'.
Proof.
  induction evs as [|ev evs IH]; intros pre c H A c' H' A' R E; cbn in E.
  - injection E as <- <- <-. rewrite app_nil_r. exact R.
  - destruct (qc_step qpf sget promised c ev) as [c1|] eqn:S; [|discriminate E].
    pose proof (IH _ _ _ _ _ _ _ (HS _ _ _ _ _ _ _ _ _ _ R S) E) as R'. rewrite <- app_assoc in R'. exact R'.
Qed.

Theorem three_tables_differ :
  exists c H A ta td,
    HRun q_impatient ex3_sget 1 ex3_t ex3_evs c H A
    /\ In (0, ta) A /\ In td H
    /\ dq_conn 0 c 0 [] = QdOk [ex3_f]
    /\ qdec_sec q_impatient ex3_sget td ex3_s = QdOk [ex3_f]
    /\ qdec_sec q_impatient ex3_sget ta ex3_s = QdBlocked
    /\ ta <> td /\ td <> qc_tbl c /\ ta <> qc_tbl c.
Proof.
  destruct (hrun_f q_impatient ex3_sget 1 (qc0 ex3_t) [ex3_t] [] ex3_evs) as [[[c H] A]|] eqn:E;
    [|vm_compute in E; discriminate E].
  pose proof (hrun_f_sound _ _ _ _ ex3_evs [] _ _ _ _ _ _ (H0 _ _ _ _) E) as R. cbn [app] in R.
  vm_compute in E. injection E as <- <- <-.
  eexists; eexists; eexists; exists ex3_t, (do_insert ex3_t ex3_f). split; [exact R|].
  split; [vm_compute; auto|]. split; [vm_compute; auto 10|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; discriminate|]. split; vm_compute; discriminate.
Qed.
