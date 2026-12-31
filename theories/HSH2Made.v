(** * HS688 to HS689 (file HSH2Made): the three levels on HTTP/2, and
      where the HTTP/2 verdict sits

    HS685 asked what the HTTP/2 joint execution gives about origin and
    found no registration of what a response was made for.  SD-2.1-B has
    since built one a layer below: [TRMade2] registers the source with
    [TRMade2.RMake] and files each response frame with [RSay], the client's
    use with [RTake], and [TRMade2.lift_run] says every [HFXH2Free.IRun]
    carries any source at all with the connection unchanged.  So HS686 and
    HS687 need nothing new, and this file does HS688 and HS689 on that
    layer:

    - [conn_of], [turn_on_conn], [part_on_conn]: what is read off the
      formal connection projection [TRMade2.conn] is settled by it;
    - [plus_split2]: SD 2.1's verdict here splits the same way as on
      HTTP/3 — the wire part of [TRMade2.desync_is] and attribution;
    - [astray_not_on_use2_g], [plus_not_on_use2_g]: neither is settled by
      the projection together with the client's use facts, on the
      [TRMade2.Grounded2] sub-domain, and so (by [HSSeen.settles_domain])
      not on the whole of it either.  The witnesses are SD-2.1-B's
      [TRMade2Ex.normal_fine] and [TRMade2Ex.other_seen]: one connection
      ([TRMade2Ex.two_c], the projection of HS642's two-stream exchange),
      the same [RTake] facts, two source tables, opposite verdicts;
    - [shape_wire]: HS685's coarser projection [HSH2Seen.wire_of] is a
      function of this one, so the negative results are not an artefact of
      dropping the reads: whoever knows [TRMade2.conn] knows [wire_of] too.

    HTTP/2 therefore lands where HTTP/3 landed, on the same four-way
    split, and by witnesses of its own. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals
  HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept HFXH2Into HFXH2Ex
  HSH2Origin HSH2Pair HSH2One HSH2Two HSH2Src HSH2Seen HSSeen
  TRCommon TRDesync TRFreeTwo TRFreeRun TRUnits TRUnits2 TRSpots TRMade2 TRTurn2 TRMade2Ex.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The two views of an SD-2.1-B execution *)

Definition R2Ran (t : list rev2) : Prop := exists s, RRun t s.
Definition R2Ran_g (t : list rev2) : Prop := exists s, RRun t s /\ Grounded2 t.

Definition Same_conn (t1 t2 : list rev2) : Prop := conn t1 = conn t2.
Definition Same_use2 (t1 t2 : list rev2) : Prop :=
  conn t1 = conn t2 /\ forall p n, Takes t1 p n <-> Takes t2 p n.

Definition On_conn (P : list rev2 -> Prop) : Prop := Settles R2Ran Same_conn P.
Definition On_use2 (P : list rev2 -> Prop) : Prop := Settles R2Ran Same_use2 P.
Definition On_conn_g (P : list rev2 -> Prop) : Prop := Settles R2Ran_g Same_conn P.
Definition On_use2_g (P : list rev2 -> Prop) : Prop := Settles R2Ran_g Same_use2 P.

Lemma g_in_r2 t : R2Ran_g t -> R2Ran t.
Proof. intros (s & R & _). exists s. exact R. Qed.

Lemma use2_is_finer (P : list rev2 -> Prop) : On_conn P -> On_use2 P.
Proof.
  intros S. refine (settles_domain _ _ _ _ (fun t H => H) _).
  refine (settles_finer R2Ran Same_conn Same_use2 P _ S).
  intros t1 t2 (E & _). exact E.
Qed.

(** ** HS688: what the projection settles *)

Lemma conn_of (Q : list iev -> Prop) : On_conn (fun t => Q (conn t)).
Proof.
  refine (view_settles R2Ran Same_conn conn _ Q _ _).
  - intros t1 t2 E. exact E.
  - intros t _. reflexivity.
Qed.

Definition Wire_part2 (c : list iev) : Prop :=
  Desync_u (wire_deeds c) (Took2 c) (Unsent2 c).

Theorem turn_on_conn : On_conn (fun t => In_turn2 (conn t)).
Proof. exact (conn_of In_turn2). Qed.

Theorem part_on_conn : On_conn (fun t => Wire_part2 (conn t)).
Proof. exact (conn_of Wire_part2). Qed.

(** The use facts are settled once they are given. *)
Theorem take_on_use2 p n : On_use2 (fun t => Takes t p n).
Proof. intros t1 t2 _ _ (_ & E). exact (E p n). Qed.

(** ** HS689: the verdict splits, and the second half is not on the record *)

Theorem plus_split2 t s : RRun t s ->
  (Desync_plus t <-> Wire_part2 (conn t) \/ Astray t).
Proof. intros R. rewrite (desync_is _ _ R). unfold Wire_part2. reflexivity. Qed.

(** SD-2.1-B's pair: one connection, the same use facts, two source
    tables, opposite verdicts. *)
Definition takes_of2 (t : list rev2) : list (nat * nat) :=
  flat_map (fun e => match e with RTake p n => [(p, n)] | _ => [] end) t.

Lemma takes_of2_in t p n : In (p, n) (takes_of2 t) <-> Takes t p n.
Proof.
  unfold Takes. induction t as [|[src|k e|e|q m] r IH]; cbn [takes_of2 flat_map app In].
  - split; [intros []|intros []].
  - split; [intros I; right; exact (proj1 IH I)
           |intros [E|I]; [discriminate E|exact (proj2 IH I)]].
  - split; [intros I; right; exact (proj1 IH I)
           |intros [E|I]; [discriminate E|exact (proj2 IH I)]].
  - split; [intros I; right; exact (proj1 IH I)
           |intros [E|I]; [discriminate E|exact (proj2 IH I)]].
  - split.
    + intros [E|I]; [injection E as E1 E2; subst; left; reflexivity
                    |right; exact (proj1 IH I)].
    + intros [E|I]; [injection E as E1 E2; subst; left; reflexivity
                    |right; exact (proj2 IH I)].
Qed.

Lemma normal_other_takes : takes_of2 normal = takes_of2 other.
Proof. vm_compute. reflexivity. Qed.

Lemma normal_other_use : Same_use2 normal other.
Proof.
  destruct normal_fine as ((_ & E1 & _) & _), other_seen as ((_ & E2 & _) & _).
  split; [now rewrite E1, E2|].
  intros p n. rewrite <- !takes_of2_in, normal_other_takes. reflexivity.
Qed.

Theorem astray_not_on_use2_g : ~ On_use2_g Astray.
Proof.
  intros S.
  destruct normal_fine as (((s1 & W1) & _ & A1 & _) & G1).
  destruct other_seen as (((s2 & W2) & _ & A2 & _) & G2).
  exact (A1 (proj2 (S normal other (ex_intro _ s1 (conj W1 G1))
                      (ex_intro _ s2 (conj W2 G2)) normal_other_use) A2)).
Qed.

Theorem astray_not_on_use2 : ~ On_use2 Astray.
Proof.
  intros S. exact (astray_not_on_use2_g
    (settles_domain R2Ran R2Ran_g Same_use2 _ g_in_r2 S)).
Qed.

Theorem plus_not_on_use2_g : ~ On_use2_g Desync_plus.
Proof.
  intros S.
  destruct normal_fine as (((s1 & W1) & _ & _ & D1 & _) & G1).
  destruct other_seen as (((s2 & W2) & _ & _ & D2 & _) & G2).
  exact (D1 (proj2 (S normal other (ex_intro _ s1 (conj W1 G1))
                      (ex_intro _ s2 (conj W2 G2)) normal_other_use) D2)).
Qed.

Theorem plus_not_on_use2 : ~ On_use2 Desync_plus.
Proof.
  intros S. exact (plus_not_on_use2_g
    (settles_domain R2Ran R2Ran_g Same_use2 _ g_in_r2 S)).
Qed.

(** The whole of the difference is attribution: on this pair the wire part
    is absent from both, as [TRMade2Ex.two_ends] gives for [two_c]. *)
Theorem two_part_free : ~ Wire_part2 two_c /\ ~ Astray normal /\ Astray other
  /\ Same_use2 normal other /\ Grounded2 normal /\ Grounded2 other.
Proof.
  destruct normal_fine as (((s1 & W1) & E1 & A1 & _) & G1).
  destruct other_seen as (((s2 & W2) & _ & A2 & _) & G2).
  destruct two_co as (C & _).
  assert (NW : ~ Wire_part2 (conn normal)) by (unfold Wire_part2; apply same_quiet; rewrite E1; exact C).
  split; [rewrite <- E1; exact NW|].
  split; [exact A1|]. split; [exact A2|].
  split; [exact normal_other_use|]. split; [exact G1|exact G2].
Qed.

(** ** HS685's projection is a function of this one *)

Definition on_iwire (e : iev) : bool :=
  match e with
  | ISay _ _ _ => true
  | IWrite _ _ => true
  | IArrive _ _ => true
  | _ => false
  end.

Lemma on_iwire_shape e : on_iwire (shape e) = on_wire e.
Proof. destruct e; reflexivity. Qed.

Theorem shape_wire h : map shape (wire_of h) = filter on_iwire (map shape h).
Proof.
  unfold wire_of. induction h as [|e r IH]; [reflexivity|].
  cbn [map filter]. rewrite <- on_iwire_shape. destruct (on_iwire (shape e)).
  - cbn [map]. now rewrite IH.
  - exact IH.
Qed.

(** ** The HTTP/2 table of HS683, now with its own witnesses *)

Theorem h2_levels :
  On_conn (fun t => In_turn2 (conn t))
  /\ On_conn (fun t => Wire_part2 (conn t))
  /\ (forall p n, On_use2 (fun t => Takes t p n))
  /\ ~ On_use2_g Astray /\ ~ On_use2_g Desync_plus
  /\ ~ On_use2 Astray /\ ~ On_use2 Desync_plus
  /\ (forall t s, RRun t s -> (Desync_plus t <-> Wire_part2 (conn t) \/ Astray t)).
Proof.
  split; [exact turn_on_conn|]. split; [exact part_on_conn|].
  split; [exact take_on_use2|]. split; [exact astray_not_on_use2_g|].
  split; [exact plus_not_on_use2_g|]. split; [exact astray_not_on_use2|].
  split; [exact plus_not_on_use2|exact plus_split2].
Qed.
