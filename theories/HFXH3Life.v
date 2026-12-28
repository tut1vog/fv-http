(** * HF-X-VI, HFX57 and HFX58 (file HFXH3Life): waiting, refusing, and
      the end of a stream
    - [wait_iff], [wait_resolves]: a section waits exactly while the
      decoder has fewer insertions than its Required Insert Count, and once
      the decoder has read enough of the same instructions it waits no
      more.  Waiting is neither a refusal nor a reading;
    - [Justified3], [one_reason3]: why a reader may give up, from its own
      state and the octets it has: no unit can ever be read there, its own
      limits, an instruction its table cannot take, a field block its table
      cannot parse.  At most one holds of the same octets;
    - [lanes_quiet]: ending, abandoning or stopping a stream, and the
      transport, change neither end's QPACK state;
    - [table_of_reads]: the table a reader decodes with is built from every
      instruction it has read, whatever has become of the request streams;
    - [cancel_owed]: when a decoder with a dynamic table abandons a stream,
      it owes the encoder a Stream Cancellation, which it writes on its
      decoder stream in order: the stream is gone, the duty is not;
    - [abandon_forgets]: after that no section of the stream is pending;
    - [frames_keep]: a frame other than HEADERS (GOAWAY among them) does
      not change what the reader holds. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFXH3Free HFXH3Units HFXH3Table HFXH3Plays.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Waiting *)
Theorem wait_iff tb policy s : decode_section tb policy s = Wait <-> inserted tb < ric s.
Proof.
  unfold decode_section. destruct (inserted tb <? ric s) eqn:L.
  - apply Nat.ltb_lt in L. split; auto.
  - apply Nat.ltb_ge in L. split; [|lia]. destruct (_ || _); [discriminate|]. destruct (expand _ _ _); discriminate.
Qed.

Theorem wait_resolves m cs ds D D' policy s : Built (start m) cs D -> Built (start m) (cs ++ ds) D' ->
  decode_section D policy s = Wait -> ric s <= count_ins (cs ++ ds) -> decode_section D' policy s <> Wait.
Proof.
  intros B B' W L E. apply wait_iff in E. rewrite (built_count _ _ _ B') in E. lia.
Qed.

(** ** Why a reader gives up *)
(** [x]: what has come of a lane of the other end and is not yet read;
    [k]: its kind as the reader holds it. *)
Inductive Justified3 (p : limits) (i : inst) (sid : nat) (k : lk) (x : bytes) : refusal -> Prop :=
| J3_unit : (forall y, read_unit unlimited k (x ++ y) = None) -> Justified3 p i sid k x NoUnit
| J3_much u r : read_unit unlimited k x = Some (u, r) -> read_unit p k x = None -> Justified3 p i sid k x TooMuch
| J3_table c r : read_unit p k x = Some (UIns c, r) -> apply_instruction (resident_table (i_dec i)) c = None -> Justified3 p i sid k x NoTable
| J3_fields b r : read_unit p k x = Some (UFrame (FHeaders b), r) -> parse_section p (resident_table (i_dec i)) sid b = None -> Justified3 p i sid k x NoFields.

Theorem one_reason3 p i sid k x a b : Justified3 p i sid k x a -> Justified3 p i sid k x b -> a = b.
Proof.
  assert (F : forall u r, read_unit p k x = Some (u, r) -> read_unit unlimited k x = Some (u, r)) by (intros u r H; exact (free_unit p k x _ H)).
  intros A B. destruct A as [U|u r Ru Rp|c r Rc Ac|b0 r Rb Pb]; destruct B as [U'|u' r' Ru' Rp'|c' r' Rc' Ac'|b1 r' Rb' Pb']; try reflexivity; exfalso.
  all: try (specialize (U []); rewrite app_nil_r in U).
  all: try (specialize (U' []); rewrite app_nil_r in U').
  all: try congruence.
  all: try (pose proof (F _ _ Rc); congruence).
  all: try (pose proof (F _ _ Rb); congruence).
  all: try (pose proof (F _ _ Rc'); congruence).
  all: try (pose proof (F _ _ Rb'); congruence).
Qed.

(** ** The end of a stream *)
Definition lane_event (e : xev) : bool :=
  match e with XArrive _ _ _ | XFin _ _ | XReset _ _ | XStop _ _ => true | _ => false end.

Theorem lanes_quiet p q m b w t o i e : lane_event e = true ->
  (Out p q m b w t o -> Out p q m b w (t ++ [e]) o) /\ (In_ p q m b w t i -> In_ p q m b w (t ++ [e]) i).
Proof. intros L. destruct e; try discriminate; split; intros H; first [apply Ou_else | apply In_else]; auto. Qed.

Theorem table_of_reads p q m b w t i : In_ p q m b w t i -> Built (start m) (heard_ins w t) (resident_table (i_dec i)).
Proof. intros H. exact (ii_built _ _ _ _ _ (in_inv _ _ _ _ _ _ _ H)). Qed.

Lemma in_last_abandon p q m b w t id f j i' : In_ p q m b w (t ++ [XDec w (Abandon id f) j]) i' ->
  exists i d', In_ p q m b w t i /\ decoder_step (i_dec i) (Abandon id f) d' /\ i_owe i' = i_owe i ++ owed f /\
    i_src i' = filter (fun x => negb (stream (fst x) =? id)) (i_src i).
Proof.
  intros H. remember (t ++ [XDec w (Abandon id f) j]) as tt eqn:Et. destruct H;
    try (destruct t; discriminate); apply app_inj_tail in Et as [<- Ee]; try discriminate Ee.
  - injection Ee; intros; subst. eauto 8.
  - subst. match goal with Q : quiet _ _ = true |- _ => cbn in Q; rewrite same_side_refl in Q; discriminate Q end.
Qed.

Theorem cancel_owed p q m b w t id f j i' : In_ p q m b w (t ++ [XDec w (Abandon id f) j]) i' ->
  exists i, In_ p q m b w t i /\ (0 < maximum (resident_table (i_dec i)) -> f = Some (Cancel id) /\ i_owe i' = i_owe i ++ [Cancel id]).
Proof.
  intros H. destruct (in_last_abandon _ _ _ _ _ _ _ _ _ _ H) as [i [d' [I [D [O _]]]]]. exists i. split; [exact I|]. intros M.
  pose proof (mandatory_cancel _ _ _ _ D M) as ->. split; [reflexivity|exact O].
Qed.

Theorem abandon_forgets p q m b w t id f j i' : In_ p q m b w (t ++ [XDec w (Abandon id f) j]) i' ->
  forall s k, List.In (s, k) (i_src i') -> stream s <> id.
Proof.
  intros H s k Y. destruct (in_last_abandon _ _ _ _ _ _ _ _ _ _ H) as [i [d' [_ [_ [_ S]]]]]. rewrite S in Y.
  apply filter_In in Y as [_ N]. cbn in N. apply negb_true_iff, Nat.eqb_neq in N. exact N.
Qed.

Theorem frames_keep p q m b w t sid txt f i' : not_headers f = true -> In_ p q m b w (t ++ [XRead w sid txt (UFrame f)]) i' -> In_ p q m b w t i'.
Proof.
  intros N H. remember (t ++ [XRead w sid txt (UFrame f)]) as tt eqn:Et. destruct H;
    try (destruct t; discriminate); apply app_inj_tail in Et as [<- Ee]; try discriminate Ee.
  - injection Ee; intros; subst. discriminate N.
  - assumption.
  - subst. match goal with Q : quiet _ _ = true |- _ => cbn in Q; rewrite same_side_refl in Q; discriminate Q end.
Qed.

(** ** The target statement *)
(** [Consistent3 w t]: on every lane the units the other end has read are
    the first units [w] has written there, and every field section the
    other end has decoded on a request stream has the fields [w] meant by
    the HEADERS frame it came from. *)
Definition Consistent3 (w : side) (t : list xev) : Prop :=
  (forall sid, heard (opposite w) sid t = firstn (length (heard (opposite w) sid t)) (said w sid t)) /\
  (forall t1 t2 s fs f j, t = t1 ++ XDec (opposite w) (Deliver s fs f) j :: t2 ->
    exists txt blk, nth_error (sayings w (stream s) t) j = Some (txt, UFrame (FHeaders blk), Some fs)).

(** [XRun] is the independent execution and holds the transport contract
    (each stream's octets arrive in order, without loss, and only after
    they are written); the two parts are played with limits and sizes of
    their own, the same largest table capacity, and the count window. *)
Theorem consistent3 t st w p1 q1 m b1 o p2 q2 b2 i : XRun t st -> Out p1 q1 m b1 w t o -> In_ p2 q2 m b2 (opposite w) t i ->
  CountWindow m w t -> Consistent3 w t.
Proof.
  intros R O I W. split.
  - exact (units_agree t st w _ _ _ _ o _ _ _ _ i R O I).
  - exact (fields_agree t st w _ _ _ _ o _ _ _ i R O I W).
Qed.
