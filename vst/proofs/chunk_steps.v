(** * The C loop of [httpchunk_readwrite] against [CurlCore.chunk_run]

    The C decoder runs one [switch] per iteration of [while(blen)]; an
    iteration may leave the byte for the next one.  [CurlCore.chunk_run]
    groups those iterations by byte: [chunk_byte] runs [chunk_iter] until
    the byte is consumed or the decoder stops, with fuel 4.  The lemmas
    here let the VST proof follow the C loop one iteration at a time:
    after [u] consumed bytes and some iterations on the next byte [c],
    the C state [cur] and the outputs [acc] so far satisfy

      [chunk_byte hl s0 c = chunk_byte_go f hl cur c acc]  and  [mleft cur c <= f]

    where [s0] is the state [chunk_run] reaches on [u].  [mleft] bounds the
    iterations still to come on [c], so the fuel never runs out early:
    the C loop and the model agree on every byte. *)

From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes CurlCore.
Import ListNotations.

Section Steps.
Variable hl : nat.

Definition oout (o : chout) : list chout := match o with ONone => [] | _ => [o] end.

(** At most how many iterations the decoder still runs on [c] from [st]. *)
Definition mleft (st : chst) (c : byte) : nat :=
  match st with
  | ChHex _ => if isxdigit c then 1 else 2
  | ChTrailer [] => if isnewline c then 3 else 1
  | ChTrailer _ => if byte_eqb c LF then 2 else 1
  | ChTrailerPostCr => if byte_eqb c CR then 1 else 2
  | ChDone | ChFailed => 0
  | _ => 1
  end.

Lemma mleft_pos st c : stopped st = false -> 1 <= mleft st c.
Proof.
  destruct st as [h| | | |[|b t]| | | | |]; simpl; intros H; try discriminate;
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
Qed.

Lemma mleft_le st c : mleft st c <= 3.
Proof.
  destruct st as [h| | | |[|b t]| | | | |]; simpl;
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
Qed.

(** A step that leaves the byte goes to a stopped state or lowers [mleft]. *)
Lemma mleft_down st c st' o :
  stopped st = false -> chunk_iter hl st c = (st', false, o) ->
  stopped st' = false -> mleft st' c < mleft st c.
Proof.
  intros Hs Hi Hs'.
  assert (CRLF : byte_eqb CR LF = false) by reflexivity.
  destruct st as [h| | | |[|b t]| | | | |]; simpl in Hi |- *; try discriminate;
  repeat (match type of Hi with
          | context [if ?x then _ else _] => destruct x eqn:?
          | context [match ?x with _ => _ end] => destruct x eqn:?
          end);
  inversion Hi; subst; simpl in *; try discriminate;
  repeat match goal with H : ?x = _ |- context [?x] => rewrite H end; try lia.
  all: unfold isnewline in *; repeat match goal with H : byte_eqb _ _ = true |- _ =>
         apply byte_eqb_eq in H; subst end; simpl in *; try discriminate;
       repeat match goal with H : ?x = _ |- context [?x] => rewrite H end;
       repeat match goal with |- context [if ?x then _ else _] => destruct x eqn:? end;
       simpl in *; try discriminate; try lia.
Qed.

Lemma go_fuel f st c acc :
  stopped st = false -> mleft st c <= f ->
  exists f', f = S f' /\
    chunk_byte_go f hl st c acc =
      let '(st', used, o) := chunk_iter hl st c in
      let acc' := acc ++ oout o in
      if used then (st', acc') else chunk_byte_go f' hl st' c acc'.
Proof.
  intros Hs Hm. pose proof (mleft_pos st c Hs). destruct f as [|f']; [lia|]. exists f'. split; [reflexivity|].
  simpl. rewrite Hs. destruct (chunk_iter hl st c) as [[st' used] o].
  destruct o; simpl; rewrite ?app_nil_r; reflexivity.
Qed.

(** An iteration that leaves the byte. *)
Lemma mid_step f st c acc st' o :
  stopped st = false -> mleft st c <= f -> chunk_iter hl st c = (st', false, o) ->
  exists f', chunk_byte_go f hl st c acc = chunk_byte_go f' hl st' c (acc ++ oout o) /\
             (stopped st' = false -> mleft st' c <= f').
Proof.
  intros Hs Hm Hi. destruct (go_fuel f st c acc Hs Hm) as (f' & -> & E).
  exists f'. rewrite E, Hi. split; [reflexivity|].
  intros Hs'. pose proof (mleft_down st c st' o Hs Hi Hs'). lia.
Qed.

Lemma go_failed f c acc : chunk_byte_go f hl ChFailed c acc = (ChFailed, acc).
Proof. destruct f; reflexivity. Qed.

(** An iteration that fails. *)
Lemma fail_step f st c acc :
  stopped st = false -> mleft st c <= f -> chunk_iter hl st c = (ChFailed, false, ONone) ->
  chunk_byte_go f hl st c acc = (ChFailed, acc).
Proof.
  intros Hs Hm Hi. destruct (mid_step f st c acc ChFailed ONone Hs Hm Hi) as (f' & E & _).
  rewrite E, go_failed. simpl. rewrite app_nil_r. reflexivity.
Qed.

(** An iteration that consumes the byte. *)
Lemma used_step f st c acc st' o :
  stopped st = false -> mleft st c <= f -> chunk_iter hl st c = (st', true, o) ->
  chunk_byte_go f hl st c acc = (st', acc ++ oout o).
Proof.
  intros Hs Hm Hi. destruct (go_fuel f st c acc Hs Hm) as (f' & -> & E). rewrite E, Hi. reflexivity.
Qed.

(** ** [chunk_run] on a prefix *)

Lemma run_app st u v s o :
  chunk_run hl st u = (s, o, []) ->
  chunk_run hl st (u ++ v) =
    let '(s', o', r) := chunk_run hl s v in (s', o ++ o', r).
Proof.
  revert st o. induction u as [|c u IH]; intros st o H.
  - simpl in H. inversion H; subst. simpl. destruct (chunk_run hl s v) as [[a b] r]. reflexivity.
  - simpl in H |- *. destruct (stopped st) eqn:Hs; [inversion H|].
    destruct (chunk_byte hl st c) as [st1 o1].
    destruct (chunk_run hl st1 u) as [[st2 o2] r2] eqn:E. inversion H; subst.
    rewrite (IH st1 o2 E). destruct (chunk_run hl s v) as [[a b] r]. rewrite app_assoc. reflexivity.
Qed.

Lemma run_one st c :
  stopped st = false -> chunk_run hl st [c] = (fst (chunk_byte hl st c), snd (chunk_byte hl st c), []).
Proof.
  intros Hs. simpl. rewrite Hs. destruct (chunk_byte hl st c) as [a b].
  simpl. rewrite app_nil_r. reflexivity.
Qed.

(** The loop invariant: [u] consumed, then iterations on [c]. *)
Definition at_byte (s0 : chst) (c : byte) (cur : chst) (acc : list chout) : Prop :=
  exists f, chunk_byte hl s0 c = chunk_byte_go f hl cur c acc /\ mleft cur c <= f.

Lemma at_byte_start s0 c : at_byte s0 c s0 [].
Proof. exists 4. split; [reflexivity|]. pose proof (mleft_le s0 c). lia. Qed.

Lemma at_byte_mid s0 c cur acc cur' o :
  at_byte s0 c cur acc -> stopped cur = false -> stopped cur' = false ->
  chunk_iter hl cur c = (cur', false, o) -> at_byte s0 c cur' (acc ++ oout o).
Proof.
  intros (f & E & Hm) Hs Hs' Hi. destruct (mid_step f cur c acc cur' o Hs Hm Hi) as (f' & E' & H').
  exists f'. rewrite E, E'. auto.
Qed.

Lemma at_byte_used st u s0 os0 c cur acc cur' o :
  chunk_run hl st u = (s0, os0, []) -> stopped s0 = false ->
  at_byte s0 c cur acc -> stopped cur = false ->
  chunk_iter hl cur c = (cur', true, o) ->
  chunk_run hl st (u ++ [c]) = (cur', os0 ++ acc ++ oout o, []).
Proof.
  intros Hr Hs0 (f & E & Hm) Hs Hi. rewrite (run_app _ _ _ _ _ Hr), (run_one _ _ Hs0), E.
  rewrite (used_step _ _ _ _ _ _ Hs Hm Hi). reflexivity.
Qed.

Lemma at_byte_fail st u s0 os0 c v cur acc :
  chunk_run hl st u = (s0, os0, []) -> stopped s0 = false ->
  at_byte s0 c cur acc -> stopped cur = false ->
  chunk_iter hl cur c = (ChFailed, false, ONone) ->
  fst (chunk_run hl st (u ++ c :: v)) = (ChFailed, os0 ++ acc).
Proof.
  intros Hr Hs0 (f & E & Hm) Hs Hi. rewrite (run_app _ _ _ _ _ Hr). simpl. rewrite Hs0.
  rewrite E, (fail_step _ _ _ _ Hs Hm Hi). destruct v; simpl; rewrite ?app_nil_r; reflexivity.
Qed.

Lemma run_done_tail v : chunk_run hl ChDone v = (ChDone, [], v).
Proof. destruct v; reflexivity. Qed.

Lemma at_byte_done st u s0 os0 c v cur acc :
  chunk_run hl st u = (s0, os0, []) -> stopped s0 = false ->
  at_byte s0 c cur acc -> stopped cur = false ->
  chunk_iter hl cur c = (ChDone, true, ONone) ->
  chunk_run hl st (u ++ c :: v) = (ChDone, os0 ++ acc, v).
Proof.
  intros Hr Hs0 Hb Hs Hi.
  replace (u ++ c :: v) with ((u ++ [c]) ++ v) by (rewrite <- app_assoc; reflexivity).
  rewrite (run_app _ _ _ _ _ (at_byte_used _ _ _ _ _ _ _ _ _ Hr Hs0 Hb Hs Hi)), run_done_tail.
  simpl. rewrite !app_nil_r. reflexivity.
Qed.

(** A run of chunk data. *)
Lemma run_data d x :
  (1 <= length x)%nat -> (N.of_nat (length x) <= d)%N ->
  chunk_run hl (ChData d) x =
    (if (N.of_nat (length x) =? d)%N then ChPostLf else ChData (d - N.of_nat (length x)),
     map OData x, []).
Proof.
  revert d. induction x as [|c x IH]; intros d H1 H2; simpl in *; [lia|].
  unfold chunk_byte. simpl.
  destruct (d =? 1)%N eqn:E1.
  - apply N.eqb_eq in E1. subst. destruct x; [reflexivity|]. simpl in H2. lia.
  - destruct x as [|c' x].
    + assert (E' : (1 =? d)%N = false) by (rewrite N.eqb_sym; exact E1).
      simpl in E' |- *. rewrite E'. reflexivity.
    + rewrite (IH (d - 1)%N) by (simpl in *; lia).
      replace (N.of_nat (length (c' :: x)) =? d - 1)%N with (N.of_nat (S (length (c' :: x))) =? d)%N
        by (apply eq_iff_eq_true; rewrite !N.eqb_eq; simpl in *; lia).
      replace (d - 1 - N.of_nat (length (c' :: x)))%N with (d - N.of_nat (S (length (c' :: x))))%N
        by (simpl in *; lia).
      reflexivity.
Qed.

End Steps.
