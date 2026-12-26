(** A sender really does evict on each local reduction. The receiver
    applies only the transmitted signals, then the same marked fields. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From FvHttp Require Import Bytes HFHpackWire HFHpackTable HFHpack HFHpackLimits
  HFH2Compression.
Import ListNotations.
Local Open Scope N_scope.

Lemma fit_twice rows : forall a b, fit b (fit a rows) = fit (N.min a b) rows.
Proof.
  induction rows as [|f tail IH]; intros a b; [reflexivity|].
  cbn [fit]. destruct (cost f <=? a) eqn:A.
  - apply N.leb_le in A. cbn [fit]. destruct (cost f <=? b) eqn:B.
    + apply N.leb_le in B.
      rewrite (proj2 (N.leb_le (cost f) (N.min a b)) ltac:(lia)).
      rewrite IH. f_equal. f_equal. lia.
    + apply N.leb_gt in B.
      rewrite (proj2 (N.leb_gt (cost f) (N.min a b)) ltac:(lia)). reflexivity.
  - apply N.leb_gt in A.
    rewrite (proj2 (N.leb_gt (cost f) (N.min a b)) ltac:(lia)). reflexivity.
Qed.

Fixpoint resize_all t ns :=
  match ns with [] => t | n::tail => resize_all (resize n t) tail end.

Lemma nonempty_last (n : N) ns (x y : N) : last (n :: ns) x = last (n :: ns) y.
Proof. revert n. induction ns; intros n; [reflexivity|apply IHns]. Qed.

Lemma minimum_last ns : forall k, fold_left N.min ns k <= last ns k.
Proof.
  induction ns as [|n tail IH]; intros k; [cbn; lia|].
  cbn [fold_left]. specialize (IH (N.min k n)).
  destruct tail; [cbn; lia|]. rewrite (nonempty_last n0 tail _ k) in IH. exact IH.
Qed.

Lemma between_blocks rows ns : forall k a,
  resize_all (Table k (fit a rows)) ns =
  Table (last ns k) (fit (fold_left N.min ns a) rows).
Proof.
  induction ns as [|n tail IH]; intros k a; [reflexivity|].
  cbn [resize_all fold_left]. unfold resize. cbn [entries]. rewrite fit_twice, IH.
  destruct tail; [reflexivity|]. rewrite (nonempty_last n0 tail n k). reflexivity.
Qed.

Lemma two_signals t n ns :
  resize_all t (n::ns) =
  resize_all t [fold_left N.min ns n; last ns n].
Proof.
  cbn [resize_all]. unfold resize. cbn [entries]. rewrite between_blocks, fit_twice.
  rewrite N.min_l by apply minimum_last. reflexivity.
Qed.

Theorem same_eviction m updates wire t :
  scheduled m updates wire -> resize_all t updates = resize_all t wire.
Proof.
  intros [_ [->|[a [b [tail [-> ->]]]]]].
  - destruct updates as [|n ns]; [reflexivity|].
    cbn [signals]. destruct (N.eqb _ _) eqn:E; [|apply two_signals].
    apply N.eqb_eq in E. cbn [resize_all]. unfold resize. rewrite between_blocks, E. reflexivity.
  - apply two_signals.
Qed.

Fixpoint insert_all t fs :=
  match fs with [] => t | f::tail => insert_all (apply_field f t) tail end.

Lemma parse_replay fuel p maximum : forall first t x r,
  parse fuel p maximum first t x = Some r ->
  (first = false -> changes r = []) /\
  final r = insert_all (resize_all t (changes r)) (fields r).
Proof.
  induction fuel as [|n IH]; intros start t [|h xs] r H;
    try (injection H as <-; split; reflexivity); [discriminate|].
  cbn [parse] in H. destruct (update h).
  - destruct start; [|discriminate].
    destruct (integer _ _ _) as [[k y]|]; [|discriminate].
    destruct (k <=? maximum); [|discriminate].
    destruct (parse _ _ _ _ _ _) as [s|] eqn:E; [|discriminate].
    injection H as <-. split; [discriminate|]. exact (proj2 (IH _ _ _ _ E)).
  - destruct (read_field _ _ _ _) as [[f y]|]; [|discriminate].
    destruct (parse _ _ _ _ _ _) as [s|] eqn:E; [|discriminate].
    injection H as <-. destruct (IH _ _ _ _ E) as [C F].
    specialize (C eq_refl). cbn [prepend_field changes fields final].
    rewrite C in F |- *. auto.
Qed.

Theorem encode_replay c history fs x r :
  encode c history fs x r ->
  final r = insert_all (resize_all (current c) (map fst history)) (fields r).
Proof.
  intros [_ [R [S _]]]. rewrite (same_eviction _ _ _ _ S).
  unfold receive in R. destruct (parse _ _ _ _ _ _) as [v|] eqn:E; [|discriminate].
  destruct (obeys _ _); [|discriminate]. injection R as <-.
  exact (proj2 (parse_replay _ _ _ _ _ _ _ E)).
Qed.

Theorem peer_state p c history fs x sent got :
  encode c history fs x sent -> accepts p c x got ->
  fields got = fields sent /\
  current (next c got) =
    insert_all (resize_all (current c) (map fst history)) (fields sent).
Proof.
  intros H [_ G]. apply received_unlimited in G.
  rewrite (proj1 (proj2 H)) in G. injection G as <-.
  split; [reflexivity|]. exact (encode_replay _ _ _ _ _ H).
Qed.

(** One interval between field blocks. Each settings event supplies
    the new effective ceiling and a local selection, which may stay
    unchanged. The selected table changes immediately. *)
Inductive decision := Local (size : N) | Confirmed (maximum size : N).
Definition effective c event :=
  match event with Local _ => c | Confirmed m _ => acknowledge c m end.
Definition selected event :=
  match event with Local k | Confirmed _ k => k end.

Inductive choices (initial_context : context) :
  list decision -> context -> table -> list (N*N) -> Prop :=
| idle : choices initial_context [] initial_context (current initial_context) []
| choose events c t log event c' k :
    choices initial_context events c t log ->
    c' = effective c event -> k = selected event -> k <= ceiling c' ->
    choices initial_context (events ++ [event]) c' (resize k t)
      (if k =? capacity t then log else log ++ [(k,ceiling c')]).

Lemma resize_snoc ns t k :
  resize_all t (ns ++ [k]) = resize k (resize_all t ns).
Proof. revert t. induction ns; intros t; [reflexivity|apply IHns]. Qed.

Theorem choices_valid initial_context events c t log :
  fits (current initial_context) ->
  choices initial_context events c t log ->
  fits t /\ current c = current initial_context /\
  t = resize_all (current c) (map fst log) /\
  Forall (fun kv => fst kv <= snd kv) log.
Proof.
  intros F H. induction H as [|events c t log event c' k C IH E K B].
  - repeat split; auto.
  - destruct IH as [T [R [A L]]].
    assert (U : current c' = current c) by (subst c'; destruct event; reflexivity).
    rewrite U. split; [apply resize_fits|]. split; [assumption|].
    destruct (k =? capacity t) eqn:Q.
    + apply N.eqb_eq in Q. rewrite Q, <- A. split; [|assumption].
      unfold resize. rewrite no_unneeded_eviction by exact T. destruct t. reflexivity.
    + rewrite map_app. cbn [map fst]. rewrite resize_snoc, <- A.
      split; [reflexivity|]. apply Forall_app. split; [assumption|].
      constructor; [exact B|constructor].
Qed.

Definition send initial_context events c t fs x r :=
  exists log, choices initial_context events c t log /\ encode c log fs x r.

Theorem synchronized initial_context events c t fs x r p got :
  fits (current initial_context) ->
  send initial_context events c t fs x r ->
  accepts p c x got ->
  plain got = fs /\ final got = insert_all t (fields r).
Proof.
  intros F [log [C E]] G.
  destruct (choices_valid _ _ _ _ _ F C) as [_ [_ [R _]]].
  split; [exact (proj1 (transmit _ _ _ _ _ _ _ E G))|].
  rewrite R. exact (proj2 (peer_state _ _ _ _ _ _ _ E G)).
Qed.

Example clamp_restore :
  send HFHpack.initial [Confirmed 0 0; Confirmed 64 64]
    (acknowledge (acknowledge HFHpack.initial 0) 64)
    (Table 64 []) [] [x20;x3f;x21] (Done (Table 64 []) [0;64] []).
Proof.
  exists [(0,0);(64,64)]. split.
  - refine (choose _ [Confirmed 0 0] (acknowledge HFHpack.initial 0)
      (Table 0 []) [(0,0)] (Confirmed 64 64) _ 64 _ eq_refl eq_refl _).
    + refine (choose _ [] HFHpack.initial empty [] (Confirmed 0 0) _ 0 (idle _) eq_refl eq_refl _).
      apply N.le_refl.
    + apply N.le_refl.
  - repeat split; try reflexivity; try (repeat constructor; cbn; lia).
Qed.
