(** * HF-X-V, HFX45, HFX46 and HFX48 (file HFXH2Tables): the sizes of the
      header tables, and when a frame may be refused

    SETTINGS_HEADER_TABLE_SIZE is said by the end that will read the field
    blocks, and holds from the acknowledgement on that comes back among
    them (RFC 9113 §4.3.1, §6.5.3).  So the size at the n-th
    acknowledgement is known to both ends: it is what the first n SETTINGS
    frames of the other direction say.

    - [size_after]: that size, by HF's own reading of the parameters;
    - [Sized]: an end applies it there, and only there.  The end that
      writes the blocks takes it from the SETTINGS frames that it has read,
      the one that reads them from those that it has said;
    - [same_sizes]: with this on both sides the two decoders are the same
      at the same frame: table, size allowed, and size that is still owed;
    - [next_frame]: so the next frame that was said is one that the reader
      can take too, but for its own limits on numbers and strings
      ([only_limits]).  Without it a reader may refuse a field block, and
      still never misreads one ([HFXH2Free.consistent]). *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFH2ControlSettings HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free.
From FvHttp Require HFH2Frames HFH2Envelope HFHpack HFH2Compression.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".
Local Abbreviation Free := HFHpack.arbitrary.

(** ** The size at an acknowledgement *)
Definition is_settings (p : piece) : bool := (HFH2Envelope.kind (pc_head p) =? 4)%Z.
Definition is_ack (p : piece) : bool := is_settings p && HFH2Envelope.ack (pc_head p).
Definition settings_in (l : list piece) : list bytes := map pc_load (filter (fun p => is_settings p && negb (is_ack p)) l).
Definition acks_in (l : list piece) : nat := length (filter is_ack l).
(** The values said by [who] after one more SETTINGS frame. *)
Definition apply_one who (v : values) (pl : bytes) : values :=
  match parameters pl with Some ps => match apply_all who (State v []) ps with Applied t => HFH2ControlSettings.peer t | _ => v end | None => v end.
Definition size_after who (pls : list bytes) : N := HFH2Compression.limit (fold_left (apply_one who) pls defaults).
(** The sizes in [recs], of frames that go to [who], are those of the
    SETTINGS frames [pls] of [who], each at its acknowledgement. *)
Definition Sized who (pls : list bytes) (recs : list frame_rec) : Prop :=
  forall n p k x, nth_error recs n = Some ((p, k), x) ->
    if is_ack p then acks_in (map piece_of (firstn n recs)) < length pls /\ k = Some (size_after who (firstn (S (acks_in (map piece_of (firstn n recs)))) pls)) else k = None.

(** ** The same decoder *)
Lemma same_step p1 p2 pc k c d x d' x' : understand p1 pc k c = Some (d, x) -> understand p2 pc k c = Some (d', x') -> x = x' /\ d = d'.
Proof.
  intros U U'. assert (W : forall p e z, understand p pc k c = Some (e, z) -> understand Free pc k c = Some (e, z)).
  { intros p e z. unfold understand. destruct (HFH2Envelope.to_block _ _ _) as [|f]; [discriminate|].
    destruct f as [[|i] o l fr|[|i] l fr|[|i] e' pd pl|i]; destruct (snd c) as [q|]; cbn [HFH2Frames.step]; try discriminate; try (destruct (_ =? _); [|discriminate]); auto; unfold HFH2Frames.block; destruct l; auto.
    all: unfold HFHpack.decode; destruct (HFHpack.receive p _ _) as [r|] eqn:E; [|discriminate]; rewrite (HFH2Compression.received_unlimited _ _ _ _ E); auto. }
  apply W in U, U'. rewrite U in U'. injection U' as -> ->. auto.
Qed.
Theorem same_decoder p1 p2 : forall l c d, Decodes p1 l c -> Decodes p2 l d -> c = d.
Proof.
  induction l as [|r l IH] using rev_ind; intros c d D D'.
  - inversion D as [|? ? ? ? ? ? ? ? X]; [|apply app_eq_nil in X as [_ X]; discriminate X]. inversion D' as [|? ? ? ? ? ? ? ? X]; [reflexivity|apply app_eq_nil in X as [_ X]; discriminate X].
  - apply decodes_last in D as (b & D & U), D' as (b' & D' & U'). rewrite (IH _ _ D D') in U. exact (proj2 (same_step _ _ _ _ _ _ _ _ _ U U')).
Qed.
Lemma settings_app a b : settings_in (a ++ b) = settings_in a ++ settings_in b.
Proof. unfold settings_in. rewrite filter_app, map_app. reflexivity. Qed.
(** Sizes from more SETTINGS frames are the same where there were enough. *)
Lemma sized_more who pls more recs : Sized who pls recs -> Sized who (pls ++ more) recs.
Proof.
  intros S n p k x N. specialize (S _ _ _ _ N). destruct (is_ack p); [|exact S]. destruct S as [L ->]. split; [rewrite length_app; lia|]. rewrite firstn_app. replace (S _ - length pls) with 0 by lia. cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.
Lemma sized_only who pls : forall r1 r2, Sized who pls r1 -> Sized who pls r2 -> map piece_of r1 = firstn (length r1) (map piece_of r2) -> map snd r1 = firstn (length r1) (map snd r2) -> r1 = firstn (length r1) r2.
Proof.
  induction r1 as [|[[p k] x] r1 IH] using rev_ind; intros r2 S1 S2 P X; [reflexivity|].
  assert (N : nth_error (r1 ++ [(p, k, x)]) (length r1) = Some (p, k, x)) by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
  assert (L : length r1 < length r2) by (apply (f_equal (@length _)) in P; rewrite length_firstn, !length_map, length_app in P; cbn in P; lia).
  destruct (nth_error r2 (length r1)) as [[[q j] y]|] eqn:M; [|apply nth_error_None in M; lia].
  rewrite length_app in P, X |- *. cbn [length] in *. rewrite Nat.add_1_r in *.
  rewrite (firstn_snoc _ _ _ (map_nth_error piece_of _ _ M)), map_app in P. rewrite (firstn_snoc _ _ _ (map_nth_error snd _ _ M)), map_app in X. apply app_inj_tail in P as [P Pq]. apply app_inj_tail in X as [X Xy]. cbn in Pq, Xy. subst q y.
  assert (S1' : Sized who pls r1).
  { intros n p0 k0 x0 N0. assert (n < length r1) by (apply nth_error_Some; congruence). specialize (S1 n p0 k0 x0 ltac:(rewrite nth_error_app1 by assumption; exact N0)). rewrite firstn_app in S1. replace (n - length r1) with 0 in S1 by lia. cbn [firstn] in S1. rewrite app_nil_r in S1. exact S1. }
  pose proof (IH _ S1' S2 P X) as E. rewrite (firstn_snoc _ _ _ M), <- E. do 2 f_equal. specialize (S1 _ _ _ _ N). specialize (S2 _ _ _ _ M). rewrite firstn_app, Nat.sub_diag, firstn_all in S1. cbn [firstn] in S1. rewrite app_nil_r in S1. rewrite <- E in S2.
  destruct (is_ack p); [destruct S1 as [_ ->], S2 as [_ ->]|subst k j]; reflexivity.
Qed.
(** [who] reads what the other end says, with the sizes that each of them
    has from its own side. *)
Theorem same_sizes t s who p1 a r1 c1 p2 b r2 c2 p3 e r3 c3 p4 f r4 c4 : IRun t s ->
  Follows_ p1 a r1 (isaid (other who) t) c1 -> Follows_ p2 b r2 (iread who t) c2 ->                (* the frames to [who] *)
  Follows_ p3 e r3 (isaid who t) c3 -> Follows_ p4 f r4 (iread (other who) t) c4 ->                (* and from it *)
  Sized who (settings_in (map piece_of r4)) r1 -> Sized who (settings_in (map piece_of r3)) r2 ->
  r2 = firstn (length r2) r1 /\ exists d, Decodes p1 (firstn (length r2) r1) d /\ d = c2.
Proof.
  intros R A B C D Sa Sb. destruct (read_octets _ _ who R) as (z & E). destruct (read_octets _ _ (other who) R) as (z' & E'). rewrite other_other in E'.
  destruct (same_cuts _ _ _ _ _ _ _ _ _ _ _ B A E) as [Cut _]. destruct (same_cuts _ _ _ _ _ _ _ _ _ _ _ D C E') as [Cut' _].
  rewrite Cut' in Sa. rewrite <- (firstn_skipn (length r4) (map piece_of r3)), settings_app in Sb. apply (sized_more _ _ (settings_in (skipn (length r4) (map piece_of r3)))) in Sa.
  pose proof (sized_only _ _ _ _ Sb Sa Cut (same_prefix _ _ _ _ _ _ _ (fo_reads _ _ _ _ _ A) (fo_reads _ _ _ _ _ B) Cut)) as Q. split; [exact Q|].
  destruct (decodes_firstn _ _ _ (length r2) (fo_reads _ _ _ _ _ A)) as (d & Dd). exists d. split; [exact Dd|]. rewrite <- Q in Dd. exact (same_decoder _ _ _ _ _ Dd (fo_reads _ _ _ _ _ B)).
Qed.

(** ** The next frame *)
Lemma decodes_split pol r l2 : forall l1 c, Decodes pol (l1 ++ r :: l2) c -> exists b d, Decodes pol l1 b /\ understand pol (piece_of r) (snd (fst r)) b = Some (d, snd r).
Proof.
  induction l2 as [|q l2 IH] using rev_ind; intros l1 c D; [apply decodes_last in D as (b & D & U); eauto|]. change (l1 ++ r :: l2 ++ [q]) with (l1 ++ (r :: l2) ++ [q]) in D. rewrite app_assoc in D. apply decodes_last in D as (b & D & _). exact (IH _ _ D).
Qed.
Lemma understand_free pol p k c r : understand pol p k c = Some r -> understand Free p k c = Some r.
Proof.
  destruct r as [e z]. unfold understand. destruct (HFH2Envelope.to_block _ _ _) as [|f]; [discriminate|].
  destruct f as [[|i] o l fr|[|i] l fr|[|i] e' pd pl|i]; destruct (snd c) as [q|]; cbn [HFH2Frames.step]; try discriminate; try (destruct (_ =? _); [|discriminate]); auto; unfold HFH2Frames.block; destruct l; auto.
  all: unfold HFHpack.decode; destruct (HFHpack.receive pol _ _) as [q'|] eqn:E; [|discriminate]; rewrite (HFH2Compression.received_unlimited _ _ _ _ E); auto.
Qed.
(** The reader refuses the frame, and would not with larger limits of its
    own on numbers and strings. *)
Definition only_limits pol p k c : Prop := understand pol p k c = None /\ understand Free p k c <> None.
Theorem next_frame t s who p1 a r1 c1 p2 b r2 c2 p3 e r3 c3 p4 f r4 c4 pc k x : IRun t s ->
  Follows_ p1 a r1 (isaid (other who) t) c1 -> Follows_ p2 b r2 (iread who t) c2 -> Follows_ p3 e r3 (isaid who t) c3 -> Follows_ p4 f r4 (iread (other who) t) c4 ->
  Sized who (settings_in (map piece_of r4)) r1 -> Sized who (settings_in (map piece_of r3)) r2 ->
  nth_error r1 (length r2) = Some ((pc, k), x) ->
  (exists d, understand p2 pc k c2 = Some (d, x)) \/ only_limits p2 pc k c2.
Proof.
  intros R A B C D Sa Sb N. destruct (same_sizes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R A B C D Sa Sb) as (_ & d & Dd & <-).
  apply nth_error_split in N as (l1 & l2 & E & L). pose proof (fo_reads _ _ _ _ _ A) as Da. rewrite E in Da. apply decodes_split in Da as (b0 & d0 & D0 & U). cbn in U.
  rewrite E, firstn_app, L, Nat.sub_diag, <- L, firstn_all in Dd. cbn [firstn] in Dd. rewrite app_nil_r in Dd. rewrite <- (same_decoder _ _ _ _ _ D0 Dd). apply understand_free in U.
  destruct (understand p2 pc k b0) as [[d1 y]|] eqn:V; [left|right; split; [exact V|congruence]]. apply understand_free in V. rewrite U in V. injection V as -> ->. eauto.
Qed.
