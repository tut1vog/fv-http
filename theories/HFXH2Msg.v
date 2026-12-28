(** * HF-X-IV, HFX34 and HFX35 (file HFXH2Msg): what a message on a stream
      is made of, and which one an end has read

    On an HTTP/1.1 connection a message is one interval of octets.  Here
    it is not: its frames stand among those of other streams.

    - [uinst]: a field section or the content of a DATA frame, with the
      frames that it came in, [u_from] to [u_to].  A field section may
      take several, HEADERS and CONTINUATIONs, and they stand together
      ([block_source]); a content is of one frame ([payload_source]);
    - [stream_units]: those of one stream, in the order of the stream.
      [parts]: the messages in them, interim responses first; so a message
      is known by its stream, its direction and its number there;
    - [body_source]: the content of a message is the concatenation of
      several intervals of the octets of the connection, one from each
      DATA frame;
    - the fields are no octets of the connection at all: they are what the
      block's octets decode to, with the table that all blocks before it
      have left, on any stream ([block_source]);
    - [kept_units], [Delivered]: what an end has read of a stream and
      kept.  It is a beginning of what the other end said on that stream,
      made of the same frames ([kept_said]), so a message read whole is
      the message of that number that was generated ([delivered_said]).
      This asks nothing of the table sizes that the two ends chose
      ([same_seen]), for [HFXH2Wire] has only executions in which a frame
      is read as it was said. *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Spec Response HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire.
From FvHttp Require HFH2Frames HFH2Envelope HFH2Message HFHpack.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".

Record uinst := mkUnit { u_from : nat; u_to : nat; u_sid : nat; u_item : item }.
(** The frame leaves its field block open. *)
Definition fragment (p : piece) : bool :=
  match HFH2Envelope.to_block true (pc_head p) (pc_load p) with inr (HFH2Frames.First _ _ false _) | inr (HFH2Frames.More _ false _) => true | _ => false end.
(** How many frames there are, the first of those that the open unit is
    made of, and the units that are complete. *)
Definition ustep (st : nat * nat * list uinst) (r : frame_rec) : nat * nat * list uinst :=
  let '(n, a, us) := st in match snd r with Some (i, y) => (S n, S n, us ++ [mkUnit a n i y]) | None => (S n, if fragment (piece_of r) then a else S n, us) end.
Definition uscan (l : list frame_rec) := fold_left ustep l (0, 0, []).
Definition uinsts (l : list frame_rec) : list uinst := snd (uscan l).
Lemma uscan_snoc l r : uscan (l ++ [r]) = ustep (uscan l) r.
Proof. unfold uscan. rewrite fold_left_app. reflexivity. Qed.
Lemma uscan_more l l' : exists us, uinsts (l ++ l') = uinsts l ++ us.
Proof.
  induction l' as [|r l' (us & IH)] using rev_ind; [exists []; rewrite !app_nil_r; reflexivity|]. rewrite app_assoc. unfold uinsts in *. rewrite uscan_snoc. destruct (uscan (l ++ l')) as [[n a] vs]. cbn [ustep snd] in *. subst vs.
  destruct (snd r) as [[i y]|]; cbn [snd]; [rewrite <- app_assoc|]; eexists; reflexivity.
Qed.
Lemma uscan_number l : fst (fst (uscan l)) = length l.
Proof. induction l as [|r l IH] using rev_ind; [reflexivity|]. rewrite uscan_snoc, length_app. destruct (uscan l) as [[n a] us]. unfold ustep. destruct (snd r) as [[i y]|]; cbn in *; lia. Qed.
Lemma carried_app a b : carried (a ++ b) = carried a ++ carried b.
Proof. apply flat_map_app. Qed.
Theorem uinsts_carried l : map (fun u => (u_sid u, u_item u)) (uinsts l) = carried l.
Proof.
  induction l as [|r l IH] using rev_ind; [reflexivity|]. rewrite carried_app, <- IH. unfold uinsts. rewrite uscan_snoc. destruct (uscan l) as [[n a] us]. unfold ustep, carried. cbn [snd flat_map].
  destruct (snd r) as [[i y]|]; cbn [snd]; [rewrite map_app; reflexivity|cbn; rewrite app_nil_r; reflexivity].
Qed.
Definition Order (l : list uinst) := ForallOrdPairs (fun u v => u_to u < u_from v) l.
Lemma fop_snoc {A : Type} (P : A -> A -> Prop) l x : ForallOrdPairs P l -> Forall (fun y => P y x) l -> ForallOrdPairs P (l ++ [x]).
Proof. induction 1 as [|y l F O IH]; intros H; [constructor; constructor|]. inversion H; subst. cbn [app]. constructor; [apply Forall_app; auto|auto]. Qed.
(** No two units share a frame, and they are in the order of the frames. *)
Theorem units_apart l : Order (uinsts l) /\ Forall (fun u => u_from u <= u_to u < length l) (uinsts l).
Proof.
  assert (H : Order (uinsts l) /\ Forall (fun u => u_from u <= u_to u /\ u_to u < snd (fst (uscan l))) (uinsts l) /\ snd (fst (uscan l)) <= length l).
  { induction l as [|r l (O & F & L)] using rev_ind; [repeat split; constructor|]. pose proof (uscan_number l) as Z. unfold uinsts in *. rewrite uscan_snoc, length_app. destruct (uscan l) as [[n a] us]. unfold ustep. cbn [snd fst length] in *. subst n.
    destruct (snd r) as [[i y]|]; cbn [fst snd].
    - split; [apply fop_snoc; [exact O|]; eapply Forall_impl; [|exact F]; cbn; tauto|]. split; [|lia]. apply Forall_app. split; [eapply Forall_impl; [|exact F]; cbn; intros u [H1 H2]; lia|constructor; [cbn; lia|constructor]].
    - split; [exact O|]. split; [eapply Forall_impl; [|exact F]; cbn; intros u [H1 H2]; destruct (fragment _); lia|destruct (fragment _); lia]. }
  destruct H as (O & F & L). split; [exact O|]. eapply Forall_impl; [|exact F]. cbn. intros u [H1 H2]. lia.
Qed.

(** ** What a unit is made of *)
Section Sources.
Variable pol : HFHpack.policy.
Variable limit : Z.
Local Abbreviation Decodes := (Decodes pol).
Local Abbreviation block_of p := (HFH2Envelope.to_block true (pc_head p) (pc_load p)).
Definition nth_piece (l : list frame_rec) n : option piece := option_map piece_of (nth_error l n).
(** Frames [a] to [b] are one field block of stream [i]: a frame that opens
    it and its CONTINUATIONs, with these octets. *)
Inductive Block_ (l : list frame_rec) (a i : nat) (op : HFH2Frames.opener) : nat -> bytes -> Prop :=
| Bl_first p last b : nth_piece l a = Some p -> block_of p = inr (HFH2Frames.First i op last b) -> Block_ l a i op a b
| Bl_more n p last b c : Block_ l a i op n b -> nth_piece l (S n) = Some p -> block_of p = inr (HFH2Frames.More i last c) -> Block_ l a i op (S n) (b ++ c).
Lemma nth_piece_more l l' n p : nth_piece l n = Some p -> nth_piece (l ++ l') n = Some p.
Proof. unfold nth_piece. intros N. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. intros E. rewrite E in N. discriminate N. Qed.
Lemma block_grows l l' a i op n b : Block_ l a i op n b -> Block_ (l ++ l') a i op n b.
Proof. induction 1; [eapply Bl_first|eapply Bl_more]; eauto using nth_piece_more. Qed.
Lemma nth_piece_end l r : nth_piece (l ++ [r]) (length l) = Some (piece_of r).
Proof. unfold nth_piece. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.
Definition Sourced l (u : uinst) : Prop :=
  match u_item u with
  | Msg (HFH2Frames.Fields op fs) => exists b c0 c1, Block_ l (u_from u) (u_sid u) op (u_to u) b /\ Decodes (firstn (u_from u) l) (c0, None) /\ HFHpack.decode pol c0 b = Some (c1, fs)
  | Msg (HFH2Frames.Payload fin d z) => u_from u = u_to u /\ exists p padded pl, nth_piece l (u_to u) = Some p /\ block_of p = inr (HFH2Frames.Data (u_sid u) fin padded pl) /\ HFH2Frames.unpad true padded pl = Some d
  | _ => True end.
Definition OpenAt l (a : nat) (c : dec) : Prop :=
  match snd c with
  | None => a = length l
  | Some q => exists n, length l = S n /\ Block_ l a (HFH2Frames.owner q) (HFH2Frames.opened q) n (HFH2Frames.fragments q) /\ Decodes (firstn a l) (fst c, None) end.
Lemma sourced_grows l l' u : u_from u <= u_to u < length l -> Sourced l u -> Sourced (l ++ l') u.
Proof.
  intros L. unfold Sourced. destruct (u_item u) as [[op fs|fin d z|]| |]; auto.
  - intros (b & c0 & c1 & B & D & E). exists b, c0, c1. split; [apply block_grows; exact B|]. split; [|exact E]. rewrite firstn_app. replace (u_from u - length l) with 0 by lia. cbn [firstn]. rewrite app_nil_r. exact D.
  - intros (E & p & pd & pl & N & B). split; [exact E|]. exists p, pd, pl. split; [apply nth_piece_more; exact N|exact B].
Qed.
Lemma kind_block p i op last b : block_of p = inr (HFH2Frames.First i op last b) \/ block_of p = inr (HFH2Frames.More i last b) -> (HFH2Envelope.kind (pc_head p) =? 4)%Z = false.
Proof. intros H. apply Z.eqb_neq. intros E. unfold HFH2Envelope.to_block in H. rewrite E in H. destruct H; discriminate. Qed.
Theorem sources l c : Decodes l c -> Forall (Sourced l) (uinsts l) /\ OpenAt l (snd (fst (uscan l))) c.
Proof.
  induction 1 as [|l c p k x c' D [F O] U]; [split; [constructor|reflexivity]|]. pose proof (units_apart l) as [_ L]. pose proof (uscan_number l) as Z.
  assert (F1 : Forall (Sourced (l ++ [(p, k, x)])) (uinsts l)) by (rewrite Forall_forall in *; intros u I; apply sourced_grows; auto).
  unfold uinsts in *. rewrite uscan_snoc. destruct (uscan l) as [[n a] us]. cbn [fst snd] in *. subst n. unfold ustep. cbn [snd].
  unfold understand in U. unfold fragment. change (piece_of (p, k, x)) with p. pose proof (nth_piece_end l (p, k, x)) as Np. change (piece_of (p, k, x)) with p in Np.
  destruct (block_of p) as [|f] eqn:B; [discriminate U|]. destruct c as [c w]. cbn [fst snd] in *.
  destruct (HFH2Frames.step _ _ c w f) as [c1 w1 it|] eqn:St; [|discriminate U]. destruct (item_of _ _ it) as [y|] eqn:It; [|discriminate U]. injection U as <- <-.
  assert (Fst : forall b, a <= length l -> firstn a (l ++ b) = firstn a l) by (intros b La; rewrite firstn_app; replace (a - length l) with 0 by lia; cbn [firstn]; apply app_nil_r).
  unfold OpenAt in O. cbn [snd fst] in O. destruct w as [q|].
  - destruct O as (n & Ln & Bq & Dq). destruct (HFH2Frames.contiguous _ _ _ _ _ _ _ _ St) as (last & frag & -> & No). cbn [HFH2Frames.step] in St. destruct (HFH2Frames.owner q) as [|o] eqn:Ow; [destruct No; reflexivity|]. rewrite Nat.eqb_refl in St.
    assert (La : a <= length l). { clear - Bq Ln. assert (a <= n) by (clear Ln; induction Bq; lia). lia. }
    assert (Bn : Block_ (l ++ [(p, k, y)]) a (S o) (HFH2Frames.opened q) (length l) (HFH2Frames.fragments q ++ frag)) by (rewrite Ln; eapply Bl_more; [apply block_grows; exact Bq|rewrite <- Ln; exact Np|exact B]).
    unfold HFH2Frames.block in St. destruct last.
    + destruct (HFHpack.decode _ _ _) as [[c2 fs]|] eqn:Dc; [|discriminate St]. injection St as <- <- <-. cbn [item_of] in It. injection It as <-. cbn [fst snd]. split; [|unfold OpenAt; cbn [snd]; rewrite length_app; cbn; lia].
      apply Forall_app. split; [exact F1|]. constructor; [|constructor]. cbn. exists (HFH2Frames.fragments q ++ frag), c, c2. split; [exact Bn|]. rewrite Fst by exact La. auto.
    + injection St as <- <- <-. cbn [item_of] in It. injection It as <-. cbn [fst snd]. split; [exact F1|]. unfold OpenAt. cbn [snd fst HFH2Frames.owner HFH2Frames.opened HFH2Frames.fragments]. exists (length l). split; [rewrite length_app; cbn; lia|]. split; [exact Bn|].
      rewrite Fst by exact La. unfold tune. rewrite (kind_block p (S o) (HFH2Frames.opened q) false frag) by (right; exact B). destruct k; exact Dq.
  - subst a. destruct f as [[|i] op last b|i last b|[|i] fin pd pl|i]; try discriminate St; cbn [HFH2Frames.step] in St.
    + unfold HFH2Frames.block in St. assert (Bn : Block_ (l ++ [(p, k, y)]) (length l) (S i) op (length l) b) by (eapply Bl_first; [exact Np|exact B]). destruct last.
      * destruct (HFHpack.decode _ _ _) as [[c2 fs]|] eqn:Dc; [|discriminate St]. injection St as <- <- <-. cbn [item_of] in It. injection It as <-. cbn [fst snd]. split; [|unfold OpenAt; cbn [snd]; rewrite length_app; cbn; lia].
        apply Forall_app. split; [exact F1|]. constructor; [|constructor]. cbn. exists b, c, c2. split; [exact Bn|]. rewrite Fst, firstn_all by lia. auto.
      * injection St as <- <- <-. cbn [item_of] in It. injection It as <-. cbn [fst snd]. split; [exact F1|]. unfold OpenAt. cbn [snd fst HFH2Frames.owner HFH2Frames.opened HFH2Frames.fragments]. exists (length l). split; [rewrite length_app; cbn; lia|]. split; [exact Bn|].
        rewrite Fst, firstn_all by lia. unfold tune. rewrite (kind_block p (S i) op false b) by (left; exact B). destruct k; exact D.
    + destruct (HFH2Frames.unpad _ _ _) as [d|] eqn:Up; [|discriminate St]. injection St as <- <- <-. cbn [item_of] in It. injection It as <-. cbn [fst snd]. split; [|unfold OpenAt; cbn [snd]; rewrite length_app; cbn; lia].
      apply Forall_app. split; [exact F1|]. constructor; [|constructor]. cbn. split; [reflexivity|]. exists p, pd, pl. auto.
    + injection St as <- <- <-. assert (Q : OpenAt (l ++ [(p, k, y)]) (S (length l)) (tune (pc_head p) k c, None)) by (unfold OpenAt; cbn [snd]; rewrite length_app; cbn; lia).
      cbn [item_of] in It. destruct y as [[j z]|]; cbn [fst snd]; (split; [|exact Q]); [|exact F1]. apply Forall_app. split; [exact F1|]. constructor; [|constructor]. unfold Sourced. cbn [u_item].
      destruct (_ =? 3)%Z; [injection It as <- <-; exact I|]. destruct (_ =? 7)%Z; [|discriminate It]. destruct (parse_notice _) as [g|]; [injection It as <- <-; exact I|discriminate It].
Qed.
Theorem block_source l c u op fs : Decodes l c -> In u (uinsts l) -> u_item u = Msg (HFH2Frames.Fields op fs) ->
  exists b c0 c1, Block_ l (u_from u) (u_sid u) op (u_to u) b /\ Decodes (firstn (u_from u) l) (c0, None) /\ HFHpack.decode pol c0 b = Some (c1, fs).
Proof. intros D I E. pose proof (proj1 (Forall_forall _ _) (proj1 (sources _ _ D)) u I) as S. unfold Sourced in S. rewrite E in S. exact S. Qed.
Theorem payload_source l c u fin d z : Decodes l c -> In u (uinsts l) -> u_item u = Msg (HFH2Frames.Payload fin d z) ->
  u_from u = u_to u /\ exists p padded pl, nth_piece l (u_to u) = Some p /\ block_of p = inr (HFH2Frames.Data (u_sid u) fin padded pl) /\ HFH2Frames.unpad true padded pl = Some d.
Proof. intros D I E. pose proof (proj1 (Forall_forall _ _) (proj1 (sources _ _ D)) u I) as S. unfold Sourced in S. rewrite E in S. exact S. Qed.
End Sources.

(** ** One stream *)
Definition stream_units (i : nat) (l : list uinst) : list uinst := filter (fun u => (u_sid u =? i) && is_msg (u_item u)) l.
Definition event_of (u : uinst) : list HFH2Frames.event := match u_item u with Msg e => HFH2Frames.for_stream (u_sid u) (u_sid u, e) | _ => [] end.
Definition events_of : list uinst -> list HFH2Frames.event := flat_map event_of.

(** The units of messages among the items, with their streams. *)
Definition msgs : list (nat * item) -> list (nat * HFH2Frames.unit_event) := flat_map (fun x => match snd x with Msg e => [(fst x, e)] | _ => [] end).
Lemma msgs_app a b : msgs (a ++ b) = msgs a ++ msgs b. Proof. apply flat_map_app. Qed.
Lemma events_project i us : events_of (stream_units i us) = HFH2Frames.project i (msgs (map (fun u => (u_sid u, u_item u)) us)).
Proof.
  induction us as [|u us IH]; [reflexivity|]. unfold stream_units, events_of in *. cbn [filter map]. match goal with |- context [msgs (?a :: ?l)] => change (msgs (a :: l)) with (msgs ([a] ++ l)); rewrite (msgs_app [a] l) end. unfold HFH2Frames.project in *. rewrite flat_map_app, <- IH.
  destruct (u_sid u =? i) eqn:E; destruct (u_item u) as [e| |g] eqn:It; cbn [andb is_msg msgs flat_map snd fst app]; try reflexivity.
  - unfold event_of at 1. rewrite It, app_nil_r. apply Nat.eqb_eq in E. rewrite E. reflexivity.
  - unfold HFH2Frames.for_stream at 1. cbn [fst]. rewrite Nat.eqb_sym, E. reflexivity.
Qed.

(** *** Octets *)
Definition slice (w : bytes) (s : nat * nat) : bytes := firstn (snd s) (skipn (fst s) w).
(** The octets of the connection that are the content of a unit. *)
Definition span who (l : list frame_rec) (u : uinst) : list (nat * nat) :=
  match u_item u, nth_piece l (u_to u) with
  | Msg (HFH2Frames.Payload _ d _), Some p => [(start_of who (map piece_of l) (u_to u) + 9 + (if HFH2Envelope.padded (pc_head p) then 1 else 0), length d)]
  | _, _ => [] end.
Lemma unpad_there pd pl d : HFH2Frames.unpad true pd pl = Some d -> exists r, skipn (if pd then 1 else 0) pl = d ++ r.
Proof.
  destruct pd; [|intros [= <-]; exists []; cbn; rewrite app_nil_r; reflexivity]. destruct pl as [|p rest]; [discriminate|]. cbn [HFH2Frames.unpad skipn]. destruct (_ && _); [|discriminate]. intros [= <-].
  exists (skipn (length rest - bnat p) rest). symmetry. apply firstn_skipn.
Qed.
Lemma data_kind p i fin pd pl : HFH2Envelope.to_block true (pc_head p) (pc_load p) = inr (HFH2Frames.Data i fin pd pl) -> pd = HFH2Envelope.padded (pc_head p) /\ pl = pc_load p.
Proof.
  unfold HFH2Envelope.to_block. destruct (HFH2Envelope.kind (pc_head p)) as [|k|k]; [intros [= _ _ <- <-]; auto| |discriminate].
  destruct k as [[[k|k|]|[k|k|]|]|[[k|k|]|[k|k|]|]|]; try discriminate; repeat match goal with |- context [match ?x with _ => _ end] => destruct x; try discriminate end.
Qed.
Theorem span_there pol limit who l c u : Decodes pol l c -> Forall (framed limit) (map piece_of l) -> In u (uinsts l) -> flat_map (slice (whole_ who (map piece_of l))) (span who l u) = HFH2Message.body (event_of u).
Proof.
  intros D Fr I. unfold span, event_of. destruct (u_item u) as [[op fs|fin d z|]| |] eqn:E; try reflexivity.
  { destruct op; unfold HFH2Frames.for_stream; cbn [fst snd]; rewrite Nat.eqb_refl; reflexivity. }
  2: { unfold HFH2Frames.for_stream. cbn [fst snd]. rewrite Nat.eqb_refl. reflexivity. }
  destruct (payload_source _ _ _ _ _ _ _ D I E) as (_ & p & pd & pl & N & B & U). rewrite N. destruct (data_kind _ _ _ _ _ B) as [-> ->]. unfold HFH2Frames.for_stream. cbn [fst snd]. rewrite Nat.eqb_refl. cbn [flat_map HFH2Message.body HFH2Message.content]. f_equal.
  assert (N' : nth_error (map piece_of l) (u_to u) = Some p) by (rewrite nth_error_map; exact N). destruct (frame_there who _ _ _ N') as (T & _ & _).
  pose proof (proj1 (Forall_forall _ _) Fr p (nth_error_In _ _ N')) as Fp. unfold framed in Fp. destruct (HFH2Envelope.extracted _ _ _ _ _ Fp) as (_ & _ & pre & Lp & Et). rewrite app_nil_r in Et. destruct (unpad_there _ _ _ U) as (r & Er).
  set (o := if HFH2Envelope.padded (pc_head p) then 1 else 0) in *. unfold slice. cbn [fst snd]. set (w := whole_ who (map piece_of l)) in *. set (s := start_of who (map piece_of l) (u_to u)) in *.
  assert (X : skipn (9 + o) (firstn (length (pc_text p)) (skipn s w)) = d ++ r).
  { rewrite T, Et. replace (9 + o) with (length pre + o) by lia. rewrite skipn_app, skipn_all2 by lia. replace (length pre + o - length pre) with o by lia. exact Er. }
  rewrite skipn_firstn_comm, skipn_skipn in X. replace (9 + o + s) with (s + 9 + o) in X by lia.
  apply (f_equal (firstn (length d))) in X. rewrite firstn_app, Nat.sub_diag, firstn_all in X. cbn [firstn] in X. rewrite app_nil_r, firstn_firstn, Nat.min_l in X; [exact X|].
  assert (Ld : length (skipn o (pc_load p)) = length d + length r) by (rewrite Er, length_app; reflexivity). rewrite length_skipn in Ld. rewrite Et, length_app, Lp. lia.
Qed.
(** The content of a message, or of any part of a stream: one interval
    from each DATA frame, in the order of the stream. *)
Theorem body_source pol limit who l c us : Decodes pol l c -> Forall (framed limit) (map piece_of l) -> incl us (uinsts l) ->
  HFH2Message.body (events_of us) = flat_map (slice (whole_ who (map piece_of l))) (flat_map (span who l) us).
Proof.
  intros D Fr. induction us as [|u us IH]; intros I; [reflexivity|]. unfold events_of, HFH2Message.body in *. cbn [flat_map]. rewrite !flat_map_app, IH by (intros v V; apply I; right; exact V).
  f_equal. symmetry. exact (span_there _ _ _ _ _ _ D Fr (I u (or_introl eq_refl))).
Qed.

(** *** The messages of a stream *)
Definition interim_unit (u : uinst) : bool :=
  match u_item u with
  | Msg (HFH2Frames.Fields (HFH2Frames.Headers false) fs) =>
      match field_values (HFUri.B ":status") fs with [c] => (100 <=? decimal_value c) && (decimal_value c <? 200) | _ => false end
  | _ => false end.
Fixpoint parts (us : list uinst) : list (list uinst) := match us with [] => [] | u :: us' => if interim_unit u then [u] :: parts us' else [u :: us'] end.
Definition Whole_ (m : list uinst) : Prop := exists m0 u, m = m0 ++ [u] /\ (fin_of (u_item u) = true \/ m0 = [] /\ interim_unit u = true).
Theorem parts_all us : List.concat (parts us) = us.
Proof. induction us as [|u us IH]; [reflexivity|]. cbn [parts]. destruct (interim_unit u); cbn [List.concat app]; [rewrite IH; reflexivity|cbn [app]; rewrite app_nil_r; reflexivity]. Qed.
(** More of the stream only adds: to its last message, and new ones. *)
Theorem parts_more us vs k m : nth_error (parts us) k = Some m -> exists r, nth_error (parts (us ++ vs)) k = Some (m ++ r) /\ (r = [] \/ exists us0, us = us0 ++ m /\ interim_unit (hd (mkUnit 0 0 0 Rst) m) = false).
Proof.
  revert k. induction us as [|u us IH]; intros k N; [destruct k; discriminate N|]. cbn [parts app] in *. destruct (interim_unit u) eqn:J.
  - destruct k as [|k]; [injection N as <-; exists []; split; [reflexivity|left; reflexivity]|]. destruct (IH _ N) as (r & N' & [->|(us0 & -> & H)]); [exists []; auto|]. exists r. split; [exact N'|]. right. exists (u :: us0). auto.
  - destruct k as [|k]; [|destruct k; discriminate N]. injection N as <-. exists vs. split; [reflexivity|]. right. exists []. auto.
Qed.

(** ** What an end has read of a stream *)
Definition flags_of who (t : list wev) : list bool := map snd (hears who (units_of t)).
Definition read_units who (t : list wev) : list uinst := uinsts (read_by who t).
Definition kept_units who i (t : list wev) : list uinst := stream_units i (map fst (filter snd (combine (read_units who t) (flags_of who t)))).
Definition said_units who i (t : list wev) : list uinst := stream_units i (uinsts (said_ who t)).
(** The [k]-th message on stream [i], made of the units [m], has been read
    by [who] whole. *)
Definition Delivered (t : list wev) who i k (m : list uinst) : Prop := nth_error (parts (kept_units who i t)) k = Some m /\ Whole_ m.
Definition Generated (t : list wev) who i k (m : list uinst) : Prop := nth_error (parts (said_units who i t)) k = Some m /\ Whole_ m.

(** After an item that was not kept nothing of the stream is. *)
Definition Fronted i (l : list ((nat * item) * bool)) : Prop := forall l1 x l2, l = l1 ++ (i, x, false) :: l2 -> is_msg x = true -> forall y, In (i, y, true) l2 -> is_msg y = false.
Lemma hears_fronted t s who i : URun t s -> Fronted i (hears who t).
Proof.
  intros R l1 x l2 E M y I. assert (H : (exists l1 x l2, hears who t = l1 ++ (i, x, false) :: l2 /\ is_msg x = true /\ exists y, In (i, y, true) l2 /\ is_msg y = true) -> False).
  2: { destruct (is_msg y) eqn:My; [|reflexivity]. exfalso. apply H. eauto 10. }
  clear l1 x l2 E M y I. assert (H : (forall l1 x l2, hears who t = l1 ++ (i, x, false) :: l2 -> is_msg x = true -> sv s who i = Closed) /\ ((exists l1 x l2, hears who t = l1 ++ (i, x, false) :: l2 /\ is_msg x = true /\ exists y, In (i, y, true) l2 /\ is_msg y = true) -> False)); [|exact (proj2 H)].
  induction R as [|t s e s' R [IH1 IH2] S]; [split; [intros [|? ?] ? ? E; discriminate E|intros ([|? ?] & ? & ? & E & _); discriminate E]|].
  rewrite hears_app. assert (One : hears who [e] = [] \/ exists n j x k, e = URead who n j x k /\ hears who [e] = [(j, x, k)]).
  { destruct e as [| w n j x k| |]; try (left; reflexivity). cbn. destruct (is_end w who) eqn:W; [apply is_end_eq in W as ->; right; eauto 10|left; reflexivity]. }
  destruct One as [->|(n & j & x & k & -> & ->)]; [rewrite app_nil_r; split; [intros l1 x l2 E M; exact (closed_step _ _ _ _ _ S (IH1 _ _ _ E M))|exact IH2]|].
  split.
  - intros l1 y l2 E M. destruct l2 as [|z l2 _] using rev_ind.
    + apply app_inj_tail in E as [_ E]. injection E as -> -> ->. inversion S as [| | |w j' x' P N V L Ex| | |]; subst. unfold sv. cbn [read_ u_end]. unfold now_. rewrite at_here. exact V.
    + rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E _]. exact (closed_step _ _ _ _ _ S (IH1 _ _ _ E M)).
  - intros (l1 & y & l2 & E & M & z & I & Mz). destruct l2 as [|v l2 _] using rev_ind; [destruct I|]. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E Ev].
    apply in_app_or in I as [I|[I|[]]]; [apply IH2; eauto 10|]. rewrite I in Ev. injection Ev as -> -> ->. pose proof (IH1 _ _ _ E M) as C. unfold sv in C.
    inversion S as [| |w j' x' t0 P N (op & Q & A & _) Ex| |w' g P N L Ex| |]; subst; [|discriminate Mz]. rewrite C in A. destruct z as [[[f|id] fs|f c0 z0|]| |]; try discriminate Q; try discriminate Mz; injection Q as <-; discriminate A.
Qed.
Lemma fronted_front i : forall (us : list uinst) hs, map (fun u => (u_sid u, u_item u)) us = map fst hs -> Fronted i hs -> Front (stream_units i (map fst (filter snd (combine us (map snd hs))))) (stream_units i us).
Proof.
  induction us as [|u us IH]; intros [|[[j x] k] hs] E F; try discriminate E; [exists []; reflexivity|]. cbn [map] in E. injection E as E1 E2 E3. cbn [map combine filter snd fst].
  assert (F' : Fronted i hs) by (intros l1 y l2 -> M z I; exact (F ((j, x, k) :: l1) y l2 eq_refl M z I)). destruct (IH _ E3 F') as (r & Er).
  destruct k; cbn [map fst]; unfold stream_units in *; cbn [filter]; destruct ((u_sid u =? i) && is_msg (u_item u)) eqn:T.
  - exists r. cbn [app]. f_equal. exact Er.
  - exists r. exact Er.
  - apply andb_true_iff in T as [T1 T2]. apply Nat.eqb_eq in T1. subst j x. pose proof (F [] (u_item u) hs ltac:(rewrite T1; reflexivity) T2) as G.
    assert (Z : filter (fun u => (u_sid u =? i) && is_msg (u_item u)) (map fst (filter snd (combine us (map snd hs)))) = []).
    { clear - E3 G. revert hs E3 G. induction us as [|v us IH]; intros [|[[j x] k] hs] E G; try discriminate E; [reflexivity|]. cbn [map] in E. injection E as E1 E2 E3. cbn [map combine filter snd]. assert (G' : forall y, In (i, y, true) hs -> is_msg y = false) by (intros y I; apply G; right; exact I).
      destruct k; [|exact (IH _ E3 G')]. cbn [map fst filter]. destruct ((u_sid v =? i) && is_msg (u_item v)) eqn:T; [|exact (IH _ E3 G')]. apply andb_true_iff in T as [T1 T2]. apply Nat.eqb_eq in T1. rewrite (G (u_item v)) in T2; [discriminate T2|]. left. congruence. }
    rewrite Z. eexists. reflexivity.
  - exists r. exact Er.
Qed.
Lemma stream_app i a b : stream_units i (a ++ b) = stream_units i a ++ stream_units i b.
Proof. apply filter_app. Qed.
(** *** Both ends know the same units *)
(** Whether a frame ends a unit is seen on the frame alone. *)
Lemma understood_shape pol p k c c1 x k' c2 c3 x' : understand pol p k c = Some (c1, x) -> understand pol p k' c2 = Some (c3, x') -> x = None <-> x' = None.
Proof.
  unfold understand. destruct (HFH2Envelope.to_block _ _ _) as [|f]; [discriminate|].
  assert (S : forall t w t1 w1 y, HFH2Frames.step (HFHpack.decode pol) true t w f = HFH2Frames.Advanced t1 w1 y ->
    match f with
    | HFH2Frames.First _ _ l _ | HFH2Frames.More _ l _ => if l then exists i o fs, y = Some (i, HFH2Frames.Fields o fs) else y = None
    | HFH2Frames.Data _ _ _ _ => exists i e d n, y = Some (i, HFH2Frames.Payload e d n)
    | HFH2Frames.Other i => y = Some (i, HFH2Frames.Management) end).
  { intros t w t1 w1 y E. destruct f as [[|i] o l fr|[|i] l fr|[|i] e pd pl|i]; destruct w as [q|]; cbn [HFH2Frames.step] in E; try discriminate E;
      try (destruct (_ =? _); [|discriminate E]); try (destruct (HFH2Frames.unpad _ _ _); [|discriminate E]; injection E as _ _ <-; eauto; fail); try (injection E as _ _ <-; reflexivity);
      unfold HFH2Frames.block in E; destruct l; try (injection E as _ _ <-; reflexivity); (destruct (HFHpack.decode _ _ _) as [[? ?]|]; [|discriminate E]); injection E as _ _ <-; eauto. }
  destruct (HFH2Frames.step _ _ (fst c) _ f) as [t1 w1 y|] eqn:E; [|discriminate]. destruct (HFH2Frames.step _ _ (fst c2) _ f) as [t2 w2 y'|] eqn:E'; [|discriminate]. apply S in E, E'.
  assert (Z : y = y' \/ (exists i o fs j o' fs', y = Some (i, HFH2Frames.Fields o fs) /\ y' = Some (j, HFH2Frames.Fields o' fs')) \/ exists i e d n j e' d' n', y = Some (i, HFH2Frames.Payload e d n) /\ y' = Some (j, HFH2Frames.Payload e' d' n')).
  { destruct f as [i o l fr|i l fr|i e pd pl|i]; try (destruct l; [right; left; destruct E as (? & ? & ? & ->), E' as (? & ? & ? & ->); eauto 10|left; congruence]); [right; right; destruct E as (? & ? & ? & ? & ->), E' as (? & ? & ? & ? & ->); eauto 12|left; congruence]. }
  destruct Z as [->|[(i & o & fs & j & o' & fs' & -> & ->)|(i & e & d & n & j & e' & d' & n' & -> & ->)]].
  - destruct (item_of _ _ y'); [|discriminate]. cbn. intros [= _ <-] [= _ <-]. tauto.
  - cbn. intros [= _ <-] [= _ <-]. split; discriminate.
  - cbn. intros [= _ <-] [= _ <-]. split; discriminate.
Qed.
Lemma decodes_each pol l c : Decodes pol l c -> Forall (fun r => exists b b', understand pol (piece_of r) (snd (fst r)) b = Some (b', snd r)) l.
Proof. induction 1 as [|l c p k x c' _ IH U]; [constructor|]. apply Forall_app. split; [exact IH|]. constructor; [exists c, c'; exact U|constructor]. Qed.
Definition seen_as_ (r : frame_rec) := (piece_of r, snd r).
Lemma uinsts_seen l : forall l', map seen_as_ l = map seen_as_ l' -> uinsts l = uinsts l'.
Proof.
  assert (Q : forall l l' st, map seen_as_ l = map seen_as_ l' -> fold_left ustep l st = fold_left ustep l' st).
  { clear l. induction l as [|r l IH]; intros [|r' l'] st E; try discriminate E; [reflexivity|]. cbn [map] in E. injection E as E1 E2 E3. cbn [fold_left]. replace (ustep st r') with (ustep st r); [exact (IH _ _ E3)|]. unfold ustep. destruct st as [[n a] us]. rewrite E1, E2. reflexivity. }
  intros l' E. unfold uinsts, uscan. rewrite (Q _ _ _ E). reflexivity.
Qed.
(** Whatever table sizes the two ends chose, what is read is what was
    said, frame by frame: the execution takes a frame only so. *)
Theorem same_seen pol limit t s who : WRun pol limit t s -> map seen_as_ (read_by who t) = map seen_as_ (firstn (w_got s who) (said_ (other who) t)).
Proof.
  intros R. pose proof (records _ _ _ _ R who) as [_ _ C _ D _ _ _ _ _ _]. pose proof (records _ _ _ _ R (other who)) as [A _ _ B _ _ _ _ _ _ _]. destruct (decodes_firstn _ _ _ (w_got s who) B) as (b & Db).
  assert (P : exists r, carried (firstn (w_got s who) (said_ (other who) t)) = carried (read_by who t) ++ r \/ carried (read_by who t) = carried (firstn (w_got s who) (said_ (other who) t)) ++ r).
  { destruct (read_said _ _ who (wire_units _ _ _ _ R)) as (_ & _ & S & _). destruct (read_said _ _ (other who) (wire_units _ _ _ _ R)) as (S' & _). rewrite <- S', (proj1 (carried_units _ _ _ _ R (other who))), (proj2 (carried_units _ _ _ _ R who)) in S.
    assert (E : carried (said_ (other who) t) = carried (firstn (w_got s who) (said_ (other who) t)) ++ carried (skipn (w_got s who) (said_ (other who) t))) by (rewrite <- carried_app, firstn_skipn; reflexivity).
    rewrite E, firstn_app in S. set (n := u_read (w_u s) who) in *. set (x := carried (firstn (w_got s who) (said_ (other who) t))) in *. destruct (Nat.le_gt_cases n (length x)) as [L|L].
    - replace (n - length x) with 0 in S by lia. cbn [firstn] in S. rewrite app_nil_r in S. exists (skipn n x). left. rewrite S, firstn_skipn. reflexivity.
    - rewrite firstn_all2 in S by lia. eexists. right. exact S. }
  apply decodes_each in D, Db. rewrite <- A, firstn_map in C. revert C D Db P. generalize (read_by who t), (firstn (w_got s who) (said_ (other who) t)). clear. induction l as [|r l IH]; intros [|r' l'] C D D' P; try discriminate C; [reflexivity|]. cbn [map] in *. injection C as C1 C2.
  inversion D as [|? ? (b1 & b2 & U) Dl]; subst. inversion D' as [|? ? (b3 & b4 & U') Dl']; subst. rewrite C1 in U. pose proof (understood_shape _ _ _ _ _ _ _ _ _ _ U U') as Sh. unfold carried in P. cbn [flat_map] in P. fold (carried l) in P. fold (carried l') in P.
  assert (Q : snd r = snd r' /\ exists q, carried l' = carried l ++ q \/ carried l = carried l' ++ q).
  { destruct (snd r) as [y|], (snd r') as [y'|]; cbn [app] in P; [|exfalso; destruct Sh as [_ Sh]; discriminate (Sh eq_refl)|exfalso; destruct Sh as [Sh _]; discriminate (Sh eq_refl)|auto].
    destruct P as (q & [P|P]); injection P as Py P; subst; split; eauto. }
  destruct Q as [Q P']. unfold seen_as_ at 1 3. rewrite C1, Q. f_equal. exact (IH _ C2 Dl Dl' P').
Qed.
(** What is kept of a stream is a beginning of what was said on it: the
    same units, of the same frames. *)
Theorem kept_said pol limit t s who i : WRun pol limit t s -> Front (kept_units who i t) (said_units (other who) i t).
Proof.
  intros R. pose proof (wire_units _ _ _ _ R) as U. destruct (carried_units _ _ _ _ R who) as [_ C].
  destruct (fronted_front i (read_units who t) (hears who (units_of t)) ltac:(unfold read_units; rewrite uinsts_carried, C; reflexivity) (hears_fronted _ _ _ _ U)) as (r & Er).
  unfold kept_units, flags_of, said_units. unfold read_units in *. rewrite (uinsts_seen _ _ (same_seen _ _ _ _ who R)) in Er. rewrite (uinsts_seen _ _ (same_seen _ _ _ _ who R)).
  destruct (uscan_more (firstn (w_got s who) (said_ (other who) t)) (skipn (w_got s who) (said_ (other who) t))) as (us & Eu). rewrite firstn_skipn in Eu. rewrite Eu, stream_app, Er, <- app_assoc. eexists. reflexivity.
Qed.

(** *** Nothing follows the end of a stream *)
Lemma after_fin t s who i : URun t s -> forall l1 x l2, on i (says who t) = l1 ++ x :: l2 -> fin_of x = true -> l2 = [] /\ done_local (sv s who i).
Proof.
  induction 1 as [|t s e s' R IH S]; intros l1 x l2 E F; [destruct l1; discriminate E|]. rewrite says_app, on_app in E.
  destruct (on i (says who [e])) as [|y [|z q]] eqn:Q.
  - rewrite app_nil_r in E. destruct (IH _ _ _ E F) as [-> D]. split; [reflexivity|exact (done_local_step _ _ _ _ _ S D)].
  - destruct e as [w n j v| | |]; try discriminate Q. cbn in Q. destruct (is_end w who) eqn:W; [apply is_end_eq in W as ->|discriminate Q]. unfold on in Q. cbn [app filter fst snd] in Q. destruct (j =? i) eqn:Ji; [apply Nat.eqb_eq in Ji as ->|discriminate Q]. cbn [andb] in Q. destruct (is_msg v) eqn:M; [|discriminate Q]. cbn in Q. injection Q as <-.
    destruct l2 as [|z l2 _] using rev_ind.
    + apply app_inj_tail in E as [_ <-]. split; [reflexivity|]. destruct v as [v| |]; try discriminate M.
      inversion S as [w j y t0 P (op & Qo & A & _) _ Ex| | | | | |]; subst. unfold sv. cbn [say_ u_end]. unfold now_. rewrite at_here. cbn [moved p_book]. rewrite write_here.
      destruct v as [[f|id] fs|f c z|]; try discriminate F; injection Qo as <-; cbn in F; subst f; destruct (view _ i); try discriminate A; cbn [advance] in A; try (destruct (initiator _ _)); try discriminate A; injection A as <-; exact I.
    + rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E ->]. destruct (IH _ _ _ E F) as [_ D]. exfalso.
      inversion S as [w j y t0 P (op & Qo & A & _) _ Ex| | | | | |]; subst; [|discriminate M]. unfold sv in D. destruct z as [[[f|id] fs|f c z|]| |]; try discriminate Qo; try discriminate M; injection Qo as <-; destruct (view _ i); try destruct D; discriminate A.
  - exfalso. destruct e as [w n j v| | |]; try discriminate Q. cbn in Q. destruct (is_end w who); [|discriminate Q]. unfold on in Q. cbn [app filter fst snd] in Q. destruct (_ && _); discriminate Q.
Qed.
Lemma on_stream i us : map u_item (stream_units i us) = on i (map (fun u => (u_sid u, u_item u)) us).
Proof. unfold on, stream_units. induction us as [|u us IH]; [reflexivity|]. cbn [map filter fst snd]. destruct ((u_sid u =? i) && is_msg (u_item u)); cbn [map]; rewrite IH; reflexivity. Qed.
(** A message that has been read whole is the message of that stream, and
    of that number, that the other end generated: made of the same frames. *)
Theorem delivered_said pol limit t s who i k m : WRun pol limit t s ->
  Delivered t who i k m -> Generated t (other who) i k m.
Proof.
  intros R [N W]. destruct (kept_said _ _ _ _ who i R) as (r & Er). destruct (parts_more _ r _ _ N) as (q & N' & Q). unfold Generated. rewrite Er. split; [|exact W].
  destruct Q as [->|(us0 & Eu & J)]; [rewrite app_nil_r in N'; exact N'|]. destruct W as (m0 & u & -> & [F|[-> F]]); [|cbn in J; congruence].
  assert (Z : r = []); [|subst r; rewrite app_nil_r, N in N'; rewrite app_nil_r; exact N].
  assert (Es : on i (says (other who) (units_of t)) = map u_item us0 ++ map u_item m0 ++ u_item u :: map u_item r).
  { rewrite (proj1 (carried_units _ _ _ _ R (other who))), <- uinsts_carried, <- on_stream. fold (said_units (other who) i t). rewrite Er, Eu, !map_app, <- !app_assoc. reflexivity. }
  rewrite app_assoc in Es. destruct (after_fin _ _ _ _ (wire_units _ _ _ _ R) _ _ _ Es F) as [M _]. destruct r; [reflexivity|discriminate M].
Qed.
