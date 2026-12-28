(** * HF-X-V, HFX44, HFX46 and HFX47 (file HFXH2Same): two decoders of the
      same octets

    Each end of an HTTP/2 connection keeps a header table for each
    direction ([HFHpack.context]): the table itself, and the size that the
    other end has been told it may use.  Two ends may have been told
    different sizes, and may have different limits of their own.

    The sizes and the limits decide only whether a field block is taken.
    What it says, and the table after it, depend on the octets and on the
    table before it alone:

    - [same_parse], [same_block]: two decoders with the same table that
      both take a block make the same of it, and have the same table after
      it;
    - [same_frame]: so with frames;
    - [same_frames]: so with a whole direction of a connection, from its
      beginning.  Nothing is asked of the sizes or limits;
    - [same_piece]: octets that begin with a frame for two readers begin
      with the same frame, whatever largest frame each allows;
    - [looser]: a decoder with no limits, which has been told a size at
      least as large each time, takes all that the other takes. *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire.
From FvHttp Require HFH2Frames HFH2Envelope HFHpack HFHpackTable HFHpackWire HFH2Compression.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".
Import HFHpack HFHpackTable HFHpackWire.
Local Abbreviation Free := HFHpack.arbitrary.

(** ** One field block *)
Lemma parse_same n m m' : forall b t x r r', parse n Free m b t x = Some r -> parse n Free m' b t x = Some r' -> r = r'.
Proof.
  induction n as [|n IH]; intros b t [|h xs] r r'; cbn [parse]; try discriminate; try congruence.
  destruct (update h).
  - destruct b; [|discriminate]. destruct (integer _ _ _) as [[k y]|]; [|discriminate]. destruct (N.leb k m), (N.leb k m'); try discriminate.
    destruct (parse n Free m _ _ _) eqn:E; [|discriminate]. destruct (parse n Free m' _ _ _) eqn:E'; [|discriminate]. intros [= <-] [= <-]. f_equal. exact (IH _ _ _ _ _ E E').
  - destruct (read_field _ _ _ _) as [[f y]|]; [|discriminate].
    destruct (parse n Free m _ _ _) eqn:E; [|discriminate]. destruct (parse n Free m' _ _ _) eqn:E'; [|discriminate]. intros [= <-] [= <-]. f_equal. exact (IH _ _ _ _ _ E E').
Qed.
Theorem same_parse n p p' m m' b t x r r' : parse n p m b t x = Some r -> parse n p' m' b t x = Some r' -> r = r'.
Proof. intros A B. apply HFH2Compression.parse_unlimited in A, B. exact (parse_same _ _ _ _ _ _ _ _ A B). Qed.
Theorem same_block p p' c c' x d fs d' fs' : current c = current c' -> decode p c x = Some (d, fs) -> decode p' c' x = Some (d', fs') -> fs = fs' /\ current d = current d'.
Proof.
  intros E. unfold decode, receive. destruct (parse _ p _ _ _ _) as [r|] eqn:A; [|discriminate]. destruct (obeys c _); [|discriminate]. destruct (parse _ p' _ _ _ _) as [r'|] eqn:B; [|discriminate]. destruct (obeys c' _); [|discriminate].
  rewrite E in A. pose proof (same_parse _ _ _ _ _ _ _ _ _ _ A B) as <-. intros [= <- <-] [= <- <-]. auto.
Qed.

(** ** One frame *)
(** The same table, and the same field block open. *)
Definition Alike (c c' : dec) : Prop := current (fst c) = current (fst c') /\ snd c = snd c'.
Lemma tune_current h k c : current (tune h k c) = current c.
Proof. unfold tune. destruct k; [|reflexivity]. destruct (_ && _); reflexivity. Qed.
Theorem same_frame p1 p2 pc k k' c c' d x d' x' : Alike c c' -> understand p1 pc k c = Some (d, x) -> understand p2 pc k' c' = Some (d', x') -> x = x' /\ Alike d d'.
Proof.
  intros [A W]. unfold understand. destruct (HFH2Envelope.to_block _ _ _) as [|f]; [discriminate|]. rewrite <- W.
  assert (S : forall t w y t' w' y', HFH2Frames.step (decode p1) true (fst c) (snd c) f = HFH2Frames.Advanced t w y -> HFH2Frames.step (decode p2) true (fst c') (snd c) f = HFH2Frames.Advanced t' w' y' -> y = y' /\ w = w' /\ current t = current t').
  { intros t w y t' w' y'. destruct f as [[|i] o l fr|[|i] l fr|[|i] e pd pl|i]; destruct (snd c) as [q|]; cbn [HFH2Frames.step]; try discriminate;
      try (destruct (_ =? _); [|discriminate]); try (destruct (HFH2Frames.unpad _ _ _); [|discriminate]); unfold HFH2Frames.block; try (destruct l);
      try (intros [= <- <- <-] [= <- <- <-]; auto; fail).
    all: destruct (decode p1 _ _) as [[t1 f1]|] eqn:E1; [|discriminate]; destruct (decode p2 _ _) as [[t2 f2]|] eqn:E2; [|discriminate]; intros [= <- <- <-] [= <- <- <-]; destruct (same_block _ _ _ _ _ _ _ _ _ A E1 E2) as [-> C]; auto. }
  destruct (HFH2Frames.step _ _ (fst c) _ f) as [t w y|] eqn:E1; [|discriminate]. destruct (HFH2Frames.step _ _ (fst c') _ f) as [t' w' y'|] eqn:E2; [|discriminate].
  destruct (S _ _ _ _ _ _ eq_refl eq_refl) as (-> & -> & C). destruct (item_of _ _ y') as [z|]; [|discriminate]. cbn. intros [= <- <-] [= <- <-]. split; [reflexivity|]. split; cbn [fst snd]; [rewrite !tune_current; exact C|reflexivity].
Qed.

(** ** A direction of a connection *)
Theorem same_frames p1 p2 l c : Decodes p1 l c -> forall l' c', Decodes p2 l' c' -> map piece_of l = map piece_of l' -> map snd l = map snd l' /\ Alike c c'.
Proof.
  induction 1 as [|l c p k x c1 D IH U]; intros l' c' D' E.
  - destruct l'; [|discriminate E]. inversion D' as [|? ? ? ? ? ? ? ? X]; [split; [reflexivity|split; reflexivity]|]. apply app_eq_nil in X as [_ X]. discriminate X.
  - destruct l' as [|r l' _] using rev_ind; [rewrite map_app in E; destruct (map piece_of l); discriminate E|]. rewrite !map_app in E. cbn [map] in E. apply app_inj_tail in E as [E1 E2].
    apply decodes_last in D' as (b & D' & U'). destruct (IH _ _ D' E1) as [S A]. cbn in E2. rewrite <- E2 in U'. destruct (same_frame _ _ _ _ _ _ _ _ _ _ _ A U U') as [-> A']. split; [rewrite !map_app; f_equal; exact S|exact A'].
Qed.
(** One may have read less than the other has said. *)
Theorem same_prefix p1 p2 l c l' c' n : Decodes p1 l c -> Decodes p2 l' c' -> map piece_of l' = firstn n (map piece_of l) -> map snd l' = firstn n (map snd l).
Proof.
  intros D D' E. destruct (decodes_firstn _ _ _ n D) as (b & Db). rewrite firstn_map in E. rewrite firstn_map. exact (proj1 (same_frames _ _ _ _ D' _ _ Db E)).
Qed.

(** ** Where a frame ends *)
Lemma extract_wide a b x h pl r : (a <= b)%Z -> HFH2Envelope.extract a x = HFH2Envelope.Packet h pl r -> HFH2Envelope.extract b x = HFH2Envelope.Packet h pl r.
Proof.
  intros L. destruct x as [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 [|x9 x]]]]]]]]]; try discriminate. unfold HFH2Envelope.extract. set (hd := HFH2Envelope.receive_header _ _ _ _ _ _ _ _ _). unfold HFH2Envelope.check.
  destruct (HFH2Envelope.stream_ok hd); [|discriminate]. cbn [negb]. destruct (a <? HFH2Envelope.size hd)%Z eqn:A; [discriminate|]. assert (B : (b <? HFH2Envelope.size hd)%Z = false) by (apply Z.ltb_ge; apply Z.ltb_ge in A; lia). rewrite B. auto.
Qed.
Lemma framed_wide a b p : (a <= b)%Z -> framed a p -> framed b p.
Proof. intros L. exact (extract_wide _ _ _ _ _ _ L). Qed.
Lemma framed_some limit p : framed limit p -> pc_text p <> [].
Proof. unfold framed. intros F E. rewrite E in F. discriminate F. Qed.
Theorem same_piece a b p q x y : framed a p -> framed b q -> pc_text p ++ x = pc_text q ++ y -> p = q /\ x = y.
Proof.
  intros P Q E. apply (framed_wide _ (Z.max a b)) in P; [|lia]. apply (framed_wide _ (Z.max a b)) in Q; [|lia]. unfold framed in *. apply (extract_more _ _ x) in P. apply (extract_more _ _ y) in Q. rewrite E, Q in P. cbn [app] in P. injection P as H1 H2 H3.
  subst y. apply app_inv_tail in E. destruct p, q. cbn in *. subst. auto.
Qed.
Theorem same_cut a b : forall l l' z, Forall (framed a) l -> Forall (framed b) l' -> flat_map pc_text l' = flat_map pc_text l ++ z -> l = firstn (length l) l'.
Proof.
  induction l as [|p l IH]; intros l' z P Q E; [reflexivity|]. inversion P as [|? ? P1 P2]; subst. cbn [flat_map] in E. rewrite <- app_assoc in E. destruct l' as [|q l'].
  - exfalso. cbn in E. symmetry in E. apply app_eq_nil in E as [E _]. exact (framed_some _ _ P1 E).
  - inversion Q as [|? ? Q1 Q2]; subst. cbn [flat_map] in E. symmetry in E. destruct (same_piece _ _ _ _ _ _ P1 Q1 E) as [<- E']. cbn [length firstn]. f_equal. symmetry in E'. exact (IH _ _ P2 Q2 E').
Qed.

(** ** A decoder that takes more *)
Lemma parse_looser n m m' : (m <= m')%N -> forall b t x r, parse n Free m b t x = Some r -> parse n Free m' b t x = Some r /\ (capacity (final r) <= N.max (capacity t) m)%N.
Proof.
  intros L. induction n as [|n IH]; intros b t [|h xs] r; cbn [parse]; try discriminate; try (intros [= <-]; split; [reflexivity|cbn; lia]).
  destruct (update h).
  - destruct b; [|discriminate]. destruct (integer _ _ _) as [[k y]|]; [|discriminate]. destruct (N.leb k m) eqn:K; [|discriminate]. apply N.leb_le in K. rewrite (proj2 (N.leb_le k m')) by lia.
    destruct (parse n Free m _ _ _) as [r0|] eqn:E; [|discriminate]. destruct (IH _ _ _ _ E) as [-> C]. intros [= <-]. split; [reflexivity|]. cbn [final prepend_size]. cbn [capacity resize] in C. lia.
  - destruct (read_field _ _ _ _) as [[f y]|]; [|discriminate]. destruct (parse n Free m _ _ _) as [r0|] eqn:E; [|discriminate]. destruct (IH _ _ _ _ E) as [-> C]. intros [= <-]. split; [reflexivity|]. cbn [final prepend_field].
    replace (capacity t) with (capacity (apply_field f t)); [exact C|]. unfold apply_field. destruct (snd f); reflexivity.
Qed.
(** The second has the same table, may use as much, and is owed no
    change of size. *)
Record Looser (top : N) (c d : context) : Prop := {
  ls_same : current c = current d; ls_more : (ceiling c <= ceiling d)%N;
  ls_room : (capacity (current d) <= low d)%N; ls_low : (low d <= ceiling d)%N; ls_top : (ceiling d <= top)%N }.
Lemma looser_start top : (4096 <= top)%N -> Looser top initial initial.
Proof. intros L. constructor; cbn; try reflexivity; try lia. Qed.
Theorem looser_block top p c d x c' fs : Looser top c d -> decode p c x = Some (c', fs) -> exists d', decode Free d x = Some (d', fs) /\ Looser top c' d'.
Proof.
  intros [S M R W T]. unfold decode, receive. destruct (parse _ p _ _ _ _) as [r|] eqn:E; [|discriminate]. destruct (obeys c _); [|discriminate]. intros [= <- <-]. apply HFH2Compression.parse_unlimited in E. destruct (parse_looser _ _ _ M _ _ _ _ E) as [E' C].
  rewrite <- S, E'. assert (O : obeys d (changes r) = true) by (unfold obeys; rewrite (proj2 (N.ltb_ge _ _) R); reflexivity). rewrite O. exists (next d r). split; [reflexivity|]. rewrite S in C. constructor; cbn; try reflexivity; lia.
Qed.
Lemma looser_tune top h k c d : Looser top c d -> (forall n, k = Some n -> (n <= top)%N) -> Looser top (tune h k c) (tune h (Some top) d).
Proof.
  intros [S M R W T] K. unfold tune. destruct (_ && _); [|destruct k; constructor; assumption]. destruct k as [n|]; [specialize (K _ eq_refl)|]; constructor; cbn; try assumption; try lia.
Qed.
Theorem looser top p pc k c d w c' x : Looser top c d -> (forall n, k = Some n -> (n <= top)%N) -> understand p pc k (c, w) = Some (c', x) ->
  exists d', understand Free pc (Some top) (d, w) = Some ((d', snd c'), x) /\ Looser top (fst c') d'.
Proof.
  intros L K. unfold understand. cbn [fst snd]. destruct (HFH2Envelope.to_block _ _ _) as [|f]; [discriminate|].
  assert (S : forall t w1 y, HFH2Frames.step (decode p) true c w f = HFH2Frames.Advanced t w1 y -> exists d1, HFH2Frames.step (decode Free) true d w f = HFH2Frames.Advanced d1 w1 y /\ Looser top t d1).
  { intros t w1 y. destruct f as [[|i] o l fr|[|i] l fr|[|i] e pd pl|i]; destruct w as [q|]; cbn [HFH2Frames.step]; try discriminate;
      try (destruct (_ =? _); [|discriminate]); try (destruct (HFH2Frames.unpad _ _ _); [|discriminate]); unfold HFH2Frames.block; try (destruct l);
      try (intros [= <- <- <-]; eauto; fail).
    all: destruct (decode p _ _) as [[t1 f1]|] eqn:E1; [|discriminate]; intros [= <- <- <-]; destruct (looser_block _ _ _ _ _ _ _ L E1) as (d' & -> & L'); eauto. }
  destruct (HFH2Frames.step _ _ c w f) as [t w1 y|]; [|discriminate]. destruct (S _ _ _ eq_refl) as (d1 & -> & L1). destruct (item_of _ _ y) as [z|]; [|discriminate]. cbn. intros [= <- <-]. eexists. split; [reflexivity|]. apply looser_tune; assumption.
Qed.
