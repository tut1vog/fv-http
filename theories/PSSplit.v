(** * PS-F28, PS-F29: HTTP/3 exact byte decomposition and byte-boundary
      agreement

    Protocol Security branch, corrections to PS-IV-B ([docs/ps-v12.md],
    [docs/ps-v13.md]).  [H3Wire.h3frame] keeps the type and the payload
    but not the width of the two variable-length integers, so
    [PSFrame.h3_frames_coagree] (equal frame lists) does not by itself
    say where the frames sat in the bytes, and [PSFrame.h3_frames_consumed]
    is only a lower bound.  This file adds an auxiliary relation that
    records the raw bytes of each frame, built on [H3Frame.h3_scan_fuel]
    and [H3Wire.varint]; it changes no model.

    - [H3Piece w f]: [w] is exactly an encoding of [f]: a type varint, a
      length varint, the payload.  [H3Split x ws fs]: [x] is the
      concatenation of [ws], piece by piece encodings of [fs].
    - [h3_split_exists], [h3_split_exact]: an accepted scan has a split,
      and the bytes are exactly the pieces (PS-F28).
    - [h3_split_unique]: the split of a byte string is unique, and it
      determines the frames (PS-F29).
    - [h3_bytes_coagree]: two receivers of the [PSFrame.h3_frames_read]
      family that both accept cut the bytes at the same places.
    - [h3_width_unrep]: the encoded length is not a function of the
      decoded frames (a non-minimal varint), so it is not expressible on
      the frame observation (PS-II-C). *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes.
From FvHttp Require H2Wire H3Wire H3Frame PSFrame PSRealize PFExpress.
Import ListNotations.

Definition H3Piece (w : bytes) (f : H3Wire.h3frame) : Prop :=
  exists h1 h2, w = h1 ++ h2 ++ H3Wire.h3_payload f /\
    (forall z, H3Wire.varint (h1 ++ z) = Some (H3Wire.h3_type f, z)) /\
    (forall z, H3Wire.varint (h2 ++ z) = Some (length (H3Wire.h3_payload f), z)).

Definition H3Split (x : bytes) (ws : list bytes) (fs : list H3Wire.h3frame) : Prop :=
  x = concat ws /\ Forall2 H3Piece ws fs.

Lemma take_exact (h z : bytes) : H2Wire.take (length h) (h ++ z) = Some (h, z).
Proof. induction h as [|b h IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Lemma varint_prefix x n r : H3Wire.varint x = Some (n, r) ->
  exists h, x = h ++ r /\ forall z, H3Wire.varint (h ++ z) = Some (n, z).
Proof.
  unfold H3Wire.varint. destruct x as [|b x']; [discriminate|].
  destruct (H2Wire.take (H3Wire.vi_len b) (b :: x')) as [[u rest]|] eqn:T; [|discriminate].
  destruct u as [|b0 u']; [discriminate|]. intros E. injection E as En <-.
  destruct (H2Wire.take_length _ _ _ _ T) as [Lu Ex]. cbn in Ex. injection Ex as <- Ex.
  exists (b :: u'). split; [cbn; rewrite Ex; reflexivity|]. intros z.
  cbn [app]. rewrite <- Lu. change (b :: u' ++ z) with ((b :: u') ++ z). rewrite take_exact. rewrite <- En. reflexivity.
Qed.

Lemma app_same_len {A} (l1 r1 l2 r2 : list A) : l1 ++ r1 = l2 ++ r2 -> length l1 = length l2 -> l1 = l2 /\ r1 = r2.
Proof.
  revert l2. induction l1 as [|a l1 IH]; intros [|b l2] E L; cbn in *; try discriminate; [auto|].
  injection E as -> E. destruct (IH l2 E (eq_add_S _ _ L)) as [-> ->]. auto.
Qed.

Lemma h3_scan_fuel_split fuel : forall x fs,
  H3Frame.h3_scan_fuel fuel x = H3Frame.SOk fs -> exists ws, H3Split x ws fs.
Proof.
  induction fuel as [|fuel IH]; intros x fs H; [discriminate|].
  cbn [H3Frame.h3_scan_fuel] in H. destruct x as [|b x'].
  - injection H as <-. exists []. split; [reflexivity|constructor].
  - destruct (H3Wire.varint (b :: x')) as [[ty x1]|] eqn:V1; [|discriminate].
    destruct (H3Wire.varint x1) as [[len x2]|] eqn:V2; [|discriminate].
    destruct (H2Wire.take len x2) as [[pl rest]|] eqn:T; [|discriminate].
    destruct (H3Frame.h3_scan_fuel fuel rest) as [g| |] eqn:S; try discriminate.
    injection H as <-. destruct (IH rest g S) as (ws & Ex & F).
    destruct (H2Wire.take_length _ _ _ _ T) as [Lp E2].
    destruct (varint_prefix _ _ _ V1) as (h1 & E1 & P1). destruct (varint_prefix _ _ _ V2) as (h2 & E1' & P2).
    exists ((h1 ++ h2 ++ pl) :: ws). split.
    + cbn. rewrite <- Ex, E1, E1', E2, !app_assoc. reflexivity.
    + constructor; [|exact F]. exists h1, h2. cbn [H3Wire.h3_type H3Wire.h3_payload].
      split; [reflexivity|]. split; [exact P1|]. rewrite Lp. exact P2.
Qed.

(** PS-F28: an accepted stream is exactly its frames' encodings. *)
Theorem h3_split_exists prm x fs :
  PSFrame.h3_frames_read prm x = Some fs -> exists ws, H3Split x ws fs.
Proof.
  intros H. pose proof (PSFrame.h3_frames_only_rejects prm x fs H) as B. unfold PSFrame.h3_scan_base in B.
  destruct (H3Frame.h3_scan_fuel (S (length x)) x) as [g| |] eqn:S; try discriminate.
  injection B as <-. exact (h3_scan_fuel_split _ _ _ S).
Qed.

Theorem h3_split_exact x ws fs : H3Split x ws fs ->
  length x = fold_right (fun w n => length w + n) 0 ws /\
  Forall2 (fun w f => 2 + length (H3Wire.h3_payload f) <= length w) ws fs.
Proof.
  intros [-> F]. split.
  - clear F. induction ws as [|w ws IH]; [reflexivity|]. cbn. rewrite length_app, IH. reflexivity.
  - induction F as [|w f ws fs (h1 & h2 & -> & P1 & P2) _ IH]; constructor; [|exact IH].
    specialize (P1 []). specialize (P2 []). rewrite app_nil_r in P1, P2.
    destruct h1; [discriminate|]. destruct h2; [discriminate|]. rewrite !length_app. cbn. lia.
Qed.

Lemma piece_nonempty w f : H3Piece w f -> w <> [].
Proof.
  intros (h1 & h2 & -> & P1 & _) E. specialize (P1 []). rewrite app_nil_r in P1.
  destruct h1; [discriminate|discriminate].
Qed.

(** PS-F29: the bytes determine the cut, and the cut determines the
    frames. *)
Theorem h3_split_unique x ws1 fs1 ws2 fs2 : H3Split x ws1 fs1 -> H3Split x ws2 fs2 -> ws1 = ws2 /\ fs1 = fs2.
Proof.
  intros [E1 F1] [E2 F2]. subst x. revert ws2 fs2 E2 F2.
  induction F1 as [|w f ws fs Pw _ IH]; intros ws2 fs2 E F2.
  - destruct F2 as [|w' f' ws' fs' Pw' _]; [auto|].
    exfalso. cbn in E. symmetry in E. apply app_eq_nil in E as [E _]. exact (piece_nonempty _ _ Pw' E).
  - destruct F2 as [|w' f' ws' fs' Pw' F2'].
    + exfalso. cbn in E. apply app_eq_nil in E as [E _]. exact (piece_nonempty _ _ Pw E).
    + cbn in E. destruct Pw as (h1 & h2 & -> & P1 & P2). destruct Pw' as (h1' & h2' & -> & P1' & P2').
      rewrite <- !app_assoc in E.
      pose proof (P1 (h2 ++ H3Wire.h3_payload f ++ concat ws)) as A. rewrite E, P1' in A.
      injection A as Ety Et.
      pose proof (P2 (H3Wire.h3_payload f ++ concat ws)) as B. rewrite <- Et, P2' in B.
      injection B as Elen Ep.
      destruct (app_same_len _ _ _ _ Ep Elen) as [Epl Ec].
      rewrite Epl, Ec in Et. pose proof (app_inv_tail _ _ _ Et) as Eh2.
      rewrite Epl, Ec, Eh2 in E. pose proof (app_inv_tail _ _ _ E) as Eh1.
      destruct (IH ws' fs' (eq_sym Ec) F2') as [-> ->]. subst h1' h2'.
      destruct f as [t p], f' as [t' p']; cbn in *; subst. auto.
Qed.

(** Two receivers that both accept cut the stream at the same byte
    positions. *)
Theorem h3_bytes_coagree prm1 prm2 x fs1 fs2 :
  PSFrame.h3_frames_read prm1 x = Some fs1 -> PSFrame.h3_frames_read prm2 x = Some fs2 ->
  exists ws, H3Split x ws fs1 /\ H3Split x ws fs2 /\ forall ws' fs', H3Split x ws' fs' -> ws' = ws.
Proof.
  intros A1 A2. destruct (h3_split_exists _ _ _ A1) as (ws & S1). destruct (h3_split_exists _ _ _ A2) as (ws2 & S2).
  destruct (h3_split_unique _ _ _ _ _ S1 S2) as [<- _]. exists ws. split; [exact S1|]. split; [exact S2|].
  intros ws' fs' S'. exact (proj1 (h3_split_unique _ _ _ _ _ S' S1)).
Qed.

(** The encoded length is not a function of the decoded frames: type 1
    as a one-byte and as a two-byte varint. *)
Definition RealF (u : bytes * list H3Wire.h3frame) : Prop := PSFrame.h3_scan_base (fst u) = Some (snd u).

Theorem h3_width_unrep :
  PSRealize.UnrepW RealF snd (fun u => length (fst u) = 3) /\
  ~ PFExpress.Expressible (R := PSRealize.rsys RealF) (M := PSRealize.osys) snd (fun u => length (fst u) = 3).
Proof.
  assert (U : PSRealize.UnrepW RealF snd (fun u => length (fst u) = 3)).
  { destruct (PSFrame.h3_scan_base [x01; x01; x00]) as [fs|] eqn:E1; [|vm_compute in E1; discriminate].
    exists ([x01; x01; x00], fs), ([x40; x01; x01; x00], fs).
    split; [exact E1|]. split; [vm_compute in E1; injection E1 as <-; vm_compute; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. cbn. discriminate. }
  split; [exact U|]. exact (PSRealize.unrepw_not_expressible RealF snd _ U).
Qed.
