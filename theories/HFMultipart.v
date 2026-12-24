(** * HF-II-C, multipart/byteranges (HF70; RFC 9110 §8.3.3, §14.6, RFC 2046 §5.1.1)

    The content of a 206 with several parts, in every layout the grammar
    has: a preamble and an epilogue, padding after a delimiter, a quoted
    boundary, and any order, spelling and spacing of the part fields.

    - [MultiBody bnd ts body]: the parts of [body], each with its text;
      [read_multi] finds them ([multi_read]), so there is one way to
      divide a body ([multi_one]);
    - [PartText fs d t]: the fields and the data of a part; one reading
      again ([part_one]);
    - [ByteRanges m bnd]: the media type with its boundary;
    - [multi_printed]: what [Origin.multipart_body] writes is one of the
      layouts.

    A folded line in a part header, which MIME has and HTTP deprecates, is
    not among them. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SenderRules Response H1Ser RSer Conditional Range Cache Origin AuditFixes HFContext HFStatus HFMethod HFUri HFResource HFVia HFSyntax HFMedia.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** Delimiters (RFC 2046 §5.1.1)

    A boundary is 1 to 70 characters from a small set, the last of them
    no space; [bchars]: those that need no quotes. *)
Definition bchars : bytes := bytes_of (seq 48 10 ++ seq 65 26 ++ seq 97 26 ++ [39;43;45;46;95]).
Definition bchar (b : byte) : bool := existsb (byte_eqb b) bchars.
Fixpoint starts (w u : bytes) : bool :=
  match w, u with
  | [], _ => true
  | a :: w', b :: u' => byte_eqb a b && starts w' u'
  | _, [] => false
  end.
Fixpoint occurs (w u : bytes) : bool := starts w u || match u with [] => false | _ :: u' => occurs w u' end.
Definition delimiter (bnd : bytes) : bytes := crlf ++ [x2d; x2d] ++ bnd.
Definition part_text (fs : list field) (d : bytes) : bytes := crlf ++ render_fields fs ++ crlf ++ d.
Definition bchars_all : bytes := bchars ++ B "'(),/:=? ".
Definition BoundaryOk (bnd : bytes) : Prop :=
  1 <= length bnd <= 70 /\ Forall (fun b => In b bchars_all) bnd /\ last bnd SP <> SP.
Lemma bchar_all b : bchar b = true -> In b bchars_all.
Proof. unfold bchar. intros H. apply existsb_exists in H as (c & I & E). apply byte_eqb_eq in E. subst. apply in_or_app. left. exact I. Qed.
Lemma boundary_plain bnd : forallb bchar bnd = true -> 1 <= length bnd <= 70 -> BoundaryOk bnd.
Proof.
  intros H L. rewrite forallb_forall in H. split; [exact L|]. split; [apply Forall_forall; intros b I; exact (bchar_all b (H b I))|].
  assert (N : bnd <> []) by (intros ->; cbn in L; lia). destruct (exists_last N) as (u & y & ->). rewrite last_last. intros ->. specialize (H SP ltac:(apply in_or_app; right; left; reflexivity)). vm_compute in H. discriminate H.
Qed.
Definition boundaryb (bnd : bytes) : bool :=
  (1 <=? length bnd) && (length bnd <=? 70) && forallb (fun b => existsb (byte_eqb b) bchars_all) bnd && negb (byte_eqb (last bnd SP) SP).
Theorem boundaryb_iff bnd : boundaryb bnd = true <-> BoundaryOk bnd.
Proof.
  unfold boundaryb, BoundaryOk. rewrite !andb_true_iff, !Nat.leb_le, forallb_forall, Forall_forall, negb_true_iff.
  assert (X : forall b, existsb (byte_eqb b) bchars_all = true <-> In b bchars_all).
  { intros b. rewrite existsb_exists. split; [intros (c & I & E); apply byte_eqb_eq in E; subst; exact I|intros I; exists b; split; [exact I|apply byte_eqb_eq; reflexivity]]. }
  assert (Y : byte_eqb (last bnd SP) SP = false <-> last bnd SP <> SP) by (rewrite <- not_true_iff_false, byte_eqb_eq; reflexivity).
  rewrite Y. setoid_rewrite X. tauto.
Qed.
Lemma bchars_no_cr : ~ In CR bchars_all.
Proof. intros I. assert (E : existsb (byte_eqb CR) bchars_all = true) by (apply existsb_exists; exists CR; split; [exact I|reflexivity]). vm_compute in E. discriminate E. Qed.
Lemma boundary_no_cr bnd : BoundaryOk bnd -> ~ In CR ([LF; x2d; x2d] ++ bnd).
Proof. intros (_ & F & _) I. repeat (destruct I as [I|I]; [discriminate I|]). rewrite Forall_forall in F. exact (bchars_no_cr (F _ I)). Qed.

(** The first place where [d] is. *)
Fixpoint cut_at (d u : bytes) : option (bytes * bytes) :=
  if starts d u then Some ([], skipn (length d) u)
  else match u with [] => None | b :: r => match cut_at d r with Some (x, y) => Some (b :: x, y) | None => None end end.
Lemma starts_app w c : starts w (w ++ c) = true.
Proof. induction w as [|b w IH]; [reflexivity|]. cbn [List.app starts]. rewrite (proj2 (byte_eqb_eq b b) eq_refl), IH. reflexivity. Qed.
Lemma starts_split w u : starts w u = true -> exists c, u = w ++ c.
Proof.
  revert u. induction w as [|b w IH]; intros u H; [exists u; reflexivity|]. destruct u as [|c u]; [discriminate H|]. cbn [starts] in H. apply andb_true_iff in H as [E H]. apply byte_eqb_eq in E. subst c.
  destruct (IH u H) as (c & ->). exists c. reflexivity.
Qed.
(** [CR] begins a delimiter and is nowhere else in it. *)
Lemma cut_first w u r : ~ In CR w -> occurs (CR :: w) u = false -> cut_at (CR :: w) (u ++ (CR :: w) ++ r) = Some (u, r).
Proof.
  intros N. induction u as [|b u IH]; intros O.
  - cbn [List.app]. change (CR :: w ++ r) with ((CR :: w) ++ r). unfold cut_at. destruct ((CR :: w) ++ r) eqn:E; [discriminate E|]. rewrite <- E, starts_app, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  - cbn [occurs] in O. apply orb_false_iff in O as [O1 O2]. specialize (IH O2). cbn [List.app cut_at] in IH |- *.
    destruct (starts (CR :: w) (b :: u ++ CR :: w ++ r)) eqn:S1; [exfalso|rewrite IH; reflexivity].
    apply starts_split in S1 as (c & E). cbn [List.app] in E. injection E as -> E. apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]).
    + subst u. pose proof (starts_app (CR :: w) l) as X. cbn [List.app] in X. rewrite X in O1. discriminate O1.
    + destruct l as [|x l]; [rewrite app_nil_r in E1; subst w; pose proof (starts_app (CR :: u) []) as X; rewrite app_nil_r in X; rewrite X in O1; discriminate O1|].
      cbn [List.app] in E2. injection E2 as <- _. apply N. rewrite E1. apply in_or_app. right. left. reflexivity.
Qed.

(** ** The body

      multipart-body = [ preamble CRLF ] dash-boundary padding CRLF
        body-part *( delimiter padding CRLF body-part )
        close-delimiter padding [ CRLF epilogue ]

    A text [t] is a body part with the CRLF before it, as [part_text] is.
    [snd]: written by a sender, which pads nothing. *)
Definition Pad (snd : bool) (p : bytes) : Prop := Blank p /\ (snd = true -> p = []).
Inductive Enclosed (snd : bool) (bnd : bytes) : list bytes -> bytes -> Prop :=
| E_close p e : Pad snd p -> e = [] \/ (exists k, e = crlf ++ k) -> Enclosed snd bnd [] ([x2d; x2d] ++ p ++ e)
| E_part p t ts w : Pad snd p -> (exists k, t = crlf ++ k) -> Enclosed snd bnd ts w -> Enclosed snd bnd (t :: ts) (p ++ t ++ delimiter bnd ++ w).
(** The CRLF put in front stands for the start of the body, where the
    first delimiter may be without one. *)
Definition MultiBody (snd : bool) (bnd : bytes) (ts : list bytes) (body : bytes) : Prop :=
  BoundaryOk bnd /\ ts <> [] /\ exists u w, crlf ++ body = u ++ delimiter bnd ++ w /\ occurs (delimiter bnd) u = false /\ Enclosed snd bnd ts w.
(** The delimiter is in no part, header fields included. *)
Definition Apart (bnd : bytes) (ts : list bytes) : Prop := Forall (fun t => occurs (delimiter bnd) t = false) ts.

Fixpoint read_enclosed (fuel : nat) (bnd w : bytes) : option (list bytes) :=
  match fuel with
  | 0 => None
  | S f =>
      if starts [x2d; x2d] w then Some []
      else match cut_at (delimiter bnd) w with
           | Some (t, r) => match read_enclosed f bnd r with Some l => Some (ltrim t :: l) | None => None end
           | None => None
           end
  end.
Definition read_multi (bnd body : bytes) : option (list bytes) :=
  match cut_at (delimiter bnd) (crlf ++ body) with Some (_, w) => read_enclosed (S (length w)) bnd w | None => None end.

Lemma occurs_blank w p t : Blank p -> occurs (CR :: w) t = false -> occurs (CR :: w) (p ++ t) = false.
Proof. induction 1 as [|b p H _ IH]; intros O; [exact O|]. cbn [List.app occurs starts]. destruct b; vm_compute in H; try discriminate H; exact (IH O). Qed.
Lemma ltrim_pad p k : Blank p -> ltrim (p ++ crlf ++ k) = crlf ++ k.
Proof. induction 1 as [|b p H _ IH]; [reflexivity|]. cbn [List.app ltrim]. rewrite H. exact IH. Qed.
Lemma enclosed_read snd bnd ts w : BoundaryOk bnd -> Apart bnd ts -> Enclosed snd bnd ts w -> forall f, length w < f -> read_enclosed f bnd w = Some ts.
Proof.
  intros BO A E. induction E as [p e _ _|p t ts w [Bl _] (k & ->) _ IH]; intros f F; (destruct f as [|f]; [lia|]); [reflexivity|].
  inversion A as [|? ? O A']; subst. cbn [read_enclosed].
  assert (N : starts [x2d; x2d] (p ++ (crlf ++ k) ++ delimiter bnd ++ w) = false) by (destruct Bl as [|b p H _]; [reflexivity|]; destruct b; vm_compute in H; try discriminate H; reflexivity).
  rewrite N, (app_assoc p). unfold delimiter at 1 2. change (crlf ++ [x2d; x2d] ++ bnd) with (CR :: [LF; x2d; x2d] ++ bnd).
  rewrite (cut_first _ _ _ (boundary_no_cr bnd BO)) by (apply occurs_blank; [exact Bl|exact O]). rewrite IH, ltrim_pad; [reflexivity|exact Bl|exact A'|].
  rewrite !length_app in F. cbn in F. lia.
Qed.
Theorem multi_read snd bnd ts body : MultiBody snd bnd ts body -> Apart bnd ts -> read_multi bnd body = Some ts.
Proof.
  intros (BO & _ & u & w & E & O & C) A. unfold read_multi. rewrite E. change (delimiter bnd) with (CR :: [LF; x2d; x2d] ++ bnd) at 1 2.
  rewrite (cut_first _ _ _ (boundary_no_cr bnd BO) O). apply (enclosed_read snd bnd ts w BO A C). lia.
Qed.
Corollary multi_one s s' bnd ts ts' body : MultiBody s bnd ts body -> MultiBody s' bnd ts' body -> Apart bnd ts -> Apart bnd ts' -> ts = ts'.
Proof. intros M M' A A'. pose proof (multi_read _ _ _ _ M A). pose proof (multi_read _ _ _ _ M' A'). congruence. Qed.
Lemma enclosed_any bnd ts w : Enclosed true bnd ts w -> Enclosed false bnd ts w.
Proof. induction 1 as [p e [P _] X|p t ts w [P _] X _ IH]; constructor; auto; (split; [exact P|discriminate]). Qed.
Theorem sent_received bnd ts body : MultiBody true bnd ts body -> MultiBody false bnd ts body.
Proof. intros (BO & N & u & w & E & O & C). split; [exact BO|]. split; [exact N|]. exists u, w. split; [exact E|]. split; [exact O|exact (enclosed_any _ _ _ C)]. Qed.

(** ** A part

    Its fields, one on a line, then an empty line, then the data. *)
Definition Line (f : field) (w : bytes) : Prop := exists o1 o2, Blank o1 /\ Blank o2 /\ w = fst f ++ COLON :: o1 ++ snd f ++ o2 ++ crlf.
Definition PartText (fs : list field) (d t : bytes) : Prop := exists ls, Forall2 Line fs ls /\ t = crlf ++ concat ls ++ crlf ++ d.
Definition LineOk (f : field) : Prop := ~ In COLON (fst f) /\ ~ In CR (fst f) /\ ~ In CR (snd f) /\ trim (snd f) = snd f.
Lemma field_line_ok f : field_ok f = true -> LineOk f.
Proof.
  unfold field_ok. rewrite !andb_true_iff. intros [[N V] T]. apply matchb_spec in N, V. apply bytes_eqb_eq in T.
  repeat split; [exact (no_char COLON field_name (fst f) ltac:(vm_compute; reflexivity) N)|exact (no_char CR field_name (fst f) ltac:(vm_compute; reflexivity) N)|exact (no_char CR field_line_rest (snd f) ltac:(vm_compute; reflexivity) V)|exact T].
Qed.
Lemma blank_no_cr o : Blank o -> ~ In CR o.
Proof. unfold Blank. rewrite Forall_forall. intros H I. discriminate (H _ I). Qed.
Lemma first_sep (c : byte) a a' r r' : ~ In c a -> ~ In c a' -> a ++ c :: r = a' ++ c :: r' -> a = a' /\ r = r'.
Proof. intros N N' E. pose proof (split_first_app c a r N) as X. rewrite E, (split_first_app c a' r' N') in X. injection X as -> ->. auto. Qed.
Lemma trim_around v o1 o2 : trim v = v -> Blank o1 -> Blank o2 -> trim (o1 ++ v ++ o2) = v.
Proof.
  intros T B1 B2. assert (L : forall o u, Blank o -> ltrim (o ++ u) = ltrim u) by (induction 1 as [|b o H _ IH]; [reflexivity|]; cbn [List.app ltrim]; rewrite H; exact IH).
  unfold trim. rewrite L by exact B1. destruct v as [|b v].
  - cbn [List.app]. rewrite <- (app_nil_r o2), L by exact B2. reflexivity.
  - assert (H : is_sp_htab b = false).
    { destruct (is_sp_htab b) eqn:H; [exfalso|reflexivity]. unfold trim in T. cbn [ltrim] in T. rewrite H in T.
      assert (Q : forall u, length (ltrim u) <= length u) by (induction u as [|x u IH]; [reflexivity|]; cbn [ltrim]; destruct (is_sp_htab x); cbn; lia).
      apply (f_equal (@length byte)) in T. unfold rtrim in T. rewrite length_rev in T. pose proof (Q (rev (ltrim v))) as Q1. rewrite length_rev in Q1. pose proof (Q v). cbn in T. lia. }
    unfold trim in T. cbn [ltrim List.app] in T |- *. rewrite H in T |- *. change (b :: v ++ o2) with ((b :: v) ++ o2). unfold rtrim in T |- *. rewrite rev_app_distr, L by (apply Forall_rev; exact B2). exact T.
Qed.
Theorem part_one fs fs' d d' t : Forall LineOk fs -> Forall LineOk fs' -> PartText fs d t -> PartText fs' d' t -> fs = fs' /\ d = d'.
Proof.
  intros K K' (ls & F & ->) (ls' & F' & E). apply app_inv_head in E. revert fs' ls' K' F' E. induction F as [|f l fs ls (o1 & o2 & B1 & B2 & ->) _ IH]; intros fs' ls' K' F' E.
  - destruct F' as [|f' l' fs' ls' (o1' & o2' & _ & _ & ->) _]; cbn [concat List.app] in E.
    + injection E as E. auto.
    + exfalso. inversion K' as [|? ? (_ & N & _) _]; subst. rewrite <- !app_assoc in E. destruct (fst f') as [|c n]; [discriminate E|]. injection E as E _. apply N. left. symmetry. exact E.
  - inversion K as [|? ? (K1 & K2 & K3 & K4) K5]; subst. destruct F' as [|f' l' fs' ls' (o1' & o2' & B1' & B2' & ->) F']; cbn [concat] in E.
    + exfalso. rewrite <- !app_assoc in E. destruct (fst f) as [|c n]; [discriminate E|]. injection E as E _. apply K2. left. exact E.
    + inversion K' as [|? ? (N1 & N2 & N3 & N4) N5]; subst. rewrite <- !app_assoc in E. cbn [List.app] in E. apply (first_sep COLON _ _ _ _ K1 N1) in E as [E1 E].
      assert (R : forall o1 v o2 x, (o1 ++ v ++ o2 ++ crlf) ++ x = (o1 ++ v ++ o2) ++ CR :: LF :: x) by (intros; rewrite <- !app_assoc; reflexivity). rewrite !R in E.
      assert (Q : forall o1 v o2, Blank o1 -> ~ In CR v -> Blank o2 -> ~ In CR (o1 ++ v ++ o2)).
      { intros a v z A V Z I. apply in_app_iff in I as [I|I]; [exact (blank_no_cr _ A I)|]. apply in_app_iff in I as [I|I]; [exact (V I)|exact (blank_no_cr _ Z I)]. }
      apply first_sep in E as [E2 E]; [|apply Q; assumption|apply Q; assumption]. injection E as E.
      apply (f_equal trim) in E2. rewrite !trim_around in E2 by assumption. destruct (IH K5 fs' ls' N5 F' E) as [-> ->]. split; [|reflexivity]. destruct f, f'. cbn [fst snd] in *. congruence.
Qed.
Lemma part_printed fs d : PartText fs d (part_text fs d).
Proof.
  exists (map (fun f => fst f ++ [x3a; SP] ++ snd f ++ crlf) fs). split.
  - induction fs as [|f fs IH]; [constructor|]. constructor; [|exact IH]. exists [SP], []. split; [repeat constructor|]. split; [constructor|reflexivity].
  - unfold part_text, render_fields. rewrite flat_map_concat_map. reflexivity.
Qed.

(** ** The media type (§14.6) *)
Definition s_boundary : bytes := B "boundary".
Definition ByteRanges (m : media) (bnd : bytes) : Prop :=
  lower (m_type m) = B "multipart" /\ lower (m_sub m) = B "byteranges" /\ pvals s_boundary (m_params m) = [bnd].
Lemma bchar_token bnd : bnd <> [] -> forallb bchar bnd = true -> matches token bnd.
Proof.
  intros N H. apply token_of_all; [exact N|]. apply Forall_forall. intros b I. rewrite forallb_forall in H. specialize (H b I). unfold bchar in H. apply existsb_exists in H as (c & J & E). apply byte_eqb_eq in E. subst c.
  assert (Q : forallb (fun b => matchb tchar [b]) bchars = true) by (vm_compute; reflexivity). rewrite forallb_forall in Q. exact (Q b J).
Qed.
Definition multi_media (bnd : bytes) : media := mkMedia (B "multipart") (B "byteranges") [(s_boundary, bnd)].
Theorem multipart_type bnd : bnd <> [] -> forallb bchar bnd = true -> MediaText (multi_media bnd) (s_multipart ++ bnd) /\ ByteRanges (multi_media bnd) bnd.
Proof.
  intros N H. split; [|repeat split]. split; [apply matchb_spec; vm_compute; reflexivity|]. split; [apply matchb_spec; vm_compute; reflexivity|].
  exists (SEMI :: SP :: s_boundary ++ EQ :: bnd). split; [|reflexivity]. assert (P : Param s_boundary bnd (s_boundary ++ EQ :: bnd)).
  { split; [apply matchb_spec; vm_compute; reflexivity|]. exists bnd. split; [left; split; [exact (bchar_token bnd N H)|reflexivity]|reflexivity]. }
  exists [s_boundary ++ EQ :: bnd]. split; [constructor; [exact P|constructor]|]. replace (SEMI :: SP :: s_boundary ++ EQ :: bnd) with ([] ++ SEMI :: [SP] ++ (s_boundary ++ EQ :: bnd) ++ []) by (rewrite app_nil_r; reflexivity).
  apply (T_elem SEMI _ [] [SP] (s_boundary ++ EQ :: bnd) [] []); [constructor|repeat constructor|eauto|constructor].
Qed.

(** ** Field lines that can be sent *)

(** Two words with a space between are a field value. *)
Lemma two_words u c d v : Forall (fun b => visible b = true) (u ++ [c]) -> Forall (fun b => visible b = true) (d :: v) ->
  matchb field_line_rest (u ++ c :: SP :: d :: v) = true /\ trim (u ++ c :: SP :: d :: v) = u ++ c :: SP :: d :: v.
Proof.
  intros U V. apply Forall_app in U as [U C]. inversion C as [|? ? C' _]; subst. clear C. inversion V as [|? ? D V']; subst.
  assert (VC : forall b, visible b = true -> matches field_vchar [b]) by (intros b X; apply andb_true_iff in X as [X _]; apply matchb_spec; exact X).
  assert (NS : forall b, visible b = true -> is_sp_htab b = false) by (intros b X; apply andb_true_iff in X as [_ X]; apply negb_true_iff in X; exact X).
  assert (ST : forall w t, Forall (fun b => visible b = true) w -> matches (RStar field_content) t -> matches (RStar field_content) (w ++ t)).
  { intros w t W T. induction W as [|b w X _ IH]; [exact T|]. change ((b :: w) ++ t) with ([b] ++ (w ++ t)). apply MStarCons; [|exact IH].
    rewrite <- (app_nil_r [b]). apply MSeq; [exact (VC b X)|]. apply MAltR. constructor. }
  split.
  - apply matchb_spec. set (w := u ++ c :: SP :: d :: v). change w with ([] ++ w). apply MSeq; [apply MStarNil|]. rewrite <- (app_nil_r w).
    apply MSeq; [|apply MStarNil]. unfold w. apply ST; [exact U|]. change (c :: SP :: d :: v) with ([c; SP; d] ++ v). apply MStarCons.
    + change [c; SP; d] with ([c] ++ ([SP] ++ [d])). apply MSeq; [exact (VC c C')|]. apply MAltL. apply MSeq; [|exact (VC d D)].
      apply matchb_spec. reflexivity.
    + rewrite <- (app_nil_r v). apply ST; [exact V'|apply MStarNil].
  - assert (LT : forall b w, visible b = true -> ltrim (b :: w) = b :: w) by (intros b w X; cbn [ltrim]; rewrite (NS b X); reflexivity).
    unfold trim, rtrim. replace (ltrim (u ++ c :: SP :: d :: v)) with (u ++ c :: SP :: d :: v).
    2:{ symmetry. destruct U as [|b u X _]; apply LT; assumption. }
    replace (ltrim (rev (u ++ c :: SP :: d :: v))) with (rev (u ++ c :: SP :: d :: v)); [apply rev_involutive|]. symmetry.
    assert (LV : exists w e, d :: v = w ++ [e] /\ visible e = true).
    { destruct (exists_last (l := d :: v) ltac:(discriminate)) as (w & e & E). exists w, e. split; [exact E|]. rewrite E in V. apply Forall_app in V as [_ V].
      inversion V; assumption. }
    destruct LV as (w & e & E & X). rewrite E. change (u ++ c :: SP :: w ++ [e]) with (u ++ (c :: SP :: w) ++ [e]). rewrite app_assoc, rev_app_distr. apply LT. exact X.
Qed.

Lemma dec_visible n : Forall (fun b => visible b = true) (dec n).
Proof. exact (alpha_ok_sound visible content_length (dec n) ltac:(vm_compute; reflexivity) (proj1 (dec_ok n))). Qed.
Lemma bchar_visible b : bchar b = true -> visible b = true.
Proof. destruct b; vm_compute; intros H; first [reflexivity|discriminate H]. Qed.

Ltac allvis := repeat match goal with
  | |- Forall _ (dec _) => apply dec_visible
  | |- Forall _ (_ ++ _) => apply Forall_app; split
  | |- Forall _ (_ :: _) => apply Forall_cons; [reflexivity|]
  | |- Forall _ [] => apply Forall_nil
  end.
Definition s_byte : bytes := removelast s_bytes.
Lemma bytes_unit_ok d v : Forall (fun b => visible b = true) (d :: v) ->
  matchb field_line_rest (s_bytes ++ SP :: d :: v) = true /\ trim (s_bytes ++ SP :: d :: v) = s_bytes ++ SP :: d :: v.
Proof. intros V. change (s_bytes ++ SP :: d :: v) with (s_byte ++ x73 :: SP :: d :: v). apply two_words; [repeat (apply Forall_cons; [reflexivity|]); apply Forall_nil|exact V]. Qed.
Lemma field_ok_value n v : matchb field_name n = true -> matchb field_line_rest v = true /\ trim v = v -> field_ok (n, v) = true.
Proof. intros N [X Y]. unfold field_ok. cbn [fst snd]. rewrite N, X, Y. cbn [andb]. apply bytes_eqb_eq. reflexivity. Qed.

Lemma dec_cons n : exists d v, dec n = d :: v.
Proof.
  destruct (dec n) as [|d v] eqn:E; [|eauto]. exfalso. pose proof (proj1 (dec_ok n)) as M. rewrite E in M. apply matchb_spec in M. discriminate M.
Qed.
Lemma content_range_ok c : (exists a z len, c = CRSat a z len) \/ (exists len, c = CRUnsat len) -> field_ok (s_Content_Range, content_range c) = true.
Proof.
  intros H. apply field_ok_value; [vm_compute; reflexivity|]. destruct H as [(a & z & len & ->)|(len & ->)]; cbn [content_range].
  - destruct (dec_cons a) as (d & v & E). pose proof (dec_visible a) as V. rewrite E in *. cbn [List.app]. apply bytes_unit_ok.
    change (d :: v ++ x2d :: dec z ++ x2f :: dec len) with ((d :: v) ++ x2d :: dec z ++ x2f :: dec len). apply Forall_app. split; [exact V|]. allvis.
  - apply bytes_unit_ok. allvis.
Qed.

(** ** What a server writes (§15.3.7.2)

    The part for the range [p] of [data]: its range, with the complete
    length if it is known, and, a SHOULD, the type [ct] a 200 would have;
    other fields as it likes. *)
Definition PartFor (lv : level) (ct : list bytes) (data : bytes) (p : nat * nat) (t : bytes) : Prop :=
  exists fs, PartText fs (partial_body data p) t /\ Forall (fun f => field_ok f = true) fs /\
    (field_values s_content_range fs = [content_range (CRSat (fst p) (snd p) (length data))] \/
     (lv <> Should /\ field_values s_content_range fs = [content_range (CRSatU (fst p) (snd p))])) /\
    (lv = Should -> field_values s_content_type fs = ct).
Theorem part_for_obeys a b ct data p t : obeys a b -> PartFor a ct data p t -> PartFor b ct data p t.
Proof. intros O (fs & A & C & D & E). exists fs. destruct (obeys_facts a b O) as (_ & _ & F). split; [exact A|]. split; [exact C|]. split; [|intros X; exact (E (F X))].
  destruct D as [D|[N D]]; [left; exact D|right; split; [intros X; exact (N (F X))|exact D]].
Qed.
Definition boundary_ok (bnd : bytes) (ct : option bytes) (data : bytes) (parts : list (nat * nat)) : bool :=
  forallb bchar bnd && (1 <=? length bnd) && (length bnd <=? 70) &&
  forallb (fun p => negb (occurs (delimiter bnd) (part_text (part_fields ct (length data) p) (partial_body data p)))) parts &&
  match ct with Some t => field_ok (s_Content_Type, t) | None => true end.

Lemma boundary_facts bnd ct data parts : boundary_ok bnd ct data parts = true -> forallb bchar bnd = true /\ BoundaryOk bnd /\ bnd <> [] /\
  Apart bnd (map (fun p => part_text (part_fields ct (length data) p) (partial_body data p)) parts) /\ forall t, ct = Some t -> field_ok (s_Content_Type, t) = true.
Proof.
  unfold boundary_ok. rewrite !andb_true_iff, !Nat.leb_le. intros [[[[H L1] L2] O] T]. split; [exact H|]. split; [apply boundary_plain; [exact H|lia]|]. split; [intros ->; cbn in L1; lia|].
  split; [|intros t ->; exact T]. apply Forall_forall. intros t I. apply in_map_iff in I as (p & <- & I). rewrite forallb_forall in O. apply negb_true_iff. exact (O p I).
Qed.
Theorem multi_printed bnd ct data parts : boundary_ok bnd ct data parts = true -> parts <> [] ->
  let ts := map (fun p => part_text (part_fields ct (length data) p) (partial_body data p)) parts in MultiBody true bnd ts (multipart_body bnd ct data parts) /\ Apart bnd ts.
Proof.
  intros H N. destruct (boundary_facts _ _ _ _ H) as (_ & BO & _ & A & _). split; [|exact A]. split; [exact BO|]. split; [destruct parts; [congruence|discriminate]|]. clear H A.
  assert (G : exists w, crlf ++ multipart_body bnd ct data parts = delimiter bnd ++ w /\ Enclosed true bnd (map (fun p => part_text (part_fields ct (length data) p) (partial_body data p)) parts) w).
  { clear N. unfold multipart_body. induction parts as [|p parts (w & E & C)].
    - exists ([x2d; x2d] ++ [] ++ crlf). split; [unfold delimiter; cbn [flat_map]; rewrite <- !app_assoc; reflexivity|]. apply E_close; [split; [constructor|reflexivity]|]. right. exists []. reflexivity.
    - exists ([] ++ part_text (part_fields ct (length data) p) (partial_body data p) ++ delimiter bnd ++ w). split.
      + cbn [flat_map]. rewrite <- E. unfold part_bytes, part_text, delimiter. rewrite <- !app_assoc. reflexivity.
      + cbn [map]. apply E_part; [split; [constructor|reflexivity]| |exact C]. eexists. reflexivity. }
  destruct G as (w & E & C). exists [], w. auto.
Qed.
Lemma parts_printed lv ct data parts : (forall t, ct = Some t -> field_ok (s_Content_Type, t) = true) ->
  Forall (fun p => fst p <= snd p < length data) parts ->
  Forall2 (PartFor lv (match ct with Some t => [t] | None => [] end) data) parts (map (fun p => part_text (part_fields ct (length data) p) (partial_body data p)) parts).
Proof.
  intros T. induction 1 as [|p l B1 _ IH]; [constructor|]. constructor; [|exact IH]. exists (part_fields ct (length data) p). split; [apply part_printed|]. split; [|split].
  - apply Forall_app. split; [destruct ct as [t|]; repeat constructor; exact (T t eq_refl)|]. repeat constructor. apply content_range_ok. left. eauto.
  - left. unfold part_fields. destruct ct; reflexivity.
  - intros _. unfold part_fields. destruct ct; reflexivity.
Qed.
