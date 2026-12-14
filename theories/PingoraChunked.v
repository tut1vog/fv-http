(** * Pingora 0.9.1: the chunked request body, on top of httparse.

    The model transcribes, from Pingora 0.9.1 (tag 0.9.1, commit f86ffda5)
    and httparse 1.10.1 (the version Pingora's ["httparse = "1""] resolves
    to; [parse_chunk_size] is unchanged up to fv-httparse's pinned commit
    226f30c2):
    - [httparse::parse_chunk_size] (httparse src/lib.rs): [hp_cs].  Up to
      16 hex digits; after them SP/HTAB and then ";", or ";" at once;
      after ";" any byte at all, LF included, until a CR, which must be
      followed by LF.  No digit at all is size 0.
    - [BodyReader::parse_chunked_buf] and [do_read_chunked_body]
      (pingora-core src/protocols/http/v1/body.rs): a chunk of size [n] is
      [n] data bytes and then exactly CR LF ([validate_crlf]); size 0 ends
      the chunks.
    - [do_read_chunked_body_final] and [parse_trailers_end] (same file):
      after the last chunk, the reader only looks for CR LF CR LF.  A line
      may hold any byte but CR and LF, a CR must be followed by LF, and a
      bare LF is an error ([pg_tr]).  The trailers are discarded.

    The model sees the whole input at once; [PMore] means "more bytes
    needed".  What it leaves out only makes Pingora reject more: the 8 KiB
    limit on an incomplete chunk-size line ([PARTIAL_CHUNK_HEAD_LIMIT],
    checked only while the line is incomplete, so whether it fires depends
    on how the bytes arrive), the 64 KiB trailer limit, and sizes that do
    not fit in usize (none on 64-bit targets: 16 hex digits fit in u64).

    Main results:
    - [pg_chunked_agree]: framing agreement with every profile.  When
      Pingora and an RFC receiver with any profile both accept a chunked
      body, they read the same body and stop at the same byte.
    - [pg_dev_*]: each deviation is used: Pingora accepts the input and no
      profile accepts it as a chunked body.
    - [pg_lf_split]: the LF that Pingora lets through inside a chunk
      extension is a boundary for a reader that ends chunk lines at a bare
      LF (an RFC deviation; Go's net/http before 1.24.2, CVE-2025-22871).
      On one input both accept and stop at different bytes. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation Mono Exec Complete
  NgxChunked HapReqLine HapChunked.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** httparse::parse_chunk_size *)

Inductive csres := CSDone (size : nat) (rest : bytes) | CSPartial | CSErr.

(** [cnt]: digits read; [insz]: [in_chunk_size]; [inext]: [in_ext].  The
    match arms in source order: a hex digit while [in_chunk_size] (more
    than 16 is an error); CR, which must be followed by LF; ";" outside an
    extension; SP/HTAB between the size and ";"; SP/HTAB right after the
    size; any byte inside an extension; anything else is an error.
    [hexval] (from [NgxChunked]) computes the same digit value as both
    digit arms. *)
Fixpoint hp_cs (cnt size : nat) (insz inext : bool) (x : bytes) : csres :=
  match x with
  | [] => CSPartial
  | b :: x' =>
      match (if insz then NgxChunked.hexval b else None) with
      | Some v => if 15 <? cnt then CSErr else hp_cs (S cnt) (size * 16 + v) insz inext x'
      | None =>
          if byte_eqb b CR then
            match x' with
            | [] => CSPartial
            | c :: x'' => if byte_eqb c LF then CSDone size x'' else CSErr
            end
          else if byte_eqb b x3b && negb inext then hp_cs cnt size false true x'
          else if is_sp_htab b && negb inext && negb insz then hp_cs cnt size insz inext x'
          else if is_sp_htab b && insz then hp_cs cnt size false inext x'
          else if inext then hp_cs cnt size insz inext x'
          else CSErr
      end
  end.

Definition hp_chunk_size (x : bytes) : csres := hp_cs 0 0 true false x.

(** ** Pingora's reader *)

Inductive pres := PDone (body rest : bytes) | PErr | PMore.

(** The trailer scan of [do_read_chunked_body_final]: [TStart] is
    "end_read = 2" (just after a CR LF), [TLine] "end_read = 0" (inside a
    line), [TLineCR] "end_read = 1", [TEndCR] "end_read = 3". *)
Inductive tst := TStart | TLine | TLineCR | TEndCR.

Fixpoint pg_tr (st : tst) (x : bytes) : pres :=
  match x with
  | [] => PMore
  | b :: x' =>
      match st with
      | TStart => if byte_eqb b CR then pg_tr TEndCR x' else if byte_eqb b LF then PErr else pg_tr TLine x'
      | TLine => if byte_eqb b CR then pg_tr TLineCR x' else if byte_eqb b LF then PErr else pg_tr TLine x'
      | TLineCR => if byte_eqb b LF then pg_tr TStart x' else PErr
      | TEndCR => if byte_eqb b LF then PDone [] x' else PErr
      end
  end.

(** The CR LF after the data ([validate_crlf]). *)
Definition after_data (z : bytes) : option (option bytes) :=
  match z with
  | [] => Some None
  | [a] => if byte_eqb a CR then Some None else None
  | a :: c :: z' => if byte_eqb a CR && byte_eqb c LF then Some (Some z') else None
  end.

Fixpoint pg_run (fuel : nat) (x : bytes) : pres :=
  match fuel with
  | 0 => PMore
  | S f =>
      match hp_chunk_size x with
      | CSErr => PErr
      | CSPartial => PMore
      | CSDone n r =>
          if n =? 0 then pg_tr TStart r
          else if length r <? n then PMore
          else match after_data (skipn n r) with
               | None => PErr
               | Some None => PMore
               | Some (Some r') =>
                   match pg_run f r' with
                   | PDone b r2 => PDone (firstn n r ++ b) r2
                   | o => o
                   end
               end
      end
  end.

Definition pg_chunked (x : bytes) : pres := pg_run (S (length x)) x.

(** ** httparse on an RFC chunk line *)

Definition no_cr (u : bytes) : Prop := Forall (fun b => b <> CR) u.

Lemma first_cr c : In CR c -> exists a b, c = a ++ CR :: b /\ no_cr a.
Proof.
  induction c as [|e c IH]; intros H; [destruct H|].
  destruct (Byte.byte_eq_dec e CR) as [->|Hne].
  - exists [], c. split; [reflexivity|constructor].
  - destruct H as [H|H]; [congruence|]. destruct (IH H) as (a & b & -> & Ha).
    exists (e :: a), b. split; [reflexivity|constructor; auto].
Qed.

Lemma hp_cr_step cnt size insz inext c z :
  hp_cs cnt size insz inext (CR :: c :: z) = if byte_eqb c LF then CSDone size z else CSErr.
Proof. simpl. destruct insz; reflexivity. Qed.

Lemma beq_false a b : a <> b -> byte_eqb a b = false.
Proof. intros H. destruct (byte_eqb a b) eqn:E; [apply byte_eqb_eq in E; contradiction|reflexivity]. Qed.

(** Whatever the state, httparse either fails before the first CR or
    decides there. *)
Lemma hp_first_cr a c z : no_cr a -> forall cnt size insz inext n r,
  hp_cs cnt size insz inext (a ++ CR :: c :: z) = CSDone n r -> c = LF /\ r = z.
Proof.
  induction 1 as [|b a Hb _ IH]; intros cnt size insz inext n r H.
  - rewrite app_nil_l, hp_cr_step in H. destruct (byte_eqb c LF) eqn:E; [|discriminate].
    apply byte_eqb_eq in E. injection H as _ <-. auto.
  - cbn [hp_cs pg_tr pg_run app length] in H. rewrite (beq_false b CR Hb) in H.
    destruct (if insz then NgxChunked.hexval b else None) as [v|].
    + destruct (15 <? cnt); [discriminate|]. eapply IH; exact H.
    + destruct (byte_eqb b x3b && negb inext); [eapply IH; exact H|].
      destruct (is_sp_htab b && negb inext && negb insz); [eapply IH; exact H|].
      destruct (is_sp_htab b && insz); [eapply IH; exact H|].
      destruct inext; [eapply IH; exact H|discriminate].
Qed.

Lemma hp_ext_tail r x1 : no_cr r -> forall cnt size,
  hp_cs cnt size false true (r ++ CR :: LF :: x1) = CSDone size x1.
Proof.
  induction 1 as [|b r Hb _ IH]; intros cnt size.
  - reflexivity.
  - cbn [hp_cs pg_tr pg_run app length]. rewrite (beq_false b CR Hb). rewrite andb_false_r.
    destruct (is_sp_htab b); cbn [hp_cs pg_tr pg_run app length]; apply IH.
Qed.

Lemma hp_ws r : forall w cnt size, Forall (fun b => is_sp_htab b = true) w ->
  hp_cs cnt size false false (w ++ r) = hp_cs cnt size false false r.
Proof.
  intros w cnt size H. induction H as [|b w Hb _ IH]; [reflexivity|].
  cbn [hp_cs pg_tr pg_run app length]. assert (Hc : byte_eqb b CR = false) by (unfold is_sp_htab in Hb; destruct b; try discriminate; reflexivity).
  assert (Hs : byte_eqb b x3b = false) by (unfold is_sp_htab in Hb; destruct b; try discriminate; reflexivity).
  rewrite Hc, Hs, Hb. cbn [hp_cs pg_tr pg_run app length]. exact IH.
Qed.

Lemma bws_sp w : matches BWS w -> Forall (fun b => is_sp_htab b = true) w.
Proof.
  intros H. apply (alpha_ok_sound is_sp_htab BWS w); [vm_compute; reflexivity|exact H].
Qed.

Lemma ext_nocr ext : matches chunk_ext ext -> no_cr ext.
Proof.
  intros H. pose proof (alpha_ok_sound crf _ _ crf_chunk_ext H) as F.
  eapply Forall_impl; [|exact F]. intros b Hb ->. discriminate Hb.
Qed.

(** An RFC extension: empty, or BWS ";" and then no CR. *)
Lemma ext_shape ext : matches chunk_ext ext ->
  ext = [] \/ exists w r, ext = w ++ x3b :: r /\ Forall (fun b => is_sp_htab b = true) w /\ no_cr r.
Proof.
  intros H. pose proof (ext_nocr _ H) as Hn.
  apply star_iff in H as [->|(u & v & _ & -> & Hu & _)]; [left; reflexivity|right].
  apply seq_iff in Hu as (w & u2 & -> & Hw & Hu2).
  apply seq_iff in Hu2 as (s & u3 & -> & Hs & _).
  inversion Hs as [| ? ? c Hrng | | | | |]; subst.
  assert (Ec : c = x3b) by (apply bnat_inj; change (bnat x3b) with 59 in *; lia). subst c.
  exists w, (u3 ++ v). split; [rewrite <- !app_assoc; reflexivity|split; [exact (bws_sp _ Hw)|]].
  rewrite <- !app_assoc in Hn. apply Forall_app in Hn as [_ Hn]. inversion Hn; subst. exact H2.
Qed.

Lemma hp_semi cnt size insz y : hp_cs cnt size insz false (x3b :: y) = hp_cs cnt size false true y.
Proof. destruct insz; reflexivity. Qed.

Lemma hp_sp_first cnt size b y : is_sp_htab b = true ->
  hp_cs cnt size true false (b :: y) = hp_cs cnt size false false y.
Proof.
  intros Hb. assert (E : b = SP \/ b = HTAB) by (unfold is_sp_htab in Hb; apply orb_true_iff in Hb as [H|H]; apply byte_eqb_eq in H; auto).
  destruct E as [-> | ->]; reflexivity.
Qed.

Lemma hp_after_size cnt size ext x1 : matches chunk_ext ext ->
  hp_cs cnt size true false (ext ++ CR :: LF :: x1) = CSDone size x1.
Proof.
  intros H. destruct (ext_shape _ H) as [->|(w & r & -> & Hw & Hr)]; [reflexivity|].
  rewrite <- app_assoc. destruct w as [|b w].
  - rewrite app_nil_l. change ((x3b :: r) ++ CR :: LF :: x1) with (x3b :: (r ++ CR :: LF :: x1)).
    rewrite hp_semi. apply hp_ext_tail. exact Hr.
  - inversion Hw as [|? ? Hb Hw']; subst. rewrite <- app_comm_cons. rewrite hp_sp_first by exact Hb.
    rewrite hp_ws by exact Hw'. change ((x3b :: r) ++ CR :: LF :: x1) with (x3b :: (r ++ CR :: LF :: x1)).
    rewrite hp_semi. apply hp_ext_tail. exact Hr.
Qed.

Definition hexacc (acc : nat) (hs : bytes) : nat :=
  fold_left (fun a b => a * 16 + hex_digit_value b) hs acc.

Lemma hp_digits hs y : Forall (fun b => is_hexdig b = true) hs -> forall cnt size,
  cnt + length hs <= 16 ->
  hp_cs cnt size true false (hs ++ y) = hp_cs (cnt + length hs) (hexacc size hs) true false y.
Proof.
  induction 1 as [|b hs Hb _ IH]; intros cnt size Hl.
  - rewrite Nat.add_0_r. reflexivity.
  - cbn [hp_cs pg_tr pg_run app length] in Hl |- *. rewrite (NgxChunked.hexval_hex b Hb).
    replace (15 <? cnt) with false by (symmetry; apply Nat.ltb_ge; lia).
    rewrite IH by lia. f_equal. lia.
Qed.

Lemma hp_too_long hs y : Forall (fun b => is_hexdig b = true) hs -> 16 < length hs ->
  forall n r, hp_chunk_size (hs ++ y) <> CSDone n r.
Proof.
  intros H Hl n r. unfold hp_chunk_size.
  destruct (Nat.le_exists_sub 16 (length hs)) as (k & Ek & _); [lia|].
  rewrite <- (firstn_skipn 16 hs). rewrite <- app_assoc.
  rewrite hp_digits.
  2:{ rewrite <- (firstn_skipn 16 hs) in H. apply Forall_app in H as [H _]. exact H. }
  2:{ rewrite length_firstn. lia. }
  rewrite length_firstn. replace (Nat.min 16 (length hs)) with 16 by lia.
  destruct (skipn 16 hs) as [|d rest] eqn:Es.
  - exfalso. assert (length (skipn 16 hs) = length hs - 16) by apply length_skipn. rewrite Es in H0. simpl in H0. lia.
  - assert (Hd : is_hexdig d = true).
    { rewrite <- (firstn_skipn 16 hs) in H. apply Forall_app in H as [_ H]. rewrite Es in H. inversion H. auto. }
    cbn [hp_cs pg_tr pg_run app length]. rewrite (NgxChunked.hexval_hex d Hd). discriminate.
Qed.

Lemma hexacc_value hs : hexacc 0 hs = hex_value hs.
Proof. reflexivity. Qed.

(** The key fact: on a line that a receiver with any profile reads as an
    RFC chunk line, httparse reads the same size and stops at the same
    byte (or fails). *)
Lemma hp_rfc_line bcr x hs ext x1 n r :
  line false bcr x = LOk (hs ++ ext) x1 ->
  hs <> [] -> Forall (fun b => is_hexdig b = true) hs -> matches chunk_ext ext ->
  hp_chunk_size x = CSDone n r -> n = hex_value hs /\ r = x1.
Proof.
  intros E Hne Hh He H. unfold line in E.
  destruct (next_line false x) as [c0 x0| |] eqn:En; try discriminate.
  injection E as Ec <-. apply next_line_inv in En as [-> Hlf].
  (* a CR inside the line: httparse fails there *)
  destruct (in_dec Byte.byte_eq_dec CR c0) as [Hin|Hnin].
  - exfalso. destruct (first_cr _ Hin) as (a & b & -> & Ha).
    rewrite <- app_assoc in H. cbn [hp_cs pg_tr pg_run app length] in H. destruct b as [|c b].
    + destruct (hp_first_cr a CR (LF :: x0) Ha 0 0 true false n r H) as [E _]. discriminate E.
    + destruct (hp_first_cr a c (b ++ CR :: LF :: x0) Ha 0 0 true false n r H) as [E _].
      subst c. apply Hlf. apply in_app_iff. right. right. left. reflexivity.
  - assert (Hc0 : (if bcr then map (sub_byte CR SP) c0 else c0) = c0).
    { destruct bcr; [|reflexivity]. apply map_sub_id. apply Forall_forall. intros b Hb.
      destruct (byte_eqb b CR) eqn:Eb; [apply byte_eqb_eq in Eb; subst; contradiction|reflexivity]. }
    assert (Ec' : c0 = hs ++ ext) by (rewrite <- Hc0; first [exact Ec | symmetry; exact Ec]). subst c0. rewrite <- app_assoc in H.
    destruct (Nat.le_gt_cases (length hs) 16) as [Hl|Hl].
    + unfold hp_chunk_size in H. rewrite (hp_digits hs _ Hh 0 0) in H by (simpl; lia).
      rewrite hp_after_size in H by exact He. injection H as <- <-. split; reflexivity.
    + exfalso. exact (hp_too_long hs _ Hh Hl n r H).
Qed.

(** ** Pingora's trailer scan on an RFC trailer section *)

Lemma pg_tr_line c z : no_cr c -> ~ In LF c -> pg_tr TLine (c ++ z) = pg_tr TLine z.
Proof.
  intros Hc Hl. induction Hc as [|b c Hb _ IH]; [reflexivity|].
  cbn [hp_cs pg_tr pg_run app length]. rewrite (beq_false b CR Hb).
  rewrite (beq_false b LF) by (intros ->; apply Hl; left; reflexivity).
  apply IH. intros Hi. apply Hl. right. exact Hi.
Qed.

Lemma nocrlf_iff b : nocrlf b = true <-> b <> CR /\ b <> LF.
Proof.
  unfold nocrlf, hap_crlf. rewrite negb_true_iff, orb_false_iff.
  split; intros [H1 H2]; split.
  - intros ->. rewrite beq_refl in H1. discriminate.
  - intros ->. rewrite beq_refl in H2. discriminate.
  - apply beq_false. exact H1.
  - apply beq_false. exact H2.
Qed.

Lemma pg_tr_body st x b r : pg_tr st x = PDone b r -> b = [].
Proof.
  revert st. induction x as [|c x IH]; intros st H; [discriminate|].
  destruct st; cbn [pg_tr] in H;
    repeat match type of H with context [if ?e then _ else _] => destruct e end;
    try discriminate; try (injection H as <- _; reflexivity); eauto.
Qed.

Lemma pg_tr_line_inv x r : pg_tr TLine x = PDone [] r ->
  exists c z, x = c ++ CR :: LF :: z /\ all nocrlf c /\ pg_tr TStart z = PDone [] r.
Proof.
  induction x as [|b x IH]; intros H; [discriminate|]. cbn [hp_cs pg_tr pg_run app length] in H.
  destruct (byte_eqb b CR) eqn:Ec.
  - apply byte_eqb_eq in Ec. subst b. destruct x as [|c x]; [discriminate|]. cbn [hp_cs pg_tr pg_run app length] in H.
    destruct (byte_eqb c LF) eqn:El; [|discriminate]. apply byte_eqb_eq in El. subst c.
    exists [], x. split; [reflexivity|split; [constructor|exact H]].
  - destruct (byte_eqb b LF) eqn:El; [discriminate|].
    destruct (IH H) as (c & z & -> & Hc & Hz). exists (b :: c), z. split; [reflexivity|split; [|exact Hz]].
    constructor; [|exact Hc]. apply nocrlf_iff. split; intros ->; [rewrite beq_refl in Ec|rewrite beq_refl in El]; discriminate.
Qed.

Lemma pg_tr_start_inv x r : pg_tr TStart x = PDone [] r ->
  x = CR :: LF :: r \/
  exists c z, x = c ++ CR :: LF :: z /\ c <> [] /\ all nocrlf c /\ pg_tr TStart z = PDone [] r.
Proof.
  destruct x as [|b x]; intros H; [discriminate|]. cbn [hp_cs pg_tr pg_run app length] in H.
  destruct (byte_eqb b CR) eqn:Ec.
  - apply byte_eqb_eq in Ec. subst b. left. destruct x as [|c x]; [discriminate|]. cbn [hp_cs pg_tr pg_run app length] in H.
    destruct (byte_eqb c LF) eqn:El; [|discriminate]. apply byte_eqb_eq in El. subst c.
    injection H as <-. reflexivity.
  - destruct (byte_eqb b LF) eqn:El; [discriminate|]. right.
    destruct (pg_tr_line_inv x r H) as (c & z & -> & Hc & Hz). exists (b :: c), z.
    split; [reflexivity|split; [discriminate|split; [|exact Hz]]].
    constructor; [|exact Hc]. apply nocrlf_iff. split; intros ->; [rewrite beq_refl in Ec|rewrite beq_refl in El]; discriminate.
Qed.

Lemma pline_crlf p pos y : pline p pos (CR :: LF :: y) = LOk [] y.
Proof. unfold pline, line. destruct (bare_cr p pos); reflexivity. Qed.

Lemma pline_nocrlf_line p pos c z : all nocrlf c -> pline p pos (c ++ CR :: LF :: z) = LOk c z.
Proof.
  intros Hc. unfold pline, line, next_line.
  change (c ++ CR :: LF :: z) with (c ++ [CR; LF] ++ z).
  rewrite (no_crlf_split c [CR; LF] z Hc (or_introl eq_refl)). simpl. rewrite strip_cr_app'.
  destruct (bare_cr p pos); [rewrite map_sub_nocr by exact Hc|]; reflexivity.
Qed.

(** Pingora ends the trailer section where a receiver with any profile
    does, whenever both accept. *)
Lemma pline_pg p pos x c x1 r : pg_tr TStart x = PDone [] r -> pline p pos x = LOk c x1 ->
  (c = [] /\ x1 = r) \/ (c <> [] /\ pg_tr TStart x1 = PDone [] r).
Proof.
  intros H E. destruct (pg_tr_start_inv x r H) as [->|(c0 & z & -> & Hne & Hc & Hz)].
  - rewrite pline_crlf in E. injection E as <- <-. left. auto.
  - rewrite pline_nocrlf_line in E by exact Hc. injection E as <- <-. right. auto.
Qed.

Lemma pg_tr_fields p pos cur first x tr x' : Fields p pos cur first x tr x' ->
  forall r, pg_tr TStart x = PDone [] r -> x' = r.
Proof.
  induction 1 as [cur first x x' o E _ | cur first x x1 n r0 o fs x' E _ _ _ IH
                 | cur first x x1 n w r0 o fs x' _ E _ _ _ _ _ IH
                 | x x1 b c fs x' _ E _ _ IH | first x x1 n r0 b c k fs x' _ E _ _ IH];
    intros r H; destruct (pline_pg _ _ _ _ _ _ H E) as [[Ec Ex]|[Ec Ex]].
  - exact Ex.
  - contradiction.
  - exfalso. apply (f_equal (@length byte)) in Ec. rewrite length_app in Ec. simpl in Ec. lia.
  - exact (IH _ Ex).
  - exfalso. apply (f_equal (@length byte)) in Ec. rewrite !length_app in Ec. simpl in Ec. lia.
  - exact (IH _ Ex).
  - discriminate.
  - exact (IH _ Ex).
  - discriminate.
  - exact (IH _ Ex).
Qed.

(** ** Framing agreement *)

Lemma chunk_line_shape p x hs ext x1 :
  line false (bare_cr_chunk p) x = LOk (hs ++ ext) x1 -> matches chunk_size hs -> matches chunk_ext ext ->
  forall n r, hp_chunk_size x = CSDone n r -> n = hex_value hs /\ r = x1.
Proof.
  intros E Hh He n r H. destruct (plus_charclass _ _ hexdig_cc Hh) as [Hne Fh].
  exact (hp_rfc_line _ _ _ _ _ _ _ E Hne Fh He H).
Qed.

Lemma pg_run_agree p : forall f x b r d tr x',
  pg_run f x = PDone b r -> Chunked p x d tr x' -> b = d /\ r = x'.
Proof.
  induction f as [|f IH]; intros x b r d tr x' H HC; [discriminate|].
  cbn [hp_cs pg_tr pg_run app length] in H. destruct (hp_chunk_size x) as [n r1| |] eqn:Ehp; try discriminate.
  destruct HC as [x x1 zs ext tr x' E Hz He HF | x x1 hs ext d x2 data tr x' E Hh He Hp Hl -> HC].
  - assert (Hzs : matches chunk_size zs).
    { apply plus_of; [exact (not_nullable_nonempty _ _ zeros_nn Hz)|exact (alpha_ok_sound _ _ _ zeros_hexdig Hz)]. }
    destruct (chunk_line_shape p x zs ext x1 E Hzs He n r1 Ehp) as [-> ->].
    rewrite hex_value_zeros in H.
    2:{ eapply Forall_impl; [|exact (alpha_ok_sound _ _ _ zeros_zero Hz)]. intros c Hc. apply byte_eqb_eq. exact Hc. }
    rewrite Nat.eqb_refl in H. pose proof (pg_tr_body _ _ _ _ H) as ->.
    split; [reflexivity|]. symmetry. exact (pg_tr_fields _ _ _ _ _ _ _ HF _ H).
  - destruct (chunk_line_shape p x hs ext _ E Hh He n r1 Ehp) as [-> ->].
    replace (hex_value hs =? 0) with false in H by (symmetry; apply Nat.eqb_neq; lia).
    rewrite length_app in H. replace (length d + length (CR :: LF :: x2) <? hex_value hs) with false in H
      by (symmetry; apply Nat.ltb_ge; simpl; lia).
    rewrite <- Hl in H. rewrite skipn_app_len in H.
    replace (after_data (CR :: LF :: x2)) with (Some (Some x2)) in H by reflexivity.
    destruct (pg_run f x2) as [b2 r2| |] eqn:E2; try discriminate.
    injection H as <- <-. destruct (IH _ _ _ _ _ _ E2 HC) as [-> ->].
    rewrite firstn_app_len. auto.
Qed.

Theorem pg_chunked_agree p x b r d tr x' :
  pg_chunked x = PDone b r -> Chunked p x d tr x' -> b = d /\ r = x'.
Proof. apply pg_run_agree. Qed.

(** ** The deviations, each used

    For each input below Pingora reads a chunked body, and no profile
    accepts the input as a chunked body: [Chunked p] implies
    [Chunked lenient] ([Chunked_mono]), which [chunk_loop] decides
    ([chunk_loop_complete]). *)

Lemma no_chunked w :
  match chunk_loop lenient (S (length w)) w with Ok _ _ => false | _ => true end = true ->
  forall p d tr x', ~ Chunked p w d tr x'.
Proof.
  intros H p d tr x' HC. apply (Chunked_mono p lenient (profile_le_lenient p)) in HC.
  destruct (chunk_loop_complete lenient _ _ _ _ HC (S (length w)) (Nat.lt_succ_diag_r _)) as (tr' & E & _).
  rewrite E in H. discriminate.
Qed.

Definition crlf : bytes := [CR; LF].

Ltac pg_witness := split; [vm_compute; reflexivity|apply no_chunked; vm_compute; reflexivity].

(** A chunk-size line with no digit is size 0: httparse never checks that
    a digit was read (see the comment on httparse issue 149 in body.rs,
    which handles the zero size but not the missing digit). *)
Definition w_empty_size : bytes := crlf ++ crlf.
Theorem pg_dev_empty_size :
  pg_chunked w_empty_size = PDone [] [] /\ forall p d tr x', ~ Chunked p w_empty_size d tr x'.
Proof. pg_witness. Qed.

(** SP after the digits, with no extension after it. *)
Definition w_size_ws : bytes := s2b "1 " ++ crlf ++ s2b "X" ++ crlf ++ s2b "0" ++ crlf ++ crlf.
Theorem pg_dev_size_ws :
  pg_chunked w_size_ws = PDone (s2b "X") [] /\ forall p d tr x', ~ Chunked p w_size_ws d tr x'.
Proof. pg_witness. Qed.

(** After ";" any byte is skipped: here an extension with no name. *)
Definition w_ext_any : bytes := s2b "1;=" ++ crlf ++ s2b "X" ++ crlf ++ s2b "0" ++ crlf ++ crlf.
Theorem pg_dev_ext_any :
  pg_chunked w_ext_any = PDone (s2b "X") [] /\ forall p d tr x', ~ Chunked p w_ext_any d tr x'.
Proof. pg_witness. Qed.

(** After ";" even LF is skipped: the chunk-size line runs on to the
    next CR LF. *)
Definition w_ext_lf : bytes := s2b "1;a" ++ [LF] ++ s2b "b" ++ crlf ++ s2b "X" ++ crlf ++ s2b "0" ++ crlf ++ crlf.
Theorem pg_dev_ext_lf :
  pg_chunked w_ext_lf = PDone (s2b "X") [] /\ forall p d tr x', ~ Chunked p w_ext_lf d tr x'.
Proof. pg_witness. Qed.

(** A trailer line is not checked against the field-line grammar. *)
Definition w_trailer : bytes := s2b "0" ++ crlf ++ s2b "foo" ++ crlf ++ crlf.
Theorem pg_dev_trailer :
  pg_chunked w_trailer = PDone [] [] /\ forall p d tr x', ~ Chunked p w_trailer d tr x'.
Proof. pg_witness. Qed.

(** ** Where the LF in an extension moves a boundary

    [lf_chunked] is a reader that ends every chunk line at the first LF
    (dropping one CR before it), reads the leading hex digits as the size
    and skips the rest of the line, then reads the data and a CR LF; after
    the last chunk it skips lines up to an empty one.  It is not a model
    of a particular implementation: it is the reading that RFC 9112 does
    not allow for chunk lines (bare LF is a line terminator only for the
    start-line and fields, §2.2) and that Go's net/http had before 1.24.2
    (CVE-2025-22871).  On [w_split] both readers accept and stop at
    different bytes: a front end with that reading forwarding the bytes
    unchanged to Pingora would hand Pingora one more request than it
    sent, or the other way round. *)

Definition lf_line (x : bytes) : option (bytes * bytes) :=
  match split_lf x with
  | Some (raw, x') => Some (match strip_cr raw with Some c => c | None => raw end, x')
  | None => None
  end.

Fixpoint lf_trailers (fuel : nat) (x : bytes) : pres :=
  match fuel with
  | 0 => PMore
  | S f => match lf_line x with
           | None => PMore
           | Some ([], x') => PDone [] x'
           | Some (_, x') => lf_trailers f x'
           end
  end.

Fixpoint lf_run (fuel : nat) (x : bytes) : pres :=
  match fuel with
  | 0 => PMore
  | S f =>
      match lf_line x with
      | None => PMore
      | Some (c, x1) =>
          let hs := fst (span is_hexdig c) in
          if is_nil hs then PErr
          else let n := hex_value hs in
          if n =? 0 then lf_trailers (S (length x1)) x1
          else if length x1 <? n then PMore
          else match after_data (skipn n x1) with
               | None => PErr
               | Some None => PMore
               | Some (Some x2) =>
                   match lf_run f x2 with
                   | PDone b r => PDone (firstn n x1 ++ b) r
                   | o => o
                   end
               end
      end
  end.

Definition lf_chunked (x : bytes) : pres := lf_run (S (length x)) x.

Definition w_split : bytes :=
  s2b "5;a" ++ [LF] ++ s2b "bcd" ++ crlf ++ crlf ++ s2b "0" ++ crlf ++ crlf ++ s2b "0" ++ crlf ++ crlf.

Theorem pg_lf_split :
  pg_chunked w_split = PDone (crlf ++ s2b "0" ++ crlf) [] /\
  lf_chunked w_split = PDone (s2b "bcd" ++ crlf) (s2b "0" ++ crlf ++ crlf) /\
  forall p d tr x', ~ Chunked p w_split d tr x'.
Proof.
  split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]].
  apply no_chunked. vm_compute. reflexivity.
Qed.
