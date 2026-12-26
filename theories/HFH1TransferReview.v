(** RFC 9112 §§7, 7.1.1, 7.3, 7.4. Recommendations below are
    independent of the grammar of an incoming message. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Complete H1Ser ClientReq
  HFContext HFStatus HFClient HFDecode HFH1CoverageTransfer HFH1Detail.
Import ListNotations.

(** §7.4. The restriction is on the client, including a proxy acting
    as client. [coding_name] lowercases the token before any parameters. *)
Theorem te_excludes_chunked lv c q :
  HFClient.ClientReq lv c q ->
  ~ In s_chunked (map coding_name (list_elems (field_values s_te_n (req_fields q)))).
Proof.
  intros (O & _). unfold client_ok in O. cbv zeta in O.
  rewrite !andb_true_iff in O. destruct O as [[[[[[_ O] _] _] _] _] _].
  apply negb_true_iff in O. rewrite <- mem_In. congruence.
Qed.

(** §§7, 7.3. The registry and the classification of program names
    are supplied by the caller. The advice concerns future names. *)
Definition NamesListed (lv : level) (listed : bytes -> Prop) (fs : list field) :=
  lv = Should -> Forall (fun entry => listed (coding_name entry)) (Entries fs).

Theorem transfer_name_listed listed fs entry :
  NamesListed Should listed fs -> In entry (Entries fs) -> listed (coding_name entry).
Proof. intros L E. specialize (L eq_refl). rewrite Forall_forall in L. exact (L _ E). Qed.

Definition NewCoding lv known content reviewed purpose (program : bytes -> Prop) r :=
  Register lv known content reviewed purpose r /\
  (lv = Should -> ~ program (lower (coding r))).

Theorem avoids_program_name known content reviewed purpose program r :
  NewCoding Should known content reviewed purpose program r ->
  ~ program (lower (coding r)).
Proof. intros [_ N]. exact (N eq_refl). Qed.

Theorem advice_optional known content reviewed purpose program r listed fs :
  Register Must known content reviewed purpose r ->
  NewCoding Must known content reviewed purpose program r /\ NamesListed Must listed fs.
Proof. intros R. split; [split; [exact R|]|]; discriminate. Qed.

(** §7.1.1. Measure the actual extension suffix, including BWS and
    separators, once per size line. Stop at the zero chunk, before trailers.
    This projection assumes a valid parse. It is not a syntax checker. *)
Fixpoint measure (p : Profile) (fuel : nat) (x : bytes) : nat :=
  match fuel with
  | 0 => 0
  | S f =>
    match line false (bare_cr_chunk p) x with
    | LOk s tail =>
      let '(digits, ext) := span is_hexdig s in
      length ext +
      match hex_value digits with
      | 0 => 0
      | S n => measure p f (skipn (S n + 2) tail)
      end
    | _ => 0
    end
  end.

Definition total p x := measure p (S (length x)) x.

(** A witness follows the same lines, data, trailers and boundary as Chunked. *)
Inductive Measured (p : Profile) : bytes -> bytes -> list field -> bytes -> nat -> Prop :=
| Last x tail zs ext tr rest :
    line false (bare_cr_chunk p) x = LOk (zs ++ ext) tail ->
    matches zeros zs -> matches chunk_ext ext ->
    Fields p PTrailer None false tail tr rest ->
    Measured p x [] tr rest (length ext)
| More x tail hs ext d next data tr rest n :
    line false (bare_cr_chunk p) x = LOk (hs ++ ext) tail ->
    matches chunk_size hs -> matches chunk_ext ext ->
    0 < hex_value hs -> length d = hex_value hs ->
    tail = d ++ CR :: LF :: next ->
    Measured p next data tr rest n ->
    Measured p x (d ++ data) tr rest (length ext + n).

Lemma measurement_exact p x b tr rest n :
  Measured p x b tr rest n ->
  forall fuel, length x < fuel -> measure p fuel x = n.
Proof.
  induction 1 as [x tail zs ext tr rest L Z E T|
    x tail hs ext d next data tr rest n L H E P D A M IH];
    intros [|f] F; try lia; cbn [measure]; rewrite L.
  - rewrite (size_ext _ _ (or_intror Z) E), (zeros_value _ Z), Nat.add_0_r. reflexivity.
  - rewrite (size_ext _ _ (or_introl H) E).
    pose proof (line_length _ _ _ _ _ L) as B. subst tail.
    rewrite length_app in B. cbn [length] in B.
    destruct (hex_value hs) as [|k]; [lia|].
    replace (S k + 2) with (length (d ++ [CR; LF])) by (rewrite length_app; cbn; lia).
    change (d ++ CR :: LF :: next) with (d ++ ([CR; LF] ++ next)).
    rewrite app_assoc, skipn_app, Nat.sub_diag, skipn_all. cbn [skipn app].
    f_equal. apply IH. lia.
Qed.

Theorem chunked_measure p x b tr rest :
  Chunked p x b tr rest <-> Measured p x b tr rest (total p x).
Proof.
  split.
  - intros C. assert (exists n, Measured p x b tr rest n) as [n M].
    { induction C.
      - eexists. eapply Last; eauto.
      - destruct IHC as [n M]. eexists. eapply More; eauto. }
    unfold total. rewrite (measurement_exact _ _ _ _ _ _ M _ (Nat.lt_succ_diag_r _)). exact M.
  - intros M. generalize dependent (total p x). intros n M.
    induction M; [eapply C_last|eapply C_chunk]; eauto.
Qed.

Theorem request_measure p wire q rest close :
  FramedRequest p wire q rest close ->
  field_values s_transfer_encoding (req_fields q) <> [] ->
  exists x, Head p wire (req_method q, req_target q, req_version q) (req_fields q) x /\
    Measured p x (req_body q) (req_trailers q) rest (total p x).
Proof.
  intros [x m t maj minor fs tail b tr r forced c H V T O C B P].
  cbn. intros E. exists tail. split; [exact H|]. apply chunked_measure.
  inversion B; subst; try assumption; try contradiction.
Qed.

(** The service chooses the reasonable limits and appropriate errors.
    [answer] is only constrained for an excess at the advice level. *)
Definition ExtensionPolicy (lv : level) (reasonable appropriate : nat -> Prop)
    (limit : nat) p x (answer : option nat) :=
  lv = Should -> reasonable limit /\
    (limit < total p x ->
     exists st, answer = Some st /\ 400 <= st < 500 /\ appropriate st).

Theorem over_limit reasonable appropriate limit p x b tr rest n answer :
  Measured p x b tr rest n -> limit < n ->
  ExtensionPolicy Should reasonable appropriate limit p x answer ->
  exists st, answer = Some st /\ 400 <= st < 500 /\ appropriate st.
Proof.
  intros M L P. apply (proj2 (P eq_refl)). unfold total.
  rewrite (measurement_exact _ _ _ _ _ _ M _ (Nat.lt_succ_diag_r _)). exact L.
Qed.

Theorem at_or_below (reasonable appropriate : nat -> Prop) limit p x answer :
  reasonable limit -> total p x <= limit ->
  ExtensionPolicy Should reasonable appropriate limit p x answer.
Proof. intros R L _. split; [exact R|lia]. Qed.

Theorem extension_advice_optional reasonable appropriate limit p x answer :
  ExtensionPolicy Must reasonable appropriate limit p x answer.
Proof. discriminate. Qed.

(** "1;a" CRLF ";" CRLF "00;b" CRLF CRLF and a suffix. *)
Example counts_last_and_skips_data :
  total strict [x31;x3b;x61;CR;LF;x3b;CR;LF;x30;x30;x3b;x62;CR;LF;CR;LF;x3b] = 4.
Proof. reflexivity. Qed.
