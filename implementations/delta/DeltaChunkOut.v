(** * IV1053, IV1054 (file DeltaChunkOut): what HAProxy writes for a body with
      chunked coding, and where it can be taken to end

    HAProxy takes the chunks of a body apart and writes chunks of its own.
    [cstep] is the output side, read from the code (HAProxy 3.5.0,
    src/mux_h1.c: [h1_make_data], [h1_make_chunk], [h1_make_trailers]); that
    the C code runs so is not proved.  One piece at a time, and the code may
    stop after any piece, for want of room or of data:

    - the size of a chunk may be written before its octets are there
      ([sd->kop]: the size that the other side announced), so a sender that
      gives up can stop inside a chunk;
    - with a size, leading zeros may be written ([h1_prepend_chunk_size]
      pads); so a size is any hexadecimal text with that value;
    - the CRLF behind the octets may wait for the next call
      ([H1_MSG_CHUNK_CRLF]);
    - the last chunk is written when the message is known to be over, and then
      the trailers; HAProxy writes no chunk extension.

    - [out_whole]: what is written up to [XDone] is a chunked body in the
      strict sense, of the octets that were passed on, and of the trailers;
    - [out_on]: from each state it can still be finished, so
    - [no_end_before]: before [XDone] nginx finds no end in what was written,
      nor in any front part of it;
    - [one_end]: and at [XDone] nginx, if it gets to an end, gets to that one,
      with the same content.

    Nothing about the message before it is assumed.  [tlr_line] asks of a
    trailer that its name is a token and its value has no octet that a field
    cannot have: the reader of HAProxy has checked it.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HSSend NgxChunked NgxNgx HapChunked.
From FvHttp Require Mono Complete.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Inductive xst := XSize | XOct (k : nat) | XCr | XTlr | XDone.   (* before a size; [k] octets of the chunk to come; its CRLF; trailers; over *)
Definition crlf : bytes := [CR; LF].
Definition tlr_text (f : field) : bytes := fst f ++ COLON :: SP :: snd f ++ crlf.      (* [h1_format_htx_hdr] *)
Definition tlr_line (f : field) : bool := matchb field_name (fst f) && matchb field_line_rest (SP :: snd f).
(** The octets written, the octets passed on, the trailers passed on. *)
Inductive cstep : xst -> bytes -> bytes -> list field -> xst -> Prop :=
| C_size hs k : hs <> [] -> all_hex hs -> hex_value hs = k -> 0 < k -> cstep XSize (hs ++ crlf) [] [] (XOct k)
| C_oct x k : x <> [] -> length x <= k -> cstep (XOct k) x x [] (if length x =? k then XCr else XOct (k - length x))
| C_cr : cstep XCr crlf [] [] XSize
| C_zero : cstep XSize (x30 :: crlf) [] [] XTlr
| C_tlr f : tlr_line f = true -> cstep XTlr (tlr_text f) [] [f] XTlr
| C_over : cstep XTlr crlf [] [] XDone.
Inductive crun (s : xst) : bytes -> bytes -> list field -> xst -> Prop :=
| CR0 : crun s [] [] [] s
| CRS o d t s1 o1 d1 t1 s2 : cstep s o d t s1 -> crun s1 o1 d1 t1 s2 -> crun s (o ++ o1) (d ++ d1) (t ++ t1) s2.
Lemma crun_app s o d t s1 : crun s o d t s1 -> forall o1 d1 t1 s2, crun s1 o1 d1 t1 s2 -> crun s (o ++ o1) (d ++ d1) (t ++ t1) s2.
Proof. induction 1 as [s|s o d t s1 o1 d1 t1 s2 S R IH]; intros * R'; [exact R'|]. rewrite <- !app_assoc. eapply CRS; [exact S|]. exact (IH _ _ _ _ R'). Qed.

(** ** Written to the end *)
Lemma size_text hs z : all_hex hs -> line false (bare_cr_chunk strict) (hs ++ crlf ++ z) = LOk (hs ++ []) z.
Proof.
  intros H. rewrite app_nil_r. change (hs ++ crlf ++ z) with (hs ++ CR :: LF :: z). rewrite Spec.line_nocr. apply H1Ser.next_line_crlf.
  eapply Forall_impl; [|exact H]. intros b Hb. destruct b; try reflexivity; discriminate Hb.
Qed.
Definition With (s : xst) (z o d : bytes) (t : list field) : Prop := match s with
  | XSize => Chunked strict (o ++ z) d (map trimf t) z
  | XOct k => exists x o' d', o = x ++ crlf ++ o' /\ d = x ++ d' /\ length x = k /\ Chunked strict (o' ++ z) d' (map trimf t) z
  | XCr => exists o', o = crlf ++ o' /\ Chunked strict (o' ++ z) d (map trimf t) z
  | XTlr => d = [] /\ forallb tlr_line t = true /\ o = flat_map tlr_text t ++ crlf
  | XDone => o = [] /\ d = [] /\ t = [] end.
Lemma tlr_fields t z : forallb tlr_line t = true -> Fields strict PTrailer None false (flat_map tlr_text t ++ crlf ++ z) (map trimf t) z.
Proof.
  intros H. set (sp := fun f : field => (fst f, SP :: snd f)).
  assert (E : flat_map tlr_text t = flat_map ser_field (map sp t)) by (clear; induction t as [|f t IH]; [reflexivity|]; cbn [flat_map map]; rewrite IH; reflexivity).
  assert (E' : map trimf t = map trimf (map sp t)) by (rewrite map_map; apply map_ext; intros [n v]; reflexivity).
  rewrite E, E'. apply (xser_trailer_ok (map sp t) None [] false z eq_refl). clear -H. induction t as [|f t IH]; [reflexivity|]. cbn [forallb map] in *. apply andb_true_iff in H as [A B]. rewrite (IH B), andb_true_r. exact A.
Qed.
Lemma out_with z s o d t s1 : crun s o d t s1 -> s1 = XDone -> With s z o d t.
Proof.
  induction 1 as [s|s o d t s1 o1 d1 t1 s2 S R IH]; intros E; [subst s; repeat split|]. specialize (IH E). clear E R.
  destruct S as [hs k N H V P|x k N L| | |f F|]; cbn [With app] in *.
  - destruct IH as (x & o' & d' & -> & -> & Lx & C). rewrite <- !app_assoc.
    apply (C_chunk strict _ (x ++ CR :: LF :: (o' ++ z)) hs [] x (o' ++ z)); [exact (size_text _ _ H)|exact (size_of_hex _ N H)|apply matchb_spec; reflexivity|lia|lia|reflexivity|exact C].
  - destruct (Nat.eqb_spec (length x) k) as [E|E]; cbn [With] in IH.
    + destruct IH as (o' & -> & C). exists x, o', d1. auto.
    + destruct IH as (x1 & o' & d' & -> & -> & Lx & C). exists (x ++ x1), o', d'. rewrite length_app, <- !app_assoc. repeat split; [lia|exact C].
  - exists o1. auto.
  - destruct IH as (-> & F & ->). eapply (C_last strict _ _ [x30] []); [|apply matchb_spec; reflexivity|apply matchb_spec; reflexivity|exact (tlr_fields t1 z F)].
    rewrite <- !app_assoc. exact (size_text [x30] (flat_map tlr_text t1 ++ crlf ++ z) ltac:(repeat constructor)).
  - destruct IH as (-> & G & ->). split; [reflexivity|]. cbn [forallb flat_map]. rewrite F, G, <- app_assoc. auto.
  - destruct IH as (-> & -> & ->). repeat split.
Qed.
Theorem out_whole o d t z : crun XSize o d t XDone -> Chunked strict (o ++ z) d (map trimf t) z.
Proof. intros R. exact (out_with z _ _ _ _ _ R eq_refl). Qed.

(** ** Not yet at the end *)
Definition live (s : xst) : Prop := s <> XOct 0.      (* a chunk that is over is not open *)
Lemma live_step s o d t s1 : cstep s o d t s1 -> live s1.
Proof. intros S. destruct S as [hs k N H V P|x k N L| | |f F|]; unfold live; try discriminate; [intros [= ->]; lia|]. destruct (Nat.eqb_spec (length x) k); [discriminate|]. intros [= Q]. lia. Qed.
Lemma live_run s o d t s1 : crun s o d t s1 -> live s -> live s1.
Proof. induction 1 as [s|s o d t s1 o1 d1 t1 s2 S R IH]; intros L; [exact L|]. exact (IH (live_step _ _ _ _ _ S)). Qed.
Theorem out_on s : live s -> s <> XDone -> exists o d, o <> [] /\ crun s o d [] XDone.
Proof.
  intros Lv N. assert (Z : crun XTlr crlf [] [] XDone) by exact (CRS _ _ [] [] _ _ _ _ _ C_over (CR0 _)).
  assert (S : crun XSize ((x30 :: crlf) ++ crlf) [] [] XDone) by exact (CRS _ _ [] [] _ _ _ _ _ C_zero Z).
  assert (Q : crun XCr (crlf ++ (x30 :: crlf) ++ crlf) [] [] XDone) by exact (CRS _ _ [] [] _ _ _ _ _ C_cr S).
  destruct s as [|k| | |]; [eexists _, []; split; [|exact S]; discriminate| |eexists _, []; split; [|exact Q]; discriminate|eexists _, []; split; [|exact Z]; discriminate|congruence].
  destruct k as [|k]; [destruct (Lv eq_refl)|]. pose proof (C_oct (repeat x61 (Datatypes.S k)) (Datatypes.S k) ltac:(discriminate) ltac:(rewrite repeat_length; lia)) as T. rewrite repeat_length, Nat.eqb_refl in T.
  eexists _, _. split; [|exact (CRS _ _ _ [] _ _ _ _ _ T Q)]. discriminate.
Qed.

(** ** What nginx makes of it *)
Lemma nginx_same lim x b r d t z : ngx_chunked lim x = NDone b r -> Chunked strict x d t z -> b = d /\ r = z.
Proof. intros A B. exact (nginx_rfc_agree lim strict x b r d t z A B eq_refl eq_refl eq_refl). Qed.
Theorem no_end_before lim o d t s p q b r : crun XSize o d t s -> s <> XDone -> o = p ++ q -> ngx_chunked lim p <> NDone b r.
Proof.
  intros R N E H. destruct (out_on s (live_run _ _ _ _ _ R ltac:(discriminate)) N) as (w & d' & Nw & R'). pose proof (out_whole _ _ _ [] (crun_app _ _ _ _ _ R _ _ _ _ R')) as C. rewrite app_nil_r, E, <- app_assoc in C.
  destruct (nginx_same _ _ _ _ _ _ _ (ngx_chunked_ext _ _ _ _ (q ++ w) H) C) as (_ & X). apply app_eq_nil in X as (_ & X). apply app_eq_nil in X as (_ & X). exact (Nw X).
Qed.
Theorem one_end lim o d t z b r : crun XSize o d t XDone -> ngx_chunked lim (o ++ z) = NDone b r -> b = d /\ r = z.
Proof. intros R H. exact (nginx_same _ _ _ _ _ _ _ H (out_whole _ _ _ z R)). Qed.
(** Nor in a front part of a body that is whole. *)
Theorem no_end_inside lim o d t p q b r : crun XSize o d t XDone -> o = p ++ q -> q <> [] -> ngx_chunked lim p <> NDone b r.
Proof.
  intros R E N H. pose proof (ngx_chunked_ext _ _ _ _ q H) as X. rewrite <- E, <- (app_nil_r o) in X. destruct (one_end _ _ _ _ _ _ _ R X) as (_ & Y). apply app_eq_nil in Y as (_ & Y). exact (N Y).
Qed.
(** With room for the sizes, nginx does get there. *)
Theorem nginx_ends o d t z : crun XSize o d t XDone -> exists L, forall lim, L <= lim -> ngx_chunked lim (o ++ z) = NDone d z.
Proof.
  intros R. destruct (rfc_to_nginx strict _ _ _ _ (out_whole _ _ _ z R) eq_refl eq_refl) as (L & H). exists L. intros lim Le. apply (ngx_refines lim strict _ _ _ eq_refl). exact (H lim Le).
Qed.
(** And so does any reader that follows the grammar, with no other content. *)
Theorem any_reader p o d t z d' t' z' : crun XSize o d t XDone -> Chunked p (o ++ z) d' t' z' -> d' = d /\ z' = z.
Proof.
  intros R C. destruct (nginx_ends _ _ _ z R) as (L & H). pose proof (out_whole _ _ _ z R) as C0.
  apply (Mono.Chunked_mono _ _ (Mono.profile_le_lenient _)) in C, C0.
  destruct (Complete.chunk_loop_complete _ _ _ _ _ C (S (length (o ++ z))) ltac:(lia)) as (t1 & E1 & _).
  destruct (Complete.chunk_loop_complete _ _ _ _ _ C0 (S (length (o ++ z))) ltac:(lia)) as (t2 & E2 & _).
  rewrite E1 in E2. injection E2 as -> _ ->. auto.
Qed.
