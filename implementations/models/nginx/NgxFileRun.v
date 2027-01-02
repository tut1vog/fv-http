(** * DELTA-O84 (file NgxFileRun): an origin that serves files

    The executions of nginx 1.31.10 with the configuration that comes with it.
    [NgxServe] has of this configuration only which codes there are and that
    a body is discarded.  Here each response of a handler is the one that
    [NgxFile.reply] makes for the request that was read ([Asked]) and for some
    answers of the file system, or an error of the body ([FromReply],
    [FromBody]).

    Beside the state of the origin there is a [mode]:
    - [Live]: as before;
    - [Last]: the 412 of a filter was given.  ngx_http_filter_finalize_request
      makes ngx_http_finalize_request end the connection, whatever the head of
      the response says of it; only what waits is still written;
    - [Mute]: a write failed (the file became shorter, or any other error).
      ngx_http_write_filter sets c->error, and nothing is written any more.

    Two things of the source were not in [NgxServe]:
    - a connection is never used again behind a 412 of a filter
      ([last_still]), though its head may say "keep-alive";
    - an error page that is chosen before the body is looked at keeps its
      status when the body turns out to be malformed
      (ngx_http_special_response.c, 481: only r->keepalive is cleared).
      [NgxChunk.Answers_error] asks for 400 there.  [FPage] is that step; it
      is not one of [NgxChunk.body_step].

    - [file_steps]: each step is one of [NgxServe.serves], or [FPage], or
      changes the mode alone;
    - [file_client]: each execution is one of [NgxChunk.client_run], so
      [NgxBodies] is about it too;
    - [file_discards]: no octet of a body is given to a handler;
    - [file_text]: the octets written are a front part of the texts of the
      responses;
    - [mute_short]: behind a failed write the last response stays short;
    - [file_answer]: what a response of the handler is; [claimed]: the length
      in its head is that of its plan.

    Here each response is given at once.  The role that hands it on in pieces
    while it is written is in [NgxFileRole], with the steps of [NgxHand]
    (DELTA-O96); what is proved here holds of its [planned] executions only.
    Outside: a request without a version.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Conditional Range Origin.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxContent NgxChunk NgxServe NgxFile.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The request that was read *)
Definition values (n : bytes) (ls : list S.line) : list bytes := map (fun l => zoct (snd l)) (filter (fun l => bytes_eqb (lower (zoct (fst l))) n) ls).
Definition meth_of (m : bytes) : meth := if bytes_eqb m s_GET then Get else if bytes_eqb m s_HEAD then Head else if bytes_eqb m [x50; x4f; x53; x54] then Post else Other.
(** Which file the URI names, and if it ends with a slash, is left open. *)
Record Asked (c : cst) (m : bytes) (a : ask) : Prop := mkAsked {
  as_meth : Meth c m /\ a_meth a = meth_of m;
  as_im : a_im a = hd_error (values s_if_match (c_ls c)); as_ius : a_ius a = hd_error (values s_if_unmodified_since (c_ls c));
  as_inm : a_inm a = hd_error (values s_if_none_match (c_ls c)); as_ims : a_ims a = hd_error (values s_if_modified_since (c_ls c));
  as_range : a_range a = hd_error (values s_range (c_ls c)); as_ifr : a_ifr a = hd_error (values s_if_range (c_ls c)) }.

(** ** The response as it is written *)
Record Renders (x : made) (r : resp) : Prop := mkRenders {
  re_code : r_code r = m_code x;
  re_body : shaped (flat (m_plan x)) (r_body r);
  re_shown : map snd (filter (fun f => bytes_eqb (lower (fst f)) s_content_range) (r_pre r ++ r_mid r ++ r_post r)) = match m_shown x with Some v => [v] | None => [] end }.
Definition body_codes : list nat := [400; 413; 500].
Inductive mode := Live | Last | Mute.
(** [o_sent]: the response of this request was given. *)
Definition sent (s : st) : Prop := exists o, s_cur s = Some o /\ o_sent o = true.
(** Only the writing goes on. *)
Record Outward (s s' : st) : Prop := mkOutward {
  ow_got : s_got s' = s_got s; ow_lives : s_lives s' = s_lives s; ow_resp : s_resp s' = s_resp s; ow_octs : s_octs s' = s_octs s; ow_begun : begun s' = begun s }.
Definition shut_of (s : st) : st := N (s_cur s) (s_next s) (s_out s) true (s_got s) (s_wire s) (s_test s) (s_ctl s) (s_lives s) (s_resp s) (s_octs s ++ [Closed]).

Section FILES.
Variable cd : code.
Variables (date : bytes -> Z) (page : nat -> bytes) (etag : stat -> bytes).
Definition replies_to (media mark : bytes) := reply date page media mark etag.
Inductive Given (o : obj) (x : out_ev) : bool -> Prop :=
| FromReply m r a w media mark : e_text x = resp_text m r -> r_keep r = o_keep o -> Asked (o_c o) m a -> sized (w_file w) -> length mark = 20 ->
    Renders (replies_to media mark a w) r -> Given o x (m_cut (replies_to media mark a w))
| FromBody m r : e_text x = resp_text m r -> r_keep r = o_keep o -> Meth (o_c o) m -> In (r_code r) body_codes -> Given o x false.
Definition files : nat -> Prop := fun c => In c (codes_of Files).
Definition malformed (c : cst) : Prop := exists w, c_ph c = PEnd (EBody w).
Inductive fstep : st * mode -> st * mode -> Prop :=
| FGo s s' : serves cd files s s' -> (forall o x, s_cur s = Some o -> o_hand o = true -> s_resp s' = s_resp s ++ [x] -> e_final x = true -> Given o x false) -> fstep (s, Live) (s', Live)
| FCut s s' o x : serves cd files s s' -> s_cur s = Some o -> o_hand o = true -> s_resp s' = s_resp s ++ [x] -> e_final x = true -> Given o x true -> fstep (s, Live) (s', Last)
| FPage s s' o h b m r : answer h b false s s' -> s_cur s = Some o -> malformed (o_c o) -> o_keep o = false -> k_call (s_ctl s) = Back Discarded -> Meth (o_c o) m -> (o_left o = false -> whole (o_c o)) ->
    h ++ b = resp_text m r -> resp_ok r -> counted r -> r_keep r = false -> In (r_code r) error_codes -> fstep (s, Live) (s', Live)
| FWrite s s' : side cd s s' -> Outward s s' -> k_call (s_ctl s') = k_call (s_ctl s) -> fstep (s, Last) (s', Last)
| FFail s m : m <> Mute -> s_shut s = false -> sent s -> waits s <> [] -> fstep (s, m) (s, Mute)
| FShut s m : m <> Live -> s_shut s = false -> fstep (s, m) (shut_of s, m).
Inductive frun : st * mode -> Prop := Fr0 : frun (s0, Live) | FrS a b : frun a -> fstep a b -> frun b.
Inductive fgoes (a : st * mode) : st * mode -> Prop := Fg0 : fgoes a a | FgS b c : fgoes a b -> fstep b c -> fgoes a c.
Lemma fgoes_run a b : frun a -> fgoes a b -> frun b. Proof. intros A. induction 1 as [|b c _ IH S]; [exact A|exact (FrS _ _ IH S)]. Qed.
Lemma fgoes_app a b c : fgoes a b -> fgoes b c -> fgoes a c. Proof. intros A. induction 1 as [|b' c' _ IH S]; [exact A|exact (FgS _ _ _ IH S)]. Qed.

(** ** What kind of step it is *)
Lemma shut_side s : s_shut s = false -> side cd s (shut_of s).
Proof. destruct s as [cur nx out sh g w t k ls E F]. cbn. intros ->. apply NShut. Qed.
Lemma side_serves s s' : side cd s s' -> s_resp s' = s_resp s -> k_call (s_ctl s') = k_call (s_ctl s) -> serves cd files s s'.
Proof.
  intros S R K. split; [|apply serving_quiet; [exact R|intros h N; rewrite K, N; discriminate]].
  apply BOld; [exact (WBase _ _ _ _ (OSide _ _ _ S))|]. intros o e x _ _ _ E. rewrite R in E. destruct (no_add _ _ E).
Qed.
Definition Page (s s' : st) : Prop := exists o h b m r, answer h b false s s' /\ s_cur s = Some o /\ malformed (o_c o) /\ o_keep o = false /\ k_call (s_ctl s) = Back Discarded /\ Meth (o_c o) m /\ (o_left o = false -> whole (o_c o)) /\
  h ++ b = resp_text m r /\ resp_ok r /\ counted r /\ r_keep r = false /\ In (r_code r) error_codes.
Theorem file_steps a b : fstep a b -> fst b = fst a \/ serves cd files (fst a) (fst b) \/ Page (fst a) (fst b).
Proof.
  intros S. destruct S; cbn [fst]; auto.
  - right. right. do 5 eexists. eauto 15.
  - right. left. apply side_serves; [assumption|apply H0|assumption].
  - right. left. apply side_serves; [apply shut_side; assumption|reflexivity|reflexivity].
Qed.
(** In both the origin makes a step of [NgxRefuse.wide]; only [Answers_error]
    sets them apart. *)
Lemma page_origin s s' : Page s s' -> origin_step cd s s'.
Proof. intros (o & h & b & m & r & A & E & _ & K & _ & M & W & T & Ok & C & Kr & _). eapply OAnswer; try eassumption. exists o. rewrite K, Kr. auto. Qed.
Theorem file_client a : frun a -> client_run cd (fst a).
Proof.
  induction 1 as [|a b _ IH S]; [constructor|]. destruct (file_steps _ _ S) as [->|[(B & _)|P]]; [exact IH|exact (KRS _ _ _ IH (body_client _ _ _ B))|].
  destruct P as (o & h & b0 & m & r & A & _). exact (KRS _ _ _ IH (KSame _ _ _ (answer_same _ _ _ _ _ A))).
Qed.
(** With no such page it is an execution of [NgxServe]. *)
Inductive by_page (a b : st * mode) : Prop := ByPage : Page (fst a) (fst b) -> by_page a b.
Inductive plain_run : st * mode -> Prop := Pl0 : plain_run (s0, Live) | PlS a b : plain_run a -> fstep a b -> ~ by_page a b -> plain_run b.
Theorem plain_old a : plain_run a -> run_in Files cd (fst a).
Proof.
  induction 1 as [|a b _ IH S N]; [constructor|]. destruct (file_steps _ _ S) as [->|[V|P]]; [exact IH|exact (SvRS _ _ _ _ IH V)|destruct (N (ByPage _ _ P))].
Qed.

(** ** Its octets *)
Theorem file_text a : frun a -> texts (s_resp (fst a)) = s_wire (fst a) ++ waits (fst a).
Proof.
  intros R. enough (Text (fst a)) by apply H. induction R as [|a b _ IH S]; [exact text0|]. destruct (file_steps _ _ S) as [->|[(B & _)|P]]; [exact IH| |].
  - destruct B as [[So|La|x y _ _ _ _ _ ->] _|C]; [|exact (last_text _ _ _ La IH)|exact IH|exact (chunk_text _ _ _ C IH)]. destruct (origin_base _ _ _ So) as [Sd|(h & b0 & u & A)]; [exact (side_text _ _ _ Sd IH)|exact (answer_text _ _ _ _ _ A IH)].
  - destruct P as (o & h & b0 & m & r & A & _). exact (answer_text _ _ _ _ _ A IH).
Qed.
Lemma dflt_page s s' : Page s s' -> Dflt s -> Dflt s'.
Proof.
  intros (o & h & b & m & r & A & _) [C T W U]. destruct A as [s lf kp bg at0 tb nx out g w t k ls E F _]. subst a. split; cbn [s_ctl s_octs s_cur] in *; auto; intros o1 [= <-] _; [|exact (U _ eq_refl eq_refl)]. intros Lf Kb. exact (W _ eq_refl eq_refl Lf Kb).
Qed.
Theorem file_dflt a : frun a -> Dflt (fst a).
Proof.
  induction 1 as [|a b _ IH S]; [exact dflt0|]. destruct (file_steps _ _ S) as [->|[V|P]]; [exact IH|exact (dflt_step _ _ _ _ V IH)|exact (dflt_page _ _ P IH)].
Qed.
Theorem file_discards a n h x y : frun a -> In (Took n h x y) (s_octs (fst a)) -> h = Discarded.
Proof. intros R. exact (de_took _ (file_dflt _ R) n h x y). Qed.

(** ** What a response is *)
Theorem file_answer s m b o x : fstep (s, m) b -> s_cur s = Some o -> o_hand o = true -> s_resp (fst b) = s_resp s ++ [x] -> e_final x = true ->
  m = Live /\ ((exists c, Given o x c /\ snd b = (if c then Last else Live)) \/ (malformed (o_c o) /\ snd b = Live /\ exists m r, e_text x = resp_text m r /\ r_keep r = false /\ In (r_code r) error_codes)).
Proof.
  intros S Eo Ho E Fi. inversion S; subst; cbn [fst snd] in *.
  - split; [reflexivity|]. left. exists false. eauto.
  - split; [reflexivity|]. left. exists true. replace o with o0 by congruence. match goal with Q : s_resp _ = _ ++ [x0] |- _ => rewrite Q in E end. apply app_inv_head in E. injection E as <-. auto.
  - split; [reflexivity|]. right. replace o with o0 by congruence. split; [assumption|]. split; [reflexivity|]. match goal with A : answer _ _ _ _ _ |- _ => destruct A as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? a0]; subst a0 end. cbn [s_resp] in E. apply app_inv_head in E. injection E as <-. eauto.
  - match goal with W : Outward _ _ |- _ => rewrite (ow_resp _ _ W) in E end. destruct (no_add _ _ E).
  - destruct (no_add _ _ E).
  - destruct (no_add _ _ E).
Qed.
(** The codes of the whole. *)
Lemma file_codes_in c : In c file_codes -> files c.
Proof. unfold files. cbn. intuition (subst; auto 20). Qed.
Lemma reply_in media mark a w : sized (w_file w) -> files (m_code (replies_to media mark a w)).
Proof. intros S. exact (file_codes_in _ (reply_codes date page media mark etag a w S)). Qed.
(** Only a 412 is followed by the end of the connection for that reason. *)
Theorem given_cut o x : Given o x true -> exists m r, e_text x = resp_text m r /\ r_code r = 412 /\ r_keep r = o_keep o.
Proof.
  intros G. inversion G; subst. exists m, r. split; [assumption|]. split; [|assumption]. match goal with R : Renders _ r |- _ => rewrite (re_code _ _ R) end. apply (cut_is_412 date page media mark etag). assumption.
Qed.

(** ** Behind a 412, and behind a failed write *)
Theorem mode_still a b : fstep a b -> snd a <> Live -> snd b <> Live /\ s_resp (fst b) = s_resp (fst a) /\ s_got (fst b) = s_got (fst a) /\ s_lives (fst b) = s_lives (fst a) /\ begun (fst b) = begun (fst a) /\ (snd a = Mute -> snd b = Mute /\ s_wire (fst b) = s_wire (fst a) /\ waits (fst b) = waits (fst a)).
Proof.
  intros S N. destruct S; cbn [fst snd] in *; try (destruct (N eq_refl)).
  - destruct H0. repeat split; auto; discriminate.
  - repeat split; auto; try discriminate; intros ->; contradiction.
  - repeat split; auto.
Qed.
Theorem last_still a b : fgoes a b -> snd a <> Live -> snd b <> Live /\ s_resp (fst b) = s_resp (fst a) /\ s_got (fst b) = s_got (fst a) /\ s_lives (fst b) = s_lives (fst a) /\ begun (fst b) = begun (fst a).
Proof.
  intros G N. induction G as [|b c _ IH S]; [auto|]. destruct IH as (Nb & R & G & L & B). destruct (mode_still _ _ S Nb) as (Nc & R1 & G1 & L1 & B1 & _). split; [exact Nc|]. repeat split; congruence.
Qed.
Lemma mute_waits a : frun a -> snd a = Mute -> waits (fst a) <> [].
Proof.
  induction 1 as [|a b _ IH S]; [discriminate|]. intros M. destruct S; cbn [fst snd] in *; try discriminate M; [assumption|]. subst m. exact (IH eq_refl).
Qed.
Theorem mute_short a b : frun a -> snd a = Mute -> fgoes a b -> snd b = Mute /\ s_wire (fst b) = s_wire (fst a) /\ length (s_wire (fst b)) < length (texts (s_resp (fst b))).
Proof.
  intros R M G. assert (Q : snd b = Mute /\ s_wire (fst b) = s_wire (fst a)). { induction G as [|b c _ (Mb & Wb) S]; [auto|]. destruct (mode_still _ _ S ltac:(congruence)) as (_ & _ & _ & _ & _ & H). destruct (H Mb) as (Mc & Wc & _). split; [exact Mc|congruence]. }
  destruct Q as (Mb & Wb). split; [exact Mb|]. split; [exact Wb|]. pose proof (fgoes_run _ _ R G) as Rb. rewrite (file_text _ Rb), length_app. pose proof (mute_waits _ Rb Mb) as W. destruct (waits (fst b)); [contradiction|cbn; lia].
Qed.
(** No file, no handler and no mode gives a second request behind it. *)
Corollary last_request a b i : fgoes a b -> snd a <> Live -> reading_of (fst b) i = RNot \/ i <= length (s_lives (fst a)).
Proof.
  intros G N. destruct (last_still _ _ G N) as (_ & _ & _ & L & _). destruct (le_lt_dec i (length (s_lives (fst a)))) as [Q|Q]; [auto|left]. unfold reading_of. rewrite L. destruct (Nat.ltb_spec i (length (s_lives (fst a)))); [lia|]. destruct (Nat.eqb_spec i (length (s_lives (fst a)))); [lia|reflexivity].
Qed.
End FILES.

(** ** The length in the head *)
Theorem claimed date page etag media mark a w r : sized (w_file w) -> length mark = 20 -> sized (w_50x w) ->
  Renders (reply date page media mark etag a w) r -> Z.of_nat (length (r_body r)) = extents (m_plan (reply date page media mark etag a w)) /\
  (no_body (r_code r) = false -> len_field r = [(n_length, decz (extents (m_plan (reply date page media mark etag a w))))]).
Proof.
  intros S M S5 [_ B _]. pose proof (reply_fair date page media mark etag a w S S5) as P. assert (L : Z.of_nat (length (r_body r)) = extents (m_plan (reply date page media mark etag a w))) by (rewrite <- (flat_len _ P); f_equal; symmetry; exact (Forall2_length B)).
  split; [exact L|]. intros N. unfold len_field. rewrite N. unfold decz. rewrite <- L, Nat2Z.id. reflexivity.
Qed.
