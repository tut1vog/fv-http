(** * DELTA-D2-C1 (file NgxServe): what the origin does with a request, apart
      from what it reads of it

    [NgxChunk.body_step] is the origin for every handler.  Two things are
    said of it here.

    First (D2-21), which of its steps the two configurations of the baselines
    have: "return 200", and the files of the conf/nginx.conf that comes with
    nginx.  Read by hand in 1.31.10:
    - ngx_http_send_response (ngx_http_core_module.c, 1833) and
      ngx_http_static_handler (221) call ngx_http_discard_request_body before
      they make a response; ngx_http_special_response_handler (481) does so
      before an error page.  None calls ngx_http_read_client_request_body;
    - ngx_http_test_expect, which writes a 100, is called for them only by
      ngx_http_discard_request_body (ngx_http_request_body.c, 648);
    - the discarder returns when it has read the body, when nothing more is
      there yet, or when the connection failed; the response is made then
      (672 to 707).
    [Serving] is this rule, [serves] a step that keeps it, [serve_run] the
    executions.  The rule is a transcription; that it follows from the C code
    is not proved.
    - [never_processed]: no octet of a body is given to a handler;
    - [only_bad]: a body is refused in the middle only for its chunks, never
      for its length;
    - [answer_when]: a handler answers in one of four situations: the body was
      read, more of it is awaited, the connection failed, or its chunks were
      bad;
    - [returns_files]: each execution of the first configuration is one of the
      second.  They differ in the codes of the responses.

    Second (D2-22 to D2-24), for [body_run], so for both configurations and for
    any other handler: three things of a request that are kept apart.
    - [reading_of]: how much of it was read: not begun, in its head, nothing
      of its body, a part, or all.  It is read from the state;
    - if the reading has an end: [NgxEnds.OriginRequestCompleted], [Abandoned]
      or [Open];
    - if a final response was made for it ([Answered]).
    [apart]: no step changes the first and the third.  [reading_up]: the
    first only goes up.  [over_still]: once the reading was given up, it does
    not move.  [whole_is]: all of it was read just when it is completed.
    [next_needs_whole]: nothing of a later request is looked at before the
    earlier ones were read whole, answered or not.  [answer_known]: a handler
    answers a request whose head it has read.  [answer_once]: no request has
    two final responses.

    No step is added to the model, and none is taken from it.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes RSer.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxContent NgxChunk NgxBodies.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The two configurations (D2-21) *)
Inductive config := Returns | Files.
(** The codes of a response that a handler makes, read from the source: of
    "return 200" itself; of the phase before it, and of the discarder; and of
    the handlers of files. *)
Definition codes_of (cf : config) : list nat := let common := [200; 304; 400; 412; 413; 500] in match cf with Returns => common | Files => common ++ [206; 301; 403; 404; 405; 416] end.

Definition cut_after (c : cst) : Prop := exists w, c_ph c = PEnd (EEarly w CutAfter).
Section SERVE.
Variables (cd : code) (codes : nat -> Prop).
Local Abbreviation Step := (CStep (cd_conf cd) (cd_host cd) (cd_hand cd) (cd_disp cd) (cd_prh cd) (cd_keep cd)).
Record Serving (s s' : st) : Prop := mkServing {
  sv_call : forall h, k_call (s_ctl s) = NotCalled -> k_call (s_ctl s') = Inside h -> h = Discarded;
  sv_answer : forall o x, s_cur s = Some o -> o_hand o = true -> s_resp s' = s_resp s ++ [x] -> e_final x = true -> k_call (s_ctl s) = Back Discarded /\ exists m r, e_text x = resp_text m r /\ codes (r_code r);
  sv_hundred : forall x, s_resp s' = s_resp s ++ [x] -> e_final x = false -> k_call (s_ctl s) = Inside Discarded }.
Definition serves (s s' : st) : Prop := body_step cd s s' /\ Serving s s'.
Inductive serve_run : st -> Prop := SvR0 : serve_run s0 | SvRS s s' : serve_run s -> serves s s' -> serve_run s'.
Theorem serve_body s : serve_run s -> body_run cd s.
Proof. induction 1 as [|s s' _ IH (S & _)]; [constructor|exact (BdRS _ _ _ IH S)]. Qed.

Lemma no_add {T : Type} (l : list T) x : l <> l ++ [x].
Proof. intros E. apply (f_equal (@length T)) in E. rewrite length_app in E. cbn in E. lia. Qed.
(** A step that makes no response, and does not begin to read a body. *)
Lemma serving_quiet s s' : s_resp s' = s_resp s -> (forall h, k_call (s_ctl s) = NotCalled -> k_call (s_ctl s') <> Inside h) -> Serving s s'.
Proof. intros R K. split; [intros h N I; destruct (K h N I)|intros o x _ _ E|intros x E]; rewrite R in E; destruct (no_add _ _ E). Qed.

Record Dflt (s : st) : Prop := mkDflt {
  de_call : k_call (s_ctl s) <> Inside Processed /\ k_call (s_ctl s) <> Back Processed;
  de_took : forall n h a b, In (Took n h a b) (s_octs s) -> h = Discarded;
  de_wait : forall o, s_cur s = Some o -> o_hand o = true -> o_left o = true -> k_call (s_ctl s) = Back Discarded -> k_disc (s_ctl s) = true \/ k_gone (s_ctl s) = true \/ ended_short (o_c o);
  de_cut : forall o, s_cur s = Some o -> o_hand o = true -> ~ cut_after (o_c o) }.
Lemma way_dflt k : k_call k <> Inside Processed /\ k_call k <> Back Processed -> way k = Discarded.
Proof. intros (A & B). unfold way. destruct (k_call k) as [|[]|[]]; congruence. Qed.
Lemma in_came n h a b x y : ~ In (Took n h a b) (came x y).
Proof. unfold came. destruct (x <? y)%Z; [intros [E|[]]; discriminate E|intros []]. Qed.
Lemma in_took n h a b m g x y : In (Took n h a b) (took m g x y) -> n = m /\ h = g /\ a = x /\ b = y /\ (x < y)%Z.
Proof. unfold took. destruct (Z.ltb_spec x y); [intros [E|[]]; injection E as <- <- <- <-; auto|intros []]. Qed.
Lemma length_not_short c : by_length c -> ~ ended_short c /\ ~ cut_after c.
Proof. intros B. split; [intros (e & E & N)|intros (w & E)]; unfold by_length in B; rewrite E in B; [destruct e; try exact B; exact (N _ _ _ eq_refl)|exact B]. Qed.
Lemma chunks_not_short c : in_chunks c \/ whole c -> ~ ended_short c /\ ~ cut_after c.
Proof. intros [(k & E)|(w & p & o & E)]; (split; [intros (e & Q & N)|intros (v & Q)]; rewrite E in Q; try discriminate Q). injection Q as <-. exact (N _ _ _ eq_refl). Qed.
Lemma again_call k h : k_call (again k h) = Back h. Proof. destruct h; reflexivity. Qed.
Lemma final_still k a b : k_call (final k a b) = k_call k /\ k_disc (final k a b) = k_disc k /\ k_gone (final k a b) = k_gone k /\ k_ling (final k a b) = k_ling k.
Proof. unfold final. destruct (k_cnt k =? 1); auto. Qed.
Lemma came_back_ok c : c <> Inside Processed /\ c <> Back Processed -> came_back c <> Inside Processed /\ came_back c <> Back Processed.
Proof. intros (A & B). destruct c as [|[]|[]]; cbn; split; congruence. Qed.
Lemma dflt0 : Dflt s0. Proof. split; [split; discriminate|intros n h a b []|discriminate|discriminate]. Qed.

Local Ltac tooks W := let I := fresh "I" in intros ? ? ? ? I; repeat (apply in_app_or in I as [I|I]); try (match goal with T : forall n h a b, In _ _ -> _ = _ |- _ => exact (T _ _ _ _ I) end);
  first [destruct (in_came _ _ _ _ _ _ I)|apply in_took in I as (_ & -> & _); exact (way_dflt _ W)|destruct I as [I|[]]; discriminate I].
Lemma dflt_side s s' : side cd s s' -> (forall h, k_call (s_ctl s) = NotCalled -> k_call (s_ctl s') = Inside h -> h = Discarded) -> Dflt s -> Dflt s'.
Proof.
  intros S Sv [C T W U]. destruct S; cbn [s_ctl s_octs s_cur] in *; subst; split; cbn [s_ctl s_octs s_cur] in *; try exact C; try exact T; try exact W; try exact U; try (tooks C).
  all: try discriminate; try (split; discriminate).
  all: try (rewrite (proj1 (final_still _ _ _)); exact C).
  all: try (rewrite again_call; destruct C as (C1 & C2); destruct h; split; congruence).
  all: try (apply came_back_ok; exact C).
  all: try (intros o1 [= <-] Hh; cbn [o_hand o_c o_left] in *; try discriminate Hh).
  all: try exact (U _ eq_refl eq_refl). all: try exact (U _ eq_refl Hh).
  all: try (apply length_not_short; assumption).
  all: try (intros Lf Kb; cbn [o_left] in *; try discriminate Lf).
  all: try exact (W _ eq_refl eq_refl eq_refl Kb). all: try exact (W _ eq_refl Hh Lf Kb).
  all: try (destruct (final_still k false (k_open k)) as (F1 & F2 & F3 & _); rewrite F1 in Kb; rewrite F2, F3; exact (W _ eq_refl Hh Lf Kb)).
  all: try (destruct (final_still k (k_resp k) false) as (F1 & F2 & F3 & _); rewrite F1 in Kb; rewrite F2, F3; exact (W _ eq_refl Hh Lf Kb)).
  all: try discriminate Kb.
  - split; [|discriminate]. intros Q. specialize (Sv _ ltac:(assumption) Q). discriminate Sv.
  - destruct (W _ eq_refl eq_refl eq_refl Kb) as [Q|[Q|Q]]; auto. exfalso. cbn [o_c] in Q. match type of Q with ended_short ?c => match goal with B : by_length c |- _ => exact (proj1 (length_not_short _ B) Q) end end.
  - destruct h; [|left; reflexivity]. destruct C as (C1 & _). congruence.
  - right. left. reflexivity.
Qed.
Lemma dflt_chunk s s' : chunk cd s s' -> Dflt s -> Dflt s'.
Proof.
  intros S [C T W U]. destruct S; cbn [s_ctl s_octs s_cur] in *; subst; split; cbn [s_ctl s_octs s_cur] in *; try exact C; try exact T; try exact W; try exact U; try (tooks C); try discriminate; try (split; discriminate).
  - intros o1 [= <-] _ (w0 & Qw). repeat match goal with x := _ : cst |- _ => subst x end. cbn [o_c c_ph] in Qw. rewrite chunk_first in Qw by assumption. discriminate Qw.
  - intros o1 [= <-] _ Lf Kb. cbn [o_c] in *. destruct (W _ eq_refl eq_refl eq_refl Kb) as [Q|[Q|Q]]; auto. exfalso. cbn [o_c] in Q. exact (proj1 (chunks_not_short s ltac:(auto)) Q).
  - intros o1 [= <-] _. apply chunks_not_short. assumption.
  - rewrite again_call. destruct C as (C1 & C2). destruct h; split; congruence.
  - intros o1 [= <-] _ Lf Kb. destruct h; [destruct C as (C1 & _); congruence|left; reflexivity].
  - unfold spoiled. destruct (k_disc k); cbn [gone ended k_call]; apply came_back_ok; exact C.
  - intros o1 [= <-] _ _ _. right. right. cbn [o_c]. match goal with R : refuses_body _ _ _ _ _ |- _ => destruct (refuses_body_step cd _ _ _ _ _ q lh tr R) as (_ & _ & N & _) end. eexists. split; [reflexivity|exact N].
  - intros o1 [= <-] _ (w0 & Qw). cbn [o_c c_ph] in Qw. match goal with R : refuses_body _ _ _ _ _ |- _ => rewrite (way_dflt _ C) in R; destruct R; [|discriminate|discriminate] end. discriminate Qw.
Qed.
Lemma dflt_step s s' : serves s s' -> Dflt s -> Dflt s'.
Proof.
  intros (S & V) IH. destruct S as [[[S|h b m r A _ _ _ _]|L|a b C _ _ _ _ ->] _|S]; [exact (dflt_side _ _ S (sv_call _ _ V) IH)| | | |exact (dflt_chunk _ _ S IH)].
  - destruct IH as [C T W U]. destruct A. subst a. split; cbn [s_ctl s_octs s_cur] in *; auto.
    + intros o [= <-] _ Lf Kb. exact (W _ eq_refl eq_refl Lf Kb).
    + intros o [= <-] _. exact (U _ eq_refl eq_refl).
  - destruct IH as [C T W U]. destruct L; split; cbn [s_ctl s_octs s_cur] in *; auto; try (split; discriminate); intros o [= <-] Hh; discriminate Hh.
  - destruct IH as [Ca T W U]. split; cbn [s_ctl s_octs s_cur] in *; auto. intros n h x y I. apply in_app_or in I as [I|[I|[]]]; [exact (T _ _ _ _ I)|discriminate I].
Qed.
Theorem serve_dflt s : serve_run s -> Dflt s.
Proof. induction 1 as [|s s' _ IH S]; [exact dflt0|exact (dflt_step _ _ S IH)]. Qed.
Theorem never_processed s n h a b : serve_run s -> In (Took n h a b) (s_octs s) -> h = Discarded.
Proof. intros R. exact (de_took _ (serve_dflt _ R) n h a b). Qed.
(** Neither the limit on the length of a body nor that on its framing is
    checked when the body is discarded. *)
Theorem only_bad s o : serve_run s -> s_cur s = Some o -> o_hand o = true -> ~ cut_after (o_c o).
Proof. intros R. exact (de_cut _ (serve_dflt _ R) o). Qed.
(** What a step is that makes a final response: a handler's, or a refusal. *)
Lemma final_step s s' x : body_step cd s s' -> s_resp s' = s_resp s ++ [x] -> e_final x = true -> exists o o', s_cur s = Some o /\ s_cur s' = Some o' /\ o_sent o = false /\ o_sent o' = true /\ o_left o' = o_left o /\ o_hand o' = o_hand o /\
  e_no x = now s /\ s_lives s' = s_lives s /\ s_octs s' = s_octs s /\ s_got s' = s_got s /\ s_shut s = false /\ (o_hand o = true -> o_c o' = o_c o /\ s_ctl s' = s_ctl s) /\ (o_hand o = false -> last cd s s').
Proof.
  intros S E F. destruct S as [[[S|h b m r A _ _ _ _]|L|a b C _ _ _ _ ->] _|S].
  - exfalso. destruct S; cbn [s_resp] in E; try (destruct (no_add _ _ E)). apply app_inv_head in E. injection E as <-. discriminate F.
  - destruct A. subst a. cbn [s_resp] in E. apply app_inv_head in E. injection E as <-. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. cbn. repeat split; auto; discriminate.
  - pose proof L as L0. destruct L; cbn [s_resp] in E; apply app_inv_head in E; injection E as <-; do 2 eexists; (split; [reflexivity|]; split; [reflexivity|]; cbn; repeat split; auto; discriminate).
  - destruct (no_add _ _ E).
  - exfalso. destruct (chunk_still _ _ _ S) as (_ & _ & R & _). rewrite R in E. exact (no_add _ _ E).
Qed.
(** The four situations.  In the second the response is there before the
    request was read whole. *)
Theorem answer_when s s' o x : serve_run s -> serves s s' -> s_cur s = Some o -> o_hand o = true -> s_resp s' = s_resp s ++ [x] -> e_final x = true ->
  k_call (s_ctl s) = Back Discarded /\ (o_left o = false \/ (o_left o = true /\ (k_disc (s_ctl s) = true \/ k_gone (s_ctl s) = true \/ ended_short (o_c o)))) /\ exists m r, e_text x = resp_text m r /\ codes (r_code r).
Proof.
  intros R (_ & V) Eo Hh E F. destruct (sv_answer _ _ V _ _ Eo Hh E F) as (K & T). split; [exact K|]. split; [|exact T]. destruct (o_left o) eqn:Lf; [right; split; [reflexivity|exact (de_wait _ (serve_dflt _ R) _ Eo Hh Lf K)]|auto].
Qed.
End SERVE.
Lemma serving_more (P Q : nat -> Prop) s s' : (forall c, P c -> Q c) -> Serving P s s' -> Serving Q s s'.
Proof. intros PQ [A B C]. split; [exact A| |exact C]. intros o x Eo Hh E F. destruct (B _ _ Eo Hh E F) as (K & m & r & T & Cr). eauto 6. Qed.
Definition serves_in (cf : config) (cd : code) : st -> st -> Prop := serves cd (fun c => In c (codes_of cf)).
Definition run_in (cf : config) (cd : code) : st -> Prop := serve_run cd (fun c => In c (codes_of cf)).
Theorem returns_files cd s : run_in Returns cd s -> run_in Files cd s.
Proof. induction 1 as [|s s' _ IH (S & V)]; [constructor|]. refine (SvRS _ _ _ _ IH (conj S (serving_more _ _ _ _ _ V))). intros c I. exact (in_or_app _ _ _ (or_introl I)). Qed.

(** ** How much of a request was read (D2-22, D2-24) *)
Inductive reading := RNot | RHead | RNone | RPart | RWhole.
Definition rank (r : reading) : nat := match r with RNot => 0 | RHead => 1 | RNone => 2 | RPart => 3 | RWhole => 4 end.
Definition touches (i : nat) (e : oct_ev) : bool := match e with Took n _ _ _ => n =? i | _ => false end.
Definition nine_b (o : obj) : bool := match c_ph (o_c o) with PEnd (E09 _) => true | _ => false end.
Arguments nine_b : simpl never.
Definition at_hand (s : st) (i : nat) : reading := match s_cur s with
  | Some o => if o_left o then (if nine_b o then RWhole else if o_hand o then (if existsb (touches i) (s_octs s) then RPart else RNone) else RHead) else RNot
  | None => RNot end.
Definition reading_of (s : st) (i : nat) : reading := if i <? length (s_lives s) then RWhole else if i =? length (s_lives s) then at_hand s i else RNot.
(** A final response was made for it. *)
Definition Answered (s : st) (i : nat) : Prop := exists e, In e (s_resp s) /\ e_final e = true /\ e_no e = i.

Lemma touched_app i F G : existsb (touches i) (F ++ G) = existsb (touches i) F || existsb (touches i) G. Proof. apply existsb_app. Qed.
Lemma nine_is s o : s_cur s = Some o -> o_left o = true -> (nine_b o = true <-> Nine s).
Proof.
  intros E L. unfold nine_b. split.
  - intros N. destruct (c_ph (o_c o)) as [| | | | | | |e] eqn:P; try discriminate N. destruct e; try discriminate N. exists o. eauto.
  - intros (o1 & v & E1 & _ & P). assert (o1 = o) as -> by congruence. now rewrite P.
Qed.
Theorem whole_is s i : reading_of s i = RWhole <-> OriginRequestCompleted s i.
Proof.
  unfold reading_of, OriginRequestCompleted. destruct (Nat.ltb_spec i (length (s_lives s))) as [L|L]; [tauto|]. destruct (Nat.eqb_spec i (length (s_lives s))) as [E|E]; [|split; [discriminate|intros [Q|(Q & _)]; lia]]. unfold at_hand. split.
  - destruct (s_cur s) as [o|] eqn:Eo; [|discriminate]. destruct (o_left o) eqn:Lf; [|discriminate]. destruct (nine_b o) eqn:N; [intros _; right; split; [exact E|exact (proj1 (nine_is _ _ Eo Lf) N)]|destruct (o_hand o); [destruct (existsb _ _)|]; discriminate].
  - intros [Q|(_ & N)]; [lia|]. pose proof N as (o & v & Eo & Lf & _). rewrite Eo, Lf, (proj2 (nine_is _ _ Eo Lf) N). reflexivity.
Qed.
Theorem next_needs_whole s i j : i < j -> reading_of s j <> RNot -> reading_of s i = RWhole.
Proof.
  unfold reading_of. intros L N. destruct (Nat.ltb_spec j (length (s_lives s))) as [Q|Q]; [destruct (Nat.ltb_spec i (length (s_lives s))); [reflexivity|lia]|]. destruct (Nat.eqb_spec j (length (s_lives s))) as [E|E]; [destruct (Nat.ltb_spec i (length (s_lives s))); [reflexivity|lia]|contradiction].
Qed.
Lemma begun_le s i : reading_of s i <> RNot -> i <= length (s_lives s).
Proof. unfold reading_of. destruct (Nat.ltb_spec i (length (s_lives s))); [lia|]. destruct (Nat.eqb_spec i (length (s_lives s))); [lia|contradiction]. Qed.

Section READING.
Variable cd : code.
Local Abbreviation Step := (CStep (cd_conf cd) (cd_host cd) (cd_hand cd) (cd_disp cd) (cd_prh cd) (cd_keep cd)).
Lemma step_on a b : Step a b -> forall e, c_ph a <> PEnd e.
Proof. intros S e E. destruct S; cbn [c_ph] in E; try discriminate E. subst p. assumption. Qed.
Lemma nine_length s hd lf sn rs mo kp bg at0 tb : by_length s -> nine_b (Obj s hd lf sn rs mo kp bg at0 tb) = false.
Proof. unfold by_length, nine_b. cbn [o_c]. destruct (c_ph s); try tauto. destruct e; tauto. Qed.
Lemma came_untouched i x y : existsb (touches i) (came x y) = false.
Proof. unfold came. destruct (x <? y)%Z; reflexivity. Qed.
(** Two states with the same requests read whole. *)
Lemma reading_same s s' : length (s_lives s') = length (s_lives s) -> rank (at_hand s (length (s_lives s))) <= rank (at_hand s' (length (s_lives s))) /\ (Over s -> at_hand s' (length (s_lives s)) = at_hand s (length (s_lives s))) ->
  forall i, rank (reading_of s i) <= rank (reading_of s' i) /\ (Over s -> reading_of s' i = reading_of s i).
Proof.
  intros L (A & B) i. unfold reading_of. rewrite L. destruct (i <? length (s_lives s)); [split; [lia|reflexivity]|]. destruct (Nat.eqb_spec i (length (s_lives s))) as [->|]; [auto|split; [lia|reflexivity]].
Qed.
Lemma over_early o c nx out g w t ls E F : o_c o = c -> (forall e, c_ph c <> PEnd e) -> ~ Over (N (Some o) nx out false g w t c0 ls E F).
Proof. intros <- P [Q|[Q|(o1 & E1 & _ & [Q|(e & Q & _)])]]; cbn in *; try discriminate. injection E1 as <-. exact (P _ Q). Qed.
Lemma over_busy o nx out g w t k ls E F : at_work k -> ~ ended_short (o_c o) -> ~ Over (N (Some o) nx out false g w t k ls E F).
Proof. intros ((G & L) & _) P [Q|[Q|(o1 & E1 & _ & [Q|Q])]]; cbn in *; congruence. Qed.
Local Ltac nines := match goal with |- context [nine_b ?x] => destruct (nine_b x) end.
Local Ltac unfold_hand := unfold at_hand; cbn [s_cur s_octs s_lives o_left o_hand].
Theorem reading_step s s' : body_step cd s s' -> forall i, rank (reading_of s i) <= rank (reading_of s' i) /\ (Over s -> reading_of s' i = reading_of s i).
Proof.
  assert (Same : forall s s', length (s_lives s') = length (s_lives s) -> at_hand s' (length (s_lives s)) = at_hand s (length (s_lives s)) -> forall i, rank (reading_of s i) <= rank (reading_of s' i) /\ (Over s -> reading_of s' i = reading_of s i)) by (intros a b L H; apply reading_same; [exact L|rewrite H; split; [lia|reflexivity]]).
  assert (Ends : forall o nx out g w t k ls E F o' k' l F' , s_cur (N (Some o) nx out false g w t k ls E F) = Some o -> o_left o = true -> o_left o' = false -> at_work k -> ~ ended_short (o_c o) ->
    forall i, rank (reading_of (N (Some o) nx out false g w t k ls E F) i) <= rank (reading_of (N (Some o') nx out false g w t k' (ls ++ [l]) E F') i) /\ (Over (N (Some o) nx out false g w t k ls E F) -> reading_of (N (Some o') nx out false g w t k' (ls ++ [l]) E F') i = reading_of (N (Some o) nx out false g w t k ls E F) i)).
  { intros o nx out g w t k ls E F o' k' l F' _ Lf Lf' W Ns i. split; [|intros O; destruct (over_busy _ _ _ _ _ _ _ _ _ _ W Ns O)]. unfold reading_of. cbn [s_lives]. rewrite length_app. cbn [length]. destruct (Nat.ltb_spec i (length ls)), (Nat.ltb_spec i (length ls + 1)); try lia; cbn [rank]; try lia.
    - destruct (Nat.eqb_spec i (length ls)); [|cbn; lia]. destruct (at_hand _ i); cbn; lia.
    - destruct (Nat.eqb_spec i (length ls)); [lia|cbn; lia]. }
  intros [[[S|h b m r A _ _ _ _]|L|a b C _ _ _ _ ->] _|S].
  - destruct S; cbn [s_lives] in *; try (apply Same; [reflexivity|unfold_hand; try reflexivity]; fail).
    + subst k. apply reading_same; [reflexivity|]. cbn [s_lives]. split; [unfold_hand; cbn; lia|]. intros [Q|[Q|(o & Q & _)]]; discriminate Q.
    + subst k. apply reading_same; [reflexivity|]. cbn [s_lives]. split; [|intros O; exfalso; revert O; apply (over_early _ s); [reflexivity|exact (step_on _ _ H)]]. unfold_hand.
      assert (N0 : nine_b (Obj s false lf sn rs mo kp bg at0 tb) = false) by (unfold nine_b; cbn [o_c]; destruct (c_ph s) eqn:P; try reflexivity; destruct (step_on _ _ H _ P)). rewrite N0. destruct lf; [nines; cbn; lia|cbn; lia].
    + subst k. apply reading_same; [reflexivity|]. cbn [s_lives]. split; [|intros O; exfalso; revert O; eapply over_early; [reflexivity|discriminate]]. unfold_hand. rewrite (nine_length s') by assumption. change (nine_b (Obj s false lf sn rs mo kp bg at0 tb)) with false. destruct lf; [destruct (existsb _ _); cbn; lia|cbn; lia].
    + apply reading_same; [reflexivity|]. cbn [s_lives]. split; [|intros O; exfalso; revert O; eapply over_busy; [assumption|cbn [o_c]; match goal with B : by_length s |- _ => exact (proj1 (length_not_short _ B)) end]]. unfold_hand. rewrite !nine_length by assumption. rewrite touched_app. destruct (existsb (touches _) F); cbn; [lia|destruct (existsb _ _); cbn; lia].
    + apply Ends; try reflexivity; [assumption|]. exact (proj1 (chunks_not_short _ (or_intror H))).
    + apply Same; [reflexivity|]. unfold_hand. rewrite touched_app. cbn. rewrite !orb_false_r. reflexivity.
    + apply Same; [reflexivity|]. unfold_hand. destruct cur; [|reflexivity]. rewrite touched_app. cbn. rewrite !orb_false_r. reflexivity.
  - destruct A. subst a. apply Same; [reflexivity|]. unfold_hand. reflexivity.
  - destruct L; (apply reading_same; [reflexivity|]); cbn [s_lives].
    + destruct (refuses_step _ _ _ _ _ _ H) as (S & _). split; [|intros O; exfalso; revert O; apply (over_early _ s); [reflexivity|exact (step_on _ _ S)]]. unfold_hand. unfold nine_b at 1. cbn [o_c]. destruct (c_ph s) eqn:P; try (nines; cbn; lia). destruct (step_on _ _ S _ P).
    + unfold_hand. unfold nine_b. cbn [o_c]. rewrite H. split; [lia|reflexivity].
  - apply Same; [reflexivity|]. unfold at_hand. cbn [s_cur s_octs]. destruct (s_cur s); [|reflexivity]. rewrite touched_app. cbn. rewrite !orb_false_r. reflexivity.
  - destruct S; cbn [s_lives] in *; try (apply Same; [reflexivity|unfold_hand; try reflexivity]; fail).
    + subst k. apply reading_same; [reflexivity|]. cbn [s_lives]. split; [|intros O; exfalso; revert O; eapply over_early; [reflexivity|discriminate]]. unfold_hand. unfold nine_b. cbn [o_c s s' c_ph]. rewrite chunk_first by assumption. destruct lf; [destruct (existsb _ _); cbn; lia|cbn; lia].
    + apply reading_same; [reflexivity|]. cbn [s_lives]. split; [|intros O; exfalso; revert O; eapply over_busy; [assumption|exact (proj1 (chunks_not_short s ltac:(auto)))]]. unfold_hand.
      assert (Nn : forall c hd lf, in_chunks c \/ whole c -> nine_b (Obj c hd lf sn rs mo kp bg (Some at0) tb) = false) by (intros c hd lf [(k0 & P)|(? & ? & ? & P)]; unfold nine_b; cbn [o_c]; rewrite P; reflexivity). rewrite !Nn by auto. rewrite touched_app. destruct (existsb (touches _) F); cbn; [lia|destruct (existsb _ _); cbn; lia].
    + apply reading_same; [reflexivity|]. cbn [s_lives]. split; [|intros O; exfalso; revert O; eapply over_busy; [assumption|]; exact (proj1 (chunks_not_short (St (PChunk c) q lh tr) (or_introl (ex_intro _ c eq_refl))))]. unfold_hand. unfold nine_b at 1. cbn [o_c c_ph]. nines; destruct (existsb _ _); cbn; lia.
Qed.
(** What was read of a request stays read, and it goes no further when the
    reading was given up. *)
Corollary reading_up s s' i : body_step cd s s' -> rank (reading_of s i) <= rank (reading_of s' i). Proof. intros S. apply (reading_step _ _ S). Qed.
Corollary over_still s s' i : body_step cd s s' -> Over s -> reading_of s' i = reading_of s i. Proof. intros S. apply (reading_step _ _ S). Qed.
(** ** The response beside the reading (D2-23) *)
Theorem apart s s' : body_step cd s s' -> (exists x, s_resp s' = s_resp s ++ [x] /\ e_final x = true) -> (forall i, reading_of s' i = reading_of s i) /\ s_got s' = s_got s /\ s_octs s' = s_octs s.
Proof.
  intros S (x & E & F). destruct (final_step _ _ _ _ S E F) as (o & o' & Eo & Eo' & _ & _ & Lf & Hh & _ & Li & Oc & Gt & _ & Hc & La). split; [|auto]. intros i. unfold reading_of, at_hand. rewrite Li, Eo, Eo', Lf, Hh, Oc. destruct (o_hand o) eqn:Ho.
  - destruct (Hc eq_refl) as (Ec & _). unfold nine_b. rewrite Ec. reflexivity.
  - destruct (La eq_refl) as [s s2 z hd nine kp bg at0 tb nx out g w t ls E0 F0 h b r R _ _ _ _ _ _ _|s v kp bg at0 tb nx out g w t ls E0 F0 h b P]; cbn [s_cur] in Eo, Eo'; injection Eo as <-; injection Eo' as <-; [|unfold nine_b; cbn [o_c]; rewrite P; reflexivity].
    destruct (refuses_step _ _ _ _ _ _ R) as (S1 & _ & _ & _ & e & P & Oe). unfold nine_b. cbn [o_c o_left o_hand s_lives]. rewrite P. destruct (c_ph s) eqn:P0; try (destruct (step_on _ _ S1 _ P0)).
    all: destruct e; try reflexivity; exfalso; cbn in Oe; destruct Oe as [Q|[Q|(? & Q)]]; discriminate Q.
Qed.
(** A handler answers a request whose head it has read, and all before it
    were read whole; of its body it may have read nothing, a part, or all. *)
Theorem answer_known s s' o x : body_step cd s s' -> s_cur s = Some o -> o_hand o = true -> Body s -> s_resp s' = s_resp s ++ [x] -> e_final x = true ->
  e_no x = now s /\ 2 <= rank (reading_of s (e_no x)) /\ (o_left o = false -> reading_of s (e_no x) = RWhole) /\ forall i, i < e_no x -> reading_of s i = RWhole.
Proof.
  intros S Eo Hh B E F. destruct (final_step _ _ _ _ S E F) as (o1 & _ & Eo1 & _ & _ & _ & _ & _ & No & _). assert (o1 = o) as -> by congruence. split; [exact No|]. rewrite No. unfold now. rewrite Eo.
  assert (Lo : o_left o = false -> exists n, length (s_lives s) = Datatypes.S n) by (intros Lf; destruct (bo_late _ B _ Eo Hh) as (at0 & _ & _ & H); destruct (H Lf) as (ls & l & -> & _); rewrite length_app; cbn; exists (length ls); lia).
  assert (P : 2 <= rank (reading_of s (if o_left o then length (s_lives s) else pred (length (s_lives s))))).
  { unfold reading_of. destruct (o_left o) eqn:Lf; [rewrite Nat.ltb_irrefl, Nat.eqb_refl; unfold at_hand; rewrite Eo, Lf, Hh; destruct (nine_b o); [cbn; lia|]; match goal with |- context [existsb ?f ?l] => destruct (existsb f l) end; cbn; lia|]. destruct (Lo eq_refl) as (n & ->). cbn [pred]. rewrite (proj2 (Nat.ltb_lt n (Datatypes.S n)) ltac:(lia)). cbn. lia. }
  split; [exact P|]. split.
  - intros Lf. rewrite Lf. destruct (Lo Lf) as (n & En). unfold reading_of. rewrite En. cbn [pred]. rewrite (proj2 (Nat.ltb_lt n (Datatypes.S n)) ltac:(lia)). reflexivity.
  - intros i Li. apply (next_needs_whole _ _ _ Li). intros Q. rewrite Q in P. cbn in P. lia.
Qed.

(** ** One final response for a request *)
Definition finals (s : st) : list nat := map e_no (filter e_final (s_resp s)).
Record Once (s : st) : Prop := mkOnce {
  on_nd : NoDup (finals s);
  on_le : forall n, In n (finals s) -> n < now s \/ (n = now s /\ exists o, s_cur s = Some o /\ o_sent o = true);
  on_full : forall o, s_cur s = Some o -> o_left o = false -> s_lives s <> [] }.
Lemma once_move s s' : finals s' = finals s -> now s' = now s -> ((exists o, s_cur s = Some o /\ o_sent o = true) -> exists o, s_cur s' = Some o /\ o_sent o = true) -> (forall o, s_cur s' = Some o -> o_left o = false -> s_lives s' <> []) -> Once s -> Once s'.
Proof. intros F Nw C Fu [A B D]. split; [rewrite F; exact A| |exact Fu]. rewrite F, Nw. intros n I. destruct (B n I) as [L|(E & Q)]; auto. Qed.
Theorem once_step s s' : body_step cd s s' -> Once s -> Once s'.
Proof.
  intros S Oc. assert (Cases : (exists x, s_resp s' = s_resp s ++ [x] /\ e_final x = true) \/ finals s' = finals s).
  { destruct S as [[[S|h b m r A _ _ _ _]|L|a b C _ _ _ _ ->] _|S]; [|left; destruct A; subst a; eexists; split; reflexivity|left; destruct L; eexists; split; reflexivity|right; reflexivity|right; unfold finals; rewrite (proj1 (proj2 (proj2 (chunk_still _ _ _ S)))); reflexivity].
    right. unfold finals. destruct S; try reflexivity. cbn [s_resp]. rewrite filter_app. cbn. rewrite app_nil_r. reflexivity. }
  destruct Cases as [(x & E & F)|F].
  - destruct (final_step _ _ _ _ S E F) as (o & o' & Eo & Eo' & Sn & Sn' & Lf & _ & No & Li & _). destruct Oc as [A B D]. assert (Nw : now s' = now s) by (unfold now; rewrite Eo, Eo', Lf, Li; reflexivity).
    assert (Fs : finals s' = finals s ++ [now s]) by (unfold finals; rewrite E, filter_app, map_app; cbn; rewrite F; cbn; rewrite No; reflexivity). split.
    + rewrite Fs. apply NoDup_app; [exact A|repeat constructor; intros []|]. intros n I [<-|[]]. destruct (B _ I) as [Q|(_ & o1 & Q1 & Q2)]; [lia|congruence].
    + intros n I. rewrite Fs in I. rewrite Nw. apply in_app_or in I as [I|[<-|[]]]; [destruct (B _ I) as [Q|(Q & _)]; [auto|right; split; [exact Q|eauto]]|right; split; [reflexivity|eauto]].
    + intros o1 E1 L1. rewrite Li. apply (D o Eo). congruence.
  - assert (Gen : (exists o, s_cur s' = Some o) \/ s_cur s = None -> now s' = now s -> ((exists o, s_cur s = Some o /\ o_sent o = true) -> exists o, s_cur s' = Some o /\ o_sent o = true) -> (forall o, s_cur s' = Some o -> o_left o = false -> s_lives s' <> []) -> Once s') by (intros _ Nw C Fu; exact (once_move _ _ F Nw C Fu Oc)).
    assert (Kp : s_cur s' = None -> s_lives s' = s_lives s -> (exists o, s_cur s = Some o /\ o_left o = false) -> Once s').
    { intros C L (o & Eo & Lf). destruct Oc as [A B D]. specialize (D _ Eo Lf). split; [rewrite F; exact A| |rewrite C; discriminate]. rewrite F. intros n I. left. specialize (B _ I). unfold now in *. rewrite Eo, Lf in B. rewrite C, L. destruct (s_lives s); [contradiction|]. cbn in *. lia. }
    pose proof (on_full _ Oc) as D. clear Oc. destruct S as [[[S|h b m r A _ _ _ _]|L|a b C _ _ _ _ ->] _|S].
    + destruct S; cbn [s_cur s_lives] in *; try (apply Gen; [eauto|reflexivity|intros (o1 & [= <-] & Q); cbn [o_sent] in *; eauto|intros o1 [= <-]; exact (D _ eq_refl)]; fail); try (apply Kp; [reflexivity|reflexivity|eexists; split; reflexivity]).
      * apply Gen; [eauto|reflexivity|intros (o1 & Q & _); discriminate Q|intros o1 [= <-] Q; discriminate Q].
      * apply Gen; [eauto|unfold now; cbn; rewrite length_app; cbn; lia|intros (o1 & [= <-] & Q); cbn [o_sent] in *; eauto|intros o1 _ _ Q; destruct ls; discriminate Q].
      * apply Gen; [destruct cur; eauto|reflexivity|auto|exact D].
    + exfalso. destruct A. subst a. unfold finals in F. cbn [s_resp] in F. rewrite filter_app, map_app in F. exact (no_add _ _ (eq_sym F)).
    + exfalso. unfold finals in F. destruct L; cbn [s_resp] in F; rewrite filter_app, map_app in F; exact (no_add _ _ (eq_sym F)).
    + apply Gen; [destruct C as (o & Q & _); eauto|unfold now; cbn [s_cur s_lives]; reflexivity|auto|exact D].
    + destruct S; cbn [s_cur s_lives] in *; try (apply Gen; [eauto|reflexivity|intros (o1 & [= <-] & Q); cbn [o_sent] in *; eauto|intros o1 [= <-]; exact (D _ eq_refl)]; fail); try (apply Kp; [reflexivity|reflexivity|eexists; split; reflexivity]).
Qed.
Lemma once_run s : body_run cd s -> Once s.
Proof. induction 1 as [|s s' _ IH S]; [split; [constructor|intros n []|discriminate]|exact (once_step _ _ S IH)]. Qed.
Theorem answer_once s i j e f : body_run cd s -> nth_error (s_resp s) i = Some e -> nth_error (s_resp s) j = Some f -> e_final e = true -> e_final f = true -> e_no e = e_no f -> i = j.
Proof.
  intros R. pose proof (on_nd _ (once_run _ R)) as Nd. unfold finals in Nd. revert i j Nd. induction (s_resp s) as [|a l IH]; intros i j Nd Ei Ej Fe Ff No; [destruct i; discriminate Ei|].
  assert (Hd : forall b n, e_final a = true -> nth_error l n = Some b -> e_final b = true -> e_no a = e_no b -> False).
  { intros b n Fa Eb Fb Q. cbn in Nd. rewrite Fa in Nd. cbn in Nd. apply NoDup_cons_iff in Nd as (Nd & _). apply Nd. rewrite Q. apply in_map, filter_In. split; [exact (nth_error_In _ _ Eb)|exact Fb]. }
  destruct i as [|i], j as [|j]; cbn in Ei, Ej; [reflexivity| | |].
  - injection Ei as ->. destruct (Hd _ _ Fe Ej Ff No).
  - injection Ej as ->. destruct (Hd _ _ Ff Ei Fe (eq_sym No)).
  - f_equal. apply IH; auto. cbn in Nd. destruct (e_final a); [cbn in Nd; apply NoDup_cons_iff in Nd as (_ & Nd)|]; exact Nd.
Qed.
End READING.

(** ** Who made a response, and when *)
(** Each step makes at most one, a 100 included.  It is for the request at
    hand, which has a handler, or is refused in this step. *)
Theorem made_at cd s s' : body_step cd s s' -> s_resp s' = s_resp s \/ exists x, s_resp s' = s_resp s ++ [x] /\ e_no x = now s /\ ((exists o, s_cur s = Some o /\ o_hand o = true) \/ last cd s s').
Proof.
  intros [[[S|h b m r A _ _ _ _]|L|a b C _ _ _ _ ->] _|S]; [|right; destruct A; subst a; eexists; split; [reflexivity|]; split; [reflexivity|left; eexists; split; [reflexivity|cbn; first [assumption|reflexivity]]]| |left; reflexivity|left; exact (proj1 (proj2 (proj2 (chunk_still _ _ _ S))))].
  - destruct S; try (left; reflexivity). right. eexists. split; [reflexivity|]. split; [reflexivity|]. left. exists o. split; [reflexivity|]. assumption.
  - right. destruct (last_at _ _ _ L) as (e & o & _ & _ & _ & _ & _ & _ & _ & E & En & Nw & _). exists e. split; [exact E|]. split; [congruence|auto].
Qed.
