(** RFC 9112 §§2.2, 5.1-5.2. Projection onto the use of a field section.
    A parser can stream unrelated work. A use of folded data must use
    the replacement, never the raw continuation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFContext HFIngressLines
  HFH1CoverageSyntax HFH1Detail HFH1CoverageTransfer HFH1Receive HFClientRead.
Import ListNotations.

Definition response_events rp x :=
  match pline (rp_base rp) PStart x with
  | LOk _ y => scan (rp_base rp) (S (length y)) false y
  | _ => [] end.
Theorem after_status rp x v st rs fs data :
  RHead rp x v st rs fs data ->
  exists line y, pline (rp_base rp) PStart x = LOk line y /\
    StatusLine rp line v st rs /\ Fields (rp_base rp) PFields None true y fs data /\
    response_events rp x = scan (rp_base rp) (S (length y)) false y.
Proof.
  inversion 1; subst. unfold response_events. rewrite H0. eauto 8.
Qed.

Inductive action :=
| Parsed (es : list event)
| Normalized (fs : list field)
| Use (fs : list field)
| Relay (fs : list field)
| Replaced (status : nat) (explained : bool).
Definition consumer fs a := a = Use fs \/ a = Relay fs.
Inductive processed p es : list action -> Prop :=
| consume out tail :
    replay [] es out -> Forall (consumer (fields_of p out)) tail ->
    processed p es (Parsed es :: Normalized (fields_of p out) :: tail).
Definition folded_action lv p es code trace :=
  processed p es trace \/
  exists why, trace = [Parsed es; Replaced code why] /\ (lv = Should -> why = true).
Definition request_use lv p x trace :=
  folded (events p x) -> folded_action lv p (events p x) 400 trace.
Definition response_use lv rp x trace :=
  folded (response_events rp x) ->
  folded_action lv (rp_base rp) (response_events rp x) 502 trace.

Theorem before_use lv p es code trace fs :
  folded_action lv p es code trace ->
  In (Use fs) trace \/ In (Relay fs) trace ->
  exists out tail, replay [] es out /\ fs = fields_of p out /\
    trace = Parsed es :: Normalized fs :: tail.
Proof.
  intros [P|(why & -> & _)] I; [|cbn in I; intuition discriminate].
  inversion P as [out tail R F]; subst.
  rewrite Forall_forall in F. cbn in I.
  assert (E : fs = fields_of p out).
  { destruct I as [[A|[A|A]]|[A|[A|A]]]; try discriminate;
      specialize (F _ A); unfold consumer in F; intuition congruence. }
  exists out,tail. now rewrite E.
Qed.
Theorem request_fold p x trace :
  request_use Should p x trace -> folded (events p x) ->
  processed p (events p x) trace \/ trace = [Parsed (events p x); Replaced 400 true].
Proof. intros H F. destruct (H F) as [P|[w [-> W]]]; [auto|right; now rewrite (W eq_refl)]. Qed.
Theorem proxy_fold rp x trace :
  response_use Should rp x trace -> folded (response_events rp x) ->
  processed (rp_base rp) (response_events rp x) trace \/
  trace = [Parsed (response_events rp x); Replaced 502 true].
Proof. intros H F. destruct (H F) as [P|[w [-> W]]]; [auto|right; now rewrite (W eq_refl)]. Qed.

(** A listener may recognize requests even on a mixed protocol port.
    Impossible start/field syntax excludes merely unfinished input. *)
Definition appears x := exists c y rl, pline lenient_req PStart x = LOk c y /\ ReqLine lenient_req c rl.
Definition bad_syntax x :=
  HeadDead x \/ (HeadEnded x /\ ~ exists rl fs data, Head lenient_req x rl fs data).
Definition syntax_advice lv (dedicated : bool) x answer closed :=
  dedicated = true \/ appears x -> bad_syntax x -> BadGrammar lv answer closed.
Theorem dedicated_error x answer closed :
  syntax_advice Should true x answer closed -> bad_syntax x ->
  answer = Some 400 /\ closed = true.
Proof. intros A B. exact (A (or_introl eq_refl) B eq_refl). Qed.

(** Ended partial response header vs. no response at all. *)
Definition missing_head x :=
  x <> [] /\ ~ RHeadEnded x /\ ~ RHeadDead x.
Definition log_partial m x reason actions :=
  (missing_head x -> In MarkIncomplete actions) /\
  forall minor st rs fs data,
  RHead rlenient x (1,minor) st rs fs data ->
  recorded m x st minor rs fs data reason actions.
Theorem header_cut m x reason actions :
  missing_head x -> log_partial m x reason actions -> In MarkIncomplete actions.
Proof. firstorder. Qed.

Theorem apparent_error x answer closed c rest rl :
  pline lenient_req PStart x = LOk c rest -> ReqLine lenient_req c rl ->
  syntax_advice Should false x answer closed -> bad_syntax x ->
  answer = Some 400 /\ closed = true.
Proof. intros L R A B. apply A; [right; exists c,rest,rl; auto|exact B|reflexivity]. Qed.

Theorem failed_chunk m x reason actions minor st rs fs data :
  log_partial m x reason actions ->
  RHead rlenient x (1,minor) st rs fs data ->
  HFOctets.rsp_kind m st fs = HFOctets.KChunks ->
  (forall b tr rest, ~Chunked (rp_base rlenient) data b tr rest) ->
  In MarkIncomplete actions.
Proof.
  intros [_ R] H K N. exact (chunk_error _ _ _ _ _ _ _ _ _ (R _ _ _ _ _ H) K N).
Qed.
