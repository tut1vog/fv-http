(** * ES200: termination, GOAWAY and processing evidence on finite interleaved runs

    For every finite run of [ESMuxTerm] from an initial state:

    - INV89/INV90: the joint invariant [INVMuxTerm.TInv] holds at the
      end (stream ownership, reasons only on reset streams, GOAWAY bounds
      consistent with draining, streams above a bound terminal, bounds
      non-increasing);
    - the core moved by an [ESMux] run, so every conclusion of ES190
      holds for it: legal per-stream lifecycle, one final response per
      completed submission, deliveries to the submitting client, monotone
      submission state;
    - every arrival without delivery ([tlate]) carries no core label, so
      no application-layer delivery (INV88);
    - processing evidence is sound under the protocol-compliance contract
      [Honest]: [EDone] means processed, [EUnproc] means not processed;
      without the contract [EUnproc] says nothing
      ([INVMuxTerm.unproc_needs_contract]) and [EPossible] is open
      ([INVMuxTerm.evid_possible_open]);
    - [EDone] is never lost on any prefix (INV87);
    - while a connection is draining no stream starts on it.

    The boundary of ES-VI-A stays: responses come from the environment,
    so the proofs are about which request a response belongs to, not
    about whether its content is the right answer.  Identity and
    ownership are stated on the stream key (slot, generation, Stream ID)
    and the submission index; the intent-preservation results for
    H2/H3 -> H1 (IP91–IP100) speak about the same submission identity, so
    later cross-protocol work can join both at the submission index. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxMain ESMuxTerm INVMuxTerm.
Import ListNotations.

Section Main.
Context {Q R : Type}.
Variable lim : nat.

Lemma trun_app (s : tst Q) (es1 es2 : list (tev Q R)) s2 ls : trun lim s (es1 ++ es2) = Some (s2, ls) ->
  exists s1 ls1 ls2, trun lim s es1 = Some (s1, ls1) /\ trun lim s1 es2 = Some (s2, ls2) /\ ls = ls1 ++ ls2.
Proof.
  revert s ls. induction es1 as [|e es1 IH]; cbn -[tstep]; intros s ls H.
  - exists s, [], ls. auto.
  - destruct (tstep lim s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (trun lim s1 (es1 ++ es2)) as [(s3, ls')|] eqn:F; [|discriminate]. injection H as <- <-.
    destruct (IH s1 ls' F) as (sa & la & lb & A & B & ->). exists sa, (l :: la), lb.
    rewrite A. auto.
Qed.

Lemma done_run (s : tst Q) (es : list (tev Q R)) s' ls g : TInv lim s -> trun lim s es = Some (s', ls) ->
  evid s g = EDone -> evid s' g = EDone.
Proof.
  revert s ls. induction es as [|e es IH]; cbn -[tstep]; intros s ls I H D.
  - injection H as <- _. exact D.
  - destruct (tstep lim s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (trun lim s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    exact (IH s1 ls' (tinv_step lim s e s1 l I E) F (done_stays lim s e s1 l g I E D)).
Qed.

Lemma late_label (s : tst Q) (e : tev Q R) s' l : tstep lim s e = Some (s', l) -> tlate l = true -> tcore l = [].
Proof.
  destruct e as [e0|k sid|k sid rf|k L|k|k sid]; cbn -[mstep run].
  - destruct (_ && _); [|discriminate]. destruct (mstep lim _ e0) as [(?, ?)|]; [|discriminate].
    intros H. injection H as _ <-. discriminate.
  - destruct (mstep lim _ _) as [(?, ?)|]; [|discriminate]. intros H. injection H as _ <-. discriminate.
  - destruct (mstep lim _ _) as [(?, ?)|]; [|discriminate]. intros H. injection H as _ <-. discriminate.
  - destruct (nth_error _ k); [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (run lim _ _) as [(?, ?)|]; [|discriminate]. intros H. injection H as _ <-. discriminate.
  - destruct (mstep lim _ _) as [(?, ?)|]; [|discriminate]. intros H. injection H as _ <-. discriminate.
  - destruct (nth_error _ k); [|discriminate]. destruct (slive _); [|discriminate].
    destruct (why_of _ _) as [[| | |]|]; try discriminate. intros H. injection H as _ <-. reflexivity.
Qed.

Lemma late_run (s : tst Q) (es : list (tev Q R)) s' ls : trun lim s es = Some (s', ls) ->
  forall l, In l ls -> tlate l = true -> tcore l = [].
Proof.
  revert s ls. induction es as [|e es IH]; cbn -[tstep]; intros s ls H.
  - injection H as _ <-. intros _ [].
  - destruct (tstep lim s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (trun lim s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- <-.
    intros l0 [E0|Hl]; [subst l0; exact (late_label s e s1 l E)|exact (IH s1 ls' F l0 Hl)].
Qed.

Theorem es200 (t0 : tst Q) (es : list (tev Q R)) s ls : TInit t0 -> trun lim t0 es = Some (s, ls) ->
  TInv lim s /\
  (exists ces, run lim (core t0) ces = Some (core s, flat_map tcore ls) /\
    MInv lim (core s) /\
    (forall x, LRun None (proj x (flat_map tcore ls)) (sstat (core s) x)) /\
    (forall g, length (filter (fin_for g) (flat_map tcore ls)) = if is_done (mstat (core s) g) then 1 else 0) /\
    (forall ls1 l ls2 c g r fin, flat_map tcore ls = ls1 ++ l :: ls2 -> ldel l = Some (c, g, r, fin) ->
       g < length (msubs (core s)) /\ c = client_of (msubs (core s)) g /\
       (exists x, In (x, EAct (AResp fin)) (lfx l) /\
          (exists sa sl, run lim (core t0) (firstn (length ls1) ces) = Some (sa, ls1) /\
             nth_error (mslots sa) (kslot x) = Some sl /\ kgen x = sgen sl /\ slive sl = true) /\
          exists t, In t (mstr (core s)) /\ skey t = x /\ ssub t = g)) /\
    (forall ls1 ls2 g, flat_map tcore ls = ls1 ++ ls2 -> exists sa, run lim (core t0) (firstn (length ls1) ces) = Some (sa, ls1) /\
       jadv (mstat sa g) (mstat (core s) g))) /\
  (forall l, In l ls -> tlate l = true -> tcore l = []) /\
  (forall P g, Honest P s -> (evid s g = EDone -> Processed P s g) /\ (evid s g = EUnproc -> ~ Processed P s g)) /\
  (forall n sa la g, trun lim t0 (firstn n es) = Some (sa, la) -> evid sa g = EDone -> evid s g = EDone) /\
  GMono (gaways s) /\
  (forall k L g, drain_of s k = Some L -> tstep lim s (@TCore Q R (MStart g k)) = None).
Proof.
  intros Hi H. pose proof (tinv_init lim t0 Hi) as I0.
  pose proof (tinv_run lim t0 es s ls I0 H) as I.
  split; [exact I|]. split.
  { destruct (trun_core lim t0 es s ls H) as (ces & Hc). exists ces. split; [exact Hc|].
    exact (es190_mux lim (core t0) ces (core s) (flat_map tcore ls) (proj1 Hi) Hc). }
  split; [exact (late_run t0 es s ls H)|].
  split; [intros P g Ho; split; [exact (evid_done_sound P s g Ho)|exact (evid_unproc_sound lim P s g I Ho)]|].
  split.
  { intros n sa la g Hn D. rewrite <- (firstn_skipn n es) in H.
    destruct (trun_app t0 _ _ s ls H) as (s1 & l1 & l2 & A & B & _). rewrite Hn in A. injection A as <- _.
    exact (done_run sa _ s l2 g (tinv_run lim t0 _ sa la I0 Hn) B D). }
  split; [exact (gaway_mono lim s I)|].
  intros k L g D. exact (drain_no_start lim s g k L D).
Qed.

End Main.
