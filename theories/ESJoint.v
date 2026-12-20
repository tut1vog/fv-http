(** * ES171-ES178 (file ESJoint): one HTTP/1.1 execution, both directions

    ES-V-I.  No new model: the byte-level model [ESBytes.BStep] already
    carries submissions and dispatches ([ESUnify]), slots and back-end
    commits ([ESRes]), response queues and deliveries ([ESResp]), response
    generation ([ESGen]) and bytes.  This file reads one execution of it
    from both sides.

    ES171 [joint_trace]: the history of one byte-level execution projects
    to a request-side ([ESUnify.UStep]) history and to a response-side
    ([ESResp.VStep]) history, ending in the request-side and response-side
    components of the same final state; the request-side history is the
    request events of the response-side one ([joint_req_resp]).
    ES172 [JId], [id_chain]: a submission [g] dispatched at position [p],
    written as the [j]-th request of the connection of generation [gn] on
    slot [k]; each link of submission -> dispatch -> (slot, generation,
    index) is injective both ways ([id_sub_unique], [id_key_unique]); a
    back-end commit, a generated response and a delivery each name one
    such [p] ([id_commit], [id_delivery], [id_generated]).
    ES173 [jstat] (the six states of [INVJoint.jst]); [jstat_req]: "not
    submitted" and "queued" read off the request-side projection alone;
    [jstat_resp]: once dispatched, the state is [ESLife.blstat] of the
    dispatch position, read off the response side and the stop flag;
    [jstat_spec]: in terms of [ESResp.Completed], dispatch records and
    liveness.
    ES174 [joint_owner]: every delivery belongs to exactly one submission,
    which was dispatched and was sent by the client the delivery went to;
    [joint_final_unique]: at most one final response per submission.
    ES175 [queued_excl]: a queued submission has no dispatch record, no
    back-end commit, no delivery; a dispatched one is in exactly one of
    waiting, partial, completed, terminated ([dispatched_partition]).
    ES176 [close_bidir]: a request-side close or reclaim and the back
    end's close change no submission's state; after a request-side close
    nothing is dispatched to that slot before it is opened again.
    ES177 [wipe_bidir]: wiping a slot terminates exactly the unfinished
    requests dispatched to it and changes no other state; [stop_bidir]: a
    read that stops a slot leaves every request dispatched to the slot
    completed or terminated; after either, the request stays so.
    ES178 [reopen_bidir]: after a slot is opened again, the requests of
    its earlier connections stay completed or terminated in every
    continuation, and no later delivery belongs to them.
    Model only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify ESResp
  INVCore INVEvent INVChain INVInterval INVOblig INVJoint ESGen ESBytes ESTerm ESLife.
Import ListNotations.

Lemma proj_id {O} (es : list O) : proj O (fun e => Some e) es = es.
Proof. induction es as [|e es IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.

Lemma proj_proj {O1 O2 E} (o1 : E -> option O1) (o2 : O1 -> option O2) es :
  proj O2 o2 (proj O1 o1 es) = proj O2 (fun e => match o1 e with Some x => o2 x | None => None end) es.
Proof.
  unfold proj. induction es as [|e es IH]; [reflexivity|]. cbn [flat_map]. rewrite flat_map_app, IH.
  destruct (o1 e) as [x|]; cbn; [destruct (o2 x)|]; reflexivity.
Qed.

(** Position of the first dispatch of submission [g]. *)
Fixpoint dpos {L} (g : nat) (ds : list (nat * L)) : option nat :=
  match ds with
  | [] => None
  | (g', _) :: ds' => if Nat.eqb g g' then Some 0 else option_map S (dpos g ds')
  end.

Lemma dpos_some {L} g (ds : list (nat * L)) p : dpos g ds = Some p -> exists r, nth_error ds p = Some (g, r).
Proof.
  revert p. induction ds as [|[g' r'] ds IH]; intros p E; [discriminate E|]. cbn in E.
  destruct (Nat.eqb_spec g g') as [->|_]; [injection E as <-; exists r'; reflexivity|].
  destruct (dpos g ds) as [p'|] eqn:E'; [|discriminate E]. injection E as <-. exact (IH p' eq_refl).
Qed.

Lemma dpos_none {L} g (ds : list (nat * L)) : dpos g ds = None <-> ~ In g (map fst ds).
Proof.
  induction ds as [|[g' r'] ds IH]; [split; [intros _ []|reflexivity]|]. cbn [dpos map fst In].
  destruct (Nat.eqb_spec g g') as [->|N]; [split; [discriminate|intros H; exfalso; apply H; left; reflexivity]|].
  destruct (dpos g ds) as [p|] eqn:E; cbn [option_map].
  - split; [discriminate|]. intros H. exfalso. apply H. right.
    destruct (dpos_some g ds p E) as (r & Er). exact (in_map fst _ (g, r) (nth_error_In _ _ Er)).
  - split; [|reflexivity]. intros _ [Eq|I]; [exact (N (eq_sym Eq))|exact (proj1 IH eq_refl I)].
Qed.

Lemma dpos_nth {L} g (ds : list (nat * L)) p r : NoDup (map fst ds) -> nth_error ds p = Some (g, r) -> dpos g ds = Some p.
Proof.
  revert p. induction ds as [|[g' r'] ds IH]; intros p Nd E; [destruct p; discriminate E|].
  cbn [map fst] in Nd. apply NoDup_cons_iff in Nd as (Ni & Nd). cbn [dpos].
  destruct p as [|p]; cbn in E.
  - injection E as -> ->. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec g g') as [->|_].
    + exfalso. apply Ni. exact (in_map fst _ (g', r) (nth_error_In _ _ E)).
    + rewrite (IH p Nd E). reflexivity.
Qed.

Lemma dpos_app {L} g (ds l : list (nat * L)) p : dpos g ds = Some p -> dpos g (ds ++ l) = Some p.
Proof.
  revert p. induction ds as [|[g' r'] ds IH]; intros p E; [discriminate E|]. cbn in *.
  destruct (Nat.eqb g g'); [exact E|]. destruct (dpos g ds) as [q|]; [|discriminate E]. injection E as <-.
  rewrite (IH q eq_refl). reflexivity.
Qed.

Section Joint.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Variable N : nat.
  Variable Rsp : Type.
  Variable fin : Rsp -> bool.
  Variables (B Ctx : Type) (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
  Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
  Variable eqv : Rsp -> Rsp -> Prop.
  Variables (qctx : Q' -> Ctx) (lctx : L -> Ctx).

  Local Abbreviation bst := (bstate A W Q' L Rsp B Ctx).
  Local Abbreviation bevt := (bev W L Rsp).
  Local Abbreviation BSt := (BStep A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).
  Local Abbreviation BI := (fun b : bst => b = binit A W Q' L N Rsp B Ctx).
  Local Abbreviation BReach := (Reach bst bevt BI BSt).
  Local Abbreviation BRun := (BRun A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).
  Local Abbreviation bf := (b_f A W Q' L Rsp B Ctx).
  Local Abbreviation bstop := (b_stop A W Q' L Rsp B Ctx).
  Local Abbreviation bdl := (b_dl A W Q' L Rsp B Ctx).
  Local Abbreviation F := (fstate A W Q' L Rsp).
  Local Abbreviation V := (vst A W Q' L Rsp).
  Local Abbreviation VSt := (VStep A W Q' L wb P mr fwd Rsp fin).
  Local Abbreviation VI := (fun v : V => v = vinit A W Q' L N Rsp).
  Local Abbreviation VReach := (Reach V (vev W L Rsp) VI VSt).
  Local Abbreviation U := (ust A W Q' L).
  Local Abbreviation USt := (UStep A W Q' L wb P mr fwd).
  Local Abbreviation UI := (fun u : U => u = uinit A W Q' L N).
  Local Abbreviation UReach := (Reach U (uev W L) UI USt).
  Local Abbreviation fv := (f_v A W Q' L Rsp).
  Local Abbreviation vu := (v_u A W Q' L Rsp).
  Local Abbreviation vsent := (v_sent A W Q' L Rsp).
  Local Abbreviation vdl := (v_dl A W Q' L Rsp).
  Local Abbreviation usub := (u_sub A W Q' L).
  Local Abbreviation udisp := (u_disp A W Q' L).
  Local Abbreviation uslots := (u_slots A W Q' L).
  Local Abbreviation ulog := (u_log A W Q' L).
  Local Abbreviation SL := (SL A W Q').
  Local Abbreviation rgen := (r_gen A W Q').
  Local Abbreviation dk := (d_k Rsp).
  Local Abbreviation dg := (d_g Rsp).
  Local Abbreviation dj := (d_j Rsp).
  Local Abbreviation dfin := (d_fin Rsp).
  Local Abbreviation dcl := (d_cl Rsp).
  Local Abbreviation Completed := (Completed A W Q' L Rsp).
  Local Abbreviation Corresponds := (Corresponds A W Q' L Rsp).
  Local Abbreviation blstat := (blstat A W Q' L Rsp B Ctx).

  (** ** ES171: one trace, two directions *)
  Definition breq (e : bevt) : option (uev W L) := match e with BReq _ _ _ e0 => Some e0 | _ => None end.
  Definition bresp (e : bevt) : option (vev W L Rsp) :=
    match bobs W L Rsp e with Some x => fobs W L Rsp x | None => None end.

  Lemma proj_ext {O E} (o o' : E -> option O) es : (forall e, o e = o' e) -> proj O o es = proj O o' es.
  Proof. intros H. unfold proj. induction es as [|e es IH]; [reflexivity|]. cbn [flat_map]. rewrite H, IH. reflexivity. Qed.

  Theorem joint_trace h b : HReach bst bevt BI BSt h b ->
    exists hu hv, HReach U (uev W L) UI USt hu (vu (fv (bf b))) /\ HReach V (vev W L Rsp) VI VSt hv (fv (bf b)) /\
      evs hv = proj _ bresp (evs h) /\ evs hu = proj _ breq (evs h).
  Proof.
    intros H.
    destruct (obs_trace_sim _ _ _ _ _ _ _ _ _ _ _ _ (bytes_proj A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx) h b H)
      as (hf & f & Hf1 & Rf & Ef). cbn beta in Rf. subst f. rewrite proj_id in Ef.
    destruct (obs_trace_sim _ _ _ _ _ _ _ _ _ _ _ _ (gen_proj A W Q' L wb P mr fwd N Rsp fin) hf _ Hf1)
      as (hv & v & Hv & Rv & Ev). cbn beta in Rv. subst v. rewrite proj_id in Ev.
    destruct (obs_trace_sim _ _ _ _ _ _ _ _ _ _ _ _ (resp_proj A W Q' L wb P mr fwd N Rsp fin) hv _ Hv)
      as (hu & u & Hu & Ru & Eu). cbn beta in Ru. subst u. rewrite proj_id in Eu.
    exists hu, hv. split; [exact Hu|split; [exact Hv|]].
    assert (Evh : evs hv = proj _ bresp (evs h)) by (rewrite Ev, Ef, proj_proj; reflexivity).
    split; [exact Evh|]. rewrite Eu, Evh. unfold bresp. rewrite proj_proj. apply proj_ext.
    intros [e0|k x|k n|k|k]; reflexivity.
  Qed.

  (** The request side is the request events of the response side. *)
  Theorem joint_req_resp es : proj _ (vobs W L Rsp) (proj _ bresp es) = proj _ breq es.
  Proof. unfold bresp. rewrite !proj_proj. apply proj_ext. intros [e0|k x|k n|k|k]; reflexivity. Qed.

  Lemma ureach_b b : BReach b -> UReach (vu (fv (bf b))).
  Proof.
    intros H. exact (resp_unify_reach A W Q' L wb P mr fwd N Rsp fin _
      (gen_vreach A W Q' L wb P mr fwd N Rsp fin _ (bytes_freach A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H))).
  Qed.

  Lemma vreach_b b : BReach b -> VReach (fv (bf b)).
  Proof.
    intros H. exact (gen_vreach A W Q' L wb P mr fwd N Rsp fin _ (bytes_freach A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H)).
  Qed.

  (** ** ES172: identities *)
  Definition jsub (b : bst) := usub (vu (fv (bf b))).
  Definition jdisp (b : bst) := udisp (vu (fv (bf b))).

  Definition JId (b : bst) (g p k gn j : nat) : Prop :=
    exists r, nth_error (jdisp b) p = Some (g, r) /\ nth_error (vsent (fv (bf b))) p = Some (k, gn, j, p).

  Lemma disp_sub_u u : UReach u -> forall p g r, nth_error (udisp u) p = Some (g, r) -> exists cl, nth_error (usub u) g = Some (cl, r).
  Proof.
    induction 1 as [u Iu|u e u' _ IH St]; [subst u; intros p g r E; destruct p; discriminate E|].
    intros p g r E. destruct St; cbn [u_disp u_sub] in *.
    - destruct (IH p g r E) as (cl0 & E0). exists cl0. exact (nth_app_some _ _ _ _ E0).
    - exact (IH p g r E).
    - apply nth_snoc_inv in E as [(E & _)|(_ & E)]; [exact (IH p g r E)|]. injection E as -> ->. eauto.
    - exact (IH p g r E).
    - exact (IH p g r E).
    - exact (IH p g r E).
    - exact (IH p g r E).
    - exact (IH p g r E).
    - exact (IH p g r E).
  Qed.

  Lemma disp_nodup b : BReach b -> NoDup (map fst (jdisp b)).
  Proof. intros H. exact (proj1 (unify_dispatch A W Q' L wb P mr fwd N _ (ureach_b b H))). Qed.

  Lemma disp_sub b p g r : BReach b -> nth_error (jdisp b) p = Some (g, r) -> exists cl, nth_error (jsub b) g = Some (cl, r).
  Proof. intros H. exact (disp_sub_u _ (ureach_b b H) p g r). Qed.

  Lemma sent_of_disp b p : BReach b -> p < length (jdisp b) -> exists k gn j, nth_error (vsent (fv (bf b))) p = Some (k, gn, j, p).
  Proof.
    intros H Lp. destruct (vinv_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H) as (_ & Ln & Ix & _).
    unfold jdisp in Lp. rewrite <- Ln in Lp. destruct (nth_error (vsent (fv (bf b))) p) as [[[[k gn] j] q]|] eqn:E;
      [|apply nth_error_None in E; lia].
    assert (q = p) by exact (Ix p k gn j q E). subst q. exists k, gn, j. reflexivity.
  Qed.

  Lemma disp_of_sent b p t : BReach b -> nth_error (vsent (fv (bf b))) p = Some t -> exists g r, nth_error (jdisp b) p = Some (g, r).
  Proof.
    intros H E. destruct (vinv_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H) as (_ & Ln & _).
    pose proof (nth_some_lt _ _ _ E) as Lp. rewrite Ln in Lp. unfold jdisp.
    destruct (nth_error (udisp (vu (fv (bf b)))) p) as [[g r]|] eqn:Ed; [eauto|apply nth_error_None in Ed; lia].
  Qed.

  Theorem id_exists b g p r : BReach b -> nth_error (jdisp b) p = Some (g, r) -> exists k gn j, JId b g p k gn j.
  Proof.
    intros H E. destruct (sent_of_disp b p H (nth_some_lt _ _ _ E)) as (k & gn & j & Es). exists k, gn, j, r. auto.
  Qed.

  Theorem id_sub_unique b g p k gn j g' p' k' gn' j' : BReach b -> JId b g p k gn j -> JId b g' p' k' gn' j' -> (g = g' <-> p = p').
  Proof.
    intros H (r & E1 & _) (r' & E2 & _). split.
    - intros <-. pose proof (dpos_nth g _ p r (disp_nodup b H) E1) as D1. pose proof (dpos_nth g _ p' r' (disp_nodup b H) E2) as D2. congruence.
    - intros <-. congruence.
  Qed.

  Theorem id_key_unique b g p k gn j g' p' : BReach b -> JId b g p k gn j -> JId b g' p' k gn j -> p = p' /\ g = g'.
  Proof.
    intros H (r & E1 & S1) (r' & E2 & S2). destruct (vinv_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H) as (_ & _ & _ & Nd & _).
    pose proof (keys_in _ _ Nd (nth_error_In _ _ S1) _ (nth_error_In _ _ S2) eq_refl) as E. injection E as ->.
    split; [reflexivity|congruence].
  Qed.

  Theorem id_commit b m le p : BReach b -> nth_error (ulog (vu (fv (bf b)))) m = Some le -> l_src Q' le = Some p ->
    exists g, JId b g p (l_slot Q' le) (l_gen Q' le) (l_idx Q' le).
  Proof.
    intros H Em Ep. pose proof (vinv_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H) as Iv.
    pose proof Iv as (_ & _ & _ & _ & _ & Lg & _). pose proof (Lg m le p Em Ep) as I.
    pose proof (sent_at A W Q' L Rsp _ _ Iv I) as Es. cbn beta iota in Es.
    destruct (disp_of_sent b p _ H Es) as (g & r & Ed). exists g, r. auto.
  Qed.

  Theorem id_delivery b d : BReach b -> In d (vdl (fv (bf b))) ->
    exists g p, JId b g p (dk d) (dg d) (dj d) /\ Corresponds (fv (bf b)) d p /\
      exists r, nth_error (jsub b) g = Some (dcl d, r).
  Proof.
    intros H I. pose proof (vinv_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H) as Iv.
    pose proof Iv as (_ & _ & _ & _ & Dl & _). destruct (Dl d I) as (p & C & g & r & Ed & Es).
    pose proof (sent_at A W Q' L Rsp _ _ Iv C) as Ep. cbn beta iota in Ep.
    exists g, p. split; [exists r; split; [exact Ed|exact Ep]|]. split; [exact C|]. exists r. exact Es.
  Qed.

  Section Faith.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    Theorem id_generated b m p : BReach b -> GeneratedFor A W Q' L Rsp (bf b) m p ->
      exists d g, nth_error (vdl (fv (bf b))) m = Some d /\ JId b g p (dk d) (dg d) (dj d).
    Proof.
      intros H G. pose proof G as (d & _ & _ & _ & _ & Em & _).
      pose proof (proj1 (bytes_queue A W Q Q' L wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx Hf Hs b m d p H Em) G) as C.
      pose proof (vinv_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H) as Iv.
      pose proof (sent_at A W Q' L Rsp _ _ Iv C) as Ep. cbn beta iota in Ep.
      destruct (disp_of_sent b p _ H Ep) as (g & r & Ed). exists d, g. split; [exact Em|exists r; auto].
    Qed.
  End Faith.

  (** ** ES173: the state of a submission *)
  Definition jstat (b : bst) (g : nat) : jst :=
    jclass (Nat.ltb g (length (jsub b))) (option_map (blstat b) (dpos g (jdisp b))).

  Lemma blstat_born b p : BReach b -> p < length (jdisp b) -> blstat b p <> LUnborn.
  Proof.
    intros H Lp. destruct (sent_of_disp b p H Lp) as (k & gn & j & E).
    intros D. apply (proj1 (blstat_spec A W Q' L Rsp B Ctx b p)) in D. congruence.
  Qed.

  (** Not submitted, and queued: read off the request side alone. *)
  Theorem jstat_req b g : BReach b ->
    (jstat b g = JNone <-> length (usub (vu (fv (bf b)))) <= g) /\
    (jstat b g = JQueued <-> g < length (usub (vu (fv (bf b)))) /\ ~ In g (map fst (udisp (vu (fv (bf b)))))).
  Proof.
    intros H. unfold jstat, jclass, jsub. destruct (Nat.ltb_spec g (length (usub (vu (fv (bf b)))))) as [Lt|Ge].
    - destruct (dpos g (jdisp b)) as [p|] eqn:D; cbn [option_map].
      + destruct (dpos_some g _ p D) as (r & Ed). pose proof (blstat_born b p H (nth_some_lt _ _ _ Ed)) as Nb.
        assert (Ij : In g (map fst (jdisp b))) by exact (in_map fst _ (g, r) (nth_error_In _ _ Ed)).
        split; [split; [destruct (blstat b p); discriminate|lia]|].
        split; [intros E; destruct (blstat b p); try discriminate E; exfalso; exact (Nb eq_refl)|intros (_ & Ni); exfalso; exact (Ni Ij)].
      + apply dpos_none in D. split; [split; [discriminate|lia]|split; [intros _; split; [exact Lt|exact D]|reflexivity]].
    - split; [split; [intros _; exact Ge|reflexivity]|split; [discriminate|lia]].
  Qed.

  (** Once dispatched, the response side and the stop flag decide. *)
  Theorem jstat_resp b g p : BReach b -> dpos g (jdisp b) = Some p ->
    g < length (jsub b) /\ jstat b g = jlift (blstat b p) /\ blstat b p <> LUnborn.
  Proof.
    intros H D. destruct (dpos_some g _ p D) as (r & Ed). destruct (disp_sub b p g r H Ed) as (cl & Es).
    pose proof (nth_some_lt _ _ _ Es) as Lt. split; [exact Lt|]. split; [|exact (blstat_born b p H (nth_some_lt _ _ _ Ed))].
    unfold jstat, jclass. rewrite D. apply Nat.ltb_lt in Lt. rewrite Lt. reflexivity.
  Qed.

  Theorem jstat_spec b g p : BReach b -> dpos g (jdisp b) = Some p ->
    exists k gn j, JId b g p k gn j /\
      (jstat b g = JDone <-> Completed (fv (bf b)) p) /\
      (jstat b g = JTerm <-> ~ Completed (fv (bf b)) p /\ ~ (vliveb A W Q' L Rsp (fv (bf b)) k gn = true /\ bstop b k = false)) /\
      (jstat b g = JPart <-> ~ Completed (fv (bf b)) p /\ vliveb A W Q' L Rsp (fv (bf b)) k gn = true /\ bstop b k = false /\
                               exists d, In d (vdl (fv (bf b))) /\ Corresponds (fv (bf b)) d p) /\
      (jstat b g = JWait <-> vliveb A W Q' L Rsp (fv (bf b)) k gn = true /\ bstop b k = false /\
                               ~ exists d, In d (vdl (fv (bf b))) /\ Corresponds (fv (bf b)) d p).
  Proof.
    intros H D. destruct (dpos_some g _ p D) as (r & Ed). destruct (id_exists b g p r H Ed) as (k & gn & j & Id).
    exists k, gn, j. split; [exact Id|]. destruct (jstat_resp b g p H D) as (_ & -> & _).
    pose proof Id as (r' & _ & Es). destruct (proj2 (blstat_spec A W Q' L Rsp B Ctx b p) k gn j Es) as (S1 & S2 & S3 & S4).
    assert (Jl : forall l, (jlift l = JDone <-> l = LDone) /\ (jlift l = JTerm <-> l = LTerm) /\
                           (jlift l = JPart <-> l = LPart) /\ (jlift l = JWait <-> l = LWait))
      by (intros []; cbn; repeat split; intros E; first [reflexivity|discriminate E]).
    destruct (Jl (blstat b p)) as (J1 & J2 & J3 & J4).
    split; [exact (iff_trans J1 S1)|split; [exact (iff_trans J2 S2)|split; [exact (iff_trans J3 S3)|exact (iff_trans J4 S4)]]].
  Qed.

  (** ** ES174: one owner per response *)
  Theorem joint_owner b d : BReach b -> In d (vdl (fv (bf b))) ->
    exists! g, exists p, dpos g (jdisp b) = Some p /\ Corresponds (fv (bf b)) d p /\
      exists r, nth_error (jsub b) g = Some (dcl d, r).
  Proof.
    intros H I. destruct (id_delivery b d H I) as (g & p & (r & Ed & _) & C & Es). exists g. split.
    - exists p. split; [exact (dpos_nth g _ p r (disp_nodup b H) Ed)|split; [exact C|exact Es]].
    - intros g' (p' & D' & C' & _). pose proof (vinv_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H) as Iv.
      pose proof (corr_fun A W Q' L Rsp _ d p p' Iv C C') as <-. destruct (dpos_some g' _ p D') as (r' & Ed'). congruence.
  Qed.

  Theorem joint_final_unique b g m m' d d' : BReach b ->
    nth_error (vdl (fv (bf b))) m = Some d -> nth_error (vdl (fv (bf b))) m' = Some d' -> dfin d = true -> dfin d' = true ->
    (exists p, dpos g (jdisp b) = Some p /\ Corresponds (fv (bf b)) d p) ->
    (exists p, dpos g (jdisp b) = Some p /\ Corresponds (fv (bf b)) d' p) -> m = m'.
  Proof.
    intros H Em Em' F1 F2 (p & D & C) (p' & D' & C'). rewrite D in D'. injection D' as <-.
    exact (resp_final_unique A W Q' L wb P mr fwd N Rsp fin _ m m' d d' p (vreach_b b H) Em Em' F1 F2 C C').
  Qed.

  (** ** ES175: queued and dispatched are apart *)
  Theorem queued_excl b g : BReach b -> jstat b g = JQueued ->
    (forall p r, nth_error (jdisp b) p <> Some (g, r)) /\
    (forall m le p r, nth_error (ulog (vu (fv (bf b)))) m = Some le -> l_src Q' le = Some p -> nth_error (jdisp b) p <> Some (g, r)) /\
    (forall d, In d (vdl (fv (bf b))) -> forall g' p, JId b g' p (dk d) (dg d) (dj d) -> g' <> g).
  Proof.
    intros H Q0. apply (jstat_req b g H) in Q0 as (_ & Ni).
    assert (Nd : forall p r, nth_error (jdisp b) p <> Some (g, r)) by (intros p r E; apply Ni; exact (in_map fst _ (g, r) (nth_error_In _ _ E))).
    split; [exact Nd|split; [intros m le p r _ _; exact (Nd p r)|]].
    intros d _ g' p (r & Ed & _) <-. exact (Nd p r Ed).
  Qed.

  Theorem dispatched_partition b g p : BReach b -> dpos g (jdisp b) = Some p ->
    jstat b g = JWait \/ jstat b g = JPart \/ jstat b g = JDone \/ jstat b g = JTerm.
  Proof.
    intros H D. destruct (jstat_resp b g p H D) as (_ & -> & Nb). destruct (blstat b p); cbn; auto. exfalso. exact (Nb eq_refl).
  Qed.

  (** ** The state only advances *)
  Lemma vstep_ud v e v' : VSt v e v' ->
    (exists l, usub (vu v') = usub (vu v) ++ l) /\ (exists l, udisp (vu v') = udisp (vu v) ++ l).
  Proof.
    destruct 1; cbn [v_u u_sub u_disp]; try (split; exists []; rewrite app_nil_r; reflexivity).
    - split; [exists []; rewrite app_nil_r; reflexivity|eexists; reflexivity].
    - destruct (uother A W Q' L wb P mr fwd u e u' H H0 H1) as (E1 & E2 & _). split; [exact E2|exists []; rewrite E1, app_nil_r; reflexivity].
  Qed.

  Lemma bstep_ud b e b' : BSt b e b' -> (exists l, jsub b' = jsub b ++ l) /\ (exists l, jdisp b' = jdisp b ++ l).
  Proof.
    intros St. unfold jsub, jdisp.
    destruct (fv_step A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b e b' St) as [[(E & _)|(E & _)]|(ve & Sv & _)];
      try (rewrite E; split; exists []; rewrite app_nil_r; reflexivity).
    exact (vstep_ud _ _ _ Sv).
  Qed.

  Theorem jstat_adv b e b' g : BReach b -> BSt b e b' -> jadv (jstat b g) (jstat b' g).
  Proof.
    intros H St. destruct (bstep_ud b e b' St) as ((l1 & E1) & (l2 & E2)). unfold jstat. apply jclass_adv.
    - rewrite E1, length_app. intros Lt. apply Nat.ltb_lt in Lt. apply Nat.ltb_lt. lia.
    - intros s Es. destruct (dpos g (jdisp b)) as [p|] eqn:D; [|discriminate Es]. injection Es as <-.
      rewrite E2, (dpos_app g _ l2 p D). exists (blstat b' p). split; [reflexivity|].
      exact (blife_adv A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b e b' p H St).
  Qed.

  Theorem jstat_run b es b' g : BReach b -> BRun b es b' -> jadv (jstat b g) (jstat b' g).
  Proof.
    intros H Rn. induction Rn as [b|b e b1 es b2 St _ IH]; [apply jadv_refl|].
    exact (jadv_trans _ _ _ (jstat_adv b e b1 g H St) (IH (RNext _ _ _ _ b e b1 H St))).
  Qed.

  (** ** Request-side helpers *)
  Lemma vstep_u v e0 v' : VSt v (VEU W L Rsp e0) v' -> USt (vu v) e0 (vu v').
  Proof.
    intros St. remember (VEU W L Rsp e0) as ev eqn:Ev. destruct St; try discriminate Ev; injection Ev as <-; cbn [v_u].
    - eapply UOpen. exact H.
    - eapply UDispatch; eassumption.
    - exact H.
  Qed.

  Lemma breq_vstep b e0 b' : BSt b (BReq W L Rsp e0) b' -> VSt (fv (bf b)) (VEU W L Rsp e0) (fv (bf b')).
  Proof.
    intros St. destruct (fv_step A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b _ b' St)
      as [[(_ & k & n & E)|(_ & k & E)]|(ve & Sv & Hu & Hr & Hg)]; try discriminate E.
    destruct ve as [e1|k x|k]; [|discriminate (Hg k x eq_refl)|discriminate (Hr k eq_refl)].
    pose proof (Hu e1 eq_refl) as E. injection E as <-. exact Sv.
  Qed.

  Lemma breq_ustep b e0 b' : BSt b (BReq W L Rsp e0) b' -> USt (vu (fv (bf b))) e0 (vu (fv (bf b'))).
  Proof. intros St. exact (vstep_u _ _ _ (breq_vstep b e0 b' St)). Qed.

  Lemma bother_u b e b' : BSt b e b' -> (forall e0, e <> BReq W L Rsp e0) -> vu (fv (bf b')) = vu (fv (bf b)).
  Proof.
    intros St Ne. destruct (fv_step A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b _ b' St)
      as [[(E & _)|(E & _)]|(ve & Sv & Hu & _)]; [rewrite E; reflexivity|rewrite E; reflexivity|].
    destruct Sv; cbn [v_u]; try reflexivity; exfalso; exact (Ne _ (Hu _ eq_refl)).
  Qed.

  Lemma ustep_same u e u' : USt u e u' -> (forall cl r, e <> UESubmit W L cl r) -> (forall k g, e <> UEDispatch W L k g) ->
    usub u' = usub u /\ udisp u' = udisp u.
  Proof. destruct 1; intros Ns Nd; cbn; try (split; reflexivity); [exfalso; exact (Ns _ _ eq_refl)|exfalso; exact (Nd _ _ eq_refl)]. Qed.

  Lemma jstat_ext b b' : jsub b' = jsub b -> jdisp b' = jdisp b -> (forall p, blstat b' p = blstat b p) -> forall g, jstat b' g = jstat b g.
  Proof.
    intros E1 E2 Eb g. unfold jstat. rewrite E1, E2. destruct (dpos g (jdisp b)); cbn [option_map]; [rewrite Eb|]; reflexivity.
  Qed.

  Lemma breq_same b e0 b' : BSt b (BReq W L Rsp e0) b' -> (forall cl r, e0 <> UESubmit W L cl r) -> (forall k g, e0 <> UEDispatch W L k g) ->
    jsub b' = jsub b /\ jdisp b' = jdisp b.
  Proof. intros St Ns Nd. exact (ustep_same _ _ _ (breq_ustep b e0 b' St) Ns Nd). Qed.

  (** ** ES176: normal close *)
  Theorem quiet_close b e b' : BReach b -> BSt b e b' ->
    (exists k, e = BReq W L Rsp (UEClose W L k)) \/ (exists k, e = BReq W L Rsp (UEReclaim W L k)) \/ (exists k, e = BClose W L Rsp k) ->
    forall g, jstat b' g = jstat b g.
  Proof.
    intros H St He. destruct He as [(k & ->)|[(k & ->)|(k & ->)]].
    - destruct (breq_same b _ b' St ltac:(intros; discriminate) ltac:(intros; discriminate)) as (E1 & E2).
      apply jstat_ext; [exact E1|exact E2|]. intros p.
      exact (quiet_req A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b _ b' p St
               ltac:(intros; discriminate) ltac:(intros; discriminate) ltac:(intros; discriminate)).
    - destruct (breq_same b _ b' St ltac:(intros; discriminate) ltac:(intros; discriminate)) as (E1 & E2).
      apply jstat_ext; [exact E1|exact E2|]. intros p.
      exact (quiet_req A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b _ b' p St
               ltac:(intros; discriminate) ltac:(intros; discriminate) ltac:(intros; discriminate)).
    - pose proof (bother_u b _ b' St ltac:(intros; discriminate)) as Eu.
      apply jstat_ext; [unfold jsub; rewrite Eu; reflexivity|unfold jdisp; rewrite Eu; reflexivity|]. intros p.
      exact (quiet_bytes A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b _ b' p St (or_introl (ex_intro _ k eq_refl))).
  Qed.

  Definition ClosedK (u : U) (k : nat) : Prop :=
    match nth_error (uslots u) k with Some (ESRes.SL _ _ _ _ (Some c)) => r_open A W Q' c = false | _ => True end.

  Lemma closedk_step u e u' k : ClosedK u k -> USt u e u' -> e <> UEOpen W L k ->
    ClosedK u' k /\ forall g, e <> UEDispatch W L k g.
  Proof.
    unfold ClosedK. intros Ck St Ne.
    destruct St as [sb ds sl lg cl r|sb ds sl lg k0 g Ek|sb ds sl lg k0 gn c g cl r s' Ek Ho Hb Eg Ng Hc Sw|sb ds sl lg k0 g c Ek Hb
                   |sb ds sl lg k0 g c e s' Ek Be Sb Gb|sb ds sl lg k0 g c q s' Ek Sr Gr|sb ds sl lg k0 g c Ek Ho Hb
                   |sb ds sl lg k0 g c Ek Ho Hh|sb ds sl lg k0 g c Ek Hh]; cbn [u_slots] in *;
      (split; [|intros g1 D; try discriminate D]);
      try (rewrite nth_upd by exact (nth_some_lt _ _ _ Ek); destruct (Nat.eqb_spec k k0) as [->|Nk]; [rewrite Ek in Ck|exact Ck]);
      try exact Ck; try exact I; try reflexivity.
    - exfalso. exact (Ne eq_refl).
    - rewrite Ho in Ck. discriminate Ck.
    - injection D as D _. subst k0. rewrite Ek, Ho in Ck. discriminate Ck.
  Qed.

  Lemma close_closedk u k u' : USt u (UEClose W L k) u' -> ClosedK u' k.
  Proof.
    intros St. remember (UEClose W L k) as ev eqn:Ev. destruct St; try discriminate Ev. injection Ev as <-.
    unfold ClosedK. cbn [u_slots]. rewrite nth_upd by exact (nth_some_lt _ _ _ H). rewrite Nat.eqb_refl. reflexivity.
  Qed.

  Lemma closedk_run b es b' k : BRun b es b' -> ClosedK (vu (fv (bf b))) k -> ~ In (BReq W L Rsp (UEOpen W L k)) es ->
    forall g, ~ In (BReq W L Rsp (UEDispatch W L k g)) es.
  Proof.
    induction 1 as [b|b e b1 es b2 St _ IH]; intros Ck Ni g; [intros []|].
    assert (Ne : e <> BReq W L Rsp (UEOpen W L k)) by (intros E; apply Ni; left; exact E).
    assert (Ck1 : ClosedK (vu (fv (bf b1))) k /\ e <> BReq W L Rsp (UEDispatch W L k g)).
    { destruct e as [e0|k1 x|k1 n|k1|k1].
      - destruct (closedk_step _ _ _ k Ck (breq_ustep b e0 b1 St) ltac:(intros E; apply Ne; rewrite E; reflexivity)) as (C1 & Nd).
        split; [exact C1|intros E; injection E as E; exact (Nd g E)].
      - rewrite (bother_u b _ b1 St ltac:(intros; discriminate)). split; [exact Ck|discriminate].
      - rewrite (bother_u b _ b1 St ltac:(intros; discriminate)). split; [exact Ck|discriminate].
      - rewrite (bother_u b _ b1 St ltac:(intros; discriminate)). split; [exact Ck|discriminate].
      - rewrite (bother_u b _ b1 St ltac:(intros; discriminate)). split; [exact Ck|discriminate]. }
    destruct Ck1 as (Ck1 & Nd). intros [E|I]; [exact (Nd E)|].
    exact (IH Ck1 (fun I' => Ni (or_intror I')) g I).
  Qed.

  Theorem close_bidir b k b' : BReach b -> BSt b (BReq W L Rsp (UEClose W L k)) b' ->
    (forall g, jstat b' g = jstat b g) /\
    forall es b'', BRun b' es b'' -> ~ In (BReq W L Rsp (UEOpen W L k)) es -> forall g, ~ In (BReq W L Rsp (UEDispatch W L k g)) es.
  Proof.
    intros H St. split; [exact (quiet_close b _ b' H St (or_introl (ex_intro _ k eq_refl)))|].
    intros es b'' Rn. exact (closedk_run b' es b'' k Rn (close_closedk _ _ _ (breq_ustep b _ b' St))).
  Qed.

  (** ** ES177: abnormal termination *)
  Definition OnSlot (b : bst) (g k : nat) : Prop :=
    exists p gn j, dpos g (jdisp b) = Some p /\ nth_error (vsent (fv (bf b))) p = Some (k, gn, j, p).

  Lemma wipe_facts b k b' : BSt b (BReq W L Rsp (UEWipe W L k)) b' ->
    vsent (fv (bf b')) = vsent (fv (bf b)) /\ vdl (fv (bf b')) = vdl (fv (bf b)) /\ bstop b' = bstop b /\
    (forall g0, vliveb A W Q' L Rsp (fv (bf b')) k g0 = false) /\
    (forall k0 g0, k0 <> k -> vliveb A W Q' L Rsp (fv (bf b')) k0 g0 = vliveb A W Q' L Rsp (fv (bf b)) k0 g0).
  Proof.
    intros St. pose proof (breq_vstep b _ b' St) as Sv.
    assert (Es : bstop b' = bstop b) by (inversion St; reflexivity).
    remember (VEU W L Rsp (UEWipe W L k)) as ev eqn:Ev. destruct Sv; try discriminate Ev; injection Ev as Ev; try (subst; discriminate).
    subst e. cbn [v_sent v_dl]. split; [reflexivity|split; [reflexivity|split; [exact Es|]]].
    remember (UEWipe W L k) as ue eqn:Eu. destruct H; try discriminate Eu. injection Eu as <-.
    unfold vliveb. cbn [v_u u_slots]. rewrite !nth_upd by exact (nth_some_lt _ _ _ H). split.
    - intros g0. rewrite Nat.eqb_refl. reflexivity.
    - intros k1 g0 Nk. rewrite nth_upd by exact (nth_some_lt _ _ _ H). destruct (Nat.eqb_spec k1 k0) as [E|_]; [exfalso; exact (Nk E)|reflexivity].
  Qed.

  Lemma blstat_local b b' p : vsent (fv (bf b')) = vsent (fv (bf b)) -> vdl (fv (bf b')) = vdl (fv (bf b)) ->
    (forall k gn j, nth_error (vsent (fv (bf b))) p = Some (k, gn, j, p) ->
       vliveb A W Q' L Rsp (fv (bf b')) k gn = vliveb A W Q' L Rsp (fv (bf b)) k gn /\ bstop b' k = bstop b k) ->
    BReach b -> blstat b' p = blstat b p.
  Proof.
    intros Es Ed Hl H. unfold blstat, ESLife.blstat, bornb', bliveb, vdoneb, vstartb, corrb. rewrite Es, Ed.
    destruct (nth_error (vsent (fv (bf b))) p) as [[[[k gn] j] q]|] eqn:E; [|reflexivity].
    pose proof (vinv_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H) as (_ & _ & Ix & _).
    pose proof (Ix p k gn j q E) as ->. destruct (Hl k gn j eq_refl) as (E1 & E2). rewrite E1, E2. reflexivity.
  Qed.

  Lemma blstat_dead b p k gn j : nth_error (vsent (fv (bf b))) p = Some (k, gn, j, p) ->
    (vliveb A W Q' L Rsp (fv (bf b)) k gn = false \/ bstop b k = true) ->
    blstat b p = if vdoneb A W Q' L Rsp (fv (bf b)) p then LDone else LTerm.
  Proof.
    intros E Hd. unfold blstat, ESLife.blstat, bornb', bliveb, lclass. rewrite E. cbn [negb].
    destruct Hd as [-> | ->]; [|rewrite andb_false_r]; cbn; destruct (vdoneb A W Q' L Rsp (fv (bf b)) p); reflexivity.
  Qed.

  Lemma blstat_done b p : nth_error (vsent (fv (bf b))) p <> None -> (blstat b p = LDone <-> vdoneb A W Q' L Rsp (fv (bf b)) p = true).
  Proof.
    intros Nn. assert (Bn : bornb' A W Q' L Rsp B Ctx b p = true)
      by (unfold bornb'; destruct (nth_error (vsent (fv (bf b))) p); [reflexivity|exfalso; exact (Nn eq_refl)]).
    unfold blstat, ESLife.blstat, lclass. rewrite Bn. destruct (vdoneb A W Q' L Rsp (fv (bf b)) p),
      (bliveb A W Q' L Rsp B Ctx b p), (vstartb A W Q' L Rsp (fv (bf b)) p); cbn; split; intros E; try reflexivity; discriminate E.
  Qed.

  Theorem terminal_stays b es b' g : BReach b -> jterminal (jstat b g) -> BRun b es b' -> jstat b' g = jstat b g.
  Proof. intros H T Rn. exact (jadv_terminal _ _ T (jstat_run b es b' g H Rn)). Qed.

  Lemma onslot_dead b g p k gn j : BReach b -> dpos g (jdisp b) = Some p -> nth_error (vsent (fv (bf b))) p = Some (k, gn, j, p) ->
    (vliveb A W Q' L Rsp (fv (bf b)) k gn = false \/ bstop b k = true) ->
    jterminal (jstat b g) /\ (jstat b g = JDone <-> vdoneb A W Q' L Rsp (fv (bf b)) p = true).
  Proof.
    intros H D E Hd. destruct (jstat_resp b g p H D) as (_ & -> & _). rewrite (blstat_dead b p k gn j E Hd).
    destruct (vdoneb A W Q' L Rsp (fv (bf b)) p); cbn; (split; [first [left; reflexivity|right; reflexivity]|split; intros X; first [reflexivity|discriminate X]]).
  Qed.

  Theorem wipe_bidir b k b' : BReach b -> BSt b (BReq W L Rsp (UEWipe W L k)) b' -> forall g,
    (OnSlot b g k -> jterminal (jstat b' g) /\ (jstat b' g = JDone <-> jstat b g = JDone)) /\
    (~ OnSlot b g k -> jstat b' g = jstat b g).
  Proof.
    intros H St g. pose proof (RNext _ _ _ _ b _ b' H St) as H'.
    destruct (breq_same b _ b' St ltac:(intros; discriminate) ltac:(intros; discriminate)) as (E1 & E2).
    destruct (wipe_facts b k b' St) as (Es & Ed & Est & Dk & Ok). split.
    - intros (p & gn & j & D & Ep). assert (D' : dpos g (jdisp b') = Some p) by (rewrite E2; exact D).
      assert (Ep' : nth_error (vsent (fv (bf b'))) p = Some (k, gn, j, p)) by (rewrite Es; exact Ep).
      destruct (onslot_dead b' g p k gn j H' D' Ep' (or_introl (Dk gn))) as (T & Dn). split; [exact T|].
      rewrite Dn. destruct (jstat_resp b g p H D) as (_ & -> & _).
      assert (Vd : vdoneb A W Q' L Rsp (fv (bf b')) p = vdoneb A W Q' L Rsp (fv (bf b)) p)
        by (unfold vdoneb, corrb; rewrite Es, Ed; reflexivity).
      rewrite Vd, <- (blstat_done b p ltac:(rewrite Ep; discriminate)). destruct (blstat b p); cbn; split; intros X; first [reflexivity|discriminate X].
    - intros No. unfold jstat. rewrite E1, E2. destruct (dpos g (jdisp b)) as [p|] eqn:D; cbn [option_map]; [|reflexivity].
      f_equal. f_equal. apply (blstat_local b b' p Es Ed); [|exact H]. intros k0 gn j Ep. split; [|rewrite Est; reflexivity].
      apply Ok. intros ->. apply No. exists p, gn, j. auto.
  Qed.

  Theorem stop_bidir b k b' : BReach b -> BSt b (BRead W L Rsp k) b' -> bstop b' k = true -> forall g, OnSlot b' g k ->
    jterminal (jstat b' g) /\ forall es b'', BRun b' es b'' -> jstat b'' g = jstat b' g.
  Proof.
    intros H St T g (p & gn & j & D & Ep). pose proof (RNext _ _ _ _ b _ b' H St) as H'.
    destruct (onslot_dead b' g p k gn j H' D Ep (or_intror T)) as (Tm & _). split; [exact Tm|].
    intros es b'' Rn. exact (terminal_stays b' es b'' g H' Tm Rn).
  Qed.


  (** ** ES178: opening a slot again *)
  Lemma ustep_sgen u e u' k s : USt u e u' -> nth_error (uslots u) k = Some s ->
    exists s', nth_error (uslots u') k = Some s' /\ s_gen A W Q' s <= s_gen A W Q' s'.
  Proof.
    intros St Es.
    destruct St as [sb ds sl lg cl r|sb ds sl lg k0 g Ek|sb ds sl lg k0 gn c g cl r s' Ek Ho Hb Eg Ng Hc Sw|sb ds sl lg k0 g c Ek Hb
                   |sb ds sl lg k0 g c e s' Ek Be Sb Gb|sb ds sl lg k0 g c q s' Ek Sr Gr|sb ds sl lg k0 g c Ek Ho Hb
                   |sb ds sl lg k0 g c Ek Ho Hh|sb ds sl lg k0 g c Ek Hh]; cbn [u_slots] in *;
      [exists s; split; [exact Es|lia]|..];
      (rewrite nth_upd by exact (nth_some_lt _ _ _ Ek); destruct (Nat.eqb_spec k k0) as [->|_];
       [rewrite Ek in Es; injection Es as <-; eexists; split; [reflexivity|cbn; lia]|exists s; split; [exact Es|lia]]).
  Qed.

  Lemma bstep_sgen b e b' k s : BSt b e b' -> nth_error (uslots (vu (fv (bf b)))) k = Some s ->
    exists s', nth_error (uslots (vu (fv (bf b')))) k = Some s' /\ s_gen A W Q' s <= s_gen A W Q' s'.
  Proof.
    intros St Es. destruct e as [e0|k1 x|k1 n|k1|k1]; try (rewrite (bother_u b _ b' St ltac:(intros; discriminate)); exists s; split; [exact Es|lia]).
    exact (ustep_sgen _ _ _ k s (breq_ustep b e0 b' St) Es).
  Qed.

  Lemma new_dl b e b' d : BReach b -> BSt b e b' -> In d (vdl (fv (bf b'))) ->
    In d (vdl (fv (bf b))) \/ exists g c, nth_error (uslots (vu (fv (bf b)))) (dk d) = Some (SL g (Some c)) /\ dg d = rgen c.
  Proof.
    intros H St I. pose proof (vinv_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H) as Iv.
    destruct (fv_step A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b e b' St)
      as [[(E & _)|(E & _)]|(ve & Sv & _)]; try (rewrite E in I; left; exact I).
    revert I Iv. destruct Sv as [| | | |u f sn dl k0 g c j cl rest x Ek0 Eq0 Ex0]; cbn [v_dl v_u v_r]; intros I Iv; try (left; exact I).
    apply in_app_or in I as [I|[<-|[]]]; [left; exact I|right]. cbn [d_k d_g].
    destruct Iv as (Sl & _). destruct (Sl k0 _ Ek0) as (_ & _ & S3). destruct (S3 c eq_refl) as (_ & Rg & _).
    cbn [v_r] in Rg. exists g, c. split; [exact Ek0|exact Rg].
  Qed.

  Definition GenAbove (b : bst) (k g0 : nat) (dl0 : list (dlv Rsp)) : Prop :=
    (exists s, nth_error (uslots (vu (fv (bf b)))) k = Some s /\ S g0 <= s_gen A W Q' s) /\
    forall d, In d (vdl (fv (bf b))) -> ~ In d dl0 -> dk d = k -> g0 <= dg d.

  Lemma gen_above_run k g0 dl0 b1 es b2 : BReach b1 -> BRun b1 es b2 -> GenAbove b1 k g0 dl0 -> GenAbove b2 k g0 dl0.
  Proof.
    intros H1 Rn. revert H1. induction Rn as [b1|b1 e b2 es b3 St1 _ IH]; intros H1 (I1 & I2); [split; assumption|].
    apply (IH (RNext _ _ _ _ b1 _ b2 H1 St1)). destruct I1 as (s1 & Es1 & Le1). split.
    - destruct (bstep_sgen b1 e b2 k s1 St1 Es1) as (s2 & Es2 & Le). exists s2. split; [exact Es2|lia].
    - intros d I Ni Ek'. destruct (new_dl b1 e b2 d H1 St1 I) as [I0|(g & c & Es & Eg)]; [exact (I2 d I0 Ni Ek')|].
      pose proof (vinv_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b1 H1) as (Sl & _).
      rewrite Ek' in Es. destruct (Sl k _ Es) as (_ & _ & S3). destruct (S3 c eq_refl) as (Sg & _). cbn in Sg.
      rewrite Es1 in Es. injection Es as ->. cbn in Le1. lia.
  Qed.

  Lemma reopen_gen b' k g0 : BReach b' -> (exists s, nth_error (uslots (vu (fv (bf b')))) k = Some s /\ S g0 <= s_gen A W Q' s) ->
    forall es b'', BRun b' es b'' ->
      (exists s, nth_error (uslots (vu (fv (bf b'')))) k = Some s /\ S g0 <= s_gen A W Q' s) /\
      forall d, In d (vdl (fv (bf b''))) -> ~ In d (vdl (fv (bf b'))) -> dk d = k -> g0 <= dg d.
  Proof.
    intros H' Hs es b'' Rn. apply (gen_above_run k g0 (vdl (fv (bf b'))) b' es b'' H' Rn).
    split; [exact Hs|intros d I Ni; exfalso; exact (Ni I)].
  Qed.

  Theorem reopen_bidir b k b' : BReach b -> BSt b (BReq W L Rsp (UEOpen W L k)) b' ->
    exists g0,
      (forall g, OnSlot b' g k -> jterminal (jstat b' g) /\ forall es b'', BRun b' es b'' -> jstat b'' g = jstat b' g) /\
      (forall p gn j, nth_error (vsent (fv (bf b'))) p = Some (k, gn, j, p) -> gn < g0) /\
      (forall es b'' d, BRun b' es b'' -> In d (vdl (fv (bf b''))) -> ~ In d (vdl (fv (bf b'))) -> dk d = k -> g0 <= dg d) /\
      (forall es b'' d p gn j, BRun b' es b'' -> In d (vdl (fv (bf b''))) -> ~ In d (vdl (fv (bf b'))) -> dk d = k ->
         nth_error (vsent (fv (bf b'))) p = Some (k, gn, j, p) -> ~ Corresponds (fv (bf b'')) d p).
  Proof.
    intros H St. pose proof (RNext _ _ _ _ b _ b' H St) as H'.
    destruct (reopen_isolates A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b k b' H St)
      as (Tm & _ & _ & _ & _ & _ & g0 & c0 & Ek & Gc & Lt).
    assert (Hs : exists s, nth_error (uslots (vu (fv (bf b')))) k = Some s /\ S g0 <= s_gen A W Q' s)
      by (eexists; split; [exact Ek|cbn; lia]).
    assert (Old : forall p gn j, nth_error (vsent (fv (bf b'))) p = Some (k, gn, j, p) -> gn < g0)
      by (intros p gn j E; exact (Lt gn j p (nth_error_In _ _ E))).
    exists g0. split; [|split; [exact Old|split]].
    - intros g (p & gn & j & D & Ep). destruct (jstat_resp b' g p H' D) as (_ & Ej & _).
      assert (T : jterminal (jstat b' g)) by (rewrite Ej; destruct (Tm p gn j Ep) as [-> | ->]; [left|right]; reflexivity).
      split; [exact T|]. intros es b'' Rn. exact (terminal_stays b' es b'' g H' T Rn).
    - intros es b'' d Rn. exact (proj2 (reopen_gen b' k g0 H' Hs es b'' Rn) d).
    - intros es b'' d p gn j Rn I Ni Ed Ep C. pose proof (proj2 (reopen_gen b' k g0 H' Hs es b'' Rn) d I Ni Ed) as Le.
      pose proof (brun_reach A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b' es b'' H' Rn) as H''.
      pose proof (vinv_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b'' H'') as Iv.
      pose proof (sent_at A W Q' L Rsp _ _ Iv C) as E1. cbn beta iota in E1.
      destruct (assoc_stable A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b' es b'' Rn) as (_ & _ & (l & El)).
      rewrite El, (nth_app_some _ _ _ _ Ep), Ed in E1. injection E1 as E2 _. pose proof (Old p gn j Ep). lia.
  Qed.


  (** ** Early EOF: no completion before the slot is opened again, and an infinite execution that waits *)
  Lemma read_dl b k b' : BSt b (BRead W L Rsp k) b' -> exists d, vdl (fv (bf b')) = vdl (fv (bf b)) ++ [d] /\ dk d = k.
  Proof.
    intros St. destruct (fv_step A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b _ b' St)
      as [[(_ & k1 & n & E)|(_ & k1 & E)]|(ve & Sv & Hu & Hr & Hg)]; try discriminate E.
    destruct ve as [e0|k1 x|k1]; [discriminate (Hu e0 eq_refl)|discriminate (Hg k1 x eq_refl)|].
    pose proof (Hr k1 eq_refl) as E. injection E as ->.
    destruct (vstep_read A W Q' L wb P mr fwd Rsp fin _ _ _ Sv) as (g & c & j & cl & rest & x & _ & _ & _ & Ev').
    rewrite Ev'. cbn [v_dl]. eexists. split; reflexivity.
  Qed.

  Lemma dl_step b e b' d : BSt b e b' -> In d (vdl (fv (bf b'))) -> In d (vdl (fv (bf b))) \/ e = BRead W L Rsp (dk d).
  Proof.
    intros St I. destruct e as [e0|k x|k n|k|k].
    5: destruct (read_dl b k b' St) as (x & Ex & Ek); rewrite Ex in I; apply in_app_or in I as [I|[<-|[]]]; [left; exact I|right; rewrite Ek; reflexivity].
    all: left; destruct (fv_step A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b _ b' St)
           as [[(E & _)|(E & _)]|(ve & Sv & Hu & Hr & Hg)]; try (rewrite E in I; exact I);
         rewrite (vstep_dl_same A W Q' L wb P mr fwd Rsp fin _ _ _ Sv ltac:(intros k1 E1; subst ve; discriminate (Hr k1 eq_refl))) in I; exact I.
  Qed.

  Lemma dl_from_reads b es b' d : BRun b es b' -> In d (vdl (fv (bf b'))) -> In d (vdl (fv (bf b))) \/ In (BRead W L Rsp (dk d)) es.
  Proof.
    induction 1 as [b|b e b1 es b2 St _ IH]; intros I; [left; exact I|].
    destruct (IH I) as [I1|I1]; [|right; right; exact I1].
    destruct (dl_step b e b1 d St I1) as [I0|E]; [left; exact I0|right; left; rewrite E; reflexivity].
  Qed.

  Lemma ud_run b es b' : BRun b es b' -> exists l, jdisp b' = jdisp b ++ l.
  Proof.
    induction 1 as [b|b e b1 es b2 St _ IH]; [exists []; rewrite app_nil_r; reflexivity|].
    destruct (bstep_ud b e b1 St) as (_ & (l1 & E1)). destruct IH as (l2 & E2). exists (l1 ++ l2). rewrite E2, E1, app_assoc. reflexivity.
  Qed.

  Theorem drained_never_done (Hnil : forall cx eof, rd cx eof [] = None) b k g es b' : BReach b -> Drained A W Q' L Rsp B Ctx b k ->
    OnSlot b g k -> jstat b g <> JDone -> BRun b es b' -> ~ In (BReq W L Rsp (UEOpen W L k)) es ->
    jstat b' g <> JDone /\ ~ In (BRead W L Rsp k) es.
  Proof.
    intros H Dr (p & gn & j & D & Ep) Nd Rn Ni.
    pose proof (proj2 (drained_run A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx Hnil b es b' k Rn Ni Dr)) as Nr.
    split; [|exact Nr]. intros Dn.
    pose proof (brun_reach A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b es b' H Rn) as H'.
    destruct (ud_run b es b' Rn) as (l & El). assert (D' : dpos g (jdisp b') = Some p) by (rewrite El; exact (dpos_app g _ l p D)).
    destruct (jstat_spec b' g p H' D') as (k' & gn' & j' & _ & S1 & _). apply S1 in Dn as (d & I & F & C).
    destruct (assoc_stable A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b es b' Rn) as (_ & _ & (ls & Es)).
    pose proof (vinv_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b' H') as Iv.
    pose proof (sent_at A W Q' L Rsp _ _ Iv C) as E1. cbn beta iota in E1.
    rewrite Es, (nth_app_some _ _ _ _ Ep) in E1. injection E1 as Ek Eg Ej.
    destruct (dl_from_reads b es b' d Rn I) as [I0|I0]; [|rewrite <- Ek in I0; exact (Nr I0)].
    apply Nd. destruct (jstat_spec b g p H D) as (k'' & gn'' & j'' & _ & S0 & _). apply S0.
    exists d. split; [exact I0|split; [exact F|]]. unfold ESResp.Corresponds. rewrite <- Ek, <- Eg, <- Ej. exact (nth_error_In _ _ Ep).
  Qed.

  Definition idle1 (k : nat) (b : bst) : bst :=
    match b with
    | BS _ _ _ _ _ _ _ f o w eo st wc la dl =>
        BS A W Q' L Rsp B Ctx f (fupd o k (skipn 0 (o k))) (fupd w k (w k ++ firstn 0 (o k))) eo st wc la dl
    end.

  Definition idle (k n : nat) (b : bst) : bst := Nat.iter n (idle1 k) b.

  (** An infinite execution (empty flushes) along which no state changes. *)
  Theorem idle_forever b k : forall n, BSt (idle k n b) (BFlush W L Rsp k 0) (idle k (S n) b) /\ forall g, jstat (idle k n b) g = jstat b g.
  Proof.
    intros n. split.
    - unfold idle. change (Nat.iter (S n) (idle1 k) b) with (idle1 k (Nat.iter n (idle1 k) b)). destruct (Nat.iter n (idle1 k) b). cbn [idle1]. apply BSFlush.
    - intros g. unfold idle. induction n as [|n IH]; [reflexivity|]. change (Nat.iter (S n) (idle1 k) b) with (idle1 k (Nat.iter n (idle1 k) b)). rewrite <- IH.
      destruct (Nat.iter n (idle1 k) b). reflexivity.
  Qed.

  Corollary idle_reach b k n : BReach b -> BReach (idle k n b).
  Proof.
    intros H. induction n as [|n IH]; [exact H|]. exact (RNext _ _ _ _ _ _ _ IH (proj1 (idle_forever b k n))).
  Qed.
End Joint.
