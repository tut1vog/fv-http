(** * PS-IV-C (PS121–PS130): multiplexing, message identity and request
      integrity across HTTP/1.1, HTTP/2 and HTTP/3

    Protocol Security branch, phase PS-IV-C ([docs/ps-v13.md]).  The
    common identity carrier is DA's multiplexed history
    ([DAMuxEvent.mhist]): issued tokens, the producer of each unit, and
    each receive as a claimed token with the units it consumed.  HTTP/1.1
    positional histories enter through [DAMux.emb]; the HTTP/2 and HTTP/3
    executions through [DAMuxH23.h2hist], [DAMuxH23.h3hist].  Nothing in
    SD, DA, ES or INV is redefined.

    - PS123 [AtLeastOnce], [CompleteRecv], [ExactlyOnce]: delivery-side
      properties that [MSafe] does not contain.  [MSafe] itself is
      [Issued] + [Honest] (attribution) + [TokLinear] (no identity
      committed twice) by [DAMuxEvent.msafe_three].
      [msafe_exact_footprint]; [msafe_not_delivery],
      [msafe_not_complete], [once_complete_not_msafe]: none of these
      replaces another.
    - PS124 [h1_ident_k3], [h1_ident]: HTTP/1.1 configurations.
    - PS125 [h2_ident], [h2_claim_is_sid], [h2_reach_ident]: HTTP/2.
    - PS126 [h3_ident_obs], [h3_reach_ident]: HTTP/3.
    - PS127 [h2_reach_ident], [h3_reach_ident]: on reachable states of
      the modelled nginx chains, the claimed stream is recoverable from
      any consumed unit, and committed stream ids are distinct.
    - PS129 [h1_ident_nonempty], [h2_ident_nonempty],
      [h3_ident_nonempty]: non-empty positive instances.

    No axioms, no funext. *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import DAMuxEvent SDGeneric SDTrans H2Chain H3Chain SDGenericH2 SDGenericH3 SDObsInst DAMuxH23.
From FvHttp Require InstH1 Spec H3Msg Qpack QpackH3 ReqFwdSp Hpack DAEvent DAMux DAH1 DAH2Obs DAH3Obs SDSyntax SDSpec SDGenericH1 H2Run H3Run.
Import ListNotations.

(** ** PS123: identity properties *)

Section Props.
Context {T : Type}.

(** Every issued identity is claimed by some receive (commit). *)
Definition AtLeastOnce (E : mhist T) : Prop :=
  forall s, In s (msends E) -> exists j c, Claims E j s c.

(** A receive consumes every unit produced under the identity it
    claims. *)
Definition CompleteRecv (E : mhist T) : Prop :=
  forall j s c t, Claims E j s c -> MSent E s t -> c t.

(** Exactly-once identity commitment (PS-F32): on the given history,
    every issued identity is claimed by exactly one receive.  It does not
    contain [Honest], [CompleteRecv], [Issued], final-response delivery
    or liveness, and it is not ES-FINAL's lifecycle delivery guarantee. *)
Definition ExactlyOnce (E : mhist T) : Prop := TokLinear E /\ AtLeastOnce E.

Theorem msafe_exact_footprint E : MSafe E -> CompleteRecv E ->
  forall j s c t, Claims E j s c -> (c t <-> MSent E s t).
Proof.
  intros M Cp j s c t C. split; [exact (proj1 (proj2 (M j s c C)) t)|exact (Cp j s c t C)].
Qed.

Theorem msafe_exactly_once E : MSafe E -> AtLeastOnce E -> ExactlyOnce E.
Proof. intros M A. split; [exact (proj2 (proj2 (proj1 (msafe_three T E) M)))|exact A]. Qed.
End Props.

(** An issued stream that is never committed: identity safety holds,
    delivery does not. *)
Theorem msafe_not_delivery :
  exists E : mhist nat, MSafe E /\ ~ AtLeastOnce E.
Proof.
  exists (MHist [0] (fun _ => None) []). split.
  - intros j s c C. destruct j; discriminate.
  - intros A. destruct (A 0 (or_introl eq_refl)) as (j & c & C). destruct j; discriminate.
Qed.

(** A commit that consumed only part of its stream's units. *)
Theorem msafe_not_complete :
  exists E : mhist nat, MSafe E /\ MNonEmpty E /\ ~ CompleteRecv E.
Proof.
  exists (MHist [0] prod00 [(0, fun t => t = 0)]). split; [|split].
  - intros j s c C. destruct j as [|j]; [|destruct j; discriminate]. injection C as <- <-.
    split; [left; reflexivity|]. split; [intros t ->; reflexivity|].
    intros k c' C'. destruct k as [|k]; [reflexivity|destruct k; discriminate].
  - intros j s c C. destruct j as [|j]; [|destruct j; discriminate]. injection C as <- <-. exists 0. reflexivity.
  - intros Cp. assert (H : 1 = 0) by exact (Cp 0 0 (fun t => t = 0) 1 eq_refl eq_refl). discriminate.
Qed.

(** Exactly once and complete, but one consumed unit belongs to no
    stream it claimed: attribution is a separate property. *)
Theorem once_complete_not_msafe :
  exists E : mhist nat, ExactlyOnce E /\ CompleteRecv E /\ Issued E /\ ~ MSafe E.
Proof.
  exists (MHist [0] (fun t => match t with 0 => Some 0 | _ => None end) [(0, fun t => t = 0 \/ t = 1)]).
  split; [split|split; [|split]].
  - intros j k s c c' Cj Ck. destruct j as [|j]; [|destruct j; discriminate]. destruct k as [|k]; [reflexivity|destruct k; discriminate].
  - intros s [<-|[]]. exists 0, (fun t => t = 0 \/ t = 1). reflexivity.
  - intros j s c t C Ms. destruct j as [|j]; [|destruct j; discriminate]. injection C as <- <-.
    destruct t as [|t]; [left; reflexivity|discriminate].
  - intros j s c C. destruct j as [|j]; [|destruct j; discriminate]. injection C as <- <-. left. reflexivity.
  - intros M. destruct (M 0 0 (fun t => t = 0 \/ t = 1) eq_refl) as (_ & H & _).
    specialize (H 1 (or_intror eq_refl)). discriminate.
Qed.

(** ** PS124: HTTP/1.1 *)

Theorem h1_ident_k3 cs hs ce me gs :
  SDSyntax.UWF cs hs -> SDSyntax.DWF ce me gs ->
  (MSafe (DAMux.emb (DAH1.ev cs ce me)) <-> SDGenericH1.K3Formula cs ce me).
Proof.
  intros U D. destruct (DAH1.ev_domain cs hs ce me gs U D) as (Dt & Dr).
  rewrite <- (DAMux.evsafe_msafe _ Dt Dr). exact (DAH1.evsafe_k3formula cs hs ce me gs U D).
Qed.

Theorem h1_ident cs hs ce me gs :
  SDSyntax.UWF cs hs -> SDSyntax.DWF ce me gs -> SDSyntax.InRange cs me ->
  (MSafe (DAMux.emb (DAH1.ev cs ce me)) <-> SDSpec.SmugglingFree cs ce me).
Proof.
  intros U D R. destruct (DAH1.ev_domain cs hs ce me gs U D) as (Dt & Dr).
  rewrite <- (DAMux.evsafe_msafe _ Dt Dr). exact (DAH1.evsafe_k3 cs hs ce me gs U D R).
Qed.

(** ** PS125: HTTP/2 *)

(** With a routed reader, attribution holds outright, and the remaining
    identity condition is that no stream is committed twice. *)
Theorem h2_ident St (init : St) step view fr cms :
  Routed step view -> (forall s, view init s = H2Chain.sin0) -> Committed init step view fr cms ->
  Honest (h2hist St init step view fr cms) /\ (MSafe (h2hist St init step view fr cms) <-> NoDup (map fst cms)).
Proof.
  intros R V C. split; [exact (DAH2Obs.obs_honest init step view fr cms R)|].
  exact (h2_msafe_nodup St init step view fr cms R V C).
Qed.

(** The claimed stream is the stream id of every frame a commit
    consumed. *)
Theorem h2_claim_is_sid St (init : St) step view fr cms j s c k :
  Routed step view -> Claims (h2hist St init step view fr cms) j s c -> c k -> h2prod fr k = Some s.
Proof. intros R C Ck. exact (DAH2Obs.obs_honest init step view fr cms R j s c k C Ck). Qed.

(** ** PS126: HTTP/3 *)

(** Under structural integrity, distinct committed stream ids are
    exactly: attribution-based safety ([h3ahist]) together with an
    honest commit observation. *)
Theorem h3_ident_obs evs cms cks :
  StructIntegrity (h3_w evs) (h3_r cms) -> map fst cms = map fst cks ->
  (NoDup (map fst cms) <-> MSafe (DAH3Obs.h3ahist evs cks) /\ Honest (h3hist evs cms)).
Proof.
  intros S M. rewrite <- (h3_msafe_nodup evs cms S). exact (DAH3Obs.h3_obs_exact evs cms cks M).
Qed.

(** ** PS127: reachable executions of the modelled chains *)

Theorem h2_reach_ident p r limit early hostv buffering part hp ch wb mr2 S :
  HReach p r limit early hostv buffering part hp ch wb mr2 S ->
  NoDup (h_cm S) /\
  exists cms, map fst cms = h_cm S /\ MSafe (h2hist _ (in0 hp) (ngx_step hp) snd (h_fr S) cms) /\
    forall j s c k s', Claims (h2hist _ (in0 hp) (ngx_step hp) snd (h_fr S) cms) j s c -> c k ->
      MSent (h2hist _ (in0 hp) (ngx_step hp) snd (h_fr S) cms) s' k -> s' = s.
Proof.
  intros H. split; [exact (h2_front_commits_nodup _ _ _ _ _ _ _ _ _ _ _ S H)|].
  destruct (h2_chain_msafe _ _ _ _ _ _ _ _ _ _ _ S H) as (cms & E & M).
  exists cms. split; [exact E|]. split; [exact M|].
  intros j s c k s' C Ck Ms. exact (claim_from_unit _ _ j s c k s' M C Ck Ms).
Qed.

Theorem h3_reach_ident lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt :
  J3T lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt ->
  MSafe (h3hist evs (combine (t_cm (j_h3 S)) lt)) /\
  forall j s c k s', Claims (h3hist evs (combine (t_cm (j_h3 S)) lt)) j s c -> c k ->
    MSent (h3hist evs (combine (t_cm (j_h3 S)) lt)) s' k -> s' = s.
Proof.
  intros K. pose proof (h3_chain_msafe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as M.
  split; [exact M|]. intros j s c k s' C Ck Ms. exact (claim_from_unit _ _ j s c k s' M C Ck Ms).
Qed.

(** ** PS129: non-empty positive instances *)

Theorem h1_ident_nonempty :
  SDSyntax.UWF [2] [1] /\ SDSyntax.DWF [2] [2] [1] /\ MSafe (DAMux.emb (DAH1.ev [2] [2] [2])) /\
  DAEvent.recvs (DAH1.ev [2] [2] [2]) <> [].
Proof.
  assert (U : SDSyntax.UWF [2] [1]).
  { unfold SDSyntax.UWF. split; [|split; [reflexivity|]].
    - intros j Lj. destruct j as [|j]; [cbn; lia|cbn in Lj; lia].
    - intros i Li. destruct i as [|i]; [cbn; lia|cbn in Li; lia]. }
  assert (D : SDSyntax.DWF [2] [2] [1]).
  { unfold SDSyntax.DWF. split; [reflexivity|]. split; [reflexivity|].
    intros j Lj. destruct j as [|j]; [cbn; lia|cbn in Lj; lia]. }
  split; [exact U|]. split; [exact D|]. split.
  - apply (proj2 (h1_ident_k3 [2] [1] [2] [2] [1] U D)). intros j Lj. destruct j as [|j]; [|cbn in Lj; lia].
    exists 0. cbn. lia.
  - vm_compute. discriminate.
Qed.

Theorem h2_ident_nonempty :
  exists S cms, H2Run.HRex S /\ map fst cms = [3; 1] /\
    MSafe (h2hist _ (in0 Hpack.p_std) (ngx_step Hpack.p_std) snd (h_fr S) cms).
Proof.
  destruct H2Run.chain_h2_witness_corresp as (S & H & Ecm & _).
  destruct (h2_reach_ident _ _ _ _ _ _ _ _ _ _ _ S H) as (_ & cms & E & M & _).
  exists S, cms. split; [exact H|]. split; [rewrite E; exact Ecm|exact M].
Qed.

Theorem h3_ident_nonempty :
  exists S evs ks rt lt,
    J3T 100 false H3Run.reject3 H3Msg.p_h3 Qpack.q_impatient H3Run.sget3 1 H3Run.hostv3 true H3Run.part3
      ReqFwdSp.qw_bytes_sp (InstH1.spec_full_mr Spec.strict) QpackH3.ex_t0 S evs ks rt lt /\
    t_cm (j_h3 S) = [4; 0] /\ MSafe (h3hist evs (combine (t_cm (j_h3 S)) lt)).
Proof.
  destruct h3_reach_witness as (S & evs & ks & rt & lt & K & Ecm & _).
  exists S, evs, ks, rt, lt. split; [exact K|]. split; [exact Ecm|]. exact (proj1 (h3_reach_ident _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K)).
Qed.
