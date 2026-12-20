(** * ES191–ES198: stream reset, GOAWAY and connection termination

    ES-VI-B.  The abstract multiplexed model [ESMux] has one reset event
    and one close event.  This file adds the termination semantics of
    RFC 9113 on top of it without a second model: the state [tst] keeps
    an [ESMux] state as its core, and every step changes the core only by
    [ESMux.mstep] steps (one, a run of resets, or none).  So everything
    ES190 proves about the core holds here ([tstep_core], [treach_core],
    [trun_core]).

    ES191–ES192 directional reset.  [TRstLocal]: the client sends
    RST_STREAM; frames the server had already sent may still arrive
    ([TLate]).  [TRstRemote]: the server sends RST_STREAM, with a flag for
    the REFUSED_STREAM error code; after it no frame of that stream may
    arrive.  The reason of each reset is recorded in [why].

    ES193–ES196 GOAWAY.  [TGoaway k L]: the server announces that it
    processed no stream above [L] on the connection in slot [k]; every
    live stream above [L] on the current connection is reset (a run of
    [MReset] on the core), the connection starts draining with bound [L],
    and the announcement is recorded in [gaways] as (slot, generation,
    [L]).  A second GOAWAY must not raise the bound ([goaway_bound]).
    While draining no stream starts ([drain_no_start]); streams at or
    below the bound keep their state ([INVMuxTerm.goaway_owned]) and can still
    complete.  [TDrop k]: the connection ends, with or without GOAWAY
    (the core's [MClose]); its unfinished streams are reset with reason
    [RConn].  [cstate]: normal, draining, closed.

    ES198 in-flight events.  [TLate k sid] is a frame arriving on a
    stream the client reset itself: the connection-level state is
    updated (a per-connection counter [clate] stands for HPACK and
    flow-control bookkeeping), the core is unchanged and nothing is
    delivered ([late_no_delivery]); it is only possible after a local
    reset ([late_local]).

    Arrival, connection-level update and application delivery are three
    things: a label's [tlate] flag is arrival without delivery; its core
    labels carry the deliveries. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore INVJoint ESMux INVMux.
Import ListNotations.

Inductive rsn := RLocal | RRemote (refused : bool) | RGoaway | RConn.

Definition is_refused (r : rsn) : bool := match r with RRemote true => true | _ => false end.

Record cinfo := mkC { cdrain : option nat; clate : nat }.

Record tst (Q : Type) := mkT { core : mst Q; cinf : list cinfo; why : list (key * rsn); gaways : list key }.
Arguments mkT {Q}. Arguments core {Q}. Arguments cinf {Q}. Arguments why {Q}. Arguments gaways {Q}.

Inductive tev (Q R : Type) :=
| TCore (e : mev Q R)
| TRstLocal (k sid : nat)
| TRstRemote (k sid : nat) (refused : bool)
| TGoaway (k last : nat)
| TDrop (k : nat)
| TLate (k sid : nat).
Arguments TCore {Q R}. Arguments TRstLocal {Q R}. Arguments TRstRemote {Q R}.
Arguments TGoaway {Q R}. Arguments TDrop {Q R}. Arguments TLate {Q R}.

Record tlbl (Q R : Type) := mkTL { tlev : tev Q R; tcore : list (lbl Q R); tlate : bool }.
Arguments mkTL {Q R}. Arguments tlev {Q R}. Arguments tcore {Q R}. Arguments tlate {Q R}.

Inductive cst := CNormal | CDraining (last : nat) | CClosed.

Section Term.
Context {Q R : Type}.
Variable lim : nat.

Definition drain_of (s : tst Q) (k : nat) : option nat :=
  match nth_error (cinf s) k with Some ci => cdrain ci | None => None end.

Definition core_ok (e : mev Q R) : bool := match e with MReset _ _ | MClose _ => false | _ => true end.

Definition start_ok (s : tst Q) (e : mev Q R) : bool :=
  match e with MStart _ k => match drain_of s k with None => true | Some _ => false end | _ => true end.

Definition reasons (r : rsn) (ls : list (lbl Q R)) : list (key * rsn) :=
  flat_map (fun l => map (fun xf => (fst xf, r)) (lfx l)) ls.

Definition set_drain (k L : nat) (cs : list cinfo) : list cinfo :=
  match nth_error cs k with Some ci => set_nth k (mkC (Some L) (clate ci)) cs | None => cs end.

Definition bump_late (k : nat) (cs : list cinfo) : list cinfo :=
  match nth_error cs k with Some ci => set_nth k (mkC (cdrain ci) (S (clate ci))) cs | None => cs end.

Definition why_of (s : tst Q) (x : key) : option rsn :=
  match find (fun yr => keyeq (fst yr) x) (why s) with Some (_, r) => Some r | None => None end.

Definition goaway_sids (c : mst Q) (k gn L : nat) : list nat :=
  map (fun t => ksid (skey t)) (filter (fun t => live_on k gn t && Nat.ltb L (ksid (skey t))) (mstr c)).

Definition bound_ok (s : tst Q) (k L : nat) : bool :=
  match drain_of s k with None => true | Some L' => Nat.leb L L' end.

Definition tstep (s : tst Q) (e : tev Q R) : option (tst Q * tlbl Q R) :=
  match e with
  | TCore e0 =>
      if core_ok e0 && start_ok s e0 then
        match mstep lim (core s) e0 with
        | Some (c', l) =>
            Some (mkT c' (match e0 with MOpen k => set_nth k (mkC None 0) (cinf s) | _ => cinf s end)
                    (why s) (gaways s), mkTL e [l] false)
        | None => None
        end
      else None
  | TRstLocal k sid =>
      match mstep lim (core s) (MReset k sid) with
      | Some (c', l) => Some (mkT c' (cinf s) (why s ++ reasons RLocal [l]) (gaways s), mkTL e [l] false)
      | None => None
      end
  | TRstRemote k sid rf =>
      match mstep lim (core s) (MReset k sid) with
      | Some (c', l) => Some (mkT c' (cinf s) (why s ++ reasons (RRemote rf) [l]) (gaways s), mkTL e [l] false)
      | None => None
      end
  | TGoaway k L =>
      match nth_error (mslots (core s)) k with
      | Some sl =>
          if slive sl && bound_ok s k L then
            match run lim (core s) (map (fun sid => MReset k sid) (goaway_sids (core s) k (sgen sl) L)) with
            | Some (c', ls) =>
                Some (mkT c' (set_drain k L (cinf s)) (why s ++ reasons RGoaway ls) (gaways s ++ [(k, sgen sl, L)]),
                      mkTL e ls false)
            | None => None
            end
          else None
      | None => None
      end
  | TDrop k =>
      match mstep lim (core s) (MClose k) with
      | Some (c', l) => Some (mkT c' (cinf s) (why s ++ reasons RConn [l]) (gaways s), mkTL e [l] false)
      | None => None
      end
  | TLate k sid =>
      match nth_error (mslots (core s)) k with
      | Some sl =>
          if slive sl then
            match why_of s (k, sgen sl, sid) with
            | Some RLocal => Some (mkT (core s) (bump_late k (cinf s)) (why s) (gaways s), mkTL e [] true)
            | _ => None
            end
          else None
      | None => None
      end
  end.

Definition TStep (s : tst Q) (e : tev Q R) (s' : tst Q) : Prop := exists l, tstep s e = Some (s', l).

Definition TInit (s : tst Q) : Prop :=
  MInit (core s) /\ length (cinf s) = length (mslots (core s)) /\
  (forall ci, In ci (cinf s) -> cdrain ci = None) /\ why s = [] /\ gaways s = [].

Definition TReach := Reach (tst Q) (tev Q R) TInit TStep.

Fixpoint trun (s : tst Q) (es : list (tev Q R)) : option (tst Q * list (tlbl Q R)) :=
  match es with
  | [] => Some (s, [])
  | e :: es' =>
      match tstep s e with
      | Some (s1, l) => match trun s1 es' with Some (s2, ls) => Some (s2, l :: ls) | None => None end
      | None => None
      end
  end.

Definition cstate (s : tst Q) (k : nat) : cst :=
  match nth_error (mslots (core s)) k with
  | Some sl => if slive sl then match drain_of s k with Some L => CDraining L | None => CNormal end else CClosed
  | None => CClosed
  end.

(** ** The core moves only by [ESMux] steps *)

Definition core_evs (s : tst Q) (e : tev Q R) : list (mev Q R) :=
  match e with
  | TCore e0 => [e0]
  | TRstLocal k sid | TRstRemote k sid _ => [MReset k sid]
  | TGoaway k L =>
      match nth_error (mslots (core s)) k with
      | Some sl => map (fun sid => MReset k sid) (goaway_sids (core s) k (sgen sl) L)
      | None => []
      end
  | TDrop k => [MClose k]
  | TLate _ _ => []
  end.

Lemma run_one (c : mst Q) (e : mev Q R) c' l : mstep lim c e = Some (c', l) -> run lim c [e] = Some (c', [l]).
Proof. intros H. cbn. rewrite H. reflexivity. Qed.

Theorem tstep_core s e s' l : tstep s e = Some (s', l) -> run lim (core s) (core_evs s e) = Some (core s', tcore l).
Proof.
  intros H. destruct e as [e0|k sid|k sid rf|k L|k|k sid]; cbn -[run mstep] in H |- *.
  - destruct (core_ok e0 && start_ok s e0); [|discriminate].
    destruct (mstep lim (core s) e0) as [(c', l0)|] eqn:E; [|discriminate]. injection H as <- <-. exact (run_one _ _ _ _ E).
  - destruct (mstep lim (core s) (@MReset Q R k sid)) as [(c', l0)|] eqn:E; [|discriminate]. injection H as <- <-. exact (run_one _ _ _ _ E).
  - destruct (mstep lim (core s) (@MReset Q R k sid)) as [(c', l0)|] eqn:E; [|discriminate]. injection H as <- <-. exact (run_one _ _ _ _ E).
  - destruct (nth_error (mslots (core s)) k) as [sl|]; [|discriminate].
    destruct (slive sl && bound_ok s k L); [|discriminate].
    destruct (run lim (core s) _) as [(c', ls)|] eqn:E; [|discriminate]. injection H as <- <-. reflexivity.
  - destruct (mstep lim (core s) (@MClose Q R k)) as [(c', l0)|] eqn:E; [|discriminate]. injection H as <- <-. exact (run_one _ _ _ _ E).
  - destruct (nth_error (mslots (core s)) k) as [sl|]; [|discriminate]. destruct (slive sl); [|discriminate].
    destruct (why_of s _) as [[| | |]|]; try discriminate. injection H as <- <-. reflexivity.
Qed.

Theorem trun_core s es s' ls : trun s es = Some (s', ls) ->
  exists ces, run lim (core s) ces = Some (core s', flat_map tcore ls).
Proof.
  revert s ls. induction es as [|e es IH]; cbn; intros s ls H.
  - injection H as <- <-. exists []. reflexivity.
  - destruct (tstep s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (trun s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- <-.
    destruct (IH s1 ls' F) as (ces & Hc). exists (core_evs s e ++ ces).
    rewrite run_app, (tstep_core s e s1 l E), Hc. reflexivity.
Qed.

Theorem treach_core s : TReach s -> @MReach Q R lim (core s).
Proof.
  induction 1 as [s Hi|s e s' _ IH (l & H)].
  - apply RInit. exact (proj1 Hi).
  - exact (run_reach lim _ _ _ _ IH (tstep_core s e s' l H)).
Qed.

Theorem tinv_core s : TReach s -> MInv lim (core s).
Proof. intros H. exact (minv lim _ (treach_core s H)). Qed.

(** ** ES198: in-flight events *)

Theorem late_no_delivery s k sid s' l : tstep s (TLate k sid) = Some (s', l) ->
  core s' = core s /\ tcore l = [] /\ tlate l = true /\ why s' = why s /\ gaways s' = gaways s /\
  (forall k', drain_of s' k' = drain_of s k').
Proof.
  cbn. destruct (nth_error (mslots (core s)) k) as [sl|]; [|discriminate]. destruct (slive sl); [|discriminate].
  destruct (why_of s _) as [[| | |]|]; try discriminate. intros H. injection H as <- <-. cbn.
  do 5 (split; [reflexivity|]). intros k'. unfold drain_of, bump_late. cbn.
  destruct (nth_error (cinf s) k) as [ci|] eqn:E; [|reflexivity].
  destruct (Nat.eq_dec k k') as [<-|Ne].
  - rewrite (set_nth_eq _ _ _ _ E), E. reflexivity.
  - rewrite set_nth_neq by exact Ne. reflexivity.
Qed.

Theorem late_local s k sid s' l : tstep s (TLate k sid) = Some (s', l) ->
  exists sl, nth_error (mslots (core s)) k = Some sl /\ slive sl = true /\ why_of s (k, sgen sl, sid) = Some RLocal.
Proof.
  cbn. destruct (nth_error (mslots (core s)) k) as [sl|]; [|discriminate]. destruct (slive sl) eqn:V; [|discriminate].
  destruct (why_of s _) as [[| | |]|] eqn:W; try discriminate. intros _. exists sl. auto.
Qed.

(** ** ES193–ES196: GOAWAY *)

Lemma run_resets_slots (c : mst Q) k sids c' ls :
  run lim c (map (fun sid => @MReset Q R k sid) sids) = Some (c', ls) ->
  mslots c' = mslots c /\ msubs c' = msubs c.
Proof.
  revert c ls. induction sids as [|sid sids IH]; cbn -[mstep]; intros c ls H.
  - injection H as <- _. auto.
  - destruct (mstep lim c (@MReset Q R k sid)) as [(c1, l1)|] eqn:E; [|discriminate].
    destruct (run lim c1 _) as [(c2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    cbn in E. apply local_shape in E as (? & ? & ? & _ & _ & _ & _ & -> & _).
    destruct (IH _ _ F) as (A & B). cbn in A, B. auto.
Qed.

Theorem goaway_bound s k L s' l : tstep s (TGoaway k L) = Some (s', l) ->
  forall L', drain_of s k = Some L' -> L <= L'.
Proof.
  cbn -[run mstep]. destruct (nth_error (mslots (core s)) k) as [sl|]; [|discriminate].
  destruct (slive sl && bound_ok s k L) eqn:G; [|discriminate]. intros _ L' D. apply andb_true_iff in G as (_ & G). unfold bound_ok in G. rewrite D in G.
  apply Nat.leb_le. exact G.
Qed.

Theorem drain_no_start s g k L : drain_of s k = Some L -> tstep s (TCore (MStart g k)) = None.
Proof. intros D. cbn -[mstep]. unfold start_ok. rewrite D. reflexivity. Qed.

Theorem goaway_drains s k L s' l : tstep s (TGoaway k L) = Some (s', l) ->
  length (cinf s) = length (mslots (core s)) -> drain_of s' k = Some L /\ cstate s' k = CDraining L.
Proof.
  intros H Len. assert (D : drain_of s' k = Some L).
  { cbn -[run mstep] in H. destruct (nth_error (mslots (core s)) k) as [sl|] eqn:Sl; [|discriminate].
    destruct (slive sl && bound_ok s k L); [|discriminate].
    destruct (run lim (core s) _) as [(c', ls)|]; [|discriminate]. injection H as <- _.
    unfold drain_of, set_drain. cbn.
    destruct (nth_error (cinf s) k) as [ci|] eqn:E.
    - rewrite (set_nth_eq _ _ _ _ E). reflexivity.
    - exfalso. apply nth_error_None in E. assert (k < length (mslots (core s))) by (apply nth_error_Some; congruence). lia. }
  split; [exact D|]. unfold cstate. rewrite D.
  cbn -[run mstep] in H. destruct (nth_error (mslots (core s)) k) as [sl|] eqn:Sl; [|discriminate].
  destruct (slive sl && bound_ok s k L) eqn:G; [|discriminate].
  destruct (run lim (core s) _) as [(c', ls)|] eqn:Rr; [|discriminate]. injection H as <- _. cbn.
  assert (Hs : mslots c' = mslots (core s)) by exact (proj1 (run_resets_slots _ _ _ _ _ Rr)).
  rewrite Hs, Sl. apply andb_true_iff in G as (G & _). rewrite G. reflexivity.
Qed.

End Term.
