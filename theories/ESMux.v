(** * ES181–ES185, ES187: an abstract multiplexed connection model

    ES-VI-A.  The first HTTP/2-shaped execution model: several requests
    share one connection, their exchanges interleave and complete in any
    order.  This file is the abstract stream model only; there are no
    frames, no HPACK, no flow control.  [theories/ESMuxRFC.v] relates its
    stream lifecycle to RFC 9113 Section 5.1 ([H2State]); a full HTTP/2
    instance (frame semantics and message reassembly) is ES-VI-D.

    ES181 identities.  The front end keeps the submission list of the
    HTTP/1.1 models: submission [g] is the [g]-th element of [msubs], a
    pair (client, request) -- the same original identity [g] as in
    [ESUnify] and [ESJoint], kept for the cross-protocol mapping of
    ES-VI-E.  A connection lives in a slot [k] and has a generation
    [sgen]; a stream is identified by its key [(k, gen, sid)], so a
    stream identifier reused by a later connection in the same slot is a
    different stream.  Stream identifiers are odd and increasing
    ([2 * snext + 1]), as RFC 9113 Section 5.1.1 asks of a client.

    ES182 lifecycle.  [sst]: open (request still being sent),
    half-closed (request ended, no response yet), partial (an interim
    response arrived), done (final response), reset.  [lstep]: the legal
    transitions; done and reset are terminal.

    ES183 events.  Connection-level: [MOpen], [MClose], and [MStart],
    which allocates a stream identifier and is subject to the
    concurrency limit [lim]; stream-level: [MEnd], [MResp], [MReset].
    [MSubmit] is the client side.  [mstep] is a function: each step
    returns the next state and a label.

    ES184 shared trace.  [run] returns one label list for the whole
    connection pool: each label carries its event, its effect on every
    stream it touches ([lfx]: the stream it creates, the action applied
    to one stream, or the resets a connection close causes) and, for a
    response, the delivery: client, submission, response, final flag.

    ES185 projection.  [proj x ls]: the effects on stream [x], in trace
    order.  [proj_app], [proj_order]: projection distributes over
    concatenation, so two effects on one stream keep their order.

    ES187 independence, with its premises explicit.  [local_commute]:
    two stream-level events on different streams commute -- both orders
    are enabled and reach the same state with the same two labels.  The
    premise "stream-level" is needed: [MStart] reads and writes the
    connection's next stream identifier and its active-stream count,
    [MClose] disables every stream on the connection; the counterexamples
    are in [theories/ESMuxWitness.v].  [start_commute]: [MStart] does
    commute with a stream-level event that does not end a stream, given
    the stream invariant ([INVMux.start_commute]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore.
Import ListNotations.

(** ** Keys and lists *)

Definition key : Type := (nat * nat * nat)%type.

Definition keyeq (a b : key) : bool :=
  match a, b with ((x, y), z), ((x', y'), z') => Nat.eqb x x' && Nat.eqb y y' && Nat.eqb z z' end.

Lemma keyeq_iff a b : keyeq a b = true <-> a = b.
Proof.
  destruct a as ((x, y), z), b as ((x', y'), z'). unfold keyeq.
  rewrite !andb_true_iff, !Nat.eqb_eq. split; [intros ((-> & ->) & ->); reflexivity|].
  intros H. injection H as -> -> ->. auto.
Qed.

Lemma keyeq_refl a : keyeq a a = true.
Proof. apply keyeq_iff. reflexivity. Qed.

Lemma keyeq_false a b : a <> b -> keyeq a b = false.
Proof. intros H. destruct (keyeq a b) eqn:E; [apply keyeq_iff in E; contradiction|reflexivity]. Qed.

Lemma keyeq_sym a b : keyeq a b = keyeq b a.
Proof.
  destruct (keyeq a b) eqn:E, (keyeq b a) eqn:F; auto.
  - apply keyeq_iff in E. subst. rewrite keyeq_refl in F. discriminate.
  - apply keyeq_iff in F. subst. rewrite keyeq_refl in E. discriminate.
Qed.

Fixpoint set_nth {A} (n : nat) (x : A) (l : list A) : list A :=
  match l, n with
  | [], _ => []
  | _ :: r, 0 => x :: r
  | y :: r, S n' => y :: set_nth n' x r
  end.

Lemma set_nth_length {A} n (x : A) l : length (set_nth n x l) = length l.
Proof. revert n. induction l as [|y l IH]; intros [|n]; cbn; auto. Qed.

Lemma set_nth_eq {A} n (x : A) l y : nth_error l n = Some y -> nth_error (set_nth n x l) n = Some x.
Proof. revert n. induction l as [|z l IH]; intros [|n] H; cbn in *; try discriminate; auto. Qed.

Lemma set_nth_neq {A} n m (x : A) l : n <> m -> nth_error (set_nth n x l) m = nth_error l m.
Proof.
  revert n m. induction l as [|z l IH]; intros [|n] [|m] H; cbn; auto; try lia.
Qed.

Lemma find_map_same {A} (p : A -> bool) (f : A -> A) l :
  (forall t, p (f t) = p t) -> (forall t, p t = true -> f t = t) -> find p (map f l) = find p l.
Proof.
  intros Hp Hf. induction l as [|t l IH]; cbn; [reflexivity|].
  rewrite Hp. destruct (p t) eqn:E; [rewrite (Hf t E); reflexivity|exact IH].
Qed.

Lemma find_map_on {A} (p : A -> bool) (f : A -> A) l :
  (forall t, p (f t) = p t) -> find p (map f l) = option_map f (find p l).
Proof.
  intros Hp. induction l as [|t l IH]; cbn; [reflexivity|].
  rewrite Hp. destruct (p t); [reflexivity|exact IH].
Qed.

Lemma find_app_none {A} (p : A -> bool) l t :
  find p l = None -> find p (l ++ [t]) = if p t then Some t else None.
Proof. induction l as [|u l IH]; cbn; intros H; [reflexivity|]. destruct (p u); [discriminate|exact (IH H)]. Qed.

Lemma find_app_some {A} (p : A -> bool) l t u :
  find p l = Some u -> find p (l ++ [t]) = Some u.
Proof. induction l as [|v l IH]; cbn; intros H; [discriminate|]. destruct (p v); [exact H|exact (IH H)]. Qed.

(** ** ES181–ES182: streams and their lifecycle *)

Inductive sst := SOpen | SHalf | SPart | SDone | SRst.

Definition terminal (x : sst) : bool := match x with SDone | SRst => true | _ => false end.

Inductive act := AEnd | AResp (fin : bool) | ARst.

(** The legal transitions of one stream. *)
Definition lstep (a : act) (x : sst) : option sst :=
  match a, x with
  | AEnd, SOpen => Some SHalf
  | AResp false, (SHalf | SPart) => Some SPart
  | AResp true, (SHalf | SPart) => Some SDone
  | ARst, (SOpen | SHalf | SPart) => Some SRst
  | _, _ => None
  end.

Lemma lstep_live a x y : lstep a x = Some y -> terminal x = false.
Proof. destruct a as [|[|]|], x; cbn; congruence. Qed.

Theorem terminal_no_step a x : terminal x = true -> lstep a x = None.
Proof. destruct a as [|[|]|], x; cbn; congruence. Qed.

Record strm := mkStrm { skey : key; ssub : nat; sstate : sst }.

Record slot := mkSlot { sgen : nat; slive : bool; snext : nat }.

Record mst (Q : Type) := mkM { msubs : list (nat * Q); mslots : list slot; mstr : list strm }.
Arguments mkM {Q}. Arguments msubs {Q}. Arguments mslots {Q}. Arguments mstr {Q}.

Definition on_conn (k gn : nat) (t : strm) : bool :=
  match skey t with ((x, y), _) => Nat.eqb x k && Nat.eqb y gn end.

Definition find_str (ss : list strm) (x : key) : option strm := find (fun t => keyeq (skey t) x) ss.

Definition act_on (x : key) (a : act) (t : strm) : strm :=
  if keyeq (skey t) x then
    match lstep a (sstate t) with Some y => mkStrm (skey t) (ssub t) y | None => t end
  else t.

Definition upd_act (ss : list strm) (x : key) (a : act) : list strm := map (act_on x a) ss.

Definition live_on (k gn : nat) (t : strm) : bool := on_conn k gn t && negb (terminal (sstate t)).

Definition nactive (ss : list strm) (k gn : nat) : nat := length (filter (live_on k gn) ss).

Definition started (ss : list strm) (g : nat) : bool := existsb (fun t => Nat.eqb (ssub t) g) ss.

Definition rst_on (k gn : nat) (t : strm) : strm :=
  if live_on k gn t then mkStrm (skey t) (ssub t) SRst else t.

(** ** ES183: events and labels *)

Inductive mev (Q R : Type) :=
| MSubmit (c : nat) (q : Q)
| MOpen (k : nat)
| MStart (g k : nat)
| MEnd (k sid : nat)
| MResp (k sid : nat) (r : R) (fin : bool)
| MReset (k sid : nat)
| MClose (k : nat).
Arguments MSubmit {Q R}. Arguments MOpen {Q R}. Arguments MStart {Q R}. Arguments MEnd {Q R}.
Arguments MResp {Q R}. Arguments MReset {Q R}. Arguments MClose {Q R}.

Inductive eff := ECreate | EAct (a : act).

(** A label: the event, its effect on each stream it touches, and the
    delivery (client, submission, response, final) for a response. *)
Record lbl (Q R : Type) := mkL { lev : mev Q R; lfx : list (key * eff); ldel : option (nat * nat * R * bool) }.
Arguments mkL {Q R}. Arguments lev {Q R}. Arguments lfx {Q R}. Arguments ldel {Q R}.

Definition client_of {Q} (subs : list (nat * Q)) (g : nat) : nat :=
  match nth_error subs g with Some (c, _) => c | None => 0 end.

Section Mux.
Context {Q R : Type}.
Variable lim : nat.

Definition local (s : mst Q) (e : mev Q R) (k sid : nat) (a : act) (del : strm -> option (nat * nat * R * bool))
  : option (mst Q * lbl Q R) :=
  match nth_error (mslots s) k with
  | Some sl =>
      if slive sl then
        let x := (k, sgen sl, sid) in
        match find_str (mstr s) x with
        | Some t =>
            match lstep a (sstate t) with
            | Some _ => Some (mkM (msubs s) (mslots s) (upd_act (mstr s) x a), mkL e [(x, EAct a)] (del t))
            | None => None
            end
        | None => None
        end
      else None
  | None => None
  end.

Definition mstep (s : mst Q) (e : mev Q R) : option (mst Q * lbl Q R) :=
  match e with
  | MSubmit c q => Some (mkM (msubs s ++ [(c, q)]) (mslots s) (mstr s), mkL e [] None)
  | MOpen k =>
      match nth_error (mslots s) k with
      | Some sl =>
          if slive sl then None
          else Some (mkM (msubs s) (set_nth k (mkSlot (S (sgen sl)) true 0) (mslots s)) (mstr s), mkL e [] None)
      | None => None
      end
  | MStart g k =>
      match nth_error (mslots s) k with
      | Some sl =>
          if slive sl && Nat.ltb g (length (msubs s)) && negb (started (mstr s) g)
             && Nat.ltb (nactive (mstr s) k (sgen sl)) lim
          then
            let x := (k, sgen sl, 2 * snext sl + 1) in
            Some (mkM (msubs s) (set_nth k (mkSlot (sgen sl) true (S (snext sl))) (mslots s))
                    (mstr s ++ [mkStrm x g SOpen]),
                  mkL e [(x, ECreate)] None)
          else None
      | None => None
      end
  | MEnd k sid => local s e k sid AEnd (fun _ => None)
  | MResp k sid r fin =>
      local s e k sid (AResp fin) (fun t => Some (client_of (msubs s) (ssub t), ssub t, r, fin))
  | MReset k sid => local s e k sid ARst (fun _ => None)
  | MClose k =>
      match nth_error (mslots s) k with
      | Some sl =>
          if slive sl then
            let xs := map skey (filter (live_on k (sgen sl)) (mstr s)) in
            Some (mkM (msubs s) (set_nth k (mkSlot (sgen sl) false (snext sl)) (mslots s))
                    (map (rst_on k (sgen sl)) (mstr s)),
                  mkL e (map (fun x => (x, EAct ARst)) xs) None)
          else None
      | None => None
      end
  end.

Definition MStep (s : mst Q) (e : mev Q R) (s' : mst Q) : Prop := exists l, mstep s e = Some (s', l).

Definition MInit (s : mst Q) : Prop :=
  msubs s = [] /\ mstr s = [] /\ forall sl, In sl (mslots s) -> slive sl = false.

Definition MReach := Reach (mst Q) (mev Q R) MInit MStep.

(** ** ES184: one trace for the whole connection pool *)

Fixpoint run (s : mst Q) (es : list (mev Q R)) : option (mst Q * list (lbl Q R)) :=
  match es with
  | [] => Some (s, [])
  | e :: es' =>
      match mstep s e with
      | Some (s1, l) => match run s1 es' with Some (s2, ls) => Some (s2, l :: ls) | None => None end
      | None => None
      end
  end.

Theorem run_star s es s' ls : run s es = Some (s', ls) -> Star (mst Q) (mev Q R) MStep s s'.
Proof.
  revert s ls. induction es as [|e es IH]; cbn; intros s ls H.
  - injection H as <- _. apply StarRefl.
  - destruct (mstep s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (run s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    apply (StarStep _ _ _ s e s1); [exists l; exact E|exact (IH s1 ls' F)].
Qed.

Theorem run_reach s es s' ls : MReach s -> run s es = Some (s', ls) -> MReach s'.
Proof. intros H Hr. exact (reach_star _ _ _ _ s s' H (run_star s es s' ls Hr)). Qed.

Theorem run_app s es1 es2 :
  run s (es1 ++ es2) =
  match run s es1 with
  | Some (s1, ls1) => match run s1 es2 with Some (s2, ls2) => Some (s2, ls1 ++ ls2) | None => None end
  | None => None
  end.
Proof.
  revert s. induction es1 as [|e es1 IH]; intros s; cbn.
  - destruct (run s es2) as [(?, ?)|]; reflexivity.
  - destruct (mstep s e) as [(s1, l)|]; [|reflexivity]. rewrite IH.
    destruct (run s1 es1) as [(s2, ls1)|]; [|reflexivity].
    destruct (run s2 es2) as [(?, ?)|]; reflexivity.
Qed.

(** ** ES185: the projection on one stream *)

Fixpoint fx_at (x : key) (fx : list (key * eff)) : option eff :=
  match fx with
  | [] => None
  | (y, e) :: r => if keyeq y x then Some e else fx_at x r
  end.

Definition proj (x : key) (ls : list (lbl Q R)) : list eff :=
  flat_map (fun l => match fx_at x (lfx l) with Some e => [e] | None => [] end) ls.

Theorem proj_app x ls1 ls2 : proj x (ls1 ++ ls2) = proj x ls1 ++ proj x ls2.
Proof. unfold proj. apply flat_map_app. Qed.

Theorem proj_order x a l1 b l2 c e1 e2 :
  fx_at x (lfx l1) = Some e1 -> fx_at x (lfx l2) = Some e2 ->
  exists u v w, proj x (a ++ [l1] ++ b ++ [l2] ++ c) = u ++ [e1] ++ v ++ [e2] ++ w.
Proof.
  intros H1 H2. exists (proj x a), (proj x b), (proj x c).
  rewrite !proj_app. unfold proj at 2 4. cbn. rewrite H1, H2. reflexivity.
Qed.

(** The stream-level events, and the stream each one names. *)
Definition local_of (e : mev Q R) : option (nat * nat) :=
  match e with MEnd k sid | MResp k sid _ _ | MReset k sid => Some (k, sid) | _ => None end.

Definition act_of (e : mev Q R) : option act :=
  match e with MEnd _ _ => Some AEnd | MResp _ _ _ fin => Some (AResp fin) | MReset _ _ => Some ARst | _ => None end.

(** ** ES187: independence of stream-level events on different streams *)

Lemma act_on_key x a t : skey (act_on x a t) = skey t.
Proof. unfold act_on. destruct (keyeq (skey t) x); [destruct (lstep a (sstate t)); reflexivity|reflexivity]. Qed.

Lemma act_on_sub x a t : ssub (act_on x a t) = ssub t.
Proof. unfold act_on. destruct (keyeq (skey t) x); [destruct (lstep a (sstate t)); reflexivity|reflexivity]. Qed.

Lemma find_upd_other ss x y a : x <> y -> find_str (upd_act ss x a) y = find_str ss y.
Proof.
  intros Hne. unfold find_str, upd_act. apply find_map_same; [intros t; rewrite act_on_key; reflexivity|].
  intros t Ht. apply keyeq_iff in Ht. unfold act_on. rewrite Ht, keyeq_false; [reflexivity|].
  intros E. apply Hne. symmetry. exact E.
Qed.

Lemma find_upd_same ss x a : find_str (upd_act ss x a) x = option_map (act_on x a) (find_str ss x).
Proof. unfold find_str, upd_act. apply find_map_on. intros t. rewrite act_on_key. reflexivity. Qed.

Lemma act_on_skip x a t : keyeq (skey t) x = false -> act_on x a t = t.
Proof. intros H. unfold act_on. rewrite H. reflexivity. Qed.

Lemma act_on_comm x y a b t : x <> y -> act_on x a (act_on y b t) = act_on y b (act_on x a t).
Proof.
  intros Hne. destruct (keyeq (skey t) x) eqn:Ex, (keyeq (skey t) y) eqn:Ey.
  - apply keyeq_iff in Ex, Ey. congruence.
  - rewrite (act_on_skip y b t Ey), (act_on_skip y b); [reflexivity|rewrite act_on_key; exact Ey].
  - rewrite (act_on_skip x a t Ex), (act_on_skip x a); [reflexivity|rewrite act_on_key; exact Ex].
  - rewrite (act_on_skip x a t Ex), (act_on_skip y b t Ey), (act_on_skip x a t Ex). reflexivity.
Qed.

Lemma upd_comm ss x y a b : x <> y -> upd_act (upd_act ss y b) x a = upd_act (upd_act ss x a) y b.
Proof.
  intros Hne. unfold upd_act. rewrite !map_map. apply map_ext. intros t. apply act_on_comm. exact Hne.
Qed.

Definition local_del (s : mst Q) (e : mev Q R) : strm -> option (nat * nat * R * bool) :=
  match e with
  | MResp _ _ r fin => fun t => Some (client_of (msubs s) (ssub t), ssub t, r, fin)
  | _ => fun _ => None
  end.

Lemma mstep_local_eq s e k sid a :
  local_of e = Some (k, sid) -> act_of e = Some a -> mstep s e = local s e k sid a (local_del s e).
Proof. destruct e; cbn; intros H1 H2; try discriminate; injection H1 as <- <-; injection H2 as <-; reflexivity. Qed.

Lemma local_shape s e k sid a del s1 l :
  local s e k sid a del = Some (s1, l) ->
  exists sl t y, nth_error (mslots s) k = Some sl /\ slive sl = true /\
    find_str (mstr s) (k, sgen sl, sid) = Some t /\ lstep a (sstate t) = Some y /\
    s1 = mkM (msubs s) (mslots s) (upd_act (mstr s) (k, sgen sl, sid) a) /\
    l = mkL e [((k, sgen sl, sid), EAct a)] (del t).
Proof.
  unfold local. destruct (nth_error (mslots s) k) as [sl|] eqn:Esl; [|discriminate].
  destruct (slive sl) eqn:Elv; [|discriminate].
  destruct (find_str (mstr s) (k, sgen sl, sid)) as [t|] eqn:Et; [|discriminate].
  destruct (lstep a (sstate t)) as [y|] eqn:Ey; [|discriminate].
  intros H. injection H as <- <-. exists sl, t, y. auto 7.
Qed.

Theorem local_commute s e1 e2 k1 sid1 k2 sid2 s1 l1 s2 l2 :
  local_of e1 = Some (k1, sid1) -> local_of e2 = Some (k2, sid2) -> (k1, sid1) <> (k2, sid2) ->
  mstep s e1 = Some (s1, l1) -> mstep s1 e2 = Some (s2, l2) ->
  exists s1', mstep s e2 = Some (s1', l2) /\ mstep s1' e1 = Some (s2, l1).
Proof.
  intros L1 L2 Hne M1 M2.
  destruct (act_of e1) as [a1|] eqn:A1; [|destruct e1; discriminate].
  destruct (act_of e2) as [a2|] eqn:A2; [|destruct e2; discriminate].
  rewrite (mstep_local_eq _ _ _ _ _ L1 A1) in M1. rewrite (mstep_local_eq _ _ _ _ _ L2 A2) in M2.
  apply local_shape in M1 as (sl1 & t1 & y1 & S1 & V1 & F1 & Y1 & -> & ->).
  apply local_shape in M2 as (sl2 & t2 & y2 & S2 & V2 & F2 & Y2 & -> & ->). cbn [msubs mslots mstr] in *.
  assert (Kne : (k1, sgen sl1, sid1) <> (k2, sgen sl2, sid2)).
  { intros E. injection E as -> E2 ->. apply Hne. reflexivity. }
  rewrite find_upd_other in F2 by exact Kne.
  exists (mkM (msubs s) (mslots s) (upd_act (mstr s) (k2, sgen sl2, sid2) a2)). split.
  - rewrite (mstep_local_eq _ _ _ _ _ L2 A2). unfold local. rewrite S2, V2, F2, Y2.
    destruct e2; try discriminate; reflexivity.
  - rewrite (mstep_local_eq _ _ _ _ _ L1 A1). unfold local. cbn [msubs mslots mstr]. rewrite S1, V1, find_upd_other by congruence.
    rewrite F1, Y1. rewrite upd_comm by congruence.
    destruct e1; try discriminate; reflexivity.
Qed.

End Mux.
