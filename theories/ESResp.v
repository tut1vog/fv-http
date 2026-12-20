(** * ES131-ES139 (file ESResp): requests and their responses on shared connections

    ES-V-E.  [ESUnify] (ES-V-D) carries requests from clients to the
    back end over a finite pool of slots; it has no responses.  This file
    adds the response direction on top of it, without changing it.

    ES132 instances.  A request instance is a dispatch position [p]
    ([u_disp]); its client is [ReqOrigin], read from [u_disp] and
    [u_sub].  A response instance is a delivery record [dlv]: the client
    it went to ([d_cl]), the slot, generation and connection-local index
    of the request it was read for ([d_k], [d_g], [d_j]), the response
    and whether it is final.  [Corresponds d p]: the dispatch record
    [v_sent] (written when [p] was sent) names [p] for that (slot,
    generation, index).  The client a response goes to and the request
    it corresponds to come from two separate records; that they agree
    is a theorem ([resp_owner]), not a definition.

    ES133 [rside]: per slot, the generation it serves ([rg]), the queue
    of requests waiting for a final response ([rq]: connection-local
    index and client, written at dispatch), the responses the back end
    wrote ([rin]) and how many were read ([rpos]).  The queue is reset
    when the slot opens a new generation.

    ES134 [VStep]: every [ESUnify.UStep]; [VResp] (the back end writes a
    response on a live connection); [VRead] (the front end reads the
    next response and hands it to the client at the head of the queue;
    a final response, [fin], pops the head, an interim one does not).
    [URelease] (QRelease) is a step of the request side only: it does
    not complete any response.  A finite prefix need not answer anything.

    ES135 [resp_proj]: [v_u] is an [INVEvent.ObsFwdSim] into [ESUnify]
    that hides the response steps; every request-side property
    ([unify_safe], [unify_ids], [unify_client_order], ...) holds on this
    model ([resp_unify_reach], [resp_trace]).
    ES136 [resp_src]: a response's request is the source of the back
    end's commit at the same (slot, generation, index);
    [resp_commit]: that commit read a request related ([R]) to the one
    forwarded for the client the response went to.
    [resp_final_unique]: a request has at most one final response;
    [resp_exchange_shape]: nothing corresponds to a request after its
    final response.
    ES137 [resp_owner]: [DeliveredTo d c -> exists! p, Corresponds d p /\
    ReqOrigin p c].
    ES138 [resp_order]: on one (slot, generation) responses are handed
    out in request order, a final one strictly before the next request's;
    [unify_gen_order]: on one slot, commits of a later generation come
    after those of an earlier one.  Between slots there is no order
    ([ESRespWitness.resp_cross_slot]).
    INV29 [resp_owned], [resp_amo_final]: the deliveries are an
    [INVEvent.AllOwned] / [INVEvent.AtMostOnce] correspondence.

    No HTTP/2, retry, failure recovery or application permission.
    Model only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify INVCore INVEvent.
Import ListNotations.

Fixpoint Incr (l : list (nat * nat)) : Prop :=
  match l with [] => True | (j, _) :: t => Forall (fun y => j < fst y) t /\ Incr t end.

Lemma incr_snoc l j c : Incr l -> Forall (fun y => fst y < j) l -> Incr (l ++ [(j, c)]).
Proof.
  induction l as [|[j0 c0] t IH]; intros I F; [cbn; split; [constructor|exact Logic.I]|].
  destruct I as (F0 & I). inversion F as [|? ? Lt Ft]; subst. cbn in Lt. cbn. split; [|exact (IH I Ft)].
  apply Forall_app. split; [exact F0|constructor; [cbn; exact Lt|constructor]].
Qed.

Lemma nodup_snoc {T} (l : list T) x : NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof.
  induction l as [|a t IH]; intros D N; [constructor; [intros []|constructor]|].
  inversion D as [|? ? Na Dt]; subst. cbn. constructor; [|apply IH; [exact Dt|intros I; apply N; right; exact I]].
  intros I. apply in_app_or in I as [I|[<-|[]]]; [exact (Na I)|apply N; left; reflexivity].
Qed.

Lemma filter_idx {T} (f : T -> bool) l i y : nth_error (filter f l) i = Some y ->
  exists m, nth_error l m = Some y /\ length (filter f (firstn m l)) = i.
Proof.
  revert i. induction l as [|a t IH]; intros i E; [destruct i; discriminate E|].
  cbn in E. destruct (f a) eqn:Fa.
  - destruct i as [|i]; cbn in E.
    + injection E as <-. exists 0. split; reflexivity.
    + destruct (IH i E) as (m & Em & Lm). exists (S m). split; [exact Em|]. cbn. rewrite Fa. cbn. rewrite Lm. reflexivity.
  - destruct (IH i E) as (m & Em & Lm). exists (S m). split; [exact Em|]. cbn. rewrite Fa. exact Lm.
Qed.

Section Resp.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Variable N : nat.
  (** Responses are abstract; [fin] tells a final response from an interim one. *)
  Variable Rsp : Type.
  Variable fin : Rsp -> bool.

  Local Abbreviation Stp := (CompTrace.Step A W Q' wb P mr).
  Local Abbreviation got s := (s_got A W Q' s).
  Local Abbreviation slot := (slot A W Q').
  Local Abbreviation SL := (SL A W Q').
  Local Abbreviation sgen := (s_gen A W Q').
  Local Abbreviation sconn := (s_conn A W Q').
  Local Abbreviation rgen := (r_gen A W Q').
  Local Abbreviation rreqs := (r_reqs A W Q').
  Local Abbreviation ust := (ust A W Q' L).
  Local Abbreviation uev := (uev W L).
  Local Abbreviation US := (US A W Q' L).
  Local Abbreviation usub := (u_sub A W Q' L).
  Local Abbreviation udisp := (u_disp A W Q' L).
  Local Abbreviation uslots := (u_slots A W Q' L).
  Local Abbreviation ulog := (u_log A W Q' L).
  Local Abbreviation USt := (UStep A W Q' L wb P mr fwd).
  Local Abbreviation UInit := (fun u : ust => u = uinit A W Q' L N).
  Local Abbreviation UReach := (Reach ust uev UInit USt).

  (** ** Request-side facts on [ESUnify] *)
  Definition SlotsKeep (sl sl' : list slot) : Prop :=
    length sl' = length sl /\ forall k s', nth_error sl' k = Some s' -> exists s, nth_error sl k = Some s /\ sgen s' = sgen s /\
      forall c', sconn s' = Some c' -> exists c, sconn s = Some c /\ rgen c' = rgen c /\ rreqs c' = rreqs c.

  Lemma keep_refl sl : SlotsKeep sl sl.
  Proof. split; [reflexivity|intros k s' E; exists s'; split; [exact E|split; [reflexivity|intros c' E'; exists c'; auto]]]. Qed.

  Lemma keep_upd sl k g oc oc' : nth_error sl k = Some (SL g oc) ->
    (forall c', oc' = Some c' -> exists c, oc = Some c /\ rgen c' = rgen c /\ rreqs c' = rreqs c) -> SlotsKeep sl (upd sl k (SL g oc')).
  Proof.
    intros Ek H. pose proof (nth_some_lt _ _ _ Ek) as Lk. split; [exact (upd_length _ _ _ Lk)|].
    intros j s' Ej. rewrite nth_upd in Ej by exact Lk. destruct (Nat.eqb_spec j k) as [->|_].
    - injection Ej as <-. exists (SL g oc). split; [exact Ek|split; [reflexivity|exact H]].
    - exists s'. split; [exact Ej|split; [reflexivity|intros c' E'; exists c'; auto]].
  Qed.

  (** A step other than open and dispatch keeps dispatches and slot
      identities; it may add a submission or one commit. *)
  Lemma uother u e u' : USt u e u' -> (forall k, e <> UEOpen W L k) -> (forall k g, e <> UEDispatch W L k g) ->
    udisp u' = udisp u /\ (exists l, usub u' = usub u ++ l) /\ SlotsKeep (uslots u) (uslots u') /\
    (ulog u' = ulog u \/ exists k g c le, nth_error (uslots u) k = Some (SL g (Some c)) /\ l_slot Q' le = k /\
       l_gen Q' le = rgen c /\ l_src Q' le = nth_error (rreqs c) (l_idx Q' le) /\ ulog u' = ulog u ++ [le]).
  Proof.
    intros St No Nd.
    destruct St as [sb ds sl lg cl r|sb ds sl lg k g Ek|sb ds sl lg k gn c g cl r s' Ek Eo Eb Eg Nin Fi Sw
                   |sb ds sl lg k g c Ek Eb|sb ds sl lg k g c e s' Ek Be Se Eg|sb ds sl lg k g c q s' Ek Se Eg
                   |sb ds sl lg k g c Ek Eo Eb|sb ds sl lg k g c Ek Eo Eh|sb ds sl lg k g c Ek Eh]; cbn [u_disp u_sub u_slots u_log].
    - split; [reflexivity|split; [exists [(cl, r)]; reflexivity|split; [exact (keep_refl sl)|left; reflexivity]]].
    - exfalso. exact (No k eq_refl).
    - exfalso. exact (Nd k g eq_refl).
    - split; [reflexivity|split; [exists []; rewrite app_nil_r; reflexivity|split; [|left; reflexivity]]].
      apply (keep_upd _ _ _ _ _ Ek). intros c' [= <-]. exists c. auto.
    - split; [reflexivity|split; [exists []; rewrite app_nil_r; reflexivity|split; [|left; reflexivity]]].
      apply (keep_upd _ _ _ _ _ Ek). intros c' [= <-]. exists c. auto.
    - split; [reflexivity|split; [exists []; rewrite app_nil_r; reflexivity|split]].
      + apply (keep_upd _ _ _ _ _ Ek). intros c' [= <-]. exists c. auto.
      + right. exists k, g, c, (LE Q' k (rgen c) (length (got (r_s A W Q' c))) (nth_error (rreqs c) (length (got (r_s A W Q' c)))) q).
        repeat split; assumption.
    - split; [reflexivity|split; [exists []; rewrite app_nil_r; reflexivity|split; [|left; reflexivity]]].
      apply (keep_upd _ _ _ _ _ Ek). intros c' [= <-]. exists c. auto.
    - split; [reflexivity|split; [exists []; rewrite app_nil_r; reflexivity|split; [|left; reflexivity]]].
      apply (keep_upd _ _ _ _ _ Ek). intros c' [= <-]. exists c. auto.
    - split; [reflexivity|split; [exists []; rewrite app_nil_r; reflexivity|split; [|left; reflexivity]]].
      apply (keep_upd _ _ _ _ _ Ek). intros c' [=].
  Qed.

  Lemma nth_snoc_inv {T} (l : list T) y i x : nth_error (l ++ [y]) i = Some x -> (nth_error l i = Some x /\ i < length l) \/ (i = length l /\ x = y).
  Proof.
    intros E. destruct (Nat.ltb_spec i (length l)) as [Lt|Ge].
    - left. rewrite nth_error_app1 in E by exact Lt. split; [exact E|exact Lt].
    - right. rewrite nth_error_app2 in E by exact Ge. destruct (i - length l) as [|m] eqn:D.
      + cbn in E. injection E as <-. split; [lia|reflexivity].
      + destruct m; discriminate E.
  Qed.

  Lemma uopen_inv u k u' : USt u (UEOpen W L k) u' -> exists g, nth_error (uslots u) k = Some (SL g None) /\
    u' = US (usub u) (udisp u) (upd (uslots u) k (SL (S g) (Some (rfresh A W Q' g)))) (ulog u).
  Proof. intros St. inversion St; subst. cbn. eauto. Qed.

  Lemma udisp_inv u k g u' : USt u (UEDispatch W L k g) u' -> exists gn c cl r s', nth_error (uslots u) k = Some (SL gn (Some c)) /\
    r_open A W Q' c = true /\ r_busy A W Q' c = false /\ nth_error (usub u) g = Some (cl, r) /\ ~ In g (map fst (udisp u)) /\
    (forall g' r', g' < g -> nth_error (usub u) g' = Some (cl, r') -> In g' (map fst (udisp u))) /\
    Stp (r_s A W Q' c) (EWrite W (fwd r)) s' /\
    u' = US (usub u) (udisp u ++ [(g, r)]) (upd (uslots u) k (SL gn (Some (rassign A W Q' c (length (udisp u)) s')))) (ulog u).
  Proof. intros St. inversion St; subst. cbn. exists gn, c, cl, r, s'. repeat split; assumption. Qed.

  (** ** Same slot, later generation: commits in generation order *)
  Definition SlotsGen (sl sl' : list slot) : Prop :=
    length sl' = length sl /\ forall k s', nth_error sl' k = Some s' -> exists s, nth_error sl k = Some s /\ sgen s' = sgen s /\
      forall c', sconn s' = Some c' -> exists c, sconn s = Some c /\ rgen c' = rgen c.

  Lemma keep_gen sl sl' : SlotsKeep sl sl' -> SlotsGen sl sl'.
  Proof.
    intros (Ln & K). split; [exact Ln|]. intros k s' E. destruct (K k s' E) as (s & Es & Eg & Kc). exists s. split; [exact Es|].
    split; [exact Eg|]. intros c' Ec'. destruct (Kc c' Ec') as (c & Ec & G & _). exists c. auto.
  Qed.

  Definition GenInv (u : ust) : Prop :=
    (forall k s, nth_error (uslots u) k = Some s ->
       (forall m le, nth_error (ulog u) m = Some le -> l_slot Q' le = k -> l_gen Q' le < sgen s) /\
       (forall c, sconn s = Some c -> S (rgen c) = sgen s)) /\
    (forall m m' le le', m < m' -> nth_error (ulog u) m = Some le -> nth_error (ulog u) m' = Some le' ->
       l_slot Q' le = l_slot Q' le' -> l_gen Q' le <= l_gen Q' le').

  Lemma geninv_init : GenInv (uinit A W Q' L N).
  Proof.
    split; [|intros m m' le le' _ E; destruct m; discriminate E].
    intros k s Ek. cbn in Ek. apply nth_error_In in Ek. apply repeat_spec in Ek. subst s.
    split; [intros m le E; destruct m; discriminate E|intros c [=]].
  Qed.

  Lemma geninv_keep u u' : GenInv u -> SlotsGen (uslots u) (uslots u') ->
    (ulog u' = ulog u \/ exists k g c le, nth_error (uslots u) k = Some (SL g (Some c)) /\ l_slot Q' le = k /\
       l_gen Q' le = rgen c /\ l_src Q' le = nth_error (rreqs c) (l_idx Q' le) /\ ulog u' = ulog u ++ [le]) -> GenInv u'.
  Proof.
    intros (Sl & Ord) (_ & Ks) Lg. split.
    - intros k s' Ek'. destruct (Ks k s' Ek') as (s & Ek & Eg & Kc). destruct (Sl k s Ek) as (G1 & G2). split.
      + intros m le Em Esl. rewrite Eg. destruct Lg as [El|(k0 & g0 & c0 & le0 & Ek0 & S0 & G0 & _ & El)]; rewrite El in Em.
        * exact (G1 m le Em Esl).
        * apply nth_snoc_inv in Em as [(Em & _)|(_ & ->)]; [exact (G1 m le Em Esl)|].
          assert (Es0 : s = SL g0 (Some c0)) by congruence. subst s.
          pose proof (G2 c0 eq_refl). cbn in *. lia.
      + intros c' Ec'. destruct (Kc c' Ec') as (c & Ec & Eg'). rewrite Eg, Eg'. exact (G2 c Ec).
    - intros m m' le le' Lt Em Em' Es. destruct Lg as [El|(k0 & g0 & c0 & le0 & Ek0 & S0 & G0 & _ & El)]; rewrite El in Em, Em'.
      + exact (Ord m m' le le' Lt Em Em' Es).
      + apply nth_snoc_inv in Em as [(Em & Lm)|(Em & ->)]; apply nth_snoc_inv in Em' as [(Em' & Lm')|(Em' & ->)].
        * exact (Ord m m' le le' Lt Em Em' Es).
        * destruct (Sl k0 _ Ek0) as (G1 & G2). pose proof (G1 m le Em ltac:(congruence)) as Lg0.
          pose proof (G2 c0 eq_refl). cbn in *. lia.
        * lia.
        * lia.
  Qed.

  Lemma geninv_step u e u' : GenInv u -> USt u e u' -> GenInv u'.
  Proof.
    intros G St. destruct e as [cl r|k|k g|k|k ev|k|k|k];
      try (destruct (uother u _ u' St ltac:(intros ? ?; discriminate) ltac:(intros ? ? ?; discriminate)) as (_ & _ & Kp & Lg);
           exact (geninv_keep u u' G (keep_gen _ _ Kp) Lg)).
    - destruct (uopen_inv u k u' St) as (g & Ek & ->). destruct G as (Sl & Ord). split; [|exact Ord].
      cbn [u_slots u_log]. pose proof (nth_some_lt _ _ _ Ek) as Lk. intros j s' Ej. rewrite nth_upd in Ej by exact Lk.
      destruct (Nat.eqb_spec j k) as [->|_]; [|exact (Sl j s' Ej)].
      injection Ej as <-. destruct (Sl k _ Ek) as (G1 & _). split.
      + intros m le Em Es. pose proof (G1 m le Em Es). cbn in *. lia.
      + intros c [= <-]. reflexivity.
    - destruct (udisp_inv u k g u' St) as (gn & c & cl & r & s' & Ek & _ & _ & _ & _ & _ & _ & ->).
      apply (geninv_keep u _ G); [|left; reflexivity]. cbn [u_slots]. pose proof (nth_some_lt _ _ _ Ek) as Lk.
      split; [exact (upd_length _ _ _ Lk)|]. intros j s0 Ej. rewrite nth_upd in Ej by exact Lk. destruct (Nat.eqb_spec j k) as [->|_].
      + injection Ej as <-. exists (SL gn (Some c)). split; [exact Ek|split; [reflexivity|intros c' [= <-]; exists c; auto]].
      + exists s0. split; [exact Ej|split; [reflexivity|intros c' E'; exists c'; auto]].
  Qed.

  (** Commits on one slot come in generation order. *)
  Theorem unify_gen_order u m m' le le' : UReach u -> m < m' -> nth_error (ulog u) m = Some le -> nth_error (ulog u) m' = Some le' ->
    l_slot Q' le = l_slot Q' le' -> l_gen Q' le <= l_gen Q' le'.
  Proof.
    intros H. revert m m' le le'. apply (proj2 (ind_invariant ust uev UInit USt GenInv
      (conj (fun u0 E => eq_ind_r GenInv geninv_init E) (fun u0 e u1 G St => geninv_step u0 e u1 G St)) u H)).
  Qed.

  (** ** ES132-ES134: responses *)
  Record rside := RSd { rg : nat; rq : list (nat * nat); rin : list Rsp; rpos : nat }.
  Record dlv := DL { d_cl : nat; d_k : nat; d_g : nat; d_j : nat; d_rsp : Rsp; d_fin : bool }.
  (** The request side, the response side of each slot, the dispatch
      record (slot, generation, connection-local index, dispatch
      position), and the responses handed to clients in order. *)
  Record vst := VS { v_u : ust; v_r : nat -> rside; v_sent : list (nat * nat * nat * nat); v_dl : list dlv }.

  Definition rset (f : nat -> rside) (k : nat) (x : rside) : nat -> rside := fun j => if Nat.eqb j k then x else f j.
  Definition rempty (g : nat) : rside := RSd g [] [] 0.
  Definition vinit : vst := VS (uinit A W Q' L N) (fun _ => rempty 0) [] [].

  Inductive vev := VEU (e : uev) | VEResp (k : nat) (x : Rsp) | VERead (k : nat).

  Inductive VStep : vst -> vev -> vst -> Prop :=
  | VOpen sb ds sl lg f sn dl k g : nth_error sl k = Some (SL g None) ->
      VStep (VS (US sb ds sl lg) f sn dl) (VEU (UEOpen W L k))
            (VS (US sb ds (upd sl k (SL (S g) (Some (rfresh A W Q' g)))) lg) (rset f k (rempty g)) sn dl)
  | VDispatch sb ds sl lg f sn dl k gn c g cl r s' : nth_error sl k = Some (SL gn (Some c)) ->
      r_open A W Q' c = true -> r_busy A W Q' c = false ->
      nth_error sb g = Some (cl, r) -> ~ In g (map fst ds) ->
      (forall g' r', g' < g -> nth_error sb g' = Some (cl, r') -> In g' (map fst ds)) ->
      Stp (r_s A W Q' c) (EWrite W (fwd r)) s' ->
      VStep (VS (US sb ds sl lg) f sn dl) (VEU (UEDispatch W L k g))
            (VS (US sb (ds ++ [(g, r)]) (upd sl k (SL gn (Some (rassign A W Q' c (length ds) s')))) lg)
                (rset f k (RSd (rg (f k)) (rq (f k) ++ [(length (rreqs c), cl)]) (rin (f k)) (rpos (f k))))
                (sn ++ [(k, rgen c, length (rreqs c), length ds)]) dl)
  | VOther u e u' f sn dl : USt u e u' -> (forall k, e <> UEOpen W L k) -> (forall k g, e <> UEDispatch W L k g) ->
      VStep (VS u f sn dl) (VEU e) (VS u' f sn dl)
  | VResp u f sn dl k g c x : nth_error (uslots u) k = Some (SL g (Some c)) ->
      VStep (VS u f sn dl) (VEResp k x) (VS u (rset f k (RSd (rg (f k)) (rq (f k)) (rin (f k) ++ [x]) (rpos (f k)))) sn dl)
  | VRead u f sn dl k g c j cl rest x : nth_error (uslots u) k = Some (SL g (Some c)) -> rq (f k) = (j, cl) :: rest ->
      nth_error (rin (f k)) (rpos (f k)) = Some x ->
      VStep (VS u f sn dl) (VERead k)
        (VS u (rset f k (RSd (rg (f k)) (if fin x then rest else (j, cl) :: rest) (rin (f k)) (S (rpos (f k))))) sn
            (dl ++ [DL cl k (rg (f k)) j x (fin x)])).

  Local Abbreviation VInit := (fun v : vst => v = vinit).
  Local Abbreviation VReach := (Reach vst vev VInit VStep).

  (** The request a response belongs to, from the dispatch record. *)
  Definition Corresponds (v : vst) (d : dlv) (p : nat) : Prop := In (d_k d, d_g d, d_j d, p) (v_sent v).
  (** The client that submitted a request, from dispatch and submission. *)
  Definition ReqOrigin (v : vst) (p cl : nat) : Prop :=
    exists g r, nth_error (udisp (v_u v)) p = Some (g, r) /\ nth_error (usub (v_u v)) g = Some (cl, r).
  Definition DeliveredTo (v : vst) (d : dlv) (cl : nat) : Prop := In d (v_dl v) /\ d_cl d = cl.
  Definition Completed (v : vst) (p : nat) : Prop := exists d, In d (v_dl v) /\ d_fin d = true /\ Corresponds v d p.
  Definition Unfinished (v : vst) (p : nat) : Prop := p < length (udisp (v_u v)) /\ ~ Completed v p.

  Definition key (t : nat * nat * nat * nat) : nat * nat * nat := match t with (k, g, j, _) => (k, g, j) end.

  (** ** The invariant *)
  Definition SlotOK (v : vst) (k : nat) (s : slot) : Prop :=
    (forall g j p, In (k, g, j, p) (v_sent v) -> g < sgen s) /\
    (forall d, In d (v_dl v) -> d_k d = k -> d_g d < sgen s) /\
    forall c, sconn s = Some c ->
      S (rgen c) = sgen s /\ rg (v_r v k) = rgen c /\
      (forall j p, In (k, rgen c, j, p) (v_sent v) <-> nth_error (rreqs c) j = Some p) /\
      Incr (rq (v_r v k)) /\
      (forall j cl, In (j, cl) (rq (v_r v k)) -> exists p, nth_error (rreqs c) j = Some p /\ ReqOrigin v p cl) /\
      (forall d, In d (v_dl v) -> d_k d = k -> d_g d = rgen c -> d_j d < length (rreqs c) /\
         forall j cl, In (j, cl) (rq (v_r v k)) -> d_j d <= j /\ (d_fin d = true -> d_j d < j)).

  Definition FinOrder (v : vst) : Prop :=
    forall m m' d d', m < m' -> nth_error (v_dl v) m = Some d -> nth_error (v_dl v) m' = Some d' ->
      d_k d = d_k d' -> d_g d = d_g d' -> d_j d <= d_j d' /\ (d_fin d = true -> d_j d < d_j d').

  Definition VInv (v : vst) : Prop :=
    (forall k s, nth_error (uslots (v_u v)) k = Some s -> SlotOK v k s) /\
    length (v_sent v) = length (udisp (v_u v)) /\
    (forall i k g j p, nth_error (v_sent v) i = Some (k, g, j, p) -> p = i) /\
    NoDup (map key (v_sent v)) /\
    (forall d, In d (v_dl v) -> exists p, Corresponds v d p /\ ReqOrigin v p (d_cl d)) /\
    (forall m le p, nth_error (ulog (v_u v)) m = Some le -> l_src Q' le = Some p -> In (l_slot Q' le, l_gen Q' le, l_idx Q' le, p) (v_sent v)) /\
    FinOrder v.

  Lemma origin_mono v v' p cl : (exists l, udisp (v_u v') = udisp (v_u v) ++ l) -> (exists l, usub (v_u v') = usub (v_u v) ++ l) ->
    ReqOrigin v p cl -> ReqOrigin v' p cl.
  Proof.
    intros (l1 & E1) (l2 & E2) (g & r & Ep & Eg). exists g, r. rewrite E1, E2.
    split; [rewrite nth_error_app1; [exact Ep|exact (nth_some_lt _ _ _ Ep)]|rewrite nth_error_app1; [exact Eg|exact (nth_some_lt _ _ _ Eg)]].
  Qed.

  Lemma vinv_init : VInv vinit.
  Proof.
    split; [|split; [reflexivity|split; [intros i k g j p E; destruct i; discriminate E|split; [constructor|split; [intros d []|split]]]]].
    - intros k s Ek. cbn in Ek. apply nth_error_In in Ek. apply repeat_spec in Ek. subst s.
      split; [intros g j p []|split; [intros d []|intros c [=]]].
    - intros m le p E. destruct m; discriminate E.
    - intros m m' d d' _ E. destruct m; discriminate E.
  Qed.

  Lemma rset_same f k x : rset f k x k = x.
  Proof. unfold rset. rewrite Nat.eqb_refl. reflexivity. Qed.

  Lemma rset_other f k x j : j <> k -> rset f k x j = f j.
  Proof. intros Nk. unfold rset. destruct (Nat.eqb_spec j k); [contradiction|reflexivity]. Qed.

  Lemma slotok_keep v v' k s s' :
    (forall g j p, In (k, g, j, p) (v_sent v') <-> In (k, g, j, p) (v_sent v)) ->
    (forall d, In d (v_dl v') -> d_k d = k -> In d (v_dl v)) ->
    rg (v_r v' k) = rg (v_r v k) -> rq (v_r v' k) = rq (v_r v k) ->
    (forall p cl, ReqOrigin v p cl -> ReqOrigin v' p cl) -> sgen s' = sgen s ->
    (forall c', sconn s' = Some c' -> exists c, sconn s = Some c /\ rgen c' = rgen c /\ rreqs c' = rreqs c) ->
    SlotOK v k s -> SlotOK v' k s'.
  Proof.
    intros Es Ed Eg Eq Eo Gs Kc (S1 & S2 & S3). split; [|split].
    - intros g j p I. rewrite Gs. exact (S1 g j p (proj1 (Es g j p) I)).
    - intros d I Ek. rewrite Gs. exact (S2 d (Ed d I Ek) Ek).
    - intros c' Ec'. destruct (Kc c' Ec') as (c & Ec & G & Rq). rewrite G, Rq, Eg, Eq, Gs.
      destruct (S3 c Ec) as (T1 & T2 & T3 & T4 & T5 & T6).
      split; [exact T1|split; [exact T2|split; [|split; [exact T4|split]]]].
      + intros j p. split; intros H; [apply (proj1 (T3 j p)); apply (proj1 (Es _ j p)); exact H|apply (proj2 (Es _ j p)); apply (proj2 (T3 j p)); exact H].
      + intros j cl I. destruct (T5 j cl I) as (p & Ep & O). exists p. split; [exact Ep|exact (Eo p cl O)].
      + intros d I Ek Eg'. exact (T6 d (Ed d I Ek) Ek Eg').
  Qed.

  Lemma keys_in sn t : NoDup (map key sn) -> In t sn -> forall t', In t' sn -> key t' = key t -> t' = t.
  Proof.
    intros D I t' I' E. apply In_nth_error in I as (i & Ei). apply In_nth_error in I' as (i' & Ei').
    assert (i' = i) as ->; [|congruence].
    apply (proj1 (NoDup_nth_error _) D); [rewrite length_map; exact (nth_some_lt _ _ _ Ei')|].
    rewrite !nth_error_map, Ei, Ei'. cbn. rewrite E. reflexivity.
  Qed.

  Theorem vinv_step v e v' : VInv v -> VStep v e v' -> VInv v'.
  Proof.
    intros (Sl & Ln & Ix & Nd & Do & Lo & Fo) St.
    destruct St as [sb ds sl lg f sn dl k g Ek
                   |sb ds sl lg f sn dl k gn c g cl r s' Ek Eo Eb Eg Nin Fi Sw
                   |u e u' f sn dl Su No Ndp
                   |u f sn dl k g c x Ek
                   |u f sn dl k g c j cl rest x Ek Eq Ex].
    - (* open *)
      pose proof (nth_some_lt _ _ _ Ek) as Lk.
      split; [|split; [exact Ln|split; [exact Ix|split; [exact Nd|split; [exact Do|split; [exact Lo|exact Fo]]]]]].
      intros j s' Ej. cbn [v_u u_slots] in Ej. rewrite nth_upd in Ej by exact Lk. destruct (Nat.eqb_spec j k) as [->|Nj].
      + injection Ej as <-. destruct (Sl k _ Ek) as (S1 & S2 & _). cbn [v_sent v_dl s_gen] in S1, S2.
        split; [intros g0 j p I; pose proof (S1 g0 j p I); cbn; lia|split; [intros d I Ek'; pose proof (S2 d I Ek'); cbn; lia|]].
        intros c [= <-]. cbn [v_r v_sent v_dl]. rewrite rset_same. cbn.
        split; [reflexivity|split; [reflexivity|split; [|split; [exact Logic.I|split; [intros j0 cl0 []|]]]]].
        * intros j0 p. split; [intros I; pose proof (S1 g j0 p I); lia|intros E0; destruct j0; discriminate E0].
        * intros d I Ek' Eg'. pose proof (S2 d I Ek'). lia.
      + apply (slotok_keep (VS (US sb ds sl lg) f sn dl) _ j s' s').
        * intros; split; auto.
        * intros d I _. exact I.
        * cbn [v_r]. rewrite rset_other by exact Nj. reflexivity.
        * cbn [v_r]. rewrite rset_other by exact Nj. reflexivity.
        * intros p cl O. exact O.
        * reflexivity.
        * intros c' E'. exists c'. auto.
        * exact (Sl j s' Ej).
    - (* dispatch *)
      pose proof (nth_some_lt _ _ _ Ek) as Lk.
      assert (Om : forall p cl0, ReqOrigin (VS (US sb ds sl lg) f sn dl) p cl0 ->
                     ReqOrigin (VS (US sb (ds ++ [(g, r)]) (upd sl k (SL gn (Some (rassign A W Q' c (length ds) s')))) lg)
                                   (rset f k (RSd (rg (f k)) (rq (f k) ++ [(length (rreqs c), cl)]) (rin (f k)) (rpos (f k))))
                                   (sn ++ [(k, rgen c, length (rreqs c), length ds)]) dl) p cl0).
      { intros p cl0. apply origin_mono; cbn; [exists [(g, r)]; reflexivity|exists []; rewrite app_nil_r; reflexivity]. }
      assert (On : ReqOrigin (VS (US sb (ds ++ [(g, r)]) (upd sl k (SL gn (Some (rassign A W Q' c (length ds) s')))) lg)
                                   (rset f k (RSd (rg (f k)) (rq (f k) ++ [(length (rreqs c), cl)]) (rin (f k)) (rpos (f k))))
                                   (sn ++ [(k, rgen c, length (rreqs c), length ds)]) dl) (length ds) cl).
      { exists g, r. cbn. rewrite nth_error_app2, Nat.sub_diag by lia. split; [reflexivity|exact Eg]. }
      destruct (Sl k _ Ek) as (S1 & S2 & S3). destruct (S3 c eq_refl) as (T1 & T2 & T3 & T4 & T5 & T6).
      cbn [v_sent v_dl v_r v_u s_gen s_conn] in S1, S2, T1, T2, T3, T4, T5, T6.
      cbn [v_sent v_u u_disp] in Ln.
      assert (Fresh : forall p, ~ In (k, rgen c, length (rreqs c), p) sn).
      { intros p I. pose proof (nth_some_lt _ _ _ (proj1 (T3 _ p) I)). lia. }
      split; [|split; [|split; [|split; [|split; [|split]]]]].
      + intros j s0 Ej. cbn [v_u u_slots] in Ej. rewrite nth_upd in Ej by exact Lk. destruct (Nat.eqb_spec j k) as [->|Nj].
        * injection Ej as <-. split; [|split].
          -- intros g0 j p I. cbn in I |- *. apply in_app_or in I as [I|[E|[]]]; [exact (S1 g0 j p I)|injection E as E1 E2 E3; subst; lia].
          -- intros d I Ek'. exact (S2 d I Ek').
          -- intros c2 [= <-]. cbn [v_r v_sent v_dl]. rewrite rset_same. cbn [rg rq r_gen r_reqs rassign s_gen].
             split; [exact T1|split; [exact T2|split; [|split; [|split]]]].
             ++ intros j p. split; intros I.
                ** apply in_app_or in I as [I|[E|[]]].
                   --- rewrite nth_error_app1 by exact (nth_some_lt _ _ _ (proj1 (T3 j p) I)). exact (proj1 (T3 j p) I).
                   --- injection E as <- <-. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
                ** apply nth_snoc_inv in I as [(I & _)|(-> & ->)]; [apply in_or_app; left; exact (proj2 (T3 j p) I)|].
                   apply in_or_app. right. left. reflexivity.
             ++ apply incr_snoc; [exact T4|]. apply Forall_forall. intros [j0 cl0] I. destruct (T5 j0 cl0 I) as (p & Ep & _).
                exact (nth_some_lt _ _ _ Ep).
             ++ intros j0 cl0 I. apply in_app_or in I as [I|[E|[]]].
                ** destruct (T5 j0 cl0 I) as (p & Ep & O). exists p. split; [|exact (Om p cl0 O)].
                   rewrite nth_error_app1; [exact Ep|exact (nth_some_lt _ _ _ Ep)].
                ** injection E as <- <-. exists (length ds). split; [|exact On]. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
             ++ intros d I Ek' Eg'. destruct (T6 d I Ek' Eg') as (Lj & Hq). rewrite length_app. cbn [length].
                split; [lia|]. intros j0 cl0 I0. apply in_app_or in I0 as [I0|[E|[]]]; [exact (Hq j0 cl0 I0)|].
                injection E as <- <-. split; [lia|intros _; exact Lj].
        * apply (slotok_keep (VS (US sb ds sl lg) f sn dl) _ j s0 s0).
          -- intros g0 j0 p. cbn. split; intros I; [|apply in_or_app; left; exact I].
             apply in_app_or in I as [I|[E|[]]]; [exact I|injection E as E1 _ _ _; congruence].
          -- intros d I _. exact I.
          -- cbn [v_r]. rewrite rset_other by exact Nj. reflexivity.
          -- cbn [v_r]. rewrite rset_other by exact Nj. reflexivity.
          -- exact Om.
          -- reflexivity.
          -- intros c' E'. exists c'. auto.
          -- exact (Sl j s0 Ej).
      + cbn. rewrite !length_app, Ln. reflexivity.
      + intros i k0 g0 j0 p E. cbn in E. apply nth_snoc_inv in E as [(E & _)|(-> & E)]; [exact (Ix i k0 g0 j0 p E)|].
        injection E as _ _ _ ->. symmetry. exact Ln.
      + cbn. rewrite map_app. apply nodup_snoc; [exact Nd|]. intros I. apply in_map_iff in I as ([[[k0 g0] j0] p0] & E & I).
        cbn in E. injection E as -> -> ->. exact (Fresh p0 I).
      + intros d I. destruct (Do d I) as (p & Cp & O). exists p. split; [apply in_or_app; left; exact Cp|exact (Om p _ O)].
      + intros m le p Em Ep. apply in_or_app. left. exact (Lo m le p Em Ep).
      + exact Fo.
    - (* other request-side steps *)
      destruct (uother u e u' Su No Ndp) as (Ed & (l & Es) & (Lk & Kp) & Lg).
      assert (Om : forall p cl0, ReqOrigin (VS u f sn dl) p cl0 -> ReqOrigin (VS u' f sn dl) p cl0).
      { intros p cl0. apply origin_mono; cbn [v_u]; [exists []; rewrite Ed, app_nil_r; reflexivity|exists l; exact Es]. }
      split; [|split; [cbn; rewrite Ed; exact Ln|split; [exact Ix|split; [exact Nd|split; [|split; [|exact Fo]]]]]].
      + intros k s' Ek'. destruct (Kp k s' Ek') as (s & Ek & Gs & Kc).
        exact (slotok_keep (VS u f sn dl) (VS u' f sn dl) k s s' (fun _ _ _ => conj (fun I => I) (fun I => I)) (fun d I _ => I) eq_refl eq_refl Om Gs Kc (Sl k s Ek)).
      + intros d I. destruct (Do d I) as (p & Cp & O). exists p. split; [exact Cp|exact (Om p _ O)].
      + intros m le p Em Ep. cbn [v_u v_sent] in *. destruct Lg as [El|(k & g & c & le0 & Ek & S0 & G0 & Src & El)]; rewrite El in Em.
        * exact (Lo m le p Em Ep).
        * apply nth_snoc_inv in Em as [(Em & _)|(_ & ->)]; [exact (Lo m le p Em Ep)|].
          destruct (Sl k _ Ek) as (_ & _ & S3). destruct (S3 c eq_refl) as (_ & _ & T3 & _). cbn [v_sent] in T3.
          rewrite S0, G0. apply (proj2 (T3 _ p)). rewrite <- Src. exact Ep.
    - (* a response is written *)
      split; [|split; [exact Ln|split; [exact Ix|split; [exact Nd|split; [exact Do|split; [exact Lo|exact Fo]]]]]].
      intros j s0 Ej. apply (slotok_keep (VS u f sn dl) _ j s0 s0).
      + intros; split; auto.
      + intros d I _. exact I.
      + cbn [v_r]. destruct (Nat.eqb_spec j k) as [->|Nj]; [rewrite rset_same; reflexivity|rewrite rset_other by exact Nj; reflexivity].
      + cbn [v_r]. destruct (Nat.eqb_spec j k) as [->|Nj]; [rewrite rset_same; reflexivity|rewrite rset_other by exact Nj; reflexivity].
      + intros p cl O. exact O.
      + reflexivity.
      + intros c' E'. exists c'. auto.
      + exact (Sl j s0 Ej).
    - (* a response is read and handed out *)
      destruct (Sl k _ Ek) as (S1 & S2 & S3). destruct (S3 c eq_refl) as (T1 & T2 & T3 & T4 & T5 & T6).
      cbn [v_sent v_dl v_r v_u s_gen s_conn] in S1, S2, T1, T2, T3, T4, T5, T6.
      rewrite Eq in T4, T5, T6. destruct T4 as (Hd & T4).
      destruct (T5 j cl (or_introl eq_refl)) as (p & Ep & Op).
      assert (Sub : forall j0 cl0, In (j0, cl0) (if fin x then rest else (j, cl) :: rest) -> In (j0, cl0) ((j, cl) :: rest)).
      { intros j0 cl0 I. destruct (fin x); [right; exact I|exact I]. }
      split; [|split; [exact Ln|split; [exact Ix|split; [exact Nd|split; [|split; [exact Lo|]]]]]].
      + intros j0 s0 Ej. destruct (Nat.eqb_spec j0 k) as [->|Nj].
        * cbn [v_u] in Ej. rewrite Ek in Ej. injection Ej as <-. split; [exact S1|split].
          -- intros d I Ek'. cbn in I. apply in_app_or in I as [I|[<-|[]]]; [exact (S2 d I Ek')|cbn; lia].
          -- intros c2 [= <-]. cbn [v_r v_sent v_dl]. rewrite rset_same. cbn [rg rq].
             split; [exact T1|split; [exact T2|split; [exact T3|split; [|split]]]].
             ++ destruct (fin x); [exact T4|split; [exact Hd|exact T4]].
             ++ intros j0 cl0 I. destruct (T5 j0 cl0 (Sub j0 cl0 I)) as (p0 & E0 & O0). exists p0. split; [exact E0|exact O0].
             ++ intros d I Ek' Eg'. apply in_app_or in I as [I|[<-|[]]].
                ** destruct (T6 d I Ek' Eg') as (Lj & Hq). split; [exact Lj|]. intros j0 cl0 I0. exact (Hq j0 cl0 (Sub j0 cl0 I0)).
                ** cbn [d_j d_fin]. split; [exact (nth_some_lt _ _ _ Ep)|]. intros j0 cl0 I0.
                   destruct (fin x) eqn:Fx.
                   --- rewrite Forall_forall in Hd. pose proof (Hd (j0, cl0) I0) as Lt. cbn in Lt. split; [lia|intros _; exact Lt].
                   --- split; [|intros F; discriminate F]. destruct I0 as [E|I0]; [injection E as -> _; lia|].
                       rewrite Forall_forall in Hd. pose proof (Hd (j0, cl0) I0) as Lt. cbn in Lt. lia.
        * apply (slotok_keep (VS u f sn dl) _ j0 s0 s0).
          -- intros; split; auto.
          -- intros d I Ek'. cbn in I. apply in_app_or in I as [I|[<-|[]]]; [exact I|cbn in Ek'; congruence].
          -- cbn [v_r]. rewrite rset_other by exact Nj. reflexivity.
          -- cbn [v_r]. rewrite rset_other by exact Nj. reflexivity.
          -- intros p0 cl0 O. exact O.
          -- reflexivity.
          -- intros c' E'. exists c'. auto.
          -- exact (Sl j0 s0 Ej).
      + intros d I. cbn in I. apply in_app_or in I as [I|[<-|[]]]; [exact (Do d I)|].
        exists p. split; [|exact Op]. unfold Corresponds. cbn. rewrite T2. exact (proj2 (T3 j p) Ep).
      + intros m m' d d' Lt Em Em' Ek' Eg'. cbn in Em, Em'.
        apply nth_snoc_inv in Em as [(Em & Lm)|(-> & ->)]; apply nth_snoc_inv in Em' as [(Em' & Lm')|(-> & ->)].
        * exact (Fo m m' d d' Lt Em Em' Ek' Eg').
        * cbn in Ek', Eg'. destruct (T6 d (nth_error_In _ _ Em) Ek' ltac:(congruence)) as (_ & Hq). exact (Hq j cl (or_introl eq_refl)).
        * lia.
        * lia.
  Qed.

  Theorem vinv : Invariant vst vev VInit VStep VInv.
  Proof. apply ind_invariant. split; [intros v ->; exact vinv_init|exact vinv_step]. Qed.

  Lemma corr_fun v d p p' : VInv v -> Corresponds v d p -> Corresponds v d p' -> p = p'.
  Proof.
    intros (_ & _ & _ & Nd & _) C C'. pose proof (keys_in _ _ Nd C _ C' eq_refl) as E. injection E as ->. reflexivity.
  Qed.

  Lemma corr_key v d d' p : VInv v -> Corresponds v d p -> Corresponds v d' p ->
    d_k d = d_k d' /\ d_g d = d_g d' /\ d_j d = d_j d'.
  Proof.
    intros (_ & _ & Ix & _) C C'. apply In_nth_error in C as (i & Ei). apply In_nth_error in C' as (i' & Ei').
    pose proof (Ix _ _ _ _ _ Ei). pose proof (Ix _ _ _ _ _ Ei'). subst i i'. rewrite Ei in Ei'. injection Ei' as -> -> ->. auto.
  Qed.

  (** ** ES137: a response goes to the client whose request it answers *)
  Theorem resp_owner v d cl : VReach v -> DeliveredTo v d cl -> exists! p, Corresponds v d p /\ ReqOrigin v p cl.
  Proof.
    intros H (I & <-). destruct (vinv v H) as (_ & _ & _ & _ & Do & _).
    destruct (Do d I) as (p & C & O). exists p. split; [split; assumption|].
    intros p' (C' & _). exact (corr_fun v d p p' (vinv v H) C C').
  Qed.

  (** ** ES138: order *)
  Theorem resp_order v m m' d d' : VReach v -> m < m' -> nth_error (v_dl v) m = Some d -> nth_error (v_dl v) m' = Some d' ->
    d_k d = d_k d' -> d_g d = d_g d' -> d_j d <= d_j d' /\ (d_fin d = true -> d_j d < d_j d').
  Proof. intros H. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (vinv v H))))))  m m' d d'). Qed.

  (** A request has at most one final response. *)
  Theorem resp_final_unique v m m' d d' p : VReach v -> nth_error (v_dl v) m = Some d -> nth_error (v_dl v) m' = Some d' ->
    d_fin d = true -> d_fin d' = true -> Corresponds v d p -> Corresponds v d' p -> m = m'.
  Proof.
    intros H Em Em' F F' C C'. destruct (corr_key v d d' p (vinv v H) C C') as (Ek & Eg & Ej).
    destruct (Nat.lt_trichotomy m m') as [Lt|[E|Lt]]; [|exact E|].
    - pose proof (proj2 (resp_order v m m' d d' H Lt Em Em' Ek Eg) F). lia.
    - pose proof (proj2 (resp_order v m' m d' d H Lt Em' Em (eq_sym Ek) (eq_sym Eg)) F'). lia.
  Qed.

  (** Interim responses come before the final one, nothing after it. *)
  Theorem resp_exchange_shape v m m' d d' p : VReach v -> m < m' -> nth_error (v_dl v) m = Some d -> nth_error (v_dl v) m' = Some d' ->
    Corresponds v d p -> Corresponds v d' p -> d_fin d = false.
  Proof.
    intros H Lt Em Em' C C'. destruct (corr_key v d d' p (vinv v H) C C') as (Ek & Eg & Ej).
    destruct (d_fin d) eqn:F; [|reflexivity]. pose proof (proj2 (resp_order v m m' d d' H Lt Em Em' Ek Eg) F). lia.
  Qed.

  (** [URelease] (QRelease) frees the connection for the next dispatch;
      it hands out nothing and leaves the response queue as it is. *)
  Theorem resp_release_not_final v k v' : VStep v (VEU (UERelease W L k)) v' ->
    v_dl v' = v_dl v /\ v_r v' = v_r v /\ v_sent v' = v_sent v.
  Proof. intros St. inversion St; subst; auto. Qed.

  Theorem resp_prefix v e v' : VStep v e v' -> (exists l, v_dl v' = v_dl v ++ l) /\ (exists l, v_sent v' = v_sent v ++ l).
  Proof.
    destruct 1; cbn [v_dl v_sent]; split; try (exists []; rewrite app_nil_r; reflexivity); eexists; reflexivity.
  Qed.

  (** INV25 on this model: a completed exchange stays completed. *)
  Theorem resp_completed_stable v e v' p : VStep v e v' -> Completed v p -> Completed v' p.
  Proof.
    intros St (d & I & F & C). destruct (resp_prefix v e v' St) as ((l1 & E1) & (l2 & E2)). exists d.
    split; [rewrite E1; apply in_or_app; left; exact I|split; [exact F|unfold Corresponds; rewrite E2; apply in_or_app; left; exact C]].
  Qed.

  (** ** INV29: the deliveries as an event correspondence *)
  Theorem resp_owned v : VReach v ->
    AllOwned nat dlv (fun p d => Corresponds v d p /\ ReqOrigin v p (d_cl d)) (seq 0 (length (udisp (v_u v)))) (v_dl v).
  Proof.
    intros H. apply Forall_forall. intros d I. destruct (proj1 (proj2 (proj2 (proj2 (proj2 (vinv v H))))) d I) as (p & C & O).
    exists p. split; [apply in_seq; destruct O as (g & r & Ep & _); pose proof (nth_some_lt _ _ _ Ep); lia|].
    split; [split; assumption|]. intros p' _ (C' & _). exact (corr_fun v d p' p (vinv v H) C' C).
  Qed.

  Theorem resp_amo_final v : VReach v -> AtMostOnce nat dlv (fun p d => Corresponds v d p /\ d_fin d = true) (v_dl v).
  Proof. intros H m m' p d d' Em Em' (C & F) (C' & F'). exact (resp_final_unique v m m' d d' p H Em Em' F F' C C'). Qed.

  Theorem resp_partial v : VReach v ->
    PartialMatch nat dlv (fun p d => Corresponds v d p /\ ReqOrigin v p (d_cl d) /\ d_fin d = true)
      (seq 0 (length (udisp (v_u v)))) (filter (fun d => d_fin d) (v_dl v)).
  Proof.
    intros H. split.
    - apply Forall_forall. intros d I. apply filter_In in I as (I & F).
      destruct (proj1 (Forall_forall _ _) (resp_owned v H) d I) as (p & Ip & (C & O) & U).
      exists p. split; [exact Ip|split; [split; [exact C|split; [exact O|exact F]]|]].
      intros p' I' (C' & O' & _). exact (U p' I' (conj C' O')).
    - intros i i' p d d' Ei Ei' (C & _ & F) (C' & _ & F').
      destruct (filter_idx _ _ _ _ Ei) as (m & Em & Lm). destruct (filter_idx _ _ _ _ Ei') as (m' & Em' & Lm').
      pose proof (resp_final_unique v m m' d d' p H Em Em' F F' C C'). subst m'. congruence.
  Qed.

  (** ** ES135: the request side is kept *)
  Definition vobs (e : vev) : option uev := match e with VEU e0 => Some e0 | _ => None end.

  Theorem resp_proj : ObsFwdSim ust uev vst vev uev UInit USt VInit VStep (fun e => Some e) vobs (fun v u => u = v_u v).
  Proof.
    split; [intros v ->; exists (uinit A W Q' L N); split; reflexivity|].
    intros v u e v' _ -> St. destruct St as [sb ds sl lg f sn dl k g Ek
                   |sb ds sl lg f sn dl k gn c g cl r s' Ek Eo Eb Eg Nin Fi Sw
                   |u e u' f sn dl Su No Ndp
                   |u f sn dl k g c x Ek
                   |u f sn dl k g c j cl rest x Ek Eq Ex].
    - eexists [_], _. split; [eapply STStep; [exact (UOpen _ _ _ _ _ _ _ _ _ _ _ _ k g Ek)|apply STRefl]|split; reflexivity].
    - eexists [_], _. split; [eapply STStep; [exact (UDispatch _ _ _ _ _ _ _ _ _ _ _ _ k gn c g cl r s' Ek Eo Eb Eg Nin Fi Sw)|apply STRefl]|].
      split; reflexivity.
    - exists [e], u'. split; [eapply STStep; [exact Su|apply STRefl]|split; reflexivity].
    - exists [], u. split; [apply STRefl|split; reflexivity].
    - exists [], u. split; [apply STRefl|split; reflexivity].
  Qed.

  Theorem resp_unify_reach v : VReach v -> UReach (v_u v).
  Proof.
    intros H. destruct (sim_reach_star _ _ _ _ _ _ _ _ _ (obsfwdsim_star _ _ _ _ _ _ _ _ _ _ _ _ resp_proj) v H) as (u & Hu & ->). exact Hu.
  Qed.

  (** Any property of request-side event traces proved on [ESUnify] holds here. *)
  Theorem resp_trace (Phi : list uev -> Prop) :
    (forall h u, HReach ust uev UInit USt h u -> Phi (proj uev (fun e => Some e) (evs h))) ->
    forall h v, HReach vst vev VInit VStep h v -> Phi (proj uev vobs (evs h)).
  Proof. exact (trace_transfer _ _ _ _ _ _ _ _ _ _ _ _ Phi resp_proj). Qed.

  Section Contract.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    Theorem resp_usafe v : VReach v -> USafe A W Q Q' L view R fwd (v_u v).
    Proof. intros H. exact (unify_safe A W Q Q' L wb view R P mr fwd N Hf Hs _ (resp_unify_reach v H)). Qed.

    (** ** ES136: the response's request is the source of the matching commit *)
    Theorem resp_src v d p m le : VReach v -> Corresponds v d p -> nth_error (ulog (v_u v)) m = Some le ->
      l_slot Q' le = d_k d -> l_gen Q' le = d_g d -> l_idx Q' le = d_j d -> l_src Q' le = Some p.
    Proof.
      intros H C Em E1 E2 E3. pose proof (vinv v H) as Iv. destruct Iv as (_ & _ & _ & Nd & _ & Lo & _).
      pose proof (res_src A W Q Q' L wb view R P mr fwd N Hf Hs _ (unify_qreach A W Q' L wb P mr fwd N _ (resp_unify_reach v H))) as Fs.
      rewrite Forall_forall in Fs. pose proof (Fs le (nth_error_In _ _ Em)) as Ns.
      destruct (l_src Q' le) as [p'|] eqn:Ep; [|contradiction]. pose proof (Lo m le p' Em Ep) as I.
      rewrite E1, E2, E3 in I. pose proof (keys_in _ _ Nd C _ I eq_refl) as E. injection E as ->. reflexivity.
    Qed.

    (** The client a response went to submitted the request whose commit it answers, and the
        request the back end read for that commit agrees with the one forwarded. *)
    Theorem resp_commit v d cl m le : VReach v -> DeliveredTo v d cl -> nth_error (ulog (v_u v)) m = Some le ->
      l_slot Q' le = d_k d -> l_gen Q' le = d_g d -> l_idx Q' le = d_j d ->
      exists p g r, Corresponds v d p /\ l_src Q' le = Some p /\ nth_error (udisp (v_u v)) p = Some (g, r) /\
        nth_error (usub (v_u v)) g = Some (cl, r) /\ R (l_q Q' le) (view (fwd r)).
    Proof.
      intros H Dl Em E1 E2 E3. destruct (resp_owner v d cl H Dl) as (p & (C & (g & r & Ep & Eg)) & _).
      pose proof (resp_src v d p m le H C Em E1 E2 E3) as Es.
      destruct (proj1 (resp_usafe v H) m le Em) as (p0 & g0 & cl0 & r0 & Ep0 & Eg0 & _ & Rq).
      rewrite Es in Ep0. injection Ep0 as <-. rewrite Ep in Eg0. injection Eg0 as <- <-.
      exists p, g, r. auto.
    Qed.
  End Contract.
End Resp.
