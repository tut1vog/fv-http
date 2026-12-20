(** * ES165-ES168 (file ESLife): the lifecycle of a request at the byte level

    ES-V-H.  On top of [ESBytes] and [ESTerm]; the lifecycle states are
    the generic ones of [INVOblig] (INV-VI).

    ES165 a dispatched request (its dispatch position [p], with the record
    [(k, g, j, p)]: slot, generation, index on the connection) is
    - [LUnborn]: not dispatched;
    - [LDone] (completed): a final response for it has been handed to its
      client ([ESResp.Completed]);
    - [LTerm] (terminated): not completed, and no longer live: the
      connection of generation [g] is gone from slot [k] (wiped, or the
      slot opened again), or the front end stopped reading the slot;
    - [LPart]: live, an interim response handed over, no final one;
    - [LWait]: live, nothing handed over.
    [blstat] computes it ([INVOblig.lclass]); [blstat_spec]: in terms of
    [ESResp.Completed], the dispatch record and the stop flag;
    [blife_adv]: every step moves it forward in [INVOblig.ladv] order --
    so a completed request stays completed, a terminated one stays
    terminated and is never completed ([bterm_forever]), and nothing
    returns to waiting.
    ES166 [quiet_close], [quiet_bytes]: a request-side close or reclaim,
    the back end's close, a flush and a write change no request's state;
    [term_causes]: a live request is terminated only by a read that stops
    the slot or by wiping the slot; [assoc_stable]: deliveries already
    made, their parsed responses and their dispatch records never change.
    ES167 [reopen_isolates]: opening a slot again leaves every request of
    the earlier connections completed or terminated, starts the new
    connection with no bytes and no stop, and its generation is above
    every earlier record of the slot.
    ES168 [done_e2e]: a completed request has its final response, parsed
    from the bytes, generated for it and handed to its client (ES159 on
    the lifecycle); [final_unique]: at most one final response per
    request; [stop_residual]: after a stop the bytes left on the wire are
    still exactly those of generated, unread responses (the tiling of
    ES158 holds), and they are never read before the slot is opened
    again.  Model only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify ESResp
  INVCore INVEvent INVChain INVInterval INVOblig ESGen ESBytes ESTerm.
Import ListNotations.

Definition tup4_eqb (a b : nat * nat * nat * nat) : bool :=
  match a, b with (a1, a2, a3, a4), (b1, b2, b3, b4) => Nat.eqb a1 b1 && Nat.eqb a2 b2 && Nat.eqb a3 b3 && Nat.eqb a4 b4 end.

Lemma tup4_eqb_spec a b : tup4_eqb a b = true <-> a = b.
Proof.
  destruct a as [[[a1 a2] a3] a4], b as [[[b1 b2] b3] b4]. unfold tup4_eqb. rewrite !andb_true_iff, !Nat.eqb_eq.
  split; [intros (((-> & ->) & ->) & ->); reflexivity|intros E; injection E as -> -> -> ->; auto].
Qed.

Definition inb4 (x : nat * nat * nat * nat) (l : list (nat * nat * nat * nat)) : bool := existsb (tup4_eqb x) l.

Lemma inb4_spec x l : inb4 x l = true <-> In x l.
Proof.
  unfold inb4. rewrite existsb_exists. split; [intros (y & I & E); apply tup4_eqb_spec in E; subst y; exact I|].
  intros I. exists x. split; [exact I|apply tup4_eqb_spec; reflexivity].
Qed.

Section Life.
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
  Local Abbreviation bout := (b_out A W Q' L Rsp B Ctx).
  Local Abbreviation bwire := (b_wire A W Q' L Rsp B Ctx).
  Local Abbreviation beof := (b_eof A W Q' L Rsp B Ctx).
  Local Abbreviation bstop := (b_stop A W Q' L Rsp B Ctx).
  Local Abbreviation bwc := (b_wc A W Q' L Rsp B Ctx).
  Local Abbreviation bdl := (b_dl A W Q' L Rsp B Ctx).
  Local Abbreviation F := (fstate A W Q' L Rsp).
  Local Abbreviation FSt := (FStep A W Q' L wb P mr fwd Rsp fin).
  Local Abbreviation V := (vst A W Q' L Rsp).
  Local Abbreviation VSt := (VStep A W Q' L wb P mr fwd Rsp fin).
  Local Abbreviation USt := (UStep A W Q' L wb P mr fwd).
  Local Abbreviation fv := (f_v A W Q' L Rsp).
  Local Abbreviation vu := (v_u A W Q' L Rsp).
  Local Abbreviation vr := (v_r A W Q' L Rsp).
  Local Abbreviation vsent := (v_sent A W Q' L Rsp).
  Local Abbreviation vdl := (v_dl A W Q' L Rsp).
  Local Abbreviation uslots := (u_slots A W Q' L).
  Local Abbreviation SL := (SL A W Q').
  Local Abbreviation sgen := (s_gen A W Q').
  Local Abbreviation sconn := (s_conn A W Q').
  Local Abbreviation rgen := (r_gen A W Q').
  Local Abbreviation rg := (rg Rsp).
  Local Abbreviation rq := (rq Rsp).
  Local Abbreviation rin := (rin Rsp).
  Local Abbreviation rpos := (rpos Rsp).
  Local Abbreviation dk := (d_k Rsp).
  Local Abbreviation dg := (d_g Rsp).
  Local Abbreviation dj := (d_j Rsp).
  Local Abbreviation dfin := (d_fin Rsp).
  Local Abbreviation drsp := (d_rsp Rsp).
  Local Abbreviation dcl := (d_cl Rsp).
  Local Abbreviation Completed := (Completed A W Q' L Rsp).
  Local Abbreviation Corresponds := (Corresponds A W Q' L Rsp).

  (** ** ES165: the state of a request *)
  Definition corrb (v : V) (d : dlv Rsp) (p : nat) : bool := inb4 (dk d, dg d, dj d, p) (vsent v).
  Definition vdoneb (v : V) (p : nat) : bool := existsb (fun d => dfin d && corrb v d p) (vdl v).
  Definition vstartb (v : V) (p : nat) : bool := existsb (fun d => corrb v d p) (vdl v).
  Definition vliveb (v : V) (k g : nat) : bool :=
    match nth_error (uslots (vu v)) k with Some (ESRes.SL _ _ _ _ (Some c)) => Nat.eqb (rgen c) g | _ => false end.
  Definition bliveb (b : bst) (p : nat) : bool :=
    match nth_error (vsent (fv (bf b))) p with Some (k, g, _, _) => vliveb (fv (bf b)) k g && negb (bstop b k) | None => false end.
  Definition bornb' (b : bst) (p : nat) : bool := match nth_error (vsent (fv (bf b))) p with Some _ => true | None => false end.
  Definition blstat (b : bst) (p : nat) : lst :=
    lclass (bornb' b p) (vdoneb (fv (bf b)) p) (negb (bliveb b p)) (vstartb (fv (bf b)) p).

  Lemma vdoneb_spec v p : vdoneb v p = true <-> Completed v p.
  Proof.
    unfold vdoneb, Completed, ESResp.Completed, corrb, ESResp.Corresponds. rewrite existsb_exists.
    split; intros (d & I & E); exists d; [apply andb_true_iff in E as (E1 & E2); apply inb4_spec in E2; auto|].
    destruct E as (E1 & E2). split; [exact I|]. rewrite E1. cbn. apply inb4_spec. exact E2.
  Qed.

  Lemma vstartb_spec v p : vstartb v p = true <-> exists d, In d (vdl v) /\ Corresponds v d p.
  Proof.
    unfold vstartb, corrb, ESResp.Corresponds. rewrite existsb_exists.
    split; intros (d & I & E); exists d; split; try exact I; [apply inb4_spec in E; exact E|apply inb4_spec; exact E].
  Qed.

  Lemma vliveb_spec v k g : vliveb v k g = true <-> exists g0 c, nth_error (uslots (vu v)) k = Some (SL g0 (Some c)) /\ rgen c = g.
  Proof.
    unfold vliveb. destruct (nth_error (uslots (vu v)) k) as [[g0 [c|]]|]; split; intros H.
    - apply Nat.eqb_eq in H. eauto.
    - destruct H as (g1 & c1 & E & G). injection E as -> ->. apply Nat.eqb_eq. exact G.
    - discriminate H.
    - destruct H as (g1 & c1 & E & _). discriminate E.
    - discriminate H.
    - destruct H as (g1 & c1 & E & _). discriminate E.
  Qed.

  Theorem blstat_spec b p :
    (blstat b p = LUnborn <-> nth_error (vsent (fv (bf b))) p = None) /\
    forall k g j, nth_error (vsent (fv (bf b))) p = Some (k, g, j, p) ->
      (blstat b p = LDone <-> Completed (fv (bf b)) p) /\
      (blstat b p = LTerm <-> ~ Completed (fv (bf b)) p /\ ~ (vliveb (fv (bf b)) k g = true /\ bstop b k = false)) /\
      (blstat b p = LPart <-> ~ Completed (fv (bf b)) p /\ vliveb (fv (bf b)) k g = true /\ bstop b k = false /\
                               exists d, In d (vdl (fv (bf b))) /\ Corresponds (fv (bf b)) d p) /\
      (blstat b p = LWait <-> vliveb (fv (bf b)) k g = true /\ bstop b k = false /\
                               ~ exists d, In d (vdl (fv (bf b))) /\ Corresponds (fv (bf b)) d p).
  Proof.
    unfold blstat, bornb', bliveb, lclass. split.
    - destruct (nth_error (vsent (fv (bf b))) p) as [[[[k g] j] q]|]; cbn [negb]; [|split; reflexivity].
      split; [destruct (vdoneb (fv (bf b)) p), (vliveb (fv (bf b)) k g), (bstop b k), (vstartb (fv (bf b)) p); cbn; discriminate|discriminate].
    - intros k g j E. rewrite E. cbn [negb].
      pose proof (vdoneb_spec (fv (bf b)) p) as Ds. pose proof (vstartb_spec (fv (bf b)) p) as Ss.
      assert (DS : Completed (fv (bf b)) p -> exists d, In d (vdl (fv (bf b))) /\ Corresponds (fv (bf b)) d p)
        by (intros (d & I & _ & C); eauto).
      destruct (vdoneb (fv (bf b)) p) eqn:D, (vliveb (fv (bf b)) k g) eqn:Lv, (bstop b k) eqn:St0, (vstartb (fv (bf b)) p) eqn:S0; cbn;
        intuition (first [discriminate | congruence | auto]).
  Qed.

  Theorem bterm_not_completed b p : blstat b p = LTerm -> ~ Completed (fv (bf b)) p.
  Proof.
    unfold blstat, lclass. intros E C. apply vdoneb_spec in C. rewrite C in E.
    destruct (bornb' b p); discriminate E.
  Qed.

  (** ** Step facts *)
  Lemma upd_nth {T} (l : list T) i x j : i < length l -> nth_error (upd l i x) j = if Nat.eqb j i then Some x else nth_error l j.
  Proof. apply nth_upd. Qed.

  (** A connection present in a slot stays, with its generation, unless
      the slot is wiped. *)
  Lemma ustep_live u e u' k g0 c : USt u e u' -> nth_error (uslots u) k = Some (SL g0 (Some c)) -> e <> UEWipe W L k ->
    exists g1 c1, nth_error (uslots u') k = Some (SL g1 (Some c1)) /\ rgen c1 = rgen c.
  Proof.
    intros St Ek Nw. pose proof (nth_some_lt _ _ _ Ek) as Lk.
    destruct St as [sb ds sl lg cl r|sb ds sl lg k0 g Ek0|sb ds sl lg k0 gn c0 g cl r s' Ek0 Eo Eb Eg Nin Fi Sw
                   |sb ds sl lg k0 g c0 Ek0 Eb|sb ds sl lg k0 g c0 e s' Ek0 Be Se Eg|sb ds sl lg k0 g c0 q s' Ek0 Se Eg
                   |sb ds sl lg k0 g c0 Ek0 Eo Eb|sb ds sl lg k0 g c0 Ek0 Eo Eh|sb ds sl lg k0 g c0 Ek0 Eh];
      cbn [u_slots] in *; try (exists g0, c; split; [exact Ek|reflexivity]);
      rewrite upd_nth by exact (nth_some_lt _ _ _ Ek0); destruct (Nat.eqb_spec k k0) as [->|Nk];
      try (exists g0, c; split; [exact Ek|reflexivity]);
      rewrite Ek in Ek0; try discriminate Ek0; injection Ek0 as <- <-; try (exfalso; exact (Nw eq_refl)); eexists _, _; split; reflexivity.
  Qed.

  Lemma vstep_live v e v' k g0 c : VSt v e v' -> nth_error (uslots (vu v)) k = Some (SL g0 (Some c)) -> e <> VEU W L Rsp (UEWipe W L k) ->
    exists g1 c1, nth_error (uslots (vu v')) k = Some (SL g1 (Some c1)) /\ rgen c1 = rgen c.
  Proof.
    intros St Ek Nw. pose proof (nth_some_lt _ _ _ Ek) as Lk.
    destruct St as [sb ds sl lg fr sn dl k0 g Ek0|sb ds sl lg fr sn dl k0 gn c0 g cl r s' Ek0 Eo Eb Eg Nin Fi Sw
                   |u e0 u' fr sn dl Su No Nd|u fr sn dl k0 g c0 x Ek0|u fr sn dl k0 g c0 j cl rest x Ek0 Eq Ex]; cbn [v_u u_slots] in *.
    - rewrite upd_nth by exact (nth_some_lt _ _ _ Ek0). destruct (Nat.eqb_spec k k0) as [->|Nk]; [rewrite Ek in Ek0; discriminate Ek0|eauto].
    - rewrite upd_nth by exact (nth_some_lt _ _ _ Ek0). destruct (Nat.eqb_spec k k0) as [->|Nk]; [|eauto].
      rewrite Ek in Ek0. injection Ek0 as <- <-. eexists _, _. split; reflexivity.
    - apply (ustep_live u e0 u' k g0 c Su Ek). intros E. apply Nw. rewrite E. reflexivity.
    - eauto.
    - eauto.
  Qed.

  (** The other direction: a connection in a slot after a step was there
      before with the same generation, or the step opened the slot. *)
  Lemma vstep_live_back v e v' k g1 c1 : VSt v e v' -> nth_error (uslots (vu v')) k = Some (SL g1 (Some c1)) ->
    (exists g0 c, nth_error (uslots (vu v)) k = Some (SL g0 (Some c)) /\ rgen c1 = rgen c) \/
    (e = VEU W L Rsp (UEOpen W L k) /\ nth_error (uslots (vu v)) k = Some (SL (rgen c1) None)).
  Proof.
    intros St Ek.
    destruct St as [sb ds sl lg fr sn dl k0 g Ek0|sb ds sl lg fr sn dl k0 gn c0 g cl r s' Ek0 Eo Eb Eg Nin Fi Sw
                   |u e0 u' fr sn dl Su No Nd|u fr sn dl k0 g c0 x Ek0|u fr sn dl k0 g c0 j cl rest x Ek0 Eq Ex]; cbn [v_u u_slots] in *.
    - pose proof (nth_some_lt _ _ _ Ek0) as Lk. rewrite upd_nth in Ek by exact Lk. destruct (Nat.eqb_spec k k0) as [->|Nk]; [|left; eauto].
      injection Ek as <- <-. right. split; [reflexivity|exact Ek0].
    - pose proof (nth_some_lt _ _ _ Ek0) as Lk. rewrite upd_nth in Ek by exact Lk. destruct (Nat.eqb_spec k k0) as [->|Nk]; [|left; eauto].
      injection Ek as <- <-. left. exists gn, c0. split; [exact Ek0|reflexivity].
    - left. destruct (uother A W Q' L wb P mr fwd u e0 u' Su No Nd) as (_ & _ & (_ & Kp) & _).
      destruct (Kp k _ Ek) as ([g0 [c|]] & E0 & _ & Kc); destruct (Kc c1 eq_refl) as (c2 & Ec2 & G & _); cbn in Ec2; [|discriminate Ec2].
      injection Ec2 as <-. exists g0, c. auto.
    - left. eauto.
    - left. eauto.
  Qed.

  Lemma fv_step b e b' : BSt b e b' ->
    (fv (bf b') = fv (bf b) /\ (exists k n, e = BFlush W L Rsp k n) \/ fv (bf b') = fv (bf b) /\ exists k, e = BClose W L Rsp k) \/
    exists ve, VSt (fv (bf b)) ve (fv (bf b')) /\
      (forall e0, ve = VEU W L Rsp e0 -> e = BReq W L Rsp e0) /\ (forall k, ve = VERead W L Rsp k -> e = BRead W L Rsp k) /\
      (forall k x, ve = VEResp W L Rsp k x -> e = BGen W L Rsp k x).
  Proof.
    intros St. destruct St as [f f' o w eo st wc la dl e Sf No|f f' o w eo st wc la dl k Sf
                   |f f' o w eo st wc la dl k x g c m le Sf Ek Em E1 E2 E3 La Eo Wk|f o w eo st wc la dl k n|f o w eo st wc la dl k Eo
                   |f f' o w eo st wc la dl k g c j cl rest p g0 r x rest' kp Ek Eq Is Ed Stp Er Sf]; cbn [b_f].
    - right. exists (VEU W L Rsp e). split; [exact (fstep_req A W Q' L wb P mr fwd Rsp fin f e f' Sf)|].
      split; [intros e0 E; injection E as ->; reflexivity|split; intros; discriminate].
    - right. exists (VEU W L Rsp (UEOpen W L k)). split; [exact (fstep_req A W Q' L wb P mr fwd Rsp fin f _ f' Sf)|].
      split; [intros e0 E; injection E as ->; reflexivity|split; intros; discriminate].
    - right. destruct (fstep_gen A W Q' L wb P mr fwd Rsp fin f k x f' Sf) as (v' & Sv & Ef). exists (VEResp W L Rsp k x).
      rewrite Ef. split; [exact Sv|split; [intros; discriminate|split; [intros; discriminate|intros k1 x1 E; injection E as -> ->; reflexivity]]].
    - left. left. split; [reflexivity|eauto].
    - left. right. split; [reflexivity|eauto].
    - right. destruct (fstep_read A W Q' L wb P mr fwd Rsp fin f k f' Sf) as (v' & Sv & Ef). exists (VERead W L Rsp k).
      rewrite Ef. split; [exact Sv|split; [intros; discriminate|split; [intros k1 E; injection E as ->; reflexivity|intros; discriminate]]].
  Qed.

  (** The stop flag of a slot is cleared only by opening the slot. *)
  Lemma stop_cleared b e b' k : BSt b e b' -> bstop b k = true -> bstop b' k = false -> e = BReq W L Rsp (UEOpen W L k).
  Proof.
    intros St T F0. destruct St; cbn [b_stop] in *; try congruence.
    - destruct (Nat.eqb_spec k k0) as [->|Nk]; [reflexivity|rewrite fupd_other in F0 by exact Nk; congruence].
    - destruct (Nat.eqb_spec k k0) as [->|Nk]; [congruence|rewrite fupd_other in F0 by exact Nk; congruence].
  Qed.

  Lemma sent_prefix b e b' : BSt b e b' -> (exists l, vsent (fv (bf b')) = vsent (fv (bf b)) ++ l) /\ (exists l, vdl (fv (bf b')) = vdl (fv (bf b)) ++ l).
  Proof.
    intros St. destruct (fv_step b e b' St) as [[(E & _)|(E & _)]|(ve & Sv & _)]; try (rewrite E; split; exists []; rewrite app_nil_r; reflexivity).
    destruct (resp_prefix A W Q' L wb P mr fwd Rsp fin _ _ _ Sv) as (D & S0). auto.
  Qed.

  Lemma vstep_dl_same v e v' : VSt v e v' -> (forall k, e <> VERead W L Rsp k) -> vdl v' = vdl v.
  Proof. intros St Nr. destruct St; try reflexivity. exfalso. eapply Nr. reflexivity. Qed.

  Lemma self_app {T} (l m : list T) : l = l ++ m -> m = [].
  Proof. intros E. apply (f_equal (@length T)) in E. rewrite length_app in E. destruct m; [reflexivity|cbn in E; lia]. Qed.

  Lemma nth_app_some {T} (l m : list T) i x : nth_error l i = Some x -> nth_error (l ++ m) i = Some x.
  Proof. intros E. rewrite nth_error_app1; [exact E|exact (nth_some_lt _ _ _ E)]. Qed.

  (** In a reachable state the dispatch record of position [p] is the
      [p]-th one. *)
  Lemma sent_at v t : VInv A W Q' L Rsp v -> In t (vsent v) -> nth_error (vsent v) (match t with (_, _, _, p) => p end) = Some t.
  Proof.
    intros (_ & _ & Ix & _) I. apply In_nth_error in I as (i & Ei). destruct t as [[[k g] j] p].
    pose proof (Ix i k g j p Ei) as ->. exact Ei.
  Qed.

  Lemma corr_ext v v' l d p : VInv A W Q' L Rsp v' -> vsent v' = vsent v ++ l -> p < length (vsent v) ->
    Corresponds v' d p -> Corresponds v d p.
  Proof.
    intros Iv E Lp C. unfold ESResp.Corresponds in *. pose proof (sent_at v' _ Iv C) as Ec. cbn in Ec.
    rewrite E, nth_error_app1 in Ec by exact Lp. exact (nth_error_In _ _ Ec).
  Qed.

  Section Reach.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    Lemma vinv_b b : BReach b -> VInv A W Q' L Rsp (fv (bf b)).
    Proof. intros H. exact (gen_vinv A W Q' L wb P mr fwd N Rsp fin _ (bytes_freach A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H)). Qed.

    (** A request that is not live does not become live. *)
    Lemma blive_back b e b' p k g j : BReach b -> BSt b e b' -> nth_error (vsent (fv (bf b))) p = Some (k, g, j, p) ->
      vliveb (fv (bf b')) k g = true -> bstop b' k = false -> vliveb (fv (bf b)) k g = true /\ bstop b k = false.
    Proof.
      intros H St Ep Lv Sp. pose proof (vinv_b b H) as Iv.
      assert (Sb : bstop b k = false).
      { destruct (bstop b k) eqn:E; [|reflexivity]. pose proof (stop_cleared b e b' k St E Sp) as ->. exfalso.
        destruct (fv_step b _ b' St) as [[(E0 & k1 & n1 & D)|(E0 & k1 & D)]|(ve & Sv & Hu & Hr & Hg)]; [discriminate D|discriminate D|].
        destruct ve as [e0|k1 x1|k1]; [|discriminate (Hg _ _ eq_refl)|discriminate (Hr _ eq_refl)].
        pose proof (Hu e0 eq_refl) as Ee. injection Ee as Ee. subst e0.
        destruct (vstep_open A W Q' L wb P mr fwd Rsp fin _ k _ Sv) as (sb & ds & sl & lg & fr & sn & dl0 & g2 & Ek2 & Ev & Ev').
        apply vliveb_spec in Lv as (g1 & c1 & Ek' & G). rewrite Ev' in Ek'. cbn in Ek'.
        rewrite upd_nth in Ek' by exact (nth_some_lt _ _ _ Ek2). rewrite Nat.eqb_refl in Ek'. injection Ek' as <- <-. cbn in G. subst g2.
        destruct Iv as (Sl & _). rewrite Ev in Sl. cbn in Sl. destruct (Sl k _ Ek2) as (S1 & _). cbn in S1.
        rewrite Ev in Ep. cbn in Ep. pose proof (S1 g j p (nth_error_In _ _ Ep)) as Lt. lia. }
      split; [|exact Sb].
      apply vliveb_spec in Lv as (g1 & c1 & Ek' & G). apply vliveb_spec.
      destruct (fv_step b e b' St) as [[(E & _)|(E & _)]|(ve & Sv & _)]; [rewrite E in Ek'; eauto|rewrite E in Ek'; eauto|].
      destruct (vstep_live_back _ _ _ k g1 c1 Sv Ek') as [(g0 & c & Ek & Gc)|(_ & Ek)]; [exists g0, c; split; [exact Ek|congruence]|].
      exfalso. destruct Iv as (Sl & _). destruct (Sl k _ Ek) as (S1 & _). cbn in S1.
      pose proof (S1 g j p (nth_error_In _ _ Ep)) as Lt. lia.
    Qed.

    (** A request that is neither completed nor live does not become completed. *)
    Lemma done_dead b e b' p k g j : BReach b -> BSt b e b' -> nth_error (vsent (fv (bf b))) p = Some (k, g, j, p) ->
      ~ Completed (fv (bf b)) p -> ~ (vliveb (fv (bf b)) k g = true /\ bstop b k = false) -> ~ Completed (fv (bf b')) p.
    Proof.
      intros H St Ep Nc Nl (d & I & Fd & C).
      pose proof (vinv_b b' (RNext _ _ _ _ _ _ _ H St)) as Iv'. pose proof (vinv_b b H) as Iv.
      destruct (sent_prefix b e b' St) as ((ls & Es) & (ld & Ed)).
      assert (Lp : p < length (vsent (fv (bf b)))) by exact (nth_some_lt _ _ _ Ep).
      pose proof (corr_ext _ _ ls d p Iv' Es Lp C) as C0.
      rewrite Ed in I. apply in_app_or in I as [I|I]; [exact (Nc (ex_intro _ d (conj I (conj Fd C0))))|].
      destruct (fv_step b e b' St) as [[(E & _)|(E & _)]|(ve & Sv & Hu & Hr & Hg)].
      - rewrite E in Ed. apply self_app in Ed. subst ld. exact I.
      - rewrite E in Ed. apply self_app in Ed. subst ld. exact I.
      - destruct ve as [e0|k0 x|k0].
        + rewrite (vstep_dl_same _ _ _ Sv ltac:(intros k1; discriminate)) in Ed. apply self_app in Ed. subst ld. exact I.
        + rewrite (vstep_dl_same _ _ _ Sv ltac:(intros k1; discriminate)) in Ed. apply self_app in Ed. subst ld. exact I.
        + destruct (vstep_read A W Q' L wb P mr fwd Rsp fin _ k0 _ Sv) as (g1 & c1 & j1 & cl1 & rest1 & x & Ek & Eq & Ex & Ev').
          rewrite Ev' in Ed. cbn [v_dl] in Ed. apply app_inv_head in Ed. subst ld. destruct I as [<-|[]].
          unfold ESResp.Corresponds in C0. cbn [d_k d_g d_j] in C0. pose proof (sent_at _ _ Iv C0) as E1. cbn in E1.
          rewrite Ep in E1. injection E1 as -> -> ->.
          apply Nl. split.
          * apply vliveb_spec. exists g1, c1. split; [exact Ek|]. destruct Iv as (Sl & _). destruct (Sl k0 _ Ek) as (_ & _ & S3).
            destruct (S3 c1 eq_refl) as (_ & Eg & _). symmetry. exact Eg.
          * pose proof (Hr k0 eq_refl) as ->. inversion St; subst. cbn. assumption.
    Qed.

    (** ES165 *)
    Theorem blife_adv b e b' p : BReach b -> BSt b e b' -> ladv (blstat b p) (blstat b' p).
    Proof.
      intros H St. destruct (sent_prefix b e b' St) as ((ls & Es) & (ld & Ed)).
      pose proof (vinv_b b' (RNext _ _ _ _ _ _ _ H St)) as Iv'.
      unfold blstat. apply lclass_adv.
      - unfold bornb'. destruct (nth_error (vsent (fv (bf b))) p) eqn:E; [|discriminate]. intros _.
        rewrite Es, (nth_app_some _ _ _ _ E). reflexivity.
      - intros _ D. apply vdoneb_spec in D as (d & I & Fd & C). apply vdoneb_spec. exists d.
        split; [rewrite Ed; apply in_or_app; left; exact I|split; [exact Fd|unfold ESResp.Corresponds in *; rewrite Es; apply in_or_app; left; exact C]].
      - intros _ D. apply vstartb_spec in D as (d & I & C). apply vstartb_spec. exists d.
        split; [rewrite Ed; apply in_or_app; left; exact I|unfold ESResp.Corresponds in *; rewrite Es; apply in_or_app; left; exact C].
      - unfold bornb', bliveb. destruct (nth_error (vsent (fv (bf b))) p) as [[[[k g] j] q]|] eqn:E; [|discriminate]. intros _ Dn Ln.
        pose proof (vinv_b b H) as Iv.
        assert (q = p) as -> by (destruct Iv as (_ & _ & Ix & _); exact (Ix p k g j q E)).
        rewrite Es, (nth_app_some _ _ _ _ E). apply negb_true_iff in Ln. apply andb_false_iff in Ln.
        assert (Nl : ~ (vliveb (fv (bf b)) k g = true /\ bstop b k = false))
          by (intros (L1 & L2); destruct Ln as [Ln|Ln]; [congruence|rewrite L2 in Ln; discriminate Ln]).
        assert (Nc : ~ Completed (fv (bf b)) p) by (intros C; apply vdoneb_spec in C; congruence).
        split.
        + apply (proj2 (not_true _ _ (vdoneb_spec _ p))). exact (done_dead b e b' p k g j H St E Nc Nl).
        + apply negb_true_iff. apply andb_false_iff.
          destruct (vliveb (fv (bf b')) k g) eqn:Lv; [|left; reflexivity]. right.
          destruct (bstop b' k) eqn:Sp; [reflexivity|]. exfalso. exact (Nl (blive_back b e b' p k g j H St E Lv Sp)).
    Qed.

    Theorem blife_run b es b' p : BReach b -> BRun b es b' -> ladv (blstat b p) (blstat b' p).
    Proof.
      intros H Rn. induction Rn as [b|b e b1 es b2 St _ IH]; [apply ladv_refl|].
      exact (ladv_trans _ _ _ (blife_adv b e b1 p H St) (IH (RNext _ _ _ _ _ _ _ H St))).
    Qed.

    (** Terminated stays terminated and is never completed; completed
        stays completed. *)
    Corollary bterm_forever b es b' p : BReach b -> BRun b es b' -> blstat b p = LTerm ->
      blstat b' p = LTerm /\ ~ Completed (fv (bf b')) p.
    Proof.
      intros H Rn T0. pose proof (ladv_terminal _ _ (or_intror T0) (blife_run b es b' p H Rn)) as E.
      rewrite T0 in E. split; [exact E|exact (bterm_not_completed b' p E)].
    Qed.

    Corollary bdone_forever b es b' p : BReach b -> BRun b es b' -> blstat b p = LDone -> blstat b' p = LDone.
    Proof.
      intros H Rn D. pose proof (ladv_terminal _ _ (or_introl D) (blife_run b es b' p H Rn)) as E. rewrite D in E. exact E.
    Qed.

    (** ** ES166 *)
    Lemma blstat_same b b' p : vsent (fv (bf b')) = vsent (fv (bf b)) -> vdl (fv (bf b')) = vdl (fv (bf b)) ->
      (forall k g, vliveb (fv (bf b')) k g = vliveb (fv (bf b)) k g) -> (forall k, bstop b' k = bstop b k) -> blstat b' p = blstat b p.
    Proof.
      intros Es Ed Lv Sp. unfold blstat, bornb', bliveb, vdoneb, vstartb, corrb. rewrite Es, Ed.
      destruct (nth_error (vsent (fv (bf b))) p) as [[[[k g] j] q]|]; [rewrite Lv, Sp|]; reflexivity.
    Qed.

    (** The back end's close, a flush and a write change no request's state. *)
    Theorem quiet_bytes b e b' p : BSt b e b' -> (exists k, e = BClose W L Rsp k) \/ (exists k n, e = BFlush W L Rsp k n) \/
      (exists k x, e = BGen W L Rsp k x) -> blstat b' p = blstat b p.
    Proof.
      intros St He. destruct St; try (destruct He as [(k1 & D)|[(k1 & n1 & D)|(k1 & x1 & D)]]; discriminate D);
        try (apply blstat_same; reflexivity).
      destruct (fstep_gen A W Q' L wb P mr fwd Rsp fin f k x f' H) as (v' & Sv & Ef).
      pose proof (vstep_resp A W Q' L wb P mr fwd Rsp fin _ k x _ Sv) as Ev. apply blstat_same; cbn [b_f b_stop]; try reflexivity.
      - rewrite Ef, Ev. reflexivity.
      - rewrite Ef, Ev. reflexivity.
      - intros k1 g1. unfold vliveb. rewrite Ef, Ev. reflexivity.
    Qed.

    (** A request-side event other than opening, dispatching to or wiping a
        slot -- in particular a request-side close or a reclaim -- changes
        no request's state. *)
    Theorem quiet_req b e0 b' p : BSt b (BReq W L Rsp e0) b' -> (forall k, e0 <> UEOpen W L k) -> (forall k g, e0 <> UEDispatch W L k g) ->
      (forall k, e0 <> UEWipe W L k) -> blstat b' p = blstat b p.
    Proof.
      intros St No Nd Nw. inversion St as [f f' o w eo st wc la dl e Sf No'| f f' o w eo st wc la dl k Sf| | | |]; subst;
        [|exfalso; exact (No k eq_refl)].
      pose proof (fstep_req A W Q' L wb P mr fwd Rsp fin f e0 f' Sf) as Sv.
      destruct (vstep_other A W Q' L wb P mr fwd Rsp fin _ e0 _ Sv No Nd) as (u' & Su & Ev).
      apply blstat_same; cbn [b_f b_stop]; try reflexivity; try (rewrite Ev; reflexivity).
      intros k g. apply eq_true_iff_eq. rewrite !vliveb_spec. split.
      - intros (g1 & c1 & Ek & G). destruct (vstep_live_back _ _ _ k g1 c1 Sv Ek) as [(g0 & c & Ek0 & Gc)|(D & _)];
          [exists g0, c; split; [exact Ek0|congruence]|]. injection D as D. exfalso. exact (No k D).
      - intros (g0 & c & Ek & G). destruct (vstep_live _ _ _ k g0 c Sv Ek) as (g1 & c1 & Ek1 & Gc);
          [intros D; injection D as D; exact (Nw k D)|]. exists g1, c1. split; [exact Ek1|congruence].
    Qed.

    Lemma stop_set b e b' k : BSt b e b' -> bstop b k = false -> bstop b' k = true -> e = BRead W L Rsp k.
    Proof.
      intros St F0 T0. destruct St; cbn [b_stop] in *; try congruence.
      - destruct (Nat.eqb_spec k k0) as [->|Nk]; [rewrite fupd_same in T0; discriminate T0|rewrite fupd_other in T0 by exact Nk; congruence].
      - destruct (Nat.eqb_spec k k0) as [->|Nk]; [reflexivity|rewrite fupd_other in T0 by exact Nk; congruence].
    Qed.

    (** What terminates a live request: a read that stops its slot, or
        wiping its slot. *)
    Theorem term_causes b e b' p : BReach b -> BSt b e b' -> (blstat b p = LWait \/ blstat b p = LPart) -> blstat b' p = LTerm ->
      exists k g j, nth_error (vsent (fv (bf b))) p = Some (k, g, j, p) /\
        ((e = BRead W L Rsp k /\ bstop b' k = true) \/ e = BReq W L Rsp (UEWipe W L k)).
    Proof.
      intros H St Hw Ht. pose proof (vinv_b b H) as Iv.
      unfold blstat, bornb', bliveb, lclass in Hw. destruct (nth_error (vsent (fv (bf b))) p) as [[[[k g] j] q]|] eqn:E;
        [|destruct Hw as [Hw|Hw]; discriminate Hw].
      assert (q = p) as -> by (destruct Iv as (_ & _ & Ix & _); exact (Ix p k g j q E)).
      exists k, g, j. split; [reflexivity|].
      assert (Lv : vliveb (fv (bf b)) k g = true /\ bstop b k = false).
      { cbn [negb] in Hw. destruct (vdoneb (fv (bf b)) p), (vliveb (fv (bf b)) k g), (bstop b k), (vstartb (fv (bf b)) p); cbn in Hw;
          destruct Hw as [Hw|Hw]; try discriminate Hw; auto. }
      destruct (sent_prefix b e b' St) as ((ls & Es) & _).
      unfold blstat, bornb', bliveb, lclass in Ht. rewrite Es, (nth_app_some _ _ _ _ E) in Ht. cbn [negb] in Ht.
      assert (Nl' : vliveb (fv (bf b')) k g = false \/ bstop b' k = true).
      { destruct (vdoneb (fv (bf b')) p), (vliveb (fv (bf b')) k g), (bstop b' k), (vstartb (fv (bf b')) p); cbn in Ht; try discriminate Ht; auto. }
      assert (Wipe : e = BReq W L Rsp (UEWipe W L k) \/ e <> BReq W L Rsp (UEWipe W L k)).
      { destruct e as [e0| | | |]; try (right; discriminate). destruct e0; try (right; discriminate).
        destruct (Nat.eq_dec k0 k) as [->|Nk]; [left; reflexivity|right; intros D; injection D as D; exact (Nk D)]. }
      destruct Wipe as [Wp|Wp]; [right; exact Wp|left].
      assert (Lv' : vliveb (fv (bf b')) k g = true).
      { destruct Lv as (Lv & _). apply vliveb_spec in Lv as (g0 & c & Ek & G). apply vliveb_spec.
        destruct (fv_step b e b' St) as [[(E0 & _)|(E0 & _)]|(ve & Sv & Hu & _)]; [rewrite E0; eauto|rewrite E0; eauto|].
        destruct (vstep_live _ _ _ k g0 c Sv Ek) as (g1 & c1 & Ek1 & Gc); [|exists g1, c1; split; [exact Ek1|congruence]].
        intros D. apply Wp. exact (Hu _ D). }
      rewrite Lv' in Nl'. destruct Nl' as [D|Sp]; [discriminate D|].
      split; [exact (stop_set b e b' k St (proj2 Lv) Sp)|exact Sp].
    Qed.

    Lemma bdl_prefix b e b' : BSt b e b' -> exists l, bdl b' = bdl b ++ l.
    Proof. intros St. destruct St; cbn [b_dl]; first [exists []; rewrite app_nil_r; reflexivity|eexists; reflexivity]. Qed.

    (** Deliveries made, their parsed responses and the dispatch records
        never change. *)
    Theorem assoc_stable b es b' : BRun b es b' ->
      (exists l, vdl (fv (bf b')) = vdl (fv (bf b)) ++ l) /\ (exists l, bdl b' = bdl b ++ l) /\
      (exists l, vsent (fv (bf b')) = vsent (fv (bf b)) ++ l).
    Proof.
      induction 1 as [b|b e b1 es b2 St _ IH]; [split; [|split]; exists []; rewrite app_nil_r; reflexivity|].
      destruct (sent_prefix b e b1 St) as ((l1 & E1) & (l2 & E2)). destruct (bdl_prefix b e b1 St) as (l3 & E3).
      destruct IH as ((m2 & F2) & (m3 & F3) & (m1 & F1)).
      split; [exists (l2 ++ m2); rewrite F2, E2, app_assoc; reflexivity|split; [exists (l3 ++ m3); rewrite F3, E3, app_assoc; reflexivity|]].
      exists (l1 ++ m1). rewrite F1, E1, app_assoc. reflexivity.
    Qed.

    (** ** ES167: opening a slot again *)
    Theorem reopen_isolates b k b' : BReach b -> BSt b (BReq W L Rsp (UEOpen W L k)) b' ->
      (forall p g j, nth_error (vsent (fv (bf b'))) p = Some (k, g, j, p) -> lterminal (blstat b' p)) /\
      bwire b' k = [] /\ bout b' k = [] /\ bwc b' k = [] /\ bstop b' k = false /\ beof b' k = false /\
      exists g0 c, nth_error (uslots (vu (fv (bf b')))) k = Some (SL (S g0) (Some c)) /\ rgen c = g0 /\
        forall g j p, In (k, g, j, p) (vsent (fv (bf b'))) -> g < g0.
    Proof.
      intros H St. pose proof (vinv_b b H) as Iv.
      inversion St as [f f0 o w eo st wc la dl e Sf No| f f' o w eo st wc la dl k0 Sf| | | |]; subst;
        [exfalso; exact (No k eq_refl)|].
      pose proof (fstep_req A W Q' L wb P mr fwd Rsp fin f _ f' Sf) as Sv.
      destruct (vstep_open A W Q' L wb P mr fwd Rsp fin _ k _ Sv) as (sb & ds & sl & lg & fr & sn & dl0 & g0 & Ek & Ev & Ev').
      assert (Es : vsent (fv f') = vsent (fv f)) by (rewrite Ev, Ev'; reflexivity).
      split; [|cbn [b_wire b_out b_wc b_stop b_eof]; rewrite !fupd_same; split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]]].
      - intros p g j Ep. cbn [b_f] in Ep. rewrite Es in Ep.
        assert (T0 : lterminal (blstat (BS A W Q' L Rsp B Ctx f o w eo st wc la dl) p)).
        { unfold blstat, bornb', bliveb, lclass. cbn [b_f]. rewrite Ep. cbn [negb].
          assert (Lf : vliveb (fv f) k g = false) by (unfold vliveb; rewrite Ev; cbn; rewrite Ek; reflexivity).
          rewrite Lf. cbn. destruct (vdoneb (fv f) p); [left|right]; reflexivity. }
        pose proof (blife_adv _ _ _ p H St) as A0. rewrite (ladv_terminal _ _ T0 A0). exact T0.
      - exists g0, (rfresh A W Q' g0). cbn [b_f]. rewrite Ev'. cbn. rewrite upd_nth by exact (nth_some_lt _ _ _ Ek).
        rewrite Nat.eqb_refl. split; [reflexivity|split; [reflexivity|]].
        intros g j p I. destruct Iv as (Sl & _). cbn [b_f] in Sl. rewrite Ev in Sl. destruct (Sl k _ Ek) as (S1 & _). cbn in S1.
        apply S1 with j p. exact I.
    Qed.

    (** ** ES168 *)
    Section Contract.
      Hypotheses (Hrd : RdOnline Rsp B Ctx ser wok cls rd eqv) (Hcx : forall q l, R q (view (fwd l)) -> qctx q = lctx l).

      Theorem done_e2e b p : BReach b -> blstat b p = LDone ->
        exists m d x, nth_error (vdl (fv (bf b))) m = Some d /\ dfin d = true /\ Corresponds (fv (bf b)) d p /\
          GeneratedFor A W Q' L Rsp (bf b) m p /\ Origin A W Q' L Rsp (bf b) p (dcl d) /\
          nth_error (bdl b) m = Some x /\ eqv x (drsp d) /\
          forall p', GeneratedFor A W Q' L Rsp (bf b) m p' /\ Origin A W Q' L Rsp (bf b) p' (dcl d) -> p' = p.
      Proof.
        intros H D. unfold blstat, lclass in D.
        destruct (vdoneb (fv (bf b)) p) eqn:Dn; [|destruct (bornb' b p), (bliveb b p), (vstartb (fv (bf b)) p); discriminate D].
        apply vdoneb_spec in Dn as (d & I & Fd & C). apply In_nth_error in I as (m & Em).
        pose proof (vinv_b b H) as Iv.
        assert (G : GeneratedFor A W Q' L Rsp (bf b) m p)
          by exact (proj2 (bytes_queue A W Q Q' L wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx Hf Hs b m d p H Em) C).
        assert (O : Origin A W Q' L Rsp (bf b) p (dcl d)).
        { destruct Iv as (_ & _ & _ & Nd & Dl & _). destruct (Dl d (nth_error_In _ _ Em)) as (p0 & C0 & O0).
          unfold ESResp.Corresponds in C, C0. pose proof (keys_in _ _ Nd C _ C0 eq_refl) as E0. injection E0 as ->. exact O0. }
        destruct (bytes_e2e A W Q Q' L wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd eqv qctx lctx Hf Hs Hrd Hcx b m (dcl d) H
                    (ex_intro _ d (conj Em eq_refl))) as ((p1 & (G1 & O1) & U) & x & d' & Ex & Ed' & Eq).
        rewrite Em in Ed'. injection Ed' as <-.
        exists m, d, x. repeat split; try assumption.
        intros p' Hp'. rewrite <- (U p' Hp'). exact (U p (conj G O)).
      Qed.

      (** One final response per request, at the byte level too. *)
      Theorem final_unique b : BReach b ->
        AtMostOnce nat (dlv Rsp) (fun p d => Corresponds (fv (bf b)) d p /\ dfin d = true) (vdl (fv (bf b))).
      Proof.
        intros H. exact (resp_amo_final A W Q' L wb P mr fwd N Rsp fin _
                           (gen_vreach A W Q' L wb P mr fwd N Rsp fin _ (bytes_freach A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H))).
      Qed.

      (** After a stop: the bytes left on the wire are still the tiling
          of generated, unread responses, and they are not read before the
          slot is opened again. *)
      Theorem stop_residual (Hne : forall cx x, wok cx x -> ser cx x <> []) b k g c : BReach b ->
        nth_error (uslots (vu (fv (bf b)))) k = Some (SL g (Some c)) -> bstop b k = true ->
        Tiling 0 (bsegs A W Q' L Rsp B Ctx ser b k) /\
        forall es b', BRun b es b' -> ~ In (BReq W L Rsp (UEOpen W L k)) es -> ~ In (BRead W L Rsp k) es /\ bstop b' k = true.
      Proof.
        intros H Ek T0. split; [exact (bytes_tiling A W Q Q' L wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd eqv qctx lctx Hf Hs Hrd Hcx Hne b k g c H Ek)|].
        intros es b' Rn. clear H Ek. induction Rn as [b|b e b1 es b2 St _ IH]; intros Ni; [split; [intros []|exact T0]|].
        assert (Ne : e <> BReq W L Rsp (UEOpen W L k)) by (intros E; apply Ni; left; exact E).
        pose proof (stop_persist A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b e b1 k St T0 Ne) as T1.
        destruct (IH T1 (fun I => Ni (or_intror I))) as (Nr & T2). split; [|exact T2].
        intros [E|I]; [subst e; exact (stop_no_read A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b k b1 T0 St)|exact (Nr I)].
      Qed.
    End Contract.
  End Reach.
End Life.
