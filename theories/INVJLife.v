(** * INV61-INV69 (file INVJLife): the joint lifecycle invariant of one execution

    INV-VII.  On [ESJoint]'s reading of one byte-level execution
    ([ESBytes.BStep]) from both directions, with [INVJoint]'s six states.

    INV61 [JInv]: on one state of the execution, (1) dispatch records name
    distinct submissions, with the submitted request; (2) the state of a
    submission is "not submitted" exactly past the end of the submission
    list, and a dispatched submission has a connection record and is not
    queued; (3) every delivered response, interim or final, has exactly
    one owner, a dispatched submission of the client it went to; (4) one
    final response per submission; (5) nothing is delivered for a queued
    submission.
    INV62 [jinv_init].  INV69 [jinv]: [JInv] on every reachable state, an
    [INVCore.Invariant].
    INV63 [jsubmit]: a submission adds one queued submission and changes
    no other state; [jdispatch]: a dispatch moves exactly that submission
    from queued to waiting -- or straight to terminated when the slot's
    reader has already stopped ([jdispatch_stopped]) -- and changes no
    other state.
    INV64 [jgen]: generating a response changes no state; [jread]: a read
    delivers one response, to one owner, which becomes completed if the
    response is final and partial or terminated if it is interim.
    INV65 [interim_owned]: an interim response has one owner, which is
    dispatched and has left waiting, and is not the final response of
    anyone.  INV66 [final_owned]: a final response has one owner, which is
    completed, and no other final response goes to it.
    INV67 [jclose], [jwipe], [jstop]: a request-side close or reclaim and
    the back end's close change no state; wiping a slot and a read that
    stops it end every request dispatched there, completed ones stay
    completed.
    INV68 [jno_revival]: along any continuation the state advances in
    [INVJoint.jadv] order: terminated stays terminated and is never
    completed, completed stays completed, nothing returns to queued or
    waiting; [jcross_gen]: after a slot is opened again, its earlier
    requests are settled for good and receive no later response.
    INV69 [jprefix]: on every finite history, every step advances every
    submission's state and [JInv] holds at every state.  These are safety
    properties of finite prefixes; no liveness is claimed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify ESResp
  INVCore INVEvent INVChain INVInterval INVOblig INVJoint ESGen ESBytes ESTerm ESLife ESJoint.
Import ListNotations.

Lemma dpos_snoc_other {L} g g0 (ds : list (nat * L)) r : g <> g0 -> dpos g (ds ++ [(g0, r)]) = dpos g ds.
Proof.
  intros Ng. induction ds as [|[g' r'] ds IH]; cbn.
  - destruct (Nat.eqb_spec g g0); [congruence|reflexivity].
  - destruct (Nat.eqb g g'); [reflexivity|rewrite IH; reflexivity].
Qed.

Lemma existsb_none {T} (f : T -> bool) l : (forall x, In x l -> f x = false) -> existsb f l = false.
Proof. induction l as [|x l IH]; intros H; [reflexivity|]. cbn. rewrite (H x (or_introl eq_refl)), IH; [reflexivity|]. intros y I. apply H. right. exact I. Qed.

Lemma existsb_ext' {T} (f g : T -> bool) l : (forall x, f x = g x) -> existsb f l = existsb g l.
Proof. intros H. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite H, IH. reflexivity. Qed.

Section JLife.
  Variables (A W Q' L : Type).
  Variables (wb : W -> list A) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Variable N : nat.
  Variable Rsp : Type.
  Variable fin : Rsp -> bool.
  Variables (B Ctx : Type) (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
  Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
  Variables (qctx : Q' -> Ctx) (lctx : L -> Ctx).

  Local Abbreviation bst := (bstate A W Q' L Rsp B Ctx).
  Local Abbreviation bevt := (bev W L Rsp).
  Local Abbreviation BSt := (BStep A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).
  Local Abbreviation BI := (fun b : bst => b = binit A W Q' L N Rsp B Ctx).
  Local Abbreviation BReach := (Reach bst bevt BI BSt).
  Local Abbreviation BRun := (BRun A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).
  Local Abbreviation bf := (b_f A W Q' L Rsp B Ctx).
  Local Abbreviation bstop := (b_stop A W Q' L Rsp B Ctx).
  Local Abbreviation fv := (f_v A W Q' L Rsp).
  Local Abbreviation vu := (v_u A W Q' L Rsp).
  Local Abbreviation vr := (v_r A W Q' L Rsp).
  Local Abbreviation vsent := (v_sent A W Q' L Rsp).
  Local Abbreviation vdl := (v_dl A W Q' L Rsp).
  Local Abbreviation uslots := (u_slots A W Q' L).
  Local Abbreviation SL := (SL A W Q').
  Local Abbreviation rgen := (r_gen A W Q').
  Local Abbreviation rreqs := (r_reqs A W Q').
  Local Abbreviation dk := (d_k Rsp).
  Local Abbreviation dg := (d_g Rsp).
  Local Abbreviation dj := (d_j Rsp).
  Local Abbreviation dfin := (d_fin Rsp).
  Local Abbreviation dcl := (d_cl Rsp).
  Local Abbreviation Completed := (Completed A W Q' L Rsp).
  Local Abbreviation Corresponds := (Corresponds A W Q' L Rsp).
  Local Abbreviation blstat := (blstat A W Q' L Rsp B Ctx).
  Local Abbreviation jstat := (jstat A W Q' L Rsp B Ctx).
  Local Abbreviation jsub := (jsub A W Q' L Rsp B Ctx).
  Local Abbreviation jdisp := (jdisp A W Q' L Rsp B Ctx).
  Local Abbreviation JId := (JId A W Q' L Rsp B Ctx).
  Local Abbreviation OnSlot := (OnSlot A W Q' L Rsp B Ctx).

  (** The owner of a response: the submission whose dispatch it corresponds to. *)
  Definition Owner (b : bst) (d : dlv Rsp) (g : nat) : Prop :=
    exists p, dpos g (jdisp b) = Some p /\ Corresponds (fv (bf b)) d p /\ exists r, nth_error (jsub b) g = Some (dcl d, r).

  (** ** INV61 *)
  Definition JInv (b : bst) : Prop :=
    (NoDup (map fst (jdisp b)) /\ forall p g r, nth_error (jdisp b) p = Some (g, r) -> exists cl, nth_error (jsub b) g = Some (cl, r)) /\
    ((forall g, jstat b g = JNone <-> length (jsub b) <= g) /\
     forall g p, dpos g (jdisp b) = Some p -> (exists k gn j, JId b g p k gn j) /\ jstat b g <> JQueued /\ jstat b g <> JNone) /\
    (forall d, In d (vdl (fv (bf b))) -> exists! g, Owner b d g) /\
    (forall g m m' d d', nth_error (vdl (fv (bf b))) m = Some d -> nth_error (vdl (fv (bf b))) m' = Some d' ->
       dfin d = true -> dfin d' = true -> Owner b d g -> Owner b d' g -> m = m') /\
    (forall g, jstat b g = JQueued -> forall d, In d (vdl (fv (bf b))) -> ~ Owner b d g).

  (** ** INV62 *)
  Theorem jinv_init : JInv (binit A W Q' L N Rsp B Ctx).
  Proof.
    split; [split; [constructor|intros p g r E; destruct p; discriminate E]|].
    split; [split; [intros g; unfold ESJoint.jstat; cbn; split; [intros _; lia|reflexivity]|intros g p D; discriminate D]|].
    split; [intros d []|]. split; [intros g m m' d d' E; destruct m; discriminate E|]. intros g _ d [].
  Qed.

  (** ** INV69 *)
  Theorem jinv : Invariant bst bevt BI BSt JInv.
  Proof.
    intros b H. split; [split; [exact (disp_nodup A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H)|
                               intros p g r; exact (disp_sub A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b p g r H)]|].
    split; [split|].
    - intros g. exact (proj1 (jstat_req A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b g H)).
    - intros g p D. destruct (dpos_some g _ p D) as (r & Ed).
      split; [exact (id_exists A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b g p r H Ed)|].
      destruct (dispatched_partition A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b g p H D) as [E|[E|[E|E]]];
        rewrite E; split; discriminate.
    - split; [intros d I; exact (joint_owner A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b d H I)|].
      split; [intros g m m' d d' Em Em' F1 F2 (p & D & C & _) (p' & D' & C' & _);
              exact (joint_final_unique A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b g m m' d d' H Em Em' F1 F2
                       (ex_intro _ p (conj D C)) (ex_intro _ p' (conj D' C')))|].
      intros g Qd d _ (p & D & _). apply (proj2 (jstat_req A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b g H)) in Qd as (_ & Ni).
      apply Ni. destruct (dpos_some g _ p D) as (r & Ed). exact (in_map fst _ (g, r) (nth_error_In _ _ Ed)).
  Qed.

  Lemma breach_vinv b : BReach b -> VInv A W Q' L Rsp (fv (bf b)).
  Proof. exact (vinv_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b). Qed.

  Lemma breq_bstop b e0 b' : BSt b (BReq W L Rsp e0) b' -> (forall k, e0 <> UEOpen W L k) -> bstop b' = bstop b.
  Proof. intros St No. inversion St; [reflexivity|subst; exfalso; exact (No _ eq_refl)]. Qed.

  (** ** INV63: submission and dispatch *)
  Theorem jsubmit b cl r b' : BReach b -> BSt b (BReq W L Rsp (UESubmit W L cl r)) b' ->
    jstat b (length (jsub b)) = JNone /\ jstat b' (length (jsub b)) = JQueued /\
    forall g, g <> length (jsub b) -> jstat b' g = jstat b g.
  Proof.
    intros H St. pose proof (breq_ustep A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b _ b' St) as Su.
    assert (Es : jsub b' = jsub b ++ [(cl, r)] /\ jdisp b' = jdisp b).
    { unfold ESJoint.jsub, ESJoint.jdisp. remember (UESubmit W L cl r) as ev eqn:Ev. destruct Su; try discriminate Ev.
      injection Ev as <- <-. split; reflexivity. }
    destruct Es as (E1 & E2).
    assert (Eb : forall p, blstat b' p = blstat b p)
      by (intros p; exact (quiet_req A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b _ b' p St
                             ltac:(intros; discriminate) ltac:(intros; discriminate) ltac:(intros; discriminate))).
    assert (Nd : forall g, length (jsub b) <= g -> dpos g (jdisp b) = None).
    { intros g Le. destruct (dpos g (jdisp b)) as [p|] eqn:D; [|reflexivity]. destruct (dpos_some g _ p D) as (r0 & Ed).
      destruct (disp_sub A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b p g r0 H Ed) as (cl0 & Eg).
      pose proof (nth_some_lt _ _ _ Eg). lia. }
    unfold ESJoint.jstat. rewrite E1, E2, length_app. cbn [length]. split; [|split].
    - rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_refl _)). reflexivity.
    - rewrite (Nd _ (Nat.le_refl _)). rewrite (proj2 (Nat.ltb_lt (length (jsub b)) (length (jsub b) + 1)) ltac:(lia)). reflexivity.
    - intros g Ng. destruct (Nat.lt_ge_cases g (length (jsub b))) as [Lt|Ge].
      + rewrite (proj2 (Nat.ltb_lt _ _) Lt), (proj2 (Nat.ltb_lt g (length (jsub b) + 1)) ltac:(lia)).
        destruct (dpos g (jdisp b)); cbn [option_map]; [rewrite Eb|]; reflexivity.
      + rewrite (proj2 (Nat.ltb_ge g _) Ge), (proj2 (Nat.ltb_ge g (length (jsub b) + 1)) ltac:(lia)). reflexivity.
  Qed.

  Lemma inb4_snoc x l t : (match x with (_, _, _, a) => a end) <> (match t with (_, _, _, a) => a end) -> inb4 x (l ++ [t]) = inb4 x l.
  Proof.
    intros Nx. unfold inb4. rewrite existsb_app. cbn [existsb]. destruct (tup4_eqb x t) eqn:E.
    - apply tup4_eqb_spec in E. subst t. exfalso. exact (Nx eq_refl).
    - rewrite orb_false_r. reflexivity.
  Qed.

  Theorem jdispatch b k g0 b' : BReach b -> BSt b (BReq W L Rsp (UEDispatch W L k g0)) b' ->
    jstat b g0 = JQueued /\ jstat b' g0 = (if bstop b k then JTerm else JWait) /\ forall g, g <> g0 -> jstat b' g = jstat b g.
  Proof.
    intros H St. pose proof (RNext _ _ _ _ b _ b' H St) as H'.
    pose proof (breq_vstep A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b _ b' St) as Sv.
    pose proof (breq_bstop b _ b' St ltac:(intros; discriminate)) as Est.
    pose proof (breach_vinv b H) as Iv.
    pose proof (disp_nodup A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b' H') as Nd'.
    destruct (vstep_disp A W Q' L wb P mr fwd Rsp fin _ _ _ _ Sv) as (sb & ds & sl & lg & fr & sn & dl & gn & c & cl & r & s' & Ek & Eg & Ev & Ev').
    assert (Js : jsub b = sb /\ jdisp b = ds /\ jsub b' = sb /\ jdisp b' = ds ++ [(g0, r)])
      by (unfold ESJoint.jsub, ESJoint.jdisp; rewrite Ev, Ev'; repeat split).
    destruct Js as (Js & Jd & Js' & Jd'). rewrite Jd' in Nd'. rewrite map_app in Nd'. cbn [map fst] in Nd'.
    assert (Ni : ~ In g0 (map fst ds)) by (intros I; apply (NoDup_remove_2 _ _ _ Nd'); rewrite app_nil_r; exact I).
    rewrite Ev in Iv. destruct Iv as (Sl & Ln & Ix & _). cbn [v_sent v_u u_disp] in Ln, Ix.
    pose proof (nth_some_lt _ _ _ Eg) as Lg0.
    split; [|split].
    - apply (proj2 (jstat_req A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b g0 H)).
      unfold ESJoint.jsub in Js. unfold ESJoint.jdisp in Jd. rewrite Js, Jd. split; [exact Lg0|exact Ni].
    - assert (D : dpos g0 (jdisp b') = Some (length ds)).
      { rewrite Jd'. apply (dpos_nth g0 _ _ r); [rewrite map_app; exact Nd'|]. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
      destruct (jstat_resp A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b' g0 _ H' D) as (_ & -> & _).
      assert (Es' : vsent (fv (bf b')) = sn ++ [(k, rgen c, length (rreqs c), length ds)]) by (rewrite Ev'; reflexivity).
      assert (Lv : vliveb A W Q' L Rsp (fv (bf b')) k (rgen c) = true).
      { unfold vliveb. rewrite Ev'. cbn [v_u u_slots]. rewrite nth_upd by exact (nth_some_lt _ _ _ Ek). rewrite Nat.eqb_refl. cbn. apply Nat.eqb_refl. }
      destruct (Sl k _ Ek) as (_ & _ & S3). destruct (S3 c eq_refl) as (_ & _ & _ & _ & _ & Sd). cbn [v_dl v_sent] in Sd.
      assert (NoC : forall d, In d dl -> inb4 (dk d, dg d, dj d, length ds) (sn ++ [(k, rgen c, length (rreqs c), length ds)]) = false).
      { intros d I. destruct (inb4 _ _) eqn:E; [|reflexivity]. apply inb4_spec in E. apply in_app_or in E as [E|[E|[]]].
        - apply In_nth_error in E as (i & Ei). pose proof (Ix i _ _ _ _ Ei) as Eq. pose proof (nth_some_lt _ _ _ Ei). lia.
        - injection E as E1 E2 E3. destruct (Sd d I (eq_sym E1) (eq_sym E2)) as (Lt & _). lia. }
      assert (V1 : vdoneb A W Q' L Rsp (fv (bf b')) (length ds) = false).
      { unfold vdoneb, corrb. rewrite Ev'. cbn [v_dl v_sent]. apply existsb_none. intros d I. rewrite (NoC d I). apply andb_false_r. }
      assert (V2 : vstartb A W Q' L Rsp (fv (bf b')) (length ds) = false).
      { unfold vstartb, corrb. rewrite Ev'. cbn [v_dl v_sent]. apply existsb_none. intros d I. exact (NoC d I). }
      assert (Et : nth_error (vsent (fv (bf b'))) (length ds) = Some (k, rgen c, length (rreqs c), length ds))
        by (rewrite Es', nth_error_app2 by lia; rewrite Ln, Nat.sub_diag; reflexivity).
      unfold ESLife.blstat, bornb', bliveb, lclass. rewrite Et.
      rewrite Lv, Est, V1, V2. destruct (bstop b k); reflexivity.
    - intros g Ng. unfold ESJoint.jstat. rewrite Js', Jd', (dpos_snoc_other g g0 ds r Ng).
      rewrite Js, Jd.
      destruct (dpos g ds) as [p|] eqn:D; cbn [option_map]; [|reflexivity]. do 2 f_equal.
      destruct (dpos_some g ds p D) as (r0 & Ep). pose proof (nth_some_lt _ _ _ Ep) as Lp.
      assert (Ib : forall d, inb4 (dk d, dg d, dj d, p) (sn ++ [(k, rgen c, length (rreqs c), length ds)]) = inb4 (dk d, dg d, dj d, p) sn)
        by (intros d; apply inb4_snoc; cbn; lia).
      assert (V1 : vdoneb A W Q' L Rsp (fv (bf b')) p = vdoneb A W Q' L Rsp (fv (bf b)) p)
        by (unfold vdoneb, corrb; rewrite Ev, Ev'; cbn [v_dl v_sent]; apply existsb_ext'; intros d; rewrite Ib; reflexivity).
      assert (V2 : vstartb A W Q' L Rsp (fv (bf b')) p = vstartb A W Q' L Rsp (fv (bf b)) p)
        by (unfold vstartb, corrb; rewrite Ev, Ev'; cbn [v_dl v_sent]; apply existsb_ext'; intros d; apply Ib).
      assert (Lv : forall k1 g1, vliveb A W Q' L Rsp (fv (bf b')) k1 g1 = vliveb A W Q' L Rsp (fv (bf b)) k1 g1).
      { intros k1 g1. unfold vliveb. rewrite Ev, Ev'. cbn [v_u u_slots]. rewrite nth_upd by exact (nth_some_lt _ _ _ Ek).
        destruct (Nat.eqb_spec k1 k) as [->|_]; [rewrite Ek; reflexivity|reflexivity]. }
      assert (Es1 : nth_error (vsent (fv (bf b'))) p = nth_error (vsent (fv (bf b))) p)
        by (rewrite Ev, Ev'; cbn [v_sent]; apply nth_error_app1; lia).
      unfold ESLife.blstat, bornb', bliveb. rewrite Es1, V1, V2.
      destruct (nth_error (vsent (fv (bf b))) p) as [[[[k1 g1] j1] q1]|]; [rewrite Lv, Est|]; reflexivity.
  Qed.

  Corollary jdispatch_stopped b k g0 b' : BReach b -> BSt b (BReq W L Rsp (UEDispatch W L k g0)) b' -> bstop b k = true ->
    jstat b g0 = JQueued /\ jstat b' g0 = JTerm.
  Proof. intros H St T. destruct (jdispatch b k g0 b' H St) as (E1 & E2 & _). rewrite T in E2. auto. Qed.


  (** ** INV64: generating and reading responses *)
  Theorem jgen b k x b' : BReach b -> BSt b (BGen W L Rsp k x) b' -> forall g, jstat b' g = jstat b g.
  Proof.
    intros H St. pose proof (bother_u A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b _ b' St ltac:(intros; discriminate)) as Eu.
    apply jstat_ext; [unfold ESJoint.jsub; rewrite Eu; reflexivity|unfold ESJoint.jdisp; rewrite Eu; reflexivity|].
    intros p. exact (quiet_bytes A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b _ b' p St
                       (or_intror (or_intror (ex_intro _ k (ex_intro _ x eq_refl))))).
  Qed.

  Lemma owner_state b d g : BReach b -> In d (vdl (fv (bf b))) -> Owner b d g ->
    exists p, dpos g (jdisp b) = Some p /\ Corresponds (fv (bf b)) d p /\
      jstat b g <> JWait /\ jstat b g <> JQueued /\ jstat b g <> JNone /\
      (jstat b g = JDone <-> Completed (fv (bf b)) p).
  Proof.
    intros H I (p & D & C & _). exists p. split; [exact D|split; [exact C|]].
    destruct (jstat_spec A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b g p H D) as (k & gn & j & _ & S1 & _ & _ & S4).
    destruct (proj2 (proj1 (proj2 (jinv b H))) g p D) as (_ & Nq & Nn).
    split; [intros Ew; apply S4 in Ew as (_ & _ & Ne); exact (Ne (ex_intro _ d (conj I C)))|].
    split; [exact Nq|split; [exact Nn|exact S1]].
  Qed.

  Theorem jread b k b' : BReach b -> BSt b (BRead W L Rsp k) b' ->
    exists d, vdl (fv (bf b')) = vdl (fv (bf b)) ++ [d] /\ dk d = k /\ (exists! g, Owner b' d g) /\
      forall g, Owner b' d g -> (dfin d = true -> jstat b' g = JDone) /\ (dfin d = false -> jstat b' g = JPart \/ jstat b' g = JTerm).
  Proof.
    intros H St. pose proof (RNext _ _ _ _ b _ b' H St) as H'. destruct (read_dl A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b k b' St) as (d & Ed & Ek).
    assert (I : In d (vdl (fv (bf b')))) by (rewrite Ed; apply in_or_app; right; left; reflexivity).
    exists d. split; [exact Ed|split; [exact Ek|split; [exact (proj1 (proj2 (proj2 (jinv b' H'))) d I)|]]].
    intros g Ow. destruct (owner_state b' d g H' I Ow) as (p & D & C & Nw & Nq & Nn & Sd). split.
    - intros F. apply Sd. exists d. split; [exact I|split; [exact F|exact C]].
    - intros F. assert (Nc : ~ Completed (fv (bf b')) p).
      { intros (d' & I' & F' & C'). apply In_nth_error in I' as (m' & Em').
        assert (Em : nth_error (vdl (fv (bf b'))) (length (vdl (fv (bf b)))) = Some d)
          by (rewrite Ed, nth_error_app2, Nat.sub_diag by lia; reflexivity).
        pose proof (nth_some_lt _ _ _ Em') as Lm. rewrite Ed, length_app in Lm. cbn in Lm.
        destruct (Nat.lt_ge_cases m' (length (vdl (fv (bf b))))) as [Lt|Ge].
        - pose proof (resp_exchange_shape A W Q' L wb P mr fwd N Rsp fin _ m' _ d' d p
                        (vreach_b A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b' H') Lt Em' Em C' C) as F0. congruence.
        - assert (m' = length (vdl (fv (bf b)))) as -> by lia. rewrite Em in Em'. injection Em' as <-. congruence. }
      destruct (jstat b' g); auto; try (exfalso; congruence). exfalso. apply Nc, Sd. reflexivity.
  Qed.

  (** ** INV65, INV66 *)
  Theorem interim_owned b d : BReach b -> In d (vdl (fv (bf b))) -> dfin d = false ->
    (exists! g, Owner b d g) /\ forall g, Owner b d g -> jstat b g = JPart \/ jstat b g = JDone \/ jstat b g = JTerm.
  Proof.
    intros H I F. split; [exact (proj1 (proj2 (proj2 (jinv b H))) d I)|].
    intros g Ow. destruct (owner_state b d g H I Ow) as (p & _ & _ & Nw & Nq & Nn & _).
    destruct (jstat b g); auto; congruence.
  Qed.

  Theorem final_owned b m d : BReach b -> nth_error (vdl (fv (bf b))) m = Some d -> dfin d = true ->
    (exists! g, Owner b d g) /\ forall g, Owner b d g -> jstat b g = JDone /\
      forall m' d', nth_error (vdl (fv (bf b))) m' = Some d' -> dfin d' = true -> Owner b d' g -> m' = m.
  Proof.
    intros H Em F. pose proof (nth_error_In _ _ Em) as I. split; [exact (proj1 (proj2 (proj2 (jinv b H))) d I)|].
    intros g Ow. destruct (owner_state b d g H I Ow) as (p & _ & C & _ & _ & _ & Sd).
    split; [apply Sd; exists d; split; [exact I|split; [exact F|exact C]]|].
    intros m' d' Em' F' Ow'. exact (proj1 (proj2 (proj2 (proj2 (jinv b H)))) g m' m d' d Em' Em F' F Ow' Ow).
  Qed.

  (** ** INV67: close and abnormal termination keep the invariant *)
  Theorem jclose b e b' : BReach b -> BSt b e b' ->
    (exists k, e = BReq W L Rsp (UEClose W L k)) \/ (exists k, e = BReq W L Rsp (UEReclaim W L k)) \/ (exists k, e = BClose W L Rsp k) ->
    JInv b' /\ forall g, jstat b' g = jstat b g.
  Proof.
    intros H St He. split; [exact (jinv b' (RNext _ _ _ _ b _ b' H St))|].
    exact (quiet_close A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b e b' H St He).
  Qed.

  Theorem jwipe b k b' : BReach b -> BSt b (BReq W L Rsp (UEWipe W L k)) b' ->
    JInv b' /\ forall g, (OnSlot b g k -> jterminal (jstat b' g) /\ (jstat b' g = JDone <-> jstat b g = JDone)) /\
                         (~ OnSlot b g k -> jstat b' g = jstat b g).
  Proof.
    intros H St. split; [exact (jinv b' (RNext _ _ _ _ b _ b' H St))|].
    exact (wipe_bidir A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b k b' H St).
  Qed.

  Theorem jstop b k b' : BReach b -> BSt b (BRead W L Rsp k) b' -> bstop b' k = true ->
    JInv b' /\ forall g, OnSlot b' g k -> jterminal (jstat b' g).
  Proof.
    intros H St T. split; [exact (jinv b' (RNext _ _ _ _ b _ b' H St))|].
    intros g Os. exact (proj1 (stop_bidir A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b k b' H St T g Os)).
  Qed.

  (** ** INV68 *)
  Theorem jno_revival b es b' g : BReach b -> BRun b es b' ->
    (jstat b g = JTerm -> jstat b' g = JTerm) /\ (jstat b g = JDone -> jstat b' g = JDone) /\
    (jstat b' g = JQueued -> jstat b g = JQueued \/ jstat b g = JNone) /\
    (jstat b' g = JWait -> jstat b g = JWait \/ jstat b g = JQueued \/ jstat b g = JNone) /\
    ~ (jstat b g = JTerm /\ jstat b' g = JDone).
  Proof.
    intros H Rn. pose proof (jstat_run A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b es b' g H Rn) as Ad.
    split; [intros E; rewrite E in Ad; exact (jadv_terminal _ _ (or_intror eq_refl) Ad)|].
    split; [intros E; rewrite E in Ad; exact (jadv_terminal _ _ (or_introl eq_refl) Ad)|].
    split; [intros E; exact (jadv_no_queue _ _ Ad E)|]. split; [intros E; exact (jadv_no_wait _ _ Ad E)|].
    intros (E1 & E2). rewrite E1, E2 in Ad. exact (proj1 jadv_term_done Ad).
  Qed.

  (** ** INV69: every finite history *)
  Theorem jprefix h b : HReach bst bevt BI BSt h b ->
    JInv b /\ Forall (fun t => match t with (a, e, a') => JInv a /\ JInv a' /\ forall g, jadv (jstat a g) (jstat a' g) end) h.
  Proof.
    intros Hh. split; [exact (jinv b (hreach_reach _ _ _ _ h b Hh))|].
    assert (Loc : forall a e a', Reach bst bevt BI BSt a -> BSt a e a' -> JInv a /\ JInv a' /\ forall g, jadv (jstat a g) (jstat a' g)).
    { intros a e a' Ha St. split; [exact (jinv a Ha)|split; [exact (jinv a' (RNext _ _ _ _ a e a' Ha St))|]].
      intros g. exact (jstat_adv A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx a e a' g Ha St). }
    exact (event_local bst bevt BI BSt (fun a e a' => JInv a /\ JInv a' /\ forall g, jadv (jstat a g) (jstat a' g)) Loc h b Hh).
  Qed.
End JLife.
