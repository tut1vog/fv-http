(** * INV-XII: the message-phase invariant (INV111, INV114, INV117, INV119)

    [MsgInv] adds to the frame invariant [INVFrame.XInv] a condition on
    every stream's message phase and assembled message ([Phase]):

    - before the final response ([RHead]): only interim blocks, each
      classified as interim, and nothing else;
    - after it ([RBody]): the final block is not classified as interim,
      no trailers yet;
    - complete ([RDone]): as [RBody], with trailers free of
      pseudo-headers;
    - malformed ([RBad]): nothing.

    It holds initially and after every event ([msginv_step]), because
    every change to a stream's message is a step of [ESMsgFrame.mblock]
    or [ESMsgFrame.mdata] ([rout_mstep]).  INV117 ([rout_keeps_head],
    [xrecv_keeps_head]): once the final response is in, receiving more
    frames (DATA, trailers) never changes the stream's identity, its
    interim responses or its final field section.  INV119
    ([malformed_no_delivery]): a step that finds the stream malformed
    delivers nothing. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxTerm ESFlow INVFlow ESFrame INVFrame ESMsg ESMsgFrame.
Import ListNotations.

Section Msg.
Context {Q D : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.

Definition Phase (r : rph) (m : xmsg) : Prop :=
  match r with
  | RHead => Forall (fun fs => info fs = true) (minfo m) /\ mhead m = [] /\ mbody m = [] /\ mtrail m = []
  | RBody => Forall (fun fs => info fs = true) (minfo m) /\ info (mhead m) = false /\ mtrail m = []
  | RDone => Forall (fun fs => info fs = true) (minfo m) /\ info (mhead m) = false /\ Forall np (mtrail m)
  | RBad => True
  end.

Lemma phase_mblock st es fs : Phase (fst st) (snd st) -> Phase (fst (mblock info st es fs)) (snd (mblock info st es fs)).
Proof.
  destruct st as [r m]. unfold mblock. cbn [fst snd]. destruct r; cbn; try tauto.
  - intros (Hi & Hh & Hb & Ht). destruct (info fs) eqn:If.
    + destruct es; cbn; [exact Logic.I|]. unfold add_info; cbn.
      split; [apply Forall_app; split; [exact Hi|constructor; [exact If|constructor]]|auto].
    + destruct es; cbn; unfold set_head; cbn; repeat split; auto. rewrite Ht. constructor.
  - intros (Hi & Hh & Ht). destruct (es && negb _) eqn:E; cbn; [|exact Logic.I].
    apply andb_true_iff in E as (_ & N). apply negb_true_iff in N. apply no_pseudo_iff in N.
    unfold set_trail; cbn. auto.
Qed.

Lemma phase_mdata st es d : Phase (fst st) (snd st) -> Phase (fst (mdata st es d)) (snd (mdata st es d)).
Proof.
  destruct st as [[| | |] m]; cbn; try tauto.
  intros (Hi & Hh & Ht). destruct es; cbn; unfold add_body; cbn; repeat split; auto; rewrite Ht; constructor.
Qed.

(** Every message update of [ESFrame]'s receiver is a message step of
    [ESMsgFrame] (or leaves the message, or marks the stream malformed). *)
Theorem rout_mstep late k (xc : xconn D) y f fes ro' d' r' m' dl ml blk :
  @rout Q D dec info late k xc y f = ROk fes ro' d' r' m' dl ml blk ->
  r' = RBad /\ m' = racc y \/ (r', m') = (rp y, racc y) \/
  (late = false /\ ((exists d es p, xk f = XData d es p /\ (r', m') = mdata (rp y, racc y) es d) \/
                   (exists es raw fs, snd (rnext xc f) = Some (es, raw) /\ dec (rdec xc) raw = Some (d', fs) /\
                      (r', m') = mblock info (rp y, racc y) es fs))).
Proof.
  unfold rout. destruct (xk f) as [fr eh es p|fr eh|d es p] eqn:K.
  - destruct (rnext xc f) as [ro [[e raw]|]] eqn:Rn.
    + destruct (dec (rdec xc) raw) as [[d1 fs]|] eqn:Dc; [|discriminate]. destruct late.
      * intros H. injection H as <- <- <- <- <- <- <- <-. left. auto.
      * pose proof (on_block_mblock (Q:=Q) info k (xsid f) y e fs) as Ob.
        destruct (on_block info k (xsid f) y e fs) as [[[[fes1 r1] m1] dl1] ml1].
        intros H. injection H as <- <- <- <- <- <- <- <-. right. right. split; [reflexivity|]. right.
        exists e, raw, fs. auto.
    + intros H. injection H as <- <- <- <- <- <- <- <-. right. left. reflexivity.
  - destruct (rnext xc f) as [ro [[e raw]|]] eqn:Rn.
    + destruct (dec (rdec xc) raw) as [[d1 fs]|] eqn:Dc; [|discriminate]. destruct late.
      * intros H. injection H as <- <- <- <- <- <- <- <-. left. auto.
      * pose proof (on_block_mblock (Q:=Q) info k (xsid f) y e fs) as Ob.
        destruct (on_block info k (xsid f) y e fs) as [[[[fes1 r1] m1] dl1] ml1].
        intros H. injection H as <- <- <- <- <- <- <- <-. right. right. split; [reflexivity|]. right.
        exists e, raw, fs. auto.
    + intros H. injection H as <- <- <- <- <- <- <- <-. right. left. reflexivity.
  - destruct late.
    + intros H. injection H as <- <- <- <- <- <- <- <-. left. auto.
    + pose proof (on_data_mdata (Q:=Q) k (xsid f) y d es) as Od.
      destruct (on_data k (xsid f) y d es) as [[[[fes1 r1] m1] dl1] ml1].
      intros H. injection H as <- <- <- <- <- <- <- <-. right. right. split; [reflexivity|]. left.
      exists d, es, p. auto.
Qed.

Lemma rout_phase late k (xc : xconn D) y f fes ro' d' r' m' dl ml blk :
  Phase (rp y) (racc y) -> @rout Q D dec info late k xc y f = ROk fes ro' d' r' m' dl ml blk -> Phase r' m'.
Proof.
  intros P H. destruct (rout_mstep late k xc y f fes ro' d' r' m' dl ml blk H) as [(-> & _)|[E|(_ & [(d & es & p & _ & E)|(es & raw & fs & _ & _ & E)])]].
  - exact Logic.I.
  - injection E as -> ->. exact P.
  - pose proof (phase_mdata (rp y, racc y) es d P) as Q'. rewrite <- E in Q'. exact Q'.
  - pose proof (phase_mblock (rp y, racc y) es fs P) as Q'. rewrite <- E in Q'. exact Q'.
Qed.

Definition PhaseAll (l : list xstr) : Prop := Forall (fun y => Phase (rp y) (racc y)) l.

Lemma phase_xset l x y' : PhaseAll l -> Phase (rp y') (racc y') -> PhaseAll (xset l x y').
Proof.
  unfold PhaseAll. rewrite !Forall_forall. intros A P z Hz. destruct (in_xset l x y' z Hz) as [->|(Hz' & _)]; auto.
Qed.

Lemma xfind_phase l x y : PhaseAll l -> xfind l x = Some y -> Phase (rp y) (racc y).
Proof. intros A F. destruct (xfind_in l x y F) as (Hy & _). unfold PhaseAll in A. rewrite Forall_forall in A. exact (A y Hy). Qed.

Lemma phase_step (s : xstate Q D) e s' l : PhaseAll (xss s) -> xstep lim d0 dec info s e = Some (s', l) -> PhaseAll (xss s').
Proof.
  intros A H. destruct e as [e0|k f|k]; cbn -[fstep] in H.
  - destruct (lift_ok s e0); [|discriminate]. destruct (fstep lim (fl s) e0) as [(b, l0)|]; [|discriminate].
    injection H as <- _. cbn. unfold PhaseAll. apply Forall_app. split; [exact A|].
    apply Forall_forall. intros y Hy. unfold xnew in Hy.
    destruct e0 as [t| | | | | |]; try contradiction. destruct t as [c| | | | |]; try contradiction.
    destruct c; try contradiction. destruct (slot_at (fl s) _); [|contradiction]. destruct (fc_at (fl s) _); [|contradiction].
    destruct Hy as [<-|[]]. cbn. repeat split; constructor.
  - unfold xsend in H. destruct (slot_at (fl s) k) as [sl|]; [|discriminate]. destruct (nth_error (xcs s) k) as [xc|]; [|discriminate].
    destruct (xfind (xss s) _) as [y|] eqn:Y; [|discriminate]. destruct (H2Frame.cont_step _ _); [|discriminate].
    destruct (sauto _ _); [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (frun lim (fl s) _) as [(f', ls)|]; [|discriminate]. injection H as <- _. cbn.
    apply phase_xset; [exact A|]. cbn. exact (xfind_phase _ _ _ A Y).
  - unfold xrecv in H. destruct (slot_at (fl s) k) as [sl|]; [|discriminate]. destruct (nth_error (xcs s) k) as [xc|]; [|discriminate].
    destruct (wq xc) as [|f rest]; [discriminate|].
    destruct (xfind (xss s) _) as [y|] eqn:Y; [|discriminate]. destruct (H2Frame.cont_step _ _); [|discriminate].
    destruct (slive sl); [|discriminate].
    destruct (rout _ _ _ _ _) as [fes ro' d' r' m' dl ml blk|raw] eqn:Ro.
    + destruct (frun lim (fl s) fes) as [(f', ls)|]; [|discriminate]. injection H as <- _. cbn.
      apply phase_xset; [exact A|]. cbn. exact (rout_phase _ _ _ _ _ _ _ _ _ _ _ _ _ (xfind_phase _ _ _ A Y) Ro).
    + destruct (frun lim (fl s) _) as [(f', ls)|]; [|discriminate]. injection H as <- _. exact A.
Qed.

(** INV111: the message-semantics invariant. *)
Definition MsgInv (s : xstate Q D) : Prop := XInv lim s /\ PhaseAll (xss s).

Theorem msginv_init s : XInit d0 s -> MsgInv s.
Proof. intros H. split; [exact (xinv_init lim d0 s H)|]. destruct H as (_ & _ & ->). constructor. Qed.

Theorem msginv_step s e s' l : MsgInv s -> xstep lim d0 dec info s e = Some (s', l) -> MsgInv s'.
Proof. intros (I & A) H. split; [exact (xinv_step lim d0 dec info s e s' l I H)|exact (phase_step s e s' l A H)]. Qed.

Theorem msginv_run s es s' ls : MsgInv s -> xrun lim d0 dec info s es = Some (s', ls) -> MsgInv s'.
Proof.
  revert s ls. induction es as [|e es IH]; cbn -[xstep]; intros s ls I H.
  - injection H as <- _. exact I.
  - destruct (xstep lim d0 dec info s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (xrun lim d0 dec info s1 es) as [(s2, ls2)|] eqn:R; [|discriminate]. injection H as <- _.
    exact (IH s1 ls2 (msginv_step s e s1 l I E) R).
Qed.

Theorem msginv_reach s0 es s ls : XInit d0 s0 -> xrun lim d0 dec info s0 es = Some (s, ls) -> MsgInv s.
Proof. intros Hi H. exact (msginv_run s0 es s ls (msginv_init s0 Hi) H). Qed.

(** INV114: in every reachable state, every stream that is not
    malformed is in a consistent phase. *)
Theorem phase_consistency s y : MsgInv s -> In y (xss s) -> Phase (rp y) (racc y).
Proof. intros (_ & A) Hy. unfold PhaseAll in A. rewrite Forall_forall in A. exact (A y Hy). Qed.

(** INV117 (one step of the receiver): after the final response, the
    interim responses and the final field section never change; the
    body only grows. *)
Theorem rout_keeps_head late k (xc : xconn D) y f fes ro' d' r' m' dl ml blk :
  (rp y = RBody \/ rp y = RDone) ->
  @rout Q D dec info late k xc y f = ROk fes ro' d' r' m' dl ml blk ->
  minfo m' = minfo (racc y) /\ mhead m' = mhead (racc y) /\ exists sfx, mbody m' = mbody (racc y) ++ sfx.
Proof.
  intros P H.
  assert (U : forall m, minfo m = minfo (racc y) -> mhead m = mhead (racc y) -> mbody m = mbody (racc y) ->
    minfo m = minfo (racc y) /\ mhead m = mhead (racc y) /\ exists sfx, mbody m = mbody (racc y) ++ sfx).
  { intros m A B C. split; [exact A|]. split; [exact B|]. exists []. rewrite app_nil_r. exact C. }
  destruct (rout_mstep late k xc y f fes ro' d' r' m' dl ml blk H) as [(_ & ->)|[E|(_ & [(d & es & p & _ & E)|(es & raw & fs & _ & _ & E)])]].
  - apply U; reflexivity.
  - injection E as _ ->. apply U; reflexivity.
  - unfold mdata in E. destruct P as [P|P]; rewrite P in E; injection E as _ ->.
    + split; [reflexivity|]. split; [reflexivity|]. exists d. reflexivity.
    + apply U; reflexivity.
  - unfold mblock in E. destruct P as [P|P]; rewrite P in E.
    + destruct (es && _); injection E as _ ->; apply U; reflexivity.
    + injection E as _ ->. apply U; reflexivity.
Qed.

(** INV117 (one step of the model): the record of a stream past its
    final response keeps its key, interim responses and final field
    section across any receive step. *)
Theorem xrecv_keeps_head (s : xstate Q D) k s' l x y y' : XInv lim s ->
  xrecv lim d0 dec info s k = Some (s', l) -> xfind (xss s) x = Some y -> (rp y = RBody \/ rp y = RDone) ->
  xfind (xss s') x = Some y' ->
  xkey y' = xkey y /\ minfo (racc y') = minfo (racc y) /\ mhead (racc y') = mhead (racc y) /\
  exists sfx, mbody (racc y') = mbody (racc y) ++ sfx.
Proof.
  intros I H Y P Y'. destruct (xfind_in _ _ _ Y) as (Hy & Ky). destruct (xfind_in _ _ _ Y') as (Hy' & Ky').
  pose proof (xinv_nodup lim s I) as Nd.
  unfold xrecv in H. destruct (slot_at (fl s) k) as [sl|]; [|discriminate]. destruct (nth_error (xcs s) k) as [xc|]; [|discriminate].
  destruct (wq xc) as [|f rest]; [discriminate|].
  destruct (xfind (xss s) (k, sgen sl, xsid f)) as [y0|] eqn:Y0; [|discriminate]. destruct (H2Frame.cont_step _ _); [|discriminate].
  destruct (slive sl); [|discriminate].
  destruct (rout _ _ _ _ _) as [fes ro' d' r' m' dl ml blk|raw] eqn:Ro.
  - destruct (frun lim (fl s) fes) as [(f', ls)|]; [|discriminate]. injection H as <- _. cbn in Hy'.
    destruct (in_xset _ _ _ _ Hy') as [->|(Hin & Nk)].
    + cbn in Ky' |- *. destruct (xfind_in _ _ _ Y0) as (Hy0 & K0).
      assert (Ey : y0 = y) by (rewrite (xfind_nodup _ y0 x Nd Hy0 Ky') in Y; congruence). subst y0.
      destruct (rout_keeps_head _ _ _ _ _ _ _ _ _ _ _ _ _ P Ro) as (A & B & C). auto.
    + assert (Ey : y' = y) by (rewrite (xfind_nodup _ y' x Nd Hin Ky') in Y; congruence). subst y'.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists []. rewrite app_nil_r. reflexivity.
  - destruct (frun lim (fl s) _) as [(f', ls)|]; [|discriminate]. injection H as <- _. cbn [xss] in Y'.
    rewrite Y in Y'. injection Y' as <-. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    exists []. rewrite app_nil_r. reflexivity.
Qed.

Lemma on_block_dl k sid y es fs fes r m dl ml : @on_block Q info k sid y es fs = (fes, r, m, dl, ml) -> ml = true -> dl = false.
Proof.
  unfold on_block. destruct (rp y); [destruct (info fs); [destruct es|]|destruct (es && _)| |];
    intros H; injection H; intros; subst; congruence.
Qed.

Lemma on_data_dl k sid y d es fes r m dl ml : @on_data Q k sid y d es = (fes, r, m, dl, ml) -> ml = true -> dl = false.
Proof. unfold on_data. destruct (rp y); intros H; injection H; intros; subst; congruence. Qed.

Lemma rout_dl late k (xc : xconn D) y f fes ro' d' r' m' dl ml blk :
  @rout Q D dec info late k xc y f = ROk fes ro' d' r' m' dl ml blk -> ml = true -> dl = false.
Proof.
  unfold rout. destruct (xk f) as [fr eh es p|fr eh|dd es p].
  1,2: destruct (rnext xc f) as [ro [[e raw]|]]; [|intros Hr; injection Hr; intros; subst; reflexivity];
       destruct (dec _ raw) as [[d1 fs]|]; [|discriminate]; destruct late; [intros Hr; injection Hr; intros; subst; reflexivity|];
       destruct (on_block info k (xsid f) y e fs) as [[[[a b] c] g] h] eqn:Ob; intros Hr; injection Hr; intros; subst;
       eapply on_block_dl; [exact Ob|reflexivity].
  destruct late; [intros Hr; injection Hr; intros; subst; reflexivity|].
  destruct (on_data k (xsid f) y dd es) as [[[[a b] c] g] h] eqn:Od; intros Hr; injection Hr; intros; subst.
  eapply on_data_dl; [exact Od|reflexivity].
Qed.

(** INV119: a step that finds a stream malformed delivers nothing. *)
Theorem malformed_no_delivery (s : xstate Q D) e s' l : xstep lim d0 dec info s e = Some (s', l) -> xmal l = true -> xdel l = None.
Proof.
  intros H M. destruct e as [e0|k f|k]; cbn -[fstep xsend] in H.
  - destruct (lift_ok s e0); [|discriminate]. destruct (fstep lim (fl s) e0) as [(b, l0)|]; [|discriminate].
    injection H as _ <-. discriminate.
  - unfold xsend in H. destruct (slot_at (fl s) k); [|discriminate]. destruct (nth_error (xcs s) k); [|discriminate].
    destruct (xfind _ _); [|discriminate]. destruct (H2Frame.cont_step _ _); [|discriminate].
    destruct (sauto _ _); [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (frun lim (fl s) _) as [(f', ls)|]; [|discriminate]. injection H as _ <-. discriminate.
  - unfold xrecv in H. destruct (slot_at (fl s) k) as [sl|]; [|discriminate]. destruct (nth_error (xcs s) k) as [xc|]; [|discriminate].
    destruct (wq xc) as [|f rest]; [discriminate|].
    destruct (xfind (xss s) _) as [y|]; [|discriminate]. destruct (H2Frame.cont_step _ _); [|discriminate].
    destruct (slive sl); [|discriminate].
    destruct (rout _ _ _ _ _) as [fes ro' d' r' m' dl ml blk|raw] eqn:Ro.
    + destruct (frun lim (fl s) fes) as [(f', ls)|]; [|discriminate]. injection H as _ <-. cbn in M |- *.
      rewrite (rout_dl _ _ _ _ _ _ _ _ _ _ _ _ _ Ro M). reflexivity.
    + destruct (frun lim (fl s) _) as [(f', ls)|]; [|discriminate]. injection H as _ <-. reflexivity.
Qed.

End Msg.
