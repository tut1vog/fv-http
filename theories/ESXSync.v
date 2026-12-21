(** * ES-VI-F1 (file ESXSync): field-block codec synchronisation and the
      delivered response (ES321–ES328, ES330, INV211–INV220)

    ES318–ES320 ([ESXResp]) show that the frames the proxy sends carry
    the converted response, and that the client's validated delivery
    answers a final forwarded response; the message's head was the
    decoder's output, unrelated to what the encoder was given.  Here the
    encoder ([enc], state [Ex], one state per slot and generation) and
    the client's decoder ([dec], state [D], one per connection) are tied
    by a relation [Sy] (ES321), not by equality of states:

    - [Sy en0 d0], and from [Sy e d] the decoder decodes what [enc e]
      produced, back to the same fields, into a state related to the
      encoder's next one;
    - INV211 ([CSync], [YSync]): on every live connection, replaying the
      frames still in flight from the decoder's state succeeds and ends
      in a state related to the encoder's ([Replay(D_recv, Q_pending) ~
      E_send], ES322); per stream, what the receiver has folded so far
      followed by the stream's events still in flight is the plan of the
      stream: the events of the responses forwarded to it, in order
      (INV212, INV213);
    - it holds initially (ES323), across sending (ES324), receiving and
      decoding on interleaved streams sharing the decoder (ES325,
      ES326), resets, drops and reopens, a new generation starting from
      the initial encoder and decoder states (ES327, INV216, INV217), and
      at every reachable state of the joint model ([ysync_reach], INV219);
    - ES328 ([fold_items]): if the fold over a stream's plan ends
      complete, the plan is interim responses followed by one final
      response, and the message is their conversion ([cv_seq]);
    - ES330 ([es330], INV218): a response the client validates and
      delivers on [x], the message [M] it reassembled, is exactly
      [cv_seq] of the interim responses forwarded to [x] and the final
      one, for the method of [x]'s request; the final one is owned by
      [x]'s request; [RespPreserved] holds;
    - INV220 ([Concl330], [es330_main]): ES320's conclusion with
      [YSync] and ES330 at every reachable state.

    The receiver's interim test is assumed to be [info_st]; the replay
    accepts only canonical framing (one HEADERS frame per block), the
    framing [canon] produces. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec.
From FvHttp Require H2Frame H2Msg H2Resp Response.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify ESResp
  INVCore INVEvent INVChain INVInterval INVOblig INVJoint ESGen ESBytes ESTerm ESLife ESJoint INVJLife ESJointMain.
From FvHttp Require Import ESMux INVMux ESMuxTerm INVMuxTerm ESMuxMain ESFlow INVFlow
  ESFrame INVFrame ESFrameMain ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXRoute ESRespConv ESXResp.
Import ListNotations.

(** ** ES321, ES322: the receiver's replay of pending frames *)
Section Replay.
Context {D : Type}.
Variable dec : D -> bytes -> option (D * list field).

(** The decoder run over the frames still in flight on a connection, in
    connection order: each complete HEADERS block is decoded from the
    current state; DATA leaves the state.  [None]: a frame that is not
    of the canonical shape, or a block the decoder rejects. *)
Fixpoint rpc (d : D) (F : list xframe) : option (D * list (nat * dev)) :=
  match F with
  | [] => Some (d, [])
  | f :: F' =>
      match xk f with
      | XHead raw true es _ =>
          match dec d raw with
          | Some (d1, fs) => match rpc d1 F' with Some (d2, L) => Some (d2, (xsid f, DBlk es fs) :: L) | None => None end
          | None => None
          end
      | XData b es _ => match rpc d F' with Some (d2, L) => Some (d2, (xsid f, DDat es b) :: L) | None => None end
      | _ => None
      end
  end.

(** INV214: replaying a queue in two pieces is replaying it whole; DATA
    frames leave the decoder state alone. *)
Lemma rpc_app d F1 F2 :
  rpc d (F1 ++ F2) = match rpc d F1 with
                     | Some (d1, L1) => match rpc d1 F2 with Some (d2, L2) => Some (d2, L1 ++ L2) | None => None end
                     | None => None end.
Proof.
  revert d. induction F1 as [|f F1 IH]; intros d; cbn.
  - destruct (rpc d F2) as [(?, ?)|]; reflexivity.
  - destruct (xk f) as [raw [|] es pd|fr eh|b es pd]; try reflexivity.
    + destruct (dec d raw) as [(d1, fs)|]; [|reflexivity]. rewrite IH.
      destruct (rpc d1 F1) as [(d2, L1)|]; [|reflexivity]. destruct (rpc d2 F2) as [(?, ?)|]; reflexivity.
    + rewrite IH. destruct (rpc d F1) as [(d2, L1)|]; [|reflexivity]. destruct (rpc d2 F2) as [(?, ?)|]; reflexivity.
Qed.

(** INV215: every replayed event carries the stream of its frame. *)
Lemma rpc_sids d F d' L : rpc d F = Some (d', L) -> map fst L = map xsid F.
Proof.
  revert d d' L. induction F as [|f F IH]; intros d d' L H; cbn in H.
  - injection H as _ <-. reflexivity.
  - destruct (xk f) as [raw [|] es pd|fr eh|b es pd]; try discriminate.
    + destruct (dec d raw) as [(d1, fs)|]; [|discriminate]. destruct (rpc d1 F) as [(d2, L1)|] eqn:R; [|discriminate].
      injection H as _ <-. cbn. f_equal. exact (IH _ _ _ R).
    + destruct (rpc d F) as [(d2, L1)|] eqn:R; [|discriminate]. injection H as _ <-. cbn. f_equal. exact (IH _ _ _ R).
Qed.

End Replay.

(** ** The canonical events of a converted message *)

(** One event per canonical frame ([ESMsgFrame.canon]). *)
Definition cev (x : xmsg) : list dev :=
  map (DBlk false) (minfo x) ++
  match mtrail x with
  | [] => match mbody x with [] => [DBlk true (mhead x)] | b => [DBlk false (mhead x); DDat true b] end
  | tr => [DBlk false (mhead x)] ++ (match mbody x with [] => [] | b => [DDat false b] end) ++ [DBlk true tr]
  end.

(** The events the proxy plans for one forwarded HTTP/1.1 response. *)
Definition pev (p : H2Msg.mprofile) (m : bytes) (fn : bool) (r : Response.response) : list dev :=
  if fn then match cv_final p m r with Some xm => cev xm | None => [] end
  else match cv_info p r with Some fs => [DBlk false fs] | None => [] end.

(** ** ES321: the codec contract, relational *)
Section Codec.
Context {D Ex : Type}.
Variable dec : D -> bytes -> option (D * list field).
Variable enc : Ex -> list field -> Ex * bytes.
(** [Sy e d]: encoder state [e] and decoder state [d] correspond. *)
Variable Sy : Ex -> D -> Prop.
Hypothesis sy_step : forall e d fs, Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d'.

Lemma canon_info_rpc sid e d l : Sy e d ->
  exists d', rpc dec d (snd (canon_info enc sid e l)) = Some (d', map (fun fs => (sid, DBlk false fs)) l) /\
    Sy (fst (canon_info enc sid e l)) d'.
Proof.
  revert e d. induction l as [|fs l IH]; intros e d S; cbn.
  - exists d. auto.
  - destruct (sy_step e d fs S) as (d1 & Dc & S1). destruct (enc e fs) as [e1 raw] eqn:En. cbn in Dc, S1.
    destruct (IH e1 d1 S1) as (d2 & R & S2). destruct (canon_info enc sid e1 l) as [e2 F] eqn:Ci. cbn in R, S2 |- *.
    rewrite Dc, R. exists d2. auto.
Qed.

(** ES324 (one message): the canonical frames of [x], encoded from a
    state corresponding to the decoder's, decode to [x]'s events and
    leave corresponding states. *)
Theorem canon_rpc sid e d x : Sy e d ->
  exists d', rpc dec d (snd (canon enc sid e x)) = Some (d', map (pair sid) (cev x)) /\ Sy (fst (canon enc sid e x)) d'.
Proof.
  intros S. unfold canon, cev. destruct (canon_info_rpc sid e d (minfo x) S) as (d1 & R1 & S1).
  destruct (canon_info enc sid e (minfo x)) as [e1 Fi] eqn:Ci. cbn [fst snd] in R1, S1.
  destruct (sy_step e1 d1 (mhead x) S1) as (d2 & D2 & S2). destruct (enc e1 (mhead x)) as [e2 rh] eqn:E2. cbn [fst snd] in D2, S2.
  rewrite map_app. destruct (mtrail x) as [|f0 tr] eqn:Tr.
  - destruct (mbody x) as [|b0 b] eqn:Bd; cbn [fst snd]; exists d2; rewrite rpc_app, R1; cbn; rewrite D2; cbn; split; auto;
      rewrite map_map; reflexivity.
  - destruct (sy_step e2 d2 (f0 :: tr) S2) as (d3 & D3 & S3). destruct (enc e2 (f0 :: tr)) as [e3 rt] eqn:E3. cbn [fst snd] in D3, S3 |- *.
    exists d3. split; [|exact S3]. rewrite rpc_app, R1. rewrite map_map.
    destruct (mbody x) as [|b0 b]; cbn; rewrite D2; cbn; rewrite D3; reflexivity.
Qed.

Theorem pframes_rpc p sid e d m fn r e' F : Sy e d -> pframes p Ex enc sid e m fn r = Some (e', F) ->
  exists d', rpc dec d F = Some (d', map (pair sid) (pev p m fn r)) /\ Sy e' d'.
Proof.
  intros S. unfold pframes, pev. destruct fn.
  - destruct (cv_final p m r) as [xm|]; [|discriminate]. cbn [option_map]. intros H. injection H as H.
    destruct (canon_rpc sid e d xm S) as (d' & R & S'). rewrite H in R, S'. exists d'. auto.
  - destruct (cv_info p r) as [fs|]; [|discriminate]. cbn [option_map].
    destruct (sy_step e d fs S) as (d1 & Dc & S1). destruct (enc e fs) as [e1 raw]. cbn in Dc, S1.
    intros H. injection H as <- <-. exists d1. cbn. rewrite Dc. auto.
Qed.

End Codec.

(** ** ES328 (message part): the receiver's fold over the planned events *)
Section Fold.
Variable info : list field -> bool.
Variable p : H2Msg.mprofile.
Hypothesis Hinfo : forall fs, info fs = info_st fs.

Lemma mfold_bad m E : exists m', mfold info (RBad, m) E = (RBad, m').
Proof.
  revert m. induction E as [|[es fs|es b] E IH]; intros m; cbn; [eauto|apply IH|apply IH].
Qed.

Lemma mfold_done m e E : exists m', mfold info (RDone, m) (e :: E) = (RBad, m').
Proof. destruct e as [es fs|es b]; cbn; apply mfold_bad. Qed.

Lemma cvi_info r fs : cv_info p r = Some fs -> info fs = true.
Proof.
  intros H. rewrite Hinfo. destruct (cv_info_ok p r fs H) as (_ & _ & _ & Io). exact (info_interim p fs Io).
Qed.

Lemma cvf_valid m r xm : cv_final p m r = Some xm -> RespValid p m xm.
Proof.
  intros Cf. assert (Cs : cv_seq p m [] r = Some xm).
  { unfold cv_seq. cbn [cv_infos]. rewrite Cf. destruct (cv_final_ok p _ _ xm Cf) as (Ei & _).
    destruct xm as [i h b tr]. cbn in Ei |- *. rewrite Ei. reflexivity. }
  exact (cv_valid p m [] r xm Cs).
Qed.

Lemma mfold_cev i mt r xm : cv_final p mt r = Some xm ->
  mfold info (RHead, mkXM i [] [] []) (cev xm) = (RDone, mkXM i (mhead xm) (mbody xm) (mtrail xm)).
Proof.
  intros Cf. pose proof (cvf_valid mt r xm Cf) as V. destruct (cv_final_ok p _ _ xm Cf) as (Ei & _).
  assert (Hf : info (mhead xm) = false) by (rewrite Hinfo; exact (info_final p mt xm V)).
  assert (Ht : Forall np (mtrail xm)) by (destruct V as [_ _ (T & _)]; exact T).
  unfold cev. rewrite Ei. cbn [map app].
  destruct xm as [ivs hd bd tr]. cbn [minfo mhead mbody mtrail] in *.
  destruct tr as [|f0 tr]; destruct bd as [|b0 bd]; cbn; rewrite Hf; cbn; try reflexivity;
    pose proof (no_pseudo_b _ Ht) as Hb; cbn [existsb] in Hb; rewrite Hb; cbn; unfold set_head, set_trail, add_body; cbn; reflexivity.
Qed.

Lemma cev_nil xm : cev xm <> [].
Proof. unfold cev. destruct (mtrail xm); [destruct (mbody xm)|]; intros C; apply app_eq_nil in C as (_ & C); discriminate. Qed.

(** An item: a forwarded response with its method and whether it is the
    final one. *)
Definition ItemOK (it : bool * bytes * Response.response) : Prop :=
  let '(fn, m, r) := it in if fn then exists xm, cv_final p m r = Some xm else exists fs, cv_info p r = Some fs.

Definition pev3 (it : bool * bytes * Response.response) : list dev := let '(fn, m, r) := it in pev p m fn r.

Lemma pev3_nil it : ItemOK it -> pev3 it <> [].
Proof.
  destruct it as [[fn m] r]. unfold ItemOK, pev3, pev. destruct fn.
  - intros (xm & H). rewrite H. apply cev_nil.
  - intros (fs & H). rewrite H. discriminate.
Qed.

Lemma concat_nil_bad m L : Forall ItemOK L -> L <> [] -> exists m', mfold info (RDone, m) (concat (map pev3 L)) = (RBad, m').
Proof.
  intros F N. destruct L as [|it L]; [exfalso; exact (N eq_refl)|]. inversion F as [|? ? Hi _]; subst.
  cbn [map concat]. destruct (pev3 it) as [|e E] eqn:Pe; [exfalso; exact (pev3_nil it Hi Pe)|].
  cbn [app]. apply mfold_done.
Qed.

(** ES328: if the receiver's fold over the planned events of the items
    of a stream ends complete, the items are interim responses followed
    by exactly one final response, and the message is the conversion of
    that sequence. *)
Theorem fold_items i L M : Forall ItemOK L -> mfold info (RHead, mkXM i [] [] []) (concat (map pev3 L)) = (RDone, M) ->
  exists pre mt r, L = map (fun i => (false, fst i, snd i)) pre ++ [(true, mt, r)] /\
    exists xm l, cv_final p mt r = Some xm /\ cv_infos p (map snd pre) = Some l /\
      M = mkXM (i ++ l) (mhead xm) (mbody xm) (mtrail xm).
Proof.
  revert i. induction L as [|[[fn mt] r] L IH]; intros i F H; [cbn in H; discriminate|].
  inversion F as [|? ? Hi Fl]; subst. cbn [concat map] in H. rewrite mfold_app in H. unfold ItemOK in Hi. destruct fn.
  - destruct Hi as (xm & Cf). cbn [pev3 pev] in H. rewrite Cf in H. rewrite (mfold_cev i mt r xm Cf) in H.
    destruct L as [|it L'].
    + exists [], mt, r. split; [reflexivity|]. exists xm, []. split; [exact Cf|]. split; [reflexivity|].
      cbn in H. injection H as <-. rewrite app_nil_r. reflexivity.
    + destruct (concat_nil_bad (mkXM i (mhead xm) (mbody xm) (mtrail xm)) (it :: L') Fl ltac:(discriminate)) as (m' & B).
      rewrite B in H. discriminate.
  - destruct Hi as (fs & Ci). cbn [pev3 pev] in H. rewrite Ci in H. cbn in H. rewrite (cvi_info r fs Ci) in H.
    unfold add_info in H. cbn [ESFrame.minfo ESFrame.mhead ESFrame.mbody ESFrame.mtrail] in H.
    destruct (IH (i ++ [fs]) Fl H) as (pre & mt' & r' & El & xm & l & Cf & Cs & Em).
    exists ((mt, r) :: pre), mt', r'. split; [cbn; rewrite El; reflexivity|].
    exists xm, (fs :: l). split; [exact Cf|]. split; [cbn; rewrite Ci, Cs; reflexivity|].
    rewrite Em. rewrite <- app_assoc. reflexivity.
Qed.

End Fold.

(** ** The frame-level effects used below *)
Section Effects.
Context {Q D : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.

Definition rkey (y : xstr) : key * rph * xmsg := (xkey y, rp y, racc y).

Lemma in_rkey (l l' : list xstr) y' : map rkey l' = map rkey l -> In y' l' -> exists y, In y l /\ rkey y = rkey y'.
Proof.
  intros E H. assert (Hm : In (rkey y') (map rkey l)) by (rewrite <- E; apply in_map; exact H).
  apply in_map_iff in Hm as (y & Ey & Hy). exists y. auto.
Qed.

Lemma rkey_xset l x y' y : xfind l x = Some y -> rkey y' = rkey y ->
  forall z, In z (xset l x y') -> exists z0, In z0 l /\ rkey z0 = rkey z.
Proof.
  intros F R z Hz. apply in_xset in Hz as [->|(Hz & _)].
  - exists y. split; [exact (proj1 (xfind_in _ _ _ F))|exact (eq_sym R)].
  - exists z. auto.
Qed.

(** One frame sent: the connection's queue grows by the frame, its
    decoder side is unchanged; other connections, slots and the
    receiver's message states are unchanged. *)
Lemma xsend_eff (s : xstate Q D) k f s' l : xsend lim s k f = Some (s', l) ->
  exists sl xc st', slot_at (fl s) k = Some sl /\ slive sl = true /\ nth_error (xcs s) k = Some xc /\
    In (k, sgen sl, xsid f) (map xkey (xss s)) /\
    xcs s' = set_nth k (mkXC (wq xc ++ [f]) st' (ropen xc) (rdec xc)) (xcs s) /\
    (forall j, option_map gl (slot_at (fl s') j) = option_map gl (slot_at (fl s) j)) /\
    map xkey (xss s') = map xkey (xss s) /\
    (forall z, In z (xss s') -> exists z0, In z0 (xss s) /\ rkey z0 = rkey z).
Proof.
  unfold xsend. intros Xs.
  destruct (slot_at (fl s) k) as [sl|] eqn:Sl; [|discriminate].
  destruct (nth_error (xcs s) k) as [xc|] eqn:X; [|discriminate].
  destruct (xfind (xss s) (k, sgen sl, xsid f)) as [y|] eqn:Fy; [|discriminate].
  destruct (H2Frame.cont_step (sopen xc) (xwire f)) as [st'|]; [|discriminate].
  destruct (sauto (ssp y) f) as [p'|]; [|discriminate].
  destruct (slive sl) eqn:Lv; [|discriminate]. destruct (sendable (base (fl s)) (k, sgen sl, xsid f)); [|discriminate].
  destruct (frun lim (fl s) (send_fes k f)) as [(fl', ls)|] eqn:Fr; [|discriminate].
  injection Xs as <- _. cbn [xss fl xcs]. destruct (xfind_in _ _ _ Fy) as (Iy & Ky).
  exists sl, xc, st'. split; [reflexivity|]. split; [exact Lv|]. split; [reflexivity|].
  split; [rewrite <- Ky; apply in_map; exact Iy|]. split; [reflexivity|]. split.
  - intros j. exact (sm_slot _ _ _ _ (send_fes_same lim _ _ _ _ _ Fr) j).
  - split; [apply xset_keys; cbn; exact Ky|]. apply (rkey_xset _ _ _ y Fy). unfold rkey. cbn. rewrite Ky. reflexivity.
Qed.

(** One frame received, of the canonical shape the replay accepts: the
    decoder moves to the replay's next state; only the stream the frame
    belongs to changes, by the replay's event (or becomes malformed). *)
Lemma xrecv_eff (s : xstate Q D) k s' l xc dend EV : nth_error (xcs s) k = Some xc ->
  rpc dec (rdec xc) (wq xc) = Some (dend, EV) -> xrecv lim d0 dec info s k = Some (s', l) ->
  exists sl f rest d1 ev EV' y, slot_at (fl s) k = Some sl /\ slive sl = true /\ wq xc = f :: rest /\
    EV = (xsid f, ev) :: EV' /\ rpc dec d1 rest = Some (dend, EV') /\
    xfind (xss s) (k, sgen sl, xsid f) = Some y /\
    xcs s' = set_nth k (mkXC rest (sopen xc) None d1) (xcs s) /\
    (forall j, option_map gl (slot_at (fl s') j) = option_map gl (slot_at (fl s) j)) /\
    map xkey (xss s') = map xkey (xss s) /\
    (forall z, In z (xss s') -> (exists z0, In z0 (xss s) /\ rkey z0 = rkey z /\ xkey z <> (k, sgen sl, xsid f)) \/
        (xkey z = xkey y /\ (rp z = RBad \/ (rp z, racc z) = mev info (rp y, racc y) ev))).
Proof.
  intros X Hr Xs. unfold xrecv in Xs. destruct (slot_at (fl s) k) as [sl|] eqn:Sl; [|discriminate].
  rewrite X in Xs. destruct (wq xc) as [|f rest] eqn:Wq; [discriminate|].
  destruct (xfind (xss s) (k, sgen sl, xsid f)) as [y|] eqn:Fy; [|discriminate].
  destruct (H2Frame.cont_step (rst xc) (xwire f)) as [st1|]; [|discriminate].
  destruct (slive sl) eqn:Lv; [|discriminate].
  destruct (xfind_in _ _ _ Fy) as (Iy & Ky).
  cbn in Hr. destruct (xk f) as [raw eh es pd|fr eh|b es pd] eqn:K; [destruct eh| |]; try discriminate.
  - destruct (dec (rdec xc) raw) as [(d1, fs)|] eqn:Dc; [|discriminate].
    destruct (rpc dec d1 rest) as [(d2, L)|] eqn:R; [|discriminate]. injection Hr as <- <-.
    assert (Rn : rnext xc f = (None, Some (es, raw))) by (unfold rnext; rewrite K; reflexivity).
    destruct (rout dec info (is_late (base (fl s)) (k, sgen sl, xsid f)) k xc y f) as [fes ro' d' r' m' dl ml blk|raw'] eqn:Ro.
    2: { unfold rout in Ro. rewrite K, Rn, Dc in Ro. destruct (is_late _ _); [discriminate|].
         destruct (on_block info k (xsid f) y es fs) as [[[[? ?] ?] ?] ?]; discriminate. }
    destruct (frun lim (fl s) fes) as [(fl', ls)|] eqn:Fr; [|discriminate]. injection Xs as <- _. cbn [xss fl xcs].
    assert (Hro : ro' = None /\ d' = d1 /\ (r' = RBad \/ (r', m') = mblock info (rp y, racc y) es fs)).
    { unfold rout in Ro. rewrite K, Rn, Dc in Ro. destruct (is_late _ _).
      - injection Ro as _ <- <- <- _ _ _ _. auto.
      - pose proof (@on_block_mblock Q info k (xsid f) y es fs) as Ob.
        destruct (on_block info k (xsid f) y es fs) as [[[[fes0 r0] m0] dl0] ml0].
        injection Ro as _ <- <- <- <- _ _ _. auto. }
    destruct Hro as (-> & -> & Hm).
    exists sl, f, rest, d1, (DBlk es fs), L, y. repeat split; auto.
    + intros j. apply (sm_slot k (fun l => if isdata f then tl l else l)). eapply rout_same; [exact Ro|exact Fr].
    + apply xset_keys. cbn. exact Ky.
    + intros z Hz. apply in_xset in Hz as [->|(Hz & Nk)].
      * right. cbn. split; [reflexivity|]. destruct Hm as [->|Hm]; [left; reflexivity|right; exact Hm].
      * left. exists z. auto.
  - destruct (rpc dec (rdec xc) rest) as [(d2, L)|] eqn:R; [|discriminate]. injection Hr as <- <-.
    assert (Rn : fst (rnext xc f) = None) by (unfold rnext; rewrite K; reflexivity).
    destruct (rout dec info (is_late (base (fl s)) (k, sgen sl, xsid f)) k xc y f) as [fes ro' d' r' m' dl ml blk|raw'] eqn:Ro.
    2: { unfold rout in Ro. rewrite K in Ro. destruct (is_late _ _); [discriminate|].
         destruct (on_data k (xsid f) y b es) as [[[[? ?] ?] ?] ?]; discriminate. }
    destruct (frun lim (fl s) fes) as [(fl', ls)|] eqn:Fr; [|discriminate]. injection Xs as <- _. cbn [xss fl xcs].
    assert (Hro : ro' = None /\ d' = rdec xc /\ (r' = RBad \/ (r', m') = mdata (rp y, racc y) es b)).
    { unfold rout in Ro. rewrite K in Ro. destruct (is_late _ _).
      - injection Ro as _ <- <- <- _ _ _ _. auto.
      - pose proof (@on_data_mdata Q k (xsid f) y b es) as Od.
        destruct (on_data k (xsid f) y b es) as [[[[fes0 r0] m0] dl0] ml0].
        injection Ro as _ <- <- <- <- _ _ _. auto. }
    destruct Hro as (-> & -> & Hm).
    exists sl, f, rest, (rdec xc), (DDat es b), L, y. repeat split; auto.
    + intros j. apply (sm_slot k (fun l => if isdata f then tl l else l)). eapply rout_same; [exact Ro|exact Fr].
    + apply xset_keys. cbn. exact Ky.
    + intros z Hz. apply in_xset in Hz as [->|(Hz & Nk)].
      * right. cbn. split; [reflexivity|]. destruct Hm as [->|Hm]; [left; reflexivity|right; exact Hm].
      * left. exists z. auto.
Qed.

Lemma xrecv_pre (s : xstate Q D) k s' l : xrecv lim d0 dec info s k = Some (s', l) ->
  exists sl xc, slot_at (fl s) k = Some sl /\ slive sl = true /\ nth_error (xcs s) k = Some xc.
Proof.
  unfold xrecv. destruct (slot_at (fl s) k) as [sl|]; [|discriminate]. destruct (nth_error (xcs s) k) as [xc|]; [|discriminate].
  destruct (wq xc) as [|f rest]; [discriminate|]. destruct (xfind _ _); [|discriminate].
  destruct (H2Frame.cont_step _ _); [|discriminate]. destruct (slive sl) eqn:Lv; [|discriminate]. intros _. exists sl, xc. auto.
Qed.

Lemma xnew_resets (s : xstate Q D) e0 k : resets e0 k = true -> xnew s e0 = [].
Proof. destruct e0 as [[[]| | | | |]| | | | | |]; cbn; try reflexivity; discriminate. Qed.

Lemma xnew_key (s : xstate Q D) e0 y : In y (xnew s e0) -> rp y = RHead /\ racc y = m0.
Proof.
  unfold xnew. intros Hy. repeat match type of Hy with context[match ?x with _ => _ end] => destruct x end;
    try (destruct Hy as [<-|[]]; split; reflexivity); destruct Hy.
Qed.

Lemma xrecv_key (s : xstate Q D) k s' l x m : xrecv lim d0 dec info s k = Some (s', l) -> xdel l = Some (x, m) ->
  exists sl xc f rest, slot_at (fl s) k = Some sl /\ nth_error (xcs s) k = Some xc /\ wq xc = f :: rest /\ x = (k, sgen sl, xsid f).
Proof.
  intros H Dl. unfold xrecv in H. destruct (slot_at (fl s) k) as [sl|] eqn:Sl; [|discriminate].
  destruct (nth_error (xcs s) k) as [xc|] eqn:Xc; [|discriminate]. destruct (wq xc) as [|f rest] eqn:Wq; [discriminate|].
  destruct (xfind (xss s) (k, sgen sl, xsid f)) as [y|] eqn:Fy; [|discriminate].
  destruct (H2Frame.cont_step (rst xc) (xwire f)); [|discriminate]. destruct (slive sl) eqn:Lv; [|discriminate].
  destruct (rout _ _ _ k xc y f) as [fes ro' d' r' m' dl ml blk|raw].
  - destruct (frun lim (fl s) fes) as [(fl', ls)|]; [|discriminate]. injection H as <- <-. cbn [xdel] in *.
    destruct dl; [|discriminate]. injection Dl as <- _. exists sl, xc, f, rest. auto.
  - destruct (frun lim (fl s) [FT (TDrop k)]) as [(fl', ls)|]; [|discriminate]. injection H as _ <-. discriminate Dl.
Qed.

Lemma rpc_nosid (d : D) F d' L sid : rpc dec d F = Some (d', L) -> filter (fun f => Nat.eqb (xsid f) sid) F = [] ->
  filter (fun a => Nat.eqb (fst a) sid) L = [].
Proof.
  intros R. pose proof (rpc_sids dec d F d' L R) as Ms. clear R. revert F Ms.
  induction L as [|a L IH]; intros [|f F] Ms Fl; cbn in Ms |- *; try discriminate; [reflexivity|].
  injection Ms as Ma Ms. cbn in Fl. rewrite Ma. destruct (Nat.eqb (xsid f) sid); [discriminate|]. exact (IH F Ms Fl).
Qed.

End Effects.

(** ** INV211: the synchronisation invariant on ES240's frame state *)
Section Sync.
Context {Q D Ex : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable en0 : Ex.
Variable Sy : Ex -> D -> Prop.
Hypothesis sy_init : Sy en0 d0.

Definition sidf (sid : nat) (a : nat * dev) : bool := Nat.eqb (fst a) sid.

(** For every live connection (slot [k], generation [g]):
    - ES322: replaying the frames in flight from the decoder state
      succeeds and ends in a state corresponding to the encoder state of
      [(k, g)] ([Replay(D_recv, Q_pending) ~ E_send]);
    - INV213, INV215: per stream: what the receiver has folded so far,
      followed by the replayed events of the stream's frames still in
      flight, in connection order, is the plan [pl] of the stream;
    - INV217: the encoder state of a slot and generation with no stream
      yet is the initial one;
    a stream has a plan only once it exists. *)
Record CSync (pl : key -> list dev) (en : nat -> nat -> Ex) (s : xstate Q D) : Prop := {
  cs_conn : forall k sl xc, slot_at (fl s) k = Some sl -> slive sl = true -> nth_error (xcs s) k = Some xc ->
    exists dend EV, rpc dec (rdec xc) (wq xc) = Some (dend, EV) /\ Sy (en k (sgen sl)) dend /\
      forall y, In y (xss s) -> kslot (xkey y) = k -> kgen (xkey y) = sgen sl -> rp y <> RBad ->
        exists Eg, mfold info s0 Eg = (rp y, racc y) /\ Eg ++ map snd (filter (sidf (ksid (xkey y))) EV) = pl (xkey y);
  cs_fresh : forall k g, (forall y, In y (xss s) -> kslot (xkey y) = k -> kgen (xkey y) = g -> False) -> en k g = en0;
  cs_plan : forall x, pl x <> [] -> In x (map xkey (xss s)) }.

(** ES323 *)
Theorem csync_init (s : xstate Q D) : ESFrame.XInit d0 s -> CSync (fun _ => []) (fun _ _ => en0) s.
Proof.
  intros (_ & Xc & Xs). split.
  - intros k sl xc _ _ X. rewrite Xc, nth_error_map in X.
    destruct (nth_error (fcs (fl s)) k); cbn in X; [injection X as <-|discriminate].
    exists d0, []. cbn. split; [reflexivity|]. split; [exact sy_init|]. intros y Hy. rewrite Xs in Hy. destruct Hy.
  - reflexivity.
  - intros x N. exfalso. exact (N eq_refl).
Qed.

Lemma gl_eq sl sl' : option_map gl (Some sl') = option_map gl (Some sl) -> sgen sl' = sgen sl /\ slive sl' = slive sl.
Proof. unfold gl. cbn. intros H. injection H as G L. auto. Qed.

Lemma keys_fresh (l l' : list xstr) k g : map xkey l' = map xkey l ->
  (forall y, In y l' -> kslot (xkey y) = k -> kgen (xkey y) = g -> False) ->
  (forall y, In y l -> kslot (xkey y) = k -> kgen (xkey y) = g -> False).
Proof.
  intros Ks H y Hy K G. assert (Hk : In (xkey y) (map xkey l')) by (rewrite Ks; apply in_map; exact Hy).
  apply in_map_iff in Hk as (y' & Ey & Hy'). apply (H y' Hy'); rewrite Ey; assumption.
Qed.

Lemma sid_other (x z : key) k g : kslot z = k -> kgen z = g -> z <> (k, g, ksid x) -> Nat.eqb (ksid x) (ksid z) = false.
Proof.
  intros K G N. apply Nat.eqb_neq. intros E. apply N. rewrite (key_split z), K, G, E. reflexivity.
Qed.

(** ES325, ES326, INV216: a frame received keeps the invariant: the
    decoder, shared by the streams of the connection, moves along the
    replay; the stream the frame belongs to folds the replayed event, the
    other streams keep theirs; a block the decoder rejects resets the
    connection to the fresh decoder with nothing in flight. *)
Theorem csync_recv pl en (s : xstate Q D) k s' l : CSync pl en s -> xrecv lim d0 dec info s k = Some (s', l) -> CSync pl en s'.
Proof.
  intros Cs H. destruct (xrecv_pre lim d0 dec info s k s' l H) as (sl & xc & S & L & X).
  destruct (cs_conn _ _ _ Cs k sl xc S L X) as (dend & EV & R & Sye & Str).
  destruct (xrecv_eff lim d0 dec info s k s' l xc dend EV X R H)
    as (sl1 & f & rest & d1 & ev & EV' & y & S1 & _ & Wq & Ev & R' & Fy & Xc & Gl & Ks & Zs).
  rewrite S in S1. injection S1 as <-. destruct (xfind_in _ _ _ Fy) as (Iy & Ky). split.
  - intros j slj xcj Sj Lj Xj. pose proof (Gl j) as G. rewrite Sj in G.
    destruct (slot_at (fl s) j) as [slj0|] eqn:Sj0; [|discriminate]. destruct (gl_eq _ _ G) as (Gj & Lj0).
    destruct (Nat.eq_dec j k) as [->|Nj].
    + rewrite Xc, (set_nth_eq _ _ _ _ X) in Xj. injection Xj as <-. cbn [wq rdec]. rewrite S in Sj0. injection Sj0 as <-.
      exists dend, EV'. split; [exact R'|]. split; [rewrite Gj; exact Sye|].
      intros z Hz Kz Gz Nb. rewrite Gj in Gz. destruct (Zs z Hz) as [(z0 & Iz0 & Rk & Nk)|(Kzy & Hm)].
      * unfold rkey in Rk. injection Rk as Rk1 Rk2 Rk3.
        destruct (Str z0 Iz0 ltac:(rewrite Rk1; exact Kz) ltac:(rewrite Rk1; exact Gz) ltac:(rewrite Rk2; exact Nb)) as (Eg & Mf & Pl).
        exists Eg. rewrite <- Rk2, <- Rk3, <- Rk1. split; [exact Mf|]. rewrite <- Pl, Ev. cbn [filter].
        assert (Hs : sidf (ksid (xkey z0)) (xsid f, ev) = false).
        { unfold sidf. cbn [fst]. rewrite Rk1. exact (sid_other (k, sgen sl, xsid f) (xkey z) k (sgen sl) Kz Gz Nk). }
        rewrite Hs. reflexivity.
      * assert (Ny : rp y <> RBad).
        { intros Eb. destruct Hm as [Hm|Hm]; [exact (Nb Hm)|]. rewrite Eb in Hm.
          destruct ev as [es fs|es b]; cbn in Hm; injection Hm as Hm _; exact (Nb Hm). }
        destruct Hm as [Hm|Hm]; [exfalso; exact (Nb Hm)|].
        destruct (Str y Iy ltac:(rewrite Ky; reflexivity) ltac:(rewrite Ky; reflexivity) Ny) as (Eg & Mf & Pl).
        exists (Eg ++ [ev]). split.
        -- rewrite mfold_app, Mf. cbn. symmetry. exact Hm.
        -- rewrite <- app_assoc. rewrite Kzy, <- Pl, Ev. cbn [filter].
           assert (Hs : sidf (ksid (xkey y)) (xsid f, ev) = true) by (unfold sidf; cbn [fst]; rewrite Ky; apply Nat.eqb_refl).
           rewrite Hs. reflexivity.
    + rewrite Xc, set_nth_neq in Xj by congruence. rewrite Lj0 in Lj.
      destruct (cs_conn _ _ _ Cs j slj0 xcj Sj0 Lj Xj) as (dj & EVj & Rj & Syj & Strj).
      exists dj, EVj. split; [exact Rj|]. split; [rewrite Gj; exact Syj|].
      intros z Hz Kz Gz Nb. rewrite Gj in Gz. destruct (Zs z Hz) as [(z0 & Iz0 & Rk & Nk)|(Kzy & _)].
      * unfold rkey in Rk. injection Rk as Rk1 Rk2 Rk3. rewrite <- Rk1, <- Rk2, <- Rk3.
        apply Strj; [exact Iz0|rewrite Rk1; exact Kz|rewrite Rk1; exact Gz|rewrite Rk2; exact Nb].
      * exfalso. apply Nj. rewrite <- Kz, Kzy, Ky. reflexivity.
  - intros k0 g H0. apply (cs_fresh _ _ _ Cs). exact (keys_fresh _ _ k0 g Ks H0).
  - intros x N. rewrite Ks. exact (cs_plan _ _ _ Cs x N).
Qed.

(** ES327, INV216, INV217: a lifted event (open, close, drop, start,
    reset, GOAWAY, ...) keeps the invariant.  A new generation of a slot starts with the
    fresh decoder and the initial encoder state, and no stream; a new
    stream has no plan and nothing in flight. *)
Theorem csync_lift pl en (s : xstate Q D) e0 b l : INVFrame.XInv lim s -> lift_ok s e0 = true ->
  fstep lim (fl s) e0 = Some (b, l) -> NoDup (map xkey (xss s ++ xnew s e0)) -> CSync pl en s ->
  CSync pl en (mkXst b (lift_xcs d0 s e0) (xss s ++ xnew s e0)).
Proof.
  intros I Ok F Nd Cs.
  assert (N1 : forall k sid n r fin, e0 <> FSend k sid n r fin) by (intros; intros ->; discriminate).
  assert (N2 : forall k, e0 <> FRecv k) by (intros; intros ->; discriminate).
  destruct (lift_slot lim _ _ _ _ (xi_f _ _ I) F N1 N2) as (_ & Back & Sl). split; cbn [fl xcs xss].
  - intros j slj xcj Sj Lj Xj. destruct (Back j slj Sj) as (sl0 & S0). destruct (Sl j sl0 S0) as (slj' & Sj' & Cse).
    rewrite Sj in Sj'. injection Sj' as <-. rewrite lift_xcs_nth in Xj.
    destruct Cse as [(Rs & _ & [Dd|(_ & Gn)])|(Rs & Gn & Lv & _)]; [rewrite Lj in Dd; discriminate| |].
    + rewrite Rs in Xj. destruct (nth_error (xcs s) j); [|discriminate]. injection Xj as <-. cbn.
      assert (Fr : en j (sgen slj) = en0).
      { apply (cs_fresh _ _ _ Cs). intros y Hy K G. destruct (xinv_gen lim s y I Hy) as (sl1 & S1 & Le).
        rewrite K, S0 in S1. injection S1 as <-. lia. }
      exists d0, []. split; [reflexivity|]. split; [rewrite Fr; exact sy_init|].
      intros z Hz Kz Gz _. exfalso. rewrite (xnew_resets s e0 j Rs), app_nil_r in Hz.
      destruct (xinv_gen lim s z I Hz) as (sl1 & S1 & Le). rewrite Kz, S0 in S1. injection S1 as <-. lia.
    + rewrite Rs in Xj. rewrite Lv in Lj. destruct (cs_conn _ _ _ Cs j sl0 xcj S0 Lj Xj) as (dj & EVj & Rj & Syj & Strj).
      exists dj, EVj. split; [exact Rj|]. split; [rewrite Gn; exact Syj|].
      intros z Hz Kz Gz Nb. rewrite Gn in Gz. apply in_app_or in Hz as [Hz|Hz]; [exact (Strj z Hz Kz Gz Nb)|].
      assert (Nold : ~ In (xkey z) (map xkey (xss s))).
      { intros Hin. rewrite map_app in Nd. exact (nodup_app_disj _ _ _ Nd Hin (in_map xkey _ _ Hz)). }
      destruct (xnew_key s e0 z Hz) as (Rh & Ra). exists []. rewrite Rh, Ra. split; [reflexivity|]. cbn [app].
      assert (Pz : pl (xkey z) = []).
      { destruct (pl (xkey z)) as [|a P] eqn:Pe; [reflexivity|]. exfalso. apply Nold. apply (cs_plan _ _ _ Cs). rewrite Pe. discriminate. }
      rewrite Pz. rewrite filter_none; [reflexivity|]. intros a Ha. unfold sidf. apply Nat.eqb_neq. intros Ea.
      assert (Hf : In (fst a) (map xsid (wq xcj))) by (rewrite <- (rpc_sids dec _ _ _ _ Rj); apply in_map; exact Ha).
      apply in_map_iff in Hf as (f & Ef & Hf).
      destruct (sx_own _ _ _ _ _ (xi_slot _ _ I j sl0 xcj S0 Xj) Lj f Hf) as (y0 & Y0).
      destruct (xfind_in _ _ _ Y0) as (Iy0 & Ky0). apply Nold. replace (xkey z) with (xkey y0); [apply in_map; exact Iy0|].
      rewrite Ky0, (key_split (xkey z)), Kz, Gz, <- Ea, <- Ef. reflexivity.
  - intros k0 g H0. apply (cs_fresh _ _ _ Cs). intros y Hy. apply H0. apply in_or_app. left. exact Hy.
  - intros x N. rewrite map_app. apply in_or_app. left. exact (cs_plan _ _ _ Cs x N).
Qed.

End Sync.

(** ** ES324: the proxy's sending, on ES240's state *)
Section Send.
Context {Q D E Ex : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
Variable enc : Ex -> list field -> Ex * bytes.
Variable en0 : Ex.
Variable Sy : Ex -> D -> Prop.
Hypothesis sy_init : Sy en0 d0.
Hypothesis sy_step : forall e d fs, Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d'.

Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).
Local Abbreviation run2 := (ESBi.brun lim d0 dec info qd0 qdec p W2).

Lemma sends_pre (s : bstate Q D E) k f F s' ls : run2 s (sends k (f :: F)) = Some (s', ls) ->
  exists sl xc, slot_at (fl (bx s)) k = Some sl /\ slive sl = true /\ nth_error (xcs (bx s)) k = Some xc /\
    In (k, sgen sl, xsid f) (map xkey (xss (bx s))).
Proof.
  intros Rn.
  unfold sends in Rn. cbn [map ESBi.brun] in Rn.
  destruct (step2 s (BX (XSend k f))) as [(s1, l1)|] eqn:S1; [|discriminate].
  cbn [ESBi.bstep] in S1. unfold bxstep in S1. destruct (bx_ok p s (XSend k f)); [|discriminate].
  destruct (xstep lim d0 dec info (bx s) (XSend k f)) as [(x', l0)|] eqn:Xs; [|discriminate].
  cbn -[xsend] in Xs. destruct (xsend_eff lim _ k f _ _ Xs) as (sl & xc & _ & S & L & X & Ik & _). exists sl, xc. auto.
Qed.

Lemma sends_eff (s : bstate Q D E) k F s' ls : run2 s (sends k F) = Some (s', ls) ->
  forall xc, nth_error (xcs (bx s)) k = Some xc ->
  exists st, nth_error (xcs (bx s')) k = Some (mkXC (wq xc ++ F) st (ropen xc) (rdec xc)) /\
    (forall j, j <> k -> nth_error (xcs (bx s')) j = nth_error (xcs (bx s)) j) /\
    (forall j, option_map gl (slot_at (fl (bx s')) j) = option_map gl (slot_at (fl (bx s)) j)) /\
    map xkey (xss (bx s')) = map xkey (xss (bx s)) /\
    (forall z, In z (xss (bx s')) -> exists z0, In z0 (xss (bx s)) /\ rkey z0 = rkey z).
Proof.
  revert s ls. induction F as [|f F IH]; intros s ls Rn xc X; unfold sends in Rn; cbn [map ESBi.brun] in Rn;
    try fold (sends k F) in Rn.
  - injection Rn as <- _. exists (sopen xc). rewrite app_nil_r. destruct xc as [w so ro dd]. cbn. split; [exact X|].
    split; [auto|]. split; [auto|]. split; [reflexivity|]. intros z Hz. exists z. auto.
  - destruct (step2 s (BX (XSend k f))) as [(s1, l1)|] eqn:S1; [|discriminate].
    destruct (run2 s1 (map (fun f => BX (XSend k f)) F)) as [(s2, ls2)|] eqn:R2; [|discriminate]. injection Rn as <- _.
    cbn [ESBi.bstep] in S1. unfold bxstep in S1. destruct (bx_ok p s (XSend k f)); [|discriminate].
    destruct (xstep lim d0 dec info (bx s) (XSend k f)) as [(x', l0)|] eqn:Xs; [|discriminate]. injection S1 as <- _.
    cbn -[xsend] in Xs. destruct (xsend_eff lim _ k f _ _ Xs) as (sl & xc0' & st1 & S & L & X0 & Ik & Xc & Gl & Ks & Zs).
    rewrite X in X0. injection X0 as <-. cbn [bx] in *.
    assert (X1 : nth_error (xcs x') k = Some (mkXC (wq xc ++ [f]) st1 (ropen xc) (rdec xc))) by (rewrite Xc; exact (set_nth_eq _ _ _ _ X)).
    destruct (IH _ ls2 R2 _ X1) as (st & X2 & Oth & Gl2 & Ks2 & Zs2). cbn [wq ropen rdec] in X2.
    exists st. rewrite <- app_assoc in X2. split; [exact X2|]. split.
    + intros j Nj. rewrite Oth by exact Nj. cbn [bx]. rewrite Xc. apply set_nth_neq. congruence.
    + split; [intros j; rewrite Gl2; apply Gl|]. split; [rewrite Ks2; exact Ks|].
      intros z Hz. destruct (Zs2 z Hz) as (z1 & I1 & R1). destruct (Zs z1 I1) as (z0 & I0 & R0). exists z0. split; [exact I0|congruence].
Qed.

Lemma filter_pair c sid (Ev : list dev) : filter (sidf c) (map (pair sid) Ev) = if Nat.eqb sid c then map (pair sid) Ev else [].
Proof.
  induction Ev as [|e Ev IH]; [destruct (Nat.eqb sid c); reflexivity|]. cbn [map filter].
  change (sidf c (sid, e)) with (Nat.eqb sid c). rewrite IH. destruct (Nat.eqb sid c); reflexivity.
Qed.

Lemma keyeq_same (z x : key) : kslot z = kslot x -> kgen z = kgen x -> keyeq z x = Nat.eqb (ksid x) (ksid z).
Proof.
  intros K G. destruct (keyeq z x) eqn:Ke.
  - apply keyeq_iff in Ke. rewrite Ke. symmetry. apply Nat.eqb_refl.
  - symmetry. apply Nat.eqb_neq. intros Es. assert (z = x) as C by (rewrite (key_split z), (key_split x), K, G, Es; reflexivity).
    rewrite C, (proj2 (keyeq_iff x x) eq_refl) in Ke. discriminate.
Qed.

(** ES324: the frames of one forwarded response, encoded from the
    encoder state of the stream's slot and generation and sent in a row
    with ES240's send step, keep the invariant: the replay extends by the
    planned events, the encoder state of [(k, g)] moves to the encoder's
    next state, the plan of the stream grows by those events. *)
Theorem csync_sends pl en (s : bstate Q D E) x m fn r e' F s' ls :
  CSync dec info en0 Sy pl en (bx s) -> gen_ok s x = true ->
  pframes p Ex enc (ksid x) (en (kslot x) (kgen x)) m fn r = Some (e', F) ->
  run2 s (sends (kslot x) F) = Some (s', ls) ->
  CSync dec info en0 Sy (fun z => pl z ++ (if keyeq z x then pev p m fn r else [])) (updf Ex en (kslot x) (kgen x) e') (bx s').
Proof.
  intros Cs G Pf Rn. destruct (pframes_sid p Ex enc _ _ _ _ _ _ _ Pf) as (Sd & Fn).
  assert (Hpre : exists sl xc, slot_at (fl (bx s)) (kslot x) = Some sl /\ slive sl = true /\
    nth_error (xcs (bx s)) (kslot x) = Some xc /\ In x (map xkey (xss (bx s))) /\ sgen sl = kgen x).
  { destruct F as [|f0 F0]; [exfalso; exact (Fn eq_refl)|].
    destruct (sends_pre s _ f0 F0 s' ls Rn) as (sl & xc & S & L & X & Ik).
    assert (Gx : sgen sl = kgen x) by (unfold gen_ok in G; rewrite S in G; apply Nat.eqb_eq in G; exact G).
    inversion Sd as [|? ? S0 _]; subst. rewrite Gx, S0, <- key_split in Ik. exists sl, xc. auto. }
  destruct Hpre as (sl & xc & S & L & X & Ix & Gx).
  destruct (sends_eff s _ F s' ls Rn xc X) as (st & X' & Oth & Gl & Ks & Zs).
  assert (Up : forall j g, updf Ex en (kslot x) (kgen x) e' j g = if Nat.eqb j (kslot x) && Nat.eqb g (kgen x) then e' else en j g)
    by reflexivity.
  split.
  - intros j slj xcj Sj Lj Xj. pose proof (Gl j) as Gj. rewrite Sj in Gj.
    destruct (slot_at (fl (bx s)) j) as [slj0|] eqn:Sj0; [|discriminate]. destruct (gl_eq _ _ Gj) as (Gn & Lv). rewrite Lv in Lj.
    destruct (Nat.eq_dec j (kslot x)) as [->|Nj].
    + rewrite S in Sj0. injection Sj0 as <-. rewrite X' in Xj. injection Xj as <-. cbn [wq rdec].
      destruct (cs_conn _ _ _ _ _ _ _ Cs (kslot x) sl xc S L X) as (dend & EV & R & Sye & Str).
      rewrite Gx in Sye. destruct (pframes_rpc dec enc Sy sy_step p _ _ _ _ _ _ _ _ Sye Pf) as (d' & R2 & Sy2).
      exists d', (EV ++ map (pair (ksid x)) (pev p m fn r)). rewrite rpc_app, R, R2. split; [reflexivity|].
      split; [rewrite Up, Gn, Gx, !Nat.eqb_refl; exact Sy2|].
      intros z Hz Kz Gz Nb. rewrite Gn, Gx in Gz. destruct (Zs z Hz) as (z0 & Iz0 & Rk). unfold rkey in Rk. injection Rk as Rk1 Rk2 Rk3.
      destruct (Str z0 Iz0 ltac:(rewrite Rk1; exact Kz) ltac:(rewrite Rk1, Gz; exact (eq_sym Gx)) ltac:(rewrite Rk2; exact Nb))
        as (Eg & Mf & Pl).
      exists Eg. rewrite <- Rk1, <- Rk2, <- Rk3. split; [exact Mf|]. rewrite filter_app, map_app, app_assoc, Pl, filter_pair.
      rewrite (keyeq_same (xkey z0) x); [|rewrite Rk1; exact Kz|rewrite Rk1; exact Gz].
      destruct (Nat.eqb (ksid x) (ksid (xkey z0))); [rewrite map_map; cbn; rewrite map_id|]; reflexivity.
    + rewrite Oth in Xj by exact Nj. destruct (cs_conn _ _ _ _ _ _ _ Cs j slj0 xcj Sj0 Lj Xj) as (dj & EVj & Rj & Syj & Strj).
      exists dj, EVj. split; [exact Rj|]. split.
      * rewrite Up. apply Nat.eqb_neq in Nj. rewrite Nj. cbn. rewrite Gn. exact Syj.
      * intros z Hz Kz Gz Nb. rewrite Gn in Gz. destruct (Zs z Hz) as (z0 & Iz0 & Rk). unfold rkey in Rk. injection Rk as Rk1 Rk2 Rk3.
        destruct (Strj z0 Iz0 ltac:(rewrite Rk1; exact Kz) ltac:(rewrite Rk1; exact Gz) ltac:(rewrite Rk2; exact Nb)) as (Eg & Mf & Pl).
        exists Eg. rewrite <- Rk1, <- Rk2, <- Rk3. split; [exact Mf|]. rewrite Pl.
        destruct (keyeq (xkey z0) x) eqn:Kx; [|symmetry; apply app_nil_r]. apply keyeq_iff in Kx. exfalso. apply Nj. rewrite <- Kz, <- Rk1, Kx. reflexivity.
  - intros k0 g H0. rewrite Up. destruct (Nat.eqb k0 (kslot x) && Nat.eqb g (kgen x)) eqn:Kg.
    + exfalso. apply andb_true_iff in Kg as (K1 & K2). apply Nat.eqb_eq in K1, K2.
      rewrite <- Ks in Ix. apply in_map_iff in Ix as (y' & Ey & Iy'). apply (H0 y' Iy'); rewrite Ey; symmetry; assumption.
    + apply (cs_fresh _ _ _ _ _ _ _ Cs). exact (keys_fresh _ _ k0 g Ks H0).
  - intros z N. rewrite Ks. destruct (pl z) as [|a P] eqn:Pz.
    + destruct (keyeq z x) eqn:Kx; [apply keyeq_iff in Kx; rewrite Kx; exact Ix|exfalso; apply N; reflexivity].
    + apply (cs_plan _ _ _ _ _ _ _ Cs). rewrite Pz. discriminate.
Qed.

(** ES325–ES327 on ES240's state: every step other than a response
    frame sent keeps the invariant (the request direction does not touch
    the response direction's decoders). *)
Theorem csync_step2 pl en (s : bstate Q D E) e s' l : step2 s e = Some (s', l) -> (forall k f, e <> BX (XSend k f)) ->
  INVFrame.XInv lim (bx s) -> CSync dec info en0 Sy pl en (bx s) -> CSync dec info en0 Sy pl en (bx s').
Proof.
  intros H Ns I Cs. destruct e as [e0|k f|k|k o n|k].
  - cbn [ESBi.bstep] in H. unfold bxstep in H. destruct (bx_ok p s e0); [|discriminate].
    destruct (xstep lim d0 dec info (bx s) e0) as [(x', l0)|] eqn:Xs; [|discriminate]. injection H as <- _. cbn [bx].
    pose proof (xinv_step lim d0 dec info _ _ _ _ I Xs) as I'.
    destruct e0 as [f0|k f|k]; cbn -[fstep xrecv] in Xs.
    + destruct (lift_ok (bx s) f0) eqn:Ok; [|discriminate]. destruct (fstep lim (fl (bx s)) f0) as [(fl', l1)|] eqn:F; [|discriminate].
      injection Xs as <- _. apply (csync_lift lim d0 dec info en0 Sy sy_init pl en (bx s) f0 fl' l1); auto.
      exact (xinv_nodup lim _ I').
    + exfalso. exact (Ns k f eq_refl).
    + exact (csync_recv lim d0 dec info en0 Sy pl en _ k x' l0 Cs Xs).
  - cbn [ESBi.bstep] in H. unfold qsend in H.
    repeat match type of H with
           | context[match ?x with _ => _ end] => destruct x; try discriminate
           end; injection H as <- _; exact Cs.
  - cbn [ESBi.bstep] in H. unfold qrecv in H.
    repeat match type of H with
           | context[match ?x with _ => _ end] => destruct x; try discriminate
           end; injection H as <- _; exact Cs.
  - cbn [ESBi.bstep] in H. unfold qupd in H.
    repeat match type of H with
           | context[match ?x with _ => _ end] => destruct x; try discriminate
           end; injection H as <- _; exact Cs.
  - cbn [ESBi.bstep] in H. unfold qarr in H.
    repeat match type of H with
           | context[match ?x with _ => _ end] => destruct x; try discriminate
           end; injection H as <- _; exact Cs.
Qed.

End Send.

(** ** ES330 (source-independent part): a validated delivery folds the
    stream's whole plan *)
Section Deliv.
Context {Q D E Ex : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
Variable en0 : Ex.
Variable Sy : Ex -> D -> Prop.

Lemma mfold_snoc1 st Es ev : mfold info st (Es ++ [ev]) = mev info (mfold info st Es) ev.
Proof. unfold mfold. rewrite fold_left_app. reflexivity. Qed.

(** Whatever the plan [pl] is, if the codec is in sync for it, the
    message the client validates and delivers on [x] is the receiver's
    fold over [x]'s whole plan; it is valid for the stream's verified
    method. *)
Theorem deliv_plan pl en (s : bstate Q D E) e2 s' l x mt M : INVBi.BInv lim p W2 s -> CSync dec info en0 Sy pl en (bx s) ->
  ESBi.bstep lim d0 dec info qd0 qdec p W2 s e2 = Some (s', l) -> bresp l = Some (x, mt, M) ->
  mfold info s0 (pl x) = (RDone, M) /\ RespValid p mt M /\ qmeth_at p (bqs s) x = Some mt.
Proof.
  intros Bi Cs S2 Br.
  destruct (bresp_sound lim d0 dec info qd0 qdec p W2 _ _ _ _ x mt M Bi S2 Br) as (e0 & l0 & g & -> & _ & Xs & Dl & V & Qm & _).
  split; [|split; [exact V|exact Qm]].
  destruct (xstep_del lim d0 dec info _ _ _ _ x M Xs Dl) as (k & Hr).
  pose proof (bi_x lim p W2 _ Bi) as Xi.
  destruct (xrecv_key lim d0 dec info _ k _ l0 x M Hr Dl) as (sl & xc & f & rest & Sk & Xc & Wq & Ex0).
  destruct (xrecv_pre lim d0 dec info _ k _ l0 Hr) as (sl1 & xc1 & Sk1 & Lv & Xc1).
  rewrite Sk in Sk1. injection Sk1 as <-. rewrite Xc in Xc1. injection Xc1 as <-.
  destruct (cs_conn _ _ _ _ _ _ _ Cs k sl xc Sk Lv Xc) as (dend & EV & Rp & _ & St).
  destruct (xrecv_eff lim d0 dec info _ k _ l0 xc dend EV Xc Rp Hr)
    as (sl2 & f2 & rest2 & d1 & ev & EV' & y & Sk2 & _ & Wq2 & EVe & Rp' & Fy & Xcs' & _ & _ & Zs).
  rewrite Sk in Sk2. injection Sk2 as <-. rewrite Wq in Wq2. injection Wq2 as <- <-.
  assert (Vd : vdel p (fun _ => mt) l0 = Some (x, M)) by (apply vdel_iff; split; [exact Dl|exact V]).
  destruct (es228_step lim d0 dec info p (fun _ => mt) _ k _ l0 x M Xi Hr Vd)
    as (_ & _ & sl3 & xc3 & z & r0 & _ & _ & Xc3 & Fz & Rz & Az & _ & _ & Wf & _).
  rewrite Xcs', (set_nth_eq _ _ _ _ Xc) in Xc3. injection Xc3 as <-. cbn [wq] in Wf.
  assert (Wf' : filter (sidf (ksid x)) EV' = []) by exact (rpc_nosid dec _ _ _ _ (ksid x) Rp' Wf).
  destruct (xfind_in _ _ _ Fz) as (Iz & Kz). destruct (xfind_in _ _ _ Fy) as (Iy & Ky).
  destruct (Zs z Iz) as [(z0 & _ & _ & Nk)|(Kzy & [Bz|Mz])].
  { exfalso. apply Nk. rewrite Kz. exact Ex0. }
  { rewrite Rz in Bz. discriminate Bz. }
  assert (Nb : rp y <> RBad).
  { intros Bd. destruct (mfold_bad info (racc y) [ev]) as (m' & B1). unfold mfold in B1. cbn [fold_left] in B1.
    rewrite <- Bd in B1. rewrite B1, Rz in Mz. congruence. }

  destruct (St y Iy ltac:(rewrite Ky; reflexivity) ltac:(rewrite Ky; reflexivity) Nb) as (Eg & Mg & Pl).
  rewrite EVe in Pl. rewrite Ky, <- Ex0 in Pl. cbn [filter] in Pl.
  assert (Hs : sidf (ksid x) (xsid f, ev) = true) by (unfold sidf; rewrite Ex0; apply Nat.eqb_refl).
  rewrite Hs, Wf' in Pl. cbn [map] in Pl.
  { rewrite <- Pl, mfold_snoc1. unfold s0, m0 in Mg |- *. rewrite Mg. cbn [snd]. rewrite <- Mz, Rz, Az. reflexivity. }
Qed.

End Deliv.

(** ** INV211–INV220 on the joint model with actual sending *)
Section Joint.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
Variable t : tprofile.
Variables (A Wr Q' : Type) (wb : Wr -> list A) (P : Wr -> Prop) (mr : mreader Q' A).
Variable fwd : request -> Wr.
Variable N : nat.
Variable Rsp : Type.
Variable fin : Rsp -> bool.
Variables (B Ctx : Type) (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
Variables (qctx : Q' -> Ctx) (lctx : request -> Ctx).
Variable rof : Rsp -> Response.response.
Variable Ex : Type.
Variable enc : Ex -> list field -> Ex * bytes.
Variable en0 : Ex.
(** ES321: the codec contract.  [Sy e d]: the encoder state [e]
    corresponds to the decoder state [d]; initially they correspond;
    a field block encoded from corresponding states decodes to the same
    fields and leaves corresponding states.  No equality of states is
    assumed: the encoder runs ahead of the decoder by the blocks in
    flight. *)
Variable Sy : Ex -> D -> Prop.
Hypothesis sy_init : Sy en0 d0.
Hypothesis sy_step : forall e d fs, Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d'.

Local Abbreviation xst := (@ESXJoint.xst Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation XS := (@ESXJoint.XS Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xh2 := (@ESXJoint.xh2 Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xh1 := (@ESXJoint.xh1 Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xmap := (@ESXJoint.xmap Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation vdl := (fun J : xst => v_dl A Wr Q' request Rsp (f_v A Wr Q' request Rsp (b_f A Wr Q' request Rsp B Ctx (xh1 J)))).
Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).
Local Abbreviation yrsx := (@yrs Q D E A Wr Q' Rsp B Ctx Ex).
Local Abbreviation yj := (@yj Q D E A Wr Q' Rsp B Ctx Ex).
Local Abbreviation yrt := (@yrt Q D E A Wr Q' Rsp B Ctx Ex).
Local Abbreviation yen := (@yen Q D E A Wr Q' Rsp B Ctx Ex).
Local Abbreviation YRx := (YR lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc en0).
Local Abbreviation YStepx := (YStep lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc).
Local Abbreviation yinvr := (yinv_reach lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc en0).
Local Abbreviation XH2 := (x_h2 lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation XSTP := (xstep_prefix lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).

(** ** The plan of a stream *)

(** The forwarded responses sent to [x], in order: their position, the
    back-end response and the original request. *)
Fixpoint itx_from (J : xst) (x : key) (n : nat) (rt : list (key * option (list xframe))) : list (nat * dlv Rsp * H2Msg.h2req) :=
  match rt with
  | [] => []
  | (x', Some _) :: rt' =>
      (if keyeq x' x then
         match nth_error (vdl J) n with
         | Some d => match nth_error (xmap J) (d_cl Rsp d) with Some (_, q) => [(n, d, q)] | None => [] end
         | None => []
         end
       else []) ++ itx_from J x (S n) rt'
  | (_, None) :: rt' => itx_from J x (S n) rt'
  end.

Definition itx (J : xst) (rt : list (key * option (list xframe))) (x : key) := itx_from J x 0 rt.

Definition ipev (i : nat * dlv Rsp * H2Msg.h2req) : list dev :=
  let '(_, d, q) := i in pev p (H2Msg.q_method q) (d_fin Rsp d) (rof (d_rsp Rsp d)).

(** INV212: the plan of stream [x]: the events of the forwarded responses
    sent to [x], in order.  Every block in it was encoded once, for that
    response. *)
Definition planx (J : xst) (rt : list (key * option (list xframe))) (x : key) : list dev := concat (map ipev (itx J rt x)).

Lemma itx_from_app J x n rt e :
  itx_from J x n (rt ++ [e]) = itx_from J x n rt ++ itx_from J x (n + length rt) [e].
Proof.
  revert n. induction rt as [|[x' [F|]] rt IH]; intros n; cbn [app itx_from length].
  - rewrite Nat.add_0_r. destruct e as [x' [F|]]; cbn; [rewrite app_nil_r|]; reflexivity.
  - rewrite IH, app_assoc, Nat.add_succ_r. reflexivity.
  - rewrite IH, Nat.add_succ_r. reflexivity.
Qed.

Lemma itx_from_eq J J' x n rt : vdl J' = vdl J -> xmap J' = xmap J -> itx_from J' x n rt = itx_from J x n rt.
Proof.
  intros Hv Hm. revert n. induction rt as [|[x' [F|]] rt IH]; intros n; cbn [itx_from]; [reflexivity| |exact (IH (S n))].
  rewrite Hv, Hm, IH. reflexivity.
Qed.

Lemma itx_from_ext J J' x n rt :
  (forall i d, n <= i -> nth_error (vdl J) i = Some d -> nth_error (vdl J') i = Some d) ->
  (forall i x0 F, nth_error rt i = Some (x0, Some F) -> exists d q, nth_error (vdl J) (n + i) = Some d /\
      nth_error (xmap J) (d_cl Rsp d) = Some (x0, q)) ->
  (exists l, xmap J' = xmap J ++ l) ->
  itx_from J' x n rt = itx_from J x n rt.
Proof.
  intros Hv. revert n Hv. induction rt as [|[x' [F|]] rt IH]; intros n Hv He (l & Xm); cbn [itx_from]; [reflexivity| |].
  - destruct (He 0 x' F eq_refl) as (d & q & Ed & Eq). rewrite Nat.add_0_r in Ed.
    rewrite (Hv n d (le_n n) Ed), Ed, Xm, (nth_app_l _ _ _ _ Eq), Eq. f_equal.
    apply IH; [intros i d' Le; apply Hv; lia| |exists l; exact Xm].
    intros i x0 F0 Ei. destruct (He (S i) x0 F0 Ei) as (d1 & q1 & E1 & E2). exists d1, q1. replace (S n + i) with (n + S i) by lia. auto.
  - apply IH; [intros i d' Le; apply Hv; lia| |exists l; exact Xm].
    intros i x0 F0 Ei. destruct (He (S i) x0 F0 Ei) as (d1 & q1 & E1 & E2). exists d1, q1. replace (S n + i) with (n + S i) by lia. auto.
Qed.

Lemma itx_in J x n rt i : In i (itx_from J x n rt) ->
  exists m F, i = (n + m, snd (fst i), snd i) /\ nth_error rt m = Some (x, Some F) /\ nth_error (vdl J) (n + m) = Some (snd (fst i)) /\
    exists x', nth_error (xmap J) (d_cl Rsp (snd (fst i))) = Some (x', snd i).
Proof.
  revert n. induction rt as [|[x' [F|]] rt IH]; intros n Hi; cbn [itx_from] in Hi; [destruct Hi| |].
  - apply in_app_or in Hi as [Hi|Hi].
    + destruct (keyeq x' x) eqn:K; [|destruct Hi]. apply keyeq_iff in K. subst x'.
      destruct (nth_error (vdl J) n) as [d|] eqn:Ed; [|destruct Hi].
      destruct (nth_error (xmap J) (d_cl Rsp d)) as [(x1, q)|] eqn:Eq; [|destruct Hi].
      destruct Hi as [<-|[]]. exists 0, F. rewrite Nat.add_0_r. cbn. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Ed|]. exists x1. exact Eq.
    + destruct (IH (S n) Hi) as (m & F0 & Ei & Em & Ed & Eq). exists (S m), F0. replace (n + S m) with (S n + m) by lia. auto.
  - destruct (IH (S n) Hi) as (m & F0 & Ei & Em & Ed & Eq). exists (S m), F0. replace (n + S m) with (S n + m) by lia. auto.
Qed.

Lemma csync_ext pl1 pl2 en (s : xstate Q D) : (forall x, pl1 x = pl2 x) ->
  CSync dec info en0 Sy pl1 en s -> CSync dec info en0 Sy pl2 en s.
Proof.
  intros Ep [Cn Fr Pl]. split; [|exact Fr|intros x Nx; apply Pl; rewrite Ep; exact Nx].
  intros k sl xc S L X. destruct (Cn k sl xc S L X) as (dend & EV & R & Se & St). exists dend, EV. split; [exact R|]. split; [exact Se|].
  intros y Hy K G Nb. rewrite <- Ep. exact (St y Hy K G Nb).
Qed.

(** INV211: the synchronisation invariant of the joint model. *)
Definition YSync (Y : yrsx) : Prop := CSync dec info en0 Sy (planx (yj Y) (yrt Y)) (yen Y) (bx (xh2 (yj Y))).

Lemma planx_none J rt x z : planx J (rt ++ [(x, None)]) z = planx J rt z.
Proof. unfold planx, itx. rewrite itx_from_app. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma planx_some J rt x F d q z : nth_error (vdl J) (length rt) = Some d -> nth_error (xmap J) (d_cl Rsp d) = Some (x, q) ->
  planx J (rt ++ [(x, Some F)]) z = planx J rt z ++ (if keyeq z x then pev p (H2Msg.q_method q) (d_fin Rsp d) (rof (d_rsp Rsp d)) else []).
Proof.
  intros Ed Eq. unfold planx, itx. rewrite itx_from_app. cbn [itx_from]. rewrite Nat.add_0_l, Ed, Eq, keyeq_sym.
  destruct (keyeq z x); cbn; rewrite map_app, concat_app; cbn; rewrite ?app_nil_r; reflexivity.
Qed.

(** INV219: every finite execution keeps the invariant. *)
Theorem ysync_reach Y : YRx Y -> YSync Y.
Proof.
  intros H. induction H as [Y0 Hi|Y0 e Y1 Hr IH St].
  - destruct Hi as ((Bi & _ & _) & Rt & En & _). unfold YSync. rewrite Rt, En.
    apply (csync_ext (fun _ => [])); [intros x; reflexivity|]. apply (csync_init d0 dec info en0 Sy sy_init). destruct Bi as (Xi & _). exact Xi.
  - pose proof (yinvr Y0 Hr) as (Xr & Ln & En & Sl & Lk & Lp).
    unfold YSync in *.
    destruct St as [J e0 J' rt en lg Xs Ns|J rt en lg d x Ed Er El|J rt en lg d x q Ed Eq Pn|J rt en lg d x q dd F s' ls Ed Eq El Go Pf Rn];
      cbn [yj yrt yen] in *.
    + destruct (XSTP J e0 J' Xs) as ((l1 & Vl) & Xm & _).
      apply (csync_ext (planx J rt)).
      { intros z. unfold planx, itx. f_equal. f_equal. symmetry. apply itx_from_ext; [| |exact Xm].
        - intros i d _ Ed. rewrite Vl. apply nth_app_l. exact Ed.
        - intros i x0 F Ei. destruct (En i x0 (Some F) Ei) as (d & Ed & _ & Ef). destruct (Ef F eq_refl) as (q & _ & _ & Eq & _).
          exists d, q. auto. }
      destruct (XH2 J Xr) as (Bi & _). pose proof (bi_x lim p W2 _ Bi) as Xi.
      destruct Xs as [s e s'' l b m S2 Dl|s e s'' l b b' m x mq q S2 Dl Bs|s b e b' m Bs Nsub]; cbn [ESXJoint.xh2] in *.
      * apply (csync_step2 lim d0 dec info qd0 qdec p W2 en0 Sy sy_init _ _ s e s'' l S2); [|exact Xi|exact IH].
        intros k f ->. discriminate Ns.
      * apply (csync_step2 lim d0 dec info qd0 qdec p W2 en0 Sy sy_init _ _ s e s'' l S2); [|exact Xi|exact IH].
        intros k f ->. discriminate Ns.
      * exact IH.
    + apply (csync_ext (planx J rt)); [intros z; symmetry; apply planx_none|exact IH].
    + apply (csync_ext (planx J rt)); [intros z; symmetry; apply planx_none|exact IH].
    + apply (csync_ext (fun z => planx J rt z ++ (if keyeq z x then pev p (H2Msg.q_method q) (d_fin Rsp d) (rof (d_rsp Rsp d)) else []))).
      { intros z. symmetry. rewrite (planx_some (XS s' (xh1 J) (xmap J)) rt x F d q z Ed Eq).
        unfold planx, itx. rewrite (itx_from_eq J (XS s' (xh1 J) (xmap J))); reflexivity. }
      exact (csync_sends lim d0 dec info qd0 qdec p W2 enc en0 Sy sy_step _ _ _ x _ _ _ _ _ _ _ IH Go Pf Rn).
Qed.

(** ** ES328, ES330: the delivered message is the conversion *)

Hypothesis Hinfo : forall fs, info fs = info_st fs.

Local Abbreviation route := (@ESXRoute.route Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation DSRC := (deliv_source lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc en0).

(** An item's kind, method and converted HTTP/1.1 response. *)
Definition iti (i : nat * dlv Rsp * H2Msg.h2req) : bool * bytes * Response.response :=
  (d_fin Rsp (snd (fst i)), H2Msg.q_method (snd i), rof (d_rsp Rsp (snd (fst i)))).

(** The interim responses forwarded to [x], in order. *)
Definition insx (J : xst) (rt : list (key * option (list xframe))) (x : key) : list Response.response :=
  map (fun i => rof (d_rsp Rsp (snd (fst i)))) (filter (fun i => negb (d_fin Rsp (snd (fst i)))) (itx J rt x)).

Lemma pre_items (l1 : list (nat * dlv Rsp * H2Msg.h2req)) pre :
  map iti l1 = map (fun i => (false, fst i, snd i)) pre ->
  filter (fun i => negb (d_fin Rsp (snd (fst i)))) l1 = l1 /\ map (fun i => rof (d_rsp Rsp (snd (fst i)))) l1 = map snd pre.
Proof.
  revert pre. induction l1 as [|i l1 IH]; intros [|(m1, r1) pre] H; cbn in H; try discriminate; [split; reflexivity|].
  injection H as Hf Hm Hr Hl. cbn. rewrite Hf. cbn. destruct (IH pre Hl) as (A1 & A2). rewrite A1, A2, Hr. split; reflexivity.
Qed.

Lemma mfold_snoc st Es ev : mfold info st (Es ++ [ev]) = mev info (mfold info st Es) ev.
Proof. unfold mfold. rewrite fold_left_app. reflexivity. Qed.

(** ES330, INV218: a response the HTTP/2 client validates and delivers
    on stream [x] is exactly ES316's conversion of what the proxy
    forwarded to [x]: the interim responses in order, then the final
    one, for the method of the original request; the final response is
    owned by [x]'s request and preserved ([RespPreserved]).  [M] is the
    message the receiver reassembled and validated. *)
Definition Deliv330 (Y : yrsx) (x : key) (mt : bytes) (M : xmsg) : Prop :=
  exists n d q F, nth_error (yrt Y) n = Some (x, Some F) /\ nth_error (vdl (yj Y)) n = Some d /\ d_fin Rsp d = true /\
    nth_error (xmap (yj Y)) (d_cl Rsp d) = Some (x, q) /\ mt = H2Msg.q_method q /\ route (yj Y) d = Some x /\
    (exists g1, Owner A Wr Q' request Rsp B Ctx (xh1 (yj Y)) d g1 /\ d_cl Rsp d = g1) /\
    cv_seq p mt (insx (yj Y) (yrt Y) x) (rof (d_rsp Rsp d)) = Some M /\
    RespPreserved mt (insx (yj Y) (yrt Y) x) (rof (d_rsp Rsp d)) M.

Theorem es330 Y e2 s' l x mt M : YRx Y -> step2 (xh2 (yj Y)) e2 = Some (s', l) -> bresp l = Some (x, mt, M) ->
  Deliv330 Y x mt M.
Proof.
  intros Hy S2 Br. unfold Deliv330.
  destruct (DSRC Y e2 s' l x mt M Hy S2 Br) as (V & n & d & q & F & En0 & Ed & Fd & Eq & Mt & Er & Ow & _ & _ & Other).
  pose proof (ysync_reach Y Hy) as Cs. unfold YSync in Cs.
  pose proof (yinvr Y Hy) as (Xr & _ & En & _ & _ & _).
  destruct Y as [J rt en lg]. cbn [ESXResp.yj ESXResp.yrt ESXResp.yen] in *.
  destruct (XH2 J Xr) as (Bi & _).
  destruct (deliv_plan lim d0 dec info qd0 qdec p W2 en0 Sy _ _ _ e2 s' l x mt M Bi Cs S2 Br) as (Hf & _ & _).
  set (L := map iti (itx J rt x)).
  assert (Hm : concat (map (pev3 p) L) = planx J rt x).
  { unfold planx, L. rewrite map_map. f_equal. apply map_ext. intros [[? ?] ?]. reflexivity. }
  assert (FL : Forall (ItemOK p) L).
  { apply Forall_forall. intros it Hit. apply in_map_iff in Hit as (i & <- & Hi).
    destruct (itx_in J x 0 rt i Hi) as (m & F1 & _ & Er1 & Ed1 & x' & Eq1). cbn [Nat.add] in Ed1.
    destruct (En m x (Some F1) Er1) as (d2 & Ed2 & _ & Ef). rewrite Ed1 in Ed2. injection Ed2 as <-.
    destruct (Ef F1 eq_refl) as (q1 & dd & dd' & Eq2 & Pf1). rewrite Eq1 in Eq2. injection Eq2 as _ <-.
    unfold ItemOK, iti. unfold pframes in Pf1. destruct (d_fin Rsp (snd (fst i))).
    - destruct (cv_final p _ _) as [xm|]; [eauto|discriminate].
    - destruct (cv_info p _) as [fs|]; [eauto|discriminate]. }
  rewrite <- Hm in Hf. unfold s0, m0 in Hf.
  destruct (fold_items info p Hinfo [] L M FL Hf) as (pre & mt' & r' & EL & xm & l1 & Cf & Ci & EM).
  (* the final item is the entry [n] of DelivOK *)
  assert (Fin : In (true, mt', r') L) by (rewrite EL; apply in_or_app; right; left; reflexivity).
  apply in_map_iff in Fin as (i & Ei & Hi). unfold iti in Ei. injection Ei as Fi Mi Ri.
  destruct (itx_in J x 0 rt i Hi) as (m & F1 & _ & Er1 & Ed1 & x' & Eq1). cbn [Nat.add] in Ed1.
  destruct (Nat.eq_dec m n) as [->|Nn].
  2: { exfalso. destruct (Other m F1 Er1 Nn) as (d' & Ed' & Fd'). rewrite Ed1 in Ed'. injection Ed' as <-. congruence. }
  rewrite Ed in Ed1. injection Ed1 as Ed1. rewrite <- Ed1 in Eq1, Ri. rewrite Eq in Eq1. injection Eq1 as _ Eq1.
  rewrite <- Eq1, <- Mt in Mi. subst mt' r'.
  (* the interim items *)
  assert (Ins : insx J rt x = map snd pre).
  { unfold insx. fold L in EL. unfold L in EL. apply map_eq_app in EL as (l2 & l3 & El & M2 & M3).
    rewrite El, filter_app. destruct (pre_items l2 pre M2) as (A1 & A2). rewrite A1.
    destruct l3 as [|i3 [|]]; cbn in M3; try discriminate. injection M3 as F3 _ _. cbn. rewrite F3. cbn. rewrite app_nil_r. exact A2. }
  assert (Sq : cv_seq p mt (insx J rt x) (rof (d_rsp Rsp d)) = Some M).
  { unfold cv_seq. rewrite Ins, Ci, Cf, EM. reflexivity. }
  destruct Ow as (g1 & pp & k1 & gn & j & Ow & Cl & _).
  exists n, d, q, F. split; [exact En0|]. split; [exact Ed|]. split; [exact Fd|]. split; [exact Eq|]. split; [exact Mt|].
  split; [exact Er|]. split; [exists g1; auto|]. split; [exact Sq|]. exact (cv_preserved p mt _ _ M Sq).
Qed.

(** INV220: ES320's conclusion, strengthened: the codec stays in sync and
    every validated delivery is the whole converted answer. *)
Definition Concl330 (Y : yrsx) : Prop :=
  Concl320 lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc Y /\ YSync Y /\
  forall e2 s' l x mt M, step2 (xh2 (yj Y)) e2 = Some (s', l) -> bresp l = Some (x, mt, M) -> Deliv330 Y x mt M.

Theorem es330_main Y : YRx Y -> Concl330 Y.
Proof.
  intros Hy. split; [exact (es320 lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc en0 Y Hy)|].
  split; [exact (ysync_reach Y Hy)|]. intros e2 s' l x mt M S2 Br. exact (es330 Y e2 s' l x mt M Hy S2 Br).
Qed.

End Joint.
