(** * INV-XIII, part 1: the bidirectional joint invariant (INV121–INV124)

    [BInv] holds in every reachable [ESBi.bstate]:

    - [bi_x]: ES-VI-D1's [XInv] on the response direction;
    - [bi_keys]: the request records and the response records have the
      same keys, in the same order (so request keys are unique);
    - [bi_sub] (INV126): every request record's key and submission are
      the key and submission of a core stream;
    - [bi_gate]: a stream on which the server has sent any response frame
      has a verified request method;
    - [bi_rec]: per request record, window accounting on both sides
      (INV124), the reassembly state is the fold of the decoded events
      ([ESMsgFrame.mfold] with [ESReq.nf]), the body is the DATA content
      received, and there is no interim part;
    - [bi_conn]: per request connection without error, the window
      accounting of the connection and of the bytes in flight;
    - [bi_slot]: per live slot, the request queue is contiguous for the
      server's receiver ([qs_wire]), every queued frame, window update
      and open block belongs to a request record of the current
      generation, and every such record is consistent with the queue
      ([QStrOK]: FIFO, its frames are its own, its sender automaton,
      the open field block (INV122), its window updates in flight).

    [binv_init], [binv_step], [binv_run], [binv_reach]. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESMuxMain ESFlow INVFlow
  ESFrame INVFrame ESMsg ESMsgFrame ESReq ESBi.
Import ListNotations.

(** ** Lists of request records *)

Lemma qfind_in l x y : qfind l x = Some y -> In y l /\ qkey y = x.
Proof.
  unfold qfind. intros H. apply find_some in H. split; [exact (proj1 H)|]. apply keyeq_iff. exact (proj2 H).
Qed.

Lemma qfind_some_iff l x : (exists y, qfind l x = Some y) <-> In x (map qkey l).
Proof.
  induction l as [|y l IH]; cbn; [split; [intros (? & ?); discriminate|intros []]|].
  destruct (keyeq (qkey y) x) eqn:E.
  - apply keyeq_iff in E. split; [intros _; left; exact E|intros _; eexists; reflexivity].
  - rewrite <- IH. split; [intros (z & Z); right; exists z; exact Z|].
    intros [Ex|(z & Z)]; [subst; rewrite keyeq_refl in E; discriminate|exists z; exact Z].
Qed.

Lemma qset_keys l x y' : qkey y' = x -> map qkey (qset l x y') = map qkey l.
Proof.
  intros K. unfold qset. rewrite map_map. apply map_ext. intros y. destruct (keyeq (qkey y) x) eqn:E; [|reflexivity].
  apply keyeq_iff in E. congruence.
Qed.

Lemma in_qset l x y' y0 : In y0 (qset l x y') -> y0 = y' \/ (In y0 l /\ qkey y0 <> x).
Proof.
  unfold qset. rewrite in_map_iff. intros (y & Ey & Hy). destruct (keyeq (qkey y) x) eqn:K; [left; congruence|].
  right. subst. split; [exact Hy|]. intros C. rewrite C, keyeq_refl in K. discriminate.
Qed.

Lemma qfind_app l m z y : qfind l z = Some y -> qfind (l ++ m) z = Some y.
Proof. unfold qfind. induction l as [|y0 l IH]; cbn; [discriminate|]. destruct (keyeq (qkey y0) z); [exact (fun H => H)|exact IH]. Qed.

Lemma qfind_nodup l y z : NoDup (map qkey l) -> In y l -> qkey y = z -> qfind l z = Some y.
Proof.
  induction l as [|y0 l IH]; cbn; [intros _ []|]. intros N Hy K. inversion N as [|? ? Ni Nd]; subst.
  destruct Hy as [<-|Hy]; [unfold qfind; cbn; rewrite keyeq_refl; reflexivity|].
  unfold qfind. cbn. destruct (keyeq (qkey y0) (qkey y)) eqn:Ek; [|exact (IH Nd Hy eq_refl)].
  apply keyeq_iff in Ek. exfalso. apply Ni. rewrite Ek. apply in_map. exact Hy.
Qed.

Lemma qfind_qset_same l x y y' : qfind l x = Some y -> qkey y' = x -> qfind (qset l x y') x = Some y'.
Proof.
  unfold qfind, qset. induction l as [|y0 l IH]; cbn; [discriminate|]. intros H K.
  destruct (keyeq (qkey y0) x) eqn:E; cbn; [rewrite K, keyeq_refl; reflexivity|]. rewrite E. exact (IH H K).
Qed.

Lemma qfind_qset_other l x y' z : qkey y' = x -> x <> z -> qfind (qset l x y') z = qfind l z.
Proof.
  intros K N. unfold qfind, qset. induction l as [|y0 l IH]; cbn; [reflexivity|].
  destruct (keyeq (qkey y0) x) eqn:E; cbn.
  - rewrite K. replace (keyeq x z) with false by (symmetry; apply Bool.not_true_iff_false; intros C; apply keyeq_iff in C; contradiction).
    apply keyeq_iff in E. subst x. replace (keyeq (qkey y0) z) with false
      by (symmetry; apply Bool.not_true_iff_false; intros C; apply keyeq_iff in C; congruence). exact IH.
  - destruct (keyeq (qkey y0) z); [reflexivity|exact IH].
Qed.

Lemma qfind_keep l l' z y : map qkey l' = map qkey l -> qfind l z = Some y -> exists y', qfind l' z = Some y'.
Proof. intros K H. apply qfind_some_iff. rewrite K. apply qfind_some_iff. exists y. exact H. Qed.

Lemma nth_set_nth {A} j (a : A) l k :
  nth_error (set_nth j a l) k = if Nat.eqb j k then option_map (fun _ => a) (nth_error l k) else nth_error l k.
Proof.
  destruct (Nat.eqb j k) eqn:E.
  - apply Nat.eqb_eq in E. subst. destruct (nth_error l k) as [b|] eqn:B; cbn.
    + exact (set_nth_eq _ _ _ _ B).
    + apply nth_error_None. rewrite set_nth_length. apply nth_error_None. exact B.
  - apply Nat.eqb_neq in E. apply set_nth_neq. exact E.
Qed.

Lemma nsumL_cons a l : nsumL (a :: l) = a + nsumL l.
Proof. reflexivity. Qed.

Definition usid (sid : nat) (u : option nat * nat) : bool := match fst u with Some j => Nat.eqb j sid | None => false end.
Definition unone (u : option nat * nat) : bool := match fst u with None => true | Some _ => false end.

(** ** The response direction's steps, as seen from the request side *)

Section XFacts.
Context {Q D : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.

Definition breset (e : xev Q) (j : nat) : bool := match e with XLift e0 => resets e0 j | _ => false end.

(** A slot that is live after a response-direction step was live with
    the same generation before, unless the step reopened it. *)
Lemma xstep_slot (s : xstate Q D) e s' l j sl' : XInv lim s -> xstep lim d0 dec info s e = Some (s', l) ->
  slot_at (fl s') j = Some sl' -> slive sl' = true ->
  exists sl, slot_at (fl s) j = Some sl /\
    ((breset e j = false /\ sgen sl = sgen sl' /\ slive sl = true) \/ (breset e j = true /\ sgen sl' = S (sgen sl))).
Proof.
  intros I H S' L'. destruct e as [e0|k f|k]; cbn -[fstep xsend xrecv] in H.
  - destruct (lift_ok s e0) eqn:Ok; [|discriminate]. destruct (fstep lim (fl s) e0) as [(b, l0)|] eqn:F; [|discriminate].
    injection H as <- _. cbn [fl] in S'.
    assert (N1 : forall k sid n r fin, e0 <> FSend k sid n r fin) by (intros ? ? ? ? ? ->; discriminate).
    assert (N2 : forall k, e0 <> FRecv k) by (intros ? ->; discriminate).
    destruct (lift_slot lim (fl s) b e0 l0 (xi_f _ _ I) F N1 N2) as (_ & Back & Fw).
    destruct (Back j sl' S') as (sl & S). destruct (Fw j sl S) as (sl'' & S'' & C). rewrite S' in S''. injection S'' as <-.
    exists sl. split; [exact S|]. cbn [breset].
    destruct C as [(R & _ & [V|(_ & G)])|(R & G & V & _)]; [congruence|right; auto|left; split; [exact R|]; split; congruence].
  - unfold xsend in H. destruct (slot_at (fl s) k) as [slk|]; [|discriminate]. destruct (nth_error (xcs s) k); [|discriminate].
    destruct (xfind _ _); [|discriminate]. destruct (H2Frame.cont_step _ _); [|discriminate].
    destruct (sauto _ _); [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (frun lim (fl s) (send_fes k f)) as [(f', ls)|] eqn:F; [|discriminate]. injection H as <- _.
    destruct (slot_same _ _ _ _ j sl' (send_fes_same lim _ _ _ _ _ F) S') as (sl & S & G & V).
    exists sl. split; [exact S|]. left. split; [reflexivity|]. split; congruence.
  - unfold xrecv in H. destruct (slot_at (fl s) k) as [slk|]; [|discriminate]. destruct (nth_error (xcs s) k) as [xc|]; [|discriminate].
    destruct (wq xc) as [|f rest]; [discriminate|]. destruct (xfind _ _) as [y|]; [|discriminate].
    destruct (H2Frame.cont_step _ _); [|discriminate]. destruct (slive slk); [|discriminate].
    destruct (rout dec info _ k xc y f) as [fes ro' d' r' m' dl ml blk|raw] eqn:Ro.
    + destruct (frun lim (fl s) fes) as [(f', ls)|] eqn:F; [|discriminate]. injection H as <- _.
      destruct (slot_same _ _ _ _ j sl' (rout_same lim dec info _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ro F) S') as (sl & S & G & V).
      exists sl. split; [exact S|]. left. split; [reflexivity|]. split; congruence.
    + destruct (frun lim (fl s) [FT (TDrop k)]) as [(f', ls)|] eqn:F; [|discriminate]. injection H as <- _.
      destruct (frun_one lim _ _ _ _ F) as (l1 & F1).
      destruct (ft_drop_eff lim _ _ _ _ (xi_f _ _ I) F1) as (_ & _ & Oth & Kk).
      destruct (Nat.eq_dec j k) as [->|N].
      * destruct (Kk sl' S') as (V & _). congruence.
      * destruct (slot_at (fl s) j) as [sl|] eqn:S.
        -- destruct (Oth j sl S N) as (sl2 & S2 & G & V & _). cbn in S'. rewrite S' in S2. injection S2 as <-.
           exists sl. split; [reflexivity|]. left. split; [reflexivity|]. split; congruence.
        -- exfalso. cbn -[tstep] in F1. destruct (tstep lim (base (fl s)) _) as [(b', l0)|] eqn:T; [|discriminate].
           injection F1 as <- _. destruct (tstep_slot_live lim _ _ _ _ T) as (Ln & _). unfold slot_at in S, S'. cbn in S'.
           apply nth_error_None in S. rewrite <- Ln in S. apply nth_error_None in S. congruence.
Qed.

(** Response-direction steps keep every core stream with its key and
    submission. *)
Lemma xstep_core (s : xstate Q D) e s' l t : xstep lim d0 dec info s e = Some (s', l) ->
  In t (mstr (core (base (fl s)))) -> exists t', In t' (mstr (core (base (fl s')))) /\ skey t' = skey t /\ ssub t' = ssub t.
Proof.
  intros H Ht. pose proof (xstep_flow lim d0 dec info s e s' l H) as F.
  destruct (frun_base lim _ _ _ _ F) as (tes & T). destruct (trun_core lim _ _ _ _ T) as (ces & C).
  destruct (run_keep lim _ _ _ _ t C Ht) as (_ & t' & H1 & H2 & H3). exists t'. auto.
Qed.

(** [MStart g k] creates the core stream of submission [g] with the key
    of the new records. *)
Lemma xstep_start (s : xstate Q D) g k s' l sl : xstep lim d0 dec info s (XLift (FT (TCore (MStart g k)))) = Some (s', l) ->
  slot_at (fl s) k = Some sl -> In (mkStrm (k, sgen sl, 2 * snext sl + 1) g SOpen) (mstr (core (base (fl s')))).
Proof.
  intros H S. cbn -[tstep] in H. destruct (tstep lim (base (fl s)) _) as [(b', l0)|] eqn:T; [|discriminate].
  injection H as <- _. cbn [fl base]. unfold tstep in T. cbn [core_ok start_ok andb] in T.
  destruct (drain_of (base (fl s)) k); [discriminate|].
  unfold mstep in T. unfold slot_at in S. rewrite S in T.
  destruct (_ && _ && _ && _); [|discriminate]. injection T as <- _. cbn. apply in_or_app. right. left. reflexivity.
Qed.

Lemma xstep_keys (s : xstate Q D) e s' l : xstep lim d0 dec info s e = Some (s', l) ->
  map xkey (xss s') = map xkey (xss s) ++ match e with XLift e0 => map xkey (xnew s e0) | _ => [] end.
Proof.
  intros H. destruct e as [e0|k f|k]; cbn -[fstep xsend xrecv] in H.
  - destruct (lift_ok s e0); [|discriminate]. destruct (fstep lim (fl s) e0) as [(b, l0)|]; [|discriminate].
    injection H as <- _. cbn. apply map_app.
  - rewrite app_nil_r. unfold xsend in H. destruct (slot_at (fl s) k) as [slk|]; [|discriminate].
    destruct (nth_error (xcs s) k); [|discriminate].
    destruct (xfind _ _) as [y|] eqn:Y; [|discriminate]. destruct (H2Frame.cont_step _ _); [|discriminate].
    destruct (sauto _ _); [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (frun lim (fl s) _) as [(f', ls)|]; [|discriminate]. injection H as <- _. cbn.
    apply xset_keys. cbn. exact (proj2 (xfind_in _ _ _ Y)).
  - rewrite app_nil_r. unfold xrecv in H. destruct (slot_at (fl s) k) as [slk|]; [|discriminate].
    destruct (nth_error (xcs s) k) as [xc|]; [|discriminate].
    destruct (wq xc) as [|f rest]; [discriminate|]. destruct (xfind _ _) as [y|] eqn:Y; [|discriminate].
    destruct (H2Frame.cont_step _ _); [|discriminate]. destruct (slive slk); [|discriminate].
    destruct (rout _ _ _ _ _ _ _) as [fes ro' d' r' m' dl ml blk|raw].
    + destruct (frun lim (fl s) fes) as [(f', ls)|]; [|discriminate]. injection H as <- _. cbn.
      apply xset_keys. cbn. exact (proj2 (xfind_in _ _ _ Y)).
    + destruct (frun lim (fl s) _) as [(f', ls)|]; [|discriminate]. injection H as <- _. reflexivity.
Qed.

(** Which response records have sent frames after a step. *)
Lemma xstep_sent (s : xstate Q D) e s' l y' : xstep lim d0 dec info s e = Some (s', l) -> In y' (xss s') ->
  (exists y, In y (xss s) /\ xkey y = xkey y' /\ sent y = sent y') \/ sent y' = [] \/
  (exists k f sl, e = XSend k f /\ slot_at (fl s) k = Some sl /\ xkey y' = (k, sgen sl, xsid f)).
Proof.
  intros H Hy. destruct e as [e0|k f|k]; cbn -[fstep xsend xrecv] in H.
  - destruct (lift_ok s e0); [|discriminate]. destruct (fstep lim (fl s) e0) as [(b, l0)|]; [|discriminate].
    injection H as <- _. cbn in Hy. apply in_app_or in Hy. destruct Hy as [Hy|Hy]; [left; exists y'; auto|].
    right. left. unfold xnew in Hy. destruct e0 as [[[c0 q|k|g k|k sid|k sid r fin|k sid|k]|k sid|k sid rf|k L|k|k sid]| | | | | |];
      try contradiction. destruct (slot_at (fl s) k), (fc_at (fl s) k); try contradiction.
    destruct Hy as [<-|[]]. reflexivity.
  - unfold xsend in H. destruct (slot_at (fl s) k) as [slk|] eqn:S; [|discriminate].
    destruct (nth_error (xcs s) k); [|discriminate].
    destruct (xfind _ _) as [y|] eqn:Y; [|discriminate]. destruct (H2Frame.cont_step _ _); [|discriminate].
    destruct (sauto _ _); [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (frun lim (fl s) _) as [(f', ls)|]; [|discriminate]. injection H as <- _. cbn in Hy.
    destruct (in_xset _ _ _ _ Hy) as [->|(Hy0 & _)].
    + right. right. exists k, f, slk. split; [reflexivity|]. split; [exact S|]. cbn. exact (proj2 (xfind_in _ _ _ Y)).
    + left. exists y'. auto.
  - unfold xrecv in H. destruct (slot_at (fl s) k) as [slk|]; [|discriminate].
    destruct (nth_error (xcs s) k) as [xc|]; [|discriminate].
    destruct (wq xc) as [|f rest]; [discriminate|]. destruct (xfind _ _) as [y|] eqn:Y; [|discriminate].
    destruct (H2Frame.cont_step _ _); [|discriminate]. destruct (slive slk); [|discriminate].
    destruct (rout _ _ _ _ _ _ _) as [fes ro' d' r' m' dl ml blk|raw].
    + destruct (frun lim (fl s) fes) as [(f', ls)|]; [|discriminate]. injection H as <- _. cbn in Hy.
      destruct (in_xset _ _ _ _ Hy) as [->|(Hy0 & _)].
      * left. exists y. destruct (xfind_in _ _ _ Y) as (Hy1 & K). split; [exact Hy1|]. cbn. auto.
      * left. exists y'. auto.
    + destruct (frun lim (fl s) _) as [(f', ls)|]; [|discriminate]. injection H as <- _. left. exists y'. auto.
Qed.

End XFacts.

(** ** Message steps *)

Lemma mdata_body st es d : fst (mdata st es d) <> RBad -> fst st = RBody /\ mbody (snd (mdata st es d)) = mbody (snd st) ++ d.
Proof. destruct st as [[| | |] m]; cbn; intros N; try (exfalso; exact (N eq_refl)). auto. Qed.

Lemma mblock_body st es fs : mbody (snd (mblock nf st es fs)) = mbody (snd st).
Proof.
  destruct st as [[| | |] m]; cbn; repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma mev_from_bad st v : fst st = RBad -> fst (mev nf st v) = RBad.
Proof. destruct st as [r m]. cbn. intros ->. rewrite mev_bad. reflexivity. Qed.

(** What decoding a received frame yields. *)
Lemma qrout_ev {E} qdec (qc : qconn E) f ro' e' ev blk : qrout qdec qc f = QOk ro' e' ev blk ->
  ro' = fst (qnext (qro qc) f) /\
  ((isdata f = true /\ exists es, ev = Some (DDat es (dcon f))) \/
   (isdata f = false /\ dcon f = [] /\ (ev = None \/ exists es fs, ev = Some (DBlk es fs)))).
Proof.
  unfold qrout, qnext. destruct f as [sid [fr eh es pd|fr eh|d es pd]]; cbn [xk isdata dcon].
  - destruct eh; cbn.
    + destruct (qdec (qdst qc) fr) as [(e1, fs)|]; [|discriminate]. intros H. injection H as <- <- <- <-.
      split; [reflexivity|]. right. split; [reflexivity|]. split; [reflexivity|]. right. eauto.
    + intros H. injection H as <- <- <- <-. split; [reflexivity|]. right. auto.
  - destruct (qro qc) as [((s1, e1), acc)|]; cbn.
    + destruct eh; cbn.
      * destruct (qdec (qdst qc) (acc ++ fr)) as [(e2, fs)|]; [|discriminate]. intros H. injection H as <- <- <- <-.
        split; [reflexivity|]. right. split; [reflexivity|]. split; [reflexivity|]. right. eauto.
      * intros H. injection H as <- <- <- <-. split; [reflexivity|]. right. auto.
    + intros H. injection H as <- <- <- <-. split; [reflexivity|]. right. auto.
  - intros H. injection H as <- <- <- <-. split; [reflexivity|]. left. eauto.
Qed.

Lemma qnext_rst {E} (qc : qconn E) f st1 : cstep (qrst qc) f = Some st1 ->
  match fst (qnext (qro qc) f) with Some (sid, _, _) => H2Frame.CExpect sid | None => H2Frame.CNone end = st1.
Proof.
  unfold qrst, qnext. destruct (qro qc) as [((s0, es0), acc)|] eqn:Ro;
    destruct f as [sid [fr eh es pd|fr eh|d es pd]]; cbn; try discriminate.
  - destruct (Nat.eqb sid s0) eqn:Eq; [|discriminate]. apply Nat.eqb_eq in Eq. subst. destruct eh; intros H; injection H as <-; reflexivity.
  - destruct eh; intros H; injection H as <-; reflexivity.
  - intros H; injection H as <-; reflexivity.
Qed.

Section Inv.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W : nat.

Record QConnOK (qc : qconn E) : Prop := {
  qk_cw : qcw qc + qsn qc = W + qap qc;
  qk_sw : qsw qc + qrn qc = W + qgv qc;
  qk_fly : qsn qc = qrn qc + nsumL (map fclen (qwq qc));
  qk_gv : qgv qc = qap qc + nsumL (map snd (filter unone (qup qc))) }.

Record QStrOK (qc : qconn E) (y : qstr) : Prop := {
  qo_fifo : qgot y ++ filter (fun f => Nat.eqb (xsid f) (ksid (qkey y))) (qwq qc) = qsent y;
  qo_sid : forall f, In f (qsent y) -> xsid f = ksid (qkey y);
  qo_ssp : sfold SP0 (qsent y) = Some (qsp y);
  qo_blk : (exists es, qsp y = SPBlk es) <-> qso qc = H2Frame.CExpect (ksid (qkey y));
  qo_upd : qgvs y = qaps y + nsumL (map snd (filter (usid (ksid (qkey y))) (qup qc))) }.

Record QSlot (ys : list qstr) (k : nat) (sl : slot) (qc : qconn E) : Prop := {
  qs_wire : cscan (qrst qc) (qwq qc) = Some (qso qc);
  qs_own : forall f, In f (qwq qc) -> exists y, qfind ys (k, sgen sl, xsid f) = Some y;
  qs_uown : forall sid n, In (Some sid, n) (qup qc) -> exists y, qfind ys (k, sgen sl, sid) = Some y;
  qs_so : forall s0, qso qc = H2Frame.CExpect s0 -> exists y, qfind ys (k, sgen sl, s0) = Some y;
  qs_str : forall y, In y ys -> kslot (qkey y) = k -> kgen (qkey y) = sgen sl -> QStrOK qc y }.

Record QRec (y : qstr) : Prop := {
  qr_cw : qcws y + nsumL (map fclen (qsent y)) = W + qaps y;
  qr_sw : qsws y + nsumL (map fclen (qgot y)) = W + qgvs y;
  qr_fold : qph y <> RBad -> (qph y, qacc y) = mfold nf s0 (qevs y);
  qr_body : qph y <> RBad -> mbody (qacc y) = concat (map dcon (qgot y));
  qr_info : minfo (qacc y) = [] }.

(** INV121: the bidirectional joint invariant. *)
Record BInv (s : bstate Q D E) : Prop := {
  bi_x : XInv lim (bx s);
  bi_keys : map qkey (bqs s) = map xkey (xss (bx s));
  bi_sub : forall y, In y (bqs s) -> exists t, In t (mstr (core (base (fl (bx s))))) /\ skey t = qkey y /\ ssub t = qsub y;
  bi_gate : forall y, In y (xss (bx s)) -> sent y <> [] -> exists mt, qmeth_at p (bqs s) (xkey y) = Some mt;
  bi_rec : forall y, In y (bqs s) -> QRec y;
  bi_conn : forall k qc, nth_error (bqc s) k = Some qc -> qerr qc = false -> QConnOK qc;
  bi_slot : forall k sl qc, slot_at (fl (bx s)) k = Some sl -> slive sl = true -> nth_error (bqc s) k = Some qc ->
      qerr qc = false -> QSlot (bqs s) k sl qc }.

Lemma binv_nodup s : BInv s -> NoDup (map qkey (bqs s)).
Proof. intros I. rewrite (bi_keys _ I). exact (xinv_nodup lim _ (bi_x _ I)). Qed.

(** ** Records *)

Lemma qrec_new x g : QRec (qs0 W x g).
Proof. split; cbn; try lia; try reflexivity; intros _; reflexivity. Qed.

Lemma qrec_snd y p' f : QRec y -> fclen f <= qcws y -> QRec (qs_snd y p' f).
Proof.
  intros [Cw Sw Fo Bo In0] Le. split; cbn [qs_snd qcws qsent qsws qgot qph qacc qevs qgvs qaps]; auto.
  rewrite map_app, nsumL_app. cbn. unfold nsumL in *. lia.
Qed.

Lemma qrec_upd y n : QRec y -> QRec (qs_upd y n).
Proof. intros [Cw Sw Fo Bo In0]. unfold nsumL in *. split; cbn; auto. lia. Qed.

Lemma qrec_arr y n : QRec y -> QRec (qs_arr y n).
Proof. intros [Cw Sw Fo Bo In0]. unfold nsumL in *. split; cbn; auto. lia. Qed.

Lemma qrec_rcv y f late ev r m evs : QRec y -> qmsg late y ev = (r, m, evs) -> fclen f <= qsws y ->
  ((isdata f = true /\ exists es, ev = Some (DDat es (dcon f))) \/
   (isdata f = false /\ dcon f = [] /\ (ev = None \/ exists es fs, ev = Some (DBlk es fs)))) ->
  QRec (qs_rcv y f r m evs).
Proof.
  intros [Cw Sw Fo Bo In0] Qm Le Ev. unfold qmsg in Qm.
  assert (Gs : nsumL (map fclen (qgot y ++ [f])) = nsumL (map fclen (qgot y)) + fclen f)
    by (rewrite map_app, nsumL_app; cbn; lia).
  destruct ev as [v|].
  - destruct late.
    + injection Qm as <- <- <-. split; cbn [qs_rcv qcws qsent qsws qgot qph qacc qevs qgvs qaps]; auto; [lia|intros N; exfalso; exact (N eq_refl)|intros N; exfalso; exact (N eq_refl)].
    + destruct (mev nf (qph y, qacc y) v) as [r1 m1] eqn:Mv. injection Qm as <- <- <-.
      assert (Nb : r1 <> RBad -> qph y <> RBad).
      { intros N1 N2. apply N1. pose proof (mev_from_bad (qph y, qacc y) v N2) as B. rewrite Mv in B. exact B. }
      split; cbn [qs_rcv qcws qsent qsws qgot qph qacc qevs qgvs qaps]; auto; [lia| | |].
      * intros N. rewrite mfold_app, <- (Fo (Nb N)). cbn. rewrite Mv. reflexivity.
      * intros N. pose proof (Nb N) as N0. rewrite map_app, concat_app, <- (Bo N0). cbn.
        destruct Ev as [(_ & es & [=->])|(_ & Dc & [[=]|(es & fs & [=->])])].
        -- cbn [mev] in Mv. pose proof (mdata_body (qph y, qacc y) es (dcon f)) as Md. rewrite Mv in Md. cbn in Md.
           destruct (Md N) as (_ & ->). rewrite app_nil_r. reflexivity.
        -- cbn [mev] in Mv. pose proof (mblock_body (qph y, qacc y) es fs) as Mb. rewrite Mv in Mb. cbn in Mb.
           rewrite Mb, Dc. cbn. rewrite !app_nil_r. reflexivity.
      * pose proof (mev_info (qph y, qacc y) v In0) as I1. rewrite Mv in I1. exact I1.
  - injection Qm as <- <- <-. split; cbn [qs_rcv qcws qsent qsws qgot qph qacc qevs qgvs qaps]; auto; [lia|].
    intros N. rewrite map_app, concat_app, <- (Bo N).
    destruct Ev as [(_ & es & [=])|(_ & Dc & _)]. cbn. rewrite Dc. cbn. rewrite !app_nil_r. reflexivity.
Qed.

Lemma qmsg_head late y ev r m evs : qph y <> RHead -> qmsg late y ev = (r, m, evs) -> r <> RHead /\ mhead m = mhead (qacc y).
Proof.
  unfold qmsg. intros N Qm. destruct ev as [v|]; [destruct late|].
  - injection Qm as <- <- <-. split; [discriminate|reflexivity].
  - destruct (mev nf (qph y, qacc y) v) as [r1 m1] eqn:Mv. injection Qm as <- <- <-.
    destruct (mev_head (qph y, qacc y) v N) as (H1 & H2). rewrite Mv in H1, H2. cbn in H1, H2. auto.
  - injection Qm as <- <- <-. auto.
Qed.

(** INV125 (step form): once a stream's method is known, receiving a
    frame keeps it. *)
Lemma qmsg_meth y f late ev r m evs mt : qmsg late y ev = (r, m, evs) -> qmeth p y = Some mt ->
  qmeth p (qs_rcv y f r m evs) = Some mt.
Proof.
  intros Qm Mt. assert (N : qph y <> RHead) by (intros C; unfold qmeth in Mt; rewrite C in Mt; discriminate).
  assert (Hm : hmeth p (mhead (qacc y)) = Some mt) by (unfold qmeth in Mt; destruct (qph y); [contradiction|exact Mt..]).
  destruct (qmsg_head late y ev r m evs N Qm) as (Nr & Mh). unfold qmeth. cbn [qs_rcv qph qacc].
  destruct r; [contradiction|rewrite Mh; exact Hm..].
Qed.

Lemma qmeth_snd y p' f : qmeth p (qs_snd y p' f) = qmeth p y.
Proof. reflexivity. Qed.
Lemma qmeth_upd y n : qmeth p (qs_upd y n) = qmeth p y.
Proof. reflexivity. Qed.
Lemma qmeth_arr y n : qmeth p (qs_arr y n) = qmeth p y.
Proof. reflexivity. Qed.

(** ** Per-stream consistency with the request queue *)

Lemma qstrok_send (qc : qconn E) y f st' p' : QStrOK qc y -> xsid f = ksid (qkey y) ->
  cstep (qso qc) f = Some st' -> sauto (qsp y) f = Some p' -> QStrOK (qc_snd qc f st') (qs_snd y p' f).
Proof.
  intros [Fi Sd Sp Bl Up] Sid C A. split; cbn [qs_snd qc_snd qkey qsent qgot qsp qwq qso qup qgvs qaps].
  - rewrite filter_sid_app by exact Sid. rewrite app_assoc, Fi. reflexivity.
  - intros g Hg. apply in_app_or in Hg. destruct Hg as [Hg|[<-|[]]]; [exact (Sd g Hg)|exact Sid].
  - rewrite sfold_app, Sp. cbn. rewrite A. reflexivity.
  - exact (blk_step _ _ _ _ _ _ Sid Bl C A).
  - exact Up.
Qed.

Lemma qstrok_send_other (qc : qconn E) y f st' : QStrOK qc y -> xsid f <> ksid (qkey y) ->
  cstep (qso qc) f = Some st' -> QStrOK (qc_snd qc f st') y.
Proof.
  intros [Fi Sd Sp Bl Up] Sid C. split; cbn [qc_snd qwq qso qup]; auto.
  - rewrite filter_sid_app_other by exact Sid. exact Fi.
  - split.
    + intros Hb. exfalso. apply Bl in Hb. rewrite Hb in C. destruct f as [fs [fr eh es pd|fr eh|d es pd]]; cbn in C, Sid; try discriminate.
      apply Nat.eqb_neq in Sid. rewrite Sid in C. discriminate.
    + intros Ex. rewrite Ex in C. apply cstep_expect in C. exfalso. exact (Sid (eq_sym C)).
Qed.

Lemma qstrok_recv (qc : qconn E) y f rest ro' e' r m evs : QStrOK qc y -> qwq qc = f :: rest -> xsid f = ksid (qkey y) ->
  QStrOK (qc_rcv qc rest ro' e' f) (qs_rcv y f r m evs).
Proof.
  intros [Fi Sd Sp Bl Up] Wq Sid. split; cbn [qs_rcv qc_rcv qkey qsent qgot qsp qwq qso qup qgvs qaps]; auto.
  rewrite <- Fi, Wq. cbn. rewrite Sid, Nat.eqb_refl, <- app_assoc. reflexivity.
Qed.

Lemma qstrok_recv_other (qc : qconn E) y f rest ro' e' : QStrOK qc y -> qwq qc = f :: rest -> xsid f <> ksid (qkey y) ->
  QStrOK (qc_rcv qc rest ro' e' f) y.
Proof.
  intros [Fi Sd Sp Bl Up] Wq Sid. split; cbn [qc_rcv qwq qso qup]; auto.
  rewrite <- Fi, Wq. cbn. apply Nat.eqb_neq in Sid. rewrite Sid. reflexivity.
Qed.

Lemma filter_usid_app l o n sid :
  nsumL (map snd (filter (usid sid) (l ++ [(o, n)]))) =
  nsumL (map snd (filter (usid sid) l)) + match o with Some j => if Nat.eqb j sid then n else 0 | None => 0 end.
Proof.
  rewrite filter_app, map_app, nsumL_app. unfold usid at 2. cbn [fst filter].
  destruct o as [j|]; [destruct (Nat.eqb j sid)|]; cbn; lia.
Qed.

Lemma filter_usid_cons o n rest sid : filter (usid sid) ((o, n) :: rest) =
  (match o with Some j => if Nat.eqb j sid then [(o, n)] else [] | None => [] end) ++ filter (usid sid) rest.
Proof. destruct o as [j|]; cbn; [destruct (Nat.eqb j sid)|]; reflexivity. Qed.

Lemma qstrok_upd (qc : qconn E) y o n : QStrOK qc y -> (forall j, o = Some j -> j <> ksid (qkey y)) -> QStrOK (qc_upd qc o n) y.
Proof.
  intros [Fi Sd Sp Bl Up] Oth. split; cbn [qc_upd qwq qso qup]; auto.
  rewrite filter_usid_app. destruct o as [j|]; [|lia].
  destruct (Nat.eqb j (ksid (qkey y))) eqn:Ej; [|lia]. apply Nat.eqb_eq in Ej. exfalso. exact (Oth j eq_refl Ej).
Qed.

Lemma qstrok_upd_same (qc : qconn E) y n : QStrOK qc y -> QStrOK (qc_upd qc (Some (ksid (qkey y))) n) (qs_upd y n).
Proof.
  intros [Fi Sd Sp Bl Up]. split; cbn [qs_upd qc_upd qkey qsent qgot qsp qwq qso qup qgvs qaps]; auto.
  rewrite filter_usid_app, Nat.eqb_refl. lia.
Qed.

Lemma qstrok_arr (qc : qconn E) y o n rest : QStrOK qc y -> qup qc = (o, n) :: rest ->
  (forall j, o = Some j -> j <> ksid (qkey y)) -> QStrOK (qc_arr qc rest o n) y.
Proof.
  intros [Fi Sd Sp Bl Up] U Oth. split; cbn [qc_arr qwq qso qup]; auto.
  rewrite Up, U, filter_usid_cons. destruct o as [j|]; [|reflexivity].
  destruct (Nat.eqb j (ksid (qkey y))) eqn:Ej; [|reflexivity]. apply Nat.eqb_eq in Ej. exfalso. exact (Oth j eq_refl Ej).
Qed.

Lemma qstrok_arr_same (qc : qconn E) y n rest : QStrOK qc y -> qup qc = (Some (ksid (qkey y)), n) :: rest ->
  QStrOK (qc_arr qc rest (Some (ksid (qkey y))) n) (qs_arr y n).
Proof.
  intros [Fi Sd Sp Bl Up] U. split; cbn [qs_arr qc_arr qkey qsent qgot qsp qwq qso qup qgvs qaps]; auto.
  rewrite Up, U, filter_usid_cons, Nat.eqb_refl. cbn [app map]. rewrite nsumL_cons. cbn [snd]. lia.
Qed.

(** ** Connections *)

Lemma qconn_init : QConnOK (qc0 qd0 W).
Proof. split; cbn; reflexivity || lia. Qed.

Lemma qconn_snd (qc : qconn E) f st' : QConnOK qc -> fclen f <= qcw qc -> QConnOK (qc_snd qc f st').
Proof.
  intros [Cw Sw Fl Gv] Le. split; cbn [qc_snd qcw qsw qsn qrn qgv qap qwq qup]; try lia.
  rewrite map_app, nsumL_app. cbn. unfold nsumL in *. lia.
Qed.

Lemma qconn_rcv (qc : qconn E) f rest ro' e' : QConnOK qc -> qwq qc = f :: rest -> fclen f <= qsw qc ->
  QConnOK (qc_rcv qc rest ro' e' f).
Proof.
  intros [Cw Sw Fl Gv] Wq Le. rewrite Wq in Fl. cbn in Fl. split; cbn [qc_rcv qcw qsw qsn qrn qgv qap qwq qup]; try lia.
  unfold nsumL in *. lia.
Qed.

Lemma qconn_upd (qc : qconn E) o n : QConnOK qc -> QConnOK (qc_upd qc o n).
Proof.
  intros [Cw Sw Fl Gv]. split; cbn [qc_upd qcw qsw qsn qrn qgv qap qwq qup]; try lia.
  rewrite filter_app, map_app, nsumL_app. unfold unone at 2. destruct o; cbn; unfold nsumL in *; lia.
Qed.

Lemma qconn_arr (qc : qconn E) o n rest : QConnOK qc -> qup qc = (o, n) :: rest -> QConnOK (qc_arr qc rest o n).
Proof.
  intros [Cw Sw Fl Gv] U.
  assert (Hf : filter unone (qup qc) = (match o with None => [(o, n)] | Some _ => [] end) ++ filter unone rest)
    by (rewrite U; destruct o; reflexivity).
  rewrite Hf, map_app, nsumL_app in Gv.
  split; cbn [qc_arr qcw qsw qsn qrn qgv qap qwq qup]; try lia; destruct o; cbn [cn map nsumL fold_right snd] in Gv |- *; lia.
Qed.

(** ** Slots *)

Lemma key_k (k g s : nat) : kslot (k, g, s) = k /\ kgen (k, g, s) = g /\ ksid (k, g, s) = s.
Proof. auto. Qed.

Lemma qslot_send ys k sl (qc : qconn E) f y st' p' : QSlot ys k sl qc -> qfind ys (k, sgen sl, xsid f) = Some y ->
  cstep (qso qc) f = Some st' -> sauto (qsp y) f = Some p' ->
  QSlot (qset ys (k, sgen sl, xsid f) (qs_snd y p' f)) k sl (qc_snd qc f st').
Proof.
  intros [Wi Ow Uo So St] Y C A. destruct (qfind_in _ _ _ Y) as (Hy & Ky).
  assert (Kq : qkey (qs_snd y p' f) = (k, sgen sl, xsid f)) by exact Ky.
  assert (Keep : forall z y0, qfind ys z = Some y0 -> exists y1, qfind (qset ys (k, sgen sl, xsid f) (qs_snd y p' f)) z = Some y1)
    by (intros z y0 H; exact (qfind_keep _ _ _ _ (qset_keys _ _ _ Kq) H)).
  split; cbn [qc_snd qwq qso qup qro].
  - unfold qrst in *. cbn [qc_snd qro]. rewrite cscan_app, Wi. cbn. rewrite C. reflexivity.
  - intros g Hg. apply in_app_or in Hg. destruct Hg as [Hg|[<-|[]]].
    + destruct (Ow g Hg) as (y0 & Y0). exact (Keep _ _ Y0).
    + exists (qs_snd y p' f). exact (qfind_qset_same _ _ _ _ Y Kq).
  - intros sid n Hu. destruct (Uo sid n Hu) as (y0 & Y0). exact (Keep _ _ Y0).
  - intros s0 Ex. rewrite Ex in C. pose proof (cstep_expect _ _ _ C) as ->.
    exists (qs_snd y p' f). exact (qfind_qset_same _ _ _ _ Y Kq).
  - intros y0 Hy0 K1 K2. destruct (in_qset _ _ _ _ Hy0) as [->|(Hy1 & Ne)].
    + apply qstrok_send; [apply St; [exact Hy|rewrite Ky; reflexivity|rewrite Ky; reflexivity]|rewrite Ky; reflexivity|exact C|exact A].
    + apply qstrok_send_other; [exact (St y0 Hy1 K1 K2)| |exact C].
      intros Es. apply Ne. rewrite (key_split (qkey y0)), K1, K2, Es. reflexivity.
Qed.

Lemma qslot_recv ys k sl (qc : qconn E) f rest y st1 ro' e' r m evs : QSlot ys k sl qc -> qwq qc = f :: rest ->
  qfind ys (k, sgen sl, xsid f) = Some y -> cstep (qrst qc) f = Some st1 -> ro' = fst (qnext (qro qc) f) ->
  QSlot (qset ys (k, sgen sl, xsid f) (qs_rcv y f r m evs)) k sl (qc_rcv qc rest ro' e' f).
Proof.
  intros [Wi Ow Uo So St] Wq Y C Ro. destruct (qfind_in _ _ _ Y) as (Hy & Ky).
  assert (Kq : qkey (qs_rcv y f r m evs) = (k, sgen sl, xsid f)) by exact Ky.
  assert (Keep : forall z y0, qfind ys z = Some y0 -> exists y1, qfind (qset ys (k, sgen sl, xsid f) (qs_rcv y f r m evs)) z = Some y1)
    by (intros z y0 H; exact (qfind_keep _ _ _ _ (qset_keys _ _ _ Kq) H)).
  split; cbn [qc_rcv qwq qso qup qro].
  - pose proof (qnext_rst qc f st1 C) as R. unfold qrst at 1. cbn [qc_rcv qro]. rewrite Ro, R.
    rewrite Wq in Wi. cbn in Wi. rewrite C in Wi. exact Wi.
  - intros g Hg. assert (Hg' : In g (qwq qc)) by (rewrite Wq; right; exact Hg). destruct (Ow g Hg') as (y0 & Y0). exact (Keep _ _ Y0).
  - intros sid n Hu. destruct (Uo sid n Hu) as (y0 & Y0). exact (Keep _ _ Y0).
  - intros s0 Ex. destruct (So s0 Ex) as (y0 & Y0). exact (Keep _ _ Y0).
  - intros y0 Hy0 K1 K2. destruct (in_qset _ _ _ _ Hy0) as [->|(Hy1 & Ne)].
    + apply qstrok_recv; [apply St; [exact Hy|rewrite Ky; reflexivity|rewrite Ky; reflexivity]|exact Wq|rewrite Ky; reflexivity].
    + apply qstrok_recv_other; [exact (St y0 Hy1 K1 K2)|exact Wq|].
      intros Es. apply Ne. rewrite (key_split (qkey y0)), K1, K2, Es. reflexivity.
Qed.

Lemma qslot_upd_conn ys k sl (qc : qconn E) n : QSlot ys k sl qc -> QSlot ys k sl (qc_upd qc None n).
Proof.
  intros [Wi Ow Uo So St]. split; cbn [qc_upd qwq qso qup qro]; auto.
  - intros sid n0 Hu. apply in_app_or in Hu. destruct Hu as [Hu|[Hu|[]]]; [exact (Uo sid n0 Hu)|discriminate].
  - intros y Hy K1 K2. apply qstrok_upd; [exact (St y Hy K1 K2)|discriminate].
Qed.

Lemma qslot_upd_str ys k sl (qc : qconn E) sid y n : QSlot ys k sl qc -> qfind ys (k, sgen sl, sid) = Some y ->
  QSlot (qset ys (k, sgen sl, sid) (qs_upd y n)) k sl (qc_upd qc (Some sid) n).
Proof.
  intros [Wi Ow Uo So St] Y. destruct (qfind_in _ _ _ Y) as (Hy & Ky).
  assert (Kq : qkey (qs_upd y n) = (k, sgen sl, sid)) by exact Ky.
  assert (Keep : forall z y0, qfind ys z = Some y0 -> exists y1, qfind (qset ys (k, sgen sl, sid) (qs_upd y n)) z = Some y1)
    by (intros z y0 H; exact (qfind_keep _ _ _ _ (qset_keys _ _ _ Kq) H)).
  split; cbn [qc_upd qwq qso qup qro]; auto.
  - intros g Hg. destruct (Ow g Hg) as (y0 & Y0). exact (Keep _ _ Y0).
  - intros sid0 n0 Hu. apply in_app_or in Hu. destruct Hu as [Hu|[Hu|[]]].
    + destruct (Uo sid0 n0 Hu) as (y0 & Y0). exact (Keep _ _ Y0).
    + injection Hu as <- _. exists (qs_upd y n). exact (qfind_qset_same _ _ _ _ Y Kq).
  - intros s0 Ex. destruct (So s0 Ex) as (y0 & Y0). exact (Keep _ _ Y0).
  - intros y0 Hy0 K1 K2. destruct (in_qset _ _ _ _ Hy0) as [->|(Hy1 & Ne)].
    + assert (Sd : sid = ksid (qkey y)) by (rewrite Ky; reflexivity). subst sid.
      apply qstrok_upd_same. apply St; [exact Hy|rewrite Ky; reflexivity|rewrite Ky; reflexivity].
    + apply qstrok_upd; [exact (St y0 Hy1 K1 K2)|]. intros j Ej Es. injection Ej as <-. apply Ne.
      rewrite (key_split (qkey y0)), K1, K2, Es. reflexivity.
Qed.

Lemma qslot_arr_conn ys k sl (qc : qconn E) n rest : QSlot ys k sl qc -> qup qc = (None, n) :: rest ->
  QSlot ys k sl (qc_arr qc rest None n).
Proof.
  intros [Wi Ow Uo So St] U. split; cbn [qc_arr qwq qso qup qro]; auto.
  - intros sid n0 Hu. apply Uo with n0. rewrite U. right. exact Hu.
  - intros y Hy K1 K2. apply qstrok_arr with (o := None); [exact (St y Hy K1 K2)|exact U|discriminate].
Qed.

Lemma qslot_arr_str ys k sl (qc : qconn E) sid y n rest : QSlot ys k sl qc -> qup qc = (Some sid, n) :: rest ->
  qfind ys (k, sgen sl, sid) = Some y -> QSlot (qset ys (k, sgen sl, sid) (qs_arr y n)) k sl (qc_arr qc rest (Some sid) n).
Proof.
  intros [Wi Ow Uo So St] U Y. destruct (qfind_in _ _ _ Y) as (Hy & Ky).
  assert (Kq : qkey (qs_arr y n) = (k, sgen sl, sid)) by exact Ky.
  assert (Keep : forall z y0, qfind ys z = Some y0 -> exists y1, qfind (qset ys (k, sgen sl, sid) (qs_arr y n)) z = Some y1)
    by (intros z y0 H; exact (qfind_keep _ _ _ _ (qset_keys _ _ _ Kq) H)).
  split; cbn [qc_arr qwq qso qup qro]; auto.
  - intros g Hg. destruct (Ow g Hg) as (y0 & Y0). exact (Keep _ _ Y0).
  - intros sid0 n0 Hu. assert (Hu' : In (Some sid0, n0) (qup qc)) by (rewrite U; right; exact Hu).
    destruct (Uo sid0 n0 Hu') as (y0 & Y0). exact (Keep _ _ Y0).
  - intros s0 Ex. destruct (So s0 Ex) as (y0 & Y0). exact (Keep _ _ Y0).
  - intros y0 Hy0 K1 K2. destruct (in_qset _ _ _ _ Hy0) as [->|(Hy1 & Ne)].
    + assert (Sd : sid = ksid (qkey y)) by (rewrite Ky; reflexivity). subst sid.
      apply qstrok_arr_same; [apply St; [exact Hy|rewrite Ky; reflexivity|rewrite Ky; reflexivity]|exact U].
    + apply qstrok_arr with (o := Some sid); [exact (St y0 Hy1 K1 K2)|exact U|]. intros j Ej Es. injection Ej as <-. apply Ne.
      rewrite (key_split (qkey y0)), K1, K2, Es. reflexivity.
Qed.

Lemma qslot_other ys j sl (qc : qconn E) x y' : QSlot ys j sl qc -> qkey y' = x -> kslot x <> j ->
  (exists y, qfind ys x = Some y) -> QSlot (qset ys x y') j sl qc.
Proof.
  intros [Wi Ow Uo So St] Kq N _.
  assert (Keep : forall z y0, qfind ys z = Some y0 -> exists y1, qfind (qset ys x y') z = Some y1)
    by (intros z y0 H; exact (qfind_keep _ _ _ _ (qset_keys _ _ _ Kq) H)).
  split; auto.
  - intros g Hg. destruct (Ow g Hg) as (y0 & Y0). exact (Keep _ _ Y0).
  - intros sid n Hu. destruct (Uo sid n Hu) as (y0 & Y0). exact (Keep _ _ Y0).
  - intros s0 Ex. destruct (So s0 Ex) as (y0 & Y0). exact (Keep _ _ Y0).
  - intros y0 Hy0 K1 K2. destruct (in_qset _ _ _ _ Hy0) as [->|(Hy1 & _)]; [exfalso; apply N; rewrite <- Kq; exact K1|].
    exact (St y0 Hy1 K1 K2).
Qed.

Lemma qslot_grow ys ns k sl (qc : qconn E) : QSlot ys k sl qc -> NoDup (map qkey (ys ++ ns)) ->
  (forall y, In y ns -> qsent y = [] /\ qgot y = [] /\ qsp y = SP0 /\ qgvs y = 0 /\ qaps y = 0) ->
  QSlot (ys ++ ns) k sl qc.
Proof.
  intros [Wi Ow Uo So St] Nd Fr.
  assert (Dup : forall y y0, In y ns -> qfind ys (qkey y) = Some y0 -> False).
  { intros y y0 Hy Y0. destruct (qfind_in _ _ _ Y0) as (Hy0 & K0). rewrite map_app in Nd.
    apply (nodup_app_disj _ _ (qkey y) Nd); [rewrite <- K0; apply in_map; exact Hy0|apply in_map; exact Hy]. }
  split; auto.
  - intros g Hg. destruct (Ow g Hg) as (y0 & Y0). exists y0. exact (qfind_app _ _ _ _ Y0).
  - intros sid n Hu. destruct (Uo sid n Hu) as (y0 & Y0). exists y0. exact (qfind_app _ _ _ _ Y0).
  - intros s0 Ex. destruct (So s0 Ex) as (y0 & Y0). exists y0. exact (qfind_app _ _ _ _ Y0).
  - intros y Hy K1 K2. apply in_app_or in Hy. destruct Hy as [Hy|Hy]; [exact (St y Hy K1 K2)|].
    destruct (Fr y Hy) as (Sn & Gt & Sp & Gv & Ap).
    assert (Ky : qkey y = (k, sgen sl, ksid (qkey y))) by (rewrite (key_split (qkey y)), K1, K2; reflexivity).
    split; rewrite ?Sn, ?Gt, ?Sp, ?Gv, ?Ap.
    + cbn. apply filter_none. intros g Hg. apply Bool.not_true_iff_false. intros Eg. apply Nat.eqb_eq in Eg.
      destruct (Ow g Hg) as (y0 & Y0). rewrite Eg, <- Ky in Y0. exact (Dup y y0 Hy Y0).
    + intros g [].
    + reflexivity.
    + split; [intros (es & Hb); discriminate|]. intros Ex. destruct (So _ Ex) as (y0 & Y0). rewrite <- Ky in Y0.
      exact (False_ind _ (Dup y y0 Hy Y0)).
    + cbn. symmetry. replace (filter (usid (ksid (qkey y))) (qup qc)) with (@nil (option nat * nat)); [reflexivity|].
      symmetry. apply filter_none. intros [o n] Hu. unfold usid. cbn. destruct o as [j|]; [|reflexivity].
      apply Bool.not_true_iff_false. intros Ej. apply Nat.eqb_eq in Ej. subst j.
      destruct (Uo _ _ Hu) as (y0 & Y0). rewrite <- Ky in Y0. exact (Dup y y0 Hy Y0).
Qed.

Lemma qslot_reset ys k sl : (forall y, In y ys -> kslot (qkey y) = k -> kgen (qkey y) = sgen sl -> False) ->
  QSlot ys k sl (qc0 qd0 W).
Proof.
  intros N. split; cbn.
  - reflexivity.
  - intros g [].
  - intros sid n [].
  - intros s0 Ex. discriminate.
  - intros y Hy K1 K2. exfalso. exact (N y Hy K1 K2).
Qed.

End Inv.

(** ** Preservation *)

Section Step.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W : nat.

Lemma qmeth_at_app l m x mt : qmeth_at p l x = Some mt -> qmeth_at p (l ++ m) x = Some mt.
Proof.
  unfold qmeth_at. destruct (qfind l x) as [y|] eqn:Y; [|discriminate]. rewrite (qfind_app _ _ _ _ Y). exact (fun H => H).
Qed.

Lemma qmeth_at_qset l x y y' z mt : qfind l x = Some y -> qkey y' = x ->
  (forall mt, qmeth p y = Some mt -> qmeth p y' = Some mt) -> qmeth_at p l z = Some mt -> qmeth_at p (qset l x y') z = Some mt.
Proof.
  intros Y K M. unfold qmeth_at. destruct (keyeq x z) eqn:Ex.
  - apply keyeq_iff in Ex. subst z. rewrite (qfind_qset_same _ _ _ _ Y K), Y. apply M.
  - rewrite qfind_qset_other; [exact (fun H => H)|exact K|]. intros C. subst z. rewrite keyeq_refl in Ex. discriminate.
Qed.

Lemma qslot_gen ys k sl sl' (qc : qconn E) : sgen sl = sgen sl' -> QSlot ys k sl qc -> QSlot ys k sl' qc.
Proof. intros G [Wi Ow Uo So St]. split; rewrite <- ?G; auto. Qed.

Lemma qlift_nth (s : bstate Q D E) e j : nth_error (qlift qd0 W s e) j =
  if breset e j then option_map (fun _ => qc0 qd0 W) (nth_error (bqc s) j) else nth_error (bqc s) j.
Proof.
  unfold qlift, breset, resets.
  destruct e as [[[[c0 q|k|g k|k sid|k sid r fin|k sid|k]|k sid|k sid rf|k L|k|k sid]| | | | | |]|k f|k]; try reflexivity;
    apply nth_set_nth.
Qed.

Lemma qnew_keys (s : bstate Q D E) e : map qkey (qnew W s e) = match e with XLift e0 => map xkey (xnew (bx s) e0) | _ => [] end.
Proof.
  unfold qnew, xnew.
  destruct e as [[[[c0 q|k|g k|k sid|k sid r fin|k sid|k]|k sid|k sid rf|k L|k|k sid]| | | | | |]|k f|k]; try reflexivity.
  destruct (slot_at (fl (bx s)) k), (fc_at (fl (bx s)) k); reflexivity.
Qed.

Lemma qnew_fresh (s : bstate Q D E) e y : In y (qnew W s e) ->
  qsent y = [] /\ qgot y = [] /\ qsp y = SP0 /\ qgvs y = 0 /\ qaps y = 0 /\ QRec W y.
Proof.
  unfold qnew. destruct e as [[[[c0 q|k|g k|k sid|k sid r fin|k sid|k]|k sid|k sid rf|k L|k|k sid]| | | | | |]|k f|k];
    try (intro Hc; exact (False_ind _ Hc)). destruct (slot_at (fl (bx s)) k), (fc_at (fl (bx s)) k); try (intro Hc; exact (False_ind _ Hc)).
  intros [<-|[]]. refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl _))))). apply qrec_new.
Qed.

Lemma qnew_start (s : bstate Q D E) e y : In y (qnew W s e) ->
  exists g k sl, e = XLift (FT (TCore (MStart g k))) /\ slot_at (fl (bx s)) k = Some sl /\
    qkey y = (k, sgen sl, 2 * snext sl + 1) /\ qsub y = g.
Proof.
  unfold qnew. destruct e as [[[[c0 q|k|g k|k sid|k sid r fin|k sid|k]|k sid|k sid rf|k L|k|k sid]| | | | | |]|k f|k];
    try (intro Hc; exact (False_ind _ Hc)). destruct (slot_at (fl (bx s)) k) as [sl|] eqn:Sl, (fc_at (fl (bx s)) k); try (intro Hc; exact (False_ind _ Hc)).
  intros [<-|[]]. exists g, k, sl. split; [reflexivity|]. split; [exact Sl|]. split; reflexivity.
Qed.

Lemma qnew_reset (s : bstate Q D E) e j : breset e j = true -> qnew W s e = [].
Proof.
  unfold breset, resets, qnew.
  destruct e as [[[[c0 q|k|g k|k sid|k sid r fin|k sid|k]|k sid|k sid rf|k L|k|k sid]| | | | | |]|k f|k]; try reflexivity; discriminate.
Qed.

(** INV121: initial states. *)
Theorem binv_init (s : bstate Q D E) : BInit d0 qd0 W s -> BInv lim p W s.
Proof.
  intros (Xi & Qc & Qs). pose proof (xinv_init lim d0 _ Xi) as I. destruct Xi as (_ & _ & Xs).
  split.
  - exact I.
  - rewrite Qs, Xs. reflexivity.
  - rewrite Qs. intros ? [].
  - rewrite Xs. intros ? [].
  - rewrite Qs. intros ? [].
  - intros k0 qc H _. rewrite Qc, nth_error_map in H. destruct (nth_error _ k0); [|discriminate]. injection H as <-. apply qconn_init.
  - intros k sl qc _ _ H _. rewrite Qc, nth_error_map in H. destruct (nth_error _ k); [|discriminate]. injection H as <-.
    apply qslot_reset. rewrite Qs. intros ? [].
Qed.

Lemma binv_bx (s : bstate Q D E) e s' l : BInv lim p W s -> bxstep lim d0 dec info qd0 p W s e = Some (s', l) -> BInv lim p W s'.
Proof.
  intros I H. unfold bxstep in H. destruct (bx_ok p s e) eqn:Ok; [|discriminate].
  destruct (xstep lim d0 dec info (bx s) e) as [(x', l0)|] eqn:X; [|discriminate]. injection H as <- _.
  pose proof (xinv_step lim d0 dec info _ _ _ _ (bi_x _ _ _ _ I) X) as I'.
  assert (Ks : map qkey (bqs s ++ qnew W s e) = map xkey (xss x')).
  { rewrite map_app, qnew_keys, (xstep_keys lim d0 dec info _ _ _ _ X), (bi_keys _ _ _ _ I). destruct e; reflexivity. }
  assert (Nd : NoDup (map qkey (bqs s ++ qnew W s e))) by (rewrite Ks; exact (xinv_nodup lim _ I')).
  split; cbn [bx bqc bqs].
  - exact I'.
  - exact Ks.
  - intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy|Hy].
    + destruct (bi_sub _ _ _ _ I y Hy) as (t & Ht & K & G). destruct (xstep_core lim d0 dec info _ _ _ _ t X Ht) as (t' & Ht' & K' & G').
      exists t'. split; [exact Ht'|]. split; congruence.
    + destruct (qnew_start s e y Hy) as (g & k & sl & -> & S & K & G).
      exists (mkStrm (k, sgen sl, 2 * snext sl + 1) g SOpen). split; [exact (xstep_start lim d0 dec info _ _ _ _ _ _ X S)|]. cbn. auto.
  - intros y' Hy' Sn. destruct (xstep_sent lim d0 dec info _ _ _ _ y' X Hy') as [(y & Hy & K & Sy)|[Sy|(k & f & sl & -> & S & K)]].
    + rewrite <- Sy in Sn. destruct (bi_gate _ _ _ _ I y Hy Sn) as (mt & M). exists mt. rewrite <- K. apply qmeth_at_app. exact M.
    + contradiction.
    + cbn in Ok. rewrite S in Ok. destruct (qmeth_at p (bqs s) _) as [mt|] eqn:M; [|discriminate]. exists mt. rewrite K. apply qmeth_at_app. exact M.
  - intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy|Hy]; [exact (bi_rec _ _ _ _ I y Hy)|].
    destruct (qnew_fresh s e y Hy) as (_ & _ & _ & _ & _ & R). exact R.
  - intros k qc Hq Er. rewrite qlift_nth in Hq. destruct (breset e k).
    + destruct (nth_error (bqc s) k); [|discriminate]. injection Hq as <-. apply qconn_init.
    + exact (bi_conn _ _ _ _ I k qc Hq Er).
  - intros j sl' qc S' L' Hq Er. rewrite qlift_nth in Hq.
    destruct (xstep_slot lim d0 dec info _ _ _ _ j sl' (bi_x _ _ _ _ I) X S' L') as (sl & S & [(R & G & L)|(R & G)]); rewrite R in Hq.
    + apply qslot_grow; [|exact Nd|intros y Hy; destruct (qnew_fresh s e y Hy) as (A1 & A2 & A3 & A4 & A5 & _); auto].
      apply (qslot_gen _ _ sl); [exact G|]. exact (bi_slot _ _ _ _ I j sl qc S L Hq Er).
    + destruct (nth_error (bqc s) j); [|discriminate]. injection Hq as <-. apply qslot_reset.
      rewrite (qnew_reset s e j R), app_nil_r. intros y Hy K1 K2.
      assert (Hk : In (qkey y) (map xkey (xss (bx s)))) by (rewrite <- (bi_keys _ _ _ _ I); apply in_map; exact Hy).
      apply in_map_iff in Hk. destruct Hk as (z & Kz & Hz).
      destruct (xinv_gen lim _ z (bi_x _ _ _ _ I) Hz) as (slz & Sz & Gz). rewrite Kz, K1, S in Sz. injection Sz as <-.
      rewrite Kz, K2, G in Gz. lia.
Qed.

(** A request-direction step on slot [k] that replaces one record. *)
Lemma binv_qset (s : bstate Q D E) k sl qc qc' x y y' : BInv lim p W s -> slot_at (fl (bx s)) k = Some sl ->
  nth_error (bqc s) k = Some qc -> qfind (bqs s) x = Some y -> qkey y' = x -> kslot x = k -> qsub y' = qsub y ->
  (forall mt, qmeth p y = Some mt -> qmeth p y' = Some mt) -> QRec W y' ->
  (qerr qc' = false -> QConnOK W qc') -> (slive sl = true -> qerr qc' = false -> QSlot (qset (bqs s) x y') k sl qc') ->
  BInv lim p W (mkB (bx s) (set_nth k qc' (bqc s)) (qset (bqs s) x y')).
Proof.
  intros I S Hq Y K Kx Sb M R Cq Sq. destruct (qfind_in _ _ _ Y) as (Hy & Ky).
  split; cbn [bx bqc bqs].
  - exact (bi_x _ _ _ _ I).
  - rewrite qset_keys by exact K. exact (bi_keys _ _ _ _ I).
  - intros y0 Hy0. destruct (in_qset _ _ _ _ Hy0) as [->|(Hy1 & _)]; [|exact (bi_sub _ _ _ _ I y0 Hy1)].
    destruct (bi_sub _ _ _ _ I y Hy) as (t & Ht & Kt & Gt). exists t. split; [exact Ht|]. split; congruence.
  - intros z Hz Sn. destruct (bi_gate _ _ _ _ I z Hz Sn) as (mt & Mt). exists mt. exact (qmeth_at_qset _ _ _ _ _ _ Y K M Mt).
  - intros y0 Hy0. destruct (in_qset _ _ _ _ Hy0) as [->|(Hy1 & _)]; [exact R|exact (bi_rec _ _ _ _ I y0 Hy1)].
  - intros j c Hc Er. rewrite nth_set_nth in Hc. destruct (Nat.eqb k j) eqn:Ej.
    + destruct (nth_error (bqc s) j); [|discriminate]. injection Hc as <-. exact (Cq Er).
    + exact (bi_conn _ _ _ _ I j c Hc Er).
  - intros j sl' c S' L' Hc Er. rewrite nth_set_nth in Hc. destruct (Nat.eqb k j) eqn:Ej.
    + apply Nat.eqb_eq in Ej. subst j. rewrite S in S'. injection S' as <-. rewrite Hq in Hc. injection Hc as <-. exact (Sq L' Er).
    + apply Nat.eqb_neq in Ej. apply qslot_other; [exact (bi_slot _ _ _ _ I j sl' c S' L' Hc Er)|exact K|congruence|eauto].
Qed.

(** A request-direction step on slot [k] that changes no record. *)
Lemma binv_qc (s : bstate Q D E) k sl qc qc' : BInv lim p W s -> slot_at (fl (bx s)) k = Some sl ->
  nth_error (bqc s) k = Some qc -> (qerr qc' = false -> QConnOK W qc') -> (slive sl = true -> qerr qc' = false -> QSlot (bqs s) k sl qc') ->
  BInv lim p W (mkB (bx s) (set_nth k qc' (bqc s)) (bqs s)).
Proof.
  intros I S Hq Cq Sq. split; cbn [bx bqc bqs]; try exact (bi_x _ _ _ _ I); try exact (bi_keys _ _ _ _ I);
    try exact (bi_sub _ _ _ _ I); try exact (bi_gate _ _ _ _ I); try exact (bi_rec _ _ _ _ I).
  - intros j c Hc Er. rewrite nth_set_nth in Hc. destruct (Nat.eqb k j) eqn:Ej.
    + destruct (nth_error (bqc s) j); [|discriminate]. injection Hc as <-. exact (Cq Er).
    + exact (bi_conn _ _ _ _ I j c Hc Er).
  - intros j sl' c S' L' Hc Er. rewrite nth_set_nth in Hc. destruct (Nat.eqb k j) eqn:Ej.
    + apply Nat.eqb_eq in Ej. subst j. rewrite S in S'. injection S' as <-. rewrite Hq in Hc. injection Hc as <-. exact (Sq L' Er).
    + exact (bi_slot _ _ _ _ I j sl' c S' L' Hc Er).
Qed.

Theorem binv_step (s : bstate Q D E) e s' l : BInv lim p W s -> bstep lim d0 dec info qd0 qdec p W s e = Some (s', l) ->
  BInv lim p W s'.
Proof.
  intros I H. destruct e as [e0|k f|k|k o n|k]; cbn [bstep] in H.
  - exact (binv_bx s e0 s' l I H).
  - destruct (qsend_shape s k f s' l H) as (sl & qc & y & st' & p' & S & L & Hq & Er & Y & C & A & _ & W1 & W2 & -> & _).
    rewrite cont_xwire in C. destruct (qfind_in _ _ _ Y) as (Hy & Ky).
    apply (binv_qset s k sl qc _ _ y _ I S Hq Y); try reflexivity; try exact Ky.
    + intros mt M. exact M.
    + exact (qrec_snd _ y p' f (bi_rec _ _ _ _ I y Hy) W2).
    + intros _. exact (qconn_snd _ qc f st' (bi_conn _ _ _ _ I k qc Hq Er) W1).
    + intros _ _. exact (qslot_send _ k sl qc f y st' p' (bi_slot _ _ _ _ I k sl qc S L Hq Er) Y C A).
  - destruct (qrecv_shape qdec p s k s' l H) as (sl & qc & f & rest & y & st1 & S & L & Hq & Er & Wq & Y & C & _ & Bx & Br).
    destruct s' as [x' cs' qs']. cbn [bx bqc bqs] in *. subst x'. destruct (qfind_in _ _ _ Y) as (Hy & Ky).
    destruct Br as [(_ & -> & -> & _)|(_ & W1 & W2 & ro' & e' & ev & blk & Ro & Rest)].
    + apply (binv_qc s k sl qc _ I S Hq); intros; discriminate.
    + destruct (qmsg (qlate (base (fl (bx s))) (k, sgen sl, xsid f)) y ev) as [[r m] evs] eqn:Qm.
      destruct Rest as (-> & -> & _). destruct (qrout_ev qdec qc f ro' e' ev blk Ro) as (Ro' & Ev).
      apply (binv_qset s k sl qc _ _ y _ I S Hq Y); try reflexivity; try exact Ky.
      * intros mt M. exact (qmsg_meth p y f _ ev r m evs mt Qm M).
      * exact (qrec_rcv W y f _ ev r m evs (bi_rec _ _ _ _ I y Hy) Qm W2 Ev).
      * intros _. exact (qconn_rcv W qc f rest ro' e' (bi_conn _ _ _ _ I k qc Hq Er) Wq W1).
      * intros _ _. exact (qslot_recv _ k sl qc f rest y st1 ro' e' r m evs (bi_slot _ _ _ _ I k sl qc S L Hq Er) Wq Y C Ro').
  - unfold qupd in H. destruct (slot_at (fl (bx s)) k) as [sl|] eqn:S; [|discriminate].
    destruct (nth_error (bqc s) k) as [qc|] eqn:Hq; [|discriminate].
    destruct (slive sl) eqn:L; [|discriminate]. destruct (qerr qc) eqn:Er; [discriminate|]. cbn [negb andb] in H.
    destruct (Nat.ltb 0 n); [|discriminate]. destruct o as [sid|].
    + destruct (qfind (bqs s) (k, sgen sl, sid)) as [y|] eqn:Y; [|discriminate]. injection H as <- _.
      destruct (qfind_in _ _ _ Y) as (Hy & Ky).
      apply (binv_qset s k sl qc _ _ y _ I S Hq Y); try reflexivity; try exact Ky.
      * intros mt M. exact M.
      * exact (qrec_upd W y n (bi_rec _ _ _ _ I y Hy)).
      * intros _. exact (qconn_upd W qc _ n (bi_conn _ _ _ _ I k qc Hq Er)).
      * intros _ _. exact (qslot_upd_str _ k sl qc sid y n (bi_slot _ _ _ _ I k sl qc S L Hq Er) Y).
    + injection H as <- _. apply (binv_qc s k sl qc _ I S Hq).
      * intros _. exact (qconn_upd W qc _ n (bi_conn _ _ _ _ I k qc Hq Er)).
      * intros _ _. exact (qslot_upd_conn _ k sl qc n (bi_slot _ _ _ _ I k sl qc S L Hq Er)).
  - unfold qarr in H. destruct (slot_at (fl (bx s)) k) as [sl|] eqn:S; [|discriminate].
    destruct (nth_error (bqc s) k) as [qc|] eqn:Hq; [|discriminate].
    destruct (slive sl) eqn:L; [|discriminate]. destruct (qerr qc) eqn:Er; [discriminate|]. cbn [negb andb] in H.
    destruct (qup qc) as [|(o, n) rest] eqn:U; [discriminate|]. destruct o as [sid|].
    + destruct (qfind (bqs s) (k, sgen sl, sid)) as [y|] eqn:Y; [|discriminate]. injection H as <- _.
      destruct (qfind_in _ _ _ Y) as (Hy & Ky).
      apply (binv_qset s k sl qc _ _ y _ I S Hq Y); try reflexivity; try exact Ky.
      * intros mt M. exact M.
      * exact (qrec_arr W y n (bi_rec _ _ _ _ I y Hy)).
      * intros _. exact (qconn_arr W qc _ n rest (bi_conn _ _ _ _ I k qc Hq Er) U).
      * intros _ _. exact (qslot_arr_str _ k sl qc sid y n rest (bi_slot _ _ _ _ I k sl qc S L Hq Er) U Y).
    + injection H as <- _. apply (binv_qc s k sl qc _ I S Hq).
      * intros _. exact (qconn_arr W qc _ n rest (bi_conn _ _ _ _ I k qc Hq Er) U).
      * intros _ _. exact (qslot_arr_conn _ k sl qc n rest (bi_slot _ _ _ _ I k sl qc S L Hq Er) U).
Qed.

Theorem binv_run (s : bstate Q D E) es s' ls : BInv lim p W s -> brun lim d0 dec info qd0 qdec p W s es = Some (s', ls) ->
  BInv lim p W s'.
Proof.
  revert s ls. induction es as [|e es IH]; cbn -[bstep]; intros s ls I H.
  - injection H as <- _. exact I.
  - destruct (bstep lim d0 dec info qd0 qdec p W s e) as [(s1, l)|] eqn:E1; [|discriminate].
    destruct (brun lim d0 dec info qd0 qdec p W s1 es) as [(s2, ls')|] eqn:R; [|discriminate]. injection H as <- _.
    exact (IH s1 ls' (binv_step s e s1 l I E1) R).
Qed.

Theorem binv_reach (s0 : bstate Q D E) es s ls : BInit d0 qd0 W s0 -> brun lim d0 dec info qd0 qdec p W s0 es = Some (s, ls) ->
  BInv lim p W s.
Proof. intros Hi H. exact (binv_run s0 es s ls (binv_init s0 Hi) H). Qed.

End Step.
