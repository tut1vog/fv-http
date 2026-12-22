(** * MT51-MT54 (file MTSDCarrier): from a buffered HTTP/1.1 run to the SD v1.0 carrier

    MT51, the SD v1.0 objects used here, unchanged: a hop
    ([SDTrans.hop]: writer messages [wmsg], reader messages [rmsg] on a
    carrier), [SDTrans.HopSI] (every reader message starts at a writer
    anchor and stays in that writer's footprint), [SDGeneric.Exclusive]
    (two reader messages never share an anchor) and
    [SDAudit.BoundaryViolation].  [SDsafe H := HopSI H /\ Exclusive (hr H)];
    [sdsafe_nbv]: it excludes [BoundaryViolation]; [nbv_iff]: excluding
    [BoundaryViolation] is the double negation of the two clauses (the
    converse of [sdsafe_nbv] is a classical step, not taken).  The HTTP/1.1
    carrier is the byte offset on the connection, with SD's own
    [SDGenericH1.h1_w] / [h1_r] and [SDH1.ends].

    MT52, execution semantics.  [buf_exec]: every reachable run of the
    buffered back end [MTHttpBuf.bufC mr] has a [CompTrace] execution
    ([SDMsg.Exec]) in lock step: the final states are related by
    [MTHttpBuf.BRel], the front end's committed writes are the writes the
    run received ([MTHttpCrit.writes]), and SD's records of the
    execution, [SDMsg.recf] (consumption ends) and [SDMsg.recm] (message
    ends, for any report [me]), are the records [rf], [rm] read off the
    run.  The run's position is [pos b = b_dlv b - length (b_buf b)].

    [alphaX me x] is the SD carrier of a run: writer messages from the
    received writes, reader messages from the run's records.
    [alphaX_h1hop]: it is [SDTransChain.h1hop] of the lock-step execution,
    the hop SD already uses for executions.

    MT53, what the port observation carries.  [writes_obs]: the writer
    side is a function of the observation (the [BRecv] events);
    [got_obs] ([MTHttpCrit.buf_got_last]): so is the committed list.  The
    reader side is not: [reader_hidden] gives two readers and two
    reachable runs with the same port trace, one with [HopSI] of its
    carrier and one without.  The observation has no consumption offset;
    the reader's boundaries come from the parser.

    MT54, the abstraction obligation.  [alphaO o] reads a carrier from an
    observation alone: the writer messages of the received writes, and
    the first [length (last_got o)] of them as the reader messages.
    [carrier_factor]: for a reader that is faithful ([faithful_tr]),
    stable and reports faithful message ends ([SDMsg.MsgFaithful]), the
    run's carrier is [alphaO] of its observation.  The contract is the
    obligation: [alphaO_needs_contract] is a reachable run whose
    observation [alphaO] calls safe while its carrier violates [HopSI].
    [alphaO] is not a definition of safety; it is correct only on the
    contract's domain.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompSpec CompStream CompTrace ReqFwd ReqFwdSp InstH1 SpRun ChainRun PCHapImpl
  SDGeneric SDTrans SDCorrespondence SDSyntax SDGenericH1 SDH1 SDMsg SDContract SDTransChain SDAudit
  SDTransMulti SDTransJoint INVCore INVEvent PCCore PCComp MTSufficiency MTHttp MTHttpCompose MTHttpBuf MTHttpCrit.
Import ListNotations.

(** ** MT51 *)
Definition SDsafe {U} (H : hop U) : Prop := HopSI H /\ Exclusive (hr H).

Theorem sdsafe_nbv {U} (H : hop U) : SDsafe H -> ~ BoundaryViolation H.
Proof. intros (S & X) [N|N]; [exact (N S)|exact (N X)]. Qed.

Theorem nbv_iff {U} (H : hop U) : ~ BoundaryViolation H <-> ~ ~ HopSI H /\ ~ ~ Exclusive (hr H).
Proof.
  unfold BoundaryViolation. split.
  - intros N. split; intros M; apply N; [left|right]; exact M.
  - intros (A & B) [M|M]; [exact (A M)|exact (B M)].
Qed.

(** ** MT52: runs, records, the lock-step execution *)
Local Abbreviation pexec mr := (Exec byte qwrite request qw_bytes_sp qw_ok mr).

Definition pos (b : bst) : nat := b_dlv b - length (b_buf b).

Definition grows (b b' : bst) : bool := negb (Nat.eqb (length (b_got b')) (length (b_got b))).

Definition rf (h : list (tr bst bev)) : list nat :=
  flat_map (fun t => match t with (b, _, b') => if grows b b' then [pos b'] else [] end) h.

Definition rm (me : bytes -> nat) (h : list (tr bst bev)) : list nat :=
  flat_map (fun t => match t with (b, _, b') => if grows b b' then [pos b + me (b_buf b)] else [] end) h.

Definition wends (ws : list qwrite) : list nat := ends byte qwrite qw_bytes_sp ws.

Definition alphaX {mr} (me : bytes -> nat) (x : HRun (bufC mr)) : hop nat :=
  Hop (h1_w (wends (writes (fst x)))) (h1_r (rf (fst x)) (rm me (fst x))).

Lemma brel_pos b s : BRel b s -> pos b = s_pos _ _ _ s.
Proof. intros (_ & _ & Hp & _ & Ed & _ & _ & _ & Ln). unfold pos. lia. Qed.

Lemma rf_snoc h b e b' : rf (h ++ [(b, e, b')]) = rf h ++ (if grows b b' then [pos b'] else []).
Proof. unfold rf. rewrite flat_map_app. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma rm_snoc me h b e b' : rm me (h ++ [(b, e, b')]) = rm me h ++ (if grows b b' then [pos b + me (b_buf b)] else []).
Proof. unfold rm. rewrite flat_map_app. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma writes_snoc h b e b' : writes (h ++ [(b, e, b')]) = writes h ++ recv_of e.
Proof. unfold writes, recvs, evs. rewrite map_app, flat_map_app. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma grows_same b b' : length (b_got b') = length (b_got b) -> grows b b' = false.
Proof. intros E. unfold grows. rewrite E, Nat.eqb_refl. reflexivity. Qed.

Lemma grows_snoc b b' q : b_got b' = b_got b ++ [q] -> grows b b' = true.
Proof. intros E. unfold grows. rewrite E, length_app. cbn. destruct (Nat.eqb_spec (length (b_got b) + 1) (length (b_got b))); [lia|reflexivity]. Qed.

Lemma eqb_same (l l' : list request) : l' = l -> Nat.eqb (length l') (length l) = true.
Proof. intros ->. apply Nat.eqb_refl. Qed.

Lemma eqb_snoc (l : list request) q : Nat.eqb (length (l ++ [q])) (length l) = false.
Proof. rewrite length_app. cbn. destruct (Nat.eqb_spec (length l + 1) (length l)); [lia|reflexivity]. Qed.

Section Lock.
  Variable mr : rdr.

  Theorem buf_exec h b : HReach bst bev (fun b => b = binit) (hstepE (bufC mr)) h b ->
    exists s t, pexec mr (s :: t) /\ BRel b s /\ s_fwd _ _ _ s = writes h /\
      recf byte qwrite request (s :: t) = rf h /\
      forall me, recm byte qwrite request qw_bytes_sp me (s :: t) = rm me h.
  Proof.
    induction 1 as [b Ib|h b e b' R IH (St & _)].
    - subst b. exists (CompTrace.init byte qwrite request), []. split; [apply XInit|].
      split; [exact brel_init|]. split; [reflexivity|]. split; [reflexivity|]. intros me. reflexivity.
    - destruct IH as (s & t & X & Hr & Ef & Erf & Erm).
      pose proof Hr as (T & Fc & Hp & Hd & Ed & Eg & Ec & Sk & Ln).
      pose proof (brel_avail b s Hr) as Av. pose proof (brel_len b s Hr) as Lw. pose proof (brel_pos b s Hr) as Ps.
      destruct St as [b w Hw|b d H1 H2|b q r c Cl M|b Cl M|b Cl M|b].
      + eexists _, (s :: t). split; [eapply (XStep _ _ _ _ _ _ s t _ _ X); apply SWrite; [exact Hw|exact Fc]|].
        split; [exact (brel_recv b s w Hr Hw)|]. rewrite writes_snoc, rf_snoc. cbn [recv_of].
        rewrite grows_same by reflexivity. split; [cbn; rewrite Ef; reflexivity|].
        split; [rewrite recf_cons; cbn [s_got]; rewrite Nat.eqb_refl, Erf, app_nil_r; reflexivity|].
        intros me. rewrite recm_cons, rm_snoc, grows_same by reflexivity. cbn [s_got]. rewrite Nat.eqb_refl, Erm, app_nil_r. reflexivity.
      + eexists _, (s :: t).
        split; [eapply (XStep _ _ _ _ _ _ s t _ _ X); apply SDeliver; [rewrite <- Ed; exact H1|change (d <= length (pwire s)); lia]|].
        split; [exact (brel_dlv b s d Hr H1 H2)|]. rewrite writes_snoc, rf_snoc. cbn [recv_of].
        rewrite grows_same by reflexivity. split; [cbn; rewrite Ef, app_nil_r; reflexivity|].
        split; [rewrite recf_cons; cbn [s_got]; rewrite Nat.eqb_refl, Erf, app_nil_r; reflexivity|].
        intros me. rewrite recm_cons, rm_snoc, grows_same by reflexivity. cbn [s_got]. rewrite Nat.eqb_refl, Erm, app_nil_r. reflexivity.
      + eexists _, (s :: t).
        split; [eapply (XStep _ _ _ _ _ _ s t _ _ X); apply SReadAcc; [rewrite <- Ec; exact Cl|rewrite Av; exact M]|].
        pose proof (brel_acc b s q r c Hr) as Hr'.
        split; [exact Hr'|]. rewrite writes_snoc, rf_snoc. cbn [recv_of].
        rewrite (grows_snoc b _ q) by reflexivity. split; [cbn; rewrite Ef, app_nil_r; reflexivity|].
        split.
        * rewrite recf_cons. cbn [s_got]. rewrite eqb_snoc, Erf. f_equal. f_equal. symmetry. exact (brel_pos _ _ Hr').
        * intros me. rewrite recm_cons, rm_snoc, (grows_snoc b _ q) by reflexivity. cbn [s_got]. rewrite eqb_snoc, Erm, Av, Ps. reflexivity.
      + eexists _, (s :: t).
        split; [eapply (XStep _ _ _ _ _ _ s t _ _ X); apply SReadRej; [rewrite <- Ec; exact Cl|rewrite Av; exact M]|].
        split; [exact (brel_closed b s Hr)|]. rewrite writes_snoc, rf_snoc. cbn [recv_of].
        rewrite grows_same by reflexivity. split; [cbn; rewrite Ef, app_nil_r; reflexivity|].
        split; [rewrite recf_cons; cbn [s_got]; rewrite Nat.eqb_refl, Erf, app_nil_r; reflexivity|].
        intros me. rewrite recm_cons, rm_snoc, grows_same by reflexivity. cbn [s_got]. rewrite Nat.eqb_refl, Erm, app_nil_r. reflexivity.
      + exists s, (s :: t).
        split; [eapply (XStep _ _ _ _ _ _ s t _ _ X); apply SReadMore; [rewrite <- Ec; exact Cl|rewrite Av; exact M]|].
        split; [exact Hr|]. rewrite writes_snoc, rf_snoc. cbn [recv_of].
        rewrite grows_same by reflexivity. split; [rewrite Ef, app_nil_r; reflexivity|].
        split; [rewrite recf_cons, Nat.eqb_refl, Erf, app_nil_r; reflexivity|].
        intros me. rewrite recm_cons, rm_snoc, grows_same by reflexivity. rewrite Nat.eqb_refl, Erm, app_nil_r. reflexivity.
      + eexists _, (s :: t). split; [eapply (XStep _ _ _ _ _ _ s t _ _ X); apply SBClose|].
        split; [exact (brel_closed b s Hr)|]. rewrite writes_snoc, rf_snoc. cbn [recv_of].
        rewrite grows_same by reflexivity. split; [cbn; rewrite Ef, app_nil_r; reflexivity|].
        split; [rewrite recf_cons; cbn [s_got]; rewrite Nat.eqb_refl, Erf, app_nil_r; reflexivity|].
        intros me. rewrite recm_cons, rm_snoc, grows_same by reflexivity. cbn [s_got]. rewrite Nat.eqb_refl, Erm, app_nil_r. reflexivity.
  Qed.

  Theorem alphaX_h1hop me (x : HRun (bufC mr)) : HReachR (bufC mr) x ->
    exists s t, pexec mr (s :: t) /\ BRel (snd x) s /\ alphaX me x = h1hop byte qwrite request qw_bytes_sp me (s :: t) s.
  Proof.
    destruct x as [h b]. intros R. destruct (buf_exec h b R) as (s & t & X & Hr & Ef & Erf & Erm).
    exists s, t. split; [exact X|]. split; [exact Hr|]. unfold alphaX, h1hop, wends. cbn [fst snd].
    rewrite Ef, Erf, Erm. reflexivity.
  Qed.
End Lock.

(** ** MT53: what the observation carries *)
Lemma hbeta_writes mr (x : HRun (bufC mr)) : recvs (hbeta (bufC mr) x) = writes (fst x).
Proof. rewrite hbeta_buf. reflexivity. Qed.

Lemma hbeta_got mr (x : HRun (bufC mr)) : HReachR (bufC mr) x -> last_got (hbeta (bufC mr) x) = b_got (snd x).
Proof. destruct x as [h b]. intros R. rewrite hbeta_buf. symmetry. exact (buf_got_last mr h b R). Qed.

(** The writer side of the carrier is read off the observation. *)
Theorem writes_obs mr (x : HRun (bufC mr)) : hw (alphaX (mr := mr) (fun _ => 0) x) = h1_w (wends (recvs (hbeta (bufC mr) x))).
Proof. rewrite hbeta_writes. reflexivity. Qed.

(** Record lengths, for every reader. *)
Theorem rec_len mr h b : HReach bst bev (fun b => b = binit) (hstepE (bufC mr)) h b ->
  length (rf h) = length (b_got b) /\ forall me, length (rm me h) = length (b_got b).
Proof.
  induction 1 as [b Ib|h b e b' R (IHf & IHm) (St & _)]; [subst b; split; [reflexivity|intros; reflexivity]|].
  assert (G : (grows b b' = false /\ b_got b' = b_got b) \/ (grows b b' = true /\ length (b_got b') = S (length (b_got b)))).
  { destruct St; cbn [b_got]; try (left; split; [apply grows_same|]; reflexivity).
    right. split; [apply (grows_snoc _ _ q); reflexivity|rewrite length_app; cbn; lia]. }
  rewrite rf_snoc. split; [|intros me; rewrite rm_snoc]; destruct G as [(-> & E)|(-> & E)];
    rewrite ?app_nil_r, ?length_app, ?E; cbn [length]; rewrite ?IHf, ?IHm; try reflexivity; lia.
Qed.

(** ** MT54: a carrier read from the observation *)
Definition alphaO (o : list bev) : hop nat :=
  Hop (h1_w (wends (recvs o))) (h1_r (firstn (length (last_got o)) (wends (recvs o))) (firstn (length (last_got o)) (wends (recvs o)))).

Lemma h1_r_ext ce me ce' me' : length me = length me' ->
  (forall j, j < length me -> ms ce j = ms ce' j /\ nth j me 0 = nth j me' 0) -> h1_r ce me = h1_r ce' me'.
Proof.
  intros L H. unfold h1_r. rewrite L. apply map_ext_in. intros j Ij. apply in_seq in Ij.
  destruct (H j ltac:(lia)) as (E1 & E2). rewrite E1, E2. reflexivity.
Qed.

Lemma prev_firstn (l : list nat) g j : j <= g -> prev (firstn g l) j = prev l j.
Proof. intros L. destruct j as [|k]; [reflexivity|]. cbn [prev]. rewrite nth_firstn. destruct (Nat.ltb_spec k g); [reflexivity|lia]. Qed.

Lemma qw_bytes_sp_ne w : qw_bytes_sp w <> [].
Proof. unfold qw_bytes_sp, qser_sp. destruct (qw_m w); discriminate. Qed.

Lemma forall2_map {X Y Z} (Rr : X -> Z -> Prop) (f : Y -> Z) l1 l2 :
  Forall2 Rr l1 (map f l2) -> Forall2 (fun a b => Rr a (f b)) l1 l2.
Proof.
  revert l1. induction l2 as [|y l2 IH]; intros l1 F; inversion F; subst; constructor; [assumption|apply IH; assumption].
Qed.

(** ** MT57: what a faithful, stable reader preserves *)
Section Faithful.
  Variables (R : request -> request -> Prop) (mr : rdr).
  Hypotheses (Hf : faithful_tr qw_bytes_sp qw_full R qw_ok mr) (Hs : accept_stable mr).

  (** The commit criterion with the reader's own relation: SD-free, from [CompTrace.Inv]. *)
  Theorem faithful_commit x : HReachR (bufC mr) x -> CommitOK (fun q w => R q (qw_full w)) mr x.
  Proof.
    destruct x as [h b]. intros Rx. destruct (buf_exec mr h b Rx) as (s & t & X & Hr & Ef & _).
    pose proof Hr as (_ & _ & _ & _ & _ & Eg & _).
    pose proof (trace_safe _ _ _ _ qw_bytes_sp qw_full R qw_ok mr Hf Hs s (exec_reach _ _ _ _ _ _ s t X)) as (_ & (k & Lk & F) & _).
    unfold CommitOK, GotPrefix. cbn [fst snd]. rewrite Eg, <- Ef.
    exists (firstn k (s_fwd _ _ _ s)), (skipn k (s_fwd _ _ _ s)). split; [symmetry; apply firstn_skipn|].
    rewrite firstn_map in F. exact (forall2_map _ _ _ _ F).
  Qed.

  Variable me : bytes -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request qw_bytes_sp qw_ok mr me.

  Theorem carrier_factor x : HReachR (bufC mr) x -> alphaX me x = alphaO (hbeta (bufC mr) x).
  Proof.
    intros Rx. pose proof (hbeta_got mr x Rx) as Gx. destruct x as [h b].
    destruct (buf_exec mr h b Rx) as (s & t & X & Hr & Ef & Erf & Erm).
    pose proof Hr as (_ & _ & _ & _ & _ & Eg & _).
    destruct (exec_facts byte qwrite request request qw_bytes_sp qw_full R qw_ok mr Hf Hs me Hmf s t X) as (Lm & Lg & F).
    unfold alphaX, alphaO. rewrite hbeta_writes, Gx. cbn [fst snd]. rewrite Eg, <- Ef, <- Erf, <- (Erm me).
    f_equal. apply h1_r_ext.
    - rewrite Lm, length_firstn. unfold wends. rewrite length_ends'. lia.
    - intros j Lj. rewrite Lm in Lj. destruct (F j Lj) as (E1 & E2). split.
      + unfold ms at 2. rewrite prev_firstn by lia. unfold wends. rewrite prev_ends_cum by lia. exact E1.
      + rewrite E2, nth_firstn. destruct (Nat.ltb_spec j (length (s_got _ _ _ s))); [|lia].
        unfold wends. symmetry. apply nth_error_nth, ends_nth. lia.
  Qed.

  Theorem contract_sdsafe x : HReachR (bufC mr) x ->
    BridgeSafe (alphaX me x) /\ SDsafe (alphaX me x) /\ SDsafe (alphaO (hbeta (bufC mr) x)).
  Proof.
    intros Rx. destruct (alphaX_h1hop mr me x Rx) as (s & t & X & _ & E).
    destruct (h1_bridge qw_bytes_sp qw_full R qw_ok mr Hf Hs me Hmf (fun w _ => qw_bytes_sp_ne w) s t X) as (B & _).
    rewrite <- E in B. destruct B as (S & Xc & W).
    split; [exact (conj S (conj Xc W))|]. split; [exact (conj S Xc)|]. rewrite <- (carrier_factor x Rx). exact (conj S Xc).
  Qed.
End Faithful.

(** A reader that never closes on an accepted request: the consumption end is a faithful message end. *)
Corollary noclose_chain R mr x :
  faithful_tr qw_bytes_sp qw_full R qw_ok mr -> accept_stable mr -> (forall y q r c, mr y = MAcc q r c -> c = false) ->
  HReachR (bufC mr) x ->
  CommitOK (fun q w => R q (qw_full w)) mr x /\ SDsafe (alphaX (cons_end mr) x) /\
  alphaX (cons_end mr) x = alphaO (hbeta (bufC mr) x).
Proof.
  intros Hf Hs Nc Rx. pose proof (consumption_msgfaithful qw_bytes_sp qw_full R qw_ok mr Hf Nc) as Hmf.
  split; [exact (faithful_commit R mr Hf Hs x Rx)|]. split; [exact (proj1 (proj2 (contract_sdsafe R mr Hf Hs _ Hmf x Rx)))|].
  exact (carrier_factor R mr Hf Hs _ Hmf x Rx).
Qed.

(** ** MT53, MT54: witnesses on HTTP bytes (two copies of [ChainRun.w_post]) *)
Definition qp : request := qw_full w_post.
Definition nB : nat := length (qw_bytes_sp w_post).

Lemma nB_val : nB = 50.
Proof. vm_compute. reflexivity. Qed.

(** Two readers that take the same two requests from the same bytes:
    [mra] stops at the end of the first write, [mrb] after one byte. *)
Definition mra : rdr := fun x =>
  if Nat.eqb (length x) (nB + nB) then MAcc qp (skipn nB x) false
  else if Nat.eqb (length x) nB then MAcc qp [] false else MMore.
Definition mrb : rdr := fun x =>
  if Nat.eqb (length x) (nB + nB) then MAcc qp (skipn 1 x) false
  else if Nat.eqb (length x) (pred (nB + nB)) then MAcc qp [] false else MMore.

Lemma hr_step mr h b e b' : HReachR (bufC mr) (h, b) -> BBStep mr b e b' -> HReachR (bufC mr) (h ++ [(b, e, b')], b').
Proof. intros R S. exact (HNext _ _ _ _ h b e b' R (conj S Logic.I)). Qed.

Lemma hr_init mr : HReachR (bufC mr) ([], binit).
Proof. apply HInit. reflexivity. Qed.

Definition c1 : bst := BS (b_pend binit ++ qw_bytes_sp w_post) (b_dlv binit) (b_buf binit) (b_got binit) (b_closed binit).
Definition c2 : bst := BS (b_pend c1 ++ qw_bytes_sp w_post) (b_dlv c1) (b_buf c1) (b_got c1) (b_closed c1).
Definition c3 : bst :=
  BS (skipn ((nB + nB) - b_dlv c2) (b_pend c2)) (nB + nB) (b_buf c2 ++ firstn ((nB + nB) - b_dlv c2) (b_pend c2)) (b_got c2) (b_closed c2).
Definition acc (b : bst) (r : bytes) : bst :=
  BS (b_pend b) (b_dlv b) (skipn (length (b_buf b) - length r) (b_buf b)) (b_got b ++ [qp]) false.
Definition h3 : list (tr bst bev) := [(binit, BRecv w_post, c1); (c1, BRecv w_post, c2); (c2, BDlv (nB + nB), c3)].

Lemma reach3 mr : HReachR (bufC mr) (h3, c3).
Proof.
  pose proof (hr_step mr _ _ _ _ (hr_init mr) (BBRecv mr binit w_post qw_ok_post)) as R1.
  pose proof (hr_step mr _ _ _ _ R1 (BBRecv mr c1 w_post qw_ok_post)) as R2.
  pose proof (hr_step mr _ _ _ _ R2 (BBDlv mr c2 (nB + nB) ltac:(apply Nat.leb_le; vm_compute; reflexivity)
    ltac:(apply Nat.leb_le; vm_compute; reflexivity))) as R3.
  exact R3.
Qed.

Definition c4a : bst := acc c3 (skipn nB (b_buf c3)).
Definition c5a : bst := acc c4a [].
Definition c4b : bst := acc c3 (skipn 1 (b_buf c3)).
Definition c5b : bst := acc c4b [].
Definition xa : HRun (bufC mra) := (h3 ++ [(c3, BRead [qp] false, c4a); (c4a, BRead [qp; qp] false, c5a)], c5a).
Definition xb : HRun (bufC mrb) := (h3 ++ [(c3, BRead [qp] false, c4b); (c4b, BRead [qp; qp] false, c5b)], c5b).

Lemma reach_xa : HReachR (bufC mra) xa.
Proof.
  pose proof (hr_step mra _ _ _ _ (reach3 mra) (BBAcc mra c3 qp (skipn nB (b_buf c3)) false eq_refl
    ltac:(vm_compute; reflexivity))) as R4.
  pose proof (hr_step mra _ _ _ _ R4 (BBAcc mra c4a qp [] false eq_refl ltac:(vm_compute; reflexivity))) as R5.
  unfold xa. rewrite <- app_assoc in R5. exact R5.
Qed.

Lemma reach_xb : HReachR (bufC mrb) xb.
Proof.
  pose proof (hr_step mrb _ _ _ _ (reach3 mrb) (BBAcc mrb c3 qp (skipn 1 (b_buf c3)) false eq_refl
    ltac:(vm_compute; reflexivity))) as R4.
  pose proof (hr_step mrb _ _ _ _ R4 (BBAcc mrb c4b qp [] false eq_refl ltac:(vm_compute; reflexivity))) as R5.
  unfold xb. rewrite <- app_assoc in R5. exact R5.
Qed.

Lemma alphaX_xa : alphaX (cons_end mra) xa = Hop [WM 0 0 (iv 0 50); WM 1 50 (iv 50 100)] [RM 0 (iv 0 50); RM 50 (iv 50 100)].
Proof. vm_compute. reflexivity. Qed.

Lemma alphaX_xb : alphaX (cons_end mrb) xb = Hop [WM 0 0 (iv 0 50); WM 1 50 (iv 50 100)] [RM 0 (iv 0 1); RM 1 (iv 1 100)].
Proof. vm_compute. reflexivity. Qed.

Lemma alphaO_xb : alphaO (hbeta (bufC mrb) xb) = Hop [WM 0 0 (iv 0 50); WM 1 50 (iv 50 100)] [RM 0 (iv 0 50); RM 50 (iv 50 100)].
Proof. vm_compute. reflexivity. Qed.

Lemma safe2 : SDsafe (Hop [WM 0 0 (iv 0 50); WM 1 50 (iv 50 100)] [RM 0 (iv 0 50); RM 50 (iv 50 100)]).
Proof.
  split.
  - intros m [<-|[<-|[]]]; [exists (WM 0 0 (iv 0 50))|exists (WM 1 50 (iv 50 100))];
      (split; [cbn; auto|apply owns_refl]).
  - intros [|[|[|j]]] [|[|[|k]]] a b' Ea Eb E; cbn in *; try discriminate; try reflexivity;
      injection Ea as <-; injection Eb as <-; discriminate E.
Qed.

Lemma unsafe_b : ~ HopSI (Hop [WM 0 0 (iv 0 50); WM 1 50 (iv 50 100)] [RM 0 (iv 0 1); RM 1 (iv 1 100)]).
Proof.
  intros S. destruct (S (RM 1 (iv 1 100)) (or_intror (or_introl eq_refl))) as (w & [<-|[<-|[]]] & E & _); discriminate E.
Qed.

Lemma commit_two mr (x : HRun (bufC mr)) : b_got (snd x) = [qp; qp] -> writes (fst x) = [w_post; w_post] ->
  CommitOK (fun q w => req_sim q (qw_full w)) mr x.
Proof.
  intros Eg Ew. unfold CommitOK, GotPrefix. rewrite Eg, Ew. exists [w_post; w_post], [].
  split; [reflexivity|]. repeat constructor; apply req_sim_refl.
Qed.

(** MT53: the same observation, one carrier with [HopSI] and one without;
    both runs satisfy the commit criterion with request semantics. *)
Theorem reader_hidden :
  HReachR (bufC mra) xa /\ HReachR (bufC mrb) xb /\ hbeta (bufC mra) xa = hbeta (bufC mrb) xb /\
  SDsafe (alphaX (cons_end mra) xa) /\ ~ HopSI (alphaX (cons_end mrb) xb) /\
  CommitOK (fun q w => req_sim q (qw_full w)) mra xa /\ CommitOK (fun q w => req_sim q (qw_full w)) mrb xb.
Proof.
  split; [exact reach_xa|]. split; [exact reach_xb|]. split; [rewrite !hbeta_buf; reflexivity|].
  split; [rewrite alphaX_xa; exact safe2|]. split; [rewrite alphaX_xb; exact unsafe_b|].
  split; apply commit_two; reflexivity.
Qed.

(** The reader [mrb] is not faithful: it stops inside the first write. *)
Theorem mrb_not_faithful R : ~ faithful_tr qw_bytes_sp qw_full R qw_ok mrb.
Proof.
  intros (_ & F). destruct (F w_post (qw_bytes_sp w_post) qp (skipn 1 (qw_bytes_sp w_post ++ qw_bytes_sp w_post)) false
    qw_ok_post ltac:(vm_compute; reflexivity)) as (_ & [E|(E & _)]); [|discriminate E].
  apply (f_equal (@length byte)) in E. revert E. vm_compute. discriminate.
Qed.

(** MT54: off the contract, [alphaO] is wrong. *)
Theorem alphaO_needs_contract :
  HReachR (bufC mrb) xb /\ SDsafe (alphaO (hbeta (bufC mrb) xb)) /\ ~ SDsafe (alphaX (cons_end mrb) xb) /\
  forall R, ~ faithful_tr qw_bytes_sp qw_full R qw_ok mrb.
Proof.
  split; [exact reach_xb|]. split; [rewrite alphaO_xb; exact safe2|].
  split; [intros (S & _); rewrite alphaX_xb in S; exact (unsafe_b S)|exact mrb_not_faithful].
Qed.

(** No map from observations decides the carrier's [HopSI] for both readers. *)
Corollary no_obs_decider : ~ exists Phi : list bev -> Prop,
  (forall x, HReachR (bufC mra) x -> (HopSI (alphaX (cons_end mra) x) <-> Phi (hbeta (bufC mra) x))) /\
  (forall x, HReachR (bufC mrb) x -> (HopSI (alphaX (cons_end mrb) x) <-> Phi (hbeta (bufC mrb) x))).
Proof.
  intros (Phi & A & B). destruct reader_hidden as (Ra & Rb & E & (Sa & _) & Nb & _).
  apply Nb, (B xb Rb). rewrite <- E. apply (A xa Ra). exact Sa.
Qed.
