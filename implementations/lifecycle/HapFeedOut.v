(** * IV751 to IV757: what is written on of a request that is still arriving

    [HapFeed.slog] lets HAProxy write the head and the body of a request to
    the server connection while the rest of the body is still to come.  Here:
    which octets these are.

    For the request at hand, B_r is [d_data (cur ..)], the body octets that
    the demultiplexer has handed on so far, and B_w is what stands on the
    server connection behind the head ([body_put]).

    - [now_put]: while the body is still arriving and the stream has the
      server connection, everything put there is the whole texts of messages
      of earlier requests, in the order of the requests, and then a front
      part of [head_text] and B_r;
    - [body_prefix]: so B_w is a front part of B_r;
    - [not_done]: the writer is not at the end of the message before the end
      of the body has come;
    - [end_put]: with the request complete, what is put is a front part of
      the text of the whole message, and all of it once the writer is done;
    - [put_grows]: nothing that was put or sent is changed by a later step.

    That B_w is a front part of B_r is not in any rule of [HapFeed].  It is
    the case for every way in which the body may go on ([pad], two of them
    that differ at the next octet), by [HapFeed.whole_run] and [HapBackConn].

    Premise: [Goods], what [HapOutput.w_bytes] needs of a header section,
    for the requests read so far and the one at hand; [HapFeedSrc] has it
    from the client's octets.  Domain: at the request at hand, content of a
    known length of which something is still to come.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec FwdSer HapReqLine HapHeaders HapReq ReqFwd ReqFwdSp.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HapNext HapHtx HapEmit HapBack.
From IVLife Require Import HapReuse HapMany HapSafe HapOrigin HapBackConn HapOutput HapClose HapPtr HapInterim HapFeed.
From FvHttp Require HapReq.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The text of a message up to its body *)
Definition head_text (p : phi) (r : hrec) : bytes := qw_bytes_sp (mkQw hex (hl_m (hr_line r)) (hl_u (hr_line r)) (fwd_fields p r) QLen []).
Lemma text_cut p r : qw_bytes_sp (mkQw hex (hl_m (hr_line r)) (hl_u (hr_line r)) (fwd_fields p r) QLen (hr_data r)) = head_text p r ++ hr_data r.
Proof. unfold head_text, qw_bytes_sp, qser_sp. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body qpayload]. rewrite app_nil_r. repeat (rewrite <- ?app_assoc; cbn [app]). reflexivity. Qed.
Lemma text_is p r h : Good r -> D r = DFwd h -> W p h = Some (head_text p r ++ hr_data r).
Proof. intros G E. rewrite (w_bytes p r h G E), text_cut. reflexivity. Qed.

(** A front part of [a ++ z] for two [z] that differ at once. *)
Lemma front_two {T : Type} (a s r r' z z' : list T) (c c' : T) : a ++ c :: z = s ++ r -> a ++ c' :: z' = s ++ r' -> c <> c' -> exists t, a = s ++ t.
Proof.
  revert s. induction a as [|b a IH]; intros [|d s] E E' N; cbn in *; try (eexists; reflexivity).
  - exfalso. injection E as -> _. injection E' as -> _. exact (N eq_refl).
  - injection E as -> E. injection E' as E'. destruct (IH _ E E' N) as (t & ->). exists t. reflexivity.
Qed.

(** ** The octets only grow *)
Lemma back_more b v b' : bstep b v b' -> exists o o', b_put b' = b_put b ++ o /\ b_sent b' = b_sent b ++ o'.
Proof. destruct 1; cbn [b_put b_sent]; try (exists [], []; rewrite !app_nil_r; auto; fail); [exists o, []|exists [], x]; rewrite !app_nil_r; auto. Qed.
Lemma prog_more f K e p p' : pstep f K e p p' -> exists o o', b_put (p_back p') = b_put (p_back p) ++ o /\ b_sent (p_back p') = b_sent (p_back p) ++ o'.
Proof. intros S. destruct S; cbn [p_back]; try (exists [], []; rewrite !app_nil_r; auto; fail); eapply back_more; eassumption. Qed.
Theorem put_grows K Sg kf cap s l s' l' : sstep K Sg kf cap s l s' l' ->
  exists o o', b_put (p_back (p_of K s')) = b_put (p_back (p_of K s)) ++ o /\ b_sent (p_back (p_of K s')) = b_sent (p_back (p_of K s)) ++ o'.
Proof.
  intros S. destruct S; unfold p_of; cbn [s_q q_p]; try (exists [], []; rewrite !app_nil_r; auto; fail). eapply prog_more. eassumption.
Qed.
(** What the kernel accepted is a front part of what was put. *)
Definition Kept_order (b : bst) : Prop := b_put b = b_sent b ++ b_lost b ++ b_buf b /\ (b_err b = false -> b_lost b = []).
Lemma back_order b v b' : bstep b v b' -> Kept_order b -> Kept_order b'.
Proof.
  intros S (I1 & I2). destruct S; split; cbn [b_put b_sent b_lost b_buf b_err] in *; auto; try discriminate.
  - rewrite I1, <- !app_assoc. reflexivity.
  - rewrite I1, H, (I2 H1). cbn [app]. apply app_assoc.
  - rewrite app_nil_r. exact I1.
  - rewrite I1, H0. reflexivity.
Qed.
Theorem sent_order K Sg kf cap x s l : slog K Sg kf cap x s l -> Kept_order (p_back (p_of K s)).
Proof.
  induction 1 as [|s l s' l' R IH S]; [split; reflexivity|]. destruct S; unfold p_of in *; cbn [s_q q_p with_heap took gave p_back] in *; try exact IH.
  destruct H; cbn [p_back] in *; try exact IH; eapply back_order; eassumption.
Qed.

Section OUT.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (x : dst K).
Local Abbreviation Slog := (slog K Sg kf cap x).

Lemma back_run e q l : qlog K e q l -> exists es, brun b0 es (p_back (q_p q)).
Proof.
  induction 1 as [|p p' ic l R (es & IH) S Ex|p ic l a st t rest why R (es & IH) Bc Hl Bk Pn V11 Rs Ei Rd|p ic l a why r R (es & IH) Fc Hl Fs Ei]; cbn [q_p took gave p_back] in *; [exists []; constructor| |eauto|eauto].
  destruct S; cbn [p_back] in *; eauto; eexists; eapply BRS; eassumption.
Qed.

(** ** The premise *)
Definition Read_on (w : dst K) : Prop := d_st K w = MData \/ d_st K w = MDone.
Definition Goods (s : sst K) : Prop := forall w lin, In w (map i_end (f_kept K (s_f K s)) ++ [cur K (s_f K s)]) -> Read_on w -> d_line K w = Some lin -> Good (rec_now K w lin).
Definition Coming (w : dst K) : Prop := d_st K w = MData /\ hflag F_CLEN (d_flags K w) = true /\ (N.of_nat (length (d_data K w)) < d_body K w)%N.

(** One way for the body to go on: with [z]. *)
Definition pad (w : dst K) (z : bytes) : dst K := set_body K w MDone 0 (d_body K w) (d_data K w ++ z) (d_buf K w).
Definition ahead (f : front K) (z : bytes) : exec K := Exec K (f_from K f) (f_kept K f) (f_tr K f) (LOut, pad (cur K f) z).
Lemma pad_whole w lin h z : so_far K w = Some h -> d_line K w = Some lin -> Coming w -> (N.of_nat (length (d_data K w ++ z)) = d_body K w)%N ->
  let hs := shape (front_of (rec_now K w lin)) (d_data K w ++ z) true in D (rec_now K (pad w z) lin) = DFwd hs /\ Upto h hs z.
Proof.
  intros E El (Sd & Cl & Lt) L hs. unfold so_far in E. rewrite El, Sd in E. destruct (head_dom (rec_now K w lin) && negb (refused (rec_now K w lin))) eqn:Hd; [|discriminate E]. injection E as <-. apply andb_true_iff in Hd as (H1 & H2).
  split.
  - unfold D. rewrite dom_split. change (head_dom (rec_now K (pad w z) lin)) with (head_dom (rec_now K w lin)). rewrite H1. change (refused (rec_now K (pad w z) lin)) with (refused (rec_now K w lin)). apply negb_true_iff in H2. rewrite H2.
    unfold body_whole_b. cbn [rec_now hr_flags hr_len hr_data pad set_body d_flags d_body d_data]. rewrite Cl, L, N.eqb_refl. reflexivity.
  - exists (front_of (rec_now K w lin)), (d_data K w). split; [apply front_headed|]. split; [|reflexivity]. destruct z as [|c z]; [|reflexivity]. exfalso. rewrite app_nil_r in L. lia.
Qed.
Lemma ahead_ext s h lin z : so_far K (cur K (s_f K s)) = Some h -> d_line K (cur K (s_f K s)) = Some lin -> Coming (cur K (s_f K s)) -> (N.of_nat (length (d_data K (cur K (s_f K s)) ++ z)) = d_body K (cur K (s_f K s)))%N ->
  p_got (p_of K s) = S (nreq K (s_f K s)) -> Ext K s (ahead (s_f K s) z) (shape (front_of (rec_now K (cur K (s_f K s)) lin)) (d_data K (cur K (s_f K s)) ++ z) true) z.
Proof.
  intros E El Cm L G. destruct (pad_whole _ _ _ _ E El Cm L) as (HD & U). exists [pad (cur K (s_f K s)) z]. split; [reflexivity|]. right. split; [exact G|]. do 3 eexists. split; [reflexivity|]. rewrite E. split; [|split; [exact HD|exact U]].
  unfold rec_of. cbn [pad set_body d_st d_line]. rewrite El. reflexivity.
Qed.

(** ** What the server connection was given, for a run with whole messages *)
Lemma decided_text e n h : (forall w lin, In w (ends K e) -> Read_on w -> d_line K w = Some lin -> Good (rec_now K w lin)) -> Decided K e n h ->
  exists w lin, nth_error (ends K e) n = Some w /\ d_line K w = Some lin /\ D (rec_now K w lin) = DFwd h /\ forall p, text (p, h) = head_text p (rec_now K w lin) ++ d_data K w /\ Has_text (p, h).
Proof.
  intros G (w & c & En & Rc & Dc). exists w. unfold rec_of in Rc. destruct (d_st K w) eqn:Sd; try discriminate Rc. destruct (d_line K w) as [lin|] eqn:El; [|discriminate Rc]. injection Rc as <-. exists lin. split; [exact En|]. split; [reflexivity|]. split; [exact Dc|].
  intros p. pose proof (text_is p _ _ (G _ _ (nth_error_In _ _ En) (or_intror Sd) El) Dc) as T. unfold text, Has_text. cbn [fst snd]. rewrite T. eauto.
Qed.
Lemma whole_log e q l : (forall w lin, In w (ends K e) -> Read_on w -> d_line K w = Some lin -> Good (rec_now K w lin)) -> qlog K e q l -> HapBackConn.Inv (p_back (q_p q)) /\ Forall Has_text (b_log (p_back (q_p q))) /\
  exists ns, Forall2 (fun n x => Decided K e n (snd x)) ns (b_log (p_back (q_p q))) /\ StronglySorted lt ns /\ Forall (fun n => n < p_got (q_p q)) ns.
Proof.
  intros G R. destruct (owner _ _ _ _ R) as (ns & N1 & N2 & N3 & _). assert (T : Forall Has_text (b_log (p_back (q_p q)))).
  { clear N2 N3. induction N1 as [|n [p h] ns lg Hn _ IH]; constructor; [|exact IH]. destruct (decided_text _ _ _ G Hn) as (? & ? & ? & ? & ? & T). exact (proj2 (T p)). }
  destruct (back_run _ _ _ R) as (es & Br). split; [exact (HapBackConn.inv _ _ Br T)|]. split; [exact T|]. eauto.
Qed.
(** The messages of requests that were read before the one at hand. *)
Definition Earlier (f : front K) (l : list (phi * htx)) : Prop := exists ns, Forall2 (fun n x => exists w lin, nth_error (map i_end (f_kept K f)) n = Some w /\ d_line K w = Some lin /\ D (rec_now K w lin) = DFwd (snd x)) ns l /\ StronglySorted lt ns.
Lemma sorted_last ns n : StronglySorted lt (ns ++ [n]) -> StronglySorted lt ns /\ Forall (fun m => m < n) ns.
Proof.
  induction ns as [|a ns IH]; cbn; intros S; [split; constructor|]. apply StronglySorted_inv in S as (S & F). destruct (IH S) as (S' & F'). apply Forall_app in F as (F1 & F2). split; [constructor; assumption|]. constructor; [exact (Forall_inv F2)|exact F'].
Qed.
Lemma earlier_of f e ns l p h : (exists w, ends K e = map i_end (f_kept K f) ++ [w]) -> Forall2 (fun n x => Decided K e n (snd x)) ns (l ++ [(p, h)]) -> StronglySorted lt ns -> Forall (fun n => n < S (nreq K f)) ns -> Earlier f l.
Proof.
  intros (w0 & Ee) F S L. apply Forall2_app_inv_r in F as (ns1 & ns2 & F1 & F2 & ->). inversion F2 as [|n x0 ns3 l3 _ F3]; subst. inversion F3; subst. destruct (sorted_last _ _ S) as (S1 & Lt). exists ns1. split; [|exact S1].
  apply Forall_app in L as (_ & L). apply Forall_inv in L. clear F2 F3 S S1. induction F1 as [|m y ns l (w & c & En & Rc & Dc) _ IH]; constructor.
  - apply Forall_inv in Lt. rewrite Ee, nth_error_app1 in En by (rewrite length_map; unfold nreq in L; lia). unfold rec_of in Rc. destruct (d_st K w); try discriminate Rc. destruct (d_line K w) as [lin|] eqn:El; [|discriminate Rc]. injection Rc as <-. exists w, lin. auto.
  - apply IH. exact (Forall_inv_tail Lt).
Qed.

Lemma rest_len w : Coming w -> exists k, (N.of_nat (length (d_data K w) + S k) = d_body K w)%N.
Proof. intros (_ & _ & Lt). exists (N.to_nat (d_body K w) - length (d_data K w) - 1). lia. Qed.
Lemma skip_front (a b c d : bytes) : a ++ b = c ++ d -> exists t, b = skipn (length a) c ++ t.
Proof.
  intros E. destruct (Nat.le_gt_cases (length a) (length c)) as [L|L].
  - exists d. apply (f_equal (skipn (length a))) in E. rewrite skipn_app, skipn_all, Nat.sub_diag in E. rewrite skipn_app in E. replace (length a - length c) with 0 in E by lia. exact E.
  - exists b. rewrite skipn_all2 by lia. reflexivity.
Qed.

(** ** IV751 to IV753: while the body is arriving *)
Section NOW.
Variables (s : sst K) (l : lst) (h : htx) (lin : hline) (st : strm).
Hypotheses (R : Slog s l) (Gd : Goods s) (Got : p_got (p_of K s) = S (nreq K (s_f K s))) (Eh : so_far K (cur K (s_f K s)) = Some h) (El : d_line K (cur K (s_f K s)) = Some lin).
Hypotheses (Cu : b_cur (p_back (p_of K s)) = Some st) (At : s_h st = h).
Local Abbreviation w := (cur K (s_f K s)).
Local Abbreviation r := (rec_now K w lin).
Section COMING.
Hypothesis Cm : Coming w.
Lemma goods_ahead z : forall w0 lin0, In w0 (ends K (ahead (s_f K s) z)) -> Read_on w0 -> d_line K w0 = Some lin0 -> Good (rec_now K w0 lin0).
Proof.
  intros w0 lin0 I Ro E0. apply in_app_or in I as [I|[<-|[]]]; [apply Gd; [apply in_or_app; auto|exact Ro|exact E0]|]. cbn [x_end ahead snd] in *.
  destruct (Gd w lin0 ltac:(apply in_or_app; right; left; reflexivity) (or_introl (proj1 Cm)) E0) as [G1 G2 G3 G4]. split; [exact G1|exact G2|exact G3|exact G4].
Qed.
Lemma with_rest z : (N.of_nat (length (d_data K w ++ z)) = d_body K w)%N -> exists done r1,
  b_log (p_back (p_of K s)) = done ++ [(s_p st, h)] /\ Forall Has_text done /\ Earlier (s_f K s) done /\ b_put (p_back (p_of K s)) = concat (map text done) ++ s_put st /\
  (head_text (s_p st) r ++ d_data K w) ++ z = s_put st ++ r1 /\ (w_ph (fst (s_c st)) = PDone -> r1 = []).
Proof.
  intros L. set (hs := shape (front_of r) (d_data K w ++ z) true). destruct (whole_run _ _ _ _ _ _ _ R _ _ _ (ahead_ext s h lin z Eh El Cm L Got)) as (qs & ls & h1 & hs1 & att & Q1 & _ & Q3 & _ & Q5).
  destruct (Q5 Got _ Eh) as (-> & ->). clear Q5. fold hs in Q3. pose proof Q3 as [U Sm _ _ [(B1 & B2 & B3 & B4 & B5 & B6) Lg Bc] _ _].
  destruct (pad_whole _ _ _ _ Eh El Cm L) as (HD & _). fold hs in HD.
  destruct (whole_log _ _ _ (goods_ahead z) Q1) as ([_ _ _ _ (done & tl & part & E1 & E2 & Tl)] & T & ns & N1 & N2 & N3). rewrite Cu in Bc. destruct (b_cur (p_back (q_p qs))) as [ss|] eqn:Cs; [|destruct Bc]. destruct Bc as (C1 & C2 & C3 & C4).
  destruct att.
  2: { exfalso. destruct C3 as (_ & C3). destruct (upto_same _ _ _ U) as (_ & _ & C5 & _). rewrite At, C5 in C3. destruct z; [|discriminate C3]. rewrite app_nil_r in L. destruct Cm as (_ & _ & Lt). lia. }
  destruct C3 as (_ & C3). unfold HapBackConn.Tail in Tl. rewrite Cs in Tl. destruct Tl as (-> & -> & Wr). rewrite C1, C3 in *. destruct Lg as (l1 & p1 & L1 & L2). rewrite E1 in L2. apply app_inj_tail in L2 as (-> & L2). injection L2 as L2. subst p1.
  assert (Tx : W (s_p st) hs = Some (head_text (s_p st) r ++ d_data K w ++ z)).
  { refine (text_is (s_p st) (rec_now K (pad w z) lin) hs _ HD). apply (goods_ahead z (pad w z) lin); [apply in_or_app; right; left; reflexivity|right; reflexivity|exact El]. }
  destruct (written_prefix _ _ _ _ _ Tx Wr) as (r1 & E3). rewrite app_assoc in E3. exists l1, r1. rewrite C2 in *. split; [exact L1|]. split; [rewrite E1 in T; apply Forall_app in T as (T & _); exact T|].
  split; [|split; [rewrite <- B4; exact E2|split; [exact E3|]]].
  - rewrite E1 in N1. refine (earlier_of _ _ _ _ _ _ _ N1 N2 _); [exists (pad w z); reflexivity|]. destruct Sm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Sg1 & _). rewrite Sg1, Got in N3. exact N3.
  - intros Pd. rewrite (cfg_state _ _ _ C4) in Pd. pose proof (run_done _ _ _ _ Wr Pd) as Bs. destruct (s_c ss) as [w1 bs]. cbn [snd] in Bs. subst bs. pose proof (written_whole _ _ _ _ _ Tx Wr) as Ew. rewrite app_assoc, E3 in Ew. rewrite <- (app_nil_r (s_put st)) in Ew at 1. symmetry. exact (app_inv_head _ _ _ Ew).
Qed.
Theorem now_put : exists done r1, b_log (p_back (p_of K s)) = done ++ [(s_p st, h)] /\ Forall Has_text done /\ Earlier (s_f K s) done /\
  b_put (p_back (p_of K s)) = concat (map text done) ++ s_put st /\ head_text (s_p st) r ++ d_data K w = s_put st ++ r1.
Proof.
  destruct (rest_len _ Cm) as (k & Lk). assert (L : forall c, (N.of_nat (length (d_data K w ++ c :: repeat c k)) = d_body K w)%N) by (intros c; rewrite length_app; cbn [length]; rewrite repeat_length; exact Lk).
  destruct (with_rest _ (L Byte.x00)) as (done & r1 & A1 & A2 & A3 & A4 & A5 & _). destruct (with_rest _ (L Byte.x01)) as (_ & r2 & _ & _ & _ & _ & A5' & _).
  destruct (front_two _ _ _ _ _ _ _ _ A5 A5' ltac:(discriminate)) as (t & E). exists done, t. auto 10.
Qed.
Theorem not_done : w_ph (fst (s_c st)) <> PDone.
Proof.
  intros Pd. destruct (rest_len _ Cm) as (k & Lk). assert (L : forall c, (N.of_nat (length (d_data K w ++ c :: repeat c k)) = d_body K w)%N) by (intros c; rewrite length_app; cbn [length]; rewrite repeat_length; exact Lk).
  destruct (with_rest _ (L Byte.x00)) as (_ & r1 & _ & _ & _ & _ & A5 & D1). destruct now_put as (_ & r2 & _ & _ & _ & _ & E). rewrite (D1 Pd), app_nil_r in A5.
  apply (f_equal (@length _)) in A5, E. rewrite !length_app in A5, E. cbn [length] in A5. lia.
Qed.
End COMING.

(** ** IV755: with the request complete *)
Theorem end_put : d_st K w = MDone -> exists done r1, b_log (p_back (p_of K s)) = done ++ [(s_p st, h)] /\ Forall Has_text done /\ Earlier (s_f K s) done /\
  b_put (p_back (p_of K s)) = concat (map text done) ++ s_put st /\ head_text (s_p st) r ++ d_data K w = s_put st ++ r1 /\ (w_ph (fst (s_c st)) = PDone -> r1 = []).
Proof.
  intros Sd. destruct (whole_now _ _ _ Eh Sd) as (c & Rc & Dc). assert (Ec : c = r) by (unfold rec_of in Rc; rewrite Sd, El in Rc; injection Rc as <-; reflexivity). subst c.
  destruct (projection _ _ _ _ _ _ _ R ltac:(right; rewrite Rc; discriminate)) as (qs & ls & Q1 & [Sm _ (B1 & B2 & B3 & B4 & B5 & B6 & B7) Bc] & _).
  destruct (whole_log (to_exec K (s_f K s)) _ _ Gd Q1) as ([_ _ _ _ (done & tl & part & E1 & E2 & Tl)] & T & ns & N1 & N2 & N3). rewrite Cu in Bc. destruct (b_cur (p_back (q_p qs))) as [ss|] eqn:Cs; [|destruct Bc]. destruct Bc as (C1 & C2 & C3 & C4).
  unfold HapBackConn.Tail in Tl. rewrite Cs in Tl. destruct Tl as (-> & -> & Wr). rewrite C1, C2, C3, At in *. rewrite B4 in E2. rewrite B7 in *.
  pose proof (text_is (s_p st) r h (Gd _ _ ltac:(apply in_or_app; right; left; reflexivity) (or_intror Sd) El) Dc) as Tx.
  destruct (written_prefix _ _ _ _ _ Tx Wr) as (r1 & E3). exists done, r1. split; [exact E1|]. split; [rewrite E1 in T; apply Forall_app in T as (T & _); exact T|].
  split; [|split; [exact E2|split; [exact E3|]]].
  - rewrite E1 in N1. refine (earlier_of _ _ _ _ _ _ _ N1 N2 _); [exists w; reflexivity|]. destruct Sm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Sg1 & _). rewrite Sg1, Got in N3. exact N3.
  - intros Pd. rewrite <- C4 in Pd. pose proof (run_done _ _ _ _ Wr Pd) as Bs. destruct (s_c ss) as [w1 bs]. cbn [snd] in Bs. subst bs. pose proof (written_whole _ _ _ _ _ Tx Wr) as Ew. rewrite E3 in Ew. rewrite <- (app_nil_r (s_put st)) in Ew at 1. symmetry. exact (app_inv_head _ _ _ Ew).
Qed.

(** ** IV754: B_w and B_r *)
Definition body_put : bytes := skipn (length (head_text (s_p st) r)) (s_put st).
Theorem body_prefix : Coming w \/ d_st K w = MDone -> exists t, d_data K w = body_put ++ t.
Proof.
  intros [C|C]; [destruct (now_put C) as (_ & r1 & _ & _ & _ & _ & E)|destruct (end_put C) as (_ & r1 & _ & _ & _ & _ & E & _)]; exact (skip_front _ _ _ _ E).
Qed.
Theorem body_all : d_st K w = MDone -> w_ph (fst (s_c st)) = PDone -> body_put = d_data K w.
Proof.
  intros C Pd. destruct (end_put C) as (_ & r1 & _ & _ & _ & _ & E & N). rewrite (N Pd), app_nil_r in E. unfold body_put. rewrite <- E, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.
End NOW.

(** The stream that both connections point to is that of the request at hand. *)
Theorem attached_now s l h lin st a : Slog s l -> p_got (p_of K s) = S (nreq K (s_f K s)) -> so_far K (cur K (s_f K s)) = Some h -> d_line K (cur K (s_f K s)) = Some lin -> Coming (cur K (s_f K s)) \/ d_st K (cur K (s_f K s)) = MDone ->
  p_fcur (p_of K s) = Some a -> p_bcur (p_of K s) = Some a -> b_cur (p_back (p_of K s)) = Some st -> s_h st = h.
Proof.
  intros R Got Eh El Cm Fc Bc Cu. assert (X : exists e hs z, Ext K s e hs z).
  { destruct Cm as [Cm|Sd].
    - destruct (rest_len _ Cm) as (k & Lk). do 3 eexists. apply (ahead_ext s h lin (repeat Byte.x00 (S k)) Eh El Cm); [rewrite length_app, repeat_length; exact Lk|exact Got].
    - destruct (whole_now _ _ _ Eh Sd) as (c & Rc & Dc). exists (to_exec K (s_f K s)), h, [], [cur K (s_f K s)]. split; [reflexivity|]. right. split; [exact Got|]. do 3 eexists. split; [reflexivity|]. split; [exact Rc|]. rewrite Eh. split; [exact Dc|exact (upto_whole _ _ Dc)]. }
  destruct X as (e & hs & z & X). destruct (whole_run _ _ _ _ _ _ _ R _ _ _ X) as (qs & ls & h1 & hs1 & att & _ & _ & Q3 & _ & Q5). destruct (Q5 Got _ Eh) as (-> & ->). destruct Q3 as [_ _ _ _ [_ _ Bk] _ Bo]. rewrite (Bo a Fc Bc) in Bk. rewrite Cu in Bk.
  destruct (b_cur (p_back (q_p qs))); [|destruct Bk]. exact (proj1 (proj1 (proj2 (proj2 Bk)))).
Qed.
End OUT.
