(** * DELTA-V-B (file PoolLinked): what the programs of the whole owe each other

    Over the executions of [PoolWorld].  In the domain ([Domain_p]: what the
    proxy read can be passed on)
    - the origin gives on each connection a response for each request there,
      whoever asked, and the proxy reads each at its place ([Conn]);
    - what a client is given is made of the response that is noted for its
      own request ([ln_pass]);
    - each client reads its responses at their places ([ln_reads]).
    [linked_all]: this holds at each moment of every execution.

    Whether the origin made the response for that request, and whether what
    [Message] a client keeps is right, is not said here.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFOctets HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqAgree RespAgree PartRead BodyFacts.
From DMJoint Require PassOn.
From IVPair Require Import ClientTexts ClientRun GoodText PoolView PoolLoans PoolAlone PoolPick PoolMade PoolSides PoolWorld.
From IVPair Require ClientOwn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Module CO := IVPair.ClientOwn.
Module W := DMNgxProxy.NgxProxyWide.


(** ** Small facts of a step of the proxy *)
Section STEP.
Variables (cd : D.code) (host : list Z).
Local Abbreviation Pstep := (X.pstep cd host).
Lemma moved_off t : X.tx_on t = None -> X.tx_on (moved 0 t) = None.
Proof. destruct t as [x|]; [|reflexivity]. unfold X.tx_on, moved. cbn. now destruct (X.t_ph x). Qed.
Lemma on_keeps p p' c : Pstep p p' -> X.tx_on (X.p_tx p) = Some c -> X.tx_on (X.p_tx p') = Some c \/ X.tx_on (X.p_tx p') = None.
Proof.
  intros S. destruct S; cbn [X.p_tx]; auto; try discriminate; try (intros O; left; exact O); try (intros O; right; reflexivity); try (intros [= ->]; right; reflexivity); unfold X.tx_on; cbn [X.t_ph];
    try (match goal with |- context [if X.over ?f then _ else _] => destruct (X.over f) end); intros O; auto.
Qed.
Lemma on_from p p' c : Pstep p p' -> X.tx_on (X.p_tx p') = Some c -> X.tx_on (X.p_tx p) = Some c \/ X.tx_on (X.p_tx p) = None.
Proof.
  intros S. destruct S; cbn [X.p_tx]; auto; try discriminate; try (intros O; left; exact O); try (intros O; right; reflexivity); unfold X.tx_on; cbn [X.t_ph];
    try (match goal with |- context [if X.over ?f then _ else _] => destruct (X.over f) end); intros O; auto.
Qed.
Lemma src_from p p' c i m : Pstep p p' -> X.tx_on (X.p_tx p) <> Some c -> In (i, Some (c, m)) (X.p_src p') -> In (i, Some (c, m)) (X.p_src p).
Proof.
  intros S N I. destruct S; cbn [X.p_tx X.p_src] in *; auto; apply in_app_or in I as [I|[I|[]]]; auto; try discriminate I. injection I as _ -> _. destruct (N eq_refl).
Qed.
Lemma shape_next p p' u' : Pstep p p' -> (X.p_cs p = [] \/ exists u, X.p_cs p = [u] /\ Shape (X.p_tx p) u) -> X.p_cs p' = [u'] -> Shape (X.p_tx p') u'.
Proof.
  intros S [E|(u & E & Sh)] E'.
  - destruct S; cbn [X.p_cs X.p_tx] in *; try (subst cs; discriminate E'); try (subst cs; match goal with H : nth_error [] ?k = Some _ |- _ => destruct k; discriminate H end). subst cs. cbn in E'. injection E' as <-. apply shape_new.
  - destruct p as [n cs t sr], p' as [n' cs' t' sr']. cbn [X.p_cs X.p_tx] in *. subst. exact (shape_step cd host _ _ _ _ _ _ _ _ S Sh).
Qed.
End STEP.
Lemma shape_tx t t' u : Shape t u -> X.tx_on t <> Some 0 -> X.tx_on t' <> Some 0 -> Shape t' u.
Proof. intros (A & B) N N'. split; [exact (XF.conn_off _ _ _ _ A N N')|exact B]. Qed.

Section WORLD.
Variables (cc : nat -> ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation side w k := (q_n (m_cl (w_px w) k)).
Local Abbreviation con w c := (nth_error (m_cs (w_px w)) c).
Local Abbreviation pstep_w := (PoolWorld.pstep_w cc cd1 cd2 hostv).
Local Abbreviation phist_w := (PoolWorld.phist_w cc cd1 cd2 hostv).
Local Abbreviation Basic := (PoolWorld.Basic cd1 cd2 hostv).
Local Abbreviation ba_px := (PoolWorld.ba_px cd1 cd2 hostv).
Local Abbreviation ba_own := (PoolWorld.ba_own cd1 cd2 hostv).
Local Abbreviation ba_up := (PoolWorld.ba_up cd1 cd2 hostv).
Local Abbreviation ba_or := (PoolWorld.ba_or cd1 cd2 hostv).
Local Abbreviation ba_none := (PoolWorld.ba_none cd1 cd2 hostv).
Local Abbreviation ba_sent := (PoolWorld.ba_sent cd1 cd2 hostv).
Local Abbreviation ba_got := (PoolWorld.ba_got cd1 cd2 hostv).
Local Abbreviation basic_all := (PoolWorld.basic_all cc cd1 cd2 hostv).
Local Abbreviation con_goes := (PoolWorld.con_goes cd1 hostv).
Local Abbreviation pstart_w := PoolWorld.pstart_w.
(** The domain: what the proxy read of each client can be passed on. *)
Definition Domain_p (w : world) : Prop := forall k, Reach hostv (as_one (w_px w) k).
Lemma domain_less w w' : pstep_w w w' -> Domain_p w' -> Domain_p w.
Proof.
  intros S Do. destruct S as [k e k' _ _ _|k p' S _ _ _|c u o' _ _ _]; try exact Do. intros j. specialize (Do j). cbn [w_px] in Do. destruct (Nat.eq_dec j k) as [->|N].
  - refine (reach_less hostv (as_one (w_px w) k) _ _ Do). cbn. rewrite Nat.eqb_refl. exact (NgxFacts.on_lives _ _ (proj1 (XF.pstep_onward _ _ _ _ S))).
  - refine (reach_less hostv (as_one (w_px w) j) _ _ Do). cbn. destruct (Nat.eqb_spec j k); [contradiction|]. apply more_refl.
Qed.
Lemma domain_all_p h M : phist_w h M -> Domain_p (h M) -> forall k, k <= M -> Domain_p (h k).
Proof.
  intros H Do k K. assert (G : forall d, d <= M -> Domain_p (h (M - d))).
  { induction d as [|d IH]; intros L; [now rewrite Nat.sub_0_r|]. refine (domain_less _ (h (M - d)) _ (IH ltac:(lia))). replace (M - d) with (S (M - S d)) by lia. apply (Hist.hi_step _ _ _ _ H). lia. }
  replace k with (M - (M - k)) by lia. apply G. lia.
Qed.

(** ** Who has a connection *)
Definition Held_by (s : mst) (c : nat) (t : option X.tx) : Prop :=
  (exists k, X.tx_on (q_tx (m_cl s k)) = Some c /\ t = moved 0 (q_tx (m_cl s k))) \/ ((forall k, X.tx_on (q_tx (m_cl s k)) <> Some c) /\ t = None).
(** All that is asked of the state is that no two clients have one connection
    ([Single]), so the same holds of executions with more steps
    (ChunkWorld). *)
Lemma held_one_by s c t k : Single s -> Held_by s c t -> X.tx_on (q_tx (m_cl s k)) = Some c -> t = moved 0 (q_tx (m_cl s k)).
Proof. intros R [(j & O & ->)|(N & _)] Ok; [|destruct (N _ Ok)]. now rewrite (R _ _ _ O Ok). Qed.
Lemma held_one s c t k : mrun cd1 (zs hostv) s -> Held_by s c t -> X.tx_on (q_tx (m_cl s k)) = Some c -> t = moved 0 (q_tx (m_cl s k)).
Proof. intros R. exact (held_one_by _ _ _ _ (run_single _ _ _ R)). Qed.
Lemma held_free_by s c t k p' : Alone s k p' -> Held_by s c t -> X.tx_on (q_tx (m_cl s k)) = None -> X.tx_on (X.p_tx p') = Some c -> t = None.
Proof. intros Al [(j & O & ->)|(_ & E)] N O'; [|exact E]. assert (j <> k) by congruence. destruct (proj2 (Al _ _ H O) O'). Qed.
Lemma held_free s c t k p' : mrun cd1 (zs hostv) s -> X.pstep cd1 (zs hostv) (as_one s k) p' -> Alone s k p' -> Held_by s c t -> X.tx_on (q_tx (m_cl s k)) = None -> X.tx_on (X.p_tx p') = Some c -> t = None.
Proof. intros _ _. exact (held_free_by _ _ _ _ _). Qed.
Lemma after_at s k p' : m_cl (after s k p') k = Cl (X.p_n p') (X.p_tx p') (X.p_src p'). Proof. cbn. now rewrite Nat.eqb_refl. Qed.
Lemma after_off s k p' j : j <> k -> m_cl (after s k p') j = m_cl s j. Proof. intros N. cbn. destruct (Nat.eqb_spec j k); [contradiction|reflexivity]. Qed.
(** The client [k] has the connection now, or had it. *)
Definition Has (s : mst) (k : nat) (p' : X.pst) (c : nat) : Prop := X.tx_on (q_tx (m_cl s k)) = Some c \/ (X.tx_on (q_tx (m_cl s k)) = None /\ X.tx_on (X.p_tx p') = Some c).
Lemma has_or s k p' c : X.pstep cd1 (zs hostv) (as_one s k) p' -> Has s k p' c \/ (X.tx_on (q_tx (m_cl s k)) <> Some c /\ X.tx_on (X.p_tx p') <> Some c).
Proof.
  intros S. destruct (on_dec c (q_tx (m_cl s k))) as [O|O]; [left; left; exact O|]. destruct (on_dec c (X.p_tx p')) as [O'|O']; [|right; auto]. left. right. split; [|exact O']. destruct (on_from _ _ _ _ _ S O') as [Q|Q]; [contradiction|exact Q].
Qed.
Lemma held_next_by s c t k p' : Single s -> Alone s k p' -> Held_by s c t ->
  (Has s k p' c -> Held_by (after s k p') c (only c (X.p_tx p'))) /\
  (X.tx_on (q_tx (m_cl s k)) <> Some c -> X.tx_on (X.p_tx p') <> Some c -> Held_by (after s k p') c t /\ (t = None \/ nth_error (X.p_cs p') c = nth_error (m_cs s) c)).
Proof.
  intros R Al Hb. split.
  - intros Ha. destruct (on_dec c (X.p_tx p')) as [O'|O'].
    + left. exists k. rewrite after_at. cbn [q_tx]. split; [exact O'|exact (only_on _ _ O')].
    + right. split; [|exact (only_off _ _ O')]. intros j. destruct (Nat.eq_dec j k) as [->|N]; [rewrite after_at; exact O'|rewrite after_off by exact N]. intros Oj. destruct Ha as [O|(_ & O)]; [|contradiction]. exact (N (R _ _ _ Oj O)).
  - intros N N'. destruct Hb as [(j & O & ->)|(Nn & ->)].
    + assert (Nj : j <> k) by (intros ->; contradiction). split; [left; exists j; rewrite after_off by exact Nj; auto|right; exact (proj1 (Al _ _ Nj O))].
    + split; [|auto]. right. split; [|reflexivity]. intros j. destruct (Nat.eq_dec j k) as [->|Nj]; [rewrite after_at; exact N'|rewrite after_off by exact Nj; apply Nn].
Qed.
Lemma held_next s c t k p' : mrun cd1 (zs hostv) s -> X.pstep cd1 (zs hostv) (as_one s k) p' -> Alone s k p' -> Held_by s c t ->
  (Has s k p' c -> Held_by (after s k p') c (only c (X.p_tx p'))) /\
  (X.tx_on (q_tx (m_cl s k)) <> Some c -> X.tx_on (X.p_tx p') <> Some c -> Held_by (after s k p') c t /\ (t = None \/ nth_error (X.p_cs p') c = nth_error (m_cs s) c)).
Proof. intros R _. exact (held_next_by _ _ _ _ _ (run_single _ _ _ R)). Qed.

(** ** What holds of all of them together *)
Record Conn (w : world) (c : nat) : Prop := mkConn {
  cn_use : exists t, Held_by (w_px w) c t /\ forall u, con w c = Some u -> Shape t u /\ RespAgree.Reads (D.s_resp (w_or w c)) u t;
  cn_gives : Giving hostv (twin (w_px w) c) (w_or w c) }.
Record Linked_p (w : world) : Prop := mkLinkedP {
  ln_conn : forall c, Conn w c;
  ln_pass : forall k c, PO.AllPassed hostv (mine (w_px w) k c) (D.s_resp (w_or w c));
  ln_reads : forall k, CO.Reads (w_ev w k) (w_cl w k) (side w k) }.
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Exp : Expecting cd2).
Lemma linked_start w : pstart_w w -> Linked_p w.
Proof.
  intros [A B C E]. split.
  - intros c. split; rewrite ?C, ?E.
    + exists None. split; [right; split; [intros k; discriminate|reflexivity]|]. intros u Q. destruct c; discriminate Q.
    + split; [intros [|i] e Q; discriminate Q|reflexivity|discriminate].
  - intros k c. rewrite C. intros i k0 m [].
  - intros k. rewrite A, B, C. split; try discriminate; try reflexivity; try contradiction.
    + exists []. reflexivity.
    + intros [|i] e Q; discriminate Q.
    + intros [|i] x Q; discriminate Q.
    + exists []. split; reflexivity.
Qed.
Lemma its_texts_p w k : Basic w -> Forall2 (fun o a => exists cl, ReqOctets strict o a cl) (map text_at (starts_of (w_ev w k))) (c_sent (w_cl w k)).
Proof. intros B. destruct (ba_own _ B k) as [_ S T _ _]. rewrite <- S. clear S. induction T as [|x l H _ IH]; cbn; constructor; [exact H|exact IH]. Qed.
Lemma its_octets_p w k : Basic w -> exists z, octz (concat (map text_at (starts_of (w_ev w k)))) = D.s_got (side w k) ++ z.
Proof. intros B. destruct (ba_own _ B k) as [L _ _ _ _]. destruct (ba_up _ B k) as (z & Ez). rewrite L, octz_app, Ez, <- app_assoc. eauto. Qed.
Lemma sends_p w c : Basic w -> Domain_p w -> Conn w c -> Sends hostv (twin (w_px w) c) (w_or w c).
Proof.
  intros B Do [(t & _ & H) _]. apply (twin_sends cd1 hostv Ct1 Nh _ (ba_px _ B) Do c _ t).
  - intros u E. split; [exact (proj1 (H _ E))|exact (ba_sent _ B _ _ E)].
  - intros E. now rewrite (ba_none _ B _ E).
Qed.
Lemma fed_p w c q t sr : Basic w -> Fed (D.s_resp (w_or w c)) (X.P q (con_at (m_cs (w_px w)) c) t sr).
Proof.
  intros B. unfold Fed, con_at. cbn [X.p_cs]. destruct (con w c) as [u|] eqn:E; [|exact Logic.I]. split; [|constructor]. destruct (ba_got _ B _ _ E) as (z & Ez).
  change texts with DMNginx.NgxFacts.texts. rewrite (O.origin_text _ _ (ba_or _ B c)). unfold octz in *. rewrite map_app, Ez, <- app_assoc. eauto.
Qed.
(** Nothing of it is being read, so where the reading is says nothing. *)
Lemma pass_over E p p' : PO.AllPassed hostv p E -> More (D.s_lives (X.p_n p)) (D.s_lives (X.p_n p')) -> More (asked p) (asked p') ->
  (forall i m, In (i, Some (0, m)) (X.p_src p') -> In (i, Some (0, m)) (X.p_src p) /\ forall e, XL.FE (X.p_n p) i e -> XL.FE (X.p_n p') i e) ->
  (forall i k m, In (i, Some (k, m)) (X.p_src p') -> k = 0) -> (forall x f c cl, X.p_tx p' = Some x -> X.t_ph x <> X.TBody 0 f c cl) -> PO.AllPassed hostv p' E.
Proof.
  intros Al M1 M2 Fe Z0 Nb i k m I. pose proof (Z0 _ _ _ I) as ->. destruct (Fe _ _ I) as (I0 & Fi). destruct (Al _ _ _ I0) as (_ & q & r & r' & P). split; [reflexivity|]. exists q, r, r'.
  refine (PO.pass_same _ _ _ _ _ _ _ _ _ M1 M2 Fi _ P). intros t _ u cs x f c cl _ Et Ph. destruct (Nb _ _ _ _ Et Ph).
Qed.
Lemma asked_con cs cs' c n n' t t' sr sr' : (forall u, nth_error cs c = Some u -> exists u', nth_error cs' c = Some u' /\ XF.UOn u u') -> More (asked (X.P n (con_at cs c) t sr)) (asked (X.P n' (con_at cs' c) t' sr')).
Proof. intros H. unfold asked, con_at. cbn [X.p_cs]. destruct (nth_error cs c) as [u|]; [|eexists; reflexivity]. destruct (H u eq_refl) as (u' & -> & On). exact (XF.uo_att _ _ On). Qed.
Lemma off_body c t x f d cl : only c t = Some x -> X.tx_on t <> Some c -> X.t_ph x <> X.TBody 0 f d cl.
Proof. intros E N. rewrite (only_off _ _ N) in E. discriminate E. Qed.

Section POOL.
Variables (w : world) (k : nat) (p' : X.pst).
Hypotheses (Ba : Basic w) (Do : Domain_p w) (Ln : Linked_p w) (S : X.pstep cd1 (zs hostv) (as_one (w_px w) k) p') (Al : Alone (w_px w) k p').
Local Abbreviation s := (w_px w).
Local Abbreviation s' := (after (w_px w) k p').
Local Abbreviation E_ c := (D.s_resp (w_or w c)).
Lemma pool_reads c : Has s k p' c -> (forall u', nth_error (X.p_cs p') c = Some u' -> Shape (only c (X.p_tx p')) u' /\ RespAgree.Reads (E_ c) u' (only c (X.p_tx p'))) /\ PO.AllPassed hostv (mine s' k c) (E_ c).
Proof.
  intros Ha. pose proof (ba_px _ Ba) as R. destruct (ln_conn _ Ln c) as [(t & Hb & Hc) Gi]. pose proof (ln_pass _ Ln k c) as Pa. set (p := as_one s k) in *.
  assert (On : X.tx_on (q_tx (m_cl s k)) = Some c \/ X.tx_on (q_tx (m_cl s k)) = None) by (destruct Ha as [O|(O & _)]; auto).
  assert (Tt : X.tx_on (q_tx (m_cl s k)) = Some c -> t = moved 0 (q_tx (m_cl s k))) by exact (held_one _ _ _ _ R Hb).
  assert (Tn : X.tx_on (q_tx (m_cl s k)) = None -> t = None) by (intros O; destruct Ha as [O2|(_ & O2)]; [congruence|exact (held_free _ _ _ _ _ R S Al Hb O O2)]).
  assert (Bf : forall u, con w c = Some u -> Shape (moved 0 (q_tx (m_cl s k))) u /\ RespAgree.Reads (E_ c) u (moved 0 (q_tx (m_cl s k)))).
  { intros u Eu. destruct (Hc _ Eu) as (H1 & H2). destruct On as [O|O]; [rewrite <- (Tt O); auto|]. rewrite (Tn O) in *. assert (N : X.tx_on (moved 0 (q_tx (m_cl s k))) <> Some 0) by (rewrite (moved_off _ O); discriminate). split; [exact (shape_tx _ _ _ H1 ltac:(discriminate) N)|exact (reads_off _ _ _ _ H2 ltac:(discriminate) N)]. }
  assert (Rd : Ready hostv (E_ c) (pick c p)).
  { apply (pick_ready cd1 hostv s R k c _ t Gi); [intros u Eu; exact (proj1 (Hc _ Eu))|intros u Eu; exact (proj2 (Hc _ Eu))|exact Tt|exact On]. }
  assert (Fd : Fed (E_ c) (pick c p)) by (apply fed_p; exact Ba).
  assert (Rg : Reading (E_ c) (pick c p)) by (unfold Reading; cbn [pick p as_one X.p_cs X.p_tx]; unfold con_at; destruct (con w c) as [u|] eqn:Eu; [exact (proj2 (Bf _ eq_refl))|exact Logic.I]).
  assert (Pp : PO.AllPassed hostv (pick c p) (E_ c)).
  { destruct On as [O|O]; [unfold mine in Pa; rewrite (only_on _ _ O) in Pa; exact Pa|]. match goal with |- PO.AllPassed _ ?pp _ => refine (pass_over _ _ pp Pa (more_refl _) (more_refl _) _ _ _) end.
    - intros i m I. split; [exact I|auto].
    - intros i k0 m I. exact (proj1 (proj1 (src_in _ _ _ _ _) I)).
    - intros x f d cl Et Ph. cbn [pick p as_one X.p_tx] in Et. pose proof (moved_off _ O) as Q. rewrite Et in Q. unfold X.tx_on in Q. now rewrite Ph in Q. }
  assert (Fn : X.tx_on (X.p_tx p') = Some c \/ X.tx_on (X.p_tx p') = None) by (destruct Ha as [O|(_ & O)]; [exact (on_keeps _ _ _ _ _ S O)|auto]).
  assert (Q : (forall u', nth_error (X.p_cs p') c = Some u' -> Shape (moved 0 (X.p_tx p')) u') /\ Reading (E_ c) (pick c p') /\ PO.AllPassed hostv (pick c p') (E_ c)).
  { destruct (pick_step cd1 (zs hostv) c p p' S Ha) as [Q|Q].
    - rewrite Q. split; [|auto]. intros u' Eu'. assert (Q1 := f_equal X.p_cs Q). assert (Q2 := f_equal X.p_tx Q). cbn [pick X.p_cs X.p_tx p as_one] in Q1, Q2. rewrite (con_there _ _ _ Eu') in Q1. unfold con_at in Q1. destruct (con w c) as [u|] eqn:Eu; [|discriminate Q1]. injection Q1 as ->. rewrite Q2. exact (proj1 (Bf _ eq_refl)).
    - split; [|split].
      + intros u' Eu'. refine (shape_next cd1 (zs hostv) _ _ u' Q _ (con_there _ _ _ Eu')). cbn [pick p as_one X.p_cs X.p_tx]. unfold con_at. destruct (con w c) as [u|] eqn:Eu; [right|left; reflexivity]. exists u. split; [reflexivity|exact (proj1 (Bf _ eq_refl))].
      + exact (reading_ready cd1 hostv _ _ _ Rd Q Fd Rg).
      + refine (proj2 (PO.pass_ready cd1 hostv _ _ _ Rd (pick_flowing cd1 hostv s R k c On) (pool_turns cd1 hostv s R k) Q _ Fd Rg Pp)). exact (pool_nine cd1 hostv s R k _). }
  destruct Q as (Q1 & Q2 & Q3). split.
  - intros u' Eu'. unfold Reading in Q2. cbn [pick X.p_cs X.p_tx] in Q2. rewrite (con_there _ _ _ Eu') in Q2. specialize (Q1 _ Eu'). destruct Fn as [O|O]; [rewrite (only_on _ _ O); auto|]. rewrite only_off by congruence. pose proof (moved_off _ O) as Mo.
    split; [apply (shape_tx _ _ _ Q1); [congruence|discriminate]|apply (reads_off _ _ _ _ Q2); [congruence|discriminate]].
  - unfold mine. rewrite after_at. cbn [q_n q_tx q_src after m_cs]. destruct Fn as [O|O]; [rewrite (only_on _ _ O); exact Q3|]. match goal with |- PO.AllPassed _ ?pp _ => refine (pass_over _ _ pp Q3 (more_refl _) (more_refl _) _ _ _) end.
    + intros i m I. split; [exact I|auto].
    + intros i k0 m I. exact (proj1 (proj1 (src_in _ _ _ _ _) I)).
    + intros x f d cl Et Ph. cbn [X.p_tx] in Et. rewrite only_off in Et by congruence. discriminate Et.
Qed.
Lemma pool_conns c : Conn (World (w_ev w) (w_cl w) s' (w_or w)) c.
Proof.
  pose proof (ba_px _ Ba) as R. destruct (ln_conn _ Ln c) as [(t & Hb & Hc) [G1 G2 G3]]. destruct (held_next _ _ _ _ _ R S Al Hb) as (H1 & H2). split; cbn [w_px w_or].
  - destruct (has_or _ _ _ c S) as [Ha|(N & N')].
    + exists (only c (X.p_tx p')). split; [exact (H1 Ha)|]. exact (proj1 (pool_reads c Ha)).
    + destruct (H2 N N') as (Hb' & Or). exists t. split; [exact Hb'|]. intros u' Eu'. cbn [after m_cs] in Eu'. destruct (pick_other _ _ c _ _ S N N' _ Eu') as [Q|(v & Q & ->)]; cbn [as_one X.p_cs] in Q; [exact (Hc _ Q)|].
      destruct Or as [->|Or]; [|rewrite Eu', Q in Or; assert (Cv : X.closed v = v) by congruence; rewrite Cv; exact (Hc _ Q)]. destruct (Hc _ Q) as ((A1 & A2) & A3). split; [split; [|exact A2]|exact (reads_shut _ _ _ None A3 ltac:(discriminate))].
      destruct A1 as (l & a & q & X1 & _). exists l, a, q. split; [exact X1|]. split; discriminate.
  - destruct (twin_grows cd1 hostv _ _ _ c R S Al) as (M1 & M2). split; [|exact G2|exact G3]. intros i e Q. exact (gave_more _ _ _ _ _ M1 M2 (G1 i e Q)).
Qed.
Lemma pool_passed j c : PO.AllPassed hostv (mine s' j c) (E_ c).
Proof.
  pose proof (ln_pass _ Ln j c) as Pa. pose proof (con_goes w k p' c S) as Gc. destruct (Nat.eq_dec j k) as [->|Nj].
  - destruct (has_or _ _ _ c S) as [Ha|(N & N')]; [exact (proj2 (pool_reads c Ha))|]. unfold mine in *. rewrite after_at. cbn [q_n q_tx q_src after m_cs]. match goal with |- PO.AllPassed _ ?pp _ => refine (pass_over _ _ pp Pa _ _ _ _ _) end.
    + exact (NgxFacts.on_lives _ _ (proj1 (XF.pstep_onward _ _ _ _ S))).
    + apply asked_con. intros u Eu. rewrite Eu in Gc. exact Gc.
    + cbn [X.p_src X.p_n]. intros i m I. apply src_in in I as (_ & I). pose proof (src_from _ _ _ _ _ _ _ S N I) as I0. split; [apply src_in; auto|]. intros e. exact (others_stay cd1 hostv _ _ _ _ (ba_px _ Ba) S N _ _ _ I0).
    + intros i k0 m I. exact (proj1 (proj1 (src_in _ _ _ _ _) I)).
    + intros x f d cl Et. exact (off_body _ _ _ _ _ _ Et N').
  - unfold mine in *. rewrite (after_off _ _ _ _ Nj). cbn [after m_cs]. destruct (on_dec c (q_tx (m_cl s j))) as [O|O].
    + unfold con_at in *. rewrite (proj1 (Al _ _ Nj O)). exact Pa.
    + match goal with |- PO.AllPassed _ ?pp _ => refine (pass_over _ _ pp Pa (more_refl _) _ _ _ _) end.
      * apply asked_con. intros u Eu. rewrite Eu in Gc. exact Gc.
      * intros i m I. split; [exact I|auto].
      * intros i k0 m I. exact (proj1 (proj1 (src_in _ _ _ _ _) I)).
      * intros x f d cl Et. exact (off_body _ _ _ _ _ _ Et O).
Qed.
Hypotheses (Ba' : Basic (World (w_ev w) (w_cl w) s' (w_or w))) (Do' : Domain_p (World (w_ev w) (w_cl w) s' (w_or w))).
Lemma pool_fine : AllFine (c_sent (w_cl w k)) (X.p_n p').
Proof.
  pose proof (ba_px _ Ba) as R. pose proof (ba_px _ Ba') as R'. cbn [w_px] in R'. pose proof (its_texts_p w k Ba) as Os. destruct (its_octets_p w k Ba) as (z & Oz). destruct (its_octets_p _ k Ba') as (z' & Oz'). cbn [w_ev w_px] in Oz'. rewrite after_at in Oz'. cbn [q_n] in Oz'.
  destruct (pool_view cd1 hostv _ R k) as (vs & vt & vr & pl & Se & Rv). set (pv := X.P (side w k) vs vt vr) in *. destruct (alone_run _ _ _ Rv) as (pa & Rpa & Epa). cbn [pv X.p_n] in Epa. pose proof Oz as Oa. rewrite <- Epa in Oa.
  assert (OF : forall n', X.own (side w k) n' -> AllFine (c_sent (w_cl w k)) (side w k) -> AllFine (c_sent (w_cl w k)) n') by (rewrite <- Epa; exact (own_fine cd1 hostv Ct1 _ _ Os pa z Rpa Oa)).
  assert (SF : forall n', D.side cd1 (side w k) n' -> AllFine (c_sent (w_cl w k)) (side w k) -> AllFine (c_sent (w_cl w k)) n') by (rewrite <- Epa; exact (side_fine cd1 hostv Ct1 _ _ Os pa z Rpa Oa)).
  pose proof (W.go_src _ _ (proj1 (run_good _ _ _ Rv))) as So.
  refine (fine_moves cd1 hostv _ (as_one s k) p' OF SF _ S _ (CO.rr_fine _ _ _ (ln_reads _ Ln k))).
  - intros i e E F U. pose proof (XL.so_all _ _ _ So i e (conj E F)) as I. apply in_map_iff in I as ([i0 [[v m]|]] & Ei & I); cbn [fst] in Ei; subst i0.
    + cbn [as_one X.p_src]. rewrite (se_src _ _ _ _ _ _ _ _ _ Se). pose proof (se_rng _ _ _ _ _ _ _ _ _ Se _ _ _ I) as L. destruct (nth_error pl v) as [[c b]|] eqn:Pv; [|apply nth_error_None in Pv; lia]. exists c, (length (X.u_rd b) + m). apply in_map_iff. exists (i, Some (v, m)). split; [cbn; now rewrite Pv|exact I].
    + destruct (XL.so_own _ _ _ So _ I) as (e1 & (E1 & _) & W1). cbn [pv as_one X.p_n] in E, E1. congruence.
  - intros i c m e I E Up. assert (I' : In (i, Some (c, m)) (q_src (m_cl s' k))) by (rewrite after_at; exact I). assert (E' : nth_error (D.s_resp (q_n (m_cl s' k))) i = Some e) by (rewrite after_at; exact E).
    assert (J : In (i, Some (0, m)) (X.p_src (mine s' k c))) by (cbn [mine X.p_src]; apply src_in; auto). destruct (pool_passed k c _ _ _ J) as (_ & q & r & r' & Pa). destruct (pool_view cd1 hostv _ R' k) as (vs' & vt' & vr' & pl' & _ & Rv'). destruct (alone_run _ _ _ Rv') as (pb & Rpb & Epb).
    destruct (pool_source _ _ _ _ _ _ _ R' I') as (u & rd & a & e2 & C1 & C2 & C3 & C4 & _ & C5 & C6 & _). assert (e2 = e) as -> by congruence.
    refine (fine_passed cd1 hostv Ct1 _ _ Os _ (mine s' k c) (E_ c) z' i m q r r' e Rpb Epb _ _ (mine_flowing cd1 hostv _ R' k c) _ J _ Pa E' _).
    + refine (reach_less hostv _ (as_one s' k) _ (Do' k)). apply more_refl.
    + cbn [mine X.p_n]. rewrite after_at. exact Oz'.
    + intros x k0 f d cl Et Ph. cbn [mine X.p_tx X.p_cs] in *. destruct (only_some _ _ _ Et) as (O & y & Ey & ->). rewrite Ey in O. cbn [X.t_ph] in Ph. unfold X.tx_on in O. destruct (X.t_ph y) as [| |k1 f1 d1 cl1|] eqn:Py; try discriminate Ph. injection Ph as <- <- <- <-. injection O as ->.
      split; [exists u; now rewrite (con_there _ _ _ C1)|]. exact (proj1 (pool_body cd1 hostv _ R' _ _ _ _ _ _ _ Ey Py C1)).
    + intros a1 A1. unfold asked in A1. cbn [mine X.p_cs] in A1. rewrite (con_there _ _ _ C1) in A1. destruct (pool_conns c) as [(t & _ & Hc) _]. destruct (Hc _ C1) as (_ & [Rr _ _]). destruct (Rr _ _ C2) as (_ & _ & _ & Fo & _). congruence.
    + destruct Up as [Up|(Up & x & k1 & f & d & cl & Et & Ph)]; [auto|right]. split; [exact Up|]. assert (Et' : q_tx (m_cl s' k) = Some x) by (rewrite after_at; exact Et).
      assert (O : X.tx_on (q_tx (m_cl s' k)) = Some k1) by (rewrite Et'; cbn; now rewrite Ph). destruct (pool_conn cd1 hostv _ R' k k1 O) as (u1 & U1).
      destruct (pool_view cd1 hostv _ R' k) as (vs2 & vt2 & vr2 & pl2 & Se2 & Rv2). assert (Fe : D.e_final e = true).
      { destruct (D.e_final e) eqn:Fe; [reflexivity|]. exfalso. destruct Pa as (e3 & t3 & Pa). destruct (PO.pa_event _ _ _ _ _ _ _ _ _ _ Pa) as (E3 & F3). cbn [mine X.p_n] in E3. congruence. }
      assert (k1 = c) as -> by exact (pool_open cd1 hostv _ R' k i c m e x k1 f d cl u1 I' E' Fe Up Et' Ph U1). cbn [mine X.p_tx]. rewrite (only_on _ _ O), Et'. do 5 eexists. split; [reflexivity|]. cbn. now rewrite Ph.
Qed.
Lemma pool_links : Linked_p (World (w_ev w) (w_cl w) s' (w_or w)).
Proof.
  split; cbn [w_ev w_cl w_px w_or]; [exact pool_conns|exact pool_passed|]. intros j. destruct (Nat.eq_dec j k) as [->|Nj]; [|rewrite after_off by exact Nj; exact (ln_reads _ Ln j)]. rewrite after_at. cbn [q_n].
  refine (CO.reads_server _ _ _ _ _ (NgxFacts.on_wire _ _ (proj1 (XF.pstep_onward _ _ _ _ S))) pool_fine (ln_reads _ Ln k)). destruct (XL.pstep_moves _ _ _ _ S) as [->|M]; [apply resp_refl|exact (moves_resp _ _ _ M)].
Qed.
End POOL.
Lemma linked_step w w' : pstep_w w w' -> Basic w -> Basic w' -> Domain_p w -> Domain_p w' -> Linked_p w -> Linked_p w'.
Proof.
  intros S Ba Ba' Do Do' Ln. destruct S as [k e k' K Bg _|k p' S Al Cv Cu|c u o' Ec S Cv].
  - destruct Ln as [L1 L2 L3]. split; cbn [w_ev w_cl w_px w_or]; [intros c; destruct (L1 c) as [A B]; split; assumption|exact L2|]. intros j. destruct (Nat.eq_dec j k) as [->|N]; [|rewrite !put_off by exact N; apply L3]. rewrite !put_at.
    destruct (pool_view cd1 hostv _ (ba_px _ Ba) k) as (vs & vt & vr & pl & _ & Rv). destruct (alone_run _ _ _ Rv) as (pa & Rpa & Epa). cbn [X.p_n] in Epa. pose proof (rows_proxy _ _ _ Rpa) as Ro. pose proof (XF.px_text _ _ _ Rpa) as Tx. rewrite Epa in Ro, Tx. exact (CO.reads_client (cc k) _ _ _ e (L3 k) Ro (ex_intro _ _ Tx) (ow_waits _ _ (ba_own _ Ba k)) K Bg).
  - exact (pool_links w k p' Ba Ln S Al Ba' Do').
  - pose proof (sends_p w c Ba Do (ln_conn _ Ln c)) as Sn. pose proof (handed_sent cd2 hostv _ _ Ct2 Sn (ba_or _ Ba c)) as Hn. destruct (resp_grows cd2 _ _ S) as (x & Ex). destruct Ln as [L1 L2 L3]. split; cbn [w_ev w_cl w_px w_or]; [| |exact L3].
    + intros j. destruct (Nat.eq_dec j c) as [->|N]; [|destruct (L1 j) as [A B]; split; cbn [w_px w_or]; rewrite put_off by exact N; assumption]. destruct (L1 c) as [(t & Hb & Hc) Gi]. split; cbn [w_px w_or]; rewrite put_at.
      * exists t. split; [exact Hb|]. intros v Ev. destruct (Hc _ Ev) as (H1 & H2). split; [exact H1|]. rewrite Ex. exact (reading_more _ x (X.P D.s0 [v] t []) H2).
      * destruct S as [Sd|h b m r Sd Ok Tx (o & Eo & Me & _) Bd]; [exact (giving_side _ _ _ _ _ Exp Hn Sd Gi)|]. refine (giving_answer _ _ _ _ _ _ _ _ Hn Sd Ok Bd Tx _ Gi). exists o. auto.
    + intros k j. destruct (Nat.eq_dec j c) as [->|N]; [|rewrite put_off by exact N; apply L2]. rewrite put_at, Ex. intros i k0 m I. destruct (L2 k c _ _ _ I) as (K0 & q & r & r' & P). split; [exact K0|]. exists q, r, r'. apply PO.asked_more. exact P.
Qed.
(** DV-B *)
Theorem linked_all h M : phist_w h M -> Domain_p (h M) -> forall k, k <= M -> Linked_p (h k).
Proof.
  intros H Do. pose proof (domain_all_p h M H Do) as Da. induction k as [|k IH]; intros L; [exact (linked_start _ (Hist.hi_start _ _ _ _ H))|].
  exact (linked_step _ _ (Hist.hi_step _ _ _ _ H k ltac:(lia)) (basic_all h M k H ltac:(lia)) (basic_all h M _ H L) (Da k ltac:(lia)) (Da _ L) (IH ltac:(lia))).
Qed.
End WORLD.
