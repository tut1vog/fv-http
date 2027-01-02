(** * DELTA-O73-A (file UpTurn): where the proxy reads on each connection to
      an origin, in every execution with many clients

    The many clients of [ChunkWorld.phist_any] share the connections to the
    origins.  Requests can be refused, come in chunks, be tried again and be
    given up.  This file has what is needed to compare the two ends of one
    such connection, for every connection at once.

    - [Turn]: on connection [c] the proxy has read, one after another, the
      responses that the origin of [c] made, each for the attempt of the same
      number, and it is within the response that comes next;
    - [turn_start], [turn_pool], [turn_origin], [turn_step]: it holds at the
      start, and each step of a client, of the proxy and of an origin keeps
      it.  A step of the proxy for one client uses what the connection
      offers ([BodyPair.Stand]); the other clients do not touch it
      ([PoolView.Alone]);
    - [turn_all]: so it holds at each moment of each execution.

    Asked for: the contracts of the two function models, a name that is not
    empty, [Expecting], and [Sendable] (DELTA-O41).  Nothing is asked of the
    octets that a client sends.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxChunk NgxBodies.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree.
From DMJoint Require ChunkPass BodyPair RefusedReads LineRead.
From FvHttp Require Import H1Ser FwdSer ReqFwd ReqFwdSp.
From IVPair Require Import ClientRun PoolView PoolPick PoolSides PoolLoans PoolMade PoolWorld PoolLinked PoolRefuse RefuseWorld PoolChunk ChunkWorld ChunkFacts TryRule TryConn TryBook TryFacts.
From IVWhole Require PoolBook.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation len := List.length.
Local Abbreviation Given hostv s c E := (forall i e, nth_error E i = Some e -> Gave hostv (twin s c) i e).

(** ** The pool alone *)
Section POOL.
Variables (cd : D.code) (hostv : bytes).
Local Abbreviation host := (zs hostv).
Local Abbreviation Brun := (brun cd host).
Lemma lent_life s c u j a : Brun s -> nth_error (m_cs s) c = Some u -> nth_error (X.u_att u) j = Some a ->
  exists k l, nth_error (m_who s c) j = Some k /\ nth_error (D.s_lives (q_n (m_cl s k))) (X.a_no a) = Some l /\ life_of s c j = Some l.
Proof. intros R. exact (noted_by hostv s (fun c u j a => body_asked _ _ _ _ _ _ _ R) c u j a). Qed.
(** The requests on a connection, as an origin gets them, only grow. *)
Theorem twin_grows_body s k p' c : Brun s -> Y.pbody cd host (as_one s k) p' -> Alone s k p' ->
  More (D.s_lives (X.p_n (twin s c))) (D.s_lives (X.p_n (twin (after s k p') c))) /\ More (asked (twin s c)) (asked (twin (after s k p') c)).
Proof.
  intros R S Al. pose proof (pbody_con _ _ _ _ S) as Co. cbn [as_one X.p_cs] in Co. destruct (nth_error (m_cs s) c) as [u|] eqn:E.
  2:{ unfold twin, asked, asked_on. cbn [X.p_n X.p_cs D.s_lives]. rewrite E. split; eexists; reflexivity. }
  destruct (Co _ _ E) as (u' & E' & [_ _ At _ _]). split.
  - apply more_nths. intros j l Q. cbn [twin X.p_n D.s_lives] in Q. rewrite nth_error_map, nth_error_seq in Q. destruct (Nat.ltb_spec j (asked_on (m_cs s) c)) as [L|L]; [|discriminate Q]. unfold asked_on in L. rewrite E in L. cbn in Q.
    destruct (nth_error (X.u_att u) j) as [a|] eqn:Aj; [|apply nth_error_None in Aj; lia]. destruct (lent_life _ _ _ _ _ R E Aj) as (k0 & l0 & W & L0 & Lf). rewrite Lf in Q. injection Q as ->. apply twin_lives. unfold life_of. cbn [after m_who m_cs m_cl].
    rewrite E', nth_error_app1 by (apply nth_error_Some; congruence). rewrite W, (more_nth _ _ _ _ At Aj). destruct (Nat.eqb_spec k0 k) as [->|N]; [|exact L0]. cbn.
    destruct (Y.pbody_client _ _ _ _ S) as [->|C]; [exact L0|]. exact (more_nth _ _ _ _ (proj1 (proj2 (NB.client_onward _ _ _ C))) L0).
  - rewrite (twin_asked _ _ _ E), (twin_asked (after s k p') c u' E'). apply more_nths. intros j b Q. rewrite renum_nth in Q |- *. destruct (nth_error (X.u_att u) j) as [a|] eqn:Aj; [|discriminate Q]. now rewrite (more_nth _ _ _ _ At Aj).
Qed.
(** The client that has a connection is the one that the last request on it is
    noted for. *)
Lemma last_is_its s k c u x : Brun s -> q_tx (m_cl s k) = Some x -> X.tx_on (Some x) = Some c -> nth_error (m_cs s) c = Some u ->
  exists l a, X.u_att u = l ++ [a] /\ X.a_no a = X.t_no x /\ nth_error (m_who s c) (len l) = Some k.
Proof.
  intros R E T U. destruct (held_last _ _ _ _ _ _ _ R E T U) as (l & a & A & N & _). exists l, a. split; [exact A|]. split; [exact N|]. destruct (run_trun _ _ _ R) as (L & T0 & RT).
  destruct (bk_live _ _ _ (book_all _ _ _ _ _ RT) _ _ _ E T) as (J & _). apply (begins_are _ _ _ _ _ RT) in J as (w1 & b & W1 & _ & Wh & _). unfold asked_on in Wh. rewrite U, A, length_app in Wh. cbn in Wh. now replace (pred (len l + 1)) with (len l) in Wh by lia.
Qed.
Theorem pick_ready_body s k c E t0 : Brun s -> Given hostv s c E -> (forall u, nth_error (m_cs s) c = Some u -> Reads E u t0) -> (X.tx_on (q_tx (m_cl s k)) = Some c -> t0 = moved 0 (q_tx (m_cl s k))) ->
  X.tx_on (q_tx (m_cl s k)) = Some c \/ X.tx_on (q_tx (m_cl s k)) = None -> Ready hostv E (pick c (as_one s k)).
Proof.
  intros R Gi Rd T0 On. set (Q := m_cl s k) in *.
  assert (Hd : forall u cs x ca, con_at (m_cs s) c = u :: cs -> moved 0 (q_tx Q) = Some x -> X.t_ph x = X.THead 0 ca -> nth_error (m_cs s) c = Some u /\ X.tx_on (q_tx Q) = Some c /\ t0 = Some x /\ exists y ca', q_tx Q = Some y /\ X.t_ph y = X.THead c ca' /\ X.t_no x = X.t_no y).
  { intros u cs x ca Ec Et Ph. assert (C : nth_error (m_cs s) c = Some u) by (unfold con_at in Ec; destruct (nth_error (m_cs s) c); [congruence|discriminate Ec]). split; [exact C|]. destruct (q_tx Q) as [y|] eqn:Ey; [|discriminate Et]. rewrite <- Et in *. injection Et as <-. cbn in Ph. destruct On as [On|On]; [|unfold X.tx_on in On; destruct (X.t_ph y); discriminate].
    split; [exact On|]. split; [exact (T0 On)|]. unfold X.tx_on in On. destruct (X.t_ph y) as [|k0 ca'| |] eqn:Py; try discriminate. injection On as ->. exists y, ca'. auto. }
  split; cbn [pick as_one X.p_n X.p_cs X.p_tx].
  - destruct (body_client_good _ _ s k R) as (vs & vt & vr & _ & G). exact (XF.iv_held _ _ (W.go_inv _ _ G)).
  - intros u cs x ca Ec Et Ph. destruct (Hd _ _ _ _ Ec Et Ph) as (C & O & _ & y & ca' & Ey & Py & No). fold Q. rewrite No. rewrite Ey in O. pose proof (tx_told _ _ s k y R Ey) as Aw. rewrite Py in Aw. split; [exact Aw|]. destruct (last_is_its s k c u y R Ey O C) as (l & a & A & N & _). eauto.
  - intros i e E1. destruct (Gi _ _ E1) as (_ & _ & _ & a & q & r & _ & _ & Ok & _ & Tx). eauto.
  - intros N. unfold con_at in N. destruct (nth_error (m_cs s) c) as [u|] eqn:C; [|congruence]. unfold asked. cbn [pick as_one X.p_cs]. rewrite (con_there _ _ _ C). rewrite <- (renum_len (X.u_att u)), <- (twin_asked _ _ _ C).
    destruct (Nat.le_gt_cases (len E) (len (asked (twin s c)))) as [L|L]; [exact L|]. destruct (nth_error E (len (asked (twin s c)))) as [e|] eqn:N0; [|apply nth_error_None in N0; lia]. destruct (Gi _ _ N0) as (_ & _ & _ & a & _ & _ & Ea & _).
    assert (len (asked (twin s c)) < len (asked (twin s c))); [|lia]. apply nth_error_Some. congruence.
  - intros u cs x ca e Ec Et Ph Ee. destruct (Hd _ _ _ _ Ec Et Ph) as (C & O & T & y & ca' & Ey & Py & No). destruct (Gi _ _ Ee) as (G1 & G2 & G3 & a & q & r & Ea & Mq & G4). do 3 (split; [assumption|]).
    rewrite Ey in O. destruct (last_is_its s k c u y R Ey O C) as (l & a1 & A1 & _ & Wh). pose proof (re_place _ _ _ (Rd _ C)) as Pl. unfold Place in Pl. rewrite T in Pl. unfold X.tx_on in Pl. rewrite Ph in Pl. destruct Pl as (Pl & _). assert (Ln : len (X.u_rd u) = len l) by (rewrite A1, length_app in Pl; cbn in Pl; lia).
    rewrite Ln in *. assert (E1 : nth_error (X.u_att u) (len l) = Some a1) by (rewrite A1, nth_error_app2, Nat.sub_diag by lia; reflexivity). rewrite (twin_asked _ _ _ C), renum_nth, E1 in Ea. injection Ea as <-.
    exists a1, q, r. split; [unfold asked; cbn [pick as_one X.p_cs]; rewrite (con_there _ _ _ C); exact E1|]. split; [|exact G4]. refine (made_more hostv (as_one s k) (pick c (as_one s k)) _ _ _ (proj2 (twin_made_by hostv s (fun c u j a => body_asked _ _ _ _ _ _ _ R) _ _ _ _ _ q C E1 Wh) Mq)). apply more_refl.
Qed.
End POOL.

Section WORLD.
Variables (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation side w k := (q_n (m_cl (w_px w) k)).
Local Abbreviation con w c := (nth_error (m_cs (w_px w)) c).
Local Abbreviation Open_ := (Basic_o cd1 cd2 hostv).
Local Abbreviation hist := (phist_any cd1 cd2 hostv).
Local Abbreviation Step := (pstep_any cd1 cd2 hostv).
Local Abbreviation E_ w c := (D.s_resp (w_or w c)).

(** ** What the origin gets and gives *)
(** Each request on a connection begins with a line that the parser of the
    origin takes. *)
Lemma twin_lined w c : Open_ w -> Sendable hostv (w_px w) -> BP.AllLined hostv (twin (w_px w) c).
Proof.
  intros B Do n b q Eb Mb. destruct (con w c) as [u|] eqn:U; [|unfold asked, twin in Eb; cbn [X.p_cs] in Eb; rewrite U in Eb; destruct n; discriminate Eb]. pose proof (bo_px _ _ _ _ B) as R.
  rewrite (twin_asked _ _ _ U), renum_nth in Eb. destruct (nth_error (X.u_att u) n) as [a|] eqn:A; [|discriminate Eb]. injection Eb as <-. destruct (body_asked _ _ _ _ _ _ _ R U A) as (k & Wk & (l & o & El & Eo & Ea & Tx)).
  pose proof (proj2 (twin_made_by hostv (w_px w) (fun c u j a => body_asked _ _ _ _ _ _ _ R) _ _ _ _ _ q U A Wk) Mb) as Mq. destruct (Do _ _ _ _ _ _ U A Wk El) as (Ind & Bc). pose proof (text_obj _ _ _ _ Eo Ea Tx) as Tx'.
  destruct (CP.side_sized _ _ _ _ Ct1 (all_side _ _ _ R k) El Bc) as (B1 & B2 & _). destruct (made_whole hostv (life_obj l) (X.a_text a) Nh Ind Tx' B1 B2) as (m & t & fs & lo & M1 & M2 & M3 & _ & Ok & Etx & _).
  destruct Mq as [(l1 & m1 & t1 & fs1 & lo1 & El1 & N1 & N2 & _ & _ & Eq) _]. cbn [as_one X.p_n] in El1. rewrite El in El1. injection El1 as <-. cbn [life_obj D.o_c] in M1. rewrite <- (shown_one _ _ _ N1 M1), M2 in N2. apply ReqLineStep.zs_inj in N2. subst m1. cbv zeta in Eq.
  assert (Em : req_method q = m) by (rewrite Eq; reflexivity). unfold RefusedReads.Lined. rewrite Em. cbn [X.a_text]. cbv zeta in Etx. unfold qser_sp in Etx.
  destruct (LineRead.made_line m t fs (flat_map ser_field_sp (made_fs hostv (of_len (X.up_len (life_obj l)) (zoct (X.body_octs (life_obj l)))) fs) ++ CRLF_b ++ zoct (X.body_octs (life_obj l))) Ok) as (Lt & Ln).
  split; [exact Lt|]. exists t. eexists. split; [exact Etx|]. rewrite Etx. exact Ln.
Qed.

(** ** The invariant *)
Record Turn (w : world) (c : nat) : Prop := mkTurn {
  tn_use : exists t, Held_by (w_px w) c t /\ forall u, con w c = Some u -> Shape t u /\ Reads (E_ w c) u t;
  tn_stand : BP.Stand cd2 hostv (twin (w_px w) c) (w_or w c);
  tn_half : forall u, con w c = Some u -> X.u_used u <= upto (E_ w c) (len (X.u_rd u)) }.
Lemma turn_start w : pstart_any w -> forall c, Turn w c.
Proof.
  intros [A B] c. split; rewrite ?A, ?B.
  - exists None. split; [right; split; [intros k; discriminate|reflexivity]|]. intros u Q. destruct c; discriminate Q.
  - apply BP.StOpen; [constructor|]. split; [intros [|i] e Q; discriminate Q|reflexivity|discriminate].
  - intros u Q. destruct c; discriminate Q.
Qed.
Lemma turn_same w w' c : w_px w' = w_px w -> w_or w' c = w_or w c -> Turn w c -> Turn w' c.
Proof. intros P O [A B C]. split; rewrite ?P, ?O; assumption. Qed.
Lemma turn_few w c u : Turn w c -> con w c = Some u -> len (X.u_rd u) <= len (E_ w c).
Proof. intros [(t & _ & H) _ _] U. exact (rds_few _ _ (re_rds _ _ _ (proj2 (H _ U)))). Qed.
Lemma turn_origin w c u o' : Open_ w -> Sendable hostv (w_px w) -> con w c = Some u -> NB.body_step cd2 (w_or w c) o' -> Turn w c -> Turn (World (w_ev w) (w_cl w) (w_px w) (put c o' (w_or w))) c.
Proof.
  intros B Do U S Tn. pose proof (fun u => turn_few w c u Tn) as Fw. destruct Tn as [(t & Hb & Hc) St Hf]. destruct (BP.body_resp _ _ _ S) as (x & Er). split; cbn [w_px w_or]; rewrite put_at.
  - exists t. split; [exact Hb|]. intros v V. destruct (Hc _ V) as (H1 & H2). split; [exact H1|]. rewrite Er. exact (reading_more _ x (X.P D.s0 [v] t []) H2).
  - destruct St as [R G|C G].
    + destruct (BP.origin_next _ _ _ _ _ Ct2 Ex (body_sends _ _ _ Ct1 Nh w c B Do) (twin_lined w c B Do) R G S) as [(S' & G')|(_ & C & G')]; [apply BP.StOpen; [exact (O.ORS _ _ _ R S')|exact G']|exact (BP.StShut _ _ _ _ C G')].
    + destruct (BP.closed_next _ _ _ C S) as (C' & F). apply BP.StShut; [exact C'|]. unfold BP.GivenTo. rewrite (NR.fr_resp _ _ F). exact G.
  - intros v V. rewrite Er, upto_more by exact (Fw _ V). exact (Hf _ V).
Qed.

Section STEP.
Variables (w : world) (k : nat) (p' : X.pst) (c : nat).
Hypotheses (B : Open_ w) (S : Y.pbody cd1 (zs hostv) (as_one (w_px w) k) p') (Al : Alone (w_px w) k p') (Tn : Turn w c).
Local Abbreviation s := (w_px w).
Local Abbreviation E := (E_ w c).
Lemma turn_given : Given hostv s c E. Proof. exact (BP.stand_given _ _ _ _ (tn_stand _ _ Tn)). Qed.
Lemma fed_body q t sr : Fed E (X.P q (con_at (m_cs s) c) t sr).
Proof.
  unfold Fed, con_at. cbn [X.p_cs]. destruct (con w c) as [u|] eqn:U; [|exact Logic.I]. split; [|constructor]. destruct (bo_got _ _ _ _ B _ _ U) as (z & Ez).
  rewrite (NB.body_text _ _ (bo_or _ _ _ _ B c)). unfold D.octz in *. rewrite map_app, Ez, <- app_assoc. eauto.
Qed.
(** What is used is of the responses that are on record, also when the
    connection was closed in the middle of one. *)
Lemma half_of s1 u' : X.pstep cd1 (zs hostv) (as_one s k) s1 -> Reads E u' (only c (X.p_tx s1)) -> nth_error (X.p_cs s1) c = Some u' -> X.u_used u' <= upto E (len (X.u_rd u')).
Proof.
  intros S1 [_ Pl _] U'. destruct (PoolSides.on_dec c (X.p_tx s1)) as [O|O].
  { rewrite (only_on _ _ O) in Pl. destruct (X.p_tx s1) as [x|]; [|discriminate O]. unfold Place, X.tx_on in Pl. unfold X.tx_on in O. cbn in Pl. destruct (X.t_ph x) as [|k0 ca|k0 f g cl|k0 cl]; [discriminate O|..]; cbn in Pl; [destruct Pl as (_ & ->); lia| |destruct Pl as (_ & ->); lia].
    destruct Pl as (_ & z & _ & Z0 & Z1). lia. }
  rewrite (only_off _ _ O) in Pl. cbn in Pl. destruct (X.u_open u') eqn:Op; [destruct (Pl eq_refl) as (_ & ->); lia|]. clear Pl.
  destruct (PoolBook.step_shut _ _ _ _ _ _ S1 U' Op O) as (v & V & At & Q). cbn [as_one X.p_cs X.p_tx] in V, Q. destruct (tn_use _ _ Tn) as (t & Hb & Hc). destruct (Hc _ V) as (_ & [_ Pl Us]).
  assert (Hd : forall x, q_tx (m_cl s k) = Some x -> X.tx_on (Some x) = Some c -> t = moved 0 (Some x)).
  { intros x Ex1 Ox. rewrite <- Ex1 in Ox |- *. exact (held_one_by _ _ _ _ (body_single _ _ _ (bo_px _ _ _ _ B)) Hb Ox). }
  destruct Q as [(-> & ->)|[(x & cl & g & Ex1 & Ph)|(-> & x & cl & Ex1 & Ph)]]; [exact (tn_half _ _ Tn _ V)|exfalso|].
  - rewrite (Hd x Ex1 ltac:(cbn; now rewrite Ph)) in Pl. unfold Place, X.tx_on in Pl. cbn in Pl. rewrite Ph in Pl. cbn in Pl. destruct Pl as (_ & z & Z & _). discriminate Z.
  - rewrite (Hd x Ex1 ltac:(cbn; now rewrite Ph)) in Pl. unfold Place, X.tx_on in Pl. cbn in Pl. rewrite Ph in Pl. cbn in Pl. destruct Pl as (P1 & P2). cbn [X.emptied X.u_used X.u_rd X.reads].
    assert (Fw : len E <= len (X.u_rd v)). { rewrite <- P1, <- (renum_len (X.u_att v)), <- (twin_asked _ _ _ V). destruct (Nat.le_gt_cases (len E) (len (asked (twin s c)))) as [L|L]; [exact L|]. destruct (nth_error E (len (asked (twin s c)))) as [e|] eqn:N0; [|apply nth_error_None in N0; lia].
      destruct (turn_given _ _ N0) as (_ & _ & _ & a & _ & _ & Ea & _). apply nth_error_Some_lt in Ea. lia. }
    destruct (bo_got _ _ _ _ B _ _ V) as (z & Ez). apply (f_equal (@length Z)) in Ez. unfold D.octz in Ez. rewrite length_map, length_app in Ez.
    pose proof (f_equal (@length _) (NB.body_text _ _ (bo_or _ _ _ _ B c))) as Lt. rewrite length_app in Lt. unfold X.there. rewrite length_skipn. unfold upto in *. rewrite firstn_all2 in * by exact Fw. lia.
Qed.
Theorem turn_pool : Turn (World (w_ev w) (w_cl w) (after s k p') (w_or w)) c.
Proof.
  pose proof (bo_px _ _ _ _ B) as R. pose proof (tn_use _ _ Tn) as (t & Hb & Hc). pose proof (tn_half _ _ Tn) as Hf.
  assert (Us : exists t', Held_by (after s k p') c t' /\ forall u, nth_error (X.p_cs p') c = Some u -> Shape t' u /\ Reads E u t' /\ X.u_used u <= upto E (len (X.u_rd u))).
  2:{ destruct Us as (t' & H1 & H2). split; cbn [w_px w_or].
    - exists t'. split; [exact H1|]. intros u U. destruct (H2 u U) as (X1 & X2 & _). auto.
    - destruct (twin_grows_body cd1 hostv _ _ _ c R S Al) as (M1 & M2). exact (BP.stand_more _ _ _ _ _ M1 M2 (tn_stand _ _ Tn)).
    - intros u U. apply (H2 u U). }
  destruct (Y.conns_shadow _ _ _ _ S) as [(C & T)|(s1 & S1 & C & T)].
  { exists t. split; [|intros u U; rewrite C in U; destruct (Hc u U); auto]. destruct Hb as [(j & Oj & ->)|(N & ->)].
    - left. exists j. cbn [after m_cl]. destruct (Nat.eqb_spec j k) as [->|Nj]; [cbn [q_tx]; rewrite T; auto|auto].
    - right. split; [|reflexivity]. intros j. cbn [after m_cl]. destruct (Nat.eqb_spec j k) as [->|Nj]; [cbn [q_tx]; rewrite T; apply N|apply N]. }
  assert (Al1 : Alone s k s1) by (intros j d Nj Oj; rewrite <- C, <- T; exact (Al j d Nj Oj)).
  destruct (held_next_by s c t k p' (body_single _ _ _ R) Al Hb) as (H1 & H2). unfold Has in H1. rewrite T in H1, H2.
  destruct (has_or cd1 hostv s k s1 c S1) as [Ha|(N & N')].
  - exists (only c (X.p_tx s1)). split; [exact (H1 Ha)|]. rewrite C.
    assert (On : X.tx_on (q_tx (m_cl s k)) = Some c \/ X.tx_on (q_tx (m_cl s k)) = None) by (destruct Ha as [O|(O & _)]; auto).
    assert (Tt : X.tx_on (q_tx (m_cl s k)) = Some c -> t = moved 0 (q_tx (m_cl s k))) by exact (held_one_by _ _ _ _ (body_single _ _ _ R) Hb).
    assert (Tz : X.tx_on (q_tx (m_cl s k)) = None -> t = None) by (intros O; destruct Ha as [O2|(_ & O2)]; [congruence|exact (held_free_by _ _ _ _ _ Al1 Hb O O2)]).
    assert (Bf : forall u, con w c = Some u -> Shape (moved 0 (q_tx (m_cl s k))) u /\ Reads E u (moved 0 (q_tx (m_cl s k)))).
    { intros u Eu. destruct (Hc _ Eu) as (X1 & X2). destruct On as [O|O]; [rewrite <- (Tt O); auto|]. rewrite (Tz O) in *. assert (N : X.tx_on (moved 0 (q_tx (m_cl s k))) <> Some 0) by (rewrite (moved_off _ O); discriminate). split; [exact (shape_tx _ _ _ X1 ltac:(discriminate) N)|exact (reads_off _ _ _ _ X2 ltac:(discriminate) N)]. }
    assert (Rd : Ready hostv E (pick c (as_one s k))) by exact (pick_ready_body cd1 hostv s k c E t R turn_given (fun u Eu => proj2 (Hc _ Eu)) Tt On).
    assert (Rg : Reading E (pick c (as_one s k))) by (unfold Reading; cbn [pick as_one X.p_cs X.p_tx]; unfold con_at; destruct (con w c) as [u|] eqn:Eu; [exact (proj2 (Bf _ eq_refl))|exact Logic.I]).
    assert (Fn : X.tx_on (X.p_tx s1) = Some c \/ X.tx_on (X.p_tx s1) = None) by (destruct Ha as [O|(_ & O)]; [exact (on_keeps _ _ _ _ _ S1 O)|auto]).
    assert (Q : (forall u', nth_error (X.p_cs s1) c = Some u' -> Shape (moved 0 (X.p_tx s1)) u') /\ Reading E (pick c s1)).
    { destruct (pick_step cd1 (zs hostv) c _ s1 S1 Ha) as [Q|Q].
      - rewrite Q. split; [|exact Rg]. intros u' Eu'. assert (Q1 := f_equal X.p_cs Q). assert (Q2 := f_equal X.p_tx Q). cbn [pick X.p_cs X.p_tx as_one] in Q1, Q2. rewrite (con_there _ _ _ Eu') in Q1. unfold con_at in Q1. destruct (con w c) as [u|] eqn:Eu; [|discriminate Q1]. injection Q1 as ->. rewrite Q2. exact (proj1 (Bf _ eq_refl)).
      - split; [|exact (reading_ready cd1 hostv _ _ _ Rd Q (fed_body _ _ _) Rg)]. intros u' Eu'. refine (shape_next cd1 (zs hostv) _ _ u' Q _ (con_there _ _ _ Eu')). cbn [pick as_one X.p_cs X.p_tx]. unfold con_at. destruct (con w c) as [u|] eqn:Eu; [right|left; reflexivity]. exists u. split; [reflexivity|exact (proj1 (Bf _ eq_refl))]. }
    destruct Q as (Q1 & Q2). intros u' Eu'. unfold Reading in Q2. cbn [pick X.p_cs X.p_tx] in Q2. rewrite (con_there _ _ _ Eu') in Q2. specialize (Q1 _ Eu').
    assert (Z : Shape (only c (X.p_tx s1)) u' /\ Reads E u' (only c (X.p_tx s1))).
    { destruct Fn as [O|O]; [rewrite (only_on _ _ O); auto|]. rewrite only_off by congruence. pose proof (moved_off _ O) as Mo. split; [apply (shape_tx _ _ _ Q1); [congruence|discriminate]|apply (reads_off _ _ _ _ Q2); [congruence|discriminate]]. }
    destruct Z as (Z1 & Z2). do 2 (split; [assumption|]). exact (half_of s1 u' S1 Z2 Eu').
  - destruct (H2 N N') as (Hb' & Or). exists t. split; [exact Hb'|]. rewrite C in Or |- *. intros u' Eu'. destruct (pick_other _ _ c _ _ S1 N N' _ Eu') as [Q|(v & Q & ->)]; cbn [as_one X.p_cs] in Q; [destruct (Hc _ Q); auto|].
    destruct Or as [->|Or]; [|rewrite Eu', Q in Or; assert (Cv : X.closed v = v) by congruence; rewrite Cv; destruct (Hc _ Q); auto]. destruct (Hc _ Q) as ((A1 & A2) & A3). split; [split; [|exact A2]|split; [exact (reads_shut _ _ _ None A3 ltac:(discriminate))|exact (Hf _ Q)]].
    destruct A1 as (l & a & q & X1 & _). exists l, a, q. split; [exact X1|]. split; discriminate.
Qed.
End STEP.
Theorem turn_step w w' : Open_ w -> Sendable hostv (w_px w) -> Step w w' -> (forall c, Turn w c) -> forall c, Turn w' c.
Proof.
  intros B Do S T c. destruct S as [ev cl _|k p' S Al _ _|d u o' U S _].
  - apply (turn_same w); [reflexivity|reflexivity|apply T].
  - exact (turn_pool w k p' c B S Al (T c)).
  - destruct (Nat.eq_dec c d) as [->|N]; [exact (turn_origin w d u o' B Do U S (T d))|]. apply (turn_same w); [reflexivity|cbn; now apply put_off|apply T].
Qed.
Theorem turn_all h M n : hist h M -> n <= M -> Sendable hostv (w_px (h n)) -> forall c, Turn (h n) c.
Proof.
  intros H. induction n as [|n IH]; intros L Do; [exact (turn_start _ (Hist.hi_start _ _ _ _ H))|].
  pose proof (Hist.hi_step _ _ _ _ H n L) as S. pose proof (basic_any _ _ _ _ _ n H ltac:(lia)) as B. pose proof (sendable_step _ _ _ _ _ B S Do) as D0. exact (turn_step _ _ B D0 S (IH ltac:(lia) D0)).
Qed.
End WORLD.
