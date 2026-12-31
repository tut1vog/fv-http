(** * IV1371, IV1372 (file RefuseConn): a connection of an account on which the
      last request was refused, as an execution of the interface of SD 2.1

    [PartConn.conn_part] has a connection whose server holds the end of each
    request that it took.  Of a request that it refused in the middle, a
    server may hold none.

    - [Held_for]: the account, and that the server holds the end of that one
      request too.  Nothing else about it is added; that this is not so is
      what [Refused_as] says of the execution in the end;
    - [held_lined], [held_firm] (IV1371): it is as good an account;
    - [conn_refused] (IV1372): so there is an execution of [TRPart1.PRun], by
      the rule [refusing], in which that request is refused after any [b0] of
      its octets.  What was made, sent, asked for and used on it is what the
      account has ([Fits]), and the server reads nothing behind the refusal.

    The response to a refused request is to be a final one, and the last.  No
    implementation is named here but for the shape of [E], as in [PartConn].  No
    axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRCommon TRRelay TRLink TRLinks TRMade1 TRPart1 TRBook TRPledge TRDesync QARead QABound.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFDuplex HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets TRHop.
From DMCommon Require Import MsgText Facts CommFacts.
From DMNginx Require NgxSide NgxFacts.
From DMJoint Require Import RespAgree ReuseAgree PairFacts PairSD.
From IVDelta Require Import DeltaPath DeltaSerial.
From IVPair Require Import PairLined ClientTexts GoodText ConnSide PledgeSame OneConn OverConn OverText OverNgx PartRun PartSeen PartFull PartText PartConn PartLink PartWhole RefuseRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation reqs := (map (@fst request bytes)).

(** ** An account, and one thing more in it *)
Section BESIDE.
Variables (F : nat -> cfact -> Prop) (u : conn) (n a0 z0 : nat).
Local Abbreviation up := (Line u ToServer).
Definition Held_for (k : nat) (f : cfact) : Prop := F k f \/ f = Decided up n a0 z0.
Local Abbreviation F1 := Held_for.
Lemma held_same k f : f <> Decided up n a0 z0 -> F1 k f <-> F k f.
Proof. unfold Held_for. tauto. Qed.
Ltac back := repeat match goal with H : F1 _ _ |- _ => apply held_same in H; [|discriminate] end.
Lemma held_bare l : Bare F1 l <-> Bare F l.
Proof. unfold Bare. split; intros H k i a z g fin P; apply (H k i a z g fin); [left; exact P|back; exact P]. Qed.
Lemma held_lined : Lined F -> Lined F1.
Proof.
  intros L. assert (Fw : forall k f, F k f -> F1 k f) by (intros k f H; left; exact H). constructor.
  - intros k k' l i a z g fin a' z' g' fin' P P'. back. exact (li_start F L _ _ _ _ _ _ _ _ _ _ _ _ P P').
  - intros k k' l i m a z g fin a' z' g' fin' Li P P'. back. exact (li_apart F L _ _ _ _ _ _ _ _ _ _ _ _ _ Li P P').
  - intros k l i a z g fin P. back. exact (li_some F L _ _ _ _ _ _ _ P).
  - intros k k' l i a z fin a' z' g' fin' P P'. back. exact (li_full F L _ _ _ _ _ _ _ _ _ _ _ P P').
  - intros k k' l i a z g fin a' z' fin' (P & B) P' W. back. refine (li_broke F L _ _ _ _ _ _ _ _ _ _ _ _ P' W). split; [exact P|]. destruct B as [B|(Sh & B)]; [left; exact B|right]. back. split; [exact Sh|]. destruct B as [B|B]; [left; exact B|right; intros X; apply B; left; exact X].
  - intros k l i a z g fin G. back. destruct (li_got F L _ _ _ _ _ _ _ G) as [(X & Y)|(z' & g' & P & Le & W & Q)]; [left; split; [exact X|apply held_bare; exact Y]|right; exists z', g'; auto 6].
  - intros k k' l i a z g fin i' a' z' g' fin' B G G' Q. apply held_bare in B. back. exact (li_bare F L _ _ _ _ _ _ _ _ _ _ _ _ _ B G G' Q).
  - intros k k' l i a z g fin a' z' g' fin' G G'. back. exact (li_from F L _ _ _ _ _ _ _ _ _ _ _ _ G G').
  - intros k k' c i j j' A A'. back. exact (li_answer F L _ _ _ _ _ _ A A').
  - intros k c i a z g fin P. back. destruct (li_gave F L _ _ _ _ _ _ _ P) as (j & X). eauto.
  - intros k c i a z g fin P. back. destruct (li_took F L _ _ _ _ _ _ _ P) as (j & X). eauto.
  - intros k c i j P. back. apply Fw. exact (li_paired F L _ _ _ _ P).
  - intros k k1 k2 k3 i w m j n0 n' S A B A'. back. exact (li_chain F L _ _ _ _ _ _ _ _ _ _ S A B A').
  - intros k l n0 m W Le. back. apply Fw. exact (li_written F L _ _ _ _ W Le).
  - intros k l n0 W. back. apply Fw. exact (li_made F L _ _ _ W).
Qed.
Lemma held_firm : Firm F u -> (exists k, F k (Put up n a0 z0 Complete true)) -> Firm F1 u.
Proof.
  intros [A1 A2 A3 A4 A5 A6] (k0 & P0). constructor; intros; back.
  - eauto.
  - match goal with H : F _ (Got _ _ _ _ _ _) |- _ => destruct (A2 _ _ _ _ _ _ H) as (z' & P & Q) end. exists z'. split; [left; exact P|exact Q].
  - destruct H as [H|H]; [destruct (A3 _ _ _ _ H) as (k' & P); exists k'; left; exact P|injection H as -> -> ->; exists k0; left; exact P0].
  - match goal with H : F _ (Answer _ _ _) |- _ => destruct (A4 _ _ _ H) as (q & S) end. destruct S as (k1 & z & g & fin & G). exists q, k1, z, g, fin. left. exact G.
  - match goal with H : F _ (Generated _ _) |- _ => destruct (A5 _ _ _ H) as (i & a & z & g & fin & P & Q) end. exists i, a, z, g, fin. split; [left; exact P|exact Q].
  - left. eauto.
Qed.
End BESIDE.

(** ** The response to it is one *)
Lemma said_at v : forall ll qs i q l, Said_ok qs ll v -> nth_error qs i = Some q -> nth_error ll i = Some l -> exists k, Group (req_method q) l k.
Proof.
  induction ll as [|l0 ll IH]; intros qs i q l Sd Nq Nl; [destruct i; discriminate Nl|]. destruct qs as [|q0 qs]; [destruct Sd|]. destruct Sd as (k & G & Sd). destruct i as [|i]; [injection Nq as <-; injection Nl as <-; eauto|].
  destruct ll as [|l1 ll]; [destruct i; discriminate Nl|]. destruct Sd as (_ & _ & Sd). exact (IH qs i q l Sd Nq Nl).
Qed.
Lemma lone (E : list D.out_ev) ll n w0 m l k : len ll = S n -> nth_error ll n = Some l -> Group m l k ->
  (forall i e, nth_error E i = Some e -> upto E i < w0 -> exists g, nth_error (gins 0 0 ll) i = Some g /\ ri_group g = D.e_no e /\ fin_of g = D.e_final e /\ ri_at g = upto E i) ->
  (forall i g, nth_error (gins 0 0 ll) i = Some g -> (i < len E /\ upto E i < w0) \/ w0 <= ri_at g) -> (exists i e, nth_error E i = Some e /\ upto E i < w0 /\ len ll = S (D.e_no e)) ->
  (forall e, In e E -> D.e_no e = n -> D.e_final e = true) -> exists r u, l = [(r, u)] /\ RspOctets rstrict m u r k /\ interim (rsp_status r) = false /\ 200 <= rsp_status r /\ k <> CTunnel.
Proof.
  intros Ln Nl G At Mo (i & e & Ne & Lw & Le) One. destruct G as [r u0 k R I L K _|r u0 l k R I _ _ G]; [exists r, u0; auto 6|exfalso].
  destruct (@exists_last _ ll) as (L & l1 & EL); [intros ->; discriminate Ln|]. assert (LL : len L = n) by (rewrite EL, length_app in Ln; cbn in Ln; lia). rewrite EL, nth_error_app2, LL, Nat.sub_diag in Nl by lia. cbn in Nl. injection Nl as ->.
  assert (Eg : gins 0 0 ll = gins 0 0 L ++ gnews n (len (gtexts L)) ((r, u0) :: l)) by (rewrite EL, gins_app; cbn [gins]; rewrite app_nil_r, LL; reflexivity).
  destruct (At _ _ Ne Lw) as (g & Ng & Gg & _ & Ag). set (g1 := mkRinst n 0 r u0 (len (gtexts L))).
  assert (N1 : nth_error (gins 0 0 ll) (len (gins 0 0 L)) = Some g1) by (rewrite Eg, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  assert (F1 : fin_of g1 = false) by (unfold fin_of, g1; cbn [ri_rsp]; apply interim_range in I; apply Nat.leb_gt; lia).
  assert (A1 : len (gtexts L) <= ri_at g).
  { pose proof (nth_error_In _ _ Ng) as Ig. rewrite Eg in Ig. apply in_app_or in Ig as [Ig|Ig]; [exfalso; destruct (gins_in _ _ _ _ Ig) as (x & _ & N & _); assert (ri_group g - 0 < len L) by (apply nth_error_Some; congruence); lia|exact (proj1 (proj2 (insts_in _ _ _ _ _ Ig)))]. }
  destruct (Mo _ _ N1) as [(Li & Lw1)|Q]; [|cbn in Q; lia]. destruct (nth_error E (len (gins 0 0 L))) as [e1|] eqn:E1; [|apply nth_error_None in E1; lia].
  destruct (At _ _ E1 Lw1) as (g2 & N2 & G2 & F2 & _). rewrite N1 in N2. injection N2 as <-. rewrite (One e1 (nth_error_In _ _ E1) (eq_sym G2)) in F2. congruence.
Qed.

(** ** What is written, and what is asked, is as it was *)
Section WRITTEN.
Variables (n st b0 : nat) (mth : bytes) (t : list V.tev).
Lemma sw_for x p q : FvHttp.TRMade1.Made_for (V.bare (map (sw2 n st b0 mth) t)) x p q <-> FvHttp.TRMade1.Made_for (V.bare t) x p q.
Proof. unfold FvHttp.TRMade1.Made_for, FvHttp.TRMade1.Octet, FvHttp.TRMade1.Right. rewrite sw_bare, sw_labels, sw_makes, sw_conn, sw_begun. reflexivity. Qed.
Lemma sw_none x p : FvHttp.TRMade1.Made_none (V.bare (map (sw2 n st b0 mth) t)) x p <-> FvHttp.TRMade1.Made_none (V.bare t) x p.
Proof. unfold FvHttp.TRMade1.Made_none, FvHttp.TRMade1.Octet. rewrite sw_bare, sw_labels, sw_makes. reflexivity. Qed.
Lemma sw_asked r r' cc sc q j : TRRelay.s_deeds (V.part_side r cc sc (map (sw2 n st b0 mth) t)) (TRDesync.Asked q j) <-> TRRelay.s_deeds (V.part_side r' cc sc t) (TRDesync.Asked q j).
Proof. split; intros H; apply V.old_asked, TRLinks.asked1 in H; apply V.old_asked, TRLinks.asked1; rewrite sw_pconn, sw_begun in *; exact H. Qed.
End WRITTEN.

(** ** The connection *)
Section REFUSED.
Variables (cc : ccfg) (sc : scfg) (F : nat -> cfact -> Prop) (u : conn) (M : nat) (qu : list (request * bytes)) (E : list D.out_ev).
Variables (n b0 w0 m : nat) (sh : bool) (pa : option (nat * bool)) (q : request) (w : bytes).
Hypotheses (Pc : c_persist cc = true) (Pd : k_persist sc = true) (Lv : k_lv sc = Must).
Hypotheses (L : Lined F) (Fm : Firm F u).
Hypotheses (N : nth_error qu n = Some (q, w)) (Lb : b0 <= len w).
Local Abbreviation a0 := (len (qtext (firstn n qu))).
Local Abbreviation F1 := (Held_for F u n a0 (a0 + len w)).
Local Abbreviation std := (FvHttp.QARead.std sc).
Local Abbreviation ref := (refusing std).
Hypotheses (Ke : Keeps_part (k_proxy sc) qu (S n) E) (So : Seen_so F1 u M qu E (S n) w0 m sh pa).
Hypothesis One : forall e, In e E -> D.e_no e = n -> D.e_final e = true.
(** An execution in which request [n] is refused, after [b0] octets. *)
Record Refused_as (t : list V.tev) : Prop := mkRefusedAs {
  ra_log : exists st C, V.pconn t = pre_events qu n ++ XsTake n (Refused st (req_method q)) a0 (a0 + b0) Halted true :: C /\ Forall (fun e => calm e = true) C;
  ra_same : exists st t0 d0, t = map (sw2 n st b0 (req_method q)) t0 /\ Full_seen std cc sc F1 u t0 d0 }.
Theorem conn_refused : exists w1 w2 b, V.PRun ref cc sc (w1 ++ w2) b /\ Refused_as (w1 ++ w2) /\ Fits F (V.engine_part ref cc sc) u (w1 ++ w2) (Hp.wrote_ (V.pconn (w1 ++ w2))) /\
  FvHttp.TRMade1.labels (V.bare w1) = [] /\ begun (V.pconn w2) = [] /\ Hp.wrote_ (V.pconn (w1 ++ w2)) = len (ins HFXOctets.ToClient (V.pconn (w1 ++ w2))).
Proof.
  assert (P0 : exists k, F k (Put (Line u ToServer) n a0 (a0 + len w) Complete true)).
  { destruct (proj2 (so_ask _ _ _ _ _ _ _ _ _ _ So n a0 (a0 + len w)) ltac:(eauto)) as (k & P). exists k. apply held_same in P; [exact P|discriminate]. }
  pose proof (held_lined F u n a0 (a0 + len w) L) as L1. pose proof (held_firm F u n a0 (a0 + len w) Fm P0) as Fm1.
  destruct (texts_there F1 u M _ qu E (S n) w0 m sh pa L1 Ke So) as (ll & v & P & Lt & At & Mo & La).
  destruct (full_spoken cc sc qu (S n) ll v m sh pa Pc Pd Lv P (pa_ok F1 u M _ qu E (S n) w0 m sh pa L1 So ll v P Lt At)) as (t1 & t2 & t & b & R0 & R & Sf).
  pose proof (so_full F1 u M _ qu E (S n) w0 m sh pa L1 Fm1 So ll v P Lt At Mo std cc sc t1 t2 (sf_old _ _ _ _ _ _ _ _ _ _ Sf) t Sf) as Fs. pose proof (FvHttp.QABound.solid_std sc) as Sd.
  pose proof (full_quiet _ _ _ F1 u t _ Sd b b R R0 Fs L1 Fm1) as Qt. pose proof (fits_part _ _ _ Sd F1 u L1 Fm1 _ _ R0 (fu_seen _ _ _ _ _ _ _ Fs) _ _ R Fs) as Ft.
  pose proof (sp_told _ _ _ _ _ _ _ _ (sf_old _ _ _ _ _ _ _ _ _ _ Sf)) as T0. destruct (tp_form _ _ _ _ _ _ _ _ T0) as (E1 & Cm & An).
  assert (Ec : V.pconn t = half_events qu (S n) ++ FvHttp.TRMade1.conn t2) by (rewrite <- E1, <- FvHttp.TRMade1.conn_app; symmetry; exact (proj1 (fu_same _ _ _ _ _ _ _ Fs))).
  set (mth := req_method q). set (C := FvHttp.TRMade1.conn t2) in *.
  assert (Hs : exists st, forall e, In e C -> Told_so n st mth e).
  { rewrite Forall_forall in Cm. destruct (Nat.eq_dec (len ll) (S n)) as [Q|Q].
    - destruct (nth_error ll n) as [l|] eqn:Nl; [|apply nth_error_None in Nl; lia]. destruct (said_at v ll (reqs qu) n q l (proj2 (pt_said _ _ _ _ _ _ P)) ltac:(rewrite nth_error_map, N; reflexivity) Nl) as (k & G).
      destruct (lone E ll n w0 mth l k Q Nl G) as (r & u0 & -> & Ro & I & Le & K); [intros i e H1 H2; destruct (At i e H1 H2) as (g & X1 & X2 & X3 & X4 & _); eauto 6|exact Mo|apply La; intros ->; discriminate Q|exact One|].
      exists (rsp_status r). intros e I0. split; [exact (Cm _ I0)|]. intros gs cl ->. destruct (An _ _ _ I0) as (l & a & Nl' & -> & Cl). rewrite Nl in Nl'. injection Nl' as <-. split; [exact (Cl (eq_sym Q))|]. exists r, u0, false, k. rewrite gnews_rsp, gnews_text.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply W_final; [exact Ro|exact I|lia]|]. split; [exact K|]. apply cut_all. constructor; [exists k; exact Ro|constructor].
    - exists 400. intros e I0. split; [exact (Cm _ I0)|]. intros gs cl ->. exfalso. destruct (An _ _ _ I0) as (l & a & Nl' & _). assert (n < len ll) by (apply nth_error_Some; congruence). pose proof (proj1 (pt_said _ _ _ _ _ _ P)). lia. }
  destruct Hs as (st & Hs). set (sw_ := sw2 n st b0 mth). rewrite (half_last qu n q w N) in Ec. rewrite <- app_assoc in Ec. cbn [app] in Ec.
  assert (Nes : Forall (fun x : request * bytes => snd x <> []) qu).
  { apply Forall_forall. intros (q1 & x) I X. cbn in X. subst x. apply In_nth_error in I as (j & I). destruct (so_tex _ _ _ _ _ _ _ _ _ _ So _ _ _ I) as (cl & (_ & U)). exact (no_req_nil _ _ _ _ (U [])). }
  assert (Fx : forall e, In e (pre_events qu n) -> sw n st b0 mth e = e) by (intros e I; exact (proj1 (pre_fix qu n b0 st mth w Lb e I))).
  destruct (sw_prun n st b0 mth cc sc (pre_events qu n) C q a0 (a0 + len w) ltac:(lia) Fx (fun e I => proj1 (proj2 (pre_fix qu n b0 st mth w Lb e I))) Hs t b R [] ltac:(rewrite app_nil_r; exact Ec)) as (b1 & R1 & _).
  assert (Ec' : V.pconn t = half_events qu (S n) ++ C) by (rewrite (half_last qu n q w N), <- app_assoc; exact Ec).
  assert (Es : V.pconn (map sw_ t) = pre_events qu n ++ XsTake n (Refused st mth) a0 (a0 + b0) Halted true :: C) by (unfold sw_; rewrite sw_pconn, Ec'; exact (evs_sw qu n b0 st mth q w C N Lb Cm)).
  assert (Bg : begun (half_events qu (S n) ++ C) = qins 0 0 qu) by (unfold C; rewrite <- E1; exact (tp_begun _ _ _ _ _ _ _ _ T0)).
  assert (Bk : Read_so qu (S n) (TRBook.book_of (half_events qu (S n) ++ C))) by (unfold C; rewrite <- E1; exact (proj2 (tp_book _ _ _ _ _ _ _ _ T0))).
  assert (Qs : ~ TRRelay.Desync_on (V.part_side ref cc sc (map sw_ t))) by exact (sw_quiet qu n b0 st mth q w C N Nes Lb Cm cc sc t b b1 Ec' Bg Bk R R1 Qt).
  assert (Ew : Hp.wrote_ (V.pconn (map sw_ t)) = Hp.wrote_ (V.pconn t)) by (unfold sw_; now rewrite sw_pconn, sw_wrote).
  destruct (full_cut _ _ _ _ _ _ _ _ _ _ Sf) as (w1 & w2 & Et & C1 & C2). destruct (shown_cut _ _ _ _ _ _ _ _ (sf_old _ _ _ _ _ _ _ _ _ _ Sf)) as (_ & _ & A3). rewrite (proj1 (fu_same _ _ _ _ _ _ _ Fs)) in A3.
  exists (map sw_ w1), (map sw_ w2), b1. rewrite <- map_app, <- Et. split; [exact R1|]. split; [split; [exists st, C; auto|exists st, t, (t1 ++ t2); auto]|]. split.
  - rewrite Ew. destruct Ft as [_ _ _ Fmd Fno Fw (at_ & Inj & As & Fo)]. constructor; cbn [TRLink.g_run TRLink.g_good TRLink.g_side V.engine_part].
    + exists b1. exact R1.
    + exact Logic.I.
    + exact Qs.
    + intros x p. rewrite <- (Fmd x p). unfold TRLink.Is_made. cbn [TRLink.g_side V.engine_part V.part_side TRRelay.s_for TRRelay.s_none]. unfold sw_. split; (intros [(q1 & H)|H]; [left; exists q1|right]); [exact (proj1 (sw_for n st b0 mth t x p q1) H)|exact (proj1 (sw_none n st b0 mth t x p) H)|exact (proj2 (sw_for n st b0 mth t x p q1) H)|exact (proj2 (sw_none n st b0 mth t x p) H)].
    + intros x p H. apply (Fno x p). exact (proj1 (sw_none n st b0 mth t x p) H).
    + intros p. rewrite <- Fw. split; intros (k & H); exists k; [left; exact H|apply held_same in H; [exact H|discriminate]].
    + exists at_. split; [exact Inj|]. split.
      * intros q1 j. unfold sw_. rewrite (sw_asked n st b0 mth t ref std cc sc q1 j). rewrite (As q1 j). split; intros (k & a & z & Q & H); exists k, a, z; (split; [exact Q|]); [apply held_same in H; [exact H|discriminate]|left; exact H].
      * intros x p q1 H. apply (sw_for n st b0 mth t x p q1) in H. destruct (Fo x p q1 H) as (k & i & j & a & z & k' & (a1 & z1 & g & fin & P1 & Ra) & A & Q & P2). exists k, i, j, a, z, k'. apply held_same in P1; [|discriminate]. apply held_same in A; [|discriminate]. apply held_same in P2; [|discriminate]. split; [exists a1, z1, g, fin; auto|auto].
  - split; [|split].
    + unfold sw_. now rewrite sw_bare, sw_labels.
    + unfold sw_. now rewrite sw_pconn, sw_begun.
    + unfold sw_ at 2. rewrite sw_pconn, sw_ins, Ew. exact A3.
Qed.
End REFUSED.
