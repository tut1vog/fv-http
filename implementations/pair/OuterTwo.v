(** * DELTA-D2-A (file OuterTwo): executions with clients that no strict
      client can stand for

    [outside_beside] (D2-08) is one execution.  It begins with that of
    [ChunkTwo.chunks_beside]: client 0 has its answer, client 1 has one to a
    POST in chunks, client 2 is in the middle of a body.  Then, beside them
    and by the same rule of reading ([by_rfc]):
    - client 3 sends a body that is none: 400.  It is the execution of
      [ChunkTwo.bad_beside], which was one of the proxy alone, now with its
      client (D1-B-F02);
    - client 4 announces a chunk of 2 MiB: 413; client 5 sends more framing
      than nginx lets pass: 400 (DELTA-O71);
    - client 6 sends a message with a field behind its last chunk, and nginx
      reads it whole (D1-B-F03);
    - client 7 sends a request line without a version (DELTA-O68);
    - clients 8, 9 and 10 send the same octets, of which nginx makes one
      request each.  One of them means just that; one meant a longer message;
      one says nothing.
    For none of the three that are refused is anything ever at an origin.

    [hundred_beside] (D1-B-F03): with a proxy that tests for Expect, nginx
    writes 100 (Continue) while the body is open, the client gets it, uses it
    as the interim response to its message, and goes on to send.
    [loose_through] (D2-02, D2-08): a request that no strict sender writes,
    from a client, through the proxy, to the origin, which reads it whole.
    [meant_else] (D2-03, D2-04): the exchange of client 1, if it had meant
    something else: the same answer, from the same origin.

    The octets are chosen, the steps are those of the model; no program was
    run.  No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia.
From FvHttp Require NgxPassed Exec Sound.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RSer RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From NginxFV Require SpecRequestInit SpecChunked SpecBodyCaller.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse NgxBodies NgxChunkNormal.
From DMNginx Require NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyWide NgxProxyChunk.
From IVLife Require NgxJoint.
From DMJoint Require Import PairRun PairTwo.
From DMJoint Require ReqAgree ReqMade ChunkRun ChunkPass LooseRun WidePass.
From IVPair Require Import Near PoolView PoolLoans PoolWorld WholeWit PoolRefuse RefuseWorld PoolChunk ChunkWorld ChunkFacts OuterClient OuterWorld OuterFacts OuterSides.
From IVPair Require ClientRun ChunkTwo.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation zsb := (ReqLineStep.zs hostb).
Local Abbreviation len := List.length.
Module X := DMNgxProxy.NgxProxy.
Module Y := DMNgxProxy.NgxProxyChunk.
Module YW := DMNgxProxy.NgxProxyWide.
Module RQ := DMJoint.ReqAgree.
Module CX := DMJoint.ChunkRun.
Module LR := DMJoint.LooseRun.
Module NB := DMNginx.NgxChunk.
Module C2 := IVPair.ChunkTwo.

(** ** One client more *)
Section MORE.
Variables (rd : nat -> reading) (cd1 cd2 : code) (hostv : bytes).
Hypothesis Le : Lets rd.
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation hist := (phist_o rd cd1 cd2 hostv).
(** nginx refused the body of client [k] with status [z], at one step of the
    execution. *)
Definition Refuses (h : nat -> oworld) (M k z : nat) (c : BSC.kcfg) (w : list Z) : Prop := exists n, n < M /\ Refused_at (side_o (h n) k) (side_o (h (S n)) k) z c w /\ NB.chunk cd1 (side_o (h n) k) (side_o (h (S n)) k).
Definition Later (h : nat -> oworld) (M : nat) (h' : nat -> oworld) (M' : nat) : Prop := hist h' M' /\ M <= M' /\ forall n, n <= M -> h' n = h n.
Lemma later_trans h M h1 M1 h2 M2 : Later h M h1 M1 -> Later h1 M1 h2 M2 -> Later h M h2 M2.
Proof. intros (_ & L1 & E1) (H2 & L2 & E2). split; [exact H2|]. split; [lia|]. intros n L. rewrite E2 by lia. exact (E1 n L). Qed.
Lemma refuses_keep h M h' M' k z c w : Later h M h' M' -> Refuses h M k z c w -> Refuses h' M' k z c w.
Proof. intros (_ & L & E) (n & Ln & R). exists n. rewrite (E n), (E (S n)) by lia. split; [lia|exact R]. Qed.
Lemma star_goes w w' : star Step w w' -> goes_b cd1 (zs hostv) (o_px w) (o_px w').
Proof. induction 1 as [|a b S _ IH]; [apply GB0|]. destruct S as [k e ev _ _ _ _|k p' S Al _ _|c u o' _ _ _]; cbn [o_px]; [exact IH|exact (GBS _ _ _ _ k p' IH S Al)|exact IH]. Qed.
Lemma hist_star h M n m : hist h M -> n <= m -> m <= M -> star Step (h n) (h m).
Proof. intros H L. induction L as [|m L IH]; intros Lm; [apply star_refl|]. exact (star_app _ _ _ _ (IH ltac:(lia)) (star_one _ _ _ (Hist.hi_step _ _ _ _ H m ltac:(lia)))). Qed.
(** From then on that client has no request at an origin, whatever any client
    does (D2-06). *)
Theorem refuses_unsent h M k z c w : hist h M -> Refuses h M k z c w -> s_lives (side_o (h M) k) = [] /\ Unlent (o_px (h M)) k 0.
Proof.
  intros H (n & Ln & R & _). pose proof (bo_px _ _ _ _ (outer_base _ _ _ _ _ _ (S n) H ltac:(lia))) as B. destruct (proj1 (cut_stopped _ _ _ (ra_cut _ _ _ _ _ R))) as (o' & St).
  destruct (stopped_unsent _ _ _ _ _ _ B St (star_goes _ _ (hist_star h M (S n) M H ltac:(lia) (le_n _)))) as (L & _ & U). change (q_n (m_cl (w_px (shown (h (S n)))) k)) with (side_o (h (S n)) k) in *.
  rewrite (proj1 (ra_none _ _ _ _ _ R)) in *. split; [exact L|exact U].
Qed.
(** A client more that does what it likes, and nginx what it can do. *)
Theorem add_side h M l k b : hist h M -> Fresh (h M) k -> Forall Speaks l -> csides cd1 s0 b -> covers_down b (sent l) ->
  exists h' M', Later h M h' M' /\ o_ev (h' M') k = l /\ m_cl (o_px (h' M')) k = Cl b None [] /\ Apart k (h M) (h' M').
Proof.
  intros H F Sp Z C. destruct (beside rd cd1 cd2 hostv l (h M) k b Le (outer_base _ _ _ _ _ _ M H (le_n _)) F Sp Z C) as (w & S & E & Cl_ & A).
  destruct (hist_on_o _ _ _ _ _ _ _ H S) as (h' & M' & H' & L & Ag & E'). exists h', M'. rewrite E'. split; [split; auto|auto].
Qed.
Theorem add_cut h M l k a b z c w : hist h M -> Fresh (h M) k -> Forall Speaks l -> csides cd1 s0 a -> NB.chunk cd1 a b -> Refused_at a b z c w -> octz (sent l) = w ->
  exists h' M', Later h M h' M' /\ o_ev (h' M') k = l /\ m_cl (o_px (h' M')) k = Cl b None [] /\ Apart k (h M) (h' M') /\ Refuses h' M' k z c w.
Proof.
  intros H F Sp Z C R Ew. assert (Cb : covers_down b (sent l)) by (apply cover_flat; [rewrite (proj2 (ra_got _ _ _ _ _ R)); symmetry; exact Ew|exact (ra_lost _ _ _ _ _ R)]).
  destruct (add_side h M l k a H F Sp Z (CX.cless _ _ _ _ (or_intror C) Cb)) as (h1 & M1 & (H1 & L1 & E1) & Ev & Cl_ & A).
  destruct (px_alone rd cd1 cd2 hostv (h1 M1) k b [] (outer_base _ _ _ _ _ _ M1 H1 (le_n _))) as (w2 & S2 & E2 & C2_ & A2).
  - rewrite Cl_. reflexivity.
  - unfold as_one. rewrite Cl_. exact (Y.YChunk _ _ (X.P a (m_cs (o_px (h1 M1))) None []) _ b C eq_refl).
  - rewrite Ev. exact Cb.
  - exists (fun n => if n <=? M1 then h1 n else w2), (S M1). assert (La : (if S M1 <=? M1 then h1 (S M1) else w2) = w2) by (destruct (Nat.leb_spec (S M1) M1); [lia|reflexivity]). assert (Lb : (if M1 <=? M1 then h1 M1 else w2) = h1 M1) by (rewrite Nat.leb_refl; reflexivity).
    split; [split; [|split; [lia|]]|].
    + destruct H1 as [I1 G1]. split; [cbn [Nat.leb]; exact I1|]. intros n Ln. destruct (Nat.leb_spec n M1); [|lia]. destruct (Nat.leb_spec (S n) M1); [apply G1; lia|]. replace n with M1 by lia. exact S2.
    + intros n Ln. destruct (Nat.leb_spec n M1); [exact (E1 n Ln)|lia].
    + cbv beta. rewrite La, E2. split; [exact Ev|]. split; [exact C2_|]. split; [exact (apart_trans _ _ _ _ A A2)|]. exists M1. split; [lia|]. cbv beta. rewrite La, Lb.
      assert (Q1 : side_o (h1 M1) k = a) by (unfold side_o; rewrite Cl_; reflexivity). assert (Q2 : side_o w2 k = b) by (unfold side_o; rewrite C2_; reflexivity). rewrite Q1, Q2. auto.
Qed.
End MORE.

(** ** What the clients say and send *)
Definition cmain : bytes := CX.cclient.
Definition xbad : list xdo := [ExSends bbad].
Definition xlarge : list xdo := [ExMeans 0 blarge None; ExSends blarge].
Definition xframes (n : nat) : list xdo := [ExSends bhead; ExSends (skipn 54 (bframes n))].
Definition xtrail : list xdo := [ExMeans 0 btrail (Some tmsg); ExSends btrail].
Definition xnine : list xdo := [ExSends bnine].
Definition xsame : list xdo := [ExMeans 0 cmain (Some CX.cmsg); ExSends cmain].
Definition xmore : list xdo := [ExMeans 0 (cmain ++ cmain) None; ExSends cmain].
Definition xmute : list xdo := [ExSends cmain].
Lemma frames_sent n : octz (sent (xframes n)) = chead ++ zext n.
Proof. rewrite <- frames_octets. f_equal. unfold xframes, sent. cbn [flat_map sent_ev]. rewrite app_nil_r. reflexivity. Qed.
(** The places of the message that nginx reads in [cmain]. *)
Definition At_main (l : life) : Prop := l_beg l = start_in [] cfull fresh0 /\ l_tb l = cfull /\ stands (l_end l) = 66%Z /\ whole (l_end l).
Lemma main_place cd l : cd_mem cd = [] -> At_main l -> RQ.first_of cd l = 0 /\ RQ.end_of cd l = 66.
Proof. intros E (B & T & S & _). unfold RQ.first_of, RQ.end_of, NgxFacts.shift. rewrite E, B, T, S. vm_compute. auto. Qed.
Lemma main_side K L : exists b l, csides (coded K L) s0 b /\ s_lives b = [l] /\ At_main l /\ covers_down b cmain /\ Near b.
Proof.
  destruct (to_end_any K L Processed) as (m0 & q & lh & tr & _ & R). cbv zeta in R. do 2 eexists. split; [exact R|]. split; [reflexivity|]. split.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. do 3 eexists. reflexivity.
  - split; [apply cover_flat; vm_compute; reflexivity|near].
Qed.
(** For the latest model ([OldTwo]): no client has seen an end, and nginx has
    found none gone. *)
Definition All_near (w : oworld) : Prop := (forall k, seen (o_ev w k) = EOpen /\ Near (side_o w k)) /\ Near (o_or w 0) /\ len (m_cs (o_px w)) <= 1 /\ (forall u, In u (m_cs (o_px w)) -> X.u_open u = true /\ len (X.u_att u) <= 2).

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation rfc := (fun k : nat => by_rfc (cc k)).
Local Abbreviation hist := (phist_o rfc cdp cdr hostb).
Local Abbreviation Kp := (fun x => x = ck1 \/ x = ck2).
Local Abbreviation Lp := (fun _ : SE.copied => False).
Local Abbreviation Later_ := (Later rfc cdp cdr hostb).
Lemma lets_ : Lets rfc. Proof. exact (lets_rfc cc). Qed.

(** What is said of a client does not change when another one is added. *)
Record Stays (k : nat) (w w' : oworld) : Prop := mkStays { st_ev : o_ev w' k = o_ev w k; st_cl : m_cl (o_px w') k = m_cl (o_px w) k; st_cs : m_cs (o_px w') = m_cs (o_px w); st_or : forall c, o_or w' c = o_or w c }.
Lemma apart_stays j k w w' : Apart j w w' -> k <> j -> Stays k w w'.
Proof. intros A N. split; [exact (ap_ev _ _ _ A k N)|exact (ap_cl _ _ _ A k N)|exact (ap_cs _ _ _ A)|exact (ap_or _ _ _ A)]. Qed.
Lemma stays_trans k a b c : Stays k a b -> Stays k b c -> Stays k a c.
Proof. intros [A1 A2 A3 A4] [B1 B2 B3 B4]. split; intros; rewrite ?B1, ?B2, ?B3, ?B4; auto. Qed.
Lemma stays_refl k w : Stays k w w. Proof. split; reflexivity. Qed.

(** *** A request line without a version *)
Lemma add_nine h M k : hist h M -> Fresh (h M) k -> exists h' M' n, Later_ h M h' M' /\ o_ev (h' M') k = xnine /\ m_cl (o_px (h' M')) k = Cl n None [] /\ Apart k (h M) (h' M') /\
  s_got n = znine /\ Near n /\ exists l v, s_lives n = [l] /\ c_ph (l_end l) = PEnd (E09 v).
Proof.
  intros H F. destruct (nine_side Kp Lp) as (s & v & Ph & _ & R & N). cbv zeta in R, N.
  match type of N with YW.nines _ ?a ?b => set (na := a) in *; set (nb := b) in * end.
  assert (Ca : covers_down na (sent xnine)) by (apply cover_flat; vm_compute; reflexivity). assert (Cb : covers_down nb (sent xnine)) by (apply cover_flat; vm_compute; reflexivity).
  destruct (add_side rfc cdp cdr hostb lets_ h M xnine k na H F ltac:(repeat constructor) R Ca) as (h1 & M1 & La & Ev & Cl_ & A).
  destruct (px_alone rfc cdp cdr hostb (h1 M1) k nb [] (outer_base _ _ _ _ _ _ M1 (proj1 La) (le_n _))) as (w2 & S2 & E2 & C2_ & A2).
  - rewrite Cl_. reflexivity.
  - unfold as_one. rewrite Cl_. apply Y.YOld; [exact (YW.WNine _ _ _ _ _ _ N)|apply quiet_error; reflexivity].
  - rewrite Ev. exact Cb.
  - destruct (hist_on_o _ _ _ _ _ _ _ (proj1 La) (star_one _ _ _ S2)) as (h' & M' & H' & L & Ag & E'). exists h', M', nb. rewrite E', E2. split; [exact (later_trans _ _ _ _ _ _ _ _ _ _ La (conj H' (conj L Ag)))|].
    split; [exact Ev|]. split; [exact C2_|]. split; [exact (apart_trans _ _ _ _ A A2)|]. split; [reflexivity|]. split; [near|]. do 2 eexists. split; [reflexivity|exact Ph].
Qed.

(** *** All of them *)
(** Request 0 of client [k] is the octets up to [z] of what it sent. *)
Local Abbreviation Took0 := (fun w k z => Took cdp w k 0 0 z).
Theorem outside_beside_near n : (8 * NB.max_body + 4 <= Z.of_nat n)%Z -> exists h M, hist h M /\ let w := h M in
  (* the clients of before: client 1 has the answer of the origin, client 2 waits in its body *)
  (o_ev w 1 = outer C2.uB /\ made_by (shown w) 1 0 (Passed 0 1 1) /\ len (s_lives (o_or w 0)) = 2 /\ 
   o_ev w 2 = outer C2.uh /\ exists at0, In_body (shown w) 2 at0 (kh cpart)) /\
  (* a body that is none; too large; too much framing *)
  (o_ev w 3 = xbad /\ (exists c, Refuses cdp h M 3 400 c cbad)) /\
  (o_ev w 4 = xlarge /\ Refuses cdp h M 4 413 klarge zlarge) /\
  (o_ev w 5 = xframes n /\ Refuses cdp h M 5 400 (kframes n) (chead ++ zext n)) /\
  (forall k, 3 <= k <= 5 -> s_lives (side_o w k) = [] /\ Unlent (o_px w) k 0) /\
  (* a field behind the body *)
  (o_ev w 6 = xtrail /\ Took0 w 6 (len btrail) /\ what_meant (o_ev w 6) 0 (len btrail) = Fact 0) /\
  (* no version *)
  (o_ev w 7 = xnine /\ exists l v, s_lives (side_o w 7) = [l] /\ c_ph (l_end l) = PEnd (E09 v)) /\
  (* the same octets, and three meanings *)
  (sent (o_ev w 8) = cmain /\ sent (o_ev w 9) = cmain /\ sent (o_ev w 10) = cmain /\ Took0 w 8 66 /\ Took0 w 9 66 /\ Took0 w 10 66 /\
   what_meant (o_ev w 8) 0 66 = Fact 0 /\ what_meant (o_ev w 9) 0 66 = Nothing /\ what_meant (o_ev w 10) 0 66 = Unknown) /\ All_near w.
Proof.
  intros Ln. destruct (C2.chunks_beside_near ro lv) as (h0 & _ & _ & _ & M0 & L0 & H0 & _ & _ & _ & _ & _ & _ & (E1 & E2_ & _ & _ & N2 & _ & Mb & Ha) & _ & _ & _ & Fr0 & Nr0 & No0 & Ev0). assert (Mc0 : m_cs (w_px (h0 M0)) = [IVPair.PoolTwo.both IVPair.PoolTwo.a2']) by exact E2_.
  destruct (strict_outer _ _ _ _ _ _ H0) as (H & _). set (g0 := fun n => lift (h0 n)) in *.
  assert (F0 : forall k, 3 <= k -> Fresh (g0 M0) k) by (intros k Lk; destruct (Fr0 k Lk) as (A & B); split; [unfold g0, lift; cbn [o_ev]; rewrite A; reflexivity|exact B]).
  (* 3, 4, 5 *)
  assert (Bad : exists a b c, csides cdp s0 a /\ NB.chunk cdp a b /\ Refused_at a b 400 c cbad).
  { destruct (to_bad Kp Lp) as (s1 & s2 & Z & C & q & lh & tr & m0 & Es & _). destruct (cut_step _ _ s2 _ (EBody cbad) C (f_equal s_cur Es) eq_refl eq_refl) as [(W & p & x & X0)|(z & Cu)]; [discriminate X0|].
    pose proof Cu as (o & o' & at0 & c & e & Eo & _ & _ & _ & Pc & Rf & Eo' & _ & _ & _ & Pe & _). rewrite Es in Eo'. injection Eo' as <-. cbn in Pe. injection Pe as <-. assert (z = 400) as -> by (inversion Rf; reflexivity).
    exists s1, s2, c. split; [exact Z|]. split; [exact C|]. split; [exact Cu|exists o; auto| |rewrite Es; auto|rewrite Es; reflexivity|rewrite Es; near]. split; [|rewrite Es; reflexivity].
    assert (G : forall a b, NB.chunk cdp a b -> Cuts a b 400 -> s_got a = s_got b); [|rewrite (G _ _ C Cu), Es; reflexivity].
    intros a b Sc (o1 & o2 & a1 & c1 & e1 & Q1 & _ & _ & _ & Q2 & Rf1 & Q3 & _ & _ & _ & Q4 & _). destruct Sc as [| | |c2 e2 z2 q2 lh2 tr2 sn rs mo kp bg at2 tb nx out g w t k ls E F Rf2 Aw|]; try reflexivity.
    - cbn [s_cur] in Q1, Q3. injection Q1 as <-. injection Q3 as <-. cbn [o_c] in *. destruct H4 as [(c3 & X1)|(w3 & p3 & x3 & X1)]; rewrite X1 in Q4; [discriminate Q4|]. injection Q4 as <-. inversion Rf1. }
  destruct Bad as (a3 & b3 & c3 & Z3 & C3 & R3).
  destruct (add_cut rfc cdp cdr hostb lets_ _ _ xbad 3 a3 b3 400 c3 cbad H (F0 3 ltac:(lia)) ltac:(repeat constructor) Z3 C3 R3 ltac:(vm_compute; reflexivity)) as (g3 & M3 & La3 & Ev3 & Cl3 & A3 & Rf3).
  destruct (large_side Kp Lp) as (a4 & b4 & Z4 & C4 & R4).
  destruct (add_cut rfc cdp cdr hostb lets_ _ _ xlarge 4 a4 b4 413 _ _ (proj1 La3) (apart_fresh _ _ _ 4 A3 ltac:(discriminate) (F0 4 ltac:(lia))) ltac:(repeat constructor) Z4 C4 R4 ltac:(vm_compute; reflexivity)) as (g4 & M4 & La4 & Ev4 & Cl4 & A4 & Rf4).
  destruct (frames_side Kp Lp n Ln) as (a5 & b5 & Z5 & C5 & R5).
  destruct (add_cut rfc cdp cdr hostb lets_ _ _ (xframes n) 5 a5 b5 400 _ _ (proj1 La4) (apart_fresh _ _ _ 5 A4 ltac:(discriminate) (apart_fresh _ _ _ 5 A3 ltac:(discriminate) (F0 5 ltac:(lia)))) ltac:(repeat constructor) Z5 C5 R5 (frames_sent n)) as (g5 & M5 & La5 & Ev5 & Cl5 & A5 & Rf5).
  assert (F5 : forall k, 6 <= k -> Fresh (g5 M5) k) by (intros k Lk; apply (apart_fresh _ _ _ k A5); [lia|]; apply (apart_fresh _ _ _ k A4); [lia|]; apply (apart_fresh _ _ _ k A3); [lia|]; apply F0; lia).
  (* 6, 7 *)
  destruct (trailer_side Kp Lp) as (b6 & l6 & Z6 & Li6 & Ph6 & Bg6 & Tb6 & _ & _ & Gt6 & Lo6 & Nr6).
  destruct (add_side rfc cdp cdr hostb lets_ _ _ xtrail 6 b6 (proj1 La5) (F5 6 ltac:(lia)) ltac:(repeat constructor) Z6) as (g6 & M6 & La6 & Ev6 & Cl6 & A6); [apply cover_flat; [rewrite Gt6; vm_compute; reflexivity|exact Lo6]|].
  destruct (add_nine _ _ 7 (proj1 La6) (apart_fresh _ _ _ 7 A6 ltac:(discriminate) (F5 7 ltac:(lia)))) as (g7 & M7 & b7 & La7 & Ev7 & Cl7 & A7 & _ & Nr7 & l7 & v7 & Li7 & Ph7).
  assert (F7 : forall k, 8 <= k -> Fresh (g7 M7) k) by (intros k Lk; apply (apart_fresh _ _ _ k A7); [lia|]; apply (apart_fresh _ _ _ k A6); [lia|]; apply F5; lia).
  (* 8, 9, 10 *)
  destruct (main_side Kp Lp) as (b & l & Zb & Lb & Ma & Cb & Nrb).
  destruct (add_side rfc cdp cdr hostb lets_ _ _ xsame 8 b (proj1 La7) (F7 8 ltac:(lia)) ltac:(repeat constructor) Zb Cb) as (g8 & M8 & La8 & Ev8 & Cl8 & A8).
  destruct (add_side rfc cdp cdr hostb lets_ _ _ xmore 9 b (proj1 La8) (apart_fresh _ _ _ 9 A8 ltac:(discriminate) (F7 9 ltac:(lia))) ltac:(repeat constructor) Zb Cb) as (g9 & M9 & La9 & Ev9 & Cl9 & A9).
  destruct (add_side rfc cdp cdr hostb lets_ _ _ xmute 10 b (proj1 La9) (apart_fresh _ _ _ 10 A9 ltac:(discriminate) (apart_fresh _ _ _ 10 A8 ltac:(discriminate) (F7 10 ltac:(lia)))) ltac:(repeat constructor) Zb Cb) as (h & M & La10 & Ev10 & Cl10 & A10).
  pose proof (proj1 La10) as Hh.
  (* what stays *)
  assert (T9 : forall k, k <> 10 -> Stays k (g9 M9) (h M)) by (intros k N; exact (apart_stays _ _ _ _ A10 N)).
  assert (T8 : forall k, k < 9 -> Stays k (g8 M8) (h M)) by (intros k N; refine (stays_trans _ _ _ _ (apart_stays _ _ _ _ A9 _) (T9 k _)); lia).
  assert (T7 : forall k, k < 8 -> Stays k (g7 M7) (h M)) by (intros k N; refine (stays_trans _ _ _ _ (apart_stays _ _ _ _ A8 _) (T8 k _)); lia).
  assert (T6 : forall k, k < 7 -> Stays k (g6 M6) (h M)) by (intros k N; refine (stays_trans _ _ _ _ (apart_stays _ _ _ _ A7 _) (T7 k _)); lia).
  assert (T5 : forall k, k < 6 -> Stays k (g5 M5) (h M)) by (intros k N; refine (stays_trans _ _ _ _ (apart_stays _ _ _ _ A6 _) (T6 k _)); lia).
  assert (T4 : forall k, k < 5 -> Stays k (g4 M4) (h M)) by (intros k N; refine (stays_trans _ _ _ _ (apart_stays _ _ _ _ A5 _) (T5 k _)); lia).
  assert (T3 : forall k, k < 4 -> Stays k (g3 M3) (h M)) by (intros k N; refine (stays_trans _ _ _ _ (apart_stays _ _ _ _ A4 _) (T4 k _)); lia).
  assert (T0 : forall k, k < 3 -> Stays k (g0 M0) (h M)) by (intros k N; refine (stays_trans _ _ _ _ (apart_stays _ _ _ _ A3 _) (T3 k _)); lia).
  pose proof (later_trans _ _ _ _ _ _ _ _ _ _ (later_trans _ _ _ _ _ _ _ _ _ _ (later_trans _ _ _ _ _ _ _ _ _ _ La6 La7) (later_trans _ _ _ _ _ _ _ _ _ _ La8 La9)) La10) as L5.
  pose proof (later_trans _ _ _ _ _ _ _ _ _ _ La5 L5) as L4. pose proof (later_trans _ _ _ _ _ _ _ _ _ _ La4 L4) as L3.
  pose proof (refuses_keep _ _ _ _ _ _ _ _ _ _ _ _ L3 Rf3) as Q3. pose proof (refuses_keep _ _ _ _ _ _ _ _ _ _ _ _ L4 Rf4) as Q4. pose proof (refuses_keep _ _ _ _ _ _ _ _ _ _ _ _ L5 Rf5) as Q5.
  assert (Tk : forall k, m_cl (o_px (h M)) k = Cl b None [] -> Took cdp (h M) k 0 0 66).
  { intros k E. exists l. unfold side_o. rewrite E. cbn [q_n]. rewrite Lb. split; [reflexivity|]. split; [exact (proj2 (proj2 (proj2 Ma)))|]. exact (main_place cdp l eq_refl Ma). }
  assert (An : All_near (h M)).
  { split; [|destruct (T0 0 ltac:(lia)) as [_ _ X3 X4]; split; [rewrite X4; exact No0|rewrite X3; change (len (m_cs (w_px (h0 M0))) <= 1 /\ forall u, In u (m_cs (w_px (h0 M0))) -> X.u_open u = true /\ len (X.u_att u) <= 2); rewrite Mc0; split; [cbn; lia|intros u [<-|[]]; split; [reflexivity|cbn; lia]]]].
    intros k. unfold side_o. destruct (Nat.le_gt_cases 3 k) as [L3_|L3_].
    2: { destruct (T0 k L3_) as [X1 X2 _ _]. rewrite X1, X2. split; [|exact (Nr0 k)]. change (seen (outer (w_ev (h0 M0) k)) = EOpen). destruct (Ev0 k) as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; reflexivity. }
    destruct (Nat.eq_dec k 3) as [->|]; [rewrite (st_ev _ _ _ (T3 3 ltac:(lia))), (st_cl _ _ _ (T3 3 ltac:(lia))), Ev3, Cl3; split; [reflexivity|exact (ra_near _ _ _ _ _ R3)]|].
    destruct (Nat.eq_dec k 4) as [->|]; [rewrite (st_ev _ _ _ (T4 4 ltac:(lia))), (st_cl _ _ _ (T4 4 ltac:(lia))), Ev4, Cl4; split; [reflexivity|exact (ra_near _ _ _ _ _ R4)]|].
    destruct (Nat.eq_dec k 5) as [->|]; [rewrite (st_ev _ _ _ (T5 5 ltac:(lia))), (st_cl _ _ _ (T5 5 ltac:(lia))), Ev5, Cl5; split; [reflexivity|exact (ra_near _ _ _ _ _ R5)]|].
    destruct (Nat.eq_dec k 6) as [->|]; [rewrite (st_ev _ _ _ (T6 6 ltac:(lia))), (st_cl _ _ _ (T6 6 ltac:(lia))), Ev6, Cl6; split; [reflexivity|exact Nr6]|].
    destruct (Nat.eq_dec k 7) as [->|]; [rewrite (st_ev _ _ _ (T7 7 ltac:(lia))), (st_cl _ _ _ (T7 7 ltac:(lia))), Ev7, Cl7; split; [reflexivity|exact Nr7]|].
    destruct (Nat.eq_dec k 8) as [->|]; [rewrite (st_ev _ _ _ (T8 8 ltac:(lia))), (st_cl _ _ _ (T8 8 ltac:(lia))), Ev8, Cl8; split; [reflexivity|exact Nrb]|].
    destruct (Nat.eq_dec k 9) as [->|]; [rewrite (st_ev _ _ _ (T9 9 ltac:(lia))), (st_cl _ _ _ (T9 9 ltac:(lia))), Ev9, Cl9; split; [reflexivity|exact Nrb]|].
    destruct (Nat.eq_dec k 10) as [->|]; [rewrite Ev10, Cl10; split; [reflexivity|exact Nrb]|].
    destruct (apart_fresh _ _ _ k A10 ltac:(lia) (apart_fresh _ _ _ k A9 ltac:(lia) (apart_fresh _ _ _ k A8 ltac:(lia) (F7 k ltac:(lia))))) as (Y1 & Y2). rewrite Y1, Y2. split; [reflexivity|exact near0]. }
  exists h, M. split; [exact Hh|]. cbv zeta. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|exact An]]]]]]]].
  - destruct (T0 1 ltac:(lia)) as [X1 X2 X3 X4], (T0 2 ltac:(lia)) as [Y1 Y2 _ _]. split; [rewrite X1; unfold g0, lift; cbn [o_ev]; rewrite E1; reflexivity|]. split.
    + cbn [made_by] in *. cbn [shown w_px] in *. rewrite X2, X3. exact Mb.
    + split; [rewrite X4; exact N2|]. destruct Ha as [Eh (at0 & Ib) _ _]. split; [rewrite Y1; unfold g0, lift; cbn [o_ev]; rewrite Eh; reflexivity|]. exists at0. unfold In_body in *. cbn [shown w_px] in *. rewrite Y2. exact Ib.
  - split; [rewrite (st_ev _ _ _ (T3 3 ltac:(lia))); exact Ev3|eauto].
  - split; [rewrite (st_ev _ _ _ (T4 4 ltac:(lia))); exact Ev4|exact Q4].
  - split; [rewrite (st_ev _ _ _ (T5 5 ltac:(lia))); exact Ev5|exact Q5].
  - intros k Lk. assert (C : k = 3 \/ k = 4 \/ k = 5) by lia. destruct C as [->|[->| ->]]; [exact (refuses_unsent _ _ _ _ _ _ _ _ _ _ Hh Q3)|exact (refuses_unsent _ _ _ _ _ _ _ _ _ _ Hh Q4)|exact (refuses_unsent _ _ _ _ _ _ _ _ _ _ Hh Q5)].
  - destruct (T6 6 ltac:(lia)) as [X1 X2 _ _]. rewrite X1, Ev6. split; [reflexivity|]. split; [|vm_compute; reflexivity]. exists l6. unfold side_o. rewrite X2, Cl6. cbn [q_n]. rewrite Li6. split; [reflexivity|]. split; [do 3 eexists; exact Ph6|].
    unfold RQ.first_of, RQ.end_of, NgxFacts.shift, stands. rewrite Bg6, Tb6, Ph6. vm_compute. auto.
  - destruct (T7 7 ltac:(lia)) as [X1 X2 _ _]. rewrite X1. split; [exact Ev7|]. exists l7, v7. unfold side_o. rewrite X2, Cl7. auto.
  - destruct (T8 8 ltac:(lia)) as [X1 X2 _ _], (T9 9 ltac:(lia)) as [Y1 Y2 _ _]. rewrite X1, Y1, Ev8, Ev9, Ev10. do 3 (split; [reflexivity|]). split; [apply Tk; rewrite X2; exact Cl8|]. split; [apply Tk; rewrite Y2; exact Cl9|]. split; [exact (Tk 10 Cl10)|]. vm_compute. auto.
Qed.
Theorem outside_beside n : (8 * NB.max_body + 4 <= Z.of_nat n)%Z -> exists h M, hist h M /\ let w := h M in
  (* the clients of before: client 1 has the answer of the origin, client 2 waits in its body *)
  (o_ev w 1 = outer C2.uB /\ made_by (shown w) 1 0 (Passed 0 1 1) /\ len (s_lives (o_or w 0)) = 2 /\ 
   o_ev w 2 = outer C2.uh /\ exists at0, In_body (shown w) 2 at0 (kh cpart)) /\
  (* a body that is none; too large; too much framing *)
  (o_ev w 3 = xbad /\ (exists c, Refuses cdp h M 3 400 c cbad)) /\
  (o_ev w 4 = xlarge /\ Refuses cdp h M 4 413 klarge zlarge) /\
  (o_ev w 5 = xframes n /\ Refuses cdp h M 5 400 (kframes n) (chead ++ zext n)) /\
  (forall k, 3 <= k <= 5 -> s_lives (side_o w k) = [] /\ Unlent (o_px w) k 0) /\
  (* a field behind the body *)
  (o_ev w 6 = xtrail /\ Took0 w 6 (len btrail) /\ what_meant (o_ev w 6) 0 (len btrail) = Fact 0) /\
  (* no version *)
  (o_ev w 7 = xnine /\ exists l v, s_lives (side_o w 7) = [l] /\ c_ph (l_end l) = PEnd (E09 v)) /\
  (* the same octets, and three meanings *)
  (sent (o_ev w 8) = cmain /\ sent (o_ev w 9) = cmain /\ sent (o_ev w 10) = cmain /\ Took0 w 8 66 /\ Took0 w 9 66 /\ Took0 w 10 66 /\
   what_meant (o_ev w 8) 0 66 = Fact 0 /\ what_meant (o_ev w 9) 0 66 = Nothing /\ what_meant (o_ev w 10) 0 66 = Unknown).
Proof.
  intros Ln. destruct (outside_beside_near n Ln) as (h & M & H & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _). exists h, M. cbv zeta. auto 12.
Qed.
End WIT.

(** ** From the first state *)
Definition ow0 : oworld := OWorld (fun _ => []) m0 (fun _ => s0).
Section FIRST.
Variables (rd : nat -> reading) (cd1 cd2 : code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation hist := (phist_o rd cd1 cd2 hostv).
Lemma first_hist : hist (fun _ => ow0) 0. Proof. split; [split; reflexivity|intros n L; lia]. Qed.
Lemma first_star w : star Step ow0 w -> exists h M, hist h M /\ h M = w.
Proof. intros S. destruct (hist_on_o _ _ _ _ _ _ _ first_hist S) as (h & M & H & _ & _ & E). eauto. Qed.
Lemma first_base : Basic_o cd1 cd2 hostv (shown ow0). Proof. exact (outer_base _ _ _ _ _ _ 0 first_hist (le_n _)). Qed.
(** The client does one thing more. *)
Lemma cl_go w k e : Can (s_wire (side_o w k)) (s_shut (side_o w k) = true) (o_ev w k) e -> rd k (o_ev w k) e -> exists w', Step w w' /\ o_ev w' k = o_ev w k ++ [e] /\ o_px w' = o_px w /\ o_or w' = o_or w /\ forall j, j <> k -> o_ev w' j = o_ev w j.
Proof.
  intros C R. exists (OWorld (put k (o_ev w k ++ [e]) (o_ev w)) (o_px w) (o_or w)). split; [|split; [apply put_at|split; [reflexivity|split; [reflexivity|intros j N; exact (put_off _ _ _ _ N)]]]]. exact (OwClient rd cd1 cd2 hostv w k e _ C R (put_at _ _ _) (fun j N => put_off _ _ _ _ N)).
Qed.
(** One step of the proxy for the one client that is there. *)
Record Solo (w : oworld) (ev : list xdo) (p : X.pst) (o : st) : Prop := mkSolo { so_e : o_ev w 0 = ev; so_p : as_one (o_px w) 0 = p; so_o : o_or w 0 = o; so_r : forall k, k <> 0 -> o_ev w k = [] /\ m_cl (o_px w) k = Cl s0 None [] }.
Lemma px_go w ev p o p' : Solo w ev p o -> Y.pbody cd1 (zs hostv) p p' -> covers_down (X.p_n p') (sent ev) -> match X.p_cs p' with [] => True | [u] => exists z, octz (s_wire o) = X.u_got u ++ z | _ => False end -> exists w', Step w w' /\ Solo w' ev p' o.
Proof.
  intros [A B C R] S Cv U. exists (OWorld (o_ev w) (after (o_px w) 0 p') (o_or w)). split.
  - apply (OwPool rd cd1 cd2 hostv w 0 p'); [rewrite B; exact S| |rewrite A; exact Cv|].
    + intros k c N T. rewrite (proj2 (R k N)) in T. discriminate T.
    + intros c u E. destruct (X.p_cs p') as [|u0 [|u1 l]]; [destruct c; discriminate E| |destruct U]. destruct c as [|c]; [|destruct c; discriminate E]. injection E as <-. rewrite C. exact U.
  - split; cbn [o_ev o_px o_or]; [exact A|unfold as_one; rewrite after_at; destruct p'; reflexivity|exact C|]. intros k N. rewrite after_off by exact N. exact (R k N).
Qed.
Lemma or_go w ev p o u b : Solo w ev p o -> X.p_cs p = [u] -> csides cd2 o b -> covers_down b (X.u_wire u) -> exists w', star Step w w' /\ Solo w' ev p b.
Proof.
  intros A Ec Z. assert (One : forall v o1 o2, Solo v ev p o1 -> NB.body_step cd2 o1 o2 -> covers_down o2 (X.u_wire u) -> exists v', Step v v' /\ Solo v' ev p o2).
  { intros v o1 o2 [V1 V2 V3 V4] S C. exists (OWorld (o_ev v) (o_px v) (put 0 o2 (o_or v))). split; [|split; cbn [o_ev o_px o_or]; auto]. apply (OwOrigin rd cd1 cd2 hostv v 0 u o2).
    - change (nth_error (X.p_cs (as_one (o_px v) 0)) 0 = Some u). rewrite V2, Ec. reflexivity.
    - rewrite V3. exact S.
    - exists (X.u_wire u). split; [apply starts_refl|exact C]. }
  induction Z as [|b d _ IH S|b d _ IH S]; intros C; [exists w; split; [apply star_refl|exact A]|..].
  - destruct (IH (CX.cless _ _ _ _ (or_introl S) C)) as (v & Sv & Av). destruct (One v b d Av (side_body _ _ _ S) C) as (v' & S' & A'). exists v'. split; [exact (star_app _ _ _ _ Sv (star_one _ _ _ S'))|exact A'].
  - destruct (IH (CX.cless _ _ _ _ (or_intror S) C)) as (v & Sv & Av). destruct (One v b d Av (NB.BChunk _ _ _ S) C) as (v' & S' & A'). exists v'. split; [exact (star_app _ _ _ _ Sv (star_one _ _ _ S'))|exact A'].
Qed.
End FIRST.

(** ** 100 (Continue), in the joint execution *)
Definition brest : bytes := Eval vm_compute in zoct (SW.line "2"%string ++ SW.codes "hi"%string ++ [13; 10]%Z ++ SW.line "0"%string ++ [13; 10]%Z).
Definition emsg : request := Eval vm_compute in match Exec.exec_fuel strict (S (len (bexpect ++ brest))) (bexpect ++ brest) with Exec.Ok (q, _) [] => q | _ => mkRequest [] [] (1, 1) [] [] [] end.
Definition r100 : response := Eval vm_compute in match resp_exec rlenient false 200 NgxNormal.wpost s100 with Exec.Ok (r, _) _ => r | _ => no_rsp end.
Lemma emsg_ok : ReqOctets strict (bexpect ++ brest) emsg false /\ req_body emsg = [x68; x69].
Proof.
  split; [|vm_compute; reflexivity]. assert (E : Exec.exec_fuel strict (S (len (bexpect ++ brest))) (bexpect ++ brest) = Exec.Ok (emsg, false) []) by (vm_compute; reflexivity).
  apply Sound.exec_fuel_sound in E. apply req_octets in E as (v & Ev & H). rewrite app_nil_r in Ev. subst v. exact H.
Qed.
Lemma reads100 ro : ClientSays ro EOpen (req_method emsg) s100 (CRead r100 [] CKeep).
Proof. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. Qed.
Local Abbreviation No_ := (fun _ : SE.kept => False).
Local Abbreviation Lo_ := (fun _ : SE.copied => False).
Definition cdh : code := codex No_ Lo_ asks.
Definition xhead : list xdo := [ExMeans 0 (bexpect ++ brest) (Some emsg); ExSends bexpect].
Definition xafter : list xdo := ((xhead ++ [ExGets s100]) ++ [ExUses (Some 0) (Some r100) 0 25 false MSend]) ++ [ExSends brest].
Theorem hundred_beside_near (ro : rrole) (lv : level) : exists h M, phist_o (fun _ => by_rfc (cw ro lv)) cdh cdr hostb h M /\ let w := h M in
  o_ev w 0 = xafter /\ rsp_status r100 = 100 /\ sent (o_ev w 0) = bexpect ++ brest /\ ReqOctets strict (sent (o_ev w 0)) emsg false /\
  (* nginx wrote it, and is in the body still: it has read the head and no more *)
  s_wire (side_o w 0) = s100 /\ s_resp (side_o w 0) = [OutEv 0 false s100 Whole] /\ s_got (side_o w 0) = octz bexpect /\ s_lives (side_o w 0) = [] /\
  (exists o c, s_cur (side_o w 0) = Some o /\ o_left o = true /\ c_ph (o_c o) = PChunk c) /\
  (* the client used it for its message 0, which waits still for its last answer *)
  (forall p, p < 25 -> used_for (o_ev w 0) p = Fact 0) /\ waits (o_ev w 0) = [Some emsg] /\ All_near w.
Proof.
  set (rd := fun _ : nat => by_rfc (cw ro lv)). assert (Le : Lets rd) by exact (lets_rfc (fun _ => cw ro lv)).
  destruct (hundred_side No_ Lo_) as (a & b & Za & Sb & Gb & Lb & _ & Wb & Rb & Li & (_ & Nr) & (o & c & Eo & _ & Lf & Ph)). fold cdh in Za, Sb.
  destruct (beside rd cdh cdr hostb xhead ow0 0 b Le (first_base rd _ _ _) (conj eq_refl eq_refl) ltac:(repeat constructor) (CsS _ _ _ _ Za Sb)) as (w1 & S1 & E1 & C1 & A1); [apply cover_flat; [rewrite Gb; vm_compute; reflexivity|exact Lb]|].
  assert (D1 : side_o w1 0 = b) by (unfold side_o; rewrite C1; reflexivity).
  destruct (cl_go rd cdh cdr hostb w1 0 (ExGets s100)) as (w2 & S2 & E2 & P2 & O2 & V2); [rewrite E1, D1, Wb; split; [reflexivity|split; [reflexivity|exists []; reflexivity]]|exact Logic.I|]. rewrite E1 in E2.
  destruct (cl_go rd cdh cdr hostb w2 0 (ExUses (Some 0) (Some r100) 0 25 false MSend)) as (w3 & S3 & E3 & P3 & O3 & V3).
  { rewrite E2. vm_compute. lia. }
  { rewrite E2. unfold rd. split; [left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists emsg, [], CKeep. split; [reflexivity|]. split; [exact (reads100 _)|]. split; vm_compute; reflexivity. }
  rewrite E2 in E3.
  destruct (cl_go rd cdh cdr hostb w3 0 (ExSends brest)) as (w4 & S4 & E4 & P4 & O4 & V4); [rewrite E3; reflexivity|exact Logic.I|]. rewrite E3 in E4. change (o_ev w4 0 = xafter) in E4.
  destruct (first_star rd cdh cdr hostb w4) as (h & M & H & E); [exact (star_app _ _ _ _ (star_app _ _ _ _ (star_app _ _ _ _ S1 (star_one _ _ _ S2)) (star_one _ _ _ S3)) (star_one _ _ _ S4))|].
  exists h, M. split; [exact H|]. cbv zeta. rewrite E.
  assert (An : All_near w4).
  { assert (Px : o_px w4 = o_px w1) by congruence. split; [|split; [rewrite O4, O3, O2, (ap_or _ _ _ A1 0); exact near0|rewrite Px, (ap_cs _ _ _ A1); split; [cbn; lia|intros u []]]]. intros k. unfold side_o. rewrite Px. destruct (Nat.eq_dec k 0) as [->|N]; [rewrite E4; split; [reflexivity|]; change (Near (side_o w1 0)); rewrite D1; exact Nr|].
    rewrite (ap_cl _ _ _ A1 k N). split; [|exact near0]. rewrite (V4 k N), (V3 k N), (V2 k N), (ap_ev _ _ _ A1 k N). reflexivity. }
  assert (D4 : side_o w4 0 = b) by (rewrite <- D1; unfold side_o; rewrite P4, P3, P2; reflexivity). rewrite E4, D4.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact (proj1 emsg_ok)|]. split; [exact Wb|]. split; [exact Rb|]. split; [rewrite Gb; vm_compute; reflexivity|]. split; [exact Li|]. split; [exists o, c; auto|]. split; [|split; [reflexivity|exact An]].
  intros p L. do 25 (destruct p as [|p]; [reflexivity|]). lia.
Qed.
Theorem hundred_beside (ro : rrole) (lv : level) : exists h M, phist_o (fun _ => by_rfc (cw ro lv)) cdh cdr hostb h M /\ let w := h M in
  o_ev w 0 = xafter /\ rsp_status r100 = 100 /\ sent (o_ev w 0) = bexpect ++ brest /\ ReqOctets strict (sent (o_ev w 0)) emsg false /\
  (* nginx wrote it, and is in the body still: it has read the head and no more *)
  s_wire (side_o w 0) = s100 /\ s_resp (side_o w 0) = [OutEv 0 false s100 Whole] /\ s_got (side_o w 0) = octz bexpect /\ s_lives (side_o w 0) = [] /\
  (exists o c, s_cur (side_o w 0) = Some o /\ o_left o = true /\ c_ph (o_c o) = PChunk c) /\
  (* the client used it for its message 0, which waits still for its last answer *)
  (forall p, p < 25 -> used_for (o_ev w 0) p = Fact 0) /\ waits (o_ev w 0) = [Some emsg].
Proof.
  destruct (hundred_beside_near ro lv) as (h & M & H & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & _). exists h, M. cbv zeta. auto 14.
Qed.

(** ** A request that no strict sender writes, through to the origin *)
Definition cloose : bytes := zoct LR.creq.
Local Abbreviation Kw := (fun x => x = wkept).
Theorem loose_through_near rd : Lets rd -> exists h M, phist_o rd cdw cdw hostb h M /\ let w := h M in
  o_ev w 0 = [ExSends cloose] /\ (forall q c, ~ ReqOctets strict cloose q c) /\
  (* nginx took it for one request, and its client has said nothing of it *)
  Took cdw w 0 0 0 (len cloose) /\ what_meant (o_ev w 0) 0 (len cloose) = Unknown /\
  (* the attempt, and the origin has read it whole *)
  (exists a, Attempt (shown w) 0 0 a 0 /\ X.a_no a = 0 /\ X.a_text a = zoct LR.ureq) /\ Sendable hostb (o_px w) /\
  exists lo, s_lives (o_or w 0) = [lo] /\ whole (l_end lo) /\ got (c_ph (l_end lo)) = LR.ureq /\ c_ls (l_end lo) = LR.lls (SW.codes "backend") /\ All_near w.
Proof.
  intros Le. destruct LR.client_read as (k0 & s1 & R & Wh & _ & _ & _ & Sd & Ut & Bc). destruct LR.origin_read as (k0' & s1' & R' & Wh' & _ & Ls' & Gt' & _ & _).
  set (b := start_in [] LR.creq fresh0) in *. set (o := Obj s1 true false false [] false true b (Some k0) LR.creq) in *. set (l := Life b k0 s1 LR.creq LR.creq) in *. set (n1 := N (Some o) None [] false LR.creq [] false kback [l] [] []) in *.
  match type of R' with sides _ _ ?n => set (n2 := n) in * end. set (up := zoct LR.ureq).
  assert (C1 : covers_down n1 (sent [ExSends cloose])) by (apply cover_flat; vm_compute; reflexivity). assert (Cu : covers_down n2 up) by (apply cover_flat; vm_compute; reflexivity).
  assert (Wn : CX.ReadWhole n1) by (exists o; split; [reflexivity|exact Wh]).
  destruct (beside rd cdw cdw hostb [ExSends cloose] ow0 0 n1 Le (first_base rd _ _ _) (conj eq_refl eq_refl) ltac:(repeat constructor) (sides_c _ _ _ R) C1) as (w1 & S1 & E1 & Q1 & A1).
  assert (So : Solo w1 [ExSends cloose] (X.P n1 [] None []) s0).
  { split; [exact E1|unfold as_one; rewrite Q1, (ap_cs _ _ _ A1); reflexivity|exact (ap_or _ _ _ A1 0)|]. intros k N. rewrite (ap_ev _ _ _ A1 k N), (ap_cl _ _ _ A1 k N). split; reflexivity. }
  assert (Old : forall p p', X.pstep cdw zsb p p' -> X.p_n p = n1 -> Y.pbody cdw zsb p p') by (intros p p' S E; refine (CX.whole_old Kw Lo_ p p' S _); rewrite E; exact Wn).
  destruct (px_go rd cdw cdw hostb w1 _ _ _ (X.P n1 [] (Some (X.Tx 0 up 0 X.TWait)) []) So) as (w2 & S2 & So2); [apply Old; [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact Ut]|reflexivity]|exact C1|exact Logic.I|].
  destruct (px_go rd cdw cdw hostb w2 _ _ _ (X.P n1 [X.Uc [] 0 [] true [X.Att 0 0 up] []] (Some (X.Tx 0 up 0 (X.THead 0 false))) []) So2) as (w3 & S3 & So3); [apply Old; [eapply X.PConnect|reflexivity]|exact C1|exists []; reflexivity|].
  set (uc := X.Uc [] 0 up true [X.Att 0 0 up] []).
  destruct (px_go rd cdw cdw hostb w3 _ _ _ (X.P n1 [uc] (Some (X.Tx 0 up (len up) (X.THead 0 false))) []) So3) as (w4 & S4 & So4); [apply Old; [exact (X.PWrite cdw zsb n1 [X.Uc [] 0 [] true [X.Att 0 0 up] []] [] 0 up 0 (X.THead 0 false) 0 _ up eq_refl eq_refl eq_refl ltac:(discriminate) (starts_refl _))|reflexivity]|exact C1|exists []; reflexivity|].
  destruct (or_go rd cdw cdw hostb w4 _ _ _ uc n2 So4 eq_refl (sides_c _ _ _ R') Cu) as (w5 & S5 & [V1 V2 V3 V4]).
  destruct (first_star rd cdw cdw hostb w5) as (h & M & H & E); [exact (star_app _ _ _ _ (star_app _ _ _ _ (star_app _ _ _ _ (star_app _ _ _ _ S1 (star_one _ _ _ S2)) (star_one _ _ _ S3)) (star_one _ _ _ S4)) S5)|].
  pose proof (outer_base _ _ _ _ _ _ M H (le_n _)) as B. exists h, M. split; [exact H|]. cbv zeta. rewrite E in *. rewrite V1, V3.
  assert (D0 : side_o w5 0 = n1) by exact (f_equal X.p_n V2). assert (Cs : m_cs (o_px w5) = [uc]) by exact (f_equal X.p_cs V2).
  assert (An : All_near w5).
  { split; [|split; [rewrite V3; near|rewrite Cs; split; [cbn; lia|intros u [<-|[]]; split; [reflexivity|cbn; lia]]]]. intros k. destruct (Nat.eq_dec k 0) as [->|N]; [rewrite V1, D0; split; [reflexivity|near]|]. destruct (V4 k N) as (Y1 & Y2). unfold side_o. rewrite Y1, Y2. split; [reflexivity|exact near0]. }
  split; [reflexivity|]. split; [exact (proj1 LR.not_strict)|]. split; [|split; [vm_compute; reflexivity|split; [|split]]].
  - exists l. rewrite D0. split; [reflexivity|]. split; [exact Wh|]. unfold RQ.first_of, RQ.end_of, NgxFacts.shift. cbn [l l_end l_beg l_tb]. rewrite Sd. vm_compute. auto.
  - destruct (attempt_known cdw cdw hostb (shown w5) 0 uc 0 (X.Att 0 0 up) B (eq_trans (f_equal (fun x => nth_error x 0) Cs) eq_refl) eq_refl) as (k & At). exists (X.Att 0 0 up). split; [|split; reflexivity].
    destruct (Nat.eq_dec k 0) as [->|N]; [exact At|]. destruct At as (u & Eu & Ea & W). destruct (body_asked _ _ _ _ _ _ _ (bo_px _ _ _ _ B) Eu Ea) as (k' & W' & (l' & o' & El & _)). assert (k' = k) as -> by congruence.
    exfalso. change (nth_error (s_lives (side_o w5 k)) 0 = Some l') in El. unfold side_o in El. rewrite (proj2 (V4 k N)) in El. discriminate El.
  - apply (sendable_sized cdw cdw hostb cdw_contracts (shown w5)); [apply NgxPassed.passed_b_ok; vm_compute; reflexivity|exact B|]. intros c u j a k l' _ _ _ El T. change (nth_error (s_lives (side_o w5 k)) (X.a_no a) = Some l') in El.
    destruct (Nat.eq_dec k 0) as [->|N]; [|unfold side_o in El; rewrite (proj2 (V4 k N)) in El; destruct (X.a_no a); discriminate El]. rewrite D0 in El. cbn [n1 s_lives] in El. destruct (X.a_no a) as [|[|x]]; try discriminate El. injection El as <-. change (X.body_chunked o = true) in T. congruence.
  - eexists. split; [reflexivity|]. cbn [l_end]. auto 6.
Qed.
Theorem loose_through rd : Lets rd -> exists h M, phist_o rd cdw cdw hostb h M /\ let w := h M in
  o_ev w 0 = [ExSends cloose] /\ (forall q c, ~ ReqOctets strict cloose q c) /\
  (* nginx took it for one request, and its client has said nothing of it *)
  Took cdw w 0 0 0 (len cloose) /\ what_meant (o_ev w 0) 0 (len cloose) = Unknown /\
  (* the attempt, and the origin has read it whole *)
  (exists a, Attempt (shown w) 0 0 a 0 /\ X.a_no a = 0 /\ X.a_text a = zoct LR.ureq) /\ Sendable hostb (o_px w) /\
  exists lo, s_lives (o_or w 0) = [lo] /\ whole (l_end lo) /\ got (c_ph (l_end lo)) = LR.ureq /\ c_ls (l_end lo) = LR.lls (SW.codes "backend").
Proof.
  intros Le. destruct (loose_through_near rd Le) as (h & M & H & A1 & A2 & A3 & A4 & A5 & A6 & lo & B1 & B2 & B3 & B4 & _). exists h, M. cbv zeta. do 7 (split; [assumption|]). exists lo. auto.
Qed.

(** ** The exchange of client 1, if it had meant something else *)
Definition other_words (k i : nat) (e : xdo) : xdo := match k, e with 1, ExMeans a u q => ExMeans a (u ++ u) None | _, _ => e end.
Lemma and_assoc4 (A B C D E : Prop) : (A /\ B /\ C /\ D /\ E) <-> ((A /\ B /\ C /\ D) /\ E). Proof. tauto. Qed.
Theorem meant_else_near (ro : rrole) (lv : level) : exists h M, phist_o (fun _ => anyhow) cdp cdr hostb h M /\ let w := h M in
  sent (o_ev w 1) = CX.cclient /\ made_by (shown w) 1 0 (Passed 0 1 1) /\ len (s_lives (o_or w 0)) = 2 /\ (exists l, s_lives (side_o w 1) = [l] /\ whole (l_end l) /\ what_meant (o_ev w 1) (RQ.first_of cdp l) (RQ.end_of cdp l) = Nothing) /\ All_near w.
Proof.
  destruct (C2.chunks_beside_near ro lv) as (h0 & _ & _ & _ & M & _ & H0 & _ & _ & _ & _ & _ & _ & (E1 & E2_ & _ & (l & Dl) & N2 & _ & Mb & _) & _ & _ & _ & _ & Nr0 & No0 & Ev0).
  destruct (strict_outer _ _ _ _ _ _ H0) as (H & _). pose proof (words_apart cdp cdr hostb _ _ M other_words ltac:(intros [|[|k]] i e; [apply SdId|destruct e; try apply SdId; apply SdMeans|apply SdId]) H) as Hw.
  eexists _, M. split; [exact Hw|]. cbv zeta. apply (proj2 (and_assoc4 _ _ _ _ _)). split.
  2: { split; [|split; [exact No0|cbn [o_px lift]; rewrite E2_; split; [cbn; lia|intros u [<-|[]]; split; [reflexivity|cbn; lia]]]]. intros k. split; [|exact (Nr0 k)]. cbn [o_ev lift].
       refine (eq_trans (proj1 (proj2 (proj2 (reword_same (other_words k) _ _)))) _); [destruct k as [|[|k]]; intros i e; [apply SdId|destruct e; try apply SdId; apply SdMeans|apply SdId]|]. destruct (Ev0 k) as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; reflexivity. }
  cbn [o_ev o_px o_or lift]. rewrite E1. split; [vm_compute; reflexivity|]. split; [exact Mb|]. split; [exact N2|]. exists l. split; [exact (C2.de_lives _ _ Dl)|].
  assert (Wl : whole (l_end l)) by (do 3 eexists; exact (C2.de_end _ _ Dl)). split; [exact Wl|].
  pose proof (strict_means _ _ _ _ _ M M 1 0 l cdp_contracts H0 (le_n _) ltac:(rewrite (C2.de_lives _ _ Dl); reflexivity)) as Sm. rewrite E1 in Sm. apply meant_fact in Sm as (u & q & C & Z). unfold Claim in C. cbn in C. injection C as Ca Cu _.
  rewrite <- Ca in *. rewrite <- Z, <- Cu. vm_compute. reflexivity.
Qed.
Theorem meant_else (ro : rrole) (lv : level) : exists h M, phist_o (fun _ => anyhow) cdp cdr hostb h M /\ let w := h M in
  sent (o_ev w 1) = CX.cclient /\ made_by (shown w) 1 0 (Passed 0 1 1) /\ len (s_lives (o_or w 0)) = 2 /\ (exists l, s_lives (side_o w 1) = [l] /\ whole (l_end l) /\ what_meant (o_ev w 1) (RQ.first_of cdp l) (RQ.end_of cdp l) = Nothing).
Proof.
  destruct (meant_else_near ro lv) as (h & M & H & A1 & A2 & A3 & A4 & _). exists h, M. cbv zeta. auto.
Qed.
