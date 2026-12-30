(** * DELTA37, DELTA77: messages that stop before their end, and connections that close

    A response can be given up by the proxy; a message can be there in full at
    its writer and never be sent; a connection can be closed while the other
    side still reads.  For each joint execution of [BodyPair.BodyDomain]:

    - [shut_quiet], [shut_for_ever]: from the moment at which a side has closed
      its connection, nothing more is made, written or begun on that line;
    - [broken_stays]: so a message of which some octets were not written then is
      broken for ever;
    - [whole_was_written]: what a reader took for a whole message was whole at
      its writer and had been written to its last octet.  With it,
      [broken_never_whole]: nobody ever takes a broken message for a whole one;
    - [part_never_whole]: a response that the proxy gave up reading is never
      read whole later;
    - [given_up_from]: a response to the client that was given up was made of a
      response of the origin that the proxy did not read to its end, on a
      connection that it has closed.  What the proxy answers by itself is
      always generated whole ([own_whole]).

    The closing of the client's own side, and why a side closes, are not here:
    the models leave them open.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require RoleRun RespHead PassOn.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ReadEnd ChunkPass BodyPair BodyAgree BodySide BodyFacts BodyCause.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2)).
Local Abbreviation Step := (jo_step (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl).
Local Abbreviation Dom := (BodyDomain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).
Local Abbreviation inv j Do := (pair_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
Local Abbreviation good_of := (good_of cd1 cd2 hostv Cl B).

(** ** Closed is closed *)
Lemma same_side cd n n' : (n' = n \/ goes cd n n') -> D.s_shut n = true -> n' = n.
Proof. intros [E|M] H; [exact E|]. rewrite (goes_open _ _ _ M) in H. discriminate H. Qed.
(** What the writer of a line has done, and nothing else. *)
Definition by_writer (l : line) (f : cfact) : Prop := (exists n, f = Generated l n) \/ (exists n, f = Written l n) \/ exists i a z g fin, f = Put l i a z g fin.
Theorem shut_quiet (j j' : Jt) l f : Dom j -> Step j j' -> modelled l -> by_writer l f -> jsays j (Shuts l) -> (jsays j' f <-> jsays j f) /\ jsays j' (Shuts l).
Proof.
  intros Do St Ml Bw Sh. split; [|exact (says_grows _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ (Shuts l) Do St eq_refl Sh)]. unfold jsays, BodyFacts.jsays in *.
  destruct Ml as [->|[->|(k & ->)]].
  - assert (E : X.p_n (jo_px j') = X.p_n (jo_px j)) by (exact (same_side cd1 _ _ (px_goes _ _ _ _ _ _ St) Sh)). destruct Bw as [(n & ->)|[(n & ->)|(i & a & z & g & fin & ->)]]; cbn [says gen wrote put]; rewrite E; reflexivity.
  - assert (E : jo_or j' = jo_or j) by (exact (same_side cd2 _ _ (or_goes _ _ _ _ _ _ St) Sh)). destruct Bw as [(n & ->)|[(n & ->)|(i & a & z & g & fin & ->)]]; cbn [says gen wrote put]; rewrite E; reflexivity.
  - assert (Sh1 : on_conn (jo_px j) k false (fun u => negb (X.u_open u)) = true) by (destruct k; exact Sh). unfold on_conn in Sh1. destruct (nth_error (X.p_cs (jo_px j)) k) as [u|] eqn:Eu; [|discriminate Sh1]. apply negb_true_iff in Sh1. destruct (closed_stays _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ Do St Eu Sh1) as (u' & Eu' & [_ _ _ Sw _ Sa]).
    destruct Bw as [(n & ->)|[(n & ->)|(i & a & z & g & fin & ->)]]; destruct k; cbn [says gen wrote put]; unfold on_conn, att_at; rewrite Eu, Eu', ?Sw, ?Sa; reflexivity.
Qed.
Theorem shut_for_ever h M l f k k' : History h M -> Dom (h M) -> modelled l -> by_writer l f -> k <= k' -> k' <= M -> jsays (h k) (Shuts l) -> (jsays (h k') f <-> jsays (h k) f) /\ jsays (h k') (Shuts l).
Proof.
  intros H Do Ml Bw L. induction L as [|k' L IH]; intros K Sh; [split; [reflexivity|exact Sh]|]. destruct (IH ltac:(lia) Sh) as (A & Sh'). destruct (shut_quiet (h k') (h (S k')) l f) as (A' & Sh2); auto; [apply (hist_dom _ _ _ _ _ h M H Do); lia|apply (hist_step _ _ _ _ _ h M H); lia|]. split; [rewrite A'; exact A|exact Sh2].
Qed.

(** ** Broken *)
(** Closed, and not written to the last octet. *)
Definition Broken (j : Jt) (l : line) (i a z : nat) (g : grade) (fin : bool) : Prop := jsays j (Put l i a z g fin) /\ jsays j (Shuts l) /\ ~ jsays j (Written l z).
Theorem broken_stays h M l i a z g fin k k' : History h M -> Dom (h M) -> modelled l -> k <= k' -> k' <= M -> Broken (h k) l i a z g fin -> Broken (h k') l i a z g fin.
Proof.
  intros H Do Ml L K (P & Sh & W). destruct (shut_for_ever h M l (Put l i a z g fin) k k' H Do Ml ltac:(right; right; eauto 9) L K Sh) as (A & Sh'). destruct (shut_for_ever h M l (Written l z) k k' H Do Ml ltac:(right; left; eauto) L K Sh) as (A' & _). split; [apply A; exact P|]. split; [exact Sh'|]. rewrite A'. exact W.
Qed.
Theorem whole_was_written j w i a z fin : Dom j -> let l := Line (Up 0) w in jsays j (Got l i a z Complete fin) -> jsays j (Put l i a z Complete fin) /\ jsays j (Arrived l z) /\ jsays j (Written l z).
Proof.
  intros Do l G. pose proof (whole_decided _ _ _ _ _ _ _ _ _ G) as D0. destruct (decided_right _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ _ Do D0) as (fin' & P).
  unfold jsays, BodyFacts.jsays, l in *. destruct w; cbn [says] in *.
  - assert (fin' = true) as -> by (cbn [put] in P; unfold on_conn, att_at in P; destruct (nth_error (X.p_cs (jo_px j)) 0) as [u|]; [|discriminate P]; destruct (nth_error (X.u_att u) i); [|discriminate P]; injection P as _ _ <-; reflexivity).
    cbn [got] in G. unfold req_at in G. destruct (nth_error (D.s_lives (jo_or j)) i) as [l0|] eqn:El; [|destruct (i =? _); [destruct (half (jo_or j)) as [[? ?]|]; discriminate G|discriminate G]]. rewrite (lives_kept _ _ _ _ _ j i l0 Do El) in G. injection G as _ <- <-. split; [exact P|].
    pose proof (lives_got _ _ _ _ _ Ct1 Ct2 Nh _ _ _ Do El) as Lg. split; [exact Lg|]. pose proof (sent_up _ _ _ _ _ Ct1 Ct2 Nh Ex j ToServer Do) as (U1 & U2 & _). cbn [arrived] in *. lia.
  - destruct (got_is_put_resp _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ _ _ Do G) as (z' & P' & _ & _ & U & E). specialize (E eq_refl). subst z'. split; [exact P'|]. pose proof (sent_up _ _ _ _ _ Ct1 Ct2 Nh Ex j ToClient Do) as (U1 & U2 & _). cbn [got used arrived] in *. unfold on_conn in *. destruct (X.p_cs (jo_px j)) as [|u cs] eqn:Ec; cbn [nth_error] in *; [discriminate G|]. destruct (body_stages _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec) as (S1 & _). cbn in S1. split; lia.
Qed.
(** No reader takes a broken message for a whole one, then or later. *)
Theorem broken_never_whole h M w i a z g fin k : History h M -> Dom (h M) -> let l := Line (Up 0) w in modelled l -> k <= M -> Broken (h k) l i a z g fin -> forall k' a' z' fin', k' <= M -> ~ jsays (h k') (Got l i a' z' Complete fin').
Proof.
  intros H Do l Ml K Br k' a' z' fin' K' G. pose proof (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex h M (Got l i a' z' Complete fin') k' M H Do eq_refl K' (le_n M) G) as Gm. destruct (broken_stays h M _ _ _ _ _ _ k M H Do Ml K (le_n M) Br) as (P & _ & W). destruct (whole_was_written _ _ _ _ _ _ Do Gm) as (P' & _ & W').
  apply W. subst l. unfold jsays, BodyFacts.jsays in *. cbn [says] in *. rewrite P in P'. injection P' as _ -> _ _. exact W'.
Qed.
Theorem part_never_whole h M l i a z fin k : History h M -> Dom (h M) -> k <= M -> jsays (h k) (Got l i a z GivenUp fin) -> forall k' a' z' fin', k' <= M -> ~ jsays (h k') (Got l i a' z' Complete fin').
Proof.
  intros H Do K G k' a' z' fin' K' G'. pose proof (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex h M (Got l i a z GivenUp fin) k M H Do eq_refl K (le_n M) G) as A. pose proof (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex h M (Got l i a' z' Complete fin') k' M H Do eq_refl K' (le_n M) G') as A'. unfold jsays, BodyFacts.jsays in *. cbn [says] in *. congruence.
Qed.

(** ** Where a response to the client was given up *)
(** One step: a response that is cut now is one whose connection the proxy
    closes with it. *)
Lemma cut_step cd host p p' i k m e' : W.Good host p -> Y.pbody cd host p p' -> In (i, Some (k, m)) (X.p_src p') -> XL.FE (X.p_n p') i e' -> D.e_upto e' = D.Cut ->
  (In (i, Some (k, m)) (X.p_src p) /\ exists e, XL.FE (X.p_n p) i e /\ D.e_upto e = D.Cut) \/ exists u, nth_error (X.p_cs p') k = Some u /\ X.u_open u = false.
Proof.
  intros R St I F Cu. pose proof (W.go_src _ _ R) as Sr.
  assert (T : forall x, X.p_tx p = Some x -> XL.Turns (X.p_n p)) by (intros x Et; destruct (W.go_turns _ _ R) as [T|(_ & N & _)]; [exact T|congruence]).
  assert (Lt : forall k0 m0, In (i, Some (k0, m0)) (X.p_src p) -> i < len (D.s_resp (X.p_n p))) by (intros k0 m0 I0; destruct (XL.so_of _ _ _ Sr _ _ _ I0) as (e & _ & (F0 & _) & _); apply nth_error_Some; congruence).
  assert (New : forall y o, D.s_resp (X.p_n p') = D.s_resp (X.p_n p) ++ [y] -> D.e_upto y <> D.Cut -> X.p_src p' = X.p_src p ++ [(len (D.s_resp (X.p_n p)), o)] -> In (i, Some (k, m)) (X.p_src p) /\ exists e, XL.FE (X.p_n p) i e /\ D.e_upto e = D.Cut).
  { intros y o Er Uy Es. apply (XL.fe_app _ _ _ Er) in F as [F|(_ & -> & _)]; [|congruence]. split; [|eauto]. rewrite Es in I. apply in_app_or in I as [I|[[= <- _]|[]]]; [exact I|]. exfalso. destruct F as (F & _). assert (len (D.s_resp (X.p_n p)) < len (D.s_resp (X.p_n p))) by (apply nth_error_Some; congruence). lia. }
  destruct St as [W _|n' C ->]; [|left; cbn [X.p_n X.p_src] in *; split; [exact I|]; exists e'; split; [|exact Cu]; destruct (NB.chunk_still _ _ _ C) as (_ & _ & E & _); unfold XL.FE in *; rewrite <- E; exact F].
  destruct W as [p p' S _|n n' cs sr L N|n cs sr a b C Sh _ _ _|n n' cs sr S|n n' cs sr no x p k0 ca u h d m0 o l c fr mk N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 f A|n n' cs sr N O|n n' cs sr no x p k0 ca u N E O|n n' cs sr no x p N O].
  2:{ left. destruct (W.last_fe _ _ _ L) as (y & Er & _). exact (New _ _ Er ltac:(discriminate) eq_refl). }
  2:{ left. split; [exact I|eauto]. }
  2:{ left. split; [exact I|]. exists e'. split; [destruct S; exact F|exact Cu]. }
  2:{ left. eapply New; [destruct A; subst a; reflexivity|cbn [D.e_upto]; destruct (X.over f); discriminate|reflexivity]. }
  2:{ left. destruct O as (m1 & r & A & _). eapply New; [destruct A; subst a; reflexivity|discriminate|reflexivity]. }
  2:{ left. destruct O as (m1 & r & A & _). eapply New; [destruct A; subst a; reflexivity|discriminate|reflexivity]. }
  2:{ left. destruct O as (m1 & r & A & _). eapply New; [destruct A; subst a; reflexivity|discriminate|reflexivity]. }
  destruct S; cbn [X.p_n X.p_cs X.p_tx X.p_src] in *; try (left; split; [exact I|eauto]; fail).
  - left. split; [exact I|]. exists e'. split; [apply (XL.side_fe _ _ _ H); exact F|exact Cu].
  - left. destruct (XL.own_at _ _ H) as (y & Er). exact (New _ _ Er ltac:(discriminate) eq_refl).
  - left. destruct (DMJoint.PassOn.head_given _ _ _ _ H10) as (y & Er & _). eapply New; [exact Er|cbn [D.e_upto]; destruct (X.over f); discriminate|reflexivity].
  - specialize (T _ eq_refl). left. split; [exact I|]. destruct (DMJoint.PassOn.flowing _ _ _ _ u _ _ _ R eq_refl eq_refl H) as (i0 & e0 & l & r1 & Ql & I0 & Fe0 & U0). cbn [X.p_src X.p_n] in *.
    assert (Pc : n' = n \/ exists z u1, X.piece z u1 n n' /\ u1 <> D.Cut) by (destruct (X.over f'); [right; do 2 eexists; split; [exact H1|discriminate]|]; destruct H1 as [(_ & ->)|(_ & Pc)]; [left; auto|right; do 2 eexists; split; [exact Pc|discriminate]]).
    destruct Pc as [->|(z & u1 & Pc & Nu)]; [eauto|]. destruct (XL.piece_fe _ _ _ _ _ _ Pc T Fe0 U0) as (e1 & V1 & _ & _ & V4). apply V4 in F as [(_ & F)|(-> & ->)]; [eauto|congruence].
  - specialize (T _ eq_refl). left. split; [exact I|]. destruct (DMJoint.PassOn.flowing _ _ _ _ u _ _ _ R eq_refl eq_refl H) as (i0 & e0 & l & r1 & Ql & I0 & Fe0 & U0). cbn [X.p_src X.p_n] in *. destruct (XL.piece_fe _ _ _ _ _ _ H1 T Fe0 U0) as (e1 & V1 & _ & _ & V4). apply V4 in F as [(_ & F)|(-> & ->)]; [eauto|congruence].
  - specialize (T _ eq_refl). destruct (DMJoint.PassOn.flowing _ _ _ _ u _ _ _ R eq_refl eq_refl H) as (i0 & e0 & l & r1 & Ql & I0 & Fe0 & U0). cbn [X.p_src X.p_n] in *. destruct (XL.piece_fe _ _ _ _ _ _ H0 T Fe0 U0) as (e1 & V1 & _ & _ & V4). apply V4 in F as [(_ & F)|(-> & ->)]; [left; eauto|]. right.
    assert (k0 = k) as -> by (pose proof (XL.fst_unique _ _ _ _ (XL.so_nd _ _ _ Sr) I I0) as Q; congruence). eexists. split; [exact (XF.setn_at _ _ _ _ H)|reflexivity].
  - left. destruct (XL.own_at _ _ H0) as (y & Er). exact (New _ _ Er ltac:(discriminate) eq_refl).
  - left. destruct (XL.own_at _ _ H) as (y & Er). exact (New _ _ Er ltac:(discriminate) eq_refl).
Qed.
Lemma cut_closed p : Y.pbody_run cd1 (zs hostv) p -> forall i k m e, In (i, Some (k, m)) (X.p_src p) -> XL.FE (X.p_n p) i e -> D.e_upto e = D.Cut -> exists u, nth_error (X.p_cs p) k = Some u /\ X.u_open u = false.
Proof.
  induction 1 as [|p p' R IH S]; [intros i k m e []|]. intros i k m e' I F Cu. destruct (cut_step _ _ _ _ _ _ _ _ (Y.pbody_good _ _ _ R) S I F Cu) as [(I0 & e & F0 & C0)|H]; [|exact H].
  destruct (IH _ _ _ _ I0 F0 C0) as (u & Eu & Op). destruct (proj1 (body_conns cd1 hostv _ _ S) _ _ Eu) as (u' & Eu' & Uo). exists u'. split; [exact Eu'|exact (XF.uo_open _ _ Uo Op)].
Qed.
Theorem given_up_from j i m b y : Dom j -> jsays j (Source i 0 m) -> jsays j (Put to_client i b y GivenUp true) -> exists a z, jsays j (Got answering m a z GivenUp true) /\ jsays j (Shuts asking).
Proof.
  intros Do I P. pose proof (body_px _ _ _ _ _ _ (proj1 Do)) as R1. unfold jsays, BodyFacts.jsays in *. cbn [says put] in *. unfold resp_at in P. destruct (nth_error (D.s_resp (X.p_n (jo_px j))) i) as [e|] eqn:Ee; [|discriminate P]. injection P as _ _ Ug Fe. assert (Cu : D.e_upto e = D.Cut) by (destruct (D.e_upto e); [discriminate Ug|discriminate Ug|reflexivity]).
  destruct (cut_closed _ R1 _ _ _ _ I (conj Ee Fe) Cu) as (u & Eu & Op). destruct (XL.src_whole _ _ _ _ _ _ (W.go_src _ _ (good_of j Do)) I) as (e2 & u2 & r & E2 & _ & Eu2 & Er & Fr & En). assert (e2 = e) as -> by congruence. assert (u2 = u) as -> by congruence.
  assert (N : X.r_end r = None) by (destruct (X.r_end r) as [b0|]; [|reflexivity]; assert (W : D.e_upto e = D.Whole) by (apply En; discriminate); congruence).
  exists (X.r_beg r), (X.u_used u). split; [|cbn [shuts]; unfold on_conn; rewrite Eu, Op; reflexivity]. cbn [got]. unfold on_conn. rewrite Eu. unfold rd_at. rewrite Er. cbn [option_map]. rewrite N, Op, Fr. reflexivity.
Qed.
Theorem own_whole j i : Dom j -> jsays j (SelfMade i) -> exists a z, jsays j (Put to_client i a z Complete true) /\ forall k m, ~ jsays j (Source i k m).
Proof.
  intros Do I. destruct (body_own_made _ _ _ _ _ j i Do I) as (e & r & Ee & Fe & W & _ & _ & _ & No). do 2 eexists. split; [|exact No]. unfold jsays, BodyFacts.jsays. cbn [says put]. unfold resp_at. rewrite Ee. cbn [option_map]. rewrite W, Fe. reflexivity.
Qed.
End PAIR.
