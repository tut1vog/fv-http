(** * DELTA33, DELTA36, DELTA75: which message is for which, from end to end

    [BodyFacts] tells what each of the two nginx has on its books.  Here the
    entries are put together, for each joint execution of [BodyPair.BodyDomain].

    - [gave_cause]: whenever the origin has given response [m], it was at
      request [m] of the connection; it held where that request ends, and
      rightly; the request was made of a request [n] of the client that the
      proxy had read whole.  This includes a response that was given while the
      body of the request was still arriving, or was never read.
      If the origin refused the request, it held no end of it: then the request
      was [Quit] ([Taken] has the two cases);
    - [passed_cause]: whenever a response to the client was made of a response
      of the origin, the whole chain is there: the client's request, the
      proxy's, what the origin took it for, the origin's response, what the
      proxy took that for, and the response to the client, which is for the
      request that the chain began with;
    - [answer_there], [gave_got], [passed_got]: the request that a response is
      said to be for is there: its server has it, and it is more than a number;
    - [cause_moments]: and the links came about in this order;
    - [body_read], [body_consumed]: an octet of a body that the client is given
      had been read before, as an octet of the origin's response;
    - [start_one], [spans_apart]: a message is known by its line and number: it
      has one first octet, at all times, and shares no octet with another;
    - [request_fate]: a request that was read whole is, at each moment, in one
      of three states, and the two last ones are for ever.
    No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require RoleRun RespHead PassOn.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ReadEnd ChunkPass BodyPair BodyAgree BodySide BodyFacts.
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

(** ** The body *)
(** What one step does to a response to the client: nothing, or it is whole
    now, or the proxy is in the middle of the response that it reads for it. *)
Lemma text_step cd host p p' i k m e' : W.Good host p -> Y.pbody cd host p p' -> In (i, Some (k, m)) (X.p_src p') -> XL.FE (X.p_n p') i e' ->
  (In (i, Some (k, m)) (X.p_src p) /\ exists e, XL.FE (X.p_n p) i e /\ D.e_text e = D.e_text e') \/ D.e_upto e' = D.Whole \/
  exists x f c cl u, X.p_tx p' = Some x /\ X.t_ph x = X.TBody k f c cl /\ nth_error (X.p_cs p') k = Some u /\ S m = len (X.u_rd u).
Proof.
  intros R St I F. pose proof (W.go_src _ _ R) as Sr.
  assert (T : forall x, X.p_tx p = Some x -> XL.Turns (X.p_n p)) by (intros x Et; destruct (W.go_turns _ _ R) as [T|(_ & N & _)]; [exact T|congruence]).
  assert (Lt : forall k0 m0, In (i, Some (k0, m0)) (X.p_src p) -> i < len (D.s_resp (X.p_n p))) by (intros k0 m0 I0; destruct (XL.so_of _ _ _ Sr _ _ _ I0) as (e & _ & (F0 & _) & _); apply nth_error_Some; congruence).
  assert (Own : forall y, D.s_resp (X.p_n p') = D.s_resp (X.p_n p) ++ [y] -> In (i, Some (k, m)) (X.p_src p) -> In (i, Some (k, m)) (X.p_src p) /\ exists e, XL.FE (X.p_n p) i e /\ D.e_text e = D.e_text e').
  { intros y Er I0. split; [exact I0|]. apply (XL.fe_app _ _ _ Er) in F as [F|(-> & _)]; [eauto|]. pose proof (Lt _ _ I0). lia. }
  assert (Hd : forall k0 u u' y f c cl, nth_error (X.p_cs p) k0 = Some u -> X.p_cs p' = X.setn k0 u' (X.p_cs p) -> len (X.u_rd u') = S (len (X.u_rd u)) -> X.p_src p' = X.p_src p ++ [(len (D.s_resp (X.p_n p)), Some (k0, len (X.u_rd u)))] ->
    D.s_resp (X.p_n p') = D.s_resp (X.p_n p) ++ [y] -> D.e_upto y = (if X.over f then D.Whole else D.Open) -> (X.over f = false -> exists x, X.p_tx p' = Some x /\ X.t_ph x = X.TBody k0 f c cl) ->
    (In (i, Some (k, m)) (X.p_src p) /\ exists e, XL.FE (X.p_n p) i e /\ D.e_text e = D.e_text e') \/ D.e_upto e' = D.Whole \/ exists x f c cl u, X.p_tx p' = Some x /\ X.t_ph x = X.TBody k f c cl /\ nth_error (X.p_cs p') k = Some u /\ S m = len (X.u_rd u)).
  { intros k0 u u' y f c cl Eu Ec Lr Es Er Uy Tx. rewrite Es in I. apply in_app_or in I as [I|[[= <- <- <-]|[]]]; [left; exact (Own _ Er I)|right]. apply (XL.fe_app _ _ _ Er) in F as [F|(_ & -> & _)].
    - exfalso. destruct F as (F & _). assert (len (D.s_resp (X.p_n p)) < len (D.s_resp (X.p_n p))) by (apply nth_error_Some; congruence). lia.
    - rewrite Uy. destruct (X.over f) eqn:Ov; [left; reflexivity|right]. destruct (Tx eq_refl) as (x & Et & Ph). exists x, f, c, cl, u'. split; [exact Et|]. split; [exact Ph|]. rewrite Ec. split; [exact (XF.setn_at _ _ _ _ Eu)|congruence]. }
  destruct St as [W _|n' C ->]; [|left; cbn [X.p_n X.p_src] in *; split; [exact I|]; exists e'; split; [|reflexivity]; destruct (NB.chunk_still _ _ _ C) as (_ & _ & E & _); unfold XL.FE in *; rewrite <- E; exact F].
  destruct W as [p p' S _|n n' cs sr L N|n cs sr a b C Sh _ _ _|n n' cs sr S|n n' cs sr no x p k0 ca u h d m0 o l c fr mk N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 f A|n n' cs sr N O|n n' cs sr no x p k0 ca u N E O|n n' cs sr no x p N O].
  2:{ left. cbn [X.p_n X.p_src] in *. destruct (W.last_fe _ _ _ L) as (y & Er & _). apply in_app_or in I as [I|[[=]|[]]]. exact (Own _ Er I). }
  2:{ left. split; [exact I|]. exists e'. split; [exact F|reflexivity]. }
  2:{ left. split; [exact I|]. exists e'. split; [|reflexivity]. destruct S. exact F. }
  2:{ eapply (Hd k0 u _ _ f c (X.de_close d) E1); [reflexivity|cbn [X.reads X.u_rd]; rewrite length_app; cbn; lia|reflexivity|destruct A; subst a; reflexivity|cbn [D.e_upto]; destruct (X.over f); reflexivity|]. intros Ov. cbn [X.p_tx]. rewrite Ov. eexists. split; reflexivity. }
  2:{ left. cbn [X.p_n X.p_src] in *. destruct O as (m1 & r & A & _). apply in_app_or in I as [I|[[=]|[]]]. destruct A. subst a. exact (Own _ eq_refl I). }
  2:{ left. cbn [X.p_n X.p_src] in *. destruct O as (m1 & r & A & _). apply in_app_or in I as [I|[[=]|[]]]. destruct A. subst a. exact (Own _ eq_refl I). }
  2:{ left. cbn [X.p_n X.p_src] in *. destruct O as (m1 & r & A & _). apply in_app_or in I as [I|[[=]|[]]]. destruct A. subst a. exact (Own _ eq_refl I). }
  destruct S; cbn [X.p_n X.p_cs X.p_tx X.p_src] in *; try (left; split; [exact I|exists e'; split; [exact F|reflexivity]]).
  - left. split; [exact I|]. exists e'. split; [apply (XL.side_fe _ _ _ H); exact F|reflexivity].
  - left. destruct (XL.own_at _ _ H) as (y & Er). apply in_app_or in I as [I|[[=]|[]]]. exact (Own _ Er I).
  - (* PHead *) destruct (DMJoint.PassOn.head_given _ _ _ _ H10) as (y & Er & _). eapply (Hd k0 u _ _ f c (X.de_close d) H); [reflexivity|cbn [X.reads X.u_rd]; rewrite length_app; cbn; lia|reflexivity|exact Er|cbn [D.e_upto]; destruct (X.over f); reflexivity|]. intros Ov. rewrite Ov. eexists. split; reflexivity.
  - (* PData *) specialize (T _ eq_refl). destruct (DMJoint.PassOn.flowing _ _ _ _ u _ _ _ R eq_refl eq_refl H) as (i0 & e0 & l & r1 & Ql & I0 & Fe0 & U0). cbn [X.p_src X.p_n] in *.
    assert (Pc : (n' = n /\ X.over f' = false) \/ exists z u1, X.piece z u1 n n' /\ u1 = if X.over f' then D.Whole else D.Open) by (destruct (X.over f'); [right; eauto|]; destruct H1 as [(_ & ->)|(_ & Pc)]; [left; auto|right; eauto]).
    destruct Pc as [(-> & Ov)|(z & u1 & Pc & Eu1)]; [left; eauto|]. destruct (XL.piece_fe _ _ _ _ _ _ Pc T Fe0 U0) as (e1 & V1 & _ & _ & V4). apply V4 in F as [(_ & F)|(-> & ->)]; [left; eauto|]. right. rewrite V1, Eu1. destruct (X.over f') eqn:Ov; [left; reflexivity|]. right.
    assert (Q : k0 = k /\ m = len l) by (pose proof (XL.fst_unique _ _ _ _ (XL.so_nd _ _ _ Sr) I I0) as Q; injection Q as -> ->; auto). destruct Q as (-> & ->). do 5 eexists. split; [reflexivity|]. split; [cbn [X.t_ph]; reflexivity|]. split; [exact (XF.setn_at _ _ _ _ H)|]. cbn [X.reads X.u_rd]. rewrite Ql, length_app. cbn. lia.
  - (* PEof *) specialize (T _ eq_refl). destruct (DMJoint.PassOn.flowing _ _ _ _ u _ _ _ R eq_refl eq_refl H) as (i0 & e0 & l & r1 & Ql & I0 & Fe0 & U0). cbn [X.p_src X.p_n] in *. destruct (XL.piece_fe _ _ _ _ _ _ H1 T Fe0 U0) as (e1 & V1 & _ & _ & V4). apply V4 in F as [(_ & F)|(-> & ->)]; [left; eauto|right; left; exact V1].
  - (* PCut *) specialize (T _ eq_refl). destruct (DMJoint.PassOn.flowing _ _ _ _ u _ _ _ R eq_refl eq_refl H) as (i0 & e0 & l & r1 & Ql & I0 & Fe0 & U0). cbn [X.p_src X.p_n] in *. destruct (XL.piece_fe _ _ _ _ _ _ H0 T Fe0 U0) as (e1 & _ & _ & V3 & V4). left. apply V4 in F as [(_ & F)|(-> & ->)]; [eauto|]. split; [exact I|]. exists e0. split; [exact Fe0|]. rewrite V3, app_nil_r. reflexivity.
  - left. destruct (XL.own_at _ _ H0) as (y & Er). apply in_app_or in I as [I|[[=]|[]]]. exact (Own _ Er I).
  - left. destruct (XL.own_at _ _ H) as (y & Er). apply in_app_or in I as [I|[[=]|[]]]. exact (Own _ Er I).
Qed.

(** ** The request that is answered is there *)
(** A number is not yet a request.  [There n i]: the server [n] has request
    [i]: it was read whole, a handler has it, or it is the one that the server
    refused, of which it had read a part. *)
Definition There (n : D.st) (i : nat) : Prop := i < len (D.s_lives n) \/ (i = len (D.s_lives n) /\ ((exists o, D.s_cur n = Some o /\ D.o_hand o = true /\ D.o_left o = true) \/ (NE.OriginRequestAbandoned n (len (D.s_lives n)) /\ exists o, D.s_cur n = Some o /\ D.o_left o = true))).
Lemma final_there n e : Numbered n -> (NR.Closing n -> NE.OriginRequestAbandoned n (len (D.s_lives n)) /\ exists o, D.s_cur n = Some o /\ D.o_left o = true) -> In e (D.s_resp n) -> D.e_final e = true -> There n (D.e_no e).
Proof.
  intros [T|(C & M)] Rf I Fe; [|assert (J : In (D.e_no e) (map D.e_no (XL.finals n))) by (apply in_map; apply filter_In; auto); rewrite M in J; apply in_seq in J; destruct (Nat.eq_dec (D.e_no e) (len (D.s_lives n))) as [E|N]; [right; split; [exact E|right; exact (Rf C)]|left; lia]].
  assert (L : D.e_no e < XL.given n).
  { assert (J : In (D.e_no e) (map D.e_no (XL.finals n))) by (apply in_map; apply filter_In; auto). rewrite (XL.tu_no _ T) in J. apply in_seq in J. lia. }
  unfold There, XL.given, D.now in *. destruct (D.s_cur n) as [o|] eqn:Eo; [|left; exact L]. destruct (XL.tu_hand _ T o Eo) as (Hs & Hh & _). destruct (D.o_left o) eqn:Lo.
  - destruct (D.o_sent o) eqn:So; [|left; exact L]. destruct (Nat.eq_dec (D.e_no e) (len (D.s_lives n))) as [E|N]; [right|left; lia]. split; [exact E|]. left. exists o. split; [reflexivity|]. split; [|exact Lo]. destruct (D.o_hand o); [reflexivity|discriminate (Hs eq_refl)].
  - left. destruct (XL.tu_held _ T o Eo) as (_ & Hl). destruct (Hl (Hh eq_refl) Lo) as (ls & l & E & _). rewrite E, length_app in *. cbn in *. destruct (D.o_sent o); lia.
Qed.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2)).
Local Abbreviation Step := (jo_step (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl).
Local Abbreviation Dom := (BodyDomain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).
Local Abbreviation inv j Do := (pair_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
Local Abbreviation lnk j Do := (body_linked cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
Local Abbreviation good_of := (good_of cd1 cd2 hostv Cl B).

(** ** A response of the origin *)
(** Request [m] on the connection: from [a] to [z], made of the client's
    request [n], which the proxy had read whole, from [a0] to [z0]. *)
Record Asked (j : Jt) (m n a z a0 z0 : nat) : Prop := mkAsked {
  as_put : jsays j (Put asking m a z Complete true); as_from : jsays j (Behalf 0 m n); as_client : jsays j (Got from_client n a0 z0 Complete true) }.
Lemma asked_of j m a : Dom j -> nth_error (asked (jo_px j)) m = Some a -> exists a0 z0, Asked j m (X.a_no a) (X.a_beg a) (X.a_beg a + len (X.a_text a)) a0 z0.
Proof.
  intros Do Ea. pose proof (body_px _ _ _ _ _ _ (proj1 Do)) as R1. destruct (asked_at _ _ _ Ea) as (u & cs & Ec & E0 & Eu). destruct (Y.pbody_request _ _ _ _ _ _ _ R1 E0 Eu) as ((l & o & El & _) & _).
  exists (first_of cd1 l), (life_end cd1 l). split; unfold jsays, BodyFacts.jsays; cbn [says].
  - exact (put_asked _ _ _ _ Ea).
  - unfold sent_for, on_conn. rewrite E0, Eu. reflexivity.
  - cbn [got]. unfold req_at. rewrite El. reflexivity.
Qed.
(** The origin holds where the request ends, and a part of it, or all, was
    taken; or the origin refused it, and it is given up ([Quit]). *)
Inductive Taken (j : Jt) (m a z : nat) : Prop :=
| TkRead : jsays j (Decided asking m a z) -> (exists z1 g, jsays j (Got asking m a z1 g true) /\ a < z1 /\ z1 <= z /\ (g = Complete -> z1 = z)) -> Taken j m a z
| TkQuit : jsays j (Quit asking m) -> Taken j m a z.
Lemma origin_there j e : Dom j -> In e (D.s_resp (jo_or j)) -> D.e_final e = true -> There (jo_or j) (D.e_no e).
Proof.
  intros Do. apply final_there; [exact (body_numbered _ _ (proj2 (body_roles _ _ _ _ _ j (proj1 Do))))|]. intros C. exact (refusing_quits _ (origin_refusing _ _ _ _ _ Ct1 Ct2 Nh Ex j Do C)).
Qed.
Lemma proxy_there j e : Dom j -> In e (D.s_resp (X.p_n (jo_px j))) -> D.e_final e = true -> There (X.p_n (jo_px j)) (D.e_no e).
Proof.
  intros Do. pose proof (body_px _ _ _ _ _ _ (proj1 Do)) as R. apply final_there; [exact (px_numbered _ _ _ R)|]. intros C. exact (refusing_quits _ (px_refusing _ _ _ R C)).
Qed.
(** A request that a handler of the origin has: where it ends is held, and its
    head at least was taken. *)
Lemma handed_read j o m a : Dom j -> D.s_cur (jo_or j) = Some o -> D.o_hand o = true -> D.o_left o = true -> m = len (D.s_lives (jo_or j)) -> nth_error (asked (jo_px j)) m = Some a -> let z := X.a_beg a + len (X.a_text a) in
  jsays j (Decided asking m (X.a_beg a) z) /\ exists z1 g, jsays j (Got asking m (X.a_beg a) z1 g true) /\ X.a_beg a < z1 /\ z1 <= z /\ (g = Complete -> z1 = z).
Proof.
  intros Do Eo Ho Lo Em Ea. assert (El : nth_error (D.s_lives (jo_or j)) m = None) by (apply nth_error_None; lia). destruct (body_part_handed cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j o Do Eo Lo Ho) as (a1 & q1 & b1 & e1 & Ea1 & _ & Hf & [Ib Ip _ _]). rewrite <- Em, Ea in Ea1. injection Ea1 as <-.
  destruct (body_decided_end _ _ _ _ _ Ct1 Ct2 Nh Ex j o b1 e1 Do Eo Lo Ho Hf) as (a2 & Ea2 & _ & P & Q0). rewrite <- Em, Ea in Ea2. injection Ea2 as <-. pose proof (origin_foresees _ _ _ _ _ Ct1 Ct2 Nh Ex j o Do Eo Ho) as Fo.
  split; [|exists e1, SoFar]; unfold jsays, BodyFacts.jsays; cbn [says decided got]; unfold req_end, req_at; rewrite El, Em, Nat.eqb_refl, ?Eo, Hf, ?Ho, ?Fo, ?Ib; cbn [andb]; [do 2 f_equal; lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|discriminate].
Qed.
Theorem gave_cause j m q : Dom j -> jsays j (Answer (Up 0) m q) -> q = m /\ exists n a z a0 z0 b y, Asked j m n a z a0 z0 /\ Taken j m a z /\ jsays j (Put answering m b y Complete true).
Proof.
  intros Do H. unfold jsays, BodyFacts.jsays in H. cbn [says gave_for] in H. destruct (nth_error (D.s_resp (jo_or j)) m) as [e|] eqn:Ee; [|discriminate H]. injection H as <-.
  destruct (lk_gave _ _ _ (lnk j Do) _ _ Ee) as (Q & Fe & Ue & a & q0 & r & Ea & _). split; [exact Q|]. destruct (asked_of j m a Do Ea) as (a0 & z0 & As).
  exists (X.a_no a), (X.a_beg a), (X.a_beg a + len (X.a_text a)), a0, z0, (upto (D.s_resp (jo_or j)) m), (upto (D.s_resp (jo_or j)) (S m)). split; [exact As|]. split; [|unfold jsays, BodyFacts.jsays; cbn [says put]; unfold resp_at; rewrite Ee; cbn [option_map]; rewrite Ue, Fe; reflexivity].
  pose proof (origin_there j e Do (nth_error_In _ _ Ee) Fe) as Th. rewrite Q in Th. destruct (nth_error (D.s_lives (jo_or j)) m) as [l|] eqn:El.
  - destruct (proj2 (body_request_agree _ _ _ _ _ Ct1 Ct2 Nh j Do) m l El) as (a1 & Ea1 & [Sb Se _ _]). rewrite Ea in Ea1. injection Ea1 as <-. pose proof (asked_text _ _ _ _ _ Ct1 Nh j m a Do Ea) as Lt. pose proof (lives_kept _ _ _ _ _ j m l Do El) as Lk.
    apply TkRead; [|exists (X.a_beg a + len (X.a_text a)), Complete]; unfold jsays, BodyFacts.jsays; cbn [says decided got]; unfold req_end, req_at; rewrite El, Lk, Sb, Se; [reflexivity|]. repeat split; lia.
  - (* the request is still with the handler, or was refused *) pose proof (proj1 (nth_error_None _ _) El) as Ln. destruct Th as [Th|(Em & [(o & Eo & Ho & Lo)|(Ab & Ha)])]; [lia| |].
    + destruct (handed_read j o m a Do Eo Ho Lo Em Ea) as (D1 & D2). exact (TkRead _ _ _ _ D1 D2).
    + apply TkQuit. unfold jsays, BodyFacts.jsays. cbn [says quit]. split; [exact Em|]. split; [exact Ha|]. rewrite Em. exact Ab.
Qed.

(** ** From the client to the client *)
Record Cause (j : Jt) (i m n : nat) : Prop := mkCause {
  cu_client : exists a z a0 z0, Asked j m n a z a0 z0 /\ Taken j m a z;
  cu_gave : jsays j (Answer (Up 0) m m);
  cu_took : jsays j (Paired (Up 0) m m);
  cu_resp : exists b y y1 g, jsays j (Put answering m b y Complete true) /\ jsays j (Got answering m b y1 g true) /\ b <= y1 /\ y1 <= y /\ (g = Complete -> y1 = y);
  cu_for : jsays j (Answer Down i n);
  cu_down : exists b y g, jsays j (Put to_client i b y g true) /\ (g = Complete <-> exists b1 y1, jsays j (Got answering m b1 y1 Complete true)) }.
Theorem passed_cause j i k m : Dom j -> jsays j (Source i k m) -> k = 0 /\ exists n, Cause j i m n.
Proof.
  intros Do H. unfold jsays, BodyFacts.jsays in H. cbn [says] in H. destruct (body_passed_on _ _ _ _ _ Ct1 Ct2 Nh Ex j i k m Do H) as (-> & l & a & q & g & r & x & e & r' & [(Ce & Fe) Cc (Ca & Cn & _) _ (Cg & Cq & _) (Cr & Cf & Cb & Cy) _ _ (Cw & _)]). split; [reflexivity|]. exists (D.e_no e).
  assert (Gm : jsays j (Answer (Up 0) m m)) by (unfold jsays, BodyFacts.jsays; cbn [says gave_for]; rewrite Cg; cbn; congruence).
  destruct (gave_cause j m m Do Gm) as (_ & n1 & a1 & z1 & a0 & z0 & b & y & As & Tk & Pt). assert (n1 = D.e_no e) as ->.
  { destruct As as [_ Bh _]. unfold jsays, BodyFacts.jsays in Bh. cbn [says] in Bh. unfold sent_for, on_conn in Bh. unfold asked in Ca. destruct (X.p_cs (jo_px j)) as [|u cs]; [destruct m; discriminate Ca|]. cbn in Bh. rewrite Ca in Bh. cbn in Bh. congruence. }
  assert (Eu : exists u, nth_error (X.p_cs (jo_px j)) 0 = Some u /\ nth_error (X.u_rd u) m = Some x) by (unfold answered in Cr; destruct (X.p_cs (jo_px j)) as [|u cs]; [destruct m; discriminate Cr|exists u; auto]). destruct Eu as (u & Eu & Ex1).
  assert (Gt : exists y1 g1, jsays j (Got answering m (X.r_beg x) y1 g1 (X.r_fin x)) /\ (g1 = Complete <-> X.r_end x <> None)).
  { unfold jsays, BodyFacts.jsays. cbn [says got]. unfold on_conn. rewrite Eu. unfold rd_at. rewrite Ex1. cbn [option_map]. do 2 eexists. split; [reflexivity|]. destruct (X.r_end x); [split; [discriminate|reflexivity]|]. destruct (X.u_open u); split; intros Q; try discriminate Q; destruct (Q eq_refl). }
  destruct Gt as (y1 & g1 & Gt & Gw). destruct (got_is_put_resp _ _ _ _ _ Ct1 Ct2 Nh Ex j m _ _ _ _ Do Gt) as (y2 & P2 & L1 & L2 & _ & L3). unfold jsays, BodyFacts.jsays in Pt. cbn [says] in Pt. rewrite Pt in P2. injection P2 as Eb Ey Ef. rewrite <- Ef in Gt.
  split; [exists a1, z1, a0, z0; auto|exact Gm| | | |].
  - unfold jsays, BodyFacts.jsays. cbn [says took_for]. unfold on_conn. rewrite Eu, Ex1. cbn. congruence.
  - exists b, y, y1, g1. split; [exact Pt|]. rewrite Eb, Ey. split; [exact Gt|auto].
  - unfold jsays, BodyFacts.jsays. cbn [says gave_for]. rewrite Ce. reflexivity.
  - exists (upto (D.s_resp (X.p_n (jo_px j))) i), (upto (D.s_resp (X.p_n (jo_px j))) (S i)), (grade_of (D.e_upto e)). split; [unfold jsays, BodyFacts.jsays; cbn [says put]; unfold resp_at; rewrite Ce; cbn [option_map]; rewrite Fe; reflexivity|].
    assert (Q : grade_of (D.e_upto e) = Complete <-> D.e_upto e = D.Whole) by (destruct (D.e_upto e); split; intros Q; try discriminate Q; reflexivity). rewrite Q, Cw, <- Gw. split; [intros ->; eauto|]. intros (b1 & y3 & G3). unfold jsays, BodyFacts.jsays in Gt, G3. cbn [says] in Gt, G3. rewrite Gt in G3. congruence.
Qed.
(** The other kind: the proxy made the response itself, for a request that it
    has. *)
Theorem own_cause j i : Dom j -> jsays j (SelfMade i) -> exists n b y, jsays j (Answer Down i n) /\ jsays j (Put to_client i b y Complete true) /\ forall k m, ~ jsays j (Source i k m).
Proof.
  intros Do H. unfold jsays, BodyFacts.jsays in H |- *. cbn [says] in H |- *. destruct (body_own_made _ _ _ _ _ j i Do H) as (e & r & Ee & Fe & Ue & _ & _ & _ & No).
  exists (D.e_no e), (upto (D.s_resp (X.p_n (jo_px j))) i), (upto (D.s_resp (X.p_n (jo_px j))) (S i)). cbn [gave_for put]. unfold resp_at. rewrite Ee. cbn [option_map]. rewrite Fe, Ue. split; [reflexivity|]. split; [reflexivity|exact No].
Qed.
(** Nothing is left out: a final response to the client has one of the two. *)
Theorem all_caused j i b y g : Dom j -> jsays j (Put to_client i b y g true) -> (exists k m, jsays j (Source i k m)) \/ jsays j (SelfMade i).
Proof.
  intros Do H. unfold jsays, BodyFacts.jsays in H |- *. cbn [says put] in H |- *. unfold resp_at in H. destruct (nth_error (D.s_resp (X.p_n (jo_px j))) i) as [e|] eqn:Ee; [|discriminate H]. injection H as _ _ _ Fe.
  destruct (Y.pbody_source _ _ _ _ _ (body_px _ _ _ _ _ _ (proj1 Do)) Ee Fe) as ([(k & m)|] & I & _); eauto.
Qed.

(** So each fact that names the request of a final response names one that its
    server has; where the response went over the origin's connection, the
    server has it as a message with a place ([gave_got], [passed_got]). *)
Theorem answer_there j i n b y g : Dom j -> (jsays j (Answer Down i n) -> jsays j (Put to_client i b y g true) -> There (X.p_n (jo_px j)) n) /\ (jsays j (Answer (Up 0) i n) -> jsays j (Put answering i b y g true) -> There (jo_or j) n).
Proof.
  intros Do.
  assert (G : forall s, (forall e, In e (D.s_resp s) -> D.e_final e = true -> There s (D.e_no e)) -> option_map D.e_no (nth_error (D.s_resp s) i) = Some n -> resp_at s i = Some (b, y, g, true) -> There s n).
  { intros s T A P. unfold resp_at in P. destruct (nth_error (D.s_resp s) i) as [e|] eqn:Ee; [|discriminate A]. injection A as <-. injection P as _ _ _ Fe. exact (T e (nth_error_In _ _ Ee) Fe). }
  split; intros A P; unfold jsays, BodyFacts.jsays in A, P; cbn [says gave_for put] in A, P; (apply G; [|exact A|exact P]); intros e; [exact (proxy_there j e Do)|exact (origin_there j e Do)].
Qed.
Theorem gave_got j m q : Dom j -> jsays j (Answer (Up 0) m q) -> (exists a z g, jsays j (Got asking q a z g true) /\ a < z) \/ jsays j (Quit asking q).
Proof. intros Do A. destruct (gave_cause j m q Do A) as (-> & n & a & z & a0 & z0 & b & y & _ & [_ (z1 & g & G & L & _)|Q] & _); [left; eauto|right; exact Q]. Qed.
Theorem passed_got j i k m n : Dom j -> jsays j (Source i k m) -> jsays j (Answer Down i n) -> exists a z, jsays j (Got from_client n a z Complete true).
Proof.
  intros Do S A. destruct (passed_cause j i k m Do S) as (_ & n1 & [(a & z & a0 & z0 & [_ _ C] & _) _ _ _ F _]). assert (n1 = n) as -> by (unfold jsays, BodyFacts.jsays in A, F; cbn [says] in A, F; congruence). eauto.
Qed.

(** ** The order in which it came about *)
Theorem cause_moments h M i m n : History h M -> Dom (h M) -> jsays (h M) (Source i 0 m) -> jsays (h M) (Behalf 0 m n) -> exists a0 z0 a z b y kc kq kg kt ks,
  kc <= kq /\ kq <= kg /\ kg <= kt /\ kt <= ks /\ ks <= M /\
  Since jsays h kc (Got from_client n a0 z0 Complete true) /\ Since jsays h kq (Put asking m a z Complete true) /\
  ((exists kd, kq <= kd /\ kd <= kg /\ Since jsays h kd (Decided asking m a z)) \/ (exists kd, kd <= kg /\ Since jsays h kd (Quit asking m))) /\
  Since jsays h kg (Put answering m b y Complete true) /\ Since jsays h kt (Paired (Up 0) m m) /\ Since jsays h ks (Source i 0 m).
Proof.
  intros H Do Sr Bh. pose proof (hist_dom _ _ _ _ _ h M H Do) as Ds. destruct (passed_cause _ _ _ _ Do Sr) as (_ & n1 & Cu). destruct (cu_client _ _ _ _ Cu) as (a & z & a0 & z0 & As & _). destruct (cu_resp _ _ _ _ Cu) as (b & y & _ & _ & Pr & _).
  assert (n1 = n) as -> by (pose proof (as_from _ _ _ _ _ _ _ As) as Q; unfold jsays, BodyFacts.jsays in Q, Bh; cbn [says] in Q, Bh; congruence).
  assert (Up1 : forall f k, k <= M -> jsays (h k) f -> Lasting f = true -> jsays (h M) f) by (intros f k K X La; exact (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex h M f k M H Do La K (le_n M) X)).
  (* from one fact to one that was there with it *)
  assert (Nx : forall f g k, k <= M -> Since jsays h k f -> (forall i, i <= M -> jsays (h i) f -> jsays (h i) g) -> exists k', k' <= k /\ Since jsays h k' g).
  { intros f g k K S I. destruct (since_some jsays h k g (fun s => says_dec _ _ _ _ _ _ g)) as (k' & K' & S'); [exists k; split; [lia|exact (I k K (proj1 S))]|]. eauto. }
  assert (A1 : forall k, k <= M -> jsays (h k) (Put asking m a z Complete true) -> jsays (h k) (Got from_client n a0 z0 Complete true)).
  { intros k K X. assert (Ea : exists a1, nth_error (asked (jo_px (h k))) m = Some a1).
    { unfold jsays, BodyFacts.jsays in X. cbn [says put] in X. unfold on_conn, asked in *. destruct (X.p_cs (jo_px (h k))) as [|u cs]; [discriminate X|]. cbn in X. unfold att_at in X. destruct (nth_error (X.u_att u) m); [eauto|discriminate X]. }
    destruct Ea as (a1 & Ea). destruct (asked_of _ _ _ (Ds k K) Ea) as (a2 & z2 & [_ F2 G2]). pose proof (Up1 _ _ K F2 eq_refl) as F3. pose proof (Up1 _ _ K G2 eq_refl) as G3. pose proof (as_client _ _ _ _ _ _ _ As) as G4.
    unfold jsays, BodyFacts.jsays in F3, G3, G4, Bh. cbn [says] in F3, G3, G4, Bh. assert (X.a_no a1 = n) as En by congruence. rewrite En in *. rewrite G3 in G4. injection G4 as -> ->. exact G2. }
  assert (A2 : forall k, k <= M -> jsays (h k) (Decided asking m a z) -> jsays (h k) (Put asking m a z Complete true)).
  { intros k K X. destruct (decided_right _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ _ (Ds k K) X) as (fin & P). pose proof (Up1 (Put asking m a z Complete fin) k K P eq_refl) as P1. pose proof (as_put _ _ _ _ _ _ _ As) as P2. unfold jsays, BodyFacts.jsays in P1, P2. cbn [says] in P1, P2. rewrite P1 in P2. injection P2 as ->. exact P. }
  assert (Gm : forall k, k <= M -> (exists q, jsays (h k) (Answer (Up 0) m q)) -> (jsays (h k) (Put asking m a z Complete true) /\ (jsays (h k) (Decided asking m a z) \/ jsays (h k) (Quit asking m))) /\ jsays (h k) (Put answering m b y Complete true)).
  { intros k K (q & X). destruct (gave_cause _ _ _ (Ds k K) X) as (_ & n2 & a2 & z2 & a3 & z3 & b2 & y2 & [P2 _ _] & D2 & R2). pose proof (Up1 _ _ K P2 eq_refl) as P3. pose proof (Up1 _ _ K R2 eq_refl) as R3. pose proof (as_put _ _ _ _ _ _ _ As) as P4.
    unfold jsays, BodyFacts.jsays in P3, P4, R3, Pr. cbn [says] in P3, P4, R3, Pr. rewrite P3 in P4. injection P4 as -> ->. rewrite R3 in Pr. injection Pr as -> ->. destruct D2 as [D2 _|D2]; auto. }
  assert (A3 : forall k, k <= M -> jsays (h k) (Put answering m b y Complete true) -> jsays (h k) (Put asking m a z Complete true) /\ (jsays (h k) (Decided asking m a z) \/ jsays (h k) (Quit asking m))).
  { intros k K X. apply (Gm k K). unfold jsays, BodyFacts.jsays in *. cbn [says put gave_for] in *. unfold resp_at in X. destruct (nth_error (D.s_resp (jo_or (h k))) m) as [e|]; [|discriminate X]. exists (D.e_no e). reflexivity. }
  assert (A4 : forall k, k <= M -> jsays (h k) (Paired (Up 0) m m) -> jsays (h k) (Put answering m b y Complete true)).
  { intros k K X. apply (Gm k K). unfold jsays, BodyFacts.jsays in *. cbn [says took_for gave_for] in *. destruct (body_response_agree _ _ _ _ _ Ct1 Ct2 Nh Ex _ (Ds k K)) as (_ & Ra). unfold answered, on_conn in *. destruct (X.p_cs (jo_px (h k))) as [|u cs]; [discriminate X|]. cbn in X.
    destruct (nth_error (X.u_rd u) m) as [r|] eqn:Er; [|discriminate X]. destruct (Ra _ _ Er) as (e & -> & _). exists (D.e_no e). reflexivity. }
  assert (A5 : forall k, k <= M -> jsays (h k) (Source i 0 m) -> jsays (h k) (Paired (Up 0) m m)) by (intros k K X; destruct (passed_cause _ _ _ _ (Ds k K) X) as (_ & n2 & C2); exact (cu_took _ _ _ _ C2)).
  destruct (since_some jsays h M (Source i 0 m) (fun s => says_dec _ _ _ _ _ _ _)) as (ks & Ks & Ss); [exists M; auto|]. destruct (Nx _ _ ks Ks Ss A5) as (kt & Kt & St). destruct (Nx _ _ kt ltac:(lia) St A4) as (kg & Kg & Sg).
  destruct (Nx _ _ kg ltac:(lia) Sg (fun k K X => proj1 (A3 k K X))) as (kq & Kq & Sq). destruct (Nx _ _ kq ltac:(lia) Sq A1) as (kc & Kc & Sc). exists a0, z0, a, z, b, y, kc, kq, kg, kt, ks. do 5 (split; [assumption|]). do 2 (split; [assumption|]). split; [|auto].
  destruct (proj2 (A3 kg ltac:(lia) (proj1 Sg))) as [D|D]; [left|right]; (destruct (since_some jsays h kg _ (fun s => says_dec _ _ _ _ _ _ _) (ex_intro _ kg (conj (le_n _) D))) as (kd & Kd & Sd); exists kd).
  - split; [|auto]. destruct (Nat.le_gt_cases kq kd) as [L|L]; [exact L|]. destruct (proj2 Sq kd L). exact (A2 kd ltac:(lia) (proj1 Sd)).
  - auto.
Qed.

(** ** What was read before it was passed on *)
(** The body octet [t] of the response to the client is there: the proxy has
    used the origin's octets up to it. *)
Theorem body_read j i m : Dom j -> In (i, Some (0, m)) (X.p_src (jo_px j)) -> exists u cs q r r' e t, X.p_cs (jo_px j) = u :: cs /\ PO.PassAs hostv (jo_px j) (D.s_resp (jo_or j)) i m q r r' e t /\ upto (D.s_resp (jo_or j)) m + len (RH.resp_head r) + t <= X.u_used u.
Proof.
  intros (J & Rc). revert Rc i m. induction J as [p o Ip Io _|j j' J IH St]; [cbn in Ip; subst; intros _ i m []|]. intros Rc i m I. pose proof (conj (JoStep _ _ _ _ _ _ J St) Rc) as Do'. pose proof (body_domain_front _ _ _ _ _ _ _ J St Do') as Do. specialize (IH (proj2 Do)).
  pose proof (body_px _ _ _ _ _ _ (proj1 Do')) as R1'. pose proof (body_px _ _ _ _ _ _ J) as R1.
  (* a new state in which the text did not grow *)
  assert (Same : (In (i, Some (0, m)) (X.p_src (jo_px j)) /\ exists e, XL.FE (X.p_n (jo_px j)) i e /\ exists e', XL.FE (X.p_n (jo_px j')) i e' /\ D.e_text e = D.e_text e') -> exists u cs q r r' e t, X.p_cs (jo_px j') = u :: cs /\ PO.PassAs hostv (jo_px j') (D.s_resp (jo_or j')) i m q r r' e t /\ upto (D.s_resp (jo_or j')) m + len (RH.resp_head r) + t <= X.u_used u).
  { intros (I0 & e & Fe & e' & Fe' & Te). destruct (IH _ _ I0) as (u & cs & q & r & r' & e0 & t & Ec & Pa & Le). destruct (body_passed_same _ _ _ _ _ Ct1 Ct2 Nh Ex j j' i 0 m q r r' Do St I0 (ex_intro _ e0 (ex_intro _ t Pa))) as (_ & e1 & t1 & Pa1).
    assert (e0 = e) as -> by (destruct (PO.pa_event _ _ _ _ _ _ _ _ _ _ Pa), Fe; congruence). assert (e1 = e') as -> by (destruct (PO.pa_event _ _ _ _ _ _ _ _ _ _ Pa1), Fe'; congruence).
    assert (Hh : PO.head_for (X.p_n (jo_px j')) (D.e_no e') r' = PO.head_for (X.p_n (jo_px j)) (D.e_no e) r').
    { destruct (PO.pa_client _ _ _ _ _ _ _ _ _ _ Pa) as (l & El). assert (En : D.e_no e' = D.e_no e).
      { destruct (px_goes _ _ _ _ _ _ St) as [Q|G]; [rewrite Q in Fe'; destruct Fe, Fe'; congruence|]. destruct (ro_each _ _ (goes_resp _ _ _ G) _ _ (proj1 Fe)) as (e2 & E2 & N2 & _). destruct Fe'. congruence. }
      rewrite En. refine (PO.head_more _ _ _ _ l _ El). destruct (px_goes _ _ _ _ _ _ St) as [->|G]; [apply more_refl|exact (NgxFacts.on_lives _ _ (goes_onward _ _ _ G))]. }
    assert (t1 = t) as ->. { pose proof (PO.pa_text _ _ _ _ _ _ _ _ _ _ Pa) as Q. rewrite Te, (PO.pa_text _ _ _ _ _ _ _ _ _ _ Pa1), Hh in Q. apply app_inv_head in Q. apply (f_equal (@List.length _)) in Q. rewrite !length_firstn in Q. pose proof (proj1 (PO.pa_part _ _ _ _ _ _ _ _ _ _ Pa)). pose proof (proj1 (PO.pa_part _ _ _ _ _ _ _ _ _ _ Pa1)). lia. }
    assert (Us : exists u' cs', X.p_cs (jo_px j') = u' :: cs' /\ X.u_used u <= X.u_used u').
    { destruct (step_body _ _ _ _ _ _ St) as ([Q|S] & _); [rewrite Q; eauto|]. destruct (proj2 (body_conns _ _ _ _ S) 0 u) as (u' & E' & Uo); [rewrite Ec; reflexivity|]. destruct (X.p_cs (jo_px j')) as [|v cs']; [discriminate E'|]. injection E' as ->. exists u', cs'. split; [reflexivity|]. exact Uo. }
    destruct Us as (u' & cs' & Ec' & Lu). exists u', cs', q, r, r', e', t. split; [exact Ec'|]. split; [exact Pa1|].
    assert (Eu : upto (D.s_resp (jo_or j')) m = upto (D.s_resp (jo_or j)) m); [|rewrite Eu; lia]. destruct (PO.pa_given _ _ _ _ _ _ _ _ _ _ Pa) as (g & Eg & _). assert (Lm : m < len (D.s_resp (jo_or j))) by (apply nth_error_Some; congruence).
    destruct (step_body _ _ _ _ _ _ St) as (_ & [->|H]); [reflexivity|]. destruct (body_resp _ _ _ H) as (x & ->). apply upto_more. lia. }
  destruct (pi_pass _ _ _ _ (inv j' Do') _ _ _ I) as (_ & q & r & r' & e' & t & Pa). pose proof (PO.pa_event _ _ _ _ _ _ _ _ _ _ Pa) as Fe'.
  destruct (step_body _ _ _ _ _ _ St) as ([Q|S] & _); [apply Same; rewrite Q in *; eauto 8|].
  destruct (text_step _ _ _ _ _ _ _ _ (good_of j Do) S I Fe') as [(I0 & e & Fe & Te)|[W|(x & f & c & cl & u & Et & Ph & Eu & Lm)]]; [apply Same; eauto 8| |].
  - destruct (XL.src_whole _ _ _ _ _ _ (W.go_src _ _ (good_of j' Do')) I) as (e2 & u & x & E2 & _ & Eu & Er & _ & En). assert (e2 = e') as -> by (destruct Fe'; congruence). destruct (X.r_end x) as [b|] eqn:Eb; [|destruct (proj2 En W eq_refl)]. pose proof (pi_used _ _ _ _ (inv j' Do') _ _ Eu _ _ _ Er Eb) as Lb.
    destruct (X.p_cs (jo_px j')) as [|v cs] eqn:Ec; [discriminate Eu|]. injection Eu as ->. exists u, cs, q, r, r', e', t. split; [reflexivity|]. split; [exact Pa|]. destruct (body_response_agree _ _ _ _ _ Ct1 Ct2 Nh Ex j' Do') as (_ & Ag). destruct (Ag m x) as (g & Eg & [_ _ _ S6 _]); [unfold answered; rewrite Ec; exact Er|]. pose proof (proj1 (S6 _ Eb)) as ->.
    destruct (PO.pa_given _ _ _ _ _ _ _ _ _ _ Pa) as (g' & Eg' & Tg). assert (g' = g) as -> by congruence. rewrite (upto_next _ _ _ Eg), Tg, RH.resp_split, length_app in Lb. pose proof (proj1 (PO.pa_part _ _ _ _ _ _ _ _ _ _ Pa)). lia.
  - destruct (X.p_cs (jo_px j')) as [|v cs] eqn:Ec; [discriminate Eu|]. injection Eu as ->. exists u, cs, q, r, r', e', t. split; [reflexivity|]. split; [exact Pa|]. destruct (PO.pa_stands _ _ _ _ _ _ _ _ _ _ Pa u cs x f c cl Ec Et Ph Lm) as (_ & Us & _). lia.
Qed.

(** And it had taken them as octets of that response: they are in its record,
    and not only behind its place in the buffer. *)
Theorem body_consumed j i m : Dom j -> In (i, Some (0, m)) (X.p_src (jo_px j)) -> exists b q r r' e t, jsays j (Put answering m b (upto (D.s_resp (jo_or j)) (S m)) Complete true) /\ PO.PassAs hostv (jo_px j) (D.s_resp (jo_or j)) i m q r r' e t /\
  forall x, x < len (RH.resp_head r) + t -> jsays j (Consumed answering (b + x)).
Proof.
  intros Do I. destruct (body_read j i m Do I) as (u & cs & q & r & r' & e & t & Ec & Pa & Le). destruct (passed_cause j i 0 m Do I) as (_ & n & [_ _ _ (b & y & y1 & g & Pt & Gt & _ & _ & Ey) _ _]).
  pose proof Pt as P1. unfold jsays, BodyFacts.jsays in P1. cbn [says put] in P1. unfold resp_at in P1. destruct (nth_error (D.s_resp (jo_or j)) m) as [g0|] eqn:Eg; [|discriminate P1]. injection P1 as Eb Ey' _ _.
  exists b, q, r, r', e, t. split; [rewrite Ey'; exact Pt|]. split; [exact Pa|]. intros x L. unfold jsays, BodyFacts.jsays. cbn [says]. apply in_msg_is. exists m, b, y1, g, true. split; [exact Gt|]. split; [lia|].
  destruct (PO.pa_given _ _ _ _ _ _ _ _ _ _ Pa) as (g1 & Eg1 & Tg). assert (g1 = g0) as -> by congruence. pose proof (proj1 (PO.pa_part _ _ _ _ _ _ _ _ _ _ Pa)) as Lt.
  unfold jsays, BodyFacts.jsays in Gt. cbn [says got] in Gt. unfold on_conn in Gt. rewrite Ec in Gt. cbn [nth_error] in Gt. unfold rd_at in Gt. destruct (nth_error (X.u_rd u) m) as [rd|]; [|discriminate Gt]. cbn [option_map] in Gt. injection Gt as _ Ez Eg2 _. destruct (X.r_end rd) as [z|]; [|lia].
  rewrite (Ey (eq_sym Eg2)), <- Ey', (upto_next _ _ _ Eg), Tg, RH.resp_split, length_app. lia.
Qed.

(** ** What a message is *)
(** Its line and its number: the first octet is the same at all times. *)
Definition modelled (l : line) : Prop := l = to_client \/ l = answering \/ exists k, l = Line (Up k) ToServer.
Lemma put_on (j j' : Jt) l i a z g fin : Step j j' -> modelled l -> jsays j (Put l i a z g fin) -> exists z' g', jsays j' (Put l i a z' g' fin).
Proof.
  intros St Ml X. unfold jsays, BodyFacts.jsays in *. cbn [says] in *.
  assert (Re : forall n n', NgxFacts.Onward n n' -> resp_at n i = Some (a, z, g, fin) -> exists z' g', resp_at n' i = Some (a, z', g', fin)).
  { intros n n' On Q. unfold resp_at in *. destruct (nth_error (D.s_resp n) i) as [e|] eqn:E; [|discriminate Q]. injection Q as <- _ _ <-. destruct (NgxFacts.on_resp _ _ On _ _ E) as (T & e' & -> & _ & F & _). cbn [option_map]. unfold upto at 1. rewrite T, F. eauto. }
  assert (Px : NgxFacts.Onward (X.p_n (jo_px j)) (X.p_n (jo_px j')) /\ XF.COn (X.p_cs (jo_px j)) (X.p_cs (jo_px j'))) by (split; [destruct (px_goes _ _ _ _ _ _ St) as [->|G]; [apply XF.onward_refl|exact (goes_onward _ _ _ G)]|destruct (step_body _ _ _ _ _ _ St) as ([->|S] & _); [apply XF.con_refl|exact (proj1 (body_conns _ _ _ _ S))]]).
  destruct Ml as [->|[->|(k & ->)]].
  - exact (Re _ _ (proj1 Px) X).
  - refine (Re _ _ _ X). destruct (or_goes _ _ _ _ _ _ St) as [->|M]; [apply XF.onward_refl|exact (goes_onward _ _ _ M)].
  - exists z, g. assert (Pu : forall q : Jt, put (jo_px q) (jo_or q) (Line (Up k) ToServer) i = on_conn (jo_px q) k None (fun u => att_at u i)) by (intros q; destruct k; reflexivity). rewrite Pu in *. unfold on_conn in *. destruct (nth_error (X.p_cs (jo_px j)) k) as [u|] eqn:Eu; [|discriminate X]. destruct (proj2 Px _ _ Eu) as (u' & -> & [_ _ Ua _ _]). unfold att_at in *. destruct (nth_error (X.u_att u) i) as [a1|] eqn:Ea; [|discriminate X]. rewrite (more_nth _ _ _ _ Ua Ea). exact X.
Qed.
Theorem start_one h M l i k k' a z g fin a' z' g' fin' : History h M -> modelled l -> k <= M -> k' <= M -> jsays (h k) (Put l i a z g fin) -> jsays (h k') (Put l i a' z' g' fin') -> a' = a /\ fin' = fin.
Proof.
  intros H Ml K K' X X'. assert (On : forall k0 a0 z0 g0 f0, k0 <= M -> jsays (h k0) (Put l i a0 z0 g0 f0) -> exists z1 g1, jsays (h M) (Put l i a0 z1 g1 f0)).
  { intros k0 a0 z0 g0 f0 K0. remember M as M1 eqn:Q in |- * at 1. assert (L : M1 <= M) by lia. assert (L0 : k0 <= M1) by lia. clear Q. revert z0 g0. induction L0 as [|m L0 IH]; intros z0 g0 Y; [eauto|]. destruct (IH ltac:(lia) _ _ Y) as (z1 & g1 & Z1). exact (put_on _ _ _ _ _ _ _ _ (hist_step _ _ _ _ _ h M H m ltac:(lia)) Ml Z1). }
  destruct (On _ _ _ _ _ K X) as (z1 & g1 & Y1). destruct (On _ _ _ _ _ K' X') as (z2 & g2 & Y2). unfold jsays, BodyFacts.jsays in Y1, Y2. cbn [says] in Y1, Y2. rewrite Y1 in Y2. injection Y2 as -> _ _ ->. auto.
Qed.
(** Two messages of a line share no octet. *)
Theorem spans_apart j l i m a z g fin a' z' g' fin' : Dom j -> modelled l -> i < m -> jsays j (Put l i a z g fin) -> jsays j (Put l m a' z' g' fin') -> z <= a'.
Proof.
  intros Do Ml L X X'. unfold jsays, BodyFacts.jsays in *. cbn [says] in *.
  assert (Re : forall n, resp_at n i = Some (a, z, g, fin) -> resp_at n m = Some (a', z', g', fin') -> z <= a').
  { intros n Q Q'. unfold resp_at in *. destruct (nth_error (D.s_resp n) i); [|discriminate Q]. destruct (nth_error (D.s_resp n) m); [|discriminate Q']. injection Q as _ <- _ _. injection Q' as <- _ _ _. apply upto_le. lia. }
  destruct Ml as [->|[->|(k & ->)]]; [exact (Re _ X X')|exact (Re _ X X')|]. assert (Pu : forall q : nat, put (jo_px j) (jo_or j) (Line (Up k) ToServer) q = on_conn (jo_px j) k None (fun u => att_at u q)) by (intros q; destruct k; reflexivity). rewrite Pu in X, X'. unfold on_conn in *. destruct (nth_error (X.p_cs (jo_px j)) k) as [u|] eqn:Eu; [|discriminate X]. pose proof (body_px _ _ _ _ _ _ (proj1 Do)) as R1.
  unfold att_at in *. destruct (nth_error (X.u_att u) i) as [a1|] eqn:E1; [|discriminate X]. destruct (nth_error (X.u_att u) m) as [a2|] eqn:E2; [|discriminate X']. injection X as _ <- _ _. injection X' as <- _ _ _.
  rewrite (proj2 (Y.pbody_request _ _ _ _ _ _ _ R1 Eu E1)), (proj2 (Y.pbody_request _ _ _ _ _ _ _ R1 Eu E2)), <- (whole_next _ _ _ E1). apply whole_front. lia.
Qed.

(** ** The states of a request, in time *)
Theorem request_fate h M n k : History h M -> k <= M -> n < len (D.s_lives (X.p_n (jo_px (h k)))) -> let N := fun i => X.p_n (jo_px (h i)) in
  (forall i, k <= i -> i <= M -> XL.one_of (XL.Completed (N i) n) (XL.Active (N i) n) (XL.Abandoned (N i) n)) /\
  (forall i i', k <= i -> i <= i' -> i' <= M -> (XL.Completed (N i) n -> XL.Completed (N i') n) /\ (XL.Abandoned (N i) n -> XL.Abandoned (N i') n)).
Proof.
  intros H K Ln N. assert (Rn : forall i, i <= M -> Y.pbody_run cd1 (zs hostv) (jo_px (h i))) by (intros i I; exact (body_px _ _ _ _ _ _ (hist_run _ _ _ _ _ _ H i I))).
  assert (Lg : forall i, k <= i -> i <= M -> n < len (D.s_lives (N i))).
  { intros i L. induction L as [|i L IH]; intros I; [exact Ln|]. specialize (IH ltac:(lia)). unfold N in *. destruct (px_goes _ _ _ _ _ _ (hist_step _ _ _ _ _ h M H i I)) as [->|G]; [exact IH|]. pose proof (more_len _ _ (NgxFacts.on_lives _ _ (goes_onward _ _ _ G))). lia. }
  split; [intros i L I; exact (numbered_fate _ _ (px_numbered _ _ _ (Rn i I)) (px_refusing _ _ _ (Rn i I)) (Lg i L I))|]. intros i i' L L'. induction L' as [|i' L' IH]; intros I; [auto|]. destruct (IH ltac:(lia)) as (C1 & C2). unfold N in *.
  destruct (px_goes _ _ _ _ _ _ (hist_step _ _ _ _ _ h M H i' I)) as [Q|G]; [rewrite Q; auto|]. split; intros Y1; [exact (XL.client_completed_stays _ _ _ (goes_onward _ _ _ G) (C1 Y1))|exact (goes_abandoned _ _ _ _ G (C2 Y1))].
Qed.
End PAIR.
