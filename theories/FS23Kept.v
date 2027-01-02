(** * FS-VI-C, FS118 to FS120 (file FS23Kept): what SD 2.2 has found stays
      found, version by version, and through an intermediary

    [FS23Move.Moves] for the three versions.

    - [FS23Move.moves_id]: HTTP/1.1: nothing changes;
    - [moves2]: HTTP/2: an execution of SD 2.2 is one of the candidate
      ([FS23H2Old.up2]), with no condition;
    - [moves3]: HTTP/3: the same ([FSH3Push23.new]), where no HEADERS and no
      DATA is on a stream of the server's own ([FSH3PushOld.Bare_uni]).  SD
      2.2 does not look there.

    What each of them keeps: that it is an execution, what is asked of it,
    which octets have a source, which requests there are, what an
    intermediary may take, and the desync.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith ZifyNat.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH2Unit HFXH2Free HFXH3Free HFXH3Units HFXBackH3 HFXH3End TRConn3 FSH3Conf FSH3Stage TRDesyncPair TRHop TRCommon TROrigin TRGate TRDesync TRUnits TRUnits3 TRSpots TRRelay TRSides TRTalk TRLink TRLinks FSJoin FSJoinGap FSH3Side FSFinal FSFinalNine FS23Move FS23H2 FS23H2Old FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg FSH3PushOld FS23Narrow.
From FvHttp Require HXMade3 TRMade2 TRMade3 TRFreeTwo FSPush23.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation Given := FSPush23.Given.
Local Ltac arith := PreOmega.zify; PreOmega.Z.to_euclidean_division_equations; lia.

(** ** HTTP/2 *)
Lemma up_made_same t s x p : TRMade2.RRun t s -> (Is_made (side2p (up2 t)) x p <-> Is_made (side2 t) x p).
Proof.
  intros R. destruct x. pose proof (fair2p _ _ (up_run _ _ R)) as F. pose proof (g_fair _ lawful2 t (ex_intro _ s R) I) as F0. split.
  - intros [(l & H)|H]; [left|right; exact (proj1 (up_none t p) H)]. destruct (f_req _ F _ _ _ H) as (n & A & _). destruct (proj1 (up_for t p l n) (conj H A)) as (q & j & _ & _ & M & _). now exists q.
  - intros [(q & H)|H]; [left|right; exact (proj2 (up_none t p) H)]. destruct (f_req _ F0 _ _ _ H) as (j & A & _). exists (inl (fst q), snd q). refine (proj1 (proj2 (up_for t p _ (2 * j)) _)). exists q, j. auto.
Qed.
Definition half (n : nat) : option nat := if Nat.even n then Some (n / 2) else None.
Lemma half_dbl j : 2 * j / 2 = j.
Proof. symmetry. apply (Nat.div_unique (2 * j) 2 j 0); lia. Qed.
Lemma half_of j : half (2 * j) = Some j.
Proof. unfold half. rewrite (proj2 (Nat.even_spec _)) by (now exists j). now rewrite half_dbl. Qed.
Lemma half_is n j : half n = Some j -> n = 2 * j.
Proof. unfold half. destruct (Nat.even n) eqn:E; [|discriminate]. apply Nat.even_spec in E as (k & ->). rewrite half_dbl. now intros [= ->]. Qed.
Theorem moves2 : Moves engine2 engine2p (g_side engine2) side2p (fun _ => True).
Proof.
  refine (Build_Moves engine2 engine2p (g_side engine2) side2p (fun _ => True) up1 (fun x => x) (fun x => x) (fun j => 2 * j) half (fun _ => True) _ _ (fun j _ => half_of j) (fun n j E => conj (half_is n j E) I) (fun _ _ _ _ _ => I) _ _ _ _ _ _ _ _ _); auto.
  - intros t (s & R) _. exists s. exact (up_run _ _ R).
  - intros t x p (s & R) _. exact (up_made_same _ _ _ _ R).
  - intros t j (s & R) _ _. cbn [engine2p engine2 g_side]. change (map up1 t) with (up2 t). rewrite up_asked. split; [intros [(j' & E & H)|(q & E & _)]; [replace j with j' by lia; exact H|lia]|intros H; left; eauto].
  - intros t x p (s & R) _ H. cbn [engine2p g_came]. change (map up1 t) with (up2 t). split; [rewrite up_conn; exact H|]. intros (k & O). apply (up_made_same _ _ _ _ R). apply (made2 _ _ x p R). apply (up_octet t p k) in O. destruct x. now exists k.
  - intros t [] p n (s & R) _. change (map up1 t) with (up2 t). unfold For_ask. split.
    + intros (l & F & A). destruct (proj1 (up_for t p l n) (conj F A)) as (q & j & -> & _ & M & W). exists j. split; [reflexivity|]. now exists q.
    + intros (j & -> & q & M & W). exists (inl (fst q), snd q). apply up_for. exists q, j. auto.
  - intros t [] p (s & R) _. exact (up_none t p).
  - intros t (s & R) _ _. exact (up_viol _ _ R).
Defined.

(** ** HTTP/3 *)
Definition lx (n : nat) : option nat := if n mod 12 =? 0 then Some (n / 3) else if n mod 12 =? 4 then Some (4 * (n / 12) + 3) else if (n mod 4 =? 0) || (n mod 4 =? 3) then None else Some n.
Lemma lx_0 k : lx (12 * k) = Some (4 * k).
Proof. unfold lx. replace ((12 * k) mod 12) with 0 by (symmetry; rewrite Nat.mul_comm; apply Nat.Div0.mod_mul). cbn [Nat.eqb]. f_equal. symmetry. apply (Nat.div_unique _ 3 _ 0); lia. Qed.
Lemma lx_3 k : lx (12 * k + 4) = Some (4 * k + 3).
Proof.
  unfold lx. replace ((12 * k + 4) mod 12) with 4 by (apply (Nat.mod_unique _ 12 k); lia). cbn [Nat.eqb]. replace ((12 * k + 4) / 12) with k by (apply (Nat.div_unique _ 12 _ 4); lia). reflexivity.
Qed.
Lemma lx_else n : n mod 4 <> 0 -> n mod 4 <> 3 -> lx n = Some n.
Proof.
  intros A B. unfold lx. destruct (Nat.eqb_spec (n mod 12) 0) as [E|_]; [exfalso; arith|]. destruct (Nat.eqb_spec (n mod 12) 4) as [E|_]; [exfalso; arith|]. destruct (Nat.eqb_spec (n mod 4) 0) as [E|_]; [contradiction|]. destruct (Nat.eqb_spec (n mod 4) 3) as [E|_]; [contradiction|reflexivity].
Qed.
Lemma lx_of j : lx (xl j) = Some j.
Proof.
  destruct (xl_cases j) as [[A H]|[[A H]|(A & A' & H)]]; rewrite H.
  - replace (3 * j) with (12 * (j / 4)) by arith. rewrite lx_0. f_equal. arith.
  - rewrite lx_3. f_equal. arith.
  - now apply lx_else.
Qed.
Lemma lx_is n j : lx n = Some j -> n = xl j.
Proof.
  intros H. assert (X : exists i, n = xl i).
  { unfold lx in H. destruct (Nat.eqb_spec (n mod 12) 0) as [E|E].
    - exists (4 * (n / 12)). destruct (xl_cases (4 * (n / 12))) as [[A Q]|[[A Q]|(A & _ & Q)]]; rewrite Q; clear Q H; arith.
    - destruct (Nat.eqb_spec (n mod 12) 4) as [E'|E'].
      + exists (4 * (n / 12) + 3). destruct (xl_cases (4 * (n / 12) + 3)) as [[A Q]|[[A Q]|(_ & A & Q)]]; rewrite Q; clear Q H; arith.
      + destruct (Nat.eqb_spec (n mod 4) 0) as [E1|E1]; [discriminate H|]. destruct (Nat.eqb_spec (n mod 4) 3) as [E2|E2]; [discriminate H|]. exists n. destruct (xl_cases n) as [[A Q]|[[A Q]|(_ & _ & Q)]]; [contradiction|contradiction|now rewrite Q]. }
  destruct X as (i & ->). rewrite lx_of in H. now injection H as ->.
Qed.
Definition Bare3 (t : list TRMade3.wev) : Prop := Bare_uni (TRMade3.conn t).
Lemma bare_front t t' : Bare3 (t ++ t') -> Bare3 t.
Proof.
  unfold Bare3, Bare_uni, TRMade3.conn. rewrite TRMade3.inner_app, HXMade3.under_app, xs_app. intros H w i x u O I. apply (H w i x u O). rewrite said_app, heard_app. destruct I as [I|I]; [left|right]; apply in_or_app; now left.
Qed.
Section Three.
Variables (t : list TRMade3.wev) (s : ist).
Hypothesis W : TRMade3.WRun t s.
Hypothesis U : Bare3 t.
Lemma kept_run : QRun (new t) s.
Proof. exact (proj1 (new_same RUse _ _ W (bare_frames _ U))). Qed.
Lemma bare_lane w i x u : reply_lane i = true -> In (x, u) (said w i (xs (TRMade3.conn t))) \/ In (x, u) (heard w i (xs (TRMade3.conn t))) -> of_message u = true -> is_req i.
Proof.
  intros L I M. unfold reply_lane in L. apply orb_true_iff in L as [L|L]; [now apply Nat.eqb_eq|]. rewrite (U w i x u L I) in M. discriminate M.
Qed.
Lemma new_octet i p k : FSH3Push.Octet (new t) i p k <-> TRMade3.Octet (TRMade3.inner t) i p k.
Proof.
  pose proof kept_run as R. assert (Q : is_req i -> (FSH3Push.Octet (new t) i p k <-> TRMade3.Octet (TRMade3.inner t) i p k)) by (intros Rq; pose proof (old_octet _ i p k _ R Rq) as E; rewrite (old_new _ _ W) in E; symmetry; exact E).
  split; intros O; apply Q; try exact O.
  - destruct O as (a & x & u & fs & b & E & _). destruct (put_known _ _ _ _ _ _ R E) as [_ C]. pose proof (bare_frames _ U (CX (XSay AtServer i x u fs))) as K. rewrite <- new_conn, E, conn_app in K. specialize (K ltac:(apply in_or_app; right; now left) C). cbn -[on_request] in K. apply andb_true_iff in K as [K _]. now apply Nat.eqb_eq.
  - destruct O as (a & x & u & fs & b & E & _). pose proof (TRMade3.wrun_m _ _ W) as M. rewrite E in M. destruct (HXMade3.put_in_run _ _ _ _ _ M) as [C _]. cbn -[on_request] in C. apply andb_true_iff in C as [C _]. now apply Nat.eqb_eq.
Qed.
Lemma new_made k r t0 : FSH3Push.Made (new t) k r t0 <-> exists src a, r = option_map TReq src /\ t0 = new a /\ TRMade3.Made (TRMade3.inner t) k src (TRMade3.inner a) /\ exists b, t = a ++ TRMade3.WOf (HXMade3.MMake src) :: b.
Proof.
  split.
  - intros (b & E & L). unfold new in E. apply map_split in E as (a & x & b' & -> & <- & X & _). destruct x as [[src|k' e|e]|i p n]; try discriminate X. injection X as <-. exists src, a. split; [reflexivity|]. split; [reflexivity|]. split; [|now exists b'].
    exists (TRMade3.inner b'). split; [now rewrite TRMade3.inner_app|]. fold (new a) in L. rewrite new_makes, length_map in L. exact L.
  - intros (src & a & -> & -> & (m3 & E & L) & b & ->). exists (new b). split; [unfold new; now rewrite map_app|]. rewrite new_makes, length_map. exact L.
Qed.
Lemma cut_made k src m0 : TRMade3.Made (TRMade3.inner t) k src m0 -> exists a b, m0 = TRMade3.inner a /\ t = a ++ TRMade3.WOf (HXMade3.MMake src) :: b.
Proof.
  intros (m3 & E & _). revert m0 E. generalize t. clear. induction t as [|x t IH]; intros m0 E; [destruct m0; discriminate E|]. destruct x as [e|i p n].
  - destruct m0 as [|e0 m0]; injection E as -> E; [exists [], t; auto|]. destruct (IH _ E) as (a & b & -> & ->). exists (TRMade3.WOf e0 :: a), b. auto.
  - destruct (IH _ E) as (a & b & -> & ->). exists (TRMade3.WTake i p n :: a), b. auto.
Qed.
Lemma kept_for i p l n : ForQ RUse (new t) i p l /\ askq (new t) (Asked l n) <-> exists j, n = xl j /\ l = spot (TReq j) /\ TRMade3.Made_for Opened t i p j /\ asks3o (TRMade3.conn t) (Asked ((j, true), 0) j).
Proof.
  split.
  - intros [(x & k & t0 & O & M & Rd & ->) A]. apply new_made in M as (src & a & E & -> & M & _). destruct src as [j|]; [|discriminate E]. injection E as ->. cbn [Ready] in Rd. rewrite new_conn in Rd. exists j. apply new_octet in O.
    assert (F : TRMade3.Made_for Opened t i p j) by (exists k, (TRMade3.inner a); auto). apply askq_is in A as [(j' & E & -> & _)|(q & E & _)]; [|discriminate E]. cbn [spot] in E. injection E as <-. split; [reflexivity|]. split; [reflexivity|]. split; [exact F|]. exact (for_there _ _ W _ _ _ F).
  - intros (j & -> & -> & (k & m0 & O & M & Op) & A). destruct (cut_made _ _ _ M) as (a & b & -> & E). split.
    + exists (TReq j), k, (new a). split; [now apply new_octet|]. split; [apply new_made; exists (Some j), a; eauto|]. split; [|reflexivity]. cbn [Ready]. now rewrite new_conn.
    + apply asks3o_is in A as (_ & Rq & Oq). apply askq_is. left. exists (xl j). split; [reflexivity|]. split; [reflexivity|]. split; [now apply reply_req, req_reply|]. apply opened_wc. now rewrite new_conn.
Qed.
Lemma kept_none i p : NoneQ RUse (new t) i p <-> Made_no t i p.
Proof.
  split.
  - intros (k & r & t0 & O & M & Z). apply new_made in M as (src & a & -> & -> & M & _). exists k, src, (TRMade3.inner a). split; [now apply new_octet|]. split; [exact M|]. intros j ->. specialize (Z _ eq_refl). cbn [Missing] in Z. now rewrite new_conn in Z.
  - intros (k & src & m0 & O & M & Z). destruct (cut_made _ _ _ M) as (a & b & -> & E). exists k, (option_map TReq src), (new a). split; [now apply new_octet|]. split; [apply new_made; exists src, a; eauto|]. intros x Ex. destruct src as [j|]; [|discriminate Ex]. injection Ex as <-. cbn [Missing]. rewrite new_conn. exact (Z _ eq_refl).
Qed.
Lemma kept_octet i p : Is_made (side23 RUse (new t)) i p <-> exists k, TRMade3.Octet (TRMade3.inner t) i p k.
Proof.
  split; [intros [(l & x & k & t0 & O & _)|(k & r & t0 & O & _)]; exists k; now apply new_octet|]. intros (k & O). destruct (cause_open _ _ _ _ _ W O) as [(j & F & _)|N]; [left|right; now apply kept_none].
  exists (spot (TReq j)). refine (proj1 (proj2 (kept_for i p _ (xl j)) _)). exists j. repeat (split; [reflexivity|]). split; [exact F|exact (for_there _ _ W _ _ _ F)].
Qed.
Lemma kept_made i p : Is_made (g_side engine3p (new t)) i p <-> Is_made (side3 t) i p.
Proof.
  rewrite (made3 _ _ i p W). rewrite <- kept_octet. apply (made_narrow (side23 RUse (new t))). intros y n. apply on_begun_dec.
Qed.
Lemma kept_asked j : Is_asked (g_side engine3p (new t)) (xl j) <-> Is_asked (side3 t) j.
Proof.
  rewrite asked3p. split.
  - intros [(j' & L & E & B)|(q & E & _)]; [|change (xl j) with (code (TReq j)) in E; apply code_inj in E; discriminate E]. apply xl_inj in E as <-. rewrite new_conn in B. assert (Q : is_req j).
    { destruct B as ([x u] & I & M). exact (bare_lane AtClient j x u L (or_introl I) M). }
    exists ((j, true), 0). split; [exact Logic.I|exact (TRMade3.asked_begun _ _ Q B)].
  - intros (q & A). apply asked3 in A as (_ & Q & N). left. exists j. split; [now apply req_reply|]. split; [reflexivity|]. rewrite new_conn. now apply (full_begun _ _ Q).
Qed.
Lemma kept_came i p : g_came engine3 t i p -> g_came engine3p (new t) i p.
Proof.
  intros [Q I]. cbn [engine3p g_came]. split; [now apply req_reply|]. split; [now rewrite new_conn|]. intros (k & O). apply kept_octet. exists k. now apply new_octet.
Qed.
End Three.
Theorem moves3 : Moves engine3 engine3p side3o (side23 RUse) Bare3.
Proof.
  refine (Build_Moves engine3 engine3p side3o (side23 RUse) Bare3 new1 (fun x => x) (fun x => x) xl lx (fun _ => True) _ _ (fun j _ => lx_of j) (fun n j E => conj (lx_is n j E) Logic.I) (fun _ _ _ _ _ => Logic.I) bare_front _ _ _ _ _ _ _ _); auto.
  - intros t (s & W) U. exists s. exact (kept_run _ _ W U).
  - intros t (s & W) U G. change (map new1 t) with (new t). cbn. apply good_wc. rewrite new_conn. exact G.
  - intros t i p (s & W) U. exact (kept_made _ _ W U i p).
  - intros t j (s & W) U _. exact (kept_asked _ U j).
  - intros t i p (s & W) U. exact (kept_came _ _ W U i p).
  - intros t i p n (s & W) U. change (map new1 t) with (new t). unfold For_ask. split.
    + intros (l & F & A). destruct (proj1 (kept_for _ _ W U i p l n) (conj F A)) as (j & -> & _ & M & B). exists j. split; [reflexivity|]. exists ((j, true), 0). split; [now exists j|exact B].
    + intros (j & -> & q & (j' & M & ->) & B). apply asks3o_is in B as (E & Q & O). injection E as ->. exists (spot (TReq j)). apply (kept_for _ _ W U). exists j. repeat (split; [reflexivity|]). split; [exact M|]. apply asks3o_is. auto.
  - intros t i p (s & W) U. exact (kept_none _ _ W U i p).
  - intros t (s & W) U G. exact (old_viol _ _ W U G).
Defined.

(** ** And back: an execution in which nothing is promised *)
(** HTTP/2: no PUSH_PROMISE has gone out, and no response is made, or used,
    for a promised request. *)
Definition Bare2 (t : list hev) : Prop := (forall q, ~ Given (hconn t) q) /\ (forall q, ~ In (HMake (Some (TPush q))) t) /\ forall p q, ~ In (HTake p (TPush q)) t.
Definition down1 (e : hev) : TRMade2.rev2 := match e with HMake (Some (TReq i)) => TRMade2.RMake (Some i) | HMake _ => TRMade2.RMake None | HSay k e => TRMade2.RSay k e | HOf e => TRMade2.ROf e | HTake p (TReq n) => TRMade2.RTake p n | HTake p (TPush _) => TRMade2.RTake p 0 end.
Lemma given_app a b q : Given a q -> Given (a ++ b) q.
Proof. intros G. exact (FSPush23.given_more _ b _ G). Qed.
Lemma bare2_front t t' : Bare2 (t ++ t') -> Bare2 t.
Proof.
  intros (A & B & C). split; [|split].
  - intros q G. apply (A q). rewrite hconn_app. now apply given_app.
  - intros q I. apply (B q). apply in_or_app. now left.
  - intros p q I. apply (C p q). apply in_or_app. now left.
Qed.
Lemma down_up t : (forall q, ~ In (HMake (Some (TPush q))) t) -> (forall p q, ~ In (HTake p (TPush q)) t) -> map up1 (map down1 t) = t.
Proof.
  intros B C. rewrite map_map. rewrite <- (map_id t) at 2. apply map_ext_in. intros e I. destruct e as [[[i|q]|]|k e|e|p [n|q]]; try reflexivity; [destruct (B _ I)|destruct (C _ _ I)].
Qed.
Lemma down_run t s : HRun t s -> Bare2 t -> TRMade2.RRun (map down1 t) s.
Proof.
  induction 1 as [|t s src R IH L|t s k e s' R IH S C L|t s e s' R IH S C|t s p n R IH Lv H N]; intros Ba; [constructor|..]; pose proof (bare2_front _ _ Ba) as B0; specialize (IH B0); rewrite map_app; cbn [map];
    destruct B0 as (_ & B1 & B2); pose proof (down_up _ B1 B2) as E.
  - destruct Ba as (_ & Bm & _). destruct src as [[i|q]|]; cbn [down1]; [now constructor|destruct (Bm q); apply in_elt|now constructor].
  - cbn [down1]. refine (TRMade2.RR_say _ _ _ _ _ IH S C _). rewrite <- E, up_makes, length_map in L. exact L.
  - exact (TRMade2.RR_of _ _ _ _ IH S C).
  - rewrite <- E in H, N. change (map up1 (map down1 t)) with (up2 (map down1 t)) in H, N. rewrite up_conn in H, N. destruct n as [n|q]; [|destruct Ba as (_ & _ & Bt); destruct (Bt p q); apply in_elt]. cbn [down1]. now apply TRMade2.RR_take.
Qed.
Theorem moves2_back : Moves engine2p engine2 side2p (g_side engine2) Bare2.
Proof.
  refine (moves_back engine2 engine2p _ _ (fun _ => True) Bare2 moves2 down1 bare2_front _ _ _ _).
  - intros t (s & R) B. split; [exists s; exact (down_run _ _ R B)|]. split; [exact I|]. exact (down_up _ (proj1 (proj2 B)) (proj2 (proj2 B))).
  - intros; exact I.
  - intros t x p (s & R) B (H & _). pose proof (down_up _ (proj1 (proj2 B)) (proj2 (proj2 B))) as E. rewrite <- E in H. change (map up1 (map down1 t)) with (up2 (map down1 t)) in H. rewrite up_conn in H. exact H.
  - intros t n (s & R) (B & _) H. assert (A : exists l, A2 (hconn t) (Asked l n)) by (destruct H as [(l & A)|(l & A)]; now exists l). destruct A as (l & A). apply a2_is in A as [(j & m & _ & _ & ->)|(q & _ & _ & G)]; [exists j; split; [exact I|reflexivity]|destruct (B _ G)].
Defined.
(** HTTP/3: no PUSH_PROMISE, no message on a stream of the server's own, no
    field section of a promise read, and no response made or used for one. *)
Definition Bare3p (t : list qev) : Prop := (forall q, ~ Promised q (conn t)) /\ Bare_uni (conn t) /\ No_told t /\ (forall q, ~ In (QMake (Some (TPush q))) t) /\ forall i p q, ~ In (QTake i p (TPush q)) t.
Definition down3 (e : qev) : TRMade3.wev := match e with
  | QMake (Some (TReq i)) => TRMade3.WOf (HXMade3.MMake (Some i)) | QMake _ => TRMade3.WOf (HXMade3.MMake None)
  | QPut k e => TRMade3.WOf (if HXMade3.carries e then HXMade3.MPut k e else HXMade3.MConn e) | QConn e => TRMade3.WOf (HXMade3.MConn e) | QDecode j op => TRMade3.WOf (HXMade3.MConn (CX (XDec AtClient op j)))
  | QTake i p (TReq n) => TRMade3.WTake i p n | QTake i p (TPush _) => TRMade3.WTake i p 0 end.
Lemma uni_front a b : Bare_uni (a ++ b) -> Bare_uni a.
Proof. unfold Bare_uni. rewrite xs_app. intros H w i x u O I. apply (H w i x u O). rewrite said_app, heard_app. destruct I as [I|I]; [left|right]; apply in_or_app; now left. Qed.
Lemma bare3_front t t' : Bare3p (t ++ t') -> Bare3p t.
Proof.
  intros (A & B & C & D & E). split; [intros q P; apply (A q); rewrite conn_app; now apply promised_stays|]. split; [rewrite conn_app in B; exact (uni_front _ _ B)|]. split; [intros j op I; apply (C j op)|split; [intros q I; apply (D q)|intros i p q I; apply (E i p q)]]; apply in_or_app; now left.
Qed.
Lemma bare_lane3 t w i x u : Bare3p t -> reply_lane i = true -> In (x, u) (said w i (xs (conn t))) \/ In (x, u) (heard w i (xs (conn t))) -> of_message u = true -> is_req i.
Proof.
  intros (_ & U & _) L I M. unfold reply_lane in L. apply orb_true_iff in L as [L|L]; [now apply Nat.eqb_eq|]. rewrite (U w i x u L I) in M. discriminate M.
Qed.
Lemma down3_old t s : QRun t s -> Bare3p t -> map down3 t = old t /\ map new1 (map down3 t) = t.
Proof.
  intros R B. assert (T : forall i p n, In (QTake i p n) t -> on_request i = true).
  { intros i p n I. destruct (takes_at _ _ _ _ _ R I) as (a & b & E & L & H & _). assert (Ba : Bare3p a) by (rewrite E in B; exact (bare3_front _ _ B)). destruct H as (v & x & u & w & Eh & M & _). apply Nat.eqb_eq. apply (bare_lane3 a AtClient i x u Ba L); [|exact M]. right. rewrite Eh. apply in_elt. }
  assert (P : forall k e, In (QPut k e) t -> HXMade3.carries e = true).
  { intros k e I. apply in_split in I as (a & b & E). destruct (put_known _ _ _ _ _ _ R E) as [_ C]. destruct e as [[[] i x u fs| | | | | | | |]| |]; try discriminate C. change (reply_lane i && message_frame u = true) in C. change (on_request i && message_frame u = true). apply andb_true_iff in C as [L M]. rewrite M, andb_true_r. apply Nat.eqb_eq.
    unfold reply_lane in L. apply orb_true_iff in L as [L|L]; [now apply Nat.eqb_eq|]. destruct B as (Np & U & _). assert (I : In (x, u) (said AtServer i (xs (conn t)))) by (apply said_in; exists fs; apply cx_in_xs; rewrite E, conn_app; apply in_or_app; right; now left). pose proof (U AtServer i x u L (or_introl I)) as Z. destruct u as [|[]| |]; discriminate M || discriminate Z. }
  destruct B as (_ & _ & Nt & Nm & Nk). split.
  - unfold old. revert T P Nt Nm Nk. clear R. induction t as [|e t IH]; intros T P Nt Nm Nk; [reflexivity|]. cbn [map flat_map]. rewrite IH.
    2: exact (fun i p n I => T i p n (or_intror I)). 2: exact (fun k e0 I => P k e0 (or_intror I)). 2: exact (fun j op I => Nt j op (or_intror I)). 2: exact (fun q I => Nm q (or_intror I)). 2: exact (fun i p q I => Nk i p q (or_intror I)).
    destruct e as [[[i|q]|]|k e|e|j op|i p [n|q]]; try reflexivity; [|destruct (Nk i p q); now left]. cbn -[on_request]. now rewrite (T i p (TReq n) (or_introl eq_refl)).
  - rewrite map_map. rewrite <- (map_id t) at 2. apply map_ext_in. intros e I. destruct e as [[[i|q]|]|k e|e|j op|i p [n|q]]; try reflexivity; [destruct (Nm _ I)|cbn [down3]; now rewrite (P _ _ I)|destruct (Nt _ _ I)|destruct (Nk _ _ _ I)].
Qed.
Lemma good_back t : No_told t -> Good3 (wc t) -> Good3 (conn t).
Proof.
  intros N (Ow & Dt & Fu). split; [|split].
  - intros w s s' fs fs' f f' j I I' E.
    assert (K : forall s0 fs0 f0, In (XDec w (Deliver s0 fs0 f0) j) (xs (conn t)) -> exists s1, In (XDec w (Deliver s1 fs0 f0) j) (xs (wc t)) /\ stream s1 = xl (stream s0)).
    { intros s0 fs0 f0 J. apply cx_in_xs, conn_in in J as (b & x & c & Et & X). exists (SectionData (xl (stream s0)) (ric s0) (base s0) (lines s0)). split; [|reflexivity]. apply cx_in_xs. rewrite Et, wc_app. apply in_or_app. right. change (x :: c) with ([x] ++ c). rewrite wc_app. apply in_or_app. left.
      destruct x as [|k e|e|j0 op|]; try discriminate X; [injection X as ->; now left|injection X as ->; now left|]. destruct (N j0 op). rewrite Et. apply in_elt. }
    destruct (K _ _ _ I) as (s1 & I1 & E1), (K _ _ _ I') as (s2 & I2 & E2). refine (Ow _ _ _ _ _ _ _ _ I1 I2 _). now rewrite E1, E2, E.
  - intros w i c1 c2 E. destruct (done_wc _ _ _ _ _ E) as (a & b & Ec & _ & <-). rewrite <- heard_wc. exact (Dt _ _ _ _ Ec).
  - intros w i x I. rewrite <- said_wc in I. exact (Fu _ _ _ I).
Qed.
Theorem moves3_back : Moves engine3p engine3 (side23 RUse) side3o Bare3p.
Proof.
  refine (moves_back engine3 engine3p _ _ Bare3 Bare3p moves3 down3 bare3_front _ _ _ _).
  - intros t (s & R) B. destruct (down3_old _ _ R B) as [Eo En]. split; [exists s; change (TRMade3.WRun (map down3 t) s); rewrite Eo; now apply old_run|]. split; [|exact En]. change (Bare_uni (TRMade3.conn (map down3 t))). rewrite Eo, old_conn. exact (proj1 (proj2 B)).
  - intros t (s & R) B G. destruct (down3_old _ _ R B) as [Eo _]. change (Good3 (TRMade3.conn (map down3 t))). rewrite Eo, old_conn. exact (good_back _ (proj1 (proj2 (proj2 B))) G).
  - intros t i p (s & R) B (L & I & _). destruct (down3_old _ _ R B) as [Eo _]. change (is_req i /\ In_message (heard AtClient i (xs (TRMade3.conn (map down3 t)))) p). rewrite Eo, old_conn. split; [|exact I]. destruct I as (v & x & u & w & Eh & M & _). apply (bare_lane3 t AtClient i x u B L); [|exact M]. right. rewrite Eh. apply in_elt.
  - intros t n (s & R) B H. assert (A : exists l, askq t (Asked l n)) by (destruct H as [(l & A)|(l & A)]; [exists l; now apply asked_with in A|now exists l]). destruct A as (l & A). apply askq_is in A as [(j & _ & -> & _ & O)|(q & _ & _ & P)]; [|destruct (proj1 B _ P)].
    destruct (lane_or_none t AtClient j) as [(i & ->)|[E _]]; [exists i; split; [exact Logic.I|reflexivity]|destruct (O E)].
Defined.
