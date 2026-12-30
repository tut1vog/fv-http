(** * IV1262, IV1263 (file RefusedFacts): the facts of nginx before an nginx
      that refuses, in one state and along a history

    DELTA-III-B lets the origin refuse a request ([Refused.refusing_origin]):
    it gives a special response, closes, and reads no request any more.  The
    states have the same fields as without refusals, so what is said of them
    is [PairFacts.says], unchanged ([rsays]).  But all theorems on it are for
    executions without a refusal.  Here is what [PairLined.Lined] needs of
    them, for each execution in which the origin may refuse, with the refusal
    itself and all that comes behind it:

    - [RDom]: such an execution, in the domain of DELTA ([ReqAgree.Reach],
      [RefusedReads.Paged]).  Nothing more is asked;
    - [r_closed_stays], [r_says_grows] (IV1262): a connection that was closed is
      left as it is, and a lasting fact stays;
    - [half_none]: behind the refusal the state does not say how far the
      refused request was read; the moments before it do ([tail_reads]);
    - [r_got_req], [r_got_resp] (IV1263): what the reader took is of a message
      that the writer put, from its first octet, and to its end if it took it
      whole.  The refusal is one of these messages.

    [r_closed_stays], [r_closing_keeps], [r_says_grows], [r_open_end] and
    [r_half_read] follow the proofs of [PairFacts].  What is different is where
    the facts of one state come from: [RefusedReads.refused_reading] and
    [RefusedReads.all_gave].  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller.
From IVLife Require Import NgxLife.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxEnds NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require RoleRun RespHead PassOn.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ReadEnd PairFacts Refused RefusedReads.
From IVPair Require PairInst.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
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
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2)).
Local Abbreviation Refusing := (jo_run (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2) Cl B).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2) Cl).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
Local Abbreviation wide := (NR.wide cd2 (sized_step cd2)).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Definition rsays (j : Jt) : cfact -> Prop := says cd1 cd2 (jo_client j) (jo_px j) (jo_net j) (jo_or j).
Record RDom (j : Jt) : Prop := mkRDom { rd_run : Refusing j; rd_reach : Reach hostv (jo_px j); rd_paged : Paged (jo_or j) }.

(** ** One step *)
Lemma r_px_step (j j' : Jt) : Step j j' -> jo_px j' = jo_px j \/ X.pstep cd1 (zs hostv) (jo_px j) (jo_px j').
Proof. intros S. destruct S; cbn [jo_px]; auto. Qed.
Lemma r_or_step (j j' : Jt) : Step j j' -> jo_or j' = jo_or j \/ wide (jo_or j) (jo_or j').
Proof. intros S. destruct S; cbn [jo_or]; auto. Qed.
Lemma sized_moves s s' : sized_step cd2 s s' -> XL.moves cd2 s s'.
Proof. intros [Sd|h b m r A _ _ _ _]; [exact (XL.MSide _ _ _ Sd)|exact (XL.MAnswer _ _ _ _ _ _ A)]. Qed.
Lemma wide_more s s' : wide s s' -> More (D.s_resp s) (D.s_resp s'). Proof. exact (wide_resp cd2 s s'). Qed.
Lemma wide_open s s' : wide s s' -> D.s_shut s = false.
Proof. intros [S|L|a b _ Sh _ _ _ _]; [exact (XL.shut_still _ _ _ (sized_moves _ _ S))| |exact Sh]. destruct (NR.last_at _ _ _ L) as (e & o & _ & _ & _ & _ & _ & Sh & _). exact Sh. Qed.
Lemma wide_respon s s' : wide s s' -> RespOn s s'.
Proof. intros W. apply resp_app; [exact (wide_more _ _ W)|]. intros Q. rewrite (wide_open _ _ W) in Q. discriminate Q. Qed.
Lemma rdom_front (j j' : Jt) : Refusing j -> Step j j' -> RDom j' -> RDom j.
Proof.
  intros J S [_ Rc Pg]. split; [exact J| |].
  - destruct (r_px_step _ _ S) as [E|P]; [rewrite <- E; exact Rc|]. destruct (asked_step _ _ _ _ P) as (M1 & M2). exact (reach_less _ _ _ M1 Rc).
  - destruct (r_or_step _ _ S) as [E|W]; [rewrite <- E; exact Pg|exact (paged_less _ _ (wide_more _ _ W) Pg)].
Qed.

(** ** One state *)
Lemma rd_px j : RDom j -> Prun (jo_px j). Proof. intros Do. exact (proj1 (refusing_roles _ _ _ _ _ j (rd_run _ Do))). Qed.
Lemma rd_fed j : RDom j -> Fed (D.s_resp (jo_or j)) (jo_px j). Proof. intros Do. exact (refusing_fed _ _ _ _ _ j (rd_run _ Do)). Qed.
Lemma rd_reads j : RDom j -> Reading (D.s_resp (jo_or j)) (jo_px j). Proof. intros [J Rc Pg]. exact (refused_reading _ _ _ _ _ Ct1 Ct2 Nh Ex j J Rc Pg). Qed.
Lemma rd_gave j : RDom j -> forall i e, nth_error (D.s_resp (jo_or j)) i = Some e -> Gave hostv (jo_px j) i e. Proof. intros [J Rc Pg]. exact (all_gave _ _ _ _ _ Ct1 Ct2 Nh Ex j J Rc Pg). Qed.
(** To the later connections of the proxy nothing came. *)
Lemma r_later_empty j k u : RDom j -> nth_error (X.p_cs (jo_px j)) (S k) = Some u -> X.u_got u = [].
Proof. intros Do Eu. pose proof (rd_fed j Do) as Fd. unfold Fed in Fd. destruct (X.p_cs (jo_px j)) as [|v cs]; [discriminate Eu|]. destruct Fd as (_ & Fo). rewrite Forall_forall in Fo. exact (Fo _ (nth_error_In cs k Eu)). Qed.
Lemma r_later_unread j k u : RDom j -> nth_error (X.p_cs (jo_px j)) (S k) = Some u -> X.u_rd u = [].
Proof. intros Do Eu. exact (PairInst.later_unread _ _ _ (rd_px j Do) _ _ Eu (r_later_empty j k u Do Eu)). Qed.
Lemma r_first j u : RDom j -> nth_error (X.p_cs (jo_px j)) 0 = Some u -> Reads (D.s_resp (jo_or j)) u (X.p_tx (jo_px j)) /\ exists z, octz (texts (D.s_resp (jo_or j))) = X.u_got u ++ z.
Proof. intros Do Eu. pose proof (rd_reads j Do) as Rd. pose proof (rd_fed j Do) as Fd. unfold Reading, Fed in *. destruct (X.p_cs (jo_px j)) as [|v cs]; [discriminate Eu|]. injection Eu as ->. split; [exact Rd|exact (proj1 Fd)]. Qed.
Lemma r_body_first j x k f c cl u : RDom j -> X.p_tx (jo_px j) = Some x -> X.t_ph x = X.TBody k f c cl -> nth_error (X.p_cs (jo_px j)) k = Some u -> k = 0 /\ exists n, f = X.FLen n.
Proof.
  intros Do Et Ph Eu. destruct k as [|k].
  - split; [reflexivity|]. destruct (r_first j u Do Eu) as ([_ Pl _] & _). rewrite Et in Pl. unfold Place, X.tx_on in Pl. rewrite Ph in Pl. destruct Pl as (_ & n & E & _). eauto.
  - exfalso. destruct (PassOn.flowing _ _ _ _ _ _ _ _ (NgxProxyWide.wide_good _ _ _ (NgxProxyWide.old_is_wide _ _ _ (rd_px j Do))) Et Ph Eu) as (i & e & l & r & E & _). rewrite (r_later_unread j k u Do Eu) in E. destruct l; discriminate E.
Qed.
Lemma r_no_hint j u k x ca h : RDom j -> nth_error (X.p_cs (jo_px j)) k = Some u -> X.p_tx (jo_px j) = Some x -> X.t_ph x = X.THead k ca -> X.read_head (X.there u) = Some h -> X.uh_code h <> 103%Z.
Proof.
  intros Do Eu Et Ph Hh. destruct k as [|k]; [|rewrite (there_nil _ (r_later_empty j k u Do Eu)) in Hh; discriminate Hh].
  destruct (r_first j u Do Eu) as ([_ Pl Us] & z & Ez). rewrite Et in Pl. unfold Place, X.tx_on in Pl. rewrite Ph in Pl. destruct Pl as (_ & Pl). pose proof (rd_gave j Do) as G.
  destruct (next_head _ u z h _ Ez Us Pl Hh) as (e & Ee & Hs); [intros i e E; destruct (G i e E) as (_ & _ & _ & a & q & r & _ & _ & Ok & _ & Tx); eauto|].
  destruct (G _ _ Ee) as (_ & _ & _ & a & q & r & _ & _ & Ok & _ & Tx). rewrite (Hs _ _ Ok Tx). destruct (O.ro_code _ Ok) as (L & _). cbn. lia.
Qed.
Lemma asked_first j u : nth_error (X.p_cs (jo_px (j : Jt))) 0 = Some u -> asked (jo_px j) = X.u_att u.
Proof. unfold asked. destruct (X.p_cs (jo_px j)); [discriminate|]. intros [= ->]. reflexivity. Qed.
Lemma r_few j : RDom j -> len (D.s_resp (jo_or j)) <= len (asked (jo_px j)).
Proof.
  intros Do. destruct (Nat.le_gt_cases (len (D.s_resp (jo_or j))) (len (asked (jo_px j)))) as [L|L]; [exact L|exfalso]. destruct (nth_error (D.s_resp (jo_or j)) (len (asked (jo_px j)))) as [e|] eqn:E; [|apply nth_error_None in E; lia].
  destruct (rd_gave j Do _ _ E) as (_ & _ & _ & a & q & r & Ea & _). assert (X : len (asked (jo_px j)) < len (asked (jo_px j))) by (apply nth_error_Some; congruence). lia.
Qed.
Lemma r_done_there j u k x cl : RDom j -> nth_error (X.p_cs (jo_px j)) k = Some u -> X.p_tx (jo_px j) = Some x -> X.t_ph x = X.TDone k cl -> X.there u = [].
Proof.
  intros Do Eu Et Ph. destruct k as [|k]; [|exact (there_nil _ (r_later_empty j k u Do Eu))]. destruct (r_first j u Do Eu) as ([_ Pl Us] & z & Ez). rewrite Et in Pl. unfold Place, X.tx_on in Pl. rewrite Ph in Pl. destruct Pl as (Q & Pl).
  pose proof (r_few j Do) as Fw. rewrite (asked_first j u Eu) in Fw. unfold upto in Pl. rewrite firstn_all2 in Pl by lia. apply (f_equal (@length Z)) in Ez. rewrite RH.octz_len, length_app in Ez. unfold X.there. apply skipn_all2. lia.
Qed.
Lemma eat_some n a m y f' c : X.eat (X.FLen n) a m y f' -> X.dress c y <> []. Proof. exact (PairFacts.eat_some n a m y f' c). Qed.

(** ** Along a history (IV1262) *)
Theorem r_closed_stays (j j' : Jt) k u : RDom j -> Step j j' -> nth_error (X.p_cs (jo_px j)) k = Some u -> X.u_open u = false -> exists u', nth_error (X.p_cs (jo_px j')) k = Some u' /\ Still u u'.
Proof.
  intros Do St Eu Cu. assert (Sr : Still u u) by (split; auto). assert (Sc : Still u (X.closed u)) by (split; auto). destruct (r_px_step j j' St) as [->|S]; [exists u; auto|]. pose proof (rd_px _ Do) as R1. clear St.
  pose proof (XL.px_runs _ _ _ R1) as Ru. pose proof (r_body_first j) as Bf. pose proof (r_no_hint j) as Nh1. pose proof (r_done_there j) as Dt. destruct j as [c p r s]. cbn [jo_px] in *. generalize dependent (jo_px j'). clear j'. intros p' S.
  assert (Set1 : forall i y v, nth_error (X.p_cs p) i = Some y -> (k = i -> y = u -> Still u v) -> exists u', nth_error (X.setn i v (X.p_cs p)) k = Some u' /\ Still u u').
  { intros i y v F H. destruct (XL.setn_nth i k y u v _ F Eu) as [(_ & G)|(-> & -> & G)]; eauto. }
  assert (Sh : forall x, X.p_tx p = Some x -> X.tx_on (X.p_tx p) = Some k -> D.s_shut (X.p_n p) = true) by (intros x Ex0 T; exact (proj2 (XL.cr_on _ _ _ (Ru _ _ Eu) x Ex0 T) Cu)).
  destruct S; cbn [X.p_cs X.p_n X.p_tx] in *; try (exists u; split; [exact Eu|exact Sr]).
  - exists u. split; [exact (more_nth _ _ _ _ (more_app _ _) Eu)|exact Sr].
  - refine (Set1 _ _ _ H _). intros _ ->. congruence.
  - refine (Set1 _ _ _ H0 _). intros _ ->. congruence.
  - refine (Set1 _ _ _ H0 _). intros _ ->. congruence.
  - destruct (Nh1 _ _ _ _ _ Do H eq_refl eq_refl H0 H1).
  - refine (Set1 _ _ _ H _). intros -> ->. pose proof (Sh _ eq_refl eq_refl) as X. rewrite (XL.shut_still cd1 _ _ (XL.MAnswer _ _ _ _ _ _ ltac:(eassumption))) in X. discriminate X.
  - refine (Set1 _ _ _ H _). intros -> ->. pose proof (Sh _ eq_refl eq_refl) as X. destruct (Bf _ _ _ _ _ _ Do eq_refl eq_refl H) as (_ & n0 & ->). destruct (X.over f').
    + rewrite (XL.shut_still cd1 _ _ (XL.MPiece _ _ _ _ _ H1)) in X. discriminate X.
    + rewrite app_nil_r in H1. destruct H1 as [(Z0 & _)|(_ & Pc)]; [destruct (eat_some _ _ _ _ _ _ H0 Z0)|]. rewrite (XL.shut_still cd1 _ _ (XL.MPiece _ _ _ _ _ Pc)) in X. discriminate X.
  - refine (Set1 _ _ _ H _). intros -> ->. pose proof (Sh _ eq_refl eq_refl) as X. rewrite (XL.shut_still cd1 _ _ (XL.MPiece _ _ _ _ _ H1)) in X. discriminate X.
  - refine (Set1 _ _ _ H _). intros _ ->. exact Sc.
  - refine (Set1 _ _ _ H _). intros -> ->. split; cbn [X.emptied X.reads X.u_open X.u_used X.u_rd X.u_wire X.u_got X.u_att]; auto. rewrite (Dt _ _ _ _ Do H eq_refl eq_refl). apply Nat.add_0_r.
  - refine (Set1 _ _ _ H _). intros _ ->. exact Sc.
  - refine (Set1 _ _ _ H0 _). intros _ ->. exact Sc.
  - refine (Set1 _ _ _ H _). intros _ ->. exact Sc.
  - refine (Set1 _ _ _ H _). intros _ ->. exact Sc.
  - refine (Set1 _ _ _ H1 _). intros _ ->. exact Sc.
Qed.
Theorem r_closing_keeps (j j' : Jt) k u u' : RDom j -> Step j j' -> nth_error (X.p_cs (jo_px j)) k = Some u -> nth_error (X.p_cs (jo_px j')) k = Some u' -> X.u_open u = true -> X.u_open u' = false -> u' = X.closed u.
Proof.
  intros Do St Eu Eu' Op Cl'. destruct (r_px_step j j' St) as [Q|S]; [rewrite Q in Eu'; congruence|]. clear St. pose proof (r_body_first j) as Bf. destruct j as [c p r s]. cbn [jo_px] in *. generalize dependent (jo_px j'). clear j'. intros p' Eu' S.
  assert (Set1 : forall i y v, nth_error (X.p_cs p) i = Some y -> nth_error (X.setn i v (X.p_cs p)) k = Some u' -> (k = i -> y = u -> v = u' -> u' = X.closed u) -> u' = X.closed u).
  { intros i y v F F' H. destruct (XL.setn_nth i k y u v _ F Eu) as [(_ & G)|(-> & -> & G)]; [congruence|]. apply H; congruence. }
  destruct S; cbn [X.p_cs X.p_n X.p_tx] in *; try congruence.
  - rewrite (more_nth _ _ _ _ (more_app _ _) Eu) in Eu'. congruence.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. cbn in Cl'. congruence.
  - refine (Set1 _ _ _ H0 Eu' _). intros _ -> <-. discriminate Cl'.
  - refine (Set1 _ _ _ H0 Eu' _). intros _ -> <-. discriminate Cl'.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. cbn in Cl'. congruence.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. cbn in Cl'. congruence.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. cbn in Cl'. congruence.
  - refine (Set1 _ _ _ H Eu' _). intros -> -> <-. destruct (Bf _ _ _ _ _ _ Do eq_refl eq_refl H) as (_ & n0 & Q). discriminate Q.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. reflexivity.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. cbn in Cl'. congruence.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. reflexivity.
  - refine (Set1 _ _ _ H0 Eu' _). intros _ -> <-. reflexivity.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. reflexivity.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. reflexivity.
  - refine (Set1 _ _ _ H1 Eu' _). intros _ -> <-. reflexivity.
Qed.
Theorem r_says_grows (j j' : Jt) f : RDom j -> Step j j' -> Lasting f = true -> rsays j f -> rsays j' f.
Proof.
  intros Do St La X. pose proof (r_px_step j j' St) as Px. pose proof (r_or_step _ _ St) as Om. pose proof (r_closed_stays j j') as Cs.
  assert (P1 : NgxFacts.Onward (X.p_n (jo_px j)) (X.p_n (jo_px j')) /\ XF.COn (X.p_cs (jo_px j)) (X.p_cs (jo_px j')) /\ More (X.p_src (jo_px j)) (X.p_src (jo_px j')) /\ RespOn (X.p_n (jo_px j)) (X.p_n (jo_px j'))).
  { destruct Px as [->|S]; [split; [apply XF.onward_refl|split; [apply XF.con_refl|split; [apply more_refl|apply resp_refl]]]|]. destruct (XF.pstep_onward _ _ _ _ S) as (A & C & M). split; [exact A|]. split; [exact C|]. split; [exact M|].
    destruct (XL.pstep_moves _ _ _ _ S) as [->|Mv]; [apply resp_refl|exact (moves_resp _ _ _ Mv)]. }
  assert (O1 : NgxFacts.Onward (jo_or j) (jo_or j') /\ RespOn (jo_or j) (jo_or j')) by (destruct Om as [->|W]; [split; [apply XF.onward_refl|apply resp_refl]|split; [exact (NR.wide_onward cd2 _ (sized_wide cd2) _ _ W)|exact (wide_respon _ _ W)]]).
  assert (C1 : len (jo_client j) <= len (jo_client j') /\ len (jo_net j) <= len (jo_net j')) by (destruct St; cbn; rewrite ?length_app; lia).
  destruct P1 as (A1 & A2 & A3 & A4), O1 as (B1 & B2), C1 as (C1 & C2). specialize (Cs) with (1 := Do) (2 := St). unfold rsays in *. generalize dependent (jo_px j'). generalize dependent (jo_or j'). generalize dependent (jo_client j'). generalize dependent (jo_net j'). clear St.
  intros r' C2 c' C1 s' Om B1 B2 p' Px Cs A1 A2 A3 A4. set (p := jo_px j) in *. set (s := jo_or j) in *.
  assert (OnN : forall k (g : X.uconn -> nat) n, (forall u u', XF.UOn u u' -> g u <= g u') -> n <= on_conn p k 0 g -> n <= on_conn p' k 0 g).
  { intros k g n Gr L. unfold on_conn in *. destruct (nth_error (X.p_cs p) k) as [u|] eqn:E; [|lia]. destruct (A2 _ _ E) as (u' & -> & U). specialize (Gr _ _ U). lia. }
  assert (OnS : forall k (T : Type) (g : X.uconn -> option T) z, (forall u u', nth_error (X.p_cs p) k = Some u -> nth_error (X.p_cs p') k = Some u' -> XF.UOn u u' -> g u = Some z -> g u' = Some z) -> on_conn p k None g = Some z -> on_conn p' k None g = Some z).
  { intros k T g z Gr L. unfold on_conn in *. destruct (nth_error (X.p_cs p) k) as [u|] eqn:E; [|discriminate L]. destruct (A2 _ _ E) as (u' & E' & U). rewrite E'. exact (Gr _ _ eq_refl E' U L). }
  assert (Wh : forall l l' : list X.att, More l l' -> len (XF.whole_of l) <= len (XF.whole_of l')) by (intros l l' (x & ->); rewrite XF.whole_app, length_app; lia).
  assert (Num : forall n n' i z, RespOn n n' -> option_map D.e_no (nth_error (D.s_resp n) i) = Some z -> option_map D.e_no (nth_error (D.s_resp n') i) = Some z).
  { intros n n' i z R Q. destruct (nth_error (D.s_resp n) i) as [e|] eqn:E; [|discriminate Q]. destruct (ro_each _ _ R _ _ E) as (e' & -> & N & _). cbn in *. congruence. }
  pose proof (more_len _ _ (NgxFacts.on_got _ _ A1)) as G1. pose proof (more_len _ _ (NgxFacts.on_got _ _ B1)) as G2. pose proof (more_len _ _ (NgxFacts.on_wire _ _ A1)) as W1. pose proof (more_len _ _ (NgxFacts.on_wire _ _ B1)) as W2.
  pose proof (ro_long _ _ A4) as T1. pose proof (ro_long _ _ B2) as T2.
  assert (Rds : forall k i a z g fin, g <> SoFar -> on_conn p k None (fun u => rd_at u i) = Some (a, z, g, fin) -> on_conn p' k None (fun u => rd_at u i) = Some (a, z, g, fin)).
  { intros k i a z g fin Ng. apply OnS. intros u u' E E' [_ _ _ _ Ur] Q. unfold rd_at in *. destruct (nth_error (X.u_rd u) i) as [r0|] eqn:Er; [|discriminate Q]. cbn [option_map] in Q. destruct (Ur _ _ Er) as (r1 & Er1 & Rb & Rf & _ & Re). destruct (X.r_end r0) as [e|] eqn:Ee.
    - rewrite Er1. cbn [option_map]. rewrite (Re _ eq_refl), Rb, Rf. exact Q.
    - destruct (X.u_open u) eqn:Op; [injection Q as _ _ <- _; destruct (Ng eq_refl)|]. destruct (Cs _ _ E Op) as (v & Ev & [So Su Sr _ _ _]). rewrite E' in Ev. injection Ev as <-. rewrite Sr, Er. cbn [option_map]. rewrite Ee, Su, So. exact Q. }
  assert (Atts : forall k (T : Type) (g : X.att -> T) i z, on_conn p k None (fun u => option_map g (nth_error (X.u_att u) i)) = Some z -> on_conn p' k None (fun u => option_map g (nth_error (X.u_att u) i)) = Some z).
  { intros k T g i z. apply OnS. intros u u' _ _ [_ _ Ua _ _] Q. destruct (nth_error (X.u_att u) i) as [a0|] eqn:Ea; [|discriminate Q]. rewrite (more_nth _ _ _ _ Ua Ea). exact Q. }
  assert (Fors : forall k i z, on_conn p k None (fun u => option_map X.r_for (nth_error (X.u_rd u) i)) = Some z -> on_conn p' k None (fun u => option_map X.r_for (nth_error (X.u_rd u) i)) = Some z).
  { intros k i z. apply OnS. intros u u' _ _ [_ _ _ _ Ur] Q. destruct (nth_error (X.u_rd u) i) as [r0|] eqn:Er; [|discriminate Q]. destruct (Ur _ _ Er) as (r1 & -> & _ & _ & Rf & _). cbn in *. congruence. }
  assert (Clo : forall k, on_conn p k false (fun u => negb (X.u_open u)) = true -> on_conn p' k false (fun u => negb (X.u_open u)) = true).
  { intros k Q. unfold on_conn in *. destruct (nth_error (X.p_cs p) k) as [u|] eqn:E; [|discriminate Q]. destruct (A2 _ _ E) as (u' & -> & [_ _ _ Uo _]). apply negb_true_iff in Q. rewrite (Uo Q). reflexivity. }
  destruct f as [l n|l n|l n|l n|l n|l n|l i a z g fin|l i a z g fin|l i|l i a z|x i m|x i m|k m n|i k m|i|l]; cbn [Lasting] in La; try discriminate La; cbn [says] in *;
    try (destruct l as [[|[|k]] []]); try (destruct x as [|[|k]]); cbn [gen wrote brought arrived put got gave_for took_for shuts] in *; unfold sent_for in *; try discriminate X; try lia;
    try (exact (more_in _ _ _ A3 X)); try (exact (Num _ _ _ _ A4 X)); try (exact (Num _ _ _ _ B2 X)); try (exact (ro_shut _ _ A4 X)); try (exact (ro_shut _ _ B2 X));
    try (refine (OnN _ _ _ _ X); intros u u' [Ug Uw Ua Uo Ur]; cbn; try exact (more_len _ _ Ug); try exact (more_len _ _ Uw); exact (Wh _ _ Ua)); try exact (Clo _ X); try exact (Fors _ _ _ X); try exact (Atts _ _ _ _ _ X).
  all: assert (Ng : g <> SoFar) by (intros ->; discriminate La).
  - exact (resp_at_on _ _ _ _ _ _ _ A4 Ng X).
  - exact (resp_at_on _ _ _ _ _ _ _ B2 Ng X).
  - exact (lives_req _ _ _ _ _ _ _ _ (NgxFacts.on_lives _ _ A1) Ng X).
  - exact (lives_req _ _ _ _ _ _ _ _ (NgxFacts.on_lives _ _ B1) Ng X).
  - exact (Rds _ _ _ _ _ _ Ng X).
  - exact (Rds _ _ _ _ _ _ Ng X).
Qed.
Lemma r_open_end j k u m r : RDom j -> nth_error (X.p_cs (jo_px j)) k = Some u -> X.u_open u = true -> nth_error (X.u_rd u) m = Some r -> X.r_end r = None -> exists x f c cl, X.p_tx (jo_px j) = Some x /\ X.t_ph x = X.TBody k f c cl /\ S m = len (X.u_rd u).
Proof.
  intros Do Eu Op Er En. pose proof (rd_px _ Do) as R1. destruct (XL.px_runs _ _ _ R1 _ _ Eu) as [A Bb].
  assert (No : ~ XL.Ends (X.u_rd u)) by (intros H; exact (H _ (nth_error_In _ _ Er) En)).
  assert (Dc : X.tx_on (X.p_tx (jo_px j)) = Some k \/ X.tx_on (X.p_tx (jo_px j)) <> Some k) by (destruct (X.tx_on _) as [y|]; [destruct (Nat.eq_dec y k); [left|right]; congruence|right; discriminate]).
  destruct Dc as [T|T]; [|destruct (Bb T) as (B1 & _); destruct (No (proj2 (B1 Op)))]. destruct (X.p_tx (jo_px j)) as [x|] eqn:Et; [|discriminate T]. destruct (A x eq_refl T) as (O1 & _). unfold XL.On in O1. cbn in T. destruct (X.t_ph x) as [|k1 ca|k1 f c cl|k1 cl] eqn:Ph; try discriminate T; injection T as ->.
  - destruct (No (proj2 (proj2 O1))).
  - exists x, f, c, cl. split; [reflexivity|]. split; [exact Ph|]. destruct O1 as (_ & _ & l & r0 & Q & El & _). rewrite Q in *. rewrite length_app, Nat.add_comm. cbn. destruct (Nat.lt_trichotomy m (len l)) as [L|[L|L]]; [|congruence|].
    + rewrite nth_error_app1 in Er by exact L. destruct (El _ (nth_error_In _ _ Er) En).
    + assert (H : m < len (l ++ [r0])) by (apply nth_error_Some; congruence). rewrite length_app in H. cbn in H. lia.
  - destruct (No (proj2 O1)).
Qed.
Theorem r_half_read j u m r : RDom j -> nth_error (X.p_cs (jo_px j)) 0 = Some u -> nth_error (X.u_rd u) m = Some r -> X.r_end r = None -> X.u_used u <= upto (D.s_resp (jo_or j)) (S m).
Proof.
  intros Do. pose proof (rd_run _ Do) as J. revert u m r Do. induction J as [p o Ip Io Co|j j' J IH St]; intros u m r Do Eu Er En; [cbn in Ip; subst p; discriminate Eu|].
  destruct (X.u_open u) eqn:Op.
  - destruct (r_open_end _ _ _ _ _ Do Eu Op Er En) as (x & f & c & cl & Et & Ph & Lm). destruct (r_first j' u Do Eu) as ([_ Pl _] & _). rewrite Et in Pl. unfold Place, X.tx_on in Pl. rewrite Ph in Pl. destruct Pl as (_ & n & _ & N0 & Pl). rewrite <- Lm in Pl. lia.
  - pose proof (rdom_front _ _ J St Do) as D0. assert (Up1 : forall i, i <= len (D.s_resp (jo_or j)) -> upto (D.s_resp (jo_or j')) i = upto (D.s_resp (jo_or j)) i).
    { intros i Li. destruct (r_or_step _ _ St) as [->|W]; [reflexivity|]. destruct (wide_more _ _ W) as (x & ->). exact (upto_more _ _ _ Li). }
    destruct (nth_error (X.p_cs (jo_px j)) 0) as [u0|] eqn:E0.
    + assert (Q : X.u_used u = X.u_used u0 /\ X.u_rd u = X.u_rd u0) by (destruct (X.u_open u0) eqn:O0; [rewrite (r_closing_keeps _ _ _ _ _ D0 St E0 Eu O0 Op); split; reflexivity|destruct (r_closed_stays _ _ _ _ D0 St E0 O0) as (v & Ev & [_ A1 A2 _ _ _]); rewrite Eu in Ev; injection Ev as <-; split; assumption]).
      destruct Q as (Q1 & Q2). rewrite Q2 in Er. pose proof (IH _ _ _ D0 eq_refl Er En) as H. rewrite Q1, Up1; [exact H|]. destruct (r_first j u0 D0 E0) as ([Al _ _] & _). destruct (Al _ _ Er) as (L & _). exact L.
    + exfalso. destruct (r_px_step j j' St) as [Q|S]; [rewrite Q in Eu; congruence|]. destruct (X.p_cs (jo_px j)) as [|v cs] eqn:Ec; [|discriminate E0]. clear St IH D0 Do Up1.
      destruct S; cbn [X.p_cs] in *; subst; try (destruct k; discriminate Eu); try discriminate Eu. injection Eu as <-. discriminate Op.
Qed.

(** ** What was read is of what was written (IV1263) *)
Lemma half_none s2 s1 s : NR.last cd2 s1 s2 -> NR.Closing s -> NR.Frame s2 s -> half s = None.
Proof.
  intros L (oc & C1 & _ & C2 & _ & _ & _ & (e1 & C3) & _) F. destruct (half s) as [(b, e)|] eqn:Hf; [exfalso|reflexivity]. apply (half_on _ _ _ Hf). exists oc. split; [exact C1|]. split; [exact C2|]. exists e1. split; [exact C3|].
  intros w p x ->. destruct L as [sa s3 z hd nine kp bg at0 tb nx out g w0 t ls E F0 h b0 r H|sa v kp bg at0 tb nx out g w0 t ls E F0 h b0 H].
  - destruct (NR.refuses_step _ _ _ _ _ _ H) as (_ & _ & _ & _ & e2 & Q & W). destruct (NR.fr_cur _ _ F _ eq_refl) as (o2 & Q1 & Q2 & _). cbn [D.o_c] in Q2. assert (o2 = oc) as -> by congruence. rewrite Q2 in C3. rewrite C3 in Q. injection Q as <-. cbn in W. destruct W as [W|[W|(w1 & W)]]; discriminate W.
  - destruct (NR.fr_cur _ _ F _ eq_refl) as (o2 & Q1 & Q2 & _). cbn [D.o_c] in Q2. assert (o2 = oc) as -> by congruence. rewrite Q2, H in C3. discriminate C3.
Qed.
(** What the origin says of a request behind a refusal, it said before. *)
Theorem tail_reads j : RDom j -> exists j1 : joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2), Domain cd1 cd2 hostv Cl B j1 /\ D.s_got (jo_or j) = D.s_got (jo_or j1) /\ More (asked (jo_px j1)) (asked (jo_px j)) /\
  (forall i x, req_at cd2 (jo_or j) i = Some x -> req_at cd2 (jo_or j1) i = Some x) /\ (More (D.s_resp (jo_or j1)) (D.s_resp (jo_or j))).
Proof.
  intros [J Rc _]. destruct (joint_split _ _ _ _ _ _ J) as [(j0 & J0 & ->)|(j1 & s2 & J1 & L & T & C & F)].
  - exists j0. split; [split; [exact J0|exact Rc]|]. split; [reflexivity|]. split; [apply more_refl|]. split; [auto|apply more_refl].
  - destruct (onward_px _ _ _ _ _ _ T) as (R1 & M). cbn [jo_px] in R1, M. exists j1. split; [split; [exact J1|exact (R1 Rc)]|]. destruct (NR.last_at _ _ _ L) as (e & o & _ & _ & _ & _ & _ & _ & _ & E4 & _ & _ & _ & _ & E8 & E9 & _).
    pose proof (NR.fr_resp _ _ F) as F1. pose proof (NR.fr_lives _ _ F) as F2. pose proof (NR.fr_got _ _ F) as F3. split; [congruence|]. split; [exact M|]. split; [|rewrite F1, E4; apply more_app].
    intros i x Q. unfold req_at in *. rewrite F2, E8, (half_none _ _ _ L C F) in Q. destruct (nth_error (D.s_lives (jo_or j1)) i); [exact Q|]. destruct (i =? _); discriminate Q.
Qed.
Local Abbreviation jput j := (put (jo_px j) (jo_or j)).
Local Abbreviation jgot j := (got cd1 cd2 (jo_px j) (jo_or j)).
Theorem r_got_req j i a z g fin : RDom j -> jgot j asking i = Some (a, z, g, fin) ->
  exists z', jput j asking i = Some (a, z', Complete, fin) /\ a < z /\ z <= z' /\ z <= len (D.s_got (jo_or j)) /\ (g = Complete -> z = z').
Proof.
  intros Do H. destruct (tail_reads j Do) as (j1 & D1 & Eg & M & Rq & _). cbn [got] in H. apply Rq in H. destruct (got_is_put_req _ _ _ _ _ Ct1 Ct2 Nh Ex j1 _ _ _ _ _ D1 H) as (z' & P & L1 & L2 & L3 & E). exists z'. rewrite Eg. split; [|auto].
  assert (Pu : forall p s, put p s asking i = option_map (fun a0 => (X.a_beg a0, X.a_beg a0 + len (X.a_text a0), Complete, true)) (nth_error (asked p) i)).
  { intros p s. unfold put, asked, on_conn. destruct (X.p_cs p) as [|u cs]; [destruct i; reflexivity|reflexivity]. }
  rewrite Pu in *. destruct (nth_error (asked (jo_px j1)) i) as [a1|] eqn:Ea; [|discriminate P]. rewrite (more_nth _ _ _ _ M Ea). exact P.
Qed.
Theorem r_got_resp j i a z g fin : RDom j -> jgot j answering i = Some (a, z, g, fin) ->
  exists z', jput j answering i = Some (a, z', Complete, fin) /\ a <= z /\ z <= z' /\ z <= used cd1 cd2 (jo_px j) (jo_or j) answering /\ (g = Complete -> z = z').
Proof.
  intros Do H. cbn [got used] in *. unfold on_conn in *. destruct (nth_error (X.p_cs (jo_px j)) 0) as [u|] eqn:Eu; [|discriminate H]. unfold rd_at in H. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate H]. cbn [option_map] in H. injection H as <- <- Hg <-.
  destruct (r_first j u Do Eu) as ([Al _ _] & _). destruct (Al _ _ Er) as (Li & Sb & Fr & _ & Sn). destruct (nth_error (D.s_resp (jo_or j)) i) as [e|] eqn:Ee; [|apply nth_error_None in Ee; lia]. destruct (rd_gave j Do _ _ Ee) as (_ & Fe & Ue & _).
  exists (upto (D.s_resp (jo_or j)) (S i)). split; [cbn [put]; unfold resp_at; rewrite Ee; cbn [option_map]; rewrite Ue, Sb, Fr, Fe; reflexivity|]. rewrite Sb. pose proof (rd_px j Do) as R1.
  destruct (X.r_end r) as [b|] eqn:En.
  - rewrite (Sn _ eq_refl). split; [rewrite (upto_next _ _ _ Ee); lia|]. split; [lia|]. split; [rewrite <- (Sn _ eq_refl); exact (ended_used _ _ _ R1 _ _ Eu _ _ _ Er En)|auto].
  - split; [rewrite <- Sb; exact (began_used _ _ _ R1 _ _ Eu _ _ Er)|]. split; [exact (r_half_read _ _ _ _ Do Eu Er En)|]. split; [lia|]. intros ->. destruct (X.u_open u); discriminate Hg.
Qed.
End PAIR.
