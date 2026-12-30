(** * IV1264, IV1265 (file RefusedLined): nginx before an nginx that refuses
      has no desync, in the sense of SD 2.0

    For each history of the composition in which the origin may refuse a
    request ([Refused.refusing_origin]), in the domain of DELTA-III-B
    ([RefusedFacts.RDom]), and at any place in it, before the refusal, at it,
    or behind it:

    - [refused_lined] (IV1264): the account of it ([RUpto]) is
      [PairLined.Lined].  So the refusal needs no rule of its own: a request
      that was not read to its end, a response to it that is whole, and a
      closed connection are what [Lined] already speaks of;
    - [refused_core], [refused_backed], [refused_safe] (IV1265): the five clauses,
      the eleven points, and no desync in the sense of SD 2.0, with the units
      taken of nothing ([TRUnits.Desync_u]).

    It is about the connection to the origin and the books of the proxy, as
    [PairSafe] is.  Of the client there is no fact.  And a request that is
    refused before the origin was seen to stand in it gives no fact [Got]; see
    docs/iv-xvii.md.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require RoleRun RespHead PassOn.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ReadEnd PairFacts PairCause PairStop PairSD Refused RefusedReads.
From IVPair Require Import PairPlace PairLined PairInst RefusedFacts.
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
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2) Cl).
Local Abbreviation RDom := (RDom cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation rsays := (rsays cd1 cd2 hostv).
Local Abbreviation jput j := (put (jo_px (j : Jt)) (jo_or (j : Jt))).
Local Abbreviation jgot j := (got cd1 cd2 (jo_px (j : Jt)) (jo_or (j : Jt))).
Local Abbreviation r_grows := (r_says_grows cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex).

(** ** In one state *)
Lemma r_put_modelled (j : Jt) l i x : jput j l i = Some x -> modelled l.
Proof. destruct l as [[|[|k]] []]; cbn [put]; intros H; try discriminate H; [left|right; right; exists 0|right; left|right; right; exists (S k)]; reflexivity. Qed.
Lemma r_full j : RDom j -> Full (jo_or j).
Proof.
  intros Do. apply Forall_forall. intros e I. apply In_nth_error in I as (i & E). destruct (rd_gave _ _ _ _ _ Ct1 Ct2 Nh Ex j Do _ _ E) as (_ & _ & _ & a & q & r & _ & _ & _ & _ & ->). unfold O.resp_text, msg_text. discriminate.
Qed.
Lemma r_put_some (j : Jt) l i a z g fin : RDom j -> jput j l i = Some (a, z, g, fin) -> a < z.
Proof.
  intros Do P. pose proof (rd_px _ _ _ _ _ j Do) as R1.
  assert (At : forall k, on_conn (jo_px j) k None (fun u => att_at u i) = Some (a, z, g, fin) -> a < z).
  { intros k Q. unfold on_conn in Q. destruct (nth_error (X.p_cs (jo_px j)) k) as [u|] eqn:Eu; [|discriminate Q]. unfold att_at in Q. destruct (nth_error (X.u_att u) i) as [a1|] eqn:Ea; [|discriminate Q]. injection Q as <- <- _ _.
    destruct (XF.px_request _ _ _ _ _ _ _ R1 Eu Ea) as ((l1 & o & _ & _ & _ & (lo & _ & T)) & _). assert (0 < len (X.a_text a1)); [|lia]. rewrite T. unfold D.zoct, X.up_head, X.PR.request. rewrite length_map, !length_app. cbn. lia. }
  destruct l as [[|[|k]] []]; cbn [put] in P; try discriminate P; [exact (full_span _ _ _ _ _ _ (full_proxy _ _ _ R1) P)|exact (At _ P)|exact (full_span _ _ _ _ _ _ (r_full j Do) P)|exact (At _ P)].
Qed.
Lemma r_later_none (j : Jt) k i : RDom j -> jgot j (Line (Up (S k)) ToClient) i = None.
Proof. intros Do. cbn [got]. unfold on_conn. destruct (nth_error (X.p_cs (jo_px j)) (S k)) as [u|] eqn:Eu; [|reflexivity]. unfold rd_at. rewrite (r_later_unread _ _ _ _ _ j k u Do Eu). destruct i; reflexivity. Qed.
(** What is delivered was written, and what was written was made. *)
Lemma r_sent j : RDom j -> len (D.s_got (jo_or j)) <= wrote (jo_client j) (jo_px j) (jo_or j) asking /\ (forall k, wrote (jo_client j) (jo_px j) (jo_or j) (Line (Up k) ToServer) <= gen (jo_client j) (jo_px j) (jo_or j) (Line (Up k) ToServer)) /\
  arrived (jo_px j) (jo_or j) answering <= wrote (jo_client j) (jo_px j) (jo_or j) answering /\ wrote (jo_client j) (jo_px j) (jo_or j) answering <= gen (jo_client j) (jo_px j) (jo_or j) answering /\ len (D.s_got (X.p_n (jo_px j))) <= len (jo_client j).
Proof.
  intros Do. destruct (joint_order _ _ _ _ _ (RoleRun.fit_nginx_proxy cd1 (zs hostv)) (fit_refusing cd2) (rd_run _ _ _ _ _ _ Do)) as (C1 & C2 & (y & Ey) & ((z0 & Ez) & _)). pose proof (rd_px _ _ _ _ _ j Do) as R1.
  assert (W : forall k, wrote (jo_client j) (jo_px j) (jo_or j) (Line (Up k) ToServer) <= gen (jo_client j) (jo_px j) (jo_or j) (Line (Up k) ToServer)).
  { intros k. assert (Q : wrote (jo_client j) (jo_px j) (jo_or j) (Line (Up k) ToServer) = on_conn (jo_px j) k 0 (fun u => len (X.u_wire u)) /\ gen (jo_client j) (jo_px j) (jo_or j) (Line (Up k) ToServer) = on_conn (jo_px j) k 0 (fun u => len (XF.whole_of (X.u_att u)))) by (destruct k; auto). destruct Q as (-> & ->).
    unfold on_conn. destruct (nth_error (X.p_cs (jo_px j)) k) as [u|] eqn:Eu; [|lia]. destruct (XF.px_wire _ _ _ k u R1 Eu) as (l0 & a & n & Ea & Ew & Ln & _). rewrite Ew, Ea, XF.whole_app, !length_app, length_firstn. change (XF.whole_of [a]) with (X.a_text a ++ []). rewrite app_nil_r. lia. }
  split; [|split; [exact W|split; [|split]]].
  - apply (f_equal (@length Z)) in Ez. rewrite length_app in Ez. unfold D.octz in Ez. rewrite length_map in Ez. apply (f_equal (@length _)) in Ey. rewrite length_app in Ey. change (len (X.up_gives (jo_px j)) = len (jo_net j) + len y) in Ey. cbn [wrote]. unfold X.up_gives, on_conn in *. destruct (X.p_cs (jo_px j)); cbn [nth_error] in *; cbn in *; lia.
  - cbn [arrived wrote]. unfold on_conn. pose proof (refusing_ports _ _ _ _ _ j (rd_run _ _ _ _ _ _ Do)) as C. unfold X.up_covers in C. destruct (X.p_cs (jo_px j)) as [|u cs]; cbn [nth_error]; [lia|]. destruct C as ((z & C) & _). apply (f_equal (@length Z)) in C. rewrite length_app in C. unfold D.octz in C. rewrite length_map in C. lia.
  - cbn [wrote gen]. pose proof (NR.wide_text cd2 _ (sized_wide cd2) _ (proj2 (refusing_roles _ _ _ _ _ j (rd_run _ _ _ _ _ _ Do)))) as T. rewrite T, length_app. lia.
  - destruct C1 as ((z & C1) & _). apply (f_equal (@length Z)) in C1. rewrite length_app in C1. unfold D.octz in C1. rewrite length_map in C1. lia.
Qed.
Lemma r_got_put j l i a z g fin : RDom j -> jgot j l i = Some (a, z, g, fin) -> l = from_client \/ exists z', jput j l i = Some (a, z', Complete, fin) /\ z <= z' /\ rsays j (Written l z) /\ (g = Complete -> z = z').
Proof.
  intros Do G. destruct (r_sent j Do) as (S1 & S2 & S3 & S4 & _). destruct l as [[|[|k]] []]; [auto|discriminate G| | |discriminate G|rewrite (r_later_none j k i Do) in G; discriminate G]; right.
  - destruct (r_got_req _ _ _ _ _ Ct1 Ct2 Nh Ex j _ _ _ _ _ Do G) as (z' & P & _ & L & U & E). exists z'. split; [exact P|]. split; [exact L|]. split; [|exact E]. unfold rsays. cbn [says]. lia.
  - destruct (r_got_resp _ _ _ _ _ Ct1 Ct2 Nh Ex j _ _ _ _ _ Do G) as (z' & P & _ & L & U & E). exists z'. split; [exact P|]. split; [exact L|]. split; [|exact E]. unfold rsays. cbn [says]. refine (Nat.le_trans _ _ _ (Nat.le_trans _ _ _ U _) S3).
    cbn [used arrived]. unfold on_conn. destruct (nth_error (X.p_cs (jo_px j)) 0) as [u|] eqn:Eu; [|lia]. exact (re_used _ _ _ (proj1 (r_first _ _ _ _ _ Ct1 Ct2 Nh Ex j u Do Eu))).
Qed.
Lemma r_arrived_made j l n : RDom j -> rsays j (Arrived l n) -> rsays j (Generated l n).
Proof.
  intros Do. destruct (r_sent j Do) as (S1 & S2 & S3 & S4 & S5). unfold rsays. cbn [says]. destruct l as [[|[|k]] []]; cbn [arrived gen] in *; try lia.
  - specialize (S2 0). cbn [gen] in S2. lia.
  - unfold on_conn at 1. destruct (nth_error (X.p_cs (jo_px j)) (S k)) as [u|] eqn:Eu; [rewrite (r_later_empty _ _ _ _ _ j k u Do Eu)|]; cbn; lia.
Qed.
Lemma r_paired_answer j c i m : RDom j -> rsays j (Paired c i m) -> rsays j (Answer c i m).
Proof.
  intros Do. unfold rsays. cbn [says]. destruct c as [|[|k]]; cbn [took_for gave_for]; [discriminate| |]; unfold on_conn.
  - destruct (nth_error (X.p_cs (jo_px j)) 0) as [u|] eqn:Eu; [|discriminate]. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate]. intros [= <-]. destruct (r_first _ _ _ _ _ Ct1 Ct2 Nh Ex j u Do Eu) as ([Al _ _] & _). destruct (Al _ _ Er) as (Li & _ & _ & -> & _).
    destruct (nth_error (D.s_resp (jo_or j)) i) as [e|] eqn:Ee; [|apply nth_error_None in Ee; lia]. destruct (rd_gave _ _ _ _ _ Ct1 Ct2 Nh Ex j Do _ _ Ee) as (Q & _). cbn [option_map]. rewrite Q. reflexivity.
  - destruct (nth_error (X.p_cs (jo_px j)) (S k)) as [u|] eqn:Eu; [|discriminate]. rewrite (r_later_unread _ _ _ _ _ j k u Do Eu). destruct i; discriminate.
Qed.
(** From the response that the proxy gave, back to the request of its client:
    the request that was sent for it is made of the one that it is given for. *)
Lemma r_chain j i u m n q n' : RDom j -> rsays j (Source i u m) -> rsays j (Answer (Up u) m q) -> rsays j (Behalf u q n) -> rsays j (Answer Down i n') -> n = n'.
Proof.
  intros Do S A Bh A'. unfold rsays in *. cbn [says] in *. pose proof (rd_px _ _ _ _ _ j Do) as R1. destruct (XF.iv_src _ _ (XF.px_inv _ _ _ R1) _ _ _ S) as (e & v & r & a & Ee & Ev & Er & Ea & En).
  destruct u as [|u]; [|rewrite (r_later_unread _ _ _ _ _ j u v Do Ev) in Er; destruct m; discriminate Er]. cbn [gave_for] in *. destruct (r_first _ _ _ _ _ Ct1 Ct2 Nh Ex j v Do Ev) as ([Al _ _] & _). destruct (Al _ _ Er) as (Li & _ & _ & Fo & _). rewrite Fo in Ea.
  destruct (nth_error (D.s_resp (jo_or j)) m) as [g|] eqn:Eg; [|discriminate A]. destruct (rd_gave _ _ _ _ _ Ct1 Ct2 Nh Ex j Do _ _ Eg) as (Ng & _). injection A as <-. rewrite Ng in Bh. unfold sent_for, on_conn in Bh. rewrite Ev, Ea in Bh. rewrite Ee in A'. cbn in *. congruence.
Qed.

(** ** Along a history *)
Lemma r_px_side (j j' : Jt) : Step j j' -> X.p_n (jo_px j') = X.p_n (jo_px j) \/ XL.moves cd1 (X.p_n (jo_px j)) (X.p_n (jo_px j')).
Proof. intros St. destruct (r_px_step _ _ _ _ _ _ St) as [->|S]; [auto|exact (XL.pstep_moves _ _ _ _ S)]. Qed.
Lemma more_long n n' i a z g fin : More (D.s_resp n) (D.s_resp n') -> resp_at n i = Some (a, z, g, fin) -> exists z' g', resp_at n' i = Some (a, z', g', fin) /\ z <= z'.
Proof.
  intros M H. unfold resp_at in *. destruct (nth_error (D.s_resp n) i) as [e|] eqn:E; [|discriminate H]. injection H as <- <- _ <-. rewrite (more_nth _ _ _ _ M E). cbn [option_map]. do 2 eexists. assert (i < len (D.s_resp n)) by (apply nth_error_Some; congruence). destruct M as (x & ->). rewrite !upto_more by lia. split; [reflexivity|apply le_n].
Qed.
Lemma r_put_long (j j' : Jt) l i a z g fin : Step j j' -> jput j l i = Some (a, z, g, fin) -> exists z' g', jput j' l i = Some (a, z', g', fin) /\ z <= z'.
Proof.
  intros St P. destruct l as [[|[|k]] []]; cbn [put] in *; try discriminate P.
  - destruct (r_px_side _ _ St) as [->|Mv]; [eauto|exact (resp_long Cl B _ _ _ _ _ _ _ _ Mv P)].
  - unfold on_conn in *. destruct (nth_error (X.p_cs (jo_px j)) 0) as [u|] eqn:Eu; [|discriminate P]. assert (Cn : XF.COn (X.p_cs (jo_px j)) (X.p_cs (jo_px j'))) by (destruct (r_px_step _ _ _ _ j j' St) as [->|S]; [apply XF.con_refl|exact (proj1 (proj2 (XF.pstep_onward _ _ _ _ S)))]).
    destruct (Cn _ _ Eu) as (u' & -> & [_ _ Ua _ _]). unfold att_at in *. destruct (nth_error (X.u_att u) i) as [a1|] eqn:Ea; [|discriminate P]. rewrite (more_nth _ _ _ _ Ua Ea). eauto.
  - destruct (r_or_step _ _ _ _ _ _ St) as [->|W]; [eauto|exact (more_long _ _ _ _ _ _ _ (wide_more _ _ _ W) P)].
  - unfold on_conn in *. destruct (nth_error (X.p_cs (jo_px j)) (S k)) as [u|] eqn:Eu; [|discriminate P]. assert (Cn : XF.COn (X.p_cs (jo_px j)) (X.p_cs (jo_px j'))) by (destruct (r_px_step _ _ _ _ j j' St) as [->|S]; [apply XF.con_refl|exact (proj1 (proj2 (XF.pstep_onward _ _ _ _ S)))]).
    destruct (Cn _ _ Eu) as (u' & -> & [_ _ Ua _ _]). unfold att_at in *. destruct (nth_error (X.u_att u) i) as [a1|] eqn:Ea; [|discriminate P]. rewrite (more_nth _ _ _ _ Ua Ea). eauto.
Qed.
Lemma r_put_one j l i a z g fin a' z' g' fin' : rsays j (Put l i a z g fin) -> rsays j (Put l i a' z' g' fin') -> a = a' /\ z = z' /\ g = g' /\ fin = fin'.
Proof. unfold rsays. cbn [says]. intros P Q. rewrite P in Q. injection Q as <- <- <- <-. auto. Qed.
Lemma r_spans_apart j l i m a z g fin a' z' g' fin' : RDom j -> modelled l -> i < m -> rsays j (Put l i a z g fin) -> rsays j (Put l m a' z' g' fin') -> z <= a'.
Proof.
  intros Do Ml L X X'. unfold rsays in *. cbn [says] in *.
  assert (Re : forall n, resp_at n i = Some (a, z, g, fin) -> resp_at n m = Some (a', z', g', fin') -> z <= a').
  { intros n Q Q'. unfold resp_at in *. destruct (nth_error (D.s_resp n) i); [|discriminate Q]. destruct (nth_error (D.s_resp n) m); [|discriminate Q']. injection Q as _ <- _ _. injection Q' as <- _ _ _. apply upto_le. lia. }
  destruct Ml as [->|[->|(k & ->)]]; [exact (Re _ X X')|exact (Re _ X X')|]. assert (Pu : forall q : nat, put (jo_px j) (jo_or j) (Line (Up k) ToServer) q = on_conn (jo_px j) k None (fun u => att_at u q)) by (intros q; destruct k; reflexivity). rewrite Pu in X, X'. unfold on_conn in *. destruct (nth_error (X.p_cs (jo_px j)) k) as [u|] eqn:Eu; [|discriminate X]. pose proof (rd_px _ _ _ _ _ j Do) as R1.
  unfold att_at in *. destruct (nth_error (X.u_att u) i) as [a1|] eqn:E1; [|discriminate X]. destruct (nth_error (X.u_att u) m) as [a2|] eqn:E2; [|discriminate X']. injection X as _ <- _ _. injection X' as <- _ _ _.
  rewrite (proj2 (XF.px_request _ _ _ _ _ _ _ R1 Eu E1)), (proj2 (XF.px_request _ _ _ _ _ _ _ R1 Eu E2)), <- (whole_next _ _ _ E1). apply whole_front. lia.
Qed.
Lemma r_shut_quiet (j j' : Jt) l f : RDom j -> Step j j' -> modelled l -> by_writer l f -> rsays j (Shuts l) -> (rsays j' f <-> rsays j f) /\ rsays j' (Shuts l).
Proof.
  intros Do St Ml Bw Sh. split; [|exact (r_grows _ _ (Shuts l) Do St eq_refl Sh)]. unfold rsays in *.
  destruct Ml as [->|[->|(k & ->)]].
  - assert (E : X.p_n (jo_px j') = X.p_n (jo_px j)) by (exact (same_side cd1 _ _ (r_px_side _ _ St) Sh)). destruct Bw as [(n & ->)|[(n & ->)|(i & a & z & g & fin & ->)]]; cbn [says gen wrote put]; rewrite E; reflexivity.
  - assert (E : jo_or j' = jo_or j) by (destruct (r_or_step _ _ _ _ _ _ St) as [E|W]; [exact E|]; cbn [says shuts] in Sh; rewrite (wide_open _ _ _ W) in Sh; discriminate Sh). destruct Bw as [(n & ->)|[(n & ->)|(i & a & z & g & fin & ->)]]; cbn [says gen wrote put]; rewrite E; reflexivity.
  - assert (Sh1 : on_conn (jo_px j) k false (fun u => negb (X.u_open u)) = true) by (destruct k; exact Sh). unfold on_conn in Sh1. destruct (nth_error (X.p_cs (jo_px j)) k) as [u|] eqn:Eu; [|discriminate Sh1]. apply negb_true_iff in Sh1. destruct (r_closed_stays _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ Do St Eu Sh1) as (u' & Eu' & [_ _ _ Sw _ Sa]).
    destruct Bw as [(n & ->)|[(n & ->)|(i & a & z & g & fin & ->)]]; destruct k; cbn [says gen wrote put]; unfold on_conn, att_at; rewrite Eu, Eu', ?Sw, ?Sa; reflexivity.
Qed.

Section HISTORY.
Variables (h : nat -> Jt) (M : nat).
Hypotheses (H : History h M) (Do : RDom (h M)).
Definition RUpto (k : nat) (f : cfact) : Prop := k <= M /\ rsays (h k) f.
Lemma r_step_at k : k < M -> Step (h k) (h (S k)). Proof. destruct H as [_ X]. exact (X k). Qed.
Lemma r_dom_at k : k <= M -> RDom (h k).
Proof.
  intros K. remember (M - k) as d eqn:Ed. revert k K Ed. induction d as [|d IH]; intros k K Ed; [replace k with M by lia; exact Do|]. exact (rdom_front _ _ _ _ _ _ _ (hist_run _ _ _ _ _ _ H k K) (r_step_at k ltac:(lia)) (IH (S k) ltac:(lia) ltac:(lia))).
Qed.
Lemma r_along f i k : Lasting f = true -> i <= k -> k <= M -> rsays (h i) f -> rsays (h k) f.
Proof. intros La L. induction L as [|k L IH]; intros K X; [exact X|]. exact (r_grows _ _ _ (r_dom_at k ltac:(lia)) (r_step_at k ltac:(lia)) La (IH ltac:(lia) X)). Qed.
Lemma r_last_so k f : k <= M -> rsays (h k) f -> Lasting f = true -> rsays (h M) f.
Proof. intros K X La. exact (r_along f k M La K (le_n M) X). Qed.
Lemma r_put_to k k' l i a z g fin : k <= k' -> k' <= M -> rsays (h k) (Put l i a z g fin) -> exists z' g', rsays (h k') (Put l i a z' g' fin) /\ z <= z'.
Proof.
  induction 1 as [|k' L IH]; intros K P; [eauto|]. destruct (IH ltac:(lia) P) as (z1 & g1 & P1 & L1). destruct (r_put_long _ _ _ _ _ _ _ _ (r_step_at k' K) P1) as (z2 & g2 & P2 & L2). exists z2, g2. split; [exact P2|lia].
Qed.
Lemma r_start_one l i k k' a z g fin a' z' g' fin' : k <= M -> k' <= M -> rsays (h k) (Put l i a z g fin) -> rsays (h k') (Put l i a' z' g' fin') -> a' = a /\ fin' = fin.
Proof. intros K K' P P'. destruct (r_put_to k M _ _ _ _ _ _ K (le_n M) P) as (z1 & g1 & P1 & _). destruct (r_put_to k' M _ _ _ _ _ _ K' (le_n M) P') as (z2 & g2 & P2 & _). destruct (r_put_one _ _ _ _ _ _ _ _ _ _ _ P1 P2) as (-> & _ & _ & ->). auto. Qed.
Lemma r_shut_for_ever l f k k' : modelled l -> by_writer l f -> k <= k' -> k' <= M -> rsays (h k) (Shuts l) -> (rsays (h k') f <-> rsays (h k) f) /\ rsays (h k') (Shuts l).
Proof.
  intros Ml Bw L. induction L as [|k' L IH]; intros K Sh; [split; [reflexivity|exact Sh]|]. destruct (IH ltac:(lia) Sh) as (A & Sh'). destruct (r_shut_quiet (h k') (h (S k')) l f (r_dom_at k' ltac:(lia)) (r_step_at k' ltac:(lia)) Ml Bw Sh') as (A' & Sh2). split; [rewrite A'; exact A|exact Sh2].
Qed.
Lemma r_full_all k k' l i a z fin a' z' g' fin' : k <= M -> k' <= M -> rsays (h k) (Put l i a z Complete fin) -> rsays (h k') (Put l i a' z' g' fin') -> z' <= z /\ g' <> GivenUp.
Proof.
  intros K K' P P'. pose proof (r_last_so k _ K P eq_refl) as Pm. destruct (r_put_to k' M _ _ _ _ _ _ K' (le_n M) P') as (z2 & g2 & P2 & L2). destruct (r_put_one _ _ _ _ _ _ _ _ _ _ _ Pm P2) as (_ & <- & _). split; [exact L2|].
  intros ->. pose proof (r_last_so k' _ K' P' eq_refl) as Q. destruct (r_put_one _ _ _ _ _ _ _ _ _ _ _ Pm Q) as (_ & _ & X & _). discriminate X.
Qed.
Lemma r_broke_all k k' l i a z g fin a' z' fin' : Broke (RUpto) k l i a z g fin -> RUpto k' (Put l i a' z' Complete fin') -> ~ RUpto k' (Written l z').
Proof.
  intros ((K & P) & Br) (K' & P') (_ & W'). destruct Br as [->|((_ & Sh) & Br)]; [exact (proj2 (r_full_all k' k _ _ _ _ _ _ _ _ _ K' K P' P) eq_refl)|]. pose proof (r_put_modelled _ _ _ _ P) as Ml.
  destruct (Nat.le_ge_cases k k') as [L|L].
  - assert (Fz : forall f, by_writer l f -> rsays (h k') f -> rsays (h k) f) by (intros f Bw; exact (proj1 (proj1 (r_shut_for_ever l f k k' Ml Bw L K' Sh)))).
    pose proof (Fz (Put l i a' z' Complete fin') ltac:(right; right; eauto 9) P') as Q. destruct (r_put_one _ _ _ _ _ _ _ _ _ _ _ P Q) as (_ & <- & -> & _). destruct Br as [X|Nw]; [discriminate X|]. apply Nw. split; [exact K|]. exact (Fz _ ltac:(right; left; eauto) W').
  - pose proof (r_along (Put l i a' z' Complete fin') k' k eq_refl L K P') as Q. destruct (r_put_one _ _ _ _ _ _ _ _ _ _ _ P Q) as (_ & <- & -> & _). destruct Br as [X|Nw]; [discriminate X|]. apply Nw. split; [exact K|]. exact (r_along (Written l z) k' k eq_refl L K W').
Qed.
Lemma r_client_side k : k < M -> X.p_n (jo_px (h (S k))) = X.p_n (jo_px (h k)) \/ XL.moves cd1 (X.p_n (jo_px (h k))) (X.p_n (jo_px (h (S k)))).
Proof. intros L. exact (r_px_side _ _ (r_step_at k L)). Qed.
Lemma r_client_runs : exists host p, forall k, k <= M -> X.prun cd1 host (p k) /\ X.p_n (jo_px (h k)) = X.p_n (p k).
Proof. exists (zs hostv), (fun k => jo_px (h k)). intros k K. split; [exact (rd_px _ _ _ _ _ _ (r_dom_at k K))|reflexivity]. Qed.

(** IV1264 *)
Theorem refused_lined : Lined RUpto.
Proof.
  constructor.
  - intros k k' l i a z g fin a' z' g' fin' (K & P) (K' & P'). destruct (r_start_one l i k k' _ _ _ _ _ _ _ _ K K' P P') as (-> & ->). auto.
  - intros k k' l i m a z g fin a' z' g' fin' Li (K & P) (K' & P'). destruct (r_put_to k M _ _ _ _ _ _ K (le_n M) P) as (z1 & g1 & P1 & L1). destruct (r_put_to k' M _ _ _ _ _ _ K' (le_n M) P') as (z2 & g2 & P2 & L2).
    pose proof (r_spans_apart (h M) l i m _ _ _ _ _ _ _ _ Do (r_put_modelled _ _ _ _ P) Li P1 P2). lia.
  - intros k l i a z g fin (K & P). exact (r_put_some _ _ _ _ _ _ _ (r_dom_at k K) P).
  - intros k k' l i a z fin a' z' g' fin' (K & P) (K' & P'). exact (r_full_all k k' _ _ _ _ _ _ _ _ _ K K' P P').
  - intros k k' l i a z g fin a' z' fin' Br P'. exact (r_broke_all k k' _ _ _ _ _ _ _ _ _ Br P').
  - intros k l i a z g fin (K & G). destruct (r_got_put (h k) l i a z g fin (r_dom_at k K) G) as [->|(z' & P & L & W & E)]; [left; split; [reflexivity|]; intros k0 i0 a0 z0 g0 f0 (_ & P); discriminate P|]. right. exists z', Complete. split; [split; [exact K|exact P]|]. split; [exact L|]. split; [split; [exact K|exact W]|]. auto.
  - intros k k' l i a z g fin i' a' z' g' fin' Ba (K & G) (K' & G'). destruct (r_got_put (h k) l i a z g fin (r_dom_at k K) G) as [->|(z1 & P & _)]; [|destruct (Ba k i a z1 Complete fin); split; [exact K|exact P]].
    exact (meet_all cd1 (fun n => X.p_n (jo_px (h n))) M Ct1 r_client_side (or_introl r_client_runs) k k' i i' _ _ _ _ _ _ _ _ K K' G G').
  - intros k k' l i a z g fin a' z' g' fin' (K & G) (K' & G'). destruct (r_got_put (h k) l i a z g fin (r_dom_at k K) G) as [->|(z1 & P & _)].
    + exact (proj1 (from_all cd1 (fun n => X.p_n (jo_px (h n))) M Ct1 r_client_side (or_introl r_client_runs) k k' i _ _ _ _ _ _ _ _ K K' G G')).
    + destruct (r_got_put (h k') l i a' z' g' fin' (r_dom_at k' K') G') as [->|(z2 & P' & _)]; [discriminate P|]. symmetry. exact (proj1 (r_start_one l i k k' _ _ _ _ _ _ _ _ K K' P P')).
  - intros k k' c i j j' (K & A) (K' & A'). pose proof (r_last_so k _ K A eq_refl) as X0; clear A; rename X0 into A. pose proof (r_last_so k' _ K' A' eq_refl) as X0; clear A'; rename X0 into A'. unfold rsays in A, A'. cbn [says] in A, A'. congruence.
  - intros k c i a z g fin (K & P). assert (Re : forall s, resp_at s i = Some (a, z, g, fin) -> exists j, option_map D.e_no (nth_error (D.s_resp s) i) = Some j) by (intros s Q; unfold resp_at in Q; destruct (nth_error (D.s_resp s) i); [cbn; eauto|discriminate Q]).
    destruct c as [|[|c]]; [destruct (Re _ P) as (j & E)|destruct (Re _ P) as (j & E)|discriminate P]; exists j; (split; [exact K|exact E]).
  - intros k c i a z g fin (K & G). destruct c as [|c]; [discriminate G|]. assert (G1 : on_conn (jo_px (h k)) c None (fun u => rd_at u i) = Some (a, z, g, fin)) by (destruct c; exact G). unfold on_conn in G1. destruct (nth_error (X.p_cs (jo_px (h k))) c) as [u|] eqn:Eu; [|discriminate G1]. unfold rd_at in G1. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate G1].
    exists (X.r_for r). split; [exact K|]. unfold rsays. cbn [says took_for]. unfold on_conn. rewrite Eu, Er. reflexivity.
  - intros k c i j (K & P). split; [exact K|exact (r_paired_answer _ _ _ _ (r_dom_at k K) P)].
  - intros k k1 k2 k3 i u m j n n' (K & S) (K1 & A) (K2 & Bh) (K3 & A'). pose proof (r_last_so k _ K S eq_refl) as X0; clear S; rename X0 into S. pose proof (r_last_so k1 _ K1 A eq_refl) as X0; clear A; rename X0 into A. pose proof (r_last_so k2 _ K2 Bh eq_refl) as X0; clear Bh; rename X0 into Bh. pose proof (r_last_so k3 _ K3 A' eq_refl) as X0; clear A'; rename X0 into A'.
    exact (r_chain (h M) i u m n j n' Do S A Bh A').
  - intros k l n m (K & W) L. split; [exact K|]. unfold rsays in *. cbn [says] in *. lia.
  - intros k l n (K & A). split; [exact K|exact (r_arrived_made _ _ _ (r_dom_at k K) A)].
Qed.
(** IV1265 *)
Theorem refused_core : TRCommon.Core (Said RUpto). Proof. exact (core_lined _ refused_lined). Qed.
Theorem refused_backed : TRTwice.Backed (Said RUpto) (Did RUpto). Proof. exact (backed_lined _ refused_lined). Qed.
Theorem refused_safe : ~ TRUnits.Desync_u (Did RUpto) (Took_all RUpto) (Unsent_all RUpto). Proof. exact (no_desync_lined _ refused_lined). Qed.
End HISTORY.
End PAIR.
