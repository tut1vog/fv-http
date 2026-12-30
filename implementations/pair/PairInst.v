(** * IV1205, IV1206 (file PairInst): the facts of nginx and nginx satisfy
      the conditions of [PairLined.Lined]

    [h] is a history of a client, an nginx that is a proxy, and an nginx
    that is an origin, up to the moment [M], and the last state is in the
    domain ([ReuseAgree.Domain]).  [PairSD.Upto cd1 cd2 hostv h M k f]: at the moment [k],
    the fact [f] is so.

    [pair_lined]: this account is [Lined].  Each field of it is shown here
    from the theorems of DELTA on the composition, but for two, which are on
    the line from the client.  Of its writer nothing is known, and they are
    from [PairPlace].

    No field speaks of a desync, or of what the client meant.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require RoleRun RespHead PassOn.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ReadEnd PairFacts PairCause PairStop PairSD.
From IVPair Require Import PairPlace PairLined.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module XF := DMNgxProxy.NgxProxyFacts.
Module RR := DMJoint.RoleRun.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

(** ** No response is empty *)
Definition Full (s : D.st) : Prop := Forall (fun e => D.e_text e <> []) (D.s_resp s).
Lemma full_moves cd s s' : XL.moves cd s s' -> Full s -> Full s'.
Proof.
  intros M F. unfold Full in *. destruct M as [Sd|h b u A|x u A].
  - destruct Sd; cbn [D.s_resp] in *; try exact F. apply Forall_app. split; [exact F|]. constructor; [discriminate|constructor].
  - destruct A as [s lf kp bg at0 tb nx out g w t k ls E F0 Nh]. cbn [D.s_resp] in *. apply Forall_app. split; [exact F|]. constructor; [|constructor]. cbn. intros Q. apply app_eq_nil in Q as (Q & _). exact (Nh Q).
  - destruct A as [s lf b kp bg at0 tb nx out g w t k ls E F0 n y H]. cbn [D.s_resp] in *. apply Forall_app in F as (F & G). apply Forall_app. split; [exact F|]. inversion G as [|e l N _]; subst. constructor; [|constructor]. cbn in *. intros Q. apply app_eq_nil in Q as (Q & _). exact (N Q).
Qed.
Lemma full_proxy cd host p : X.prun cd host p -> Full (X.p_n p).
Proof. induction 1 as [|p p' _ IH S]; [constructor|]. destruct (XL.pstep_moves _ _ _ _ S) as [->|M]; [exact IH|exact (full_moves _ _ _ M IH)]. Qed.
Lemma full_origin cd s : O.origin_run cd s -> Full s.
Proof. induction 1 as [|s s' _ IH S]; [constructor|]. destruct S as [S|h b m r S _ _ _]; [exact (full_moves _ _ _ (XL.MSide _ _ _ S) IH)|exact (full_moves cd _ _ (XL.MAnswer _ _ _ _ _ _ S) IH)]. Qed.
Lemma full_span s i a z g fin : Full s -> resp_at s i = Some (a, z, g, fin) -> a < z.
Proof.
  intros F H. unfold resp_at in H. destruct (nth_error (D.s_resp s) i) as [e|] eqn:E; [|discriminate H]. injection H as <- <- _ _. rewrite (upto_next _ _ _ E). unfold Full in F. rewrite Forall_forall in F. specialize (F e (nth_error_In _ _ E)). destruct (D.e_text e); [destruct (F eq_refl)|cbn; lia].
Qed.

(** ** The two nginx, as [PairPlace] has them *)
Section READS.
Variables (cd : D.code) (h : nat -> D.st) (M : nat).
Hypothesis Ct : Contracts cd.
Hypothesis Hm : forall k, k < M -> h (S k) = h k \/ XL.moves cd (h k) (h (S k)).
Hypothesis Hs : (exists host p, forall k, k <= M -> X.prun cd host (p k) /\ h k = X.p_n (p k)) \/ forall k, k <= M -> O.origin_run cd (h k).
Theorem meet_all k k' i i' a z g fin a' z' g' fin' : k <= M -> k' <= M -> req_at cd (h k) i = Some (a, z, g, fin) -> req_at cd (h k') i' = Some (a', z', g', fin') -> Nat.max a a' < Nat.min z z' -> i = i' /\ a = a' /\ fin = fin' /\ (g = Complete -> z' <= z).
Proof.
  destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. refine (reads_meet V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf h M _ Hm k k' i i' a z g fin a' z' g' fin').
  intros n L. destruct Hs as [(host & p & P)|P]; [destruct (P n L) as (R & ->); exact (proj2 (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host _ R))|exact (reads_as V Call Disp PCall KR IR BR CR K0 Expects _ (P n L))].
Qed.
Theorem from_all k k' i a z g fin a' z' g' fin' : k <= M -> k' <= M -> req_at cd (h k) i = Some (a, z, g, fin) -> req_at cd (h k') i = Some (a', z', g', fin') -> a = a' /\ fin = fin'.
Proof.
  destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. refine (read_start V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf h M _ Hm k k' i a z g fin a' z' g' fin').
  intros n L. destruct Hs as [(host & p & P)|P]; [destruct (P n L) as (R & ->); exact (proj2 (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host _ R))|exact (reads_as V Call Disp PCall KR IR BR CR K0 Expects _ (P n L))].
Qed.
End READS.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).
Local Abbreviation jput j := (put (jo_px (j : Jt)) (jo_or (j : Jt))).
Local Abbreviation jgot j := (got cd1 cd2 (jo_px (j : Jt)) (jo_or (j : Jt))).
(** ** In one state *)
Lemma no_put_client j i : jput j from_client i = None. Proof. reflexivity. Qed.
Lemma put_modelled j l i x : jput j l i = Some x -> modelled l.
Proof. destruct l as [[|[|k]] []]; cbn [put]; intros H; try discriminate H; [left|right; right; exists 0|right; left|right; right; exists (S k)]; reflexivity. Qed.
Lemma dom_runs j : Dom j -> X.prun cd1 (zs hostv) (jo_px j) /\ O.origin_run cd2 (jo_or j).
Proof. intros Do. exact (roles_run _ _ _ _ _ _ (sized_joined _ _ _ _ _ _ (proj1 Do))). Qed.
Lemma put_some j l i a z g fin : Dom j -> jput j l i = Some (a, z, g, fin) -> a < z.
Proof.
  intros Do P. destruct (dom_runs j Do) as (R1 & R2).
  assert (At : forall k, on_conn (jo_px j) k None (fun u => att_at u i) = Some (a, z, g, fin) -> a < z).
  { intros k Q. unfold on_conn in Q. destruct (nth_error (X.p_cs (jo_px j)) k) as [u|] eqn:Eu; [|discriminate Q]. unfold att_at in Q. destruct (nth_error (X.u_att u) i) as [a1|] eqn:Ea; [|discriminate Q]. injection Q as <- <- _ _.
    destruct (XF.px_request _ _ _ _ _ _ _ R1 Eu Ea) as ((l1 & o & _ & _ & _ & (lo & _ & T)) & _). assert (0 < len (X.a_text a1)); [|lia]. rewrite T. unfold D.zoct, X.up_head, X.PR.request. rewrite length_map, !length_app. cbn. lia. }
  destruct l as [[|[|k]] []]; cbn [put] in P; try discriminate P; [exact (full_span _ _ _ _ _ _ (full_proxy _ _ _ R1) P)|exact (At _ P)|exact (full_span _ _ _ _ _ _ (full_origin _ _ R2) P)|exact (At _ P)].
Qed.
(** To the later connections of the proxy nothing came. *)
Lemma later_empty j k u : Dom j -> nth_error (X.p_cs (jo_px j)) (S k) = Some u -> X.u_got u = [].
Proof.
  intros Do Eu. pose proof (fed _ _ _ _ _ _ (sized_joined _ _ _ _ _ _ (proj1 Do))) as Fd. unfold Fed in Fd. cbn [jo_px jo_or] in Fd. destruct (X.p_cs (jo_px j)) as [|v cs]; [discriminate Eu|]. destruct Fd as (_ & Fo). rewrite Forall_forall in Fo. exact (Fo _ (nth_error_In cs k Eu)).
Qed.
Lemma later_unread cd host p : X.prun cd host p -> forall k u, nth_error (X.p_cs p) k = Some u -> X.u_got u = [] -> X.u_rd u = [].
Proof.
  induction 1 as [|p p' _ IH S]; [intros [|k] u E; discriminate E|].
  assert (St : forall cs k u u', (forall k u, nth_error cs k = Some u -> X.u_got u = [] -> X.u_rd u = []) -> nth_error cs k = Some u -> ((X.u_got u = [] -> X.u_rd u = []) -> X.u_got u' = [] -> X.u_rd u' = []) -> forall j v, nth_error (X.setn k u' cs) j = Some v -> X.u_got v = [] -> X.u_rd v = []).
  { intros cs k u u' A E H j v F. destruct (XF.setn_find _ _ _ _ _ _ E F) as [(_ & ->)|(_ & G)]; [exact (H (A _ _ E))|exact (A _ _ G)]. }
  assert (Hd : forall u h, X.read_head (X.there u) = Some h -> X.u_got u = [] -> False) by (intros u h R G; rewrite (there_nil _ G) in R; discriminate R).
  assert (Fi : forall l m, l = [] -> X.fin_at l m = []) by (intros l m ->; reflexivity).
  destruct S; cbn [X.p_cs] in *; try exact IH; try (eapply St; [exact IH|eassumption|]; cbn [X.asks X.reads X.closed X.emptied X.u_got X.u_rd]; intros U0; try exact U0).
  - intros k u E. destruct (Nat.lt_ge_cases k (len cs)) as [L|L]; [rewrite nth_error_app1 in E by exact L; exact (IH _ _ E)|]. rewrite nth_error_app2 in E by exact L. destruct (k - len cs) as [|n0]; [|destruct n0; discriminate E]. injection E as <-. reflexivity.
  - intros Q. apply app_eq_nil in Q as (_ & Q). contradiction.
  - intros Q. exfalso. eauto.
  - intros Q. exfalso. eauto.
  - intros Q. destruct (X.over f'); [apply Fi|]; auto.
  - intros Q. apply Fi. auto.
Qed.
Lemma later_none j k i : Dom j -> jgot j (Line (Up (S k)) ToClient) i = None.
Proof.
  intros Do. cbn [got]. unfold on_conn. destruct (nth_error (X.p_cs (jo_px j)) (S k)) as [u|] eqn:Eu; [|reflexivity]. unfold rd_at. rewrite (later_unread _ _ _ (proj1 (dom_runs j Do)) _ _ Eu (later_empty j k u Do Eu)). destruct i; reflexivity.
Qed.
(** What a reader took is in a message that was written so far; of the line
    from the client, that is not said. *)
Lemma got_put j l i a z g fin : Dom j -> jgot j l i = Some (a, z, g, fin) -> l = from_client \/ exists z', jput j l i = Some (a, z', Complete, fin) /\ z <= z' /\ jsays j (Written l z) /\ (g = Complete -> z = z').
Proof.
  intros Do G. destruct l as [[|[|k]] []]; [auto|discriminate G| | |discriminate G|rewrite (later_none j k i Do) in G; discriminate G]; right.
  - destruct (got_is_put_req _ _ _ _ _ Ct1 Ct2 Nh Ex j _ _ _ _ _ Do G) as (z' & P & _ & L & U & E). exists z'. split; [exact P|]. split; [exact L|]. split; [|exact E].
    pose proof (sent_up _ _ _ _ _ Ct1 Ct2 Nh Ex j ToServer Do) as (U1 & U2 & _). unfold jsays, PairFacts.jsays. cbn [says arrived] in *. lia.
  - destruct (got_is_put_resp _ _ _ _ _ Ct1 Ct2 Nh Ex j _ _ _ _ _ Do G) as (z' & P & _ & L & U & E). exists z'. split; [exact P|]. split; [exact L|]. split; [|exact E].
    pose proof (sent_up _ _ _ _ _ Ct1 Ct2 Nh Ex j ToClient Do) as (U1 & U2 & _). pose proof (lined_up _ _ _ _ _ Ct1 Ct2 Nh Ex j ToClient Do) as (U0 & _). unfold jsays, PairFacts.jsays. cbn [says] in *. lia.
Qed.
Lemma arrived_made j l n : Dom j -> jsays j (Arrived l n) -> jsays j (Generated l n).
Proof.
  intros Do. unfold jsays, PairFacts.jsays. cbn [says]. destruct l as [[|[|k]] w].
  - destruct w; cbn [arrived gen]; [|lia]. destruct (RR.nginx_nginx _ _ _ _ _ _ (sized_joined _ _ _ _ _ _ (proj1 Do))) as (((z & Ez) & _) & _). cbn [jo_px jo_client] in Ez. apply (f_equal (@length Z)) in Ez. rewrite length_app in Ez. unfold D.octz in Ez. rewrite length_map in Ez. lia.
  - pose proof (sent_up _ _ _ _ _ Ct1 Ct2 Nh Ex j w Do) as (U1 & U2 & U3). cbv zeta in *. lia.
  - destruct w; cbn [arrived gen]; [lia|]. unfold on_conn. destruct (nth_error (X.p_cs (jo_px j)) (S k)) as [u|] eqn:Eu; [rewrite (later_empty j k u Do Eu)|]; cbn; lia.
Qed.
Lemma paired_answer j c i m : Dom j -> jsays j (Paired c i m) -> jsays j (Answer c i m).
Proof.
  intros Do. unfold jsays, PairFacts.jsays. cbn [says]. destruct c as [|[|k]]; cbn [took_for gave_for]; [discriminate| |].
  - unfold on_conn. destruct (nth_error (X.p_cs (jo_px j)) 0) as [u|] eqn:Eu; [|discriminate]. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate]. intros [= <-].
    assert (Q : nth_error (answered (jo_px j)) i = Some r) by (unfold answered; destruct (X.p_cs (jo_px j)); [discriminate Eu|injection Eu as ->; exact Er]).
    destruct (proj2 (response_agree _ _ _ _ _ Ct1 Ct2 Nh Ex j (proj1 Do) (proj2 Do)) i r Q) as (e & Ee & [_ (Sf & Sn) _ _ _]). rewrite Ee. cbn [option_map]. congruence.
  - unfold on_conn. destruct (nth_error (X.p_cs (jo_px j)) (S k)) as [u|] eqn:Eu; [|discriminate]. rewrite (later_unread _ _ _ (proj1 (dom_runs j Do)) _ _ Eu (later_empty j k u Do Eu)). destruct i; discriminate.
Qed.

(** ** Along a history *)
Lemma resp_long cd n n' i a z g fin : XL.moves cd n n' -> resp_at n i = Some (a, z, g, fin) -> exists z' g', resp_at n' i = Some (a, z', g', fin) /\ z <= z'.
Proof.
  intros Mv H. assert (Mo : More (D.s_resp n) (D.s_resp n') -> exists z' g', resp_at n' i = Some (a, z', g', fin) /\ z <= z').
  { intros M. unfold resp_at in *. destruct (nth_error (D.s_resp n) i) as [e|] eqn:E; [|discriminate H]. injection H as <- <- _ <-. rewrite (more_nth _ _ _ _ M E). cbn [option_map]. do 2 eexists. assert (i < len (D.s_resp n)) by (apply nth_error_Some; congruence). destruct M as (x & ->). rewrite !upto_more by lia. split; [reflexivity|apply le_n]. }
  destruct Mv as [Sd|h b u A|x u A]; [apply Mo; destruct Sd; cbn [D.s_resp]; first [apply more_refl|apply more_app]|apply Mo; destruct A; cbn [D.s_resp]; apply more_app|]. clear Mo.
  destruct A as [s lf b kp bg at0 tb nx out gt w t k ls E F n y N]. unfold resp_at in *. cbn [D.s_resp] in *. destruct (Nat.lt_trichotomy i (len E)) as [L|[->|L]].
  - rewrite nth_error_app1 in * by exact L. rewrite !upto_more in * by lia. destruct (nth_error E i); [|discriminate H]. injection H as <- <- _ <-. do 2 eexists. split; [reflexivity|apply le_n].
  - assert (P1 : forall v : D.out_ev, nth_error (E ++ [v]) (len E) = Some v) by (intros v; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity). rewrite (upto_next _ _ _ (P1 _)), (upto_more E) in H by lia. rewrite (upto_next _ _ _ (P1 _)), (upto_more E) by lia. rewrite P1 in *. cbn [option_map D.e_text D.e_final] in *. injection H as <- <- _ <-. do 2 eexists. split; [reflexivity|]. rewrite length_app. lia.
  - rewrite nth_error_app2 in H by lia. destruct (i - len E) as [|[|m]] eqn:Q; [lia|discriminate H|discriminate H].
Qed.
Lemma put_long (j j' : Jt) l i a z g fin : Step j j' -> jput j l i = Some (a, z, g, fin) -> exists z' g', jput j' l i = Some (a, z', g', fin) /\ z <= z'.
Proof.
  intros St P. destruct l as [[|[|k]] []]; cbn [put] in *; try discriminate P.
  - destruct (px_side _ _ _ _ _ _ St) as [->|Mv]; [eauto|exact (resp_long _ _ _ _ _ _ _ _ Mv P)].
  - unfold on_conn in *. destruct (nth_error (X.p_cs (jo_px j)) 0) as [u|] eqn:Eu; [|discriminate P]. assert (Cn : XF.COn (X.p_cs (jo_px j)) (X.p_cs (jo_px j'))) by (destruct (step_px _ _ _ _ j j' St) as [->|S]; [apply XF.con_refl|exact (proj1 (proj2 (XF.pstep_onward _ _ _ _ S)))]).
    destruct (Cn _ _ Eu) as (u' & -> & [_ _ Ua _ _]). unfold att_at in *. destruct (nth_error (X.u_att u) i) as [a1|] eqn:Ea; [|discriminate P]. rewrite (more_nth _ _ _ _ Ua Ea). eauto.
  - destruct (or_moves _ _ _ _ _ _ St) as [->|Mv]; [eauto|exact (resp_long _ _ _ _ _ _ _ _ Mv P)].
  - unfold on_conn in *. destruct (nth_error (X.p_cs (jo_px j)) (S k)) as [u|] eqn:Eu; [|discriminate P]. assert (Cn : XF.COn (X.p_cs (jo_px j)) (X.p_cs (jo_px j'))) by (destruct (step_px _ _ _ _ j j' St) as [->|S]; [apply XF.con_refl|exact (proj1 (proj2 (XF.pstep_onward _ _ _ _ S)))]).
    destruct (Cn _ _ Eu) as (u' & -> & [_ _ Ua _ _]). unfold att_at in *. destruct (nth_error (X.u_att u) i) as [a1|] eqn:Ea; [|discriminate P]. rewrite (more_nth _ _ _ _ Ua Ea). eauto.
Qed.

Section HISTORY.
Variables (h : nat -> Jt) (M : nat).
Hypotheses (H : History h M) (Do : Dom (h M)).
Lemma dom_at k : k <= M -> Dom (h k). Proof. exact (hist_dom _ _ _ _ _ h M H Do k). Qed.
Lemma last_so k f : k <= M -> jsays (h k) f -> Lasting f = true -> jsays (h M) f.
Proof. intros K X La. exact (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex h M f k M H Do La K (le_n M) X). Qed.
Lemma put_to k k' l i a z g fin : k <= k' -> k' <= M -> jsays (h k) (Put l i a z g fin) -> exists z' g', jsays (h k') (Put l i a z' g' fin) /\ z <= z'.
Proof.
  induction 1 as [|k' L IH]; intros K P; [eauto|]. destruct (IH ltac:(lia) P) as (z1 & g1 & P1 & L1). destruct (put_long _ _ _ _ _ _ _ _ (hist_step _ _ _ _ _ h M H k' K) P1) as (z2 & g2 & P2 & L2). exists z2, g2. split; [exact P2|lia].
Qed.
Lemma put_one j l i a z g fin a' z' g' fin' : jsays j (Put l i a z g fin) -> jsays j (Put l i a' z' g' fin') -> a = a' /\ z = z' /\ g = g' /\ fin = fin'.
Proof. unfold jsays, PairFacts.jsays. cbn [says]. intros P Q. rewrite P in Q. injection Q as <- <- <- <-. auto. Qed.
Lemma full_all k k' l i a z fin a' z' g' fin' : k <= M -> k' <= M -> jsays (h k) (Put l i a z Complete fin) -> jsays (h k') (Put l i a' z' g' fin') -> z' <= z /\ g' <> GivenUp.
Proof.
  intros K K' P P'. pose proof (last_so k _ K P eq_refl) as Pm. destruct (put_to k' M _ _ _ _ _ _ K' (le_n M) P') as (z2 & g2 & P2 & L2). destruct (put_one _ _ _ _ _ _ _ _ _ _ _ Pm P2) as (_ & <- & _). split; [exact L2|].
  intros ->. pose proof (last_so k' _ K' P' eq_refl) as Q. destruct (put_one _ _ _ _ _ _ _ _ _ _ _ Pm Q) as (_ & _ & X & _). discriminate X.
Qed.
Lemma broke_all k k' l i a z g fin a' z' fin' : Broke (Upto cd1 cd2 hostv h M) k l i a z g fin -> Upto cd1 cd2 hostv h M k' (Put l i a' z' Complete fin') -> ~ Upto cd1 cd2 hostv h M k' (Written l z').
Proof.
  intros ((K & P) & Br) (K' & P') (_ & W'). destruct Br as [->|((_ & Sh) & Br)]; [exact (proj2 (full_all k' k _ _ _ _ _ _ _ _ _ K' K P' P) eq_refl)|]. pose proof (put_modelled _ _ _ _ P) as Ml.
  destruct (Nat.le_ge_cases k k') as [L|L].
  - assert (Fz : forall f, by_writer l f -> jsays (h k') f -> jsays (h k) f) by (intros f Bw; exact (proj1 (proj1 (shut_for_ever _ _ _ _ _ Ct1 Ct2 Nh Ex h M l f k k' H Do Ml Bw L K' Sh)))).
    pose proof (Fz (Put l i a' z' Complete fin') ltac:(right; right; eauto 9) P') as Q. destruct (put_one _ _ _ _ _ _ _ _ _ _ _ P Q) as (_ & <- & -> & _). destruct Br as [X|Nw]; [discriminate X|]. apply Nw. split; [exact K|]. exact (Fz _ ltac:(right; left; eauto) W').
  - pose proof (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex h M (Put l i a' z' Complete fin') k' k H Do eq_refl L K P') as Q. destruct (put_one _ _ _ _ _ _ _ _ _ _ _ P Q) as (_ & <- & -> & _). destruct Br as [X|Nw]; [discriminate X|]. apply Nw. split; [exact K|]. exact (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex h M (Written l z) k' k H Do eq_refl L K W').
Qed.
Lemma client_side k : k < M -> X.p_n (jo_px (h (S k))) = X.p_n (jo_px (h k)) \/ XL.moves cd1 (X.p_n (jo_px (h k))) (X.p_n (jo_px (h (S k)))).
Proof. intros L. exact (px_side _ _ _ _ _ _ (hist_step _ _ _ _ _ h M H k L)). Qed.
Lemma client_runs : exists host p, forall k, k <= M -> X.prun cd1 host (p k) /\ X.p_n (jo_px (h k)) = X.p_n (p k).
Proof. exists (zs hostv), (fun k => jo_px (h k)). intros k K. split; [exact (proj1 (dom_runs _ (dom_at k K)))|reflexivity]. Qed.

(** IV1206 *)
Theorem pair_lined : Lined (Upto cd1 cd2 hostv h M).
Proof.
  constructor.
  - intros k k' l i a z g fin a' z' g' fin' (K & P) (K' & P'). destruct (start_one _ _ _ _ _ h M l i k k' _ _ _ _ _ _ _ _ H (put_modelled _ _ _ _ P) K K' P P') as (-> & ->). auto.
  - intros k k' l i m a z g fin a' z' g' fin' Li (K & P) (K' & P'). destruct (put_to k M _ _ _ _ _ _ K (le_n M) P) as (z1 & g1 & P1 & L1). destruct (put_to k' M _ _ _ _ _ _ K' (le_n M) P') as (z2 & g2 & P2 & L2).
    pose proof (spans_apart _ _ _ _ _ Ct1 Ct2 Nh Ex (h M) l i m _ _ _ _ _ _ _ _ Do (put_modelled _ _ _ _ P) Li P1 P2). lia.
  - intros k l i a z g fin (K & P). exact (put_some _ _ _ _ _ _ _ (dom_at k K) P).
  - intros k k' l i a z fin a' z' g' fin' (K & P) (K' & P'). exact (full_all k k' _ _ _ _ _ _ _ _ _ K K' P P').
  - intros k k' l i a z g fin a' z' fin' Br P'. exact (broke_all k k' _ _ _ _ _ _ _ _ _ Br P').
  - intros k l i a z g fin (K & G). destruct (got_put (h k) l i a z g fin (dom_at k K) G) as [->|(z' & P & L & W & E)]; [left; split; [reflexivity|]; intros k0 i0 a0 z0 g0 f0 (_ & P); discriminate P|]. right. exists z', Complete. split; [split; [exact K|exact P]|]. split; [exact L|]. split; [split; [exact K|exact W]|]. auto.
  - intros k k' l i a z g fin i' a' z' g' fin' Ba (K & G) (K' & G'). destruct (got_put (h k) l i a z g fin (dom_at k K) G) as [->|(z1 & P & _)]; [|destruct (Ba k i a z1 Complete fin); split; [exact K|exact P]].
    exact (meet_all cd1 (fun n => X.p_n (jo_px (h n))) M Ct1 client_side (or_introl client_runs) k k' i i' _ _ _ _ _ _ _ _ K K' G G').
  - intros k k' l i a z g fin a' z' g' fin' (K & G) (K' & G'). destruct (got_put (h k) l i a z g fin (dom_at k K) G) as [->|(z1 & P & _)].
    + exact (proj1 (from_all cd1 (fun n => X.p_n (jo_px (h n))) M Ct1 client_side (or_introl client_runs) k k' i _ _ _ _ _ _ _ _ K K' G G')).
    + destruct (got_put (h k') l i a' z' g' fin' (dom_at k' K') G') as [->|(z2 & P' & _)]; [discriminate P|]. symmetry. exact (proj1 (start_one _ _ _ _ _ h M l i k k' _ _ _ _ _ _ _ _ H (put_modelled _ _ _ _ P) K K' P P')).
  - intros k k' c i j j' (K & A) (K' & A'). pose proof (last_so k _ K A eq_refl) as X0; clear A; rename X0 into A. pose proof (last_so k' _ K' A' eq_refl) as X0; clear A'; rename X0 into A'. unfold jsays, PairFacts.jsays in A, A'. cbn [says] in A, A'. congruence.
  - intros k c i a z g fin (K & P). assert (Re : forall s, resp_at s i = Some (a, z, g, fin) -> exists j, option_map D.e_no (nth_error (D.s_resp s) i) = Some j) by (intros s Q; unfold resp_at in Q; destruct (nth_error (D.s_resp s) i); [cbn; eauto|discriminate Q]).
    destruct c as [|[|c]]; [destruct (Re _ P) as (j & E)|destruct (Re _ P) as (j & E)|discriminate P]; exists j; (split; [exact K|exact E]).
  - intros k c i a z g fin (K & G). destruct c as [|c]; [discriminate G|]. assert (G1 : on_conn (jo_px (h k)) c None (fun u => rd_at u i) = Some (a, z, g, fin)) by (destruct c; exact G). unfold on_conn in G1. destruct (nth_error (X.p_cs (jo_px (h k))) c) as [u|] eqn:Eu; [|discriminate G1]. unfold rd_at in G1. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate G1].
    exists (X.r_for r). split; [exact K|]. unfold jsays, PairFacts.jsays. cbn [says took_for]. unfold on_conn. rewrite Eu, Er. reflexivity.
  - intros k c i j (K & P). split; [exact K|exact (paired_answer _ _ _ _ (dom_at k K) P)].
  - intros k k1 k2 k3 i u m j n n' (K & S) (K1 & A) (K2 & Bh) (K3 & A'). pose proof (last_so k _ K S eq_refl) as X0; clear S; rename X0 into S. pose proof (last_so k1 _ K1 A eq_refl) as X0; clear A; rename X0 into A. pose proof (last_so k2 _ K2 Bh eq_refl) as X0; clear Bh; rename X0 into Bh. pose proof (last_so k3 _ K3 A' eq_refl) as X0; clear A'; rename X0 into A'.
    destruct (passed_cause _ _ _ _ _ Ct1 Ct2 Nh Ex (h M) i u m Do S) as (-> & n0 & [(a & z & a0 & z0 & [_ Bf _] & _) Ga _ _ Fo _]). unfold jsays, PairFacts.jsays in *. cbn [says] in *. assert (j = m) as -> by congruence. congruence.
  - intros k l n m (K & W) L. split; [exact K|]. unfold jsays, PairFacts.jsays in *. cbn [says] in *. lia.
  - intros k l n (K & A). split; [exact K|exact (arrived_made _ _ _ (dom_at k K) A)].
Qed.
End HISTORY.
End PAIR.
