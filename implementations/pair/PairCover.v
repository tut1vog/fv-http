(** * IV1207 to IV1209 (file PairCover): nothing that a judgement has to see
      is left out (F14, the part of IV)

    [PairLined.no_desync_lined] says that the deeds [PairSD.Did] show no
    desync.  It would also hold if [Did] left deeds out.  DELTA shows that
    what the programs do is in the facts ([PairAll]); here it is shown that
    the facts are in the deeds, and in the claims that the core is about.

    - [Shown]: for each kind of fact, the deeds and the claims that it has to
      give;
    - [all_shown] (IV1209): each fact of a history gives them.

    So, among others: an octet that was written or arrived is in a message
    that was put; a message that is read in part, whole, or was given up is
    got as such; a message that was given up by its writer, or cut by the
    close of the connection, is broken; a response made by the proxy itself
    answers a request, as each response does; what was sent on was sent for
    a request of the client.

    - [response_asked] (IV1208): each response has a request that its server
      had read, in whole or in part.  So of the fact that would make a
      response one to no request, [TRCommon.Stray], there is no case, and
      [k_stray] holds of the pair for a reason, not for want of a rule.  The
      same goes for [Own_ask]: a proxy that sends a request of its own is not
      in the model, and each request it sent has one of the client.

    Some facts have no deed of their own in SD 2.0.  What they mean is shown
    of the deeds and facts that there are:
    - [Quit]: the message is never taken whole, at no later moment, and what
      was taken of it before is told as a part that was not read to its end;
    - [Decided]: its writer put it whole, and to that very end;
    - [Dropped]: only of octets behind all input, which no message had;
    - [Generated]: the octets are in a message that was put, told as soon as
      they are written.  [Delivered]: they were written;
    - [Shuts]: nothing is written after it, and a message that it cuts is
      told as broken;
    - a message of which no octet was written yet has no deed.
    An exit from HTTP, [Exits m true], has no case: the proxy of the model
    refuses 101 ([NgxProxy.PHead]), and CONNECT is outside the domain.  This
    is a bound of the model and not a result.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require TRCommon TRDesync.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxOctets.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require RoleRun RespHead PassOn PairAll PairOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ReadEnd PairFacts PairCause PairStop PairSD.
From IVPair Require Import PairPlace PairLined PairInst.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module RH := DMJoint.RespHead.
Module PA := DMJoint.PairAll.
Module PO2 := DMJoint.PairOctets.
Module SO := DMNginx.NgxOctets.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

(** ** A response has a request *)
(** The numbers that a server put on its responses are of requests that it
    read whole, or that a handler has. *)
Definition Served (n : D.st) : Prop := (forall o, D.s_cur n = Some o -> D.o_left o = false -> D.s_lives n <> []) /\ forall e, In e (D.s_resp n) -> There n (D.e_no e).
Lemma there_on cd n n' i : XL.moves cd n n' -> There n i -> There n' i.
Proof.
  intros M [L|(E & o & Eo & Ho & Lo)]; [left; pose proof (more_len _ _ (moves_lives _ _ _ M)); lia|].
  destruct M as [Sd|h b u A|x u A].
  - destruct Sd; cbn [D.s_cur D.s_lives] in *; try discriminate Eo; try (right; split; [exact E|]; exists o; split; [exact Eo|split; assumption]); injection Eo as <-; cbn [D.o_hand D.o_left] in *; try discriminate Lo; try discriminate Ho; try (right; split; [exact E|]; eexists; split; [reflexivity|]; auto).
    left. cbn [D.s_lives]. rewrite length_app. cbn. lia.
  - destruct A. cbn [D.s_cur D.s_lives] in *. injection Eo as <-. right. split; [exact E|]. eexists. split; [reflexivity|]. auto.
  - destruct A. cbn [D.s_cur D.s_lives] in *. injection Eo as <-. right. split; [exact E|]. eexists. split; [reflexivity|]. auto.
Qed.
Lemma there_at n o : D.s_cur n = Some o -> D.o_hand o = true -> (D.o_left o = false -> D.s_lives n <> []) -> There n (D.now n).
Proof.
  intros Eo Ho L. unfold There, D.now. rewrite Eo. destruct (D.o_left o) eqn:Lo; [right; split; [reflexivity|]; eauto|left]. specialize (L eq_refl). destruct (D.s_lives n); [destruct (L eq_refl)|cbn; lia].
Qed.
Lemma served_moves cd n n' : XL.moves cd n n' -> Served n -> Served n'.
Proof.
  intros M (S1 & S2). assert (Old : forall e, In e (D.s_resp n) -> There n' (D.e_no e)) by (intros e I; exact (there_on _ _ _ _ M (S2 e I))). split.
  - pose proof (moves_lives _ _ _ M) as Mo. assert (Ne : D.s_lives n <> [] -> D.s_lives n' <> []) by (destruct Mo as (x & ->); intros N Q; apply app_eq_nil in Q as (Q & _); exact (N Q)). intros o' Eo' Lo'.
    destruct M as [Sd|h b u A|x u A].
    + destruct Sd; cbn [D.s_cur D.s_lives] in *; try discriminate Eo'; try (injection Eo' as <-; cbn [D.o_left] in Lo'; first [discriminate Lo'|apply (S1 _ eq_refl); exact Lo'|idtac]); try (apply (S1 _ Eo'); exact Lo').
      intros Q. apply app_eq_nil in Q as (_ & Q). discriminate Q.
    + destruct A. cbn [D.s_cur D.s_lives] in *. injection Eo' as <-. exact (S1 _ eq_refl Lo').
    + destruct A. cbn [D.s_cur D.s_lives] in *. injection Eo' as <-. exact (S1 _ eq_refl Lo').
  - intros e I. destruct M as [Sd|h b u A|x u A].
    + assert (Q : D.s_resp n' = D.s_resp n \/ exists o, D.s_cur n = Some o /\ D.o_hand o = true /\ D.s_resp n' = D.s_resp n ++ [D.OutEv (D.now n) false D.s100 D.Whole]) by (destruct Sd; cbn [D.s_resp D.s_cur]; auto; right; eauto).
      destruct Q as [Q|(o & Eo & Ho & Q)]; rewrite Q in I; [exact (Old e I)|]. apply in_app_or in I as [I|[<-|[]]]; [exact (Old e I)|]. exact (there_on _ _ _ _ (XL.MSide _ _ _ Sd) (there_at n o Eo Ho (S1 o Eo))).
    + assert (Q : exists o w, D.s_cur n = Some o /\ D.o_hand o = true /\ D.s_resp n' = D.s_resp n ++ [w] /\ D.e_no w = D.now n) by (destruct A; do 2 eexists; cbn; auto). destruct Q as (o & w & Eo & Ho & Q & Ew). rewrite Q in I. apply in_app_or in I as [I|[<-|[]]]; [exact (Old e I)|].
      rewrite Ew. exact (there_on cd _ _ _ (XL.MAnswer _ _ _ _ _ _ A) (there_at n o Eo Ho (S1 o Eo))).
    + destruct A. cbn [D.s_resp] in *. apply in_app_or in I as [I|[<-|[]]]; [apply Old; apply in_or_app; auto|]. cbn [D.e_no]. exact (Old (D.OutEv n true y D.Open) ltac:(apply in_or_app; right; left; reflexivity)).
Qed.
Lemma served0 : Served D.s0. Proof. split; [discriminate|intros e []]. Qed.
Lemma served_proxy cd host p : X.prun cd host p -> Served (X.p_n p).
Proof. induction 1 as [|p p' _ IH S]; [exact served0|]. destruct (XL.pstep_moves _ _ _ _ S) as [->|M]; [exact IH|exact (served_moves _ _ _ M IH)]. Qed.
Lemma served_origin cd s : O.origin_run cd s -> Served s.
Proof. induction 1 as [|s s' _ IH S]; [exact served0|]. destruct S as [S|h b m r S _ _ _]; [exact (served_moves _ _ _ (XL.MSide _ _ _ S) IH)|exact (served_moves cd _ _ (XL.MAnswer _ _ _ _ _ _ S) IH)]. Qed.
(** Such a request has a place on the connection. *)
Section PLACED.
Variables (cd : D.code) (n : D.st).
Hypothesis Ct : Contracts cd.
Hypothesis R : (exists host p, X.prun cd host p /\ n = X.p_n p) \/ O.origin_run cd n.
Theorem there_read i : There n i -> exists a z g, req_at cd n i = Some (a, z, g, true) /\ a < z.
Proof.
  intros T. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  assert (Sn : Seen V Call Disp PCall KR IR BR CR K0 Expects n) by (destruct R as [(host & p & P & ->)|P]; [exact (proj2 (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host _ P))|exact (reads_as V Call Disp PCall KR IR BR CR K0 Expects _ P)]).
  assert (G : exists a z g fin, req_at (ocd V Call Disp PCall KR IR BR CR K0 Expects) n i = Some (a, z, g, fin)).
  { unfold req_at. destruct T as [L|(-> & o & Eo & Ho & Lo)].
    - destruct (nth_error (D.s_lives n) i) as [l|] eqn:El; [eauto 6|]. apply nth_error_None in El. lia.
    - rewrite (proj2 (nth_error_None _ _) (le_n _)), Nat.eqb_refl. destruct (handed_half V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf n o Sn Eo Lo Ho) as (b & e & ->). eauto 6. }
  destruct G as (a & z & g & fin & G). destruct (starts_where V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf n i a z g fin Sn G) as (_ & _ & L & ->). eauto 6.
Qed.
Theorem read_some i a z g fin : req_at cd n i = Some (a, z, g, fin) -> a < z.
Proof.
  intros G. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  assert (Sn : Seen V Call Disp PCall KR IR BR CR K0 Expects n) by (destruct R as [(host & p & P & ->)|P]; [exact (proj2 (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host _ P))|exact (reads_as V Call Disp PCall KR IR BR CR K0 Expects _ P)]).
  exact (proj1 (proj2 (proj2 (starts_where V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf n i a z g fin Sn G)))).
Qed.
End PLACED.

(** ** Octets that came too late *)
(** What a server reads and throws away came after it had stopped to take
    requests: such an octet lies behind all that it received as input. *)
Definition Behind (n : D.st) : Prop := (0 <= D.lost (D.s_octs n))%Z /\ forall a b, In (D.Lost a b) (D.s_octs n) -> D.k_ling (D.s_ctl n) = true /\ (Z.of_nat (len (D.s_got n)) <= a)%Z.
Lemma behind_moves cd n n' : XL.moves cd n n' -> Behind n -> Behind n'.
Proof.
  intros [S|h b u A|x u A] (P & B); [|destruct A; exact (conj P B)|destruct A; exact (conj P B)]. unfold Behind.
  assert (Ad : forall F G k (g : list Z), (0 <= D.lost F)%Z -> Forall SO.quiet_ev G -> (forall a b, In (D.Lost a b) F -> D.k_ling k = true /\ (Z.of_nat (len g) <= a)%Z) -> (0 <= D.lost (F ++ G))%Z /\ forall a b, In (D.Lost a b) (F ++ G) -> D.k_ling k = true /\ (Z.of_nat (len g) <= a)%Z).
  { intros F G k g P0 Qu B0. rewrite SO.lost_app, (SO.quiet_lost _ Qu), Z.add_0_r. split; [exact P0|]. intros a0 b0 I. exact (B0 a0 b0 (SO.quiet_in _ _ _ _ Qu I)). }
  assert (No : forall F k (g : list Z) k' (g' : list Z), D.k_ling k = false -> (forall a b, In (D.Lost a b) F -> D.k_ling k = true /\ (Z.of_nat (len g) <= a)%Z) -> forall a b, In (D.Lost a b) F -> D.k_ling k' = true /\ (Z.of_nat (len g') <= a)%Z).
  { intros F k g k' g' Q B0 a0 b0 I. destruct (B0 a0 b0 I) as (Q' & _). congruence. }
  destruct S; cbn [D.s_octs D.s_ctl D.s_got] in *; subst; try exact (conj P B); try (split; [exact P|]; refine (No _ _ _ _ _ _ B); reflexivity); try (split; [exact P|]; intros a0 b0 I; destruct (B a0 b0 I) as (Q & L); split; [first [exact Q|reflexivity|destruct h; exact Q|unfold D.final; repeat match goal with |- context [if ?x then _ else _] => destruct x end; exact Q]|exact L]).
  - (* NBody *) apply Ad; [exact P|apply Forall_app; split; [apply SO.quiet_came|apply SO.quiet_took]|]. assert (W : D.k_ling k = false) by (match goal with Z0 : D.at_work _ |- _ => exact (proj2 (proj1 Z0)) end). exact (No _ _ _ _ _ W B).
  - (* NKeep *) apply Ad; [exact P|repeat constructor|]. refine (No _ _ _ _ _ _ B). assumption.
  - (* NKeepLate *) apply Ad; [exact P|repeat constructor|]. refine (No _ _ _ _ _ _ B). assumption.
  - (* NLost *) rewrite SO.lost_app. unfold D.lost at 2. cbn [fold_right]. split; [lia|]. intros a0 b0 I. apply in_app_or in I as [I|[[= <- <-]|[]]]; [exact (B a0 b0 I)|]. split; [assumption|lia].
  - (* NShut *) apply Ad; [exact P|repeat constructor|exact B].
Qed.
Lemma behind0 : Behind D.s0. Proof. split; [reflexivity|intros a b []]. Qed.
Lemma behind_proxy cd host p : X.prun cd host p -> Behind (X.p_n p).
Proof. induction 1 as [|p p' _ IH S]; [exact behind0|]. destruct (XL.pstep_moves _ _ _ _ S) as [->|M]; [exact IH|exact (behind_moves _ _ _ M IH)]. Qed.
Lemma behind_origin cd s : O.origin_run cd s -> Behind s.
Proof. induction 1 as [|s s' _ IH S]; [exact behind0|]. destruct S as [S|h b m r S _ _ _]; [exact (behind_moves _ _ _ (XL.MSide _ _ _ S) IH)|exact (behind_moves cd _ _ (XL.MAnswer _ _ _ _ _ _ S) IH)]. Qed.

(** ** A response that is read has an octet *)
Lemma head_some w hd : X.read_head w = Some hd -> 0 < X.uh_len hd.
Proof.
  unfold X.read_head. fold RH.st_ini. cbv zeta. destruct (X.SL.r_rc (X.SL.parse w 0 RH.st_ini) =? 0)%Z eqn:Rc; [|discriminate]. apply Z.eqb_eq in Rc.
  destruct (X.SL.r_pos (X.SL.parse w 0 RH.st_ini)) as [p|] eqn:Ep; [|discriminate]. assert (Pp : (1 <= p)%Z).
  { unfold X.SL.parse in Rc, Ep. cbn [Z.to_nat skipn] in Rc, Ep. pose proof (X.SL.run_pos 0 w RH.st_ini) as P. destruct (X.SL.run 0 w RH.st_ini) as [k s|k s|s]; cbn in Rc, Ep; try discriminate Rc. injection Ep as <-. lia. }
  destruct (X.SL.r_version _); [|discriminate]. destruct (X.SL.r_start _); [|discriminate]. destruct (X.SL.r_end _); [|discriminate]. destruct (X.read_lines (S (len w)) w p []) as [| |fs n] eqn:El; try discriminate. intros [= <-]. cbn [X.uh_len].
  destruct (RH.lines_more w [] _ _ p [] fs n (le_n _) ltac:(lia) El) as (_ & N). lia.
Qed.
Definition Past (u : X.uconn) : Prop := forall i r, nth_error (X.u_rd u) i = Some r -> X.r_beg r < match X.r_end r with Some e => e | None => X.u_used u end.
Lemma past_snoc u x k : Past u -> X.u_used u <= k -> X.r_beg x < match X.r_end x with Some e => e | None => k end -> forall i r, nth_error (X.u_rd u ++ [x]) i = Some r -> X.r_beg r < match X.r_end r with Some e => e | None => k end.
Proof.
  intros P L Hx i r. destruct (Nat.lt_ge_cases i (len (X.u_rd u))) as [La|La].
  - rewrite nth_error_app1 by exact La. intros I. specialize (P i r I). destruct (X.r_end r); lia.
  - rewrite nth_error_app2 by exact La. destruct (i - len (X.u_rd u)) as [|n]; [|destruct n; discriminate]. intros [= <-]. exact Hx.
Qed.
Lemma past_fin l e k : (forall i r, nth_error l i = Some r -> X.r_beg r < match X.r_end r with Some e => e | None => k end) -> k <= e -> forall i r, nth_error (X.fin_at l e) i = Some r -> X.r_beg r < match X.r_end r with Some e => e | None => e end.
Proof.
  intros H Le i r. destruct (XF.last_split l) as [->|(a & x & ->)]; [destruct i; discriminate|]. rewrite XF.fin_snoc. destruct (Nat.lt_ge_cases i (len a)) as [La|La].
  - rewrite nth_error_app1 by exact La. intros I. specialize (H i r). rewrite nth_error_app1 in H by exact La. specialize (H I). destruct (X.r_end r); lia.
  - rewrite nth_error_app2 by exact La. destruct (i - len a) as [|n]; [|destruct n; discriminate]. intros [= <-]. specialize (H (len a) x). rewrite nth_error_app2, Nat.sub_diag in H by lia. specialize (H eq_refl). cbn. destruct (X.r_end x); cbn; lia.
Qed.
Lemma past_used cd host p : X.prun cd host p -> forall k u, nth_error (X.p_cs p) k = Some u -> Past u.
Proof.
  induction 1 as [|p p' _ IH S]; [intros [|k] u E; discriminate E|].
  assert (St : forall cs k u u', (forall k u, nth_error cs k = Some u -> Past u) -> nth_error cs k = Some u -> (Past u -> Past u') -> forall j v, nth_error (X.setn k u' cs) j = Some v -> Past v).
  { intros cs k u u' A E H j v F. destruct (XF.setn_find _ _ _ _ _ _ E F) as [(_ & ->)|(_ & G)]; [exact (H (A _ _ E))|exact (A _ _ G)]. }
  destruct S; cbn [X.p_cs] in *; try exact IH; try (eapply St; [exact IH|eassumption|]; intros U0; try exact U0).
  - intros k u E. destruct (Nat.lt_ge_cases k (len cs)) as [L|L]; [rewrite nth_error_app1 in E by exact L; exact (IH _ _ E)|]. rewrite nth_error_app2 in E by exact L. destruct (k - len cs) as [|n0]; [|destruct n0; discriminate E]. injection E as <-. intros [|i] r Q; discriminate Q.
  - match goal with Hd : X.read_head _ = Some _ |- _ => pose proof (head_some _ _ Hd) as Pl end. unfold Past. cbn [X.reads X.u_rd X.u_used]. apply (past_snoc u); [exact U0|lia|cbn; lia].
  - match goal with Hd : X.read_head _ = Some _ |- _ => pose proof (head_some _ _ Hd) as Pl end. unfold Past. cbn [X.reads X.u_rd X.u_used]. apply (past_snoc u); [exact U0|lia|cbn; destruct (X.over f); lia].
  - unfold Past. cbn [X.reads X.u_rd X.u_used]. destruct (X.over f'); [apply (past_fin _ _ (X.u_used u)); [exact U0|lia]|]. intros i r I. specialize (U0 i r I). destruct (X.r_end r); lia.
  - unfold Past. cbn [X.closed X.reads X.u_rd X.u_used]. rewrite Nat.add_0_r. apply (past_fin _ _ (X.u_used u)); [exact U0|apply le_n].
  - unfold Past. cbn [X.emptied X.reads X.u_rd X.u_used]. intros i r I. specialize (U0 i r I). destruct (X.r_end r); lia.
Qed.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).

(** ** In one state *)
Lemma got_nonempty (j : Jt) l i a z g fin : Dom j -> jsays j (Got l i a z g fin) -> a < z.
Proof.
  intros Do G. pose proof (dom_runs _ _ _ _ _ j Do) as (R1 & R2). unfold jsays, PairFacts.jsays in G. cbn [says] in G.
  assert (Rd : forall k, on_conn (jo_px j) k None (fun u => rd_at u i) = Some (a, z, g, fin) -> a < z).
  { intros k Q. unfold on_conn in Q. destruct (nth_error (X.p_cs (jo_px j)) k) as [u|] eqn:Eu; [|discriminate Q]. unfold rd_at in Q. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate Q]. injection Q as <- <- _ _. exact (past_used _ _ _ R1 _ _ Eu _ _ Er). }
  destruct l as [[|[|k]] []]; cbn [got] in G; try discriminate G; [|exact (read_some _ _ Ct2 (or_intror R2) _ _ _ _ _ G)|exact (Rd _ G)|exact (Rd _ G)].
  exact (read_some _ _ Ct1 (or_introl (ex_intro _ _ (ex_intro _ _ (conj R1 eq_refl)))) _ _ _ _ _ G).
Qed.
(** IV1208: each response has a request that its server took octets of. *)
Theorem response_asked (j : Jt) c i a z g fin : Dom j -> jsays j (Put (Line c ToClient) i a z g fin) -> exists n q z' g', jsays j (Answer c i n) /\ jsays j (Got (Line c ToServer) n q z' g' true) /\ q < z'.
Proof.
  intros Do P. pose proof (dom_runs _ _ _ _ _ j Do) as (R1 & R2). unfold jsays, PairFacts.jsays in *. cbn [says] in *.
  assert (On : forall cd s, Served s -> (forall i, There s i -> exists a z g, req_at cd s i = Some (a, z, g, true) /\ a < z) -> resp_at s i = Some (a, z, g, fin) -> exists n q z' g', option_map D.e_no (nth_error (D.s_resp s) i) = Some n /\ req_at cd s n = Some (q, z', g', true) /\ q < z').
  { intros cd s (_ & Sv) Rd Q. unfold resp_at in Q. destruct (nth_error (D.s_resp s) i) as [e|] eqn:Ee; [|discriminate Q]. destruct (Rd _ (Sv e (nth_error_In _ _ Ee))) as (q & z' & g' & G & L). exists (D.e_no e), q, z', g'. auto. }
  destruct c as [|[|k]]; cbn [put] in P; try discriminate P.
  - exact (On cd1 _ (served_proxy _ _ _ R1) (there_read _ _ Ct1 (or_introl (ex_intro _ _ (ex_intro _ _ (conj R1 eq_refl))))) P).
  - exact (On cd2 _ (served_origin _ _ R2) (there_read _ _ Ct2 (or_intror R2)) P).
Qed.

Section HISTORY.
Variables (h : nat -> Jt) (M : nat).
Hypotheses (H : History h M) (Do : Dom (h M)).
Local Abbreviation F := (Upto cd1 cd2 hostv h M).
Local Abbreviation Sd := (Said F).
Local Abbreviation Dd := (Did F).
Lemma dom_k k : k <= M -> Dom (h k). Proof. exact (hist_dom _ _ _ _ _ h M H Do k). Qed.

(** ** What each fact has to give *)
Definition Shown (k : nat) (f : cfact) : Prop := match f with
| Put l i a z g fin => forall n, F k (Written l n) -> a < n -> let m := Nat.min n z in a < m /\ exists x, Of F k l i x /\
    Sd (TRCommon.Says (TRCommon.Claim (Some x) l a m TRCommon.Part fin)) /\ Dd (TRDesync.Put l a m TRDesync.Open_) /\
    (g = Complete -> z <= n -> Sd (TRCommon.Says (TRCommon.Claim (Some x) l a z TRCommon.Whole fin)) /\ Dd (TRDesync.Put l a z TRDesync.Over)) /\
    (Broke F k l i a z g fin -> Sd (TRCommon.Says (TRCommon.Claim (Some x) l a m TRCommon.Broken fin)) /\ Dd (TRDesync.Put l a m TRDesync.Cut)) /\
    match ln_way l with
    | ToServer => Dd (TRDesync.Asked (l, a) (xid (ln_conn l) i))
    | ToClient => Dd (TRDesync.Then_ false (l, a) (then_ fin)) /\ (fin = true -> Sd (TRCommon.Exits (l, a) false)) /\
        exists j q, F k (Answer (ln_conn l) i j) /\ Stands F (ln_conn l) j q /\ Sd (TRCommon.Answers (l, a) (Line (ln_conn l) ToServer, q)) /\ Dd (TRDesync.Made_at (l, a) (Line (ln_conn l) ToServer, q)) end
| Got l i a z g fin => a < z /\ Dd (TRDesync.Got l a z (match g with Complete => true | _ => false end)) /\ exists w, Sd (TRCommon.Says (TRCommon.Claim w l a z (read_ext g) fin)) /\
    match ln_way l with
    | ToServer => True
    | ToClient => Dd (TRDesync.Then_ true (l, a) (then_ fin)) /\ exists j, F k (Paired (ln_conn l) i j) /\ w = Some (xid (ln_conn l) j) /\ forall p, a <= p < z -> Dd (TRDesync.Used (l, p) (xid (ln_conn l) j)) end
| Written l n | Arrived l n => l <> from_client -> forall p, p < n -> exists a z, Dd (TRDesync.Put l a z TRDesync.Open_) /\ a <= p < z
| Consumed l p => exists a z v, Dd (TRDesync.Got l a z v) /\ a <= p < z
| Answer c i j => exists a z g fin q, F k (Put (Line c ToClient) i a z g fin) /\ Stands F c j q /\ Sd (TRCommon.Answers (Line c ToClient, a) (Line c ToServer, q)) /\ Dd (TRDesync.Made_at (Line c ToClient, a) (Line c ToServer, q))
| Paired c i j => exists a z g fin, F k (Got (Line c ToClient) i a z g fin) /\ forall p, a <= p < z -> Dd (TRDesync.Used (Line c ToClient, p) (xid c j))
| Behalf u j n => exists a z q, F k (Put (Line (Up u) ToServer) j a z Complete true) /\ Stands F Down n q /\ Sd (TRCommon.Relays (Line (Up u) ToServer, a) (from_client, q)) /\ Dd (TRDesync.Behalf (Line (Up u) ToServer, a) (from_client, q))
| Source i u m => exists n a z g a' z' g' q, F k (Put to_client i a z g true) /\ F k (Put (Line (Up u) ToClient) m a' z' g' true) /\ F k (Answer Down i n) /\ Stands F Down n q /\
    Sd (TRCommon.Relays (to_client, a) (Line (Up u) ToClient, a')) /\ Dd (TRDesync.Passed (to_client, a) (Line (Up u) ToClient, a') (from_client, q))
| SelfMade i => exists n a z q, F k (Put to_client i a z Complete true) /\ F k (Answer Down i n) /\ Stands F Down n q /\ (forall u m, ~ F k (Source i u m)) /\
    Sd (TRCommon.Own (to_client, a)) /\ Sd (TRCommon.Answers (to_client, a) (from_client, q)) /\ Dd (TRDesync.Made_at (to_client, a) (from_client, q))
| Quit l i => (forall k' a z g fin, k <= k' -> F k' (Got l i a z g fin) -> g <> Complete) /\
    forall k' a z g fin, k' <= k -> F k' (Got l i a z g fin) -> g <> Complete /\ Dd (TRDesync.Got l a z false) /\ exists w, Sd (TRCommon.Says (TRCommon.Claim w l a z TRCommon.Part fin))
| Generated l n => l <> from_client -> forall p, p < n -> exists i a z g fin, F k (Put l i a z g fin) /\ a <= p < z
| Delivered l n => l <> from_client -> F k (Written l n)
| Decided l i a z => l <> from_client -> exists fin, F k (Put l i a z Complete fin)
| Dropped l p => ln_way l = ToServer /\ ~ F k (Arrived l (S p))
| Shuts l => forall k' n, k <= k' -> F k' (Written l n) -> F k (Written l n) end.

Lemma answer_place k c i a z g fin : F k (Put (Line c ToClient) i a z g fin) -> exists j q, F k (Answer c i j) /\ Stands F c j q.
Proof. intros (K & P). destruct (response_asked (h k) c i a z g fin (dom_k k K) P) as (n & q & z' & g' & A & G & _). exists n, q. split; [split; [exact K|exact A]|]. exists k, z', g', true. split; [exact K|exact G]. Qed.
Lemma put_answer k c i j : F k (Answer c i j) -> exists a z g fin, F k (Put (Line c ToClient) i a z g fin).
Proof.
  intros (K & A). unfold jsays, PairFacts.jsays in A. cbn [says] in A. destruct c as [|[|c]]; cbn [gave_for] in A; try discriminate A;
    (match type of A with option_map _ (nth_error (D.s_resp ?s) _) = _ => destruct (nth_error (D.s_resp s) i) as [e|] eqn:Ee; [|discriminate A] end; do 4 eexists; split; [exact K|]; unfold jsays, PairFacts.jsays; cbn [says put]; unfold resp_at; rewrite Ee; reflexivity).
Qed.
Lemma made_put k l p : l <> from_client -> k <= M -> p < gen (jo_client (h k)) (jo_px (h k)) (jo_or (h k)) l -> exists i a z g fin, F k (Put l i a z g fin) /\ a <= p < z.
Proof.
  intros Nc K L. destruct (dom_runs _ _ _ _ _ _ (dom_k k K)) as (R1 & _). assert (Ml : modelled l) by (destruct l as [[|[|c]] []]; cbn [gen] in L; try (destruct (Nc eq_refl)); try (exfalso; lia); [left|right; right; exists 0|right; left|right; right; exists (S c)]; reflexivity).
  destruct (PA.put_there cd1 cd2 hostv (h k) l p R1 Ml L) as (i & a & z & g & fin & P & In). exists i, a, z, g, fin. split; [split; [exact K|exact P]|exact In].
Qed.
Lemma brought_written k l n : l <> from_client -> F k (Delivered l n) -> F k (Written l n).
Proof.
  intros Nc (K & A). pose proof (dom_k k K) as Dk. split; [exact K|]. unfold jsays, PairFacts.jsays in *. cbn [says] in *. destruct l as [[|[|c]] w].
  - destruct w; [destruct (Nc eq_refl)|cbn [brought arrived] in A; lia].
  - pose proof (sent_up _ _ _ _ _ Ct1 Ct2 Nh Ex (h k) w Dk) as (_ & U & _). cbv zeta in U. lia.
  - destruct w; cbn [brought arrived] in A; [lia|]. unfold on_conn in A. destruct (nth_error (X.p_cs (jo_px (h k))) (S c)) as [u|] eqn:Eu; [rewrite (later_empty _ _ _ _ _ _ c u Dk Eu) in A; cbn in A|]; lia.
Qed.
Lemma decided_put k l i a z : l <> from_client -> F k (Decided l i a z) -> exists fin, F k (Put l i a z Complete fin).
Proof.
  intros Nc (K & A). pose proof (dom_k k K) as Dk. unfold jsays, PairFacts.jsays in A. cbn [says] in A. destruct l as [[|[|c]] w].
  - destruct w; [destruct (Nc eq_refl)|discriminate A].
  - destruct (decided_right _ _ _ _ _ Ct1 Ct2 Nh Ex (h k) w i a z Dk A) as (fin & P). exists fin. split; [exact K|exact P].
  - exfalso. destruct w; [discriminate A|]. cbn [decided] in A. unfold on_conn in A. destruct (nth_error (X.p_cs (jo_px (h k))) (S c)) as [u|] eqn:Eu; [|discriminate A]. unfold rd_end in A. destruct (dom_runs _ _ _ _ _ _ Dk) as (R1 & _). rewrite (later_unread _ _ _ R1 _ _ Eu (later_empty _ _ _ _ _ _ c u Dk Eu)) in A. destruct i; discriminate A.
Qed.
Lemma dropped_late k l p : F k (Dropped l p) -> ln_way l = ToServer /\ ~ F k (Arrived l (S p)).
Proof.
  intros (K & D). pose proof (dom_k k K) as Dk. destruct (dom_runs _ _ _ _ _ _ Dk) as (R1 & R2).
  assert (G : forall n, Behind n -> lost_at n p = true -> ~ S p <= len (D.s_got n)).
  { intros n (_ & Bh) L. unfold lost_at in L. apply existsb_exists in L as (e & I & L). destruct e; try discriminate L. apply andb_true_iff in L as (L & _). apply Z.leb_le in L. destruct (Bh _ _ I) as (_ & Le). lia. }
  destruct l as [[|[|c]] []]; try (exfalso; exact (PO2.none_lost _ _ _ _ _ Ct1 Ct2 Nh Ex (h k) _ p Dk D)); try discriminate D; (split; [reflexivity|]; intros (_ & A); unfold jsays, PairFacts.jsays in *; cbn [says dropped arrived] in *); [exact (G _ (behind_proxy _ _ _ R1) D A)|exact (G _ (behind_origin _ _ R2) D A)].
Qed.
Lemma shut_written k l k' n : F k (Shuts l) -> k <= k' -> F k' (Written l n) -> F k (Written l n).
Proof.
  intros (K & S) L (K' & W). assert (Ml : modelled l) by (destruct l as [[|[|c]] []]; try discriminate S; [left|right; right; exists 0|right; left|right; right; exists (Datatypes.S c)]; reflexivity). split; [exact K|].
  exact (proj1 (proj1 (shut_for_ever _ _ _ _ _ Ct1 Ct2 Nh Ex h M l (Written l n) k k' H Do Ml ltac:(right; left; eauto) L K' S)) W).
Qed.
Lemma quit_parts k l i : F k (Quit l i) -> (forall k' a z g fin, k <= k' -> F k' (Got l i a z g fin) -> g <> Complete) /\
  forall k' a z g fin, k' <= k -> F k' (Got l i a z g fin) -> g <> Complete /\ Dd (TRDesync.Got l a z false) /\ exists w, Sd (TRCommon.Says (TRCommon.Claim w l a z TRCommon.Part fin)).
Proof.
  intros (K & Q). split.
  - intros k' a z g fin L (K' & G) ->. exact (PA.quit_never_whole _ _ _ _ _ Ct1 Ct2 Nh Ex h M l i k k' a z fin H Do L K' Q G).
  - intros k' a z g fin L G. assert (Ng : g <> Complete).
    { intros ->. destruct G as (K' & G). apply (PA.quit_never_whole _ _ _ _ _ Ct1 Ct2 Nh Ex h M l i k k a z fin H Do (le_n k) K Q). exact (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex h M (Got l i a z Complete fin) k' k H Do eq_refl L K G). }
    pose proof (got_nonempty _ _ _ _ _ _ _ (dom_k k' (proj1 G)) (proj2 G)) as Lz. split; [exact Ng|]. split; [pose proof (D_got F _ _ _ _ _ _ _ G Lz) as X; destruct g; [exact X|destruct (Ng eq_refl)|exact X]|].
    destruct (got_says F (pair_lined _ _ _ _ _ Ct1 Ct2 Nh Ex h M H Do) k' l i a z g fin G Lz) as (w & S). exists w. destruct g; [exact S|destruct (Ng eq_refl)|exact S].
Qed.
Lemma written_put k l n : l <> from_client -> F k (Written l n) -> forall p, p < n -> exists a z, Dd (TRDesync.Put l a z TRDesync.Open_) /\ a <= p < z.
Proof.
  intros Nc (K & W) p L. pose proof (dom_k k K) as Dk. unfold jsays, PairFacts.jsays in W. cbn [says] in W. destruct (dom_runs _ _ _ _ _ _ Dk) as (R1 & R2).
  assert (G : modelled l /\ n <= gen (jo_client (h k)) (jo_px (h k)) (jo_or (h k)) l).
  { assert (Uc : forall c, on_conn (jo_px (h k)) c 0 (fun u => len (X.u_wire u)) <= on_conn (jo_px (h k)) c 0 (fun u => len (XF.whole_of (X.u_att u)))).
    { intros c. unfold on_conn. destruct (nth_error (X.p_cs (jo_px (h k))) c) as [u|] eqn:Eu; [|apply le_n]. destruct (XF.px_wire _ _ _ _ _ R1 Eu) as (l0 & a & q & Ea & Ew & Lq & _). rewrite Ew, Ea, XF.whole_app, !length_app, length_firstn. change (XF.whole_of [a]) with (X.a_text a ++ []). rewrite app_nil_r. lia. }
    destruct l as [[|[|c]] []]; cbn [wrote gen] in *; try (exfalso; lia).
    - destruct (Nc eq_refl).
    - split; [left; reflexivity|]. pose proof (XF.px_text _ _ _ R1) as T. apply (f_equal (@length _)) in T. rewrite length_app in T. lia.
    - split; [right; right; exists 0; reflexivity|]. specialize (Uc 0). lia.
    - split; [right; left; reflexivity|]. pose proof (O.origin_text _ _ R2) as T. apply (f_equal (@length _)) in T. rewrite length_app in T. lia.
    - split; [right; right; exists (S c); reflexivity|]. specialize (Uc (S c)). lia. }
  destruct G as (Ml & G). destruct (PA.put_there cd1 cd2 hostv (h k) l p R1 Ml ltac:(lia)) as (i & a & z & g & fin & P & In). exists a, (Nat.min n z). split; [|lia].
  eapply (D_part F k l i a z g fin); [split; [exact K|exact P]| |lia|lia]. split; [exact K|]. unfold jsays, PairFacts.jsays. cbn [says]. lia.
Qed.
Lemma behalf_place k u j n : F k (Behalf u j n) -> exists a z q, F k (Put (Line (Up u) ToServer) j a z Complete true) /\ Stands F Down n q.
Proof.
  intros (K & Bh). pose proof (dom_k k K) as Dk. destruct (dom_runs _ _ _ _ _ _ Dk) as (R1 & _). unfold jsays, PairFacts.jsays in Bh. cbn [says] in Bh. unfold sent_for, on_conn in Bh. destruct (nth_error (X.p_cs (jo_px (h k))) u) as [v|] eqn:Eu; [|discriminate Bh]. destruct (nth_error (X.u_att v) j) as [a|] eqn:Ea; [|discriminate Bh]. injection Bh as <-.
  destruct (PA.attempts_told cd1 cd2 hostv (h k) u v j a Eu Ea) as (P & _). destruct (XF.px_request _ _ _ _ _ _ _ R1 Eu Ea) as ((l & o & El & _) & _). exists (X.a_beg a), (X.a_beg a + len (X.a_text a)), (first_of cd1 l). split; [split; [exact K|exact P]|].
  exists k, (end_of cd1 l), Complete, true. split; [exact K|]. exact (proj1 (PA.requests_told cd1 cd2 hostv Cl B (h k) (X.a_no a) l (proj1 Dk)) El).
Qed.

(** IV1209 *)
Theorem all_shown k f : F k f -> Shown k f.
Proof.
  intros X. pose proof (proj1 X) as K. pose proof (dom_k k K) as Dk. destruct f as [l n|l n|l n|l n|l p|l p|l i a z g fin|l i a z g fin|l i|l i a z|c i j|c i j|u j n|i u m|i|l]; cbn [Shown].
  - intros Nc p L. apply (made_put k l p Nc K). destruct X as (_ & G). unfold jsays, PairFacts.jsays in G. cbn [says] in G. lia.
  - intros Nc. exact (written_put k l n Nc X).
  - intros Nc. exact (brought_written k l n Nc X).
  - intros Nc p L. destruct X as (_ & A). unfold jsays, PairFacts.jsays in A. cbn [says] in A. destruct l as [[|[|c]] w].
    + destruct w; [destruct (Nc eq_refl)|cbn [arrived] in A; lia].
    + apply (written_put k (Line (Up 0) w) n Nc); [|exact L]. split; [exact K|]. pose proof (sent_up _ _ _ _ _ Ct1 Ct2 Nh Ex (h k) w Dk) as (U1 & U2 & _). unfold jsays, PairFacts.jsays. cbn [says]. cbv zeta in *. lia.
    + exfalso. destruct w; cbn [arrived] in A; [lia|]. unfold on_conn in A. destruct (nth_error (X.p_cs (jo_px (h k))) (S c)) as [u|] eqn:Eu; [rewrite (later_empty _ _ _ _ _ _ c u Dk Eu) in A; cbn in A|]; lia.
  - destruct X as (_ & C). unfold jsays, PairFacts.jsays in C. cbn [says] in C. apply in_msg_is in C as (i & a & z & g & fin & G & L). exists a, z, (match g with Complete => true | _ => false end). split; [|exact L]. eapply (D_got F k l i a z g fin); [split; [exact K|exact G]|lia].
  - exact (dropped_late k l p X).
  - intros n W Ln. set (m := Nat.min n z). pose proof (put_some _ _ _ _ _ _ _ _ _ _ _ _ Dk (proj2 X)) as Lz. assert (Lm : a < m) by lia. split; [exact Lm|]. assert (Wm : F k (Written l m)) by (split; [exact K|]; destruct W as (_ & W); unfold jsays, PairFacts.jsays in *; cbn [says] in *; lia).
    destruct l as [c w]. cbn [ln_way ln_conn].
    assert (Nm : exists x, Of F k (Line c w) i x /\ match w with ToServer => True | ToClient => exists j q, F k (Answer c i j) /\ Stands F c j q end).
    { destruct w; [exists (xid c i); split; [reflexivity|exact Logic.I]|]. destruct (answer_place _ _ _ _ _ _ _ X) as (j & q & A & St). exists (xid c j). split; [exists j; auto|eauto]. }
    destruct Nm as (x & O & An). exists x. split; [exact O|]. split; [eapply S_part; [exact X|exact Wm|exact Lm|lia|exact O]|]. split; [eapply D_part; [exact X|exact Wm|exact Lm|lia]|]. split; [|split].
    + intros -> Le. assert (Wz : F k (Written (Line c w) z)) by (split; [exact K|]; destruct W as (_ & W); unfold jsays, PairFacts.jsays in *; cbn [says] in *; lia). split; [eapply S_whole; eassumption|eapply D_whole; eassumption].
    + intros Br. split; [eapply S_broken; [exact Br|exact Wm|exact Lm|lia|exact O]|eapply D_broken; [exact Br|exact Wm|exact Lm|lia]].
    + destruct w; [eapply D_asked; eassumption|]. split; [eapply D_then; eassumption|]. split; [intros ->; eapply S_over; exact X|]. destruct An as (j & q & A & St). exists j, q. split; [exact A|]. split; [exact St|]. split; [eapply S_answer; eassumption|eapply D_made; eassumption].
  - pose proof (got_nonempty _ _ _ _ _ _ _ Dk (proj2 X)) as Lz. split; [exact Lz|]. split; [exact (D_got F _ _ _ _ _ _ _ X Lz)|]. destruct l as [c []]; cbn [ln_way ln_conn].
    + exists None. split; [eapply S_took; eassumption|exact Logic.I].
    + destruct (li_took _ (pair_lined _ _ _ _ _ Ct1 Ct2 Nh Ex h M H Do) _ _ _ _ _ _ _ X) as (j & Pr). exists (Some (xid c j)). split; [eapply S_read; eassumption|]. split; [eapply D_then_read; eassumption|]. exists j. split; [exact Pr|]. split; [reflexivity|]. intros p L. eapply D_used; eassumption.
  - exact (quit_parts k l i X).
  - intros Nc. exact (decided_put k l i a z Nc X).
  - destruct (put_answer _ _ _ _ X) as (a & z & g & fin & P). destruct (answer_place _ _ _ _ _ _ _ P) as (j' & q & A & St). assert (j' = j) as -> by exact (li_answer _ (pair_lined _ _ _ _ _ Ct1 Ct2 Nh Ex h M H Do) _ _ _ _ _ _ A X).
    exists a, z, g, fin, q. split; [exact P|]. split; [exact St|]. split; [eapply S_answer; eassumption|eapply D_made; eassumption].
  - destruct X as (_ & T). unfold jsays, PairFacts.jsays in T. cbn [says] in T. destruct c as [|c]; [discriminate T|]. cbn [took_for] in T. unfold on_conn in T. destruct (nth_error (X.p_cs (jo_px (h k))) c) as [u|] eqn:Eu; [|discriminate T]. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate T]. injection T as <-.
    destruct (PA.readings_told cd1 cd2 hostv (h k) c u i r Eu Er) as (z & g & G & Pr & _). exists (X.r_beg r), z, g, (X.r_fin r). split; [split; [exact K|exact G]|]. intros p L. eapply (D_used F k (Up c) i _ _ z g _ p); [split; [exact K|exact G]|split; [exact K|exact Pr]|exact L].
  - destruct (behalf_place _ _ _ _ X) as (a & z & q & P & St). exists a, z, q. split; [exact P|]. split; [exact St|]. split; [eapply S_behalf; eassumption|eapply D_behalf; eassumption].
  - destruct (passed_cause _ _ _ _ _ Ct1 Ct2 Nh Ex (h k) i u m Dk (proj2 X)) as (-> & n & [(a & z & a0 & z0 & [_ _ Gc] & _) _ _ (b & y & y1 & g1 & Pr & _) Fo (b' & y' & g & Pd & _)]).
    assert (U : forall f, jsays (h k) f -> F k f) by (intros f Y; split; [exact K|exact Y]). apply U in Gc, Pr, Fo, Pd. assert (St : Stands F Down n a0) by (exists k; eauto). exists n, b', y', g, b, y, Complete, a0. do 4 (split; [assumption|]). split; [eapply S_from; eassumption|]. eapply D_passed; eassumption.
  - destruct (own_cause _ _ _ _ _ Ct1 Ct2 Nh Ex (h k) i Dk (proj2 X)) as (n & b & y & A & P & No). assert (U : forall f, jsays (h k) f -> F k f) by (intros f Y; split; [exact K|exact Y]). apply U in A, P. destruct (answer_place _ _ _ _ _ _ _ P) as (j' & q & A' & St). assert (j' = n) as -> by exact (li_answer _ (pair_lined _ _ _ _ _ Ct1 Ct2 Nh Ex h M H Do) _ _ _ _ _ _ A' A).
    exists n, b, y, q. do 3 (split; [assumption|]). split; [intros u m (_ & Y); exact (No u m Y)|]. split; [eapply S_own; eassumption|]. split; [eapply S_answer; eassumption|eapply D_made; eassumption].
  - intros k' n L W. exact (shut_written k l k' n X L W).
Qed.
End HISTORY.
End PAIR.
