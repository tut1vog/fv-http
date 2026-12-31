(** * IV1322 (file PartNgx): the connections of nginx + nginx at any moment, as
      executions of the interface of SD 2.1

    The histories are those of [ClientRun.Domain_w].  [OverNgx] had the
    connections that are over.  Here nothing has to be over.

    - [down_so], [up_so]: what the client and the proxy, or the proxy and the
      origin, have done on their connection up to now is as [PartConn.Seen_so]
      asks.  Nothing of it is a premise;
    - [ngx_part] (IV1322): so at every moment there is an execution of
      [TRPart1.PRun] on which is the same, the part of a response that was
      read before its end included, and SD 2.1 finds no desync in it.

    What is a premise is [PartText.Keeps_part]: that the texts keep the
    connection where it was used again.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRRelay TRLinks TRMade1 TRPart1 TRHop QARead HFXInst.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets NgxProxyChunk.
From DMJoint Require Import NgxCorr NgxReadsAs ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD PartRead.
From IVPair Require FrontReads.
From IVDelta Require Import DeltaSerial.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn WholeLined ConnSide PledgeSame OneConn OverConn OverText WholeConn OverNgx PartRun PartSeen PartFull PartText PartConn PartHeld ClientTold.
From IVPair Require PairInst.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Module X := DMNgxProxy.NgxProxy.
Module XO := DMNgxProxy.NgxProxyOctets.

(** The farthest that a message was read, of the moments up to [M]. *)
Lemma farthest (R : nat -> nat -> bool -> Prop) M : (forall k, k <= M -> (exists z f, R k z f) \/ ~ exists z f, R k z f) -> (forall k z f z' f', R k z f -> R k z' f' -> z = z') -> (forall k k' z f z' f', R k z f -> R k' z' f' -> f = f') ->
  exists pa : option (nat * bool), (forall k z f, k <= M -> R k z f -> exists z', z <= z' /\ pa = Some (z', f)) /\ (forall z f, pa = Some (z, f) -> exists k, k <= M /\ R k z f).
Proof.
  intros Dc One Same. induction M as [|M IH].
  - destruct (Dc 0 (le_n _)) as [(z & f & Y)|N].
    + exists (Some (z, f)). split; [|intros z' f' [= <- <-]; eauto]. intros k z' f' K Q. assert (k = 0) as -> by lia. rewrite (One _ _ _ _ _ Q Y), (Same _ _ _ _ _ _ Q Y). eauto.
    + exists None. split; [|discriminate]. intros k z f K Q. assert (k = 0) as -> by lia. destruct N. eauto.
  - destruct IH as (pa & A & B); [intros k K; apply Dc; lia|]. destruct (Dc (S M) (le_n _)) as [(z & f & Y)|N].
    + assert (C : exists z0, z <= z0 /\ (pa = None \/ exists z1 f1, pa = Some (z1, f1) /\ z1 <= z0 /\ f1 = f) /\ (z0 = z \/ pa = Some (z0, f))).
      { destruct pa as [(z1 & f1)|]; [|exists z; auto]. destruct (B _ _ eq_refl) as (k & _ & Q). pose proof (Same _ _ _ _ _ _ Q Y) as ->. destruct (Nat.le_ge_cases z z1); [exists z1|exists z]; (split; [lia|]); (split; [right; exists z1, f; repeat split; lia|]); auto. }
      destruct C as (z0 & L0 & C1 & C2). exists (Some (z0, f)). split.
      * intros k z' f' K Q. rewrite (Same _ _ _ _ _ _ Q Y). exists z0. split; [|reflexivity]. destruct (Nat.eq_dec k (S M)) as [->|Ne]; [rewrite (One _ _ _ _ _ Q Y); exact L0|]. destruct (A k z' f' ltac:(lia) Q) as (z2 & L2 & E). destruct C1 as [C1|(z1 & f1 & C1 & L1 & _)]; [congruence|]. rewrite E in C1. injection C1 as -> _. lia.
      * intros z' f' [= <- <-]. destruct C2 as [->|C2]; [exists (S M); auto|]. destruct (B _ _ C2) as (k & K & Q). exists k. split; [lia|exact Q].
    + exists pa. split; [|intros z f E; destruct (B _ _ E) as (k & K & Q); exists k; split; [lia|exact Q]]. intros k z f K Q. destruct (Nat.eq_dec k (S M)) as [->|Ne]; [destruct N; eauto|]. exact (A k z f ltac:(lia) Q).
Qed.
Lemma grown (t : nat -> nat) M : (forall k, k < M -> t k <= t (S k)) -> forall k, k <= M -> t k <= t M.
Proof. induction M as [|M IH]; intros S0 k K; [replace k with 0 by lia; apply le_n|]. destruct (Nat.eq_dec k (S M)) as [->|N]; [apply le_n|]. pose proof (IH ltac:(intros j J; apply S0; lia) k ltac:(lia)). pose proof (S0 M ltac:(lia)). lia. Qed.

Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Local Abbreviation Dom := (Domain_w cd1 cd2 hostv).
Section HISTORY.
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Dom (h M)).
Local Abbreviation F := (Upto cd1 cd2 hostv (fun k => w_j (h k)) M).
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M).
Local Abbreviation Hj := (wrun_joint c cd1 cd2 hostv h M H).
Local Abbreviation jo := (jo_k c cd1 cd2 hostv h M H).
Local Abbreviation dom := (do_k c cd1 cd2 hostv h M H Do).
Local Abbreviation Rk := (rd_k c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation Lw := (whole_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation J k := (w_j (h k)).
Local Abbreviation says k := (PairFacts.jsays cd1 cd2 hostv (J k)).
Lemma stays k f : k <= M -> says k f -> Lasting f = true -> says M f.
Proof. intros K S0 La. exact (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex (fun k => J k) M f k M Hj Do La K (le_n M) S0). Qed.
Lemma put_below k u i a z g fin : G k (Put (Line u ToClient) i a z g fin) -> exists z' g', says M (Put (Line u ToClient) i a z' g' fin) /\ z <= z'.
Proof.
  intros P. destruct (put_whose c cd1 cd2 hostv h M H _ _ _ _ _ _ _ P) as [((K & Q) & _)|(Q & _)]; [|discriminate Q].
  exact (PairInst.put_to cd1 cd2 hostv Free [] (fun k => J k) M Hj k M _ _ _ _ _ _ K (le_n M) Q).
Qed.
Lemma wrote_now u q : (exists k, G k (Written (Line u ToClient) q)) <-> says M (Written (Line u ToClient) q).
Proof.
  split; [|intros S0; exists M; split; [apply le_n|left; exact S0]]. intros (k & W). destruct (written_whose c cd1 cd2 hostv h M H _ _ _ W) as [((K & Q) & _)|(Q & _)]; [|discriminate Q]. exact (stays k _ K Q eq_refl).
Qed.
Lemma shut_now u : (exists k, G k (Shuts (Line u ToClient))) <-> says M (Shuts (Line u ToClient)).
Proof.
  split; [|intros S0; exists M; split; [apply le_n|left; exact S0]]. intros (k & W). pose proof (proj1 W) as K. destruct (shuts_whose c cd1 cd2 hostv h M _ _ W) as [((_ & Q) & _)|(Q & _)]; [|discriminate Q]. exact (stays k _ K Q eq_refl).
Qed.
(** The end of the server on a connection. *)
Definition srv (k : nat) (u : conn) : D.st := match u with Down => X.p_n (jo_px (J k)) | Up _ => jo_or (J k) end.
Definition cdu (u : conn) : D.code := match u with Down => cd1 | Up _ => cd2 end.
Definition Near (u : conn) : Prop := u = Down \/ u = Up 0.
Local Abbreviation runs k K := (PairInst.dom_runs cd1 cd2 hostv Free [] (J k) (dom k K)).
Lemma srv_held k u : k <= M -> Held_up (srv k u).
Proof. intros K. destruct (runs k K) as (R1 & R2). destruct u; [exact (held_proxy _ _ _ R1)|exact (held_origin _ _ R2)]. Qed.
Lemma srv_grows k u : k <= M -> taken_n (srv k u) <= taken_n (srv M u).
Proof.
  apply (grown (fun k => taken_n (srv k u)) M). intros j K. destruct (runs j ltac:(lia)) as (R1 & R2). unfold srv. destruct (hi_step _ _ _ _ H j K) as [e k' _ _ _|j' S]; [destruct u; apply le_n|]. cbn [w_j].
  destruct S; cbn [jo_px jo_or] in *; try (destruct u; apply le_n); destruct u; try apply le_n; [eapply held_pstep; eassumption|]. apply (held_ostep cd2); [exact R2|]. assumption.
Qed.
Lemma srv_phases u : Phases (srv M u).
Proof. destruct (runs M (le_n M)) as (R1 & R2). destruct u; [exact (FrontReads.phases_proxy _ _ _ R1)|exact (phases_origin _ _ R2)]. Qed.
Lemma srv_half u o : Near u -> D.s_cur (srv M u) = Some o -> D.o_left o = true -> D.o_hand o = true -> half (srv M u) <> None.
Proof.
  intros [-> | ->] Eo Lo Ho.
  - destruct (its_octets _ _ _ _ (jo M (le_n M)) (dom M (le_n M))) as (z0 & Oz). exact (hand_half cd1 (zs hostv) _ _ _ z0 o Ct1 (proj1 (runs M (le_n M))) (its_texts _ _ _ _ (jo M (le_n M))) Oz Eo Lo Ho).
  - destruct (part_handed cd1 cd2 hostv Free [] Ct1 Ct2 Nh (J M) o Do Eo Lo Ho) as (a & q & b & e & _ & _ & Hf & _). cbn [srv]. congruence.
Qed.
Lemma got_srv k u i a z g fin : Near u -> G k (Got (Line u ToServer) i a z g fin) <-> k <= M /\ req_at (cdu u) (srv k u) i = Some (a, z, g, fin).
Proof. intros [-> | ->]; (split; [intros (K & [Q|[]]); auto|intros (K & Q); split; [exact K|left; exact Q]]). Qed.
Lemma end_srv k u i a z : Near u -> G k (Decided (Line u ToServer) i a z) <-> k <= M /\ req_end (cdu u) (srv k u) i = Some (a, z).
Proof. intros [-> | ->]; (split; [intros (K & [Q|[]]); auto|intros (K & Q); split; [exact K|left; exact Q]]). Qed.
Lemma req_fin cd n i a z g fin : req_at cd n i = Some (a, z, g, fin) -> fin = true.
Proof. unfold req_at. destruct (nth_error _ _); [now intros [= _ _ _ <-]|]. destruct (_ =? _); [|discriminate]. destruct (half n) as [(b, e)|]; [now intros [= _ _ _ <-]|discriminate]. Qed.
Lemma srv_firm u : Near u -> Firm G u.
Proof. intros [-> | ->]; [exact (firm_down c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do)|exact (firm_up c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do 0)]. Qed.
Lemma put_srv u i a z g fin : Near u -> says M (Put (Line u ToClient) i a z g fin) <-> resp_at (srv M u) i = Some (a, z, g, fin).
Proof. intros [-> | ->]; reflexivity. Qed.
Lemma srv_rows u : Near u -> forall i e, nth_error (D.s_resp (srv M u)) i = Some e -> D.e_no e = nfin (firstn i (D.s_resp (srv M u))) /\ (D.e_upto e <> D.Whole -> S i = len (D.s_resp (srv M u))).
Proof.
  intros [-> | ->] i e N; cbn [srv] in *.
  - pose proof (rows_proxy _ _ _ (proj1 (runs M (le_n M)))) as [A B]. split; [exact (A _ _ N)|exact (B _ _ N)].
  - destruct (both_inv _ _ _ _ _ Ct1 Ct2 Nh Ex _ (proj1 Do) (proj2 Do)) as ([Gi _ _] & _). set (E := D.s_resp (jo_or (J M))) in *.
    assert (Al : forall l, l <= len E -> nfin (firstn l E) = l).
    { induction l as [|j IH]; intros Li; [reflexivity|]. destruct (nth_error E j) as [x|] eqn:Nx; [|apply nth_error_None in Nx; lia]. rewrite (NgxFacts.firstn_snoc _ _ _ Nx), nfin_app, IH by lia. destruct (Gi _ _ Nx) as (_ & Fe & _). unfold nfin. cbn. rewrite Fe. cbn. lia. }
    destruct (Gi _ _ N) as (No & _ & W & _). split; [rewrite Al by (apply Nat.lt_le_incl, nth_error_Some; congruence); exact No|intros Q; destruct (Q W)].
Qed.
Lemma srv_wire u : Near u -> len (D.s_wire (srv M u)) <= len (NgxFacts.texts (D.s_resp (srv M u))).
Proof.
  destruct (runs M (le_n M)) as (R1 & R2). intros [-> | ->]; cbn [srv]; [rewrite (DMNgxProxy.NgxProxyFacts.px_text _ _ _ R1)|rewrite (NgxOrigin.origin_text _ _ R2)]; rewrite length_app; lia.
Qed.
Lemma side_so u qu m pa : Near u ->
  (forall i a z, (exists k, G k (Put (Line u ToServer) i a z Complete true)) <-> exists q w, nth_error qu i = Some (q, w) /\ a = len (qtext (firstn i qu)) /\ z = a + len w) ->
  (forall j q w, nth_error qu j = Some (q, w) -> exists cl, ReqOctets strict w q cl) ->
  (forall e, In e (D.s_resp (srv M u)) -> Fine (map (@fst request bytes) qu) e) ->
  (forall k i a z fin, G k (Got (Line u ToClient) i a z Complete fin) -> i < m) ->
  (forall i, i < m -> exists k a z fin, G k (Got (Line u ToClient) i a z Complete fin)) ->
  (forall k i a z g f, G k (Got (Line u ToClient) i a z g f) -> a < z -> i < m \/ i = m /\ exists z', z <= z' /\ pa = Some (z', f)) ->
  (forall z f, pa = Some (z, f) -> exists k a g, G k (Got (Line u ToClient) m a z g f) /\ a < z) ->
  Seen_so G u M qu (D.s_resp (srv M u)) (taken_n (srv M u)) (len (D.s_wire (srv M u))) m (D.s_shut (srv M u)) pa.
Proof.
  intros Nu Ask Tex Fi R1 R2 R3 R4. set (E := D.s_resp (srv M u)).
  assert (Tk : forall i, i < taken_n (srv M u) -> exists k a z, (exists fin, G k (Got (Line u ToServer) i a z Complete fin)) \/ G k (Decided (Line u ToServer) i a z)).
  { intros i Li. destruct (taken_req (cdu u) (srv M u) i (srv_phases u) (fun o Eo Lo Ho => srv_half u o Nu Eo Lo Ho) Li) as (a & z & [Q|Q]); exists M, a, z; [left; exists true; apply (got_srv _ _ _ _ _ _ _ Nu); auto|right; apply (end_srv _ _ _ _ _ Nu); auto]. }
  assert (Pt : forall i a z g fin, says M (Put (Line u ToClient) i a z g fin) -> exists e, nth_error E i = Some e /\ a = upto E i /\ z = upto E (S i) /\ g = grade_of (D.e_upto e) /\ fin = D.e_final e).
  { intros i a z g fin P. apply (put_srv _ _ _ _ _ _ Nu) in P. unfold resp_at in P. fold E in P. destruct (nth_error E i) as [e|]; [|discriminate P]. injection P as <- <- <- <-. eauto 6. }
  constructor.
  - exact Ask.
  - exact Tex.
  - destruct (taken_n (srv M u)) as [|n] eqn:En; [lia|]. destruct (Tk n (le_n _)) as (k & a & z & T).
    assert (Pu : exists k2, G k2 (Put (Line u ToServer) n a z Complete true)) by (destruct T as [(fin & Gt)|Dc]; [destruct (fm_read G u (srv_firm u Nu) _ _ _ _ _ _ Gt) as (z' & P1 & _ & _ & Ez); rewrite <- (Ez eq_refl) in P1; eauto|exact (fm_bound G u (srv_firm u Nu) _ _ _ _ Dc)]).
    apply Ask in Pu as (q & w & N & _). apply nth_error_Some. congruence.
  - intros k i a z T. assert (Q : k <= M /\ i < taken_n (srv k u)).
    { destruct T as [(fin & Gt)|Dc]; [apply (got_srv _ _ _ _ _ _ _ Nu) in Gt as (K & Q); pose proof (req_fin _ _ _ _ _ _ _ Q) as ->|apply (end_srv _ _ _ _ _ Nu) in Dc as (K & Q)]; (split; [exact K|eapply req_taken; eauto]). }
    destruct Q as (K & Q). pose proof (srv_grows k u K). lia.
  - exact Tk.
  - intros k i a z g fin P. apply put_below in P as (z' & g' & P & Le). apply Pt in P as (e & N & _ & -> & _). split; [apply nth_error_Some; congruence|exact Le].
  - intros i e N. split; [|split].
    + split; [apply le_n|left]. apply (put_srv _ _ _ _ _ _ Nu). unfold resp_at. fold E. now rewrite N.
    + split; [apply le_n|left]. destruct Nu as [-> | ->]; unfold PairFacts.jsays; cbn [PairFacts.says gave_for]; unfold E in N; cbn [srv] in N; now rewrite N.
    + intros a z g fin P. destruct (put_whose c cd1 cd2 hostv h M H _ _ _ _ _ _ _ P) as [((_ & Q) & _)|(Q & _)]; [|discriminate Q]. apply Pt in Q as (e' & N' & _ & _ & -> & _). rewrite N in N'. now injection N' as <-.
  - intros k i a z fin. apply (last_put c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
  - intros i e N. exact (proj1 (srv_rows u Nu i e N)).
  - intros i e N. exact (proj2 (srv_rows u Nu i e N)).
  - exact Fi.
  - intros e I. exact (hu_for _ (srv_held M u (le_n M)) e I).
  - intros q. rewrite wrote_now. destruct Nu as [-> | ->]; reflexivity.
  - exact (srv_wire u Nu).
  - rewrite shut_now. destruct Nu as [-> | ->]; reflexivity.
  - exact R1.
  - exact R2.
  - exact R3.
  - exact R4.
Qed.

(** ** The client, reading *)
Local Abbreviation K_ k := (w_k (h k)).
Local Abbreviation num k := (len (taken_of (w_t (h k)))).
Lemma client_got k i a z g fin : G k (Got (Line Down ToClient) i a z g fin) -> k <= M /\ took_msg c (w_t (h k)) (K_ k) i a z g fin.
Proof. intros (K & [Q|Q]); [discriminate Q|auto]. Qed.
Lemma client_reads : exists pa, (forall k i a z fin, G k (Got (Line Down ToClient) i a z Complete fin) -> i < num M) /\ (forall i, i < num M -> exists k a z fin, G k (Got (Line Down ToClient) i a z Complete fin)) /\
  (forall k i a z g f, G k (Got (Line Down ToClient) i a z g f) -> a < z -> i < num M \/ i = num M /\ exists z', z <= z' /\ pa = Some (z', f)) /\ (forall z f, pa = Some (z, f) -> exists k a g, G k (Got (Line Down ToClient) (num M) a z g f) /\ a < z).
Proof.
  assert (Up1 : forall k, k <= M -> num k <= num M) by (intros k K; exact (proj1 (goes_on c cd1 cd2 hostv h M H k M K (le_n M)))).
  set (R := fun k z f => num k = num M /\ exists a g, Halfway c (K_ k) a z g f).
  assert (Rg : forall k z f, k <= M -> R k z f -> exists a g, G k (Got (Line Down ToClient) (num M) a z g f) /\ a < z).
  { intros k z f K (En & a & g & Hf). assert (Gt : G k (Got (Line Down ToClient) (num M) a z g f)) by (split; [exact K|right; right; split; [symmetry; exact En|exact Hf]]). exists a, g. split; [exact Gt|]. destruct (got_was_put c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do _ _ _ _ _ _ _ Gt) as (_ & _ & _ & Lz & _). exact Lz. }
  destruct (farthest (fun k z f => k <= M /\ R k z f) M) as (pa & A & B).
  - intros k K. destruct (Nat.eq_dec (num k) (num M)) as [En|Ne]; [|right; intros (z & f & _ & Q & _); contradiction].
    assert (Dn : c_in (K_ k) = [] \/ c_in (K_ k) <> []) by (destruct (c_in (K_ k)); [left; reflexivity|right; discriminate]). destruct Dn as [Z|Ni]; [right; intros (z & f & _ & _ & a & g & Hf); destruct (half_lacks c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do k _ _ _ _ K Hf) as (Q & _); contradiction|].
    destruct (ready_or c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do k K Ni) as [Rd|La]; [right; intros (z & f & _ & _ & a & g & Hf); destruct (half_lacks c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do k _ _ _ _ K Hf) as (_ & La & _); exact (not_both _ _ _ _ _ k Rd La)|].
    destruct (headed_dec (c_in (K_ k))) as [Hd|Nd]; [|right; intros (z & f & _ & _ & a & g & Hf); destruct (half_lacks c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do k _ _ _ _ K Hf) as (_ & _ & Hd & _); contradiction].
    destruct (half_told c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do k K Ni La Hd) as (g & f & Hf). left. exists (len (c_all (K_ k))), f. split; [exact K|]. split; [exact En|]. eauto.
  - intros k z f z' f' (K & _ & a & g & Hf) (_ & _ & a' & g' & Hf'). destruct (half_lacks c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do k _ _ _ _ K Hf) as (_ & _ & _ & _ & ->), (half_lacks c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do k _ _ _ _ K Hf') as (_ & _ & _ & _ & ->). reflexivity.
  - intros k k' z f z' f' (K & Q) (K' & Q'). destruct (Rg _ _ _ K Q) as (a & g & Gt & _), (Rg _ _ _ K' Q') as (a' & g' & Gt' & _).
    destruct (li_got _ Lw _ _ _ _ _ _ _ Gt) as [(X0 & _)|(z1 & g1 & P1 & _)]; [discriminate X0|]. destruct (li_got _ Lw _ _ _ _ _ _ _ Gt') as [(X0 & _)|(z2 & g2 & P2 & _)]; [discriminate X0|]. exact (proj2 (li_start _ Lw _ _ _ _ _ _ _ _ _ _ _ _ P1 P2)).
  - assert (Wh : forall k a z fin, k <= M -> ~ Halfway c (K_ k) a z Complete fin).
    { intros k a z fin K (q & os & v & mi & st & rs & fs & x1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q). destruct Q as [(Q & _)|(Q & _)]; discriminate Q. }
    exists pa. split; [|split; [|split]].
    + intros k i a z fin Gt. apply client_got in Gt as (K & [(_ & j & N)|(_ & Hf)]); [|destruct (Wh k _ _ _ K Hf)]. assert (i < num k) by (apply nth_error_Some; congruence). pose proof (Up1 k K). lia.
    + intros i Li. destruct (nth_error (taken_of (w_t (h M))) i) as [[[[j a] z] fin]|] eqn:N; [|apply nth_error_None in N; lia]. exists M, a, z, fin. split; [apply le_n|]. right. left. split; [reflexivity|]. eauto.
    + intros k i a z g f Gt Lz. apply client_got in Gt as (K & [(_ & j & N)|(-> & Hf)]); [left; assert (i < num k) by (apply nth_error_Some; congruence); pose proof (Up1 k K); lia|]. destruct (Nat.eq_dec (num k) (num M)) as [En|Ne]; [right; split; [exact En|]|left; pose proof (Up1 k K); lia].
      apply (A k z f K). split; [exact K|]. split; [exact En|]. eauto.
    + intros z f E. destruct (B z f E) as (k & K & _ & Q). destruct (Rg _ _ _ K Q) as (a & g & Gt). eauto.
Qed.
Lemma down_so : exists m pa, let qu := map (fun x => (asked_at x, text_at x)) (starts_of (w_t (h M))) in Seen_so G Down M qu (gave_on _ _ _ Down (h M)) (taken_n (srv M Down)) (len (D.s_wire (srv M Down))) m (D.s_shut (srv M Down)) pa.
Proof.
  destruct client_reads as (pa & R1 & R2 & R3 & R4). exists (num M), pa. intros qu. set (st := starts_of (w_t (h M))) in *. pose proof (jn_own _ _ _ _ (jo M (le_n M))) as Ow.
  assert (Pl : forall i, len (concat (map text_at (firstn i st))) = len (qtext (firstn i qu))) by (intros i; unfold qtext, qu; now rewrite firstn_map, map_map).
  apply (side_so Down qu (num M) pa (or_introl eq_refl)); try assumption.
  - intros i a z. split.
    + intros (k & P). destruct (put_whose c cd1 cd2 hostv h M H _ _ _ _ _ _ _ P) as [(_ & Q)|(_ & _ & _ & _ & x & N & -> & ->)]; [destruct (Q eq_refl)|]. exists (asked_at x), (text_at x). fold st in N. unfold qu at 1. rewrite nth_error_map, N. split; [reflexivity|]. split; [|reflexivity]. rewrite (ow_place _ _ Ow _ _ N). apply Pl.
    + intros (q & w & N & -> & ->). unfold qu in N. rewrite nth_error_map in N. destruct (nth_error st i) as [x|] eqn:Nx; [|discriminate N]. injection N as <- <-. exists M. pose proof (ow_place _ _ Ow _ _ Nx) as Qp. fold st in Qp. rewrite <- Pl, <- Qp. exact (put_client c cd1 cd2 hostv h M M i x (le_n M) Nx).
  - intros j q w N. unfold qu in N. rewrite nth_error_map in N. destruct (nth_error st j) as [x|] eqn:Nx; [|discriminate N]. injection N as <- <-. pose proof (ow_text _ _ Ow) as T. rewrite Forall_forall in T. exact (T _ (nth_error_In _ _ Nx)).
  - intros e I. apply In_nth_error in I as (i & N). unfold qu. rewrite map_map. pose proof (rr_fine _ _ _ (Rk M (le_n M)) i e N) as Q. rewrite <- (ow_sent _ _ Ow) in Q. exact Q.
Qed.

(** ** The proxy, reading *)
Lemma proxy_got k i a z g fin : G k (Got (Line (Up 0) ToClient) i a z g fin) <-> k <= M /\ exists u r, nth_error (X.p_cs (jo_px (J k))) 0 = Some u /\ nth_error (X.u_rd u) i = Some r /\ a = X.r_beg r /\ z = XO.rd_to u r /\ fin = X.r_fin r /\ (g = Complete <-> X.r_end r <> None) /\ (g <> Complete -> g = if X.u_open u then SoFar else GivenUp).
Proof.
  split.
  - intros (K & [Q|[]]). split; [exact K|]. unfold PairFacts.jsays in Q. cbn [PairFacts.says got] in Q. unfold on_conn, rd_at in Q. destruct (nth_error (X.p_cs (jo_px (J k))) 0) as [u|]; [|discriminate Q]. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate Q]. exists u, r. split; [reflexivity|]. split; [exact Er|]. injection Q as <- <- <- <-. unfold XO.rd_to.
    destruct (X.r_end r); [|destruct (X.u_open u)]; repeat split; intros; congruence.
  - intros (K & u & r & Eu & Er & -> & -> & -> & Ec & Eg). split; [exact K|left]. unfold PairFacts.jsays. cbn [PairFacts.says got]. unfold on_conn, rd_at, XO.rd_to in *. rewrite Eu, Er. cbn [option_map]. destruct (X.r_end r) as [e|]; [rewrite (proj2 Ec ltac:(discriminate)); reflexivity|]. rewrite Eg; [reflexivity|]. intros Q. apply (proj1 Ec Q). reflexivity.
Qed.
Lemma proxy_reads : exists m pa, (forall k i a z fin, G k (Got (Line (Up 0) ToClient) i a z Complete fin) -> i < m) /\ (forall i, i < m -> exists k a z fin, G k (Got (Line (Up 0) ToClient) i a z Complete fin)) /\
  (forall k i a z g f, G k (Got (Line (Up 0) ToClient) i a z g f) -> a < z -> i < m \/ i = m /\ exists z', z <= z' /\ pa = Some (z', f)) /\ (forall z f, pa = Some (z, f) -> exists k a g, G k (Got (Line (Up 0) ToClient) m a z g f) /\ a < z).
Proof.
  set (W := fun i => exists a z fin, G M (Got (Line (Up 0) ToClient) i a z Complete fin)).
  assert (Wn : forall k i a z fin, G k (Got (Line (Up 0) ToClient) i a z Complete fin) -> W i).
  { intros k i a z fin (K & [Q|[]]). exists a, z, fin. split; [apply le_n|left]. exact (stays k (Got (Line (Up 0) ToClient) i a z Complete fin) K Q eq_refl). }
  assert (Ro : forall k u, k <= M -> nth_error (X.p_cs (jo_px (J k))) 0 = Some u -> XO.Rows u) by (intros k u K Eu; exact (XO.px_rows _ _ _ (NgxProxyChunk.old_is_body _ _ _ (proj1 (runs k K))) 0 u Eu)).
  assert (Bf : forall k i j a z g fin, j < i -> G k (Got (Line (Up 0) ToClient) i a z g fin) -> W j).
  { intros k i j a z g fin Lj Gt. apply proxy_got in Gt as (K & u & r & Eu & Er & _). destruct (nth_error (X.u_rd u) j) as [r'|] eqn:Er'; [|apply nth_error_None in Er'; assert (i < len (X.u_rd u)) by (apply nth_error_Some; congruence); lia].
    destruct (XO.ro_ord _ (Ro k u K Eu) j i r' r Lj Er' Er) as (e & Ee & _). apply (Wn k j (X.r_beg r') (XO.rd_to u r') (X.r_fin r')). apply proxy_got. split; [exact K|]. exists u, r'. repeat (split; [assumption||reflexivity|]). split; [split; [congruence|reflexivity]|intros Q; destruct (Q eq_refl)]. }
  set (N := match nth_error (X.p_cs (jo_px (J M))) 0 with Some u => len (X.u_rd u) | None => 0 end).
  assert (WN : forall i, W i -> i < N) by (intros i (a & z & fin & Gt); apply proxy_got in Gt as (_ & u & r & Eu & Er & _); unfold N; rewrite Eu; apply nth_error_Some; congruence).
  destruct (down_set W N) as (m & Lm & Dm).
  { intros i. unfold W. destruct (nth_error (X.p_cs (jo_px (J M))) 0) as [u|] eqn:Eu; [|right; intros (a & z & fin & Gt); apply proxy_got in Gt as (_ & u & r & Eu' & _); congruence].
    destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|right; intros (a & z & fin & Gt); apply proxy_got in Gt as (_ & u' & r & Eu' & Er' & _); congruence].
    destruct (X.r_end r) as [e|] eqn:Ee; [left|right; intros (a & z & fin & Gt); apply proxy_got in Gt as (_ & u' & r' & Eu' & Er' & _ & _ & _ & Q & _); rewrite Eu in Eu'; injection Eu' as <-; rewrite Er in Er'; injection Er' as <-; exact (proj1 Q eq_refl Ee)].
    do 3 eexists. apply proxy_got. split; [apply le_n|]. exists u, r. repeat (split; [eassumption||reflexivity|]). split; [split; [congruence|reflexivity]|intros Q; destruct (Q eq_refl)]. }
  { intros i j Le _ Wj. destruct (Nat.eq_dec i j) as [->|Ne]; [exact Wj|]. destruct Wj as (a & z & fin & Gt). exact (Bf M j i a z _ _ ltac:(lia) Gt). }
  assert (Wm : forall i, W i <-> i < m) by (intros i; split; [intros Q; exact (proj1 (Dm i (WN i Q)) Q)|intros Q; apply Dm; lia]).
  assert (Mo : forall k i a z g fin, G k (Got (Line (Up 0) ToClient) i a z g fin) -> i <= m).
  { intros k i a z g fin Gt. destruct (Nat.le_gt_cases i m) as [Q|Q]; [exact Q|]. pose proof (proj1 (Wm m) (Bf k i m a z g fin Q Gt)). lia. }
  destruct (farthest (fun k z f => exists a g, G k (Got (Line (Up 0) ToClient) m a z g f) /\ a < z) M) as (pa & A & B).
  - intros k K. destruct (nth_error (X.p_cs (jo_px (J k))) 0) as [u|] eqn:Eu; [|right; intros (z & f & a & g & Gt & _); apply proxy_got in Gt as (_ & u & r & Eu' & _); congruence].
    destruct (nth_error (X.u_rd u) m) as [r|] eqn:Er; [|right; intros (z & f & a & g & Gt & _); apply proxy_got in Gt as (_ & u' & r & Eu' & Er' & _); congruence].
    destruct (Nat.lt_ge_cases (X.r_beg r) (XO.rd_to u r)) as [Lt|Ge]; [left|right; intros (z & f & a & g & Gt & Lz); apply proxy_got in Gt as (_ & u' & r' & Eu' & Er' & -> & -> & _); rewrite Eu in Eu'; injection Eu' as <-; rewrite Er in Er'; injection Er' as <-; lia].
    exists (XO.rd_to u r), (X.r_fin r), (X.r_beg r), (match X.r_end r with Some _ => Complete | None => if X.u_open u then SoFar else GivenUp end). split; [|exact Lt]. apply proxy_got. split; [exact K|]. exists u, r. repeat (split; [assumption||reflexivity|]). destruct (X.r_end r); [|destruct (X.u_open u)]; repeat split; intros; congruence.
  - intros k z f z' f' (a & g & Gt & _) (a' & g' & Gt' & _). apply proxy_got in Gt as (_ & u & r & Eu & Er & _ & -> & _). apply proxy_got in Gt' as (_ & u' & r' & Eu' & Er' & _ & -> & _). rewrite Eu in Eu'. injection Eu' as <-. rewrite Er in Er'. injection Er' as <-. reflexivity.
  - intros k k' z f z' f' (a & g & Gt & _) (a' & g' & Gt' & _).
    destruct (li_got _ Lw _ _ _ _ _ _ _ Gt) as [(X0 & _)|(z1 & g1 & P1 & _)]; [discriminate X0|]. destruct (li_got _ Lw _ _ _ _ _ _ _ Gt') as [(X0 & _)|(z2 & g2 & P2 & _)]; [discriminate X0|]. exact (proj2 (li_start _ Lw _ _ _ _ _ _ _ _ _ _ _ _ P1 P2)).
  - exists m, pa. split; [|split; [|split]].
    + intros k i a z fin Gt. apply Wm. exact (Wn _ _ _ _ _ Gt).
    + intros i Li. apply Wm in Li as (a & z & fin & Gt). eauto.
    + intros k i a z g f Gt Lz. pose proof (Mo _ _ _ _ _ _ Gt) as Li. destruct (Nat.eq_dec i m) as [->|Ne]; [right; split; [reflexivity|]|left; lia]. apply (A k z f (proj1 Gt)). eauto.
    + intros z f E. destruct (B z f E) as (k & _ & a & g & Gt). eauto.
Qed.
Lemma up_so qu : asked_on cd1 cd2 hostv (Up 0) (h M) qu -> exists m pa, Seen_so G (Up 0) M qu (gave_on _ _ _ (Up 0) (h M)) (taken_n (srv M (Up 0))) (len (D.s_wire (srv M (Up 0)))) m (D.s_shut (srv M (Up 0))) pa.
Proof.
  intros As. destruct proxy_reads as (m & pa & R1 & R2 & R3 & R4). exists m, pa.
  cbn [asked_on] in As. set (p := jo_px (w_j (h M))) in *. pose proof (dom_proxy _ _ _ _ Do) as Rp. fold p in Rp. destruct (both_inv _ _ _ _ _ Ct1 Ct2 Nh Ex _ (proj1 Do) (proj2 Do)) as ([Gi _ _] & _). fold p in Gi.
  assert (Tq : forall l1 l2, Forall2 (fun a x => snd x = X.a_text a /\ MadeOf hostv p a (fst x)) l1 l2 -> XF.whole_of l1 = qtext l2) by (intros l1 l2 Fo; unfold XF.whole_of, qtext; f_equal; induction Fo as [|a x l1 l2 (Q & _) _ IH]; [reflexivity|]; cbn; now rewrite Q, IH).
  assert (Pu : forall i a z, G M (Put (Line (Up 0) ToServer) i a z Complete true) <-> exists b, nth_error (asked p) i = Some b /\ a = X.a_beg b /\ z = a + len (X.a_text b)).
  { intros i a z. split.
    - intros P. destruct (put_whose c cd1 cd2 hostv h M H _ _ _ _ _ _ _ P) as [((_ & Q) & _)|(Q & _)]; [|discriminate Q]. unfold PairFacts.jsays in Q. cbn [PairFacts.says put] in Q. fold p in Q. unfold on_conn, asked in *. destruct (X.p_cs p) as [|v cs]; [discriminate Q|]. cbn in Q. unfold att_at in Q. destruct (nth_error (X.u_att v) i) as [b|]; [|discriminate Q]. injection Q as <- <-. eauto.
    - intros (b & N & -> & ->). split; [apply le_n|left]. unfold PairFacts.jsays. cbn [PairFacts.says put]. fold p. unfold on_conn, asked in *. destruct (X.p_cs p) as [|v cs]; [destruct i; discriminate N|]. cbn. unfold att_at. now rewrite N. }
  assert (Pl : forall i b, nth_error (asked p) i = Some b -> X.a_beg b = len (qtext (firstn i qu))).
  { intros i b N. rewrite <- (Tq _ _ (forall2_first _ _ _ As i)). unfold asked in *. destruct (X.p_cs p) as [|v cs] eqn:Ec; [destruct i; discriminate N|]. exact (proj2 (XF.px_request _ _ _ 0 v i b Rp ltac:(rewrite Ec; reflexivity) N)). }
  assert (Fl : forall i b, nth_error (asked p) i = Some b -> exists x, nth_error qu i = Some x /\ snd x = X.a_text b /\ MadeOf hostv p b (fst x)).
  { clear - As. induction As as [|b0 x0 l1 l2 Q _ IH]; intros [|i] b N; try discriminate N; [injection N as <-; exists x0; auto|exact (IH _ _ N)]. }
  apply (side_so (Up 0) qu m pa (or_intror eq_refl)); try assumption.
  - intros i a z. split.
    + intros (k & P). apply (last_line c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do k) in P; [|discriminate]. apply Pu in P as (b & N & -> & ->). destruct (Fl _ _ N) as ([q w] & Nq & Tw & _). cbn in Tw. subst w. exists q, (X.a_text b). split; [exact Nq|]. split; [exact (Pl _ _ N)|reflexivity].
    + intros (q & w & N & -> & ->). destruct (forall2_nth _ _ _ As _ _ N) as (b & Nb & Tw & _). cbn in Tw. subst w. exists M. apply Pu. exists b. split; [exact Nb|]. split; [symmetry; exact (Pl _ _ Nb)|reflexivity].
  - intros j q w N. destruct (forall2_nth _ _ _ As _ _ N) as (b & Nb & Tw & Mo). cbn in Tw, Mo. subst w. exact (mo_text _ _ _ _ Mo).
  - intros e I. cbn [srv] in I. apply In_nth_error in I as (i & N). destruct (Gi _ _ N) as (En & Fe & Wn & b & q & r & Nb & Mo & Ok & _ & Tx). destruct (Fl _ _ Nb) as (x & Nx & _ & Mx).
    assert (q = fst x) as ->.
    { destruct Mo as [(l & m0 & t & fs & lo & A1 & A2 & A3 & A4 & A5 & A6) _], Mx as [(l' & m' & t' & fs' & lo' & B1 & B2 & B3 & B4 & B5 & B6) _]. rewrite A1 in B1. injection B1 as <-. rewrite (shown_one _ _ _ A2 B2) in B3, B4. rewrite A3 in B3. rewrite A4 in B4. apply (f_equal D.zoct) in B3, B4. rewrite !zoct_zs in B3, B4. subst m' t'. cbv zeta in *. rewrite A6, B6.
      assert (fs = fs') as <-; [|reflexivity]. rewrite A5 in B5. clear - B5. revert fs' B5. induction fs as [|[n v] fs IH]; intros [|[n' v'] fs'] E; try discriminate E; [reflexivity|]. cbn in E. injection E as E1 E2 E. apply (f_equal D.zoct) in E1, E2. rewrite !zoct_zs in E1, E2. subst. f_equal. exact (IH _ E). }
    exists (fst x). split; [rewrite En, nth_error_map, Nx; reflexivity|]. rewrite Fe. exists r, []. rewrite app_nil_r.
    assert (Nc : req_method (fst x) <> s_CONNECT).
    { destruct Mx as [(l & m0 & t & fs & lo & A1 & A2 & A3 & _ & _ & A6) _]. cbv zeta in A6. pose proof (proj2 Do) as Ri. unfold Reach in Ri. rewrite Forall_forall in Ri. fold p in Ri. destruct (Ri _ (nth_error_In _ _ A1)) as (m1 & t1 & fs1 & (l1 & Ln1 & Lm1 & _) & _ & Okk). rewrite (shown_one _ _ _ A2 Ln1), A3 in Lm1. apply (f_equal D.zoct) in Lm1. rewrite !zoct_zs in Lm1. subst m1. rewrite A6. cbn [req_method made]. unfold ngx_fwd_ok in Okk. rewrite !andb_true_iff in Okk.
      destruct Okk as ((((_ & Nn) & _) & _) & _). intros Q. apply negb_true_iff in Nn. rewrite Q in Nn. vm_compute in Nn. discriminate Nn. }
    split; [exact Ok|]. split; [apply no_tunnel; [exact (proj1 (O.ro_code _ Ok))|right; exact Nc]|]. split; [symmetry; exact Tx|]. split; [reflexivity|]. intros Nw. contradiction.
Qed.
Theorem near_so u qu : Near u -> asked_on cd1 cd2 hostv u (h M) qu -> exists m pa, Seen_so G u M qu (gave_on _ _ _ u (h M)) (taken_n (srv M u)) (len (D.s_wire (srv M u))) m (D.s_shut (srv M u)) pa.
Proof. intros [-> | ->] As; [cbn in As; subst qu; exact down_so|exact (up_so qu As)]. Qed.
End HISTORY.
(** IV1322 *)
Theorem ngx_part h M cc sc u qu : whist c cd1 cd2 hostv h M -> Dom (h M) -> c_persist cc = true -> k_persist sc = true -> k_lv sc = Must -> Near u -> asked_on cd1 cd2 hostv u (h M) qu ->
  Keeps_part (k_proxy sc) qu (taken_n (srv h M u)) (gave_on cd1 cd2 hostv u (h M)) ->
  exists t0 t b, let std := QARead.std sc in TRMade1.RRun std cc sc t0 b /\ TRPart1.PRun std cc sc t b /\ Full_seen std cc sc (Upto_w c cd1 cd2 hostv h M) u t t0 /\
    ~ TRRelay.Desync_on (TRLinks.pledge1 std cc sc t0) /\ ~ TRRelay.Desync_on (TRPart1.part_side std cc sc t).
Proof.
  intros H Do Pc Pd Lv Nu As Ke. destruct (near_so h M H Do u qu Nu As) as (m & pa & So).
  destruct (conn_part cc sc _ u M qu _ _ _ m _ pa Pc Pd Lv (whole_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do) (srv_firm h M H Do u Nu) Ke So) as (t1 & t2 & t & b & R0 & R & _ & Fs & D0 & D1). exists (t1 ++ t2), t, b. auto.
Qed.
End WHOLE.
