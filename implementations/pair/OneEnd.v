(** * IV1403, IV1404 (file OneEnd): nginx at the server end of any connection

    [FrontReads] and [FrontEnd] tell where the proxy reads what one client
    wrote.  An origin at the end of a pooled connection is the same program,
    and who wrote the requests makes no difference to it.  So the same is said
    here of any state that a proxy or an origin comes to.

    - [run_span], [run_end] (IV1403): each request that it reads, and each end
      that it decides on, is at the place of the text of its number;
    - [server_end], [asking_end] (IV1404): a history of such states, and the
      texts that were written for it, are the two ends that [OneLine] asks
      for.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxEnds.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans NgxOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqAgree RespAgree ReuseAgree PartRead PairFacts.
From DMJoint Require PairStop.
From IVDelta Require Import DeltaSerial.
From IVPair Require Import PairPlace FrontReads FrontEnd GoodText PageAfter OverText PartText PartHeld OneLine.
From IVPair Require PairInst.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation texts := DMNginx.NgxFacts.texts.
Module D := DMNginx.NgxSide.

(** A state of nginx, as a proxy or as an origin. *)
Inductive Nginx_at (cd : D.code) (s : D.st) : Prop :=
| At_proxy host p : NgxProxy.prun cd host p -> NgxProxy.p_n p = s -> Nginx_at cd s
| At_origin : NgxOrigin.origin_run cd s -> Nginx_at cd s.
Lemma at_phases cd s : Nginx_at cd s -> Phases s.
Proof. intros [host p R <-|R]; [exact (phases_proxy _ _ _ R)|exact (phases_origin _ _ R)]. Qed.
Lemma at_full cd s : Nginx_at cd s -> PairInst.Full s.
Proof. intros [host p R <-|R]; [exact (PairInst.full_proxy _ _ _ R)|exact (PairInst.full_origin _ _ R)]. Qed.
Lemma at_held cd s : Nginx_at cd s -> Held_up s.
Proof. intros [host p R <-|R]; [exact (held_proxy _ _ _ R)|exact (held_origin _ _ R)]. Qed.
Lemma at_wire cd s : Nginx_at cd s -> exists w, texts (D.s_resp s) = D.s_wire s ++ w.
Proof. intros [host p R <-|R]; [exact (ex_intro _ _ (NgxProxyFacts.px_text _ _ _ R))|exact (ex_intro _ _ (NgxOrigin.origin_text _ _ R))]. Qed.
Section SEEN.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Lemma at_seen s : Nginx_at (ocd V Call Disp PCall KR IR BR CR K0 Expects) s -> Seen V Call Disp PCall KR IR BR CR K0 Expects s.
Proof. intros [host p R <-|R]; [exact (proj2 (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host _ R))|exact (reads_as V Call Disp PCall KR IR BR CR K0 Expects s R)]. Qed.
End SEEN.

Section AT.
Variables (cd : D.code) (s : D.st) (os : list bytes) (qs : list request) (z : list Z).
Hypotheses (Ct : Contracts cd) (R : Nginx_at cd s) (Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs) (Ew : D.octz (concat os) = D.s_got s ++ z).
(** IV1403 *)
Theorem run_span i a e g fin : req_at cd s i = Some (a, e, g, fin) -> exists u, nth_error os i = Some u /\ a = len (concat (firstn i os)) /\ a < e /\ e <= a + len u /\ e <= len (D.s_got s) /\ fin = true /\ (g = Complete -> e = a + len u).
Proof.
  intros G. pose proof (at_phases _ _ R) as Ph. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. pose proof (at_seen V Call Disp PCall KR IR BR CR K0 Expects s R) as Sn.
  unfold req_at in G. destruct (nth_error (D.s_lives s) i) as [l|] eqn:El.
  - rewrite (life_here V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf _ _ _ Sn El) in G. injection G as <- <- <- <-. destruct (seen_place on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os s z Sn Ew i l El) as (Ln & Pl & Lg). destruct (PairPlace.whole_at V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf s i l Sn El) as (_ & Lt & _).
    destruct (nth_some os i Ln) as (u & Eu). rewrite (place_ends os i u Eu) in *. cbn [snd] in Lg. injection Pl as P1 P2. exists u. rewrite P1, P2 in *. repeat split; auto; lia.
  - destruct (Nat.eqb_spec i (len (D.s_lives s))) as [->|]; [|discriminate G]. destruct (half s) as [(b, e0)|] eqn:Hf; [|discriminate G]. injection G as <- <- <- <-.
    destruct (seen_half on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os s z Sn Ew b e0 (reads_len _ Ph (BodyFacts.half_on _ _ _ Hf)) Hf) as (Ln & -> & Lt & Le & Lg).
    destruct (nth_some os _ Ln) as (u & Eu). rewrite (place_ends _ _ u Eu) in *. cbn [fst snd] in *. exists u. repeat split; auto. discriminate.
Qed.
Theorem run_end i a e : req_end cd s i = Some (a, e) -> exists u, nth_error os i = Some u /\ a = len (concat (firstn i os)) /\ e = a + len u.
Proof.
  intros G. pose proof run_span as In. unfold req_end in G. unfold req_at in In. destruct (nth_error (D.s_lives s) i) as [l|] eqn:El.
  - injection G as <- <-. destruct (In i _ _ Complete true ltac:(rewrite El; reflexivity)) as (u & Eu & Ea & _ & _ & _ & _ & Q). exists u. auto.
  - destruct (Nat.eqb_spec i (len (D.s_lives s))) as [->|]; [|discriminate G]. destruct (D.s_cur s) as [o|] eqn:Eo; [|discriminate G]. destruct (half s) as [(b, e0)|] eqn:Hf; [|discriminate G]. destruct (D.o_hand o) eqn:Ho; cbn [andb] in G; [|discriminate G]. match type of G with (if ?f then _ else _) = _ => destruct f; [|discriminate G] end. injection G as <- <-.
    destruct (In (len (D.s_lives s)) b e0 SoFar true ltac:(rewrite El, Nat.eqb_refl; reflexivity)) as (u & Eu & Ea & _). exists u. split; [exact Eu|]. split; [exact Ea|].
    pose proof Hf as Hh. unfold half in Hh. rewrite Eo in Hh. destruct (D.o_left o) eqn:Lo; [|discriminate Hh]. destruct (taken o =? 0); [discriminate Hh|]. injection Hh as Hb He.
    pose proof (at_phases _ _ R) as Ph. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
    destruct (seen_ends on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os _ z o u (at_seen V Call Disp PCall KR IR BR CR K0 Expects s R) Ew Ph Eo Lo Ho Eu) as (Y & Y0). lia.
Qed.
Lemma run_half o : D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true -> half s <> None.
Proof.
  intros Eo Lo Ho. pose proof (at_phases _ _ R) as Ph. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  exact (seen_hand on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os _ z (at_seen V Call Disp PCall KR IR BR CR K0 Expects s R) Ew o Ph Eo Lo Ho).
Qed.
End AT.

(** ** A history of them *)
Lemma moves_shows cd s s' : s' = s \/ XL.moves cd s s' -> Shows s s'.
Proof.
  intros M. split.
  - destruct M as [->|M]; [apply resp_refl|exact (moves_resp _ _ _ M)].
  - destruct M as [->|[S|h b u S|x u S]]; [exists []; symmetry; apply app_nil_r|exact (NgxFacts.on_wire _ _ (NgxFacts.side_onward _ _ _ S))|exact (NgxFacts.on_wire _ _ (NgxFacts.answer_onward _ _ _ _ _ S))|].
    destruct S. cbn [D.s_wire]. first [exists []; symmetry; apply app_nil_r|eexists; reflexivity].
  - intros Sh. destruct M as [->|M]; [reflexivity|]. exact (DMJoint.PairStop.same_side cd _ _ (or_intror M) Sh).
  - intros i a z g fin Q. destruct M as [->|M]; [eauto|exact (PairInst.resp_long ClientRun.Free [] cd _ _ _ _ _ _ _ M Q)].
Qed.
Lemma moves_takes cd s s' : Nginx_at cd s -> s' = s \/ XL.moves cd s s' -> taken_n s <= taken_n s'.
Proof. intros R [->|M]; [apply le_n|exact (proj2 (held_moves _ _ _ M (at_held _ _ R)))]. Qed.
Section ENDS.
Variables (cd : D.code) (n : nat -> D.st) (M : nat) (qu : list (request * bytes)) (cnt wr : nat -> nat).
Hypotheses (Ct : Contracts cd) (Rn : forall k, k <= M -> Nginx_at cd (n k)) (Mv : forall k, k < M -> n (S k) = n k \/ XL.moves cd (n k) (n (S k))).
Hypothesis Tx : forall j q w, nth_error qu j = Some (q, w) -> exists cl, ReqOctets strict w q cl.
Hypotheses (Ln : forall k, k <= M -> exists z, D.octz (qtext (firstn (cnt k) qu)) = D.s_got (n k) ++ z).
Local Abbreviation os k := (map snd (firstn (cnt k) qu)).
Local Abbreviation qs k := (map fst (firstn (cnt k) qu)).
Lemma own_texts k : Forall2 (fun o a => exists c, ReqOctets strict o a c) (os k) (qs k).
Proof.
  assert (F : Forall (fun x : request * bytes => exists cl, ReqOctets strict (snd x) (fst x) cl) (firstn (cnt k) qu)).
  { apply Forall_forall. intros [q w] I. apply In_nth_error in I as (j & N). assert (N' : nth_error qu j = Some (q, w)) by (rewrite nth_error_firstn in N; destruct (j <? cnt k); [exact N|discriminate N]). exact (Tx _ _ _ N'). }
  induction F; cbn; constructor; auto.
Qed.
Lemma of_mine k i u : nth_error (os k) i = Some u -> i < cnt k /\ exists q, nth_error qu i = Some (q, u) /\ firstn i (os k) = map snd (firstn i qu).
Proof.
  intros N. rewrite nth_error_map, nth_error_firstn in N. destruct (Nat.ltb_spec i (cnt k)) as [L|L]; [|discriminate N]. split; [exact L|]. destruct (nth_error qu i) as [(q, w)|]; [|discriminate N]. injection N as ->. exists q. split; [reflexivity|]. rewrite firstn_map, firstn_firstn, Nat.min_l by lia. reflexivity.
Qed.
(** IV1404 *)
Theorem server_end : Rows (n M) -> (forall e, In e (D.s_resp (n M)) -> Fine (map fst qu) e) -> Server_end n M qu.
Proof.
  clear wr.
  intros Ro Fi. constructor; try assumption.
  - intros k K. exact (moves_shows cd _ _ (Mv k K)).
  - intros k K. exact (at_full cd _ (Rn k K)).
  - intros k K. exact (at_held cd _ (Rn k K)).
  - intros k K. exact (moves_takes cd _ _ (Rn k ltac:(lia)) (Mv k K)).
  - intros k K. exact (at_phases cd _ (Rn k K)).
  - intros k o K. destruct (Ln k K) as (z & Ez). exact (run_half cd (n k) (os k) (qs k) z Ct (Rn k K) (own_texts k) Ez o).
  - intros k K. destruct (at_wire cd _ (Rn k K)) as (w & ->). rewrite length_app. lia.
Qed.
Theorem asking_end : cnt M = len qu -> (forall k, k <= M -> cnt k <= len qu) -> (forall k, k <= M -> wr k <= len (qtext (firstn (cnt k) qu))) -> (forall k, k <= M -> len (D.s_got (n k)) <= wr k) -> Asking_end cd n M qu cnt wr.
Proof.
  intros C1 C2 W1 W2. constructor; try assumption.
  - intros k i a z g fin K Q. destruct (Ln k K) as (x & Ez). destruct (run_span cd (n k) (os k) (qs k) x Ct (Rn k K) (own_texts k) Ez i a z g fin Q) as (w & Nw & Ea & _ & Lz & Lg & Ff & Fg). destruct (of_mine _ _ _ Nw) as (Li & q & Nq & Fr). rewrite Fr in Ea. split; [exact Ff|]. exists q, w. pose proof (W2 k K). repeat split; auto. lia.
  - intros k i a z K Q. destruct (Ln k K) as (x & Ez). destruct (run_end cd (n k) (os k) (qs k) x Ct (Rn k K) (own_texts k) Ez i a z Q) as (w & Nw & Ea & Ee). destruct (of_mine _ _ _ Nw) as (Li & q & Nq & Fr). rewrite Fr in Ea. eauto.
Qed.
End ENDS.
