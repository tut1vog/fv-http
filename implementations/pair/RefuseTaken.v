(** * IV1381-IV1387 (file RefuseTaken): where both nginx may refuse a request,
      what was really taken is on record

    [RefuseNgx.both_link] has every octet on record with what the proxy took
    out of its buffers in the step in which the octet was made.  [TakenFrom]
    says, without that record, what the value of an octet was taken from.  As
    in [TakenLink], the second is shown to be within the first, now along the
    executions in which either nginx may refuse a request ([WideWhole.BDom]):

    - [wide_wrote]: the account of one step.  At a step of [NgxProxy] it is
      [TakenFrom.wrote].  At a refusal of the proxy itself the text is that of
      the page of [NgxRefuse.last], a relation that has neither the
      connections to the origin nor what came on them ([page_alone], IV1381:
      so the same page is made whatever came from the origin);
      [wide_all] (IV1382): each step has an account, of all that it writes;
    - [wide_accounted] (IV1383): each octet that was given to the client has
      an account, that says the octet itself;
    - [took_taken_b] (IV1384): whatever was really taken is in [taken_b];
    - [own_page] (IV1385): when the proxy refused a request, the octets of its
      page are on record as taken from nothing, and were taken from nothing;
    - [passed_page] (IV1386): the response that the proxy made from one of the
      origin was, at its first digit, really taken from what came from there
      (or else its status line has nothing behind the version);
    - [both_registers] (IV1387): the record of [both_link] registers the
      program in the sense of [TRLinkReal], and there is no desync in fact.
      Whatever an octet that the client used was really taken from, the origin
      made it for the same request; that holds for a page of the origin that
      was passed on as for any other response.

    Only the sources are more on record than in fact.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TROrigin TRRelay TRLink TRLinks TRMade1 TRPart1 TRLinkReal TRHop TRDesync QARead QABound HFXInst HFXOctets.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD PartRead Refused RefusedReads BothRefuse.
From IVPair Require Import PairLined ClientRun GoodText ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed RefusedWhole PageAfter WideTwin WideLined WidePassed WideWhole ConnSide PledgeSame OneConn OverConn OverText OverNgx PartRun PartSeen PartFull PartText PartConn PartHeld RefuseRun RefuseConn RefuseTurn RefuseFirm RefuseSeen ConnDrawn PartLink RefuseNgx TakenFrom.
From IVPair Require PartWhole.
Module X := DMNgxProxy.NgxProxy.
Module W := DMNgxProxy.NgxProxyWide.
Module NR := DMNginx.NgxRefuse.
Module V := FvHttp.TRPart1.
Module Hp := FvHttp.TRHop.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation to_client := (Line Down ToClient).

(** ** One step *)
Section PROXY.
Variables (cd : D.code) (hostv : bytes).
Local Abbreviation host := (zs hostv).
Local Abbreviation wide := (W.pwide cd host).
Local Abbreviation octs p := (texts (D.s_resp (X.p_n p))).
Inductive wide_wrote : X.pst -> X.pst -> nat -> nat -> atext -> Prop :=
| VBase p p' k b t : X.pstep cd host p p' -> wrote cd p p' k b t -> wide_wrote p p' k b t
(* the proxy refuses the request: its own page *)
| VPage n n' cs sr e : NR.last cd n n' -> D.s_resp n' = D.s_resp n ++ [e] ->
    wide_wrote (X.P n cs None sr) (X.P n' cs None (sr ++ [(len (D.s_resp n), None)])) 0 0 (own_ (D.e_text e))
(* after that it may read on, and writes nothing *)
| VDrain n cs sr a b : wide_wrote (X.P n cs None sr) (X.P (W.drained n a b) cs None sr) 0 0 [].

(** IV1381: the step that makes the page is there with any other connections
    to the origin, whatever came on them, and the page is the same. *)
Theorem page_alone n n' cs sr : NR.last cd n n' -> ~ NE.Nine n -> wide (X.P n cs None sr) (X.P n' cs None (sr ++ [(len (D.s_resp n), None)])) /\
  forall cs2 sr2, wide (X.P n cs2 None sr2) (X.P n' cs2 None (sr2 ++ [(len (D.s_resp n), None)])).
Proof. intros L N. split; [|intros cs2 sr2]; exact (W.WRefuse _ _ _ _ _ _ L N). Qed.

Lemma at_version p : (X.prun cd host p /\ NoNine (X.p_n p)) \/ W.Refusal p -> ~ W.ServesNine (X.p_n p).
Proof.
  intros [(R & _)|(C & _)] (y & v & Ey & Hy & P); [exact (W.run_versioned _ _ _ R y v Ey Hy P)|]. destruct C as (x & Ex & Ha & _). congruence.
Qed.
(** IV1382 *)
Theorem wide_all p p' : (X.prun cd host p /\ NoNine (X.p_n p)) \/ W.Refusal p -> wide p p' -> exists k b t, wide_wrote p p' k b t.
Proof.
  intros H S. pose proof (at_version _ H) as V0.
  destruct S as [s s' S _|n n' cs sr L N|n cs sr a b C Sh _ _ _|n n' cs sr N|n n' cs sr no x p k ca u h d m o1 l c1 fr mk N|n n' cs sr N O|n n' cs sr no x p k ca u N E O|n n' cs sr no x p N O]; try contradiction; cbn [X.p_n] in *.
  - destruct (wrote_all _ _ _ _ S) as (k & b & t & Wr). exists k, b, t. exact (VBase _ _ _ _ _ S Wr).
  - destruct (NR.last_at _ _ _ L) as (e & _ & _ & _ & _ & _ & _ & _ & _ & Er & _). do 3 eexists. exact (VPage _ _ _ _ _ L Er).
  - do 3 eexists. apply VDrain.
  - exfalso. destruct (W.nines_facts _ _ _ N) as (o0 & _ & l & E & _ & _ & _ & _ & _ & _ & Lo & So & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & v & Ev). destruct H as [(_ & Nn)|(C & _)]; [exact (Nn _ v E Lo Ev)|]. destruct C as (x & Ex & _ & _ & Sx & _). cbn in Ex. congruence.
Qed.
Theorem wide_text p p' k b t : wide_wrote p p' k b t -> octs p' = octs p ++ plain t.
Proof.
  intros [q q' k0 b0 t0 _ Wr|n n' cs sr e _ Er|n cs sr a b0]; [exact (wrote_text _ _ _ _ _ _ Wr)| |cbn; symmetry; apply app_nil_r]. cbn [X.p_n]. rewrite Er, NgxFacts.texts_app, plain_own. f_equal. unfold texts. cbn. apply app_nil_r.
Qed.
Theorem wide_in p p' k b t i y f q : wide_wrote p p' k b t -> nth_error t i = Some (y, f) -> In q (srcs f) -> In (k, (tt, b + q)) (drawn p p').
Proof.
  intros [p0 p0' k0 b0 t0 _ Wr|n n' cs sr e _ _|n cs sr a b0] E I; [exact (wrote_in _ _ _ _ _ _ _ _ _ _ Wr E I)| |destruct i; discriminate E]. rewrite (own_at _ _ _ _ E) in I. destruct I.
Qed.
(** Where a response begins that was made from one of the origin. *)
Lemma born p p' i u m : X.pstep cd host p p' -> ~ In (i, Some (u, m)) (X.p_src p) -> In (i, Some (u, m)) (X.p_src p') -> i = len (D.s_resp (X.p_n p)) /\ upto (D.s_resp (X.p_n p')) i = len (octs p).
Proof.
  intros S Old Is. destruct S; cbn [X.p_src X.p_n] in *; try (destruct (Old Is)); try (apply in_app_or in Is as [Is|[Is|[]]]; [destruct (Old Is)|try discriminate Is]).
  injection Is as <- _ _. split; [reflexivity|]. match goal with A : D.answer _ _ _ _ _ |- _ => destruct A end. cbn [D.s_resp]. rewrite upto_more by apply le_n. unfold upto. rewrite firstn_all. reflexivity.
Qed.
End PROXY.

(** ** Along an execution of the two *)
Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Local Abbreviation seen := (seen Ws Os).
Local Abbreviation px h k := (jo_px (WidePassed.hj cd1 cd2 hostv h k)).
Local Abbreviation octs h k := (texts (D.s_resp (X.p_n (px h k)))).
Local Abbreviation made := (made_b cd1 cd2 hostv).

(** At the moment [k] the octet [p] was made: it is [y], and it was taken
    from [f], where the places count from [b] on connection [u]. *)
Definition Account_b (h : nat -> seen) (k p u b : nat) (y : byte) (f : from) : Prop := match k with 0 => False | S k' =>
  exists t i, wide_wrote cd1 hostv (px h k') (px h (S k')) u b t /\ p = len (octs h k') + i /\ nth_error t i = Some (y, f) end.
Definition real_took_b (h : nat -> seen) (M : nat) (_ : unit) (p u : nat) (_ : unit) (q : nat) : Prop :=
  (exists m, Both_all c cd1 cd2 hostv h M m (Written to_client (S p))) /\ exists k b y f q', k <= M /\ Account_b h k p u b y f /\ In q' (srcs f) /\ q = b + q'.
Definition real_sent_b (h : nat -> seen) (M : nat) (u j : nat) (o : TROrigin.Origin nat) : Prop :=
  u = 0 /\ exists i k a z, Both_all c cd1 cd2 hostv h M k (Put asking j a z Complete true) /\ sent_for (px h k) 0 j = Some i /\ o = TROrigin.ClientRequest i.

Section HISTORY.
Variables (h : nat -> seen) (M : nat).
Hypotheses (H : front_hist c Ws Os h M).
Local Abbreviation px_ k := (px h k).
Local Abbreviation nx k := (X.p_n (px_ k)).
Local Abbreviation Hj := (hj_hist c cd1 cd2 hostv h M H).
Local Abbreviation nine := (wide_no_nine c cd1 cd2 hostv Ct1 h M H).
Lemma px_step k : k < M -> px_ (S k) = px_ k \/ Ws (px_ k) (px_ (S k)).
Proof. intros K. pose proof (hi_step _ _ _ _ Hj k K) as St. destruct St; cbn [jo_px]; auto. Qed.
(** Before the proxy refuses it runs as [NgxProxy]; and then it stays at
    that, and nothing is added to what it gave. *)
Definition Stopped (k k0 : nat) : Prop := S k0 <= k /\ X.prun cd1 (zs hostv) (px_ k0) /\ After cd1 hostv (px_ k0) (px_ (S k0)) /\ W.Refusal (px_ k) /\
  D.s_resp (nx k) = D.s_resp (nx (S k0)) /\ X.p_src (px_ k) = X.p_src (px_ (S k0)) /\ D.s_lives (nx k) = D.s_lives (nx (S k0)).
Lemma either k : k <= M -> X.prun cd1 (zs hostv) (px_ k) \/ exists k0, Stopped k k0.
Proof.
  induction k as [|k IH]; intros K.
  - left. destruct (hi_start _ _ _ _ Hj) as (p & o & Ip & _ & _ & E). rewrite E. cbn in *. subst p. constructor.
  - destruct (IH ltac:(lia)) as [R|(k0 & L & R & Af & Rf & Er & Es & El)].
    + destruct (px_step k ltac:(lia)) as [->|St]; [left; exact R|]. destruct (refuse_or cd1 hostv _ _ R (nine k ltac:(lia) R) St) as [P|Af]; [left; exact (X.PRS _ _ _ _ R P)|right]. exists k. split; [apply le_n|]. split; [exact R|]. split; [exact Af|]. split; [exact (af_ref _ _ _ _ Af)|auto].
    + right. exists k0. destruct (px_step k ltac:(lia)) as [Q|St]; [unfold Stopped; rewrite Q; split; [lia|auto 10]|]. destruct (W.refusal_stays _ _ _ _ St Rf) as (Rf' & Sr & Fr & _). split; [lia|]. split; [exact R|]. split; [exact Af|]. split; [exact Rf'|]. rewrite (NR.fr_resp _ _ Fr), (NR.fr_lives _ _ Fr), Sr. auto.
Qed.
Lemma domain k : k <= M -> (X.prun cd1 (zs hostv) (px_ k) /\ NoNine (nx k)) \/ W.Refusal (px_ k).
Proof. intros K. destruct (either k K) as [R|(k0 & _ & _ & _ & Rf & _)]; [left; split; [exact R|exact (nine k K R)]|right; exact Rf]. Qed.
Lemma octs_step_b k : k < M -> exists x, octs h (S k) = octs h k ++ x.
Proof.
  intros K. destruct (px_step k K) as [E|St]; [exists []; rewrite E; symmetry; apply app_nil_r|]. destruct (wide_all _ _ _ _ (domain k ltac:(lia)) St) as (u & b & t & Wr). eexists. exact (wide_text _ _ _ _ _ _ _ Wr).
Qed.
Lemma octs_on_b j k : j <= k -> k <= M -> exists x, octs h k = octs h j ++ x.
Proof.
  induction 1 as [|k L IH]; intros K; [exists []; symmetry; apply app_nil_r|]. destruct (IH ltac:(lia)) as (x & E). destruct (octs_step_b k ltac:(lia)) as (y & E'). exists (x ++ y). rewrite E', E. symmetry. apply app_assoc.
Qed.
Lemma account_first k p u b y f : k <= M -> Account_b h k p u b y f -> PartWhole.first_at (made h p) (S M) = Some k.
Proof.
  destruct k as [|k]; [intros _ []|]. intros K (t & i & Wr & -> & E). pose proof (wide_text _ _ _ _ _ _ _ Wr) as T. assert (L : i < len t) by (apply nth_error_Some; congruence).
  apply PartWhole.first_some. split; [lia|]. split.
  - unfold made_b. apply Nat.ltb_lt. rewrite T, length_app. unfold plain. rewrite length_map. lia.
  - intros j J. unfold made_b. apply Nat.ltb_ge. destruct (octs_on_b j k ltac:(lia) ltac:(lia)) as (x & Q). rewrite Q, length_app. lia.
Qed.
Lemma account_says k p u b y f : k <= M -> Account_b h k p u b y f -> nth_error (octs h M) p = Some y.
Proof.
  destruct k as [|k]; [intros _ []|]. intros K (t & i & Wr & -> & E). destruct (octs_on_b (S k) M K (le_n _)) as (x & Q). rewrite Q, (wide_text _ _ _ _ _ _ _ Wr), <- app_assoc, nth_error_app2 by lia.
  replace (len (octs h k) + i - len (octs h k)) with i by lia. unfold plain. rewrite nth_error_app1 by (rewrite length_map; apply nth_error_Some; congruence). rewrite nth_error_map, E. reflexivity.
Qed.
(** IV1384 *)
Theorem took_taken_b k p u b y f q : k <= M -> Account_b h k p u b y f -> In q (srcs f) -> exists l, taken_b cd1 cd2 hostv h M p = Some l /\ In (u, (tt, b + q)) l.
Proof.
  intros K A I. pose proof (account_first _ _ _ _ _ _ K A) as Fi. destruct k as [|k]; [destruct A|]. destruct A as (t & i & Wr & _ & E). exists (drawn (px_ k) (px_ (S k))). split; [unfold taken_b; rewrite Fi; reflexivity|exact (wide_in _ _ _ _ _ _ _ _ _ _ _ Wr E I)].
Qed.
Lemma octs_none_b : octs h 0 = [].
Proof. destruct (hi_start _ _ _ _ Hj) as (p & o & Ip & _ & _ & E). rewrite E. cbn in *. subst p. reflexivity. Qed.
Lemma account_at_b n p : n <= M -> p < len (octs h n) -> exists k u b y f, k <= n /\ Account_b h k p u b y f.
Proof.
  induction n as [|n IH]; intros K L; [rewrite octs_none_b in L; cbn in L; lia|]. destruct (Nat.lt_ge_cases p (len (octs h n))) as [Lt|Ge]; [destruct (IH ltac:(lia) Lt) as (k & u & b & y & f & K' & A); exists k, u, b, y, f; split; [lia|exact A]|].
  destruct (px_step n ltac:(lia)) as [E|St]; [rewrite E in L; lia|]. destruct (wide_all _ _ _ _ (domain n ltac:(lia)) St) as (u & b & t & Wr). pose proof (wide_text _ _ _ _ _ _ _ Wr) as T. rewrite T, length_app in L. unfold plain in L. rewrite length_map in L.
  destruct (nth_error t (p - len (octs h n))) as [(y & f)|] eqn:E; [|apply nth_error_None in E; lia]. exists (S n), u, b, y, f. split; [apply le_n|]. exists t, (p - len (octs h n)). split; [exact Wr|]. split; [lia|exact E].
Qed.
(** IV1383 *)
Theorem wide_accounted p : p < len (octs h M) -> exists k u b y f, k <= M /\ Account_b h k p u b y f /\ nth_error (octs h M) p = Some y.
Proof. intros L. destruct (account_at_b M p (le_n _) L) as (k & u & b & y & f & K & A). exists k, u, b, y, f. split; [exact K|]. split; [exact A|]. exact (account_says _ _ _ _ _ _ K A). Qed.

(** *** The page of the proxy *)
(** IV1385 *)
Theorem own_page : W.Refusal (px_ M) -> exists l e, D.s_resp (nx M) = l ++ [e] /\ D.e_no e = len (D.s_lives (nx M)) /\ D.e_final e = true /\ D.e_text e <> [] /\ In (len l, None) (X.p_src (px_ M)) /\
  forall p, len (texts l) <= p < len (octs h M) -> taken_b cd1 cd2 hostv h M p = Some [] /\ forall u q, ~ real_took_b h M tt p u tt q.
Proof.
  intros Rf. destruct (either M (le_n _)) as [R|(k0 & L & R & Af & _ & Er & Es & El)]; [destruct (old_open cd1 hostv _ R (proj1 Rf))|].
  destruct (af_page _ _ _ _ Af) as (e & Ee & Pg). exists (D.s_resp (nx k0)), e. split; [rewrite Er; exact Ee|]. split; [|split; [exact (pg_final _ _ _ Pg)|split; [exact (pg_some _ _ _ Pg)|split]]].
  - rewrite El, (tw_lives _ _ (af_twin _ _ _ _ Af)). exact (pg_no _ _ _ Pg).
  - rewrite Es, (af_src _ _ _ _ Af). apply in_or_app. right. left. reflexivity.
  - intros p Lp. assert (T : taken_b cd1 cd2 hostv h M p = Some []).
    { unfold taken_b. assert (Fi : PartWhole.first_at (made h p) (S M) = Some (S k0)).
      { apply PartWhole.first_some. split; [lia|]. unfold made_b. split; [apply Nat.ltb_lt; rewrite <- Er; lia|]. intros j J. apply Nat.ltb_ge. destruct (octs_on_b j k0 ltac:(lia) ltac:(lia)) as (x & Q). rewrite Q, length_app in Lp. lia. }
      rewrite Fi. cbn [option_map drawn_b]. f_equal. destruct (drawn (px_ k0) (px_ (S k0))) as [|(u & y & q) l] eqn:D; [reflexivity|exfalso]. assert (I : In (u, (y, q)) (drawn (px_ k0) (px_ (S k0)))) by (rewrite D; left; reflexivity).
      apply in_drawn in I. destruct (tw_conns _ _ (af_twin _ _ _ _ Af)) as (Ln & Rs). unfold used_at in I. destruct (nth_error (X.p_cs (px_ k0)) u) as [v|] eqn:Ev; [destruct (Rs _ _ Ev) as (v' & Ev' & _ & _ & _ & Eu & _); rewrite Ev', Eu in I; lia|].
      assert (Q : nth_error (X.p_cs (px_ (S k0))) u = None) by (apply nth_error_None; rewrite Ln; apply nth_error_None; exact Ev). rewrite Q in I. lia. }
    split; [exact T|]. intros u q (_ & k & b & y & f & q' & K & A & I & _). destruct (took_taken_b _ _ _ _ _ _ _ K A I) as (l0 & El0 & J). rewrite T in El0. injection El0 as <-. destruct J.
Qed.

(** *** A response of the origin that was passed on *)
(** IV1386 *)
Theorem passed_page i u m : In (i, Some (u, m)) (X.p_src (px_ M)) -> exists k b y f, k <= M /\ Account_b h k (upto (D.s_resp (nx M)) i + 9) u b y f /\ ((exists q, f = Copy q) \/ (y = x0d /\ f = Own)).
Proof.
  assert (Go : forall k, k <= M -> X.prun cd1 (zs hostv) (px_ k) -> In (i, Some (u, m)) (X.p_src (px_ k)) ->
    exists k' b y f, k' <= k /\ Account_b h k' (upto (D.s_resp (nx k)) i + 9) u b y f /\ ((exists q, f = Copy q) \/ (y = x0d /\ f = Own))).
  { induction k as [|k IH]; intros K R I.
    - exfalso. destruct (hi_start _ _ _ _ Hj) as (p & o & Ip & _ & _ & E). rewrite E in I. cbn in *. subst p. destruct I.
    - destruct (either k ltac:(lia)) as [R0|(k0 & _ & _ & _ & Rf & _)].
      2:{ exfalso. destruct (px_step k K) as [E|St]; [rewrite E in R|apply (fun X => W.refusal_stays _ _ _ _ X Rf) in St as (Rf' & _); rename Rf into Rf0; rename Rf' into Rf]; exact (old_open cd1 hostv _ R (proj1 Rf)). }
      destruct (px_step k K) as [E|St]; [rewrite E in *; destruct (IH ltac:(lia) R0 I) as (k' & b & y & f & K' & X); exists k', b, y, f; split; [lia|exact X]|].
      destruct (refuse_or cd1 hostv _ _ R0 (nine k ltac:(lia) R0) St) as [P|Af]; [|destruct (old_open cd1 hostv _ R (proj1 (af_ref _ _ _ _ Af)))].
      assert (Dc : {In (i, Some (u, m)) (X.p_src (px_ k))} + {~ In (i, Some (u, m)) (X.p_src (px_ k))}) by (apply in_dec; repeat decide equality). destruct Dc as [I0|No].
      + destruct (IH ltac:(lia) R0 I0) as (k' & b & y & f & K' & X). exists k', b, y, f. split; [lia|]. replace (upto (D.s_resp (nx (S k))) i) with (upto (D.s_resp (nx k)) i); [exact X|].
        destruct (XL.so_of _ _ _ (proj1 (XL.px_src _ _ _ R0)) _ _ _ I0) as (e & _ & (E0 & _) & _). assert (Q : exists z g fin, resp_at (nx k) i = Some (upto (D.s_resp (nx k)) i, z, g, fin)) by (unfold resp_at; rewrite E0; do 3 eexists; reflexivity).
        destruct Q as (z & g & fin & Q). destruct (sh_long _ _ (wide_shows cd1 hostv _ _ (domain k ltac:(lia)) St) _ _ _ _ _ Q) as (z' & g' & Q' & _). unfold resp_at in Q'. destruct (nth_error (D.s_resp (nx (S k))) i); [injection Q' as Q' _ _ _; symmetry; exact Q'|discriminate Q'].
      + destruct (born _ _ _ _ _ _ _ P No I) as (Li & Up). destruct (XL.so_of _ _ _ (proj1 (XL.px_src _ _ _ R)) _ _ _ I) as (e & _ & (E1 & _) & _).
        assert (E0 : nth_error (D.s_resp (nx k)) i = None) by (apply nth_error_None; lia). destruct (head_sourced _ _ _ _ _ _ _ _ R0 P E0 E1 I) as (b & t & Wr & Ht). rewrite Up.
        destruct Ht as [(y & q & Ht)|Ht]; [exists (S k), b, y, (Copy q)|exists (S k), b, x0d, Own]; (split; [apply le_n|]; split; [exists t, 9; split; [exact (VBase _ _ _ _ _ _ _ P Wr)|split; [reflexivity|exact Ht]]|]); eauto. }
  intros I. destruct (either M (le_n _)) as [R|(k0 & L & R & Af & _ & Er & Es & _)]; [exact (Go M (le_n _) R I)|]. rewrite Es, (af_src _ _ _ _ Af) in I. apply in_app_or in I as [I|[I|[]]]; [|discriminate I].
  destruct (Go k0 ltac:(lia) R I) as (k' & b & y & f & K' & X). exists k', b, y, f. split; [lia|]. destruct (af_page _ _ _ _ Af) as (e & Ee & _). rewrite Er, Ee, upto_more; [exact X|].
  destruct (XL.so_of _ _ _ (proj1 (XL.px_src _ _ _ R)) _ _ _ I) as (e0 & _ & (E0 & _) & _). apply Nat.lt_le_incl, nth_error_Some. rewrite E0. discriminate.
Qed.
End HISTORY.

(** ** Beside the record *)
Definition real_b (A B : TRLink.engine) (fa : TRLink.g_X A -> unit) (fb : TRLink.g_X B -> unit) (h : nat -> seen) (M : nat) (t : list (TRLink.jev A B)) : TRLinkReal.real A B :=
  TRLinkReal.Real (TRLink.g_side A (TRLink.dn A B t)) (fun u => TRLink.g_side B (TRLink.ups A B u t)) (real_sent_b h M) (fun x p u y q => real_took_b h M (fa x) p u (fb y) q).
Section LINKS.
Variables (h : nat -> seen) (M : nat).
Hypotheses (H : front_hist c Ws Os h M) (Do : BDom cd1 cd2 hostv (h M)).
Local Abbreviation Al := (Both_all c cd1 cd2 hostv h M).
Lemma sent_last k j i : k <= M -> sent_for (px h k) 0 j = Some i -> sent_for (px h M) 0 j = Some i.
Proof.
  intros K S. destruct (beside_dom cd1 cd2 hostv [] _ M (hj_hist c cd1 cd2 hostv h M H) (wide_no_nine c cd1 cd2 hostv Ct1 h M H) Do) as (h1 & M1 & at_ & T & D1).
  assert (B : wsays cd1 cd2 hostv (WidePassed.hj cd1 cd2 hostv h k) (Behalf 0 j i)) by exact S.
  apply (b_behalf _ _ _ _ _ (be cd1 cd2 hostv [] _ M h1 M1 at_ T k K)) in B. pose proof (to_last cd1 cd2 hostv Ct1 Ct2 Nh Ex h M h1 M1 at_ T D1 k (Behalf 0 j i) K eq_refl B) as Bm.
  exact (proj2 (b_behalf _ _ _ _ _ (be cd1 cd2 hostv [] _ M h1 M1 at_ T M (le_n M)) _ _ _) Bm).
Qed.
Lemma real_sent_is j o : real_sent_b h M 0 j o <-> (exists k a z, Al k (Put asking j a z Complete true)) /\ Some o = sent_b cd1 cd2 hostv h M j.
Proof.
  split.
  - intros (_ & i & k & a & z & P & S & ->). split; [eauto|]. apply (put_is c cd1 cd2 hostv h M H) in P as [((K & _) & _)|(Q & _)]; [|discriminate Q]. unfold sent_b. rewrite (sent_last k j i K S). reflexivity.
  - intros ((k & a & z & P) & E). split; [reflexivity|]. pose proof P as P0. apply (put_is c cd1 cd2 hostv h M H) in P0 as [((K & P0) & _)|(Q & _)]; [|discriminate Q]. unfold wsays in P0. cbn [says put] in P0. unfold on_conn, att_at in P0.
    destruct (nth_error (X.p_cs (px h k)) 0) as [v|] eqn:Ev; [|discriminate P0]. destruct (nth_error (X.u_att v) j) as [b|] eqn:Eb; [|discriminate P0].
    assert (S : sent_for (px h k) 0 j = Some (X.a_no b)) by (unfold sent_for, on_conn; rewrite Ev, Eb; reflexivity). exists (X.a_no b), k, a, z. split; [exact P|]. split; [exact S|]. unfold sent_b in E. rewrite (sent_last k j _ K S) in E. injection E as ->. reflexivity.
Qed.
Lemma shown_wrote cc sc u qu t n : Shown_b c cd1 cd2 hostv h M cc sc u qu t -> (exists k, Al k (Written (Line u ToClient) n)) <-> n <= Hp.wrote_ (V.pconn t).
Proof.
  unfold Shown_b. destruct (refused_b _ _ _ _ _ _).
  - intros (q & w & _ & [_ (st & t0 & d0 & -> & Fs)]). rewrite sw_pconn, sw_wrote. rewrite <- (proj1 (fu_same _ _ _ _ _ _ _ Fs)). rewrite <- (ps_wrote _ _ _ _ _ _ (fu_seen _ _ _ _ _ _ _ Fs) n). split; intros (k & Wk); exists k; [left; exact Wk|apply held_same in Wk; [exact Wk|discriminate]].
  - intros (d0 & Fs). rewrite <- (proj1 (fu_same _ _ _ _ _ _ _ Fs)). exact (ps_wrote _ _ _ _ _ _ (fu_seen _ _ _ _ _ _ _ Fs) n).
Qed.
(** What a response was made from, on the facts and in the proxy. *)
Lemma made_from k i u m : Al k (Source i u m) <-> k <= M /\ In (i, Some (u, m)) (X.p_src (px h k)).
Proof.
  split; [|intros X; apply (lift_f c cd1 cd2 hostv h M H); exact X]. intros [X|[(_ & X & _)|(_ & X & _)]]; [|discriminate X|discriminate X]. destruct X as (K & [Q|Q]); [exact (proj1 (b_same c cd1 cd2 hostv h M H k _) (conj K Q))|destruct Q].
Qed.
(** A server that answered a request that it had not taken has stopped. *)
Lemma refused_stops : refused_b cd1 cd2 hostv h M Down = true -> W.Refusal (px h M).
Proof.
  intros Rf. destruct (either h M H M (le_n _)) as [R|(k0 & _ & _ & _ & X & _)]; [exfalso|exact X]. unfold refused_b in Rf. apply existsb_exists in Rf as (e & I & E). apply Nat.eqb_eq in E. cbn [RefuseTurn.srv] in I, E.
  pose proof (hu_for _ (held_proxy _ _ _ R) e I) as L. lia.
Qed.
Variables (cc cu : ccfg) (sc su : scfg) (qd qu : list (request * bytes)).
Hypothesis Ke : Kept_b cd1 cd2 hostv h M cc cu sc su qd qu.
(** IV1387 *)
Theorem both_registers : let A := V.engine_part (rule_b cd1 cd2 hostv h M Down sc) cc sc in let B := V.engine_part (rule_b cd1 cd2 hostv h M (Up 0) su) cu su in exists t : list (TRLink.jev A B),
  let r := real_b A B (fun x => x) (fun x => x) h M t in
  TRLink.JRun A B t /\ TRLinkReal.Registers A B t r /\ ~ TRLink.Link_desync A B t /\ ~ TRLinkReal.Real_desync A B r /\
  Shown_b c cd1 cd2 hostv h M cc sc Down qd (TRLink.dn A B t) /\ Shown_b c cd1 cd2 hostv h M cu su (Up 0) qu (TRLink.ups A B 0 t) /\
  (forall x p l, TRLink.Rec_of A B t x p l <-> p < Hp.wrote_ (V.pconn (TRLink.dn A B t)) /\ l = taken_b cd1 cd2 hostv h M p) /\
  forall p i, Used_c Al Down tt p i -> (exists l, TRLink.Rec_of A B t tt p (Some l)) /\ forall u y q, real_took_b h M tt p u y q -> exists q' j,
    TRRelay.s_for (TRLink.g_side B (TRLink.ups A B u t)) y q q' /\ TRRelay.s_deeds (TRLink.g_side B (TRLink.ups A B u t)) (TRDesync.Asked q' j) /\ real_sent_b h M u j (TROrigin.ClientRequest i).
Proof.
  intros A B. destruct (both_link c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do cc cu sc su qd qu Ke) as (t & R & Rc & N & _ & S1 & S2 & _ & Re & Se & _). fold A B in t, R, Rc, N, S1, S2, Re, Se. exists t. cbv zeta.
  pose proof (V.part_lawful _ cc sc (rule_solid cd1 cd2 hostv h M Down sc)) as LA. pose proof (V.part_lawful _ cu su (rule_solid cd1 cd2 hostv h M (Up 0) su)) as LB.
  assert (Rg : TRLinkReal.Registers A B t (real_b A B (fun x => x) (fun x => x) h M t)).
  { constructor; cbn [TRLinkReal.r_dn TRLinkReal.r_up TRLinkReal.r_sent TRLinkReal.r_took real_b].
    - apply TRLinkReal.same_refl.
    - intros u. apply TRLinkReal.same_refl.
    - intros u j o. unfold TRLink.snt_. rewrite Se. split; [intros S; pose proof (proj1 S) as ->; apply real_sent_is in S; tauto|intros (-> & S); apply real_sent_is; tauto].
    - exact Rc.
    - intros x p u y q ((m & Wm) & k & b & y0 & f & q' & K & Ac & I & ->). destruct (took_taken_b h M H _ _ _ _ _ _ _ K Ac I) as (l & El & J). exists l. split; [|destruct y; exact J]. apply Re. split; [|symmetry; exact El]. exact (proj1 (shown_wrote cc sc Down qd _ _ S1) (ex_intro _ m Wm)). }
  split; [exact R|]. split; [exact Rg|]. split; [exact N|]. split; [exact (TRLinkReal.registered_safe _ _ _ _ Rg N)|]. split; [exact S1|]. split; [exact S2|]. split; [exact Re|]. intros p i U.
  assert (T : TRRelay.s_takes (TRLink.g_side A (TRLink.dn A B t)) tt p i) by exact (proj2 (shown_used c cd1 cd2 hostv h M cc sc Down qd _ p i S1) U).
  assert (Gd : TRLink.Goods A B t) by (split; [exact Logic.I|intros u; exact Logic.I]).
  destruct (TRLinkReal.registered_source A B LA LB t _ Rg R Gd tt p i N T) as (Rl & Hl). split; [exact Rl|]. intros u y q Tk. destruct (Hl u y q Tk) as (q' & j & X1 & X2 & X3). exists q', j. auto.
Qed.
End LINKS.
End FRONT.
