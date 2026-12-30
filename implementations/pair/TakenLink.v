(** * IV1335-IV1338 (file TakenLink): in nginx in front of nginx, what was
      really taken is on record

    [PartWhole] puts on record, for each octet that the first nginx writes
    towards the client, all that it took out of its buffers in the step in
    which the octet was made.  [TakenFrom] says, without that record, what
    the value of the octet was taken from.  Here the second is shown to be
    within the first, along a whole execution of the pair:

    - [Account]: the octet [p] of what was given to the client was made at
      the moment [k], and this is what it was taken from;
      [accounted] (IV1335): each octet that was written has one, and it says
      the octet itself;
    - [real_took]: what is so of the octets that were written.  An octet can
      be written much later than it was made, after a write that was short.
      Then it still counts for what it was made of ([real_later]), and what it
      was made of can have been read from the server's connection in any step
      before ([real_before]);
    - [real_sent]: for which request nginx was at work when it began that
      request upstream, by its own state;
    - [took_taken] (IV1336): whatever was really taken is in [taken_p];
    - [ngx_registers] (IV1337), [ngx_registers_part] (IV1338): so the record
      of [ngx_link], and that of [ngx_link_part], registers the program in
      the sense of [TRLinkReal], and there is no desync in fact.

    What is exact and what is more: which request each octet was made for,
    which request upstream was sent for which, and which request the client
    used an octet for are the very same on both sides.  Only the sources are
    more on record than in fact.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TROrigin TRRelay TRLink TRLinks TRMade1 TRPart1 TRLinkReal TRHop QARead QABound HFXInst HFXOctets.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn WholeLined ConnSide ConnRun ConnDrawn WholeConn LinkRun WholeLinks OverNgx PartRun PartSeen PartFull PartText PartConn PartHeld PartNgx PartLink PartWhole TakenFrom.
From IVPair Require PairInst PairCover.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Local Abbreviation Dom := (Domain_w cd1 cd2 hostv).
Local Abbreviation says := (Whole_says c cd1 cd2 hostv).
Local Abbreviation px w := (jo_px (w_j (w : whole))).
Local Abbreviation octs w := (texts (D.s_resp (X.p_n (px w)))).

(** ** What is so, without the record *)
(** At the moment [k] the octet [p] was made: it is [y], and it was taken
    from [f], where the places count from [b] on connection [u]. *)
Definition Account (h : nat -> whole) (k p u b : nat) (y : byte) (f : from) : Prop := match k with 0 => False | S k' =>
  exists t i, wrote cd1 (px (h k')) (px (h k)) u b t /\ p = len (octs (h k')) + i /\ nth_error t i = Some (y, f) end.
(** Of an octet that has been written by the moment [M]. *)
Definition real_took (h : nat -> whole) (M : nat) (_ : unit) (p u : nat) (_ : unit) (q : nat) : Prop :=
  (exists m, m <= M /\ says (h m) (Written to_client (S p))) /\ exists k b y f q', k <= M /\ Account h k p u b y f /\ In q' (srcs f) /\ q = b + q'.
Definition real_sent (h : nat -> whole) (M : nat) (u j : nat) (o : TROrigin.Origin nat) : Prop :=
  u = 0 /\ exists i k, k <= M /\ Begun_at whole says 0 j (h k) /\ sent_for (px (h k)) 0 j = Some i /\ o = TROrigin.ClientRequest i.

Section HISTORY.
Variables (h : nat -> whole) (M : nat).
Hypothesis H : whist c cd1 cd2 hostv h M.
Local Abbreviation made p := (Made_at_ whole says p).
Lemma octs_step k : k < M -> exists x, octs (h (S k)) = octs (h k) ++ x.
Proof.
  intros K. destruct (step_px _ _ _ _ _ _ (hi_step _ _ _ _ H k K)) as [E|(Sp & _)]; [exists []; rewrite E; symmetry; apply app_nil_r|].
  destruct (wrote_all _ _ _ _ Sp) as (u & b & t & W). eexists. exact (wrote_text _ _ _ _ _ _ W).
Qed.
Lemma octs_on j k : j <= k -> k <= M -> exists x, octs (h k) = octs (h j) ++ x.
Proof.
  induction 1 as [|k L IH]; intros K; [exists []; symmetry; apply app_nil_r|]. destruct (IH ltac:(lia)) as (x & E). destruct (octs_step k ltac:(lia)) as (y & E'). exists (x ++ y). rewrite E', E. symmetry. apply app_assoc.
Qed.
(** An account is of the moment at which the octet was made. *)
Lemma account_newly k p u b y f : k <= M -> Account h k p u b y f -> Newly whole h (made p) k.
Proof.
  destruct k as [|k]; [intros _ []|]. intros K (t & i & W & -> & E). pose proof (wrote_text _ _ _ _ _ _ W) as T. assert (L : i < len t) by (apply nth_error_Some; congruence). split.
  - apply made_px. rewrite T, length_app. unfold plain. rewrite length_map. lia.
  - intros j J A. apply made_px in A. destruct (octs_on j k ltac:(lia) ltac:(lia)) as (x & Q). rewrite Q, length_app in A. lia.
Qed.
Lemma account_octet k p u b y f : k <= M -> Account h k p u b y f -> nth_error (octs (h M)) p = Some y.
Proof.
  destruct k as [|k]; [intros _ []|]. intros K (t & i & W & -> & E). destruct (octs_on (S k) M K (le_n _)) as (x & Q). rewrite Q, (wrote_text _ _ _ _ _ _ W), <- app_assoc, nth_error_app2 by lia.
  replace (len (octs (h k)) + i - len (octs (h k))) with i by lia. unfold plain. rewrite nth_error_app1 by (rewrite length_map; apply nth_error_Some; congruence). rewrite nth_error_map, E. reflexivity.
Qed.
(** IV1336 *)
Theorem took_taken k p u b y f q' : k <= M -> Account h k p u b y f -> In q' (srcs f) -> Newly whole h (made p) k /\ In (u, (tt, b + q')) (taken_w cd1 cd2 hostv h k).
Proof.
  intros K A I. split; [exact (account_newly _ _ _ _ _ _ K A)|]. destruct k as [|k]; [destruct A|]. destruct A as (t & i & W & _ & E). exact (wrote_in _ _ _ _ _ _ _ _ _ _ W E I).
Qed.
Lemma octs_none : octs (h 0) = [].
Proof. destruct (hi_start _ _ _ _ H) as (_ & _ & (p & o & Ip & _ & _ & Ej)). rewrite Ej. cbn in *. subst p. reflexivity. Qed.
Lemma account_at n p : n <= M -> p < len (octs (h n)) -> exists k u b y f, k <= n /\ Account h k p u b y f.
Proof.
  induction n as [|n IH]; intros K L; [rewrite octs_none in L; cbn in L; lia|]. destruct (Nat.lt_ge_cases p (len (octs (h n)))) as [Lt|Ge]; [destruct (IH ltac:(lia) Lt) as (k & u & b & y & f & K' & A); exists k, u, b, y, f; split; [lia|exact A]|].
  destruct (step_px _ _ _ _ _ _ (hi_step _ _ _ _ H n ltac:(lia))) as [E|(Sp & _)]; [rewrite E in L; lia|]. destruct (wrote_all _ _ _ _ Sp) as (u & b & t & W). pose proof (wrote_text _ _ _ _ _ _ W) as T. rewrite T, length_app in L. unfold plain in L. rewrite length_map in L.
  destruct (nth_error t (p - len (octs (h n)))) as [(y & f)|] eqn:E; [|apply nth_error_None in E; lia]. exists (S n), u, b, y, f. split; [apply le_n|]. exists t, (p - len (octs (h n))). split; [exact W|]. split; [lia|exact E].
Qed.
(** IV1335 *)
Theorem accounted p : p < len (octs (h M)) -> exists k u b y f, k <= M /\ Account h k p u b y f /\ nth_error (octs (h M)) p = Some y.
Proof. intros L. destruct (account_at M p (le_n _) L) as (k & u & b & y & f & K & A). exists k, u, b, y, f. split; [exact K|]. split; [exact A|]. exact (account_octet _ _ _ _ _ _ K A). Qed.
(** What was read in any step before, and not only in this one. *)
Theorem real_before k p u b y f q' : k <= M -> Account h k p u b y f -> In q' (srcs f) -> exists k', k = S k' /\ exists v, nth_error (X.p_cs (px (h k'))) u = Some v /\ b + q' < len (X.u_got v) /\
  (forall q, f = Copy q -> exists z, nth_error (X.u_got v) (b + q) = Some z /\ zo z = y).
Proof.
  destruct k as [|k]; [intros _ []|]. intros K (t & i & W & _ & E) I. exists k. split; [reflexivity|]. destruct (step_px _ _ _ _ _ _ (hi_step _ _ _ _ H k ltac:(lia))) as [Q|(Sp & _)].
  - pose proof (wrote_in _ _ _ _ _ _ _ _ _ _ W E I) as D. rewrite drawn_same in D by (rewrite Q; reflexivity). destruct D.
  - assert (R : X.prun cd1 (zs hostv) (px (h k))) by (exact (px_of _ _ _ _ _ _ (hist_run _ _ _ _ _ _ (wrun_joint c cd1 cd2 hostv h M H) k ltac:(lia)))). destruct (wrote_came _ _ _ _ _ _ _ _ _ _ _ R Sp W E I) as (v & V & L). exists v. split; [exact V|]. split; [exact L|].
    intros q ->. destruct (wrote_copy _ _ _ _ _ _ _ _ _ W E) as (v' & z & V' & Z & Y). rewrite V in V'. injection V' as <-. eauto.
Qed.
(** Written at any later moment, and it still counts for what it was made of:
    so what is sent after a short write is not without its sources. *)
Lemma real_later k m p u b y f q' : k <= m -> m <= M -> says (h m) (Written to_client (S p)) -> Account h k p u b y f -> In q' (srcs f) -> real_took h M tt p u tt (b + q').
Proof. intros K L W A I. split; [exists m; auto|]. exists k, b, y, f, q'. split; [lia|auto]. Qed.
End HISTORY.

(** ** Beside the record *)
Lemma begun_dec w j : Begun_at whole says 0 j w \/ ~ Begun_at whole says 0 j w.
Proof. destruct (on_conn (px w) 0 None (fun v => nth_error (X.u_att v) j)) as [a|] eqn:E; [left; apply begun_px; eauto|right; intros B; apply begun_px in B as (a & E'); pose proof (eq_trans (eq_sym E) E') as X0; discriminate X0]. Qed.
Lemma begun_first (h : nat -> whole) j k : Begun_at whole says 0 j (h k) -> exists k0, k0 <= k /\ Newly whole h (Begun_at whole says 0 j) k0.
Proof.
  induction k as [k IH] using lt_wf_ind. intros B. assert (D : (exists k', k' < k /\ Begun_at whole says 0 j (h k')) \/ forall k', k' < k -> ~ Begun_at whole says 0 j (h k')).
  { clear. induction k as [|k [(k' & L & B)|N]]; [right; lia|left; exists k'; split; [lia|exact B]|]. destruct (begun_dec (h k) j) as [B|B]; [left; exists k; split; [lia|exact B]|right]. intros k' L. destruct (Nat.eq_dec k' k) as [->|Ne]; [exact B|apply N; lia]. }
  destruct D as [(k' & L & B')|N]; [destruct (IH k' L B') as (k0 & L0 & N); exists k0; split; [lia|exact N]|]. exists k. split; [apply le_n|]. split; [exact B|exact N].
Qed.
(** The program of the proxy, with what was said and used on the two
    connections. *)
Definition real_ngx (A B : TRLink.engine) (fa : TRLink.g_X A -> unit) (fb : TRLink.g_X B -> unit) (h : nat -> whole) (M : nat) (t : list (TRLink.jev A B)) : TRLinkReal.real A B :=
  TRLinkReal.Real (TRLink.g_side A (TRLink.dn A B t)) (fun u => TRLink.g_side B (TRLink.ups A B u t)) (real_sent h M) (fun x p u y q => real_took h M (fa x) p u (fb y) q).
Section BESIDE.
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Dom (h M)).
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M).
Variables A B : TRLink.engine.
Hypothesis LB : TRLink.Lawful B.
Variables (e : unit -> TRLink.g_X A) (fa : TRLink.g_X A -> unit) (fb : TRLink.g_X B -> unit).
Hypotheses (One_a : forall x, x = e tt) (One_b : forall y y' : TRLink.g_X B, y = y').
Variables (t : list (TRLink.jev A B)) (nd : nat).
Hypotheses (R : TRLink.JRun A B t) (Rc : TRLink.On_record A B t) (Sn : As_seen c cd1 cd2 hostv h M A B e t nd fb).
Hypothesis Wr : forall n, (exists k, G k (Written to_client n)) -> n <= nd.
Hypothesis As : forall j, TRLink.Is_asked (TRLink.g_side B (TRLink.ups A B 0 t)) j -> exists k a z, G k (Put (Line (Up 0) ToServer) j a z Complete true).
Hypothesis Later : forall u, TRLink.ups A B (S u) t = [].
Theorem registers_seen : TRLinkReal.Registers A B t (real_ngx A B fa fb h M t).
Proof.
  destruct Sn as [Tk Se]. constructor; cbn [TRLinkReal.r_dn TRLinkReal.r_up TRLinkReal.r_sent TRLinkReal.r_took real_ngx].
  - apply TRLinkReal.same_refl.
  - intros u. apply TRLinkReal.same_refl.
  - intros u j o. unfold TRLink.snt_. split.
    + intros (-> & i & k & K & Bg & Sf & ->). destruct (begun_first h j k Bg) as (k0 & K0 & N). pose proof (Se j k0 ltac:(lia) N) as S0. destruct (sent_begun _ _ _ _ _ _ _ (proj1 N)) as (i0 & E0). unfold sent_w in S0. rewrite E0 in S0. cbn in S0.
      pose proof (sent_stays c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do k0 _ _ _ ltac:(lia) E0) as X0. pose proof (sent_stays c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do k _ _ _ K Sf) as X. rewrite X0 in X. injection X as ->. exact S0.
    + intros S. destruct u as [|u].
      2:{ destruct S as (t1 & e0 & d & t2 & E & _). pose proof (Later u) as L. rewrite E, TRLink.ups_app in L. cbn in L. rewrite Nat.eqb_refl in L. destruct (TRLink.ups A B (S u) t1); discriminate L. }
      split; [reflexivity|]. assert (Ak : TRLink.Is_asked (TRLink.g_side B (TRLink.ups A B 0 t)) j).
      { destruct S as (t1 & e0 & d & t2 & E & ((q & Q) & _) & _). exists q. pose proof (TRLink.jrun_up A B LB _ 0 R) as Ru. rewrite E, TRLink.ups_app in *. change (TRLink.ups A B 0 (TRLink.JUp A B 0 e0 d :: t2)) with ([e0] ++ TRLink.ups A B 0 t2) in *. rewrite app_assoc in *. exact (TRLink.gr_asked _ _ (TRLink.g_grows _ LB _ _ Ru) _ _ Q). }
      destruct (As j Ak) as (k & a & z & K & P). destruct (begun_first h j k ltac:(exists a, z; exact P)) as (k0 & K0 & N). pose proof (Se j k0 ltac:(lia) N) as S0. pose proof (TRLink.sent_one _ _ LB _ _ _ _ _ R S S0) as E. unfold sent_w in E. destruct (sent_for (px (h k0)) 0 j) as [i|] eqn:Ei; [|discriminate E]. injection E as ->.
      exists i, k0. split; [lia|]. split; [exact (proj1 N)|]. split; [exact Ei|reflexivity].
  - exact Rc.
  - intros x p u y q ((m & Lm & Wm) & k & b & y0 & f & q' & K & Ac & I & ->). destruct (took_taken h M H _ _ _ _ _ _ _ K Ac I) as (N & Dr). assert (Lp : p < nd) by (apply Wr; exists m; split; assumption).
    destruct (Tk p k Lp K N) as (l & Rl & El). exists l. rewrite (One_a x). split; [exact Rl|]. rewrite <- El in Dr. apply in_map_iff in Dr as ((u1 & y1 & q1) & [= -> _ ->] & J). rewrite (One_b y y1). exact J.
Qed.
End BESIDE.

Section LINKS.
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Dom (h M)).
Variables (cc cu : ccfg) (sc su : scfg) (qu : list (request * bytes)).
Hypothesis Ke : Kept cd1 cd2 hostv h M cc cu sc su qu.
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M).
Local Abbreviation rd := (FvHttp.QARead.std sc).
Local Abbreviation ru := (FvHttp.QARead.std su).
Local Abbreviation Sd := (FvHttp.QABound.solid_std sc).
Local Abbreviation Su := (FvHttp.QABound.solid_std su).
Lemma unit_one (x y : unit) : x = y. Proof. now destruct x, y. Qed.
(** IV1337 *)
Theorem ngx_registers : let A := TRLinks.engine1 rd cc sc in let B := TRLinks.engine1 ru cu su in exists t : list (TRLink.jev A B),
  let r := real_ngx A B (fun x => x) (fun x => x) h M t in
  TRLink.JRun A B t /\ TRLinkReal.Registers A B t r /\ ~ TRLink.Link_desync A B t /\ ~ TRLinkReal.Real_desync A B r /\
  Part_seen rd cc sc G Down (TRLink.dn A B t) /\ Part_seen ru cu su G (Up 0) (TRLink.ups A B 0 t).
Proof.
  intros A B. destruct (ngx_link c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do cc cu sc su qu Ke) as (t & R & Rc & N & Pd & Pu & Lt & Sn). exists t. cbv zeta.
  assert (Rg : TRLinkReal.Registers A B t (real_ngx A B (fun x => x) (fun x => x) h M t)).
  { refine (registers_seen h M H Do A B (TRLinks.lawful1 ru cu su Su) (fun x => x) _ _ (fun x => unit_one _ _) unit_one t _ R Rc Sn (fun n => proj1 (ps_wrote _ _ _ _ _ _ Pd n)) _ Lt).
    intros j (q & Q). apply (asked_old _ _ _ _ _ _ Pu) in Q as (k & a & z & _ & P). eauto. }
  split; [exact R|]. split; [exact Rg|]. split; [exact N|]. split; [exact (TRLinkReal.registered_safe _ _ _ _ Rg N)|auto].
Qed.
(** IV1338 *)
Theorem ngx_registers_part : let A := V.engine_part rd cc sc in let B := V.engine_part ru cu su in exists (t : list (TRLink.jev A B)) d0 u0,
  let r := real_ngx A B (fun x => x) (fun x => x) h M t in
  TRLink.JRun A B t /\ TRLinkReal.Registers A B t r /\ ~ TRLink.Link_desync A B t /\ ~ TRLinkReal.Real_desync A B r /\
  Full_seen rd cc sc G Down (TRLink.dn A B t) d0 /\ Full_seen ru cu su G (Up 0) (TRLink.ups A B 0 t) u0 /\
  forall p i, Used_c G Down tt p i -> (exists l, TRLink.Rec_of A B t tt p (Some l)) /\ forall u y q, real_took h M tt p u y q -> exists q' j,
    TRRelay.s_for (V.part_side ru cu su (TRLink.ups A B u t)) y q q' /\ TRRelay.s_deeds (V.part_side ru cu su (TRLink.ups A B u t)) (TRDesync.Asked q' j) /\ real_sent h M u j (TROrigin.ClientRequest i).
Proof.
  intros A B. destruct (ngx_link_part c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do cc cu sc su qu Ke) as (t & d0 & u0 & R & Rc & N & Fd & Fu & Lt & Sn & _). exists t, d0, u0. cbv zeta.
  pose proof (V.part_lawful rd cc sc Sd) as LA. pose proof (V.part_lawful ru cu su Su) as LB.
  assert (Rg : TRLinkReal.Registers A B t (real_ngx A B (fun x => x) (fun x => x) h M t)).
  { refine (registers_seen h M H Do A B LB (fun x => x) _ _ (fun x => unit_one _ _) unit_one t _ R Rc Sn _ _ Lt).
    - intros n W. rewrite <- (proj1 (fu_same _ _ _ _ _ _ _ Fd)). exact (proj1 (ps_wrote _ _ _ _ _ _ (fu_seen _ _ _ _ _ _ _ Fd) n) W).
    - intros j (q & Q). apply V.old_asked, TRLinks.asked1 in Q. assert (Q' : TRRelay.s_deeds (TRLinks.pledge1 ru cu su u0) (TRDesync.Asked q j)) by (apply TRLinks.asked1; rewrite (proj1 (fu_same _ _ _ _ _ _ _ Fu)); exact Q). clear Q. rename Q' into Q. apply (asked_old _ _ _ _ _ _ (fu_seen _ _ _ _ _ _ _ Fu)) in Q as (k & a & z & _ & P). eauto. }
  split; [exact R|]. split; [exact Rg|]. split; [exact N|]. split; [exact (TRLinkReal.registered_safe _ _ _ _ Rg N)|]. split; [exact Fd|]. split; [exact Fu|]. intros p i U.
  assert (T : TRRelay.s_takes (TRLink.g_side A (TRLink.dn A B t)) tt p i) by exact (proj2 (fu_used _ _ _ _ _ _ _ Fd p i) U).
  assert (Gd : TRLink.Goods A B t) by (split; [exact Logic.I|intros u; exact Logic.I]).
  destruct (TRLinkReal.registered_source A B LA LB t _ Rg R Gd tt p i N T) as (Rl & Hl). split; [exact Rl|]. intros u y q Tk. destruct (Hl u y q Tk) as (q' & j & S1 & S2 & S3). exists q', j. auto.
Qed.
End LINKS.
End WHOLE.
