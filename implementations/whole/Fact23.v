(** * DELTA-23-A (file Fact23): the facts that SD 2.3 asks for, read off
      executions of nginx in front of nginx that are there

    [TRLinkReal.Registers] sets a program's own sources beside an execution
    of SD 2.1, and [FS23Take.Registers23_] beside one of SD 2.3.  For two
    connections of HTTP/1.1 both are about the same executions.

    - [facts23]: what a program keeps, for SD 2.3: the sides are read as
      SD 2.3 reads them, what was sent for which request and what each octet
      was taken from are the program's own, as before;
    - [facts23_registers]: registered for SD 2.1, then for SD 2.3;
      [facts23_same]: who used, made and asked what is the same on both
      sides, only the ends of the messages are read anew;
      [facts23_source]: the source of each octet that was used;
      [never_soon]: none is passed on before its request began;
      [all_covered]: nothing is promised on HTTP/1.1;
    - [ngx_facts23]: so for every history of [ClientRun.whist] in its domain
      that keeps its connections;
    - [read_facts23]: one of them.  The client has read two responses, and
      uses the first octet of the status code of the second for its second
      request.  nginx had copied it from the connection to the origin, and
      the origin made it for the request that nginx had sent for that one;
    - [part_facts23]: another: the second response is there in part, and the
      client uses the same octet.  Its source is on record as before, but of
      the use there is nothing: the client of [TRMade1.RRun] uses octets of
      responses that it has read to their end.  This is of the HTTP/1.1
      connection in SD 2.3 and not of nginx: [TRPart1.engine_part] has the
      use, and SD 2.3 has no entry for it.

    No verdict of SD 2.3 is stated here.  One client.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRCommon TROrigin TRDesync TRRelay TRLink TRLinks TRMade1 TRPart1 TRLinkReal TRHop TRTalk QARead QABound HFXInst HFXOctets FSCandSide FSFinalNine FSTake FS23Nine FS23Take.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require NgxProxy.
From DMJoint Require PairRun PairTwo.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun ClientOwn WholeLined ConnSide ConnDrawn OverText OverNgx WholeConn WholeWit OverWit LinkRun WholeLinks PartSeen PartFull PartText PartHeld PartNgx PartLink PartWhole PartWit TakenFrom TakenLink TakenWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import PairRun PairTwo.
Set Default Goal Selector "!".
Module L := FvHttp.TRLink.
Module LS := FvHttp.TRLinks.
Module R1 := FvHttp.TRLinkReal.
Module M := FvHttp.TRMade1.
Module Hp := FvHttp.TRHop.
Module T := FvHttp.TRDesync.
Module FJ := FvHttp.TRRelay.
Module F23 := FvHttp.FS23Nine.
Module K23 := FvHttp.FS23Take.
Module S22 := FvHttp.FSCandSide.
Local Abbreviation len := List.length.
Local Abbreviation to_client := (Line Down ToClient).
Local Abbreviation H1 := FvHttp.TRTalk.Http1.

Local Coercion FvHttp.FSTake.r_real : FvHttp.FSTake.real22 >-> R1.real.

(** ** From SD 2.1 to SD 2.3, for two connections of HTTP/1.1 *)
Section Two.
Variables (rd ru : FvHttp.QARead.rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : FvHttp.QABound.Solid rd.
Hypothesis Su : FvHttp.QABound.Solid ru.
Local Abbreviation A := (LS.engine1 rd cd sd).
Local Abbreviation B := (LS.engine1 ru cu su).
Local Abbreviation sA := (S22.side22 rd cd sd).
Local Abbreviation sB := (S22.side22 ru cu su).
Definition facts23 (t : list (L.jev A B)) (r : R1.real A B) : FvHttp.FSTake.real22 A B :=
  FvHttp.FSTake.Real22 A B (@R1.Real A B (sA (L.dn A B t)) (fun c => sB (L.ups A B c t)) (R1.r_sent r) (R1.r_took r))
    (fun c j => exists x p y p', R1.r_took r x p c y p' /\ FvHttp.FSTake.Soon_at A B sA sB t x p c y p' j) (F23.Sd23_open rd ru cd sd cu su H1 H1 t).
Theorem facts23_registers t r : R1.Registers A B t r -> K23.Registers23_ rd ru cd sd cu su H1 H1 t (facts23 t r).
Proof.
  intros [_ _ C K D]. constructor; cbn [facts23 FvHttp.FSTake.r_real FvHttp.FSTake.r_soon FvHttp.FSTake.r_open R1.r_dn R1.r_up R1.r_sent R1.r_took].
  - apply R1.same_refl.
  - intros c. apply R1.same_refl.
  - exact C.
  - exact K.
  - exact D.
  - intros c j. reflexivity.
  - reflexivity.
Qed.
(** Only the ends of messages are read in another way. *)
Lemma same_uses r cc sc (t : list M.rev1) : let s := LS.pledge1 r cc sc t in let s' := S22.side22 r cc sc t in
  (forall x p n, FJ.s_takes s x p n <-> FJ.s_takes s' x p n) /\ (forall x p q, FJ.s_for s x p q <-> FJ.s_for s' x p q) /\ (forall x p, FJ.s_none s x p <-> FJ.s_none s' x p) /\
  (forall q j, FJ.s_deeds s (T.Asked q j) <-> FJ.s_deeds s' (T.Asked q j)).
Proof. intros s s'. repeat split; auto; intros H; [apply LS.asked1 in H; now apply S22.asked22|apply S22.asked22 in H; now apply LS.asked1]. Qed.
Theorem facts23_same t r : R1.Registers A B t r -> let f := facts23 t r in
  (forall x p n, FJ.s_takes (R1.r_dn r) x p n <-> FJ.s_takes (R1.r_dn f) x p n) /\
  (forall c x p q, FJ.s_for (R1.r_up r c) x p q <-> FJ.s_for (R1.r_up f c) x p q) /\
  (forall c q j, FJ.s_deeds (R1.r_up r c) (T.Asked q j) <-> FJ.s_deeds (R1.r_up f c) (T.Asked q j)).
Proof.
  intros G f. destruct (R1.rg_dn _ _ _ _ G) as [D1 D2]. split; [|split].
  - intros x p n. refine (iff_trans _ (proj1 (same_uses rd cd sd (L.dn A B t)) x p n)). split; [apply (R1.wi_takes _ _ D1)|apply (R1.wi_takes _ _ D2)].
  - intros c x p q. destruct (R1.rg_up _ _ _ _ G c) as [U1 U2]. refine (iff_trans _ (proj1 (proj2 (same_uses ru cu su (L.ups A B c t))) x p q)). split; [apply (R1.wi_for _ _ U1)|apply (R1.wi_for _ _ U2)].
  - intros c q j. destruct (R1.rg_up _ _ _ _ G c) as [U1 U2]. refine (iff_trans _ (proj2 (proj2 (proj2 (same_uses ru cu su (L.ups A B c t)))) q j)). split; [apply (R1.wi_deeds _ _ U1)|apply (R1.wi_deeds _ _ U2)].
Qed.
Theorem facts23_source t r x p n : R1.Registers A B t r -> L.JRun A B t -> ~ L.Link_desync A B t -> let f := facts23 t r in FJ.s_takes (R1.r_dn f) x p n ->
  (exists l, L.Rec_of A B t x p (Some l)) /\ forall c y p', R1.r_took f x p c y p' ->
    exists q' j, FJ.s_for (R1.r_up f c) y p' q' /\ FJ.s_deeds (R1.r_up f c) (T.Asked q' j) /\ R1.r_sent f c j (TROrigin.ClientRequest n).
Proof.
  intros G R N f Tk. destruct (facts23_same t r G) as (Q1 & Q2 & Q3). apply Q1 in Tk.
  destruct (R1.registered_source A B (LS.lawful1 rd cd sd Sd) (LS.lawful1 ru cu su Su) t r G R (conj Logic.I (fun _ => Logic.I)) x p n N Tk) as (Rc & H). split; [exact Rc|].
  intros c y p' T0. destruct (H c y p' T0) as (q' & j & F1 & A1 & S1). exists q', j. split; [now apply Q2|]. split; [now apply Q3|exact S1].
Qed.
(** Nothing is passed on before its request began: over HTTP/1.1 a request is
    there as soon as an octet can be for it. *)
Theorem never_soon t r c j : ~ FvHttp.FSTake.r_soon A B (facts23 t r) c j.
Proof.
  intros (x & p & y & p' & _ & (t1 & e & ds & t2 & q' & _ & _ & _ & _ & As & N)). apply N. exists q'. apply (proj2 (proj2 (proj2 (same_uses ru cu su (L.ups A B c t1)))) q' j). exact As.
Qed.
Theorem all_covered t : F23.Covered rd ru cd sd cu su H1 H1 t.
Proof. split; [exact Logic.I|intros c; exact Logic.I]. Qed.
End Two.

(** ** Every history of the pair *)
Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Variables (h : nat -> whole cd1 cd2 hostv) (M0 : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M0) (Do : Domain_w cd1 cd2 hostv (h M0)).
Variables (cc cu : ccfg) (sc su : scfg) (qu : list (request * bytes)).
Hypothesis Ke : Kept cd1 cd2 hostv h M0 cc cu sc su qu.
Local Abbreviation rd := (FvHttp.QARead.std sc).
Local Abbreviation ru := (FvHttp.QARead.std su).
Local Abbreviation A := (LS.engine1 rd cc sc).
Local Abbreviation B := (LS.engine1 ru cu su).
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M0).
Definition kept23 (t : list (L.jev A B)) : FvHttp.FSTake.real22 A B := facts23 rd ru cc sc cu su t (real_ngx c cd1 cd2 hostv A B (fun x => x) (fun x => x) h M0 t).
Record Shown23 (t : list (L.jev A B)) : Prop := mkShown23 {
  sh_run : L.JRun A B t;
  sh_reg : K23.Registers23_ rd ru cc sc cu su H1 H1 t (kept23 t);
  sh_cov : F23.Covered rd ru cc sc cu su H1 H1 t;
  sh_down : Part_seen rd cc sc G Down (L.dn A B t);
  sh_up : Part_seen ru cu su G (Up 0) (L.ups A B 0 t);
  sh_from : forall p n, FJ.s_takes (R1.r_dn (kept23 t)) tt p n -> forall u y p', R1.r_took (kept23 t) tt p u y p' ->
    exists q' j, FJ.s_for (R1.r_up (kept23 t) u) y p' q' /\ FJ.s_deeds (R1.r_up (kept23 t) u) (T.Asked q' j) /\ R1.r_sent (kept23 t) u j (TROrigin.ClientRequest n) }.
Theorem ngx_facts23 : exists t, Shown23 t.
Proof.
  destruct (ngx_registers c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M0 H Do cc cu sc su qu Ke) as (t & R & Rg & N & _ & Pd & Pu). exists t. constructor.
  - exact R.
  - exact (facts23_registers rd ru cc sc cu su t _ Rg).
  - apply all_covered.
  - exact Pd.
  - exact Pu.
  - intros p n Tk. exact (proj2 (facts23_source rd ru cc sc cu su (FvHttp.QABound.solid_std sc) (FvHttp.QABound.solid_std su) t _ tt p n Rg R N Tk)).
Qed.
(** The same octets, seen in two executions: who made and asked what. *)
Lemma made_over t1 t2 p q : len (M.labels t1) = Hp.wrote_ (M.conn t1) -> Part_seen ru cu su G (Up 0) t1 -> Part_seen ru cu su G (Up 0) t2 -> M.Made_for t1 tt p q -> M.Made_for t2 tt p q.
Proof.
  intros Ll P1 P2 (k & j & y & O & Ri & N & ->).
  assert (L1 : p < Hp.wrote_ (M.conn t1)) by (rewrite <- Ll; apply nth_error_Some; unfold M.Octet in O; congruence).
  assert (L2 : p < Hp.wrote_ (M.conn t2)) by (apply (ps_wrote _ _ _ _ _ _ P2), (ps_wrote _ _ _ _ _ _ P1); exact L1).
  destruct (proj1 (ps_made _ _ _ _ _ _ P2 p j L2) (proj2 (ps_made _ _ _ _ _ _ P1 p j L1) (ex_intro _ k (conj O Ri)))) as (k2 & O2 & Ri2).
  destruct (proj1 (ps_ask _ _ _ _ _ _ P2 j _ _) (proj2 (ps_ask _ _ _ _ _ _ P1 j _ _) (ex_intro _ y (conj N (conj eq_refl eq_refl))))) as (y2 & N2 & Q & _).
  exists k2, j, y2. split; [exact O2|]. split; [exact Ri2|]. split; [exact N2|now rewrite Q].
Qed.
Lemma asked_over t1 t2 q j : Part_seen ru cu su G (Up 0) t1 -> Part_seen ru cu su G (Up 0) t2 -> LS.pledged_deeds ru cu su (M.conn t1) (T.Asked q j) -> S22.cand_deeds ru cu su (M.conn t2) (T.Asked q j).
Proof.
  intros P1 P2 Q. apply LS.asked1 in Q as (y & N & ->). apply S22.asked22.
  destruct (proj1 (ps_ask _ _ _ _ _ _ P2 j _ _) (proj2 (ps_ask _ _ _ _ _ _ P1 j _ _) (ex_intro _ y (conj N (conj eq_refl eq_refl))))) as (y2 & N2 & Q & _). exists y2. split; [exact N2|now rewrite Q].
Qed.
End WHOLE.

(** ** One octet, in two histories *)
Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cw := (cw ro lv).
Local Abbreviation whole := (whole cdp cdr hostb).
Local Abbreviation Dom := (Domain_w cdp cdr hostb).
Local Abbreviation Whist := (whist cw cdp cdr hostb).
Variables (cc cu : ccfg) (sc su : scfg).
Hypotheses (Pc : c_persist cc = true /\ k_persist sc = true /\ k_lv sc = Must) (Pu : c_persist cu = true /\ k_persist su = true /\ k_lv su = Must).
Local Abbreviation rd := (FvHttp.QARead.std sc).
Local Abbreviation ru := (FvHttp.QARead.std su).
Local Abbreviation A := (LS.engine1 rd cc sc).
Local Abbreviation B := (LS.engine1 ru cu su).
Local Abbreviation kept h M0 t := (kept23 cw cdp cdr hostb h M0 cc cu sc su t).
(** The client used octet [n1 + 9] for its request 1; here is where it came
    from, in the terms of SD 2.3. *)
Definition Sourced (h : nat -> whole) (M0 : nat) (t : list (L.jev A B)) : Prop :=
  Used_c (Upto_w cw cdp cdr hostb h M0) Down tt (n1 + 9) 1 /\
  exists k b y q, k <= M0 /\ Account cdp cdr hostb h k (n1 + 9) 0 b y (Copy q) /\ R1.r_took (kept h M0 t) tt (n1 + 9) 0 tt (b + q) /\ L.drew_ A B t tt (n1 + 9) 0 tt (b + q) /\
  exists q' j, FJ.s_for (R1.r_up (kept h M0 t) 0) tt (b + q) q' /\ FJ.s_deeds (R1.r_up (kept h M0 t) 0) (T.Asked q' j) /\ R1.r_sent (kept h M0 t) 0 j (TROrigin.ClientRequest 1).
Section THIS.
Variables (h : nat -> whole) (M0 : nat).
Hypotheses (H : Whist h M0) (Do : Dom (h M0)) (Bo : Both (w_j (h M0))).
Local Abbreviation G := (Upto_w cw cdp cdr hostb h M0).
Local Abbreviation Lw := (whole_lined cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M0 H Do).
Lemma both_sourced qu t g z : Kept cdp cdr hostb h M0 cc cu sc su qu -> Shown23 cw cdp cdr hostb h M0 cc cu sc su t -> G M0 (Got to_client 1 n1 z g true) -> n1 + 9 < z -> G M0 (Paired Down 1 1) -> Sourced h M0 t.
Proof.
  intros Ke Sh Gt Lz Pr. assert (U : Used_c G Down tt (n1 + 9) 1) by (exists M0, 1, n1, z, g, true; split; [exact Gt|split; [lia|exact Pr]]). split; [exact U|].
  destruct (code_sourced ro lv h M0 H Do Bo) as (k & b & y & q & K & Ac).
  assert (Tk : real_took cw cdp cdr hostb h M0 tt (n1 + 9) 0 tt (b + q)).
  { destruct (li_got _ Lw _ _ _ _ _ _ _ Gt) as [(X0 & _)|(z' & g' & _ & _ & Wr & _)]; [discriminate X0|]. refine (real_later cw cdp cdr hostb h M0 k M0 _ _ _ _ (Copy q) q K (le_n _) (proj2 (li_written _ Lw _ _ _ _ Wr _)) Ac (or_introl eq_refl)). lia. }
  exists k, b, y, q. split; [exact K|]. split; [exact Ac|]. split; [exact Tk|]. split; [exact (FvHttp.FSTake.r2_took _ _ _ _ _ _ _ (sh_reg _ _ _ _ _ _ _ _ _ _ _ Sh) _ _ _ _ _ Tk)|].
  destruct (ngx_registers_part cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M0 H Do cc cu sc su qu Ke) as (t' & d0 & u0 & R & _ & _ & _ & _ & Fu & Sr).
  destruct (proj2 (Sr _ _ U) 0 tt (b + q) Tk) as (q' & j & F1 & A1 & S1). exists q', j.
  destruct (L.jrun_up _ _ (V.part_lawful ru cu su (FvHttp.QABound.solid_std su)) _ 0 R) as (bb & Rb). apply V.prun_bare in Rb.
  assert (Ll : len (M.labels u0) = Hp.wrote_ (M.conn u0)). { destruct (fu_same _ _ _ _ _ _ _ Fu) as (Ec & El & _). rewrite Ec, El. exact (M.labels_len _ _ _ _ _ Rb). }
  split; [|split; [|exact S1]].
  - refine (made_over cw cdp cdr hostb h M0 cu su u0 _ _ _ Ll (fu_seen _ _ _ _ _ _ _ Fu) (sh_up _ _ _ _ _ _ _ _ _ _ _ Sh) _). apply (made_t _ _ _ _ _ _ _ Fu). exact F1.
  - refine (asked_over cw cdp cdr hostb h M0 cu su u0 _ _ _ (fu_seen _ _ _ _ _ _ _ Fu) (sh_up _ _ _ _ _ _ _ _ _ _ _ Sh) _). rewrite (proj1 (fu_same _ _ _ _ _ _ _ Fu)). apply V.old_asked in A1. exact A1.
Qed.
End THIS.
(** Read to its end: who used the octet is on record too. *)
Theorem read_facts23 : exists h M0 t, Whist h M0 /\ Dom (h M0) /\ Shown23 cw cdp cdr hostb h M0 cc cu sc su t /\ Sourced h M0 t /\ FJ.s_takes (R1.r_dn (kept h M0 t)) tt (n1 + 9) 1.
Proof.
  destruct (two_whole ro lv) as (h & M0 & H & Do & La). pose proof La as (Et & Ek & Bo).
  assert (Ke : exists qu, Kept cdp cdr hostb h M0 cc cu sc su qu).
  { destruct (up_kept h M0 Do (k_proxy su) Bo) as (qu & As & _ & Ku). exists qu.
    assert (Ow : forall e, In e [D.OutEv 0 true wdown D.Whole; D.OutEv 1 true NgxNormal.wtext D.Whole] -> D.e_no e < 2) by (intros e [<-|[<-|[]]]; cbn; lia).
    assert (Mo : forall u q, Near u -> asked_on cdp cdr hostb u (h M0) q -> taken_n (srv cdp cdr hostb h M0 u) <= len q).
    { intros u q Nu Q. destruct (near_so cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M0 H Do u q Nu Q) as (m & pa & So). eapply PartConn.so_most. exact So. }
    constructor; [exact Pc|exact Pu|exact As| |].
    - assert (Es : map (fun x => (asked_at x, text_at x)) (starts_of (w_t (h M0))) = [(rq1, cl1); (rq2, cl2)]) by (rewrite Et; vm_compute; reflexivity).
      pose proof (Mo Down _ (or_introl eq_refl) eq_refl) as Ln. rewrite Es in Ln |- *. apply keeps_part; [exact Ln|exact (down_keeps h M0 La _)|]. cbn [gave_on]. rewrite (proj1 (bo_down _ Bo)). exact Ow.
    - apply keeps_part; [exact (Mo (Up 0) _ (or_intror eq_refl) As)|exact Ku|]. cbn [gave_on]. rewrite (proj1 (bo_origin _ Bo)). pose proof (Forall2_length (proj1 As)) as Le. unfold asked in Le. rewrite (proj1 (bo_conn _ Bo)) in Le. cbn in Le. rewrite <- Le. exact Ow. }
  destruct Ke as (qu & Ke). destruct (ngx_facts23 cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M0 H Do cc cu sc su qu Ke) as (t & Sh). exists h, M0, t.
  assert (Gt : Upto_w cw cdp cdr hostb h M0 M0 (Got to_client 1 n1 (n1 + n2) Complete true)) by (split; [apply le_n|right; rewrite Et, Ek; left; split; [reflexivity|exists 1; vm_compute; reflexivity]]).
  assert (Pr : Upto_w cw cdp cdr hostb h M0 M0 (Paired Down 1 1)) by (split; [apply le_n|right; rewrite Et, Ek; left; exists n1, (n1 + n2), true; vm_compute; reflexivity]).
  assert (L9 : n1 + 9 < n1 + n2) by (apply Nat.ltb_lt; vm_compute; reflexivity).
  split; [exact H|]. split; [exact Do|]. split; [exact Sh|]. split; [exact (both_sourced h M0 H Do Bo qu t _ _ Ke Sh Gt L9 Pr)|].
  apply (ps_used _ _ _ _ _ _ (sh_down _ _ _ _ _ _ _ _ _ _ _ Sh)). exists M0, 1, n1, (n1 + n2), true. split; [exact Gt|]. split; [lia|exact Pr].
Qed.
(** There in part: the source is on record, and the use is not. *)
Theorem part_facts23 : exists h M0 t, Whist h M0 /\ Dom (h M0) /\ Shown23 cw cdp cdr hostb h M0 cc cu sc su t /\ Sourced h M0 t /\ forall n, ~ FJ.s_takes (R1.r_dn (kept h M0 t)) tt (n1 + 9) n.
Proof.
  destruct (two_part ro lv) as (h & M0 & H & Do & Et & Ek & Bo). destruct (part_kept ro lv h M0 H Do Et Bo cc cu sc su Pc Pu) as (qu & Ke).
  destruct (ngx_facts23 cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M0 H Do cc cu sc su qu Ke) as (t & Sh). exists h, M0, t. destruct (has_part ro lv h M0 Et Ek) as (Gt & Pr).
  split; [exact H|]. split; [exact Do|]. split; [exact Sh|]. split; [exact (both_sourced h M0 H Do Bo qu t _ _ Ke Sh Gt ltac:(lia) Pr)|].
  intros n Tk. apply (ps_used _ _ _ _ _ _ (sh_down _ _ _ _ _ _ _ _ _ _ _ Sh)) in Tk as (k & i & a & z & f & Gc & Lp & _).
  pose proof (whole_lined cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M0 H Do) as Ln. pose proof Gc as (K & [X0|T0]); [discriminate X0|].
  destruct T0 as [(_ & j & N)|(_ & (q & os & v & mi & st & rs & fs & x1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & [(X0 & _)|(X0 & _)]))]; try discriminate X0.
  assert (Li : i < len (taken_of (w_t (h k)))) by (apply nth_error_Some; congruence). pose proof (proj1 (ClientTold.goes_on cw cdp cdr hostb h M0 H k M0 K (le_n M0))) as Up1. rewrite Et in Up1. change (len (taken_of t4)) with 1 in Up1. assert (i = 0) as -> by lia.
  assert (G0 : Upto_w cw cdp cdr hostb h M0 M0 (Got to_client 0 0 n1 Complete true)) by (split; [apply le_n|right]; rewrite Et, Ek; left; split; [reflexivity|exists 0; vm_compute; reflexivity]).
  destruct (li_got _ Ln _ _ _ _ _ _ _ Gc) as [(X0 & _)|(z1 & g1 & P1 & _ & _ & E1)]; [discriminate X0|]. destruct (li_got _ Ln _ _ _ _ _ _ _ G0) as [(X0 & _)|(z2 & g2 & P2 & _ & _ & E2)]; [discriminate X0|].
  destruct (E1 eq_refl) as [-> ->]. destruct (E2 eq_refl) as [-> <-]. destruct (li_full _ Ln _ _ _ _ _ _ _ _ _ _ _ P2 P1) as (Q & _). lia.
Qed.
End WIT.
