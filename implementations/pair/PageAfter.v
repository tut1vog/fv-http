(** * IV1299, IV1300 (file PageAfter): nginx as a proxy, at a refusal of its
      client and behind it

    [NgxProxyWide.pwide] has all the steps of the proxy with its refusals.
    From a state without a refusal, for a client whose request is never read
    in the form of HTTP/0.9 ([RefusalSeen.not_nine]), there are two ways on
    ([refuse_or], IV1299): a step as before, or the page of a refusal
    ([After p p']: [p] is where it stood, [p'] where it is).

    [after_stays] (IV1300): behind that, [p] is kept.  The connections to the
    servers show what they showed at [p]; the client has one response more,
    and that is the page: it is whole, the proxy made it itself, and it is
    for the request behind those that were read whole.

    [wide_shows]: in all of this no response that the client was given is
    changed.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import NgxLife.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead PairFacts PairStop Refused RefusedReads BothRefuse.
From IVPair Require PairInst RefusedLined ClientRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module W := DMNgxProxy.NgxProxyWide.
Module O := DMNginx.NgxOrigin.
Local Abbreviation len := List.length.

Section PROXY.
Variables (cd : D.code) (hostv : bytes).
Local Abbreviation host := (ReqLineStep.zs hostv).
Local Abbreviation Prun := (X.prun cd host).
Local Abbreviation wide := (W.pwide cd host).
(** The page [e] of the refusal of the request that [n] was reading. *)
Record Page (n : D.st) (e : D.out_ev) : Prop := mkPage {
  pg_no : D.e_no e = len (D.s_lives n); pg_final : D.e_final e = true; pg_whole : D.e_upto e = D.Whole; pg_some : D.e_text e <> [];
  pg_refused : exists o s2 z hd nine r, D.s_cur n = Some o /\ D.o_left o = true /\ D.o_sent o = false /\ NR.refuses cd (D.o_c o) s2 z hd nine /\ O.resp_ok r /\ 400 <= O.r_code r /\ D.e_text e = NR.refusal hd nine r }.
Record After (p p' : X.pst) : Prop := mkAfter {
  af_run : Prun p; af_twin : Twin p p'; af_ref : W.Refusal p'; af_tx : X.p_tx p = None; af_open : D.s_shut (X.p_n p) = false;
  af_src : X.p_src p' = X.p_src p ++ [(len (D.s_resp (X.p_n p)), None)];
  af_page : exists e, D.s_resp (X.p_n p') = D.s_resp (X.p_n p) ++ [e] /\ Page (X.p_n p) e;
  af_half : exists o, D.s_cur (X.p_n p') = Some o /\ scan (D.o_c o) = None;
  af_text : NgxFacts.Text (X.p_n p') }.
(** What is given to the client is the texts in their order. *)
Lemma prun_text p : Prun p -> NgxFacts.Text (X.p_n p).
Proof.
  induction 1 as [|s s' _ IH S]; [exact NgxFacts.text0|]. destruct (XL.pstep_moves _ _ _ _ S) as [->|[Sd|h b u A|x u A]]; [exact IH|exact (NgxFacts.side_text _ _ _ Sd IH)|exact (NgxFacts.answer_text _ _ _ _ _ A IH)|exact (XF.piece_text _ _ _ _ A IH)].
Qed.
Lemma tail_text p p' : W.Refusal p -> wide p p' -> NgxFacts.Text (X.p_n p) -> NgxFacts.Text (X.p_n p').
Proof.
  intros (C & T & _) H Tx. pose proof C as (x & Ex & Ha & _ & So & _). assert (V : ~ W.ServesNine (X.p_n p)) by (intros (y & v & Ey & Hy & _); congruence).
  destruct H as [s s' S _|n n' cs sr L N|n cs sr a b _ _ _ _ _|n n' cs sr N|n n' cs sr no x0 p k ca u h d m o1 l c1 fr mk N|n n' cs sr N O|n n' cs sr no x0 p k ca u N E O|n n' cs sr no x0 p N O]; try contradiction; cbn [X.p_n X.p_tx] in *.
  - destruct (W.closing_only _ _ _ _ S C T) as (_ & _ & [->|Sd] & _); [exact Tx|exact (NgxFacts.side_text _ _ _ Sd Tx)].
  - exact (NR.last_text _ _ _ L Tx).
  - exact Tx.
  - destruct (W.nines_facts _ _ _ N) as (o0 & _ & l & E & _ & _ & _ & _ & _ & _ & _ & S0 & _). congruence.
Qed.
Lemma refuses_scan s s2 z hd nine : NR.refuses cd s s2 z hd nine -> scan s2 = None.
Proof. intros R. destruct (NR.refuses_step _ _ _ _ _ _ R) as (_ & _ & _ & _ & e & Q & H). unfold scan. rewrite Q. destruct e; try reflexivity. destruct H as [H|[H|(w0 & H)]]; discriminate H. Qed.
Definition NoNine (n : D.st) : Prop := forall o v, D.s_cur n = Some o -> D.o_left o = true -> c_ph (D.o_c o) <> PEnd (E09 v).
(** IV1299 *)
Theorem refuse_or p p' : Prun p -> NoNine (X.p_n p) -> wide p p' -> X.pstep cd host p p' \/ After p p'.
Proof.
  intros R Nn H. assert (V : ~ W.ServesNine (X.p_n p)) by (intros (y & v & Ey & Hy & P); exact (W.run_versioned _ _ _ R y v Ey Hy P)). pose proof (W.old_is_wide _ _ _ R) as Rw.
  destruct H as [s s' S _|n n' cs sr L N|n cs sr a b C _ _ _ _|n n' cs sr N|n n' cs sr no x p k ca u h d m o1 l c1 fr mk N|n n' cs sr N O|n n' cs sr no x p k ca u N E O|n n' cs sr no x p N O]; try contradiction; cbn [X.p_n] in *.
  - left. exact S.
  - right. destruct (W.refusal_local _ _ _ _ _ _ Rw L N) as (_ & Rf & _). destruct (NR.last_at _ _ _ L) as (_ & _ & _ & _ & _ & _ & _ & Sh & _ & _ & _ & _ & _ & _ & El & Eg & _).
    split; cbn [X.p_n X.p_cs X.p_tx X.p_src]; [exact R|split; cbn [X.p_n X.p_cs]; [exact El|exact Eg|apply W.rests_refl]|exact Rf|reflexivity|exact Sh|reflexivity| | |].
    + destruct L as [s s2 z hd nine kp bg at0 tb nx out g w t ls E F h b r H1 H2 H3 H4 H5 H6 H7|s v kp bg at0 tb nx out g w t ls E F h b H]; [|destruct (Nn _ v eq_refl eq_refl H)]. eexists. split; [reflexivity|].
      split; cbn [D.e_no D.e_final D.e_upto D.e_text D.s_lives D.s_cur]; try reflexivity; [intros Q; apply app_eq_nil in Q as (Q & _); exact (H7 Q)|]. do 6 eexists. split; [reflexivity|]. do 2 (split; [reflexivity|]). split; [exact H1|]. split; [exact H2|]. split; [subst z; exact H4|exact H6].
    + destruct L as [s s2 z hd nine kp bg at0 tb nx out g w t ls E F h b r H1|s v kp bg at0 tb nx out g w t ls E F h b H]; [|destruct (Nn _ v eq_refl eq_refl H)]. eexists. split; [reflexivity|]. exact (refuses_scan _ _ _ _ _ H1).
    + exact (NR.last_text _ _ _ L (prun_text _ R)).
  - destruct (old_open cd hostv _ R C).
  - exfalso. destruct (W.nines_facts _ _ _ N) as (o0 & _ & l & E & _ & _ & _ & _ & _ & _ & Lo & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & v & Ev). exact (Nn _ v E Lo Ev).
Qed.
(** IV1300 *)
Theorem after_stays p p1 p2 : After p p1 -> wide p1 p2 -> After p p2.
Proof.
  intros [R [T1 T2 T3] Rf Tx Op Sr (e & Er & Pg) (o & Eo & Sc) Te] S. destruct (W.refusal_stays _ _ _ _ S Rf) as (Rf' & Sr' & F & Cs). split; try assumption.
  - split; [rewrite (NR.fr_lives _ _ F); exact T1|rewrite (NR.fr_got _ _ F); exact T2|]. refine (W.rests_trans _ _ _ T3 _). destruct Cs as [->|(k & u & E & ->)]; [apply W.rests_refl|exact (W.rests_set _ _ _ E)].
  - congruence.
  - exists e. split; [rewrite (NR.fr_resp _ _ F); exact Er|exact Pg].
  - destruct (NR.fr_cur _ _ F _ Eo) as (o' & Eo' & Q & _). exists o'. split; [exact Eo'|]. rewrite Q. exact Sc.
  - exact (tail_text _ _ Rf S Te).
Qed.
(** What the client was given stays; and once the side to it is closed,
    nothing is added. *)
Record Shows (n n' : D.st) : Prop := mkShows { sh_resp : RespOn n n'; sh_wire : exists w, D.s_wire n' = D.s_wire n ++ w; sh_shut : D.s_shut n = true -> n' = n;
  sh_long : forall i a z g fin, resp_at n i = Some (a, z, g, fin) -> exists z' g', resp_at n' i = Some (a, z', g', fin) /\ z <= z' }.
Theorem wide_shows p p' : (Prun p /\ NoNine (X.p_n p)) \/ W.Refusal p -> wide p p' -> Shows (X.p_n p) (X.p_n p').
Proof.
  intros H S. assert (Old : X.pstep cd host p p' -> Shows (X.p_n p) (X.p_n p')).
  { intros P. pose proof (XL.pstep_moves _ _ _ _ P) as M. split; [destruct M as [->|M]; [apply resp_refl|exact (moves_resp _ _ _ M)]|exact (NgxFacts.on_wire _ _ (proj1 (XF.pstep_onward _ _ _ _ P)))|exact (same_side cd _ _ M)|]. intros i a z g fin Q. destruct M as [->|M]; [eauto|exact (PairInst.resp_long ClientRun.Free [] cd _ _ _ _ _ _ _ M Q)]. }
  assert (V : ~ W.ServesNine (X.p_n p)).
  { destruct H as [(R & _)|(C & _)]; intros (y & v & Ey & Hy & P); [exact (W.run_versioned _ _ _ R y v Ey Hy P)|]. destruct C as (x & Ex & Ha & _). congruence. }
  destruct S as [s s' S _|n n' cs sr L N|n cs sr a b C Sh _ _ _|n n' cs sr N|n n' cs sr no x p k ca u h d m o1 l c1 fr mk N|n n' cs sr N O|n n' cs sr no x p k ca u N E O|n n' cs sr no x p N O]; try contradiction; cbn [X.p_n] in *.
  - exact (Old S).
  - destruct (NR.last_at _ _ _ L) as (e & _ & _ & _ & _ & _ & _ & Sh & Sh' & Er & _ & _ & _ & _ & _ & _ & _ & Ew). split; [apply resp_app; [rewrite Er; apply more_app|congruence]|exists []; rewrite Ew; symmetry; apply app_nil_r|congruence|]. intros i a0 z g fin Q. refine (RefusedLined.more_long ClientRun.Free [] _ _ _ _ _ _ _ _ Q). rewrite Er. apply more_app.
  - split; [apply resp_app; [apply more_refl|congruence]|exists []; symmetry; apply app_nil_r|congruence|eauto].
  - exfalso. destruct (W.nines_facts _ _ _ N) as (o0 & _ & l & E & _ & _ & _ & _ & _ & _ & Lo & So & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & v & Ev). destruct H as [(_ & Nn)|(C & _)]; [exact (Nn _ v E Lo Ev)|]. destruct C as (x & Ex & _ & _ & Sx & _). cbn in Ex. congruence.
Qed.
End PROXY.
