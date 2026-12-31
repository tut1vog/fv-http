(** * IV1271, IV1277 (file OverHops): client, nginx and nginx, all over, by
      [TRLinks.pledge1]

    - [ngx_hops] (IV1271): for a history in the domain in which the connection
      of the client and that to the origin are over, there are executions of
      [TRMade1.RRun] for all connections, and with any records the verdict of
      [TRLink.Link_desync] on the history is that of [TRRelay.Relay_desync]
      on the [pledge1]s.  With the records of [WholeLinks] there is no desync;
    - [hops_two] (IV1277): the history of [OverWit]: with the right record
      there is none, and with the wrong record of [LinkWit] there is one, by
      [pledge1] too.  So the agreement is not one of two empty verdicts.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TROrigin TRDesync TRRelay TRLink TRLinks TRMade1 QARead QABound.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy.
From DMJoint Require PairRun PairTwo.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun WholeLined ConnSide ConnRun PledgeSame OneConn OverConn OverText OverNgx OverLink WholeConn LinkRun WholeLinks WholeWit OverWit.
From IVPair Require LinkWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** An account of nothing, for what was never opened. *)
Lemma nothing_lined F : (forall k f, ~ F k f) -> Lined F.
Proof. intros N. constructor; intros; exfalso; repeat match goal with X : F _ _ |- _ => exact (N _ _ X) | X : Broke F _ _ _ _ _ _ _ |- _ => exact (N _ _ (proj1 X)) | X : _ /\ _ |- _ => destruct X | X : ex _ |- _ => destruct X end. Qed.
Lemma nothing_firm F c : (forall k f, ~ F k f) -> Firm F c.
Proof. intros N. constructor; intros; exfalso; match goal with X : F _ _ |- _ => exact (N _ _ X) end. Qed.
Lemma nothing_over F c : (forall k f, ~ F k f) -> All_over F c [].
Proof.
  intros N. constructor; try (intros; exfalso; match goal with X : F _ _ |- _ => exact (N _ _ X) end); try (intros [|i] ? X; discriminate X).
  intros i a z. split; [intros (k & X); destruct (N _ _ X)|intros (y & X & _); destruct i; discriminate X].
Qed.
Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Local Abbreviation says := (Whole_says c cd1 cd2 hostv).
Local Abbreviation a := (front_ c cd1 cd2 hostv).
Local Abbreviation b := (rear_ c cd1 cd2 hostv).
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Domain_w cd1 cd2 hostv (h M)).
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M).
(** The history as an execution of [TRLink] with one connection to the origin,
    and with any record of what each request was sent for ([sent]) and what
    each octet was taken from ([took]). *)
Definition links_as (sent : nat -> nat -> nat -> option (TROrigin.Origin nat)) (took : nat -> nat -> option (list (nat * (unit * nat)))) : list (TRLink.jev a b) :=
  links whole says (wstart cd1 cd2 hostv) (wstep c cd1 cd2 hostv) (Domain_w cd1 cd2 hostv) is_down is_up h 1 sent took (S M).
Local Abbreviation T := (told whole says (seen whole h (S M))).
Lemma told_upto k f : G k f <-> T k f.
Proof. rewrite (told_at whole says h (S M)). unfold Upto_w. split; intros (K & X); (split; [lia|exact X]). Qed.
Variables (cd cu : ccfg) (sd su : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist sd = true) (L1 : k_lv sd = Must).
Hypotheses (P3 : c_persist cu = true) (P4 : k_persist su = true) (L2 : k_lv su = Must).
Variables (qd qo : list (request * bytes)).
Hypotheses (Ad : asked_on cd1 cd2 hostv Down (h M) qd) (Ao : asked_on cd1 cd2 hostv (Up 0) (h M) qo).
Hypotheses (Cd : Closed_out G Down) (Cu : Closed_out G (Up 0)).
Hypotheses (Kd : Keeps (k_proxy sd) qd (gave_on cd1 cd2 hostv Down (h M))) (Ko : Keeps (k_proxy su) qo (gave_on cd1 cd2 hostv (Up 0) (h M))).
(** IV1271 *)
Theorem ngx_hops : exists td tu, (exists x, TRMade1.RRun (QARead.std sd) cd sd td x) /\ (forall u, exists x, TRMade1.RRun (QARead.std su) cu su (tu u) x) /\
  Same_seen (QARead.std sd) cd sd G Down td /\ Same_seen (QARead.std su) cu su G (Up 0) (tu 0) /\ (forall u, 0 < u -> Same_seen (QARead.std su) cu su (fun _ _ => False) Down (tu u)) /\
  let A := TRLinks.pledge1 (QARead.std sd) cd sd td in let B u := TRLinks.pledge1 (QARead.std su) cu su (tu u) in
  (forall sent took, let l := links_as sent took in TRLink.JRun a b l -> (TRLink.Link_desync a b l <-> TRRelay.Relay_desync A B (TRLink.snt_ a b l) (TRLink.drew_ a b l))) /\
  let l := whole_links c cd1 cd2 hostv 1 h (S M) in ~ TRRelay.Relay_desync A B (TRLink.snt_ a b l) (TRLink.drew_ a b l).
Proof.
  destruct (ngx_expressed c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M cd sd Down qd H Do P1 P2 L1 Ad Cd Kd) as (td & xd & Rd & Qd & _). destruct (ngx_expressed c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M cu su (Up 0) qo H Do P3 P4 L2 Ao Cu Ko) as (t0 & x0 & R0 & Q0 & _).
  set (Z := fun (_ : nat) (_ : cfact) => False). assert (Nz : forall k f, ~ Z k f) by (intros k f X; exact X). destruct (over_expressed cu su P3 P4 L2 Z Down [] (nothing_lined _ Nz) (nothing_firm _ _ Nz) (nothing_over _ _ Nz) ltac:(constructor)) as (t1 & x1 & R1 & Q1 & _).
  set (tu := fun u => match u with 0 => t0 | _ => t1 end). pose proof (whole_run c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do 1 (le_n 1) (S M) (le_n _)) as R.
  assert (Nt : forall k f, ~ told whole says [] k f) by (intros k f (s & X & _); destruct k; discriminate X).
  exists td, tu. split; [eauto|]. split; [intros [|u]; [exists x0; exact R0|exists x1; exact R1]|]. split; [exact Qd|]. split; [exact Q0|]. split; [intros [|u] Lu; [lia|exact Q1]|]. cbv zeta.
  pose proof (goes_w c cd1 cd2 hostv h M H Do) as Gw. pose proof (whole_lin c cd1 cd2 hostv Ct1 Ct2 Nh Ex _ Gw : Lined T) as Lt. assert (Wt : forall u, u = Down \/ u = Up 0 -> Firm T u) by (intros u _; exact (whole_fir c cd1 cd2 hostv Ct1 Ct2 Nh Ex _ u Gw)).
  match goal with |- ?X /\ _ => assert (Sm : X) end.
  { intros sent took Rl. set (l := links_as sent took) in *. refine (same_relay (QARead.std sd) (QARead.std su) cd cu sd su (QABound.solid_std sd) (QABound.solid_std su) T (fun u => match u with 0 => T | _ => told whole says [] end) Down (fun u => match u with 0 => Up 0 | _ => Down end)
      Lt _ (Wt _ (or_introl eq_refl)) _ (TRLink.g_side a (TRLink.dn a b l)) (fun u => TRLink.g_side b (TRLink.ups a b u l)) (side_dn whole says _ _ _ is_down is_up h 1 _ _ (S M)) _ td tu (ex_intro _ _ Rd) _ (seen_ext _ _ _ _ _ _ _ told_upto Qd) _ (TRLink.snt_ a b l) (TRLink.drew_ a b l) (fun u q j i => TRLink.sent_for_asked a b (front_lawful c cd1 cd2 hostv Ct1 Ct2 Nh Ex) l u q j i Rl)).
    - intros [|u]; [exact Lt|exact (nothing_lined _ Nt)].
    - intros [|u]; [exact (Wt _ (or_intror eq_refl))|exact (nothing_firm _ _ Nt)].
    - intros [|u]; [exact (side_up whole says _ _ _ is_down is_up h 1 _ _ 0 (S M) (le_n 1) ltac:(lia))|exact (f_equal (TRLink.g_side b) (ups_links whole says _ _ _ is_down is_up h 1 _ _ (S u) (S M)))].
    - intros [|u]; [exists x0; exact R0|exists x1; exact R1].
    - intros [|u]; [exact (seen_ext _ _ _ _ _ _ _ told_upto Q0)|refine (seen_ext _ _ _ Z _ _ _ _ Q1); intros k f; split; [intros []|exact (Nt k f)]]. }
  split; [exact Sm|]. intros D. exact (whole_sd21 c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do 1 (le_n 1) (S M) (le_n _) (proj2 (Sm _ _ R) D)).
Qed.
End WHOLE.

(** IV1277 *)
Section TWO.
Import PairRun PairTwo.
Variables (ro : rrole) (lv : level) (cd cu : ccfg) (sd su : scfg).
Local Abbreviation cw := (cw ro lv).
Local Abbreviation a := (front_ cw cdp cdr hostb).
Local Abbreviation b := (rear_ cw cdp cdr hostb).
Theorem hops_two : c_persist cd = true -> k_persist sd = true -> k_lv sd = Must -> c_persist cu = true -> k_persist su = true -> k_lv su = Must ->
  exists h M, whist cw cdp cdr hostb h M /\ Domain_w cdp cdr hostb (h M) /\ exists td tu, (exists x, TRMade1.RRun (QARead.std sd) cd sd td x) /\ (forall u, exists x, TRMade1.RRun (QARead.std su) cu su (tu u) x) /\ TRMade1.Takes td n1 1 /\
    let A := TRLinks.pledge1 (QARead.std sd) cd sd td in let B u := TRLinks.pledge1 (QARead.std su) cu su (tu u) in let right := whole_links cw cdp cdr hostb 1 h (S M) in let wrong := LinkWit.wrong_links ro lv h (S M) in
    ~ TRRelay.Relay_desync A B (TRLink.snt_ a b right) (TRLink.drew_ a b right) /\ TRRelay.Relay_desync A B (TRLink.snt_ a b wrong) (TRLink.drew_ a b wrong).
Proof.
  intros P1 P2 L1 P3 P4 L2. destruct (two_whole ro lv) as (h & M & H & Do & La). exists h, M. split; [exact H|]. split; [exact Do|].
  destruct (up_keeps h M Do La (k_proxy su)) as (qo & Ao & _ & Ko). assert (Ad : asked_on cdp cdr hostb Down (h M) [(rq1, cl1); (rq2, cl2)]) by (cbn [asked_on]; rewrite (proj1 La); vm_compute; reflexivity).
  destruct (ngx_hops cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do cd cu sd su P1 P2 L1 P3 P4 L2 _ _ Ad Ao (down_closed ro lv h M H Do La) (up_closed ro lv h M H Do La) (down_keeps h M La _) Ko) as (td & tu & Rd & Ru & Qd & _ & _ & Sm & N).
  exists td, tu. split; [exact Rd|]. split; [exact Ru|]. split; [exact (proj1 (ss_used _ _ _ _ _ _ Qd n1 1) (second_used ro lv h M La Down (or_introl eq_refl)))|]. cbv zeta. split; [exact N|].
  apply (Sm _ _ (LinkWit.wrong_run ro lv h M H Do (S M) (le_n _))). exact (LinkWit.wrong_case ro lv h M H Do La).
Qed.
End TWO.
