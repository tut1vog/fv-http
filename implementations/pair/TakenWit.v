(** * IV1343 (file TakenWit): the theorems of [TakenLink] and [SameInstance]
      have a case

    The history of [PartWit]: the client has the second response in part.
    Octet [n1 + 9] is the first of the status code of that response.  The
    client uses it for its second request.  It was really taken from an octet
    of the origin, was copied from there, and this is on record; that octet
    was made for a request that was sent for the second one of the client; and
    the row it lies in is the second on the connection.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Exec TROrigin TRRelay TRLink TRLinks TRMade1 TRPart1 TRLinkReal TRHop QARead HFXInst.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyOctets.
From DMJoint Require PairRun PairTwo.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun ClientOwn WholeLined ConnSide ConnDrawn OverText OverNgx WholeConn WholeWit OverWit LinkRun WholeLinks PartSeen PartFull PartText PartHeld PartNgx PartLink PartWhole PartWit TakenFrom TakenLink SameHead SameInstance.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import PairRun PairTwo.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation wtext := NgxNormal.wtext.
Local Abbreviation to_client := (Line Down ToClient).

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cw := (cw ro lv).
Local Abbreviation whole := (whole cdp cdr hostb).
Local Abbreviation Dom := (Domain_w cdp cdr hostb).
Local Abbreviation Whist := (whist cw cdp cdr hostb).
Local Abbreviation says := (Whole_says cw cdp cdr hostb).
Local Abbreviation px w := (jo_px (w_j (w : whole))).
Section THIS.
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : Whist h M) (Do : Dom (h M)) (Et : w_t (h M) = t4) (Ek : w_k (h M) = kof t4) (Bo : Both (w_j (h M))).
Lemma code_sourced : exists k b y q, k <= M /\ Account cdp cdr hostb h k (n1 + 9) 0 b y (Copy q).
Proof.
  assert (Rs : D.s_resp (X.p_n (px (h M))) = [D.OutEv 0 true wdown D.Whole; D.OutEv 1 true wtext D.Whole]) by exact (proj1 (bo_down _ Bo)).
  assert (Ot : texts (D.s_resp (X.p_n (px (h M)))) = wdown ++ wtext) by (rewrite Rs; unfold texts; cbn [map concat D.e_text]; now rewrite app_nil_r).
  assert (Ln : n1 = len wdown) by (vm_compute; reflexivity).
  assert (Md : n1 < len (texts (D.s_resp (X.p_n (px (h M)))))) by (rewrite Ot, length_app, Ln; vm_compute; lia).
  destruct (account_at cw cdp cdr hostb h M H M n1 (le_n _) Md) as (k & u & b & y & f & K & Ac). pose proof (account_newly cw cdp cdr hostb h M H _ _ _ _ _ _ K Ac) as (Mk & No). clear u b y f Ac.
  apply made_px in Mk. assert (Nm : forall j, j < k -> len (texts (D.s_resp (X.p_n (px (h j))))) <= n1).
  { intros j J. destruct (Nat.le_gt_cases (len (texts (D.s_resp (X.p_n (px (h j)))))) n1) as [L|L]; [exact L|]. destruct (No j J). apply made_px. exact L. }
  destruct k as [|k]; [rewrite (octs_none cw cdp cdr hostb h M H) in Mk; cbn in Mk; lia|]. pose proof (Nm k (Nat.lt_succ_diag_r k)) as Lk.
  destruct (step_px _ _ _ _ _ _ (hi_step _ _ _ _ H k ltac:(lia))) as [Q|(Sp & _)]; [rewrite Q in Mk; lia|].
  pose proof (whole_lined cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do) as L.
  assert (P1 : says (h M) (Put to_client 1 n1 (n1 + n2) Complete true)) by (left; unfold PairFacts.jsays; cbn [PairFacts.says put]; unfold resp_at; rewrite Rs; vm_compute; reflexivity).
  assert (So : In (1, Some (0, 1)) (X.p_src (px (h M)))) by (rewrite (bo_src _ Bo); right; left; reflexivity).
  (* what it was made of, and so of which response *)
  assert (Nw : Newly whole h (Made_at_ whole says n1) (S k)) by (split; [apply made_px; exact Mk|exact No]).
  destruct (source_first cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do 1 0 1 (or_introl So)) as (x & z & g & fin & P & Q0).
  assert (x = n1) as -> by exact (proj1 (li_start _ L M M _ _ _ _ _ _ _ _ _ _ (conj (le_n _) P) (conj (le_n _) P1))). destruct (Q0 (S k) K Nw) as (q & Dr). clear P Q0 z g fin.
  pose proof (run_at cw cdp cdr hostb h M H k ltac:(lia)) as R. destruct (step_drawn _ _ _ _ n1 0 tt q R Sp ltac:(lia) Dr) as (j & m & v & r & Is & Ir & _).
  assert (J1 : In_resp (X.p_n (px (h M))) 1 n1) by (unfold In_resp; rewrite Rs; vm_compute; lia).
  assert (j = 1) as -> by exact (in_resp_one _ _ _ _ (in_resp_later cw cdp cdr hostb h M H (S k) j n1 Ir M K (le_n _)) J1).
  assert (IsM : In (1, Some (0, m)) (X.p_src (px (h M)))) by exact (lasting_along _ _ _ _ _ cdp_contracts cdr_contracts host_there cdr_expecting (fun k => w_j (h k)) M (Source 1 0 m) (S k) M (wrun_joint cw cdp cdr hostb h M H) Do eq_refl K (le_n M) Is).
  destruct (nth_error (D.s_resp (X.p_n (px (h (S k))))) 1) as [e|] eqn:E1; [|apply nth_error_None in E1; destruct Ir as (X0 & _); destruct (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ X0 E1))].
  assert (E0 : nth_error (D.s_resp (X.p_n (px (h k)))) 1 = None).
  { destruct (nth_error (D.s_resp (X.p_n (px (h k)))) 1) as [e0|] eqn:E0; [|reflexivity]. exfalso. assert (Kk : k <= M) by lia.
    assert (P : says (h k) (Put to_client 1 (upto (D.s_resp (X.p_n (px (h k)))) 1) (upto (D.s_resp (X.p_n (px (h k)))) 2) (match D.e_upto e0 with D.Whole => Complete | D.Open => SoFar | D.Cut => GivenUp end) (D.e_final e0))) by (left; unfold PairFacts.jsays; cbn [PairFacts.says put]; unfold resp_at; rewrite E0; reflexivity).
    pose proof (li_some _ L k _ _ _ _ _ _ (conj Kk P)) as Lt. pose proof (proj1 (li_start _ L k M _ _ _ _ _ _ _ _ _ _ (conj Kk P) (conj (le_n _) P1))) as Ea.
    assert (Le : upto (D.s_resp (X.p_n (px (h k)))) 2 <= len (texts (D.s_resp (X.p_n (px (h k)))))) by (unfold upto; rewrite <- (firstn_skipn 2 (D.s_resp (X.p_n (px (h k))))) at 2; rewrite NgxFacts.texts_app, length_app; lia). lia. }
  destruct (head_sourced _ _ _ _ _ _ _ _ R Sp E0 E1 Is) as (b & t & W & Cs).
  assert (El : len (texts (D.s_resp (X.p_n (px (h k))))) = n1).
  { pose proof (wrote_text _ _ _ _ _ _ W) as T. destruct (resp_step _ _ _ _ Sp) as [(x & Qx)|(E & e1 & e1' & x & Q1 & Q2 & _)].
    - assert (Ll : len (D.s_resp (X.p_n (px (h k)))) = 1) by (apply nth_error_None in E0; destruct Ir as (X0 & _); destruct Qx as (Qx & Lx); rewrite Qx, length_app in X0; lia).
      assert (P : says (h (S k)) (Put to_client 1 (upto (D.s_resp (X.p_n (px (h (S k))))) 1) (upto (D.s_resp (X.p_n (px (h (S k))))) 2) (match D.e_upto e with D.Whole => Complete | D.Open => SoFar | D.Cut => GivenUp end) (D.e_final e))) by (left; unfold PairFacts.jsays; cbn [PairFacts.says put]; unfold resp_at; rewrite E1; reflexivity).
      pose proof (proj1 (li_start _ L (S k) M _ _ _ _ _ _ _ _ _ _ (conj K P) (conj (le_n _) P1))) as Ea. destruct Qx as (Qx & _). rewrite Qx, upto_more in Ea by lia. rewrite <- Ll, upto_all in Ea. exact Ea.
    - exfalso. apply nth_error_None in E0. assert (X0 : 1 < len (D.s_resp (X.p_n (px (h (S k)))))) by (apply nth_error_Some; congruence). rewrite Q1 in E0. rewrite Q2 in X0. rewrite length_app in *. cbn in *. lia. }
  assert (A9 : forall y f, nth_error t 9 = Some (y, f) -> Account cdp cdr hostb h (S k) (n1 + 9) 0 b y f) by (intros y f E9; exists t, 9; split; [exact W|split; [rewrite El; reflexivity|exact E9]]).
  destruct Cs as [(y & q9 & E9)|E9]; [exists (S k), b, y, q9; split; [exact K|exact (A9 _ _ E9)]|]. exfalso. pose proof (account_octet cw cdp cdr hostb h M H _ _ _ _ _ _ K (A9 _ _ E9)) as Oc. rewrite Ot in Oc. vm_compute in Oc. discriminate Oc.
Qed.
End THIS.
(** IV1343 *)
Theorem taken_two (cc cu : ccfg) (sc su : scfg) : c_persist cc = true /\ k_persist sc = true /\ k_lv sc = Must -> c_persist cu = true /\ k_persist su = true /\ k_lv su = Must ->
  exists h M qu, Whist h M /\ Dom (h M) /\ Kept cdp cdr hostb h M cc cu sc su qu /\
  let A := V.engine_part (QARead.std sc) cc sc in let B := V.engine_part (QARead.std su) cu su in exists t : list (TRLink.jev A B),
    let r := real_ngx cw cdp cdr hostb A B (fun x => x) (fun x => x) h M t in
    TRLink.JRun A B t /\ TRLinkReal.Registers A B t r /\ ~ TRLinkReal.Real_desync A B r /\ V.Ptakes (TRLink.dn A B t) (n1 + 9) 1 /\
    exists k b y q, k <= M /\ Account cdp cdr hostb h k (n1 + 9) 0 b y (Copy q) /\ real_took cw cdp cdr hostb h M tt (n1 + 9) 0 tt (b + q) /\ TRLink.drew_ A B t tt (n1 + 9) 0 tt (b + q) /\
      (exists q' j, TRRelay.s_for (V.part_side (QARead.std su) cu su (TRLink.ups A B 0 t)) tt (b + q) q' /\ TRRelay.s_deeds (V.part_side (QARead.std su) cu su (TRLink.ups A B 0 t)) (TRDesync.Asked q' j) /\ real_sent cw cdp cdr hostb h M 0 j (TROrigin.ClientRequest 1)) /\
      exists v x hd, Lies (px (h M)) 1 0 1 v x hd /\ NgxProxyOctets.Holds v x (b + q) /\ Read_by cdp cdr hostb h k 0 v x hd b.
Proof.
  intros Pc Pu. destruct (two_part ro lv) as (h & M & H & Do & Et & Ek & Bo). destruct (part_kept ro lv h M H Do Et Bo cc cu sc su Pc Pu) as (qu & Ke). exists h, M, qu. split; [exact H|]. split; [exact Do|]. split; [exact Ke|]. intros A B.
  destruct (has_part ro lv h M Et Ek) as (Gt & Pr). destruct (code_sourced h M H Do Bo) as (k & b & y & q & K & Ac).
  destruct (ngx_registers_part cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do cc cu sc su qu Ke) as (t & d0 & u0 & R & Rg & _ & Nr & Fd & _ & Sr). exists t. cbv zeta. split; [exact R|]. split; [exact Rg|]. split; [exact Nr|].
  assert (U : Used_c (Upto_w cw cdp cdr hostb h M) Down tt (n1 + 9) 1) by (exists M, 1, n1, (n1 + 64), SoFar, true; split; [exact Gt|split; [lia|exact Pr]]). split; [exact (proj2 (fu_used _ _ _ _ _ _ _ Fd _ 1) U)|].
  pose proof (whole_lined cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do) as L.
  assert (Tk : real_took cw cdp cdr hostb h M tt (n1 + 9) 0 tt (b + q)).
  { destruct (li_got _ L _ _ _ _ _ _ _ Gt) as [(X0 & _)|(z' & g' & _ & _ & Wr & _)]; [discriminate X0|]. refine (real_later cw cdp cdr hostb h M k M _ _ _ _ (Copy q) q K (le_n _) (proj2 (li_written _ L _ _ _ _ Wr _)) Ac (or_introl eq_refl)). lia. }
  exists k, b, y, q. split; [exact K|]. split; [exact Ac|]. split; [exact Tk|]. split; [exact (TRLinkReal.rg_took _ _ _ _ Rg _ _ _ _ _ Tk)|]. split; [exact (proj2 (Sr _ _ U) 0 tt (b + q) Tk)|].
  destruct (account_row cw cdp cdr hostb h M H k _ _ _ _ _ q K Ac (or_introl eq_refl)) as (j & m & v & x & hd & Li & Ir & Ho & Rb). exists v, x, hd.
  assert (J1 : In_resp (X.p_n (px (h M))) 1 (n1 + 9)) by (unfold In_resp; rewrite (proj1 (bo_down _ Bo)); vm_compute; lia). assert (j = 1) as -> by exact (in_resp_one _ _ _ _ Ir J1).
  assert (m = 1) as ->; [|auto]. destruct Li as (I & _). rewrite (bo_src _ Bo) in I. destruct I as [I|[I|[]]]; [discriminate I|injection I as <-; reflexivity].
Qed.
End WIT.
