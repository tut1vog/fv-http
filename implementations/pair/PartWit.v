(** * IV1329 (file PartWit): the theorems of [PartWhole] have a case that is
      not over

    The history of [WholeWit.two_whole] up to where the client has the second
    response without its last three octets.  It knows the head, waits, and has
    used what came.

    - [part_two] (IV1329): this is a history of the domain, and all that
      [PartWhole] asks is met.  So there is its execution: the client uses
      octet [n1] and octet [n1 + 63], of a response that it has in part, for
      its second request, on it is one part that was read ([V.In_part]), and
      each octet of the client's use has its source on record.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Exec TROrigin TRRelay TRLink TRLinks TRMade1 TRPart1 TRHop QARead HFXInst.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require NgxProxy.
From DMJoint Require PairRun PairTwo.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun ClientOwn WholeLined ConnSide OverText OverNgx WholeConn WholeWit OverWit PartSeen PartFull PartText PartHeld PartNgx PartLink PartWhole.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import PairRun PairTwo.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation wtext := NgxNormal.wtext.
Local Abbreviation to_client := (Line Down ToClient).

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cw := (cw ro lv).
Local Abbreviation whole := (whole cdp cdr hostb).
Local Abbreviation Dom := (Domain_w cdp cdr hostb).
Local Abbreviation Whist := (whist cw cdp cdr hostb).
Definition some_of : bytes := Eval vm_compute in firstn 64 wtext.
Definition t4 : list xev := t2 ++ [XcArrive some_of].
Theorem two_part : exists h M, Whist h M /\ Dom (h M) /\ w_t (h M) = t4 /\ w_k (h M) = kof t4 /\ Both (w_j (h M)).
Proof.
  destruct PairTwo.two_exchanges as (j1 & j2 & j3 & R1 & R2 & R3 & _ & _ & Bo & Re).
  pose proof (PairTwo.run2_app _ _ _ (PairTwo.run2_app _ _ _ R1 R2) R3) as R. set (w0 := mkWhole [] cfresh start2 : whole).
  destruct (with_client ro lv _ _ R w0 eq_refl eq_refl (or_introl (conj eq_refl eq_refl))) as (w & Gw & Wj & Wk & A). pose proof (bo_client _ Bo) as Oc. pose proof (proj2 (bo_down _ Bo)) as Wd.
  destruct w as [t k j]. cbn [w_t w_k w_j] in *. subst j k. unfold At in A. cbn [w_j w_t] in A. rewrite Oc in A. destruct A as [(Q & _)|[(Q & _)|(_ & ->)]]; [discriminate Q|discriminate Q|].
  assert (Gl : Go ro lv w0 (mkWhole t4 (kof t4) j3)).
  { destruct j3 as [out p r o]. cbn [jo_client jo_px] in Oc, Wd. subst out. refine (go_app _ _ _ _ _ Gw _). apply (client_does ro lv t2 (XcArrive some_of)); [reflexivity| | |reflexivity].
    - apply ks; [reflexivity|split; [reflexivity|discriminate]|exact Logic.I].
    - rewrite Wd. exists (skipn 64 wtext). vm_compute. reflexivity. }
  assert (I : wstart cdp cdr hostb w0).
  { split; [reflexivity|]. split; [reflexivity|]. exists NgxProxy.p0, NgxSide.s0. split; [reflexivity|]. split; [reflexivity|]. split; [split; [exists []; reflexivity|vm_compute; discriminate]|reflexivity]. }
  destruct (go_hist _ _ _ _ Gl I) as (h & M & H & E). exists h, M. split; [exact H|]. rewrite E. split; [|split; [reflexivity|split; [reflexivity|exact Bo]]]. split; [|exact Re].
  pose proof (hist_run _ _ _ _ _ _ (wrun_joint cw cdp cdr hostb h M H) M (le_n M)) as Rn. cbv beta in Rn. rewrite E in Rn. exact Rn.
Qed.
Lemma half_way : Halfway cw (kof t4) n1 (n1 + 64) SoFar true.
Proof.
  pose proof (client_says_ok ro EOpen (req_method rq2) some_of) as V. assert (E : client_says ro EOpen (req_method rq2) some_of = CWait) by (vm_compute; reflexivity). rewrite E in V.
  eassert (Eh : rhead_exec rlenient (S (len some_of)) some_of = Exec.Ok (_, _, _, _, _) _) by (vm_compute; reflexivity).
  exists rq2, [], CWait. do 5 eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|]. split; [exact V|]. split; [auto|]. split; [vm_compute; discriminate|].
  split; [exact (rhead_exec_sound _ _ _ _ _ _ _ _ Eh)|]. vm_compute. repeat split; auto. right. repeat split; auto. discriminate.
Qed.

Section THIS.
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : Whist h M) (Do : Dom (h M)) (Et : w_t (h M) = t4) (Ek : w_k (h M) = kof t4) (Bo : Both (w_j (h M))).
Local Abbreviation G := (Upto_w cw cdp cdr hostb h M).
Variables (cc cu : ccfg) (sc su : scfg).
Hypotheses (Pc : c_persist cc = true /\ k_persist sc = true /\ k_lv sc = Must) (Pu : c_persist cu = true /\ k_persist su = true /\ k_lv su = Must).
Lemma part_kept : exists qu, Kept cdp cdr hostb h M cc cu sc su qu.
Proof.
  destruct (up_kept h M Do (k_proxy su) Bo) as (qu & As & _ & Ku). exists qu.
  pose proof (srv_firm cw cdp cdr hostb cdp_contracts cdr_contracts (host_there) cdr_expecting h M H Do) as Fi.
  assert (Ow : forall e, In e [D.OutEv 0 true wdown D.Whole; D.OutEv 1 true wtext D.Whole] -> D.e_no e < 2) by (intros e [<-|[<-|[]]]; cbn; lia).
  assert (Mo : forall u q, Near u -> asked_on cdp cdr hostb u (h M) q -> taken_n (srv cdp cdr hostb h M u) <= len q).
  { intros u q Nu Q. destruct (near_so cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do u q Nu Q) as (m & pa & So). eapply PartConn.so_most. exact So. }
  constructor; [exact Pc|exact Pu|exact As| |].
  - assert (Es : map (fun x => (asked_at x, text_at x)) (starts_of (w_t (h M))) = [(rq1, cl1); (rq2, cl2)]) by (rewrite Et; vm_compute; reflexivity).
    pose proof (Mo Down _ (or_introl eq_refl) eq_refl) as Ln. rewrite Es in Ln |- *. apply keeps_part; [exact Ln| |].
    + cbn [gave_on]. rewrite (proj1 (bo_down _ Bo)). apply goes_on_two; [vm_compute; reflexivity|]. apply persists_iff. split; [vm_compute; reflexivity|left; vm_compute; lia].
    + cbn [gave_on]. rewrite (proj1 (bo_down _ Bo)). exact Ow.
  - apply keeps_part; [exact (Mo (Up 0) _ (or_intror eq_refl) As)|exact Ku|]. cbn [gave_on]. rewrite (proj1 (bo_origin _ Bo)). pose proof (Forall2_length (proj1 As)) as Le. unfold asked in Le. rewrite (proj1 (bo_conn _ Bo)) in Le. cbn in Le. rewrite <- Le. exact Ow.
Qed.
Lemma has_part : G M (Got to_client 1 n1 (n1 + 64) SoFar true) /\ G M (Paired Down 1 1).
Proof.
  split; (split; [apply le_n|right]); rewrite Et, Ek.
  - right. split; [vm_compute; reflexivity|exact half_way].
  - right. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. do 4 eexists. exact half_way.
Qed.
Lemma none_whole k i z f : ~ G k (Got to_client i n1 z Complete f).
Proof.
  intros Gt. pose proof (whole_lined cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do) as L. pose proof Gt as (K & [X0|T]); [discriminate X0|].
  destruct T as [(_ & j & N)|(_ & (q & os & v & mi & st & rs & fs & x1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & [(X0 & _)|(X0 & _)]))]; try discriminate X0.
  assert (Li : i < len (taken_of (w_t (h k)))) by (apply nth_error_Some; congruence). pose proof (proj1 (ClientTold.goes_on cw cdp cdr hostb h M H k M K (le_n M))) as Up1. rewrite Et in Up1. change (len (taken_of t4)) with 1 in Up1. assert (i = 0) as -> by lia.
  assert (G0 : G M (Got to_client 0 0 n1 Complete true)) by (split; [apply le_n|right]; rewrite Et, Ek; left; split; [reflexivity|exists 0; vm_compute; reflexivity]).
  pose proof (li_from _ L _ _ _ _ _ _ _ _ _ _ _ _ Gt G0) as X0. vm_compute in X0. discriminate X0.
Qed.
End THIS.
(** IV1329 *)
Theorem part_two (cc cu : ccfg) (sc su : scfg) : c_persist cc = true /\ k_persist sc = true /\ k_lv sc = Must -> c_persist cu = true /\ k_persist su = true /\ k_lv su = Must ->
  exists h M qu, Whist h M /\ Dom (h M) /\ Kept cdp cdr hostb h M cc cu sc su qu /\ Upto_w cw cdp cdr hostb h M M (Got to_client 1 n1 (n1 + 64) SoFar true) /\
  let A := V.engine_part (QARead.std sc) cc sc in let B := V.engine_part (QARead.std su) cu su in exists t : list (TRLink.jev A B),
    TRLink.JRun A B t /\ TRLink.On_record A B t /\ ~ TRLink.Link_desync A B t /\ (exists z, n1 + 64 <= z /\ V.In_part (TRLink.dn A B t) n1 z true) /\
    forall p, n1 <= p < n1 + 64 -> V.Ptakes (TRLink.dn A B t) p 1 /\ exists l, TRLink.Rec_of A B t tt p (Some l) /\ forall u y q, In (u, (y, q)) l -> u = 0 /\ exists q' j,
      TRRelay.s_for (V.part_side (QARead.std su) cu su (TRLink.ups A B 0 t)) y q q' /\ TRRelay.s_deeds (V.part_side (QARead.std su) cu su (TRLink.ups A B 0 t)) (TRDesync.Asked q' j) /\ TRLink.Sent_as A B t 0 j (Some (TROrigin.ClientRequest 1)).
Proof.
  intros Pc Pu. destruct two_part as (h & M & H & Do & Et & Ek & Bo). destruct (part_kept h M H Do Et Bo cc cu sc su Pc Pu) as (qu & Ke). exists h, M, qu. split; [exact H|]. split; [exact Do|]. split; [exact Ke|].
  destruct (has_part h M Et Ek) as (Gt & Pr). split; [exact Gt|]. intros A B.
  destruct (ngx_link_part cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do cc cu sc su qu Ke) as (t & d0 & u0 & R & Or & Nd & Fd & _ & _ & _ & Sr). exists t. split; [exact R|]. split; [exact Or|]. split; [exact Nd|]. split.
  - destruct (fu_all _ _ _ _ _ _ _ Fd M 1 n1 (n1 + 64) SoFar true Gt ltac:(vm_compute; lia)) as (z & Lz & [I|(n & s & I)]); [exists z; split; [exact Lz|exact I]|]. exfalso.
    rewrite <- (proj1 (fu_same _ _ _ _ _ _ _ Fd)) in I. destruct (proj2 (ps_read _ _ _ _ _ _ (fu_seen _ _ _ _ _ _ _ Fd) n1 z true) (ex_intro _ n (ex_intro _ s I))) as (k & i & X). exact (none_whole h M H Do Et Ek k i z true X).
  - intros p Lp. assert (U : Used_c (Upto_w cw cdp cdr hostb h M) Down tt p 1) by (exists M, 1, n1, (n1 + 64), SoFar, true; split; [exact Gt|split; [exact Lp|exact Pr]]).
    split; [exact (proj2 (fu_used _ _ _ _ _ _ _ Fd p 1) U)|exact (Sr p 1 U)].
Qed.
End WIT.
