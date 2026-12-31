(** * DELTA-V-B (file PoolTakenWit): what was really taken for the two clients
      of [PoolTwo]

    So [PoolTaken] is not about nothing.  Octet 9 of the response of each of
    the two clients is the first of its status code.  The client uses it for
    its request 0; nginx copied it from an octet of connection 0, which is the
    same for both; this is on record; and the origin made that octet for the
    first request there for client 0, and for the second for client 1.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Exec TROrigin TRDesync TRRelay TRLink TRMany TRPart1 TRLinkReal QARead.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFPersist HFServerConn HFClientConn HFConn.
From DMCommon Require Import Facts.
From DMNginx Require NgxSide NgxFacts NgxNormal.
From DMJoint Require PairRun PairTwo.
From DMJoint Require Import PairSD.
From IVPair Require Import WholeWit OverText OverWit OneEnd PoolView PoolLoans PoolDown PoolSeen PoolTwo TakenFrom PoolTaken PoolSeenWit.
From IVPair Require PoolWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import PairRun PairTwo.
Set Default Goal Selector "!".
Local Abbreviation zsb := (FvNgxBridge.ReqLineStep.zs hostb).
Module W := IVPair.PoolWorld.

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Variables (ck cu : ccfg) (sc su : scfg).
Hypotheses (Pc : c_persist ck = true /\ k_persist sc = true /\ k_lv sc = Must) (Pu : c_persist cu = true /\ k_persist su = true /\ k_lv su = Must).
Local Abbreviation A := (V.engine_part (QARead.std sc) ck sc).
Local Abbreviation B := (V.engine_part (QARead.std su) cu su).
(** V-B04, V-B08, V-B09 on the two clients. *)
Theorem two_taken : exists h M g N Ls w1 w2 Ws K t, W.phist_w cc cdp cdr hostb h M /\ Twice_used (h M) tB /\ Fit hostb ck cu sc su h M /\ Joint_sd cc cdp hostb ck cu sc su h M g N Ls w1 w2 Ws K t /\
  let r := real_pool cdp ck cu sc su h M t in R.Registers (Y.many A) B t r /\ ~ R.Real_desync (Y.many A) B r /\
  forall k, k = 0 \/ k = 1 -> TRRelay.s_takes (L.g_side A (Y.at_c k (L.dn (Y.many A) B t))) tt 9 0 /\
    exists n b y q, n < M /\ Taken cdp (fun n => W.w_px (h n)) n k 9 0 b y (Copy q) /\ real_drew cdp (fun n => W.w_px (h n)) M (k, tt) 9 0 tt (b + q) /\ L.drew_ (Y.many A) B t (k, tt) 9 0 tt (b + q) /\
      exists q', TRRelay.s_for (L.g_side B (L.ups (Y.many A) B 0 t)) tt (b + q) q' /\ TRRelay.s_deeds (L.g_side B (L.ups (Y.many A) B 0 t)) (TRDesync.Asked q' k) /\ sent_by (W.w_px (h M)) 0 k (TROrigin.ClientRequest (Y.code k 0)).
Proof.
  destruct (two_clients ro lv) as (h & M & m & L0 & H & Tw & _). pose proof (IVPair.PoolSeenWit.two_fit ro lv ck cu sc su Pc Pu h M H Tw) as Fi. exists h, M.
  destruct (pool_sd21 cc cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting ck cu sc su h M H Fi) as (g & N & Ls & w1 & w2 & Ws & K & t & J). exists g, N, Ls, w1, w2, Ws, K, t.
  pose proof (pool_registers cc cdp hostb ck cu sc su h M g N Ls w1 w2 Ws K t J) as Rg. pose proof (pool_quiet cc cdp hostb ck cu sc su h M g N Ls w1 w2 Ws K t J) as Rq.
  split; [exact H|]. split; [exact Tw|]. split; [exact Fi|]. split; [exact J|]. cbv zeta. split; [exact Rg|]. split; [exact Rq|]. intros k Ok.
  assert (Wk : exists x n, NgxSide.s_wire (q_n (m_cl (W.w_px (h M)) k)) = x /\ 9 < length x /\ nth_error x 9 <> Some x0d /\ ((k = 0 /\ n = n1) \/ (k = 1 /\ n = n2)) /\ 9 < n).
  { destruct Ok as [->| ->]; [exists wdown, n1; split; [exact (proj1 (proj2 (tu_first _ _ Tw)))|]|exists NgxNormal.wtext, n2; split; [exact (proj1 (proj2 (tu_second _ _ Tw)))|]]; (split; [vm_compute; lia|]; split; [vm_compute; discriminate|]; split; [auto|vm_compute; lia]). }
  destruct Wk as (x & n0 & Wx & L9 & Nx & On & Ln).
  pose proof (IVPair.PoolSeenWit.two_uses ro lv ck cu sc su h M H Tw g N Ls w1 w2 Ws K t J k n0 9 On Ln) as U. split; [exact U|].
  assert (Sr : In (0, Some (0, k)) (q_src (m_cl (W.w_px (h M)) k))) by (destruct Ok as [->| ->]; [exact (proj1 (tu_src _ _ Tw))|rewrite (proj2 (tu_src _ _ Tw)); left; reflexivity]).
  destruct (js_laid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J) as (f & Fm & Mo & At & Sp). pose proof (none_first cc cdp cdr hostb h M H) as Z0.
  destruct (status_taken cdp zsb g N (js_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J) (fun n => W.w_px (h n)) M f Z0 Fm Mo At Sp k 0 0 k Sr) as (n & b & y & e & Lm & E0 & T & Cs).
  symmetry in E0. apply length_zero_iff_nil in E0. cbv beta in E0. rewrite E0 in T. change (length (NgxFacts.texts []) + 9) with 9 in T.
  assert (Yx : nth_error (NgxFacts.texts (NgxSide.s_resp (q_n (m_cl (W.w_px (h M)) k)))) 9 = Some y).
  { destruct (taken_text _ _ _ _ _ _ _ _ _ T) as (Lt & Ey). cbv beta in Lt, Ey. rewrite <- (At (S n) Lm) in Lt, Ey. rewrite <- (At M (le_n M)).
    destruct (octs_on cdp zsb g N (js_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J) (f (S n)) (f M) k (Mo _ _ Lm (le_n M)) ltac:(lia)) as (z & ->). rewrite nth_error_app1 by lia. exact Ey. }
  destruct (at_wire _ _ (nd_at cc cdp cdr hostb h M H k M (le_n M))) as (z & Ez). rewrite Ez, Wx, nth_error_app1 in Yx by exact L9.
  destruct Cs as [(q & ->)| ->]; [|contradiction].
  assert (Dw : real_drew cdp (fun n => W.w_px (h n)) M (k, tt) 9 0 tt (b + q)).
  { split; [cbn [fst]; rewrite Wx; exact L9|]. exists n, b, y, (Copy q), q. split; [exact Lm|]. split; [exact T|]. split; [left; reflexivity|reflexivity]. }
  exists n, b, y, q. split; [exact Lm|]. split; [exact T|]. split; [exact Dw|]. split; [exact (R.rg_took _ _ _ _ Rg _ _ _ _ _ Dw)|].
  destruct (used_source cc cdp hostb ck cu sc su h M g N Ls w1 w2 Ws K t k tt 9 0 J U) as (l & Rl & S). destruct (R.rg_took _ _ _ _ Rg _ _ _ _ _ Dw) as (l' & Rl' & I).
  pose proof (L.rec_one _ _ (Y.many_lawful A (V.part_lawful _ ck sc (QABound.solid_std sc)) (steady_a ck sc)) _ _ _ _ _ (js_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J) Rl Rl') as [= <-].
  destruct (S 0 tt (b + q) I) as (q' & j & S1 & S2 & S3). assert (j = k) as ->.
  { destruct (IVPair.PoolSeenWit.two_loans h M Tw Ls (js_loans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J)) as (Q0 & _). rewrite Q0 in S3. destruct j as [|[|j]]; [injection S3; auto|injection S3; auto|destruct j; discriminate S3]. }
  exists q'. split; [exact S1|]. split; [exact S2|]. apply (sent_exact cc cdp hostb ck cu sc su h M g N Ls w1 w2 Ws K t J). apply (js_sent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J). split; [|split; [|exact S3]].
  - rewrite (tu_conn _ _ Tw). cbn. lia.
  - exists q'. rewrite <- (js_ups _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J 0); [exact S2|rewrite (tu_conn _ _ Tw); cbn; lia].
Qed.
End WIT.
