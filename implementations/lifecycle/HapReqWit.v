(** * IV538, IV553: the main result is not empty

    - [wrote_more], [hops_more]: what the client writes behind may be longer
      than what has arrived; so an execution of [HapToNgx.Hops] stays one;
    - [suffix_history]: two equal requests, read by HAProxy and by nginx, and
      a third that the client has written and nobody has read.  All premises
      hold, the requests of both hops are consistent, and the client's
      record has three requests where HAProxy's reads are two;
      With the same execution and the same records, and a begun read that is
      at another place than the third request, they are not consistent; so
      [Fits] is not idle.

    Function models; no octet of these was sent to a real program.  No
    axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec H1Ser RHccI RHop2.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma wrote_more K qs e us us' : Wrote K qs e us -> Wrote K qs e (us ++ us').
Proof. intros (z & E). exists (z ++ xs us'). rewrite app_assoc, HapMany.xs_app, E, app_assoc. reflexivity. Qed.
Lemma hops_more K Kq C kf cap IR BR V Call Disp PCall KR qs us us' B t : Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t -> Hops K Kq C kf cap IR BR V Call Disp PCall KR qs (us ++ us') B t.
Proof. intros []. split; try assumption. apply wrote_more. assumption. Qed.

Local Abbreviation qs := [q_post; q_post].
Local Abbreviation us := [ser q_get].
Lemma third : ConnSafe.TextsOf us [q_get].
Proof. constructor; [eexists; apply ConnSafe.ser_octets; vm_compute; reflexivity|constructor]. Qed.

Theorem suffix_history : exists B t, Hops unit top CF kf 1024 (fun i => i = SI.new_request) calls2 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs us B t /\
  (exists ds o e2, Sees unit qs us t 2 [q_get] ds o e2 /\ ReqHCC2 Held NgxHF.Corresponds FwdCorr e2 /\ length (wof o) = 3 /\ length (ir o) = 2) /\
  (forall sp, fst sp <> 2 * length (ser q_post) -> exists ds o e2, Sees unit qs us t 2 [q_get] ds o e2 /\ ip o = Some sp /\ ~ ReqHCC2 Held NgxHF.Corresponds FwdCorr e2).
Proof.
  destruct post_twice as (B & t & x & W0 & El & _). pose proof (hops_more _ _ _ _ _ _ _ _ _ _ _ _ _ _ us _ _ W0) as W. cbn [app] in W. exists B, t. split; [exact W|].
  pose proof (fun j vs o1 o2 rel T => sees_any unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads ltac:(lia) _ calls2 _ _ _ _ _ _ (fun i X => X) (fun x X => proj1 (ok2 x X)) (fun x X => proj2 (ok2 x X)) NgxHFWitness.calls qs us B t W j vs o1 o2 rel T) as Any.
  pose proof (fun j vs ds o e2 => request_history unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads ltac:(lia) _ calls2 _ _ _ _ _ _ (fun i X => X) (fun x X => proj1 (ok2 x X)) (fun x X => proj2 (ok2 x X)) NgxHFWitness.calls qs us B t W j vs ds o e2) as Main.
  assert (La : 2 <= length (b_log (x_back (t_mid unit t)))) by (rewrite El; cbn; lia). split.
  - destruct (Any 2 [q_get] (IObs None [] None [] []) (IObs None [] None [] []) [] third) as (ds & o & e2 & Se & _ & I1 & _ & _ & I2 & _). exists ds, o, e2. split; [exact Se|]. cbn [ip] in I1, I2. split; [|split].
    + apply (Main 2 [q_get] ds o e2 Se (le_n 2) La). rewrite I1, I2. split; apply fits_none.
    + unfold wof. rewrite (se_wrote _ _ _ _ _ _ _ _ _ Se). reflexivity.
    + rewrite (se_read _ _ _ _ _ _ _ _ _ Se). destruct W. eapply (hap_ir_len unit top top CF kf cf_ok cf_quiet cf_init cf_reads 1024 ltac:(lia) qs); eassumption.
  - intros sp N. destruct (Any 2 [q_get] (IObs None [] (Some sp) [] []) (IObs None [] None [] []) [] third) as (ds & o & e2 & Se & _ & I1 & _). exists ds, o, e2. split; [exact Se|]. cbn [ip] in I1. split; [exact I1|]. intros X.
    apply (Main 2 [q_get] ds o e2 Se (le_n 2) La) in X as (F & _). destruct (F sp I1) as (sp0 & v0 & E & A & _). apply N. rewrite A. vm_compute in E. injection E as <- _. vm_compute. reflexivity.
Qed.
