(** * IV206, IV210: two requests on one connection, computed

    - [NgxC.two_requests]: a POST and a GET, written one after the other.
      nginx's first read ends inside the GET, so the second request starts
      on 9 octets that the first left in the buffer, and reads the rest;
      every premise of [ConnHS.ngx_two] holds;
    - [HapC.two_requests]: the same shape for HAProxy, and the premises of
      [ConnHS.hap_two], with the header stage of the reference parser
      (IV-O190-1);
    - [NgxC.kept_unfinished] (IV202): nginx decided to keep the connection
      and the request ended without having been read: the decision does
      not make the state one to go on from.

    The step between the two requests is [NgxReuse.Reuse], [HapReuse.HReuse]:
    a condition on the two states, met here by choosing the second one.
    That the programs take such a step is not shown (IV-O204-1,
    IV-O205-1).  Octets and runs of the model.  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import ZArith List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HSKeep HSObs.
From FvHttp Require SFDiscard.
From FvNgxBridge Require IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness HapHF HapHFWitness.
From IVLife Require NgxLife HapLife LifeHS NgxReuse NgxEntry HapReuse ConnHS LifeWit.
Import ListNotations.

Module NgxC.
Import String IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun NgxLife NgxReuse NgxEntry.
Local Open Scope Z_scope.
Local Abbreviation b := String.list_byte_of_string (only parsing).
Local Abbreviation Run := (CallerRun Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation TwoG := (Two Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).

Definition q1 : request := LifeWit.NgxW.q_post.
Definition q2 : request := mkRequest (b "GET") (b "/n") (1%nat, 1%nat) [(b "Host", b "a")] [] [].
Definition writes : list bytes := [ser q1; ser q2; b "GET"].
Definition stream : list Z := ReqLineStep.zs (xs writes).
Definition fresh0 : Q.req := Q.mkReq [] RL.fresh 0 0 S.hst0 (-1) 0 (-1) 0.
Lemma fresh0_ok : Q.Fresh fresh0.
Proof. vm_compute. repeat split. Qed.

Local Abbreviation part i j := (PL.seg stream i j).
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].

(** The POST, with 9 octets of the GET behind it in the buffer. *)
Lemma first_run : exists q ls tr, let s := St (PEnd (EAcc (part 0 65) 56 (RL.str "hi"%string))) q ls tr in Star (start (part 0 65) fresh0) s /\ Q.rq_keep q <> 0.
Proof.
  do 3 eexists. cbv zeta. split.
  { eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
    norm; eapply CS1; [host_ok|].
    norm; eapply CS1; [store|]. norm; eapply CS1; [store|].
    norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
    norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|].
    norm; eapply CS1; [eapply SClose; reflexivity|].
    norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 2); vm_compute; [split; [reflexivity|discriminate]|discriminate]|].
    norm; eapply CS1; [apply SLenEnd; vm_compute; reflexivity|]. norm. apply CS0. }
  vm_compute. discriminate.
Qed.

(** The GET: 9 octets are there, the rest and 3 more are read. *)
Lemma second_run : exists q ls tr, Star (start (part 56 65) fresh0) (St (PEnd (EAcc (part 56 (PL.blen stream)) (PL.blen stream - 59) [])) q ls tr).
Proof.
  do 3 eexists.
  eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|].
  norm; eapply CS1; [apply SLine; apply (CL.LRead _ (part 65 (PL.blen stream)))|].
  norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
  norm; eapply CS1; [host_ok|].
  norm; eapply CS1; [store|].
  norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
  norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|].
  norm; eapply CS1; [eapply SClose; reflexivity|]. norm. apply CS0.
Qed.

Theorem two_requests : ser_ok q1 = true /\ ser_ok q2 = true /\ NgxHF.Short (xs writes) /\ exists s1 s2 W1 W2 p2, TwoG stream s1 s2 /\
  c_ph s1 = PEnd (EAcc W1 56 (RL.str "hi"%string)) /\ PL.blen W1 = 65 /\ c_ph s2 = PEnd (EAcc W2 p2 []) /\
  let h := LifeHS.ngx_hs_at 56 [56%nat] [0%nat] s2 in OReach false writes RelRfc h /\
  SFDiscard.ospans h = [(0, 56); (56, 56 + List.length (ser q2))]%nat /\ SFDiscard.ProcOrigin writes h.
Proof.
  assert (O1 : ser_ok q1 = true) by (vm_compute; reflexivity). assert (O2 : ser_ok q2 = true) by (vm_compute; reflexivity).
  assert (Sh : NgxHF.Short (xs writes)) by (unfold NgxHF.Short; vm_compute; discriminate).
  split; [exact O1|]. split; [exact O2|]. split; [exact Sh|].
  destruct first_run as (a1 & l1 & t1 & St1 & Kp). destruct second_run as (a2 & l2 & t2 & St2).
  match type of St1 with CStar _ _ _ _ _ _ _ ?s => set (s1 := s) in * end. match type of St2 with CStar _ _ _ _ _ _ _ ?s => set (s2 := s) in * end.
  assert (T : TwoG stream s1 s2).
  { exists (part 0 65), fresh0, (start (part 56 65) fresh0). split; [exact fresh0_ok|]. split; [exact St1|]. split.
    { do 3 eexists. exists fresh0. split; [reflexivity|]. split; [exact Kp|]. split; [exact fresh0_ok|]. vm_compute. reflexivity. }
    split; [exact St2|]. do 3 eexists. exists (part 65 (PL.blen stream)), []. split; [reflexivity|]. split; vm_compute; reflexivity. }
  exists s1, s2, (part 0 65), (part 56 (PL.blen stream)), (PL.blen stream - 59). split; [exact T|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|].
  destruct (ConnHS.ngx_two _ _ _ _ _ _ false q1 q2 [b "GET"] s1 s2 _ _ _ _ _ _ NgxHFWitness.calls O1 O2 Sh T eq_refl eq_refl) as (_ & _ & _ & _ & R1 & R2 & Sp & Pr).
  split; [exact (proj1 (SFDiscard.ostar_ext _ _ _ _ _ R1 R2))|]. split; [exact Sp|exact Pr].
Qed.

(** IV218: the GET where it stands in the first request's buffer, behind
    the 56 octets of the POST: [b->pos] is 56 and the octets before it
    stay.  The line ends at offset 56 + 17; every pointer of the request is
    56 more than in [second_run].  [stale]: a server name's length left
    over from somewhere, which nothing reads. *)
Definition stale : Q.req := Q.with_srv fresh0 7.
Lemma inside_run : exists q ls tr, Star (start_in (part 0 56) (part 56 65) stale) (St (PEnd (EAcc (part 0 (PL.blen stream)) (PL.blen stream - 3) [])) q ls tr) /\
  RL.s_rs (Q.rq_p q) = RL.PAt 56 /\ PL.blen (Q.rq_line q) = PL.blen stream.
Proof.
  do 3 eexists. split; [|split].
  - eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|].
    norm; eapply CS1; [apply SLine; apply (CL.LRead _ (part 65 (PL.blen stream)))|].
    norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
    norm; eapply CS1; [host_ok|].
    norm; eapply CS1; [store|].
    norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
    norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|].
    norm; eapply CS1; [eapply SClose; reflexivity|]. norm. apply CS0.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

(** The same request when the buffer was full after the 9 octets: nginx
    moves the line to a new buffer, and the offset is gone. *)
Lemma moved_run : exists q ls tr, Star (start_in (part 0 56) (part 56 65) stale) (St (PEnd (EAcc (part 0 (PL.blen stream)) (PL.blen stream - 3) [])) q ls tr) /\
  RL.s_rs (Q.rq_p q) = RL.PAt 0 /\ PL.blen (Q.rq_line q) = PL.blen stream - 56.
Proof.
  do 3 eexists. split; [|split].
  - eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|].
    norm; eapply CS1; [apply SLine; apply (CL.LMove _ 56); [vm_compute; reflexivity|vm_compute; discriminate|vm_compute; reflexivity]|].
    norm; eapply CS1; [apply SLine; apply (CL.LRead _ (part 65 (PL.blen stream)))|].
    norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
    norm; eapply CS1; [host_ok|].
    norm; eapply CS1; [store|].
    norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
    norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|].
    norm; eapply CS1; [eapply SClose; reflexivity|]. norm. apply CS0.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

(** Both requests, the second inside the first one's buffer; it is not a
    case of [Reuse]. *)
Theorem two_inside : exists s1 s' s2 W1 W2 p2, TwoIn Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (part 0 56) stream s1 s2 /\
  ReuseIn (part 0 56) s1 s' /\ ~ Reuse s1 s' /\ c_ph s1 = PEnd (EAcc W1 56 (RL.str "hi"%string)) /\ c_ph s2 = PEnd (EAcc W2 p2 []) /\
  exists r2, Agrees (part 0 56 ++ skipn 56 stream) s2 (RsAcc r2 [] (ReqLineStep.zs (b "GET"))) /\ NgxHF.Corresponds q2 (NgxHF.ngx_reads r2 []).
Proof.
  destruct first_run as (a1 & l1 & t1 & St1 & Kp). destruct inside_run as (a2 & l2 & t2 & St2 & _).
  match type of St1 with CStar _ _ _ _ _ _ _ ?s => set (s1 := s) in * end. match type of St2 with CStar _ _ _ _ _ _ _ ?s => set (s2 := s) in * end.
  assert (Sk : skipn (Z.to_nat 56) (part 0 65) = part 56 65) by (vm_compute; reflexivity).
  assert (Re : ReuseIn (part 0 56) s1 (start_in (part 0 56) (part 56 65) stale)).
  { exists (part 0 65), 56, (RL.str "hi"%string), stale. split; [reflexivity|]. split; [exact Kp|]. split; [exact fresh0_ok|]. rewrite Sk. reflexivity. }
  assert (T : TwoIn Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (part 0 56) stream s1 s2).
  { exists (part 0 65), fresh0, (start_in (part 0 56) (part 56 65) stale). do 3 eexists. exists (part 65 (PL.blen stream)), [].
    split; [exact fresh0_ok|]. split; [exact St1|]. split; [reflexivity|]. split; [exact Re|]. split; [exact St2|]. split; vm_compute; reflexivity. }
  do 6 eexists. split; [exact T|]. split; [exact Re|]. split.
  { intros (W & pos & out & q0 & _ & _ & _ & E). apply (f_equal (fun s => match c_ph s with PLine c => CL.c_pos c | _ => 0 end)) in E. vm_compute in E. discriminate E. }
  split; [reflexivity|]. split; [reflexivity|].
  destruct (ConnHS.ngx_two_in _ _ _ _ _ _ false q1 q2 [b "GET"] _ s1 s2 _ _ _ _ _ _ NgxHFWitness.calls ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(unfold NgxHF.Short; vm_compute; discriminate) T eq_refl eq_refl) as (_ & _ & _ & (r2 & A & Co) & _).
  exists r2. split; [|exact Co]. replace (skipn 56 stream) with (ReqLineStep.zs (xs [ser q2; b "GET"])) by (vm_compute; reflexivity).
  replace (ReqLineStep.zs (b "GET")) with (ReqLineStep.zs (xs [b "GET"])) by reflexivity. exact A.
Qed.

Theorem kept_unfinished : exists s, Run stream s /\ Q.rq_keep (c_rq s) <> 0 /\ (exists W, c_ph s = PEnd (EEarly W CutAfter)) /\ forall s', ~ Reuse s s'.
Proof.
  eexists. split; [|split; [|split; [|]]].
  - exists (part 0 54), fresh0. split; [exact fresh0_ok|]. split.
    { eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
      norm; eapply CS1; [host_ok|].
      norm; eapply CS1; [store|]. norm; eapply CS1; [store|].
      norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
      norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|].
      norm; eapply CS1; [eapply SClose; reflexivity|].
      norm; eapply CS1; [apply SEarly; reflexivity|]. apply CS0. }
    exists (part 54 (PL.blen stream)). vm_compute. reflexivity.
  - vm_compute. discriminate.
  - eexists. reflexivity.
  - intros s' (W & pos & out & q0 & E & _). discriminate E.
Qed.
End NgxC.

Module HapC.
Import HapState HapObs HapChunk HapInc HapBody HapDemux HapDemuxSem HapFinal HapHFWitness HapLife HapReuse.
Local Open Scope nat_scope.
Local Abbreviation Run := (DRun unit Q0 (no_undo unit) 1024).

Definition writes : list bytes := [ser q_post; ser q_get; more].
Definition cut : nat := 9.
Definition i1 : bytes := ser q_post ++ firstn cut (ser q_get).
Definition i2 : bytes := skipn cut (ser q_get) ++ more.

(** A header call that waits and changes nothing. *)
Ltac wait R := let S := fresh in let H := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) =>
    assert (H : is_call unit Q0 (d_sv unit 0 w) (skipn t (d_buf unit w)) (InWait unit (ISave unit 0 (length (skipn t (d_buf unit w))) tt) (skipn t (d_buf unit w))))
      by (split; [split; [vm_compute; exact I|split; reflexivity]|split; [reflexivity|exact I]]);
    pose proof (XHeadWait unit Q0 (no_undo unit) cap w t 0 _ _ eq_refl ltac:(discriminate) H ltac:(intros (_ & F); first [apply Nat.leb_le in F|apply Nat.ltb_lt in F]; vm_compute in F; discriminate F)) as S; step_with R S; clear S H end.

Lemma first_run : exists tr w, Run i1 tr (LOut, w) /\ d_recvd unit tr = [] /\ d_stat unit w = DBlk /\ d_eos unit w = false /\ d_buf unit w = firstn cut (ser q_get).
Proof.
  pose proof (DRun0 unit Q0 (no_undo unit) 1024 i1 ltac:(le_c)) as R. enter R. head R (length (ser q_post) - 5) MData F_CLEN 5%N q_post. data R 5. fin R.
  do 2 eexists. split; [exact R|]. repeat split; vm_compute; reflexivity.
Qed.
Lemma second_run : exists tr w, Run (firstn cut (ser q_get)) tr (LOut, w) /\ d_recvd unit tr = i2 /\ d_stat unit w = DBlk.
Proof.
  pose proof (DRun0 unit Q0 (no_undo unit) 1024 (firstn cut (ser q_get)) ltac:(le_c)) as R. enter R. wait R. leave R.
  recv R i2. enter R. head R (length (ser q_get)) MDone 0%N 0%N q_get. fin R.
  do 2 eexists. split; [exact R|]. split; vm_compute; reflexivity.
Qed.

Theorem two_requests : exists tr1 w1 x' tr2 w2, Run i1 tr1 (LOut, w1) /\ HReuse unit Q0 (LOut, w1) x' /\ Run (d_buf unit w1) tr2 (LOut, w2) /\ d_stat unit w2 = DBlk /\
  length (d_buf unit w1) = cut /\ LifeHS.left unit (LOut, w2) = more /\
  let h := LifeHS.hap_hs_at unit (length (ser q_post)) [length (ser q_post)] [0] (length (d_buf unit w1 ++ d_recvd unit tr2)) (LOut, w2) in
  OReach false writes RelRfc h /\ SFDiscard.ospans h = [(0, length (ser q_post)); (length (ser q_post), length (ser q_post) + length (ser q_get))] /\ SFDiscard.ProcOrigin writes h.
Proof.
  destruct first_run as (tr1 & w1 & R1 & V1 & G1 & N1 & B1). destruct second_run as (tr2 & w2 & R2 & V2 & G2). rewrite <- B1 in R2.
  assert (Re : HReuse unit Q0 (LOut, w1) (LOut, set_buf unit (dst0 unit Q0) (d_buf unit w1))) by (exists w1; auto).
  destruct (ConnHS.hap_two unit top top CI 1024 1024 false q_post q_get [more] (firstn cut (ser q_get)) more i1 tr1 w1 _ tr2 LOut w2 ci_ok ci_quiet ci_reads
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) R1 Re R2 G2) as (_ & L2 & _ & _ & O1 & O2 & Sp & Pr).
  - rewrite V1, app_nil_r. reflexivity.
  - rewrite B1, V2. unfold i2. rewrite app_assoc, firstn_skipn. reflexivity.
  - exists []. rewrite V1, V2. vm_compute. reflexivity.
  - exists tr1, w1, (LOut, set_buf unit (dst0 unit Q0) (d_buf unit w1)), tr2, w2. split; [exact R1|]. split; [exact Re|]. split; [exact R2|]. split; [exact G2|]. split; [rewrite B1; vm_compute; reflexivity|].
    split; [exact L2|]. split; [exact (proj1 (SFDiscard.ostar_ext _ _ _ _ _ O1 O2))|]. split; [exact Sp|exact Pr].
Qed.
End HapC.
