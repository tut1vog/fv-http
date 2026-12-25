(** * IV200: the distinctions of the life cycle are real, and the maps to HS not empty

    Runs of the two callers, computed.
    - [handed_not_read] (IV195, IV196): nginx has read a header section
      and none of the body; [ngx_http_handler] was called; from that same
      state the request may be read to its end, and it may end without
      that;
    - [ngx_committed] (IV199): the premises of [LifeHS.ngx_client] hold
      together: a client writes a POST and then more, nginx accepts;
    - [stream_before_body] (IV195): HAProxy has created the stream and
      handed on a part of the content, and the request is not complete;
    - [complete_no_stream] (IV195): the request is complete and the call
      that found it so ends without a stream;
    - [refused_buffer] (IV196): HAProxy read a header section and refused
      the body in the same call: the buffer still begins with the header
      section, which was used;
    - [hap_committed] (IV199): the premises of [LifeHS.hap_client] hold
      together, with the header stage of the reference parser in the place
      of HAProxy's label machine (for that one: h1/bridge/HeadMain.v).

    Octets and runs of the model.  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import ZArith List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HSKeep HSObs.
From FvHttp Require SFDiscard.
From FvNgxBridge Require IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From FvHapBridge Require Import HeadSpec.
From IVHF Require NgxHF NgxHFWitness HapHF HapHFWitness.
From IVLife Require NgxLife HapLife LifeHS.
Import ListNotations.

Module NgxW.
Import String IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun NgxLife.
Local Open Scope Z_scope.
Local Abbreviation b := String.list_byte_of_string (only parsing).
Local Abbreviation Run := (CallerRun Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation Step := (CStep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).

(** The client's first write, and what it writes after that. *)
Definition q_post : request :=
  mkRequest (b "POST") (b "http://a/p") (1%nat, 1%nat) [(b "Host", b "a"); (b "Content-Length", b "2")] (b "hi") [].
Definition writes : list bytes := [ser q_post; b "GET"].
Definition stream : list Z := ReqLineStep.zs (xs writes).

Local Abbreviation part i j := (PL.seg stream i j).
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.

(** The header section arrives alone.  [s]: the state after the call of
    [ngx_http_handler]. *)
Lemma to_body : exists c q ls tr, let s := St (PLen c) q ls tr in Run stream s /\ handed s /\
  BSC.l_w c = part 0 54 /\ BSC.l_d c = 0 /\ BSC.l_p c = 54 /\ BSC.l_rest c = 2 /\ BSC.l_out c = [].
Proof.
  do 4 eexists. cbv zeta. split.
  - exists (part 0 54), (Q.mkReq [] RL.fresh 0 0 S.hst0 (-1) 0 (-1) 0). split; [vm_compute; repeat split|]. split.
    { eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
      norm; eapply CS1; [eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|vm_compute; discriminate]|].
      norm; eapply CS1; [eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]]|].
      norm; eapply CS1; [eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]]|].
      norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
      norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|].
      norm; eapply CS1; [eapply SClose; reflexivity|]. norm. apply CS0. }
    exists (part 54 59). vm_compute. reflexivity.
  - split; [unfold handed; cbn [c_tr]; rewrite ?in_app_iff; right; left; reflexivity|]. vm_compute. repeat split.
Qed.

(** From there: the body arrives with the next octets, and the request is
    accepted at octet 56; or it ends, with the same octets read as
    before. *)
Theorem handed_not_read : exists s, Run stream s /\ handed s /\ scan s = Some 54 /\ got (c_ph s) = part 0 54 /\
  (exists s1, Star s s1 /\ Run stream s1 /\ c_ph s1 = PEnd (EAcc stream 56 (RL.str "hi"%string))) /\
  (exists s2, Step s s2 /\ Run stream s2 /\ c_ph s2 = PEnd (EEarly (part 0 54) CutAfter)).
Proof.
  destruct to_body as (c & q & ls & tr & R & H & W & D & P0 & Re & O). destruct c as [w0 d0 p0 r0 o0]. cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out] in *. subst w0 d0 p0 r0 o0.
  destruct R as (w1 & q0 & F & St0 & _). eexists. split; [exists w1, q0; split; [exact F|]; split; [exact St0|exists (part 54 59); vm_compute; reflexivity]|].
  split; [exact H|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - assert (St1 : Star (St (PLen (BSC.LC (part 0 54) 0 54 2 [])) q ls tr) (St (PEnd (EAcc stream 56 (RL.str "hi"%string))) q ls tr)).
    { eapply CS1; [apply SLen; apply (BSC.LRead _ (part 54 59))|].
      norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 2); vm_compute; [split; [reflexivity|discriminate]|discriminate]|].
      norm; eapply CS1; [apply SLenEnd; vm_compute; reflexivity|]. norm. apply CS0. }
    exists (St (PEnd (EAcc stream 56 (RL.str "hi"%string))) q ls tr). split; [exact St1|]. split; [|reflexivity]. exists w1, q0. split; [exact F|]. split; [exact (cstar_trans _ _ _ _ _ _ _ _ _ St0 St1)|]. exists []. rewrite app_nil_r. reflexivity.
  - assert (X : Step (St (PLen (BSC.LC (part 0 54) 0 54 2 [])) q ls tr) (St (PEnd (EEarly (part 0 54) CutAfter)) q ls tr)) by (apply SEarly; reflexivity).
    eexists. split; [exact X|]. split; [|reflexivity]. exists w1, q0. split; [exact F|]. split; [exact (cstar_trans _ _ _ _ _ _ _ _ _ St0 (cstar_one _ _ _ _ _ _ _ _ X))|].
    exists (part 54 59). vm_compute. reflexivity.
Qed.

(** Every premise of [LifeHS.ngx_client] at once, and what it gives. *)
Theorem ngx_committed : ser_ok q_post = true /\ NgxHF.Short (xs writes) /\ exists s, Run (ReqLineStep.zs (xs writes)) s /\
  c_ph s = PEnd (EAcc stream 56 (RL.str "hi"%string)) /\ LifeHS.ngx_hs s = LifeHS.committed 59 56 /\
  OReach false writes RelRfc (LifeHS.ngx_hs s) /\ SFDiscard.ospans (LifeHS.ngx_hs s) = [(0, 56)%nat] /\ SFDiscard.ProcOrigin writes (LifeHS.ngx_hs s).
Proof.
  assert (O : ser_ok q_post = true) by (vm_compute; reflexivity). assert (Sh : NgxHF.Short (xs writes)) by (unfold NgxHF.Short; vm_compute; discriminate).
  split; [exact O|]. split; [exact Sh|]. destruct handed_not_read as (_ & _ & _ & _ & _ & (s & _ & R & E) & _). exists s. unfold stream in R.
  destruct (LifeHS.ngx_client _ _ _ _ _ _ false q_post [b "GET"] s _ _ _ NgxHFWitness.calls O Sh R E) as (_ & Re & Sp & _ & Pr).
  split; [exact R|]. split; [exact E|]. split; [unfold LifeHS.ngx_hs, LifeHS.ngx_hs_at; rewrite E; reflexivity|]. split; [exact Re|]. split; [|exact Pr].
  rewrite Sp. vm_compute. reflexivity.
Qed.
End NgxW.

Module HapW.
Import HapState HapObs HapChunk HapInc HapBody HapDemux HapDemuxSem HapFinal HapHFWitness HapLife.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation Run := (DRun unit Q0 (no_undo unit) 1024).

Theorem stream_before_body : exists tr w, Run w1 tr (LOut, w) /\ d_sc unit w = true /\ d_stat unit w = DGo /\ d_st unit w = MData /\
  d_curr unit w = 3%N /\ d_data unit w = b "he" /\ d_line unit w <> None.
Proof.
  pose proof (DRun0 unit Q0 (no_undo unit) 1024 w1 ltac:(le_c)) as R. enter R. head R (length w1 - 2) MData F_CLEN 5%N q_post. data R 2. leave R.
  do 2 eexists. split; [exact R|]. repeat split. discriminate.
Qed.

Theorem complete_no_stream : exists tr t w w', Run (ser q_post ++ more) tr (LLeave t false, w) /\ d_stat unit w = DBlk /\ d_sc unit w = false /\ d_data unit w = b "hello" /\
  Run (ser q_post ++ more) (tr ++ [DNoStream unit]) (LOut, w') /\ d_stat unit w' = DOther /\ d_sc unit w' = false /\ d_buf unit w' = more.
Proof.
  pose proof (DRun0 unit Q0 (no_undo unit) 1024 (ser q_post ++ more) ltac:(le_c)) as R. enter R. head R (length (ser q_post) - 5) MData F_CLEN 5%N q_post. data R 5.
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) => pose proof (XDone unit Q0 (no_undo unit) cap w t eq_refl) as S; step_with R S; clear S end.
  do 4 eexists. split; [exact R|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
  { eapply DRunS; [exact R|]. apply XNoStream; [discriminate|reflexivity]. }
  vm_compute. repeat split.
Qed.

(** "zz" is no chunk size. *)
Definition bad_head : bytes := b "POST / HTTP/1.1" ++ crlf ++ b "Host: b" ++ crlf ++ b "Transfer-Encoding: chunked" ++ crlf ++ crlf.
Definition bad : bytes := bad_head ++ b "zz" ++ crlf.
Definition q_bad : request := mkRequest (b "POST") (b "/") (1, 1) [(b "Host", b "b"); (b "Transfer-Encoding", b "chunked")] [] [].

Theorem refused_buffer : exists tr w, Run bad tr (LOut, w) /\ d_stat unit w = DRefuse MSize 0 /\ d_line unit w <> None /\
  In (DEnter unit) tr /\ d_buf unit w = bad /\ forall n, Del unit Q0 (no_undo unit) 1024 bad tr (LOut, w) n -> n = 0.
Proof.
  pose proof (DRun0 unit Q0 (no_undo unit) 1024 bad ltac:(le_c)) as R. enter R. head R (length bad_head) MSize F_CHNK 0%N q_bad.
  match type of R with DRun _ _ _ _ _ _ (LLoop ?t, ?w) =>
    pose proof (br_size_err0 (whole unit Q0 tt) (d_view unit w t) (-1)%Z 0%N ltac:(vm_compute; first [exact I|reflexivity|auto]) eq_refl eq_refl ltac:(vm_compute; reflexivity) ltac:(lia)) as B;
    assert (S : BodyCall unit Q0 1024 w t (RdErr MSize 0) [EvErr MSize 0] w) end.
  { eexists. split; [exact B|]. split; [reflexivity|]. split; [reflexivity|]. split; [eexists; split; [reflexivity|reflexivity]|reflexivity]. }
  apply XBodyErr with (rk := no_undo unit) in S; [|left; reflexivity]. step_with R S. clear S B.
  do 2 eexists. split; [exact R|]. split; [reflexivity|]. split; [discriminate|]. split; [left; reflexivity|]. split; [vm_compute; reflexivity|].
  intros n D.
  pose proof (deleted unit top Q0 (no_undo unit) 1024 (quiet_ok unit top top CI ci_ok) ltac:(discriminate) I _ _ _ _ D) as L. match type of L with ?x = n + ?y => let x' := eval vm_compute in x in let y' := eval vm_compute in y in change (x' = n + y') in L end. lia.
Qed.

Definition writes : list bytes := [ser q_post; more].
(** Every premise of [LifeHS.hap_client] at once, and what it gives. *)
Theorem hap_committed : ser_ok q_post = true /\ HeadReads (whole0 unit CI) /\ exists p tr o w, Run p tr (o, w) /\ d_stat unit w = DBlk /\ p ++ d_recvd unit tr = xs writes /\
  let h := LifeHS.hap_hs unit (length (xs writes)) (o, w) in LifeHS.left unit (o, w) = more /\
  OReach false writes RelRfc h /\ SFDiscard.ospans h = [(0, length (ser q_post))] /\ SFDiscard.ProcOrigin writes h.
Proof.
  assert (O : ser_ok q_post = true) by (vm_compute; reflexivity). split; [exact O|]. split; [exact ci_reads|].
  destruct post_run as (p & tr & o & w & R & G & E & _). assert (E' : p ++ d_recvd unit tr = xs writes) by (rewrite <- E; vm_compute; reflexivity).
  exists p, tr, o, w. split; [exact R|]. split; [exact G|]. split; [exact E'|]. rewrite <- E'.
  destruct (LifeHS.hap_client unit top top CI 1024 false q_post [more] more p tr o w ci_ok ci_quiet ci_reads ltac:(lia) O ltac:(discriminate) ltac:(vm_compute; reflexivity) R G (eq_sym E)) as (A1 & A2 & A3 & _ & A4).
  { exists []. rewrite app_nil_r. symmetry. exact E'. }
  cbv zeta. auto.
Qed.
End HapW.
