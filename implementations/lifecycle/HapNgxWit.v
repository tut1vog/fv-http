(** * IV393: HAProxy's output, read by nginx, computed

    The POST of [HapForwardWit.post_forward] and the GET of
    [HapForwardWit.get_forward], with the octets that [HapEmit.W] gives for
    them.  nginx's caller reads the first with twenty octets of the second,
    accepts it, goes on behind it in the same buffer, reads the rest and
    accepts the second.

    [hap_ngx_joined]: all premises of [HapNgx.hap_ngx_two] hold together, and
    its conclusion.  Both sides are function models, HAProxy's from
    [HapDemux]'s runs to [W] and nginx's caller with models as callees.  The
    record [o_kept] of the two C calls at the first body's end is written
    down here: unlike [SpecJoinWit.w_kept] it is not the result of a run of
    the C functions.  That HAProxy sends the two one behind the other on one
    connection is not shown here (R).  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import ZArith List Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HSKeep HSObs HFOctets.
From FvHttp Require Import SDGeneric SDTrans SDAudit SDCore.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd.
From FvHapBridge Require HapHtx HapEmit.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness HapHFWitness HapHFConn.
From IVLife Require HapForward HapForwardWit HapNgx ConnWit.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS NgxTwoSafe.
Import ListNotations.
Local Open Scope Z_scope.
Module FW := HapForwardWit.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The octets *)
Definition o1 : bytes := Eval vm_compute in FW.lines ["POST /form HTTP/1.1"; "host: a.example"; "content-type: text/plain"; "content-length: 5"] (String.list_byte_of_string "hello").
Definition o2 : bytes := Eval vm_compute in FW.lines ["GET /index.html?x=1 HTTP/1.1"; "host: a.example"; "accept: */*"] [].
Local Open Scope list_scope.
Definition stream : list Z := Eval vm_compute in enc (xs [o1; o2]).
Definition n1 : nat := Eval vm_compute in List.length o1.
(** What has arrived when the first request begins. *)
Definition here : list Z := Eval vm_compute in firstn (n1 + 20) stream.
Definition body : list Z := Eval vm_compute in skipn (n1 - 5) (firstn n1 stream).
(** nginx's parser has written NUL over the colon and the CR of the three
    field lines. *)
Fixpoint nul_from (i : nat) (l : list nat) (x : list Z) : list Z := match x with [] => [] | c :: r => (if existsb (Nat.eqb i) l then 0%Z else c) :: nul_from (S i) l r end.
Definition nul_at : list nat -> list Z -> list Z := nul_from 0.
Definition mem : list Z := Eval vm_compute in nul_at [25; 36; 50; 62; 78; 81]%nat here.
Definition o_hand : SpecHandoff.handoff := Eval vm_compute in SpecHandoff.mkHand mem n1 (skipn n1 here) SpecRequestInit.new_request.
Definition o_kept : SpecBodyEnd.kept := Eval vm_compute in SpecBodyEnd.mkKept mem (n1 - 5) 5 o_hand.
Definition o_calls (x : SE.kept) : Prop := x = o_kept.
Lemma o_ok x : o_calls x -> SE.kept_ok x /\ SE.kept_in x.
Proof. intros ->. split; [split; [|split]; vm_compute; reflexivity|vm_compute; lia]. Qed.

(** ** nginx's two runs *)
Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].

Lemma first : exists s0 s1, Star (start_in [] here fresh0) s0 /\ ExitAt s0 o_kept /\ Star s0 s1 /\
  c_ph s1 = PEnd (EAcc here (Z.of_nat n1) body) /\ Q.rq_keep (c_rq s1) <> 0 /\ got (c_ph s1) = got (c_ph s0).
Proof.
  do 2 eexists. split.
  { eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
    norm; eapply CS1; [host_ok|].
    norm; eapply CS1; [store|]. norm; eapply CS1; [store|]. norm; eapply CS1; [store|].
    norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
    norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|]. norm. apply CS0. }
  split.
  { do 2 eexists. split; [reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; reflexivity]].
    split; [vm_compute; split; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; reflexivity]. }
  split.
  { eapply CS1; [eapply SClose; reflexivity|].
    norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 5); vm_compute; [split; [reflexivity|discriminate]|discriminate]|].
    norm; eapply CS1; [apply SLenEnd; vm_compute; reflexivity|]. norm. apply CS0. }
  split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|vm_compute; reflexivity].
Qed.

Definition k2 : list Z := Eval vm_compute in firstn n1 mem.
Definition r2 : list Z := Eval vm_compute in skipn n1 here.
Lemma second : exists q ls tr, Star (start_in k2 r2 fresh0) (St (PEnd (EAcc (k2 ++ skipn n1 stream) (Z.of_nat (List.length stream)) [])) q ls tr).
Proof.
  do 3 eexists.
  eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|].
  norm; eapply CS1; [apply SLine; apply (CL.LRead _ (skipn (n1 + 20) stream))|].
  norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
  norm; eapply CS1; [host_ok|].
  norm; eapply CS1; [store|]. norm; eapply CS1; [store|].
  norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
  norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|].
  norm; eapply CS1; [eapply SClose; reflexivity|]. norm. apply CS0.
Qed.

Lemma run : exists e, TwoExec Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep stream e /\ TwoRepr (fun i => i = SI.new_request) o_calls o_kept e /\ Continuous e.
Proof.
  destruct first as (s0 & s1 & St & Ex & Bo & E1 & Kp & G). destruct second as (q & ls & tr & Nx).
  match type of Nx with CStar _ _ _ _ _ _ _ ?s => set (s2 := s) in * end.
  exists (mkExec [] here fresh0 s0 s1 k2 r2 fresh0 s2). split; [|split; [|exact G]].
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exact St.
    + destruct Ex as (h & k & E & _). exists h, k. exact E.
    + exact Bo.
    + do 3 eexists. exact E1.
    + exact Kp.
    + exact Nx.
    + do 3 eexists. reflexivity.
    + rewrite E1. exists (skipn (n1 + 20) stream). vm_compute. reflexivity.
    + intros d E. change (k2 ++ skipn n1 stream = k2 ++ r2 ++ d) in E. apply app_inv_head, (f_equal (skipn 20)) in E.
      change (skipn 20 (r2 ++ d)) with d in E. exists []. rewrite <- E, <- G, E1. vm_compute. reflexivity.
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exists SI.new_request. split; [reflexivity|]. repeat split.
    + reflexivity.
    + exact Ex.
    + vm_compute. reflexivity.
    + reflexivity.
    + repeat split.
Qed.

(** ** Both together *)
Local Abbreviation Thru := (HapNgx.Through unit HapHFWitness.top HapHFConn.CF 1024 HapEmit.phi0).
Lemma goes_through q r len o : FW.Goes q r len o -> Thru q o (HapOutput.fwd_request HapEmit.phi0 (HapForward.rec_from r len)).
Proof. intros (Ok & Nc & Dn & F & h & HD & HW & _). split; [exact Ok|exact Nc|]. exists HapHFWitness.more, r, HapHFWitness.more, len, h. split; [exact Dn|]. split; [exact F|]. split; [exact HD|]. split; [exact HW|reflexivity]. Qed.

Theorem hap_ngx_joined : exists a1 a2 e, Thru HapHFWitness.q_post o1 a1 /\ Thru HapHFWitness.q_get o2 a2 /\
  TwoExec Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (enc (xs [o1; o2])) e /\ TwoRepr (fun i => i = SI.new_request) o_calls o_kept e /\ Continuous e /\
  TextJoined false o1 o2 a1 a2 [] e /\ HapForward.FwdCorr HapHFWitness.q_post a1 /\ HapForward.FwdCorr HapHFWitness.q_get a2 /\ ~ ChainSmuggling (ngx_obs [o1; o2] e) 0.
Proof.
  destruct run as (e & T & R & G). pose proof (goes_through _ _ _ _ FW.post_forward) as T1. pose proof (goes_through _ _ _ _ FW.get_forward) as T2.
  do 2 eexists. exists e. split; [exact T1|]. split; [exact T2|]. split; [exact T|]. split; [exact R|]. split; [exact G|].
  destruct (HapNgx.hap_ngx_two unit HapHFWitness.top HapHFWitness.top HapHFConn.CF 1024 HapHFConn.cf_ok HapHFConn.cf_quiet HapHFConn.cf_reads ltac:(lia)
    _ (fun i X => X) o_calls (fun x B => proj1 (o_ok x B)) (fun x B => proj2 (o_ok x B)) _ _ _ _ _ _ NgxHFWitness.calls
    HapEmit.phi0 HapEmit.phi0 _ _ o1 o2 _ _ [] e o_kept T1 T2 ltac:(unfold NgxHF.Short; vm_compute; discriminate) T R G) as (J & C1 & C2 & N).
  split; [exact J|]. split; [exact C1|]. split; [exact C2|]. exact (N []).
Qed.
