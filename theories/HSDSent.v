(** * HSD-F10: the strict client, by the requests sent

    [HSDInterp.ClientStrict] counts the client's outstanding requests by
    [c_wait], which [HFXRun] grows at [XcStart]: in [HSDHead.head8] the GET
    is registered and not one octet of it is written, so the count of two
    is a count of what is registered, not of what is sent (HSD-F10).

    [head8w] is [head8] with the GET written in full before the server
    takes anything.  At the client's read of the 408 both requests are
    written whole ([c_out] holds both, [c_left] is empty) and neither has an answer ([head8w_sent]): two requests
    registered, two begun, two sent in full, none answered.  So every
    strict client that counts by any of these stages, and refuses a 408
    only with exactly one outstanding, admits it ([head8w_strict] is the
    one by [c_wait]).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXOctetsEx HSIdle HSRefuse HSLimit TRSync TRSurplusEx QARead QABound TREnds TRBook TRSafe TRCommon TRHop TRDesync TRNumber TRStandard HSDOne HSDInterp HSDHead.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition head8w : list xev := [XcStart 0 head_q head_u 0; XcWrite head_u; XcStart 1 gq gu (len head_u); XcWrite gu; XsArrive pre2; XsTake 0 (Refused 408 as_get) 0 0 Passing false; XsAnswer 0 [g8] false; XsWrite t408c; XcArrive t408c;
  XcRead 0 r408h 0 z8 true MSend].
Local Ltac plain := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|apply fin_same]]|]; cbn [server_ev KOccurs SOccurs xfacts fst snd].
Lemma head8w_run : exists b, XRun cl_should origin_late head8w b.
Proof.
  assert (V : ReqOctets strict gu gq false) by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (R : XRun cl_should origin_late [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R.
  step (XcStart 0 head_q head_u 0). { plain; [|repeat split; exists false; exact head_u_octets]. repeat split; [eexists; exact head_u_octets|discriminate]. }
  step (XcWrite head_u). { plain; [split; [now left|]|]; exists []; vm_compute; reflexivity. }
  step (XcStart 1 gq gu (len head_u)). { plain; [|repeat split; eexists; exact V]. repeat split; [eexists; exact V|discriminate]. }
  step (XcWrite gu). { plain; [split; [now left|]|]; exists []; vm_compute; reflexivity. }
  step (XsArrive pre2). { plain; [|exact I]. split; [reflexivity|discriminate]. }
  step (XsTake 0 (Refused 408 as_get) 0 0 Passing false).
  { plain; [|repeat split; vm_compute; lia]. split; [reflexivity|]. split; [|exact ends_408].
    apply (R1_refuse false no_limits Should 408 as_get Passing pre2 pre2); [|left; split; [reflexivity|left; reflexivity]].
    exists pre2, [], EOpen. split; [symmetry; apply app_nil_r|]. split; [split; [vm_compute; discriminate|intros _; vm_compute; discriminate]|]. apply SS_refuse. exact refusal_408_pre2. }
  step (XsAnswer 0 [g8] false).
  { pose proof r408c_wrote as W. plain.
    - split; [reflexivity|]. split; [reflexivity|]. exists (Refused 408 as_get), CKeep. split; [reflexivity|]. split; [exists r408c, false; split; [reflexivity|]; split; [reflexivity|exact W]|]. repeat split; try discriminate; intros; discriminate.
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Refused 408 as_get). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ W) as (us & C & E). inversion C as [|r0 u0 B|r0 u0 k0 ws0 us0 U0 C0]; subst; [cbn in E; rewrite app_nil_r in E; subst u0; exact (Cut_close _ _ _ B)|]. inversion C0; subst. cbn in E. rewrite app_nil_r in E. subst u0. exact C. }
  step (XsWrite t408c). { plain; [split; [|now left]|]; exists []; vm_compute; reflexivity. }
  step (XcArrive t408c). { plain; [|exact I]. split; [reflexivity|discriminate]. }
  step (XcRead 0 r408h 0 z8 true MSend).
  { plain.
    - split; [now left|]. exists head_q, [gq], CKeep. split; [reflexivity|]. split; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists head_q, [gq]. split; vm_compute; reflexivity. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.

Lemma head8w_xrun : XRun cl_should origin_late head8w (replay head8w).
Proof. destruct head8w_run as (b & R). rewrite <- (xrun_state _ _ _ _ R). exact R. Qed.
(** The one refusal is made on the two octets in, where no method is
    fixed ([HSLimit.rfc_gaps]). *)
Lemma head8w_refusal : StepOk RefusalStep origin_late head8w.
Proof.
  intros n e N a E. destruct (Nat.eq_dec n 5) as [->|Hn].
  - cbn in N. injection N as <-. vm_compute in E. injection E as <-. vm_compute. exact (proj1 rfc_gaps as_get).
  - do 10 (destruct n as [|n]; [first [lia|cbn in N; injection N as <-; vm_compute in E; apply (f_equal (@List.length _)) in E; cbn in E; discriminate E]|]). destruct n; discriminate N.
Qed.
Theorem head8w_trace L : Base L cl_should origin_late head8w.
Proof.
  assert (T : TraceRfc cl_should origin_late head8w) by (split; [exact no_limits_ok|split; [exact head8w_xrun|exact head8w_refusal]]).
  destruct L; [exact T|split; [exact T|split; exact I]].
Qed.

(** ** The desync *)
Theorem head8w_desync : Desync (deeds1 head8w).
Proof.
  left. apply (DM_short _ false 0 (stop g8) Over z8).
  - apply (H_reply head8w g8 true false); [vm_compute; now left|exact g8_framed].
  - apply (H_read head8w 0 0 z8 true false); [vm_compute; now left|apply Nat.ltb_lt; vm_compute; reflexivity].
  - apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
Theorem head8w_desync1 : D cl_should origin_late head8w.
Proof. apply (proj2 (desync1_is _ _ _)). refine (desync_more _ _ _ head8w_desync). intros d0 H. left. exact H. Qed.

(** ** Every interpretation admits it *)
Lemma head8w_no_idle : forall k j m a e md b, nth_error head8w k <> Some (XsTake j (Idled m) a e md b).
Proof. intros k j m a e md b N. do 10 (destruct k as [|k]; [discriminate N|]). destruct k; discriminate N. Qed.
Theorem head8w_zrule z : ZRule z head8w.
Proof. intros n e j _ (_ & (k & m & a & e' & md & b & N & _)). apply firstn_some in N. destruct (head8w_no_idle _ _ _ _ _ _ _ N). Qed.
Theorem head8w_idled : ServerIdled head8w.
Proof.
  intros n e N (j & gs & w & m & -> & L). do 10 (destruct n as [|n]; [cbn in N; try discriminate N; injection N as <- <- <-; vm_compute in L; discriminate L|]). destruct n; discriminate N.
Qed.
(** The client has two requests outstanding when it reads the 408. *)
Theorem head8w_strict : ClientStrict head8w.
Proof.
  unfold ClientStrict. vm_compute cview. repeat constructor; intros (i & r & a & z & m & E & S & W); try discriminate E. vm_compute in W. discriminate W.
Qed.

Theorem head8w_admitz L z cx : AdmitZ L z cx cl_should origin_late head8w.
Proof. split; [apply head8w_trace|split; [apply head8w_zrule|destruct cx; [exact I|exact head8w_strict]]]. Qed.
Theorem head8w_admit L sx cx : Admit L sx cx cl_should origin_late head8w.
Proof. split; [apply head8w_trace|split; [destruct sx; [exact I|exact head8w_idled]|destruct cx; [exact I|exact head8w_strict]]]. Qed.
(** S₂, at both levels and with either client: NO. *)
Corollary s2_counter L cx : CounterZ L ZNone cx.
Proof. exists cl_should, origin_late, head8w. split; [apply head8w_admitz|exact head8w_desync1]. Qed.
(** Every cell of both tables of HSD-III-A. *)
Corollary all_counter : (forall L z cx, CounterZ L z cx) /\ (forall L sx cx, Counter L sx cx).
Proof.
  split; [intros L z cx; exists cl_should, origin_late, head8w; split; [apply head8w_admitz|exact head8w_desync1]|].
  intros L sx cx. exists cl_should, origin_late, head8w. split; [apply head8w_admit|exact head8w_desync1].
Qed.
Corollary no_cell_safe : (forall L z cx, ~ SafeZ L z cx) /\ (forall L sx cx, ~ Safe L sx cx).
Proof.
  split; [intros L z cx S; exact (S _ _ _ (head8w_admitz L z cx) head8w_desync1)|intros L sx cx S; exact (S _ _ _ (head8w_admit L sx cx) head8w_desync1)].
Qed.


(** At the read of the 408 (the tenth event), both requests are written
    whole, none is answered, and the client has two outstanding. *)
Theorem head8w_sent : nth_error head8w 9 = Some (XcRead 0 r408h 0 z8 true MSend) /\
  let k := fst (replay (firstn 9 head8w)) in
  c_sent k = [head_q; gq] /\ c_out k = head_u ++ gu /\ c_left k = [] /\ c_all k = t408c /\ c_got k = [] /\ len (c_wait k) = 2.
Proof. vm_compute. repeat split. Qed.
Theorem head8w_common : exists c d t, D c d t /\ (forall L z cx, AdmitZ L z cx c d t) /\ (forall L sx cx, Admit L sx cx c d t).
Proof. exists cl_should, origin_late, head8w. split; [exact head8w_desync1|split; [exact head8w_admitz|exact head8w_admit]]. Qed.

(** ** The strict client, counting what is sent in full

    [c_sent] and [c_wait] grow at [XcStart] alike; [c_out] is what has
    been written and [c_left] what of the request being written is still
    to go, and [XcStart] asks [c_left = []], so only the last request
    registered can be unwritten.  [sent_waits] counts the outstanding
    requests that are written in full; a request that has begun is
    between the two counts. *)
Definition sent_waits (k : cconn) : nat := match c_left k with [] => len (c_wait k) | _ => len (c_wait k) - 1 end.
Definition UseFinal408Sent (k : cconn) (e : xev) : Prop :=
  exists i r a z m, e = XcRead i r a z true m /\ rsp_status r = 408 /\ sent_waits k = 1.
Definition ClientStrictSent (t : list xev) : Prop := Forall (fun p => ~ UseFinal408Sent (fst p) (snd p)) (cview t).
Theorem head8w_strict_sent : ClientStrictSent head8w.
Proof.
  unfold ClientStrictSent. vm_compute cview. repeat constructor; intros (i & r & a & z & m & E & S & W); try discriminate E. vm_compute in W. discriminate W.
Qed.
(** Under both counts the client of [head8w] is strict, and the run is a
    desync admitted by every reading of HSD-III-A. *)
Theorem head8w_both_counts : ClientStrict head8w /\ ClientStrictSent head8w /\ D cl_should origin_late head8w /\ (forall L z cx, AdmitZ L z cx cl_should origin_late head8w).
Proof. split; [exact head8w_strict|split; [exact head8w_strict_sent|split; [exact head8w_desync1|exact head8w_admitz]]]. Qed.
