(** * HSD-III-B: a refusal made before the method is known, under S₂

    [HSLimit.rfc_head_desync] (HS309) is a run of HS's RFC domain: the
    client sends a HEAD and pipelines a GET; the server has two octets of
    the request line when it times out, refuses with a 408 for the request
    ([Refused], not [Idled]), and, with no method read, frames it as
    [HFDuplex.AnswersFor] asks, for a method that is not HEAD, with
    content.  The client reads it against its HEAD and takes the header
    section for the whole response.

    [head8] writes that run as events, up to the client's first read.

    - [head8_trace]: it is in both execution domains of HSD-III-A.
    - [head8_desync], [head8_desync1]: it is a desync of the frozen SD 2.0
      ([D_message], [DM_short]: the server put one message, the client
      took it to be over before its end).
    - [head8_zrule], [head8_idled]: no entry of the server is [Idled], so
      every server interpretation admits it, S₂ ([ZRule ZNone]) and
      [ServerIdled] included.
    - [head8_strict]: [c_wait] holds two requests when the client reads
      the 408, so [ClientStrict], which counts [c_wait], admits it too.  The
      GET is registered and no octet of it is written: this says nothing of
      a policy that counts the requests sent (HSD-F10).
    - [head8_admitz], [s2_counter], [all_counter]: every cell of the two
      tables of HSD-III-A is NO, MUST and SHOULD, every server
      interpretation, both clients.

    What it rests on.  The 408 is the one refusal [HFLimits.RefusalStep]
    does not constrain before the method is fixed ([HSLimit.rfc_gaps]).
    The server does not close after it: closing after a timeout is the
    policy [HFLimits.CloseOn408] (HSD-H1-03), which [Base] does not hold.
    [Base] reads RFC 9110 §9.3.2 (no content in a response to HEAD) as a
    duty on what the server knows, as [HFDuplex.AnswersFor] does (H₀).  The
    user's ruling on HF-O51d (2026-12-30) takes H₁, the duty on every
    response to an actual HEAD, for the full RFC domain: these runs are not
    in it, and S₂ is open there.  The 408 carries no Date and no
    explanation (HSD-F05).  All of this is in the model; it says nothing
    of any software.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXOctetsEx HSIdle HSRefuse HSLimit TRSync TRSurplusEx QARead QABound TREnds TRBook TRSafe TRCommon TRHop TRDesync TRNumber TRStandard HSDOne HSDInterp.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition g8 := mkRinst 0 0 r408c t408c 0.
Definition z8 : nat := len t408c - len smug_t.
Definition head8 : list xev := [XcStart 0 head_q head_u 0; XcWrite head_u; XcStart 1 gq gu (len head_u); XsArrive pre2; XsTake 0 (Refused 408 as_get) 0 0 Passing false; XsAnswer 0 [g8] false; XsWrite t408c; XcArrive t408c;
  XcRead 0 r408h 0 z8 true MSend].
Ltac plain := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|apply fin_same]]|]; cbn [server_ev KOccurs SOccurs xfacts fst snd].
Lemma head8_run : exists b, XRun cl_should origin_late head8 b.
Proof.
  assert (V : ReqOctets strict gu gq false) by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (R : XRun cl_should origin_late [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R.
  step (XcStart 0 head_q head_u 0). { plain; [|repeat split; exists false; exact head_u_octets]. repeat split; [eexists; exact head_u_octets|discriminate]. }
  step (XcWrite head_u). { plain; [split; [now left|]|]; exists []; vm_compute; reflexivity. }
  step (XcStart 1 gq gu (len head_u)). { plain; [|repeat split; eexists; exact V]. repeat split; [eexists; exact V|discriminate]. }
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

Lemma head8_xrun : XRun cl_should origin_late head8 (replay head8).
Proof. destruct head8_run as (b & R). rewrite <- (xrun_state _ _ _ _ R). exact R. Qed.
(** The one refusal is made on the two octets in, where no method is
    fixed ([HSLimit.rfc_gaps]). *)
Lemma head8_refusal : StepOk RefusalStep origin_late head8.
Proof.
  intros n e N a E. destruct (Nat.eq_dec n 4) as [->|Hn].
  - cbn in N. injection N as <-. vm_compute in E. injection E as <-. vm_compute. exact (proj1 rfc_gaps as_get).
  - do 9 (destruct n as [|n]; [first [lia|cbn in N; injection N as <-; vm_compute in E; apply (f_equal (@List.length _)) in E; cbn in E; discriminate E]|]). destruct n; discriminate N.
Qed.
Theorem head8_trace L : Base L cl_should origin_late head8.
Proof.
  assert (T : TraceRfc cl_should origin_late head8) by (split; [exact no_limits_ok|split; [exact head8_xrun|exact head8_refusal]]).
  destruct L; [exact T|split; [exact T|split; exact I]].
Qed.

(** ** The desync *)
Lemma g8_framed : Framed g8.
Proof. pose proof r408c_wrote as W. inversion W; subst; [exists as_get, CKeep; assumption|]. match goal with X : Wrote _ _ [] _ _ _ |- _ => inversion X end. Qed.
Theorem head8_desync : Desync (deeds1 head8).
Proof.
  left. apply (DM_short _ false 0 (stop g8) Over z8).
  - apply (H_reply head8 g8 true false); [vm_compute; now left|exact g8_framed].
  - apply (H_read head8 0 0 z8 true false); [vm_compute; now left|apply Nat.ltb_lt; vm_compute; reflexivity].
  - apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
Theorem head8_desync1 : D cl_should origin_late head8.
Proof. apply (proj2 (desync1_is _ _ _)). refine (desync_more _ _ _ head8_desync). intros d0 H. left. exact H. Qed.

(** ** Every interpretation admits it *)
Lemma head8_no_idle : forall k j m a e md b, nth_error head8 k <> Some (XsTake j (Idled m) a e md b).
Proof. intros k j m a e md b N. do 9 (destruct k as [|k]; [discriminate N|]). destruct k; discriminate N. Qed.
Lemma firstn_some {A} (t : list A) n k x : nth_error (firstn n t) k = Some x -> nth_error t k = Some x.
Proof. revert t k. induction n as [|n IH]; intros [|y t] [|k] N; cbn in N; try discriminate N; [exact N|exact (IH t k N)]. Qed.
Theorem head8_zrule z : ZRule z head8.
Proof. intros n e j _ (_ & (k & m & a & e' & md & b & N & _)). apply firstn_some in N. destruct (head8_no_idle _ _ _ _ _ _ _ N). Qed.
Theorem head8_idled : ServerIdled head8.
Proof.
  intros n e N (j & gs & w & m & -> & L). do 9 (destruct n as [|n]; [cbn in N; try discriminate N; injection N as <- <- <-; vm_compute in L; discriminate L|]). destruct n; discriminate N.
Qed.
(** [c_wait] holds two requests when the client reads the 408 (HSD-F10). *)
Theorem head8_strict : ClientStrict head8.
Proof.
  unfold ClientStrict. vm_compute cview. repeat constructor; intros (i & r & a & z & m & E & S & W); try discriminate E. vm_compute in W. discriminate W.
Qed.

Theorem head8_admitz L z cx : AdmitZ L z cx cl_should origin_late head8.
Proof. split; [apply head8_trace|split; [apply head8_zrule|destruct cx; [exact I|exact head8_strict]]]. Qed.
Theorem head8_admit L sx cx : Admit L sx cx cl_should origin_late head8.
Proof. split; [apply head8_trace|split; [destruct sx; [exact I|exact head8_idled]|destruct cx; [exact I|exact head8_strict]]]. Qed.
(** S₂, at both levels and with either client: NO. *)
Corollary s2_counter L cx : CounterZ L ZNone cx.
Proof. exists cl_should, origin_late, head8. split; [apply head8_admitz|exact head8_desync1]. Qed.
(** Every cell of both tables of HSD-III-A. *)
Corollary all_counter : (forall L z cx, CounterZ L z cx) /\ (forall L sx cx, Counter L sx cx).
Proof.
  split; [intros L z cx; exists cl_should, origin_late, head8; split; [apply head8_admitz|exact head8_desync1]|].
  intros L sx cx. exists cl_should, origin_late, head8. split; [apply head8_admit|exact head8_desync1].
Qed.
Corollary no_cell_safe : (forall L z cx, ~ SafeZ L z cx) /\ (forall L sx cx, ~ Safe L sx cx).
Proof.
  split; [intros L z cx S; exact (S _ _ _ (head8_admitz L z cx) head8_desync1)|intros L sx cx S; exact (S _ _ _ (head8_admit L sx cx) head8_desync1)].
Qed.

(** ** The same with the close

    [head8c] is [head8] where the server gives up on the connection with
    its 408: it stops reading at the refusal ([E_stops], so
    [HFLimits.CloseOn408] holds), the 408 says "close" (RFC 9112 §9.6,
    HSD-F09), and the run ends with the server's own close ([XsShut]).
    The client still takes the header section of the 408 for the whole
    answer to its HEAD; the close comes after the octets it misread. *)
Definition gc := mkRinst 0 0 TRNeed.late_r TRNeed.late_t 0.
Definition late_h : response := mkResponse (1, 1) 408 (B "Request Timeout") [(B "Connection", B "close"); (B "Content-Length", B "5")] [] [].
Definition zc : nat := len TRNeed.late_t - 5.
Definition head8c : list xev := [XcStart 0 head_q head_u 0; XcWrite head_u; XcStart 1 gq gu (len head_u); XsArrive pre2; XsTake 0 (Refused 408 as_get) 0 0 Halted true; XsAnswer 0 [gc] true; XsWrite TRNeed.late_t; XcArrive TRNeed.late_t;
  XcRead 0 late_h 0 zc true MClosed; XsShut].
Lemma head8c_run : exists b, XRun cl_should origin_late head8c b.
Proof.
  assert (V : ReqOctets strict gu gq false) by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (W : HFDuplex.Wrote as_get false [TRNeed.late_r] TRNeed.late_t false CClose) by exact (W_final _ _ _ _ _ TRNeed.late_text eq_refl ltac:(discriminate)).
  assert (R : XRun cl_should origin_late [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R.
  step (XcStart 0 head_q head_u 0). { plain; [|repeat split; exists false; exact head_u_octets]. repeat split; [eexists; exact head_u_octets|discriminate]. }
  step (XcWrite head_u). { plain; [split; [now left|]|]; exists []; vm_compute; reflexivity. }
  step (XcStart 1 gq gu (len head_u)). { plain; [|repeat split; eexists; exact V]. repeat split; [eexists; exact V|discriminate]. }
  step (XsArrive pre2). { plain; [|exact I]. split; [reflexivity|discriminate]. }
  step (XsTake 0 (Refused 408 as_get) 0 0 Halted true).
  { plain; [|repeat split; vm_compute; lia]. split; [reflexivity|]. split; [|exact (E_stops _ _ _ _ _ may_refuse_408)].
    apply (R1_refuse false no_limits Should 408 as_get Halted pre2 pre2); [|left; split; [reflexivity|right; reflexivity]].
    exists pre2, [], EOpen. split; [symmetry; apply app_nil_r|]. split; [split; [vm_compute; discriminate|intros _; vm_compute; discriminate]|]. apply SS_refuse. exact refusal_408_pre2. }
  step (XsAnswer 0 [gc] true).
  { plain.
    - split; [reflexivity|]. split; [reflexivity|]. exists (Refused 408 as_get), CClose. split; [reflexivity|]. split; [exists TRNeed.late_r, false; split; [reflexivity|]; split; [reflexivity|exact W]|]. split; [discriminate|]. split; [auto|]. split; [auto|]. split; [intros _ _; vm_compute; reflexivity|]. split; [discriminate|discriminate].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Refused 408 as_get). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ W) as (us & C & E). pose proof (cut_len _ _ _ C) as L. destruct us as [|u [|]]; try discriminate L. cbn in E. rewrite app_nil_r in E. subst u. exact C. }
  step (XsWrite TRNeed.late_t). { plain; [split; [exists []; reflexivity|auto]|]; exists []; vm_compute; reflexivity. }
  step (XcArrive TRNeed.late_t). { plain; [|exact I]. split; [reflexivity|discriminate]. }
  step (XcRead 0 late_h 0 zc true MClosed).
  { plain.
    - split; [now left|]. exists head_q, [gq], CClose. split; [reflexivity|]. split; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists head_q, [gq]. split; vm_compute; reflexivity. }
  step XsShut.
  { split; [|split; [vm_compute; reflexivity|]]. all: try (split; [|split; [apply begins_firstn'; vm_compute; reflexivity|apply fin_same]]). all: try discriminate. all: try exact I. all: cbn; try discriminate; try exact I; try tauto. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma head8c_xrun : XRun cl_should origin_late head8c (replay head8c).
Proof. destruct head8c_run as (b & R). rewrite <- (xrun_state _ _ _ _ R). exact R. Qed.
Lemma head8c_refusal : StepOk RefusalStep origin_late head8c.
Proof.
  intros n e N a E. destruct (Nat.eq_dec n 4) as [->|Hn].
  - cbn in N. injection N as <-. vm_compute in E. injection E as <-. vm_compute. exact (proj1 rfc_gaps as_get).
  - do 10 (destruct n as [|n]; [first [lia|cbn in N; injection N as <-; vm_compute in E; apply (f_equal (@List.length _)) in E; cbn in E; discriminate E]|]). destruct n; discriminate N.
Qed.
(** The close policy of HSD-H1-03 holds at every step. *)
Theorem head8c_close408 : StepOk CloseOn408 origin_late head8c.
Proof.
  intros n e N f E. destruct (Nat.eq_dec n 4) as [->|Hn].
  - cbn in N. injection N as <-. vm_compute. split; reflexivity.
  - do 10 (destruct n as [|n]; [first [lia|cbn in N; injection N as <-; vm_compute in E; apply (f_equal (@List.length _)) in E; cbn in E; discriminate E]|]). destruct n; discriminate N.
Qed.
Theorem head8c_says_close : says_close (rsp_fields TRNeed.late_r) = true /\ In XsShut head8c.
Proof. split; [vm_compute; reflexivity|vm_compute; tauto]. Qed.
Theorem head8c_trace L : Base L cl_should origin_late head8c.
Proof.
  assert (T : TraceRfc cl_should origin_late head8c) by (split; [exact no_limits_ok|split; [exact head8c_xrun|exact head8c_refusal]]).
  destruct L; [exact T|split; [exact T|split; exact I]].
Qed.
Lemma gc_framed : Framed gc.
Proof. exists as_get, CClose. exact TRNeed.late_text. Qed.
Theorem head8c_desync : Desync (deeds1 head8c).
Proof.
  left. apply (DM_short _ false 0 (stop gc) Over zc).
  - apply (H_reply head8c gc true false); [vm_compute; now left|exact gc_framed].
  - apply (H_read head8c 0 0 zc true false); [vm_compute; now left|apply Nat.ltb_lt; vm_compute; reflexivity].
  - apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
Theorem head8c_desync1 : D cl_should origin_late head8c.
Proof. apply (proj2 (desync1_is _ _ _)). refine (desync_more _ _ _ head8c_desync). intros d0 H. left. exact H. Qed.
Theorem head8c_zrule z : ZRule z head8c.
Proof.
  intros n e j _ (_ & (k & m & a & e' & md & b & N & _)). apply firstn_some in N.
  do 10 (destruct k as [|k]; [discriminate N|]). destruct k; discriminate N.
Qed.
Theorem head8c_idled : ServerIdled head8c.
Proof.
  intros n e N (j & gs & w & m & -> & L). do 10 (destruct n as [|n]; [cbn in N; try discriminate N; injection N as <- <- <-; vm_compute in L; discriminate L|]). destruct n; discriminate N.
Qed.
Theorem head8c_strict : ClientStrict head8c.
Proof.
  unfold ClientStrict. vm_compute cview. repeat constructor; intros (i & r & a & z & m & E & S & W); try discriminate E. vm_compute in W. discriminate W.
Qed.
Theorem head8c_admitz L z cx : AdmitZ L z cx cl_should origin_late head8c.
Proof. split; [apply head8c_trace|split; [apply head8c_zrule|destruct cx; [exact I|exact head8c_strict]]]. Qed.
Theorem head8c_admit L sx cx : Admit L sx cx cl_should origin_late head8c.
Proof. split; [apply head8c_trace|split; [destruct sx; [exact I|exact head8c_idled]|destruct cx; [exact I|exact head8c_strict]]]. Qed.
(** With the close policy added to the domain, every cell is still NO. *)
Corollary close_counter L z cx : exists c d t, AdmitZ L z cx c d t /\ StepOk CloseOn408 d t /\ D c d t.
Proof. exists cl_should, origin_late, head8c. split; [apply head8c_admitz|split; [exact head8c_close408|exact head8c_desync1]]. Qed.

(** ** One run for every cell (HSD-F12)

    The order of the quantifiers: one run, and then every reading of
    HSD-III-A admits it, of [AdmitZ] and of [Admit] alike, at both levels
    and with either client; and it is a desync.  [common_counter] for
    [head8]; [common_close] for [head8c], which also keeps the close
    policy at every step. *)
Theorem common_counter : exists c d t, D c d t /\
  (forall L z cx, AdmitZ L z cx c d t) /\ (forall L sx cx, Admit L sx cx c d t).
Proof. exists cl_should, origin_late, head8. split; [exact head8_desync1|split; [exact head8_admitz|exact head8_admit]]. Qed.
Theorem common_close : exists c d t, D c d t /\ StepOk CloseOn408 d t /\
  (forall L z cx, AdmitZ L z cx c d t) /\ (forall L sx cx, Admit L sx cx c d t).
Proof. exists cl_should, origin_late, head8c. split; [exact head8c_desync1|split; [exact head8c_close408|split; [exact head8c_admitz|exact head8c_admit]]]. Qed.
