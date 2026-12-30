(** * HSD-III-B: the HEAD witness, with the fields of HSD-F05 and the close of HSD-F09

    [HSDHead.head8c] leaves out what RFC 9110 asks for outside HF's model,
    the same four things HSD-F05 found in the idle witness:

    - a [Date] in the 4xx of a server that has a clock (section 6.6.1,
      MUST);
    - a [Content-Type] where the media type is known (section 8.3,
      SHOULD);
    - a [User-Agent] in each request, unless configured not to
      (section 10.1.5, SHOULD);
    - an explanation of the error in a 4xx, and whether it is temporary
      (section 15.5, SHOULD).

    [head9] is [head8c] with all four: the HEAD [hq] and the GET [gq9]
    carry a [User-Agent]; the 408 [r9] carries a [Date], "close", a
    [Content-Type] of [text/plain] and a body that says what went wrong
    and that it is temporary.  It then closes as HSD-F09 asks (RFC 9112
    section 9.6): the server stops reading at the refusal
    ([HFLimits.CloseOn408]), ends its write side after the 408
    ([XsShut]); the client sees the end and sends nothing more (its GET
    stays unwritten); the rest of the HEAD comes in and is not read; the
    client's end comes in; the server closes the rest ([XsGone]).

    The mechanism is that of [HSDHead.head8]: the server has two octets of
    the HEAD, refuses with a 408 for the request, frames it for a method
    that is not HEAD (it has none), with content; the client reads it
    against its HEAD and takes the header section for the whole response
    ([D_message], [DM_short]).

    - [head9_run], [head9_trace]: an execution of HF in both domains of
      HSD-III-A; [head9_close408]: the close policy holds at every step;
    - [head9_desync1], [head9_not_core]: the frozen desync, and the core
      broken;
    - [head9_admitz], [head9_admit]: every interpretation of HSD-III-A
      admits it, S₂ and the strict client included;
    - [head9_fields]: the four obligations, read off the messages;
      [head9_end]: both ends closed, one entry, the request not read;
    - [head9_verdict]: all of it.

    What the model can not say, as in HSD-F05: that the [Date] is the time
    of the response and the server has a clock, or that the words of the
    body explain the error ([head9_fields] says which bytes they are).
    The NO is for [Base], which reads RFC 9110 section 9.3.2 as a duty on
    what the server knows (H₀).  Under H₁, the user's ruling for the full
    RFC domain, the 408 to a HEAD may carry no content, so [head9] is not
    in that domain and leaves its cells as they are.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXOctetsEx HSIdle HSRefuse HSLimit TRSync TRSurplusEx QARead QABound TREnds TRBook TRSafe TRCommon TRHop TRDesync TRNumber TRStandard HSDOne HSDInterp HSDHead.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The messages *)
Definition ua9 : bytes := B "hsd-witness/1".
Definition hq : request := mkRequest (B "HEAD") (B "/a") (1, 1) [(B "Host", B "a"); (B "User-Agent", ua9)] [] [].
Definition hu : bytes := ser hq.
Definition gq9 : request := mkRequest (B "GET") (B "/b") (1, 1) [(B "Host", B "a"); (B "User-Agent", ua9)] [] [].
Definition gu9 : bytes := ser gq9.
Definition hrest : bytes := skipn 2 hu.
Lemma hu_split : hu = pre2 ++ hrest.
Proof. vm_compute. reflexivity. Qed.

Definition date9 : bytes := B "Wed, 30 Dec 2026 05:00:00 GMT".
Definition ctype9 : bytes := B "text/plain; charset=utf-8".
Definition why9 : bytes := B "Request Timeout: the server did not receive a complete request message within the time that it was prepared to wait. This condition is temporary; the request may be repeated on a new connection.".
Definition t9 : bytes := lines [B "HTTP/1.1 408 Request Timeout"; B "Date: Wed, 30 Dec 2026 05:00:00 GMT"; B "Connection: close"; B "Content-Type: text/plain; charset=utf-8"; B "Content-Length: 194"; []] ++ why9.
Definition r9 : response := mkResponse (1, 1) 408 (B "Request Timeout")
  [(B "Date", date9); (B "Connection", B "close"); (B "Content-Type", ctype9); (B "Content-Length", B "194")] why9 [].
(** What a client that reads it against a HEAD takes: the head alone. *)
Definition r9h : response := mkResponse (1, 1) 408 (B "Request Timeout")
  [(B "Date", date9); (B "Connection", B "close"); (B "Content-Type", ctype9); (B "Content-Length", B "194")] [] [].
Lemma why9_len : len why9 = 194. Proof. vm_compute. reflexivity. Qed.
Lemma t9_text : RspOctets rstrict as_get t9 r9 CClose.
Proof. pose proof (resp_exec_sound rstrict false 200 as_get t9 r9 [] CClose ltac:(vm_compute; reflexivity)) as R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. Qed.
Definition g9 := mkRinst 0 0 r9 t9 0.
Definition z9 : nat := len t9 - len why9.

(** ** The execution *)
Definition head9_ : list xev := [XcStart 0 hq hu 0; XcWrite hu; XcStart 1 gq9 gu9 (len hu); XsArrive pre2; XsTake 0 (Refused 408 as_get) 0 0 Halted true; XsAnswer 0 [g9] true; XsWrite t9; XcArrive t9;
  XcRead 0 r9h 0 z9 true MClosed].
Definition closing9 : list xev := [XsShut; XcEnd EFin; XsArrive hrest; XsEnd EFin; XsGone].
Definition head9 : list xev := head9_ ++ closing9.

Local Ltac close_ e := match goal with R : XRun ?c ?d ?t ?b |- _ => let b' := eval vm_compute in (xapply e b) in
  let X := fresh "X" in assert (X : XStep c d b e b');
  [split; [|split; [vm_compute; reflexivity|exact I]]; split; [|split]
  |let R' := fresh "R" in pose proof (XR_step _ _ _ _ _ _ R X) as R'; clear R X; rewrite <- ?app_assoc in R'; cbn [app] in R'] end.

Lemma head9_run : exists b, XRun cl_should origin_late head9 b.
Proof.
  assert (Vh : ReqOctets strict hu hq false) by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip hq z ltac:(vm_compute; reflexivity))).
  assert (V : ReqOctets strict gu9 gq9 false) by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq9 z ltac:(vm_compute; reflexivity))).
  assert (W : HFDuplex.Wrote as_get false [r9] t9 false CClose) by exact (W_final _ _ _ _ _ t9_text eq_refl ltac:(discriminate)).
  assert (R : XRun cl_should origin_late [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R. unfold head9, head9_, closing9. cbn [app].
  step (XcStart 0 hq hu 0). { plain; [|repeat split; eexists; exact Vh]. repeat split; [eexists; exact Vh|discriminate]. }
  step (XcWrite hu). { plain; [split; [now left|]|]; exists []; vm_compute; reflexivity. }
  step (XcStart 1 gq9 gu9 (len hu)). { plain; [|repeat split; eexists; exact V]. repeat split; [eexists; exact V|discriminate]. }
  step (XsArrive pre2). { plain; [|exact I]. split; [reflexivity|discriminate]. }
  step (XsTake 0 (Refused 408 as_get) 0 0 Halted true).
  { plain; [|repeat split; vm_compute; lia]. split; [reflexivity|]. split; [|exact (E_stops _ _ _ _ _ may_refuse_408)].
    apply (R1_refuse false no_limits Should 408 as_get Halted pre2 pre2); [|left; split; [reflexivity|right; reflexivity]].
    exists pre2, [], EOpen. split; [symmetry; apply app_nil_r|]. split; [split; [vm_compute; discriminate|intros _; vm_compute; discriminate]|]. apply SS_refuse. exact refusal_408_pre2. }
  step (XsAnswer 0 [g9] true).
  { plain.
    - split; [reflexivity|]. split; [reflexivity|]. exists (Refused 408 as_get), CClose. split; [reflexivity|]. split; [exists r9, false; split; [reflexivity|]; split; [reflexivity|exact W]|]. split; [discriminate|]. split; [auto|]. split; [auto|]. split; [intros _ _; vm_compute; reflexivity|]. split; [discriminate|discriminate].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Refused 408 as_get). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ W) as (us & C & E). pose proof (cut_len _ _ _ C) as L. destruct us as [|u [|]]; try discriminate L. cbn in E. rewrite app_nil_r in E. subst u. exact C. }
  step (XsWrite t9). { plain; [split; [exists []; reflexivity|auto]|]; exists []; vm_compute; reflexivity. }
  step (XcArrive t9). { plain; [|exact I]. split; [reflexivity|discriminate]. }
  step (XcRead 0 r9h 0 z9 true MClosed).
  { plain.
    - split; [now left|]. exists hq, [gq9], CClose. split; [reflexivity|]. split; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists hq, [gq9]. split; vm_compute; reflexivity. }
  close_ XsShut; [discriminate|apply begins_firstn'; vm_compute; reflexivity|exact (fin_same _ _ _ _)|].
  close_ (XcEnd EFin); [split; [reflexivity|discriminate]|exists []; vm_compute; reflexivity|intros _ _; split; [vm_compute; auto|vm_compute; reflexivity]|].
  close_ (XsArrive hrest); [split; [reflexivity|discriminate]|exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)|].
  close_ (XsEnd EFin); [split; [reflexivity|discriminate]|exists []; vm_compute; reflexivity|intros _ _; split; [vm_compute; auto|vm_compute; reflexivity]|].
  close_ XsGone; [reflexivity|exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)|].
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma head9_xrun : XRun cl_should origin_late head9 (replay head9).
Proof. destruct head9_run as (b & R). rewrite <- (xrun_state _ _ _ _ R). exact R. Qed.

(** ** In the domains *)
Lemma head9_refusal : StepOk RefusalStep origin_late head9.
Proof.
  intros n e N a E. destruct (Nat.eq_dec n 4) as [->|Hn].
  - cbn in N. injection N as <-. vm_compute in E. injection E as <-. vm_compute. exact (proj1 rfc_gaps as_get).
  - do 14 (destruct n as [|n]; [first [lia|cbn in N; injection N as <-; vm_compute in E; apply (f_equal (@List.length _)) in E; cbn in E; discriminate E]|]). destruct n; discriminate N.
Qed.
Theorem head9_close408 : StepOk CloseOn408 origin_late head9.
Proof.
  intros n e N f E. destruct (Nat.eq_dec n 4) as [->|Hn].
  - cbn in N. injection N as <-. vm_compute. split; reflexivity.
  - do 14 (destruct n as [|n]; [first [lia|cbn in N; injection N as <-; vm_compute in E; apply (f_equal (@List.length _)) in E; cbn in E; discriminate E]|]). destruct n; discriminate N.
Qed.
Theorem head9_trace L : Base L cl_should origin_late head9.
Proof.
  assert (T : TraceRfc cl_should origin_late head9) by (split; [exact no_limits_ok|split; [exact head9_xrun|exact head9_refusal]]).
  destruct L; [exact T|split; [exact T|split; exact I]].
Qed.

(** ** The desync *)
Lemma g9_framed : Framed g9.
Proof. exists as_get, CClose. exact t9_text. Qed.
Theorem head9_desync : Desync (deeds1 head9).
Proof.
  left. apply (DM_short _ false 0 (stop g9) Over z9).
  - apply (H_reply head9 g9 true false); [vm_compute; now left|exact g9_framed].
  - apply (H_read head9 0 0 z9 true false); [vm_compute; now left|apply Nat.ltb_lt; vm_compute; reflexivity].
  - apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
Theorem head9_desync1 : D cl_should origin_late head9.
Proof. apply (proj2 (desync1_is _ _ _)). refine (desync_more _ _ _ head9_desync). intros d0 H. left. exact H. Qed.
Theorem head9_not_core : ~ Core (Src1 cl_should origin_late head9).
Proof. intros C. exact (proj1 (one_core _ _ _ _ head9_xrun) C head9_desync1). Qed.

(** ** Every interpretation admits it *)
Theorem head9_zrule z : ZRule z head9.
Proof.
  intros n e j _ (_ & (k & m & a & e' & md & b & N & _)). apply firstn_some in N.
  do 14 (destruct k as [|k]; [discriminate N|]). destruct k; discriminate N.
Qed.
Theorem head9_idled : ServerIdled head9.
Proof.
  intros n e N (j & gs & w & m & -> & L). do 14 (destruct n as [|n]; [cbn in N; try discriminate N; injection N as <- <- <-; vm_compute in L; discriminate L|]). destruct n; discriminate N.
Qed.
Theorem head9_strict : ClientStrict head9.
Proof.
  unfold ClientStrict. vm_compute cview. repeat constructor; intros (i & r & a & z & m & E & S & W); try discriminate E. vm_compute in W. discriminate W.
Qed.
Theorem head9_admitz L z cx : AdmitZ L z cx cl_should origin_late head9.
Proof. split; [apply head9_trace|split; [apply head9_zrule|destruct cx; [exact I|exact head9_strict]]]. Qed.
Theorem head9_admit L sx cx : Admit L sx cx cl_should origin_late head9.
Proof. split; [apply head9_trace|split; [destruct sx; [exact I|exact head9_idled]|destruct cx; [exact I|exact head9_strict]]]. Qed.

(** ** The obligations, on the messages and at the end *)
Theorem head9_fields :
  In (B "User-Agent", ua9) (req_fields hq) /\ In (B "User-Agent", ua9) (req_fields gq9) /\
  In (B "Date", date9) (rsp_fields r9) /\ In (B "Connection", B "close") (rsp_fields r9) /\
  In (B "Content-Type", ctype9) (rsp_fields r9) /\
  rsp_status r9 = 408 /\ rsp_body r9 = why9 /\ len why9 = 194 /\ req_method hq = s_HEAD.
Proof. vm_compute. repeat split; auto 6. Qed.
(** Section 9.6: the server ends its write side once the 408 is out, the
    client sends no more, both ends are closed at the end, the server made
    one response and read no request; the GET was never written. *)
Theorem head9_end :
  nth_error head9 9 = Some XsShut /\ s_out (snd (replay (firstn 9 head9))) = t9 /\ s_left (snd (replay (firstn 9 head9))) = [] /\
  let k := fst (replay head9) in let s := snd (replay head9) in
  s_write s = WGone /\ c_mode k = MClosed /\ c_end k = EFin /\ s_end s = EFin /\
  s_log s = [Refused 408 as_get] /\ s_said s = [[r9]] /\ s_all s = hu /\ c_out k = hu.
Proof. vm_compute. repeat split. Qed.

(** ** All of it *)
Theorem head9_verdict :
  XRun cl_should origin_late head9 (replay head9) /\ StepOk CloseOn408 origin_late head9 /\
  (forall L z cx, AdmitZ L z cx cl_should origin_late head9) /\ (forall L sx cx, Admit L sx cx cl_should origin_late head9) /\
  D cl_should origin_late head9 /\ ~ Core (Src1 cl_should origin_late head9) /\
  In (B "Date", date9) (rsp_fields r9) /\ In (B "Content-Type", ctype9) (rsp_fields r9) /\ rsp_body r9 = why9 /\
  In (B "User-Agent", ua9) (req_fields hq).
Proof.
  destruct head9_fields as (U & _ & Dt & _ & Ct & _ & Bd & _).
  split; [exact head9_xrun|]. split; [exact head9_close408|]. split; [exact head9_admitz|]. split; [exact head9_admit|].
  split; [exact head9_desync1|]. split; [exact head9_not_core|]. auto.
Qed.
(** S₂ and every other cell, with the obligations of HSD-F05 and HSD-F09. *)
Corollary s2_counter9 L z cx : exists c d t, AdmitZ L z cx c d t /\ StepOk CloseOn408 d t /\ D c d t.
Proof. exists cl_should, origin_late, head9. split; [apply head9_admitz|split; [exact head9_close408|exact head9_desync1]]. Qed.
