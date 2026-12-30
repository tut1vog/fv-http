(** * HSD-F05: the idle 408, with the fields the RFC asks for

    The review of HSD-II found that the messages of [TRNeed.stray_] leave
    out four things that RFC 9110 asks for outside HF's model:

    - a [Date] in the 4xx of a server that has a clock (section 6.6.1,
      MUST);
    - a [Content-Type] where the media type is known (section 8.3,
      SHOULD);
    - a [User-Agent] in the request, unless configured not to
      (section 10.1.5, SHOULD);
    - an explanation of the error in a 4xx, and whether it is temporary
      (section 15.5, SHOULD).

    [idle2_] is the same race with all four: the request [qu] carries a
    [User-Agent], and the 408 [late2_r] a [Date], a [Content-Type] of
    [text/plain] and a body that says what went wrong and that it is
    temporary.  The timing and the mechanism of the desync are those of
    [TRNeed.stray_]: the server has read nothing, says 408 on its own and
    closes; the client reads it as the response to its one outstanding
    request.

    - [idle2_run], [idle2_jrun]: an execution of HF, one connection;
    - [idle2_both], [idle2_rfc]: its run is in [HSBoth.DomBoth] and
      [HSHccFix.ExecRfc] ([HSDIdle.rfc_path]);
    - [idle2_desync1], [idle2_not_core]: the frozen desync, and the core
      broken;
    - [idle2_unread]: up to the client's reading ([firstn 6]) there is no
      desync, as in [TRNeed.unread_fine];
    - [idle2_fields]: the four obligations, read off the messages;
    - [idle2_verdict]: all of it.

    What the model can not say: that the [Date] is the time of the
    response, and that the server has a clock.  The value is one of the
    form RFC 9110 section 5.6.7 asks for.  Nor is it a theorem that the
    words of the body explain the error: [idle2_fields] says which bytes
    they are, and the reader judges. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFSwitchEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QARecv QABound TRSettled TREnds TRBook TRSafe TRSurplusEx TRCommon TRHop TRCheck TRDesync TRHistEx TRNeed HSDOne HSDIdle.
From FvHttp Require HSBoth HSHccFix.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The messages *)
Definition ua_v : bytes := B "hsd-witness/1".
Definition qu : request := mkRequest (B "GET") (B "/a") (1, 1) [(B "Host", B "a"); (B "User-Agent", ua_v)] [] [].
Definition gu2 : bytes := ser qu.
Lemma fine_u : Fine qu. Proof. apply fine; vm_compute; reflexivity. Qed.

Definition date_v : bytes := B "Wed, 30 Dec 2026 05:00:00 GMT".
Definition ctype_v : bytes := B "text/plain; charset=utf-8".
Definition why_v : bytes := B "Request Timeout: the server received no request on this connection within the time it was prepared to wait. This condition is temporary; the request may be repeated on a new connection.".
Definition late2_t : bytes := lines [B "HTTP/1.1 408 Request Timeout"; B "Date: Wed, 30 Dec 2026 05:00:00 GMT"; B "Connection: close"; B "Content-Type: text/plain; charset=utf-8"; B "Content-Length: 185"; []] ++ why_v.
Definition late2_r : response := mkResponse (1, 1) 408 (B "Request Timeout")
  [(B "Date", date_v); (B "Connection", B "close"); (B "Content-Type", ctype_v); (B "Content-Length", B "185")] why_v [].
Lemma why_len : len why_v = 185. Proof. vm_compute. reflexivity. Qed.
Lemma late2_text : RspOctets rstrict (B "GET") late2_t late2_r CClose.
Proof. pose proof (resp_exec_sound rstrict false 200 (B "GET") late2_t late2_r [] CClose ltac:(vm_compute; reflexivity)) as R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. Qed.
Definition late2_g := mkRinst 0 0 late2_r late2_t 0.

(** ** The execution: [TRNeed.stray_], with these messages *)
Definition idle2_ : list xev := [XcStart 0 qu gu2 0; XcWrite gu2; XsTake 0 (Idled (B "GET")) 0 0 Halted true; XsAnswer 0 [late2_g] true; XsWrite late2_t; XcArrive late2_t; XcRead 0 late2_r 0 (len late2_t) true MClosed].

Local Ltac step_ e := match goal with R : XRun ?c ?d ?t ?b |- _ => let b' := eval vm_compute in (xapply e b) in let X := fresh "X" in assert (X : XStep c d b e b');
  [match b with (?k, ?s) => match e with
    | XcStart _ ?q _ _ => refine (x_start c d k s q _ _ _ _ _ _ _); first [exact fine_u | yes]
    | XcWrite ?v => refine (x_write c d k s v _ _ _ _); yes
    | XcArrive ?y => refine (x_arrive c d k s y _ _ _); yes
    | _ => idtac
    end end|]; [..|let R' := fresh "R" in pose proof (XR_step _ _ _ _ _ _ R X) as R'; clear R X; cbn [app] in R'] end.

Theorem idle2_run : exists b, XRun cl2 origin_idle idle2_ b.
Proof.
  assert (Am : HFDuplex.AnswersFor [] (B "GET")) by (split; [intros m' t v x1 S; destruct (blank_no_start _ [] _ _ (eq_refl : blank [] = true) S)|left; split; discriminate]).
  assert (Wr : HFDuplex.Wrote (B "GET") false [late2_r] late2_t false CClose) by exact (W_final _ _ _ _ _ late2_text eq_refl ltac:(discriminate)).
  assert (Cs : ClientSays RoleUA EOpen (B "GET") late2_t (CRead late2_r [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r late2_t). exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (late2_text false) [])). }
  unfold idle2_. assert (R : XRun cl2 origin_idle [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  step_ (XcStart 0 qu gu2 0). step_ (XcWrite gu2). step_ (XsTake 0 (Idled (B "GET")) 0 0 Halted true).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists gu2; reflexivity|exact (fin_same _ _ _ _)]]|repeat split; vm_compute; lia].
    split; [reflexivity|]. split; [exact (R1_idle _ _ _ [] _ eq_refl)|]. exact (E_idle origin_idle EOpen [] _ eq_refl I Am). }
  step_ (XsAnswer 0 [late2_g] true).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists gu2; reflexivity|exact (fin_same _ _ _ _)]]|].
    - split; [reflexivity|]. split; [reflexivity|]. exists (Idled (B "GET")), CClose. split; [reflexivity|]. split; [exists late2_r, false; split; [reflexivity|]; split; [reflexivity|exact Wr]|]. split; [discriminate|]. split; [auto|]. split; [auto|]. split; [intros _ _; vm_compute; reflexivity|]. split; [discriminate|discriminate].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Idled (B "GET")). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ Wr) as (us & C & E). pose proof (cut_len _ _ _ C) as L. destruct us as [|u [|]]; try discriminate L. cbn in E. rewrite app_nil_r in E. subst u. exact C. }
  step_ (XsWrite late2_t).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists gu2; reflexivity|exact (fin_same _ _ _ _)]]|exists []; reflexivity]. split; [exists []; reflexivity|auto]. }
  step_ (XcArrive late2_t).
  step_ (XcRead 0 late2_r 0 (len late2_t) true MClosed).
  { apply (step_std cl2 origin_idle); [vm_compute; lia|]. apply rstep_std.
    match goal with |- RStep ?h ?r ?c ?d (?k, ?s) _ _ => refine (h_read h r c d k s qu [] late2_r _ [] CClose _ _ _ _ _ _) end; [left; reflexivity|reflexivity|exact Cs|vm_compute; reflexivity|split; [apply Nat.ltb_lt|apply Nat.leb_le]; vm_compute; reflexivity|exists []; vm_compute; reflexivity]. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma idle2_xrun : XRun cl2 origin_idle idle2_ (replay idle2_).
Proof. destruct idle2_run as (b & R). rewrite <- (xrun_state _ _ _ _ R). exact R. Qed.
Lemma idle2_jrun : JRun cl2 origin_idle jfresh (replay idle2_).
Proof. exact (xrun_jrun _ _ _ _ idle2_xrun). Qed.

(** ** In the domains *)
Lemma idle2_no_refusal : forall i st f, nth_error (s_log (snd (replay idle2_))) i <> Some (Refused st f).
Proof. intros i st f. vm_compute. destruct i as [|[|i]]; discriminate. Qed.
Theorem idle2_both : exists ss, HSBoth.DomBoth cl2 origin_idle (replay idle2_) ss.
Proof.
  destruct (rfc_path _ _ _ idle2_jrun idle2_no_refusal) as (ss & G). exists ss.
  split; [split; [exact no_limits_ok|exact G]|]. split; exact I.
Qed.
Corollary idle2_rfc : exists ss, HSHccFix.ExecRfc cl2 origin_idle (replay idle2_) ss.
Proof. destruct idle2_both as (ss & D). exists ss. exact (HSBoth.dom_both_rfc _ _ _ _ D). Qed.

(** ** The desync *)
Theorem idle2_desync : Desync (deeds1 idle2_).
Proof.
  right. right. left. refine (DA_none _ false 0 (len late2_t) Over 0 0 _ _ _ _); [|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]| |].
  - apply (H_reply idle2_ late2_g true false); [vm_compute; now left|exists (B "GET"), CClose; exact late2_text].
  - apply (H_unasked idle2_ late2_g true false); vm_compute; tauto.
  - apply (H_used idle2_ 0 0 (len late2_t) true false 0); [vm_compute; now left|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]].
Qed.
Theorem idle2_desync1 : Desync1 cl2 origin_idle idle2_.
Proof. apply (proj2 (desync1_is _ _ _)). refine (desync_more _ _ _ idle2_desync). intros d0 H. left. exact H. Qed.
Theorem idle2_not_core : ~ Core (Src1 cl2 origin_idle idle2_).
Proof. intros C. exact (proj1 (one_core _ _ _ _ idle2_xrun) C idle2_desync1). Qed.

(** Before the client reads, nothing is astray: the desync is in the use. *)
Theorem idle2_unread : ~ Desync (deeds1 (firstn 6 idle2_)).
Proof.
  assert (R : exists b, XRun cl2 origin_idle (firstn 6 idle2_) b).
  { destruct idle2_run as (b & R). change idle2_ with (firstn 6 idle2_ ++ [last idle2_ XcQuiet]) in R.
    remember (firstn 6 idle2_ ++ [last idle2_ XcQuiet]) as u eqn:Eu. destruct R as [|t0 b0 e0 b' R0 S]; [discriminate Eu|].
    apply app_inj_tail in Eu as [-> _]. now exists b0. }
  destruct R as (b & R). apply (fine_none_ _ _ _ _ R). vm_compute. reflexivity.
Qed.

(** ** The four obligations, on the messages *)
Theorem idle2_fields :
  In (B "User-Agent", ua_v) (req_fields qu) /\
  In (B "Date", date_v) (rsp_fields late2_r) /\
  In (B "Content-Type", ctype_v) (rsp_fields late2_r) /\
  rsp_status late2_r = 408 /\ rsp_body late2_r = why_v /\ len why_v = 185.
Proof. vm_compute. repeat split; auto 6. Qed.

(** ** All of it *)
Theorem idle2_verdict : exists ss,
  XRun cl2 origin_idle idle2_ (replay idle2_) /\
  HSBoth.DomBoth cl2 origin_idle (replay idle2_) ss /\
  HSHccFix.ExecRfc cl2 origin_idle (replay idle2_) ss /\
  Desync1 cl2 origin_idle idle2_ /\ ~ Core (Src1 cl2 origin_idle idle2_) /\
  ~ Desync (deeds1 (firstn 6 idle2_)) /\
  In (B "User-Agent", ua_v) (req_fields qu) /\
  In (B "Date", date_v) (rsp_fields late2_r) /\
  In (B "Content-Type", ctype_v) (rsp_fields late2_r) /\
  rsp_status late2_r = 408 /\ rsp_body late2_r = why_v.
Proof.
  destruct idle2_both as (ss & D). exists ss.
  destruct idle2_fields as (U & Dt & Ct & St & Bd & _).
  split; [exact idle2_xrun|]. split; [exact D|]. split; [exact (HSBoth.dom_both_rfc _ _ _ _ D)|].
  split; [exact idle2_desync1|]. split; [exact idle2_not_core|]. split; [exact idle2_unread|]. auto 6.
Qed.
