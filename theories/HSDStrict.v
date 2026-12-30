(** * HSD-III-B P1: S₀ and S₁ with the strict client, under H₁

    The four cells left OPEN by the review of part 2: S₀ ([ZAny]) and S₁
    ([ZFirst]) with the strict client, at MUST and SHOULD, in the H₁
    domain.  [HSDSent.head8w] closed them on H₀ with a HEAD, which H₁
    excludes.  A strict client ([HSDInterp.ClientStrict]) refuses a 408
    only with exactly one request outstanding; with two pipelined GETs it
    takes the idle 408 as the answer to the first.

    - [pipe_]: [TRNeed.stray_] with a second GET registered and written in
      full before the server idles; nothing has arrived when the server
      decides ([pipe_zrule]: admitted by [ZAny] and [ZFirst]).
    - [pipe_strict], [pipe_strict_sent]: the client is strict whether it
      counts by [c_wait] or by the requests sent in full (HSD-F10).
    - [pipe_h1]: H₁ holds vacuously (no HEAD); [pipe_desync1]: a frozen
      desync, the same as [stray_]'s ([DA_none]).
    - [h1_strict_counter]: so S₀ and S₁ with the strict client are NO at
      both levels in the H₁ domain.
    - [h1_table]: the whole H₁ table: [ZNone] (S₂) is safe in every cell,
      the other two readings have a desync in every cell.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFSwitchEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QARecv QABound TRSettled TREnds TRBook TRSafe TRSurplusEx TRCommon TRHop TRCheck TRDesync TRHistEx TRHistPart HXWrite HXReply HXOrderEx TRHistRsp TRNeed HSDOne HSDInterp HSDIdle HSDH1 HSDSent HSDVerdict.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Local Abbreviation len := List.length.

Definition pipe_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XcStart 1 qa ga (len ga); XcWrite ga; XsTake 0 (Idled (B "GET")) 0 0 Halted true; XsAnswer 0 [late_g] true; XsWrite late_t; XcArrive late_t; XcRead 0 late_r 0 (len late_t) true MClosed].

Theorem pipe_run : exists b, XRun cl2 origin_idle pipe_ b.
Proof.
  assert (Am : HFDuplex.AnswersFor [] (B "GET")) by (split; [intros m' t v x1 S; destruct (blank_no_start _ [] _ _ (eq_refl : blank [] = true) S)|left; split; discriminate]).
  assert (Wr : HFDuplex.Wrote (B "GET") false [late_r] late_t false CClose) by exact (W_final _ _ _ _ _ late_text eq_refl ltac:(discriminate)).
  assert (Cs : ClientSays RoleUA EOpen (B "GET") late_t (CRead late_r [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r late_t). exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (late_text false) [])). }
  unfold pipe_. assert (R : XRun cl2 origin_idle [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  step_ (XcStart 0 qa ga 0). step_ (XcWrite ga). step_ (XcStart 1 qa ga (len ga)). step_ (XcWrite ga).
  step_ (XsTake 0 (Idled (B "GET")) 0 0 Halted true).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists (ga ++ ga); reflexivity|exact (fin_same _ _ _ _)]]|repeat split; vm_compute; lia].
    split; [reflexivity|]. split; [exact (R1_idle _ _ _ [] _ eq_refl)|]. exact (E_idle origin_idle EOpen [] _ eq_refl I Am). }
  step_ (XsAnswer 0 [late_g] true).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists (ga ++ ga); reflexivity|exact (fin_same _ _ _ _)]]|].
    - split; [reflexivity|]. split; [reflexivity|]. exists (Idled (B "GET")), CClose. split; [reflexivity|]. split; [exists late_r, false; split; [reflexivity|]; split; [reflexivity|exact Wr]|]. split; [discriminate|]. split; [auto|]. split; [auto|]. split; [intros _ _; vm_compute; reflexivity|]. split; [discriminate|discriminate].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Idled (B "GET")). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ Wr) as (us & C & E). pose proof (cut_len _ _ _ C) as L. destruct us as [|u [|]]; try discriminate L. cbn in E. rewrite app_nil_r in E. subst u. exact C. }
  step_ (XsWrite late_t).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists (ga ++ ga); reflexivity|exact (fin_same _ _ _ _)]]|exists []; reflexivity]. split; [exists []; reflexivity|auto]. }
  step_ (XcArrive late_t).
  step_ (XcRead 0 late_r 0 (len late_t) true MClosed).
  { apply (step_std cl2 origin_idle); [vm_compute; lia|]. apply rstep_std.
    match goal with |- RStep ?h ?r ?c ?d (?k, ?s) _ _ => refine (h_read h r c d k s qa [qa] late_r _ [] CClose _ _ _ _ _ _) end; [left; reflexivity|reflexivity|exact Cs|vm_compute; reflexivity|split; [apply Nat.ltb_lt|apply Nat.leb_le]; vm_compute; reflexivity|exists []; vm_compute; reflexivity]. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.

Lemma pipe_xrun : XRun cl2 origin_idle pipe_ (replay pipe_).
Proof. destruct pipe_run as (b & R). rewrite <- (xrun_state _ _ _ _ R). exact R. Qed.
Lemma pipe_no_refusal : forall i st f, nth_error (s_log (snd (replay pipe_))) i <> Some (Refused st f).
Proof. intros i st f. vm_compute. destruct i as [|[|i]]; discriminate. Qed.
Theorem pipe_trace L : Base L cl2 origin_idle pipe_.
Proof.
  assert (T : TraceRfc cl2 origin_idle pipe_) by (split; [exact no_limits_ok|split; [exact pipe_xrun|exact (xrun_refusal _ _ _ _ pipe_xrun pipe_no_refusal)]]).
  destruct L; [exact T|split; [exact T|split; exact I]].
Qed.

Theorem pipe_desync : Desync (deeds1 pipe_).
Proof.
  right. right. left. refine (DA_none _ false 0 (len late_t) Over 0 0 _ _ _ _); [|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]| |].
  - apply (H_reply pipe_ late_g true false); [vm_compute; now left|exists (B "GET"), CClose; exact late_text].
  - apply (H_unasked pipe_ late_g true false); vm_compute; tauto.
  - apply (H_used pipe_ 0 0 (len late_t) true false 0); [vm_compute; now left|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]].
Qed.
Theorem pipe_desync1 : D cl2 origin_idle pipe_.
Proof. apply (proj2 (desync1_is _ _ _)). refine (desync_more _ _ _ pipe_desync). intros d0 H. left. exact H. Qed.

Theorem pipe_strict : ClientStrict pipe_.
Proof. unfold ClientStrict. vm_compute cview. repeat constructor; intros (i & r & a & z & m & E & S & W); try discriminate E. vm_compute in W. discriminate W. Qed.
Theorem pipe_strict_sent : ClientStrictSent pipe_.
Proof. unfold ClientStrictSent. vm_compute cview. repeat constructor; intros (i & r & a & z & m & E & S & W); try discriminate E. vm_compute in W. discriminate W. Qed.

Lemma pipe_answers n j gs w : nth_error pipe_ n = Some (XsAnswer j gs w) -> n = 5 /\ j = 0.
Proof. intros N. do 9 (destruct n as [|n]; [cbn in N; try discriminate N; injection N as <- _ _; split; reflexivity|]). destruct n; discriminate N. Qed.
Theorem pipe_zrule z : z <> ZNone -> ZRule z pipe_.
Proof. intros Nz n e j N ((gs & w & ->) & _). destruct (pipe_answers _ _ _ _ N) as (_ & ->). destruct z; [exact I|reflexivity|destruct (Nz eq_refl)]. Qed.
Theorem pipe_h1 : H1 pipe_.
Proof. split; intros g q I N M; vm_compute in I; destruct I as [<-|[]]; vm_compute in N; injection N as <-; vm_compute in M; discriminate M. Qed.

Theorem pipe_admit L z : z <> ZNone -> AdmitH1 L z Strict cl2 origin_idle pipe_.
Proof. intros Nz. split; [split; [apply pipe_trace|split; [exact (pipe_zrule _ Nz)|exact pipe_strict]]|exact pipe_h1]. Qed.
Corollary h1_strict_counter L z : z <> ZNone -> exists c d t, AdmitH1 L z Strict c d t /\ ClientStrictSent t /\ D c d t.
Proof. intros Nz. exists cl2, origin_idle, pipe_. split; [exact (pipe_admit _ _ Nz)|split; [exact pipe_strict_sent|exact pipe_desync1]]. Qed.

Theorem h1_table L z cx : (z = ZNone -> forall c d t, AdmitH1 L z cx c d t -> ~ D c d t) /\ (z <> ZNone -> exists c d t, AdmitH1 L z cx c d t /\ D c d t).
Proof.
  split; [intros ->; exact (s2_h1_safe L cx)|intros Nz]. destruct cx; [exact (h1_lax_counter L z Nz)|].
  destruct (h1_strict_counter L z Nz) as (c & d & t & A & _ & Dd). exists c, d, t. exact (conj A Dd).
Qed.
