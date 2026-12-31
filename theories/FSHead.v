(** * FS-I-A, FS02 and FS03: what was made and what was sent for a HEAD

    RFC 9110 §9.3.2 forbids the server to *send* content in a response to
    HEAD.  [HSDH1.H1wire] asks more: the text the server *made* ends with
    its header section, whether or not the rest was ever written.

    - [H1sent]: no octet past the header section of a response to a HEAD
      was written.  It reads the server's own text and the count of the
      octets it wrote; nothing of the client's reading, of [Framings], of
      [Core] or of [Desync1] enters;
    - [wire_sent]: [H1wire] gives it, on any trace;
    - [head8s]: [HSDHead.head8] where the server writes the header section
      of its 408 and nothing more, and shuts the connection.
      [head8s_xrun], [head8s_trace]: a run of HF at both levels;
      [head8s_for_good]: no later step writes the rest;
    - [head8s_sent], [head8s_not_sem], [head8s_not_wire]: it keeps
      [H1sent] and neither part of H₁, so [H1sent] is properly weaker
      ([sent_weaker]).  This is HSD-F20, first half;
    - [head8s_desync1], [sent_counter]: the frozen SD 2.0 finds a desync
      there, with S₂ and the strict client.  So HSD-F20's second half
      ("and there should be no desync") does not hold for that
      definition: [TRDesync.H_reply] says of a framed response that it was
      put out to the end of the text *made*.  [head8s_wrote]: what was
      written is exactly what the client read.  So this NO comes from
      which end of the response the definition takes, and not from
      anything on the wire.  The verdicts of HSD-III-B quantify over
      [H1wire] and are not changed;
    - [axes]: S₂ and H₁ are independent on the domain of the RFC: neither
      implies the other, at either level.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXOctetsEx HSIdle HSRefuse HSLimit TRSync TRSurplusEx QARead QABound TREnds TRBook TRSafe TRCommon TRHop TRDesync TRNumber TRStandard HSDOne HSDIdle HSDInterp TRNeed HSDHead HSDSent HSDH1.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The duty on what was sent *)
(** [ri_text g] is a header section [h] and a rest [x]; either there is no
    rest or the octets written stop within [h] or at its end. *)
Definition SentHead (t : list xev) (g : rinst) : Prop :=
  exists h x, ri_text g = h ++ x /\ RHead rstrict (ri_text g) (rsp_version (ri_rsp g)) (rsp_status (ri_rsp g)) (rsp_reason (ri_rsp g)) (rsp_fields (ri_rsp g)) x /\
    (x = [] \/ len (outs ToClient t) <= ri_at g + len h).
Definition H1sent (t : list xev) : Prop :=
  forall g q, In g (gens t) -> nth_error (c_sent (fst (replay t))) (ri_group g) = Some q -> req_method q = s_HEAD -> SentHead t g.
Theorem wire_sent t : H1wire t -> H1sent t.
Proof. intros W g q I N M. exists (ri_text g), []. split; [symmetry; apply app_nil_r|]. split; [exact (W g q I N M)|now left]. Qed.

(** ** The header section alone *)
Definition h8 : bytes := firstn z8 t408c.
Definition head8s : list xev := firstn 6 head8 ++ [XsWrite h8; XsShut; XcArrive h8; XcRead 0 r408h 0 z8 true MSend].
Local Ltac plain := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|apply fin_same]]|]; cbn [server_ev KOccurs SOccurs xfacts fst snd].
Lemma head8s_run : exists b, XRun cl_should origin_late head8s b.
Proof.
  pose proof head8_xrun as X0. rewrite <- (firstn_skipn 6 head8) in X0. destruct (xrun_split _ _ _ _ _ X0) as (b0 & R & _). clear X0.
  pose proof (xrun_state _ _ _ _ R) as E. vm_compute in E. subst b0. unfold head8s.
  step (XsWrite h8). { plain; [split; [|now left]|]; exists smug_t; vm_compute; reflexivity. }
  step XsShut. { plain; [vm_compute; discriminate|exact I]. }
  step (XcArrive h8). { plain; [|exact I]. split; [reflexivity|discriminate]. }
  step (XcRead 0 r408h 0 z8 true MSend).
  { plain.
    - split; [now left|]. exists head_q, [gq], CKeep. split; [reflexivity|]. split; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists head_q, [gq]. split; vm_compute; reflexivity. }
  match goal with R : XRun _ _ ?t ?b |- XRun _ _ ?t' _ => idtac | R : XRun _ _ _ ?b |- _ => exists b; rewrite <- ?app_assoc in R; exact R end.
Qed.
Lemma head8s_xrun : XRun cl_should origin_late head8s (replay head8s).
Proof. destruct head8s_run as (b & R). rewrite <- (xrun_state _ _ _ _ R). exact R. Qed.
Lemma head8s_refusal : StepOk RefusalStep origin_late head8s.
Proof.
  intros n e N a E. destruct (Nat.eq_dec n 4) as [->|Hn].
  - cbn in N. injection N as <-. vm_compute in E. injection E as <-. vm_compute. exact (proj1 rfc_gaps as_get).
  - do 10 (destruct n as [|n]; [first [lia|cbn in N; injection N as <-; vm_compute in E; apply (f_equal (@List.length _)) in E; cbn in E; discriminate E]|]). destruct n; discriminate N.
Qed.
Theorem head8s_trace L : Base L cl_should origin_late head8s.
Proof.
  assert (T : TraceRfc cl_should origin_late head8s) by (split; [exact no_limits_ok|split; [exact head8s_xrun|exact head8s_refusal]]).
  destruct L; [exact T|split; [exact T|split; exact I]].
Qed.
Theorem head8s_admitz L z cx : AdmitZ L z cx cl_should origin_late head8s.
Proof.
  split; [apply head8s_trace|split].
  - intros n e j _ (_ & (k & m & a & e' & md & b & N & _)). apply firstn_some in N. do 10 (destruct k as [|k]; [discriminate N|]). destruct k; discriminate N.
  - destruct cx; [exact I|]. unfold ClientStrict. vm_compute cview. repeat constructor; intros (i & r & a & z' & m & E & S & W); try discriminate E. vm_compute in W. discriminate W.
Qed.

(** ** It keeps the duty on what was sent, and not H₁ *)
Lemma head8s_wrote : outs ToClient head8s = h8 /\ ins ToClient head8s = h8 /\ len h8 = z8 /\ t408c = h8 ++ smug_t.
Proof. vm_compute. repeat split. Qed.
Theorem head8s_sent : H1sent head8s.
Proof.
  intros g q I _ _. vm_compute in I. destruct I as [<-|[]]. exists h8, smug_t. split; [vm_compute; reflexivity|].
  split; [apply (rhead_exec_sound rstrict 200); vm_compute; reflexivity|]. right. apply Nat.leb_le. vm_compute. reflexivity.
Qed.
Theorem head8s_not_sem : ~ H1sem head8s.
Proof. apply (not_sem_by _ g8 head_q); [vm_compute; now left|vm_compute; reflexivity|reflexivity|vm_compute; discriminate]. Qed.
Theorem head8s_not_wire : ~ H1wire head8s.
Proof.
  intros H. pose proof (H g8 head_q ltac:(vm_compute; now left) ltac:(vm_compute; reflexivity) eq_refl) as Hh.
  destruct (rhead_exec_complete rstrict _ _ _ _ _ _ Hh (S (len t408c))) as (f & E & _); [vm_compute; lia|]. vm_compute in E. discriminate E.
Qed.
(** The rest is never written, whatever comes after. *)
Theorem head8s_for_good t' b : XRun cl_should origin_late (head8s ++ t') b -> outs ToClient (head8s ++ t') = h8.
Proof.
  intros R. destruct (xrun_split _ _ _ _ _ R) as (b0 & R0 & J). rewrite <- (outs_state ToClient _ _ _ _ R).
  assert (St : Stopped ToClient b0) by (rewrite (xrun_state _ _ _ _ R0); left; vm_compute; reflexivity).
  destruct (stopped_run ToClient _ _ _ _ J St) as (_ & E). rewrite E, (outs_state ToClient _ _ _ _ R0). exact (proj1 head8s_wrote).
Qed.
Theorem sent_weaker : (forall t, H1wire t -> H1sent t) /\
  exists c d t, (forall L z cx, AdmitZ L z cx c d t) /\ H1sent t /\ ~ H1sem t /\ ~ H1wire t.
Proof. split; [exact wire_sent|]. exists cl_should, origin_late, head8s. split; [exact head8s_admitz|split; [exact head8s_sent|split; [exact head8s_not_sem|exact head8s_not_wire]]]. Qed.

(** ** The frozen desync takes the end of the text made *)
Theorem head8s_desync : Desync (deeds1 head8s).
Proof.
  left. apply (DM_short _ false 0 (stop g8) Over z8).
  - apply (H_reply head8s g8 true false); [vm_compute; now left|exact g8_framed].
  - apply (H_read head8s 0 0 z8 true false); [vm_compute; now left|apply Nat.ltb_lt; vm_compute; reflexivity].
  - apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
Theorem head8s_desync1 : D cl_should origin_late head8s.
Proof. apply (proj2 (desync1_is _ _ _)). refine (desync_more _ _ _ head8s_desync). intros d0 H. left. exact H. Qed.
(** With [H1sent] in the place of H₁, every reading of the idle 408 and of
    the client has the run, S₂ included. *)
Theorem sent_counter : exists c d t, (forall L z cx, AdmitZ L z cx c d t) /\ H1sent t /\ D c d t /\ outs ToClient t = ins ToClient t.
Proof. exists cl_should, origin_late, head8s. split; [exact head8s_admitz|split; [exact head8s_sent|split; [exact head8s_desync1|]]]. destruct head8s_wrote as (-> & -> & _). reflexivity. Qed.

(** ** FS07: the idle 408 and the HEAD are two questions *)
Theorem axes L : (exists c d t, Base L c d t /\ ZRule ZNone t /\ ~ H1 t) /\ (exists c d t, Base L c d t /\ H1 t /\ ~ ZRule ZNone t).
Proof.
  split.
  - exists cl_should, origin_late, head8. split; [apply head8_trace|split; [apply head8_zrule|intros (S & _); exact (head8_not_h1 S)]].
  - exists cl2, origin_idle, stray_. split; [apply stray_trace|split; [exact stray_h1|]]. intros Z.
    assert (A : AdmitZ L ZNone Lax cl2 origin_idle stray_) by (split; [apply stray_trace|split; [exact Z|exact I]]). exact (proj1 (proj1 (stray_zadmit _ _ _) A) eq_refl).
Qed.
