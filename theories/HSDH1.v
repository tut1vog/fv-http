(** * HSD-III-B part 2, B12–B14: the HEAD duty on the joint run (H₁)

    The user's ruling (2026-12-30): RFC 9110 section 9.3.2, "the server
    MUST NOT send content in the response" to a HEAD, is read on the
    joint run (H₁), as the main reading of the full RFC domain; the
    reading on what the server knows (H₀, [HFDuplex.AnswersFor]) is kept
    as a parallel domain.  [AnswersFor] is not changed.

    - [H1]: for every response the server made for an entry whose request,
      as the client sent it, is a HEAD, the response has no content.  It
      is stated on the messages alone: it says nothing of how the two ends
      frame, nor of where they find the ends of the responses.  In HF a
      response carries no [Transfer-Encoding] ([RSer.rser_ok]), so its
      content is its body.
    - [head8_not_h1], [head8c_not_h1], [head8w_not_h1]: the HEAD witnesses
      of HSD-III-B break it, so they are not in the H₁ domain.
    - [stray_h1], [h1_lax_counter]: the idle 408 of [TRNeed.stray_]
      answers a GET, so it keeps H₁: the cells S₀ and S₁ with the lax
      client stay NO in the H₁ domain of the model.
    - [head8z]: the server refuses the HEAD as in [head8], frames it for a
      GET, but with no content.  [head8z_h1]: it keeps H₁;
      [head8z_not_framings]: [HFMulti.Framings] fails on it, the 408 being
      framed for a method that is not the client's HEAD; [head8z_fine]: it
      is no desync, and the common core holds.  So H₁ does not give
      [Framings], and [Framings] is not what the absence of a desync
      needs (HSD-F11).
    - [h1_domain]: the H₁ domain is not empty at either level and is part
      of [Base].
    - [framings_h1]: [Framings] gives H₁.
    - [head8k], [h1_content_counter]: H₁ read on the content does not
      exclude the HEAD desync: a 408 framed for a GET with an empty
      chunked body keeps it and is a desync admitted by every reading.
      [H1b] reads the duty on the message body (RFC 9112 section 6), and
      [head8k_not_h1b]: [head8k] breaks that.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXOctetsEx HSIdle HSRefuse HSLimit TRSync TRSurplusEx QARead QABound TREnds TRBook TRSafe TRCommon TRHop TRDesync TRNumber TRStandard HSDOne HSDIdle HSDInterp TRNeed HSDHead HSDSent.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.


(** ** The duty *)
Definition H1 (t : list xev) : Prop :=
  forall g q, In g (gens t) -> nth_error (c_sent (fst (replay t))) (ri_group g) = Some q -> req_method q = s_HEAD -> rsp_body (ri_rsp g) = [].
Definition AdmitH1 (L : lvl) (z : zchoice) (cx : choice) c d t : Prop := AdmitZ L z cx c d t /\ H1 t.
Lemma h1_base L z cx c d t : AdmitH1 L z cx c d t -> Base L c d t.
Proof. intros ((B & _) & _). exact B. Qed.

(** ** The witnesses of HSD-III-B are outside *)
Lemma not_h1_by t g q : In g (gens t) -> nth_error (c_sent (fst (replay t))) (ri_group g) = Some q -> req_method q = s_HEAD -> rsp_body (ri_rsp g) <> [] -> ~ H1 t.
Proof. intros I N M B H. exact (B (H g q I N M)). Qed.
Theorem head8_not_h1 : ~ H1 head8.
Proof. apply (not_h1_by _ g8 head_q); [vm_compute; now left|vm_compute; reflexivity|reflexivity|vm_compute; discriminate]. Qed.
Theorem head8c_not_h1 : ~ H1 head8c.
Proof. apply (not_h1_by _ gc head_q); [vm_compute; now left|vm_compute; reflexivity|reflexivity|vm_compute; discriminate]. Qed.
Theorem head8w_not_h1 : ~ H1 head8w.
Proof. apply (not_h1_by _ g8 head_q); [vm_compute; now left|vm_compute; reflexivity|reflexivity|vm_compute; discriminate]. Qed.

(** ** The idle 408 keeps it *)
Theorem stray_h1 : H1 stray_.
Proof. intros g q I N M. vm_compute in I. destruct I as [<-|[]]. vm_compute in N. injection N as <-. vm_compute in M. discriminate M. Qed.
Theorem h1_lax_counter L z : z <> ZNone -> exists c d t, AdmitH1 L z Lax c d t /\ D c d t.
Proof.
  intros Nz. exists cl2, origin_idle, stray_. split; [split; [apply (proj2 (stray_zadmit _ _ _)); auto|exact stray_h1]|exact stray_desync1].
Qed.

(** ** A refusal that keeps H₁ without [Framings] *)
Definition r408z : response := mkResponse (1, 1) 408 [] [(s_Content_Length, dec 0)] [] [].
Definition t408z : bytes := rser r408z.
Lemma r408z_wrote : Wrote as_get false [r408z] t408z false CKeep.
Proof.
  assert (Ok : rser_ok as_get r408z = true /\ tunnel as_get 408 = false) by (vm_compute; split; reflexivity). destruct Ok as [Ok Tn].
  pose proof (octets_of as_get r408z Ok) as U. cbn [rsp_status r408z] in U. rewrite Tn in U.
  assert (Pz : persistent 1 (rsp_fields r408z) = true) by (vm_compute; reflexivity). rewrite Pz in U.
  apply (W_final as_get false r408z t408z CKeep U ltac:(vm_compute; reflexivity) ltac:(discriminate)).
Qed.
Definition gz := mkRinst 0 0 r408z t408z 0.
Definition head8z : list xev := [XcStart 0 head_q head_u 0; XcWrite head_u; XcStart 1 gq gu (len head_u); XsArrive pre2; XsTake 0 (Refused 408 as_get) 0 0 Passing false; XsAnswer 0 [gz] false; XsWrite t408z; XcArrive t408z;
  XcRead 0 r408z 0 (len t408z) true MSend].
Local Ltac plain := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|apply fin_same]]|]; cbn [server_ev KOccurs SOccurs xfacts fst snd].
Lemma head8z_run : exists b, XRun cl_should origin_late head8z b.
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
  step (XsAnswer 0 [gz] false).
  { pose proof r408z_wrote as W. plain.
    - split; [reflexivity|]. split; [reflexivity|]. exists (Refused 408 as_get), CKeep. split; [reflexivity|]. split; [exists r408z, false; split; [reflexivity|]; split; [reflexivity|exact W]|]. repeat split; try discriminate; intros; discriminate.
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Refused 408 as_get). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ W) as (us & C & E). inversion C as [|r0 u0 B|r0 u0 k0 ws0 us0 U0 C0]; subst; [cbn in E; rewrite app_nil_r in E; subst u0; exact (Cut_close _ _ _ B)|]. inversion C0; subst. cbn in E. rewrite app_nil_r in E. subst u0. exact C. }
  step (XsWrite t408z). { plain; [split; [|now left]|]; exists []; vm_compute; reflexivity. }
  step (XcArrive t408z). { plain; [|exact I]. split; [reflexivity|discriminate]. }
  step (XcRead 0 r408z 0 (len t408z) true MSend).
  { plain.
    - split; [now left|]. exists head_q, [gq], CKeep. split; [reflexivity|]. split; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists head_q, [gq]. split; vm_compute; reflexivity. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.

Lemma head8z_xrun : XRun cl_should origin_late head8z (replay head8z).
Proof. destruct head8z_run as (b & R). rewrite <- (xrun_state _ _ _ _ R). exact R. Qed.
Lemma head8z_refusal : StepOk RefusalStep origin_late head8z.
Proof.
  intros n e N a E. destruct (Nat.eq_dec n 4) as [->|Hn].
  - cbn in N. injection N as <-. vm_compute in E. injection E as <-. vm_compute. exact (proj1 rfc_gaps as_get).
  - do 9 (destruct n as [|n]; [first [lia|cbn in N; injection N as <-; vm_compute in E; apply (f_equal (@List.length _)) in E; cbn in E; discriminate E]|]). destruct n; discriminate N.
Qed.
Theorem head8z_trace L : Base L cl_should origin_late head8z.
Proof.
  assert (T : TraceRfc cl_should origin_late head8z) by (split; [exact no_limits_ok|split; [exact head8z_xrun|exact head8z_refusal]]).
  destruct L; [exact T|split; [exact T|split; exact I]].
Qed.
Theorem head8z_h1 : H1 head8z.
Proof. intros g q I _ _. vm_compute in I. destruct I as [<-|[]]. reflexivity. Qed.
Theorem head8z_not_framings : ~ Framings (fst (replay head8z)) (snd (replay head8z)).
Proof. intros F. specialize (F 0 (Refused 408 as_get) as_get head_q). vm_compute in F. specialize (F eq_refl eq_refl eq_refl). discriminate F. Qed.
Theorem head8z_fine : Core (Wire head8z) /\ ~ Desync (deeds1 head8z).
Proof. exact (fine_none_ _ _ _ _ head8z_xrun ltac:(vm_compute; reflexivity)). Qed.
Theorem head8z_admit L z cx : AdmitH1 L z cx cl_should origin_late head8z.
Proof.
  split; [|exact head8z_h1]. split; [apply head8z_trace|split].
  - intros n e j _ (_ & (k & m & a & e' & md & b & N & _)). apply firstn_some in N. do 9 (destruct k as [|k]; [discriminate N|]). destruct k; discriminate N.
  - destruct cx; [exact I|]. unfold ClientStrict. vm_compute cview. repeat constructor; intros (i & r & a & z' & m & E & S & W); try discriminate E. vm_compute in W. discriminate W.
Qed.
(** HSD-F11: H₁ holds, [Framings] does not, the facts of the connection
    keep the common core and show no desync. *)
Theorem h1_not_framings : exists c d t, (forall L z cx, AdmitH1 L z cx c d t) /\ ~ Framings (fst (replay t)) (snd (replay t)) /\
  Core (Wire t) /\ ~ Desync (deeds1 t).
Proof. exists cl_should, origin_late, head8z. split; [apply head8z_admit|]. split; [exact head8z_not_framings|exact head8z_fine]. Qed.
(** The H₁ domain is not empty at either level, under every reading. *)
Theorem h1_domain : (forall L z cx, exists c d t, AdmitH1 L z cx c d t) /\ (forall L z cx c d t, AdmitH1 L z cx c d t -> AdmitZ L z cx c d t).
Proof. split; [intros L z cx; exists cl_should, origin_late, head8z; apply head8z_admit|intros L z cx c d t (A & _); exact A]. Qed.

(** ** [Framings] gives H₁ *)
Lemma head_octets_empty rp u r k : RspOctets rp s_HEAD u r k -> rsp_body r = [].
Proof.
  intros U. pose proof (proj2 (U false) []) as R. inversion R as [x maj minor st rs fs x1 body tr x' c0 c H M Bd C]; subst. cbn [rsp_body].
  inversion Bd; subst; try reflexivity; exfalso; repeat match goal with X : no_body _ _ = false |- _ => vm_compute in X; discriminate X | X : tunnel _ _ = true |- _ => vm_compute in X; discriminate X end.
Qed.
Lemma head_close_none rp x r : ~ ByClose rp s_HEAD x r.
Proof. intros (minor & st & rs & fs & h & _ & _ & _ & _ & _ & N & _). vm_compute in N. discriminate N. Qed.
(** Where the server framed every entry for a method that says the same
    of the content as the client's (HEAD or not), no response to a HEAD
    has content: [Framings] is stronger than H₁ ([h1_not_framings] is the
    other direction failing). *)
Theorem framings_h1 c d t b : XRun c d t b -> Framings (fst b) (snd b) -> H1 t.
Proof.
  intros R F g q I N M. rewrite <- (xrun_state _ _ _ _ R) in N. destruct b as [k s]. cbn [fst snd] in *.
  destruct (asked_text c d t k s g q R F I N) as [(h & U)|C]; rewrite M in *; [exact (head_octets_empty _ _ _ _ U)|destruct (head_close_none _ _ _ C)].
Qed.

(** ** H₁ read as content: a refusal with an empty chunked body

    In RFC 9110 "content" is what a message carries after its transfer
    coding is taken off; the chunked framing of zero chunks carries none.
    [head8k] is [head8] where the 408 is framed for a GET with
    [Transfer-Encoding: chunked] and no chunk: its content is empty, so
    it keeps [H1] ([head8k_h1]), but its message body is the five octets
    of the last chunk.  The client reads the 408 against its HEAD and
    takes the header section for the whole response (RFC 9112 section 6.3
    item 1), so the last chunk is left over: a frozen desync
    ([head8k_desync1], [DM_short]), admitted by every reading of
    HSD-III-A with H₁ ([head8k_admit]).  So H₁ read on the content does
    not settle S₂ for the better: [h1_content_counter].  What it does not
    reach is RFC 9112 section 6: "Responses to the HEAD request method
    never include a message body" ([H1b] below, on the message body). *)
Definition tk : bytes := lines [B "HTTP/1.1 408 Request Timeout"; B "Transfer-Encoding: chunked"; []] ++ lines [B "0"; []].
Definition rk : response := mkResponse (1, 1) 408 (B "Request Timeout") [(B "Transfer-Encoding", B "chunked")] [] [].
Definition zk : nat := len tk - 5.
Lemma tk_text : RspOctets rstrict as_get tk rk CKeep.
Proof. pose proof (resp_exec_sound rstrict false 200 as_get tk rk [] CKeep ltac:(vm_compute; reflexivity)) as R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. Qed.
Lemma rk_wrote : Wrote as_get false [rk] tk false CKeep.
Proof. exact (W_final _ _ _ _ _ tk_text eq_refl ltac:(discriminate)). Qed.
Definition gk := mkRinst 0 0 rk tk 0.
Definition head8k : list xev := [XcStart 0 head_q head_u 0; XcWrite head_u; XcStart 1 gq gu (len head_u); XsArrive pre2; XsTake 0 (Refused 408 as_get) 0 0 Passing false; XsAnswer 0 [gk] false; XsWrite tk; XcArrive tk;
  XcRead 0 rk 0 zk true MSend].
Lemma head8k_run : exists b, XRun cl_should origin_late head8k b.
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
  step (XsAnswer 0 [gk] false).
  { pose proof rk_wrote as W. plain.
    - split; [reflexivity|]. split; [reflexivity|]. exists (Refused 408 as_get), CKeep. split; [reflexivity|]. split; [exists rk, false; split; [reflexivity|]; split; [reflexivity|exact W]|]. repeat split; try discriminate; intros; discriminate.
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Refused 408 as_get). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ W) as (us & C & E). inversion C as [|r0 u0 B|r0 u0 k0 ws0 us0 U0 C0]; subst; [cbn in E; rewrite app_nil_r in E; subst u0; exact (Cut_close _ _ _ B)|]. inversion C0; subst. cbn in E. rewrite app_nil_r in E. subst u0. exact C. }
  step (XsWrite tk). { plain; [split; [|now left]|]; exists []; vm_compute; reflexivity. }
  step (XcArrive tk). { plain; [|exact I]. split; [reflexivity|discriminate]. }
  step (XcRead 0 rk 0 zk true MSend).
  { plain.
    - split; [now left|]. exists head_q, [gq], CKeep. split; [reflexivity|]. split; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists head_q, [gq]. split; vm_compute; reflexivity. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.

Lemma head8k_xrun : XRun cl_should origin_late head8k (replay head8k).
Proof. destruct head8k_run as (b & R). rewrite <- (xrun_state _ _ _ _ R). exact R. Qed.
Lemma head8k_refusal : StepOk RefusalStep origin_late head8k.
Proof.
  intros n e N a E. destruct (Nat.eq_dec n 4) as [->|Hn].
  - cbn in N. injection N as <-. vm_compute in E. injection E as <-. vm_compute. exact (proj1 rfc_gaps as_get).
  - do 9 (destruct n as [|n]; [first [lia|cbn in N; injection N as <-; vm_compute in E; apply (f_equal (@List.length _)) in E; cbn in E; discriminate E]|]). destruct n; discriminate N.
Qed.
Theorem head8k_trace L : Base L cl_should origin_late head8k.
Proof.
  assert (T : TraceRfc cl_should origin_late head8k) by (split; [exact no_limits_ok|split; [exact head8k_xrun|exact head8k_refusal]]).
  destruct L; [exact T|split; [exact T|split; exact I]].
Qed.
Theorem head8k_h1 : H1 head8k.
Proof. intros g q I _ _. vm_compute in I. destruct I as [<-|[]]. reflexivity. Qed.
Lemma gk_framed : Framed gk.
Proof. exists as_get, CKeep. exact tk_text. Qed.
Theorem head8k_desync : Desync (deeds1 head8k).
Proof.
  left. apply (DM_short _ false 0 (stop gk) Over zk).
  - apply (H_reply head8k gk true false); [vm_compute; now left|exact gk_framed].
  - apply (H_read head8k 0 0 zk true false); [vm_compute; now left|apply Nat.ltb_lt; vm_compute; reflexivity].
  - apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
Theorem head8k_desync1 : D cl_should origin_late head8k.
Proof. apply (proj2 (desync1_is _ _ _)). refine (desync_more _ _ _ head8k_desync). intros d0 H. left. exact H. Qed.
Theorem head8k_admit L z cx : AdmitH1 L z cx cl_should origin_late head8k.
Proof.
  split; [|exact head8k_h1]. split; [apply head8k_trace|split].
  - intros n e j _ (_ & (k & m & a & e' & md & b & N & _)). apply firstn_some in N. do 9 (destruct k as [|k]; [discriminate N|]). destruct k; discriminate N.
  - destruct cx; [exact I|]. unfold ClientStrict. vm_compute cview. repeat constructor; intros (i & r & a & z' & m & E & S & W); try discriminate E. vm_compute in W. discriminate W.
Qed.
(** One run, every reading of HSD-III-A, with H₁ on the content: NO. *)
Theorem h1_content_counter : exists c d t, D c d t /\ (forall L z cx, AdmitH1 L z cx c d t).
Proof. exists cl_should, origin_late, head8k. split; [exact head8k_desync1|exact head8k_admit]. Qed.

(** ** H₁ on the message body *)
(** The text of each response the server made for a HEAD is its header
    section and nothing after it. *)
Definition H1b (t : list xev) : Prop :=
  forall g q, In g (gens t) -> nth_error (c_sent (fst (replay t))) (ri_group g) = Some q -> req_method q = s_HEAD ->
  RHead rstrict (ri_text g) (rsp_version (ri_rsp g)) (rsp_status (ri_rsp g)) (rsp_reason (ri_rsp g)) (rsp_fields (ri_rsp g)) [].
Theorem head8k_not_h1b : ~ H1b head8k.
Proof.
  intros H. pose proof (H gk head_q ltac:(vm_compute; now left) ltac:(vm_compute; reflexivity) eq_refl) as Hh.
  destruct (rhead_exec_complete rstrict _ _ _ _ _ _ Hh (S (len tk))) as (f & E & _); [vm_compute; lia|]. vm_compute in E. discriminate E.
Qed.
