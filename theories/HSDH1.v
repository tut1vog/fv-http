(** * HSD-III-B part 2, B12–B14 and HSD-F13–F16: the HEAD duties on the joint run

    The user's rulings (2026-12-30).  RFC 9110 section 9.3.2 is read on
    the joint run, as the main reading of the full RFC domain; the reading
    on what the server knows (H₀, [HFDuplex.AnswersFor]) is kept as a
    parallel domain and [AnswersFor] is not changed.  H₁ is two duties
    (HSD-F13):

    - [H1sem] (RFC 9110 section 9.3.2): every response the server made
      for an entry whose request, as the client sent it, is a HEAD, has no
      content ([rsp_body], the content after the transfer coding is taken
      off: this does not tell no content from content of length zero);
    - [H1wire] (RFC 9112 section 6.3 item 1): the text the server wrote for
      each such response ends where its own header section ends
      ([WireHead]).  Both positions come from the server's own response
      instance; nothing of what the client read, of [Ends_], [Framings],
      [Core] or [Desync1] enters, and the responses after it are free;
    - [H1] is the two together, [AdmitH1] the H₁ domain.

    What is proved.

    - [head8_not_h1], [head8c_not_h1], [head8w_not_h1]: the HEAD witnesses
      of HSD-III-B break [H1sem], so they are outside.
    - [stray_h1], [h1_lax_counter]: the idle 408 of [TRNeed.stray_]
      answers a GET and keeps both: S₀ and S₁ with the lax client stay NO
      in the H₁ domain of the model.
    - [h1_domain]: the H₁ domain is not empty at either level, under every
      reading, and is part of [AdmitZ] (B13).
    - [head8z]: the server refuses the HEAD as in [head8] and frames the
      408 for a GET with [Content-Length: 0]: [head8z_h1] it keeps H₁,
      [head8z_not_framings] [Framings] fails, and [h1_not_framings] it is
      no desync and keeps the common core (HSD-F11: H₁ does not give
      [Framings], and [Framings] is more than the absence of a desync
      asks).
    - [head8k], [sem_counter] (HSD-F14): a 408 framed for a GET with
      [Transfer-Encoding: chunked] and no chunk keeps [H1sem], is a frozen
      desync admitted by every reading with [H1sem], and breaks [H1wire];
      [sem_not_wire]: [H1sem] does not give [H1wire].
    - [wire_keeps_head], [wire_keeps_fields] (HSD-F15): every text that
      reads as a response to a HEAD keeps [WireHead], whatever its fields;
      in particular one with the [Content-Length] of its GET and one with
      [Transfer-Encoding: chunked], each without a body.
    - [framings_h1], [head_known_h1] (HSD-F16): [Framings], and so
      [HSRefuse.HeadKnown], give both duties; [head8k_not_wire]: [head8k]
      is outside [H1wire].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXOctetsEx HSIdle HSRefuse HSLimit TRSync TRSurplusEx QARead QABound TREnds TRBook TRSafe TRCommon TRHop TRDesync TRNumber TRStandard HSDOne HSDIdle HSDInterp TRNeed HSDHead HSDSent.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.


(** ** The duty *)
Definition H1sem (t : list xev) : Prop :=
  forall g q, In g (gens t) -> nth_error (c_sent (fst (replay t))) (ri_group g) = Some q -> req_method q = s_HEAD -> rsp_body (ri_rsp g) = [].
Definition AdmitSem (L : lvl) (z : zchoice) (cx : choice) c d t : Prop := AdmitZ L z cx c d t /\ H1sem t.
(** HSD-F13, the wire: the text the server wrote for that response, as it
    made it, ends where its own header section ends: no message body and
    no trailer section after it (RFC 9112 section 6.3 item 1).  It is
    read off the server's response instance alone ([ri_text] and the
    fields of [ri_rsp]), not off what the client read, and it says nothing
    of the responses after it. *)
Definition WireHead (g : rinst) : Prop :=
  RHead rstrict (ri_text g) (rsp_version (ri_rsp g)) (rsp_status (ri_rsp g)) (rsp_reason (ri_rsp g)) (rsp_fields (ri_rsp g)) [].
Definition H1wire (t : list xev) : Prop :=
  forall g q, In g (gens t) -> nth_error (c_sent (fst (replay t))) (ri_group g) = Some q -> req_method q = s_HEAD -> WireHead g.
(** The user's H₁: both duties. *)
Definition H1 (t : list xev) : Prop := H1sem t /\ H1wire t.
Definition AdmitH1 (L : lvl) (z : zchoice) (cx : choice) c d t : Prop := AdmitZ L z cx c d t /\ H1 t.
Lemma h1_base L z cx c d t : AdmitH1 L z cx c d t -> Base L c d t.
Proof. intros ((B & _) & _). exact B. Qed.

(** ** The witnesses of HSD-III-B are outside *)
Lemma not_sem_by t g q : In g (gens t) -> nth_error (c_sent (fst (replay t))) (ri_group g) = Some q -> req_method q = s_HEAD -> rsp_body (ri_rsp g) <> [] -> ~ H1sem t.
Proof. intros I N M B H. exact (B (H g q I N M)). Qed.
Theorem head8_not_h1 : ~ H1sem head8.
Proof. apply (not_sem_by _ g8 head_q); [vm_compute; now left|vm_compute; reflexivity|reflexivity|vm_compute; discriminate]. Qed.
Theorem head8c_not_h1 : ~ H1sem head8c.
Proof. apply (not_sem_by _ gc head_q); [vm_compute; now left|vm_compute; reflexivity|reflexivity|vm_compute; discriminate]. Qed.
Theorem head8w_not_h1 : ~ H1sem head8w.
Proof. apply (not_sem_by _ g8 head_q); [vm_compute; now left|vm_compute; reflexivity|reflexivity|vm_compute; discriminate]. Qed.

(** ** The idle 408 keeps it *)
Theorem stray_sem : H1sem stray_.
Proof. intros g q I N M. vm_compute in I. destruct I as [<-|[]]. vm_compute in N. injection N as <-. vm_compute in M. discriminate M. Qed.
Theorem stray_wire : H1wire stray_.
Proof. intros g q I N M. vm_compute in I. destruct I as [<-|[]]. vm_compute in N. injection N as <-. vm_compute in M. discriminate M. Qed.
Theorem stray_h1 : H1 stray_.
Proof. split; [exact stray_sem|exact stray_wire]. Qed.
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
Theorem head8z_sem : H1sem head8z.
Proof. intros g q I _ _. vm_compute in I. destruct I as [<-|[]]. reflexivity. Qed.
Theorem head8z_wire : H1wire head8z.
Proof. intros g q I _ _. vm_compute in I. destruct I as [<-|[]]. unfold WireHead. apply (rhead_exec_sound rstrict 200). vm_compute. reflexivity. Qed.
Theorem head8z_h1 : H1 head8z.
Proof. split; [exact head8z_sem|exact head8z_wire]. Qed.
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
Theorem framings_sem c d t b : XRun c d t b -> Framings (fst b) (snd b) -> H1sem t.
Proof.
  intros R F g q I N M. rewrite <- (xrun_state _ _ _ _ R) in N. destruct b as [k s]. cbn [fst snd] in *.
  destruct (asked_text c d t k s g q R F I N) as [(h & U)|C]; rewrite M in *; [exact (head_octets_empty _ _ _ _ U)|destruct (head_close_none _ _ _ C)].
Qed.

(** ** H₁ read as content: a refusal with an empty chunked body

    In RFC 9110 "content" is what a message carries after its transfer
    coding is taken off; the chunked framing of zero chunks carries none.
    [head8k] is [head8] where the 408 is framed for a GET with
    [Transfer-Encoding: chunked] and no chunk: its content is empty, so
    it keeps [H1sem] ([head8k_sem]), but its message body is the five octets
    of the last chunk.  The client reads the 408 against its HEAD and
    takes the header section for the whole response (RFC 9112 section 6.3
    item 1), so the last chunk is left over: a frozen desync
    ([head8k_desync1], [DM_short]), admitted by every reading of
    HSD-III-A with H₁ ([head8k_admit]).  So H₁ read on the content does
    not settle S₂ for the better: [sem_counter].  What it does not
    reach is RFC 9112 section 6: "Responses to the HEAD request method
    never include a message body" ([H1wire] below, on the message body). *)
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
Theorem head8k_sem : H1sem head8k.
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
Theorem head8k_admit L z cx : AdmitSem L z cx cl_should origin_late head8k.
Proof.
  split; [|exact head8k_sem]. split; [apply head8k_trace|split].
  - intros n e j _ (_ & (k & m & a & e' & md & b & N & _)). apply firstn_some in N. do 9 (destruct k as [|k]; [discriminate N|]). destruct k; discriminate N.
  - destruct cx; [exact I|]. unfold ClientStrict. vm_compute cview. repeat constructor; intros (i & r & a & z' & m & E & S & W); try discriminate E. vm_compute in W. discriminate W.
Qed.
Theorem head8k_not_wire : ~ H1wire head8k.
Proof.
  intros H. pose proof (H gk head_q ltac:(vm_compute; now left) ltac:(vm_compute; reflexivity) eq_refl) as Hh.
  destruct (rhead_exec_complete rstrict _ _ _ _ _ _ Hh (S (len tk))) as (f & E & _); [vm_compute; lia|]. vm_compute in E. discriminate E.
Qed.
(** One run, every reading of HSD-III-A, with H₁ on the content: NO. *)
Theorem sem_counter : exists c d t, D c d t /\ (forall L z cx, AdmitSem L z cx c d t) /\ ~ H1wire t.
Proof. exists cl_should, origin_late, head8k. split; [exact head8k_desync1|split; [exact head8k_admit|exact head8k_not_wire]]. Qed.

(** ** H₁ on the message body *)


(** ** HSD-F15: the wire duty keeps every HEAD response the RFC allows *)
(** Whatever its fields say -- a [Content-Length] of the GET it stands for,
    a [Transfer-Encoding] (RFC 9112 section 6.1 allows both) -- a response
    that reads as one to a HEAD ends with its header section. *)
Lemma head_octets_wire rp u r k : RspOctets rp s_HEAD u r k -> RHead rp u (rsp_version r) (rsp_status r) (rsp_reason r) (rsp_fields r) [].
Proof.
  intros U. pose proof (proj2 (U false) []) as R. rewrite app_nil_r in R. inversion R as [x maj minor st rs fs x1 body tr x' c0 c H M Bd C]; subst. cbn [rsp_version rsp_status rsp_reason rsp_fields].
  inversion Bd; subst; try exact H; exfalso; repeat match goal with X : no_body _ _ = false |- _ => vm_compute in X; discriminate X | X : tunnel _ _ = true |- _ => vm_compute in X; discriminate X end.
Qed.
Theorem wire_keeps_head g k : RspOctets rstrict s_HEAD (ri_text g) (ri_rsp g) k -> WireHead g.
Proof. exact (head_octets_wire _ _ _ _). Qed.
(** Two instances: a HEAD response with the [Content-Length] of its GET,
    and one with [Transfer-Encoding: chunked], each with no body. *)
Definition hcl_t : bytes := lines [B "HTTP/1.1 200 OK"; B "Content-Length: 35"; []].
Definition hcl_r : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "35")] [] [].
Definition hte_t : bytes := lines [B "HTTP/1.1 200 OK"; B "Transfer-Encoding: chunked"; []].
Definition hte_r : response := mkResponse (1, 1) 200 (B "OK") [(B "Transfer-Encoding", B "chunked")] [] [].
Lemma hcl_octets : RspOctets rstrict s_HEAD hcl_t hcl_r CKeep.
Proof. pose proof (resp_exec_sound rstrict false 200 s_HEAD hcl_t hcl_r [] CKeep ltac:(vm_compute; reflexivity)) as R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. Qed.
Lemma hte_octets : RspOctets rstrict s_HEAD hte_t hte_r CKeep.
Proof. pose proof (resp_exec_sound rstrict false 200 s_HEAD hte_t hte_r [] CKeep ltac:(vm_compute; reflexivity)) as R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. Qed.
Theorem wire_keeps_fields : WireHead (mkRinst 0 0 hcl_r hcl_t 0) /\ WireHead (mkRinst 0 0 hte_r hte_t 0) /\
  field_values s_content_length (rsp_fields hcl_r) <> [] /\ field_values s_transfer_encoding (rsp_fields hte_r) <> [] /\
  rsp_body hcl_r = [] /\ rsp_body hte_r = [].
Proof.
  split; [exact (wire_keeps_head (mkRinst 0 0 hcl_r hcl_t 0) _ hcl_octets)|]. split; [exact (wire_keeps_head (mkRinst 0 0 hte_r hte_t 0) _ hte_octets)|].
  vm_compute. repeat split; discriminate.
Qed.

(** ** HSD-F16: [Framings] and [HeadKnown] give both duties *)
Theorem framings_wire c d t b : XRun c d t b -> Framings (fst b) (snd b) -> H1wire t.
Proof.
  intros R F g q I N M. rewrite <- (xrun_state _ _ _ _ R) in N. destruct b as [k s]. cbn [fst snd] in *.
  destruct (asked_text c d t k s g q R F I N) as [(h & U)|C]; rewrite M in *; [exact (wire_keeps_head _ _ U)|destruct (head_close_none _ _ _ C)].
Qed.
Theorem framings_h1 c d t b : XRun c d t b -> Framings (fst b) (snd b) -> H1 t.
Proof. intros R F. split; [exact (framings_sem _ _ _ _ R F)|exact (framings_wire _ _ _ _ R F)]. Qed.
Theorem head_known_h1 c d t b : XRun c d t b -> HSRefuse.HeadKnown (fst b) (snd b) -> H1 t.
Proof. intros R Hk. apply (framings_h1 _ _ _ _ R). destruct b. exact (HSRefuse.conn_framings _ _ _ _ (xrun_jrun _ _ _ _ R) Hk). Qed.
(** [head8k] keeps the semantic duty and breaks the wire one: H₁-sem does
    not give H₁-wire. *)
Theorem sem_not_wire : H1sem head8k /\ ~ H1wire head8k.
Proof. split; [exact head8k_sem|exact head8k_not_wire]. Qed.
