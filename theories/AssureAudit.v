(** * PF63–PF70: concrete assurance audit (PA-II)

    A connection module: it imports [PFAssure], [PFCert], [AssureMatrix]
    and the HTTP modules whose theorems it audits, and changes none of
    them.  No PF file imports this file.

    Each audited theorem is wrapped as a [Claim] whose goal is exactly the
    theorem's conclusion (instantiated on the real component where the
    claim is about one), whose assumptions are the theorem's premises plus
    the refinement and environment assumptions that carry it to the real
    system, and whose [Valid] is proved by the theorem itself.  Evidence is
    registered as a base state (Checked = a Rocq proof in this build,
    External = anything else) and a derivation history ([PFCert.Step]);
    the certificate ([PFCert.Cert]) gives the final assurance, and the
    External ids are split by source ([PFCert.Source]):

    - SRocq: a theorem of this repository's main build;
    - STool: a proof or check with its own trusted base, run outside the
      main build: the VST/Clight proofs under implementations/ (built
      against CompCert's Clight semantics and VST, with VST's logical
      axioms), and differential tests against real binaries;
    - SHuman: transcription and source reading by hand, configuration,
      environment.

    Layers audited (acceptance requirement 2):
    - PF63 RFC specification core: [Main.spec_sound], [Ambiguity.req_unique].
    - PF64 Profile: [ContractEvidence.contract_refines] on a real parser
      (contract by finite differential tests) and on the modular example
      [ContractEvidence.hybrid] (contract by [ContractEvidence.hybrid_contract]).
    - PF65 function model: [NgxReqLine.ngx_reqline_refines] (nginx; the C
      function equals the model by a VST proof and a bridge outside the
      main build), [LlhttpHeaders.ll_headers_refines] (llhttp; the model
      is a hand transcription of the llparse graph).
    - PF66 implementation proofs: [ReqFwdSp.pair_ngx_hap_sp] on the bytes
      the real nginx writes.  That the C writer writes [qstream_sp] is the
      bridge [BridgeProxyRequest.create_request_bridge] over the VST proof
      [Verif_pcr_main.body_pcr] (implementations/nginx, outside the main
      build), with its trusted base: VST's logical axioms, the Clight
      semantics produced by clightgen, the x86-64 LP64 target, fv-nginx's
      unproved hash-table alignment parameter and function specifications.
    - PF67 composition: [Refine.compose] through [AssureMatrix.claim_back],
      with the writer step [AssureMatrix.claim_writer] as a history step.
    - PF68 SD: [SDSpec.exec_smuggling_free]; the adequacy of
      [SDSpec.SmugglingFree] to "no request smuggling" is a separate
      adequacy claim (acceptance requirement 3).
    - PF69 reconciliation with docs/assurance.md §4 levels; PF70 the
      integrated summary.

    Assumption ids (meaning in [den_audit]; kind in [kind_audit]; source
    of the evidence in [src_audit]): 100–230 as in [AssureMatrix];
    300–305 spec core; 310–313 Profile; 320–327 function models; 330–337
    the nginx writer bridge and HAProxy; 340–348 SD; 350–353 the VST
    trusted base (350 VST's logical axioms, KLogic; 351 Clight semantics
    and clightgen, KRefine; 352 x86-64 LP64, KEnv; 353 fv-nginx's
    unproved alignment parameter and function specifications, KRefine).

    PF-VIII (PF71–PF80), at the end of the section, leaves everything
    above unchanged and adds: the evidence statuses [est_audit] (PF71),
    the refinement strengths [str_audit] with the new evidence ids 314,
    323, 328, 338 and the restated claim 324 (PF72), the non-vacuity
    status (PF73), the regenerated reports [audit_summary_v2] and their
    difference from PA-II [audit_v2_diff] (PF74, PF77), the premises left
    by dimension [audit_open_by_dim] (PF78), and the five trusted-base
    dimensions of each certificate [audit_five_values] (PF80). *)

From Stdlib Require Import List Arith Bool.
From FvHttp Require Import PFAssure PFCert PFEvidence PFUnify.
From FvHttp Require Bytes Spec SpRun Exec Main Ambiguity Coverage ImplContract ProfileRefine ContractEvidence
  HapReqLine NgxReq NgxReqLine Llhttp LlhttpHeaders ReqFwd Pair ReqFwdSp CompStream CompTrace SDH1 SDMsg SDSpec
  AssureMatrix.
Import ListNotations.

Lemma be_stream_ext (be be' : ReqFwd.backend) :
  (forall y, be y = be' y) -> forall fuel x, ReqFwd.be_stream be fuel x = ReqFwd.be_stream be' fuel x.
Proof.
  intros E fuel. induction fuel as [|f IH]; intros x; [reflexivity|]. simpl. rewrite E.
  destruct (be' x) as [[[[m t] b] r]|]; [rewrite IH|]; reflexivity.
Qed.

Section Audit.

  (** The real deployment of [AssureMatrix] (PF60): back ends, nginx's
      proxy_set_header list, the real nginx writes. *)
  Variables (be_env be_go : ReqFwd.backend) (ex : list Spec.field) (RW : ReqFwd.qwrite -> Prop).

  (** PF63: what RFC 9112 permits (not formalized; the intended property). *)
  Variable RFCPermits : Spec.Profile * Bytes.bytes -> Prop.
  Variable GrammarOK : Prop.  (** ABNF = mechanically extracted grammar, Garden, generated messages *)

  (** PF64: a real implementation's parser and its profile. *)
  Variables (I_real : Coverage.parser) (b_real : Spec.Profile).

  (** PF65: the real C request-line function of nginx, read in fv-http's
      result type; the real llhttp header machine. *)
  Variable real_reqline : Bytes.bytes -> NgxReqLine.lres.
  Variable real_ll : Llhttp.lx -> Bytes.bytes -> Llhttp.hres.

  (** The VST trusted base, as propositions about the world. *)
  Variables (AxVST ClightOK ArchOK FvNgxBase : Prop).

  (** PF66: the bytes the real nginx writes for a sequence of forwarded
      requests; the real HAProxy back end. *)
  Variable RealBytes : list ReqFwd.qwrite -> Bytes.bytes.
  Variable be_real_hap : ReqFwd.backend.
  Variables (BridgePrem DefaultConfig HapVerified : Prop).

  (** PF68: SD's execution vocabulary (SDSpec, section Exec). *)
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop).
  Variables (mr : CompStream.mreader Q' A) (me : list A -> nat).
  Variable NoSmuggling : CompTrace.st A W Q' * list (CompTrace.st A W Q') -> Prop.
  Variable CorrLit : Prop.  (** DA: the literature core reading corresponds to K3 (C level) *)

  (* ================================================================ *)
  (** ** Claims *)

  (** PF63.  [Main.spec_sound]: the premise [ws_colon p = false] is the
      configuration scope. *)
  Definition claim_spec_sound : Claim :=
    mkClaim (Spec.Profile * Bytes.bytes)
      (mkScope (fun _ => True) (fun x => Spec.ws_colon (fst x) = false) (fun _ => True))
      (fun x => Spec.Allowed (snd x) (Exec.spec (fst x) (snd x))) [] 300.

  Definition UniqueGoal (o : Spec.Profile * Spec.Profile * Bytes.bytes) : Prop :=
    let '(p, q, x) := o in
    forall r1 rest1 c1 r2 rest2 c2,
      Spec.Req p x r1 rest1 c1 -> Spec.Req q x r2 rest2 c2 -> SpRun.req_sim r1 r2 /\ rest1 = rest2.

  Definition claim_req_unique : Claim :=
    mkClaim (Spec.Profile * Spec.Profile * Bytes.bytes) (full_scope _) UniqueGoal [] 301.

  (** Specification adequacy of the spec core: [Allowed] is what RFC 9112
      permits.  Its own claim, its own evidence. *)
  Definition adeq_spec : Claim := adeq_claim claim_spec_sound RFCPermits [303; 304] 305.

  (** PF64.  [ContractEvidence.contract_refines]. *)
  Definition claim_contract : Claim :=
    mkClaim unit (full_scope unit)
      (fun _ => ProfileRefine.RefinesBy SpRun.req_sim (ContractEvidence.open_of I_real) (ProfileRefine.open_mr b_real))
      [311] 310.

  Definition claim_hybrid : Claim :=
    mkClaim unit (full_scope unit)
      (fun _ => ProfileRefine.RefinesBy SpRun.req_sim
                  (ContractEvidence.open_of (ContractEvidence.mod_run ContractEvidence.hybrid))
                  (ProfileRefine.open_mr HapReqLine.hap_profile))
      [313] 312.

  (** PF65.  The model theorem, and the same statement of the real code. *)
  Definition ReqlineGoal (f : Bytes.bytes -> NgxReqLine.lres) (x : Bytes.bytes) : Prop :=
    forall rl x', f x = NgxReqLine.LDone rl x' <-> NgxReqLine.NgxRL x rl x'.

  Definition claim_ngx_model : Claim :=
    mkClaim Bytes.bytes (full_scope _) (ReqlineGoal NgxReqLine.ngx_reqline) [] 320.
  Definition claim_ngx_real : Claim :=
    mkClaim Bytes.bytes (full_scope _) (ReqlineGoal real_reqline) [320; 322; 350; 351; 352] 321.

  Definition LlGoal (f : Llhttp.lx -> Bytes.bytes -> Llhttp.hres) (o : bool * Llhttp.lx * Bytes.bytes * bool) : Prop :=
    let '(tlr, s, x, first) := o in
    forall s' fs r,
      f s x = Llhttp.HDone s' fs r <->
      Spec.Fields LlhttpHeaders.node_profile (LlhttpHeaders.lpos tlr) None first x fs r /\
      LlhttpHeaders.lindex_all s fs = Some s'.

  Definition claim_ll_model : Claim := mkClaim _ (full_scope _) (LlGoal Llhttp.ll_headers) [] 325.
  Definition claim_ll_real : Claim := mkClaim _ (full_scope _) (LlGoal real_ll) [325; 327] 326.

  (** PF66.  The writer bytes (the VST bridge), then the pair theorem on
      the real bytes and the real HAProxy. *)
  Definition WriterBytes : Prop :=
    forall ws, Forall Pair.ngx_front ws -> RealBytes ws = ReqFwdSp.qstream_sp ws.

  Definition claim_writer_bytes : Claim :=
    mkClaim unit (full_scope unit) (fun _ => WriterBytes) [331; 350; 351; 352; 353; 332; 333] 330.

  Definition claim_pair_c : Claim :=
    mkClaim (nat * list ReqFwd.qwrite)
      (mkScope (fun x => Forall Pair.ngx_front (snd x)) (fun _ => True) (fun _ => True))
      (fun x => exists k, k <= length (snd x) /\
         ReqFwd.be_stream be_real_hap (fst x) (RealBytes (snd x)) = map ReqFwd.qw_view (firstn k (snd x)))
      [330; 336; 337] 335.

  (** PF68.  [SDSpec.exec_smuggling_free]: the execution is the input
      scope; the four premises are assumptions. *)
  Definition SDObj : Type := CompTrace.st A W Q' * list (CompTrace.st A W Q').

  Definition claim_sd : Claim :=
    mkClaim SDObj
      (mkScope (fun o => SDMsg.Exec A W Q' wbytes P mr (fst o :: snd o)) (fun _ => True) (fun _ => True))
      (fun o => SDSpec.SmugglingFree (SDH1.ends A W wbytes (CompTrace.s_fwd A W Q' (fst o)))
                  (SDMsg.recf A W Q' (fst o :: snd o)) (SDMsg.recm A W Q' wbytes me (fst o :: snd o)))
      [341; 342; 343; 344] 340.

  Definition SmugglingIffStmt : Prop :=
    forall cs hs ce me gs, SDSyntax.UWF cs hs -> SDSyntax.DWF ce me gs -> SDSyntax.InRange cs me ->
      (SDControls.MsgViolation cs ce me <-> ~ SDSpec.SmugglingFree cs ce me).

  Definition adeq_sd : Claim := adeq_claim claim_sd NoSmuggling [346; 347; 348] 345.

  (* ================================================================ *)
  (** ** The world: what each id means *)

  Definition den_audit : Den := fun h =>
    if Nat.eqb h 303 then GrammarOK
    else if Nat.eqb h 304 then (GrammarOK -> Adequate claim_spec_sound RFCPermits)
    else if Nat.eqb h 311 then ImplContract.Contract ImplContract.all_inputs I_real b_real
    else if Nat.eqb h 313 then
      ImplContract.Contract ImplContract.all_inputs (ContractEvidence.mod_run ContractEvidence.hybrid) HapReqLine.hap_profile
    else if Nat.eqb h 320 then Holds claim_ngx_model
    else if Nat.eqb h 322 then (AxVST -> ClightOK -> ArchOK -> forall x, real_reqline x = NgxReqLine.ngx_reqline x)
    else if Nat.eqb h 325 then Holds claim_ll_model
    else if Nat.eqb h 327 then (forall s x, real_ll s x = Llhttp.ll_headers s x)
    else if Nat.eqb h 330 then WriterBytes
    else if Nat.eqb h 331 then (AxVST -> ClightOK -> ArchOK -> FvNgxBase -> BridgePrem -> DefaultConfig -> WriterBytes)
    else if Nat.eqb h 332 then BridgePrem
    else if Nat.eqb h 333 then DefaultConfig
    else if Nat.eqb h 336 then (HapVerified -> forall y, be_real_hap y = ReqFwd.be_hap y)
    else if Nat.eqb h 337 then HapVerified
    else if Nat.eqb h 341 then CompTrace.faithful_tr wbytes view R P mr
    else if Nat.eqb h 342 then CompTrace.accept_stable mr
    else if Nat.eqb h 343 then SDMsg.MsgFaithful A W Q' wbytes P mr me
    else if Nat.eqb h 344 then (forall w, P w -> wbytes w <> [])
    else if Nat.eqb h 346 then SmugglingIffStmt
    else if Nat.eqb h 347 then CorrLit
    else if Nat.eqb h 348 then (CorrLit -> Adequate claim_sd NoSmuggling)
    else if Nat.eqb h 350 then AxVST
    else if Nat.eqb h 351 then ClightOK
    else if Nat.eqb h 352 then ArchOK
    else if Nat.eqb h 353 then FvNgxBase
    else AssureMatrix.den_http be_env be_go ex RW h.

  (** Kinds (PF53): 100–200 as in [AssureMatrix.kind_http]. *)
  Definition kind_audit : Kinds := fun h =>
    if Nat.eqb h 350 then KLogic
    else if existsb (Nat.eqb h) [311; 322; 327; 331; 336; 337; 341; 342; 343; 351; 353] then KRefine
    else if existsb (Nat.eqb h) [333; 352] then KEnv
    else if Nat.leb 300 h then KPremise
    else AssureMatrix.kind_http h.

  (** Sources of the External evidence (and SRocq for Rocq steps). *)
  Definition src_audit : Sources := fun h =>
    if existsb (Nat.eqb h) [303; 311; 322; 331; 337; 341; 342; 343; 344; 350; 351; 353; 100] then STool
    else if existsb (Nat.eqb h) [313; 320; 325; 330; 346; 110] then SRocq
    else SHuman.

  (** The §4 level of the evidence behind a KRefine External id: L4 a
      machine proof against the C code, L3 a universal refinement to a
      hand-written function model, L2 a profile with finite tests, L1
      source reading. *)
  Definition lv_audit (h : nat) : nat :=
    if existsb (Nat.eqb h) [322; 331; 337; 341; 342; 343; 351; 353] then 4
    else if existsb (Nat.eqb h) [327; 336] then 3
    else if existsb (Nat.eqb h) [311; 100] then 2
    else 1.

  (* ================================================================ *)
  (** ** Validity: each by the existing theorem *)

  Lemma in1 {T} (a : T) l : In a (a :: l).
  Proof. left. reflexivity. Qed.
  Lemma in2 {T} (a b : T) l : In b (a :: b :: l).
  Proof. right. left. reflexivity. Qed.
  Lemma in3 {T} (a b c : T) l : In c (a :: b :: c :: l).
  Proof. right. right. left. reflexivity. Qed.
  Lemma in4 {T} (a b c d : T) l : In d (a :: b :: c :: d :: l).
  Proof. right. right. right. left. reflexivity. Qed.
  Lemma in5 {T} (a b c d e : T) l : In e (a :: b :: c :: d :: e :: l).
  Proof. right. right. right. right. left. reflexivity. Qed.
  Lemma in6 {T} (a b c d e f : T) l : In f (a :: b :: c :: d :: e :: f :: l).
  Proof. do 5 right. left. reflexivity. Qed.
  Lemma in7 {T} (a b c d e f g : T) l : In g (a :: b :: c :: d :: e :: f :: g :: l).
  Proof. do 6 right. left. reflexivity. Qed.

  Theorem spec_sound_valid : Valid den_audit claim_spec_sound.
  Proof. intros _ [p x] (_ & Hw & _). exact (Main.spec_sound p x Hw). Qed.

  Theorem req_unique_valid : Valid den_audit claim_req_unique.
  Proof. intros _ [[p q] x] _. exact (Ambiguity.req_unique p q x). Qed.

  Theorem adeq_spec_valid : Valid den_audit adeq_spec.
  Proof.
    intros H. apply adeq_claim_holds.
    exact ((H 304 (in2 _ _ _) : GrammarOK -> Adequate claim_spec_sound RFCPermits) (H 303 (in1 _ _))).
  Qed.

  Theorem contract_valid : Valid den_audit claim_contract.
  Proof.
    intros H x _. exact (ContractEvidence.contract_refines I_real b_real
      (H 311 (in1 _ _) : ImplContract.Contract ImplContract.all_inputs I_real b_real)).
  Qed.

  Theorem hybrid_valid : Valid den_audit claim_hybrid.
  Proof.
    intros H x _. exact (ContractEvidence.contract_refines _ _
      (H 313 (in1 _ _) : ImplContract.Contract ImplContract.all_inputs
                           (ContractEvidence.mod_run ContractEvidence.hybrid) HapReqLine.hap_profile)).
  Qed.

  Theorem ngx_model_valid : Valid den_audit claim_ngx_model.
  Proof. intros _ x _. exact (NgxReqLine.ngx_reqline_refines x). Qed.

  Theorem ngx_model_coherent : Coherent den_audit claim_ngx_model.
  Proof. split; intros H; exact H. Qed.

  Theorem ngx_real_valid : Valid den_audit claim_ngx_real.
  Proof.
    intros H x Hx.
    pose proof (H 320 (in1 _ _) : Holds claim_ngx_model) as Hm.
    pose proof (H 322 (in2 _ _ _) : AxVST -> ClightOK -> ArchOK -> forall x, real_reqline x = NgxReqLine.ngx_reqline x) as Heq.
    pose proof (Heq (H 350 (in3 _ _ _ _)) (H 351 (in4 _ _ _ _ _)) (H 352 (in5 _ _ _ _ _ _))) as E.
    intros rl x'. rewrite E. exact (Hm x Hx rl x').
  Qed.

  Theorem ll_model_valid : Valid den_audit claim_ll_model.
  Proof.
    intros _ [[[tlr s] x] first] _ s' fs r. exact (LlhttpHeaders.ll_headers_refines tlr s x s' fs r first).
  Qed.

  Theorem ll_model_coherent : Coherent den_audit claim_ll_model.
  Proof. split; intros H; exact H. Qed.

  Theorem ll_real_valid : Valid den_audit claim_ll_real.
  Proof.
    intros H [[[tlr s] x] first] Hx s' fs r.
    pose proof (H 325 (in1 _ _) : Holds claim_ll_model) as Hm.
    pose proof (H 327 (in2 _ _ _) : forall s x, real_ll s x = Llhttp.ll_headers s x) as E.
    rewrite E. exact (Hm (tlr, s, x, first) Hx s' fs r).
  Qed.

  Theorem writer_bytes_valid : Valid den_audit claim_writer_bytes.
  Proof.
    intros H x _.
    exact ((H 331 (in1 _ _) : AxVST -> ClightOK -> ArchOK -> FvNgxBase -> BridgePrem -> DefaultConfig -> WriterBytes)
             (H 350 (in2 _ _ _)) (H 351 (in3 _ _ _ _)) (H 352 (in4 _ _ _ _ _)) (H 353 (in5 _ _ _ _ _ _))
             (H 332 (in6 _ _ _ _ _ _ _)) (H 333 (in7 _ _ _ _ _ _ _ _))).
  Qed.

  Theorem writer_bytes_coherent : Coherent den_audit claim_writer_bytes.
  Proof.
    split.
    - intros H x _. exact H.
    - intros H. exact (H tt (conj Logic.I (conj Logic.I Logic.I))).
  Qed.

  Theorem claim_pair_c_valid : Valid den_audit claim_pair_c.
  Proof.
    intros H [fuel ws] (Hin & _ & _).
    change (Forall Pair.ngx_front ws) in Hin.
    change (exists k, k <= length ws /\
         ReqFwd.be_stream be_real_hap fuel (RealBytes ws) = map ReqFwd.qw_view (firstn k ws)).
    pose proof (H 330 (in1 _ _) : WriterBytes) as Hw.
    pose proof ((H 336 (in2 _ _ _) : HapVerified -> forall y, be_real_hap y = ReqFwd.be_hap y)
                  (H 337 (in3 _ _ _ _))) as Eb.
    rewrite (Hw ws Hin), (be_stream_ext _ _ Eb).
    exact (ReqFwdSp.pair_ngx_hap_sp fuel ws Hin).
  Qed.

  Theorem sd_valid : Valid den_audit claim_sd.
  Proof.
    intros H [s t] (Hx & _ & _).
    exact (SDSpec.exec_smuggling_free A W Q Q' wbytes view R P mr
             (H 341 (in1 _ _)) (H 342 (in2 _ _ _)) me (H 343 (in3 _ _ _ _)) s t
             (H 344 (in4 _ _ _ _ _)) Hx).
  Qed.

  Theorem adeq_sd_valid : Valid den_audit adeq_sd.
  Proof.
    intros H. apply adeq_claim_holds.
    exact ((H 348 (in3 _ _ _ _) : CorrLit -> Adequate claim_sd NoSmuggling) (H 347 (in2 _ _ _))).
  Qed.

  (** PF67: the claims of [AssureMatrix], read in this world: on ids
      below 300 it is [AssureMatrix.den_http]. *)
  Ltac below := intros h Hh; repeat (destruct Hh as [<-|Hh]; [apply iff_refl|]); destruct Hh.

  Theorem writer_valid : Valid den_audit (AssureMatrix.claim_writer RW).
  Proof.
    apply (valid_transport _ (AssureMatrix.den_http be_env be_go ex RW)); [below|].
    apply AssureMatrix.claim_writer_valid.
  Qed.

  Theorem writer_coherent : Coherent den_audit (AssureMatrix.claim_writer RW).
  Proof.
    apply (coherent_transport _ (AssureMatrix.den_http be_env be_go ex RW)); [apply iff_refl|].
    apply AssureMatrix.claim_writer_coherent.
  Qed.

  Theorem back_valid : Valid den_audit (AssureMatrix.claim_back be_env RW).
  Proof.
    apply (valid_transport _ (AssureMatrix.den_http be_env be_go ex RW)); [below|].
    apply AssureMatrix.claim_back_valid.
  Qed.

  Theorem env_valid : Valid den_audit (AssureMatrix.claim_env be_env RW).
  Proof.
    apply (valid_transport _ (AssureMatrix.den_http be_env be_go ex RW)); [below|].
    apply AssureMatrix.claim_env_valid.
  Qed.

  Theorem go_valid : Valid den_audit (AssureMatrix.claim_go be_go RW).
  Proof.
    apply (valid_transport _ (AssureMatrix.den_http be_env be_go ex RW)); [below|].
    apply AssureMatrix.claim_go_valid.
  Qed.

  (* ================================================================ *)
  (** ** Histories and certificates *)

  Definition step_ngx_model : Step den_audit := mkStep den_audit claim_ngx_model ngx_model_valid ngx_model_coherent.
  Definition step_ll_model : Step den_audit := mkStep den_audit claim_ll_model ll_model_valid ll_model_coherent.
  Definition step_writer_bytes : Step den_audit :=
    mkStep den_audit claim_writer_bytes writer_bytes_valid writer_bytes_coherent.
  Definition step_writer : Step den_audit :=
    mkStep den_audit (AssureMatrix.claim_writer RW) writer_valid writer_coherent.

  Definition cert_of (c : Claim) (base : DState) (H : list (Step den_audit)) (v : Valid den_audit c)
      (B : basicb base = true) (V : vhb base H = true) (ws : list (cobj c))
      (wo : Forall (InScope (cscope c)) ws) : Cert den_audit :=
    mkCert den_audit c base H v (basicb_spec base B) (vhb_spec den_audit base H V) ws wo.

  Definition E (h : nat) : nat * Mode := (h, External).

  Lemma strict_in : InScope (cscope claim_spec_sound) (Spec.strict, []).
  Proof. split; [exact Logic.I|split; [reflexivity|exact Logic.I]]. Qed.

  Lemma full_in {X} (x : X) : InScope (full_scope X) x.
  Proof. split; [exact Logic.I|split; exact Logic.I]. Qed.

  Lemma conn_in : InScope (AssureMatrix.conn_scope RW) (0, []).
  Proof. split; [constructor|split; exact Logic.I]. Qed.

  Lemma pairc_in : InScope (cscope claim_pair_c) (0, []).
  Proof. split; [constructor|split; exact Logic.I]. Qed.

  Ltac no_checked :=
    apply checked_ok_in; intros k Hk; exfalso; simpl in Hk;
    repeat (destruct Hk as [Hk|Hk]; [discriminate|]); destruct Hk.

  (** PF63 *)
  Definition cert_spec_sound : Cert den_audit :=
    cert_of claim_spec_sound [] [] spec_sound_valid eq_refl eq_refl [(Spec.strict, [])]
      (Forall_cons _ strict_in (Forall_nil _)).
  Definition cert_req_unique : Cert den_audit :=
    cert_of claim_req_unique [] [] req_unique_valid eq_refl eq_refl [(Spec.strict, Spec.strict, [])]
      (Forall_cons _ (full_in _) (Forall_nil _)).
  Definition cert_adeq_spec : Cert den_audit :=
    cert_of adeq_spec [E 303; E 304] [] adeq_spec_valid eq_refl eq_refl [(Spec.strict, [])]
      (Forall_cons _ strict_in (Forall_nil _)).

  (** PF64 *)
  Definition cert_contract : Cert den_audit :=
    cert_of claim_contract [E 311] [] contract_valid eq_refl eq_refl [tt] (Forall_cons _ (full_in tt) (Forall_nil _)).
  Definition cert_hybrid : Cert den_audit :=
    cert_of claim_hybrid [(313, Checked)] [] hybrid_valid eq_refl eq_refl [tt] (Forall_cons _ (full_in tt) (Forall_nil _)).

  (** PF65 *)
  Definition cert_ngx_real : Cert den_audit :=
    cert_of claim_ngx_real [E 322; E 350; E 351; E 352] [step_ngx_model] ngx_real_valid eq_refl eq_refl
      [[]] (Forall_cons _ (full_in _) (Forall_nil _)).
  Definition cert_ll_real : Cert den_audit :=
    cert_of claim_ll_real [E 327] [step_ll_model] ll_real_valid eq_refl eq_refl
      [(false, Llhttp.lx0, [], true)] (Forall_cons _ (full_in _) (Forall_nil _)).

  (** PF66 *)
  Definition pair_base : DState := [E 331; E 350; E 351; E 352; E 353; E 332; E 333; E 336; E 337].
  Definition cert_pair_c : Cert den_audit :=
    cert_of claim_pair_c pair_base [step_writer_bytes] claim_pair_c_valid eq_refl eq_refl
      [(0, [])] (Forall_cons _ pairc_in (Forall_nil _)).

  (** PF67 *)
  Definition cert_back : Cert den_audit :=
    cert_of (AssureMatrix.claim_back be_env RW) [E 100; E 101; E 102] [step_writer] back_valid eq_refl eq_refl
      [(0, [])] (Forall_cons _ conn_in (Forall_nil _)).
  Definition cert_env : Cert den_audit :=
    cert_of (AssureMatrix.claim_env be_env RW) AssureMatrix.d_env_deploy [] env_valid eq_refl eq_refl
      [(0, [])] (Forall_cons _ conn_in (Forall_nil _)).
  Definition cert_go : Cert den_audit :=
    cert_of (AssureMatrix.claim_go be_go RW) AssureMatrix.d_go_deploy [] go_valid eq_refl eq_refl
      [(0, [])] (Forall_cons _ conn_in (Forall_nil _)).
  (** Go with its source reading registered as evidence for 200. *)
  Definition cert_go_read : Cert den_audit :=
    cert_of (AssureMatrix.claim_go be_go RW) (E 200 :: AssureMatrix.d_go_deploy) [] go_valid eq_refl eq_refl
      [(0, [])] (Forall_cons _ conn_in (Forall_nil _)).

  (** PF68: no witness is recorded (the execution vocabulary is abstract). *)
  Definition cert_sd : Cert den_audit :=
    cert_of claim_sd [E 341; E 342; E 343; E 344] [] sd_valid eq_refl eq_refl [] (Forall_nil _).
  Definition cert_adeq_sd : Cert den_audit :=
    cert_of adeq_sd [(346, Checked); E 347] [] adeq_sd_valid eq_refl eq_refl [] (Forall_nil _).

  (* ================================================================ *)
  (** ** PF63: specification core *)

  Theorem audit_spec_core :
    creport src_audit cert_spec_sound = mkCReport Full [] [] [] [] [] true /\
    creport src_audit cert_req_unique = mkCReport Full [] [] [] [] [] true /\
    Holds claim_spec_sound /\ Holds claim_req_unique.
  Proof.
    split; [reflexivity|split; [reflexivity|split]].
    - apply (cert_full_sound cert_spec_sound eq_refl). intros h E0. discriminate.
    - apply (cert_full_sound cert_req_unique eq_refl). intros h E0. discriminate.
  Qed.

  (** Adequacy is its own report: conditional on the grammar comparison
      (STool) and the requirement audit (SHuman). *)
  Theorem audit_spec_adequacy :
    creport src_audit cert_adeq_spec = mkCReport (ConditionalOn [303; 304]) [] [303; 304] [] [303] [304] true /\
    (GrammarOK -> (GrammarOK -> Adequate claim_spec_sound RFCPermits) ->
     forall x, InScope (cscope claim_spec_sound) x -> RFCPermits x).
  Proof.
    split; [reflexivity|]. intros G Ad.
    apply (cert_intended cert_spec_sound cert_adeq_spec RFCPermits [303; 304] 305 eq_refl).
    - intros h E0. discriminate.
    - intros h [].
    - no_checked.
    - intros h [<-|[<-|[]]]; [exact G|exact Ad].
    - reflexivity.
    - reflexivity.
  Qed.

  (* ================================================================ *)
  (** ** PF64: Profile *)

  Theorem audit_contract :
    creport src_audit cert_contract = mkCReport (ConditionalOn [311]) [] [311] [] [311] [] true /\
    r_refine (report kind_audit claim_contract []) = [311] /\
    creport src_audit cert_hybrid = mkCReport Full [] [] [] [] [] true /\
    Holds claim_hybrid.
  Proof.
    split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
    apply (cert_full_sound cert_hybrid eq_refl). apply checked_ok_in.
    intros k [Hk|[]]. injection Hk as <-. exact ContractEvidence.hybrid_contract.
  Qed.

  (* ================================================================ *)
  (** ** PF65: function models *)

  Theorem audit_function_models :
    creport src_audit cert_ngx_real =
      mkCReport (ConditionalOn [322; 350; 351; 352]) [] [322; 350; 351; 352] [] [322; 350; 351] [352] true /\
    creport src_audit cert_ll_real = mkCReport (ConditionalOn [327]) [] [327] [] [] [327] true /\
    r_transfer (report kind_audit claim_ngx_real (cert_state cert_ngx_real)) = true /\
    r_logic (report kind_audit claim_ngx_real (cert_state cert_ngx_real)) = [350].
  Proof. repeat split. Qed.

  (** The model step is Rocq: the model theorem itself needs no External
      evidence (it is Derived with an empty list). *)
  Theorem function_model_steps :
    lookup (cert_state cert_ngx_real) 320 = Some (Derived []) /\
    lookup (cert_state cert_ll_real) 325 = Some (Derived []).
  Proof. split; reflexivity. Qed.

  (* ================================================================ *)
  (** ** PF66: implementation proofs and their trusted base *)

  Theorem audit_impl :
    creport src_audit cert_pair_c =
      mkCReport (ConditionalOn [331; 350; 351; 352; 353; 332; 333; 336; 337]) []
        [331; 350; 351; 352; 353; 332; 333; 336; 337] []
        [331; 350; 351; 353; 337] [352; 332; 333; 336] true /\
    filter (is_kind kind_audit KLogic) (cert_ext cert_pair_c) = [350] /\
    r_logic (report kind_audit claim_pair_c []) = [] /\
    lookup (cert_state cert_pair_c) 330 = Some (Derived [331; 350; 351; 352; 353; 332; 333]).
  Proof. repeat split. Qed.

  (** The VST axioms (350) reach the pair claim only through the writer
      step: a dependency trace from the claim's assumption 330. *)
  Theorem impl_trace : Reach pair_base [step_writer_bytes] 330 350.
  Proof.
    apply reach_step with (s := step_writer_bytes) (h' := 350); [left; reflexivity|reflexivity| |].
    - simpl. auto 10.
    - apply reach_ext. reflexivity.
  Qed.

  (** Trusting the Checked base (empty here) and the listed ids gives the
      claim on the real bytes and the real HAProxy. *)
  Theorem impl_holds :
    HypsHold den_audit [331; 350; 351; 352; 353; 332; 333; 336; 337] -> Holds claim_pair_c.
  Proof.
    intros H. apply (cert_cond_sound cert_pair_c _ eq_refl); [no_checked|exact H].
  Qed.

  (* ================================================================ *)
  (** ** PF67: composition *)

  Theorem audit_compose :
    creport src_audit cert_back = mkCReport (ConditionalOn [101; 102; 100]) [] [101; 102; 100] [] [100] [101; 102] true /\
    hyps (PFAssure.chain (AssureMatrix.claim_writer RW) (AssureMatrix.claim_back be_env RW)) = [101; 102; 100] /\
    r_final (report kind_audit (PFAssure.chain (AssureMatrix.claim_writer RW) (AssureMatrix.claim_back be_env RW))
               [E 100; E 101; E 102]) = ConditionalOn [101; 102; 100] /\
    creport src_audit cert_env = mkCReport (ConditionalOn [100; 101; 102]) [] [100; 101; 102] [] [100] [101; 102] true.
  Proof. repeat split. Qed.

  (** The writer's External ids reach the back-end claim through 110. *)
  Theorem composition_trace :
    Reach [E 100; E 101; E 102] [step_writer] 110 101 /\
    Reach [E 100; E 101; E 102] [step_writer] 110 102.
  Proof.
    split.
    - apply reach_step with (s := step_writer) (h' := 101); [left; reflexivity|reflexivity|left; reflexivity|].
      apply reach_ext. reflexivity.
    - apply reach_step with (s := step_writer) (h' := 102); [left; reflexivity|reflexivity|right; left; reflexivity|].
      apply reach_ext. reflexivity.
  Qed.

  (* ================================================================ *)
  (** ** PF68: SD and its adequacy *)

  Theorem audit_sd :
    creport src_audit cert_sd = mkCReport (ConditionalOn [341; 342; 343; 344]) [] [341; 342; 343; 344] []
      [341; 342; 343; 344] [] false /\
    creport src_audit cert_adeq_sd = mkCReport (Open [348]) [348] [347] [] [] [347] false.
  Proof. split; reflexivity. Qed.

  (** The Checked entry of the adequacy base is [SDSpec.smuggling_iff]. *)
  Theorem sd_adeq_checked : CheckedOK den_audit (ce_base cert_adeq_sd).
  Proof.
    apply checked_ok_in. intros k [Hk|[Hk|[]]]; [|discriminate].
    injection Hk as <-. exact SDSpec.smuggling_iff.
  Qed.

  (** With the four STool ids, the K3 claim holds; with the DA reading
      (SHuman, C level) and the open expert review O2-r, it is the
      intended property.  The second part is what remains Open. *)
  Theorem sd_intended :
    HypsHold den_audit [341; 342; 343; 344] -> CorrLit -> (CorrLit -> Adequate claim_sd NoSmuggling) ->
    forall x, InScope (cscope claim_sd) x -> NoSmuggling x.
  Proof.
    intros H C Ad. apply intended_holds; [|exact (Ad C)].
    apply (cert_cond_sound cert_sd _ eq_refl); [no_checked|exact H].
  Qed.

  (* ================================================================ *)
  (** ** PF69: reconciliation with docs/assurance.md §4 *)

  (** The level a report gives: the lowest §4 level among the KRefine
      External ids it rests on; [None] when none is left (spec layer). *)
  Definition refine_level (l : list nat) : option nat :=
    match filter (is_kind kind_audit KRefine) l with
    | [] => None
    | r => Some (level (map lv_audit r))
    end.

  (** An Open report has an assumption with no evidence at all: level 0. *)
  Definition cert_level (c : Cert den_audit) : option nat :=
    match cert_final c with Open _ => Some 0 | _ => refine_level (cert_ext c) end.

  (** Computed levels, against §4:
      - spec core: no refinement left: the 规约层 row;
      - contract by finite tests: L2 (§4 "profile 模型加有限实测");
      - nginx request line: L4 (后端 nginx：L4（解析器）);
      - llhttp: L3 (X → Node.js: L3 后端);
      - nginx → HAProxy on the written bytes, default configuration: L3
        (the writer is L4 via the bridge; the HAProxy back end is L3);
      - nginx (with proxy_set_header) → Envoy: L1 (§4 says L1–L2: the
        Envoy class has tests (L2), the writer with a proxy_set_header
        list is L1; the lowest is L1);
      - Go: Open with no evidence for 200 (level 0); L1 once source
        reading is registered as SHuman evidence (§4 grades source
        reading L1);
      - SD on nginx: L4 (§4 "L4（nginx 判定与写出器）"). *)
  Theorem reconcile_levels :
    map cert_level [cert_spec_sound; cert_req_unique; cert_contract; cert_ngx_real; cert_ll_real;
                    cert_pair_c; cert_back; cert_env; cert_go_read; cert_sd]
    = [None; None; Some 2; Some 4; Some 3; Some 3; Some 1; Some 1; Some 1; Some 4].
  Proof. reflexivity. Qed.

  (** Where the report says more than the level: the L3 of nginx →
      HAProxy also rests on SHuman ids the level does not show (the target
      352, the bridge premises 332, the default configuration 333), and
      on the HAProxy transcription 336. *)
  Theorem reconcile_pair_detail :
    cert_level cert_pair_c = Some 3 /\
    cr_human (creport src_audit cert_pair_c) = [352; 332; 333; 336] /\
    filter (is_kind kind_audit KEnv) (cert_ext cert_pair_c) = [352; 333].
  Proof. repeat split. Qed.

  (** Go: the documented L1 counts source reading as evidence; without it
      registered, the report is Open on the Go refinement. *)
  Theorem reconcile_go :
    cert_final cert_go = Open [200] /\ cert_level cert_go = Some 0 /\
    cert_final cert_go_read = ConditionalOn [200; 101; 102] /\ cert_level cert_go_read = Some 1 /\
    cr_human (creport src_audit cert_go_read) = [200; 101; 102].
  Proof. repeat split. Qed.

  (** Envoy: the documented L1–L2 is a range; the report gives the exact
      residual: the Envoy class (STool, L2) and the writer with a
      proxy_set_header list (SHuman, L1). *)
  Theorem reconcile_envoy :
    cert_level cert_env = Some 1 /\
    map lv_audit (filter (is_kind kind_audit KRefine) (cert_ext cert_env)) = [2; 1] /\
    cr_tool (creport src_audit cert_env) = [100] /\ cr_human (creport src_audit cert_env) = [101; 102].
  Proof. repeat split. Qed.

  (** Three levels that a single number hides: nginx request line and
      llhttp both rest on one refinement id, at different levels and from
      different sources; the pair claim rests on both kinds. *)
  Theorem reconcile_sources :
    cr_tool (creport src_audit cert_ngx_real) <> [] /\ cr_human (creport src_audit cert_ngx_real) = [352] /\
    cr_tool (creport src_audit cert_ll_real) = [] /\ cr_human (creport src_audit cert_ll_real) = [327].
  Proof. repeat split; discriminate. Qed.

  (* ================================================================ *)
  (** ** PF70: integrated audit *)

  (** Layer codes: 1 RFC core, 2 Profile, 3 function model, 4
      implementation proof, 5 composition, 6 SD. *)
  Definition audit_summary : list (nat * nat * CReport) :=
    [(1, 300, creport src_audit cert_spec_sound);
     (1, 301, creport src_audit cert_req_unique);
     (1, 305, creport src_audit cert_adeq_spec);
     (2, 310, creport src_audit cert_contract);
     (2, 312, creport src_audit cert_hybrid);
     (3, 321, creport src_audit cert_ngx_real);
     (3, 326, creport src_audit cert_ll_real);
     (4, 335, creport src_audit cert_pair_c);
     (5, 140, creport src_audit cert_back);
     (5, 130, creport src_audit cert_env);
     (5, 230, creport src_audit cert_go);
     (6, 340, creport src_audit cert_sd);
     (6, 345, creport src_audit cert_adeq_sd)].

  Definition summary_line (e : nat * nat * CReport) : nat * nat * Final * list nat * list nat * list nat :=
    let '(l, k, r) := e in (l, k, cr_final r, cr_rocq r, cr_tool r, cr_human r).

  Theorem audit_summary_values :
    map summary_line audit_summary =
    [(1, 300, Full, [], [], []);
     (1, 301, Full, [], [], []);
     (1, 305, ConditionalOn [303; 304], [], [303], [304]);
     (2, 310, ConditionalOn [311], [], [311], []);
     (2, 312, Full, [], [], []);
     (3, 321, ConditionalOn [322; 350; 351; 352], [], [322; 350; 351], [352]);
     (3, 326, ConditionalOn [327], [], [], [327]);
     (4, 335, ConditionalOn [331; 350; 351; 352; 353; 332; 333; 336; 337], [], [331; 350; 351; 353; 337],
        [352; 332; 333; 336]);
     (5, 140, ConditionalOn [101; 102; 100], [], [100], [101; 102]);
     (5, 130, ConditionalOn [100; 101; 102], [], [100], [101; 102]);
     (5, 230, Open [200], [], [], [101; 102]);
     (6, 340, ConditionalOn [341; 342; 343; 344], [], [341; 342; 343; 344], []);
     (6, 345, Open [348], [], [], [347])].
  Proof. reflexivity. Qed.

  (** Every audited base is source-coherent: its Checked entries are Rocq
      proofs of this build, its External entries are not; so no External
      id is listed under SRocq. *)
  Theorem audit_sources_coherent :
    Forall (fun c : Cert den_audit => SourceCoherent src_audit (ce_base c))
      [cert_spec_sound; cert_req_unique; cert_adeq_spec; cert_contract; cert_hybrid; cert_ngx_real;
       cert_ll_real; cert_pair_c; cert_back; cert_env; cert_go; cert_go_read; cert_sd; cert_adeq_sd].
  Proof. repeat constructor; apply src_coherentb_spec; reflexivity. Qed.

  Corollary audit_no_rocq_external :
    Forall (fun c : Cert den_audit => by_source src_audit SRocq (cert_ext c) = [])
      [cert_spec_sound; cert_req_unique; cert_adeq_spec; cert_contract; cert_hybrid; cert_ngx_real;
       cert_ll_real; cert_pair_c; cert_back; cert_env; cert_go; cert_go_read; cert_sd; cert_adeq_sd].
  Proof. repeat constructor; apply coherent_no_rocq_external; apply src_coherentb_spec; reflexivity. Qed.

  (* ================================================================ *)
  (** ** PF-VIII (PF71–PF80) in the audit

      The PA-II registration above is kept unchanged; the theorems above
      state its values.  This part adds the PF71–PF74 dimensions
      ([PFEvidence]) and the PF80 trusted base ([PFUnify]) on top of it.

      New ids (PF71, PF72), each the level the existing evidence actually
      supports, Established, kind KRefine, source STool:
      - 314 (SScoped): the contract of the real parser on the
        differential-test domain [TestDom] (what the tests behind 311
        show);
      - 323 (SObs): the real request-line function and the model agree on
        what [BridgeReqLine.reqline_bridge] compares: outcome, method
        bytes, version code, bytes consumed, host ([rl_obs]);
      - 328 (SScoped): llhttp agrees with the model on the inputs of the
        reproduced deviations [LlTests];
      - 338 (SScoped): the real HAProxy back end agrees with
        [ReqFwd.be_hap] on the differential-test corpus [HapTests].
      The pointwise relations 322, 327, 336 stay as they were and become
      Assumed.  324 is the request-line claim restated at the observation
      level ([claim_ngx_obs]), which needs only 323. *)

  Variable TestDom : Bytes.bytes -> bool.
  Variable LlTests : Llhttp.lx -> Bytes.bytes -> Prop.
  Variable HapTests : Bytes.bytes -> Prop.

  Inductive RLObs := ROk (m : Bytes.bytes) (ver : nat) (restlen : nat) (host : option Bytes.bytes) | RErr | RMore.

  Definition rl_obs (r : NgxReqLine.lres) : RLObs :=
    match r with
    | NgxReqLine.LDone (m, t, (maj, mi)) x' => ROk m (maj * 1000 + mi) (length x') (NgxReq.rl_host m t)
    | NgxReqLine.LErr => RErr
    | NgxReqLine.LMore => RMore
    end.

  Definition den_v2 : Den := fun h =>
    if Nat.eqb h 314 then ImplContract.Contract TestDom I_real b_real
    else if Nat.eqb h 323 then (AxVST -> ClightOK -> ArchOK -> FunObsEq rl_obs real_reqline NgxReqLine.ngx_reqline)
    else if Nat.eqb h 328 then (forall s x, LlTests s x -> real_ll s x = Llhttp.ll_headers s x)
    else if Nat.eqb h 338 then (forall y, HapTests y -> be_real_hap y = ReqFwd.be_hap y)
    else den_audit h.

  Definition kind_v2 : Kinds := fun h =>
    if existsb (Nat.eqb h) [314; 323; 328; 338] then KRefine else kind_audit h.

  (** 322 (the pointwise reading of the C function) is accepted by hand,
      not shown by the VST work: SHuman.  The new evidence ids are STool. *)
  Definition src_v2 : Sources := fun h =>
    if Nat.eqb h 322 then SHuman
    else if existsb (Nat.eqb h) [314; 323; 328; 338] then STool
    else src_audit h.

  (** PF71: the status of each External id.  Supported: evidence about the
      id's own proposition that falls short of it (finite tests of a
      universal contract or class membership, source reading, a
      requirement or literature audit).  Assumed: accepted without
      evidence of its own (logical axioms, semantics, platform,
      configuration, bridge premises, and the pointwise relations whose
      evidence is now registered at its own level under 323, 328, 338).
      Established: the rest (proofs, checked tests at their scope). *)
  Definition est_audit : Statuses := fun h =>
    if existsb (Nat.eqb h) [311; 100; 101; 200; 303; 304; 347] then Supported
    else if existsb (Nat.eqb h) [322; 327; 336; 350; 351; 352; 353; 332; 333; 102] then Assumed
    else Established.

  (** What the evidence of each id shows: for an Established id, the id
      itself; for 311, the contract on the test domain; nothing for the
      others. *)
  Definition evp_audit : nat -> Prop := fun h =>
    if Nat.eqb h 311 then ImplContract.Contract TestDom I_real b_real
    else match est_audit h with Established => den_v2 h | _ => True end.

  (** PF72: the strength each refinement id asserts. *)
  Definition str_audit : Strengths := fun h =>
    if existsb (Nat.eqb h) [322; 327; 336; 331; 351] then SFull
    else if Nat.eqb h 323 then SObs
    else if existsb (Nat.eqb h) [314; 328; 338; 337] then SScoped
    else SRefine.

  Theorem evp_adequate : EvAdequate den_v2 est_audit evp_audit.
  Proof.
    intros h E Hp. unfold evp_audit in Hp. destruct (Nat.eqb h 311) eqn:H3.
    - apply Nat.eqb_eq in H3. subst h. discriminate E.
    - rewrite E in Hp. exact Hp.
  Qed.

  (** The same registry is adequate for the PA-II interpretation: the new
      ids are [True] there. *)
  Theorem evp_adequate_v1 : EvAdequate den_audit est_audit evp_audit.
  Proof.
    intros h E Hp. pose proof (evp_adequate h E Hp) as H. unfold den_v2 in H.
    destruct (Nat.eqb h 314) eqn:K1; [apply Nat.eqb_eq in K1; subst; exact Logic.I|].
    destruct (Nat.eqb h 323) eqn:K2; [apply Nat.eqb_eq in K2; subst; exact Logic.I|].
    destruct (Nat.eqb h 328) eqn:K3; [apply Nat.eqb_eq in K3; subst; exact Logic.I|].
    destruct (Nat.eqb h 338) eqn:K4; [apply Nat.eqb_eq in K4; subst; exact Logic.I|].
    exact H.
  Qed.

  (* ---------------------------------------------------------------- *)
  (** *** PF71: evidence adequacy (PF-F08) *)

  Definition one_test (x : Bytes.bytes) : bool := match x with [] => true | _ => false end.

  (** The gap of 311 on a real parser: the lenient reference parser
      passes a contract test on the one input [] (it asks for more
      bytes), yet fails the contract on all inputs
      ([ImplContract.contract_invalidated]). *)
  Theorem audit_finite_contract_gap :
    ImplContract.Contract one_test (Exec.spec Spec.lenient) Spec.strict /\
    ~ ImplContract.Contract ImplContract.all_inputs (Exec.spec Spec.lenient) Spec.strict.
  Proof.
    split; [|exact (proj1 (proj2 ImplContract.contract_invalidated))].
    exists (fun _ => Spec.strict). split.
    - intros x r rest c Dx Ex. destruct x; [vm_compute in Ex; discriminate Ex|discriminate Dx].
    - intros x _ i _ H. exact H.
  Qed.

  (** 311 is Supported: the contract report is flagged, 311 is still to
      be assumed, and the universal contract gives the tested one, not
      conversely. *)
  Theorem audit_contract_supported :
    est_audit 311 = Supported /\
    fr_flag (freport kind_v2 src_v2 est_audit str_audit cert_contract None) = true /\
    trusted est_audit (cert_ext cert_contract) = [311] /\
    (ImplContract.Contract ImplContract.all_inputs I_real b_real -> den_v2 314) /\
    evp_audit 311 = den_v2 314.
  Proof.
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [|reflexivity]]]].
    intros H. apply (ImplContract.contract_domain ImplContract.all_inputs TestDom); [reflexivity|exact H].
  Qed.

  (** Soundness with statuses: the contract claim needs 311 itself; the
      test evidence (314) is not enough. *)
  Theorem audit_contract_status :
    (den_audit 311 -> Holds claim_contract) /\ trusted est_audit [311] = [311].
  Proof.
    split; [|reflexivity]. intros H.
    apply (cert_status_sound cert_contract [311] est_audit evp_audit eq_refl).
    - no_checked.
    - exact evp_adequate_v1.
    - intros h [<-|[]] E. discriminate E.
    - intros h [<-|[]]. exact H.
  Qed.

  (* ---------------------------------------------------------------- *)
  (** *** PF72: refinement strength (PF-F09) *)

  Definition RLSpec (x : Bytes.bytes) (r : NgxReqLine.lres) : Prop :=
    forall rl x', r = NgxReqLine.LDone rl x' <-> NgxReqLine.NgxRL x rl x'.

  (** The real output looks, on what the bridge compares, like an output
      that is exactly the deviation grammar's. *)
  Definition ReqlineObsGoal (f : Bytes.bytes -> NgxReqLine.lres) (x : Bytes.bytes) : Prop :=
    exists r, rl_obs (f x) = rl_obs r /\ RLSpec x r.

  Definition claim_ngx_obs : Claim :=
    mkClaim Bytes.bytes (full_scope _) (ReqlineObsGoal real_reqline) [320; 323; 350; 351; 352] 324.

  (** Proved by [NgxReqLine.ngx_reqline_refines] (through 320) and
      [PFEvidence.obs_goal_transfer]: the goal factors through [rl_obs]. *)
  Theorem ngx_obs_valid : Valid den_v2 claim_ngx_obs.
  Proof.
    intros H x _.
    pose proof (H 320 (in1 _ _) : Holds claim_ngx_model) as Hm.
    pose proof ((H 323 (in2 _ _ _) : AxVST -> ClightOK -> ArchOK -> FunObsEq rl_obs real_reqline NgxReqLine.ngx_reqline)
                 (H 350 (in3 _ _ _ _)) (H 351 (in4 _ _ _ _ _)) (H 352 (in5 _ _ _ _ _ _))) as Eo.
    apply (obs_goal_transfer Bytes.bytes NgxReqLine.lres rl_obs real_reqline NgxReqLine.ngx_reqline
             (fun x y => exists r, rl_obs y = rl_obs r /\ RLSpec x r) Eo).
    - exists (fun x z => exists r, z = rl_obs r /\ RLSpec x r). intros x0 y. apply iff_refl.
    - intros x0. exists (NgxReqLine.ngx_reqline x0). split; [reflexivity|]. exact (Hm x0 (full_in x0)).
  Qed.

  Theorem ngx_model_valid2 : Valid den_v2 claim_ngx_model.
  Proof. intros _ x _. exact (NgxReqLine.ngx_reqline_refines x). Qed.

  Theorem ngx_model_coherent2 : Coherent den_v2 claim_ngx_model.
  Proof. split; intros H; exact H. Qed.

  Definition step_ngx_model2 : Step den_v2 := mkStep den_v2 claim_ngx_model ngx_model_valid2 ngx_model_coherent2.

  Definition cert_ngx_obs : Cert den_v2 :=
    mkCert den_v2 claim_ngx_obs [E 323; E 350; E 351; E 352] [step_ngx_model2] ngx_obs_valid
      (basicb_spec [E 323; E 350; E 351; E 352] eq_refl)
      (vhb_spec den_v2 [E 323; E 350; E 351; E 352] [step_ngx_model2] eq_refl)
      [[]] (Forall_cons _ (full_in _) (Forall_nil _)).

  (** The pointwise reading 322 gives the observation reading 323
      ([PFEvidence.str_le_sound]: SObs below SFull); not conversely in
      general ([PFEvidence.obs_not_full]). *)
  Theorem reqline_full_obs : den_audit 322 -> den_v2 323.
  Proof.
    intros H Ax Cl Ar. apply (proj2 (funobs_obs _ _ _ _ _)).
    apply (str_le_sound _ _ rl_obs (fun _ => True) SObs SFull); [reflexivity|].
    apply funeq_sem. exact (H Ax Cl Ar).
  Qed.

  (** PF72: what each pointwise refinement id rests on now: Assumed at
      full strength, with the evidence registered at its own level. *)
  Theorem audit_refine_registry :
    map (fun h => (h, est_audit h, str_audit h, src_v2 h)) [322; 323; 327; 328; 336; 337; 338; 311; 314] =
    [(322, Assumed, SFull, SHuman); (323, Established, SObs, STool);
     (327, Assumed, SFull, SHuman); (328, Established, SScoped, STool);
     (336, Assumed, SFull, SHuman); (337, Established, SScoped, STool); (338, Established, SScoped, STool);
     (311, Supported, SRefine, STool); (314, Established, SScoped, STool)].
  Proof. reflexivity. Qed.

  (** The full claim rests on Assumed 322; the restated claim rests on
      Established 323 and the VST trusted base. *)
  Theorem audit_ngx_restated :
    cert_final cert_ngx_obs = ConditionalOn [323; 350; 351; 352] /\
    trusted est_audit (cert_ext cert_ngx_obs) = [350; 351; 352] /\
    trusted est_audit (cert_ext cert_ngx_real) = [322; 350; 351; 352] /\
    (HypsHold den_v2 [350; 351; 352] -> den_v2 323 -> Holds claim_ngx_obs).
  Proof.
    split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
    intros H H3. apply (cert_status_sound cert_ngx_obs _ est_audit evp_audit eq_refl).
    - no_checked.
    - exact evp_adequate.
    - intros h Hh E0. destruct Hh as [<-|Hh]; [exact H3|].
      repeat (destruct Hh as [<-|Hh]; [discriminate E0|]). destruct Hh.
    - intros h Hh. apply H. exact Hh.
  Qed.

  (* ---------------------------------------------------------------- *)
  (** *** PF73: non-vacuity status (PF-F10) *)

  (** No emptiness proof is registered for any audited claim; the
      certificates that carry a witness are Witnessed, the two SD
      certificates are NVUnknown (not ProvenEmpty). *)
  Theorem audit_sd_nv :
    nv_of cert_sd None = NVUnknown /\ nv_of cert_adeq_sd None = NVUnknown /\
    cert_nonvac cert_sd = false /\ nv_of cert_pair_c None = Witnessed.
  Proof. repeat split. Qed.

  (* ---------------------------------------------------------------- *)
  (** *** PF74, PF77: the regenerated reports *)

  Definition fr {d} (c : Cert d) : FReport := freport kind_v2 src_v2 est_audit str_audit c None.

  (** The thirteen PA-II reports, regenerated, and the restated
      request-line claim 324. *)
  Definition audit_summary_v2 : list (nat * nat * FReport) :=
    [(1, 300, fr cert_spec_sound);
     (1, 301, fr cert_req_unique);
     (1, 305, fr cert_adeq_spec);
     (2, 310, fr cert_contract);
     (2, 312, fr cert_hybrid);
     (3, 321, fr cert_ngx_real);
     (3, 326, fr cert_ll_real);
     (4, 335, fr cert_pair_c);
     (5, 140, fr cert_back);
     (5, 130, fr cert_env);
     (5, 230, fr cert_go);
     (6, 340, fr cert_sd);
     (6, 345, fr cert_adeq_sd);
     (3, 324, fr cert_ngx_obs)].

  Definition summary_v2_line (e : nat * nat * FReport) :=
    let '(l, k, r) := e in (l, k, fr_final r, fr_established r, fr_assumed r, fr_supported r, fr_nonvac r, fr_flag r).

  (** Every audited base is coherent with the status registry (no
      External entry is OpenS) and with the v2 sources. *)
  Theorem audit_v2_coherent :
    Forall (fun c : Cert den_audit => RegCoherent (ce_base c) est_audit /\ SourceCoherent src_v2 (ce_base c))
      [cert_spec_sound; cert_req_unique; cert_adeq_spec; cert_contract; cert_hybrid; cert_ngx_real;
       cert_ll_real; cert_pair_c; cert_back; cert_env; cert_go; cert_go_read; cert_sd; cert_adeq_sd] /\
    RegCoherent (ce_base cert_ngx_obs) est_audit /\ SourceCoherent src_v2 (ce_base cert_ngx_obs).
  Proof.
    split; [repeat constructor|split]; try apply reg_coherentb_spec; try apply src_coherentb_spec; reflexivity.
  Qed.

  (** PF74, PF77: the regenerated summary.  Columns: layer, claim, final
      (unchanged type), Established, Assumed, Supported External ids,
      non-vacuity status, flag "rests on supported-not-established". *)
  Theorem audit_summary_v2_values :
    map summary_v2_line audit_summary_v2 =
    [(1, 300, Full, [], [], [], Witnessed, false);
     (1, 301, Full, [], [], [], Witnessed, false);
     (1, 305, ConditionalOn [303; 304], [], [], [303; 304], Witnessed, true);
     (2, 310, ConditionalOn [311], [], [], [311], Witnessed, true);
     (2, 312, Full, [], [], [], Witnessed, false);
     (3, 321, ConditionalOn [322; 350; 351; 352], [], [322; 350; 351; 352], [], Witnessed, false);
     (3, 326, ConditionalOn [327], [], [327], [], Witnessed, false);
     (4, 335, ConditionalOn [331; 350; 351; 352; 353; 332; 333; 336; 337], [331; 337],
        [350; 351; 352; 353; 332; 333; 336], [], Witnessed, false);
     (5, 140, ConditionalOn [101; 102; 100], [], [102], [101; 100], Witnessed, true);
     (5, 130, ConditionalOn [100; 101; 102], [], [102], [100; 101], Witnessed, true);
     (5, 230, Open [200], [], [102], [101], Witnessed, true);
     (6, 340, ConditionalOn [341; 342; 343; 344], [341; 342; 343; 344], [], [], NVUnknown, false);
     (6, 345, Open [348], [], [], [347], NVUnknown, true);
     (3, 324, ConditionalOn [323; 350; 351; 352], [323], [350; 351; 352], [], Witnessed, false)].
  Proof. reflexivity. Qed.

  (** The strength column: the refinement ids each report rests on or
      leaves open. *)
  Theorem audit_strength_values :
    map (fun e => fr_refine (snd e)) audit_summary_v2 =
    [[]; []; []; [(311, SRefine)]; []; [(322, SFull); (351, SFull)]; [(327, SFull)];
     [(331, SFull); (351, SFull); (353, SRefine); (336, SFull); (337, SScoped)];
     [(101, SRefine); (100, SRefine)]; [(100, SRefine); (101, SRefine)]; [(200, SRefine); (101, SRefine)];
     [(341, SRefine); (342, SRefine); (343, SRefine)]; []; [(323, SObs); (351, SFull)]].
  Proof. reflexivity. Qed.

  Definition ext_v1 : list nat := nodup Nat.eq_dec (flat_map (fun e => cr_external (snd e)) audit_summary).
  Definition not_established_v2 : list nat :=
    nodup Nat.eq_dec (flat_map (fun e => fr_assumed (snd e) ++ fr_supported (snd e)) (firstn 13 audit_summary_v2)).

  (** PF77: the difference from PA-II.  On the same thirteen claims:
      every final and every External list is the same; the External ids
      that PA-II counted as evidence without a status and that are not
      Established are [not_established_v2]; six reports are flagged; the
      two reports without a witness are NVUnknown; only 322 changes
      source. *)
  Theorem audit_v2_diff :
    map (fun e => fr_final (snd e)) (firstn 13 audit_summary_v2) = map (fun e => cr_final (snd e)) audit_summary /\
    map (fun e => fr_external (snd e)) (firstn 13 audit_summary_v2) = map (fun e => cr_external (snd e)) audit_summary /\
    not_established_v2 = [303; 304; 311; 322; 327; 350; 351; 352; 353; 332; 333; 336; 100; 102; 101; 347] /\
    filter (fun h => estatus_eqb (est_audit h) Established) ext_v1 = [331; 337; 341; 342; 343; 344] /\
    map (fun e => snd (fst e)) (filter (fun e => fr_flag (snd e)) audit_summary_v2) = [305; 310; 140; 130; 230; 345] /\
    map (fun e => snd (fst e)) (filter (fun e => match fr_nonvac (snd e) with NVUnknown => true | _ => false end)
                                  audit_summary_v2) = [340; 345] /\
    map (fun e => snd (fst e)) (filter (fun e => negb (cr_nonvac (snd e))) audit_summary) = [340; 345] /\
    filter (fun h => negb (source_eqb (src_v2 h) (src_audit h))) ext_v1 = [322].
  Proof. repeat split. Qed.

  (* ---------------------------------------------------------------- *)
  (** *** PF78: the premises left, by trusted-base dimension *)

  (** The ids of a report that are not established: residual, Assumed,
      Supported (on a coherent registry this is [PFUnify.open_ids]). *)
  Definition fr_open (r : FReport) : list nat := fr_remaining r ++ fr_assumed r ++ fr_supported r.

  Definition open_in_dim (d : Dim) : list nat :=
    nodup Nat.eq_dec (flat_map (fun e => filter (fun h => dim_eqb (dim_of_kind (kind_v2 h)) d) (fr_open (snd e)))
                        audit_summary_v2).

  Theorem fr_open_ids {d} (c : Cert d) h :
    RegCoherent (ce_base c) est_audit -> In h (fr_open (fr c)) <-> In h (open_ids est_audit c).
  Proof.
    intros Hc. unfold fr_open, open_ids. rewrite !in_app_iff.
    pose proof (freport_trusted_exact kind_v2 src_v2 est_audit str_audit c None h Hc) as T. simpl in T.
    unfold fr. simpl. rewrite <- T. tauto.
  Qed.

  (** Per claim. *)
  Theorem audit_open_per_claim :
    map (fun e => (snd (fst e), fr_open (snd e))) audit_summary_v2 =
    [(300, []); (301, []); (305, [303; 304]); (310, [311]); (312, []); (321, [322; 350; 351; 352]);
     (326, [327]); (335, [350; 351; 352; 353; 332; 333; 336]); (140, [102; 101; 100]); (130, [102; 100; 101]);
     (230, [200; 102; 101]); (340, []); (345, [348; 347]); (324, [350; 351; 352])].
  Proof. reflexivity. Qed.

  (** By dimension (adequacy has no ids: see [audit_five_values]), each
      id with its status (OpenS for the residual) and source. *)
  Theorem audit_open_by_dim :
    map (fun d => (d, open_in_dim d)) [DLogic; DRefine; DEvidence; DDeploy] =
    [(DLogic, [350]);
     (DRefine, [311; 322; 327; 353; 336; 100; 200; 101; 351]);
     (DEvidence, [303; 304; 332; 348; 347]);
     (DDeploy, [333; 102; 352])] /\
    map (fun h => (h, est_audit h, src_v2 h)) [350; 311; 322; 327; 353; 336; 100; 200; 101; 351; 303; 304; 332; 347; 333; 102; 352] =
    [(350, Assumed, STool); (311, Supported, STool); (322, Assumed, SHuman); (327, Assumed, SHuman);
     (353, Assumed, STool); (336, Assumed, SHuman); (100, Supported, STool); (200, Supported, SHuman);
     (101, Supported, SHuman); (351, Assumed, STool); (303, Supported, STool); (304, Supported, SHuman);
     (332, Assumed, SHuman); (347, Supported, SHuman); (333, Assumed, SHuman); (102, Assumed, SHuman);
     (352, Assumed, SHuman)] /\
    cert_final cert_adeq_sd = Open [348] /\ cert_final cert_go = Open [200].
  Proof. repeat split. Qed.

  (* ---------------------------------------------------------------- *)
  (** *** PF80: the five dimensions of each audited certificate *)

  (** Logic, adequacy, refinement (with strength), external evidence,
      deployment.  Adequacy is [None] when no adequacy certificate is
      registered for the claim, [Some b] for the spec core (with
      [cert_adeq_spec]) and SD (with [cert_adeq_sd]). *)
  Definition five {d} (c : Cert d) (adq : option bool) : bool * option bool * bool * bool * bool :=
    (dim_closedb kind_v2 est_audit c DLogic, adq,
     dim_closedb kind_v2 est_audit c DRefine && refine_strongb kind_v2 str_audit str_audit c,
     dim_closedb kind_v2 est_audit c DEvidence, dim_closedb kind_v2 est_audit c DDeploy).

  Definition adq_of {d} (a : Cert d) : option bool :=
    Some (match open_ids est_audit a with [] => true | _ => false end).

  Definition audit_five : list (nat * (bool * option bool * bool * bool * bool)) :=
    [(300, five cert_spec_sound (adq_of cert_adeq_spec));
     (301, five cert_req_unique None);
     (305, five cert_adeq_spec None);
     (310, five cert_contract None);
     (312, five cert_hybrid None);
     (321, five cert_ngx_real None);
     (326, five cert_ll_real None);
     (335, five cert_pair_c None);
     (140, five cert_back None);
     (130, five cert_env None);
     (230, five cert_go None);
     (340, five cert_sd (adq_of cert_adeq_sd));
     (345, five cert_adeq_sd None);
     (324, five cert_ngx_obs None)].

  Theorem audit_five_values : audit_five =
    [(300, (true, Some false, true, true, true));
     (301, (true, None, true, true, true));
     (305, (true, None, true, false, true));
     (310, (true, None, false, true, true));
     (312, (true, None, true, true, true));
     (321, (false, None, false, true, false));
     (326, (true, None, false, true, true));
     (335, (false, None, false, false, false));
     (140, (true, None, false, true, false));
     (130, (true, None, false, true, false));
     (230, (true, None, false, true, false));
     (340, (true, Some false, true, true, true));
     (345, (true, None, true, false, true));
     (324, (false, None, false, true, false))].
  Proof. reflexivity. Qed.

  (** The spec core has its four id dimensions closed; its adequacy
      certificate is not (303, 304 Supported), so
      [PFUnify.five_closed_intended] does not apply.  With adequacy
      established it would give the intended property. *)
  Theorem audit_spec_five :
    (forall dm, dm <> DAdequacy ->
       Closed5 kind_v2 est_audit str_audit str_audit cert_spec_sound cert_adeq_spec RFCPermits dm) /\
    ~ Closed5 kind_v2 est_audit str_audit str_audit cert_spec_sound cert_adeq_spec RFCPermits DAdequacy /\
    open_ids est_audit cert_adeq_spec = [303; 304].
  Proof.
    split; [|split; [|reflexivity]].
    - intros dm Hd. destruct dm; try congruence; cbv [Closed5];
        first [ apply dim_closedb_spec; reflexivity
              | split; [apply dim_closedb_spec; reflexivity|apply refine_strongb_spec; reflexivity] ].
    - intros [_ X]. discriminate X.
  Qed.

End Audit.
