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
    unproved alignment parameter and function specifications, KRefine). *)

From Stdlib Require Import List Arith Bool.
From FvHttp Require Import PFAssure PFCert.
From FvHttp Require Bytes Spec SpRun Exec Main Ambiguity Coverage ImplContract ProfileRefine ContractEvidence
  HapReqLine NgxReqLine Llhttp LlhttpHeaders ReqFwd Pair ReqFwdSp CompStream CompTrace SDH1 SDMsg SDSpec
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

End Audit.
