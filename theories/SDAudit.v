(** * SD153-SD159 (file SDAudit): adequacy of the definitions

    The audit itself (SD151, SD152, SD157, SD160) is in
    docs/smuggling-audit-v18.md; this file holds what it proves.

    SD153 (SD-R59), the source decodings are functions: [dec2_unique],
    [dec3_unique].  [epol_unique_source]: so [EPol] fixes the decoded
    source request.

    SD154 (SD-R58), a minimal field requirement stated apart from any
    hop: [Kreq] keeps every name but the ones RFC 9110 lets an
    intermediary rewrite ([rfc_rewritable]: Host, the connection-specific
    fields of 9110 §7.6.1, the framing fields Content-Length and
    Transfer-Encoding, Via (§7.6.3), and Expect, a choice).  [kreq_ngx]:
    nginx keeps every required name.  [kreq_cover]: the composed scope
    [ngx_kept /\ k2 /\ k3] covers [Kreq] exactly when each hop's does, so
    the composition cannot lose a required name silently
    ([kreq_cover_fails]: one hop that drops a required name breaks it).
    [h2_required], [h3_required]: the SD150 runs meet the policy on
    [Kreq].

    SD155, [fnorm] against raw equality: [PreserveRaw] (field values equal
    as bytes).  [raw_preserve]: raw implies normalised.  [ngx_raw]:
    nginx's own hop preserves raw values.  [sim_not_raw]: the reader
    relation [req_sim] does not: two quoted strings that differ inside
    the quotes (where RFC 9110 §5.6.4 makes the spaces part of the
    value) are [req_sim] and [Preserve]d, not raw-equal.  So the
    normalisation in the end-to-end policy comes from the HTTP/1.1
    reader contracts, not from the intermediaries.

    SD156 (SD-R60), one interface for preservation and authorised
    change: a [HopSpec] is a scope [keep] and an authorisation [auth];
    [Conforms P a c := Preserve (keep P) a c /\ auth P a c];
    [conforms_seq]: two conforming hops compose into the sequential spec
    [seq P Q].  [ngx_conforms]: [NgxPolicy] conforms to [ngx_spec].
    [last_hop_auth]: after nginx's hop and a [req_sim] reader, the final
    request is HTTP/1.1, carries nginx's Host, no removed hop-by-hop
    field, no trailer.

    SD157, implications: [integrity_si]: [CommitSemIntegrity] on the last
    hop implies its structural integrity ([HopSI]).

    SD158, independence: [si_not_integrity] ([HopSI] without
    [CommitSemIntegrity]: no source), [integrity_not_exclusive]
    ([CommitSemIntegrity] without [E2EExclusive]: two final commits share
    a source).  With the earlier ones ([SDGeneric.si_not_exclusive],
    [exclusive_not_si], [si_not_complete], [SDTransStrong.coherence_not_cover],
    [coherence_not_once], [SDTransMulti.bridge_needs_exclusive],
    [SDSemPolicy.const_fwd_violates]) no property in the table of the
    audit follows from the others listed beside it.

    SD159 (SD-R61), request integrity and smuggling:
    - [BoundaryViolation H]: some reader message of hop [H] is owned by
      no writer message, or two reader messages claim the same writer
      message.  [h1_smuggling_boundary]: on an HTTP/1.1 hop this is the
      frozen K3 violation [MsgViolation] (with [SDGenericH1.h1_conservative]).
    - [RequestIntegrity]: boundary integrity and exclusivity of the last
      hop, [E2EExclusive], [CommitSemIntegrity].
    - [boundary_not_integrity]: a boundary violation is an integrity
      violation (smuggling is inside the integrity theory);
      [corruption_not_boundary]: a content violation with intact
      boundaries and sources is an integrity violation that is not a
      boundary violation (the inclusion is strict). *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDSyntax SDControls.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg H2Run H3Run SDSpec.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** SD153 *)
Theorem dec2_unique e r1 r2 : Dec2 e r1 -> Dec2 e r2 -> r1 = r2.
Proof. unfold Dec2. intros E1 E2. rewrite E1 in E2. injection E2 as <-. reflexivity. Qed.

Theorem dec3_unique reject e r1 r2 : Dec3 reject e r1 -> Dec3 reject e r2 -> r1 = r2.
Proof.
  intros (m & hs & ps & kept & mm & t & F & D & S & M & T & ->) (m' & hs' & ps' & kept' & mm' & t' & F' & D' & S' & M' & T' & ->).
  rewrite F in F'. injection F' as <-. rewrite D in D'. injection D' as <-. rewrite S in S'. injection S' as <- <-.
  rewrite M in M'. injection M' as <-. rewrite T in T'. injection T' as <-. reflexivity.
Qed.

Theorem epol_unique_source {E} (Dec : E -> request -> Prop) k e c :
  (forall r1 r2, Dec e r1 -> Dec e r2 -> r1 = r2) -> EPol Dec k e c -> exists rin, Dec e rin /\ Preserve k rin c /\
    forall r, Dec e r -> r = rin.
Proof. intros U (rin & D & P). exists rin. split; [exact D|]. split; [exact P|]. intros r Dr. exact (U r rin Dr D). Qed.

(** ** SD154 *)
Definition rfc_rewritable : list bytes :=
  map String.list_byte_of_string
    ["host"; "connection"; "proxy-connection"; "keep-alive"; "te"; "transfer-encoding"; "upgrade";
     "content-length"; "expect"; "via"].

Definition Kreq (nm : bytes) : bool := negb (existsb (bytes_eqb nm) rfc_rewritable).

Lemma existsb_incl (l l' : list bytes) nm :
  forallb (fun x => existsb (bytes_eqb x) l') l = true -> existsb (bytes_eqb nm) l = true -> existsb (bytes_eqb nm) l' = true.
Proof.
  intros A E. apply existsb_exists in E as (x & Ix & Ex). apply bytes_eqb_eq in Ex. subst x.
  rewrite forallb_forall in A. exact (A nm Ix).
Qed.

Theorem kreq_ngx nm : Kreq nm = true -> ngx_kept nm = true.
Proof.
  unfold Kreq, ngx_kept. intros H. destruct (existsb (bytes_eqb nm) ngx_req_hidden) eqn:E; [|reflexivity].
  rewrite (existsb_incl ngx_req_hidden rfc_rewritable nm ltac:(vm_compute; reflexivity) E) in H. discriminate H.
Qed.

Definition Covers (k : bytes -> bool) : Prop := forall nm, Kreq nm = true -> k nm = true.

Theorem kreq_cover k2 k3 : Covers (fun nm => ngx_kept nm && (k2 nm && k3 nm)) <-> Covers k2 /\ Covers k3.
Proof.
  split.
  - intros C. split; intros nm K; specialize (C nm K); apply andb_true_iff in C as [_ C]; apply andb_true_iff in C; tauto.
  - intros [C2 C3] nm K. rewrite (kreq_ngx nm K), (C2 nm K), (C3 nm K). reflexivity.
Qed.

Theorem kreq_cover_fails : exists k2, ~ Covers (fun nm => ngx_kept nm && (k2 nm && true)).
Proof.
  exists (fun nm => negb (bytes_eqb nm (String.list_byte_of_string "content-type"))). intros C.
  specialize (C (String.list_byte_of_string "content-type") eq_refl). vm_compute in C. discriminate C.
Qed.

Theorem h2_required :
  let fw := ChainTrace.fwd_of H2Run.hostv_h2 true H2Run.part_h2 in
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false H2Run.hostv_h2 true H2Run.part_h2 Hpack.p_std H2Run.ch_ex
               ReqFwdSp.qw_bytes_sp (InstH1.spec_full_mr strict) in
  exists K h, ReachH _ (k0 hj (hinit Hpack.p_std)) (KStep hj Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (InstH1.spec_full_mr strict)) K h /\
    exists hx t3,
      let S := fst K in
      let A := h2A Hpack.p_std S (ghost _ (hinit Hpack.p_std) hl _ hk hx S) in
      let B2 := hop2 ReqFwdSp.qw_bytes_sp me_sp (snd K) t3 in
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      length (hr B2) = 2 /\ CommitSemIntegrity _ _ _ A B2 s (ca2 S) (nth_error (s_got _ _ _ (snd K))) (EPol Dec2 Kreq).
Proof.
  intros fw Stp. pose proof h2_joint_integrity_nonvacuous as N. cbv zeta in N.
  destruct N as (K & h & HK & _ & hx & t3 & _ & _ & L & _ & I). exists K, h. split; [exact HK|]. exists hx, t3.
  split; [exact L|]. exact (integrity_mono _ _ _ _ _ _ _ _ _ _ (fun a c => epol_mono Dec2 _ Kreq a c kreq_ngx) I).
Qed.

Theorem h3_required :
  let fw := ChainTrace.fwd_of H3Run.hostv3 true H3Run.part3 in
  let Stp3 := J3TS 100 false H3Run.reject3 H3Msg.p_h3 Qpack.q_impatient H3Run.sget3 1 H3Run.hostv3 true H3Run.part3
                ReqFwdSp.qw_bytes_sp (InstH1.spec_full_mr strict) in
  exists K h, ReachH _ (k0 g3 (g3init QpackH3.ex_t0)) (KStep g3 Stp3 gs2 fw ReqFwdSp.qw_bytes_sp qw_ok (InstH1.spec_full_mr strict)) K h /\
    exists t3,
      let X := fst K in
      let A := h3A X in let B2 := hop2 ReqFwdSp.qw_bytes_sp me_sp (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      length (hr B2) = 2 /\ CommitSemIntegrity _ _ _ A B2 s (ca3 X) (nth_error (s_got _ _ _ (snd K))) (EPol (Dec3 H3Run.reject3) Kreq).
Proof.
  intros fw Stp3. pose proof h3_joint_integrity_nonvacuous as N. cbv zeta in N.
  destruct N as (K & h & HK & _ & hx & t3 & _ & _ & L & _ & I). exists K, h. split; [exact HK|]. exists t3.
  split; [exact L|]. exact (integrity_mono _ _ _ _ _ _ _ _ _ _ (fun a c => epol_mono (Dec3 H3Run.reject3) _ Kreq a c kreq_ngx) I).
Qed.

(** ** SD155 *)
Definition PreserveRaw (keep : bytes -> bool) (a c : request) : Prop :=
  req_method c = req_method a /\ req_target c = req_target a /\ req_body c = req_body a /\
  forall nm, keep nm = true -> field_values nm (req_fields c) = field_values nm (req_fields a).

Theorem raw_preserve k a c : PreserveRaw k a c -> Preserve k a c.
Proof. intros (M & T & B & F). repeat split; auto. intros nm Hk. rewrite (F nm Hk). reflexivity. Qed.

Theorem ngx_raw hostv a c : NgxPolicy hostv a c -> PreserveRaw ngx_kept a c.
Proof. intros (M & T & B & F & _). repeat split; auto. Qed.

Definition q2 : request := mkRequest (String.list_byte_of_string "GET") (String.list_byte_of_string "/") (1, 1)
  [(String.list_byte_of_string "x", String.list_byte_of_string """a  b""")] [] [].
Definition q1 : request := mkRequest (String.list_byte_of_string "GET") (String.list_byte_of_string "/") (1, 1)
  [(String.list_byte_of_string "x", String.list_byte_of_string """a b""")] [] [].

Theorem sim_not_raw : req_sim q2 q1 /\ Preserve (fun _ => true) q2 q1 /\ ~ PreserveRaw (fun _ => true) q2 q1.
Proof.
  assert (S : req_sim q2 q1).
  { repeat split. constructor; [split; [reflexivity|vm_compute; reflexivity]|constructor]. constructor. }
  split; [exact S|]. split; [exact (sim_preserve _ _ _ S)|].
  intros (_ & _ & _ & F). specialize (F (String.list_byte_of_string "x") eq_refl). vm_compute in F. discriminate F.
Qed.

(** ** SD156 *)
Record HopSpec := { keep : bytes -> bool; auth : request -> request -> Prop }.

Definition Conforms (P : HopSpec) (a c : request) : Prop := Preserve (keep P) a c /\ auth P a c.

Definition seq (P Q : HopSpec) : HopSpec :=
  {| keep := fun nm => keep P nm && keep Q nm; auth := fun a c => exists b, auth P a b /\ auth Q b c |}.

Theorem conforms_seq P Q a b c : Conforms P a b -> Conforms Q b c -> Conforms (seq P Q) a c.
Proof. intros (P1 & A1) (P2 & A2). split; [exact (preserve_meet _ _ a b c P1 P2)|]. exists b. auto. Qed.

Definition NgxAuth (hostv : bytes) (rin rout : request) : Prop :=
  req_version rout = (1, 1) /\ field_values s_host (req_fields rout) = [hostv] /\
  ((field_values s_transfer_encoding (req_fields rout) = [s_chunked] /\ field_values s_content_length (req_fields rout) = []) \/
   (field_values s_transfer_encoding (req_fields rout) = [] /\
    field_values s_content_length (req_fields rout) = [H1Ser.dec (length (req_body rin))])) /\
  (forall nm, In nm ngx_removed -> field_values nm (req_fields rout) = []) /\ req_trailers rout = [].

Definition ngx_spec (hostv : bytes) : HopSpec := {| keep := ngx_kept; auth := NgxAuth hostv |}.
Definition sim_spec : HopSpec := {| keep := fun _ => true; auth := req_sim |}.

Theorem ngx_conforms hostv a c : NgxPolicy hostv a c -> Conforms (ngx_spec hostv) a c.
Proof. intros N. split; [exact (ngx_preserve _ _ _ N)|]. destruct N as (_ & _ & _ & _ & A). exact A. Qed.

Theorem sim_conforms a c : req_sim a c -> Conforms sim_spec a c.
Proof. intros S. split; [exact (sim_preserve _ _ _ S)|exact S]. Qed.

Theorem last_hop_auth hostv a b d : NgxPolicy hostv a b -> req_sim d b ->
  req_version d = (1, 1) /\ fnorm (field_values s_host (req_fields d)) = fnorm [hostv] /\
  (forall nm, In nm ngx_removed -> field_values nm (req_fields d) = []) /\ req_trailers d = [].
Proof.
  intros (_ & _ & _ & _ & V & Hh & _ & Rm & Tr) (_ & _ & Vd & F & _ & Ft).
  split; [congruence|]. split; [rewrite !fnorm_sq, (field_values_sim _ _ _ F), Hh; reflexivity|]. split.
  - intros nm I. pose proof (field_values_sim nm _ _ F) as E. rewrite (Rm nm I) in E.
    destruct (field_values nm (req_fields d)); [reflexivity|discriminate E].
  - rewrite Tr in Ft. inversion Ft. reflexivity.
Qed.

(** ** SD157 *)
Theorem integrity_si {UA CA CF} (H0 : hop UA) (Hn : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF) Pol :
  CommitSemIntegrity _ _ _ H0 Hn s c0 cf Pol -> HopSI Hn.
Proof.
  intros I m Im. destruct (In_nth_error _ _ Im) as (p & Ep).
  assert (Lp : p < length (hr Hn)) by (apply nth_error_Some; congruence).
  destruct (I p Lp) as (j & i & a & c & (m' & w & E & Iw & _ & Ow) & _). rewrite Ep in E. injection E as <-. eauto.
Qed.

(** ** SD158 *)
Definition fu (j : nat) (u : nat) : Prop := u = j.
Definition H0a : hop nat := Hop [WM 0 0 (fu 0)] [RM 0 (fu 0)].
Definition Hna : hop nat := Hop [WM 0 0 (fu 0); WM 1 1 (fu 1)] [RM 0 (fu 0); RM 1 (fu 1)].

Lemma own_hna p j : Own Hna p j <-> p = j /\ p < 2.
Proof.
  split.
  - intros (m & w & E & Iw & <- & [A _]). destruct p as [|[|p]]; cbn in E; [| |destruct p; discriminate E];
      injection E as <-; destruct Iw as [<-|[<-|[]]]; cbn in A; try discriminate A; auto.
  - intros (<- & L). destruct p as [|[|p]]; [| |lia].
    + exists (RM 0 (fu 0)), (WM 0 0 (fu 0)). repeat split; cbn; auto.
    + exists (RM 1 (fu 1)), (WM 1 1 (fu 1)). repeat split; cbn; auto.
Qed.

Theorem si_not_integrity :
  HopSI Hna /\ ~ CommitSemIntegrity _ _ _ H0a Hna (fun _ => None) (fun _ => Some tt) (fun _ => Some tt) (fun _ _ => True).
Proof.
  split.
  - intros m [<-|[<-|[]]]; [exists (WM 0 0 (fu 0))|exists (WM 1 1 (fu 1))]; split; cbn; auto; split; auto.
  - intros I. destruct (I 0 ltac:(cbn; lia)) as (j & i & _ & _ & _ & E & _). discriminate E.
Qed.

Theorem integrity_not_exclusive :
  CommitSemIntegrity _ _ _ H0a Hna (fun _ => Some 0) (fun _ => Some tt) (fun _ => Some tt) (fun _ _ => True) /\
  ~ E2EExclusive Hna (fun _ => Some 0).
Proof.
  split.
  - intros p Lp. cbn in Lp. exists p, 0, tt, tt. split; [apply own_hna; auto|]. split; [reflexivity|].
    split; [cbn; lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|].
    intros j' i' O E. apply own_hna in O as (<- & _). injection E as <-. auto.
  - intros X. assert (O0 : Origin Hna (fun _ => Some 0) (RM 0 (fu 0)) 0)
      by (exists (WM 0 0 (fu 0)); cbn; split; [auto|split; [split; auto|reflexivity]]).
    assert (O1 : Origin Hna (fun _ => Some 0) (RM 1 (fu 1)) 0)
      by (exists (WM 1 1 (fu 1)); cbn; split; [auto|split; [split; auto|reflexivity]]).
    pose proof (X 0 1 _ _ 0 eq_refl eq_refl O0 O1). discriminate.
Qed.

(** ** SD159 *)
Definition BoundaryViolation {U} (H : hop U) : Prop := ~ HopSI H \/ ~ Exclusive (hr H).

Definition RequestIntegrity {UA CA CF} (H0 : hop UA) (Hn : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF) Pol : Prop :=
  HopSI Hn /\ Exclusive (hr Hn) /\ E2EExclusive Hn s /\ CommitSemIntegrity _ _ _ H0 Hn s c0 cf Pol.

Theorem boundary_not_integrity {UA CA CF} (H0 : hop UA) (Hn : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF) Pol :
  BoundaryViolation Hn -> ~ RequestIntegrity H0 Hn s c0 cf Pol.
Proof. intros [N|N] (SI & X & _); contradiction. Qed.

Theorem corruption_not_boundary :
  ~ BoundaryViolation Hna /\
  E2EExclusive Hna (fun j => Some j) /\
  ~ RequestIntegrity H0a Hna (fun j => Some j) (fun _ => Some tt) (fun _ => Some tt) (fun _ _ => False).
Proof.
  assert (SI : HopSI Hna) by exact (proj1 si_not_integrity).
  assert (X : Exclusive (hr Hna)).
  { intros j k a b Ej Ek E. destruct j as [|[|j]], k as [|[|k]]; cbn in Ej, Ek; try discriminate;
      try (destruct j; discriminate); try (destruct k; discriminate);
      injection Ej as <-; injection Ek as <-; cbn in E; first [reflexivity|discriminate E]. }
  split; [intros [N|N]; contradiction|]. split.
  - intros k k' m m' i Ek Ek' (w & Iw & [A _] & S) (w' & Iw' & [A' _] & S').
    assert (w = w') as <- by (destruct Iw as [<-|[<-|[]]], Iw' as [<-|[<-|[]]]; cbn in S, S'; congruence).
    apply (X k k' m m' Ek Ek'). congruence.
  - intros (_ & _ & _ & I). destruct (I 0 ltac:(cbn; lia)) as (j & i & a & c & _ & _ & _ & _ & _ & F & _). exact F.
Qed.

Theorem h1_smuggling_boundary cs hs ce me gs : UWF cs hs -> DWF ce me gs -> InRange cs me ->
  (MsgViolation cs ce me <-> ~ HopSI (Hop (h1_w cs) (h1_r ce me))).
Proof.
  intros U D R. unfold HopSI. cbn [hw hr]. rewrite (h1_conservative cs hs ce me gs U D R).
  exact (SDSpec.smuggling_iff cs hs ce me gs U D R).
Qed.
