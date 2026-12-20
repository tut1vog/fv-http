(** * PS-II-B (PS26–PS29): adequacy audit of the obligations PS-II-A
      wrote for HTTP/1.1

    Protocol Security branch, phase PS-II-B ([docs/ps-v3.md]).  Applies
    [PSAdequacy] to [PSH1Conform].  No new protocol behaviour is
    modelled: [xctx] below is an audit annotation (which of the client's
    requests had a response arrive while it was being sent, and whether
    an explicit indication to the contrary came with it), not a semantics
    for bytes.

    - PS26 [r82_unrep]: on PS-II-A's behaviour carrier [xbeh], the
      trigger and the exception of RFC 9110 §7.5 (#82) are
      UNREPRESENTABLE: the same [xbeh] conforms under one annotation and
      not under another.
    - PS27 [ob82_box], [ob82_strong]: PS-II-A's [ob82] is exactly the
      necessity image of #82 -- the reading in which every request had a
      response during sending and none carried an indication to the
      contrary -- and is strictly stronger than #82.  Its possibility
      image is trivial ([r82_dia_true]).
      [expect_full_not_intrinsic_rfc82]: with #82 as the text states it,
      the Expect guarantee is not intrinsic even at MUST+SHOULD
      conformance on the same three-entry table, so
      [PSH1Conform.expect_intrinsic_full] rests on the strengthening.
      [expect_conditional_triggered]: it holds where #82's trigger fires
      on every request and no indication to the contrary comes.
      [expect_conditional_noreuse]: what the proof actually uses is
      weaker than [ob82] -- no reuse of a connection after a request was
      cut short ([noreuse_weaker]) -- and #82 does not imply it
      ([noreuse_not_from_rfc82]).  [sender_not_enough_rfc82]: the
      PS-II-A witness that the sender alone is not enough survives.
      [expect_not_should_robust]: the guarantee is not robust to every
      unconstrained reason predicate of [PSAdequacy.SysConfJ]; this does
      not show that some realistically valid SHOULD exception breaks
      it.
    - PS28 [ob100_alphabet]: [ob100] is #100 (RFC 9112 §9.3) on the
      server-action alphabet: read the content, or close.  It also bans
      skipping on requests with no content, where #100 says nothing; on
      those the skip reads exactly like [SFinalRead]
      ([skip_nocontent], [skip_none]), so the extra ban is not
      observable at the back end.
    - PS29 [must_framing_if_bridge], [must_framing_if_covered],
      [bridge_needed]: the PS-I framing result reaches a set of readers
      meant to be "MUST-conformant" exactly through an inclusion in
      [RfcReader] (or in [Covered]); the inclusion is not automatic,
      since adding one reader outside it breaks the property.
      [allowed_rejects_ungrammatical]: [Allowed] rejects input that
      RFC 9112 §2.2 (#10) and §3.2 (#18) only ask a server to reject
      with a SHOULD.  That is textual evidence that [RfcReader] is
      stricter than MUST-only conformance there, not a proof: it would
      also need a reader accepting such input that meets every MUST.  [rfc_reader_should_choice]: and it contains a
      reader that takes a SHOULD-error choice (#79), so it is not
      MUST+SHOULD conformance either. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete Main
  Ambiguity Stream NgxReq ReqFwd ReqFwdDev BodyDev Kettle Expect ConnState ExpectTiming.
From FvHttp Require Import CompSpec CompStream PSDefs PSH1 PSConform PSH1Conform PSAdequacy.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** PS26: the audit annotation and #82 *)

Record xctx := mkXctx {
  xc_resp : nat -> bool;  (** request [i]: a response arrived while it was being sent *)
  xc_ind : nat -> bool }. (** and with it an explicit indication to the contrary *)

Definition xu : Type := (xbeh * xctx)%type.
Definition xpi : xu -> xbeh := fst.

(** #82 as RFC 9110 §7.5 states it, one requirement per request. *)
Definition n82 (i : nat) : nreq xu :=
  mkNreq (fun u => xc_resp (snd u) i = true)
         (fun u => xc_ind (snd u) i = true)
         (fun u => forall wa, nth_error (fst (fst u)) i = Some wa -> snd wa = CSend).

Definition R82 (u : xu) : Prop := forall i, NHolds (n82 i) u.

Definition ctx_quiet : xctx := mkXctx (fun _ => false) (fun _ => false).
Definition ctx_loud : xctx := mkXctx (fun _ => true) (fun _ => false).

Lemma r82_quiet b : R82 (b, ctx_quiet).
Proof. intros i T. discriminate T. Qed.

Lemma ob82_nth (ws : list (qwrite * cact)) :
  Forall (fun wa => snd wa = CSend) ws <-> forall i wa, nth_error ws i = Some wa -> snd wa = CSend.
Proof.
  rewrite Forall_forall. split.
  - intros H i wa E. exact (H wa (nth_error_In ws i E)).
  - intros H wa Hin. destruct (In_nth_error ws wa Hin) as (i & E). exact (H i wa E).
Qed.

Lemma r82_loud b : R82 (b, ctx_loud) <-> ob_holds ob82 b.
Proof.
  cbn [ob_holds ob82]. rewrite ob82_nth. split.
  - intros H i. exact (H i eq_refl (fun e => Bool.diff_false_true e)).
  - intros H i _ _. exact (H i).
Qed.

Lemma ob82_r82 u : ob_holds ob82 (fst u) -> R82 u.
Proof.
  cbn [ob_holds ob82]. rewrite ob82_nth. intros H i _ _. exact (H i).
Qed.

Lemma xb_abort_not_ob82 : ~ ob_holds ob82 xb_abort.
Proof. intros H. inversion H as [|? ? E _]. discriminate E. Qed.

Theorem r82_unrep : Unrep xpi R82.
Proof.
  exists (xb_abort, ctx_quiet), (xb_abort, ctx_loud). split; [reflexivity|split].
  - apply r82_quiet.
  - intros H. apply r82_loud in H. exact (xb_abort_not_ob82 H).
Qed.

(** ** PS27: [ob82] is the necessity image of #82 *)

Theorem ob82_box b : ob_holds ob82 b <-> Box xpi R82 b.
Proof.
  split.
  - intros H [b' c] E. cbn in E. subst b'. intros i _ _. exact (proj1 (ob82_nth _) H i).
  - intros H. apply r82_loud. exact (H (b, ctx_loud) eq_refl).
Qed.

Theorem ob82_strong : TRel xpi R82 (ob_holds ob82) TStrong.
Proof.
  split.
  - intros u H. exact (ob82_r82 u H).
  - intros H. apply xb_abort_not_ob82. exact (H (xb_abort, ctx_quiet) (r82_quiet _)).
Qed.

Theorem r82_dia_true b : Dia xpi R82 b.
Proof. exists (b, ctx_quiet). split; [reflexivity|apply r82_quiet]. Qed.

(** The three-entry table with #82 as stated, on the annotated carrier. *)
Definition liftob (o : oblig xbeh) : oblig xu :=
  mkOblig (ob_ref o) (ob_role o) (ob_strength o) (fun u => ob_holds o (fst u)).

Definition o82u : oblig xu := mkOblig 82 RSender Should R82.

Definition xoblsU : list (oblig xu) := [o82u; liftob ob100; liftob obgen].

(** PS-II-A's table, lifted, is a per-entry strengthening of it. *)
Theorem xobls_strengthen l : Incl (SysConf l (map liftob xobls)) (SysConf l xoblsU).
Proof.
  apply sysconf_mono. cbn [map xobls xoblsU].
  constructor; [split; [reflexivity|split; [reflexivity|intros u H; exact (ob82_r82 u H)]]|].
  constructor; [split; [reflexivity|split; [reflexivity|intros u H; exact H]]|].
  constructor; [split; [reflexivity|split; [reflexivity|intros u H; exact H]]|constructor].
Qed.

Lemma xoblsU_parts l u :
  SysConf l xoblsU u ->
  (binds l Should = true -> R82 u) /\ ob_holds ob100 (fst u) /\ ob_holds obgen (fst u).
Proof.
  intros H. apply sysconf_iff in H. unfold xoblsU in H.
  inversion H as [|? ? H82 H']. inversion H' as [|? ? H100 H'']. inversion H'' as [|? ? Hgen _].
  split; [exact H82|split; [apply H100; destruct l; reflexivity|apply Hgen; destruct l; reflexivity]].
Qed.

Lemma xb_abort_quiet_full : SysConf LFull xoblsU (xb_abort, ctx_quiet).
Proof.
  destruct (conf_parts _ _ xb_abort_must) as (_ & H100 & Hgen).
  apply sysconf_iff. unfold xoblsU.
  constructor; [intros _; apply r82_quiet|].
  constructor; [intros _; exact H100|].
  constructor; [intros _; exact Hgen|constructor].
Qed.

(** With #82 as stated, MUST+SHOULD conformance on the same table does
    not give the Expect guarantee: the client in [xb_abort] stops the
    content and reuses the connection without having received a
    response, which #82 does not address. *)
Theorem expect_full_not_intrinsic_rfc82 :
  ~ Intrinsic (SysConf LFull xoblsU) (fun u => XSafe strict (fst u)).
Proof. intros H. exact (xb_abort_unsafe (H _ xb_abort_quiet_full)). Qed.

(** So PS-II-A's [expect_intrinsic_full] rests on the strengthening. *)
Corollary expect_intrinsic_needs_strengthening :
  Intrinsic (SysConf LFull xobls) (XSafe strict) /\
  TRel xpi R82 (ob_holds ob82) TStrong /\
  ~ Intrinsic (SysConf LFull xoblsU) (fun u => XSafe strict (fst u)).
Proof.
  split; [apply expect_intrinsic_full|split; [exact ob82_strong|exact expect_full_not_intrinsic_rfc82]].
Qed.

(** Where #82's trigger fires on every request and no indication to the
    contrary comes, #82 is [ob82] and the guarantee holds. *)
Definition Triggered (u : xu) : Prop := forall i, xc_resp (snd u) i = true /\ xc_ind (snd u) i = false.

Theorem expect_conditional_triggered q :
  Conditional (SysConf LFull xoblsU) Triggered (fun u => XSafe q (fst u)).
Proof.
  intros [b c] H T. destruct (xoblsU_parts _ _ H) as (H82 & H100 & Hgen).
  specialize (H82 eq_refl).
  assert (Hb : ob_holds ob82 b).
  { cbn [ob_holds ob82]. apply ob82_nth. intros i wa E.
    destruct (T i) as [Tr Ti]. apply (H82 i Tr); [cbn in *; congruence|exact E]. }
  apply expect_intrinsic_full. apply sysconf_iff. unfold xobls.
  constructor; [intros _; exact Hb|].
  constructor; [intros _; exact H100|].
  constructor; [intros _; exact Hgen|constructor].
Qed.

(** What the proof uses: a request is either sent in full, or cut
    strictly inside and the connection closed -- never reused. *)
Definition c_nr (wa : qwrite * cact) : Prop :=
  match snd wa with
  | CSend => True
  | CAbortClose n => n < length (qw_bytes (fst wa))
  | CAbortReuse _ => False
  end.

Definition NoReuse (b : xbeh) : Prop := Forall c_nr (fst b).

Theorem expect_conditional_noreuse q : Conditional (SysConf LMust xobls) NoReuse (XSafe q).
Proof.
  intros [ws sa] H Hn fuel. destruct (conf_parts _ _ H) as (_ & H100 & Hgen).
  apply (expect_timing_safe q sa fuel 0 ws H100). unfold NoReuse in Hn. cbn [fst] in Hn, Hgen.
  clear H H100. induction ws as [|wa ws IH]; [constructor|].
  inversion Hn; inversion Hgen; subst. constructor; [split; assumption|apply IH; assumption].
Qed.

Definition xb_close : xbeh := ([(w_evil, CAbortClose 0)], fun _ => S100Read).

Theorem noreuse_weaker : Incl (ob_holds ob82) NoReuse /\ ~ Incl NoReuse (ob_holds ob82).
Proof.
  split.
  - intros [ws sa] H. cbn [ob_holds ob82 fst] in *. unfold NoReuse. cbn [fst].
    induction ws as [|wa ws IH]; [constructor|].
    inversion H; subst. constructor; [unfold c_nr; rewrite H2; exact I|apply IH; assumption].
  - intros H. assert (Hn : NoReuse xb_close).
    { constructor; [|constructor]. unfold c_nr. cbn [snd fst]. apply Nat.ltb_lt. vm_compute. reflexivity. }
    specialize (H _ Hn). inversion H as [|? ? E _]. discriminate E.
Qed.

Theorem noreuse_not_from_rfc82 : exists u, SysConf LFull xoblsU u /\ ~ NoReuse (fst u).
Proof.
  exists (xb_abort, ctx_quiet). split; [exact xb_abort_quiet_full|].
  intros H. inversion H as [|? ? E _]. exact E.
Qed.

(** The CL.0 witness of PS-II-A moves to #82 as stated: [ob82] is
    stronger, so the sender still conforms whatever the annotation. *)
Theorem sender_not_enough_rfc82 c :
  Conforms LFull xoblsU RSender (xb_skip, c) /\ ~ XSafe strict xb_skip.
Proof.
  destruct expect_sender_not_enough as [Hc Hu]. split; [|exact Hu].
  unfold Conforms in *. inversion Hc as [|? ? H82 H']. inversion H' as [|? ? H100 H''].
  inversion H'' as [|? ? Hgen _].
  constructor; [intros Hr Hb; exact (ob82_r82 (xb_skip, c) (H82 Hr Hb))|].
  constructor; [intros Hr Hb; exact (H100 Hr Hb)|].
  constructor; [intros Hr Hb; exact (Hgen Hr Hb)|constructor].
Qed.

(** PS23 on the instance: not robust to every unconstrained reason
    predicate (not: to some realistically valid exception). *)
Theorem expect_not_should_robust :
  ~ (forall J, Intrinsic (SysConfJ J xobls) (XSafe strict)).
Proof. intros H. apply expect_not_intrinsic_must. apply should_robust_iff_must, H. Qed.

(** ** PS28: [ob100] *)

Definition n100 (j : nat) : nreq xbeh :=
  mkNreq (fun _ => True) (fun _ => False)
         (fun b => snd b j = S100Read \/ snd b j = SFinalRead \/ snd b j = SFinalClose).

Theorem ob100_alphabet b : ob_holds ob100 b <-> forall j, NHolds (n100 j) b.
Proof.
  cbn [ob_holds ob100]. split.
  - intros H j _ _. specialize (H j). cbn [nr_ful n100].
    destruct (snd b j); [left; reflexivity|right; left; reflexivity|right; right; reflexivity|exfalso; exact (H eq_refl)].
  - intros H j E. destruct (H j I (fun f => f)) as [E'|[E'|E']]; rewrite E in E'; discriminate.
Qed.

(** On a request with no content, skipping reads what [SFinalRead]
    reads. *)
Lemma skip_nocontent q x m t r :
  be_spec q x = Some (m, t, [], r) -> be_sact q SFinalSkip x = be_sact q SFinalRead x.
Proof.
  cbn [be_sact]. unfold be_xspec, be_spec. destruct (spec q x) as [rq rest c|s|]; try discriminate.
  intros E. injection E as Em Et Eb Er. rewrite Eb.
  destruct (skips cl0_all (req_method rq) (req_target rq) (req_fields rq)); reflexivity.
Qed.

Lemma skip_none q x : be_spec q x = None -> be_sact q SFinalSkip x = None.
Proof.
  cbn [be_sact]. unfold be_xspec, be_spec. destruct (spec q x) as [rq rest c|s|]; try discriminate; reflexivity.
Qed.

(** ** PS29: [Allowed] and MUST-level conformance *)

(** Whatever set of readers is taken to be MUST-conformant, the PS-I
    framing result reaches it through an inclusion. *)
Theorem must_framing_if_bridge (MustReader : mreader request byte -> Prop) :
  Incl MustReader RfcReader -> Sat2 MustReader (CoAcceptUnique req_sim).
Proof. intros H a b Ha Hb. exact (proj1 h1_intrinsic_framing a b (H a Ha) (H b Hb)). Qed.

Theorem must_framing_if_covered (MustReader : mreader request byte -> Prop) :
  Incl MustReader Covered -> Sat2 MustReader (CoAcceptUnique req_sim).
Proof.
  intros H. apply (down_transfer2 _ MustReader ProfileReader _ coaccept_antitone); [|exact profiles_coaccept].
  intros mr Hm. destruct (H mr Hm) as (p & Hb). exists (h1 p). split; [exists p; reflexivity|exact Hb].
Qed.

(** The inclusion is not automatic: one reader outside it (the CL.0
    reader of PS-I) is enough to lose the property. *)
Theorem bridge_needed :
  exists X : mreader request byte -> Prop,
    Incl RfcReader X /\ ~ Sat2 X (CoAcceptUnique req_sim).
Proof.
  exists (fun mr => RfcReader mr \/ mr = xspec_mr cl0_all strict). split; [intros mr H; left; exact H|].
  intros H. refine (coaccept_no_boundary_amb req_sim _ _ (H _ _ _ _) w_cl cl0_boundary_amb).
  - right. reflexivity.
  - left. apply profiles_in_rfc. reflexivity.
Qed.

(** A method that is not a token: RFC 9112 §2.2 (#10) and §3.2 (#18) ask
    a server to answer such input with 400 (or 301) as a SHOULD. *)
Definition x_badm : bytes := req_of ["G@T / HTTP/1.1"; "Host: a"] [].

Lemma lenient_req_rejects_badm : exists s, spec lenient_req x_badm = OReject s.
Proof. eexists. vm_compute. reflexivity. Qed.

Theorem allowed_rejects_ungrammatical mr r rest c :
  mr x_badm = MAcc r rest c -> ~ RfcReader mr.
Proof.
  intros E H. specialize (H x_badm). rewrite E in H. cbn [Allowed] in H.
  destruct (spec_complete lenient_req _ _ _ _ H) as (r' & c' & E' & _).
  destruct lenient_req_rejects_badm as (s & Es). rewrite Es in E'. discriminate E'.
Qed.

(** And [RfcReader] contains a reader that takes the choice RFC 9112 §7.1
    (#79) says SHOULD be treated as an error: chunked with parameters. *)
Theorem rfc_reader_should_choice : RfcReader (h1 lenient_req) /\ chunked_params lenient_req = true.
Proof. split; [apply profiles_in_rfc; reflexivity|reflexivity]. Qed.
