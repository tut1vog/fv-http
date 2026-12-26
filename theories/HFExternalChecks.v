(** Refinements of external providers. Conditions on particular strict
    codecs or DNS profiles do not constrain all recipient recovery. *)
From Stdlib Require Import List Bool.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFUri HFOrigin HFField HFAuthority
  HFCoreCompletion HFFieldPolicyMeaning HFRepr HFDeployment HFExternal.
Import ListNotations String.StringSyntax.

Section Services.
Context {Addr Cert Anchor : Type} (W : world Addr Cert).
Variable anchors : list Anchor.
Variable chain : list Anchor -> Cert -> Prop.
Variable names : Cert -> list refid.
Variable idna verify_dns : bytes -> bytes -> Prop.

Definition trusted_by k := anchors <> [] /\ chain anchors k.
Definition mapped h n := exists ascii, idna h ascii /\ verify_dns ascii n.

Theorem core_check :
  interface W anchors chain names idna verify_dns ->
  (forall h n, mapped h n -> dns_match h n) ->
  validation_contract W trusted_by names.
Proof.
  intros I M cert ref V. apply I in V.
  destruct V as (A&T&name&N&C). split; [exact (conj A T)|].
  exists name. split; [exact N|]. destruct C.
  - constructor. assumption.
  - constructor. apply M. unfold mapped. eauto.
Qed.

(** The general service interface does not require normalized names
    to match their pre-IDNA input by simple ASCII comparison. *)
Theorem verified_dns c o h :
  interface W anchors chain names idna verify_dns ->
  Verified W c o -> identity o = Some (DnsId h) ->
  exists k n, ch_cert c = Some k /\ trusted_by k /\ In (DnsId n) (names k) /\ mapped h n.
Proof.
  intros I V E.
  destruct (secured W anchors chain names idna verify_dns c o I V)
    as (k&ref&n&K&R&A&T&N&C). rewrite E in R. injection R as <-.
  inversion C; subst. unfold trusted_by,mapped. eauto 9.
Qed.
End Services.

Definition strict_decoder C :=
  forall n e d, cd_dec C n e = Some d -> cd_enc C n d e.
Theorem decode_exact C :
  lossless C -> strict_decoder C ->
  forall ns e d, decode C ns e = Some d <-> Applied C ns d e.
Proof.
  intros L S ns e d. split; [|apply decode_applied; exact L].
  revert d. induction ns as [|n ns IH]; intros d H; cbn [decode] in H.
  - injection H as <-. constructor.
  - destruct (decode C ns e) as [x|] eqn:E; [|discriminate].
    econstructor; [apply S; exact H|apply IH; reflexivity].
Qed.

Theorem gzip_exact C f blocks d w :
  StandardCodings C f -> format f blocks -> strict_decoder C ->
  (cd_dec C (B "gzip") w = Some d <-> members header blocks d w).
Proof.
  intros S F D. split; [|exact (receive_gzip _ _ _ _ _ S F)].
  intro H. apply F. apply (gzip_format _ _ S). apply D. exact H.
Qed.
Theorem unrecognized C f blocks w :
  StandardCodings C f -> format f blocks -> strict_decoder C ->
  (forall d, ~members header blocks d w) -> cd_dec C (B "gzip") w = None.
Proof.
  intros S F D N. destruct (cd_dec C (B "gzip") w) as [d|] eqn:E; [|reflexivity].
  exfalso. apply (N d). now apply (gzip_exact _ _ _ _ _ S F D).
Qed.
