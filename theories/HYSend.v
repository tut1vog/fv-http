(** The byte premise of K_start. No coding implementation is assumed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun Exec Sound Complete Mono Main Ambiguity H1Ser
 ReqFwd HSSend HFContext HFOctets HFPersist HFSeq HFClientConn HFMultiEx.
Import ListNotations.
Definition startable u := exists q c, ReqOctets strict u q c.
Theorem character u : startable u <-> exists q c, spec strict u = OAccept q [] c.
Proof.
  split.
  - intros (q & c & _ & H). specialize (H []). rewrite app_nil_r in H.
    destruct (spec_complete _ _ _ _ _ H) as (r & k & E & _). eauto.
  - intros (q & c & H). apply spec_accept in H. apply req_octets in H as (v & E & O).
    rewrite app_nil_r in E. subst. now exists q,c.
Qed.
Theorem start u : startable u ->
  exists s q, KStep cl2 cfresh s /\ c_left s = u /\ c_sent s = [q].
Proof.
  intros (q & c & O). eexists. exists q. split.
  - eapply K_start; [reflexivity|reflexivity|reflexivity|exact O|intros H;discriminate|auto].
  - split;reflexivity.
Qed.
Theorem ows w : xw_ok w -> startable (qw_bytes w).
Proof.
  intros H. pose proof (xw_roundtrip w [] H) as R.
  rewrite app_nil_r in R. apply req_octets in R as (v & E & O).
  rewrite app_nil_r in E. rewrite E. unfold startable. eauto 3.
Qed.
Theorem chunks w cs zs le tr y : RfcSends w -> xw_fr w = XChunk cs zs le tr ->
  Chunked strict (xpayload (xw_fr w) (xw_body w) ++ y) (xw_body w) (xtr (xw_fr w)) y.
Proof.
  intros [_ F] E. rewrite E in *. destruct F as (_ & _ & <- & A & B & C & D).
  exact (xchunks_roundtrip _ _ _ _ _ A B C D).
Qed.
Theorem cases :
  startable (qw_bytes w_ows) /\
  (RfcSends xw_chk /\ startable (xw_bytes xw_chk)) /\
  (RfcSends xw_ext /\ ~ startable (xw_bytes xw_ext)) /\
  (forall y, Req p_tc (xw_bytes xw_ext ++ y) (rs_req xw_ext) y false).
Proof.
  split; [exact (ows _ xw_ows_ok)|]. split.
  - split; [exact xw_chk_ok|apply character;exact xw_chk_strict_accepts].
  - split; [split; [exact xw_ext_ok|rewrite character,xw_ext_strict_rejects;intros (? & ? & E);discriminate]|].
    intros y. exact (rfc_sends_roundtrip _ _ xw_ext_ok).
Qed.
Theorem same_chunks y : xw_fr xw_ext = xw_fr xw_chk /\
  Chunked strict (xpayload (xw_fr xw_ext) (xw_body xw_ext) ++ y)
    [x61;x62] (xtr (xw_fr xw_ext)) y.
Proof. split; [reflexivity|]. exact (chunks xw_ext _ _ _ _ y xw_ext_ok eq_refl). Qed.

(** A necessary format check only. RFC 1952 section 2.3.1. *)
Definition gzip_magic b := exists u : bytes, b = [x1f;x8b] ++ u.
Theorem framing_only :
  RfcSends xw_ext /\ ~ gzip_magic (xw_body xw_ext).
Proof. split; [exact xw_ext_ok|intros [u E];discriminate]. Qed.
