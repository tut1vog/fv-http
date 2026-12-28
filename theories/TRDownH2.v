(** * SD-2.0-II: the responses of an HTTP/2 stream as messages on the way down (SD2-16)

    HS644 pairs one request with several response instances of its
    stream ([HSH2Src.Answers]) and keeps apart the kind of an instance,
    whether it is whole, and the end of the stream.  This file reads the
    instances of a stream as the messages of [TRDown].

    - [answers_open]: the [j]-th response instance is the [j]-th message
      begun, final exactly when its kind is final - whether or not the
      stream has ended.
    - [stream_lives]: what a stream carries always keeps to
      [TRDown.Living]; [one_final_inst]: so a stream has one final
      instance at most.
    - [read_open]: the messages the client read whole are those begun,
      place by place, of the same kind.
    - [src_free]: the life of an exchange does not depend on the source
      written for a message.  An instance says which message it is, not
      what it was made from: every message here is off the record
      ([src = None]), and [TRDown.Sourced] holds of it for that reason
      only.  This is HS644's open layer P3c.

    [TRDown] is about one proxy between two HTTP/1.1 hops.  No history of
    it with an HTTP/2 hop is built here. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFUri HFH2Push HFH2Control HFH2State HFXH2Unit HFXH2Wire HFXH2Msg HSH2Pair HSH2Src TRDown.
Import ListNotations.
Set Default Goal Selector "!".

(** An instance is whole when its last unit ends the stream or when it
    is an interim response. *)
Definition whole_b (m : list uinst) : bool := EndsStream m || InterimResp m.
Definition inst_subs (i : nat) (m : list uinst) : tale :=
  Sub (Open i (FinalResp m) None) :: (if whole_b m then [Sub (Close i)] else []).
Definition stream_tale (i : nat) (us : list uinst) : tale := flat_map (inst_subs i) (parts us).

(** The messages begun for an exchange, in order: kind and source. *)
Definition opens (i : nat) (d : tale) : list (bool * option (nat * nat)) :=
  flat_map (fun x => match x with Sub (Open j l src) => if j =? i then [(l, src)] else [] | _ => [] end) d.

Theorem stream_opens i us : opens i (stream_tale i us) = map (fun m => (FinalResp m, None)) (parts us).
Proof.
  unfold stream_tale. induction (parts us) as [|m l IH]; [reflexivity|].
  cbn [flat_map map]. unfold opens in *. rewrite flat_map_app, IH. unfold inst_subs. destruct (whole_b m); cbn; now rewrite Nat.eqb_refl.
Qed.

Lemma ready_goes i us : exists p, fold_left (next i) (stream_tale i us) (Some Ready) = Some p.
Proof.
  unfold stream_tale. induction us as [|u us IH]; [eexists; reflexivity|].
  cbn [parts]. destruct (interim_unit u) eqn:J.
  - cbn [flat_map]. rewrite fold_left_app. unfold inst_subs, whole_b, FinalResp, InterimResp. cbn [hd]. rewrite J, orb_true_r. cbn. rewrite Nat.eqb_refl. cbn. rewrite Nat.eqb_refl. exact IH.
  - cbn [flat_map]. rewrite app_nil_r. unfold inst_subs, FinalResp, InterimResp. cbn [hd]. rewrite J. destruct (whole_b _); cbn; rewrite Nat.eqb_refl; cbn; [rewrite Nat.eqb_refl|]; eexists; reflexivity.
Qed.
Lemma other_goes i j us : j <> i -> forall p, fold_left (next j) (stream_tale i us) (Some p) = Some p.
Proof.
  intros N. unfold stream_tale. induction (parts us) as [|m l IH]; intros p; [reflexivity|]. cbn [flat_map]. rewrite fold_left_app.
  assert (E : (i =? j) = false) by (apply Nat.eqb_neq; congruence). replace (fold_left (next j) (inst_subs i m) (Some p)) with (Some p); [apply IH|]. unfold inst_subs. destruct (whole_b m); cbn; rewrite ?E; cbn; now rewrite ?E.
Qed.
Theorem stream_lives i us : Living (stream_tale i us).
Proof.
  intros j. unfold phase_of. destruct (Nat.eq_dec j i) as [->|N]; [destruct (ready_goes i us) as (p & ->); discriminate|]. rewrite (other_goes i j us N). discriminate.
Qed.

(** ** The instances HS644 speaks of *)
Theorem answers_open t i j q r : Answers t i j q r -> nth_error (opens i (stream_tale i (said_units Server i t))) j = Some (FinalResp r, None).
Proof. intros (_ & N & _). rewrite stream_opens. now rewrite (map_nth_error _ _ _ N). Qed.
Theorem read_open pol limit t s i k m : WRun pol limit t s -> Delivered t Client i k m ->
  nth_error (opens i (stream_tale i (kept_units Client i t))) k = Some (FinalResp m, None) /\ nth_error (opens i (stream_tale i (said_units Server i t))) k = Some (FinalResp m, None).
Proof. intros R D. destruct (resp_origin _ _ _ _ _ _ _ R D) as (G & _). destruct D as (N & _). rewrite !stream_opens. now rewrite (map_nth_error _ _ _ N), (map_nth_error _ _ _ G). Qed.

Lemma final_last us k m : nth_error (parts us) k = Some m -> FinalResp m = true -> S k = length (parts us).
Proof.
  revert k. induction us as [|u us IH]; intros k N F; [destruct k; discriminate N|]. cbn [parts] in *. destruct (interim_unit u) eqn:J.
  - destruct k as [|k]; [injection N as <-; unfold FinalResp, InterimResp in F; cbn [hd] in F; rewrite J in F; discriminate F|]. cbn [length]. f_equal. exact (IH _ N F).
  - destruct k as [|k]; [reflexivity|destruct k; discriminate N].
Qed.
Theorem one_final_inst t i j j' q q' r r' : Answers t i j q r -> Answers t i j' q' r' -> FinalResp r = true -> FinalResp r' = true -> j = j'.
Proof. intros (_ & N & _) (_ & N' & _) F F'. pose proof (final_last _ _ _ N F). pose proof (final_last _ _ _ N' F'). lia. Qed.

(** A final response still going: begun as final, and not closed. *)
Theorem going_final i us : FinalResp us = true -> EndsStream us = false -> parts us = [us] -> phase_of i (stream_tale i us) = Some (Sending true).
Proof. intros F E P. unfold stream_tale. rewrite P. cbn [flat_map]. unfold inst_subs, whole_b. rewrite F, E. unfold FinalResp in F. destruct (InterimResp us); [discriminate F|]. cbn. now rewrite Nat.eqb_refl. Qed.

(** ** The source is a separate matter *)
Definition unsaid (d : tale) : tale := map (fun x => match x with Sub (Open i l _) => Sub (Open i l None) | _ => x end) d.
Theorem src_free i d : phase_of i (unsaid d) = phase_of i d.
Proof.
  unfold phase_of. generalize (Some Ready). induction d as [|x d IH]; intros o; [reflexivity|]. cbn [unsaid map fold_left]. fold (unsaid d). rewrite IH. f_equal. destruct o as [p|], x as [x|[]]; reflexivity.
Qed.
Lemma stream_unsaid i us : unsaid (stream_tale i us) = stream_tale i us.
Proof. unfold stream_tale. induction (parts us) as [|m l IH]; [reflexivity|]. cbn [flat_map]. unfold unsaid in *. rewrite map_app, IH. f_equal. unfold inst_subs. now destruct (whole_b m). Qed.
