(** Completeness of the bounded frame writer for arbitrary content. *)
From Stdlib Require Import List Bool Arith Lia ZArith Strings.String.
From FvHttp Require Import Bytes H2Wire H2Frame H2Msg H2State H2Enc H2Send H2Resp RefH2 RefH2Proof.
Import ListNotations.
Local Abbreviation length := List.length.
Local Open Scope nat_scope.
Lemma read_payload b z : H2Wire.take (length b) (b ++ z) = Some (b,z).
Proof. induction b; [reflexivity|]. cbn [length H2Wire.take app]. now rewrite IHb. Qed.
Lemma put_byte n : n < 256 -> Byte.of_nat n = Some (blen n).
Proof. intros N. apply Byte.to_of_nat_iff. now apply blen_nat. Qed.
Definition fits f := f_type f < 256 /\ f_flags f < 256 /\ f_sid f < 256 /\ length (f_payload f) <= H2Frame.no_max.
Lemma put_header f : fits f ->
  exists a b c t g d,
    h2_wire f = a::b::c::t::g::x00::x00::x00::d::f_payload f /\
    be24 a b c = length (f_payload f) /\ bnat t = f_type f /\ bnat g = f_flags f /\
    be31 x00 x00 x00 d = f_sid f.
Proof.
  intros (T & G & D & L). unfold H2Frame.no_max in L.
  set (n := length (f_payload f)) in *.
  assert (U : n < 65536) by (eapply Nat.le_lt_trans; [exact L|apply Nat.ltb_lt; vm_compute; reflexivity]).
  assert (Q : n / 256 < 256) by (apply Nat.div_lt_upper_bound; [lia|exact U]).
  assert (R : n mod 256 < 256) by (apply Nat.mod_upper_bound; lia).
  exists x00,(blen (n / 256)),(blen (n mod 256)),(blen (f_type f)),(blen (f_flags f)),(blen (f_sid f)).
  split.
  - unfold h2_wire,fr,hdr. fold n. rewrite (Nat.div_small n 65536 U).
    rewrite (Nat.mod_small _ _ Q), (Nat.mod_small _ _ D), !put_byte by (try assumption; lia). reflexivity.
  - unfold be24,be31. rewrite !blen_nat by assumption.
    split; [change (n / 256 * 256 + n mod 256 = n)|repeat split; reflexivity].
    rewrite Nat.mul_comm. symmetry. apply Nat.div_mod; discriminate.
Qed.

Lemma frame_roundtrip fs : Forall fits fs ->
  frames h2_limit (flat_map h2_wire fs) = WOk fs.
Proof.
  intros H. enough (forall fuel, length (flat_map h2_wire fs) < fuel ->
    frames_fuel h2_limit fuel (flat_map h2_wire fs) = WOk fs) by (apply H0; lia).
  induction H as [|f fs F H IH]; intros [|fuel] L; try lia; [reflexivity|].
  destruct (put_header f F) as (a & b & c & t & g & d & P & N & T & G & D).
  cbn [flat_map] in L |- *. rewrite P in L |- *. cbn [app frames_fuel] in *.
  destruct F as (_ & _ & _ & S). apply Nat.leb_le in S.
  fold (h2_limit (length (f_payload f))) in S. rewrite N,T,G,D,S,read_payload.
  rewrite (IH fuel); [destruct f; reflexivity|].
  cbn [length] in L. rewrite length_app in L. lia.
Qed.
Theorem writing_progress r fs : Forall fits fs ->
  send_run_ok (ss0 r) StOpen CNone fs = true ->
  h2_write r fs = Some (flat_map h2_wire fs).
Proof.
  intros F S. unfold h2_write. rewrite S,(frame_roundtrip _ F),(proj2 (frames_same fs fs) eq_refl). reflexivity.
Qed.
Definition one_frame r f := fits f /\ cont_step CNone f = Some CNone /\
  send_check (ss0 r) StOpen f 2 = true.
Lemma send_head r i fs b : 0 < i < 256 -> length (hencode [] fs) <= H2Frame.no_max ->
  one_frame r (h2_head i fs b).
Proof.
  intros [I J] L. split.
  - destruct b; repeat split; try assumption; apply Nat.ltb_lt; reflexivity.
  - apply Nat.leb_le in L. destruct i; [lia|].
    destruct b; split; try reflexivity;
    change (true && (length (hencode [] fs) <=? H2Frame.no_max) && true && true = true);
      now rewrite L.
Qed.
Lemma send_tail r i b : 0 < i < 256 -> length b <= H2Frame.no_max ->
  Forall (one_frame r) (h2_tail i b).
Proof.
  intros [I J] L. destruct b as [|x b]; [constructor|]. constructor; [|constructor]. split.
  - repeat split; try assumption; apply Nat.ltb_lt; reflexivity.
  - split; [reflexivity|]. destruct i; [lia|].
    assert (V : (Z.of_nat (length (x::b)) <=? 65535)%Z = true).
    { apply Z.leb_le. eapply Z.le_trans; [apply Nat2Z.inj_le; exact L|vm_compute; discriminate]. }
    apply Nat.leb_le in L.
    change (true && (length (x::b) <=? H2Frame.no_max) && true &&
      (true && (Z.leb (Z.of_nat (length (x::b))) 65535 && Z.leb (Z.of_nat (length (x::b))) 65535)) = true).
    now rewrite L,V.
Qed.
Lemma write_frames r fs : Forall (one_frame r) fs ->
  h2_write r fs = Some (flat_map h2_wire fs).
Proof.
  intros F. apply writing_progress.
  - induction F; constructor; [apply H|assumption].
  - induction F as [|f fs [_ [C S]] _ IH]; [reflexivity|].
    cbn [send_run_ok]. now rewrite C,S,IH.
Qed.
Theorem emit_progress i fs b : 0 < i < 256 ->
  length (hencode [] fs) <= H2Frame.no_max -> length b <= H2Frame.no_max ->
  forallb short fs = true ->
  h2_emit i fs b = Some (flat_map h2_wire (h2_block i fs b)).
Proof.
  intros I H D S. unfold h2_emit. rewrite S. apply write_frames. constructor.
  - now apply send_head.
  - now apply send_tail.
Qed.

Definition fit_job (j : h2_job) :=
  length (hencode [] (h2_fields j)) <= H2Frame.no_max /\
  length (snd j) <= H2Frame.no_max.
Definition numbered_fit (p : nat*h2_job) := 0 < fst p < 256 /\ fit_job (snd p).
Lemma numbers_fit i jobs : 0 < i -> i + 2 * length jobs <= 256 ->
  Forall fit_job jobs -> Forall numbered_fit (numbered i jobs).
Proof.
  intros P Q F. revert i P Q. induction F; intros i P Q; cbn [numbered]; constructor.
  - split; [cbn [fst]; cbn [length] in Q; lia|exact H].
  - apply IHF; cbn [length] in Q; lia.
Qed.
Lemma jobs_fit jobs : length jobs <= 32 -> Forall fit_job jobs ->
  Forall (one_frame RClient) (h2_jobs jobs).
Proof.
  intros L F. pose proof (numbers_fit 1 jobs ltac:(lia) ltac:(lia) F) as A.
  unfold h2_jobs. apply Forall_app. split.
  - rewrite Forall_forall in *. intros f J. apply in_map_iff in J as [[i j] [<- I]].
    destruct (A _ I) as [R [H _]]. apply send_head; assumption.
  - rewrite Forall_forall in *. intros f J. apply in_flat_map in J as [[i j] [I D]].
    apply in_rev in I. destruct (A _ I) as [R [_ H]].
    exact (proj1 (Forall_forall _ _) (send_tail RClient i (snd j) R H) f D).
Qed.
Definition batch_domain (jobs : list h2_job) :=
  1 <= length jobs <= 32 /\ length (flat_map (@snd _ bytes) jobs) <= 65535 /\
  Forall fit_job jobs /\ Forall (fun j => h2_allowed j = true) jobs.
Theorem batch_progress jobs : batch_domain jobs ->
  h2_open jobs = Some (emit_preface RClient [] ++ flat_map h2_wire (h2_jobs jobs)).
Proof.
  intros [[P Q] [T [F A]]]. unfold h2_open.
  rewrite (write_frames _ _ (jobs_fit jobs Q F)).
  apply Nat.leb_le in P,Q,T. rewrite P,Q,T.
  rewrite (proj2 (forallb_forall _ _) (proj1 (Forall_forall _ _) A)). reflexivity.
Qed.

Definition post_domain (p : nat * h2req) :=
  0 < fst p < 256 /\ q_method (snd p) = String.list_byte_of_string "POST" /\
  h2_origin (snd p) = true /\ length (q_body (snd p)) <= H2Frame.no_max.
Definition post_wire (p : nat * h2req) :=
  flat_map h2_wire (h2_block (fst p) [st_ n200] (q_body (snd p))).
Theorem post_progress p : post_domain p ->
  h2_reply p = Some (post_wire p).
Proof.
  destruct p as [i q]. unfold post_domain,post_wire,h2_reply,h2_result.
  cbn [fst snd]. intros (I & M & H & L). rewrite M,H.
  apply (emit_progress i [st_ n200] (q_body q)); try assumption; [apply Nat.leb_le|]; reflexivity.
Qed.
Theorem service_progress x ack qs :
  received RServer [] h2_req x ack qs ->
  Forall post_domain qs ->
  length (flat_map (fun p => q_body (snd p)) qs) <= 65535 ->
  h2_serve x = Some (ack,flat_map post_wire qs).
Proof.
  intros R A L. apply receive_exact in R. unfold h2_serve. rewrite R.
  assert (D : flat_map (fun p => snd (h2_result (snd p))) qs =
              flat_map (fun p => q_body (snd p)) qs).
  { clear -A. induction A as [|p qs [_ [M _]] _ IH]; [reflexivity|].
    cbn [flat_map]. rewrite IH. unfold h2_result. rewrite M. reflexivity. }
  rewrite D. apply Nat.leb_le in L. rewrite L. clear -A.
  assert (P : h2_map h2_reply qs = Some (map post_wire qs)).
  { induction A; [reflexivity|]. cbn [map h2_map]. now rewrite (post_progress _ H), IHA. }
  rewrite P. cbn [option_map]. rewrite flat_map_concat_map. reflexivity.
Qed.
