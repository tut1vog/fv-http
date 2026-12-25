(** * SDII-F99 to F103 (file SNConn): reading on, refusals and the record

    SD-II-N, third round, review fixes (docs/sd-ii-n-v3.md §10).  The
    reader of [SNSource] is here HF's own: [HFSeq.Sequence] and
    [HFSeq.Reads1], the reading part of a server connection
    ([HFServerConn.si_reads]).

    SDII-F101, refusals and what is consumed.  HF makes an entry of its log
    ([Took] or [Refused]) and consumes octets in steps that need not
    coincide:
    - [refuse_unconsumed]: a refusal that consumes nothing and halts
      ([HFSeq.Q_stop]) on [HFDuplexEx.bad_host];
    - [no_span_for]: then no record gives each entry a non-empty span of
      what was consumed: [SMCore.NonEmptyReads], one span per entry and
      spans of consumed octets cannot all hold;
    - [drain_prefix]: a refusal of [HFDuplexEx.half_post] that waits to
      drain ([HFSeq.Passing]): the entry is made, nothing is consumed, the
      end comes with later octets and makes no entry ([HFSeq.R1_passed]);
    - [refuse_two_ways]: the same octets, refused and passed in one step
      or refused and then drained in two: the same log and the same rest;
    - [answer_by_entry]: a response is for an entry of the log, and
      consumes no input ([HFServerConn.W_answer], [W_switch]).
    So where a response comes from is a matter of entries; where a message
    begins and ends, of consumption.  The record needs the two apart.

    SDII-F100, the states.  An entry is made only in [Reading]
    ([entry_from_reading]); [Passing] makes none ([passing_no_entry]);
    [Halted] makes none ([HFSeq.halted_stays]).  [HFServerRead.Adrift] is
    [Halted] in the connection ([HFServerConn.E_adrift]); waiting
    ([HFServerRead.ST_wait]) is no step of [Reads1] at all.

    SDII-F99, reading on.  A reader in [Reading] may halt at once and read
    nothing more ([halt_anywhere]).  So with a last read that stops short:
    - a boundary violation has happened only when a later read starts
      inside the write ([SNSource.next_partial]); [R1p] says exactly this;
    - the reader stands inside a message of the writer ([partial_unsafe],
      [StartAt]): every entry it makes from here begins there, since HF
      reads the next message from where it stands; that is a state in
      which the connection can no longer be read on safely;
    - and the two differ ([unsafe_not_yet]): [R1p] holds, no boundary fact
      holds, the reader stands inside.

    SDII-F102: an ill-formed record can carry a boundary fact as well
    ([illformed_boundary]).  SDII-F103: [R7p] can hold where [ClientFinal]
    fails ([final_differs_ok]); the converse of [SNSource.r7p_parts] does
    not hold. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Exec HFContext HFServerRead HFSeq HFServerConn HFDuplexEx.
From FvHttp Require Import H1Joint SLHist SMCore SNSource.
Import ListNotations.

Local Abbreviation d0 := (0, 0).

(** ** SDII-F101 *)
Definition consumed (x z : bytes) : nat := length x - length z.

Lemma bad_host_refused : RefusedAt no_limits Should bad_host 400.
Proof.
  exists bad_host, [], EOpen. split; [symmetry; apply app_nil_r|].
  pose proof (server_says_ok no_limits lenient_req EOpen bad_host eq_refl eq_refl) as H.
  replace (server_says lenient_req EOpen bad_host) with (SRefuse (Some 400)) in H by (vm_compute; reflexivity). split; [apply blank_begun; vm_compute; reflexivity|exact H].
Qed.

(** A refusal that consumes nothing. *)
Theorem refuse_unconsumed a :
  Sequence false no_limits Should bad_host [Refused 400 a] Halted bad_host /\ consumed bad_host bad_host = 0 /\
  Reads1 false no_limits Should Reading bad_host (Some (Refused 400 a)) Halted bad_host.
Proof.
  split; [exact (Q_stop _ _ _ _ _ a bad_host_refused)|split; [unfold consumed; lia|]].
  apply R1_refuse; [exact bad_host_refused|left; split; [reflexivity|discriminate]].
Qed.

(** No non-empty span of consumed octets for it. *)
Theorem no_span_for (r : list span) : length r = length [Refused 400 []] -> Contig r -> NonEmptyReads r ->
  ~ (forall j, j < length r -> snd (nth j r d0) <= consumed bad_host bad_host).
Proof.
  intros L [C0 _] N W. cbn in L. specialize (W 0 ltac:(lia)). pose proof (N 0 ltac:(lia)) as N0.
  rewrite (C0 ltac:(lia)) in N0. unfold consumed in W. lia.
Qed.

Lemma half_post_refused : RefusedAt no_limits Should half_post 400.
Proof.
  exists half_post, [], EOpen. split; [symmetry; apply app_nil_r|].
  pose proof (server_says_ok no_limits lenient_req EOpen half_post eq_refl eq_refl) as H.
  replace (server_says lenient_req EOpen half_post) with (SRefuse (Some 400)) in H by (vm_compute; reflexivity). split; [apply blank_begun; vm_compute; reflexivity|exact H].
Qed.

(** A refusal that waits to drain: the entry first, the octets later, and
    no entry for them. *)
Theorem drain_prefix a :
  Sequence false no_limits Should half_post [Refused 400 a] Passing half_post /\
  exists y r, Reads1 false no_limits Should Passing (half_post ++ y) None Reading r /\
    Sequence false no_limits Should (half_post ++ y) [Refused 400 a] Reading r /\ 0 < consumed (half_post ++ y) r.
Proof.
  split; [exact (Q_passing _ _ _ _ _ a half_post_refused)|].
  destruct half_post_drain as [T _]. inversion T as [| | | |? y r NP P| | |]; subst.
  pose proof (passed_passed_by _ _ P) as Pb.
  assert (R : Reads1 false no_limits Should Passing (half_post ++ y) None Reading r) by exact (R1_passed _ _ _ _ _ Pb).
  exists y, r. split; [exact R|split].
  - exact (sequence_step _ _ _ _ _ _ _ _ _ _ (sequence_more _ _ _ _ _ _ _ y (Q_passing _ _ _ _ _ a half_post_refused)) R).
  - destruct (passed_by_cut _ _ _ Pb) as (u & E & Nu & _). unfold consumed.
    assert (Lu : length (half_post ++ y) = length u + length r) by (rewrite E; apply length_app).
    destruct u as [|b u]; [contradiction|]. cbn [length] in Lu. lia.
Qed.

(** The same octets in one step or in two: the same log and rest. *)
Theorem refuse_two_ways a y :
  Reads1 false no_limits Should Reading (bad_host ++ y) (Some (Refused 400 a)) Reading y /\
  Reads1 false no_limits Should Reading (bad_host ++ y) (Some (Refused 400 a)) Passing (bad_host ++ y) /\
  Reads1 false no_limits Should Passing (bad_host ++ y) None Reading y.
Proof.
  assert (E : RefusedAt no_limits Should (bad_host ++ y) 400) by exact (refused_later _ _ _ _ y bad_host_refused).
  assert (P : PassedBy false (bad_host ++ y) y) by (apply passed_passed_by; pose proof (bad_host_goes_on y) as T; inversion T; assumption).
  split; [apply R1_refuse; [exact E|right; split; [exact P|reflexivity]]|].
  split; [apply R1_refuse; [exact E|left; split; [reflexivity|discriminate]]|exact (R1_passed _ _ _ _ _ P)].
Qed.

(** A response is for an entry, and consumes no input. *)
Theorem answer_by_entry c s s' : SStep c s s' -> s_done s' = S (s_done s) ->
  (exists a, nth_error (s_log s) (s_done s) = Some a) /\ s_in s' = s_in s /\ s_log s' = s_log s.
Proof.
  intros H D. destruct H as [y E G|e E Ne|a m z b O R En|m z O R|a ws w k0 cl O L N Rp T Cc Cd To Sa|a ws w O L N Ls Rp Sw|v u L O|G|G];
    cbn [s_done s_in s_log] in *; try lia.
  - split; [exists a; exact N|split; reflexivity].
  - split; [exists a; exact N|split; reflexivity].
Qed.

(** ** SDII-F100: which states make entries *)
Theorem entry_from_reading px lim lv m z a m' z' : Reads1 px lim lv m z (Some a) m' z' -> m = Reading.
Proof. intros H. inversion H; reflexivity. Qed.

Theorem passing_no_entry px lim lv z o m' z' : Reads1 px lim lv Passing z o m' z' -> o = None.
Proof. intros H. inversion H; reflexivity. Qed.

(** ** SDII-F99: allowed to read on is not reading on *)
Theorem halt_anywhere px lim lv m z : Reads1 px lim lv m z None Halted z.
Proof. apply R1_halt. Qed.

(** The reader stands strictly inside a message of the writer. *)
Definition StartAt (w : list span) (p : nat) : Prop := exists k, k < length w /\ fst (nth k w d0) < p < snd (nth k w d0).

Theorem partial_unsafe w r t : R1p w (r ++ [t]) -> fst t < snd t -> snd t < snd (nth (length r) w d0) -> StartAt w (snd t).
Proof.
  intros R Nt Lt. destruct (r1p_shape w (r ++ [t]) (length r) R ltac:(rewrite length_app; cbn; lia)) as (Lw & F & _ & _).
  rewrite <- (Nat.add_0_r (length r)) in F at 1. rewrite app_nth2_plus in F. cbn in F.
  exists (length r). split; [exact Lw|lia].
Qed.

(** Standing inside is not a boundary violation that has happened. *)
Theorem unsafe_not_yet : let w := [(0, 4)] in let r := [(0, 2)] in
  R1p w r /\ ~ (StartInside w r \/ Straddles w r) /\ StartAt w 2.
Proof.
  cbn. destruct cut_open as (R & _). split; [exact R|]. split; [no_fact|exists 0; cbn; split; lia].
Qed.

(** ** SDII-F102: ill-formed, and a boundary fact all the same *)
Theorem illformed_boundary : let w := [(0, 4)] in let r := [(0, 0); (0, 2); (2, 4)] in
  ~ NonEmptyReads r /\ StartInside w r /\ ~ R1p w r.
Proof.
  cbn. split; [intros N; specialize (N 0 ltac:(cbn; lia)); cbn in N; lia|].
  assert (S : StartInside [(0, 4)] [(0, 0); (0, 2); (2, 4)]) by (exists 2, 0; cbn; lia).
  split; [exact S|exact (start_inside_p _ _ S)].
Qed.

(** ** SDII-F103: [R7p] where [ClientFinal] fails *)

(** One request; the server sends 100 and then 200; the client has read the
    100 and takes it as final.  No response went to a wrong request. *)
Definition x_fd : jexec := JExec [(0, 4)] [(0, 4)] [0; 0] [false; true] [(0, 1); (1, 2)] [(0, 1)] [true].

Theorem final_differs_ok : WF x_fd /\ ServerOrder x_fd /\ ~ ClientFinal x_fd /\ R7p x_fd.
Proof.
  split; [repeat split|]. split; [unfold ServerOrder; cbn; repeat constructor; lia|].
  split; [intros C; specialize (C 0 ltac:(cbn; lia)); discriminate C|].
  intros [|r] L; cbn in L; [|lia]. exists 0. vm_compute. split; reflexivity.
Qed.
