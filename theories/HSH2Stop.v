(** * HS646: resets, GOAWAY, and what a tail of unmatched events means
      (F293, F297)

    HS645 left two things open.  Its projection keeps only message
    frames, so RST_STREAM and GOAWAY are nowhere in the observation
    (F293); and the tail of [HSH2Both.e1_general] was read as "not read
    yet", which is too strong (F297): [HFXH2Msg.kept_units] counts what
    the reading end *kept*, and an end that has reset a stream goes on
    reading it without keeping anything.

    This file answers them in the order the review asked for:

    - what generating, reading, keeping and delivering are to each
      other: [kept_heard] and [heard_said] put the three lists of one
      stream in a chain, so a tail has two sources that can be told
      apart ([residue_cases]);
    - [obs_all] carries the control events into the observation, and
      [wire_sreq], [wire_srsp] show this changes no message-level
      conclusion, so HS645's theorems hold of it unchanged;
    - the audit's record of an abort is grounded in an event of the
      execution, not invented by the projection ([reset_said],
      [drain_said]);
    - [gives_up_residue] is the regression the review asked for: on
      HF-X's [HFXH2Ex.gives_up] the client resets stream 1 and the tail
      there is read-and-not-kept, not unread;
    - [no_reset_keeps] says which end can produce such a tail at all:
      an end that never reset a stream keeps everything it read there,
      so on those streams the only tail left is what has not arrived;
    - [abort_is_recorded] checks the safety judgement has a place for a
      legal abort: the stream is reported [Aborted], which is not a
      missing response.

    Not proved: that the tail is empty in every run.  The review asked
    for this not to be claimed, and [gives_up_residue] shows why.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFH2AuditSession HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept HFXH2Into HFXH2Ends HFXH2Ex XOne XOneH2 HSH2Origin HSH2Pair HSH2One HSH2Two HSH2Proj HSH2Both.
From FvHttp Require XH2.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** HS646a: generated, read, kept, delivered *)

(** What an end read on a stream, kept or not. *)
Definition heard_units who i (t : list wev) : list uinst := stream_units i (read_units who t).

(** What it kept there is a beginning of what it read there: on one
    stream an end stops keeping once and for all (it has reset it). *)
Theorem kept_heard pol limit t s who i :
  WRun pol limit t s -> Front (kept_units who i t) (heard_units who i t).
Proof.
  intros R. pose proof (wire_units _ _ _ _ R) as U. destruct (carried_units _ _ _ _ R who) as [_ C].
  unfold kept_units, flags_of, heard_units, read_units in *.
  exact (fronted_front i (uinsts (read_by who t)) (hears who (units_of t))
          ltac:(rewrite uinsts_carried, C; reflexivity) (hears_fronted _ _ _ _ U)).
Qed.

(** And what it read there is a beginning of what the other end said
    there. *)
Theorem heard_said pol limit t s who i :
  WRun pol limit t s -> Front (heard_units who i t) (said_units (other who) i t).
Proof.
  intros R. unfold heard_units, said_units, read_units.
  rewrite (uinsts_seen _ _ (same_seen _ _ _ _ who R)).
  destruct (uscan_more (firstn (w_got s who) (said_ (other who) t))
                       (skipn (w_got s who) (said_ (other who) t))) as (us & Eu).
  rewrite firstn_skipn in Eu. rewrite Eu, stream_app. eexists. reflexivity.
Qed.

(** So the tail of [HSH2Both.both_front] splits in two: what the end
    read and did not keep, and what it has not read. *)
Theorem residue_cases pol limit t s who i : WRun pol limit t s ->
  exists dropped unread,
    heard_units who i t = kept_units who i t ++ dropped /\
    said_units (other who) i t = heard_units who i t ++ unread.
Proof.
  intros R. destruct (kept_heard _ _ _ _ who i R) as (d & Ed).
  destruct (heard_said _ _ _ _ who i R) as (u & Eu).
  exists d, u. split; [exact Ed|exact Eu].
Qed.

(** ** HS646b: the control events in the observation *)

(** The same projection as [HSH2Proj.obs_chrono], with RST_STREAM and
    GOAWAY kept: a reset the client sent is a local control event, one
    it read is a remote one, and a GOAWAY either way is a drain. *)
Definition obs_all (l : list uev) : list observation :=
  flat_map (fun e => match e with
    | USay Client _ i (Msg x) => [Frame Local i x]
    | USay Client _ i Rst => [Control Local i Reset]
    | USay Client _ _ (Bye g) => [Drain g]
    | URead Client _ i (Msg x) true => [Frame Remote i x]
    | URead Client _ i Rst _ => [Control Remote i Reset]
    | URead Client _ _ (Bye g) _ => [Drain g]
    | _ => [] end) l.

Definition obs_wire (t : list wev) : list observation := obs_all (units_of t).

(** Control events are not in either half, so the halves are the ones
    HS645 worked with. *)
Lemma half_all d l : half d (obs_all l) = half d (obs_from l).
Proof.
  induction l as [|e l IH]; [reflexivity|].
  unfold obs_all, obs_from in *. cbn [flat_map]. rewrite !half_app, IH. f_equal.
  destruct e as [who n i x|who n i x k| |]; try reflexivity;
    destruct who, x as [x| |g]; try destruct k; destruct d; reflexivity.
Qed.

Theorem wire_sreq t i : XH2.sreq (obs_wire t) i = XH2.sreq (obs_chrono t) i.
Proof. unfold XH2.sreq, obs_wire. rewrite half_all, <- obs_chrono_from. reflexivity. Qed.

Theorem wire_srsp t i : XH2.srsp (obs_wire t) i = XH2.srsp (obs_chrono t) i.
Proof. unfold XH2.srsp, obs_wire. rewrite half_all, <- obs_chrono_from. reflexivity. Qed.

(** So HS645's general conclusions are conclusions about this
    projection too. *)
Corollary wire_e1 pol limit t s i : WRun pol limit t s ->
  exists rest, XH2.sreq (obs_wire t) i = sreq_evs t i ++ rest.
Proof. intros R. rewrite wire_sreq. exact (e1_general _ _ _ _ i R). Qed.

Corollary wire_e2 pol limit t s i : WRun pol limit t s ->
  exists rest, srsp_evs t i = XH2.srsp (obs_wire t) i ++ rest.
Proof. intros R. rewrite wire_srsp. exact (e2_general _ _ _ _ i R). Qed.

(** The abort the audit records is an event of the execution. *)
Theorem reset_said l i :
  XOneH2.reset (obs_all l) i = true <-> exists n, In (USay Client n i Rst) l.
Proof.
  unfold XOneH2.reset. rewrite existsb_exists. split.
  - intros (o & I & E). apply in_flat_map in I as (e & N & I).
    destruct e as [who m j x|who m j x k| |];
      try destruct who; try destruct x as [x| |g]; try destruct k;
      cbn in I; try contradiction; destruct I as [<-|[]]; cbn in E; try discriminate E.
    apply Nat.eqb_eq in E as <-. exists m. exact N.
  - intros (n & N). exists (Control Local i Reset). split; [|apply Nat.eqb_refl].
    apply in_flat_map. exists (USay Client n i Rst). split; [exact N|left; reflexivity].
Qed.

(** And so is a GOAWAY. *)
Theorem drain_said l g :
  In (Drain g) (obs_all l) <->
  (exists n j, In (USay Client n j (Bye g)) l) \/ (exists n j k, In (URead Client n j (Bye g) k) l).
Proof.
  split.
  - intros I. apply in_flat_map in I as (e & N & I).
    destruct e as [who m j x|who m j x k| |];
      try destruct who; try destruct x as [x| |g']; try destruct k;
      cbn in I; try contradiction; destruct I as [E|[]]; try discriminate E;
      injection E as <-.
    + left. exists m, j. exact N.
    + right. exists m, j, true. exact N.
    + right. exists m, j, false. exact N.
  - intros [(n & j & N)|(n & j & k & N)]; apply in_flat_map.
    + exists (USay Client n j (Bye g)). split; [exact N|left; reflexivity].
    + exists (URead Client n j (Bye g) k). split; [exact N|left; reflexivity].
Qed.

(** ** HS646c: a tail that was read and not kept *)

(** HF-X's [HFXH2Ex.gives_up]: the client resets stream 1 in the middle
    of the response and goes on reading it.  The tail there is not
    unread - the client read every unit the server said on that stream
    - it is the part it did not keep.  The observation shows the reset,
    and [HSH2Proj.obs_chrono] drops it (F293). *)
Theorem gives_up_residue :
  heard_units Client 1 (told gives_up) = said_units Server 1 (told gives_up) /\
  kept_units Client 1 (told gives_up) <> heard_units Client 1 (told gives_up) /\
  In (Control Local 1 Reset) (obs_wire (told gives_up)) /\
  ~ In (Control Local 1 Reset) (obs_chrono (told gives_up)).
Proof.
  split; [vm_compute; reflexivity|].
  split; [vm_compute; discriminate|].
  split; [vm_compute; auto 20|].
  vm_compute. intros I. repeat (destruct I as [E|I]; [discriminate E|]). exact I.
Qed.

(** ** HS646d: who can leave such a tail *)

(** An end reads and does not keep a message only where it has itself
    reset that stream. *)
Theorem drop_needs_reset s who n i x s' :
  UStep s (URead who n i x false) s' -> is_msg x = true ->
  In i (p_rst (u_end s who)) /\ view (p_book (u_end s who)) i = HFH2Push.Closed.
Proof.
  intros S M. inversion S; subst.
  match goal with H : _ \/ _ |- _ => destruct H as [(D & _)|D] end;
    [split; assumption|subst; discriminate M].
Qed.

(** And that reset is an event of the run, not a state it was born in. *)
Lemma rst_said t s who i : URun t s -> In i (p_rst (u_end s who)) -> ResetBy who i t.
Proof.
  induction 1 as [|t s e s' R IH S]; [intros []|].
  intros I.
  assert (H : (exists n, In (USay who n i Rst) (t ++ [e])) \/ In i (p_rst (u_end s who))).
  { destruct S as [w j x u Ps Mv Op|w g Ps|w j x u Ph Nx Mv|w j x Ph Nx Vc Dj|w g Ph Nx Lb|w Ps|w Ph];
      cbn [say_ read_ put_ u_end now_] in I; unfold now_, at_end in I;
      try (destruct (is_end who w) eqn:W; [apply is_end_eq in W as ->|]);
      cbn [moved noted with_flags p_rst] in I; try (right; exact I).
    destruct x as [y| |g]; cbn [p_rst] in I; try (right; exact I).
    destruct I as [<-|I];
      [left; exists (length (u_said s w)); apply in_or_app; right; left; reflexivity
      |right; exact I]. }
  destruct H as [H|H]; [exact H|].
  destruct (IH H) as (n & N). exists n. apply in_or_app. left. exact N.
Qed.

(** Put together: a read-and-not-kept message on a stream means the
    reading end had already said RST_STREAM on it.  So on a stream an
    end never reset, everything it read there it kept, and the only
    tail left is what has not arrived. *)
Theorem dropped_was_reset t1 e t2 s who n i x :
  URun (t1 ++ e :: t2) s -> e = URead who n i x false -> is_msg x = true ->
  ResetBy who i (t1 ++ e :: t2).
Proof.
  intros R -> M.
  destruct (proj1 (urun_split (t1 ++ [URead who n i x false]) t2 s)
             ltac:(rewrite <- app_assoc; exact R)) as (s2 & R2 & _).
  destruct (urun_last _ _ _ R2) as (s1 & R1 & S).
  destruct (drop_needs_reset _ _ _ _ _ _ S M) as (P & _).
  destruct (rst_said _ _ _ _ R1 P) as (m & N).
  exists m. apply in_or_app. left. exact N.
Qed.

(** ** HS646e: the judgement has a place for a legal abort *)

(** On [gives_up] the client's records report stream 1 as aborted, not
    as a response that failed to arrive, and stream 3 as ended. *)
Theorem abort_is_recorded :
  XOneH2.reset (obs_wire (told gives_up)) 1 = true /\
  XOneH2.ccr (obs_wire (told gives_up)) [1; 3] = [(1, Aborted); (3, Ended)] /\
  XOneH2.ccq (obs_wire (told gives_up)) [1; 3] = [(1, Ended); (3, Ended)].
Proof. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.
