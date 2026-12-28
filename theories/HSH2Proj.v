(** * HS641, continued: the projection into the safety observation

    This is the second part of HS641 ("hook up the safety observation"),
    not HS642 or HS643: the user's table keeps HS643 for the consistency
    of request instances under a legal interleaving of frames.

    HS641 registered the seam: HCC-X1's HTTP/2 instance [XOneH2]
    consumes a client-side audit observation ([HFH2AuditSession]), while
    this group's executions are HF-X's ([HFXH2Wire.WRun]), and no
    theorem connected the two.  The coordinator's choice (awaiting the
    user's review) is that HS builds the bridge, so here it is for the
    execution of HS641, and for the two concurrent streams of HS642.

    [obs_of] projects a wire run to a list of audit observations: what
    the client said becomes a [Local] frame on its stream, what the
    client kept becomes a [Remote] one.  [srv_of] builds the server
    record out of the server's own side of the same run.  Then:

    - [one_audit]: the projection of HS641's run is a real audit run
      ([HFH2AuditSession.run]), so [XOneH2]'s client-side functions
      apply to it;
    - [one_reads] is E1: what [XOneH2] reads off the client's audit as
      the request of stream 1 is exactly what the server's HTTP/2 layer
      delivered on stream 1 in that run ([kept_units Server]);
    - [one_writes] is E2: the response instances the client received on
      stream 1 are exactly the ones the server framed on stream 1
      ([said_units Server]);
    - E5 holds by construction: every field of [srv_of] is a function of
      the server's own side of the run;
    - [one_safehf]: the verdict on the resulting observation is safe
      with both sides from HF - not under [XOneH2]'s completion
      assumption, which is what [ideal_not_safehf] rules out for the
      [Ideal] record.

    What is not proved.  E1 and E2 are proved for these two executions
    by computation, not for every [WRun]: the general statement needs
    HF-X's two-sided agreement and is left open.  E3 holds here only in
    the weak sense that the flags are computed from the server's own
    streams ([scovers]) rather than assumed; that the coverage is itself
    justified by the connection's closure is not proved.  E4 holds in
    the sense that the lifecycle is read off the server's own frames
    (END_STREAM through [stat], RST_STREAM through [own_rst]); no
    execution with a reset or a GOAWAY is covered yet (HS646).  The
    order [obs_of] puts the frames in is request frames first, then
    response frames, which is chronological for these executions but not
    for every run.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFH2AuditSession HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Ex XOne XOneView XOneDec XOneH2 HSH2One HSH2Two.
From FvHttp Require HFH2Frames HFH2AuditEx XH2.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** The projection *)

Definition frames_of (d : direction) (us : list uinst) : list observation :=
  flat_map (fun u => match u_item u with Msg e => [Frame d (u_sid u) e] | _ => [] end) us.

Definition obs_of (t : list wev) (ks : list nat) : list observation :=
  flat_map (fun s => frames_of Local (said_units Client s t)) ks ++
  flat_map (fun s => frames_of Remote (kept_units Client s t)) ks.

(** ** The server record, out of the server's own side *)

Definition sreq_evs (t : list wev) (i : nat) : list HFH2Frames.event := events_of (kept_units Server i t).
Definition srsp_evs (t : list wev) (i : nat) : list HFH2Frames.event := events_of (said_units Server i t).

(** Its own RST_STREAM on that stream. *)
Definition own_rst (who : endpoint) (t : list wev) (i : nat) : bool :=
  existsb (fun u => (u_sid u =? i) && match u_item u with Rst => true | _ => false end) (uinsts (said_ who t)).

Definition sreqs (t : list wev) (ks : list nat) : list (@wrec view1) :=
  flat_map (fun s => match h2req (sreq_evs t s) with Some v => [Wr (s, 0) (Some s) v] | None => [] end) ks.
Definition srsps (t : list wev) (ks : list nat) : list (@wrec view1) :=
  flat_map (fun s => map (fun nv => Wr (s, fst nv) (Some s) (snd nv)) (indexed (h2rsp (srsp_evs t s)))) ks.

(** The streams the server itself read or wrote on. *)
Definition sstreams (t : list wev) : list nat :=
  filter (fun i => negb (Nat.eqb i 0)) (map u_sid (uinsts (read_by Server t) ++ uinsts (said_ Server t))).
Definition scovers (t : list wev) (ks : list nat) : bool :=
  forallb (fun i => existsb (Nat.eqb i) ks) (sstreams t).

Definition srv_of (t : list wev) (ks : list nat) : srv :=
  Srv (delivered (sreqs t ks)) (srsps t ks)
      (map (fun s => (s, stat (sreq_evs t s) (own_rst Server t s))) ks)
      (map (fun s => (s, stat (srsp_evs t s) (own_rst Server t s))) ks)
      (scovers t ks) (scovers t ks) FromHF.

(** ** The projection of HS641's run is an audit run *)

Lemma open1_any fs : move HFH2AuditEx.normal start (Frame Local 1 (HFH2Frames.Fields (HFH2Frames.Headers true) fs)) (Snap XH2.b1 None []).
Proof.
  apply (Ordinary HFH2AuditEx.normal start Local 1 _ (Headers true) XH2.b1); [reflexivity|reflexivity|].
  split; [|intros t _ _; exact I].
  apply (Take _ _ _ _ _ _ HalfLocal); [reflexivity| |intros _; exact I].
  split; [unfold in_range; lia|]. intros _.
  split; [split; [unfold in_range; lia|reflexivity]|]. intros j I. contradiction.
Qed.

Lemma open3_any fs : move HFH2AuditEx.normal (Snap XH2.b1 None []) (Frame Local 3 (HFH2Frames.Fields (HFH2Frames.Headers true) fs)) (Snap XH2.b13 None []).
Proof.
  change (Snap XH2.b13 None []) with (advance_book (Snap XH2.b1 None []) XH2.b13).
  apply (Ordinary HFH2AuditEx.normal _ Local 3 _ (Headers true) XH2.b13); [reflexivity|reflexivity|].
  split; [|intros t _ _; exact I].
  apply (Take _ _ _ _ _ _ HalfLocal); [reflexivity| |intros _; exact I].
  split; [unfold in_range; lia|]. intros _.
  split; [split; [unfold in_range; lia|reflexivity]|]. intros j [<-|[]]. lia.
Qed.

Lemma head_any (b : book) i fs : in_range i -> view b i = HalfLocal ->
  move HFH2AuditEx.normal (Snap b None []) (Frame Remote i (HFH2Frames.Fields (HFH2Frames.Headers false) fs)) (Snap (write b i HalfLocal) None []).
Proof.
  intros R V. change (Snap (write b i HalfLocal) None []) with (advance_book (Snap b None []) (write b i HalfLocal)).
  apply (Ordinary HFH2AuditEx.normal _ Remote i _ (Headers false) (write b i HalfLocal)); [reflexivity|discriminate|].
  split; [|intros t _ E; exfalso; destruct E as (E & _); cbn in E; rewrite V in E; discriminate E].
  apply (Take _ _ _ _ _ _ HalfLocal); cbn [streams]; [rewrite V; reflexivity| |intros (E & _); rewrite V in E; discriminate E].
  split; [exact R|]. unfold allocate. rewrite V. discriminate.
Qed.

Theorem one_audit :
  run HFH2AuditEx.normal start (obs_of (told one) [1]) (Snap (write (write XH2.b1 1 HalfLocal) 1 HFH2Push.Closed) None []).
Proof.
  assert (E : obs_of (told one) [1] =
    Frame Local 1 (HFH2Frames.Fields (HFH2Frames.Headers true) (ask_ (B "GET")))
    :: Frame Remote 1 (HFH2Frames.Fields (HFH2Frames.Headers false) [(B ":status", B "200")])
    :: XH2.d 1 (B "hi") :: []) by (vm_compute; reflexivity).
  rewrite E.
  eapply Next; [apply open1_any|].
  eapply Next; [apply head_any; [apply XH2.r1|cbn [view write XH2.b1 blank allocate]; reflexivity]|].
  eapply Next; [apply XH2.data_on; [apply XH2.r1|cbn [view write XH2.b1 blank allocate]; reflexivity]|].
  apply Done.
Qed.

(** ** E1 and E2 on that run *)

(** E1: the request [XOneH2] reads off the client's audit on stream 1 is
    the one the server's HTTP/2 layer delivered on stream 1. *)
Theorem one_reads : XH2.sreq (obs_of (told one) [1]) 1 = sreq_evs (told one) 1.
Proof. vm_compute. reflexivity. Qed.

(** E2: the response instances the client received on stream 1 are the
    ones the server framed on stream 1. *)
Theorem one_writes : XH2.srsp (obs_of (told one) [1]) 1 = srsp_evs (told one) 1.
Proof. vm_compute. reflexivity. Qed.

(** So the record built from the server's side is the record [XOneH2]
    would compute from the client's audit - here that is a theorem about
    the run, not the completion assumption of [ideal]. *)
Theorem one_record :
  sreads (srv_of (told one) [1]) = delivered (creq (obs_of (told one) [1]) [1]) /\
  swrites (srv_of (told one) [1]) = rw (obs_of (told one) [1]) [1].
Proof. split; vm_compute; reflexivity. Qed.

(** E4 on that run: the lifecycle is read off the server's own frames. *)
Theorem one_life :
  ssq (srv_of (told one) [1]) = [(1, Ended)] /\
  ssr (srv_of (told one) [1]) = [(1, Ended)] /\
  swc (srv_of (told one) [1]) = true /\ src (srv_of (told one) [1]) = true.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

(** ** The verdict *)

Theorem one_x1safe : X1Safe (h2obs aid (obs_of (told one) [1]) [1] (srv_of (told one) [1])).
Proof. h2safe. Qed.

(** Both sides from HF: not the completion assumption that
    [ideal_not_safehf] rules out. *)
Theorem one_safehf : SafeHF vok1 vfull1 final1 (h2obs aid (obs_of (told one) [1]) [1] (srv_of (told one) [1])).
Proof. split; [exact one_x1safe|split; reflexivity]. Qed.

(** ** The two concurrent streams of HS642 *)

Theorem two_reads_writes :
  XH2.sreq (obs_of (told two) [1; 3]) 1 = sreq_evs (told two) 1 /\
  XH2.sreq (obs_of (told two) [1; 3]) 3 = sreq_evs (told two) 3 /\
  XH2.srsp (obs_of (told two) [1; 3]) 1 = srsp_evs (told two) 1 /\
  XH2.srsp (obs_of (told two) [1; 3]) 3 = srsp_evs (told two) 3.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

Theorem two_safehf : SafeHF vok1 vfull1 final1 (h2obs aid (obs_of (told two) [1; 3]) [1; 3] (srv_of (told two) [1; 3])).
Proof. split; [h2safe|split; reflexivity]. Qed.
