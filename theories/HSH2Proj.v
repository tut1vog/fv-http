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
    execution with a reset or a GOAWAY is covered yet (HS646).

    [obs_of] lists the requests of [ks] and then the responses, which is
    *not* the order of HS642's run, where the answers came back on
    stream 3 first (F287).  So [obs_of] is a per-stream tidy-up, not the
    history: [obs_chrono] keeps the client's own order, [two_audit]
    shows its image is a real audit run, [two_safehf_chrono] takes the
    verdict on it, and [h2obs_same] says why the tidy-up could not
    change the verdict here - [XOneH2.h2obs] reads an observation only
    through the per-stream projections, the per-stream resets and the
    coverage.  [ccovers] (F288) enumerates the client's streams from the
    run itself, which [XOneH2.covers] cannot do: [covers_not_circular]
    exhibits a run where [covers] says yes about a projection that
    dropped a stream and [ccovers] says no about the run.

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

(** ** F287: an observation that keeps the client's own order

    [obs_of] lists the requests of [ks] and then their responses, so on
    a run whose answers come back in the other order it tidies the
    history per stream instead of keeping it.  [obs_chrono] walks the
    units of the run itself, so the client's frames stay in the order
    they happened. *)

Definition obs_chrono (t : list wev) : list observation :=
  flat_map (fun e => match e with
    | USay Client _ i (Msg x) => [Frame Local i x]
    | URead Client _ i (Msg x) true => [Frame Remote i x]
    | _ => [] end) (units_of t).

(** On a single stream the two agree. *)
Theorem one_chrono : obs_chrono (told one) = obs_of (told one) [1].
Proof. vm_compute. reflexivity. Qed.

(** On HS642's run they do not: the answers came back on stream 3 first,
    and [obs_chrono] says so. *)
Theorem two_chrono_order :
  obs_chrono (told two) =
    [Frame Local 1 (HFH2Frames.Fields (HFH2Frames.Headers true) (ask_ (B "GET")));
     Frame Local 3 (HFH2Frames.Fields (HFH2Frames.Headers true)
       [(B ":method", B "GET"); (B ":path", B "/"); (B ":scheme", B "http"); (B ":authority", B "b")]);
     Frame Remote 3 (HFH2Frames.Fields (HFH2Frames.Headers false) [(B ":status", B "200")]);
     XH2.d 3 (B "ho");
     Frame Remote 1 (HFH2Frames.Fields (HFH2Frames.Headers false) [(B ":status", B "200")]);
     XH2.d 1 (B "hi")] /\
  obs_chrono (told two) <> obs_of (told two) [1; 3].
Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.

(** The order-keeping observation of that run is a real audit run. *)
Theorem two_audit : run HFH2AuditEx.normal start (obs_chrono (told two)) (Snap XH2.t_rev None []).
Proof.
  rewrite (proj1 two_chrono_order).
  eapply Next; [apply open1_any|]. eapply Next; [apply open3_any|].
  eapply Next; [apply head_any; [apply XH2.r3|cbn [view write XH2.b13 XH2.b1 blank allocate]; reflexivity]|].
  eapply Next; [apply XH2.data_on; [apply XH2.r3|cbn [view write XH2.b13 XH2.b1 blank allocate]; reflexivity]|].
  eapply Next; [apply head_any; [apply XH2.r1|cbn [view write XH2.b13 XH2.b1 blank allocate]; reflexivity]|].
  eapply Next; [apply XH2.data_on; [apply XH2.r1|cbn [view write XH2.b13 XH2.b1 blank allocate]; reflexivity]|].
  apply Done.
Qed.

(** E1 and E2 hold on it as well, per stream. *)
Theorem two_chrono_reads_writes :
  XH2.sreq (obs_chrono (told two)) 1 = sreq_evs (told two) 1 /\
  XH2.sreq (obs_chrono (told two)) 3 = sreq_evs (told two) 3 /\
  XH2.srsp (obs_chrono (told two)) 1 = srsp_evs (told two) 1 /\
  XH2.srsp (obs_chrono (told two)) 3 = srsp_evs (told two) 3.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

(** So the verdict can be taken on the history as it happened, not only
    on the per-stream tidy-up. *)
Theorem two_safehf_chrono :
  SafeHF vok1 vfull1 final1 (h2obs aid (obs_chrono (told two)) [1; 3] (srv_of (told two) [1; 3])).
Proof. split; [h2safe|split; reflexivity]. Qed.

(** And the tidy-up kept the per-stream projections, which is why the
    two verdicts agree here. *)
Theorem two_same_streams :
  XH2.sreq (obs_chrono (told two)) 1 = XH2.sreq (obs_of (told two) [1; 3]) 1 /\
  XH2.sreq (obs_chrono (told two)) 3 = XH2.sreq (obs_of (told two) [1; 3]) 3 /\
  XH2.srsp (obs_chrono (told two)) 1 = XH2.srsp (obs_of (told two) [1; 3]) 1 /\
  XH2.srsp (obs_chrono (told two)) 3 = XH2.srsp (obs_of (told two) [1; 3]) 3.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

(** ** F288: the client's streams, enumerated from the run itself

    [XOneH2.covers] looks at the streams of the observation it is given,
    and [obs_of] only puts the streams of [ks] there, so that check
    cannot see a client stream the projection left out.  This one reads
    the run: every stream the client wrote on, whether or not the server
    has read it, and every stream it read on. *)

Definition cstreams (t : list wev) : list nat :=
  filter (fun i => negb (Nat.eqb i 0))
    (map u_sid (uinsts (said_ Client t) ++ read_units Client t)).
Definition ccovers (t : list wev) (ks : list nat) : bool :=
  forallb (fun i => existsb (Nat.eqb i) ks) (cstreams t).

Theorem one_covered : ccovers (told one) [1] = true /\ scovers (told one) [1] = true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem two_covered : ccovers (told two) [1; 3] = true /\ scovers (told two) [1; 3] = true.
Proof. split; vm_compute; reflexivity. Qed.

(** The check is not the same as [covers], and that is the point: on
    HF-X's [leaving] the client opened stream 3 and the server never read
    it, so a projection with [ks = [1]] drops it - [covers] still says
    yes about what is left, while [ccovers] says no about the run. *)
Theorem covers_not_circular :
  covers (obs_of (told leaving) [1]) [1] = true /\ ccovers (told leaving) [1] = false.
Proof. split; vm_compute; reflexivity. Qed.

(** ** Why tidying per stream could not change the verdict here

    [XOneH2.h2obs] reads the observation only through the per-stream
    projections, the per-stream resets and the coverage check, so two
    observations that agree on those give literally the same
    observation, and therefore the same verdict.  That is the condition
    under which [obs_of]'s tidy-up is harmless; [two_same_streams] is
    exactly this condition on HS642's run. *)

Lemma flat_map_in {A B : Type} (f g : A -> list B) (l : list A) :
  (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof.
  induction l as [|a l IH]; intros H; [reflexivity|].
  cbn [flat_map]. rewrite (H a (or_introl eq_refl)), (IH (fun x I => H x (or_intror I))). reflexivity.
Qed.

Lemma h2obs_same att os os' ks sv :
  (forall s, In s ks -> XH2.sreq os s = XH2.sreq os' s) ->
  (forall s, In s ks -> XH2.srsp os s = XH2.srsp os' s) ->
  (forall s, In s ks -> reset os s = reset os' s) ->
  covers os ks = covers os' ks ->
  h2obs att os ks sv = h2obs att os' ks sv.
Proof.
  intros Eq Er Es Ec.
  assert (Ecreq : creq os ks = creq os' ks)
    by (unfold creq; apply flat_map_in; intros s I; rewrite (Eq s I); reflexivity).
  assert (Erw : rw os ks = rw os' ks)
    by (unfold rw; apply flat_map_in; intros s I; unfold rinsts; rewrite (Er s I); reflexivity).
  unfold h2obs, creads, ccq, ccr. rewrite Ecreq, Erw, Ec.
  rewrite (map_ext_in (fun s => (s, stat (XH2.sreq os s) (reset os s)))
                      (fun s => (s, stat (XH2.sreq os' s) (reset os' s))) ks)
    by (intros s I; rewrite (Eq s I), (Es s I); reflexivity).
  rewrite (map_ext_in (fun s => (s, stat (XH2.srsp os s) (reset os s)))
                      (fun s => (s, stat (XH2.srsp os' s) (reset os' s))) ks)
    by (intros s I; rewrite (Er s I), (Es s I); reflexivity).
  reflexivity.
Qed.
