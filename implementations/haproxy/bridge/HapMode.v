(** * IV306: when HAProxy reads another request on a connection, and when not

    [HapNext.keeps] is the condition in [h1s_destroy] (src/mux_h1.c 1092)
    under which a connection waits for another request.  One part of it,
    [H1S_F_WANT_KAL], is decided earlier.  Here is how, for a frontend
    connection, from HAProxy 3.5.0:

    - [h1s_new] (958) sets it; nothing else does;
    - [h1_set_cli_conn_mode] (1594) runs once when the request's header
      section was read ([PReq]) and once for each header section written to
      the client ([PRes]); it can only take the flag away;
    - three places in the output of a header section (2939, 2945, 2952) and
      [h1_report_glitch] (527) take it away too ([PForce]);
    - [h1_update_res_conn_value] (1757) says what the client is told.

    So where the model goes on to another request ([HapNext.Next]) and the
    flag has a [History], the last request was read to its end, allowed it,
    and was not answered with "close" ([goes_on]); where one of these fails
    there is no [Next] ([stops]), which says nothing of paths that [HapNext]
    leaves out.  The other direction does not hold: the mode may turn to
    close without the client having been told ([stops_unsaid]).

    These are functions of the code, read and not proved (IV-O300-2).  Nothing
    here speaks of a second reader, or of a definition of safety.  That the
    bits [CONN_CLO], [CONN_KAL] and [VER_11] are what the Connection field
    and the version say is not in here either: [HeadSpec.HeadReads] does not
    speak of the flags.  For the flags of the reference reader it is proved
    (theories/HapConn.v).  No HTTP and no axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HapNext.
Import ListNotations.
Local Open Scope N_scope.

(** include/haproxy/h1.h 87 to 91, by the number of the bit *)
Definition VER_11 (f : N) : bool := N.testbit f 4.
Definition CONN_CLO (f : N) : bool := N.testbit f 5.
Definition CONN_KAL (f : N) : bool := N.testbit f 6.
Definition CONN_UPG (f : N) : bool := N.testbit f 7.
Definition XFER_LEN (f : N) : bool := N.testbit f 8.

(** [H1S_F_WANT_MSK] *)
Inductive want := WKal | WClo | WTun.
Definition is_kal (w : want) : bool := match w with WKal => true | _ => false end.

(** A header section written to the client: [p_fl], its [h1m->flags];
    [p_tun]: status 101, or 2xx to a CONNECT; [p_hclose]: "option
    httpclose".  [stop]: the frontend is stopping, and this connection is
    one of those to close. *)
Record pres := PR { p_fl : N; p_tun : bool; p_hclose : bool; p_stop : bool }.
Inductive mstep := PReq (fl : N) (stop : bool) | PRes (p : pres) | PForce (w : want).

Definition stopping (stop : bool) (w : want) : want := match w with WKal => if stop then WClo else WKal | _ => w end.
Definition req_keeps (fl : N) : bool := (VER_11 fl || CONN_KAL fl) && negb (CONN_CLO fl).
Definition res_keeps (p : pres) : bool := negb (p_tun p) && XFER_LEN (p_fl p) && negb (CONN_CLO (p_fl p)) && (CONN_KAL (p_fl p) || negb (p_hclose p)).
Definition set_mode (w : want) (s : mstep) : want :=
  match s with
  | PReq fl stop => stopping stop (if negb (VER_11 fl || CONN_KAL fl) || CONN_CLO fl then WClo else w)
  | PRes p => stopping (p_stop p) (if p_tun p then WTun else match w with
      | WKal => if negb (XFER_LEN (p_fl p)) || CONN_CLO (p_fl p) then WClo else if negb (CONN_KAL (p_fl p)) && p_hclose p then WClo else WKal
      | _ => w end)
  | PForce w' => match w' with WKal => w | _ => w' end
  end.
(** From [h1s_new] on. *)
Definition mode (l : list mstep) : want := fold_left set_mode l WKal.

(** What the client is told, after the step [p]: [rq]: the request's
    flags. *)
Inductive said := SNone | SKeep | SClose.
Definition announce (w : want) (rq : N) (p : pres) : said :=
  if CONN_UPG (p_fl p) then SNone else match w with
  | WTun => SNone
  | WKal => if VER_11 (p_fl p) && VER_11 rq then SNone else SKeep
  | WClo => if VER_11 (p_fl p) then SClose else SNone
  end.

(** ** The flag is only ever taken away *)
Definition lets (s : mstep) : bool :=
  match s with PReq fl stop => req_keeps fl && negb stop | PRes p => res_keeps p && negb (p_stop p) | PForce w => is_kal w end.

Lemma set_kal w s : set_mode w s = WKal <-> w = WKal /\ lets s = true.
Proof.
  destruct s as [fl stop|[fl tun hc stop]|w']; cbn [set_mode lets p_fl p_tun p_hclose p_stop]; unfold req_keeps, res_keeps; cbn [p_fl p_tun p_hclose p_stop].
  - destruct w, stop, (VER_11 fl), (CONN_KAL fl), (CONN_CLO fl); cbn; intuition discriminate.
  - destruct w, stop, tun, hc, (XFER_LEN fl), (CONN_KAL fl), (CONN_CLO fl); cbn; intuition discriminate.
  - destruct w, w'; cbn; intuition discriminate.
Qed.

Lemma fold_kal l : forall w, fold_left set_mode l w = WKal <-> w = WKal /\ forallb lets l = true.
Proof.
  induction l as [|s l IH]; intros w; cbn [fold_left forallb]; [intuition|]. rewrite IH, set_kal, andb_true_iff. tauto.
Qed.

Theorem mode_kal l : mode l = WKal <-> forallb lets l = true.
Proof. unfold mode. rewrite fold_kal. tauto. Qed.

(** ** Reading on *)
Section ON.
Variables (K : Type) (kf : K -> N).

(** The history [l] of the stream [s]: the request's own pass is in it, and
    the flag at the end is what the steps made of it.  That a state of the
    program has one is not shown here (IV-O310-1); [goes_on] and [stops]
    take it as given. *)
Definition History (s : h1s) (l : list mstep) : Prop :=
  s_kal s = is_kal (mode l) /\ exists stop, In (PReq (m_flags (s_req s)) stop) l.

Theorem goes_on cap c w d e c' s l : At K kf c w -> Next cap c d e c' -> c_h1s c = Some s -> History s l ->
  d_st K w = MDone /\ d_eos K w = false /\ (d_curr K w = 0 \/ s_bodyless s = true) /\ s_rdone s = true /\ req_keeps (d_flags K w) = true /\
  forall a p b, l = a ++ PRes p :: b -> res_keeps p = true /\ forall rq, announce (mode (a ++ [PRes p])) rq p <> SClose.
Proof.
  intros [_ Ae _ (s0 & Es0 & (M1 & _ & M3 & _ & M5) & _ & _)] N Es (Hk & stop & Hi). rewrite Es in Es0. injection Es0 as <-.
  destruct (next_c _ _ _ _ _ N) as (s1 & old & Es1 & Ke & Eo & _). rewrite Es in Es1. injection Es1 as <-.
  unfold keeps, short_clen in Ke. rewrite !andb_true_iff in Ke. destruct Ke as [[[[[_ Sh] _] Kl] Dn] Rd].
  assert (D : d_st K w = MDone) by (rewrite <- M1; destruct (m_state (s_req s)); try discriminate Dn; reflexivity).
  rewrite D in M5. rewrite Hk in Kl. assert (Mk : mode l = WKal) by (destruct (mode l); try discriminate Kl; reflexivity).
  apply mode_kal in Mk. rewrite forallb_forall in Mk.
  split; [exact D|]. split; [congruence|]. split.
  { rewrite <- M3. apply negb_true_iff, orb_false_iff in Sh as [Sh _]. apply andb_false_iff in Sh as [Sh|Sh]; [left; apply negb_false_iff, N.eqb_eq in Sh; exact Sh|right; apply negb_false_iff in Sh; exact Sh]. }
  split; [exact Rd|]. split.
  { pose proof (Mk _ Hi) as X. cbn [lets] in X. apply andb_true_iff in X as [X _]. rewrite <- M5. exact X. }
  intros a p b El. assert (Hp : lets (PRes p) = true) by (apply Mk; rewrite El; apply in_or_app; right; left; reflexivity).
  split; [cbn [lets] in Hp; apply andb_true_iff in Hp; tauto|]. intros rq.
  assert (E : mode (a ++ [PRes p]) = WKal).
  { apply mode_kal. rewrite forallb_app. cbn [forallb]. rewrite Hp. cbn. rewrite andb_true_r. apply forallb_forall. intros x Hx. apply Mk. rewrite El. apply in_or_app. auto. }
  rewrite E. unfold announce. destruct (CONN_UPG _); [discriminate|]. destruct (VER_11 (p_fl p)), (VER_11 rq); cbn; discriminate.
Qed.

(** Where the request, or a response to it, says that the connection ends,
    or the request was not read to its end, or the peer has closed, the
    model has no path to a stream for what is left in the buffer. *)
Theorem stops cap c w s l : At K kf c w -> c_h1s c = Some s -> History s l ->
  d_st K w <> MDone \/ d_eos K w = true \/ req_keeps (d_flags K w) = false \/ (exists p, In (PRes p) l /\ res_keeps p = false) \/ (exists w', In (PForce w') l /\ w' <> WKal) ->
  forall d e c', ~ Next cap c d e c'.
Proof.
  intros A Es H X d e c' N. destruct (goes_on _ _ _ _ _ _ _ _ A N Es H) as (D & Eo & _ & _ & Rk & Rs).
  destruct X as [X|[X|[X|[(p & Hp & X)|(w' & Hw & X)]]]]; [exact (X D)|congruence|congruence| |].
  - apply in_split in Hp as (a & b & ->). destruct (Rs a p b eq_refl) as (Y & _). congruence.
  - destruct (next_c _ _ _ _ _ N) as (s1 & old & Es1 & Ke & _). rewrite Es in Es1. injection Es1 as <-.
    unfold keeps in Ke. rewrite !andb_true_iff in Ke. destruct Ke as [[[_ Kl] _] _]. destruct H as (Hk & _). rewrite Hk in Kl.
    assert (Mk : mode l = WKal) by (destruct (mode l); try discriminate Kl; reflexivity). apply mode_kal in Mk. rewrite forallb_forall in Mk.
    specialize (Mk _ Hw). cbn in Mk. destruct w'; [congruence|discriminate Mk..].
Qed.
End ON.

(** ** What the client is told is not all *)

(** Of the mode functions only, not of a connection's run.  An HTTP/1.1
    request, an HTTP/1.1 response with a known length, and then
    too many glitches: nothing was said, and the connection is not kept.  A
    client that sends another request gets no answer to it. *)
Theorem stops_unsaid : exists l rq p, In (PReq rq false) l /\ In (PRes p) l /\ req_keeps rq = true /\ res_keeps p = true /\
  (forall a b, l = a ++ PRes p :: b -> announce (mode (a ++ [PRes p])) rq p = SNone) /\ mode l = WClo.
Proof.
  exists [PReq 272 false; PRes (PR 276 false false false); PForce WClo], 272, (PR 276 false false false).
  split; [left; reflexivity|]. split; [right; left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity]. intros [|x [|y [|z a]]] b0 E; try discriminate E; [|destruct a; discriminate E]. injection E as <- _. reflexivity.
Qed.

(** An HTTP/1.0 response is not told "close" where the mode is. *)
Theorem old_unsaid : exists w rq p, w = WClo /\ VER_11 (p_fl p) = false /\ announce w rq p = SNone.
Proof. exists WClo, 256, (PR 260 false false false). repeat split. Qed.

(** The premises of [goes_on] hold together: a request with
    "Connection: keep-alive" left unsaid, a response of known length. *)
Theorem goes_on_wit : exists (w : dst unit) c s c' l, At unit (fun _ => INIT_FL) c w /\ Next 1024 c [Byte.x47] false c' /\ c_h1s c = Some s /\ History s l /\ d_flags unit w = 272 /\
  In (PRes (PR 276 false false false)) l.
Proof.
  set (g := (None, [], [], []) : given). set (s := H1s (H1m MDone 0 272 0 0 0 (-2) 0) true true false true false g).
  set (c := H1c [] CRunning false false (Some s)).
  exists (DSt unit [] MDone 0 tt 272 0 0 None [] [] [] true false DBlk), c, s, (h1s_new (s_req s) (H1c [Byte.x47] CIdle false false None)), [PReq 272 false; PRes (PR 276 false false false)].
  split; [constructor; try reflexivity; exists s; repeat split|]. split.
  { eapply (NextNew 1024 c _ _ s); [reflexivity| | | | | |].
    - apply (IdleRecv 1024 (h1s_destroy c s) [] (H1c [] CIdle false false None) [Byte.x47]); [exact (Idle0 1024 _)|reflexivity|reflexivity|discriminate|cbn; lia].
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - discriminate.
    - intros (z & E). discriminate E. }
  split; [reflexivity|]. split; [split; [reflexivity|exists false; left; reflexivity]|]. split; [reflexivity|right; left; reflexivity].
Qed.
