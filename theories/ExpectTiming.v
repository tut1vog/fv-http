(** * Expect: 100-continue on one HTTP/1.1 connection, at any timing

    RFC 9110 §10.1.1 leaves the timing of an [Expect: 100-continue]
    exchange open on both sides.  The client may send the content before
    any response arrives (#205), must not wait indefinitely (#206), stops
    sending the content when it sees a final response, or sends it anyway;
    after a 417 it repeats the request without the expectation (#207).
    The server may omit the 100 (#209), must not wait for the content
    before sending it (#213), and when it answers with a final status
    before reading the content either closes or goes on reading (#211;
    RFC 9112 §9.6).  Which of these happens on a given connection depends
    on when bytes arrive, which a byte-level reader cannot see.

    This file gives each request on the connection a client action and a
    server action, chosen independently, so that every interleaving is
    some pair of schedules:

    - client ([cact]): [CSend] (the whole request: before the 100, after
      it, after a timeout, or after a final response it ignored),
      [CAbortClose n] (only the first [n] bytes, then the connection is
      closed), [CAbortReuse n] (only the first [n] bytes, then the next
      request on the same connection);
    - server ([sact]): [S100Read] (100, then the content), [SFinalRead]
      (an early final response, then read and discard the content),
      [SFinalClose] (an early final response, then close),
      [SFinalSkip] (an early final response, then the next request where
      the head ended -- the CL.0 deviation).

    [expect_timing_safe]: whatever the timing, as long as the client never
    reuses a connection after stopping the content and the server never
    skips it, the back end reads a prefix of the requests the client sent
    in full -- the pair theorem with the timing quantified away.  The two
    excluded actions are each enough to desync, at a timing the RFC
    allows: [expect_abort_reuse_desyncs] (0.CL: the next request is read
    as the content) and [expect_skip_smuggles] (CL.0: the content is read
    as a request). *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Prefix Stream H1Ser FwdSer ReqFwd Pair Ambiguity ReqFwdDev BodyDev Expect ConnState.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** Actions *)

Inductive cact := CSend | CAbortClose (n : nat) | CAbortReuse (n : nat).
Inductive sact := S100Read | SFinalRead | SFinalClose | SFinalSkip.

(** The bytes the client puts on the connection. *)
Fixpoint cwire (ws : list (qwrite * cact)) : bytes :=
  match ws with
  | [] => []
  | (w, CSend) :: ws' => qw_bytes w ++ cwire ws'
  | (w, CAbortClose n) :: _ => firstn n (qw_bytes w)
  | (w, CAbortReuse n) :: ws' => firstn n (qw_bytes w) ++ cwire ws'
  end.

(** The requests it sent in full, before any close. *)
Fixpoint csent (ws : list (qwrite * cact)) : list qwrite :=
  match ws with
  | [] => []
  | (w, CSend) :: ws' => w :: csent ws'
  | (_, CAbortClose _) :: _ => []
  | (_, CAbortReuse _) :: ws' => csent ws'
  end.

(** How the server reads at each position. *)
Definition be_sact (q : Profile) (a : sact) : backend :=
  match a with
  | S100Read | SFinalRead => be_spec q
  | SFinalClose => be_eclose (fun _ _ => true) q
  | SFinalSkip => be_xspec cl0_all q
  end.

(** The client's side condition: a forwarded request, and an abort stops
    strictly inside it and closes. *)
Definition c_ok (wa : qwrite * cact) : Prop :=
  qw_ok_ctl (fst wa) /\
  match snd wa with
  | CSend => True
  | CAbortClose n => n < length (qw_bytes (fst wa))
  | CAbortReuse _ => False
  end.

(** ** Any timing *)

Lemma be_sact_close q a : a <> SFinalSkip -> faithful_close_on qw_ok_ctl (be_sact q a).
Proof.
  intros Ha. destruct a; cbn [be_sact]; try congruence.
  - apply faithful_close_wider, faithful_ctl_spec.
  - apply faithful_close_wider, faithful_ctl_spec.
  - apply faithful_eclose.
Qed.

Lemma be_sact_none q a x : a <> SFinalSkip -> be_spec q x = None -> be_sact q a x = None.
Proof.
  intros Ha H. destruct a; cbn [be_sact]; try congruence.
  unfold be_eclose. rewrite H. reflexivity.
Qed.

Lemma firstn_strict_prefix (x : bytes) n :
  n < length x -> x = firstn n x ++ skipn n x /\ skipn n x <> [].
Proof.
  intros H. split; [symmetry; apply firstn_skipn|].
  intros E. apply (f_equal (@length _)) in E. rewrite length_skipn in E. cbn in E. lia.
Qed.

Lemma be_cstream_nil bes i fuel :
  (forall j, bes j [] = None) -> be_cstream bes i fuel [] = [].
Proof. intros H. destruct fuel; [reflexivity|]. cbn [be_cstream]. rewrite H. reflexivity. Qed.

Theorem expect_timing_safe q (sa : nat -> sact) fuel : forall i ws,
  (forall j, sa j <> SFinalSkip) -> Forall c_ok ws ->
  exists k, k <= length (csent ws) /\
    be_cstream (fun j => be_sact q (sa j)) i fuel (cwire ws) = map qw_view (firstn k (csent ws)).
Proof.
  induction fuel as [|fuel IH]; intros i ws Hs Hok.
  - exists 0. split; [lia|reflexivity].
  - assert (Hz : forall j, be_sact q (sa j) [] = None).
    { intros j. destruct (be_sact_close q (sa j) (Hs j)) as [Hn _]. exact Hn. }
    destruct ws as [|[w a] ws].
    + exists 0. split; [cbn; lia|]. cbn [cwire be_cstream]. rewrite Hz. reflexivity.
    + inversion Hok as [|? ? [Hw Ha] Hws]; subst. cbn [fst snd] in Hw, Ha.
      destruct a as [|n|n]; [|clear IH|destruct Ha].
      * (* the whole request *)
        cbn [cwire csent be_cstream].
        destruct (be_sact_close q (sa i) (Hs i)) as [_ Hf].
        pose proof (Hf w (cwire ws) Hw) as Hstep.
        destruct (be_sact q (sa i) (qw_bytes w ++ cwire ws)) as [[[[m t] b] r]|] eqn:E.
        -- destruct Hstep as (-> & -> & -> & [->| ->]).
           ++ destruct (IH (S i) ws Hs Hws) as (k & Hk & Hrec).
              exists (S k). split; [cbn; lia|]. cbn [firstn map]. unfold qw_view. rewrite Hrec. reflexivity.
           ++ exists 1. split; [cbn; lia|]. cbn [firstn map]. unfold qw_view.
              rewrite be_cstream_nil; [reflexivity|exact Hz].
        -- exists 0. split; [lia|reflexivity].
      * (* a strict prefix, then close *)
        exists 0. split; [lia|]. cbn [cwire csent be_cstream firstn map].
        destruct (firstn_strict_prefix (qw_bytes w) n Ha) as [Hx Hne].
        rewrite (be_sact_none q (sa i) _ (Hs i) (spec_strict_prefix_none q w _ _ Hw Hx Hne)).
        reflexivity.
Qed.

(** Corollary: the same with the server's actions fixed (no schedule). *)
Corollary expect_timing_safe_const q a fuel ws :
  a <> SFinalSkip -> Forall c_ok ws ->
  exists k, k <= length (csent ws) /\
    be_stream (be_sact q a) fuel (cwire ws) = map qw_view (firstn k (csent ws)).
Proof.
  intros Ha H. destruct (expect_timing_safe q (fun _ => a) fuel 0 ws (fun _ => Ha) H) as (k & Hk & E).
  exists k. split; [exact Hk|]. rewrite <- E, be_cstream_const. reflexivity.
Qed.

(** ** The two excluded actions *)

(** The request the client wants to send next, and a POST with
    [Expect: 100-continue] whose content has the same length. *)
Definition w_evil : qwrite := mkQw hex (s2b "GET") (s2b "/evil") [(s2b "Host", s2b "a")] QLen [].

Definition body30 : bytes := repeat x41 30.

Definition w_post (body : bytes) : qwrite :=
  mkQw hex (s2b "POST") (s2b "/x")
    [(s2b "Host", s2b "a"); (s2b "Expect", s2b "100-continue"); cl_hdr (length body)]
    QLen body.

Definition head_len : nat := length (qw_bytes (w_post body30)) - length body30.

Lemma w_ok :
  qw_ok_ctl w_evil /\ qw_ok_ctl (w_post body30) /\ qw_ok_ctl (w_post (qw_bytes w_evil)) /\
  head_len < length (qw_bytes (w_post body30)).
Proof.
  split; [|split; [|split]];
    try (split; [exact hex_hx_ok|split; [vm_compute; reflexivity|vm_compute; split; reflexivity]]).
  apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.

(** The client sees a final response to the POST, does not send its
    content, and sends [GET /evil] on the same connection.  At every
    server action the RFC allows, the back end reads [GET /evil] as the
    POST's content and never sees a [GET /evil]; the client sent the GET
    in full, the server read only the POST. *)
Theorem expect_abort_reuse_desyncs :
  let ws := [(w_post body30, CAbortReuse head_len); (w_evil, CSend)] in
  csent ws = [w_evil] /\
  forall a, a <> SFinalSkip ->
    be_stream (be_sact strict a) 3 (cwire ws) = [(s2b "POST", s2b "/x", qw_bytes w_evil)].
Proof.
  cbn zeta. split; [reflexivity|].
  intros a Ha. destruct a; try congruence; vm_compute; reflexivity.
Qed.

(** The client sends the content (it did not wait, or the 100 came, or it
    ignored a final response); the server answered early and reads the
    next request where the head ended.  The content, which is a request,
    is read as one.  The three RFC server actions read only the POST. *)
Theorem expect_skip_smuggles :
  let ws := [(w_post (qw_bytes w_evil), CSend)] in
  csent ws = [w_post (qw_bytes w_evil)] /\
  be_stream (be_sact strict SFinalSkip) 3 (cwire ws) =
    [(s2b "POST", s2b "/x", []); (s2b "GET", s2b "/evil", [])] /\
  forall a, a <> SFinalSkip ->
    be_stream (be_sact strict a) 3 (cwire ws) = [(s2b "POST", s2b "/x", qw_bytes w_evil)].
Proof.
  cbn zeta. split; [reflexivity|]. split; [vm_compute; reflexivity|].
  intros a Ha. destruct a; try congruence; vm_compute; reflexivity.
Qed.
