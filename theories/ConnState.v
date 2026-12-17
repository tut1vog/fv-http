(** * Connection state: position, pauses, routing

    Three things [Stream.stream] and [ReqFwd.be_stream] could not say,
    because both read every request on a connection the same way and
    neither has time:

    - *Position.*  [cstream] and [be_cstream] take a schedule: which
      profile (or back end) reads the request at each position on the
      connection.  First-request validation and double desync are
      schedules.  [cstream_comparable]: profiles alone, scheduled any way
      on either side, never disagree on boundaries; so position only
      matters through a deviation.  [be_cstream_prefix_on] carries the
      pair theorems over to scheduled back ends, and
      [position_decides_cl0] shows a schedule of [BodyDev] deviations
      ([rfc_bdev] first, [cl0_all] after) under which the same forwarded
      request is safe first on the connection and smuggles second.
    - *Time.*  [tstream] reads a connection whose bytes arrive in
      segments, with a pause longer than the receiver's timeout between
      segments.  RFC 9112 §6.3: an incomplete message at a timeout is
      incomplete and the connection closes.  [tstream_rfc_prefix]: a
      receiver that does so reads, up to SP runs, a prefix of what it
      reads without pauses.  The deviation [reuse_after_timeout] answers
      the request it has the head of and keeps reading where the head
      ended; [pause_desync] shows it reading a second request out of the
      first one's content -- the pause-based desync.
    - *Routing.*  [route_each] and [route_first] (route every request by
      its own Host, or the whole connection by the first one's);
      [route_first_ok] says when they agree and [first_request_routing]
      shows a connection where they do not. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete
  Prefix Main Stream Ambiguity NgxReq H1Ser FwdSer ReqFwd Pair Kettle ReqFwdDev BodyDev.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** Position on the connection *)

Fixpoint cstream_fuel (ps : nat -> Profile) (i fuel : nat) (x : bytes) : list request * stop :=
  match fuel with
  | 0 => ([], SWait)
  | S fuel' =>
      match spec (ps i) x with
      | OAccept r rest close =>
          if close then ([r], SClose)
          else let (rs, s) := cstream_fuel ps (S i) fuel' rest in (r :: rs, s)
      | OReject status => ([], SReject status)
      | ONeedMore => ([], SWait)
      end
  end.

Definition cstream (ps : nat -> Profile) (x : bytes) : list request * stop :=
  cstream_fuel ps 0 (S (length x)) x.

Lemma cstream_fuel_const p i fuel x : cstream_fuel (fun _ => p) i fuel x = stream_fuel p fuel x.
Proof.
  revert i x. induction fuel as [|fuel IH]; intros i x; [reflexivity|].
  cbn [cstream_fuel stream_fuel]. destruct (spec p x) as [r rest [|]| |]; try reflexivity.
  rewrite IH. reflexivity.
Qed.

Theorem cstream_const p x : cstream (fun _ => p) x = stream p x.
Proof. apply cstream_fuel_const. Qed.

Lemma cstream_fuel_comparable ps qs fuel :
  forall i x, comparable (fst (cstream_fuel ps i fuel x)) (fst (cstream_fuel qs i fuel x)).
Proof.
  induction fuel as [|fuel IH]; intros i x; [apply comparable_nil_l|].
  cbn [cstream_fuel].
  destruct (spec (ps i) x) as [r1 rest1 c1|s1|] eqn:Ep;
    destruct (spec (qs i) x) as [r2 rest2 c2|s2|] eqn:Eq;
    try apply comparable_nil_l; try apply comparable_nil_r.
  destruct (spec_boundary_unique _ _ x r1 rest1 c1 r2 rest2 c2 Ep Eq) as [Hs ->].
  destruct c1, c2; simpl.
  - left. exists [r2], []. split; [reflexivity|constructor; [exact Hs|constructor]].
  - destruct (cstream_fuel qs (S i) fuel rest2) as [rs s] eqn:Eq2. simpl.
    left. exists [r2], rs. split; [reflexivity|constructor; [exact Hs|constructor]].
  - destruct (cstream_fuel ps (S i) fuel rest2) as [rs s] eqn:Ep2. simpl.
    right. exists [r1], rs. split; [reflexivity|constructor; [apply req_sim_sym; exact Hs|constructor]].
  - destruct (cstream_fuel ps (S i) fuel rest2) as [rsp sp] eqn:Ep2.
    destruct (cstream_fuel qs (S i) fuel rest2) as [rsq sq0] eqn:Eq2.
    apply comparable_cons; [exact Hs|].
    specialize (IH (S i) rest2). rewrite Ep2, Eq2 in IH. exact IH.
Qed.

(** Any two schedules of profiles agree on boundaries: first-request
    validation, or any other change of profile along the connection, is
    harmless for framing as long as every profile is a profile.  The
    double-desync family therefore needs a deviation that depends on
    position, as below. *)
Theorem cstream_comparable ps qs x :
  comparable (fst (cstream ps x)) (fst (cstream qs x)).
Proof. apply cstream_fuel_comparable. Qed.

(** *** Scheduled back ends *)

Fixpoint be_cstream (bes : nat -> backend) (i fuel : nat) (x : bytes)
  : list (bytes * bytes * bytes) :=
  match fuel with
  | 0 => []
  | S fuel' =>
      match bes i x with
      | Some (m, t, b, r) => (m, t, b) :: be_cstream bes (S i) fuel' r
      | None => []
      end
  end.

Lemma be_cstream_const be i fuel x : be_cstream (fun _ => be) i fuel x = be_stream be fuel x.
Proof.
  revert i x. induction fuel as [|fuel IH]; intros i x; [reflexivity|].
  cbn [be_cstream be_stream]. destruct (be x) as [[[[m t] b] r]|]; [rewrite IH|]; reflexivity.
Qed.

Lemma be_cstream_sched bes i fuel x :
  be_cstream bes i fuel x =
  fst (CompSched.sstream (fun j => be_mr (bes j)) (fun j _ => S j) (fun _ => false) fuel i x).
Proof.
  revert i x. induction fuel as [|f IH]; intros i x; [reflexivity|]. cbn [be_cstream CompSched.sstream].
  unfold be_mr. destruct (bes i x) as [[[[m t] b] r]|]; [|reflexivity].
  rewrite IH. destruct (CompSched.sstream _ _ _ f (S i) r). reflexivity.
Qed.

Lemma tcarrier_nosw ws z : CompSched.tcarrier qw_bytes (fun _ => false) ws z = qstream ws.
Proof. induction ws as [|w ws IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Lemma treqs_nosw (ws : list qwrite) : CompSched.treqs (fun _ => false) ws = ws.
Proof. induction ws as [|w ws IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

(** An instance of [CompSched.sched_safe]: the state is the position. *)
Theorem be_cstream_prefix_on (P : qwrite -> Prop) bes fuel : forall i ws,
  (forall j, faithful_on P (bes j)) -> Forall P ws ->
  exists k, k <= length ws /\ be_cstream bes i fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros i ws Hf Hok. rewrite be_cstream_sched, <- (tcarrier_nosw ws []).
  destruct (be_sched_prefix bes (fun j _ => S j) (fun _ => false) (fun _ => false) eq P fuel i ws []
              ltac:(auto) (fun j => proj1 (Hf j)) (fun j => proj2 (Hf j)) (fun _ => eq_refl) Hok)
    as (k & Hk & E & _).
  rewrite treqs_nosw in Hk, E. exists k. auto.
Qed.

(** nginx in front of a back end whose CL.0 deviation depends on the
    position: the pair theorem holds for writes that are safe for every
    deviation in the schedule. *)
Theorem pair_ngx_xspec_sched (ds : nat -> BodyDev) q fuel ws :
  Forall (fun w => ngx_front_ctl w /\
            forall j, bd_skip (ds j) (qw_m w) (qw_t w) = false \/ qw_body w = []) ws ->
  exists k, k <= length ws /\
    be_cstream (fun j => be_xspec (ds j) q) 0 fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H.
  apply (be_cstream_prefix_on (fun w => qw_ok_ctl w /\
           forall j, bd_skip (ds j) (qw_m w) (qw_t w) = false \/ qw_body w = [])).
  - intros j. apply (faithful_on_mono _ (qw_xok (ds j))); [|apply faithful_xspec].
    intros w [Hw Hd]. split; [exact Hw|apply Hd].
  - eapply Forall_impl; [|exact H]. intros w [Hw Hd]. split; [exact (ngx_front_ctl_ok w Hw)|exact Hd].
Qed.

(** *** Position decides

    The back end reads the first request on a connection by the RFC and
    skips the content of every later one.  The forwarded Kettle POST is
    read faithfully when it is first, and smuggles [GET /evil] when it
    follows another request. *)
Definition first_clean (j : nat) : BodyDev := match j with 0 => rfc_bdev | _ => cl0_all end.

Theorem position_decides_cl0 :
  exists w0 w, ngx_front w0 /\ ngx_front w /\
    be_cstream (fun j => be_xspec (first_clean j) strict) 0 3 (qstream [w]) = [qw_view w] /\
    be_cstream (fun j => be_xspec (first_clean j) strict) 0 4 (qstream [w0; w]) =
      [qw_view w0; (s2b "POST", s2b "/x", []); (s2b "GET", s2b "/evil", [])].
Proof.
  destruct (ngx_req lim0 w_prefix) as [m0 t0 v0 fs0 b0 r0 c0| |] eqn:E0;
    [|vm_compute in E0; discriminate E0|vm_compute in E0; discriminate E0].
  destruct (ngx_req lim0 w_cl) as [m t v fs b r c| |] eqn:E;
    [|vm_compute in E; discriminate E|vm_compute in E; discriminate E].
  exists (ngx_fwd ph true one_chunk m0 t0 fs0 false b0), (ngx_fwd ph true one_chunk m t fs false b).
  vm_compute in E0. injection E0 as Hm0 Ht0 Hv0 Hfs0 Hb0 Hr0 Hc0.
  vm_compute in E. injection E as Hm Ht Hv Hfs Hb Hr Hc.
  split; [|split; [|split]].
  - exists ph, true, one_chunk, m0, t0, fs0, false, b0. split; [reflexivity|]. split.
    + subst. vm_compute. reflexivity.
    + cbn. discriminate.
  - exists ph, true, one_chunk, m, t, fs, false, b. split; [reflexivity|]. split.
    + subst. vm_compute. reflexivity.
    + cbn. discriminate.
  - subst. vm_compute. reflexivity.
  - subst. vm_compute. reflexivity.
Qed.

(** ** Time: pauses past the receiver's timeout *)

(** The bytes arrive in segments; between two segments the sender pauses
    longer than the receiver's timeout.  A pause on an empty buffer is an
    idle connection and changes nothing.  A pause on an incomplete
    request: the RFC receiver closes (RFC 9112 §6.3); with
    [reuse_after_timeout] the receiver answers the request whose head it
    has, as if it had no content, and goes on reading where the head
    ended. *)
Fixpoint tstream (p : Profile) (reuse_after_timeout : bool) (fuel : nat) (x : bytes)
  (segs : list bytes) : list request * stop :=
  match fuel with
  | 0 => ([], SWait)
  | S fuel' =>
      match spec p x with
      | OAccept r rest close =>
          if close then ([r], SClose)
          else let (rs, s) := tstream p reuse_after_timeout fuel' rest segs in (r :: rs, s)
      | OReject status => ([], SReject status)
      | ONeedMore =>
          match segs with
          | [] => ([], SWait)
          | s :: segs' =>
              if is_nil_list x then tstream p reuse_after_timeout fuel' s segs'
              else if reuse_after_timeout then
                match head_loop p (S (length x)) x with
                | Ok ((m, t, v), fs) x1 =>
                    let (rs, st) := tstream p reuse_after_timeout fuel' (x1 ++ s) segs' in
                    (mkRequest m t v fs [] [] :: rs, st)
                | _ => ([], SClose)
                end
              else ([], SClose)
          end
      end
  end.

Lemma stream_fuel_succ p fuel : forall y,
  exists t, fst (stream_fuel p (S fuel) y) = fst (stream_fuel p fuel y) ++ t.
Proof.
  induction fuel as [|fuel IH]; intros y; [eexists; reflexivity|].
  cbn [stream_fuel]. destruct (spec p y) as [r rest [|]| |].
  - exists []. reflexivity.
  - destruct (IH rest) as (t & Ht).
    cbn [stream_fuel] in Ht.
    destruct (match spec p rest with
              | OAccept r0 rest0 close =>
                  if close then ([r0], SClose)
                  else let (rs, s) := stream_fuel p fuel rest0 in (r0 :: rs, s)
              | OReject status => ([], SReject status)
              | ONeedMore => ([], SWait)
              end) as [rs1 s1].
    destruct (stream_fuel p fuel rest) as [rs2 s2]. cbn in *. exists t. rewrite Ht. reflexivity.
  - exists []. reflexivity.
  - exists []. reflexivity.
Qed.

Lemma list_prefix_app l1 l2 t : list_prefix l1 l2 -> list_prefix l1 (l2 ++ t).
Proof.
  intros (l2a & t' & -> & H). exists l2a, (t' ++ t). split; [rewrite app_assoc; reflexivity|exact H].
Qed.

Lemma list_prefix_cons r l1 l2 : list_prefix l1 l2 -> list_prefix (r :: l1) (r :: l2).
Proof.
  intros (l2a & t & -> & H). exists (r :: l2a), t. split; [reflexivity|].
  constructor; [|exact H]. unfold req_sim. repeat split; try reflexivity; apply fs_sim_refl.
Qed.

(** An RFC receiver with pauses reads (up to SP runs) a prefix of what it
    reads without them: a pause can end the connection early, never add
    or move a request. *)
Theorem tstream_rfc_prefix p fuel : forall x segs,
  list_prefix (fst (tstream p false fuel x segs)) (fst (stream_fuel p fuel (x ++ concat segs))).
Proof.
  induction fuel as [|fuel IH]; intros x segs; [apply list_prefix_nil|].
  cbn [tstream stream_fuel].
  destruct (spec p x) as [r rest c|s|] eqn:E.
  - rewrite (spec_prefix_accept p x (concat segs) r rest c E). destruct c.
    + cbn. apply list_prefix_cons, list_prefix_nil.
    + specialize (IH rest segs).
      destruct (tstream p false fuel rest segs) as [rs1 s1].
      destruct (stream_fuel p fuel (rest ++ concat segs)) as [rs2 s2].
      cbn in *. apply list_prefix_cons, IH.
  - apply list_prefix_nil.
  - destruct segs as [|s segs']; [apply list_prefix_nil|].
    destruct x as [|b x'].
    + cbn [is_nil_list]. cbn [app concat].
      pose proof (IH s segs') as H. cbn [concat] in H.
      destruct (stream_fuel_succ p fuel (s ++ concat segs')) as (t & Ht).
      cbn [stream_fuel] in Ht. rewrite Ht. apply list_prefix_app, H.
    + apply list_prefix_nil.
Qed.

Corollary tstream_rfc p x segs :
  list_prefix (fst (tstream p false (S (length (x ++ concat segs))) x segs))
              (fst (stream p (x ++ concat segs))).
Proof. apply tstream_rfc_prefix. Qed.

(** The pause-based desync.  The sender (or a front end that streams the
    content as it arrives) sends the head of the Kettle POST, pauses, then
    sends its content.  Without pauses, and for the RFC receiver with the
    pause, there is no [GET /evil]; with [reuse_after_timeout] there is. *)
Definition w_cl_head : bytes := req_of ["POST /x HTTP/1.1"; "Host: a"; "Content-Length: 31"] [].

Lemma w_cl_split : w_cl = w_cl_head ++ w_prefix.
Proof. vm_compute. reflexivity. Qed.

Theorem pause_desync :
  map req_target (fst (stream strict w_cl)) = [s2b "/x"] /\
  tstream strict false 4 w_cl_head [w_prefix] = ([], SClose) /\
  map req_target (fst (tstream strict true 4 w_cl_head [w_prefix])) = [s2b "/x"; s2b "/evil"].
Proof. split; [|split]; vm_compute; reflexivity. Qed.

(** ** Routing *)

Definition host_of (r : request) : bytes := hd [] (field_values s_host (req_fields r)).

Definition route_each (rs : list request) : list bytes := map host_of rs.

Definition route_first (rs : list request) : list bytes :=
  match rs with
  | [] => []
  | r :: _ => map (fun _ => host_of r) rs
  end.

Theorem route_first_ok rs :
  route_first rs = route_each rs <-> Forall (fun r => host_of r = host_of (hd r rs)) rs.
Proof.
  destruct rs as [|r0 rs]; cbn; [split; auto|].
  unfold route_each. cbn [map].
  split.
  - intros H. injection H as H. constructor; [reflexivity|].
    revert H. clear. induction rs as [|r rs IH]; intros H; [constructor|].
    cbn in H. injection H as H1 H2. constructor; [symmetry; exact H1|apply IH, H2].
  - intros H. apply Forall_inv_tail in H as Hrs. clear H. f_equal.
    induction Hrs as [|r rs Hr _ IH]; [reflexivity|]. cbn. rewrite Hr. f_equal. exact IH.
Qed.

Definition w_two_hosts : bytes :=
  req_of ["GET /a HTTP/1.1"; "Host: a"] [] ++ req_of ["GET /b HTTP/1.1"; "Host: b"] [].

(** Every profile reads the same two requests; routing by the first one
    sends the second to the wrong host. *)
Theorem first_request_routing :
  route_each (fst (stream strict w_two_hosts)) = [s2b "a"; s2b "b"] /\
  route_first (fst (stream strict w_two_hosts)) = [s2b "a"; s2b "a"].
Proof. split; vm_compute; reflexivity. Qed.
