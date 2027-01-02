(** * SK-Q7-E1-C: connections with a push, in the interface of SD 2.3

    With every rule of the formal domain ([SKH2Push23.Full23]), on
    [SKH2PushEx.push_c]:
    - [full_push23]: all three responses are used, the one on stream 2 for
      the promised request, and that one was made before its promise was
      said.  Every prefix is [Trusted_of], and it is an execution of an
      independent server;
    - [reused23]: the content of stream 2 is used for the client's own
      request on stream 3: a desync.  Whether RFC 9111 allows it is E3.

    By the rules on the connection ([HConf]), on [SKH2PushServeEx.mixed_c]:
    - [mixed23]: a request, a push that is used and one that is refused;
    - [late_ask23], [misfiled23]: without the one or the other duty of the
      server there is a desync.

    Where the time of sending and the time of use differ, [gap_c], again
    with every rule:
    - [gap23]: the server makes a response for the promised request and
      writes it on stream 1, its HEADERS before the promise; the client uses
      it for the promised request.  By the time of sending it is a desync,
      by the time of use it is none.  Neither end goes by the stream.

    No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import FSEarly Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFXH2Unit HFXH2Wire HFXH2Free HFXH2Into HFXH2Ex TRCommon TRFreeTwo TRFreeRun TRUnits2 TRMade2 TRMade2Ex TRRelay TRSides TRTalk FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp SKH2Push SKH2PushDuty SKH2PushEx SKH2PushServe SKH2PushServeEx FSH2Push FSPush23 FS23H2 FS23H2Old FS23Read FS23Nine FS23Trust SKH2Push23.
From FvHttp Require HFH2Frames HFH2Fields HFH2Message HFHpack FSPush23Ex FSH3Push.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).
Local Abbreviation TReq := FSH3Push.TReq.
Local Abbreviation TPush := FSH3Push.TPush.
Local Abbreviation Promise_ q fs := (HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Promise q) fs)).
Local Abbreviation conn := TRMade2.conn.
Local Abbreviation base := HFH2Fields.base.
Local Abbreviation known := (fun _ : endpoint => gets_).
Local Abbreviation Full o v r := (Full23 base known o v r lims tops).

Lemma lift_use t p n : Takes t p n -> Takes2 (lift t) p (lane n).
Proof. intros T. apply lift_takes. eauto. Qed.

(** ** In the formal domain *)
Theorem full_push23 o v r : Full o v r (lift before_) /\ hconn (lift before_) = push_c /\ By_lane2 (lift before_) /\ Serves2 (lift before_) /\ Premature before_ /\
  Takes2 (lift before_) 43 (TReq 1) /\ Takes2 (lift before_) 87 (TPush 2) /\ Takes2 (lift before_) 88 (TReq 3) /\
  (exists B, HKept (PServerEnd base known o v r lims tops) B /\ One_way viewh B /\ B (lift before_)) /\ forall rl cc sc x y, lift before_ = x ++ y -> Trusted_of rl cc sc Http2 x.
Proof.
  destruct (FSPush23Ex.early_content o v r) as (Fc & Pm & _). destruct (push_before v r) as (C & E & F & O & _). pose proof C as ((s & R) & _).
  assert (S : Serves2 (lift before_)) by (apply serves_back; split; [apply makesb_ok; vm_compute; reflexivity|exact (proj1 (sends_own _ _ R) O)]).
  pose proof (full_back _ _ _ _ _ _ _ _ Fc) as Fu. pose proof (lift_lane _ F) as Fl. split; [exact Fu|]. split; [now rewrite lift_conn|]. split; [exact Fl|]. split; [exact S|]. split; [exact Pm|].
  split; [apply (lift_use _ 43 1), takes_ok; vm_compute; reflexivity|]. split; [apply (lift_use _ 87 2), takes_ok; vm_compute; reflexivity|]. split; [apply (lift_use _ 88 3), takes_ok; vm_compute; reflexivity|].
  split; [exact (full_served23 _ _ _ _ _ _ _ _ Fu S)|exact (full_trusted23 _ _ _ _ _ _ _ _ Fu Fl S)].
Qed.
Theorem reused23 o v r : Full o v r (lift reused_) /\ hconn (lift reused_) = push_c /\ Serves2 (lift reused_) /\ ~ By_lane2 (lift reused_) /\ Takes2 (lift reused_) 66 (TReq 3) /\ Desync_on (side2p (lift reused_)).
Proof.
  destruct (push_reused v r) as (C & E & O & G & _). pose proof C as ((s & R) & _). pose proof (FSPush23Ex.push_full o _ _ _ C E) as Fc. pose proof (full_back _ _ _ _ _ _ _ _ Fc) as Fu.
  assert (S : Serves2 (lift reused_)) by (apply serves_back, (serves_late true); split; [exact (founded_makes _ _ _ _ _ C G)|exact (proj1 (sends_own _ _ R) O)]). assert (T : Takes reused_ 66 3) by (apply takes_ok; vm_compute; reflexivity).
  assert (D : Desync_on (side2p (lift reused_))).
  { apply (certain_viol _ reused_); [split; [apply nums_lift|exact (proj1 (proj1 Fu))]|]. destruct (made_at reused_ 66) as [[src c]|] eqn:K; [|vm_compute in K; discriminate K]. pose proof K as K'. apply made_at_ok in K as (k & t0 & Ok & M & _).
    vm_compute in K'. injection K' as <- _. apply (other_number _ 66 3 2 k t0 T Ok M). discriminate. }
  split; [exact Fu|]. split; [now rewrite lift_conn|]. split; [exact S|]. split; [|split; [exact (lift_use _ _ _ T)|exact D]].
  intros F. exact (no_viol23 _ _ _ _ _ (proj1 Fu) F S D).
Qed.

(** ** A push that is used and one that is refused *)
Theorem mixed23 v r : HConf v r lims tops (lift mixed_) /\ hconn (lift mixed_) = mixed_c /\ By_lane2 (lift mixed_) /\ Serves2 (lift mixed_) /\ (exists txt, In (ISay Client txt (Some (4, Rst))) mixed_c) /\
  (Takes2 (lift mixed_) 72 (TReq 1) /\ Takes2 (lift mixed_) 95 (TPush 2) /\ forall p, ~ Takes2 (lift mixed_) p (TPush 4)) /\ forall rl cc sc x y, lift mixed_ = x ++ y -> Trusted_of rl cc sc Http2 x.
Proof.
  destruct (mixed_served v r) as (C & E & F & S & (_ & _ & Rs) & (T1 & T2 & T4) & _). pose proof (conf_back _ _ _ _ _ C) as Ch. pose proof (lift_lane _ F) as Fl. pose proof (serves_back _ S) as Sl.
  split; [exact Ch|]. split; [now rewrite lift_conn|]. split; [exact Fl|]. split; [exact Sl|]. split; [exact Rs|]. split; [|exact (trusted23 _ _ _ _ _ Ch Fl Sl)].
  split; [exact (lift_use _ _ _ T1)|]. split; [exact (lift_use _ _ _ T2)|]. intros p T. apply lift_takes in T as (n & Q & T). apply (T4 p). change (TPush 4) with (lane 4) in Q. apply lane_inj in Q as <-. exact T.
Qed.
Theorem late_ask23 v r : HConf v r lims tops (lift late_ask_) /\ By_lane2 (lift late_ask_) /\ Takes2 (lift late_ask_) 72 (TReq 1) /\ Sends_own late_ask_ /\ ~ Makes_ok false late_ask_ /\ Desync_on (side2p (lift late_ask_)).
Proof.
  destruct (late_ask v r) as (C & _ & F & S & M & T & D). split; [exact (conf_back _ _ _ _ _ C)|]. split; [exact (lift_lane _ F)|]. split; [exact (lift_use _ _ _ T)|]. split; [exact S|]. split; [exact M|]. exact (proj2 (late_same _ _ _ _ _ C F) D).
Qed.
Theorem misfiled23 v r : HConf v r lims tops (lift misfiled_) /\ By_lane2 (lift misfiled_) /\ Takes2 (lift misfiled_) 95 (TPush 2) /\ Makes_ok false misfiled_ /\ ~ Sends_own misfiled_ /\ Desync_on (side2p (lift misfiled_)).
Proof.
  destruct (misfiled v r) as (C & _ & F & M & S & T & D). split; [exact (conf_back _ _ _ _ _ C)|]. split; [exact (lift_lane _ F)|]. split; [exact (lift_use _ _ _ T)|]. split; [exact M|]. split; [exact S|]. exact (proj2 (late_same _ _ _ _ _ C F) D).
Qed.

(** ** Sent before the promise, used after it *)
Definition gap_moves := hello_ ++ passes Client (HFXH2Ex.head_ 1 5 (HFXH2Ex.get_ ++ auth (B "a"))) ++ passes Server (HFXH2Ex.head_ 1 4 HFXH2Ex.ok_) ++
  passes Server (promise_ 1 2 (HFXH2Ex.get_ ++ auth (B "a"))) ++ passes Server (HFXH2Ex.data_ 1 1 (B "page")) ++
  passes Server (HFXH2Ex.head_ 2 4 HFXH2Ex.ok_) ++ passes Server (HFXH2Ex.data_ 2 1 (B "css")).
Definition gap_c : list iev := Eval vm_compute in trace_ gap_moves.
Lemma gap_is : gap_c = trace_ gap_moves. Proof. vm_compute. reflexivity. Qed.
Theorem gap_conf v r : PConf v r lims tops gap_c.
Proof. rewrite gap_is. apply pconf_there; [vm_compute; discriminate|]. intros who. destruct who, (v _), (r _); vm_compute; reflexivity. Qed.
Import HFH2Fields HFH2Message HFH2Frames.
Theorem gap_rules o : Rules base known o gap_c.
Proof.
  assert (P : proms gap_c = [(1, 2, get_by (B "a"))]) by (vm_compute; reflexivity). split; [split; [exact (never_off (fun _ => LShould) (fun _ => Lit) lims tops _ (gap_conf _ _))|]|]; [|split; [apply FSPush23Ex.halts_is; destruct o; vm_compute; reflexivity|split; [|split]]].
  - intros i. destruct (Nat.eq_dec i 1) as [->|N1].
    + replace (said_on Client 1 gap_c) with [Head true (get_by (B "a"))] by (vm_compute; reflexivity). split; [intros f fs rest [= <- <- <-]; exists (B "GET"); apply get_valid; auto|]. intros _ _. eexists _, _. apply get_request. auto.
    + rewrite (said_quiet [1] Client i gap_c); [split; discriminate|vm_compute; reflexivity|]. intros [<-|[]]; auto.
  - intros i m. destruct (Nat.eq_dec i 1) as [->|N1].
    + replace (said_on Server 1 gap_c) with [Head false (status_ (B "200")); Chunk true (B "page")] by (vm_compute; reflexivity). replace (heard_on Server 1 gap_c) with [Head true (get_by (B "a"))] by (vm_compute; reflexivity). intros _ M _. replace m with (B "GET") by (vm_compute in M; injection M as <-; reflexivity). eexists _, _. apply ok_response.
    + destruct (Nat.eq_dec i 2) as [->|N2]; [intros _ M; vm_compute in M; discriminate M|]. rewrite (said_quiet [1; 2] Server i gap_c); [intros X; discriminate X|vm_compute; reflexivity|]. intros [<-|[<-|[]]]; auto.
  - intros i q txt fs I. apply proms_in in I. rewrite P in I. destruct I as [I|[]]. injection I as <- <- <-. exact get_promised.
  - intros i q txt fs m I _ M. apply proms_in in I. rewrite P in I. destruct I as [I|[]]. injection I as <- <- <-. replace m with (B "GET") by (vm_compute in M; injection M as <-; reflexivity).
    replace (said_on Server 2 gap_c) with [Head false (status_ (B "200")); Chunk true (B "css")] by (vm_compute; reflexivity). eexists _, _. apply ok_response.
Qed.
(** The server's octets from 24 to 34 are the HEADERS on stream 1, those
    from 34 to 53 the promise, those from 53 to 66 the DATA on stream 1.
    Both responses are made for the promised request. *)
Definition gap_w : list rev2 := weave (fun n => if n =? 20 then [Some 2; Some 2] else []) (fun a => if a <? 66 then 0 else 1) [] gap_c.
Definition gap_u : list rev2 := use 24 34 2 ++ use 53 66 2.
Definition gap_ : list rev2 := gap_w ++ gap_u.
Theorem gap23 o v r : Full o v r (lift gap_) /\ PushConf21 base known o v r lims tops gap_ /\ hconn (lift gap_) = gap_c /\ ~ By_lane2 (lift gap_) /\ ~ Puts_own (lift gap_) /\ Takes2 (lift gap_) 24 (TPush 2) /\
  PDesync false gap_ /\ forall rl cc sc x y, lift gap_ = x ++ y -> Trusted_of rl cc sc Http2 x.
Proof.
  assert (E : conn gap_ = gap_c) by (vm_compute; reflexivity). pose proof (goes_pconf gap_ _ v r ltac:(vm_compute; reflexivity) E (gap_conf v r)) as C.
  assert (Fc : PushConf21 base known o v r lims tops gap_).
  { split; [exact C|]. rewrite E. split; [apply gap_rules|]. intros i q txt fs kp I N. destruct N. rewrite E in I. destruct (read_in _ _ _ _ _ I (pconf_consistent _ _ _ _ _ (gap_conf v r) Client)) as (txt' & J). exact (proj1 (proj2 (proj2 (proj2 (gap_rules o)))) _ _ _ _ J). }
  pose proof (full_back _ _ _ _ _ _ _ _ Fc) as Fu. assert (T : Takes gap_ 24 2) by (apply takes_ok; vm_compute; reflexivity). pose proof (lift_use _ _ _ T) as Tl. change (lane 2) with (TPush 2) in Tl.
  assert (Sp : Spoken gap_ 24 0 1) by (apply (owner_ok 24 0 1 gap_ []); vm_compute; reflexivity).
  assert (D : PDesync false gap_).
  { apply (push_verdict _ _ _ _ false _ C). exists 24, 2, 0. split; [exact T|]. split; [now exists 1|]. intros (t0 & (t3 & Et & _) & [Bg|(i & a & z & P & L)]).
    - refine (no_ask _ _ _ _ _ 2 (proj2 C) eq_refl _). rewrite Et, conn_app. now apply begun_stays.
    - assert (Q : prows 0 (isaid Server (conn gap_)) = [(34, 53, 1, 2)]) by (vm_compute; reflexivity). unfold promise_at in P. rewrite Q in P. destruct P as [P|[]]. injection P as <- <- _. lia. }
  assert (Nd : ~ Desync_on (side2p (lift gap_))).
  { intros X. apply (proj1 (quiet23 _ _ _ _ _ (proj1 Fu))) in X as (p & x & k & Tx & O & N). apply N. destruct (proj1 Fu) as ((s & R) & _). destruct (octet2_made _ _ _ _ R O) as (src & h0 & M).
    assert (Es : src = Some (TPush 2)). { pose proof (made2_nth _ _ _ _ M) as Q. replace (hmakes (lift gap_)) with [Some (TPush 2); Some (TPush 2)] in Q by (vm_compute; reflexivity). destruct k as [|[|k]]; cbn in Q; [congruence|congruence|destruct k; discriminate Q]. } subst src.
    assert (W : existsb (fun e => match e with HTake _ _ => true | _ => false end) (lift gap_w) = false) by (vm_compute; reflexivity).
    assert (Nw : forall p' x', ~ In (HTake p' x') (lift gap_w)) by (intros p' x' I; rewrite (proj2 (existsb_exists _ _)) in W; [discriminate W|]; eexists; split; [exact I|reflexivity]).
    assert (Ex : x = TPush 2). { apply lift_takes in Tx as (n & -> & Tx). unfold Takes, gap_ in Tx. apply in_app_or in Tx as [Tx|Tx]; [destruct (Nw p (lane n)); unfold lift; apply in_map_iff; exists (RTake p n); auto|].
      unfold gap_u, use in Tx. apply in_app_or in Tx as [Tx|Tx]; apply in_map_iff in Tx as (p' & [= _ <-] & _); reflexivity. } subst x.
    exists h0. split; [exact M|]. assert (G : Given (hconn (lift gap_w)) 2) by (exists 1, 34, 53; rewrite lift_conn; unfold promise_at; replace (prows 0 (isaid Server (conn gap_w))) with [(34, 53, 1, 2)] by (vm_compute; reflexivity); now left).
    unfold gap_ in *. rewrite lift_app in *. split; [rewrite hconn_app; now apply given_more|]. intros (a & e & b & Eq & (n & ->) & Z). apply Z. symmetry in Eq. apply app_eq_app in Eq as (l & [[A _]|[A Q]]).
    - rewrite A, hconn_app. now apply given_more.
    - destruct l as [|e l]; [rewrite app_nil_r in A; now rewrite <- A|]. injection Q as <- _. destruct (Nw p n). rewrite A. apply in_elt. }
  split; [exact Fu|]. split; [exact Fc|]. split; [now rewrite lift_conn|]. split; [|split; [|split; [exact Tl|split; [exact D|]]]].
  - intros F. destruct (F _ _ Tl) as (i & Q & H). change (TPush 2) with (lane 2) in Q. apply lane_inj in Q as <-. assert (Sl : Says2 (lift gap_) 24 0 1).
    { destruct Sp as (a & txt & y & b & kd & Eq & K & L). exists (lift a), txt, y, (lift b), kd. rewrite Eq, lift_conn, lift_app. auto. } pose proof (says2_lane _ _ _ _ _ _ _ _ _ (proj1 Fu) Sl H). discriminate.
  - intros S. assert (Sl : Says2 (lift gap_) 24 0 1) by (destruct Sp as (a & txt & y & b & kd & Eq & K & L); exists (lift a), txt, y, (lift b), kd; rewrite Eq, lift_conn, lift_app; auto). destruct (proj1 (proj1 Fu)) as (s & R).
    assert (O : Octet2 (lift gap_) 24 0) by (apply octet_says; now exists 1). destruct (octet2_made _ _ _ _ R O) as (src & h0 & M). pose proof (puts_source _ _ _ _ _ _ S Sl M) as Q. apply made2_nth in M. rewrite Q in M. vm_compute in M. discriminate M.
  - intros rl cc sc. exact (right23 _ _ _ _ _ rl cc sc (proj1 Fu) Nd).
Qed.
