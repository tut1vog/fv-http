(** * FS-III-B, FS53: when a request is there, and what a server knows of it

    Five moments of one request stream.  Each is of the connection and of
    its end, and none is defined by another:

    - StreamCreated, [Created i c]: the client has used a request stream of
      number [i] or higher.  "Before a stream is created, all streams of
      the same type with lower-numbered stream IDs MUST be created" (RFC
      9000 §3.2), so the transport has [i] then, and it may have nothing
      on it;
    - RequestStarted, [FSJoinGap.Opened i c]: the client has written
      something on [i].  By this one SD 2.2 has a request be there;
    - RequestArrived, [FSH3Local.arrived i c]: octets of it have come;
    - MessageStarted, [TRMade3.Begun i c]: the client has written a HEADERS
      or DATA frame there.  By this one SD 2.1 has a request be there;
    - MethodKnown, [FSH3Msg.Knows c i m]: the server has read the header
      section and decoded it.

    [begun_opened], [opened_created], [arrived_opened], [knows_begun],
    [knows_arrived]: what follows from what; [moments_apart]: nothing else
    does, in connections that conform.

    To be there and to be answerable are two questions.  [FSH3Local.need]
    says when a server may begin; [Opened] says when there is a request
    for it to be made for.  Between them there are theorems only:
    - [byte_opened]: under [ByteG] and narrower, whatever a server writes
      on a stream it writes after that request was opened;
    - [stream_unopened]: not under [StreamG], where the server may begin
      when a later stream has come;
    - [allowed_not_made]: that it may begin gives the response no source:
      on one connection that conforms, under every reading, the response
      on stream 0 may be made for 0, for 4 or for nothing.

    A write is of a whole frame here.  A client that has written a part of
    a frame only is not in the model, so nothing is said of it: these are
    not theorems on every beginning of the octets. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HXMade3Put HFXPairEx TRConn3 TRUnits3 TRVia3Ex TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Src FSH3Use FSJoinGap FSH3Msg FSH3Resp.
From FvHttp Require HFXH2PairEx.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation ans := HFXH2PairEx.ans.
Local Abbreviation fields2 := HFXH2PairEx.fields2.
Local Abbreviation len := List.length.

Definition Created (i : nat) (c : list cev) : Prop := exists j, is_req j /\ i <= j /\ said AtClient j (xs c) <> [].

(** ** What follows *)
Theorem opened_created i c : is_req i -> Opened i c -> Created i c. Proof. intros Rq O. exists i. auto. Qed.
Lemma come_some c s i : CRun c s -> arrived i c = true -> 0 < x_come s AtClient i.
Proof.
  intros R. induction R as [|t s e s' R IH S]; [discriminate|]. unfold arrived in *. rewrite existsb_app. intros A. apply orb_true_iff in A as [A|A].
  - specialize (IH A). destruct S as [x s' S| |]; [|exact IH|exact IH]. inversion S; subst; cbn [x_come]; try exact IH.
    destruct (lane_cases w AtClient sid i) as [[_ [-> ->]]|[_ N]]; [rewrite at_lane_here; lia|rewrite at_lane_there by exact N; exact IH].
  - cbn in A. rewrite orb_false_r in A. destruct e as [x| |]; try discriminate A. destruct x; try discriminate A. destruct w; [|discriminate A]. apply Nat.eqb_eq in A as ->. inversion S as [x s1 X| |]; subst. inversion X; subst. cbn. rewrite at_lane_here. lia.
Qed.
Theorem arrived_opened c s i : CRun c s -> arrived i c = true -> Opened i c.
Proof.
  intros R A E. pose proof (come_some _ _ _ R A) as L. destruct (carried _ _ (crun_x _ _ R) AtClient i) as [T _ Le1 Le2]. rewrite E in T. cbn in T. rewrite T in *. cbn in *. lia.
Qed.
Theorem knows_begun c i m : Sound3 AtClient (xs c) -> Knows c i m -> Begun i c.
Proof.
  intros [[P _] _] (j & _ & _ & _ & (a & txt & u & b & E & _ & H & _) & _). exists (txt, u). split; [|destruct u as [|[]| |]; try discriminate H; reflexivity].
  specialize (P i). cbn [opposite] in P. rewrite <- (firstn_skipn (len (heard AtServer i (xs c))) (said AtClient i (xs c))), <- P, E. apply in_or_app. left. apply in_or_app. right. now left.
Qed.
Lemma read_come c s i : CRun c s -> octets (heard AtServer i (xs c)) <> [] -> arrived i c = true.
Proof.
  intros R N. assert (L : 0 < x_come s AtClient i) by (destruct (carried _ _ (crun_x _ _ R) AtClient i) as [_ K _ Le]; cbn [opposite] in K; destruct (octets (heard AtServer i (xs c))) eqn:Z; [now destruct N|cbn in K; lia]).
  clear N. induction R as [|t s e s' R IH S]; [cbn in L; lia|]. unfold arrived in *. rewrite existsb_app. apply orb_true_iff. destruct S as [x s' S| |]; [|left; now apply IH|left; now apply IH]. inversion S; subst; cbn [x_come] in L; try (left; now apply IH).
  destruct (lane_cases w AtClient sid i) as [[_ [-> ->]]|[_ N]]; [right; cbn; now rewrite Nat.eqb_refl|left; apply IH; now rewrite at_lane_there in L by exact N].
Qed.
Theorem knows_arrived c s i m : CRun c s -> Sound3 AtClient (xs c) -> Knows c i m -> arrived i c = true.
Proof.
  intros R [[P _] F] (j & _ & _ & _ & (a & txt & u & b & E & _ & H & _) & _). apply (read_come _ _ _ R). rewrite E, octets_app. cbn [octets flat_map fst].
  specialize (P i). cbn [opposite] in P. assert (I : In (txt, u) (said AtClient i (xs c))) by (rewrite <- (firstn_skipn (len (heard AtServer i (xs c))) (said AtClient i (xs c))), <- P, E; apply in_or_app; left; apply in_or_app; right; now left).
  specialize (F _ _ I). cbn in F. intros Z. apply app_eq_nil in Z as [_ Z]. apply app_eq_nil in Z as [Z _]. exact (F Z).
Qed.

(** ** When the server may begin *)
Theorem byte_opened {ord : bool} v r cfg c c1 i : rle r ByteG = true -> Conf_ ord v r cfg c -> Writes c c1 i -> arrived i c1 = true /\ Opened i c1.
Proof.
  intros L C W. assert (A : arrived i c1 = true).
  { destruct (writes_own _ _ _ W) as (a & txt & u & fs & b & E & Q & M & _). pose proof (proj2 (need_at _ _ _ _ _ _ _ _ _ _ C E Q M)) as N. apply (need_wider _ ByteG) in N; [|exact L]. cbn [need] in N.
    unfold arrived in *. apply existsb_exists in N as (e & I & K). apply existsb_exists. exists e. split; [|exact K]. unfold own in I. apply filter_In in I. tauto. }
  split; [exact A|]. destruct W as (txt & u & fs & c2 & -> & _). destruct C as ((s & R) & _). destruct (crun_split _ _ _ R) as (s1 & R1). exact (arrived_opened _ _ _ R1 A).
Qed.
(** So whatever a client uses on a stream is of a request that it opened. *)
Theorem used_opened {ord : bool} v r cfg t i p n : rle r ByteG = true -> Conf21_ ord v r cfg t -> Takes t i p n -> Opened i (conn t).
Proof.
  intros L C T. pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & C). destruct (take_heard _ _ _ _ _ W T) as [Rq _]. destruct (take_octet _ _ _ _ _ W Sd T) as (k & a & txt & u & fs & b & E & _).
  pose proof (wrun_m _ _ W) as M. rewrite E in M. destruct (put_in_run _ _ _ _ _ M) as [K _]. cbn [carries] in K. apply andb_true_iff in K as [K1 K2].
  assert (Ec : conn t = under a ++ CX (XSay AtServer i txt u fs) :: under b) by (unfold conn; rewrite E, under_app; reflexivity). rewrite Ec.
  apply opened_stays. refine (proj2 (byte_opened _ _ _ _ _ _ L C _)). exists txt, u, fs, (under b). auto.
Qed.

(** ** The moments are not the same *)
Definition only_strange : list cev := greet ++ [strange].
Definition strange_come : list cev := greet ++ [strange; CX (XArrive AtClient 0 2)].
Definition only_later : list cev := greet ++ say_q 4 x62 qb.
Definition only_said : list cev := greet ++ say_q 0 x61 qa.
Definition half_come : list cev := only_said ++ [CX (XArrive AtClient 0 5)].
Definition all_known : list cev := only_said ++ [CX (XArrive AtClient 0 13); CX (XRead AtServer 0 (blocks (blk_ x61)) (UFrame (FHeaders (blk_ x61)))); CX (XDec AtServer (Deliver (sec_ 0 (blk_ x61)) (fields2 qa) None) 0)].
Definition moments_ : list (list cev) := [only_strange; strange_come; only_later; only_said; half_come; all_known].
Lemma moments_conf v r c : In c moments_ -> Conf v r plain c.
Proof.
  intros I. apply plain_conf; cbn [moments_ In] in I.
  - repeat (destruct I as [<-|I]; [vm_compute; reflexivity|]). destruct I.
  - repeat (destruct I as [<-|I]; [ends_play|]). destruct I.
  - unfold fits. generalize (v AtClient); generalize (v AtServer). intros a b. repeat (destruct I as [<-|I]; [destruct a, b, r; vm_compute; reflexivity|]). destruct I.
Qed.
Definition shut (i : nat) (c : list cev) : bool := match said AtClient i (xs c) with [] => true | _ => false end.
Lemma shut_ok i c : shut i c = true -> ~ Opened i c. Proof. unfold shut, Opened. destruct (said AtClient i (xs c)); [auto|discriminate]. Qed.
Lemma unbegun i c : begunb i c = false -> ~ Begun i c. Proof. intros E B. apply begunb_is in B. congruence. Qed.
Lemma unread i c m : heard AtServer i (xs c) = [] -> ~ Knows c i m. Proof. intros E (j & _ & _ & _ & (a & txt & u & b & H & _) & _). rewrite E in H. destruct a; discriminate H. Qed.
Theorem moments_apart : (Created 0 only_later /\ ~ Opened 0 only_later) /\ (Opened 0 only_strange /\ ~ Begun 0 only_strange /\ arrived 0 only_strange = false) /\
  (arrived 0 strange_come = true /\ ~ Begun 0 strange_come) /\ (Begun 0 only_said /\ arrived 0 only_said = false) /\ (Begun 0 half_come /\ arrived 0 half_come = true /\ forall m, ~ Knows half_come 0 m) /\ exists m, Knows all_known 0 m.
Proof.
  split; [split; [exists 4; split; [reflexivity|]; split; [lia|vm_compute; discriminate]|apply shut_ok; vm_compute; reflexivity]|].
  split; [split; [vm_compute; discriminate|]; split; [apply unbegun; vm_compute; reflexivity|vm_compute; reflexivity]|].
  split; [split; [vm_compute; reflexivity|apply unbegun; vm_compute; reflexivity]|].
  split; [split; [apply begunb_is; vm_compute; reflexivity|vm_compute; reflexivity]|].
  split; [split; [apply begunb_is; vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; intros m; apply unread; vm_compute; reflexivity|].
  exists [x47; x45; x54], 0, (sec_ 0 (blk_ x61)), (fields2 qa), None. split; [exists [], (blocks (blk_ x61)), (UFrame (FHeaders (blk_ x61))), []; vm_compute; auto|]. split; [vm_compute; tauto|]. split; vm_compute; reflexivity.
Qed.
Theorem stream_unopened v : Conf v StreamG plain open_ /\ exists c1, Writes open_ c1 0 /\ Created 0 c1 /\ ~ Opened 0 c1.
Proof.
  split; [exact (mark_conf v StreamG)|]. exists (greet ++ say_q 4 x62 qb ++ [CX (XArrive AtClient 4 13)]). split; [|split].
  - exists head_t, (UFrame (FHeaders blk_ok)), (Some (fst (fst ans))), [fin_ 0]. split; [reflexivity|]. split; reflexivity.
  - exists 4. split; [reflexivity|]. split; [lia|vm_compute; discriminate].
  - apply shut_ok. vm_compute. reflexivity.
Qed.
(** ** To be allowed gives no source *)
Theorem allowed_not_made v r src : src = Some 0 \/ src = Some 4 \/ src = None -> exists t, Conf21 v r plain t /\ conn t = full_ /\ (exists i a, Source_of (inner t) i a src /\ i = 0) /\ (Desync_plus t <-> src <> Some 0).
Proof.
  intros H. set (t := pair_ [src; Some 4] (use 0 10 0)). assert (E : conn t = full_) by (destruct H as [->|[->| ->]]; vm_compute; reflexivity).
  assert (C : Conf21 v r plain t) by (split; [apply goes_run; destruct H as [->|[->| ->]]; vm_compute; reflexivity|rewrite E; apply there_is]). exists t. split; [exact C|]. split; [exact E|].
  pose proof (conf21_sound _ _ _ _ C) as Sd. pose proof C as ((s & W) & _). assert (T : Takes t 0 0 0) by (destruct H as [->|[->| ->]]; unfold Takes; vm_compute; tauto).
  split.
  - destruct (take_octet _ _ _ _ _ W Sd T) as (k & O). assert (K : owner 0 0 0 (inner t) = Some 0) by (destruct H as [->|[->| ->]]; vm_compute; reflexivity). apply (owner_ok 0 0 0 (inner t) []) in K. destruct K as (m1 & txt & u & fs & m2 & Em & L).
    exists 0, (at_octet 0 (under m1)). split; [|reflexivity]. exists 0. split; [exists m1, txt, u, fs, m2; split; [exact Em|auto]|]. destruct H as [->|[->| ->]]; vm_compute; reflexivity.
  - rewrite (conf21_verdict _ _ _ _ C) by (rewrite E; exact (proj1 full_whole)). split.
    + intros A ->. revert A. apply fine_ok. vm_compute. reflexivity.
    + intros N. destruct H as [->|H]; [now destruct N|]. apply (astray_at _ 0 0 0 T). destruct H as [->| ->]; vm_compute; reflexivity.
Qed.
