(** * FS-S10-C: what SD 2.2 has from SD 2.1 over HTTP/3: a response when
      only a frame of an unknown type has come

    SD 2.1 counts a request over HTTP/3 as begun when its client has
    written a HEADERS or DATA frame ([TRMade3.Begun]).  A client may send
    a frame of an unknown type first (RFC 9114, 4.1 and 9).  A response
    made between the two is for no request, whatever source is on record
    for it, and using it is a desync.  [FSJoin] leaves HTTP/3 as it is, so
    the candidate has this too.  Nothing is changed here.

    - [gap_there]: such a connection: one stream, the response on it, made
      for the request there and used for that, both ends reading alike, no
      end taken before it was told; and a desync by [side3];
    - [gap_all]: with it as the client's connection or as the one to a
      server, whatever the version of the other side, an execution with an
      intermediary is a desync by SD 2.1 and by the candidate.  So it is of
      the five pairs that have HTTP/3 on a side;
    - [Opened], [Astray_open]: a request counted from the first frame of
      any type on its stream.  [astray_split]: [Astray] is that, or an
      octet used for the request its response was made for, where the
      stream was opened and the request not begun ([Ahead]).
      [open_stays]: it stays; [gap_open]: of the connection above it says
      nothing.  This is of what was made for what alone.  A whole desync
      with a core for it is not given: the facts and the deeds have a
      request only where it is begun ([opened_unasked]).
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFHpackWire HFXH3Free HFXH3Units HFXH3End HXMade3 HFXPairEx HFMultiEx HFExpectConnEx TRCommon TRDesync TRDesyncPair TRSpots TRRelay TRSides TRTalk TRLink TRLinks TRConn3 TRDesyncThree TRExact3 TRVia3Ex TRMade3 TRMade3Ex FSJoin FSJoinState FSJoinEx.
From FvHttp Require QARead QABound.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The connection *)
Definition strange_ : cev := CX (XSay AtClient 0 [Byte.x21; Byte.x00] (UFrame (FUnknown 33 [])) None).
Definition gap_c : list cev := [strange_; CX (XArrive AtClient 0 2); say_h 0; say_d 0; fin_ 0] ++ say_q 0 Byte.x61 qa ++ [come 0 10; get_h 0; dec_h 0; get_d 0; CEnd AtClient 0; CDone AtClient 0].
Definition gap_ : list wev := put_next gap_c 2 (fun _ _ => 0) [Some 0] (use 0 10 0).
Lemma gap_ends : (forall w, Sound3 w (xs gap_c)) /\ Prompted gap_c /\ Good3 gap_c.
Proof.
  split; [intros []; sound3|]. split; [apply promptb_right; vm_compute; reflexivity|]. split; [one_way|]. split; [apply doneb_right; vm_compute; reflexivity|apply full_right; vm_compute; reflexivity].
Qed.
Lemma gap_conn : conn gap_ = gap_c. Proof. vm_compute. reflexivity. Qed.
Theorem gap_there : g_run engine3 gap_ /\ g_good engine3 gap_ /\ (forall i p n, Takes gap_ i p n -> i = 0 /\ n = 0) /\ makes (inner gap_) = [Some 0] /\ Astray gap_ /\ Desync_on (side3 gap_).
Proof.
  assert (G : goes_w gap_ = true) by (vm_compute; reflexivity). destruct (goes_run _ G) as (s & W). destruct gap_ends as (Sd & Pr & Gd). split; [now exists s|]. split; [change (Good3 (conn gap_)); rewrite gap_conn; exact Gd|].
  split; [intros i p n T; unfold Takes in T; vm_compute in T; repeat (destruct T as [T|T]; [first [discriminate T|injection T as <- _ <-; auto]|]); destruct T|]. split; [vm_compute; reflexivity|].
  assert (A : Astray gap_) by (apply (astray_at _ 0 0 0); [vm_compute; tauto|vm_compute; reflexivity]). split; [exact A|].
  destruct Gd as (Ow & Dt & Ff). rewrite <- gap_conn in Ow, Dt, Ff, Sd, Pr. apply (desync3 _ _ W Ff Ow Dt). now apply (sound_desync _ _ W Sd Pr).
Qed.

(** ** Through an intermediary *)
Local Abbreviation E_ := (engine_of (QARead.std px) cl2 px).
Local Abbreviation E2_ := (engine22_of (QARead.std px) cl2 px).
Local Abbreviation So := (QABound.solid_std px).
Local Abbreviation to_ vd vu := (to22 (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Definition Both_say vd vu (t : list (jev (E_ vd) (E_ vu))) : Prop := JRun _ _ t /\ Goods _ _ t /\ On_record _ _ t /\ Link_desync _ _ t /\ JRun (E2_ vd) (E2_ vu) (to_ vd vu t) /\ Link_desync (E2_ vd) (E2_ vu) (to_ vd vu t).
Lemma both_say vd vu t : JRun (E_ vd) (E_ vu) t -> Goods _ _ t -> On_record _ _ t -> Link_desync _ _ t -> ~ Some_edge (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu t -> Both_say vd vu t.
Proof.
  intros R G O D N. split; [exact R|]. split; [exact G|]. split; [exact O|]. split; [exact D|]. split; [now apply to22_run|].
  destruct (proj1 (join_old_new _ _ _ _ _ _ So So vd vu t R G) D) as [X|X]; [exact X|destruct (N X)].
Qed.
Theorem gap_all v : (exists t : list (jev (E_ Http3) (E_ v)), dn _ _ t = gap_ /\ (forall c, ups _ _ c t = []) /\ Both_say Http3 v t) /\
  (exists t : list (jev (E_ v) (E_ Http3)), dn _ _ t = [] /\ (forall c, ups _ _ c t = match c with 0 => gap_ | _ => [] end) /\ Both_say v Http3 t).
Proof.
  destruct gap_there as (R & G & _ & _ & _ & D). destruct (nothing_yet v) as (Gv & Nv & _). destruct (nothing_yet Http3) as (G3 & N3 & _).
  pose proof (lawful_of (QARead.std px) cl2 px So v) as Lv. pose proof (lawful_of (QARead.std px) cl2 px So Http3) as L3.
  assert (Ev : ~ Edge_of (QARead.std px) cl2 px v []) by exact (proj1 (plain_nil v _ _ _)).
  split.
  - destruct (lift_dn_is (E_ Http3) (E_ v) L3 Lv gap_ R G Gv Nv) as (Rt & Gt & O & Ed & Eu & V). exists (lift_dn (E_ Http3) (E_ v) gap_). split; [exact Ed|]. split; [exact Eu|].
    apply both_say; [exact Rt|exact Gt|exact O|exact (proj2 V D)|]. intros [X|(c & X)]; [exact X|rewrite Eu in X; exact (Ev X)].
  - destruct (lift_up_is (E_ v) (E_ Http3) Lv L3 gap_ R G Gv Nv G3 N3) as (Rt & Gt & O & Ed & Eu & V). exists (lift_up (E_ v) (E_ Http3) gap_). split; [exact Ed|]. split; [exact Eu|].
    apply both_say; [exact Rt|exact Gt|exact O|exact (proj2 V D)|]. intros [X|(c & X)]; [rewrite Ed in X; exact (Ev X)|exact X].
Qed.

(** ** A request from its first frame on *)
Definition Opened (j : nat) (c : list cev) : Prop := said AtClient j (xs c) <> [].
Lemma begun_opened j c : Begun j c -> Opened j c.
Proof. intros (x & I & _) E. rewrite E in I. destruct I. Qed.
Lemma opened_stays j c c' : Opened j c -> Opened j (c ++ c').
Proof. unfold Opened. rewrite xs_app, said_app. intros N E. apply app_eq_nil in E as [E _]. exact (N E). Qed.
Definition Right_open (m : list mev) (k n : nat) : Prop := exists m0, Made m k (Some n) m0 /\ Opened n (under m0).
Definition Astray_open (t : list wev) : Prop := exists i p n k, Takes t i p n /\ Octet (inner t) i p k /\ ~ Right_open (inner t) k n.
Definition Ahead (t : list wev) : Prop := exists i p n k m0, Takes t i p n /\ Octet (inner t) i p k /\ Made (inner t) k (Some n) m0 /\ Opened n (under m0) /\ ~ Begun n (under m0).
Theorem astray_split t s : WRun t s -> (Astray t <-> Astray_open t \/ Ahead t).
Proof.
  intros W. split.
  - intros (i & p & n & k & T & O & N). destruct (octet_made _ _ _ _ _ (wrun_m _ _ W) O) as (src & m0 & M).
    assert (L : ~ Right_open (inner t) k n -> Astray_open t) by (intros X; exists i, p, n, k; auto).
    assert (D : src = Some n \/ src <> Some n) by (destruct src as [j|]; [destruct (Nat.eq_dec j n); [left; congruence|right; congruence]|right; discriminate]). destruct D as [->|D].
    + destruct (said AtClient n (xs (under m0))) as [|x l] eqn:E.
      * left. apply L. intros (m1 & M1 & X). destruct (made_one _ _ _ _ _ _ M M1) as [_ <-]. exact (X E).
      * right. exists i, p, n, k, m0. split; [exact T|]. split; [exact O|]. split; [exact M|]. split; [unfold Opened; rewrite E; discriminate|]. intros B. apply N. exists m0. auto.
    + left. apply L. intros (m1 & M1 & _). destruct (made_one _ _ _ _ _ _ M M1) as [X _]. exact (D X).
  - intros [(i & p & n & k & T & O & N)|(i & p & n & k & m0 & T & O & M & _ & N)]; exists i, p, n, k; (split; [exact T|]; split; [exact O|]).
    + intros (m0 & M & B). apply N. exists m0. split; [exact M|now apply begun_opened].
    + intros (m1 & M1 & B). destruct (made_one _ _ _ _ _ _ M M1) as [_ <-]. exact (N B).
Qed.
Lemma made_more m m' k src m0 : Made m k src m0 -> Made (m ++ m') k src m0.
Proof. intros (m3 & -> & L). exists (m3 ++ m'). rewrite <- app_assoc. auto. Qed.
Lemma octet_more m m' i p k : Octet m i p k -> Octet (m ++ m') i p k.
Proof. intros (a & txt & u & fs & b & -> & L). exists a, txt, u, fs, (b ++ m'). rewrite <- app_assoc. auto. Qed.
Theorem open_stays t t' s : WRun t s -> Astray_open t -> Astray_open (t ++ t').
Proof.
  intros W (i & p & n & k & T & O & N). destruct (octet_made _ _ _ _ _ (wrun_m _ _ W) O) as (src & m0 & M). exists i, p, n, k. rewrite inner_app. split; [apply in_or_app; now left|]. split; [now apply octet_more|].
  intros (m1 & M1 & X). destruct (made_one _ _ _ _ _ _ (made_more _ (inner t') _ _ _ M) M1) as [-> <-]. apply N. now exists m0.
Qed.
Theorem gap_open : ~ Astray_open gap_ /\ Ahead gap_.
Proof.
  destruct gap_there as ((s & W) & _ & Tk & Mk & A & _).
  assert (N : ~ Astray_open gap_); [|split; [exact N|destruct (proj1 (astray_split _ _ W) A) as [X|X]; [destruct (N X)|exact X]]].
  intros (i & p & n & k & T & O & R). destruct (Tk _ _ _ T) as [-> ->]. destruct (octet_made _ _ _ _ _ (wrun_m _ _ W) O) as (src & m0 & M). apply R. pose proof M as (m3 & E & L). rewrite E, makes_app in Mk. cbn in Mk. destruct (makes m0) as [|x l] eqn:Z; [|destruct l; discriminate Mk]. cbn in Mk. injection Mk as -> _.
  exists m0. split; [exact M|]. assert (E0 : inner gap_ = firstn 2 (inner gap_) ++ MMake (Some 0) :: skipn 3 (inner gap_)) by (vm_compute; reflexivity).
  assert (M0 : Made (inner gap_) 0 (Some 0) (firstn 2 (inner gap_))) by (exists (skipn 3 (inner gap_)); split; [exact E0|vm_compute; reflexivity]). cbn in L. subst k. destruct (made_one _ _ _ _ _ _ M M0) as [_ ->]. vm_compute. discriminate.
Qed.
(** The facts and the deeds know no request that is only opened. *)
Theorem opened_unasked : exists c, CRun c (state_ c) /\ Opened 0 c /\ ~ Is_asked (side3 (map WOf (map MConn c))) 0.
Proof.
  exists [strange_]. split; [apply goes_; vm_compute; reflexivity|]. split; [vm_compute; discriminate|]. intros (q & H). apply asked3 in H as (_ & _ & H). apply H. vm_compute. reflexivity.
Qed.
