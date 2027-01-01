(** * FS-IV-B, FS74 and FS75: servers of HTTP/3 with messages, witnesses

    Each is an execution that has all of [FSH3Full.FullMessageConf21].
    - [by_chance]: four octets of a GET have come, and the server answers
      with content.  Had it been a HEAD, all would have looked the same.
      No server of [Kept3] does this, under [SentR];
    - [declared_apart]: a request declared whole before [CEnd], which none
      does under any rule, and after it, which some do.
      [serversm3_more]: so under each rule a claim can hold of all such
      servers and not of all such connections;
    - [arrived_enough]: the whole GET has come and nothing of it is read.
      Under [SentR] the same answer is one of such a server; [CautiousR]
      does not hold.  What has come and is not read is not what has not
      come;
    - [early_kept]: a POST is answered, and the answer ended, before its
      content comes, under each rule; whatever the content will be, the
      server has seen the same.  [early_safe]: with no desync of SD 2.2.

    With SD 2.2:
    - [filed_apart]: the three executions of [FSH3Use] on one connection
      are all of such servers, and [Filed] tells the one apart whose
      source is wrong; [duty_not_enough]: nothing else does;
    - [filed_safe], [serving_safe]: [Filed], and a client that uses by the
      stream, leave no desync and no open end.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require FSEarly.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HFXPairEx HSH3Dom HSH3Inst TRConn3 TRDesyncThree TRUnits3 TRVia3Ex TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Early FSH3Use FSH3Done FSH3Msg FSH3Entry FSH3Full FSJoinGap TRDesync TRRelay TRDesyncPair FSH3Side FSThree22 FSServer FSH3Duty.
From FvHttp Require HFH3Fields HFH3Message HFH3Frames HFH3Examples HFXH2PairEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax FSServer.Three.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation fields2 := HFXH2PairEx.fields2.
Local Abbreviation len := List.length.

(** ** The connections *)
Definition post_ : bytes := B "POST".
Definition blk_post : bytes := [x00; x00; xd4; xd6; x51; x02; x2f; x61; x50; x01; x61].
Definition get_r : list cev := say_q 0 x61 qa.
Definition head_r : list cev := [CX (XSay AtClient 0 (blocks blk_head) (UFrame (FHeaders blk_head)) (Some (ask_ s_HEAD (B "/a")))); CX (XFin AtClient 0)].
Definition post_r (x : bytes) : list cev := [CX (XSay AtClient 0 (blocks blk_post) (UFrame (FHeaders blk_post)) (Some (ask_ post_ (B "/a")))); CX (XSay AtClient 0 ([x00; x02] ++ x) (UFrame (FData x)) None); CX (XFin AtClient 0)].
Definition get_in : list cev := [CX (XArrive AtClient 0 13); CX (XRead AtServer 0 (blocks (blk_ x61)) (UFrame (FHeaders (blk_ x61)))); CX (XDec AtServer (Deliver (sec_ 0 (blk_ x61)) (fields2 qa) None) 0)].
Definition post_in : list cev := [CX (XArrive AtClient 0 13); CX (XRead AtServer 0 (blocks blk_post) (UFrame (FHeaders blk_post))); CX (XDec AtServer (Deliver (sec_ 0 blk_post) (ask_ post_ (B "/a")) None) 0)].
Definition reply_ : list cev := [say_h 0; say_d 0; fin_ 0].
Definition four_ : list cev := [CX (XArrive AtClient 0 4)].
(** Four octets have come, of a request for GET or for HEAD. *)
Definition get4 : list cev := greet ++ get_r ++ four_ ++ reply_.
Definition head4 : list cev := greet ++ head_r ++ four_ ++ reply_.
(** All has come, and nothing is read. *)
Definition get_all : list cev := greet ++ get_r ++ [CX (XArrive AtClient 0 13)] ++ reply_.
(** The server declares the request whole, without having been told, and
    after it was. *)
Definition untold : list cev := (greet ++ get_r ++ get_in) ++ CDone AtServer 0 :: reply_.
Definition told_ : list cev := (greet ++ get_r ++ get_in) ++ [CEnd AtServer 0; CDone AtServer 0] ++ reply_.
(** The header section is known, and the content has not come. *)
Definition part_ (x : bytes) : list cev := (greet ++ post_r x ++ post_in) ++ reply_.
Definition lab (c : list cev) (k : nat) : list wev := put_next c k (fun _ _ => 0) [Some 0] [].
Definition at_reply (c : list cev) : list wev := lab c (len c - 3).

Definition xy : bytes := B "xy".
Definition uv : bytes := B "uv".
Definition these : list (list cev) := [get4; head4; get_all; untold; told_; part_ xy; part_ uv].
Ltac eachc I := cbn [these In] in I; repeat (destruct I as [<-|I]; [|]); [..|destruct I].
Lemma these_play c : In c these -> plays c.
Proof. intros I. eachc I; ends_play. Qed.
Lemma these_go c : In c these -> goes_c c = true /\ goes_w (at_reply c) = true /\ conn (at_reply c) = c.
Proof. intros I. eachc I; vm_compute; auto. Qed.
Lemma these_conf v r c : In c these -> rle ByteG r = true -> Conf v r plain c.
Proof. intros I Q. apply plain_conf; [exact (proj1 (these_go c I))|exact (these_play c I)|]. unfold fits. generalize (v AtClient); generalize (v AtServer). intros a b. destruct r; try discriminate Q; eachc I; destruct a, b; vm_compute; reflexivity. Qed.
Lemma known_conf v r c : In c [untold; told_; part_ xy; part_ uv] -> Conf v r plain c.
Proof. intros I. assert (J : In c these) by (cbn in *; tauto). apply plain_conf; [exact (proj1 (these_go c J))|exact (these_play c J)|]. unfold fits. generalize (v AtClient); generalize (v AtServer). intros a b. cbn [In] in I. destruct I as [<-|[<-|[<-|[<-|[]]]]]; destruct r, a, b; vm_compute; reflexivity. Qed.

(** ** Their messages *)
Lemma post_right b : accepted base3 HFH3Frames.Request [HFH3Frames.Headers (ask_ post_ (B "/a")); HFH3Frames.Data b].
Proof.
  exists [], (ask_ post_ (B "/a")), [b]. left. split; [reflexivity|]. split; [reflexivity|]. exists post_. split; [split|].
  - exists (ask_ post_ (B "/a")), []. split; [symmetry; apply app_nil_r|]. split; [|constructor]. unfold ask_. repeat (apply Forall_cons; [split; [reflexivity|]; split; [reflexivity|]; split; [discriminate|]; left; cbn; auto 6|]). constructor.
  - split; [reflexivity|]. right. exists (B "http"), (B "/a"), (Some (B "a")), None. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [discriminate|]. split; [apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|]. left.
    split; [left; reflexivity|]. split; [left; apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [exact I|]. unfold HFWebTarget.h3_required. cbn. intuition discriminate.
  - split; [exact I|]. split; [intros X; discriminate X|]. unfold HFH3Message.request_size. left; reflexivity.
Qed.
Lemma post_reply b : accepted base3 (HFH3Frames.Reply post_) [HFH3Frames.Headers ok_; HFH3Frames.Data b].
Proof. exists [], ok_, [b]. left. split; [reflexivity|]. split; [constructor|]. apply (ok_final post_ [] [b] None); auto; [discriminate|discriminate|now left|exact I]. Qed.
Lemma these_asks c : In c these -> Asks base3 c.
Proof.
  intros I. apply asks_by; intros i Rq; lanes i Rq; try (left; eachc I; quiet_lane); try (intros _; eachc I; absent).
  - right. eachc I;
      first [match goal with |- accepted _ _ (events _ _ ?c) => replace (events AtClient 0 c) with [HFH3Frames.Headers (ask_ get_ (B "/a"))] by quiet_lane end; apply ask_right; auto
            |match goal with |- accepted _ _ (events _ _ ?c) => replace (events AtClient 0 c) with [HFH3Frames.Headers (ask_ s_HEAD (B "/a"))] by quiet_lane end; apply ask_right; auto
            |match goal with |- accepted _ _ (events _ _ ?c) => replace (events AtClient 0 c) with [HFH3Frames.Headers (ask_ post_ (B "/a")); HFH3Frames.Data xy] by quiet_lane end; apply post_right
            |match goal with |- accepted _ _ (events _ _ ?c) => replace (events AtClient 0 c) with [HFH3Frames.Headers (ask_ post_ (B "/a")); HFH3Frames.Data uv] by quiet_lane end; apply post_right].
  - intros E. eachc I; vm_compute in E; discriminate E.
Qed.
Lemma these_reply m i c : In c these -> is_req i -> m = get_ \/ m = post_ -> Fits_ base3 (HFH3Frames.Reply m) (events AtServer i c) (In (XFin AtServer i) (xs c)).
Proof.
  intros H Rq M. assert (X : events AtServer i c = [] /\ ~ In (XFin AtServer i) (xs c) \/ events AtServer i c = [HFH3Frames.Headers ok_; HFH3Frames.Data (B "abc")]) by (lanes i Rq; [right; eachc H; quiet_lane|left|left]; (split; [eachc H; quiet_lane|eachc H; absent])).
  destruct X as [[E N]| ->]; [split; [now rewrite E|intros F; destruct (N F)]|]. assert (A : accepted base3 (HFH3Frames.Reply m) [HFH3Frames.Headers ok_; HFH3Frames.Data (B "abc")]) by (destruct M as [->| ->]; [apply ok_right|apply post_reply]). split; [intros _; exact (accepted_well _ _ _ A)|intros _; exact A].
Qed.
Lemma these_shaped c : In c these -> Shaped base3 c.
Proof. intros H i Rq. exists get_. split; [discriminate|]. apply these_reply; auto. Qed.
Lemma these_sent c : In c these -> c <> head4 -> Answers SentR base3 c.
Proof.
  intros H N. apply (sent_by _ _ _ (state_run c (proj1 (these_go c H)))). intros i m Rq _ M. apply these_reply; [exact H|exact Rq|]. lanes i Rq; eachc H; vm_compute in M; try discriminate M; injection M as <-; first [left; reflexivity|right; reflexivity|now destruct N].
Qed.
Lemma these_learned c : In c [untold; told_; part_ xy; part_ uv] -> Learned c.
Proof.
  intros I. cbn [In] in I. destruct I as [<-|[<-|[<-|[<-|[]]]]].
  1,2: apply (learned_by _ _ [(0, get_)]); [|vm_compute; reflexivity|vm_compute; reflexivity]; intros i m [[= <- <-]|[]]; knows_here 0 (sec_ 0 (blk_ x61)) (fields2 qa) (@None feedback); exists [], (blocks (blk_ x61)), (UFrame (FHeaders (blk_ x61))), []; vm_compute; auto.
  1,2: apply (learned_by _ _ [(0, post_)]); [|vm_compute; reflexivity|vm_compute; reflexivity]; intros i m [[= <- <-]|[]]; knows_here 0 (sec_ 0 blk_post) (ask_ post_ (B "/a")) (@None feedback); exists [], (blocks blk_post), (UFrame (FHeaders blk_post)), []; vm_compute; auto.
Qed.
Lemma known_answers q c : In c [untold; told_; part_ xy; part_ uv] -> Answers q base3 c.
Proof.
  intros I. assert (J : In c these) by (cbn in *; tauto). assert (N : c <> head4) by (cbn [In] in I; destruct I as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; discriminate).
  pose proof (these_sent c J N) as S. pose proof (sent_known _ _ (conf_sound _ _ _ _ (known_conf (fun _ => LMust) ByteG c I) AtClient) S) as K. destruct q; [exact K|exact S|]. apply learned_same; [exact (these_learned c I)|exact K].
Qed.

(** ** Their declarations *)
Lemma no_done c : forallb (fun x => match x with CDone _ _ => false | _ => true end) c = true -> Read_out c /\ Told_first AtServer c.
Proof. intros H. split; [intros w i c1 c2 E|intros i c1 c2 E]; rewrite E, forallb_app in H; apply andb_true_iff in H as [_ H]; discriminate H. Qed.
Lemma one_done c a b : c = a ++ CDone AtServer 0 :: b -> forallb (fun x => match x with CDone _ _ => false | _ => true end) (a ++ b) = true -> forall w i c1 c2, c = c1 ++ CDone w i :: c2 -> w = AtServer /\ i = 0 /\ c1 = a.
Proof.
  intros E H w i c1 c2 E'. rewrite forallb_app in H. apply andb_true_iff in H as [Ha Hb]. destruct (the_one AtServer 0 c a b E) with (w := w) (i := i) (c1 := c1) (c2 := c2) as [(e & X)|X]; [|exact E'| |exact X].
  - intros u j I. pose proof (proj1 (forallb_forall _ _) Hb _ I) as Q. discriminate Q.
  - rewrite X, forallb_app in Ha. apply andb_true_iff in Ha as [_ Ha]. discriminate Ha.
Qed.
Lemma these_out c : In c these -> Read_out c /\ (c <> untold -> Told_first AtServer c).
Proof.
  intros I. eachc I; try (match goal with |- Read_out ?c /\ _ => destruct (no_done c ltac:(vm_compute; reflexivity)) as [X Y] end; split; [exact X|intros _; exact Y]).
  - split; [|intros N; now destruct N]. intros w i c1 c2 E. destruct (one_done untold (greet ++ get_r ++ get_in) reply_ eq_refl ltac:(vm_compute; reflexivity) _ _ _ _ E) as (-> & -> & ->). split; [there|vm_compute; reflexivity].
  - assert (E0 : told_ = ((greet ++ get_r ++ get_in) ++ [CEnd AtServer 0]) ++ CDone AtServer 0 :: reply_) by reflexivity. split.
    + intros w i c1 c2 E. destruct (one_done _ _ _ E0 ltac:(vm_compute; reflexivity) _ _ _ _ E) as (-> & -> & ->). split; [there|vm_compute; reflexivity].
    + intros _ i c1 c2 E. destruct (one_done _ _ _ E0 ltac:(vm_compute; reflexivity) _ _ _ _ E) as (_ & -> & ->). apply in_or_app. right. now left.
Qed.
Lemma untold_not : ~ Told_first AtServer untold.
Proof. intros T. specialize (T 0 (greet ++ get_r ++ get_in) reply_ eq_refl). revert T. absent. Qed.

(** ** In the domain *)
Lemma these_full q v r c : In c these -> Conf v r plain c -> Answers q base3 c -> Full_ q base3 v r plain (at_reply c).
Proof.
  intros I C A. destruct (these_go c I) as (_ & G & E). unfold Full_, FullMessageConf21, MessageConf21. rewrite E. split; [|exact (proj1 (these_out c I))]. split; [split; [exact (goes_run _ G)|now rewrite E]|]. split; [exact (these_asks c I)|]. split; [exact (these_shaped c I)|exact A].
Qed.
Lemma these_at c : In c these -> conn (at_reply c) = c. Proof. intros I. exact (proj2 (proj2 (these_go c I))). Qed.
Lemma their_runs c a b : In c these -> under_ (at_reply c) = a ++ b -> exists s, SRun a s.
Proof.
  intros I E. destruct (these_go c I) as (_ & G & _). destruct (goes_run _ G) as (s & W). pose proof (proj1 (mrun_s _ _ (wrun_m _ _ W))) as R. change (map SOf (inner (at_reply c))) with (under_ (at_reply c)) in R. rewrite E in R. exact (srun_front _ _ _ R).
Qed.
(** *** Right by chance: the method *)
Theorem by_chance v r : rle ByteG r = true -> Full_ SentR base3 v r plain (at_reply get4) /\ Told_first AtServer (conn (at_reply get4)) /\ ~ Bound SentR base3 v r plain (under_ (at_reply get4)).
Proof.
  intros Q. assert (I : In get4 these) by now left. assert (I' : In head4 these) by (right; now left). pose proof (these_conf v r _ I Q) as C.
  assert (F : Full_ SentR base3 v r plain (at_reply get4)) by (apply these_full; [exact I|exact C|apply these_sent; [exact I|vm_compute; discriminate]]). split; [exact F|]. split; [rewrite (these_at _ I); apply (these_out _ I); vm_compute; discriminate|].
  intros Bd. apply (bound_split _ _ _ _ _ _ F) in Bd as [_ Bd]. destruct (their_runs head4 _ [] I' (eq_sym (app_nil_r _))) as (s' & R').
  assert (Wi : wire (under_ (at_reply head4)) = head4) by (vm_compute; reflexivity).
  assert (S : seen (under_ (at_reply head4)) = seen (under_ (at_reply get4))) by (vm_compute; reflexivity).
  assert (A : Answers SentR base3 (wire (under_ (at_reply head4)))).
  { apply (Bd (under_ (at_reply get4)) [] (eq_sym (app_nil_r _)) _ (ex_intro _ s' R') S). rewrite Wi. split; [exact (proj2 (these_conf v r _ I' Q) AtClient)|exact (these_asks _ I')]. }
  rewrite Wi in A. pose proof (head_no_content _ _ 0 A eq_refl ltac:(vm_compute; reflexivity) (B "abc") ltac:(there)) as X. discriminate X.
Qed.

(** *** Known, or not yet read *)
Lemma kept_told q v r c : In c these -> Full_ CautiousR base3 v r plain (at_reply c) -> Full_ q base3 v r plain (at_reply c) -> Told_first AtServer c -> Bound q base3 v r plain (under_ (at_reply c)).
Proof.
  intros I Fc F T. rewrite <- (these_at _ I) in T. assert (L : q <> SentR -> Bound q base3 v r plain (under_ (at_reply c))) by (intros N; apply (bound_local _ _ _ _ _ _ N F); exact T).
  destruct q; [apply L; discriminate|exact (cautious_bound _ _ _ _ _ Fc T)|apply L; discriminate].
Qed.
Lemma known_full q v r c : In c [untold; told_; part_ xy; part_ uv] -> Full_ q base3 v r plain (at_reply c).
Proof. intros I. apply these_full; [cbn in *; tauto|exact (known_conf v r c I)|exact (known_answers q c I)]. Qed.
(** The server answers a POST, and ends the answer, while the content is
    on its way; what it will be makes no difference. *)
Theorem early_kept q v r : (forall x, x = xy \/ x = uv -> let t := at_reply (part_ x) in conn t = part_ x /\ Full_ q base3 v r plain t /\ Bound q base3 v r plain (under_ t) /\ Filed (under_ t) /\
    In (XFin AtServer 0) (xs (conn t)) /\ events AtClient 0 (conn t) = [HFH3Frames.Headers (ask_ post_ (B "/a")); HFH3Frames.Data x] /\ ~ In (CEnd AtServer 0) (conn t) /\ ~ In (CDone AtServer 0) (conn t)) /\
  seen (under_ (at_reply (part_ xy))) = seen (under_ (at_reply (part_ uv))).
Proof.
  split; [|vm_compute; reflexivity]. intros x H t. assert (I : In (part_ x) [untold; told_; part_ xy; part_ uv]) by (destruct H as [->| ->]; cbn; tauto). assert (J : In (part_ x) these) by (cbn in *; tauto).
  split; [exact (these_at _ J)|]. split; [exact (known_full q v r _ I)|]. split; [apply kept_told; [exact J|exact (known_full _ v r _ I)|exact (known_full _ v r _ I)|apply (these_out _ J); destruct H as [->| ->]; vm_compute; discriminate]|].
  split; [|unfold t; rewrite (these_at _ J); destruct H as [->| ->]; (split; [there|split; [quiet_lane|split; absent]])].
  apply filedb_ok; [exact (their_runs (part_ x) _ [] J (eq_sym (app_nil_r _)))|]. destruct H as [->| ->]; vm_compute; reflexivity.
Qed.
(** The same declaration, without the end and after it. *)
Theorem declared_apart q v r : Full_ q base3 v r plain (at_reply untold) /\ ~ Bound q base3 v r plain (under_ (at_reply untold)) /\ Full_ q base3 v r plain (at_reply told_) /\ Bound q base3 v r plain (under_ (at_reply told_)).
Proof.
  assert (I : In untold [untold; told_; part_ xy; part_ uv]) by (cbn; tauto). assert (I' : In told_ [untold; told_; part_ xy; part_ uv]) by (cbn; tauto). assert (J : In untold these) by (cbn; tauto). assert (J' : In told_ these) by (cbn; tauto).
  pose proof (known_full q v r _ I) as F. split; [exact F|]. split; [intros Bd; apply untold_not; rewrite <- (these_at _ J); exact (bound_told _ _ _ _ _ _ F Bd)|]. split; [exact (known_full q v r _ I')|].
  apply kept_told; [exact J'|exact (known_full _ v r _ I')|exact (known_full _ v r _ I')|apply (these_out _ J'); vm_compute; discriminate].
Qed.
(** The whole request has come and is not read: [SentR] is kept, and not by
    chance, and [CautiousR] is not. *)
Definition would : list mev := [MConn (CX (XRead AtServer 0 (blocks (blk_ x61)) (UFrame (FHeaders (blk_ x61))))); MConn (CX (XDec AtServer (Deliver (sec_ 0 (blk_ x61)) (fields2 qa) None) 0))].
Lemma would_know v r n : rle ByteG r = true -> In n [1; 2; 3] -> let a := firstn (len (at_reply get_all) - 3 + n) (under_ (at_reply get_all)) in Could_know v r plain a 0 get_.
Proof.
  intros Q I a. set (c := conn (map WOf (bare a ++ would))). assert (G : goes_w (map WOf (bare a ++ would)) = true /\ goes_c c = true) by (destruct I as [<-|[<-|[<-|[]]]]; vm_compute; auto). destruct G as [G Gc]. destruct (goes_run _ G) as (s & W).
  assert (E : map SOf (inner (map WOf (bare a ++ would))) = a ++ map SOf would) by (destruct I as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity). assert (Ec : wire (a ++ map SOf would) = c) by (destruct I as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity).
  pose proof (proj1 (mrun_s _ _ (wrun_m _ _ W))) as R. rewrite E in R. exists (map SOf would), s. split; [exact R|]. split; [reflexivity|]. split; [reflexivity|]. rewrite Ec. split.
  - assert (C : Conf v r plain c).
    { apply plain_conf; [exact Gc|unfold c, a; destruct I as [<-|[<-|[<-|[]]]]; ends_play|]. unfold fits. generalize (v AtClient); generalize (v AtServer). intros x y. destruct r; try discriminate Q; destruct I as [<-|[<-|[<-|[]]]]; destruct x, y; vm_compute; reflexivity. }
    exact (proj2 C AtServer).
  - unfold c. exists 0, (sec_ 0 (blk_ x61)), (fields2 qa), None. destruct I as [<-|[<-|[<-|[]]]]; (split; [exists [], (blocks (blk_ x61)), (UFrame (FHeaders (blk_ x61))), []; vm_compute; auto|split; [there|split; vm_compute; reflexivity]]).
Qed.
Lemma firsts {A} (l a b : list A) : l = a ++ b -> len a <= len l /\ a = firstn (len a) l.
Proof. intros ->. rewrite length_app, firstn_app, Nat.sub_diag, firstn_all. cbn. rewrite app_nil_r. split; [lia|reflexivity]. Qed.
Lemma answered_late a b i : under_ (at_reply get_all) = a ++ b -> is_req i -> Answered i (wire a) -> i = 0 /\ exists n, In n [1; 2; 3] /\ a = firstn (len (at_reply get_all) - 3 + n) (under_ (at_reply get_all)).
Proof.
  intros E Rq X. destruct (firsts _ _ _ E) as [Le Ea]. set (T := under_ (at_reply get_all)) in *. set (k := len a) in *. clearbody k.
  assert (Ot : events AtServer i (wire T) = [] /\ ~ In (XFin AtServer i) (xs (wire T)) \/ i = 0) by (unfold T; lanes i Rq; [now right|left|left]; (split; [quiet_lane|absent])).
  destruct Ot as [[E1 N1]| ->].
  - exfalso. rewrite E, wire_app in E1, N1. rewrite events_app in E1. rewrite xs_app in N1. destruct X as [X|X]; [apply X; now apply app_eq_nil in E1 as [E1 _]|apply N1, in_or_app; now left].
  - split; [reflexivity|]. set (z := len (at_reply get_all) - 3) in *. vm_compute in z. destruct (Nat.le_gt_cases k z) as [Lo|Hi].
    + exfalso. rewrite Ea in X. assert (E2 : firstn z T = firstn k T ++ skipn k (firstn z T)) by (rewrite <- (firstn_skipn k (firstn z T)) at 1; now rewrite firstn_firstn, Nat.min_l by exact Lo).
      assert (Q : events AtServer 0 (wire (firstn z T)) = [] /\ ~ In (XFin AtServer 0) (xs (wire (firstn z T)))) by (split; [quiet_lane|absent]). rewrite E2, wire_app in Q. rewrite events_app, xs_app in Q. destruct Q as [Q1 Q2].
      destruct X as [X|X]; [apply X; now apply app_eq_nil in Q1 as [Q1 _]|apply Q2, in_or_app; now left].
    + exists (k - z). assert (Lz : len T = z + 3) by (vm_compute; reflexivity). split; [cbn; lia|]. rewrite Ea at 1. f_equal. lia.
Qed.
Theorem arrived_enough v r : rle ByteG r = true -> let t := at_reply get_all in Full_ SentR base3 v r plain t /\ Bound SentR base3 v r plain (under_ t) /\ ~ Full_ CautiousR base3 v r plain t /\ (forall i m, ~ Knows (conn t) i m).
Proof.
  intros Q t. assert (I : In get_all these) by (cbn; tauto). pose proof (these_at _ I) as Et. fold t in Et.
  assert (F : Full_ SentR base3 v r plain t) by (apply these_full; [exact I|exact (these_conf v r _ I Q)|apply these_sent; [exact I|vm_compute; discriminate]]). split; [exact F|]. split; [|split].
  - apply arrived_bound; [exact F|rewrite Et; apply (these_out _ I); vm_compute; discriminate|]. intros a b i E Rq X. destruct (answered_late a b i E Rq X) as (-> & n & In_ & ->). exists get_. exact (would_know v r n Q In_).
  - intros ((_ & _ & _ & A) & _). rewrite Et in A. assert (Nk : forall i m c1 c2, get_all = c1 ++ c2 -> ~ Knows c1 i m).
    { intros i m c1 c2 E (j & s0 & fs & fb & _ & D & _). assert (D' : forall x, In x (xs get_all) -> match x with XDec AtServer (Deliver _ _ _) _ => False | _ => True end) by (apply Forall_forall; vm_compute; repeat constructor). specialize (D' (XDec AtServer (Deliver s0 fs fb) j)). rewrite E, xs_app in D'. exact (D' (in_or_app _ _ _ (or_introl D))). }
    destruct (A 0 s_HEAD (firstn (len get_all - 2) get_all) (XSay AtServer 0 ([x00; x03] ++ B "abc") (UFrame (FData (B "abc"))) None) [fin_ 0] eq_refl ltac:(discriminate) ltac:(vm_compute; reflexivity)) as [G _].
    { intros m K. exfalso. exact (Nk 0 m _ _ (eq_sym (firstn_skipn (len get_all - 2) get_all)) K). }
    specialize (G ltac:(repeat eexists)). pose proof (head_empty _ _ G (B "abc") ltac:(there)) as Z. discriminate Z.
  - intros i m (j & s0 & fs & fb & _ & D & _). rewrite Et in D. assert (D' : forall x, In x (xs get_all) -> match x with XDec AtServer (Deliver _ _ _) _ => False | _ => True end) by (apply Forall_forall; vm_compute; repeat constructor). exact (D' _ D).
Qed.

(** *** With what a response was registered for *)
Theorem filed_apart q v r : (forall t, In t [right_; wrong_source; wrong_use] -> conn t = full_ /\ Full_ q base3 v r plain t /\ Bound q base3 v r plain (under_ t)) /\
  Filed (under_ right_) /\ ~ Filed (under_ wrong_source) /\ Filed (under_ wrong_use).
Proof.
  assert (X : forall t, In t [right_; wrong_source; wrong_use] -> conn t = full_ /\ forall q, Full_ q base3 v r plain t).
  { intros t I. assert (E : goes_w t = true /\ conn t = full_) by (destruct I as [<-|[<-|[<-|[]]]]; vm_compute; auto). destruct E as [G E]. split; [exact E|]. intros q0. split; [exact (msg_on q0 t v r G E)|rewrite E; exact full_out]. }
  assert (Ru : forall t, In t [right_; wrong_source; wrong_use] -> exists s, SRun (under_ t) s) by (intros t I; exact (under_run_ _ _ _ _ _ _ (proj2 (X t I) q))).
  split; [|split; [|split]].
  - intros t I. destruct (X t I) as [E F]. split; [exact E|]. split; [exact (F q)|]. assert (T : Told_first AtServer (conn t)) by (rewrite E; intros i c1 c2 Ec; exact (proj1 full_whole AtServer i c1 c2 Ec)).
    assert (L : q <> SentR -> Bound q base3 v r plain (under_ t)) by (intros N; now apply (bound_local _ _ _ _ _ _ N (F q))). destruct q; [apply L; discriminate|exact (cautious_bound _ _ _ _ _ (F CautiousR) T)|apply L; discriminate].
  - apply filedb_ok; [apply Ru; cbn; tauto|vm_compute; reflexivity].
  - intros Fd. destruct (filed_fine _ Fd) as [O _]. apply (proj1 (proj1 (proj2 (proj2 (h3_three q v r))))). replace (inner wrong_source) with (bare (under_ wrong_source)) by (vm_compute; reflexivity). exact O.
  - apply filedb_ok; [apply Ru; cbn; tauto|vm_compute; reflexivity].
Qed.
Lemma under_bare q p v r cfg t : Full_ q p v r cfg t -> bare (under_ t) = inner t.
Proof. intros ((((s & W) & _) & _) & _). exact (proj2 (mrun_s _ _ (wrun_m _ _ W))). Qed.
Theorem filed_safe q p v r cfg t : FullMessageConf22 q p v r cfg t -> Filed (under_ t) -> By_stream t -> ~ Desync_on (side3o t) /\ ~ FSJoinState.Open_end (TRSides.side3 t).
Proof. intros F Fd U. destruct (filed_fine _ Fd) as [O T]. rewrite (under_bare _ _ _ _ _ _ F) in O, T. exact (full22_safe _ _ _ _ _ _ F T O U). Qed.
(** A server that keeps to its duty and files its responses, and a client
    that uses what it reads on a stream for the request there. *)
Theorem serving_safe q p v r cfg B : Kept3 q p v r cfg B -> (forall h, B h -> Filed h) -> forall t, B (under_ t) -> Full_ q p v r cfg t -> By_stream t -> ~ Desync_on (side3o t) /\ ~ FSJoinState.Open_end (TRSides.side3 t).
Proof. intros _ Fl t I F U. exact (filed_safe _ _ _ _ _ _ F (Fl _ I) U). Qed.
(** Its duty alone does not tell them apart. *)
Theorem duty_not_enough q v r : exists B B', Kept3 q base3 v r plain B /\ Kept3 q base3 v r plain B' /\ FSEarly.One_way view3 B /\ FSEarly.One_way view3 B' /\ B (under_ right_) /\ B' (under_ wrong_source) /\ conn right_ = conn wrong_source /\
  ~ Desync_on (side3o right_) /\ Desync_on (side3o wrong_source).
Proof.
  destruct (filed_apart q v r) as (X & _). assert (K : forall t, In t [right_; wrong_source; wrong_use] -> exists B, Kept3 q base3 v r plain B /\ FSEarly.One_way view3 B /\ B (under_ t)) by (intros t I; destruct (X t I) as (_ & F & Bd); exact (FSEarly.served view3 view3_lawful _ _ (duty3_stable _ _ _ _ _) (under_run_ _ _ _ _ _ _ F) Bd)).
  destruct (K right_ (or_introl eq_refl)) as (B & G & O & I). destruct (K wrong_source (or_intror (or_introl eq_refl))) as (B' & G' & O' & I'). destruct (h3_three q v r) as (E & (_ & _ & N1) & (_ & _ & N2) & _). exists B, B'.
  split; [exact G|]. split; [exact G'|]. split; [exact O|]. split; [exact O'|]. split; [exact I|]. split; [exact I'|]. split; [vm_compute; reflexivity|]. split; [exact N1|exact N2].
Qed.
(** With any rule, claims on servers are more than those on connections. *)
Corollary serversm3_more q v r : exists P, ServersM3 q base3 v r plain P /\ ~ forall t, Full_ q base3 v r plain t -> P t.
Proof.
  exists (fun t => Bound q base3 v r plain (under_ t)). split; [apply servers3_msg; auto|]. intros H. destruct (declared_apart q v r) as (F & N & _). exact (N (H _ F)).
Qed.
Theorem early_safe x : x = xy \/ x = uv -> let t := at_reply (part_ x) in By_stream t /\ ~ Desync_on (side3o t) /\ ~ FSJoinState.Open_end (TRSides.side3 t).
Proof.
  intros H t. destruct (proj1 (early_kept KnownR (fun _ => LMust) ByteG) x H) as (_ & F & _ & Fd & _). assert (U : By_stream t) by (apply by_streamb_ok; destruct H as [->| ->]; vm_compute; reflexivity). split; [exact U|exact (filed_safe _ _ _ _ _ _ F Fd U)].
Qed.
