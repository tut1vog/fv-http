(** * FS-III-B, FS-F14 and FS-F15: HTTP/3 conformance with the duty to
      complete

    Ruling HSD-H3-G5 (2027-01-01): an end that declares a message whole
    does so once the writer has ended its half and all that was written has
    been read, [FSH3Done.Read_out].  This is a duty on the two ends as they
    run together.  It has the writer's [XFin] in it, and no end settles it
    by its own events; the same holds of HTTP/1.1's [HFX11.HeadJoint].

    [FullMessageConf21 q p v r cfg t]: [FSH3Entry.MessageConf21], and
    [Read_out] of the connection.

    - [full_verdict]: a desync is [Astray], with no premise;
      [full_answers]: so it is the source or the use of a message that is
      wrong;
    - [full_there], [full_source], [full_use]: the three witnesses of
      [FSH3Entry] are in it;
    - [full_out_of]: [len_cut], [len_more] and [lucky_end] keep every rule
      on messages and are not in it; [full_quiet]: [quiet_end] is, and does
      not have [HFXH3End.Prompted];
    - [prompted_full]: [Prompted] is enough, and [prompted_ends] is for
      each end to keep by its own events; [read_out_unseen]: [Read_out] is
      not, for either end, nor for the two put together: in [quiet_end] and
      in [lucky_end] each end has done and seen the same;
    - [full_front], [full_mono], [full_all_formal], [full_ends]: for SK and
      for DELTA.

    [length_not_whole]: three connections on which the client has read the
    same, and all that the Content-Length says; the messages are right, and
    only one of them is whole.

    FIN and RESET_STREAM (RFC 9000 3.1, 3.2; RFC 9114 4.1, 4.1.1):
    - [reset_late]: a half that is ended may still be reset, and what was
      read whole stays whole;
    - [reset_after_fin]: also if the reset is there before
      the declaration, and with a [CEnd] or without;
    - [fin_reset_part]: if the reset comes before all is read, the message
      is not whole for its reader, though its writer has ended it;
    - [reset_first]: after a reset alone nothing is ever complete.
    What is not in the model: that a FIN or a reset has come.  [XFin] and
    [XReset] are of the writer.  See docs/fs-iii-b.md.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HFXPairEx HSH3Dom HSH3Inst TRCommon TRConn3 TRDesync TRDesyncThree TRExact3 TRJust TRUnits TRUnits3 TRVia3Ex TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Src FSH3Use FSJoinGap FSH3Done FSH3Msg FSH3Resp FSH3Entry.
From FvHttp Require HFH3Frames FSInterp HFXH2PairEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation fields2 := HFXH2PairEx.fields2.

Definition FullMessageConf21 (q : rule) (p : policy) v r cfg (t : list wev) : Prop := MessageConf21 q p v r cfg t /\ Read_out (conn t).
Theorem full_verdict q p v r cfg t : FullMessageConf21 q p v r cfg t -> (Desync_plus t <-> Astray t).
Proof. intros [C O]. exact (msg_verdict _ _ _ _ _ _ C O). Qed.
Corollary full_answers q p v r cfg t : FullMessageConf21 q p v r cfg t -> Timely (inner t) -> Own_stream (inner t) -> By_stream t -> ~ Desync_plus t.
Proof.
  intros F T O B. rewrite (full_verdict _ _ _ _ _ _ F). destruct F as ((((s & W) & _) & _) & _). rewrite (astray_split _ _ W). intros [A|(i & p0 & n & k & m0 & _ & _ & (m3 & E & _) & _ & N)]; [exact (there_fine _ _ W (timely_opens _ T) O B A)|exact (N (T _ _ _ E))].
Qed.

(** ** Executions *)
Theorem full_there q v r : exists t, FullMessageConf21 q base3 v r plain t /\ Grounded (inner t) /\ By_stream t /\ Own_stream (inner t) /\ (exists i p n, Takes t i p n) /\ ~ Desync_plus t.
Proof. destruct (msg_there q v r) as (t & C & O & H). exists t. split; [split; assumption|exact H]. Qed.
Theorem full_source q v r : exists t, FullMessageConf21 q base3 v r plain t /\ Grounded (inner t) /\ By_stream t /\ ~ Own_stream (inner t) /\ Desync_plus t.
Proof. destruct (msg_source q v r) as (t & C & O & H). exists t. split; [split; assumption|exact H]. Qed.
Theorem full_use q v r : exists t, FullMessageConf21 q base3 v r plain t /\ Grounded (inner t) /\ Own_stream (inner t) /\ ~ By_stream t /\ Desync_plus t.
Proof. destruct (msg_use q v r) as (t & C & O & H). exists t. split; [split; assumption|exact H]. Qed.

(** ** Connections, by when the half is ended, reset and declared *)
Definition cut_ : cev := CX (XReset AtServer 0).
Definition reset_late_ : list cev := quiet_end ++ [cut_].
Definition fin_reset_done_ : list cev := got_all ++ [fin_ 0; cut_; done0].
Definition fin_reset_told_ : list cev := got_all ++ [fin_ 0; cut_; CEnd AtClient 0; done0].
Definition fin_reset_part_ : list cev := half_ ++ [say_d 0; fin_ 0; cut_; done0].
Definition ends_ : list (list cev) := [quiet_end; lucky_end; reset_late_; fin_reset_done_; fin_reset_told_; fin_reset_part_].
Ltac each I := cbn [ends_ In] in I; repeat (destruct I as [<-|I]; [|]); [..|destruct I].
Lemma ends_conf_ v r c : In c ends_ -> Conf v r plain c.
Proof.
  intros I. apply plain_conf.
  - each I; vm_compute; reflexivity.
  - each I; ends_play.
  - unfold fits. generalize (v AtClient); generalize (v AtServer). intros a b. each I; destruct a, b, r; vm_compute; reflexivity.
Qed.
Lemma ends_messages q c : In c ends_ -> Asks base3 c /\ Shaped base3 c /\ Answers q base3 c.
Proof.
  intros H. assert (Fs : forall i, is_req i -> Fits_ base3 (HFH3Frames.Reply get_) (events AtServer i c) (In (XFin AtServer i) (xs c))).
  { intros i Rq. assert (X : events AtServer i c = [] /\ ~ In (XFin AtServer i) (xs c) \/ i = 0) by (lanes i Rq; [now right|left|left]; (split; [each H; quiet_lane|each H; absent])). destruct X as [[E N]| ->]; [split; [now rewrite E|intros F; destruct (N F)]|].
    replace (events AtServer 0 c) with [HFH3Frames.Headers ok_; HFH3Frames.Data (B "abc")] by (each H; quiet_lane). split; [intros _; apply accepted_well|intros _]; apply ok_right. }
  assert (Q : Asks base3 c).
  { apply asks_by; intros i Rq; lanes i Rq; try (left; each H; quiet_lane); try (intros _; each H; absent).
    - right. replace (events AtClient 0 c) with [HFH3Frames.Headers (ask_ get_ (B "/a"))] by (each H; quiet_lane). apply ask_right; auto.
    - intros E. each H; vm_compute in E; discriminate E. }
  split; [exact Q|]. split; [intros i Rq; exists get_; split; [discriminate|exact (Fs i Rq)]|].
  assert (S : Answers SentR base3 c).
  { apply (sent_by _ _ (state_ c)); [each H; apply state_run; vm_compute; reflexivity|]. intros i m Rq N M. assert (m = get_) as ->; [|exact (Fs i Rq)]. lanes i Rq; each H; vm_compute in M; try discriminate M; injection M as <-; reflexivity. }
  pose proof (conf_sound _ _ _ _ (ends_conf_ (fun _ => LMust) ByteG c H) AtClient) as Sd. pose proof (sent_known _ _ Sd S) as K. destruct q; [exact K|exact S|]. apply learned_same; [|exact K].
  assert (L : exists b, c = asked_ ++ b /\ forallb (fun e => match e with CX (XSay AtServer i _ _ _) | CX (XFin AtServer i) => negb (i mod 4 =? 0) || existsb (fun x => fst x =? i) [(0, get_)] | _ => true end) b = true)
    by (each H; unfold reset_late_, fin_reset_done_, fin_reset_told_, fin_reset_part_, quiet_end, lucky_end, got_all, half_; rewrite <- ?app_assoc; eexists; (split; [reflexivity|vm_compute; reflexivity])).
  destruct L as (b & -> & L). apply (learned_by _ _ [(0, get_)]); [|vm_compute; reflexivity|exact L]. intros i m [[= <- <-]|[]].
  knows_here 0 (sec_ 0 (blk_ x61)) (fields2 qa) (@None feedback). exists [], (blocks (blk_ x61)), (UFrame (FHeaders (blk_ x61))), []. vm_compute. auto.
Qed.
Lemma ends_there q v r c : In c ends_ -> exists t, MessageConf21 q base3 v r plain t /\ conn t = c.
Proof.
  intros I. destruct (conf21_onto v r plain c 1 (fun _ _ => 0) (fun _ => None) (ends_conf_ v r c I)) as (t & Ct & Et & _); [intros; lia|intros n j E; discriminate E|].
  exists t. split; [split; [exact Ct|rewrite Et; exact (ends_messages q c I)]|exact Et].
Qed.

(** ** What is in, and what is not *)
Theorem full_out_of q v r c : c = len_cut \/ c = len_more \/ c = lucky_end -> (exists t, MessageConf21 q base3 v r plain t /\ conn t = c) /\ forall q' p' v' r' cfg t, conn t = c -> ~ FullMessageConf21 q' p' v' r' cfg t.
Proof.
  intros H. assert (X : (exists t, MessageConf21 q base3 v r plain t /\ conn t = c) /\ ~ Read_out c).
  { assert (L : c = len_cut \/ c = len_more \/ c = lucky_end) by exact H. destruct L as [L|[L|L]].
    1,2: assert (K : c = len_cut \/ c = len_more) by tauto; destruct (msg_done q v r c K) as (T & N & _); split; [exact T|]; pose proof (len_conf v r c K) as C; pose proof (conf_sound _ _ _ _ C) as Sd; destruct C as ((s & R) & _); intros O; exact (N (out_unmet _ _ R Sd O)).
    subst c. split; [apply ends_there; cbn; tauto|exact (proj2 (proj2 (out_strict v r)))]. }
  destruct X as [T N]. split; [exact T|]. intros q' p' v' r' cfg t E [_ O]. rewrite E in O. exact (N O).
Qed.
Theorem full_quiet q v r : exists t, FullMessageConf21 q base3 v r plain t /\ conn t = quiet_end /\ ~ Prompted (conn t).
Proof.
  destruct (told_strict v r) as (_ & O & N). destruct (ends_there q v r quiet_end ltac:(cbn; tauto)) as (t & C & E). exists t. rewrite E. split; [split; [exact C|now rewrite E]|]. split; [reflexivity|exact N].
Qed.
Theorem full_proper q v r : (forall p cfg t, FullMessageConf21 q p v r cfg t -> MessageConf21 q p v r cfg t) /\ exists t, MessageConf21 q base3 v r plain t /\ Desync_plus t /\ ~ FullMessageConf21 q base3 v r plain t.
Proof.
  split; [intros p cfg t [C _]; exact C|]. destruct (full_out_of q v r len_cut (or_introl eq_refl)) as ((t & C & E) & N). exists t. split; [exact C|]. split; [exact (proj2 (proj2 (msg_done q v r _ (or_introl eq_refl))) t C E)|exact (N _ _ _ _ _ _ E)].
Qed.

(** ** Each end by itself *)
Definition Told_first (w : side) (c : list cev) : Prop := forall i c1 c2, c = c1 ++ CDone w i :: c2 -> In (CEnd w i) c1.
Lemma own_cut w : forall c a x b, own w c = a ++ x :: b -> exists c1 c2, c = c1 ++ x :: c2 /\ own w c1 = a.
Proof.
  unfold own. induction c as [|e c IH]; intros a x b E; [destruct a; discriminate E|]. cbn [filter] in E. destruct (by_c w e) eqn:Q.
  - destruct a as [|y a]; cbn in E; injection E as -> E; [exists [], c; auto|]. destruct (IH _ _ _ E) as (c1 & c2 & -> & F). exists (y :: c1), c2. split; [reflexivity|]. cbn [filter]. now rewrite Q, F.
  - destruct (IH _ _ _ E) as (c1 & c2 & -> & F). exists (e :: c1), c2. split; [reflexivity|]. cbn [filter]. now rewrite Q.
Qed.
Lemma same_self w : same_side w w = true. Proof. now destruct w. Qed.
Theorem prompted_ends c : Prompted c <-> forall w, Told_first w (own w c).
Proof.
  split.
  - intros P w i a b E. destruct (own_cut _ _ _ _ _ E) as (c1 & c2 & Ec & <-). unfold own. apply filter_In. split; [exact (P _ _ _ _ Ec)|apply same_self].
  - intros H w i c1 c2 E. assert (X : own w c = own w c1 ++ CDone w i :: own w c2) by (rewrite E, own_app; unfold own; cbn [filter by_c]; now rewrite same_self). pose proof (H _ _ _ _ X) as I. unfold own in I. now apply filter_In in I as [I _].
Qed.
Theorem prompted_full q p v r cfg t : MessageConf21 q p v r cfg t -> Prompted (conn t) -> FullMessageConf21 q p v r cfg t.
Proof. intros C P. split; [exact C|]. destruct C as (C & _). pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & _). exact (told_out _ _ (wrun_c _ _ W) Sd P). Qed.
Theorem read_out_unseen : (forall w, own w quiet_end = own w lucky_end) /\ Read_out quiet_end /\ ~ Read_out lucky_end /\ forall v r, Conf v r plain quiet_end /\ Conf v r plain lucky_end.
Proof.
  split; [intros []; vm_compute; reflexivity|]. split; [exact (proj1 (proj2 (told_strict (fun _ => LMust) ByteG)))|]. split; [exact (proj2 (proj2 (out_strict (fun _ => LMust) ByteG)))|]. intros v r. split; apply ends_conf_; cbn; tauto.
Qed.
(** So no test of what each end has done and seen comes to [Read_out]. *)
Corollary read_out_not_local v r : ~ exists P : side -> list cev -> Prop, forall c, Conf v r plain c -> (Read_out c <-> forall w, P w (own w c)).
Proof.
  intros (P & H). destruct read_out_unseen as (E & O & N & C). destruct (C v r) as [C1 C2]. apply N, (H _ C2). intros w. rewrite <- E. exact (proj1 (H _ C1) O w).
Qed.

(** ** For SK, and for DELTA *)
Theorem full_front c1 c2 : Read_out (c1 ++ c2) -> Read_out c1.
Proof. intros O w i a b E. apply (O w i a (b ++ c2)). rewrite E, <- app_assoc. reflexivity. Qed.
Definition FullWithin21 q p v r (P : list wev -> Prop) : Prop := forall cfg t, FullMessageConf21 q p v r cfg t -> P t.
Lemma full_as q p v r P : FullWithin21 q p v r P <-> MsgWithin21 q p v r (fun t => Read_out (conn t) -> P t).
Proof. split; [intros H cfg t C O; exact (H cfg t (conj C O))|intros H cfg t [C O]; exact (H cfg t C O)]. Qed.
Theorem full_mono q q' p v r v' r' P : qle q q' = true -> conf_le v r v' r' -> FullWithin21 q' p v' r' P -> FullWithin21 q p v r P.
Proof. intros Q L. rewrite !full_as. exact (msg_mono _ _ _ _ _ _ _ _ Q L). Qed.
Theorem full_all_formal p v P : (forall q r, FSInterp.ruled (rule_standing q) -> Formal r -> FullWithin21 q p v r P) <-> FullWithin21 SentR p v ByteG P.
Proof. rewrite full_as, <- msg_all_formal. split; intros H q r Q F; specialize (H q r Q F); now apply full_as. Qed.
Theorem within_full q p v r P : MsgWithin21 q p v r P -> FullWithin21 q p v r P. Proof. intros W cfg t [C _]. exact (W cfg t C). Qed.
(** Each end by its own events, if it waits for the end to be told. *)
Theorem full_ends p v r cfg t s : WRun t s ->
  EndConf (v AtClient) r cfg AtClient (own AtClient (conn t)) -> Asks p (own AtClient (conn t)) -> Told_first AtClient (own AtClient (conn t)) ->
  EndConf (v AtServer) r cfg AtServer (own AtServer (conn t)) -> Shaped p (own AtServer (conn t)) -> Answers CautiousR p (own AtServer (conn t)) -> Told_first AtServer (own AtServer (conn t)) -> FullMessageConf21 SentR p v r cfg t.
Proof.
  intros W Ec A Tc Es S An Ts. apply prompted_full; [exact (cautious_ends _ _ _ _ _ _ W Ec A Es S An)|]. apply prompted_ends. intros []; assumption.
Qed.

(** ** FIN and RESET_STREAM *)
(** The declaration that is good stays so with a reset after it. *)
Theorem reset_late c w i : Read_out c -> Read_out (c ++ [CX (XReset w i)]).
Proof.
  intros O u j a b E. destruct b as [|e b _] using rev_ind.
  - exfalso. apply app_inj_tail in E as [_ E]. discriminate E.
  - assert (X : c ++ [CX (XReset w i)] = (a ++ CDone u j :: b) ++ [e]) by (rewrite E, <- app_assoc; reflexivity). apply app_inj_tail in X as [X _]. exact (O _ _ _ _ X).
Qed.
Ltac last_done a b := let C := fresh in let Sd := fresh in let R := fresh in let E := fresh in let A := fresh in let e := fresh in
  match goal with |- Read_out ?c =>
    pose proof (ends_conf_ (fun _ => LMust) ByteG c ltac:(cbn; tauto)) as C; pose proof (conf_sound _ _ _ _ C) as Sd; destruct C as ((? & R) & _); intros ? ? ? ? E;
    destruct (the_one AtClient 0 c a b eq_refl ltac:(intros ? ? X; cbn in X; intuition discriminate) _ _ _ _ E) as [(e & A)|(-> & -> & ->)];
    [apply (told_before _ _ _ _ _ _ R Sd E); assert (P : Prompted a) by (apply promptb_right; vm_compute; reflexivity); exact (P _ _ _ _ A)|split; vm_compute; [tauto|reflexivity]] end.
Lemma fin_reset_done : Read_out fin_reset_done_. Proof. last_done (got_all ++ [fin_ 0; cut_]) (@nil cev). Qed.
Lemma fin_reset_told : Read_out fin_reset_told_. Proof. last_done (got_all ++ [fin_ 0; cut_; CEnd AtClient 0]) (@nil cev). Qed.
Theorem reset_after_fin q v r c : c = reset_late_ \/ c = fin_reset_done_ \/ c = fin_reset_told_ -> In (XReset AtServer 0) (xs c) /\ ~ Gone false 0 c /\ exists t, FullMessageConf21 q base3 v r plain t /\ conn t = c.
Proof.
  intros H. assert (I : In c ends_) by (destruct H as [->|[->| ->]]; cbn; tauto). assert (O : Read_out c).
  { destruct H as [->|[->| ->]]; [apply reset_late; exact (proj1 (proj2 (told_strict (fun _ => LMust) ByteG)))|exact fin_reset_done|exact fin_reset_told]. }
  split; [destruct H as [->|[->| ->]]; there|]. split; [apply fin_not_gone; destruct H as [->|[->| ->]]; there|]. destruct (ends_there q v r c I) as (t & C & E). exists t. split; [split; [exact C|now rewrite E]|exact E].
Qed.
Theorem fin_reset_part q v r : (exists t, MessageConf21 q base3 v r plain t /\ conn t = fin_reset_part_) /\ In (XFin AtServer 0) (xs fin_reset_part_) /\ ~ Gone false 0 fin_reset_part_ /\ ~ Read_out fin_reset_part_ /\ ~ Unmet fin_reset_part_ /\
  forall t, MessageConf21 q base3 v r plain t -> conn t = fin_reset_part_ -> Desync_plus t.
Proof.
  assert (I : In fin_reset_part_ ends_) by (cbn; tauto). pose proof (ends_conf_ v r _ I) as C. pose proof (conf_sound _ _ _ _ C) as Sd. destruct C as ((s & R) & _). set (c := fin_reset_part_) in *.
  assert (F : In (XFin AtServer 0) (xs c)) by there. split; [exact (ends_there q v r c I)|]. split; [exact F|]. split; [exact (fin_not_gone c false 0 F)|].
  assert (D0 : Decodes AtClient 0 (xs c) head0) by head_dec.
  assert (E : c = (half_ ++ [say_d 0; fin_ 0; cut_]) ++ done0 :: []) by reflexivity.
  assert (J : In (0, 5, true, true) (msgs false true 0 (place 0 0 head0 (heard AtClient 0 (xs (half_ ++ [say_d 0; fin_ 0; cut_])))))) by there.
  assert (J' : In (0, 10, true, false) (msgs false false 0 (full3 c false 0))) by there.
  assert (Lt : 5 < 10) by lia. pose proof (gone_or_more c s _ _ head0 5 10 R Sd E D0 J J' (or_introl Lt)) as N. split; [intros O; exact (N (out_unmet _ _ R Sd O))|]. split; [exact N|].
  intros t (((s' & W) & _) & _) Et. apply (desync_is _ _ W). left. rewrite Et. exact (more_breaks c s false 0 _ _ head0 0 5 10 R Sd eq_refl E D0 J J' (or_introl Lt)).
Qed.
Theorem reset_first c1 c2 w i : In (XReset (opposite w) i) (xs c1) -> ~ In (XFin (opposite w) i) (xs c1) -> ~ Read_out (c1 ++ CDone w i :: c2).
Proof. intros _ N O. exact (N (proj1 (O _ _ _ _ eq_refl))). Qed.

(** ** Content-Length does not settle whether a message is whole *)
(** As [len_cut] and [len_more], with the half ended at once. *)
Definition len_whole_ : list cev := removelast measured_ ++ [fin_ 0; done0].
Lemma len_whole_conf v r : Conf v r plain len_whole_.
Proof. apply plain_conf; [vm_compute; reflexivity|ends_play|]. unfold fits. generalize (v AtClient); generalize (v AtServer). intros a b. destruct a, b, r; vm_compute; reflexivity. Qed.
Lemma len_whole_out : Read_out len_whole_.
Proof.
  pose proof (len_whole_conf (fun _ => LMust) ByteG) as C. pose proof (conf_sound _ _ _ _ C) as Sd. destruct C as ((s & R) & _). intros w i c1 c2 E.
  destruct (the_one AtClient 0 len_whole_ (removelast measured_ ++ [fin_ 0]) [] eq_refl (fun _ _ X => X) _ _ _ _ E) as [(e & A)|(-> & -> & ->)].
  - apply (told_before _ _ _ _ _ _ R Sd E). assert (P : Prompted (removelast measured_ ++ [fin_ 0])) by (apply promptb_right; vm_compute; reflexivity). exact (P _ _ _ _ A).
  - split; vm_compute; [tauto|reflexivity].
Qed.
Lemma len_whole_messages q : Asks base3 len_whole_ /\ Shaped base3 len_whole_ /\ Answers q base3 len_whole_.
Proof.
  set (c := len_whole_). assert (Fs : forall i, is_req i -> Fits_ base3 (HFH3Frames.Reply get_) (events AtServer i c) (In (XFin AtServer i) (xs c))).
  { intros i Rq. assert (X : events AtServer i c = [] /\ ~ In (XFin AtServer i) (xs c) \/ i = 0) by (lanes i Rq; [now right|left|left]; (split; [quiet_lane|absent])). destruct X as [[E N]| ->]; [split; [now rewrite E|intros F; destruct (N F)]|].
    replace (events AtServer 0 c) with [HFH3Frames.Headers with_len; HFH3Frames.Data (B "abc")] by quiet_lane. split; [intros _; apply accepted_well|intros _]; exact (len_right None (or_introl eq_refl)). }
  assert (Q : Asks base3 c).
  { apply asks_by; intros i Rq; lanes i Rq; try (left; quiet_lane); try (intros _; absent).
    - right. replace (events AtClient 0 c) with [HFH3Frames.Headers (ask_ get_ (B "/a"))] by quiet_lane. apply ask_right; auto.
    - intros E. vm_compute in E. discriminate E. }
  split; [exact Q|]. split; [intros i Rq; exists get_; split; [discriminate|exact (Fs i Rq)]|].
  assert (S : Answers SentR base3 c).
  { apply (sent_by _ _ (state_ c)); [apply state_run; vm_compute; reflexivity|]. intros i m Rq N M. assert (m = get_) as ->; [|exact (Fs i Rq)]. lanes i Rq; vm_compute in M; try discriminate M; injection M as <-; reflexivity. }
  pose proof (conf_sound _ _ _ _ (len_whole_conf (fun _ => LMust) ByteG) AtClient) as Sd. pose proof (sent_known _ _ Sd S) as K. destruct q; [exact K|exact S|]. apply learned_same; [|exact K].
  assert (L : exists b, c = asked_ ++ b /\ forallb (fun e => match e with CX (XSay AtServer i _ _ _) | CX (XFin AtServer i) => negb (i mod 4 =? 0) || existsb (fun x => fst x =? i) [(0, get_)] | _ => true end) b = true) by (eexists; split; [reflexivity|vm_compute; reflexivity]).
  destruct L as (b & -> & L). apply (learned_by _ _ [(0, get_)]); [|vm_compute; reflexivity|exact L]. intros i m [[= <- <-]|[]].
  knows_here 0 (sec_ 0 (blk_ x61)) (fields2 qa) (@None feedback). exists [], (blocks (blk_ x61)), (UFrame (FHeaders (blk_ x61))), []. vm_compute. auto.
Qed.
(** In all three the client has read the same, with all that the
    Content-Length says; the messages are right; one is whole. *)
Theorem length_not_whole q v r : heard AtClient 0 (xs len_whole_) = heard AtClient 0 (xs len_cut) /\ heard AtClient 0 (xs len_whole_) = heard AtClient 0 (xs len_more) /\
  (exists t, FullMessageConf21 q base3 v r plain t /\ conn t = len_whole_) /\ forall c, c = len_cut \/ c = len_more -> (exists t, MessageConf21 q base3 v r plain t /\ conn t = c) /\ ~ Read_out c.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - destruct (conf21_onto v r plain len_whole_ 1 (fun _ _ => 0) (fun _ => None) (len_whole_conf v r)) as (t & Ct & Et & _); [intros; lia|intros n j E; discriminate E|]. exists t. split; [|exact Et]. split; [split; [exact Ct|rewrite Et; exact (len_whole_messages q)]|rewrite Et; exact len_whole_out].
  - intros c K. destruct (msg_done q v r c K) as (T & N & _). split; [exact T|]. pose proof (len_conf v r c K) as C. pose proof (conf_sound _ _ _ _ C) as Sd. destruct C as ((s & R) & _). intros O. exact (N (out_unmet _ _ R Sd O)).
Qed.
