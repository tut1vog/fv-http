(** * FS-VI-B, witnesses (file FSH3Push23Ex): pushes over HTTP/3, executions
      that are there

    All are complete executions of [FSH3Push.QRun], with octets and a static
    table.  [Linked] of each is checked, so each is of the domain that the
    theorems are on.

    What is asked of them is computed ([FSH3PushCheck]).

    Executions, of a client that asks for "/a" and a server that promises
    "/b" with Push ID 0:
    - [usual_]: promise, both responses, both used;
    - [ahead_]: the push stream with its content is written, comes and is
      read, and only then is the promise written.  It conforms with
      [AnyOrder] and not with [PromiseFirst];
    - [blind_]: the promise is sent, and the client uses the pushed response
      before the promise has come;
    - [rash_]: the client uses it before there is a promise at all;
    - [twice_]: one Push ID is promised on two request streams;
    - [pair_ n]: two promises and two push streams side by side, the content
      of the first used for Push ID [n];
    - [cancel_], [cancel_late]: the client cancels, and the server writes no
      push stream, or writes one;
    - [reset_]: the server resets the push stream after the header section;
    - [wrong_]: the server writes its response to "/a" on the push stream;
    - [bye_]: the client sends GOAWAY after the promise, and the push goes on;
      [bye_new]: the server promises after it.

    No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HSH3Fit HFXPairEx TRConn3 TRCommon TRGate TRDesyncThree TRUnits3 TRSpots TRExact3 TRVia3Ex TRMade3Ex FSJoinGap FSH3Side FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Msg FSH3Done FSH3Entry FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg FSH3PushServe FSH3PushCheck FSEarly.
From FvHttp Require HFH3Fields HFH3Frames HFH2Push HFXH2PairEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := FSH3Push.conn.
Local Abbreviation makes := FSH3Push.makes.
Local Abbreviation Octet := FSH3Push.Octet.
Local Abbreviation Made := FSH3Push.Made.
Local Abbreviation Takes := FSH3Push.Takes.
Local Abbreviation fields2 := HFXH2PairEx.fields2.
Local Abbreviation ans := HFXH2PairEx.ans.

(** ** The pieces *)
Definition wire_ (c : list cev) : list qev := map QConn c.
Definition ctl_frame (w : HFH3Control.side) (i : nat) (x : bytes) (f : frame) : list cev := [CX (XSay w i x (UFrame f) None); CX (XArrive w i (len x)); CX (XRead (opposite w) i x (UFrame f))].
Definition max_ : list cev := ctl_frame AtClient 2 [x0d; x01; x05] (FMaxPush 5).
Definition ask3 (i : nat) (c : byte) (q : request) : list cev := say_q i c q ++ removelast (get_q i c q).
Definition start_ : list qev := wire_ (greet ++ max_ ++ ask3 0 x61 qa).
Definition blk_b : bytes := blk_ x62.
Definition vow_t (x : byte) : bytes := [x05; x0c; x] ++ blk_b.
(** A promise of "/b" with Push ID [q], and what the client does with it. *)
Definition vow (i : nat) (q : nat) (x : byte) : list qev := [QConn (CX (XSay AtServer i (vow_t x) (UFrame (FPromise q blk_b)) (Some (fields2 qb))))].
Definition hear (i : nat) (q : nat) (x : byte) : list qev := wire_ [come i 14; CX (XRead AtClient i (vow_t x) (UFrame (FPromise q blk_b)))].
Definition learn (i j : nat) : list qev := [QDecode j (Deliver (sec_ i blk_b) (fields2 qb) None)].
Definition head_ (k i : nat) : list qev := [QPut k (say_h i)].
Definition answer (k i : nat) : list qev := [QPut k (say_h i); QPut k (say_d i); QConn (fin_ i)].
Definition dec_at (i j : nat) : cev := CX (XDec AtClient (Deliver (sec_ i blk_ok) (fst (fst ans)) None) j).
Definition begin_ (i q : nat) (x : byte) : list qev := wire_ [CX (XSay AtServer i [x01] (UType 1) None); CX (XSay AtServer i [x] (UType q) None)].
Definition types_ (i q : nat) (x : byte) : list cev := [CX (XRead AtClient i [x01] (UType 1)); CX (XRead AtClient i [x] (UType q))].
(** All of a push stream comes and is read. *)
Definition fetch (i q : nat) (x : byte) : list qev := wire_ ([come i 12] ++ types_ i q x ++ [get_h i; dec_at i 2; get_d i]).
(** All of a response, where [j] units have been read there before. *)
Definition page (i j : nat) : list qev := wire_ [come i 10; get_h i; dec_at i j; get_d i].
Definition mk (x : tx) : list qev := [QMake (Some x)].

(** ** The executions *)
Definition usual_ : list qev := start_ ++ mk (TReq 0) ++ vow 0 0 x00 ++ mk (TPush 0) ++ answer 0 0 ++ begin_ 7 0 x00 ++ answer 1 7 ++ hear 0 0 x00 ++ learn 0 0 ++ page 0 1 ++ [QTake 0 21 (TReq 0)] ++ fetch 7 0 x00 ++ [QTake 7 9 (TPush 0)].
Definition early_ : list qev := start_ ++ mk (TPush 0) ++ begin_ 7 0 x00 ++ answer 0 7 ++ fetch 7 0 x00.
Definition told_ : list qev := vow 0 0 x00 ++ hear 0 0 x00.
Definition ahead_ : list qev := early_ ++ told_ ++ learn 0 0 ++ [QTake 7 9 (TPush 0)].
Definition blind_ : list qev := start_ ++ vow 0 0 x00 ++ mk (TPush 0) ++ begin_ 7 0 x00 ++ answer 0 7 ++ fetch 7 0 x00 ++ [QTake 7 9 (TPush 0)].
Definition rash_ : list qev := early_ ++ [QTake 7 9 (TPush 0)].
Definition twice_ : list qev := start_ ++ wire_ (ask3 4 x61 qa) ++ vow 0 0 x00 ++ vow 4 0 x00 ++ mk (TPush 0) ++ begin_ 7 0 x00 ++ answer 0 7 ++ hear 4 0 x00 ++ learn 4 0 ++ hear 0 0 x00 ++ learn 0 0 ++ fetch 7 0 x00 ++ [QTake 7 9 (TPush 0)].
Definition pair_ (n : nat) : list qev := start_ ++ vow 0 0 x00 ++ vow 0 1 x01 ++ mk (TPush 1) ++ mk (TPush 0) ++ begin_ 11 1 x01 ++ begin_ 7 0 x00 ++ head_ 1 7 ++ answer 0 11 ++ [QPut 1 (say_d 7)] ++ hear 0 0 x00 ++ hear 0 1 x01 ++ learn 0 0 ++ learn 0 1 ++
  fetch 11 1 x01 ++ fetch 7 0 x00 ++ [QTake 7 9 (TPush n)].
Definition refuse3 : list qev := wire_ (ctl_frame AtClient 2 [x03; x01; x00] (FCancel 0)).
Definition cancel_ : list qev := start_ ++ vow 0 0 x00 ++ hear 0 0 x00 ++ learn 0 0 ++ refuse3.
Definition cancel_late : list qev := cancel_ ++ mk (TPush 0) ++ begin_ 7 0 x00 ++ answer 0 7.
Definition reset_ : list qev := start_ ++ vow 0 0 x00 ++ hear 0 0 x00 ++ learn 0 0 ++ mk (TPush 0) ++ begin_ 7 0 x00 ++ head_ 0 7 ++ wire_ ([come 7 7] ++ types_ 7 0 x00 ++ [get_h 7; dec_at 7 2]) ++ [QTake 7 4 (TPush 0); QConn (CX (XReset AtServer 7))].
Definition wrong_ : list qev := start_ ++ vow 0 0 x00 ++ hear 0 0 x00 ++ learn 0 0 ++ mk (TReq 0) ++ begin_ 7 0 x00 ++ answer 0 7 ++ fetch 7 0 x00 ++ [QTake 7 9 (TPush 0)].
Definition leaves_ : list qev := wire_ (ctl_frame AtClient 2 [x07; x01; x05] (FGoaway 5)).
Definition bye_ : list qev := start_ ++ vow 0 0 x00 ++ hear 0 0 x00 ++ learn 0 0 ++ leaves_ ++ mk (TPush 0) ++ begin_ 7 0 x00 ++ answer 0 7 ++ fetch 7 0 x00 ++ [QTake 7 9 (TPush 0)].
Definition bye_new : list qev := start_ ++ leaves_ ++ vow 0 0 x00.

(** The response is made before the promise, and nothing else is early. *)
Definition soon_ : list qev := start_ ++ mk (TPush 0) ++ vow 0 0 x00 ++ hear 0 0 x00 ++ learn 0 0 ++ begin_ 7 0 x00 ++ answer 0 7 ++ fetch 7 0 x00 ++ [QTake 7 9 (TPush 0)].
Definition these : list (list qev) := [usual_; blind_; soon_; twice_; pair_ 0; pair_ 1; cancel_; reset_; wrong_; bye_].
Definition loose : list (list qev) := [ahead_; rash_; rash_ ++ told_; early_; early_ ++ told_].
Local Ltac each_of I := cbn [these loose app In] in I; repeat (destruct I as [<-|I]; [|]); [..|destruct I].
Definition fine (t : list qev) : bool := goes_q t && goes_c (conn t) && negb (some_at (unlabelled t) [] t) && forallb (fun x => match x with CDone _ _ => false | _ => true end) (conn t).
Lemma all_fine : forallb fine (cancel_late :: these ++ loose) = true. Proof. vm_compute. reflexivity. Qed.
Lemma all_play t : In t (cancel_late :: these ++ loose) -> push_plays (conn t).
Proof. intros I. each_of I; push_play. Qed.
Lemma all_units t w : In t (cancel_late :: these ++ loose) -> Whole_units lanes_p w (xs (own w (conn t))).
Proof. intros I. each_of I; revert w; unit_lanes. Qed.
Definition asks_for (q : nat) : option (list field) := Some (fields2 qb).
Lemma all_one t : In t (cancel_late :: these ++ loose) -> Forall (fun x => snd x = asks_for (fst x)) (promises_of (conn t)).
Proof. intros I. each_of I; vm_compute; repeat constructor. Qed.
Theorem linked_if o v r t : In t (cancel_late :: these ++ loose) -> push_fits o v r (conn t) = true -> Linked lanes_p o v r plain t.
Proof.
  intros I F. pose proof (proj1 (forallb_forall _ _) all_fine _ I) as H. unfold fine in H. rewrite !andb_true_iff in H. destruct H as [[[A B] C] D]. apply linked_by; [exact A| |now apply negb_true_iff|exact D].
  exact (push_plain _ _ _ _ _ B (all_play _ I) F (all_one _ I) (fun w => all_units t w I)).
Qed.
(** Each conforms at every level and under every reading of the time of a
    response, in the order that it has. *)
Theorem these_linked o v r t : In t these -> Linked lanes_p o v r plain t.
Proof. intros I. apply linked_if; [right; apply in_or_app; now left|]. unfold push_fits. generalize (v AtClient), (v AtServer). intros a b. each_of I; destruct o, a, b, r; vm_compute; reflexivity. Qed.
Theorem loose_linked v r t : In t loose -> Linked lanes_p AnyOrder v r plain t.
Proof. intros I. apply linked_if; [right; apply in_or_app; now right|]. unfold push_fits. generalize (v AtClient), (v AtServer). intros a b. each_of I; destruct a, b, r; vm_compute; reflexivity. Qed.
Theorem late_linked o v r : v AtServer = LMust -> Linked lanes_p o v r plain cancel_late.
Proof. intros V. apply linked_if; [now left|]. unfold push_fits. rewrite V. generalize (v AtClient). intros a. destruct o, a, r; vm_compute; reflexivity. Qed.

(** ** What they have *)
Local Ltac verdict_ I := let X := fresh in pose proof (verdict_by _ _ _ _ I) as X; match type of X with if ?b then _ else _ => let b' := eval vm_compute in b in replace b with b' in X by (vm_compute; reflexivity) end; exact X.
Local Abbreviation v0 := (fun _ : HFH3Control.side => LMust).
Theorem outcomes : (forall t, In t [usual_; blind_; soon_; twice_; pair_ 0; cancel_; reset_; bye_; cancel_late; ahead_; early_; early_ ++ told_] -> Safe23 t) /\ (forall t, In t [pair_ 1; wrong_; rash_; rash_ ++ told_] -> Viol23 t).
Proof.
  assert (L : forall t, In t (these ++ loose) -> Linked lanes_p AnyOrder v0 ByteG plain t) by (intros t I; apply in_app_or in I as [I|I]; [now apply these_linked|now apply loose_linked]).
  pose proof (late_linked AnyOrder v0 ByteG eq_refl) as Lt. split; intros t I; each_of I; first [verdict_ Lt|match goal with |- _ ?t => assert (F : Linked lanes_p AnyOrder v0 ByteG plain t) by (apply L; cbn [these loose app In]; auto 20); verdict_ F end].
Qed.
(** The readings, on one and the same kind of connection.  What is early is
    the making, the sending or the use. *)
Definition by_when (t : list qev) : list bool := map (fun r => astrayb r t) [RMake; RSend; RUse; RTold].
Theorem readings_apart : by_when usual_ = [false; false; false; false] /\ by_when soon_ = [true; false; false; false] /\ by_when ahead_ = [true; true; false; false] /\
  by_when blind_ = [false; false; false; true] /\ by_when rash_ = [true; true; true; true] /\ by_when (pair_ 1) = [true; true; true; true].
Proof. repeat split; vm_compute; reflexivity. Qed.
Corollary told_send_apart : (AstrayQ RSend ahead_ /\ ~ AstrayQ RTold ahead_) /\ (AstrayQ RTold blind_ /\ ~ AstrayQ RSend blind_).
Proof. repeat split; first [apply astrayb_is; vm_compute; reflexivity|apply astray_not; vm_compute; reflexivity]. Qed.

(** *** A promise that comes after the use *)
Theorem late_promise : EverAstray rash_ /\ ~ EverAstray (rash_ ++ told_) /\ AstrayQ RUse (rash_ ++ told_) /\ Viol23 rash_ /\ Viol23 (rash_ ++ told_).
Proof.
  assert (O : Octet rash_ 7 9 0) by (apply owner_is; vm_compute; reflexivity). split; [|split; [|split; [apply astrayb_is; vm_compute; reflexivity|split; apply (proj2 outcomes); cbn [In]; auto]]].
  - exists 7, 9, (TPush 0), 0. split; [vm_compute; tauto|]. split; [exact O|]. intros (t0 & _ & H). apply promisedb_is in H. vm_compute in H. discriminate H.
  - intros (i & p & n & k & T & Oc & N). assert (X : i = 7 /\ p = 9 /\ n = TPush 0) by (unfold FSH3Push.Takes in T; vm_compute in T; repeat (destruct T as [T|T]; [first [discriminate T|injection T as <- <- <-; auto]|]); destruct T). destruct X as (-> & -> & ->).
    apply owner_is in Oc. vm_compute in Oc. injection Oc as <-. apply N. destruct (made_nth (rash_ ++ told_) 0 (Some (TPush 0)) ltac:(vm_compute; reflexivity)) as (t0 & M). exists t0. split; [exact M|]. apply promisedb_is. vm_compute. reflexivity.
Qed.

(** *** The order of the two streams *)
Lemma early_lane : Push_lane (conn early_) 7 0. Proof. split; [reflexivity|]. vm_compute. eauto. Qed.
Theorem ahead_order v r cfg P : Linked lanes_p AnyOrder v r plain ahead_ /\ ~ PushConf P PromiseFirst v r cfg (conn ahead_).
Proof.
  split; [apply loose_linked; now left|]. intros C. unfold ahead_ in C. rewrite conn_app in C. apply push_front in C. pose proof (first_promised _ _ _ _ _ _ _ C early_lane) as H. apply promisedb_is in H. vm_compute in H. discriminate H.
Qed.
(** *** Where the client is, without a word about the verdict *)
Theorem waits_here : Waiting early_ 7 0 /\ Safe23 early_ /\ Unproved (early_ ++ told_) 0 /\ (forall fs, ~ Decoded_promise (conn (early_ ++ told_)) 0 fs) /\ Safe23 (early_ ++ told_).
Proof.
  split; [|split; [apply (proj1 outcomes); cbn [In]; auto 20|split; [|split; [|apply (proj1 outcomes); cbn [In]; auto 20]]]].
  - split; [split; [reflexivity|vm_compute; eauto]|]. split; [exists 9; apply in_message_dec; vm_compute; reflexivity|]. intros H. apply toldb_is in H. vm_compute in H. discriminate H.
  - split; [apply toldb_is; vm_compute; reflexivity|]. intros h j txt blk _ (s & fs & f & I & _). vm_compute in I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I.
  - intros fs (x & y & s & f & j & txt & blk & E & N). assert (S : In (XDec AtClient (Deliver s fs f) j) (xs (conn (early_ ++ told_)))) by (rewrite E; apply in_elt). vm_compute in S. repeat (destruct S as [S|S]; [first [discriminate S|injection S as <- _ _ <-; vm_compute in N; discriminate N]|]). destruct S.
Qed.

(** *** Cancelling, and leaving *)
Lemma push_fails P o v r cfg w c : each (push_ok P o (v w) w) [] (own w c) = false -> ~ PushConf P o v r cfg c.
Proof. intros E C. rewrite (push_rule _ _ _ _ _ w _ C) in E. discriminate E. Qed.
Theorem cancel_levels : (forall o v r, v AtServer = LMust -> Linked lanes_p o v r plain cancel_late) /\ forall o v r cfg, v AtServer = LShould -> ~ PushConf lanes_p o v r cfg (conn cancel_late).
Proof. split; [exact late_linked|]. intros o v r cfg V. apply (push_fails _ _ _ _ _ AtServer). rewrite V. destruct o; vm_compute; reflexivity. Qed.
Theorem bye_apart : (forall o v r, Linked lanes_p o v r plain bye_) /\ goes_q bye_new = true /\ forall o v r cfg, ~ PushConf lanes_p o v r cfg (conn bye_new).
Proof.
  split; [intros o v r; apply these_linked; cbn [these In]; auto 20|]. split; [vm_compute; reflexivity|]. intros o v r cfg. apply (push_fails _ _ _ _ _ AtServer). destruct o, (v AtServer); vm_compute; reflexivity.
Qed.
(** One Push ID on two request streams is one promised request. *)
Theorem twice_one : Promised_on 0 0 (conn twice_) /\ Promised_on 0 4 (conn twice_) /\ (forall i q, Push_lane (conn twice_) i q -> i = 7 /\ q = 0) /\ Safe23 twice_.
Proof.
  split; [eexists _, _, _; vm_compute; auto 40|]. split; [eexists _, _, _; vm_compute; auto 40|]. split; [|apply (proj1 outcomes); cbn [In]; auto]. intros i q [_ (a & b & r & E)].
  do 8 (destruct i as [|i]; [vm_compute in E; first [discriminate E|injection E as _ _ <- _; auto]|]). vm_compute in E. discriminate E.
Qed.

(** *** What the server does not see *)
Theorem told_unseen : let h := early_ ++ vow 0 0 x00 in let es := hear 0 0 x00 in seenq (h ++ es) = seenq h /\ runsq (h ++ es) /\ ~ Told 0 (conn h) /\ Told 0 (conn (h ++ es)).
Proof.
  cbv zeta. assert (R : runsq ((early_ ++ vow 0 0 x00) ++ hear 0 0 x00)) by (apply goes_qrun; vm_compute; reflexivity). split; [exact (client_unseen _ _ R ltac:(vm_compute; reflexivity))|]. split; [exact R|]. split; [intros H; apply toldb_is in H; vm_compute in H; discriminate H|apply toldb_is; vm_compute; reflexivity].
Qed.
(** That the client is at the end of a response is the client's own word. *)
Definition half_ : list qev := start_ ++ mk (TReq 0) ++ head_ 0 0 ++ wire_ [come 0 5; get_h 0; dec_at 0 0].
Theorem read_out_unseen : let es := [QConn (CDone AtClient 0)] in seenq (half_ ++ es) = seenq half_ /\ runsq (half_ ++ es) /\ Read_out (conn half_) /\ ~ Read_out (conn (half_ ++ es)).
Proof.
  cbv zeta. assert (R : runsq (half_ ++ [QConn (CDone AtClient 0)])) by (apply goes_qrun; vm_compute; reflexivity). split; [exact (client_unseen _ _ R eq_refl)|]. split; [exact R|]. split; [apply no_done3; vm_compute; reflexivity|].
  intros O. destruct (O AtClient 0 (conn half_) [] (conn_app _ _)) as [I _]. vm_compute in I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I.
Qed.
