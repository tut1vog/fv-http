(** * FS-VI-B, witnesses with messages (file FSH3PushMsgEx)

    [FSH3Push23Ex] has executions of the layer of the connection.  Here the
    requests, the promises and the responses in them are valid too.

    - [spoken_full]: seven of them are in [FSH3PushMsg.FullPushConf], among
      them one where the push stream is read before its promise comes, one
      with a Push ID on two request streams, one with two pushes side by
      side, and one that goes on after GOAWAY;
    - [filedb_ok], [hearsb_ok]: the duties of [FSH3PushServe.Serves],
      computed;
    - [usual_served], [ahead_served]: each of two is of a server that goes by
      what it sees and keeps all of them, so those theorems are of something.
      The second is for [AnyOrder] only.

    The method of a response binds by [FSH3Msg.KnownR].

    No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HSH3Fit HFXPairEx TRConn3 TRCommon TRGate TRDesyncThree TRUnits3 TRSpots TRExact3 TRVia3Ex TRMade3Ex FSJoinGap FSH3Side FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Msg FSH3Done FSH3Entry FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg FSH3PushServe FSH3PushCheck FSEarly FSH3Push23Ex.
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

(** ** With the messages *)
Definition knows_ : HFH3Control.side -> HFH2Push.facts := fun _ => HFH2Push.Facts (fun m => m = get_) (fun m => m = get_) (fun _ => True) (fun a => a = B "a").
Definition spoken : list (list qev) := [usual_; blind_; soon_; twice_; pair_ 0; ahead_; bye_].
Local Ltac each_of I := cbn [spoken these loose app In] in I; repeat (destruct I as [<-|I]; [|]); [..|destruct I].
Definition replies (c : list cev) (i : nat) (l : list HFH3Frames.event) : Prop := l = [HFH3Frames.Headers ok_; HFH3Frames.Data (B "abc")] \/ l = [] /\ ~ In (XFin AtServer i) (xs c).
Local Ltac lanes12 i Rq := destruct i as [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]; try discriminate Rq.
Lemma replies_fit d c i l : (d = HFH3Frames.Reply get_ \/ d = HFH3Frames.Push get_) -> replies c i l -> Fits_ base3 d l (In (XFin AtServer i) (xs c)).
Proof.
  intros D [->|[-> N]]; [|split; [congruence|intros F; destruct (N F)]]. assert (A : accepted base3 d [HFH3Frames.Headers ok_; HFH3Frames.Data (B "abc")]) by (destruct D as [->| ->]; [exact (ok_right _)|exact (ok_right (B "abc"))]). split; [intros _; exact (accepted_well _ _ _ A)|intros _; exact A].
Qed.
Lemma spoken_these t : In t spoken -> In t (these ++ loose). Proof. intros I. each_of I; cbn [these loose app In]; auto 20. Qed.
Lemma spoken_reply t i : In t spoken -> is_req i -> replies (conn t) i (events AtServer i (strip lanes_p (conn t))).
Proof.
  intros I Rq. lanes12 i Rq; each_of I; first [left; vm_compute; reflexivity|right; split; [vm_compute; reflexivity|absent]].
Qed.
Lemma strip_split c : forall a e b, strip lanes_p c = a ++ e :: b -> exists c1 c2, c = (c1 ++ [e]) ++ c2 /\ strip lanes_p (c1 ++ [e]) = a ++ [e] /\ strip lanes_p c2 = b.
Proof.
  induction c as [|x c IH]; intros a e b E; [destruct a; discriminate E|]. cbn [strip filter] in E. destruct (negb (push_event lanes_p x)) eqn:Q.
  - destruct a as [|y a]; injection E as -> E; [exists [], c; cbn [app strip filter]; rewrite Q; auto|]. destruct (IH _ _ _ E) as (c1 & c2 & -> & A & B). exists (y :: c1), c2. split; [reflexivity|]. split; [|exact B]. cbn [app strip filter]. rewrite Q. cbn [app]. f_equal. exact A.
  - destruct (IH _ _ _ E) as (c1 & c2 & -> & A & B). exists (x :: c1), c2. split; [reflexivity|]. split; [|exact B]. cbn [app strip filter]. rewrite Q. exact A.
Qed.
Lemma answers_known c0 s : CRun c0 s -> let c := strip lanes_p c0 in (forall i, is_req i -> replies c0 i (events AtServer i c)) -> (forall s fs f j, In (XDec AtServer (Deliver s fs f) j) (xs c) -> method_in fs = Some get_) -> Answers KnownR base3 c.
Proof.
  intros R c H D i m c1 x c2 Rq N E (j & s0 & fs & fb & _ & I & _ & M). assert (Dm := D s0 fs fb j ltac:(rewrite E, xs_app; apply in_or_app; now left)). rewrite Dm in M. injection M as <-.
  destruct (replies_fit _ _ _ _ (or_introl eq_refl) (H i Rq)) as [W F]. assert (Ec : events AtServer i c = events AtServer i (c1 ++ [CX x]) ++ events AtServer i c2) by (rewrite E, <- events_app, <- app_assoc; reflexivity). split.
  - intros (txt & u & gs & ->). apply (well_front base3 _ _ (events AtServer i c2)). rewrite <- Ec. apply W. rewrite Ec, events_app. intros Z. apply app_eq_nil in Z as [Z _]. apply app_eq_nil in Z as [_ Z]. unfold events in Z. cbn in Z. rewrite Nat.eqb_refl in Z. discriminate Z.
  - intros ->. destruct (strip_split _ _ _ _ E) as (d1 & d2 & E' & S1 & S2). rewrite E' in R. assert (J1 : In (XFin AtServer i) (xs (strip lanes_p (d1 ++ [CX (XFin AtServer i)])))) by (rewrite S1, xs_app; apply in_or_app; right; now left).
    destruct (strip_fits _ _ _ _ _ i R J1) as [_ Z]. rewrite S2 in Z. assert (J : In (XFin AtServer i) (xs c0)) by (rewrite E', !xs_app; apply in_or_app; left; apply in_or_app; right; now left).
    specialize (F J). rewrite Ec, Z, app_nil_r, events_app in F. cbn in F. now rewrite app_nil_r in F.
Qed.
Lemma spoken_asks t : In t spoken -> Asks base3 (strip lanes_p (conn t)).
Proof.
  intros I. assert (S : forall i, is_req i -> events AtClient i (strip lanes_p (conn t)) = [HFH3Frames.Headers (ask_ get_ (B "/a"))] \/ events AtClient i (strip lanes_p (conn t)) = [] /\ ~ In (XFin AtClient i) (xs (strip lanes_p (conn t)))).
  { intros i Rq. lanes12 i Rq; each_of I; first [left; vm_compute; reflexivity|right; split; [vm_compute; reflexivity|absent]]. }
  apply asks_by; intros i Rq; destruct (S i Rq) as [->|[-> N]]; auto; [|discriminate]. right. apply ask_right; auto.
Qed.
Lemma promised_get : Fit_request base3 (knows_ AtServer) (fields2 qb).
Proof. split; [apply (ask_right get_ (B "/b")); auto|]. split; [exists get_; repeat split; reflexivity|]. split; [exact I|]. exists (B "a"). split; reflexivity. Qed.
Lemma spoken_promises t : In t spoken -> Forall (fun x => snd x = Some (fields2 qb)) (promises_of (conn t)).
Proof. intros I. each_of I; vm_compute; repeat constructor. Qed.
Lemma spoken_promise t i txt q blk fs : In t spoken -> In (CX (XSay AtServer i txt (UFrame (FPromise q blk)) fs)) (conn t) -> fs = Some (fields2 qb).
Proof. intros I J. apply (proj1 (Forall_forall _ _) (spoken_promises t I) (q, fs)). apply in_flat_map. eexists. split; [exact J|now left]. Qed.
Lemma spoken_pushed t i : In t spoken -> own_uni i = true -> pushes lanes_p i = true -> replies (conn t) i (push_events i (conn t)).
Proof.
  intros I U L. unfold pushes in L. rewrite U in L. unfold lanes_p in L. cbn [andb] in L. apply orb_true_iff in L as [L|L]; apply Nat.eqb_eq in L as ->; each_of I; first [left; vm_compute; reflexivity|right; split; [vm_compute; reflexivity|absent]].
Qed.
Theorem spoken_msgs t : In t spoken -> (forall i q, Push_lane (conn t) i q -> pushes lanes_p i = true) -> Msgs lanes_p KnownR base3 knows_ (conn t).
Proof.
  intros I Pl. assert (G : goes_c (conn t) = true) by (each_of I; vm_compute; reflexivity). split; [split; [exact (spoken_asks t I)|split]|split].
  - intros i Rq. exists get_. split; [discriminate|]. destruct (replies_fit _ _ _ _ (or_introl eq_refl) (spoken_reply t i I Rq)) as [W F]. split; [exact W|]. intros X. exact (F (strip_fin _ _ _ _ X)).
  - apply (answers_known _ _ (state_run _ G)); [exact (fun i => spoken_reply t i I)|]. intros s fs f j J. each_of I; vm_compute in J; repeat (destruct J as [J|J]; [first [discriminate J|injection J as _ <- _ _; reflexivity]|]); destruct J.
  - intros i txt q blk fs J. injection (spoken_promise t i txt q blk _ I J) as ->. exact promised_get.
  - intros i q L. pose proof (spoken_pushed t i I (proj1 L) (Pl i q L)) as Re. split.
    + exists get_. split; [discriminate|]. exact (replies_fit _ _ _ _ (or_intror eq_refl) Re).
    + intros m (j & txt & blk & fs & J & M). injection (spoken_promise t j txt q blk _ I J) as ->. vm_compute in M. injection M as <-. exact (replies_fit _ _ _ _ (or_intror eq_refl) Re).
Qed.
(** Whole executions, with requests, promises and responses that are valid. *)
Theorem spoken_full o v r t : In t spoken -> o = AnyOrder \/ t <> ahead_ -> FullPushConf lanes_p o v r plain KnownR base3 knows_ t.
Proof.
  intros I Or. assert (K : Linked lanes_p o v r plain t). { destruct Or as [->|N]; [pose proof (spoken_these t I) as J; apply in_app_or in J as [J|J]; [now apply these_linked|now apply loose_linked]|]. apply these_linked. each_of I; cbn [these In]; auto 20. }
  destruct K as (R & C & L & O). split; [|exact O]. split; [exact R|]. split; [exact C|]. split; [exact L|]. split; [apply spoken_msgs; [exact I|]; intros i q La; exact (proj1 (head_rules _ _ _ _ _ _ _ _ C La))|].
  intros i u q fs _ D. destruct D as (x & y & s & f & j & txt & blk & E & N). assert (Ef : fs = fields2 qb); [|subst fs; exact promised_get].
  assert (S : In (XDec AtClient (Deliver s fs f) j) (xs (conn t))) by (rewrite E; apply in_elt). assert (Nt : Promise_unit (conn t) (stream s) j) by (exists txt, q, blk; exact N). apply promise_unitb_is in Nt. clear - I S Nt.
  each_of I; vm_compute in S; repeat (destruct S as [S|S]; [first [discriminate S|injection S as <- <- <- <-; first [reflexivity|vm_compute in Nt; discriminate Nt]]|]); destruct S.
Qed.

(** *** Servers of these *)
Definition misfiled (l : list qev) (a : list qev) (e : qev) : bool := match e with
  | QPut k (CX (XSay AtServer i _ _ _)) => match made_ k [] l with
      | Some (src, _) => negb ((negb (on_request i) || match src with Some (TReq j) => j =? i | _ => false end) &&
          (negb (own_uni i) || match said AtServer i (xs (conn l)) with (_, UType 1) :: (_, UType q) :: _ => match src with Some (TPush q') => q' =? q | _ => false end | _ => true end))
      | None => false end
  | _ => false end.
Lemma filedb_ok l : some_at (misfiled l) [] l = false -> Filed l.
Proof.
  intros N i u k src t0 (a & txt & x & fs & b & E & _) M. apply made_is in M. assert (F : misfiled l a (QPut k (CX (XSay AtServer i txt x fs))) = false).
  { destruct (misfiled l a (QPut k (CX (XSay AtServer i txt x fs)))) eqn:U; [|reflexivity]. rewrite <- N. symmetry. apply (some_is _ (fun a e => misfiled l a e = true)); [reflexivity|eauto]. }
  cbn [misfiled] in F. rewrite M in F. apply negb_false_iff, andb_true_iff in F as [F1 F2]. split.
  - intros Q. rewrite Q in F1. cbn [negb orb] in F1. destruct src as [[j|q]|]; try discriminate F1. now apply Nat.eqb_eq in F1 as ->.
  - intros q [Ow (h1 & h2 & r & H)]. rewrite Ow, H in F2. cbn [negb orb] in F2. destruct src as [[j|q']|]; try discriminate F2. now apply Nat.eqb_eq in F2 as ->.
Qed.
Definition unheard (a : list qev) (e : qev) : bool := match e with QMake (Some (TReq i)) => match heard AtServer i (xs (conn a)) with [] => true | _ => false end | _ => false end.
Lemma hearsb_ok l : some_at unheard [] l = false -> Hears l.
Proof.
  intros N a i b E Z. assert (X : some_at unheard [] l = true); [|congruence]. apply (some_is _ (fun a e => unheard a e = true)); [reflexivity|]. exists a, (QMake (Some (TReq i))), b. split; [exact E|]. cbn [unheard]. now rewrite Z.
Qed.
Theorem spoken_served o v r t : In t spoken -> o = AnyOrder \/ t <> ahead_ -> some_at (misfiled (mineq t)) [] (mineq t) = false -> some_at unheard [] (mineq t) = false ->
  exists B, Kept (Serves lanes_p o v r plain KnownR base3 knows_) B /\ One_way viewq B /\ B t.
Proof.
  intros I Or Fi He. pose proof (spoken_full o v r t I Or) as F. apply (serves_served lanes_p o v r plain KnownR base3 knows_ ltac:(discriminate) t F).
  split; [exact (proj1 (proj2 (msg_ends3 lanes_p o v r plain KnownR base3 knows_ ltac:(discriminate) t (proj1 (proj1 F))) (proj1 F)))|]. split; [exact (filedb_ok _ Fi)|exact (hearsb_ok _ He)].
Qed.
(** There are servers that go by what they see, and do just that. *)
Corollary usual_served v r : exists B, Kept (Serves lanes_p PromiseFirst v r plain KnownR base3 knows_) B /\ One_way viewq B /\ B usual_ /\ Safe23 usual_.
Proof.
  destruct (spoken_served PromiseFirst v r usual_ ltac:(now left) ltac:(right; vm_compute; discriminate) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (B0 & K & O & H). exists B0. split; [exact K|]. split; [exact O|]. split; [exact H|]. apply (proj1 outcomes). now left.
Qed.
Corollary ahead_served v r : exists B, Kept (Serves lanes_p AnyOrder v r plain KnownR base3 knows_) B /\ One_way viewq B /\ B ahead_ /\ Safe23 ahead_ /\ Waits ahead_.
Proof.
  destruct (spoken_served AnyOrder v r ahead_ ltac:(cbn [spoken In]; auto 20) ltac:(now left) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (B0 & K & O & H). exists B0. split; [exact K|]. split; [exact O|]. split; [exact H|]. split; [apply (proj1 outcomes); cbn [In]; auto 20|].
  intros a i u q b E. apply toldb_is. destruct (toldb q (conn a)) eqn:T; [reflexivity|]. assert (X : some_at (fun a e => match e with QTake _ _ (TPush q) => negb (toldb q (conn a)) | _ => false end) [] ahead_ = true); [|vm_compute in X; discriminate X].
  apply (some_is _ (fun a e => match e with QTake _ _ (TPush q) => negb (toldb q (conn a)) | _ => false end = true)); [reflexivity|]. exists a, (QTake i u (TPush q)), b. split; [exact E|]. now rewrite T.
Qed.
