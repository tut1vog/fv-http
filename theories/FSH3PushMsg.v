(** * FS-VI-B, FS109, FS110 and FS113 (file FSH3PushMsg): HTTP/3 messages
      with pushes, and what two ends that keep the rules have

    [FSH3PushConf.PushConf] is of the connection: frames, streams, Push IDs
    and QPACK.  Here it is put under the acts of [FSH3Push.QRun], and the
    rules of messages are added.

    - [Labelled]: a decoding of the client is registered as one of a promise
      ([QDecode]) if and only if it is of a PUSH_PROMISE;
    - [wc_sound]: then the two ends read alike, after the renaming that SD
      2.3 judges by.  This is all that it takes of a connection
      ([FSH3Push.sound23]);
    - [read_out_wc]: and the duty to complete is the same there.

    Messages:
    - [Asks], [Shaped], [Answers] of [FSH3Msg], for the request streams with
      their promises taken out (§4.1: PUSH_PROMISE frames may be between the
      frames of a response and are no part of it);
    - [Fit_request], [Promises3]: a promised request is a whole request with
      no content, safe, cacheable, for an authority that the server speaks
      for (§4.6).  [HFH2Push.facts] has what an end knows of these, as over
      HTTP/2;
    - [Pushed_fits]: a push stream carries one response, with no promise in
      it ([HFH3Frames.Push]), to the method of its promise.  Before there is
      a promise, to some method;
    - [Heeds3]: of a promise that is not one by what the client knows, the
      client uses nothing (§4.6: "responses ... MUST NOT be used").

    [PushMsg]: all of it; [FullPushConf]: with [FSH3Done.Read_out].  The
    first is of each end and of the two together as [PushConf] is, and the
    second is of the two ends as they run together.

    [Linked]: [PushConf], [Labelled] and [Read_out], with no rule of messages.
    The verdict needs no more, so the next ones are of it:
    - [push_verdict]: a desync of SD 2.3 is a wrong source, in every
      reading, with no premise; [push_closed]: and no end is open.

    What two ends have to do, for no desync to be there:
    - [Filed]: a server writes on a request stream the response to this
      request, and on a push stream the one to the request of its Push ID;
    - [Timely_open_]: it makes a response to a request that is there;
    - [By_lane]: a client uses for a request what is on its stream, and for a
      Push ID what is on the stream of it;
    - [Waits]: it does not use a pushed response before it has read a
      promise of the Push ID.
    [kept_use]: then nothing is wrong by [RUse] or by [RTold], in whatever
    order the server sends and the streams come.  [kept_send]: with
    [PromiseFirst] not by [RSend] either, and then [Waits] is not needed.
    [kept_make]: for [RMake] a server has to promise first and then make the
    response ([Made_after]).
    [linked_safe], [push_safe]: so such a connection is [Safe23], and so is every beginning
    of it, for [full_push_front].

    No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXH3Life HFXH3Joint HFXBackH3 HFXH3End HXMade3 TRCommon TRGate TRDesync TRBreach TRUnits TRUnits3 TRSpots TRConn3 TRDesyncThree TRExact3 TRBreach3 TRJust TRMade3 TRRelay TRDesyncPair TRSides TRLink FSJoinGap FSH3Side FSH3Local FSH3Conf FSH3Stage FSH3Msg FSH3Done FSThree22 FSH3Push FSH3Push23 FSH3PushConf.
From FvHttp Require HFH3Fields HFH3Frames HFH2Push FSJoinState.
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

(** ** The renamed connection, back *)
Lemma sayings_wc w i t : sayings w (xl i) (xs (wc t)) = sayings w i (xs (conn t)).
Proof.
  assert (S : forall w i e, sayings w (xl i) [hx e] = sayings w i [e]) by (intros v j e; destruct e; cbn; rewrite ?xl_eqb; reflexivity).
  induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite wc_app, conn_app, !xs_app, !sayings_app, IH. f_equal.
  destruct e as [src|k [e|v j|v j]|[e|v j|v j]|j op|j p n]; try reflexivity; exact (S w i e).
Qed.
Lemma wc_back t : forall c1 e c2, wc t = c1 ++ e :: c2 -> exists a x b, t = a ++ x :: b /\ wc a = c1 /\ exists e0, e = hc e0 /\ (x = QConn e0 \/ exists k, x = QPut k e0).
Proof.
  induction t as [|x t IH]; intros c1 e c2 E; [destruct c1; discriminate E|]. change (x :: t) with ([x] ++ t) in E. rewrite wc_app in E.
  assert (D : wc [x] = [] \/ exists e0, wc [x] = [hc e0] /\ (x = QConn e0 \/ exists k, x = QPut k e0)) by (destruct x; cbn; eauto 6). destruct D as [D|(e0 & D & X)]; rewrite D in E; cbn [app] in E.
  - destruct (IH _ _ _ E) as (a & y & b & -> & W & R). exists (x :: a), y, b. split; [reflexivity|]. split; [|exact R]. change (x :: a) with ([x] ++ a). now rewrite wc_app, D, W.
  - destruct c1 as [|y c1]; injection E as <- E; [exists [], x, t; eauto|]. destruct (IH _ _ _ E) as (a & y & b & -> & W & R). exists (x :: a), y, b. split; [reflexivity|]. split; [|exact R]. change (x :: a) with ([x] ++ a). now rewrite wc_app, D, W.
Qed.
Lemma conn_back t : forall c1 e c2, conn t = c1 ++ e :: c2 -> exists a x b, t = a ++ x :: b /\ conn a = c1 /\ conn [x] = [e].
Proof.
  induction t as [|x t IH]; intros c1 e c2 E; [destruct c1; discriminate E|]. change (x :: t) with ([x] ++ t) in E. rewrite conn_app in E.
  assert (D : conn [x] = [] \/ exists e0, conn [x] = [e0]) by (destruct x; cbn; eauto). destruct D as [D|(e0 & D)]; rewrite D in E; cbn [app] in E.
  - destruct (IH _ _ _ E) as (a & y & b & -> & W & R). exists (x :: a), y, b. split; [reflexivity|]. split; [|exact R]. change (x :: a) with ([x] ++ a). now rewrite conn_app, D, W.
  - destruct c1 as [|y c1]; injection E as <- E; [exists [], x, t; auto|]. destruct (IH _ _ _ E) as (a & y & b & -> & W & R). exists (x :: a), y, b. split; [reflexivity|]. split; [|exact R]. change (x :: a) with ([x] ++ a). now rewrite conn_app, D, W.
Qed.
Lemma wc_in_back t y : In y (xs (wc t)) -> exists x, y = hx x /\ (In (QConn (CX x)) t \/ exists k, In (QPut k (CX x)) t).
Proof.
  intros I. apply cx_in_xs in I. apply in_split in I as (c1 & c2 & E). destruct (wc_back _ _ _ _ E) as (a & x & b & -> & _ & e0 & H & X). destruct e0 as [e0|w i|w i]; try discriminate H. injection H as ->. exists e0. split; [reflexivity|].
  destruct X as [-> |(k & ->)]; [left|right; exists k]; apply in_elt.
Qed.
Lemma lane_or_none t w j : (exists i, j = xl i) \/ (said w j (xs (wc t)) = [] /\ heard w j (xs (wc t)) = []).
Proof.
  destruct (said w j (xs (wc t))) as [|[x u] l] eqn:S.
  - destruct (heard w j (xs (wc t))) as [|[x u] l] eqn:H; [now right|left]. assert (I : In (x, u) (heard w j (xs (wc t)))) by (rewrite H; now left). apply heard_in, wc_in_back in I as (e & E & _). destruct e; try discriminate E. injection E as _ -> _ _. eauto.
  - left. assert (I : In (x, u) (said w j (xs (wc t)))) by (rewrite S; now left). apply said_in in I as (fs & I). apply wc_in_back in I as (e & E & _). destruct e; try discriminate E. injection E as _ -> _ _ _. eauto.
Qed.
Lemma conn_in t e : In e (conn t) -> exists a x b, t = a ++ x :: b /\ conn [x] = [e].
Proof. intros I. apply in_split in I as (c1 & c2 & E). destruct (conn_back _ _ _ _ E) as (a & x & b & Et & _ & X). eauto. Qed.
Theorem read_out_wc t : Read_out (wc t) <-> Read_out (conn t).
Proof.
  assert (F : forall a w i, In (XFin w (xl i)) (xs (wc a)) <-> In (XFin w i) (xs (conn a))).
  { intros a w i. split; intros I.
    - apply wc_in_back in I as (x & E & X). destruct x; try discriminate E. injection E as -> E. apply xl_inj in E as <-. apply cx_in_xs. destruct X as [X|(k & X)]; apply in_split in X as (b & c & ->); rewrite conn_app; apply in_or_app; right; now left.
    - apply cx_in_xs, conn_in in I as (b & x & c & -> & X). apply cx_in_xs. rewrite wc_app. apply in_or_app. right. change (x :: c) with ([x] ++ c). rewrite wc_app. apply in_or_app. left. destruct x; try discriminate X; injection X as ->; now left. }
  assert (B : forall a w i, Out_by w (xl i) (wc a) <-> Out_by w i (conn a)) by (intros a w i; unfold Out_by; now rewrite F, said_wc, heard_wc). split.
  - intros O w i c1 c2 E. destruct (conn_back _ _ _ _ E) as (a & x & b & -> & <- & X). apply B. apply (O w (xl i) (wc a) (wc b)). change (x :: b) with ([x] ++ b). rewrite !wc_app. f_equal. destruct x; try discriminate X; injection X as ->; reflexivity.
  - intros O w j c1 c2 E. destruct (wc_back _ _ _ _ E) as (a & x & b & -> & <- & e0 & H & X). destruct e0 as [?|? ?|v i]; try discriminate H. injection H as -> ->. apply B. apply (O v i (conn a) (conn b)). change (x :: b) with ([x] ++ b). rewrite !conn_app. f_equal. destruct X as [-> |(k & ->)]; reflexivity.
Qed.

(** ** Which decoding is of what *)
Definition Promise_unit (c : list cev) (h j : nat) : Prop := exists txt q blk, nth_error (heard AtClient h (xs c)) j = Some (txt, UFrame (FPromise q blk)).
Definition Labelled (t : list qev) : Prop := forall a e b, t = a ++ e :: b -> match e with
  | QConn (CX (XDec AtClient (Deliver s _ _) j)) => ~ Promise_unit (conn t) (stream s) j
  | QDecode j op => exists s fs f, op = Deliver s fs f /\ Promise_unit (conn a) (stream s) j
  | _ => True end.
Lemma unit_more c c' h j : Promise_unit c h j -> Promise_unit (c ++ c') h j.
Proof. intros (txt & q & blk & N). exists txt, q, blk. rewrite xs_app, heard_app. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence. Qed.
Theorem labelled_front a b : Labelled (a ++ b) -> Labelled a.
Proof.
  intros L x e y E. pose proof (L x e (y ++ b) ltac:(rewrite E, <- app_assoc; reflexivity)) as L0. destruct e as [src|k e|e|j op|i p n]; try exact I; [|exact L0].
  destruct e as [[| | |[] [] j| | | | |]| |]; try exact I. intros U. apply L0. rewrite conn_app. now apply unit_more.
Qed.

Section Dom.
Variables (P : nat -> bool) (o : order) (v : HFH3Control.side -> level) (r : timing) (cfg : config).
Local Abbreviation PConf := (PushConf P o v r cfg).

(** ** What the connection has *)
Lemma no_client_promise c i txt q blk fs : PConf c -> ~ In (XSay AtClient i txt (UFrame (FPromise q blk)) fs) (xs c).
Proof.
  intros C I. destruct (each_event _ AtClient (XSay AtClient i txt (UFrame (FPromise q blk)) fs) _ (push_rule _ _ _ _ _ AtClient _ C) eq_refl I) as (a & b & _ & K). cbn [push_ok] in K. unfold say_push in K. cbv zeta in K. destruct (pushes P i); discriminate K.
Qed.
(** A section that is decoded was read, at this unit. *)
Lemma deliver_read c w a b s fs f j : PConf c -> xs c = a ++ XDec w (Deliver s fs f) j :: b -> exists x, nth_error (heard w (stream s) (xs c)) j = Some x.
Proof.
  intros C E. destruct (push_parts _ _ _ _ _ _ _ (proj2 C w)) as ((m & n & _ & (p & q & z & I) & _) & _). rewrite E in I at 1. unfold hat in I. rewrite map_app in I. cbn [map he hop] in I. fold (hat P a) (hat P b) in I.
  change (XDec w (Deliver (hsec P s) fs (option_map (hfeed P) f)) j :: hat P b) with ([XDec w (Deliver (hsec P s) fs (option_map (hfeed P) f)) j] ++ hat P b) in I. rewrite app_assoc in I. apply in_prefix in I as (z1 & I). apply in_last_deliver in I as (z0 & rest & d' & I & T & _).
  apply take_src_incl in T as [T _]. destruct (ii_src _ _ _ _ _ (in_inv _ _ _ _ _ _ _ I) _ _ T) as (u1 & u2 & txt & blk & D0 & E1 & J & _). cbn [hsec stream] in E1, J.
  assert (N : nth_error (heard w (hl P (stream s)) (hat P a)) j <> None).
  { rewrite E1, heard_app, J. change (XRead w (hl P (stream s)) txt (UFrame (FHeaders blk)) :: u2) with ([XRead w (hl P (stream s)) txt (UFrame (FHeaders blk))] ++ u2). rewrite heard_app, heard_one, same_side_refl, Nat.eqb_refl. cbn [andb app]. rewrite nth_error_app2, Nat.sub_diag by lia. discriminate. }
  rewrite hat_heard, nth_error_map in N. destruct (nth_error (heard w (stream s) a) j) as [x|] eqn:Q; [|now destruct N]. exists x. rewrite E, heard_app, nth_error_app1; [exact Q|]. apply nth_error_Some. congruence.
Qed.
Theorem wc_sound t s0 : QRun t s0 -> PConf (conn t) -> Labelled t -> forall w, Sound3 w (xs (wc t)).
Proof.
  intros R C L w. split; [split|].
  - intros j. destruct (lane_or_none t (opposite w) j) as [(i & ->)|[_ ->]]; [|reflexivity]. rewrite said_wc, heard_wc. exact (units_alike _ _ _ _ _ _ C w i).
  - intros t1 t2 s fs f j E. assert (I : In (XDec (opposite w) (Deliver s fs f) j) (xs (wc t))) by (rewrite E; apply in_elt). apply wc_in_back in I as (x & Ex & X).
    destruct x as [| | |w0 op j0| | | | |]; try discriminate Ex. destruct op as [| |s1 fs0 f0| |]; try discriminate Ex. cbn -[xl] in Ex. injection Ex as <- -> <- <- <-. cbn [stream]. rewrite sayings_wc.
    assert (Xc : In (QConn (CX (XDec (opposite w) (Deliver s1 fs f) j))) t). { destruct X as [X|(k & X)]; [exact X|]. apply in_split in X as (a & b & Et). destruct (put_known _ _ _ _ _ _ R Et) as [_ Q]. discriminate Q. }
    apply in_split in Xc as (a' & b' & Et). assert (Ec : xs (conn t) = xs (conn a') ++ XDec (opposite w) (Deliver s1 fs f) j :: xs (conn b')) by (rewrite Et, conn_app, xs_app; reflexivity).
    destruct (sections_alike _ _ _ _ _ _ C w _ _ _ _ _ _ Ec) as (txt & u & blk & N & [-> |(q & ->)]); [now exists txt, blk|exfalso]. destruct w; [apply nth_error_In in N; apply sayings_in in N; exact (no_client_promise _ _ _ _ _ _ C N)|].
    apply (L _ _ _ Et). destruct (deliver_read _ _ _ _ _ _ _ _ C Ec) as (x & H). pose proof (unit_same _ _ _ _ _ _ AtServer _ _ _ C H) as H'. rewrite said_sayings, nth_error_map, N in H'. cbn in H'. injection H' as <-. exists txt, q, blk. exact H.
  - intros j x I. destruct (lane_or_none t w j) as [(i & ->)|[E _]]; [|rewrite E in I; destruct I]. rewrite said_wc in I. destruct C as (_ & C). exact (lane_full _ _ _ _ (proj1 (whole_said _ _ _ _ _ _ _ (C w) i)) I).
Qed.

(** HEADERS and DATA are on request streams and on push streams only. *)
Lemma kind_uni l : forall k0, kind_after Untyped l = Typed k0 -> exists x ty, In (x, UType ty) l /\ k0 = classify (fun _ => false) ty.
Proof.
  assert (St : forall l k, kind_after (Typed k) l = Typed k) by (induction l0 as [|[x u] l0 IH]; intros k; [reflexivity|exact (IH k)]).
  induction l as [|[x u] l IH]; intros k0 E; [discriminate E|]. change (kind_after Untyped ((x, u) :: l)) with (kind_after (next_kind Untyped u) l) in E. destruct u as [ty|f|y|f]; cbn [next_kind] in E.
  - rewrite St in E. injection E as <-. exists x, ty. split; [now left|reflexivity].
  - destruct (IH _ E) as (x' & ty & I & Ek). exists x', ty. split; [now right|exact Ek].
  - destruct (IH _ E) as (x' & ty & I & Ek). exists x', ty. split; [now right|exact Ek].
  - destruct (IH _ E) as (x' & ty & I & Ek). exists x', ty. split; [now right|exact Ek].
Qed.
Theorem reply_lanes c i txt u fs : PConf c -> In (XSay AtServer i txt u fs) (xs c) -> message_frame u = true -> own_uni i = true -> pushes P i = true.
Proof.
  intros C I M U. destruct (pushes P i) eqn:N; [reflexivity|exfalso]. destruct (push_parts _ _ _ _ _ _ _ (proj2 C AtServer)) as ((m & n & _ & _ & _ & _ & S) & K & _).
  assert (I' : In (XSay AtServer i txt u fs) (xs (strip P c))). { apply cx_in_xs. apply filter_In. split; [now apply cx_in_xs|]. cbn [push_event]. rewrite N. cbn [orb]. destruct u as [|[]| |]; try discriminate M; reflexivity. }
  destruct (each_event _ AtServer (XSay AtServer i txt u fs) _ S eq_refl I') as (a & b & E & Q). cbn [step_ok_] in Q. unfold say_ok in Q. cbv zeta in Q. rewrite !andb_true_iff in Q. destruct Q as [[[_ Q] _] _].
  destruct u as [ty|f|y|f]; try discriminate M. cbn [unit_ok] in Q. unfold frame_ok in Q. destruct (said_kind AtServer i (xs a)) as [|k0] eqn:Kd; [discriminate Q|]. rewrite !andb_true_iff in Q. destruct Q as [[Q _] _].
  assert (Ku : kind0 i = Untyped). { unfold own_uni in U. apply Nat.eqb_eq in U. unfold kind0, direction_of. clear -U. destruct (i mod 4) as [|[|[|[|]]]]; try discriminate U; reflexivity. }
  unfold said_kind in Kd. rewrite Ku in Kd. apply kind_uni in Kd as (x & ty & J & ->). assert (T : ty = 1) by (destruct ty as [|[|[|[|ty]]]]; try reflexivity; destruct f; try discriminate M; discriminate Q). subst ty.
  apply said_in in J as (fs' & J). assert (Jc : In (XSay AtServer i x (UType 1) fs') (xs c)).
  { assert (J' : In (CX (XSay AtServer i x (UType 1) fs')) (own AtServer (strip P c))) by (rewrite E; apply in_or_app; left; now apply cx_in_xs). apply filter_In in J' as [J' _]. apply filter_In in J' as [J' _]. now apply cx_in_xs. }
  destruct (each_event _ AtServer (XSay AtServer i x (UType 1) fs') _ K eq_refl Jc) as (a' & b' & _ & Q'). cbn [push_ok] in Q'. unfold say_push in Q'. cbv zeta in Q'. rewrite N in Q'. unfold type_ok in Q'. rewrite U in Q'. discriminate Q'.
Qed.
(** A CANCEL_PUSH is for a push that its sender knows of. *)
Theorem cancel_rules c1 w i txt q fs c2 : PConf (c1 ++ CX (XSay w i txt (UFrame (FCancel q)) fs) :: c2) -> match w with AtServer => Promised q c1 | AtClient => Told q c1 end.
Proof.
  intros C. pose proof (push_at _ _ _ _ _ _ _ (push_rule _ _ _ _ _ w _ C) (same_side_refl w : by_c w (CX (XSay w i txt (UFrame (FCancel q)) fs)) = true)) as K. cbn [push_ok] in K. unfold say_push in K. cbv zeta in K. destruct (pushes P i).
  - destruct w; [discriminate K|]. rewrite !andb_true_iff in K. destruct K as [[_ K] _]. discriminate K.
  - apply andb_true_iff in K as [_ K]. destruct w; [|exact (promise_is _ _ K)]. apply existsb_exists in K as (f & I & B). destruct f; try discriminate B. apply Nat.eqb_eq in B as ->. apply frames_heard_in in I as (j & t & I). apply own_cx in I. now exists j, t, block.
Qed.

(** ** Messages *)
Section Msgs.
Variables (qr : rule) (p : policy) (f : HFH3Control.side -> HFH2Push.facts).
Definition Fit_request (k : HFH2Push.facts) (fs : list field) : Prop := accepted p HFH3Frames.Request [HFH3Frames.Headers fs] /\
  (exists m, method_in fs = Some m /\ HFH2Push.safe k m /\ HFH2Push.cacheable_method k m) /\ HFH2Push.cacheable_request k fs /\ exists a, field_values HFH3Fields.authority_name fs = [a] /\ HFH2Push.authoritative k a.
Definition Promises3 (k : HFH2Push.facts) (c : list cev) : Prop := forall i txt q blk fs, In (CX (XSay AtServer i txt (UFrame (FPromise q blk)) (Some fs))) c -> Fit_request k fs.
(** What is on a push stream after its Push ID. *)
Definition push_events (i : nat) (c : list cev) : list event := skipn 2 (events AtServer i c).
Definition Method_for (q : nat) (c : list cev) (m : bytes) : Prop := exists i txt blk fs, In (CX (XSay AtServer i txt (UFrame (FPromise q blk)) (Some fs))) c /\ method_in fs = Some m.
Definition Pushed_fits (c : list cev) : Prop := forall i q, Push_lane c i q ->
  (exists m, m <> s_CONNECT /\ Fits_ p (HFH3Frames.Push m) (push_events i c) (In (XFin AtServer i) (xs c))) /\ forall m, Method_for q c m -> Fits_ p (HFH3Frames.Push m) (push_events i c) (In (XFin AtServer i) (xs c)).
Definition Heeds3 (k : HFH2Push.facts) (t : list qev) : Prop := forall i u q fs, Takes t i u (TPush q) -> Decoded_promise (conn t) q fs -> Fit_request k fs.
Definition Msgs (c : list cev) : Prop := (Asks p (strip P c) /\ Shaped p (strip P c) /\ Answers qr p (strip P c)) /\ Promises3 (f AtServer) c /\ Pushed_fits c.
Definition PushMsg (t : list qev) : Prop := (exists s, QRun t s) /\ PConf (conn t) /\ Labelled t /\ Msgs (conn t) /\ Heeds3 (f AtClient) t.
Definition FullPushConf (t : list qev) : Prop := PushMsg t /\ Read_out (conn t).

Lemma strip_events w i b : said w i (xs b) = [] -> events w i (strip P b) = [].
Proof.
  intros N. destruct (pushes P i) eqn:Q.
  - unfold events. replace (sayings w i (xs (strip P b))) with (@nil (bytes * unit3 * option (list field))); [reflexivity|]. symmetry. clear N. unfold strip. induction b as [|e b IH]; [reflexivity|]. cbn [filter]. destruct (negb (push_event P e)) eqn:E; [|exact IH]. rewrite xs_cons_, sayings_app, IH, app_nil_r.
    destruct e as [[v0 j t u fs|v0 j m|v0 j t u|v0 op j|v0 j|v0 j|v0 j|v0 y|v0]|v0 j|v0 j]; try reflexivity. cbn [push_event] in E. cbn. destruct (lane_cases v0 w j i) as [[_ [_ ->]]|[-> _]]; [|reflexivity]. rewrite Q in E. discriminate E.
  - assert (Z : said w i (xs (strip P b)) = []) by (now rewrite strip_said, N). unfold events. rewrite said_sayings in Z. apply map_eq_nil in Z. now rewrite Z.
Qed.
Lemma strip_fin w i c : In (XFin w i) (xs (strip P c)) -> In (XFin w i) (xs c).
Proof. intros I. apply cx_in_xs in I. apply filter_In in I as [I _]. now apply cx_in_xs. Qed.
Lemma fin_quiet w i a b s : CRun (a ++ b) s -> In (XFin w i) (xs a) -> said w i (xs b) = [].
Proof. intros R I. destruct (fin_events _ _ _ _ _ R I) as [_ E]. unfold events in E. apply map_eq_nil in E. now rewrite said_sayings, E. Qed.
Lemma strip_fits a b s w i : CRun (a ++ b) s -> In (XFin w i) (xs (strip P a)) -> In (XFin w i) (xs (strip P a ++ strip P b)) /\ events w i (strip P b) = [].
Proof. intros R I. split; [rewrite xs_app; apply in_or_app; now left|]. apply strip_events. exact (fin_quiet _ _ _ _ _ R (strip_fin _ _ _ I)). Qed.
(** The server's part of it. *)
Definition SMsgs (c : list cev) : Prop := (Shaped p (strip P c) /\ Answers qr p (strip P c)) /\ Promises3 (f AtServer) c /\ Pushed_fits c.
Theorem smsgs_front a b s : CRun (a ++ b) s -> SMsgs (a ++ b) -> SMsgs a.
Proof.
  intros R ((S & N) & Pr & Pu). rewrite strip_app in S, N. split; [split|split].
  - intros i Rq. destruct (S i Rq) as (m & Nc & Fi). exists m. split; [exact Nc|]. rewrite events_app in Fi. exact (fits_front _ _ _ _ _ _ (strip_fits _ _ _ AtServer i R) Fi).
  - exact (answers_front _ _ _ _ N).
  - intros i txt q blk fs I. apply (Pr i txt q blk fs). apply in_or_app. now left.
  - intros i q L. pose proof L as [_ (x & y & l & El)]. assert (E : push_events i (a ++ b) = push_events i a ++ events AtServer i b).
    { unfold push_events. rewrite events_app, skipn_app. replace (2 - len (events AtServer i a)) with 0; [reflexivity|]. unfold events. rewrite length_map. rewrite said_sayings in El. apply (f_equal (@List.length _)) in El. rewrite length_map in El. cbn in El. lia. }
    assert (Fi : In (XFin AtServer i) (xs a) -> In (XFin AtServer i) (xs (a ++ b)) /\ events AtServer i b = []) by exact (fin_events _ _ _ _ _ R).
    destruct (Pu i q (push_lane_stays _ b _ _ L)) as [(m & Nc & X) Y]. rewrite E in X, Y. split; [exists m; split; [exact Nc|]; exact (fits_front _ _ _ _ _ _ Fi X)|].
    intros m0 (j & txt & blk & fs & I & M). apply (fits_front _ _ _ _ _ _ Fi), Y. exists j, txt, blk, fs. split; [apply in_or_app; now left|exact M].
Qed.
Theorem msgs_front a b s : CRun (a ++ b) s -> Msgs (a ++ b) -> Msgs a.
Proof.
  intros R ((A & S & N) & Q). destruct (smsgs_front _ _ _ R (conj (conj S N) Q)) as ((S' & N') & Q'). split; [|exact Q']. split; [|now split]. rewrite strip_app in A.
  intros i Rq. specialize (A i Rq). rewrite events_app in A. exact (fits_front _ _ _ _ _ _ (strip_fits _ _ _ AtClient i R) A).
Qed.
Theorem pushmsg_front a b : PushMsg (a ++ b) -> PushMsg a.
Proof.
  intros ((s & R) & C & L & M & H). pose proof (qrun_c _ _ R) as Rc. rewrite conn_app in C, M, Rc. destruct (qrun_front _ _ _ R) as (s0 & R0). split; [now exists s0|]. split; [exact (push_front _ _ _ _ _ _ _ C)|]. split; [exact (labelled_front _ _ L)|]. split; [exact (msgs_front _ _ _ Rc M)|].
  intros i u q fs T (x & y & s1 & fb & j & txt & blk & E & N). apply (H i u q fs); [now apply takes_more|]. exists x, (y ++ xs (conn b)), s1, fb, j, txt, blk. rewrite conn_app, xs_app, heard_app. split; [now rewrite E, <- app_assoc|]. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
Qed.
Theorem full_push_front a b : FullPushConf (a ++ b) -> FullPushConf a.
Proof. intros (M & O). split; [exact (pushmsg_front _ _ M)|]. rewrite conn_app in O. intros w i x y E. apply (O w i x (y ++ conn b)). now rewrite E, <- app_assoc. Qed.

(** ** The verdict *)
(** It needs the layer of the connection only: what a response says is no
    part of it. *)
Definition Linked (t : list qev) : Prop := (exists s, QRun t s) /\ PConf (conn t) /\ Labelled t /\ Read_out (conn t).
Theorem full_linked t : FullPushConf t -> Linked t.
Proof. intros ((R & C & L & _) & O). exact (conj R (conj C (conj L O))). Qed.
Theorem push_good t : Linked t -> Good3 (wc t).
Proof.
  intros ((s & R) & C & L & O). destruct (lw_run _ _ R) as (s' & _ & _ & Rc & _). exact (out_good _ _ Rc (wc_sound _ _ R C L) (proj2 (read_out_wc t) O)).
Qed.
Theorem push_verdict_by rd t : Linked t -> (Desync_on (side23 rd t) <-> AstrayQ rd t).
Proof.
  intros F. pose proof (push_good _ F) as G. destruct F as ((s & R) & C & L & O). destruct (lw_run _ _ R) as (s' & _ & _ & Rc & _). pose proof (wc_sound _ _ R C L) as Sd.
  destruct (proj1 (unmet_exact _ _ Rc Sd) (out_unmet _ _ Rc Sd (proj2 (read_out_wc t) O))) as (Nm & Ns & _). exact (sound23 rd _ _ R G Sd Nm Ns).
Qed.
Corollary push_verdict t : Linked t -> (Viol23 t <-> AstrayQ RUse t).
Proof. exact (push_verdict_by RUse t). Qed.
Theorem push_closed t : Linked t -> ~ Open23 t.
Proof.
  intros ((s & R) & C & L & O). destruct (lw_run _ _ R) as (s' & W & _). apply (out_closed _ _ W); rewrite lw_conn; [exact (wc_sound _ _ R C L)|now apply read_out_wc].
Qed.
Corollary push_settled_ t : Linked t -> ~ Pending23 t.
Proof. intros F (_ & O). exact (push_closed _ F O). Qed.

(** ** What each end has to do *)
Definition Filed (t : list qev) : Prop := forall i u k src t0, Octet t i u k -> Made t k src t0 -> (on_request i = true -> src = Some (TReq i)) /\ forall q, Push_lane (conn t) i q -> src = Some (TPush q).
Definition Timely_open_ (t : list qev) : Prop := forall a i b, t = a ++ QMake (Some (TReq i)) :: b -> Opened i (conn a).
Definition By_lane (t : list qev) : Prop := forall i u n, Takes t i u n -> (on_request i = true -> n = TReq i) /\ forall q, Push_seen (conn t) i q -> n = TPush q.
Definition Waits (t : list qev) : Prop := forall a i u q b, t = a ++ QTake i u (TPush q) :: b -> Told q (conn a).
Definition Made_after (t : list qev) : Prop := forall a q b, t = a ++ QMake (Some (TPush q)) :: b -> Promised q (conn a).

Lemma push_frame_late : forall l n j x u, Push_units n l -> nth_error l j = Some (x, u) -> n + j < 2 -> exists ty, u = UType ty.
Proof.
  induction l as [|[y w] l IH]; intros n j x u U N L; [destruct j; discriminate N|]. inversion U as [|n0 x0 u0 l0 A U']; subst. destruct j as [|j]; [|exact (IH (S n) j x u U' N ltac:(lia))]. injection N as -> ->. destruct (Nat.ltb_spec n 2); [|lia]. cbn in A. destruct (take_integer x) as [[ty z]|]; [|discriminate A]. injection A as <- _. eauto.
Qed.
Section Kept.
Variables (t : list qev) (s : ist).
Hypothesis R : QRun t s.
Hypothesis C : PConf (conn t).
Lemma octet_where i u k : Octet t i u k -> on_request i = true \/ exists q, Push_lane (conn t) i q.
Proof.
  intros (a & txt & x & fs & b & E & _). destruct (put_known _ _ _ _ _ _ R E) as [_ Q]. change (reply_lane i && message_frame x = true) in Q. apply andb_true_iff in Q as [Q M]. unfold reply_lane in Q. apply orb_true_iff in Q as [Q|U]; [now left|right].
  assert (I : In (XSay AtServer i txt x fs) (xs (conn t))) by (rewrite E, conn_app, xs_app; apply in_or_app; right; now left). pose proof (reply_lanes _ _ _ _ _ C I M U) as N. destruct x as [|g| |]; try discriminate M.
  pose proof C as C'. rewrite E, conn_app in C'. cbn [conn flat_map app] in C'. destruct (frame_after_id _ _ _ _ _ _ _ _ _ _ _ C' N) as (q & L). exists q. rewrite E, conn_app. now apply push_lane_stays.
Qed.
(** A client that uses something of a push stream has read its Push ID. *)
Lemma seen_used i u n q : Takes t i u n -> Push_lane (conn t) i q -> Push_seen (conn t) i q.
Proof.
  intros T L. destruct (takes_at _ _ _ _ _ R T) as (a & b & E & _ & I & _). assert (I' : In_message (heard AtClient i (xs (conn t))) u) by (refine (heard_more _ _ _ _ _ _ I); rewrite E; apply conn_app).
  destruct I' as (x & txt & w & y & Eh & M & _). destruct (head_rules _ _ _ _ _ _ _ _ C L) as [N _]. destruct (proj2 (proj2 (proj2 (push_parts _ _ _ _ _ _ _ (proj2 C AtClient)))) i) as [_ U]. unfold Lane_units in U. rewrite N in U.
  assert (Nt : nth_error (heard AtClient i (xs (conn t))) (len x) = Some (txt, w)) by (rewrite Eh, nth_error_app2, Nat.sub_diag by lia; reflexivity). destruct L as [Ow (h1 & h2 & l & El)]. split; [exact Ow|].
  pose proof (units_alike _ _ _ _ _ _ C AtServer i) as P0. cbn [opposite] in P0. destruct (le_lt_dec 2 (len x)) as [Le|Lt].
  - assert (Ll : 2 < len (heard AtClient i (xs (conn t)))) by (apply nth_error_Some; intros Z; assert (len x < len (heard AtClient i (xs (conn t)))) by (apply nth_error_Some; congruence); apply nth_error_None in Z; lia). rewrite P0, El. destruct (len (heard AtClient i (xs (conn t)))) as [|[|m]]; try lia. cbn [firstn]. now exists h1, h2, (firstn m l).
  - destruct (push_frame_late _ _ _ _ _ U Nt Lt) as (ty & ->). discriminate M.
Qed.
Hypothesis Fi : Filed t.
Hypothesis Ti : Timely_open_ t.
Hypothesis By : By_lane t.
(** What is used is what was made for it. *)
Lemma kept_for i u n k : Takes t i u n -> Octet t i u k -> exists t0, Made t k (Some n) t0 /\ match n with TReq j => Opened j (conn t0) | TPush q => Push_lane (conn t) i q end.
Proof.
  intros T O. destruct (octet_made _ _ _ _ _ R O) as (src & t0 & M). destruct (Fi _ _ _ _ _ O M) as [F1 F2]. destruct (By _ _ _ T) as [B1 B2]. exists t0. destruct (octet_where _ _ _ O) as [Q|(q & L)].
  - rewrite (F1 Q) in M. rewrite (B1 Q). split; [exact M|]. destruct M as (b & E & _). exact (Ti _ _ _ E).
  - rewrite (F2 _ L) in M. rewrite (B2 _ (seen_used _ _ _ _ T L)). auto.
Qed.
Theorem kept_told : Waits t -> ~ AstrayQ RTold t.
Proof.
  intros Wa (i & u & n & k & T & O & N). destruct (kept_for _ _ _ _ T O) as (t0 & M & H). apply N. exists t0. split; [exact M|]. destruct n as [j|q]; [exact H|].
  assert (K : forall a b, t = a ++ QTake i u (TPush q) :: b -> FSH3Push.Known RTold q (conn a)).
  { intros a b E. pose proof (Wa _ _ _ _ _ E) as To. split; [|exact To]. destruct To as (j & To). exists j. rewrite E, conn_app in C. exact (told_promised _ _ _ _ _ _ _ _ (push_front _ _ _ _ _ _ _ C) To). }
  destruct (takes_at _ _ _ _ _ R T) as (a & b & E & _). split; [rewrite E, conn_app; apply known_stays; exact (K _ _ E)|]. intros (a' & e & b' & E' & (n & ->) & Z). apply Z. assert (T' : Takes t i u n) by (unfold FSH3Push.Takes; rewrite E'; apply in_elt).
  rewrite (proj2 (By _ _ _ T') _ (seen_used _ _ _ _ T' H)) in E'. exact (K _ _ E').
Qed.
Corollary kept_use : Waits t -> ~ AstrayQ RUse t.
Proof. intros Wa A. exact (kept_told Wa (proj2 (proj2 (astray_chain _ _ R)) A)). Qed.
Theorem kept_send : o = PromiseFirst -> ~ AstrayQ RSend t.
Proof.
  intros Of (i & u & n & k & T & O & N). destruct (kept_for _ _ _ _ T O) as (t0 & M & H). apply N. exists t0. split; [exact M|]. destruct n as [j|q]; [exact H|]. pose proof C as C0. rewrite Of in C0. split; [exact (first_promised _ _ _ _ _ _ _ C0 H)|].
  intros (a & e & b & E & (k' & txt & x & fs & -> & _) & Z). apply Z. destruct (put_known _ _ _ _ _ _ R E) as [_ Q]. change (reply_lane i && message_frame x = true) in Q. apply andb_true_iff in Q as [_ Mf]. destruct x as [|g| |]; try discriminate Mf.
  rewrite E, conn_app in C0. cbn [conn flat_map app] in C0. destruct (head_rules _ _ _ _ _ _ _ _ C H) as [Np _]. destruct (frame_after_id _ _ _ _ _ _ _ _ _ _ _ C0 Np) as (q' & L). apply push_front in C0.
  assert (q' = q) as -> by (refine (one_push_id (conn t) i _ _ _ H); rewrite E, conn_app; now apply push_lane_stays). exact (first_promised _ _ _ _ _ _ _ C0 L).
Qed.
Theorem kept_make : Made_after t -> ~ AstrayQ RMake t.
Proof.
  intros Ma (i & u & n & k & T & O & N). destruct (kept_for _ _ _ _ T O) as (t0 & M & H). apply N. exists t0. split; [exact M|]. destruct n as [j|q]; [exact H|]. pose proof M as (b & E & _). pose proof (Ma _ _ _ E) as Pr. split; [|now intros Z]. cbn. rewrite E, conn_app. now apply promised_stays.
Qed.
End Kept.
Theorem linked_safe t : Linked t -> Filed t -> Timely_open_ t -> By_lane t -> Waits t \/ o = PromiseFirst -> Safe23 t.
Proof.
  intros F Fi Ti By W. split; [|exact (push_closed _ F)]. rewrite (push_verdict _ F). destruct F as ((s & R) & C & _). destruct W as [W|W]; [exact (kept_use _ _ R C Fi Ti By W)|]. intros A. exact (kept_send _ _ R C Fi Ti By W (proj1 (astray_chain _ _ R) A)).
Qed.
Corollary push_safe t : FullPushConf t -> Filed t -> Timely_open_ t -> By_lane t -> Waits t \/ o = PromiseFirst -> Safe23 t.
Proof. intros F. exact (linked_safe t (full_linked _ F)). Qed.
End Msgs.
End Dom.
