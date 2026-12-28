(** * HF-X-IV, HFX40: an HTTP/2 client before two HTTP/1.1 connections
      (file HFXH2PairEx)

    The client asks for /a on stream 1 and for /b on stream 3.  The
    intermediary sends each request on an HTTP/1.1 connection of its own
    and reads a 200 on each, and then gives one of the two as the response
    on stream 1: which one is all that is left open, as in [HFXPairEx].

    - [either_run]: both choices are executions;
    - [either_there]: in both the client reads, whole, a response on
      stream 1, for its request there;
    - [stream_right], [stream_wrong]: in the first it was made for the
      request on stream 1, in the second for the one on stream 3.  The
      connections are the same, frame for frame and octet for octet
      ([same_frames]).  So the identifier that HTTP/2 puts on every frame
      says for which request the response is given, and not for which one
      it was made. *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx
  HFXRun HFXInst HFXProxy HFXHops HFXWhole HFXPairEx HFH2Control HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Front HFXH2Ex.
From FvHttp Require HFH2Frames HFH2Message.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".

Local Abbreviation F := (h2_front lim top).

(** ** The connection downstream, by its acts *)
Lemma said_events_more i t t' : exists r, said_events i (t ++ t') = said_events i t ++ r.
Proof.
  unfold said_events, said_units. rewrite said_app. destruct (uscan_more (said_ Server t) (said_ Server t')) as (us & ->). rewrite stream_app. unfold events_of. rewrite flat_map_app. eexists. reflexivity.
Qed.
Lemma follows_less l es r : Follows l (es ++ r) -> Follows l es.
Proof. intros (rest & rs & E & R). exists (r ++ rest), rs. split; [rewrite app_assoc; exact E|exact R]. Qed.
Lemma acts_down G cu su : forall acts t tt w l u es w', PRun (F := F) G cu su hst0 t (mkPst (F := F) (Hst tt w l) u) -> drive w acts = Some (es, w') -> (forall i, Follows (for_ i l) (said_events i (tt ++ es))) ->
  PRun (F := F) G cu su hst0 (t ++ map (fun e => @PDown F (HConn e)) es) (mkPst (F := F) (Hst (tt ++ es) w' l) u).
Proof.
  induction acts as [|a acts IH]; intros t tt w l u es w' R D Fo; cbn [drive] in D; [injection D as <- <-; cbn [map]; rewrite !app_nil_r; exact R|].
  destruct (drive1 w a) as [[e w1]|] eqn:E; [|discriminate D]. destruct (drive w1 acts) as [[es1 w2]|] eqn:D1; [|discriminate D]. injection D as <- <-.
  cbn [map]. change (t ++ @PDown F (HConn e) :: map (fun e => @PDown F (HConn e)) es1) with (t ++ [@PDown F (HConn e)] ++ map (fun e => @PDown F (HConn e)) es1).
  change (tt ++ e :: es1) with (tt ++ [e] ++ es1) in *. rewrite !app_assoc in *. refine (IH _ _ _ _ _ _ _ _ D1 Fo). refine (PR_step F G cu su hst0 _ _ _ _ R _). apply (PS_down F); [|reflexivity].
  constructor; [exact (drive1_step _ _ _ _ E)|]. intros i. destruct (said_events_more i (tt ++ [e]) es1) as (r & Er). specialize (Fo i). rewrite Er in Fo. exact (follows_less _ _ _ Fo).
Qed.

(** ** The intermediary *)
Definition fields2 (q : request) : list field := [(B ":method", req_method q); (B ":scheme", B "http"); (B ":path", req_target q); (B ":authority", B "a")].
(** The request on a stream is sent on as it is, and a response in hand is
    given with its status and content. *)
Definition turner : program F := mkProgram F (fun v q => v = HWhole (fields2 q) [] []) (fun _ => False)
  (fun h x => exists n r c, h_view h = HFXProxy.Read n r /\ snd x = ([(B ":status", c)], rsp_body r, []) /\ decimal_value c = rsp_status r) (fun _ _ => False) (fun _ => False).
Definition path x := o 68 :: o (length x) :: x.
Definition two_asks := pass_ Client magic_len (head_ 1 5 (map o [130; 134] ++ path (B "/a") ++ auth (B "a"))) ++ pass_ Client 0 (head_ 3 5 (map o [130; 134] ++ path (B "/b") ++ [o 191])).
Definition one_answer := pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (data_ 1 1 (B "abc")).
Definition ans : answer2 := ([(B ":status", B "200")], B "abc", []).
Definition replies : list wev := match drive (ends_in two_asks) one_answer with Some (es, _) => es | None => [] end.
Definition at_last : wst := match drive (ends_in two_asks) one_answer with Some (_, s) => s | None => wst0 end.
Definition downs (l : list wev) : list (pev F) := map (fun e => @PDown F (HConn e)) l.
Definition asks2 (c : nat) (q : request) (src : nat) : list (pev F) :=
  [@PSend F c (XcStart 0 q (ser q) 0) (Some src); @PUp F c (XcWrite (ser q)); @PUp F c (XsArrive (ser q)); @PUp F c (XsTake 0 (Took q) 0 (length (ser q)) Reading false);
   @PUp F c (XsAnswer 0 [x0] false); @PUp F c (XsWrite ok3); @PUp F c (XcArrive ok3); @PUp F c (XcRead 0 ok3_r 0 (length ok3) true MSend)].
Definition mid : list (pev F) := [@PHold F 1 (HWhole (fields2 qa) [] []); @PHold F 3 (HWhole (fields2 qb) [] []); @POpen F; @POpen F] ++ asks2 0 qa 0 ++ asks2 1 qb 1 ++ [@PPick F ha; @PPick F hb].
(** The response in hand [n] goes to stream 1. *)
Definition story (n : nat) : list (pev F) := (downs (told two_asks) ++ mid ++ [@PGive F (HGive 1 0 ans) [OfHand n]]) ++ downs replies.

Ltac hold2 i v := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let R' := fresh "R" in
  assert (R' : PRun (F := F) G c d hst0 (t ++ [@PHold F i v]) (mkPst (F := F) b u)) by
    (refine (PR_step F G c d hst0 _ _ _ _ R (PS_hold F G c d t b u i v _)); eexists _, _; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; apply whole_last; vm_compute; reflexivity); clear R end.
Ltac open2 := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let R' := fresh "R" in
  let j := eval cbv in jfresh in let u' := eval cbn [app] in (u ++ [j]) in
  assert (R' : PRun G c d hst0 (t ++ [@POpen F]) (mkPst (F := F) b u')) by exact (PR_step F G c d hst0 _ _ _ _ R (PS_open F G c d t b u)); clear R end.
Ltac up2 n e := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let l := eval cbn [firstn] in (firstn n u) in
  match eval cbn [skipn] in (skipn n u) with ?b0 :: ?m => let X := fresh "X" in ev X cx origin2 b0 e; match type of X with XStep _ _ _ _ ?b' =>
    let R' := fresh "R" in pose proof (PR_step F G c d hst0 _ _ _ _ R (PS_up F G c d t b l b0 e b' m X eq_refl)) as R'; clear R X; cbn [app length] in R' end end end.
Ltac send2 n e x src := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let l := eval cbn [firstn] in (firstn n u) in
  match eval cbn [skipn] in (skipn n u) with ?b0 :: ?m => let X := fresh "X" in ev X cx origin2 b0 e; match type of X with XStep _ _ _ _ ?b' =>
    let Y := fresh "Y" in assert (Y : MadeOf G t src (qi_req x)) by (eexists _, _; split; [vm_compute; reflexivity|reflexivity]);
    let R' := fresh "R" in pose proof (PR_step F G c d hst0 _ _ _ _ R (PS_send F G c d t b l b0 e b' m x src X eq_refl Y)) as R'; clear R X Y; cbn [app length] in R' end end end.
Ltac asked2 n q src := send2 n (XcStart 0 q (ser q) 0) (mkQinst 0 q (ser q) 0) (Some src); up2 n (XcWrite (ser q)); up2 n (XsArrive (ser q)); up2 n (XsTake 0 (Took q) 0 (length (ser q)) Reading false);
   up2 n (XsAnswer 0 [x0] false); up2 n (XsWrite ok3); up2 n (XcArrive ok3); up2 n (XcRead 0 ok3_r 0 (length ok3) true MSend).
Ltac pick2 h := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let R' := fresh "R" in
  assert (R' : PRun G c d hst0 (t ++ [@PPick F h]) (mkPst (F := F) b u)) by (refine (PR_step F G c d hst0 _ _ _ _ R (PS_pick F G c d t b u h _));
    eexists _, _; split; [reflexivity|]; split; [reflexivity|]; exists (length ok3), true; vm_compute; reflexivity); clear R end.

Lemma nothing_said i t : said_ Server t = [] -> Follows [] (said_events i t).
Proof. intros E. unfold said_events, said_units. rewrite E. exists [], []. split; [reflexivity|constructor]. Qed.
Lemma ans_renders : Renders ans [HFH2Frames.Head false [(B ":status", B "200")]; HFH2Frames.Chunk true (B "abc")].
Proof.
  unfold Renders, ans. replace (interim_fields [(B ":status", B "200")]) with false by (vm_compute; reflexivity). eexists _, _. split; [reflexivity|]. do 2 (split; [reflexivity|]).
  intros [|x [|y [|z l1]]] v l2 E; try discriminate E; injection E; intros; subst; cbn; split; intros H; congruence || reflexivity || discriminate H || idtac.
  all: match goal with X : _ ++ _ :: _ = [] |- _ => destruct (app_cons_not_nil _ _ _ (eq_sym X)) end.
Qed.
Theorem either_run n : n < 2 -> exists s, PRun (F := F) turner cx origin2 hst0 (story n) s.
Proof.
  intros L. pose proof (PR_here F turner cx origin2 hst0) as R.
  assert (D : drive wst0 two_asks = Some (told two_asks, ends_in two_asks)).
  { assert (G : goes two_asks = true) by (vm_compute; reflexivity). unfold told, ends_in, goes in *. destruct (drive wst0 two_asks) as [[? ?]|]; [reflexivity|discriminate G]. }
  apply (acts_down _ _ _ _ _ _ _ _ _ _ _ R) in D; [|intros i; apply nothing_said; vm_compute; reflexivity]. clear R. cbn [app] in D. fold (downs (told two_asks)) in D.
  hold2 1 (HWhole (fields2 qa) [] []). hold2 3 (HWhole (fields2 qb) [] []). open2. open2.
  asked2 constr:(0) qa constr:(0). asked2 constr:(1) qb constr:(1). pick2 ha. pick2 hb.
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst (Hst ?a ?b ?l) ?u) |- _ => assert (R' : PRun (F := F) G c d hst0 (t ++ [@PGive F (HGive 1 0 ans) [OfHand n]]) (mkPst (F := F) (Hst a b (l ++ [((1, 0), ans)])) u)) end.
  { refine (PR_step F _ _ _ hst0 _ _ _ _ ltac:(eassumption) (PS_give F _ _ _ _ _ _ _ _ _ _ _ _)); [exact (HS_give lim top _ _ [] 1 ans)|discriminate|].
    constructor; [|constructor]. destruct n as [|[|n]]; [exists ha|exists hb|lia]; (split; [vm_compute; reflexivity|exists 0, ok3_r, (B "200"); split; [reflexivity|split; vm_compute; reflexivity]]). }
  assert (E : drive (ends_in two_asks) one_answer = Some (replies, at_last)).
  { assert (G : match drive (ends_in two_asks) one_answer with Some _ => true | None => false end = true) by (vm_compute; reflexivity). unfold replies, at_last. destruct (drive _ one_answer) as [[? ?]|]; [reflexivity|discriminate G]. }
  eexists. unfold story. refine (acts_down _ _ _ _ _ _ _ _ _ _ _ _ E _); [|].
  - match goal with R : PRun _ _ _ _ ?t _ |- PRun _ _ _ _ ?t' _ => replace t' with t; [exact R|] end. unfold mid, asks2. rewrite <- !app_assoc. reflexivity.
  - intros [|[|i]].
    + exists [], []. split; [vm_compute; reflexivity|constructor].
    + exists [], [[HFH2Frames.Head false [(B ":status", B "200")]; HFH2Frames.Chunk true (B "abc")]]. split; [vm_compute; reflexivity|]. constructor; [exact ans_renders|constructor].
    + exists [], []. split; [vm_compute; reflexivity|constructor].
Qed.
Theorem either_there n : DeliveredAs2 lim top (story n) 1 0 ans.
Proof.
  exists (kept_units Client 1 (told (two_asks ++ one_answer))). assert (E : down_conn lim top (story n) = told (two_asks ++ one_answer)) by (vm_compute; reflexivity). rewrite E.
  split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|]. replace (events_of _) with [HFH2Frames.Head false [(B ":status", B "200")]; HFH2Frames.Chunk true (B "abc")] by (vm_compute; reflexivity). exact ans_renders.
Qed.
Lemma each_picked n : PickedFor F (story n) 0 1 /\ PickedFor F (story n) 1 3.
Proof.
  split; [exists ha|exists hb]; (split; [vm_compute; reflexivity|]).
  - exists (mkSending 0 (mkQinst 0 qa ga 0) (Some 0)), 0, (HWhole (fields2 qa) [] []). split; [vm_compute; auto|]. repeat split; vm_compute; reflexivity.
  - exists (mkSending 1 (mkQinst 0 qb gb 0) (Some 1)), 1, (HWhole (fields2 qb) [] []). split; [vm_compute; auto|]. repeat split; vm_compute; reflexivity.
Qed.
Lemma story_gives n : gives (story n) = [(((1, 0), ans), OfHand n)].
Proof. vm_compute. reflexivity. Qed.
Theorem stream_right : Right2 lim top (story 0).
Proof. intros i k a h I. rewrite story_gives in I. destruct I as [I|[]]. injection I as <- <- <- <-. exact (proj1 (each_picked 0)). Qed.
Theorem stream_wrong : ~ Right2 lim top (story 1) /\ PickedFor F (story 1) 1 3.
Proof.
  split; [|exact (proj2 (each_picked 1))]. intros W. destruct (either_run 1 ltac:(lia)) as (s & R).
  assert (P : PickedFor F (story 1) 1 1) by (apply (W 1 0 ans 1); rewrite story_gives; left; reflexivity).
  discriminate (picked_once _ _ _ _ _ _ _ _ _ _ R P (proj2 (each_picked 1))).
Qed.
Theorem same_frames : conns (story 0) = conns (story 1).
Proof. unfold story, conns. rewrite !flat_map_app. reflexivity. Qed.
