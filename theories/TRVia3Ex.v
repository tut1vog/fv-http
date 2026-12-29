(** * SD-2.0-VIII: executions behind an HTTP/3 client, right and wrong

    Two requests, on streams 0 and 4, go to two HTTP/1.1 connections.  The
    responses are begun in the other order and their frames interleaved.
    The field sections are QPACK blocks that use the static table alone
    ([blocks_mean]).

    - [both3_run]: these are executions, whichever response in hand is
      given for which stream; [both3_sound]: both ends read what the other
      wrote.
    - [both3_right], [both3_wrong]: with each its own, in step; with the
      two exchanged the facts are at odds, on the same connection
      ([same3]).
    - [blind3]: so who sees the connections alone cannot settle it.
    - [short3_run], [short3_in_step]: the intermediary ends the stream
      after the header section, and the content that it decided on is never
      sent.  The end of a stream is no frame, and the front does not tie
      the two.  The client takes the response for whole, and it is of the
      right request: nothing is out of step.  That this is not the response
      that was decided on is a matter of its content, of which the core
      does not speak (SD2-F33).
    - [no_length], [length_cut]: that response says nothing of its length.
      Cut in the same way, one with a Content-Length does not conform, and
      the facts still agree.
    - [waits3]: until the client has decoded the section, it has read a
      frame and claims no message.
    - [reset3_fine], [late_reset3]: one half is reset and the other stream
      goes on; a half that is reset after its end is still whole.
    - [hurry3_out]: a client that holds the response to be whole after its
      header section, without having learnt that the stream is over.  This
      is an execution, and once the server sends more of the response or
      resets the stream the facts are at odds.  If the server ends it there,
      the client was right by luck, and they agree ([TRJustEx.then_right]).
    - [glued3_cuts]: a client that cuts the frames otherwise.  That is
      on record ([TRConn3.Cuts3]); of the messages it says nothing. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx
  HFXRun HFXInst HFXProxy HFXHops HFXWhole HFXPairEx HFH3ControlWire HFH3Control HFH3Transport HFH3Message HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFHpackWire QARead QAPair TRSafe TRBook TRSurplusEx TRCommon TRHop TRNumber TROrigin TRActualEx TRCheck TRObserve TRGate HFXH3Free HFXH3Units HFXH3Life TRConn3 TRVia3.
From FvHttp Require HFXH2Front HFXH2PairEx TRVia2Ex.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Local Abbreviation length := List.length.
Set Default Goal Selector "!".
Local Abbreviation F := h3_front.
Local Abbreviation fields2 := HFXH2PairEx.fields2.
Local Abbreviation ans := HFXH2PairEx.ans.

(** ** One connection, computed *)
Definition cok (s : ist) (e : cev) : bool := match e with CX x => xok s x | CDone who _ => x_live s who
  | CEnd who i => x_live s who && negb (x_stop s (opposite who) i) && x_fin s (opposite who) i && (x_took s (opposite who) i =? len (x_txt s (opposite who) i)) end.
Definition cnext (s : ist) (e : cev) : ist := match e with CX x => xnext s x | _ => s end.
Fixpoint cgo (s : ist) (l : list cev) : option ist := match l with [] => Some s | e :: r => if cok s e then cgo (cnext s e) r else None end.
Lemma cok_step s e : cok s e = true -> CStep s e (cnext s e).
Proof.
  destruct e as [x|who i|who i]; cbn [cok cnext]; intros H; [constructor; now apply xok_step| |constructor; exact H]. rewrite !andb_true_iff, negb_true_iff, Nat.eqb_eq in H. constructor; tauto.
Qed.
Lemma cgo_run : forall l t s s', CRun t s -> cgo s l = Some s' -> CRun (t ++ l) s'.
Proof.
  induction l as [|e l IH]; intros t s s' R G; cbn [cgo] in G; [injection G as <-; rewrite app_nil_r; exact R|]. destruct (cok s e) eqn:K; [|discriminate G]. change (e :: l) with ([e] ++ l). rewrite app_assoc. exact (IH _ _ _ (CR_step _ _ _ _ R (cok_step _ _ K)) G).
Qed.
Lemma place_same d d' l : forall a n, (forall j, n <= j < n + len l -> d j = d' j) -> place a n d l = place a n d' l.
Proof.
  induction l as [|[txt u] l IH]; intros a n H; [reflexivity|]. cbn [place]. rewrite (IH (a + len txt) (S n)) by (intros j J; apply H; cbn [List.length]; lia). rewrite (H n) by (cbn [List.length]; lia). reflexivity.
Qed.
Lemma place_front d l r : forall a n, exists q, place a n d (l ++ r) = place a n d l ++ q.
Proof.
  induction l as [|[txt u] l IH]; intros a n; [eexists; reflexivity|]. cbn [app place]. destruct (IH (a + len txt) (S n)) as (q & ->). exists q. destruct u as [ty|[]|c|f]; reflexivity.
Qed.
Lemma out3_more i t t' : exists r, out3 i (t ++ t') = out3 i t ++ r.
Proof.
  unfold out3, wrote3. rewrite xs_app, said_app. destruct (place_front (written (wr false) i (xs t ++ xs t')) (said (wr false) i (xs t)) (said (wr false) i (xs t')) 0 0) as (q & ->). exists (map snd q). rewrite map_app. f_equal. f_equal. apply place_same.
  intros j J. unfold written. assert (E : sayings (wr false) i (xs t ++ xs t') = sayings (wr false) i (xs t) ++ sayings (wr false) i (xs t')) by apply flat_map_app. rewrite E, nth_error_app1; [reflexivity|]. rewrite said_sayings, length_map in J. lia.
Qed.
Lemma follows3_less l es r : Follows3 l (es ++ r) -> Follows3 l es.
Proof. intros (l1 & l2 & rest & rs & E & Er & H). exists l1, l2, (r ++ rest), rs. split; [exact E|]. split; [rewrite app_assoc; exact Er|exact H]. Qed.
Definition downs3 (l : list cev) : list (pev F) := map (fun e => @PDown F (QConn e)) l.
Lemma acts3 G cu su : forall es t tt w l u w', PRun (F := F) G cu su hst30 t (mkPst (F := F) (Hst3 tt w l) u) -> cgo w es = Some w' -> (forall i, is_req i -> Follows3 (HFXH2Front.for_ i l) (out3 i (tt ++ es))) ->
  PRun (F := F) G cu su hst30 (t ++ downs3 es) (mkPst (F := F) (Hst3 (tt ++ es) w' l) u).
Proof.
  induction es as [|e es IH]; intros t tt w l u w' R D Fo; cbn [cgo] in D; [injection D as <-; cbn [downs3 map]; rewrite !app_nil_r; exact R|]. destruct (cok w e) eqn:K; [|discriminate D].
  change (downs3 (e :: es)) with ([@PDown F (QConn e)] ++ downs3 es). change (tt ++ e :: es) with (tt ++ [e] ++ es) in *. rewrite !app_assoc in *. refine (IH _ _ _ _ _ _ _ D Fo). refine (PR_step F G cu su hst30 _ _ _ _ R _). apply (PS_down F); [|reflexivity].
  constructor; [exact (cok_step _ _ K)|]. intros i Rq. destruct (out3_more i (tt ++ [e]) es) as (r & Er). specialize (Fo i Rq). rewrite Er in Fo. exact (follows3_less _ _ _ Fo).
Qed.
(** Reading alike, checked. *)
Lemma sound3_right w t sids_ : (forall i, ~ In i sids_ -> said w i t = [] /\ heard (opposite w) i t = []) ->
  (forall i, In i sids_ -> heard (opposite w) i t = firstn (len (heard (opposite w) i t)) (said w i t) /\ forallb (fun x => negb (len (fst x) =? 0)) (said w i t) = true) ->
  (forall s fs f j, In (XDec (opposite w) (Deliver s fs f) j) t -> exists txt blk, nth_error (sayings w (stream s) t) j = Some (txt, UFrame (FHeaders blk), Some fs)) -> Sound3 w t.
Proof.
  intros A B D. split; [split|].
  - intros i. destruct (in_dec Nat.eq_dec i sids_) as [I|I]; [exact (proj1 (B i I))|]. destruct (A i I) as [-> ->]. reflexivity.
  - intros t1 t2 s fs f j E. apply (D s fs f j). rewrite E. apply in_or_app. right. now left.
  - intros i x I. destruct (in_dec Nat.eq_dec i sids_) as [J|J]; [|rewrite (proj1 (A i J)) in I; destruct I]. pose proof (proj1 (forallb_forall _ _) (proj2 (B i J)) x I) as Q. destruct x as [txt u]. cbn in Q |- *. intros ->. discriminate Q.
Qed.

Fixpoint promptb (seen : list cev) (l : list cev) : bool := match l with [] => true
  | e :: r => match e with CDone who i => existsb (fun e' => match e' with CEnd w j => same_side w who && (j =? i) | _ => false end) seen | _ => true end && promptb (e :: seen) r end.
Lemma promptb_right l : promptb [] l = true -> Prompted l.
Proof.
  intros H who i t1 t2 E. assert (Q : forall l seen, promptb seen l = true -> forall t1 t2, l = t1 ++ CDone who i :: t2 -> In (CEnd who i) (seen ++ t1)).
  { clear. induction l as [|e l IH]; intros seen H t1 t2 E; [destruct t1; discriminate E|]. cbn [promptb] in H. apply andb_true_iff in H as [H1 H2]. destruct t1 as [|e1 t1]; injection E as -> E.
    - apply existsb_exists in H1 as (e & I & K). destruct e as [x|w j|w j]; try discriminate K. apply andb_true_iff in K as [K1 K2]. apply same_side_iff in K1 as ->. apply Nat.eqb_eq in K2 as ->. rewrite app_nil_r. exact I.
    - specialize (IH _ H2 _ _ E). cbn in IH. apply in_or_app. destruct IH as [->|I]; [right; now left|]. apply in_app_or in I as [I|I]; [now left|right; now right]. }
  exact (Q l [] H t1 t2 E).
Qed.

(** ** Two requests and their responses *)
Definition blk_ (c : byte) : bytes := [x00; x00; xd1; xd6; x51; x02; x2f; c; x50; x01; x61].
Definition blk_ok : bytes := [x00; x00; xd9].
Definition blocks (b : bytes) : bytes := x01 :: Byte.x0b :: b.
Definition sec_ (i : nat) (b : bytes) : section := match parse_section unlimited (start 0) i b with Some s => s | None => SectionData i 0 0 [] end.
Theorem blocks_mean : decode_section (start 0) false (sec_ 0 (blk_ x61)) = Decoded (fields2 qa) /\ decode_section (start 0) false (sec_ 4 (blk_ x62)) = Decoded (fields2 qb) /\
  (forall i, i = 0 \/ i = 4 -> decode_section (start 0) false (sec_ i blk_ok) = Decoded (fst (fst ans))).
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. intros i [-> | ->]; vm_compute; reflexivity. Qed.
Definition say_q (i : nat) (c : byte) (q : request) : list cev := [CX (XSay AtClient i (blocks (blk_ c)) (UFrame (FHeaders (blk_ c))) (Some (fields2 q))); CX (XFin AtClient i)].
Definition get_q (i : nat) (c : byte) (q : request) : list cev := [CX (XArrive AtClient i 13); CX (XRead AtServer i (blocks (blk_ c)) (UFrame (FHeaders (blk_ c)))); CX (XDec AtServer (Deliver (sec_ i (blk_ c)) (fields2 q) None) 0); CEnd AtServer i; CDone AtServer i].
Definition asks3 : list cev := say_q 0 x61 qa ++ say_q 4 x62 qb ++ get_q 4 x62 qb ++ get_q 0 x61 qa.
Definition head_t : bytes := [x01; x03] ++ blk_ok.
Definition data_t : bytes := [x00; x03] ++ B "abc".
Definition say_h i := CX (XSay AtServer i head_t (UFrame (FHeaders blk_ok)) (Some (fst (fst ans)))).
Definition say_d i := CX (XSay AtServer i data_t (UFrame (FData (B "abc"))) None).
Definition get_h i := CX (XRead AtClient i head_t (UFrame (FHeaders blk_ok))).
Definition get_d i := CX (XRead AtClient i data_t (UFrame (FData (B "abc")))).
Definition dec_h i := CX (XDec AtClient (Deliver (sec_ i blk_ok) (fst (fst ans)) None) 0).
Definition fin_ i := CX (XFin AtServer i).
Definition come i n := CX (XArrive AtServer i n).
Definition replies3 : list cev := [say_h 4; say_h 0; come 4 5; get_h 4; say_d 0; fin_ 0; come 0 10; get_h 0; dec_h 0; get_d 0; CEnd AtClient 0; CDone AtClient 0; say_d 4; fin_ 4; come 4 5; get_d 4; dec_h 4; CEnd AtClient 4; CDone AtClient 4].
Definition state_ (l : list cev) : ist := match cgo ist0 l with Some s => s | None => ist0 end.
Lemma goes_ l : match cgo ist0 l with Some _ => true | None => false end = true -> CRun l (state_ l).
Proof. intros G. unfold state_. destruct (cgo ist0 l) as [s|] eqn:E; [|discriminate G]. exact (cgo_run l [] ist0 s CR_here E). Qed.
Lemma cgo_app l l' : forall s, cgo s (l ++ l') = match cgo s l with Some s' => cgo s' l' | None => None end.
Proof. induction l as [|e l IH]; intros s; [reflexivity|]. cbn [app cgo]. destruct (cok s e); auto. Qed.

(** ** The intermediary: [HFXH2PairEx.turner], for this front *)
Definition turner3 : program F := mkProgram F (fun v q => v = QWhole (fields2 q) [] []) (fun _ => False)
  (fun h x => exists n r c, h_view h = HFXProxy.Read n r /\ snd x = ([(B ":status", c)], rsp_body r, []) /\ decimal_value c = rsp_status r) (fun _ _ => False) (fun _ => False).
Definition asks_ (c : nat) (q : request) (src : nat) : list (pev F) :=
  [@PSend F c (XcStart 0 q (ser q) 0) (Some src); @PUp F c (XcWrite (ser q)); @PUp F c (XsArrive (ser q)); @PUp F c (XsTake 0 (Took q) 0 (length (ser q)) Reading false);
   @PUp F c (XsAnswer 0 [x0] false); @PUp F c (XsWrite ok3); @PUp F c (XcArrive ok3); @PUp F c (XcRead 0 ok3_r 0 (length ok3) true MSend)].
Definition mid3 : list (pev F) := [@PHold F 0 (QWhole (fields2 qa) [] []); @PHold F 4 (QWhole (fields2 qb) [] []); @POpen F; @POpen F] ++ asks_ 0 qa 0 ++ asks_ 1 qb 1 ++ [@PPick F ha; @PPick F hb].
(** The response in hand [n] goes to stream 0, the other to stream 4. *)
Definition both3 (n : nat) (l : list cev) : list (pev F) := (downs3 asks3 ++ mid3 ++ [@PGive F (QGive 4 0 ans) [OfHand (1 - n)]; @PGive F (QGive 0 0 ans) [OfHand n]]) ++ downs3 l.
Ltac yes3 := first [reflexivity | discriminate | left; reflexivity | exact fine_a | exact fine_b | exact ok3_text | exact t502_text | exact hello_text | intros z; exact (ok3_reads _ z) | intros z; exact (t502_reads _ z)
  | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Ltac yes ::= yes3.
Ltac hold3 i v := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let R' := fresh "R" in
  assert (R' : PRun (F := F) G c d hst30 (t ++ [@PHold F i v]) (mkPst (F := F) b u)) by
    (refine (PR_step F G c d hst30 _ _ _ _ R (PS_hold F G c d t b u i v _)); split; [reflexivity|]; exists (written AtClient i (xs asks3)); split;
      [let E0 := fresh in intros [|j] fs E0; [vm_compute in E0; injection E0 as <-|destruct j; discriminate E0]; eexists _, _; split; [vm_compute; repeat (try (left; reflexivity); right)|vm_compute; reflexivity]|];
      split; [vm_compute; repeat (try (left; reflexivity); right)|]; exists [], []; split; [vm_compute; reflexivity|]; split; [reflexivity|left; split; reflexivity]); clear R end.
Ltac open3 := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let R' := fresh "R" in
  let j := eval cbv in jfresh in let u' := eval cbn [app] in (u ++ [j]) in
  assert (R' : PRun G c d hst30 (t ++ [@POpen F]) (mkPst (F := F) b u')) by exact (PR_step F G c d hst30 _ _ _ _ R (PS_open F G c d t b u)); clear R end.
Ltac up3 n e := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let l := eval cbn [firstn] in (firstn n u) in
  match eval cbn [skipn] in (skipn n u) with ?b0 :: ?m => let X := fresh "X" in ev X cx origin2 b0 e; match type of X with HFXRun.XStep _ _ _ _ ?b' =>
    let R' := fresh "R" in pose proof (PR_step F G c d hst30 _ _ _ _ R (PS_up F G c d t b l b0 e b' m X eq_refl)) as R'; clear R X; cbn [app length] in R' end end end.
Ltac send3 n e x src := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let l := eval cbn [firstn] in (firstn n u) in
  match eval cbn [skipn] in (skipn n u) with ?b0 :: ?m => let X := fresh "X" in ev X cx origin2 b0 e; match type of X with HFXRun.XStep _ _ _ _ ?b' =>
    let Y := fresh "Y" in assert (Y : MadeOf G t src (qi_req x)) by (eexists _, _; split; [vm_compute; reflexivity|reflexivity]);
    let R' := fresh "R" in pose proof (PR_step F G c d hst30 _ _ _ _ R (PS_send F G c d t b l b0 e b' m x src X eq_refl Y)) as R'; clear R X Y; cbn [app length] in R' end end end.
Ltac asked3_ n q src := send3 n (XcStart 0 q (ser q) 0) (mkQinst 0 q (ser q) 0) (Some src); up3 n (XcWrite (ser q)); up3 n (XsArrive (ser q)); up3 n (XsTake 0 (Took q) 0 (length (ser q)) Reading false);
   up3 n (XsAnswer 0 [x0] false); up3 n (XsWrite ok3); up3 n (XcArrive ok3); up3 n (XcRead 0 ok3_r 0 (length ok3) true MSend).
Ltac pick3 h := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let R' := fresh "R" in
  assert (R' : PRun G c d hst30 (t ++ [@PPick F h]) (mkPst (F := F) b u)) by (refine (PR_step F G c d hst30 _ _ _ _ R (PS_pick F G c d t b u h _));
    eexists _, _; split; [reflexivity|]; split; [reflexivity|]; exists (length ok3), true; vm_compute; reflexivity); clear R end.
Definition ran3 (G : program F) (t : list (pev F)) : Prop := exists s, PRun (F := F) G cx origin2 hst30 t s.
Lemma ans_whole : Renders3 ans [PHead (Some (fst (fst ans))); PData (B "abc")].
Proof. unfold Renders3. change ans with ([(B ":status", B "200")], B "abc", @nil field). cbn [fst]. replace (HFXH2Front.interim_fields [(B ":status", B "200")]) with false by (vm_compute; reflexivity). exists [B "abc"], []. split; [reflexivity|]. split; [reflexivity|]. left. auto. Qed.
Lemma one_last (a : HFXH2Front.answer2) : Final_last [a].
Proof. intros l1 x l2 E _. destruct l1 as [|y [|z l1]]; [now injection E|discriminate E|discriminate E]. Qed.
Lemma none_follow l : Follows3 l [].
Proof. exists [], l, [], []. split; [reflexivity|]. split; [reflexivity|]. split; [constructor|]. intros l1 a l2 E. destruct l1; discriminate E. Qed.
Lemma ans_follow es : (exists r, es ++ r = [PHead (Some (fst (fst ans))); PData (B "abc")]) -> Follows3 [ans] es.
Proof. intros (r & E). exists [ans], [], r, [[PHead (Some (fst (fst ans))); PData (B "abc")]]. split; [reflexivity|]. split; [rewrite E; reflexivity|]. split; [constructor; [exact ans_whole|constructor]|apply one_last]. Qed.
Theorem both3_ran n l : n < 2 -> match cgo ist0 (asks3 ++ l) with Some _ => true | None => false end = true -> (forall i, is_req i -> Follows3 (HFXH2Front.for_ i [((4, 0), ans); ((0, 0), ans)]) (out3 i (asks3 ++ l))) -> ran3 turner3 (both3 n l).
Proof.
  intros L Go Fo. pose proof (PR_here F turner3 cx origin2 hst30) as R.
  assert (D : cgo ist0 asks3 = Some (state_ asks3)).
  { assert (G : match cgo ist0 asks3 with Some _ => true | None => false end = true) by (vm_compute; reflexivity). unfold state_. destruct (cgo ist0 asks3); [reflexivity|discriminate G]. }
  assert (E : cgo (state_ asks3) l = Some (state_ (asks3 ++ l))). { unfold state_ at 2. rewrite cgo_app, D in *. destruct (cgo (state_ asks3) l); [reflexivity|discriminate Go]. }
  apply (acts3 _ _ _ _ _ _ _ _ _ _ R) in D; [|intros i Rq; replace (out3 i ([] ++ asks3)) with (@nil part3); [apply none_follow|unfold out3, wrote3; destruct i as [|[|[|[|[|i]]]]]; vm_compute; reflexivity]]. clear R. cbn [app] in D.
  hold3 0 (QWhole (fields2 qa) [] []). hold3 4 (QWhole (fields2 qb) [] []). open3. open3.
  asked3_ constr:(0) qa constr:(0). asked3_ constr:(1) qb constr:(1). pick3 ha. pick3 hb.
  assert (P : forall t i, picks t = [ha; hb] -> forall k, k < 2 -> GivenOf turner3 t ((i, 0), ans) (OfHand k)).
  { intros t i Ep [|[|k]] Lk; [| |lia]; cbn [GivenOf]; rewrite Ep; [exists ha|exists hb]; (split; [reflexivity|exists 0, ok3_r, (B "200"); split; [reflexivity|split; vm_compute; reflexivity]]). }
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst (Hst3 ?a ?b ?l0) ?u) |- _ => assert (R1 : PRun (F := F) G c d hst30 (t ++ [@PGive F (QGive 4 0 ans) [OfHand (1 - n)]]) (mkPst (F := F) (Hst3 a b (l0 ++ [((4, 0), ans)])) u)) end.
  { refine (PR_step F _ _ _ hst30 _ _ _ _ ltac:(eassumption) (PS_give F _ _ _ _ _ _ _ _ _ _ _ _)); [exact (QS_give _ _ [] 4 ans eq_refl)|discriminate|]. constructor; [|constructor]. apply P; [vm_compute; reflexivity|lia]. }
  match type of R1 with PRun ?G ?c ?d _ ?t (mkPst (Hst3 ?a ?b ?l0) ?u) => assert (R2 : PRun (F := F) G c d hst30 (t ++ [@PGive F (QGive 0 0 ans) [OfHand n]]) (mkPst (F := F) (Hst3 a b (l0 ++ [((0, 0), ans)])) u)) end.
  { refine (PR_step F _ _ _ hst30 _ _ _ _ R1 (PS_give F _ _ _ _ _ _ _ _ _ _ _ _)); [exact (QS_give _ _ [((4, 0), ans)] 0 ans eq_refl)|discriminate|]. constructor; [|constructor]. apply P; [vm_compute; reflexivity|lia]. }
  eexists. unfold both3. refine (acts3 _ _ _ _ _ _ _ _ _ _ _ E Fo). match type of R2 with PRun _ _ _ _ ?t _ => match goal with |- PRun _ _ _ _ ?t' _ => replace t' with t; [exact R2|] end end. unfold mid3, asks_. rewrite <- !app_assoc. reflexivity.
Qed.
Theorem both3_run n : n < 2 -> ran3 turner3 (both3 n replies3).
Proof.
  intros L. apply (both3_ran _ _ L); [vm_compute; reflexivity|]. intros [|[|[|[|[|i]]]]] Rq; try discriminate Rq.
  - apply ans_follow. exists []. vm_compute. reflexivity.
  - apply ans_follow. exists []. vm_compute. reflexivity.
  - replace (out3 _ _) with (@nil part3) by (vm_compute; reflexivity). apply none_follow.
Qed.
Lemma both3_conn n l : conn_ (both3 n l) = asks3 ++ l.
Proof.
  unfold both3, conn_, down_ev. rewrite !flat_map_app, !cevs_app. assert (E : forall l0 : list cev, cevs_of (flat_map (@ev_down F) (downs3 l0)) = l0) by (induction l0 as [|e l0 IH]; [reflexivity|]; cbn; f_equal; exact IH). rewrite !E. rewrite app_nil_r. reflexivity.
Qed.
Lemma both3_up n l : (forall c, up_ev c (both3 n l) = up_ev c mid3) /\ sends (both3 n l) = sends mid3 /\ holds (both3 n l) = holds mid3 /\ picks (both3 n l) = [ha; hb] /\ gives (both3 n l) = [(((4, 0), ans), OfHand (1 - n)); (((0, 0), ans), OfHand n)].
Proof.
  assert (Z : forall A (f : pev F -> list A), (forall e, f (@PDown F (QConn e)) = []) -> forall l0 : list cev, flat_map f (downs3 l0) = []) by (intros A f H; induction l0 as [|e l0 IH]; [reflexivity|]; cbn; now rewrite H).
  split; [intros c; unfold both3, up_ev|split; [|split; [|split]]; unfold both3, sends, holds, picks, gives]; rewrite !flat_map_app, !Z by reflexivity; cbn [app]; rewrite ?app_nil_r; reflexivity.
Qed.
Lemma mid3_more c : 2 <= c -> up_ev c mid3 = [].
Proof. intros L. destruct c as [|[|c]]; [lia|lia|]. reflexivity. Qed.
Lemma both3_straight n l c : Straight_ (up_ev c (both3 n l)).
Proof. rewrite (proj1 (both3_up n l)). destruct c as [|[|c]]; vm_compute; reflexivity. Qed.
Lemma both3_ups n l : ran3 turner3 (both3 n l) -> forall c, Up_ok (up_ev c (both3 n l)).
Proof.
  intros (s & R) c. destruct (up_run _ _ _ _ _ _ _ c R) as (b & Rb). apply run_std in Rb. apply TRVia2Ex.up_fair; [eauto|]. rewrite (proj1 (both3_up n l)). destruct c as [|[|c]]; vm_compute; reflexivity.
Qed.
Lemma both3_caused n l c : c < 2 -> CausedBy F (both3 n l) (if c =? 0 then ha else hb) (ClientRequest (if c =? 0 then 0 else 4)).
Proof.
  intros L. destruct (both3_up n l) as (U & S & H & _). destruct c as [|[|c]]; [| |lia]; cbn [Nat.eqb].
  - exists 0, (mkSending 0 (mkQinst 0 qa (ser qa) 0) (Some 0)). split; [rewrite U; apply TRCheck.restsb_right; vm_compute; reflexivity|]. split; [unfold on_; rewrite S; vm_compute; reflexivity|unfold origin_; rewrite H; vm_compute; reflexivity].
  - exists 0, (mkSending 1 (mkQinst 0 qb (ser qb) 0) (Some 1)). split; [rewrite U; apply TRCheck.restsb_right; vm_compute; reflexivity|]. split; [unfold on_; rewrite S; vm_compute; reflexivity|unfold origin_; rewrite H; vm_compute; reflexivity].
Qed.
(** Whatever is said on the client's connection, with each its own. *)
Theorem own_in_step l : ran3 turner3 (both3 0 l) -> InStep3 (both3 0 l).
Proof.
  intros R. destruct (both3_up 0 l) as (_ & _ & _ & Pk & Gv). split; [exact (both3_ups _ _ R)|].
  intros i k a src h v _ I H _. rewrite Gv in I. destruct I as [I|[I|[]]]; injection I as <- <- <- <-; cbn [in_hand] in H; rewrite Pk in H; injection H as <-; [exact (both3_caused 0 l 1 Nat.lt_1_2)|exact (both3_caused 0 l 0 Nat.lt_0_2)].
Qed.
Ltac sound3 := match goal with |- Sound3 ?w _ => apply (sound3_right w _ [0; 4]);
  [intros [|[|[|[|[|i]]]]] N; try (exfalso; apply N; cbn; tauto); split; vm_compute; reflexivity
  |intros i [<-|[<-|[]]]; split; vm_compute; reflexivity
  |intros s fs f j I; vm_compute in I; repeat (destruct I as [I|I]; [first [discriminate I | injection I as <- <- <- <-; eexists _, _; vm_compute; reflexivity]|]); destruct I] end.
Theorem both3_sound w : Sound3 w (xs (asks3 ++ replies3)).
Proof. destruct w; sound3. Qed.
Theorem both3_right : ran3 turner3 (both3 0 replies3) /\ InStep3 (both3 0 replies3) /\ Core (All3 (both3 0 replies3)).
Proof.
  pose proof (both3_run 0 Nat.lt_0_2) as R. pose proof (own_in_step _ R) as I. split; [exact R|]. split; [exact I|]. destruct R as (s & R). refine (via3_core _ _ _ _ _ R _ I). unfold Dn3. pose proof (via3_wire _ _ _ _ _ R) as W. refine (conn3_core _ _ W _ _ _); rewrite both3_conn; [exact both3_sound|apply promptb_right; vm_compute; reflexivity|apply in_turn; vm_compute; reflexivity].
Qed.
Theorem both3_wrong : ran3 turner3 (both3 1 replies3) /\ ~ Core (All3 (both3 1 replies3)).
Proof.
  destruct (both3_run 1 Nat.lt_1_2) as (s & R). split; [exists s; exact R|]. destruct (both3_up 1 replies3) as (_ & _ & _ & Pk & Gv).
  refine (via3_wrong _ _ _ (both3 1 replies3) s 0 0 ans (OfHand 1) hb (ClientRequest 4) (0, 10, true, false) R (both3_straight 1 _) eq_refl _ _ _ (both3_caused 1 _ 1 Nat.lt_1_2) _); [rewrite Gv; right; now left|cbn [in_hand]; rewrite Pk; reflexivity|split; [unfold put3; rewrite both3_conn; vm_compute; reflexivity|rewrite both3_conn; apply in_turn_at; [vm_compute; reflexivity|reflexivity]]|discriminate].
Qed.
(** What there is of the connections, on either side. *)
Definition conns3 (t : list (pev F)) : list cev * (nat -> list HFXRun.xev) := (conn_ t, fun c => up_ev c t).
Theorem same3 : conn_ (both3 1 replies3) = conn_ (both3 0 replies3) /\ forall c, up_ev c (both3 1 replies3) = up_ev c (both3 0 replies3).
Proof. rewrite !both3_conn. split; [reflexivity|]. intros c. now rewrite !(proj1 (both3_up _ _)). Qed.
Theorem blind3 : Unsettled (ran3 turner3) (fun t o => conn_ t = fst o /\ forall c, up_ev c t = snd o c) (fun t => ~ Core (All3 t)) (conns3 (both3 0 replies3)).
Proof.
  apply blind_unsettled. destruct both3_right as (R & _ & C). destruct both3_wrong as (R' & N). exists (both3 1 replies3), (both3 0 replies3). split; [split; [exact R'|exact same3]|]. split; [split; [exact R|split; reflexivity]|]. split; [exact N|]. intros Q. exact (Q C).
Qed.

(** ** The end of a stream is no frame *)
Definition cut_replies : list cev := [say_h 0; fin_ 0; come 0 5; get_h 0; dec_h 0; CEnd AtClient 0; CDone AtClient 0].
Theorem short3_run : ran3 turner3 (both3 0 cut_replies).
Proof.
  apply (both3_ran _ _ Nat.lt_0_2); [vm_compute; reflexivity|]. intros [|[|[|[|[|i]]]]] Rq; try discriminate Rq.
  - apply ans_follow. exists [PData (B "abc")]. vm_compute. reflexivity.
  - apply ans_follow. eexists. vm_compute. reflexivity.
  - replace (out3 _ _) with (@nil part3) by (vm_compute; reflexivity). apply none_follow.
Qed.
Lemma cut_sound w : Sound3 w (xs (asks3 ++ cut_replies)).
Proof. destruct w; sound3. Qed.
Theorem short3_in_step : InStep3 (both3 0 cut_replies) /\ Core (All3 (both3 0 cut_replies)) /\
  In (((0, 0), ans), OfHand 0) (gives (both3 0 cut_replies)) /\ out3 0 (conn_ (both3 0 cut_replies)) = [PHead (Some (fst (fst ans)))] /\ ~ Renders3 ans [PHead (Some (fst (fst ans)))] /\
  Conn3 (conn_ (both3 0 cut_replies)) (Says (claim3 true 0 false (0, 5, true, true))).
Proof.
  pose proof (own_in_step _ short3_run) as I. split; [exact I|]. split.
  { destruct short3_run as (s & R). refine (via3_core _ _ _ _ _ R _ I). unfold Dn3. refine (conn3_core _ _ (via3_wire _ _ _ _ _ R) _ _ _); rewrite both3_conn; [exact cut_sound|apply promptb_right; vm_compute; reflexivity|apply in_turn; vm_compute; reflexivity]. }
  split; [rewrite (proj2 (proj2 (proj2 (proj2 (both3_up 0 cut_replies))))); right; now left|]. rewrite both3_conn. split; [vm_compute; reflexivity|]. split.
  - unfold Renders3. change ans with ([(B ":status", B "200")], B "abc", @nil field). cbn [fst]. replace (HFXH2Front.interim_fields [(B ":status", B "200")]) with false by (vm_compute; reflexivity). intros (ds & rest & E & Ed & _). injection E as E. symmetry in E. apply app_eq_nil in E as [E _]. destruct ds; [discriminate Ed|discriminate E].
  - refine (N_done _ false 0 (asks3 ++ removelast cut_replies) [] (written AtServer 0 (xs (asks3 ++ cut_replies))) _ eq_refl _ _ _); [vm_compute; reflexivity| |vm_compute; now left].
    intros [|j] fs E; [vm_compute in E; injection E as <-|destruct j; discriminate E]. eexists _, _. split; [vm_compute; repeat (try (left; reflexivity); right)|vm_compute; reflexivity].
Qed.

(** The response that was cut has no Content-Length, so nothing in it says
    that something is missing.  With one, it is malformed (RFC 9114 Section
    4.1.2) by HF's own condition, and the facts still agree: to conform is
    another matter than to be in step. *)
Definition with_len : list field := [(B ":status", B "200"); (B "content-length", B "3")].
Definition blk_len : bytes := blk_ok ++ [x54; x01; x33].
Definition len_t : bytes := [x01; x06] ++ blk_len.
Definition len_cut : list cev := asks3 ++ [CX (XSay AtServer 0 len_t (UFrame (FHeaders blk_len)) (Some with_len)); fin_ 0; come 0 8; CX (XRead AtClient 0 len_t (UFrame (FHeaders blk_len))); CX (XDec AtClient (Deliver (sec_ 0 blk_len) with_len None) 0); CEnd AtClient 0; CDone AtClient 0].
Theorem no_length : HFH3Message.length_ok (fst (fst ans)) [].
Proof. left. vm_compute. reflexivity. Qed.
Theorem length_cut : decode_section (start 0) false (sec_ 0 blk_len) = Decoded with_len /\ CRun len_cut (state_ len_cut) /\ Core (Conn3 len_cut) /\ Conn3 len_cut (Says (claim3 false 0 false (0, 8, true, true))) /\
  out3 0 len_cut = [PHead (Some with_len)] /\ ~ HFH3Message.length_ok with_len [].
Proof.
  split; [vm_compute; reflexivity|]. assert (R : CRun len_cut (state_ len_cut)) by (apply goes_; vm_compute; reflexivity). split; [exact R|]. split; [refine (conn3_core _ _ R _ _ _); [intros []; sound3|apply promptb_right; vm_compute; reflexivity|apply in_turn; vm_compute; reflexivity]|]. split.
  - refine (N_fin _ false 0 (firstn 15 len_cut) (skipn 16 len_cut) _ eq_refl _ _); [reflexivity|vm_compute; now left].
  - split; [vm_compute; reflexivity|]. intros [E|D]; [vm_compute in E; discriminate E|]. destruct D as [_ D]. replace (cl_elems (field_values s_content_length with_len)) with [B "3"] in D by (vm_compute; reflexivity). inversion D as [|v l [_ E] _]; subst. vm_compute in E. discriminate E.
Qed.

(** ** Not decoded, and given up *)
Theorem waits3 : spans3 false 0 (place 0 0 (fun _ => None) (heard AtClient 0 (xs (asks3 ++ [say_h 0; come 0 5; get_h 0])))) = [] /\ cuts 0 (heard AtClient 0 (xs (asks3 ++ [say_h 0; come 0 5; get_h 0]))) = [(0, 5)] /\
  forall d, Decodes AtClient 0 (xs (asks3 ++ [say_h 0; come 0 5; get_h 0])) d -> forall j, d j = None.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. intros d D j. destruct (d j) as [fs|] eqn:E; [|reflexivity]. destruct (D _ _ E) as (s & f & I & _). exfalso. vm_compute in I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I.
Qed.
Theorem reset3_one_way t c : Conn3 t (Says c) -> c_ext c = Broken -> exists up i, c_line c = (i, up) /\ In (XReset (wr up) i) (xs t).
Proof.
  intros H B. inversion H as [up j t1 t2 m Rq E I|up j t1 t2 m Rq E I|up j t1 t2 f z Rq E No I|up j t1 t2 d m Rq E D I|up j t1 t2 d m Rq E D I| |]; subst c; try discriminate B; try (destruct m as [[[f z] l] h]; destruct h; discriminate B).
  exists up, j. split; [reflexivity|]. rewrite E, xs_app. apply in_or_app. right. now left.
Qed.
Definition given_up : list cev := asks3 ++ [say_h 0; say_h 4; come 0 5; get_h 0; dec_h 0; CX (XReset AtServer 0); say_d 4; fin_ 4; come 4 10; get_h 4; get_d 4; dec_h 4; CEnd AtClient 4; CDone AtClient 4].
Theorem reset3_fine : Core (Conn3 given_up) /\ Conn3 given_up (Says (Claim None (0, false) 0 5 Broken true)) /\ Conn3 given_up (Says (claim3 false 0 true (0, 13, true, true))) /\ Conn3 given_up (Says (claim3 false 4 false (0, 10, true, true))).
Proof.
  split; [refine (conn3_core _ _ (goes_ given_up _) _ _ _); [vm_compute; reflexivity|intros []; sound3|apply promptb_right; vm_compute; reflexivity|apply in_turn; vm_compute; reflexivity]|]. split; [|split].
  - refine (N_reset _ false 0 (asks3 ++ [say_h 0; say_h 4; come 0 5; get_h 0; dec_h 0]) [say_d 4; fin_ 4; come 4 10; get_h 4; get_d 4; dec_h 4; CEnd AtClient 4; CDone AtClient 4] 0 5 eq_refl _ _ _); [reflexivity| |vm_compute; now left]. intros I. vm_compute in I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I.
  - refine (N_fin _ true 0 (firstn 1 asks3) (skipn 2 given_up) _ eq_refl _ _); [reflexivity|vm_compute; now left].
  - refine (N_fin _ false 4 (asks3 ++ [say_h 0; say_h 4; come 0 5; get_h 0; dec_h 0; CX (XReset AtServer 0); say_d 4]) [come 4 10; get_h 4; get_d 4; dec_h 4; CEnd AtClient 4; CDone AtClient 4] _ eq_refl _ _); [reflexivity|vm_compute; now left].
Qed.
Definition ended_reset : list cev := asks3 ++ [say_h 0; say_d 0; fin_ 0; CX (XReset AtServer 0)].
Theorem late_reset3 : Core (Conn3 ended_reset) /\ Conn3 ended_reset (Says (claim3 false 0 false (0, 10, true, true))).
Proof.
  split; [refine (conn3_core _ _ (goes_ ended_reset _) _ _ _); [vm_compute; reflexivity|intros []; sound3|apply promptb_right; vm_compute; reflexivity|apply in_turn; vm_compute; reflexivity]|].
  refine (N_fin _ false 0 (asks3 ++ [say_h 0; say_d 0]) [CX (XReset AtServer 0)] _ eq_refl _ _); [reflexivity|vm_compute; now left].
Qed.

(** ** Read otherwise *)
Definition hurried (l : list cev) : list cev := asks3 ++ [say_h 0; come 0 5; get_h 0; dec_h 0; CDone AtClient 0] ++ l.
Lemma hurry3_run l : match cgo ist0 (hurried l) with Some _ => true | None => false end = true -> CRun (hurried l) (state_ (hurried l)).
Proof. apply goes_. Qed.
Lemma hurry3_sound l : l = [say_d 0; fin_ 0] \/ l = [fin_ 0] \/ l = [CX (XReset AtServer 0)] -> forall w, Sound3 w (xs (hurried l)).
Proof. intros [-> | [-> | ->]] []; sound3. Qed.
Theorem hurry3_out l : l = [say_d 0; fin_ 0] \/ l = [CX (XReset AtServer 0)] -> CRun (hurried l) (state_ (hurried l)) /\ (forall w, Sound3 w (xs (hurried l))) /\ ~ Core (Conn3 (hurried l)).
Proof.
  intros H. assert (R : CRun (hurried l) (state_ (hurried l))) by (apply hurry3_run; destruct H as [-> | ->]; vm_compute; reflexivity). assert (S : forall w, Sound3 w (xs (hurried l))) by (apply hurry3_sound; tauto). split; [exact R|]. split; [exact S|].
  assert (E : hurried l = (asks3 ++ [say_h 0; come 0 5; get_h 0; dec_h 0]) ++ CDone AtClient 0 :: l) by (unfold hurried; rewrite <- app_assoc; reflexivity).
  assert (D : Decodes AtClient 0 (xs (hurried l)) (written AtServer 0 (xs (hurried l)))) by (destruct H as [-> | ->]; intros [|[|j]] fs Q; vm_compute in Q; try discriminate Q; try (destruct j; discriminate Q); injection Q as <-; (eexists _, _; split; [vm_compute; repeat (try (left; reflexivity); right)|vm_compute; reflexivity])).
  assert (I : In (0, 5, true, true) (msgs false true 0 (place 0 0 (written AtServer 0 (xs (hurried l))) (heard AtClient 0 (xs (asks3 ++ [say_h 0; come 0 5; get_h 0; dec_h 0])))))) by (destruct H as [-> | ->]; vm_compute; now left).
  destruct H as [-> | ->].
  - refine (short3_out _ false 0 _ _ _ 0 5 true 0 10 true false eq_refl E D I _ _ _); [vm_compute; now left|cbn; lia|lia].
  - refine (early3_out _ _ R S false 0 _ _ _ 0 5 eq_refl E D I _ _ _); [lia|vm_compute; repeat (try (left; reflexivity); right)|intros N; vm_compute in N; repeat (destruct N as [N|N]; [discriminate N|]); destruct N].
Qed.
Definition glued : list cev := asks3 ++ [say_h 0; say_d 0; fin_ 0; come 0 10; CX (XRead AtClient 0 (head_t ++ data_t) (UFrame (FHeaders (blk_ok ++ data_t))))].
Theorem glued3_cuts : ~ Core (Cuts3 glued).
Proof. refine (cuts_out glued false 0 0 5 0 10 _ _ _ _); [vm_compute; now left|vm_compute; now left|cbn; lia|discriminate]. Qed.
