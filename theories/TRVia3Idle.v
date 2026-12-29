(** * SD-2.0-VIII: a response that answers no request, on an HTTP/3 stream

    [TRVia2Idle] with an HTTP/3 client.  The origin has taken no request
    and says 408 on its own; the intermediary has sent it one, and gives
    what it reads as the response on stream 0.  Both ends of the HTTP/3
    connection read what the other wrote.

    - [idle3_run]: this is an execution;
    - [idle3_unknown]: nothing in it contradicts itself, and whose response
      that was is not known: not out of step, and not in step.
      [TRVia3Ex.both3_wrong] is the other case, where the cause is known
      and is another request. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx
  HFXRun HFXInst HFXProxy HFXHops HFXLink HFXWhole HFXPairEx HFXOctets HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFHpackWire QARead QAPair TRWholeEx TRSafe TRBook TRSurplusEx TRCommon TRHop TRNumber TROrigin TRActualEx TRCheck TRObserve TRLinkedEx TRGate HFXH3Free HFXH3Units HFXH3Life TRConn3 TRVia3 TRVia3Ex.
From FvHttp Require HFXH2Front HFXH2PairEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Set Default Goal Selector "!".
Local Abbreviation F := h3_front.
Local Abbreviation fields2 := HFXH2PairEx.fields2.

Definition blk4 : bytes := [x00; x00; x5f; x09; x03] ++ B "408".
Definition head4 : bytes := [x01; Byte.x08] ++ blk4.
Definition data4 : bytes := [x00; x05] ++ B "hello".
Definition ans4 : HFXH2Front.answer2 := ([(B ":status", B "408")], B "hello", []).
Theorem block4_means : decode_section (start 0) false (sec_ 0 blk4) = Decoded (fst (fst ans4)).
Proof. vm_compute. reflexivity. Qed.
Definition replies4 : list cev := [CX (XSay AtServer 0 head4 (UFrame (FHeaders blk4)) (Some (fst (fst ans4)))); CX (XSay AtServer 0 data4 (UFrame (FData (B "hello"))) None); fin_ 0; come 0 17;
  CX (XRead AtClient 0 head4 (UFrame (FHeaders blk4))); CX (XDec AtClient (Deliver (sec_ 0 blk4) (fst (fst ans4)) None) 0); CX (XRead AtClient 0 data4 (UFrame (FData (B "hello")))); CEnd AtClient 0; CDone AtClient 0].
Definition passer3 : program F := mkProgram F (fun v q => v = QWhole (fields2 q) [] []) (fun _ => False) (fun h x => (exists hd, h_view h = Arriving hd) /\ snd x = ans4) (fun _ _ => False) (fun _ => False).
Definition hand_i := mkHand 0 0 0 qa (Arriving late_h).
Definition idle3 (m : bytes) : list (pev F) := (downs3 asks3 ++ [@PHold F 0 (QWhole (fields2 qa) [] []); @POpen F;
   @PSend F 0 (XcStart 0 qa ga 0) (Some 0); @PUp F 0 (XcWrite ga); @PUp F 0 (XsTake 0 (Idled m) 0 0 Halted true); @PUp F 0 (XsAnswer 0 [late_g] true); @PUp F 0 (XsWrite late_t); @PUp F 0 (XcArrive late_t);
   @PPick F hand_i] ++ [@PGive F (QGive 0 0 ans4) [OfHand 0]]) ++ downs3 replies4.
Lemma ans4_whole : Renders3 ans4 [PHead (Some (fst (fst ans4))); PData (B "hello")].
Proof. unfold Renders3. change ans4 with ([(B ":status", B "408")], B "hello", @nil field). cbn [fst]. replace (HFXH2Front.interim_fields [(B ":status", B "408")]) with false by (vm_compute; reflexivity). exists [B "hello"], []. split; [reflexivity|]. split; [reflexivity|]. left. auto. Qed.
Ltac yes ::= first [reflexivity | discriminate | left; reflexivity | exact fine_a | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Ltac upi e tac := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b [?b0]) |- _ => let X := fresh "X" in let b' := eval vm_compute in (xapply e b0) in assert (X : HFXRun.XStep cx origin_idle b0 e b'); [tac|
    let R' := fresh "R" in pose proof (PR_step F G c d hst30 _ _ _ _ R (PS_up F G c d t b [] b0 e b' [] X eq_refl)) as R'; clear R X; cbn [app List.length] in R'] end.
Lemma idle3_run m : HFDuplex.AnswersFor [] m -> exists s, PRun (F := F) passer3 cx origin_idle hst30 (idle3 m) s.
Proof.
  intros Am. pose proof (PR_here F passer3 cx origin_idle hst30) as R.
  assert (D : cgo ist0 asks3 = Some (state_ asks3)).
  { assert (G : match cgo ist0 asks3 with Some _ => true | None => false end = true) by (vm_compute; reflexivity). unfold state_. destruct (cgo ist0 asks3); [reflexivity|discriminate G]. }
  apply (acts3 _ _ _ _ _ _ _ _ _ _ R) in D; [|intros i Rq; replace (out3 i ([] ++ asks3)) with (@nil part3); [apply none_follow|unfold out3, wrote3; destruct i as [|[|[|[|[|i]]]]]; vm_compute; reflexivity]]. clear R. cbn [app] in D.
  hold3 0 (QWhole (fields2 qa) [] []). open3.
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b [?b1]) |- _ => let X := fresh "X" in let b' := eval vm_compute in (xapply (XcStart 0 qa ga 0) b1) in assert (X : HFXRun.XStep cx origin_idle b1 (XcStart 0 qa ga 0) b');
    [match b1 with (?k, ?s) => refine (x_start cx origin_idle k s qa _ _ _ _ _ _ _) end; yes|];
    let Y := fresh "Y" in assert (Y : MadeOf G t (Some 0) qa) by (eexists _, _; split; [vm_compute; reflexivity|reflexivity]);
    pose proof (PR_step F G c d hst30 _ _ _ _ R (PS_send F G c d t b [] b1 (XcStart 0 qa ga 0) b' [] (mkQinst 0 qa ga 0) (Some 0) X eq_refl Y)) as R'; clear R X Y; cbn [app List.length] in R' end.
  upi (XcWrite ga) ltac:(match goal with |- HFXRun.XStep ?c ?d (?k, ?s) (XcWrite ?v) _ => refine (x_write c d k s v _ _ _ _) end; yes).
  upi (XsTake 0 (Idled m) 0 0 Halted true) ltac:(idtac).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|repeat split; vm_compute; lia].
    split; [reflexivity|]. split; [exact (R1_idle _ _ _ [] m eq_refl)|]. exact (E_idle origin_idle EOpen [] m eq_refl I Am). }
  destruct (idle_framed [] m eq_refl Am) as [Nh Nc].
  assert (Wr : HFDuplex.Wrote m false [late_r] late_t false CClose).
  { apply (wrote_method (B "GET") m false false); [| |discriminate|exact (W_final _ _ _ _ _ late_text eq_refl ltac:(discriminate))]; destruct (refused_framing m 408 ltac:(cbn; tauto)) as [T N]; cbn [rsp_status late_r]; [rewrite T; reflexivity|rewrite N; vm_compute (no_body _ _); symmetry; destruct (bytes_eqb m s_HEAD) eqn:E; [apply bytes_eqb_eq in E; contradiction|reflexivity]]. }
  upi (XsAnswer 0 [late_g] true) ltac:(idtac).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|].
    - split; [reflexivity|]. split; [reflexivity|]. exists (Idled m), CClose. split; [reflexivity|]. split; [exists late_r, false; split; [reflexivity|]; split; [reflexivity|exact Wr]|]. split; [discriminate|]. split; [auto|]. split; [auto|]. split; [intros _ _; vm_compute; reflexivity|]. split; [discriminate|discriminate].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Idled m). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ Wr) as (us & C & E). pose proof (cut_len _ _ _ C) as L. destruct us as [|u [|]]; try discriminate L. cbn in E. rewrite app_nil_r in E. subst u. exact C. }
  upi (XsWrite late_t) ltac:(idtac).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|exists []; reflexivity]. split; [exists []; reflexivity|auto]. }
  upi (XcArrive late_t) ltac:(match goal with |- HFXRun.XStep ?c ?d (?k, ?s) (XcArrive ?v) _ => refine (x_arrive c d k s v _ _ _) end; yes).
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => assert (R1 : PRun G c d hst30 (t ++ [@PPick F hand_i]) (mkPst (F := F) b u)) end.
  { refine (PR_step F _ _ _ hst30 _ _ _ _ ltac:(eassumption) (PS_pick F _ _ _ _ _ _ hand_i _)). eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|]. split; [discriminate|]. do 2 (split; [vm_compute; reflexivity|]).
    pose proof (resp_exec_sound rlenient false 200 (B "GET") late_t late_r [] CClose ltac:(vm_compute; reflexivity)) as W. exact (rsp_part_less _ _ _ [] _ (HFGiven.rsp_part_whole _ _ _ _ _ _ W)). }
  match type of R1 with PRun ?G ?c ?d _ ?t (mkPst (Hst3 ?a ?b ?l) ?u) => assert (R2 : PRun (F := F) G c d hst30 (t ++ [@PGive F (QGive 0 0 ans4) [OfHand 0]]) (mkPst (F := F) (Hst3 a b (l ++ [((0, 0), ans4)])) u)) end.
  { refine (PR_step F _ _ _ hst30 _ _ _ _ R1 (PS_give F _ _ _ _ _ _ _ _ _ _ _ _)); [exact (QS_give _ _ [] 0 ans4 eq_refl)|discriminate|].
    constructor; [|constructor]. exists hand_i. split; [vm_compute; reflexivity|]. split; [exists late_h; reflexivity|reflexivity]. }
  assert (E : cgo (state_ asks3) replies4 = Some (state_ (asks3 ++ replies4))).
  { assert (G : match cgo (state_ asks3) replies4 with Some _ => true | None => false end = true) by (vm_compute; reflexivity). unfold state_ at 2. rewrite cgo_app. replace (cgo ist0 asks3) with (Some (state_ asks3)) by (vm_compute; reflexivity). destruct (cgo (state_ asks3) replies4); [reflexivity|discriminate G]. }
  eexists. unfold idle3. refine (acts3 _ _ _ _ _ _ _ _ _ _ _ E _); [|].
  - match type of R2 with PRun _ _ _ _ ?t _ => match goal with |- PRun _ _ _ _ ?t' _ => replace t' with t; [exact R2|] end end. rewrite <- !app_assoc. reflexivity.
  - intros [|[|[|[|[|i]]]]] Rq; try discriminate Rq; try (replace (out3 _ _) with (@nil part3) by (vm_compute; reflexivity); apply none_follow).
    exists [ans4], [], [], [[PHead (Some (fst (fst ans4))); PData (B "hello")]]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [constructor; [exact ans4_whole|constructor]|apply one_last].
Qed.
Lemma idle3_ups m c : Up_ok (up_ev c (idle3 m)).
Proof.
  destruct c as [|c]; (split; [apply boundaryb_iff; vm_compute; reflexivity|]); (split; [apply hopb_right; vm_compute; reflexivity|]); (apply endsb_right; [vm_compute; reflexivity|intros g I_; vm_compute in I_; first [contradiction|destruct I_ as [<-|[]]; apply Nat.ltb_lt; vm_compute; reflexivity]]).
Qed.
Lemma idle3_straight m c : Straight_ (up_ev c (idle3 m)).
Proof. destruct c as [|c]; vm_compute; reflexivity. Qed.
Lemma idle3_gives m : gives (idle3 m) = [(((0, 0), ans4), OfHand 0)].
Proof. vm_compute. reflexivity. Qed.
Lemma idle3_uncaused m o : ~ CausedBy F (idle3 m) hand_i o.
Proof. intros (j & z & (a & n & L & _) & _). vm_compute in L. discriminate L. Qed.
Lemma idle3_conn m : conn_ (idle3 m) = asks3 ++ replies4.
Proof. vm_compute. reflexivity. Qed.
Lemma idle3_sound w : Sound3 w (xs (asks3 ++ replies4)).
Proof. destruct w; sound3. Qed.
Theorem idle3_unknown : exists m s, PRun (F := F) passer3 cx origin_idle hst30 (idle3 m) s /\ Core (All3 (idle3 m)) /\ ~ Known (All3 (idle3 m)) /\ ~ InStep3 (idle3 m) /\ Conn3 (conn_ (idle3 m)) (Says (claim3 0 false (0, 17, true, true))).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am). exists m. destruct (idle3_run m Am) as (s & R). exists s. split; [exact R|].
  assert (C : Core (All3 (idle3 m))).
  { apply (via3_exact _ _ _ _ _ R (idle3_straight m)). split; [unfold Dn3; refine (conn3_core _ _ (via3_wire _ _ _ _ _ R) _ _); rewrite idle3_conn; [exact idle3_sound|apply promptb_right; vm_compute; reflexivity]|]. split; [exact (idle3_ups m)|]. split.
    - intros i k a src h o v _ I H _ Ca. rewrite idle3_gives in I. destruct I as [I|[]]. injection I as <- <- <- <-. vm_compute in H. injection H as <-. destruct (idle3_uncaused _ _ Ca).
    - intros x src h w c g l s0 I _ H _ _ _ _ Ig _. rewrite idle3_gives in I. destruct I as [I|[]]. injection I as <- <-. vm_compute in H. injection H as <-. vm_compute in Ig. destruct Ig as [Ig|[]]. now injection Ig. }
  assert (U : ~ InStep3 (idle3 m) /\ (Core (All3 (idle3 m)) -> ~ Known (All3 (idle3 m)))).
  { refine (via3_unknown _ _ _ _ _ 0 0 ans4 (OfHand 0) hand_i (0, 17, true, false) R (idle3_straight m) eq_refl _ _ _ (idle3_uncaused m)); [rewrite idle3_gives; now left|vm_compute; reflexivity|unfold put3; rewrite idle3_conn; vm_compute; reflexivity]. }
  destruct U as [N K]. split; [exact C|]. split; [exact (K C)|]. split; [exact N|]. rewrite idle3_conn.
  refine (N_fin _ false 0 (asks3 ++ firstn 2 replies4) (skipn 3 replies4) _ eq_refl _ _); [reflexivity|vm_compute; now left].
Qed.
