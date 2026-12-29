(** * SD-2.0-IX: the nine pairs, right and wrong

    One connection for each version, an execution of HF-X in which two
    requests are answered: on HTTP/1.1 one after the other, on HTTP/2 on
    streams 1 and 3, on HTTP/3 on streams 0 and 4, the second first.  And one more for each in
    which one of the two responses is cut off or not yet over.

    - [sample1], [sample2], [sample3]: each is in step; so are
      [sample1_cut], [sample2_cut], [sample3_cut].
    - [course]: whether a side has one cut off is chosen for the two sides
      apart, and changes nothing below: how a response ends on one side
      is no matter of the other's being in step.
    - [nine_routes]: any of them before the intermediary and any behind
      it: in step exactly if the records are right.
    - [nine_fine], [nine_bad]: so each of the nine has executions
      right and wrong with the same connections. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFExpect HFExpectConn HFExpectConnEx
  HFXRun HFXInst HFXProxy HFXHops HFXWhole HFXPairEx HFH2Control HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Ex HFXH2PairEx QARead QAKeep QAPair QABound TREnds TRSafe TRPledge TRBook TRCommon TRHop TRSurplusEx TRNumber TRStand TRAcross TROrigin TRCheck TRStreams HSH2Proj TRGate TRVia2 TRVia2Ex TRConn3 TRVia3Ex TRCross TRTalk TRNine.
From FvHttp Require HFXH3Free.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Set Default Goal Selector "!".

(** ** HTTP/1.1 *)
Definition x1 := mkRinst 1 0 ok3_r ok3 (len ok3).
Definition line1 : list xev :=
  [XcStart 0 qa ga 0; XcWrite ga; XcStart 1 qb gb (len ga); XcWrite gb; XsArrive (ga ++ gb); XsTake 0 (Took qa) 0 (len ga) Reading false; XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false;
   XsAnswer 0 [x0] false; XsWrite ok3; XsAnswer 1 [x1] false; XsWrite ok3; XcArrive ok3; XcRead 0 ok3_r 0 (len ok3) true MSend; XcArrive ok3; XcRead 1 ok3_r (len ok3) (len ok3 + len ok3) true MSend].
Ltac next1 e := match goal with R : XRun ?c ?d ?t ?b |- _ => let X := fresh "X" in ev X c d b e; let R' := fresh "R" in pose proof (XR_step _ _ _ _ _ _ R X) as R'; clear R X; cbn [app] in R' end.
Theorem line1_run : exists b, XRun cl2 px line1 b.
Proof.
  assert (R : XRun cl2 px [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  next1 (XcStart 0 qa ga 0). next1 (XcWrite ga). next1 (XcStart 1 qb gb (len ga)). next1 (XcWrite gb). next1 (XsArrive (ga ++ gb)). next1 (XsTake 0 (Took qa) 0 (len ga) Reading false). next1 (XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false).
  next1 (XsAnswer 0 [x0] false). next1 (XsWrite ok3). next1 (XsAnswer 1 [x1] false). next1 (XsWrite ok3). next1 (XcArrive ok3). next1 (XcRead 0 ok3_r 0 (len ok3) true MSend). next1 (XcArrive ok3). next1 (XcRead 1 ok3_r (len ok3) (len ok3 + len ok3) true MSend).
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Definition q1 (b : bool) : @spot bool := (true, if b then 0 else len ga).
Definition m1 (b : bool) : @spot bool := (false, if b then 0 else len ok3).
(** The same, with the second response written in part and not read. *)
Definition cut1 : list xev := firstn 8 line1 ++ [XsWrite ok3; XsAnswer 1 [x1] false; XsWrite (firstn 9 ok3); XcArrive ok3; XcRead 0 ok3_r 0 (len ok3) true MSend; XcArrive (firstn 9 ok3)].
Theorem cut1_run : exists b, XRun cl2 px cut1 b.
Proof.
  assert (R : XRun cl2 px [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  next1 (XcStart 0 qa ga 0). next1 (XcWrite ga). next1 (XcStart 1 qb gb (len ga)). next1 (XcWrite gb). next1 (XsArrive (ga ++ gb)). next1 (XsTake 0 (Took qa) 0 (len ga) Reading false). next1 (XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false).
  next1 (XsAnswer 0 [x0] false). next1 (XsWrite ok3). next1 (XsAnswer 1 [x1] false). next1 (XsWrite (firstn 9 ok3)). next1 (XcArrive ok3). next1 (XcRead 0 ok3_r 0 (len ok3) true MSend). next1 (XcArrive (firstn 9 ok3)).
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma sample1_of t : (exists b, XRun cl2 px t b) -> hop_fairb t = true -> gives_ t = [(x0, true, false); (x1, true, false)] ->
  nth_error (bk_back (book_of t)) 0 = Some (Some (0, len ga)) -> nth_error (bk_back (book_of t)) (len ok3) = Some (Some (len ga, len gb)) ->
  (forall b, exists d, Wire t (Says d) /\ c_at d = m1 b /\ Some_unit d /\ c_last d = true) -> Sample (Wire t) q1 m1.
Proof.
  intros (s & R) H Gi B0 B1 Fd. apply run_std in R. constructor; [| | | | |exact Fd].
  - apply (hop_is _ _ _ (solid_std px) _ _ R). unfold hop_fairb in H. rewrite !andb_true_iff in H. destruct H as [[A B] C]. split; [now apply boundaryb_iff|]. split; [now apply hopb_right|]. apply (endsb_right _ C). intros g I. exact (gen_some _ _ _ _ _ _ R I).
  - intros [].
    + refine (W_for _ x0 true false 0 (len ga) _ B0). rewrite Gi. now left.
    + refine (W_for _ x1 true false (len ga) (len gb) _ B1). rewrite Gi. right. now left.
  - intros m q A. apply wire_answers in A as (g & l & s0 & a & n & I & L & -> & ->). rewrite Gi in I. destruct I as [I|[I|[]]]; injection I as <- <- <-; [change (ri_at x0) with 0 in L; rewrite B0 in L; exists true|change (ri_at x1) with (len ok3) in L; rewrite B1 in L; exists false]; injection L as <- <-; split; reflexivity.
  - vm_compute. discriminate.
  - vm_compute. discriminate.
Qed.
Theorem sample1 : Sample (Wire line1) q1 m1.
Proof.
  apply (sample1_of _ line1_run); try (vm_compute; reflexivity). intros []; eexists.
  - split; [refine (W_file _ 0 0 (len ok3) true false _); vm_compute; auto|]. vm_compute. repeat split; lia.
  - split; [refine (W_file _ 1 (len ok3) (len ok3 + len ok3) true false _); vm_compute; auto|]. vm_compute. repeat split; lia.
Qed.
Theorem sample1_cut : Sample (Wire cut1) q1 m1.
Proof.
  apply (sample1_of _ cut1_run); try (vm_compute; reflexivity). intros []; eexists.
  - split; [refine (W_file _ 0 0 (len ok3) true false _); vm_compute; auto|]. vm_compute. repeat split; lia.
  - split; [refine (W_give _ cut1 [] x1 true false _ _ _ _ (C_sent _ _ _)); [symmetry; apply app_nil_r|vm_compute; auto|vm_compute; lia]|]. vm_compute. repeat split; lia.
Qed.
(** With what the server is bound to take for whole ([TRPledge.Wire_]) it is
    the same: it takes each request that it stands in. *)
Theorem sample1_bound r cc sc t q m : Solid r -> (exists b, QARead.Run r cc sc t b) -> settledb t = true -> Sample (Wire t) q m -> Sample (Wire_ r cc sc t) q m.
Proof.
  intros So (b & R) S [A B C D E G]. constructor; auto.
  - exact (settled_core r cc sc So _ _ R S A).
  - intros b0. left. apply B.
  - intros m' q' H. apply answers_same in H. exact (C _ _ H).
  - intros b0. destruct (G b0) as (d & H & Q). exists d. split; [left; exact H|exact Q].
Qed.
Lemma idle1 : Core (Wire []).
Proof. apply (hop_is _ _ _ (solid_std px) _ _ (proj2 (run_std _ _ _ _) (XR_here cl2 px))). assert (H : hop_fairb [] = true) by (vm_compute; reflexivity). unfold hop_fairb in H. rewrite !andb_true_iff in H. destruct H as [[A B] C]. split; [now apply boundaryb_iff|]. split; [now apply hopb_right|]. apply (endsb_right _ C). intros g []. Qed.

(** ** HTTP/2 *)
Definition acts2 : list act := two_asks ++ pass_ Server 0 (head_ 3 4 ok_) ++ pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (data_ 1 1 (B "abc")) ++ pass_ Server 0 (data_ 3 1 (B "abc")).
Definition conn2_ : list wev := told acts2.
Lemma conn2_run : WRun lim top conn2_ (ends_in acts2).
Proof. apply told_runs. vm_compute. reflexivity. Qed.
Definition str2 (b : bool) : nat := if b then 1 else 3.
Definition q2 (b : bool) : @spot line2 := (inl (str2 b, true), 0).
Definition m2 (b : bool) : @spot line2 := (inl (str2 b, false), 0).
Definition Two2 (t : list wev) : Prop := (forall b, exists z h, 0 < z /\ spans true 0 (said_units Server (str2 b) t) = [(0, z, true, h)]) /\ forall i, (forall b, i <> str2 b) -> said_units Server i t = [].
Ltac two2 := split; [intros []; eexists _, _; (split; [|vm_compute; reflexivity]); lia|]; intros i N; pose proof (N true) as N1; pose proof (N false) as N3; cbn in N1, N3; unfold said_units;
  match goal with |- context [uinsts ?x] => let u := eval vm_compute in (uinsts x) in let E := fresh "E" in assert (E : uinsts x = u) by (vm_compute; reflexivity); rewrite E end; destruct i as [|[|[|[|i]]]]; try congruence; vm_compute; reflexivity.
Lemma sample2_of t w : WRun lim top t w -> Two2 t -> Sample (Conn2 t) q2 m2.
Proof.
  intros W [S2 No]. constructor.
  - exact (conn2_core lim top _ _ W).
  - intros b. destruct (S2 b) as (z & h & _ & E). apply C_stream. refine (R_answers inl _ _ _ (T_for _ (str2 b) 0 z true h _)). rewrite E. now left.
  - intros m q A. apply conn2_answers in A as (i & f & z & l & h & I & -> & ->).
    assert (D : (exists b, i = str2 b) \/ forall b, i <> str2 b) by (destruct (Nat.eq_dec i 1) as [->|N1]; [left; now exists true|]; destruct (Nat.eq_dec i 3) as [->|N3]; [left; now exists false|]; right; intros []; assumption).
    destruct D as [(b & ->)|D]; [|rewrite (No _ D) in I; destruct I]. destruct (S2 b) as (z' & h' & _ & E). rewrite E in I. destruct I as [I|[]]. injection I as <- _ _ _. exists b. split; reflexivity.
  - discriminate.
  - discriminate.
  - intros b. destruct (S2 b) as (z & h & Lz & E). eexists. split; [apply C_stream; refine (R_says inl _ _ (T_said _ false (str2 b) (said_units Server (str2 b) t) [] 0 z true h _ _)); [symmetry; apply app_nil_r|cbn [negb]; rewrite E; now left]|]. split; [reflexivity|]. split; [unfold Some_unit; cbn; lia|reflexivity].
Qed.
Theorem sample2 : Sample (Conn2 conn2_) q2 m2.
Proof. apply (sample2_of _ _ conn2_run). two2. Qed.
(** Stream 1 is reset by its server after the header section, and stream 3
    goes on to its end. *)
Definition acts2_cut : list act := two_asks ++ pass_ Server 0 (head_ 3 4 ok_) ++ pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (reset_ 1 0) ++ pass_ Server 0 (data_ 3 1 (B "abc")).
Definition cut2 : list wev := told acts2_cut.
Lemma cut2_run : WRun lim top cut2 (ends_in acts2_cut) /\ own_rst Server cut2 1 = true /\ own_rst Server cut2 3 = false.
Proof. split; [apply told_runs; vm_compute; reflexivity|split; vm_compute; reflexivity]. Qed.
Theorem sample2_cut : Sample (Conn2 cut2) q2 m2.
Proof. apply (sample2_of _ _ (proj1 cut2_run)). two2. Qed.
Lemma idle2 : Core (Conn2 []). Proof. exact (conn2_core lim top _ _ (WR_here _ _)). Qed.

(** ** HTTP/3 *)
Definition conn3_ : list cev := asks3 ++ replies3.
Lemma conn3_run : CRun conn3_ (state_ conn3_). Proof. apply goes_. vm_compute. reflexivity. Qed.
Definition str3 (b : bool) : nat := if b then 0 else 4.
Definition q3 (b : bool) : @spot line3 := ((str3 b, true), 0).
Definition m3 (b : bool) : @spot line3 := ((str3 b, false), 0).
Lemma str3_req b : is_req (str3 b). Proof. now destruct b. Qed.
Definition Two3 (t : list cev) : Prop := (forall b, exists z h, 0 < z /\ spans3 false 0 (wrote3 false (str3 b) t t) = [(0, z, true, h)]) /\ forall i, (forall b, i <> str3 b) -> wrote3 false i t t = [].
Ltac two3 := split; [intros []; eexists _, _; (split; [|vm_compute; reflexivity]); lia|]; intros i N; pose proof (N true) as N0; pose proof (N false) as N4; cbn in N0, N4; unfold wrote3;
  match goal with |- place _ _ _ ?x = [] => let E := fresh "E" in assert (E : x = []); [destruct i as [|[|[|[|[|i]]]]]; try congruence; vm_compute; reflexivity|now rewrite E] end.
Lemma sample3_of t : Core (Conn3 t) -> In_turn t -> Two3 t -> Sample (Conn3 t) q3 m3.
Proof.
  intros C Tn [S3 No]. constructor.
  - exact C.
  - intros b. destruct (S3 b) as (z & h & _ & E). refine (N_for _ (str3 b) 0 z true h (str3_req b) _ (Tn _ _ (str3_req b))). unfold msgs, full3. rewrite E. now left.
  - intros m q A. apply conn3_answers in A as (i & f & z & l & h & _ & I & -> & -> & _).
    assert (D : (exists b, i = str3 b) \/ forall b, i <> str3 b) by (destruct (Nat.eq_dec i 0) as [->|N1]; [left; now exists true|]; destruct (Nat.eq_dec i 4) as [->|N3]; [left; now exists false|]; right; intros []; assumption).
    destruct D as [(b & ->)|D]; [|rewrite (No _ D) in I; destruct I]. destruct (S3 b) as (z' & h' & _ & E). rewrite E in I. destruct I as [I|[]]. injection I as <- _ _ _. exists b. split; reflexivity.
  - discriminate.
  - discriminate.
  - intros b. destruct (S3 b) as (z & h & Lz & E). exists (claim3 false (str3 b) false (0, z, true, h)). split; [|split; [reflexivity|]; split; [unfold Some_unit; cbn; lia|reflexivity]]. refine (N_said _ false (str3 b) t [] _ (str3_req b) _ _); [symmetry; apply app_nil_r|]. unfold msgs. rewrite E. now left.
Qed.
Theorem sample3 : Sample (Conn3 conn3_) q3 m3.
Proof. apply sample3_of; [refine (conn3_core _ _ conn3_run both3_sound _ _); [apply promptb_right; vm_compute; reflexivity|apply in_turn; vm_compute; reflexivity]|apply in_turn; vm_compute; reflexivity|]. two3. Qed.
(** Stream 0 is reset, stream 4 goes on to its end ([TRVia3Ex.given_up]). *)
Theorem sample3_cut : Sample (Conn3 given_up) q3 m3.
Proof. apply sample3_of; [exact (proj1 reset3_fine)|apply in_turn; vm_compute; reflexivity|]. two3. Qed.
Lemma idle3 : Core (Conn3 []).
Proof. refine (conn3_core [] _ CR_here _ _ _); [intros w; split; [split; [reflexivity|intros [|? ?] ? ? ? ? ? E; discriminate E]|intros i x []]|intros w i [|? ?] ? E; discriminate E|apply in_turn; vm_compute; reflexivity]. Qed.

(** ** Nine *)
(** Both responses whole; or one of the two broken off, or not yet over. *)
Inductive course := Full | Cut.
Definition two_on (k : course) (v : version) : conn lim top v :=
  match v, k with
  | Http1, Full => On1 _ _ line1 | Http2, Full => On2 _ _ conn2_ (ex_intro _ _ conn2_run) | Http3, Full => On3 _ _ conn3_
  | Http1, Cut => On1 _ _ cut1 | Http2, Cut => On2 _ _ cut2 (ex_intro _ _ (proj1 cut2_run)) | Http3, Cut => On3 _ _ given_up
  end.
Definition none_on (v : version) : conn lim top v := match v with Http1 => On1 _ _ [] | Http2 => On2 _ _ [] (ex_intro _ _ (WR_here lim top)) | Http3 => On3 _ _ [] end.
Definition q_on (v : version) : bool -> @spot (line_of v) := match v with Http1 => q1 | Http2 => q2 | Http3 => q3 end.
Definition m_on (v : version) : bool -> @spot (line_of v) := match v with Http1 => m1 | Http2 => m2 | Http3 => m3 end.
Theorem sample_on k v : Sample (facts_of _ _ (two_on k v)) (q_on v) (m_on v). Proof. destruct k, v; [exact sample1|exact sample2|exact sample3|exact sample1_cut|exact sample2_cut|exact sample3_cut]. Qed.
Theorem none_core v : Core (facts_of _ _ (none_on v)). Proof. destruct v; [exact idle1|exact idle2|exact idle3]. Qed.
(** Two connections upstream, and no more is opened. *)
Section Courses.
Variables kd ku : course.   (* on the side of the client, and upstream: chosen apart *)
Definition ups_ (vu : version) (c : nat) : conn lim top vu := if c <? 2 then two_on ku vu else none_on vu.
Definition ran_ (vd vu : version) of_ from_ := all_ (facts_of _ _ (two_on kd vd)) (fun c => facts_of _ _ (ups_ vu c)) (q_on vd) (m_on vd) (q_on vu) (m_on vu) 2 of_ from_.
Definition in_step_ (vd vu : version) of_ from_ := In_step (facts_of _ _ (two_on kd vd)) (fun c => facts_of _ _ (ups_ vu c)) (sent_ (q_on vu) 2 of_) (given_ (m_on vd) (m_on vu) from_).
Theorem nine_routes vd vu of_ from_ : (forall b, fst (from_ b) < 2) ->
  (in_step_ vd vu of_ from_ <-> forall b, of_ (fst (from_ b)) (snd (from_ b)) = ClientRequest b) /\ (Core (ran_ vd vu of_ from_) <-> forall b, of_ (fst (from_ b)) (snd (from_ b)) = ClientRequest b).
Proof.
  intros L. refine (routes _ _ _ _ (talk_any _ _ _ (two_on kd vd)) (fun c => talk_any _ _ _ (ups_ vu c)) _ _ _ _ 2 (sample_on kd vd) _ _ of_ from_ L).
  - intros c Lc. unfold ups_. rewrite (proj2 (Nat.ltb_lt _ _) Lc). exact (sample_on ku vu).
  - intros c Lc. unfold ups_. rewrite (proj2 (Nat.ltb_ge _ _) Lc). exact (none_core vu).
Qed.
Theorem nine_fine vd vu : in_step_ vd vu one_line_ straight1 /\ in_step_ vd vu two_lines straight2 /\ Core (ran_ vd vu one_line_ straight1) /\ Core (ran_ vd vu two_lines straight2).
Proof. split; [|split; [|split]]; apply nine_routes; intros []; cbn; auto. Qed.
Lemma nine_out vd vu of_ from_ b : (forall b, fst (from_ b) < 2) -> of_ (fst (from_ b)) (snd (from_ b)) <> ClientRequest b -> ~ Core (ran_ vd vu of_ from_).
Proof. intros L N C. exact (N (proj1 (proj2 (nine_routes vd vu _ _ L)) C b)). Qed.
Theorem nine_bad vd vu : ~ Core (ran_ vd vu one_line_ crossed) /\ ~ Core (ran_ vd vu one_line_ doubled) /\ ~ Core (ran_ vd vu two_lines other_line) /\ ~ Core (ran_ vd vu two_lines not_asked).
Proof.
  split; [apply (nine_out _ _ _ _ true)|split; [apply (nine_out _ _ _ _ false)|split; apply (nine_out _ _ _ _ true)]]; first [intros []; cbn; lia|discriminate].
Qed.
End Courses.
