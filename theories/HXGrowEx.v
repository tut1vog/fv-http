(** * HFX128 (file HXGrowEx): one unfinished response, and what may follow

    All by HF's own rules ([HXReply.ghf]).  A client asks; the server has
    begun a 200 with three octets of content, and has written the head and
    the first of them, and the client has them ([half]).

    - [open_to_all]: for every two octets [v] this execution goes on to one
      in which the content ends with [v], and the client reads just that
      response as the last one for its request;
    - [or_given_up]: it goes on, too, to one in which the server gives up
      and closes; and then the client never has the whole;
    - [not_at_once]: no execution in which responses are given at once,
      with something left to write, goes on to two of them.

    [close_alike]: of a response that ends with the connection the two are
    the same on the connection, and only the server's own event says which
    it was. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole H1Ser HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QARecv HXWrite HXReply HXPledge HXFinal HXGrow HXGrowStd HXGrowFact.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Steps.
Variables (c : ccfg) (d : scfg).
Local Abbreviation run := (IRun hstd (ghf c d) c d).
Lemma i_ev t b x e b' : run t (mkIst b x) -> XStep c d b e b' -> is_early e = false -> Goes x (HX e) -> run (t ++ [IEv (HX e)]) (mkIst b' x).
Proof.
  intros R X N G. econstructor; [exact R|]. constructor; [exact G|]. split; [exact N|]. apply gstep_std, rstep_write, rstep_std. refine (proj2 (step_std _ _ _ _ _ _) X).
  destruct (grown_sides _ _ _ _ _ _ R ToServer) as (_ & _ & E). apply (f_equal (@List.length _)) in E. rewrite length_skipn in E. cbn in E. unfold Kept. lia.
Qed.
End Steps.

Definition g0 : rules := ghf cl2 origin2.
Local Abbreviation run := (IRun hstd g0 cl2 origin2).
Definition head3 : bytes := firstn (len ok3 - 3) ok3.
Definition first1 : bytes := firstn 1 (rsp_body ok3_r).
Definition rest2 : bytes := skipn 1 (rsp_body ok3_r).
Definition op3 : opening := mkOpening 0 0 0 (At (Took qa)) (mkSgiven [] false (1 = 1)) (with_body ok3_r []) head3 (FLen 3) false [].
Definition asks : list iev := map (fun e => IEv (HX e)) [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Reading false].
Definition half (op : opening) : list iev := asks ++ [IStart op; IAppend (0, 0) first1; IEv (HX (XsWrite (head3 ++ first1))); IEv (HX (XcArrive (head3 ++ first1)))].

Ltac ie e := match goal with R : IRun _ _ _ _ ?t (mkIst ?b ?x) |- _ => let X := fresh "X" in ev X cl2 origin2 b e; match type of X with XStep _ _ _ _ ?b' =>
  let R' := fresh "R" in pose proof (i_ev cl2 origin2 t b x e b' R X eq_refl ltac:(first [exact I|split; reflexivity|reflexivity])) as R'; clear R X; cbn [app] in R' end end.
Lemma op3_abc : Completes g0 op3 (rsp_body ok3_r).
Proof.
  split; [reflexivity|]. change (sr_answer (sstd origin2) (mkSgiven [] false (1 = 1)) (Took qa) [(ok3_r, ok3)] false). cbn. split; [exact (Cut_cons _ _ _ _ _ _ ok3_text (Cut_nil _))|]. exists CKeep.
  split; [exists false; apply W_final; [exact ok3_text|reflexivity|intros X; discriminate X]|]. split; [discriminate|]. split; [discriminate|]. split; [discriminate|]. split; [intros _ X; discriminate X|]. split; [intros X; discriminate X|discriminate].
Qed.
Theorem op3_any u : len u = 3 -> Completes g0 op3 u.
Proof. intros L. exact (any_length g0 origin2 eq_refl eq_refl op3 3 (rsp_body ok3_r) u eq_refl eq_refl L op3_abc). Qed.
Definition k_half : cconn := mkCconn (head3 ++ first1) (head3 ++ first1) EOpen [qa] [qa] [] ga [] MSend.
Definition s_half : sconn := mkSconn ga [] EOpen [Took qa] Reading false 0 [] (head3 ++ first1) [] WOpen [].
Theorem half_run : run (half op3) (mkIst (k_half, s_half) (Open (grown op3 first1))).
Proof.
  let j := eval cbv in jfresh in assert (R : run [] (mkIst j Idle)) by exact (IR_here hstd g0 cl2 origin2).
  ie (XcStart 0 qa ga 0). ie (XcWrite ga). ie (XsArrive ga). ie (XsTake 0 (Took qa) 0 (len ga) Reading false).
  match goal with R : IRun _ _ _ _ ?t (mkIst (?k, ?s) _) |- _ => assert (R1 : run (t ++ [IStart op3]) (mkIst (k, begin op3 s) (Open op3))) by (econstructor; [exact R|]; apply (IS_start _ _ _ _ k s op3 (rsp_body ok3_r)); [split; reflexivity|exact op3_abc]); clear R; rename R1 into R end.
  match goal with R : IRun _ _ _ _ ?t (mkIst (?k, ?s) _) |- _ => assert (R1 : run (t ++ [IAppend (op_key op3) first1]) (mkIst (k, more first1 s) (Open (grown op3 first1)))) by (econstructor; [exact R|]; apply (IS_append _ _ _ _ k s op3 first1 rest2); apply completes_split; exact op3_abc); clear R; rename R1 into R end.
  match type of R with IRun _ _ _ _ ?t (mkIst ?b ?x) => let b' := eval vm_compute in b in change (run t (mkIst b' x)) in R end. cbn [app] in R.
  let u := eval vm_compute in (head3 ++ first1) in (ie (XsWrite u); ie (XcArrive u)).
  match goal with R : IRun _ _ _ _ ?t (mkIst ?b _) |- _ => replace (half op3) with t by (vm_compute; reflexivity); replace (k_half, s_half) with b by (vm_compute; reflexivity) end. exact R.
Qed.
Definition resp3 (v : bytes) : response := with_body ok3_r (first1 ++ v).
Definition finish3 (v : bytes) : list iev := [IAppend (0, 0) v; IFinish (grown (grown op3 first1) v); IEv (HX (XsWrite v)); IEv (HX (XcArrive v)); IEv (HX (XcRead 0 (resp3 v) 0 (len ok3) true MSend))].
Lemma resp3_text v : len v = 2 -> RspOctets rstrict (req_method qa) (head3 ++ first1 ++ v) (resp3 v) CKeep.
Proof.
  intros L. apply (length_swap rstrict _ ok3_r head3 (rsp_body ok3_r) (first1 ++ v) CKeep); [reflexivity|rewrite length_app, L; reflexivity|exact ok3_text].
Qed.
(** Whatever the rest is. *)
Theorem open_to_all v : len v = 2 -> exists b, run (half op3 ++ finish3 v) (mkIst b Idle) /\ outs ToClient (wire (half op3 ++ finish3 v)) = head3 ++ first1 ++ v /\ c_got (fst b) = [(0, resp3 v)] /\
  Client_final (wire (half op3 ++ finish3 v)) 0 /\ Grown_final (half op3 ++ finish3 v) 0.
Proof.
  intros L. assert (C : Completes g0 (grown op3 first1) (concat [v])) by (cbn [concat]; rewrite app_nil_r; apply completes_split, op3_any; rewrite length_app, L; reflexivity).
  destruct (all_futures _ _ _ _ _ _ _ _ [v] half_run C) as (s' & R & _ & O). cbn zeta in R. cbn [concat map app s_left s_half s_out] in R, O. rewrite app_nil_r in R, O.
  assert (Ln : len (head3 ++ first1 ++ v) = len ok3) by (rewrite !length_app, L; vm_compute; reflexivity).
  assert (X1 : XStep cl2 origin2 (k_half, s') (XcArrive v) (xapply (XcArrive v) (k_half, s'))).
  { apply x_arrive; [reflexivity|discriminate|]. cbn. rewrite O. exists []. now rewrite app_nil_r. }
  pose proof (i_ev _ _ _ _ _ _ _ R X1 eq_refl I) as R1. unfold xapply in R1. cbn [fst snd sapply] in R1. set (k1 := kapply (XcArrive v) k_half) in *.
  assert (I1 : c_in k1 = head3 ++ first1 ++ v) by (unfold k1, k_half; cbn [kapply c_in]; now rewrite <- app_assoc).
  assert (X2 : XStep cl2 origin2 (k1, s') (XcRead 0 (resp3 v) 0 (len ok3) true MSend) (xapply (XcRead 0 (resp3 v) 0 (len ok3) true MSend) (k1, s'))).
  { rewrite <- Ln. pose proof (x_read cl2 origin2 k1 s' qa [] (resp3 v) (head3 ++ first1 ++ v) []) as X. cbn zeta in X.
    replace (kpos k1) with 0 in X by (unfold kpos; rewrite I1; unfold k1, k_half; cbn [kapply c_all]; rewrite <- app_assoc; lia). apply X.
    - now left.
    - reflexivity.
    - now rewrite app_nil_r.
    - intros E. apply (f_equal (@List.length _)) in E. rewrite Ln in E. discriminate E.
    - apply Nat.le_refl.
    - reflexivity.
    - intros z. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (resp3_text v L false) z)).
    - unfold k1, k_half. cbn [kapply c_all]. rewrite O. exists []. now rewrite app_nil_r. }
  pose proof (i_ev _ _ _ _ _ _ _ R1 X2 eq_refl I) as R2. rewrite <- !app_assoc in R2. cbn [app] in R2. eexists. split; [exact R2|]. split; [|split; [reflexivity|]].
  - unfold finish3. rewrite wire_app. unfold outs. rewrite flat_map_app. replace (flat_map (put ToClient) (wire (half op3))) with (head3 ++ first1) by (vm_compute; reflexivity). rewrite <- app_assoc. do 2 f_equal. cbn. apply app_nil_r.
  - split; [unfold Client_final; rewrite wire_app, flat_map_app; apply in_or_app; right; now left|]. exists 0. rewrite flat_map_app. apply in_or_app. right. now left.
Qed.
Definition quit3 : list iev := [IAbort (grown op3 first1); IEv (HX XsShut); IEv (HX (XcEnd EFin))].
Theorem or_given_up : exists b, run (half op3 ++ quit3) (mkIst b (Stopped (grown op3 first1))) /\ s_write (snd b) = WShut /\ c_end (fst b) = EFin /\ outs ToClient (wire (half op3 ++ quit3)) = head3 ++ first1 /\
  ~ Grown_final (half op3 ++ quit3) 0 /\ forall t x, run (half op3 ++ quit3 ++ t) x -> len (outs ToClient (wire (half op3 ++ quit3 ++ t))) < len ok3.
Proof.
  assert (R0 : run (half op3 ++ [IAbort (grown op3 first1)]) (mkIst (k_half, s_half) (Stopped (grown op3 first1)))) by (econstructor; [exact half_run|]; constructor; vm_compute; lia).
  assert (X1 : XStep cl2 origin2 (k_half, s_half) XsShut (xapply XsShut (k_half, s_half))).
  { split; [|split; [reflexivity|exact I]]. split; [discriminate|]. split; [exists []; vm_compute; reflexivity|apply fin_same]. }
  pose proof (i_ev _ _ _ _ _ _ _ R0 X1 eq_refl eq_refl) as R1.
  assert (X2 : XStep cl2 origin2 (xapply XsShut (k_half, s_half)) (XcEnd EFin) (xapply (XcEnd EFin) (xapply XsShut (k_half, s_half)))).
  { split; [|split; [reflexivity|exact I]]. split; [split; [reflexivity|discriminate]|]. split; [exists []; vm_compute; reflexivity|]. intros _ _. split; [now left|vm_compute; reflexivity]. }
  pose proof (i_ev _ _ _ _ _ _ _ R1 X2 eq_refl eq_refl) as R2. rewrite <- !app_assoc in R2. cbn [app] in R2. eexists. split; [exact R2|]. split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - intros (o & N). vm_compute in N. exact N.
  - intros t x R. change (quit3 ++ t) with ([IAbort (grown op3 first1)] ++ (tl quit3 ++ t)) in R |- *. rewrite app_assoc in R |- *. pose proof (never_whole _ _ _ _ _ _ _ _ _ 3 R0 R eq_refl) as W.
    replace (len ok3) with (op_at (grown op3 first1) + len (op_head (grown op3 first1)) + 3) by (vm_compute; reflexivity). exact W.
Qed.
(** Given at once, only one of them can follow. *)
Theorem not_at_once v v' t t1 t2 b b1 b2 : len v = 2 -> firstn 1 v <> firstn 1 v' -> len v' = 2 -> outs ToClient (strip t) = head3 ++ first1 -> s_left (snd b) <> [] ->
  HRun hstd g0 cl2 origin2 t b -> HRun hstd g0 cl2 origin2 (t ++ t1) b1 -> HRun hstd g0 cl2 origin2 (t ++ t2) b2 ->
  outs ToClient (strip (t ++ t1)) = head3 ++ first1 ++ v -> outs ToClient (strip (t ++ t2)) = head3 ++ first1 ++ v' -> False.
Proof.
  intros L N L' O Lf R R1 R2 O1 O2. destruct v as [|x v]; [discriminate L|]. destruct v' as [|y v']; [discriminate L'|]. apply N. cbn.
  assert (K : forall z w, nth_error (head3 ++ first1 ++ z :: w) (len (head3 ++ first1)) = Some z) by (intros z w; rewrite app_assoc, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  rewrite (whole_fixed _ _ _ _ _ _ _ _ _ _ x y R Lf R1 R2); [reflexivity|rewrite O, O1; apply K|rewrite O, O2; apply K].
Qed.

(** ** Ended by the connection, any rules *)
Theorem close_alike hd g c d t b op : IRun hd g c d t (mkIst b (Open op)) -> op_frame op = FClose -> Completes g op [] ->
  (exists b1, IRun hd g c d (t ++ [IFinish op]) (mkIst b1 Idle)) /\ IRun hd g c d (t ++ [IAbort op]) (mkIst b (Stopped op)) /\ wire (t ++ [IFinish op]) = wire (t ++ [IAbort op]) /\ generated (t ++ [IFinish op]) = generated (t ++ [IAbort op]).
Proof.
  intros R F C. destruct b as [k s]. split; [eexists; exact (grow_end _ _ _ _ _ _ _ _ R C)|]. split; [econstructor; [exact R|]; constructor; now rewrite F|]. rewrite !wire_app. unfold generated. rewrite !flat_map_app. auto.
Qed.
