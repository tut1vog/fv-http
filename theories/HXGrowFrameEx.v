(** * HFX134 (file HXGrowFrameEx): a length, and then the connection closes

    All by HF's own rules ([HXReply.ghf]).  The response says
    [Connection: close] and [Content-Length: 3].

    - [closing_right], [closing_only]: its frame is [FLen 3] and no other,
      though the server closes after it;
    - [closing_run]: it is generated, written, read by the client as whole,
      and only then does the server shut its side and the client see the
      end;
    - [three_apart]: on the way there each of the three facts of
      [HXGrowFrame] holds before the next one does;
    - [mislabelled]: the same response begun as [FClose] is an execution of
      [HXGrow.IRun], and there the server may even give up what is all
      there; it is none of [HXGrowFrame.SRun]. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QARecv HXWrite HXReply HXPledge HXFinal HXGrow HXGrowStd HXGrowFact HXGrowEx HXGrowFrame.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation run := (IRun hstd g0 cl2 origin2).
Local Abbreviation srun := (SRun hstd g0 cl2 origin2).

Definition abc : bytes := B "abc".
Definition headc : bytes := lines [B "HTTP/1.1 200 OK"; B "Connection: close"; B "Content-Length: 3"; []].
Definition okc_r : response := mkResponse (1, 1) 200 (B "OK") [(B "Connection", B "close"); (B "Content-Length", B "3")] abc [].
Lemma okc_text : RspOctets rstrict (B "GET") (headc ++ abc) okc_r CClose.
Proof.
  assert (E : resp_exec rstrict false 200 (B "GET") (headc ++ abc) = Ok (okc_r, CClose) []) by (vm_compute; reflexivity). pose proof (resp_exec_sound _ _ _ _ _ _ _ _ E) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E' & W). rewrite app_nil_r in E'. subst u. exact W.
Qed.
Definition opc (f : frame) : opening := mkOpening 0 0 0 (At (Took qa)) (mkSgiven [] false (1 = 1)) (with_body okc_r []) headc f true [].
Theorem closing_right : Right (opc (FLen 3)).
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|]. repeat constructor. Qed.
Theorem closing_only f : Right (opc f) <-> f = FLen 3.
Proof. split; [intros R; exact (agree_one _ _ _ _ R closing_right)|intros ->; exact closing_right]. Qed.
Lemma opc_abc f : Fits f true abc -> Completes g0 (opc f) abc.
Proof.
  intros F. split; [exact F|]. change (sr_answer (sstd origin2) (mkSgiven [] false (1 = 1)) (Took qa) [(okc_r, headc ++ abc)] true). cbn [sr_answer sstd map fst snd g_pre concat pre_text app last]. rewrite app_nil_r. split; [exact (Cut_cons _ _ _ _ _ _ okc_text (Cut_nil _))|]. exists CClose.
  split; [exists false; apply W_final; [exact okc_text|reflexivity|intros X; discriminate X]|]. split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros _ _; vm_compute; reflexivity|]. split; [intros X; discriminate X|discriminate].
Qed.

(** The three stages, and the end. *)
Definition made3 (f : frame) : list iev := asks ++ [IStart (opc f); IAppend (0, 0) abc].
Definition done3 : list iev := made3 (FLen 3) ++ [IFinish (grown (opc (FLen 3)) abc)].
Definition out3 : list iev := done3 ++ [IEv (HX (XsWrite (headc ++ abc)))].
Definition here3 : list iev := out3 ++ [IEv (HX (XcArrive (headc ++ abc)))].
Definition closing : list iev := here3 ++ [IEv (HX (XcRead 0 okc_r 0 (len (headc ++ abc)) true MClosed)); IEv (HX XsShut); IEv (HX (XcEnd EFin))].
Definition s_gen : sconn := mkSconn ga [] EOpen [Took qa] Halted false 0 [] [] (headc ++ abc) WLast [].
Definition k_ask : cconn := mkCconn [] [] EOpen [qa] [qa] [] ga [] MSend.
Lemma made_run f : Fits f true abc -> run (made3 f) (mkIst (k_ask, s_gen) (Open (grown (opc f) abc))).
Proof.
  intros F. let j := eval cbv in jfresh in assert (R : run [] (mkIst j Idle)) by exact (IR_here hstd g0 cl2 origin2).
  ie (XcStart 0 qa ga 0). ie (XcWrite ga). ie (XsArrive ga). ie (XsTake 0 (Took qa) 0 (len ga) Reading false).
  match goal with R : IRun _ _ _ _ ?t (mkIst (?k, ?s) _) |- _ => assert (R1 : run (t ++ [IStart (opc f)]) (mkIst (k, begin (opc f) s) (Open (opc f)))) by (econstructor; [exact R|]; apply (IS_start _ _ _ _ k s (opc f) abc); [split; reflexivity|exact (opc_abc f F)]); clear R; rename R1 into R end.
  match goal with R : IRun _ _ _ _ ?t (mkIst (?k, ?s) _) |- _ => assert (R1 : run (t ++ [IAppend (op_key (opc f)) abc]) (mkIst (k, more abc s) (Open (grown (opc f) abc)))) by (econstructor; [exact R|]; apply (IS_append _ _ _ _ k s (opc f) abc []); apply completes_split; rewrite app_nil_r; exact (opc_abc f F)); clear R; rename R1 into R end.
  match type of R with IRun _ _ _ _ ?t (mkIst (?k, ?s) ?x) => replace (made3 f) with t by (vm_compute; reflexivity); replace k_ask with k by (vm_compute; reflexivity); replace s_gen with s by (vm_compute; reflexivity) end. exact R.
Qed.
Lemma done_run : exists s, run done3 (mkIst (k_ask, s) Idle) /\ s = fill (grown (opc (FLen 3)) abc) [] s_gen.
Proof. eexists. split; [|reflexivity]. apply grow_end; [exact (made_run (FLen 3) eq_refl)|]. apply completes_split. rewrite app_nil_r. now apply opc_abc. Qed.
Theorem closing_run : exists b1 b2, srun here3 b1 /\ srun closing b2 /\ c_got (fst (i_two b2)) = [(0, okc_r)] /\ s_write (snd (i_two b1)) = WLast /\ c_end (fst (i_two b1)) = EOpen /\
  s_write (snd (i_two b2)) = WShut /\ c_end (fst (i_two b2)) = EFin.
Proof.
  destruct done_run as (s & R & E). vm_compute in E. subst s.
  match type of R with IRun _ _ _ _ ?t (mkIst (?k, ?s) ?x) => let k' := eval vm_compute in k in change (run t (mkIst (k', s) x)) in R end.
  let u := eval vm_compute in (headc ++ abc) in set (u0 := u) in *.
  match type of R with IRun _ _ _ _ _ (mkIst (?k, ?s) _) => assert (X1 : XStep cl2 origin2 (k, s) (XsWrite u0) (xapply (XsWrite u0) (k, s))) end.
  { split; [|split; [reflexivity|exists []; vm_compute; reflexivity]]. split; [split; [exists []; vm_compute; reflexivity|auto]|]. split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]. }
  pose proof (i_ev _ _ _ _ _ _ _ R X1 eq_refl I) as R1. clear R X1.
  match type of R1 with IRun _ _ _ _ ?t (mkIst ?b ?x) => let b' := eval vm_compute in b in change (run t (mkIst b' x)) in R1 end.
  match type of R1 with IRun _ _ _ _ _ (mkIst (?k, ?s) _) => assert (X2 : XStep cl2 origin2 (k, s) (XcArrive u0) (xapply (XcArrive u0) (k, s))) by (apply x_arrive; [reflexivity|discriminate|exists []; vm_compute; reflexivity]) end.
  pose proof (i_ev _ _ _ _ _ _ _ R1 X2 eq_refl I) as R2. clear R1 X2.
  match type of R2 with IRun _ _ _ _ ?t (mkIst ?b ?x) => let b' := eval vm_compute in b in change (run t (mkIst b' x)) in R2 end.
  match type of R2 with IRun _ _ _ _ _ (mkIst (?k, ?s) _) => let e := constr:(XcRead 0 okc_r 0 (len (headc ++ abc)) true MClosed) in assert (X3 : XStep cl2 origin2 (k, s) e (xapply e (k, s))) end.
  { split; [|split; [reflexivity|]].
    - split; [|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]. split; [left; reflexivity|]. exists qa, [], CClose. split; [reflexivity|]. split; [|split; vm_compute; reflexivity].
      match goal with |- ClientSays _ _ _ ?x (CRead _ ?z _) => replace x with ((headc ++ abc) ++ []) by (vm_compute; reflexivity); replace z with (@nil byte) by (vm_compute; reflexivity) end.
      apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (okc_text false) [])).
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists qa, []. split; vm_compute; reflexivity. }
  pose proof (i_ev _ _ _ _ _ _ _ R2 X3 eq_refl I) as R3. clear X3.
  match type of R3 with IRun _ _ _ _ ?t (mkIst ?b ?x) => let b' := eval vm_compute in b in change (run t (mkIst b' x)) in R3 end.
  match type of R3 with IRun _ _ _ _ _ (mkIst (?k, ?s) _) => assert (X4 : XStep cl2 origin2 (k, s) XsShut (xapply XsShut (k, s))) end.
  { split; [|split; [reflexivity|exact I]]. split; [discriminate|]. split; [exists []; vm_compute; reflexivity|apply fin_same]. }
  pose proof (i_ev _ _ _ _ _ _ _ R3 X4 eq_refl I) as R4. clear R3 X4.
  match type of R4 with IRun _ _ _ _ ?t (mkIst ?b ?x) => let b' := eval vm_compute in b in change (run t (mkIst b' x)) in R4 end.
  match type of R4 with IRun _ _ _ _ _ (mkIst (?k, ?s) _) => assert (X5 : XStep cl2 origin2 (k, s) (XcEnd EFin) (xapply (XcEnd EFin) (k, s))) end.
  { split; [|split; [reflexivity|exact I]]. split; [split; [reflexivity|discriminate]|]. split; [exists []; vm_compute; reflexivity|]. intros _ _. split; [now left|vm_compute; reflexivity]. }
  pose proof (i_ev _ _ _ _ _ _ _ R4 X5 eq_refl I) as R5. clear R4 X5.
  assert (F : forall t x, run t x -> flat_map starts t = [opc (FLen 3)] -> srun t x) by (intros t x R Q; split; [exact R|rewrite Q; constructor; [exact closing_right|constructor]]).
  rewrite <- !app_assoc in R5. cbn [app] in R5. eexists _, _. split; [apply F; [exact R2|vm_compute; reflexivity]|]. split; [apply F; [unfold closing, here3, out3; rewrite <- !app_assoc; cbn [app]; exact R5|vm_compute; reflexivity]|]. repeat split; vm_compute; reflexivity.
Qed.
Theorem three_apart : let op := opc (FLen 3) in let o := grown op abc in
  (Grown_final done3 0 /\ ~ Written_out done3 o) /\ (Written_out out3 o /\ ~ Seen_end out3 op) /\ (Seen_end here3 op /\ ~ In (XcEnd EFin) (wire here3)) /\ In (XcEnd EFin) (wire closing).
Proof.
  cbn zeta. split; [|split; [|split]].
  - split; [exists 0; vm_compute; auto|]. intros (_ & L). revert L. vm_compute. lia.
  - split; [split; [unfold out3, done3; apply in_or_app; left; apply in_or_app; right; now left|vm_compute; lia]|]. vm_compute. lia.
  - split; [vm_compute; lia|]. vm_compute. intuition discriminate.
  - vm_compute. auto 20.
Qed.

(** Begun as one that ends with the connection. *)
Theorem mislabelled : let op := opc FClose in let o := grown op abc in ~ Right op /\ (exists b, run (made3 FClose ++ [IFinish o]) (mkIst b Idle)) /\ (exists b, run (made3 FClose ++ [IAbort o]) (mkIst b (Stopped o))) /\
  op_text o = headc ++ abc /\ forall t x, ~ srun (made3 FClose ++ t) x.
Proof.
  cbn zeta. assert (N : ~ Right (opc FClose)) by (intros R; apply closing_only in R; discriminate R). pose proof (made_run FClose eq_refl) as R. split; [exact N|]. split; [|split; [|split; [reflexivity|]]].
  - eexists. apply grow_end; [exact R|]. apply completes_split. rewrite app_nil_r. now apply opc_abc.
  - eexists. econstructor; [exact R|]. constructor. exact I.
  - intros t x S. apply N. apply (right_start _ _ _ _ _ _ _ S). unfold made3. rewrite <- app_assoc. apply in_or_app. right. now left.
Qed.
(** With the frame it has, what is all there is not given up. *)
Theorem whole_not_quit b : ~ run (made3 (FLen 3) ++ [IAbort (grown (opc (FLen 3)) abc)]) b.
Proof. intros R. pose proof (ends_fit _ _ _ _ _ (IAbort (grown (opc (FLen 3)) abc)) [] _ _ R eq_refl) as S. vm_compute in S. lia. Qed.
