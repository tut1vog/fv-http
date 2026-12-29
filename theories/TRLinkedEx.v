From Stdlib Require Import String List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink HFXPairEx HFXOctets QACross XOneView TRJoint TRSync TRDown TRServe TRStory TRStoryEx TRMend QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRSurplusEx TRDownEx TRPairsEx TRWhole QAPairEx TRWholeEx TRCommon TRHop TRNumber TRStand TRAcross TROrigin TRActual TRFound TRCause TRCheck TRObserve TROnePlace TRLinked TRActualEx.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation F := (h1_front cl2 px).
Local Abbreviation stdd := (std px).
Local Abbreviation stdu := (std origin_idle).
(** The origin's own 408, and what the client gets of it. *)
Definition late_t : bytes := lines [B "HTTP/1.1 408 Request Timeout"; B "Connection: close"; B "Content-Length: 5"; []] ++ B "hello".
Definition late_r : response := mkResponse (1, 1) 408 (B "Request Timeout") [(B "Connection", B "close"); (B "Content-Length", B "5")] (B "hello") [].
Definition pass_t : bytes := lines [B "HTTP/1.1 408 Request Timeout"; B "Content-Length: 5"; []] ++ B "hello".
Definition pass_r : response := mkResponse (1, 1) 408 (B "Request Timeout") [(B "Content-Length", B "5")] (B "hello") [].
Definition late_g := mkRinst 0 0 late_r late_t 0. Definition pass_g := mkRinst 0 0 pass_r pass_t 0.
Definition late_h : HFGiven.shead := (1, 408, B "Request Timeout", rsp_fields late_r).
Lemma late_text : RspOctets rstrict (B "GET") late_t late_r CClose.
Proof. pose proof (resp_exec_sound rstrict false 200 (B "GET") late_t late_r [] CClose ltac:(vm_compute; reflexivity)) as R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. Qed.
Lemma pass_text : RspOctets rstrict (B "GET") pass_t pass_r CKeep.
Proof. pose proof (resp_exec_sound rstrict false 200 (B "GET") pass_t pass_r [] CKeep ltac:(vm_compute; reflexivity)) as R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. Qed.
Lemma pass_reads ro z : ClientSays ro EOpen (B "GET") (pass_t ++ z) (CRead pass_r z CKeep).
Proof. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (pass_text false) z)). Qed.
Definition hd_i := mkHand 1 0 0 qa (Arriving late_h).
Definition idler (m : bytes) : list (pev F) :=
  [@PDown F (XcStart 0 qa ga 0); @PDown F (XcWrite ga); @PDown F (XsArrive ga); @PDown F (XsTake 0 (Took qa) 0 (len ga) Reading false); @PHold F 0 (HFXProxy.Whole qa); @POpen F; @POpen F;
   @PSend F 1 (XcStart 0 qa ga 0) (Some 0); @PUp F 1 (XcWrite ga); @PUp F 1 (XsTake 0 (Idled m) 0 0 Halted true); @PUp F 1 (XsAnswer 0 [late_g] true); @PUp F 1 (XsWrite late_t); @PUp F 1 (XcArrive late_t);
   @PPick F hd_i; @PGive F (XsAnswer 0 [pass_g] false) [OfHand 0]; @PDown F (XsWrite pass_t); @PDown F (XcArrive pass_t); @PDown F (XcRead 0 pass_r 0 (len pass_t) true MSend)].
Ltac text_read r ::= match r with pass_r => constr:(pass_t) end.
Ltac yes ::= first [reflexivity | discriminate | left; reflexivity | exact fine_a | exact pass_text | intros z; exact (pass_reads _ z) | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
(** The tactics of [HFXPairEx], with this origin. *)
Ltac upo n e tac := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let l := eval cbn [firstn] in (firstn n u) in
  match eval cbn [skipn] in (skipn n u) with ?b0 :: ?m => let X := fresh "X" in let b' := eval vm_compute in (xapply e b0) in assert (X : XStep cx origin_idle b0 e b'); [tac|
    let R' := fresh "R" in pose proof (PR_step F G c d jfresh _ _ _ _ R (PS_up F G c d t b l b0 e b' m X eq_refl)) as R'; clear R X; cbn [app List.length] in R'] end end.
Lemma idler_run m : HFDuplex.AnswersFor [] m -> exists s, PRun eager cx origin_idle jfresh (idler m) s.
Proof.
  intros Am. let j := eval cbv in jfresh in assert (R : PRun eager cx origin_idle jfresh [] (mkPst (F := F) j [])) by exact (PR_here F eager cx origin_idle jfresh).
  down (XcStart 0 qa ga 0). down (XcWrite ga). down (XsArrive ga). down (XsTake 0 (Took qa) 0 (len ga) Reading false). hold 0 (HFXProxy.Whole qa). openst. openst.
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b [?b0; ?b1]) |- _ => let X := fresh "X" in let b' := eval vm_compute in (xapply (XcStart 0 qa ga 0) b1) in assert (X : XStep cx origin_idle b1 (XcStart 0 qa ga 0) b');
    [match b1 with (?k, ?s) => refine (x_start cx origin_idle k s qa _ _ _ _ _ _ _) end; yes|];
    let Y := fresh "Y" in assert (Y : MadeOf G t (Some 0) qa) by (eexists _, _; split; [vm_compute; reflexivity|reflexivity]);
    pose proof (PR_step F G c d jfresh _ _ _ _ R (PS_send F G c d t b [b0] b1 (XcStart 0 qa ga 0) b' [] (mkQinst 0 qa ga 0) (Some 0) X eq_refl Y)) as R'; clear R X Y; cbn [app List.length] in R' end.
  upo constr:(1) (XcWrite ga) ltac:(match goal with |- XStep ?c ?d (?k, ?s) (XcWrite ?v) _ => refine (x_write c d k s v _ _ _ _) end; yes).
  upo constr:(1) (XsTake 0 (Idled m) 0 0 Halted true) ltac:(idtac).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|repeat split; vm_compute; lia].
    split; [reflexivity|]. split; [exact (R1_idle _ _ _ [] m eq_refl)|]. exact (E_idle origin_idle EOpen [] m eq_refl I Am). }
  destruct (idle_framed [] m eq_refl Am) as [Nh Nc].
  assert (Wr : HFDuplex.Wrote m false [late_r] late_t false CClose).
  { apply (wrote_method (B "GET") m false false); [| |discriminate|exact (W_final _ _ _ _ _ late_text eq_refl ltac:(discriminate))]; destruct (refused_framing m 408 ltac:(cbn; tauto)) as [T N]; cbn [rsp_status late_r]; [rewrite T; reflexivity|rewrite N; vm_compute (no_body _ _); symmetry; destruct (bytes_eqb m s_HEAD) eqn:E; [apply bytes_eqb_eq in E; contradiction|reflexivity]]. }
  upo constr:(1) (XsAnswer 0 [late_g] true) ltac:(idtac).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|].
    - split; [reflexivity|]. split; [reflexivity|]. exists (Idled m), CClose. split; [reflexivity|]. split; [exists late_r, false; split; [reflexivity|]; split; [reflexivity|exact Wr]|]. split; [discriminate|]. split; [auto|]. split; [auto|]. split; [intros _ _; vm_compute; reflexivity|]. split; [discriminate|discriminate].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Idled m). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ Wr) as (us & C & E). pose proof (cut_len _ _ _ C) as L. destruct us as [|u [|]]; try discriminate L. cbn in E. rewrite app_nil_r in E. subst u. exact C. }
  upo constr:(1) (XsWrite late_t) ltac:(idtac).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|exists []; reflexivity]. split; [exists []; reflexivity|auto]. }
  upo constr:(1) (XcArrive late_t) ltac:(match goal with |- XStep ?c ?d (?k, ?s) (XcArrive ?v) _ => refine (x_arrive c d k s v _ _ _) end; yes).
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => assert (R' : PRun G c d jfresh (t ++ [@PPick F hd_i]) (mkPst (F := F) b u)) end.
  { refine (PR_step F _ _ _ jfresh _ _ _ _ ltac:(eassumption) (PS_pick F _ _ _ _ _ _ hd_i _)). eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|]. split; [discriminate|]. do 2 (split; [vm_compute; reflexivity|]).
    pose proof (resp_exec_sound rlenient false 200 (B "GET") late_t late_r [] CClose ltac:(vm_compute; reflexivity)) as W. exact (rsp_part_less _ _ _ [] _ (HFGiven.rsp_part_whole _ _ _ _ _ _ W)). }
  match goal with R' : PRun _ _ _ _ (_ ++ [PPick _]) _, R : _ |- _ => clear R end.
  give (XsAnswer 0 [pass_g] false) [OfHand 0].
  { constructor; [|constructor]. exists hd_i. split; [vm_compute; reflexivity|]. exists late_h. reflexivity. }
  down (XsWrite pass_t). down (XcArrive pass_t). down (XcRead 0 pass_r 0 (len pass_t) true MSend). match goal with R : PRun _ _ _ _ _ ?s |- _ => exists s; exact R end.
Qed.

(** The last step of the origin's own message is a request's answer. *)
Theorem idle_passed : exists m s, Pair stdd stdu cl2 px cx origin_idle eager (idler m) s /\ Core (Actual cl2 px (idler m)) /\ ~ Known (Actual cl2 px (idler m)) /\ ~ InStep cl2 px (idler m) /\
  Actual cl2 px (idler m) (Answers (down_at false 0) (down_at true 0)) /\ Actual cl2 px (idler m) (Relays (down_at false 0) (up_at 1 false 0)) /\ Actual cl2 px (idler m) (Stray (up_at 1 false 0)).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am). exists m. destruct (idler_run m Am) as (s & R). apply qa_pair_std in R. exists s. split; [exact R|].
  assert (Pg : Framed late_g) by (exists (B "GET"), CClose; exact late_text). 
  assert (Fh : Fair_hops cl2 px (idler m)).
  { intros h. destruct h as [[|[|c]]|]; (split; [apply boundaryb_iff; vm_compute; reflexivity|]); (split; [apply hopb_right; vm_compute; reflexivity|]); (apply endsb_right; [vm_compute; reflexivity|intros g I_; vm_compute in I_; first [contradiction|destruct I_ as [<-|[]]; apply Nat.ltb_lt; vm_compute; reflexivity]]). }
  assert (Fl : FinalTo cl2 px (idler m)).
  { intros x src h w g l s0 Be H _ Ig _. pose proof (proj2 (began_put _ _ _ _ _ Be)) as I_. vm_compute in I_. destruct I_ as [I_|[]]. injection I_ as <- <-. vm_compute in H. injection H as <-. vm_compute in Ig. destruct Ig as [Ig|[]]. now injection Ig. }
  assert (C : Core (Actual cl2 px (idler m))).
  { apply (core_unrooted _ _ _ _ _ _ _ (solid_std _) (solid_std _) _ _ R Fh Fl). intros x src h Be H (a & n & L). pose proof (proj2 (began_put _ _ _ _ _ Be)) as I_. vm_compute in I_. destruct I_ as [I_|[]]. injection I_ as <- <-. vm_compute in H. injection H as <-. vm_compute in L. discriminate L. }
  assert (A : Actual cl2 px (idler m) (Answers (down_at false 0) (down_at true 0))) by (refine (J_answers _ _ None (false, 0) (true, 0) (W_for _ pass_g true false 0 (len ga) _ _)); [vm_compute; now left|vm_compute; reflexivity]).
  assert (B : Actual cl2 px (idler m) (Relays (down_at false 0) (up_at 1 false 0))).
  { apply J_relays. refine (A_rsp cl2 px (idler m) pass_g (OfHand 0) hd_i _ eq_refl). exists (firstn 15 (idler m)), pass_t, (skipn 16 (idler m)). split; [reflexivity|]. split; [vm_compute; now left|vm_compute; lia]. }
  assert (S : Actual cl2 px (idler m) (Stray (up_at 1 false 0))) by (refine (J_stray _ _ (Some 1) (false, 0) (W_none _ late_g true false _ _)); [vm_compute; now left|vm_compute; reflexivity]).
  assert (St : forall c, Straight_ (up_ev (F := F) c (idler m))) by (intros [|[|c]]; vm_compute; reflexivity).
  assert (N : ~ Known (Actual cl2 px (idler m))) by (intros K; exact (proj1 (rooted_known _ _ _ _ _ _ _ (solid_std _) (solid_std _) _ _ R St C) K _ _ _ A B S)).
  split; [exact C|]. split; [exact N|]. split; [|auto]. intros I. exact (N (instep_known _ _ _ _ _ _ _ (solid_std _) (solid_std _) (stops_std _) _ _ R St I)).
Qed.
