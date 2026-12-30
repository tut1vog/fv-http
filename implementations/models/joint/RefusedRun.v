(** * DELTA57: the origin's refusal of a proxy's request is reached

    One execution of the proxy and the refusing origin, in which the client
    sends [RefusedLong.creq] once:

    - [Ready]: the proxy has read the request whole and written its own whole;
      the origin has 8192 octets of a line of 8193, and refuses;
    - [Relayed]: the origin has given its page, read what was left and closed
      without looking; the proxy has read the page, whole, for its request 0
      and has given its client a response with the same status and body.
    - [refused_walk], [refused_run], [refused_history]: both are reached, the
      second behind the first in one history, and the client's request is one of the
      domain of the joint theorems ([Reach]).  So "the origin never refuses
      what the proxy sends" is false;
    - [refused_run_agrees]: the theorem of [RefusedReads] applies to it.
    The two programs do not disagree about where a message ends here.  They
    disagree about whether a line is too long, and the connection is closed.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require HFMethod.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer FwdSer Pair.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose Hist.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse NgxRefuseNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyNormal NgxProxyVersions.
From DMNginx Require NgxEnds NgxInst.
From DMJoint Require RoleRun NgxReadsAs ReqMade ReqAgree RespAgree PairRun Refused RefusedReads.
From DMJoint Require Import RefusedLong.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module NE := DMNginx.NgxEnds.
Module RF := DMJoint.Refused.
Module RP := DMJoint.RespAgree.
Module RQ := DMJoint.ReqAgree.


Definition once (c _ x : bytes) : Prop := c = [] /\ x = zoct creq.
Local Abbreviation PX := (X.nginx_proxy cdw (ReqLineStep.zs hostb)).
Local Abbreviation ORG := (RF.refusing_origin cdw).
Local Abbreviation J := (@Joint PX ORG).
Local Abbreviation J_ty := (joint PX ORG).
Local Abbreviation Step := (jo_step PX ORG once).
(** Execution, from any set of states that is closed under steps: the
    reachable ones, and those behind a given one. *)
Section WALK.
Variable Run : J_ty -> Prop.
Hypothesis on_step : forall j j', Run j -> Step j j' -> Run j'.
Lemma r_px c p p' r o : Run (J c p r o) -> X.pstep cdw (ReqLineStep.zs hostb) p p' -> covers_down (X.p_n p') c -> X.up_covers p' (s_wire o) -> Run (J c p' r o).
Proof. intros R S C U. apply (on_step _ _ R). exact (JoProxy PX ORG once c p r o p' S C U). Qed.
Lemma r_net c p r x o : Run (J c p r o) -> starts (r ++ x) (X.up_gives p) -> Run (J c p (r ++ x) o).
Proof. intros R S. apply (on_step _ _ R). exact (JoNet PX ORG once c p r o x S). Qed.
Lemma r_wide c p r a b : Run (J c p r a) -> NgxRefuse.wide cdw (RP.sized_step cdw) a b -> covers_down b r -> Run (J c p r b).
Proof. intros R S C. apply (on_step _ _ R). exact (JoOrigin PX ORG once c p r a b S C). Qed.
Lemma r_or c p r a b : Run (J c p r a) -> side cdw a b -> (forall o, s_cur b = Some o -> PairRun.Fine (o_c o)) -> covers_down b r -> Run (J c p r b).
Proof. intros R S F C. exact (r_wide _ _ _ _ _ R (WBase _ _ _ _ (RP.ZSide _ _ _ S (PairRun.small_fine _ F))) C). Qed.
Lemma r_sides c a b cs t sr r o : Run (J c (X.P a cs t sr) r o) -> sides cdw a b -> covers_down b c -> X.up_covers (X.P a cs t sr) (s_wire o) -> Run (J c (X.P b cs t sr) r o).
Proof. intros R S C U. induction S as [|b d _ IH S]; [exact R|]. eapply r_px; [exact (IH (PairRun.covers_less _ _ _ _ S C))|exact (X.PSide _ _ _ _ _ _ _ S)|exact C|exact U]. Qed.
Lemma r_quiet c p r a b lf sn rs mo kp bg at0 tb nx out g w t ls E F : quiet PairRun.QuickF a b -> let n := fun x => N (Some (Obj x false lf sn rs mo kp bg at0 tb)) nx out false g w t c0 ls E F in
  Run (J c p r (n a)) -> covers_down (n a) r -> Run (J c p r (n b)).
Proof.
  intros Q n. unfold n. clear n. induction Q as [s|s s' s'' S (P & Fi) G Q IH]; intros R C; [exact R|]. apply IH; [|exact C]. eapply r_or; [exact R| |intros o [= <-]; exact Fi|exact C].
  pose proof (NRead cdw s s' lf sn rs mo kp bg at0 tb nx out g w t c0 ls E F [] S P ltac:(rewrite app_nil_r; exact G) eq_refl) as Y. rewrite app_nil_r in Y. exact Y.
Qed.
End WALK.
Local Abbreviation Run := (jo_run PX ORG once []).
Inductive Later (j : J_ty) : J_ty -> Prop := La0 : Later j j | LaS j1 j2 : Later j j1 -> Step j1 j2 -> Later j j2.
Lemma run_on j j' : Run j -> Step j j' -> Run j'. Proof. exact (JoStep PX ORG once [] j j'). Qed.
Lemma later_run j j' : Run j -> Later j j' -> Run j'. Proof. intros R L. induction L as [|j1 j2 _ IH X]; [exact R|exact (run_on _ _ IH X)]. Qed.

(** ** The page, on its way *)
Definition epage : bytes := Eval vm_compute in refusal false false (refuser 400).
Definition eback : list Z := Eval vm_compute in octz epage.
Definition ehead : X.uhead := Eval vm_compute in match X.read_head eback with Some h => h | None => X.Uh 0 [] 0 [] 0 end.
Lemma ehead_ok : X.read_head eback = Some ehead /\ X.uh_code ehead = 400%Z /\ X.decide_head ehead = Some (X.Deci (Some 2%Z) false true) /\ List.length eback = X.uh_len ehead + 2. Proof. vm_compute. auto. Qed.
Definition ptext : bytes := Eval vm_compute in resp_text XV.get (Resp 400 [x4e; x6f] [] [] true [] page).
Definition pdown : bytes := Eval vm_compute in firstn (List.length ptext - 2) ptext.
Lemma pdown_ok : X.down_head ehead [] [(n_length, [x32])] [] [] true = pdown /\ pdown ++ page = ptext /\ skipn (X.uh_len ehead) eback = octz page. Proof. vm_compute. auto. Qed.
Definition rest : bytes := skipn (List.length some) up.
Lemma some_rest : some ++ rest = up. Proof. apply firstn_skipn. Qed.

(** Before: the proxy has read the request and written its own whole; the
    origin has 8192 octets of a line of 8193, and refuses it. *)
Record Ready (j : J_ty) : Prop := {
  ry_read : s_got (X.p_n (jo_px j)) = creq /\ List.length (s_lives (X.p_n (jo_px j))) = 1; ry_wrote : X.up_gives (jo_px j) = up;
  ry_refuses : exists o s2, s_cur (jo_or j) = Some o /\ refuses cdw (o_c o) s2 400 false false /\ exists w, c_ph s2 = PEnd (EEarly w CutCap) }.
(** After: the origin has given the page and closed; the proxy has read it for
    its request 0 and given its client the same page. *)
Record Relayed (j : J_ty) : Prop := {
  re_got : s_got (jo_or j) = octz some /\ jo_net j = up /\ s_lives (jo_or j) = [] /\ s_shut (jo_or j) = true;
  re_page : s_resp (jo_or j) = [OutEv 0 true epage Whole] /\ s_wire (jo_or j) = epage;
  re_read : exists u, X.p_cs (jo_px j) = [u] /\ X.u_rd u = [X.Rd 0 (Some (List.length epage)) true 0] /\ X.u_open u = false;
  re_down : s_resp (X.p_n (jo_px j)) = [OutEv 0 true ptext Whole] /\ s_wire (X.p_n (jo_px j)) = ptext /\ X.p_src (jo_px j) = [(0, Some (0, 0))] }.
Lemma long_ok n : field_ok ([x78], repeat x76 n) = true.
Proof.
  destruct (HFMethod.visible_value (repeat x76 n)) as (A & T); [apply Forall_forall; intros b I; apply repeat_spec in I as ->; vm_compute; reflexivity|]. unfold field_ok. cbn [fst snd]. rewrite A, T, (proj2 (bytes_eqb_eq _ _) eq_refl). vm_compute. reflexivity.
Qed.
Lemma sent_ok v : field_ok ([x78], v) = true -> ngx_fwd_ok hostb XV.get [x2f] [([x48; x6f; x73; x74], [x62; x61; x63; x6b; x65; x6e; x64]); ([x78], v)] = true.
Proof.
  intros H. unfold ngx_fwd_ok. assert (E : drop_names ngx_req_hidden [([x48; x6f; x73; x74], [x62; x61; x63; x6b; x65; x6e; x64]); ([x78], v)] = [([x78], v)]) by reflexivity. rewrite E. cbn [forallb]. rewrite H. vm_compute. reflexivity.
Qed.
Local Opaque some up.
Theorem refused_walk : exists j1 j2, Run j1 /\ Ready j1 /\ Later j1 j2 /\ Relayed j2 /\ RQ.Reach hostb (jo_px j2).
Proof.
  destruct proxy_reads as (m0 & s1 & R & Mt & Ln & Ut & Wh & Ls). cbv zeta in R. set (l := Life _ _ _ _ _) in R. set (o := Obj s1 true false false [] false true _ (Some m0) creq) in *. set (n1 := N (Some o) None [] false creq [] false kback [l] [] []) in *.
  destruct origin_declines as (h & q & ls & tr & s2 & Q & Rf & E2). cbv zeta in Q, Rf. set (sr := St (PHead h) q ls tr) in *.
  set (cl := zoct creq). assert (Gl : creq = octz cl) by (vm_compute; reflexivity). assert (C1 : forall x E w ou, covers_down (N x None ou false creq w false kback [l] E []) cl) by (intros; apply PairRun.cover_flat; [exact Gl|reflexivity]).
  set (uc := fun g w => X.Uc g 0 w true [X.Att 0 0 up] []). set (px := fun k u ph => X.P n1 [u] (Some (X.Tx 0 up k ph)) []).
  assert (Nu : up <> []) by (intros Eu; apply (f_equal (firstn 1)) in Eu; vm_compute in Eu; discriminate Eu).
  assert (R1 : Run (J cl (px (List.length up) (uc [] up) (X.THead 0 false)) some s0)).
  { assert (A : Run (J cl X.p0 [] s0)) by (eapply JoStep; [exact (JoInit PX ORG once [] X.p0 s0 eq_refl eq_refl (conj (ex_intro _ [] eq_refl) (Z.le_refl 0)))|exact (JoClient PX ORG once [] _ _ _ cl (conj eq_refl eq_refl))]).
    pose proof (r_sides _ run_on cl _ _ [] None [] [] s0 A R (C1 _ _ _ _) Logic.I) as A1.
    refine (r_net _ run_on _ _ [] some _ _ _); [|exists rest; exact (eq_sym some_rest)].
    eapply (r_px _ run_on); [eapply (r_px _ run_on); [eapply (r_px _ run_on); [exact A1| | |]| | |]| | |].
    - eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact Ut].
    - apply C1.
    - exact Logic.I.
    - apply X.PConnect.
    - apply C1.
    - split; [exists []; reflexivity|constructor].
    - exact (X.PWrite cdw (ReqLineStep.zs hostb) n1 [uc [] []] [] 0 up 0 (X.THead 0 false) 0 (uc [] []) up eq_refl eq_refl eq_refl Nu (starts_refl up)).
    - apply C1.
    - split; [exists []; reflexivity|constructor]. }
  set (no := fun s => N (Some (Obj s false true false [] false false ostart None (octz some))) None [] false (octz some) [] false c0 [] [] []).
  assert (Co : forall x out w k E, covers_down (N x None out false (octz some) w false k [] E []) some) by (intros; apply PairRun.cover_flat; [reflexivity|reflexivity]).
  assert (R2 : Run (J cl (px (List.length up) (uc [] up) (X.THead 0 false)) some (no sr))).
  { apply (r_quiet _ run_on _ _ _ ostart sr true false [] false false ostart None (octz some) None [] (octz some) [] false [] [] [] Q); [|apply Co].
    eapply (r_or _ run_on); [exact R1| |intros ? [= <-]; exact Logic.I|apply Co]. refine (NNew cdw None [] [] [] false c0 [] [] [] _ (octz some) _ eq_refl). apply (StFirst cdw SI.new_request); [reflexivity|]. repeat split. }
  clear R1. set (Jr := J cl (px (List.length up) (uc [] up) (X.THead 0 false)) some (no sr)) in *. exists Jr. pose proof R2 as Rr. clear R2. pose proof (La0 Jr) as R2. unfold Jr at 2 in R2. set (E1 := [OutEv 0 true epage Whole]).
  set (ob := Obj s2 false true true [] false false ostart None (octz some)). assert (Fi : PairRun.Fine s2) by (unfold PairRun.Fine; rewrite E2; exact Logic.I). assert (Ne : epage <> []) by discriminate.
  set (k2 := lingers (final kr false (k_open kr))). set (fr := Z.of_nat (List.length some)). set (F2 := [Lost fr (Z.of_nat (List.length up))]).
  assert (Lr : List.length some < List.length up) by (apply Nat.ltb_lt; vm_compute; reflexivity).
  assert (Lg : List.length (octz some) = List.length some) by (unfold octz; apply length_map).
  set (nz := N (Some ob) None [] true (octz some) epage false k2 [] E1 (F2 ++ [Closed])).
  assert (Rd : forall F, lost F = 0%Z -> forall b, covers_down (N (Some ob) None [] b (octz some) epage false k2 [] E1 (F2 ++ F)) up).
  { intros F Lf b. split; [exists (octz rest); cbn [s_got]; rewrite <- some_rest at 1; unfold octz; apply map_app|]. unfold read_to. cbn [s_got s_octs]. rewrite PairRun.lost_app, Lf, Lg. unfold F2, fr. cbn. lia. }
  assert (R3 : Later Jr (J cl (px (List.length up) (uc [] up) (X.THead 0 false)) up nz)).
  { assert (A : Later Jr (J cl (px (List.length up) (uc [] up) (X.THead 0 false)) some (N (Some ob) None [] false (octz some) epage false k2 [] E1 []))).
    { set (m := fun ou w k => N (Some ob) None ou false (octz some) w false k [] E1 []). assert (Fm : forall ou w k o1, s_cur (m ou w k) = Some o1 -> PairRun.Fine (o_c o1)) by (intros ou w k o1 [= <-]; exact Fi).
      refine (r_or _ (LaS Jr) _ _ _ (m [] epage (final kr false (k_open kr))) (m [] epage k2) _ (NLinger cdw ob None [] (octz some) epage false (final kr false (k_open kr)) [] E1 [] eq_refl) (Fm _ _ _) (Co _ _ _ _ _)).
      refine (r_or _ (LaS Jr) _ _ _ (m [] epage kr) _ _ (NFinResp cdw s2 false true false ostart None (octz some) None (octz some) epage false kr [] E1 [] eq_refl ltac:(discriminate) ltac:(discriminate)) (Fm _ _ _) (Co _ _ _ _ _)).
      refine (r_or _ (LaS Jr) _ _ _ (m epage [] kr) _ _ (NSend cdw ob None epage [] (octz some) [] false kr [] E1 [] Ne) (Fm _ _ _) (Co _ _ _ _ _)).
      refine (r_wide _ (LaS Jr) _ _ _ _ _ R2 (WLast _ _ _ _ _) (Co _ _ _ _ _)).
      exact (LRefuse cdw _ _ _ _ _ false ostart None (octz some) None [] (octz some) [] false [] [] [] epage [] (refuser 400) Rf (refuser_ok 400 ltac:(lia)) eq_refl ltac:(cbn; lia) eq_refl eq_refl Ne). }
    assert (A2 : Later Jr (J cl (px (List.length up) (uc [] up) (X.THead 0 false)) up (N (Some ob) None [] false (octz some) epage false k2 [] E1 []))).
    { pose proof (r_net _ (LaS Jr) _ _ some rest _ A ltac:(rewrite some_rest; apply starts_refl)) as Y. rewrite some_rest in Y. exact Y. }
    refine (r_or _ (LaS Jr) _ _ _ (N (Some ob) None [] false (octz some) epage false k2 [] E1 F2) nz _ (NShut cdw (Some ob) None [] (octz some) epage false k2 [] E1 F2) _ (Rd [Closed] eq_refl true)); [|intros ? [= <-]; exact Fi].
    refine (r_or _ (LaS Jr) _ _ _ _ _ A2 (NLost cdw ob None [] (octz some) epage false k2 [] E1 [] fr (Z.of_nat (List.length up)) eq_refl _ _ eq_refl) _ (Rd [] eq_refl false)); [unfold fr; lia|rewrite Lg; unfold fr; cbn; lia|intros ? [= <-]; exact Fi]. }
  destruct ehead_ok as (H1 & H2 & H3 & H4). destruct pdown_ok as (D1 & D2 & D3).
  set (n2 := N (Some (Obj s1 true false true [] true true cstart (Some m0) creq)) None pdown false creq [] false kback [l] [OutEv 0 true pdown Open] []).
  set (n3 := N (Some (Obj s1 true false true page false true cstart (Some m0) creq)) None pdown false creq [] false kback [l] [OutEv 0 true (pdown ++ page) Whole] []).
  set (n4 := N (Some (Obj s1 true false true [] false true cstart (Some m0) creq)) None [] false creq ptext false kback [l] [OutEv 0 true (pdown ++ page) Whole] []).
  set (u1 := uc eback up). set (hl := X.uh_len ehead) in *.
  set (u2 := X.Uc eback hl up true [X.Att 0 0 up] [X.Rd 0 None true 0]).
  set (u3 := X.Uc eback (List.length epage) up true [X.Att 0 0 up] [X.Rd 0 (Some (List.length epage)) true 0]).
  assert (Cu : forall n u t sr, X.u_got u = eback -> X.up_covers (X.P n [u] t sr) (s_wire nz)) by (intros n u t zr Eu; split; [exists []; rewrite Eu, app_nil_r; reflexivity|constructor]).
  assert (R4 : Later Jr (J cl (X.P n1 [u1] (Some (X.Tx 0 up (List.length up) (X.THead 0 false))) []) up nz)).
  { eapply (r_px _ (LaS Jr)); [exact R3|exact (X.PRecv cdw _ n1 [uc [] up] [] (Some (X.Tx 0 up (List.length up) (X.THead 0 false))) 0 (uc [] up) eback eq_refl eq_refl eq_refl ltac:(discriminate))|apply C1|apply Cu; reflexivity]. }
  assert (R5 : Later Jr (J cl (X.P n2 [u2] (Some (X.Tx 0 up (List.length up) (X.TBody 0 (X.FLen 2) X.Plain true))) [(0, Some (0, 0))]) up nz)).
  { eapply (r_px _ (LaS Jr)); [exact R4| |apply C1|apply Cu; reflexivity].
    refine (eq_rect _ (X.pstep cdw (ReqLineStep.zs hostb) (X.P n1 [u1] (Some (X.Tx 0 up (List.length up) (X.THead 0 false))) [])) (X.PHead cdw (ReqLineStep.zs hostb) n1 n2 [u1] [] 0 up (List.length up) 0 false u1 ehead (X.Deci (Some 2%Z) false true) XV.get o gline X.Plain [(n_length, [x32])] false [] [] [] eq_refl H1 _ _ H3 eq_refl Mt Ln eq_refl _ (Forall_nil _) _) _ _); [rewrite H2; discriminate|rewrite H2; discriminate|discriminate| |].
    - cbv zeta. rewrite (D1 : X.down_head ehead [] [(n_length, [x32])] [] [] (o_keep o) = pdown). exact (NAnswer pdown [] true s1 false true cstart (Some m0) creq None [] creq [] false kback [l] [] [] ltac:(discriminate)).
    - reflexivity. }
  assert (R6 : Later Jr (J cl (X.P n3 [u3] (Some (X.Tx 0 up (List.length up) (X.TDone 0 true))) [(0, Some (0, 0))]) up nz)).
  { eapply (r_px _ (LaS Jr)); [exact R5| |apply C1|apply Cu; reflexivity].
    refine (X.PData cdw (ReqLineStep.zs hostb) n2 n3 [u2] [(0, Some (0, 0))] 0 up (List.length up) 0 (X.FLen 2) X.Plain true u2 2 page (X.FLen 0) eq_refl _ _).
    - change (X.there u2) with (skipn hl eback). rewrite D3. exact (X.EatLen 2 (octz page) [] ltac:(discriminate) ltac:(vm_compute; discriminate)).
    - cbv zeta. change (X.piece page Whole n2 n3). apply (X.NPiece page Whole s1 false [] true cstart (Some m0) creq None pdown creq [] false kback [l] [] [] 0 pdown). left. discriminate. }
  assert (R7 : Later Jr (J cl (X.P n4 [X.closed u3] None [(0, Some (0, 0))]) up nz)).
  { eapply (r_sides _ (LaS Jr) _ n3); [eapply (r_px _ (LaS Jr)); [exact R6|exact (X.PClose cdw _ n3 [u3] _ 0 up (List.length up) 0 u3 true eq_refl)|apply C1|apply Cu; reflexivity]| |apply C1|apply Cu; reflexivity].
    eapply SdS; [eapply SdS; [apply Sd0|]|].
    - exact (NPass cdw s1 true false true page [] false true cstart (Some m0) creq None pdown creq [] false kback [l] _ [] ltac:(discriminate)).
    - exact (NSend cdw (Obj s1 true false true [] false true cstart (Some m0) creq) None (pdown ++ page) [] creq [] false kback [l] _ [] ltac:(discriminate)). }
  eexists. split; [exact Rr|]. split.
  { split; [split; reflexivity|reflexivity|]. eexists _, s2. split; [reflexivity|]. split; [exact Rf|]. eauto. }
  split; [exact R7|]. split.
  { split; [auto|split; reflexivity|exists (X.closed u3); repeat split|split; [reflexivity|split; reflexivity]]. }
  split; [|vm_compute; discriminate]. constructor; [|constructor]. cbn [l l_end]. exists XV.get, [x2f], [([x48; x6f; x73; x74], [x62; x61; x63; x6b; x65; x6e; x64]); ([x78], repeat x76 fill)].
  split; [exists gline; split; [exact Ln|split; reflexivity]|]. split; [rewrite Ls; vm_compute; reflexivity|exact (sent_ok _ (long_ok fill))].
Qed.
Theorem refused_run : exists j1 j2, Run j1 /\ Ready j1 /\ Run j2 /\ Relayed j2 /\ RQ.Reach hostb (jo_px j2).
Proof. destruct refused_walk as (j1 & j2 & R & A & L & B & C). exists j1, j2. pose proof (later_run _ _ R L). auto. Qed.
(** The same as one history ([DMCommon.Hist]): at moment [k] the one, at its
    end the other. *)
Theorem refused_history : exists h k M, jo_hist PX ORG once [] h M /\ k <= M /\ Ready (h k) /\ Relayed (h M) /\ RQ.Reach hostb (jo_px (h M)).
Proof.
  destruct refused_walk as (j1 & j2 & R & A & L & B & C). destruct (run_hist _ _ _ _ _ R) as (h0 & k & H0 & E0).
  assert (G : exists h M, jo_hist PX ORG once [] h M /\ k <= M /\ h k = j1 /\ h M = j2).
  { clear A B C. induction L as [|ja jb _ (h & M & H & K & E & <-) X]; [exists h0, k; auto|]. exists (goes_on h M jb), (S M). split; [exact (hist_on _ _ _ _ _ H X)|]. split; [lia|]. split; [rewrite <- (goes_same h M jb k K); exact E|apply goes_last]. }
  destruct G as (h & M & H & K & <- & <-). exists h, k, M. auto 6.
Qed.

(** The theorem of [RefusedReads] speaks of this execution: what the proxy
    read is the refusal, from its first octet to its last. *)
Lemma epage_paged s : s_resp s = [OutEv 0 true epage Whole] -> RefusedReads.Paged s.
Proof.
  intros E e m r I Ok _ Tx. rewrite E in I. destruct I as [<-|[]]. cbn [e_text] in *. destruct (bytes_eqb m s_HEAD) eqn:Hd.
  - exfalso. unfold resp_text, resp_body in Tx. rewrite Hd in Tx. cbn [orb] in Tx. unfold msg_text in Tx. rewrite app_nil_r in Tx. repeat rewrite ?app_comm_cons, ?app_assoc in Tx. apply (f_equal (@rev byte)) in Tx. rewrite rev_app_distr in Tx. vm_compute in Tx. discriminate Tx.
  - exists (refuser 400). split; [apply refuser_ok; lia|]. split; [vm_compute; reflexivity|]. unfold resp_text, resp_body. rewrite Hd. vm_compute. reflexivity.
Qed.
Theorem refused_run_agrees : exists j, Run j /\ Relayed j /\ RQ.Reach hostb (jo_px j) /\ exists r e, nth_error (RP.answered (jo_px j)) 0 = Some r /\ nth_error (s_resp (jo_or j)) 0 = Some e /\ RP.SameResponse hostb (jo_px j) (jo_or j) 0 r e.
Proof.
  destruct refused_run as (_ & j & _ & _ & R & Re & Rc). exists j. do 3 (split; [assumption|]). destruct Re as [_ (P1 & _) (u & U1 & U2 & _) _].
  assert (Er : nth_error (RP.answered (jo_px j)) 0 = Some (X.Rd 0 (Some (List.length epage)) true 0)) by (unfold RP.answered; rewrite U1, U2; reflexivity).
  destruct (RefusedReads.refused_agree cdw cdw hostb once [] PairRun.cdw_contracts PairRun.cdw_contracts ltac:(discriminate) ltac:(intros c []) j R Rc (epage_paged _ P1)) as (_ & H). destruct (H 0 _ Er) as (e & Ee & S). eauto 6.
Qed.
