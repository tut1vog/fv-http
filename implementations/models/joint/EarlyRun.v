(** * DELTA46: a request that is over for the proxy and not for the origin

    The two roles, the client's POST and the response are those of [PairRun].
    Here the origin answers before it has read the body.  The proxy has
    written its request whole, has the whole response, and is done.  For it
    the connection is free.  The origin still waits for two octets.

    [early_answer]: from this one state the execution can go on in two ways:
    the origin reads the rest, or it closes the connection.  So that the
    request is over at the proxy says nothing of whether the origin read it
    to its end, or ever will.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer FwdSer Pair.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNginx Require NgxEnds.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyNormal.
From DMJoint Require RoleRun NgxReadsAs ReqMade ReqAgree RespAgree ReuseAgree.
From DMJoint Require Import PairRun RoleEnds.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation PX := (X.nginx_proxy cdw (ReqLineStep.zs hostb)).
Local Abbreviation ORG := (RP.sized_origin cdo).
Local Abbreviation J := (@Joint PX ORG).

Lemma none_lost_from cd a b : sides cd a b -> lost (s_octs a) = 0%Z -> k_ling (s_ctl b) = false -> lost (s_octs b) = 0%Z.
Proof.
  intros S A. revert S. assert (L1 : forall k h, k_ling (again k h) = k_ling k) by (intros k [|]; reflexivity). assert (L2 : forall k x y, k_ling (final k x y) = k_ling k) by (intros k x y; unfold final; destruct (_ =? 1); reflexivity).
  induction 1 as [|b c _ IH St]; [intros _; exact A|]. destruct St; cbn [s_ctl s_octs] in *; subst; intros Hl; rewrite ?L1, ?L2 in Hl; rewrite ?lost_app; try (exact (IH Hl)); try (exact (IH eq_refl)); try discriminate Hl; try congruence.
  all: rewrite IH by first [exact Hl|assumption|reflexivity]; try reflexivity.
  unfold came, took. destruct (_ <? _)%Z, (_ <? _)%Z; reflexivity.
Qed.
Definition discarding : ctl := with_call c1 (Inside Discarded).
(** The origin when it gives the head to its handler; and from there, with an
    answer given and written, to the end of the request. *)
Theorem up_half : exists sb m0 s1 ou, let l := Life ustart m0 s1 wupz wupz in let half_read := fun sn out w E => N (Some (Obj sb true true sn [] false true ustart (Some m0) wupz)) None out false wupz w false c1 [] E [] in
  zsides s0 (half_read false [] [] []) /\ Meth sb wpost /\ Fine sb /\ (exists c, c_ph sb = PLen c) /\ c_ph s1 = PEnd (EAcc wupz uend ou) /\
  forall w E, exists F, lost F = 0%Z /\ zsides (half_read true [] w E) (N (Some (Obj s1 true false true [] false true ustart (Some m0) wupz)) None [] false wupz w false (ended discarding) [l] E F).
Proof.
  destruct up_run as (h & k & q & lh & tr & R1 & G1 & Kr & Lf & c & Bo & Fc & Mt & Sm & Tc & ou & tr' & R2 & Cl & Vr). set (m0 := St (PClose h k) q lh tr) in *. set (s1 := St (PEnd (EAcc wupz uend ou)) (with_keep q 1) lh tr').
  set (sb := St (PLen c) (with_keep q 1) lh (tr ++ [CaClose])) in *. assert (Wk : at_work discarding) by (split; [split; reflexivity|left; eexists; reflexivity]).
  pose proof (NHandler cdo h k q lh tr true false [] false false ustart None wupz None [] wupz [] false c0 [] [] [] 1 Kr) as Z0. cbv zeta in Z0. rewrite Bo in Z0. specialize (Z0 Logic.I eq_refl).
  exists sb, m0, s1, ou. cbv zeta. split; [|split; [exact Mt|split; [exact Fc|split; [eexists; reflexivity|split; [reflexivity|]]]]].
  - refine (zsides_app _ _ _ (zone _ _ (NNew cdo None [] [] [] false c0 [] [] [] _ wupz _ eq_refl) _) (zsides_app _ _ _ (zlift_read _ _ true false [] false false ustart None wupz None [] wupz [] false [] [] [] R1) (zone _ _ Z0 _))); [|intros o [= <-]; exact Logic.I|intros o [= <-]; exact Fc].
    apply (StFirst cdo SI.new_request); [reflexivity|]. repeat split.
  - intros w E. destruct (zlift_body _ _ true [] false true ustart (Some m0) wupz None [] wupz w false discarding [] E [] R2 Wk) as (F & G2 & _ & _ & Y0). exists F. split.
    + exact (none_lost_from _ _ _ (zsides_sides _ _ Y0) eq_refl eq_refl).
    + refine (zsides_app _ _ _ (zone _ _ (NCall cdo (Obj sb true true true [] false true ustart (Some m0) wupz) None [] wupz w false c1 [] E [] Discarded eq_refl eq_refl eq_refl) _) (zsides_app _ _ _ Y0 (zone _ _ (NBodyEnd cdo s1 true [] false true ustart m0 wupz None [] wupz w false discarding [] E F _ Wk) _))); [intros o [= <-]; exact Fc|do 3 eexists; reflexivity|intros o [= <-]; exact Logic.I].
Qed.

(** What the proxy has: the response from its first octet to its last. *)
Local Ltac settled := split; [exists (X.Att 0 0 wup); split; [reflexivity|apply Nat.leb_le; vm_compute; reflexivity]|
  exists (X.Rd 0 (Some (List.length wback)) true 0), (OutEv 0 true wtext Whole), wconn, []; repeat split; try reflexivity; apply Nat.leb_le; vm_compute; reflexivity].
Theorem early_answer : exists j a c, Goes start j /\ Goes j a /\ Goes j c /\
  (ProxySettled (jo_px j) (jo_or j) 0 /\ X.p_tx (jo_px j) = None /\ NgxEnds.OriginRequestOpen (jo_or j) 0) /\
  (JointTransactionClosed (jo_px a) (jo_or a) 0 /\ NgxEnds.OriginRequestAbandoned (jo_or a) 0) /\
  (JointTransactionClosed (jo_px c) (jo_or c) 0 /\ NgxEnds.OriginRequestCompleted (jo_or c) 0) /\
  RQ.Reach hostb (jo_px a) /\ RQ.Reach hostb (jo_px c).
Proof.
  destruct to_body as (s1 & m0 & F & ou & R & E1 & Mt & Lf & Gg & Sm & Cl & Gw & Ln & Ls). cbv zeta in R. set (l := Life _ _ _ _ _) in R. set (o := Obj s1 true false false [] false true _ (Some m0) wreq) in R.
  destruct up_half as (sb & m0' & s1' & ou' & Z1 & Mt' & Fb & (cb & Pb) & E1' & Z2). cbv zeta in Z1, Z2. set (hr := fun sn out w E => N (Some (Obj sb true true sn [] false true ustart (Some m0') wupz)) None out false wupz w false c1 [] E []) in *.
  pose proof (none_lost _ _ R eq_refl) as Lo. cbn [s_octs] in Lo.
  assert (Ut : X.up_text (ReqLineStep.zs hostb) o wup).
  { exists wline. split; [exact Ln|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o o_c o_at]. rewrite (proj2 Cl), (proj1 Cl), Ls, Gw, Sm. unfold stands. rewrite E1. vm_compute. reflexivity. }
  set (n1 := N (Some o) None [] false wreq [] false kback [l] [] F) in *. set (cl := zoct wreq). assert (Cv : forall nx g w t k ls E sh, covers_down (N nx None g sh wreq w t k ls E F) cl) by (intros; apply cover_flat; [vm_compute; reflexivity|exact Lo]).
  assert (C1 : covers_down n1 cl) by apply Cv.
  set (px := fun k u ph => X.P n1 [u] (Some (X.Tx 0 wup k ph)) []). set (uc := fun g => X.Uc g 0 wup true [X.Att 0 0 wup] []).
  assert (Co : forall sn out w E, covers_down (hr sn out w E) wup) by (intros; apply cover_flat; [vm_compute; reflexivity|reflexivity]).
  assert (G1 : Goes start (J cl (px (List.length wup) (uc []) (X.THead 0 false)) wup (hr false [] [] []))).
  { eapply goes_app; [eapply GoS; [apply Go0|exact (JoClient PX ORG once [] _ _ _ cl (conj eq_refl eq_refl))]|].
    eapply goes_app; [exact (go_sides cl _ _ [] None [] [] s0 R C1 Logic.I)|].
    eapply goes_app; [eapply go_proxy; [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact Ut]|exact C1|exact Logic.I]|].
    eapply goes_app; [eapply go_proxy; [eapply X.PConnect|exact C1|split; [exists []; reflexivity|constructor]]|].
    eapply goes_app; [eapply go_proxy; [eapply (X.PWrite _ _ _ _ _ _ _ _ _ _ _ wup); [reflexivity|reflexivity|reflexivity|discriminate|exists []; vm_compute; reflexivity]|exact C1|split; [exists []; reflexivity|constructor]]|].
    eapply goes_app; [apply (go_net _ _ [] wup); exists []; vm_compute; reflexivity|]. exact (go_origin _ _ _ _ _ Z1 (Co _ _ _ _)). }
  set (ev := [OutEv 0 true wtext Whole]).
  assert (G2 : Goes (J cl (px (List.length wup) (uc []) (X.THead 0 false)) wup (hr false [] [] [])) (J cl (px (List.length wup) (uc wback) (X.THead 0 false)) wup (hr true [] wtext ev))).
  { eapply goes_app; [eapply (go_answer _ _ _ _ (hr true wtext [] ev) wtext [] wpost wresp); [exact (NAnswer wtext [] false sb true true ustart (Some m0') wupz None [] wupz [] false c1 [] [] [] ltac:(discriminate))|exact wresp_ok|vm_compute; reflexivity| |vm_compute; reflexivity|apply Co]|].
    { eexists. split; [reflexivity|]. split; [exact Mt'|]. split; [reflexivity|discriminate]. }
    eapply goes_app; [apply (go_origin _ _ _ _ (hr true [] wtext ev)); [apply zone; [exact (NSend cdo _ None wtext [] wupz [] false c1 [] ev [] ltac:(discriminate))|intros ? [= <-]; exact Fb]|apply Co]|].
    apply go_proxy; [exact (X.PRecv cdw _ n1 [uc []] [] (Some (X.Tx 0 wup (List.length wup) (X.THead 0 false))) 0 (uc []) wback eq_refl eq_refl eq_refl ltac:(discriminate))|exact C1|split; [exists []; vm_compute; reflexivity|constructor]]. }
  destruct head_ok as (H1 & H2 & H3 & _).
  set (n3 := N (Some (Obj s1 true false true [] true true (start_in [] wreq fresh0) (Some m0) wreq)) None wdown false wreq [] false kback [l] [OutEv 0 true wdown Open] F).
  set (n4 := N (Some (Obj s1 true false true whello false true (start_in [] wreq fresh0) (Some m0) wreq)) None wdown false wreq [] false kback [l] [OutEv 0 true wtext Whole] F).
  set (u3 := X.Uc wback (List.length wdown) wup true [X.Att 0 0 wup] [X.Rd 0 None true 0]).
  assert (S6 : X.pstep cdw (ReqLineStep.zs hostb) (px (List.length wup) (uc wback) (X.THead 0 false)) (X.P n3 [u3] (Some (X.Tx 0 wup (List.length wup) (X.TBody 0 (X.FLen 5) X.Plain false))) [(0, Some (0, 0))])).
  { refine (eq_rect _ (X.pstep cdw (ReqLineStep.zs hostb) (px (List.length wup) (uc wback) (X.THead 0 false))) (X.PHead cdw (ReqLineStep.zs hostb) n1 n3 [uc wback] [] 0 wup (List.length wup) 0 false (uc wback) whead_read (X.Deci (Some 5%Z) false false) wpost o wline X.Plain [(n_length, [x35])] false [] [] [] eq_refl H1 _ _ H3 eq_refl Mt Ln eq_refl _ (Forall_nil _) _) _ _); [rewrite H2; discriminate|rewrite H2; discriminate|discriminate| |].
    - cbv zeta. rewrite (proj1 down_ok : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o) = wdown). exact (NAnswer wdown [] true s1 false true (start_in [] wreq fresh0) (Some m0) wreq None [] wreq [] false kback [l] [] F ltac:(discriminate)).
    - reflexivity. }
  assert (S7 : X.pstep cdw (ReqLineStep.zs hostb) (X.P n3 [u3] (Some (X.Tx 0 wup (List.length wup) (X.TBody 0 (X.FLen 5) X.Plain false))) [(0, Some (0, 0))]) (X.P n4 [wconn] (Some (X.Tx 0 wup (List.length wup) (X.TDone 0 false))) [(0, Some (0, 0))])).
  { refine (X.PData cdw (ReqLineStep.zs hostb) n3 n4 [u3] [(0, Some (0, 0))] 0 wup (List.length wup) 0 (X.FLen 5) X.Plain false u3 5 whello (X.FLen 0) eq_refl (X.EatLen 5 (SW.codes "hello") [] ltac:(discriminate) ltac:(vm_compute; discriminate)) _).
    cbv zeta. change (X.piece whello Whole n3 n4). apply (X.NPiece whello Whole s1 false [] true (start_in [] wreq fresh0) (Some m0) wreq None wdown wreq [] false kback [l] [] F 0 wdown). left. discriminate. }
  set (pe := X.P n4 [wconn] None [(0, Some (0, 0))]).
  assert (G3 : Goes (J cl (px (List.length wup) (uc wback) (X.THead 0 false)) wup (hr true [] wtext ev)) (J cl pe wup (hr true [] wtext ev))).
  { eapply goes_app; [apply (go_proxy _ _ _ _ _ S6); [apply Cv|split; [exists []; vm_compute; reflexivity|constructor]]|]. eapply goes_app; [apply (go_proxy _ _ _ _ _ S7); [apply Cv|split; [exists []; vm_compute; reflexivity|constructor]]|].
    apply (go_proxy _ _ _ _ _ (X.PKeep cdw _ n4 [wconn] _ 0 wup 0 wconn eq_refl eq_refl)); [apply Cv|split; [exists []; vm_compute; reflexivity|constructor]]. }
  destruct (Z2 wtext ev) as (F' & Lo' & Z3).
  assert (Rc : RQ.Reach hostb pe).
  { split; [|vm_compute; discriminate]. constructor; [|constructor]. cbn [l l_end]. exists wpost, [x2f], [([x48; x6f; x73; x74], [x61]); (n_length, [x32])]. split; [exists wline; split; [exact Ln|split; reflexivity]|]. split; [rewrite Ls; reflexivity|vm_compute; reflexivity]. }
  assert (N0 : forall sh k E G, ~ NgxEnds.OriginRequestCompleted (N (Some (Obj sb true true true [] false true ustart (Some m0') wupz)) None [] sh wupz wtext false k [] E G) 0).
  { intros sh k E G [X0|(_ & o0 & v & [= <-] & _ & P0)]; [cbn in X0; lia|]. cbn [o_c] in P0. congruence. }
  exists (J cl pe wup (hr true [] wtext ev)), (J cl pe wup (N (Some (Obj sb true true true [] false true ustart (Some m0') wupz)) None [] true wupz wtext false c1 [] ev [Closed])),
    (J cl pe wup (N (Some (Obj s1' true false true [] false true ustart (Some m0') wupz)) None [] false wupz wtext false (ended discarding) [Life ustart m0' s1' wupz wupz] ev F')).
  split; [exact (goes_app _ _ _ G1 (goes_app _ _ _ G2 G3))|]. split; [|split; [|split; [|split; [|split; [|split; [exact Rc|exact Rc]]]]]].
  - apply go_origin; [|apply cover_flat; [vm_compute; reflexivity|reflexivity]]. apply zone; [exact (NShut cdo _ None [] wupz wtext false c1 [] ev [])|intros ? [= <-]; exact Fb].
  - apply (go_origin _ _ _ _ _ Z3). apply cover_flat; [vm_compute; reflexivity|exact Lo'].
  - split; [settled|]. split; [reflexivity|]. split; [apply N0|]. intros [X0|[X0|(o0 & [= <-] & _ & [X0|(e & X0 & _)])]]; try discriminate X0. cbn [o_c] in X0. congruence.
  - assert (Ab : NgxEnds.OriginRequestAbandoned (N (Some (Obj sb true true true [] false true ustart (Some m0') wupz)) None [] true wupz wtext false c1 [] ev [Closed]) 0) by (split; [apply N0|left; reflexivity]). split; [split; [settled|right; exact Ab]|exact Ab].
  - split; [split; [settled|left; left; apply Nat.lt_0_succ]|left; apply Nat.lt_0_succ].
Qed.
