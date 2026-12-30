(** * DELTA12, DELTA13: one exchange between two nginx, and moments inside it

    One execution of [Compose]'s joint system with both roles in it, step by
    step.  The client sends a POST with a body of two octets.  The proxy
    reads it, makes its own request and writes it; the origin reads what the
    network brought, gives the body to its handler, and answers; the proxy
    reads this answer and gives its own to the client; both keep their
    connections.  No input of the origin is given beside the proxy's octets,
    and no input of the proxy beside the client's and the origin's.

    - [exchange]: the whole execution ([Goes]), with the moments that
      DELTA13 asks for on the way, and what the states say at each;
    - [exchange_fits]: it is in the domain of [ReqAgree] and [RespAgree], so
      their conditions can be met, and what they say of it.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer FwdSer Pair.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyNormal.
From DMJoint Require RoleRun NgxReadsAs ReqMade ReqAgree RespAgree.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module X := DMNgxProxy.NgxProxy.
Module XF := DMNgxProxy.NgxProxyFacts.
Module XN := DMNgxProxy.NgxProxyNormal.
Module RQ := DMJoint.ReqAgree.
Module RP := DMJoint.RespAgree.

(** ** The origin's code, and its reading of the proxy's request *)
Definition wup : bytes := XN.wup.
Definition wupz : list Z := Eval vm_compute in octz wup.
Definition uhead : list Z := Eval vm_compute in SW.line "POST / HTTP/1.1" ++ SW.field "Host" " backend" ++ SW.field "Content-Length" " 2" ++ [13; 10]%Z.
Definition umem : list Z := Eval vm_compute in SW.line "POST / HTTP/1.1" ++ SW.field_nul "Host" " backend" ++ SW.field_nul "Content-Length" " 2" ++ [13; 10]%Z ++ wbody.
Definition uhand : SH.handoff := SH.mkHand umem (List.length wupz) [] SI.new_request.
Definition ukept : SE.kept := SE.mkKept umem (List.length uhead) 2 uhand.
Lemma ukept_ok : SE.kept_ok ukept. Proof. split; [reflexivity|]. split; reflexivity. Qed.
Definition cdo : code := Code Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (fun i => i = SI.new_request) (fun x => x = ukept) (fun _ => False) (fun _ => False) [].
Definition ustart : cst := start_in [] wupz fresh0.

Definition Fine (c : cst) : Prop := match c_ph c with PLen d => (BSC.l_d d + BSC.l_p d + BSC.l_rest d <= SpecChunked.MAXOFF - 9)%Z | _ => True end.
Definition BodyF (s s' : cst) : Prop := Body s s' /\ Fine s'.
Definition QuickF (s s' : cst) : Prop := Quick s s' /\ Fine s'.
Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|split; [intros ? ?; discriminate|vm_compute; first [exact Logic.I|discriminate]]|vm_compute; reflexivity|].
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Definition uend : Z := Eval vm_compute in Z.of_nat (List.length wupz).
Definition uls : list S.line := [(SW.codes "Host", SW.codes "backend"); (SW.codes "Content-Length", SW.codes "2")].
Lemma up_run : exists h k q lh tr, quiet QuickF ustart (St (PClose h k) q lh tr) /\ got (PClose h k) = wupz /\ gKeep (Q.ka_of q) 1%Z /\ Left (St (PClose h k) q lh tr) ukept /\
  exists c, body_of q h k = PLen c /\ Fine (St (PLen c) (with_keep q 1) lh (tr ++ [CaClose])) /\ Meth (St (PLen c) (with_keep q 1) lh (tr ++ [CaClose])) wpost /\ (stands (St (PLen c) (with_keep q 1) lh (tr ++ [CaClose])) < uend)%Z /\ to_come (St (PLen c) (with_keep q 1) lh (tr ++ [CaClose])) = 2%Z /\
  exists ou tr', quiet BodyF (St (PLen c) (with_keep q 1) lh (tr ++ [CaClose])) (St (PEnd (EAcc wupz uend ou)) (with_keep q 1) lh tr') /\ Q.rq_cl q = 2%Z /\ LineShown q wline /\ lh = uls.
Proof.
  do 5 eexists. split.
  { unfold ustart, start_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. step store. step (eapply SEmpty; vm_compute; reflexivity).
    step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]). norm. apply Q0. }
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  { do 2 eexists. split; [reflexivity|]. split; [split; vm_compute; try reflexivity; repeat split; discriminate|]. split; [vm_compute; discriminate|vm_compute; reflexivity]. }
  eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|]. split.
  { eexists. split; [do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|reflexivity]|vm_compute; reflexivity]. }
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. do 2 eexists. split; [|split; [vm_compute; reflexivity|split; [do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|vm_compute; reflexivity]|vm_compute; reflexivity]]].
  eapply Q1; [apply SLen; apply (BSC.LTake _ 2); vm_compute; [split; [reflexivity|discriminate]|discriminate]|split; [split; [exact Logic.I|split; [exact Logic.I|intros ? ?; discriminate]]|vm_compute; discriminate]|vm_compute; reflexivity|].
  norm. eapply Q1; [apply SLenEnd; vm_compute; reflexivity|split; [split; [exact Logic.I|split; [exact Logic.I|intros ? ?; discriminate]]|exact Logic.I]|vm_compute; reflexivity|]. norm. apply Q0.
Qed.

(** ** Steps of the origin, each within the bound *)
Inductive zsides (a : st) : st -> Prop := Zd0 : zsides a a | ZdS b c : zsides a b -> side cdo b c -> NgxReadsAs.Small c -> zsides a c.
Lemma zsides_app a b c : zsides a b -> zsides b c -> zsides a c. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma small_fine s : (forall o, s_cur s = Some o -> Fine (o_c o)) -> NgxReadsAs.Small s.
Proof. intros H o c E _ Ph. specialize (H o E). unfold Fine in H. rewrite Ph in H. exact H. Qed.
Lemma zone a b : side cdo a b -> (forall o, s_cur b = Some o -> Fine (o_c o)) -> zsides a b. Proof. intros S F. exact (ZdS _ _ _ (Zd0 _) S (small_fine _ F)). Qed.
Local Ltac fine := let E := fresh in intros ? E; first [discriminate E|injection E as <-; first [assumption|exact Logic.I|exact (proj2 ltac:(eassumption))]].
Lemma zlift_read a b lf sn rs mo kp bg at0 tb nx out g w t ls E F : quiet QuickF a b ->
  zsides (N (Some (Obj a false lf sn rs mo kp bg at0 tb)) nx out false g w t c0 ls E F) (N (Some (Obj b false lf sn rs mo kp bg at0 tb)) nx out false g w t c0 ls E F).
Proof.
  intros R. induction R as [s|s s' s'' S P G R IH]; [apply Zd0|]. destruct P as (P & Fi). refine (zsides_app _ _ _ (zone _ _ _ _) IH); [|intros o [= <-]; exact Fi].
  pose proof (NRead cdo s s' lf sn rs mo kp bg at0 tb nx out g w t c0 ls E F [] S P ltac:(rewrite app_nil_r; exact G) eq_refl) as Y. rewrite app_nil_r in Y. exact Y.
Qed.
Lemma zlift_body a b sn rs mo kp bg at0 tb nx out g w t k ls E F : quiet BodyF a b -> at_work k -> exists F', got (c_ph b) = got (c_ph a) /\ More F F' /\ ((stands a < stands b)%Z -> exists x y, In (Took (List.length ls) (way k) x y) F') /\
  zsides (N (Some (Obj a true true sn rs mo kp bg at0 tb)) nx out false g w t k ls E F) (N (Some (Obj b true true sn rs mo kp bg at0 tb)) nx out false g w t k ls E F').
Proof.
  intros R W. revert F. induction R as [s|s s' s'' S P G R IH]; intros F; [exists F; split; [reflexivity|split; [apply more_refl|split; [intros L; lia|apply Zd0]]]|]. destruct P as ((B1 & B2 & P) & Fi).
  pose proof (NBody cdo s s' sn rs mo kp bg at0 tb nx out g w t k ls E F [] S P ltac:(rewrite app_nil_r; exact G) B1 B2 W) as Y. rewrite app_nil_r in Y.
  match type of Y with side _ _ (N _ _ _ _ _ _ _ _ _ _ ?f) => destruct (IH f) as (F' & G' & (z & M) & T & Z0) end. exists F'. split; [congruence|]. split; [rewrite M, <- app_assoc; eexists; reflexivity|]. split.
  { intros L. destruct (Z.ltb_spec (stands s) (stands s')) as [L1|L1]; [|apply T; lia]. exists (stands s), (stands s'). rewrite M. unfold took. rewrite (proj2 (Z.ltb_lt _ _) L1). rewrite !in_app_iff. cbn. auto. }
  refine (zsides_app _ _ _ (zone _ _ Y _) Z0). intros o [= <-]. exact Fi.
Qed.
(** First the head is read and the handler waits for the body ([mid]).  Then
    the body is read whole. *)
Theorem up_body : exists m0 s1 mid om F ou, let o := Obj s1 true false false [] false true ustart (Some m0) wupz in let l := Life ustart m0 s1 wupz wupz in
  zsides s0 mid /\ (s_cur mid = Some om /\ o_left om = true /\ o_hand om = true /\ to_come (o_c om) = 2%Z /\ s_lives mid = [] /\ s_resp mid = [] /\ s_got mid = wupz) /\
  zsides mid (N (Some o) None [] false wupz [] false kback [l] [] F) /\ c_ph s1 = PEnd (EAcc wupz uend ou) /\ Meth s1 wpost /\ Left m0 ukept /\ got (c_ph s1) = got (c_ph m0) /\ got (c_ph s1) = wupz /\ LineShown (c_rq s1) wline /\ c_ls s1 = uls /\ exists x y, In (Took 0 Processed x y) F.
Proof.
  destruct up_run as (h & k & q & lh & tr & R1 & G1 & Kr & Lf & c & Bo & Fc & Mt & Sm & Tc & ou & tr' & R2 & Cl & Vr). set (m0 := St (PClose h k) q lh tr) in *. set (s1 := St (PEnd (EAcc wupz uend ou)) (with_keep q 1) lh tr').
  destruct (zlift_body _ _ false [] false true ustart (Some m0) wupz None [] wupz [] false (with_call c1 (Inside Processed)) [] [] [] R2 ltac:(split; [split; reflexivity|left; eexists; reflexivity])) as (F & G2 & _ & Tk & Y). specialize (Tk Sm).
  pose proof (NHandler cdo h k q lh tr true false [] false false ustart None wupz None [] wupz [] false c0 [] [] [] 1 Kr) as Z0. cbv zeta in Z0. rewrite Bo in Z0. specialize (Z0 Logic.I eq_refl).
  match type of Z0 with side _ _ ?b => pose (mid := b) end. eexists m0, s1, mid, _, F, ou. cbv zeta. split; [|split; [split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [exact Tc|auto]]]]|split; [|split; [reflexivity|split; [exact Mt|split; [exact Lf|split; [exact (eq_sym G1)|split; [reflexivity|split; [exact (proj1 Vr)|split; [exact (proj2 Vr)|exact Tk]]]]]]]]]].
  - refine (zsides_app _ _ _ (zone _ _ (NNew cdo None [] [] [] false c0 [] [] [] _ wupz _ eq_refl) _) (zsides_app _ _ _ (zlift_read _ _ true false [] false false ustart None wupz None [] wupz [] false [] [] [] R1) (zone _ _ Z0 _))); [|intros o [= <-]; exact Logic.I|intros o [= <-]; exact Fc].
    apply (StFirst cdo SI.new_request); [reflexivity|]. repeat split.
  - refine (zsides_app _ _ _ _ (zone _ _ (NBodyEnd cdo s1 false [] false true ustart m0 wupz None [] wupz [] false (with_call c1 (Inside Processed)) [] [] F _ _) _)); [|do 3 eexists; reflexivity|split; [split; reflexivity|left; eexists; reflexivity]|intros o [= <-]; exact Logic.I].
    refine (zsides_app _ _ _ _ Y). unfold mid. eapply zone; [apply NCall; reflexivity|]. intros o [= <-]; exact Fc.
Qed.

(** ** The joint system *)
Definition hostb : bytes := Eval vm_compute in zoct XN.whost.
Definition once (c _ x : bytes) : Prop := c = [] /\ x = zoct wreq.
Local Abbreviation PX := (X.nginx_proxy cdw (ReqLineStep.zs hostb)).
Local Abbreviation ORG := (RP.sized_origin cdo).
Local Abbreviation J := (@Joint PX ORG).
Inductive Goes (j : joint PX ORG) : joint PX ORG -> Prop := Go0 : Goes j j | GoS k l : Goes j k -> jo_step PX ORG once k l -> Goes j l.
Lemma goes_app a b c : Goes a b -> Goes b c -> Goes a c. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma goes_run a b : jo_run PX ORG once [] a -> Goes a b -> jo_run PX ORG once [] b. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma lost_app F G : lost (F ++ G) = (lost F + lost G)%Z.
Proof. induction F as [|[] F IH]; cbn [app lost fold_right]; unfold lost in *; lia. Qed.
Lemma read_grows cd a b : side cd a b -> (read_to a <= read_to b)%Z.
Proof.
  intros S. destruct S; unfold read_to; cbn [s_got s_octs]; rewrite ?length_app, ?lost_app; try (cbn; lia).
  unfold came, took. destruct (_ <? _)%Z, (_ <? _)%Z; cbn; lia.
Qed.
Lemma none_lost cd a : sides cd s0 a -> k_ling (s_ctl a) = false -> lost (s_octs a) = 0%Z.
Proof.
  assert (L1 : forall k h, k_ling (again k h) = k_ling k) by (intros k [|]; reflexivity). assert (L2 : forall k x y, k_ling (final k x y) = k_ling k) by (intros k x y; unfold final; destruct (_ =? 1); reflexivity).
  induction 1 as [|b c _ IH St]; [reflexivity|]. destruct St; cbn [s_ctl s_octs] in *; subst; intros Hl; rewrite ?L1, ?L2 in Hl; rewrite ?lost_app; try (exact (IH Hl)); try (exact (IH eq_refl)); try discriminate Hl; try congruence.
  all: rewrite IH by first [exact Hl|assumption|reflexivity]; try reflexivity.
  unfold came, took. destruct (_ <? _)%Z, (_ <? _)%Z; reflexivity.
Qed.
Lemma zsides_sides a b : zsides a b -> sides cdo a b. Proof. induction 1; [apply Sd0|econstructor; eassumption]. Qed.
Lemma covers_less cd a b c : side cd a b -> covers_down b c -> covers_down a c.
Proof. intros S ((z & E) & L). split; [|pose proof (read_grows _ _ _ S); lia]. destruct (on_got _ _ (side_onward _ _ _ S)) as (x & G). exists (x ++ z). rewrite E, G, app_assoc. reflexivity. Qed.
Lemma go_origin c p r a b : zsides a b -> covers_down b r -> Goes (J c p r a) (J c p r b).
Proof. induction 1 as [|b d _ IH S Sm]; intros C; [apply Go0|]. eapply GoS; [exact (IH (covers_less _ _ _ _ S C))|]. exact (JoOrigin PX ORG once c p r b d (RP.ZSide _ _ _ S Sm) C). Qed.
Lemma go_sides c a b cs t sr r o : sides cdw a b -> covers_down b c -> X.up_covers (X.P a cs t sr) (s_wire o) -> Goes (J c (X.P a cs t sr) r o) (J c (X.P b cs t sr) r o).
Proof. intros S C U. induction S as [|b d _ IH S]; [apply Go0|]. eapply GoS; [exact (IH (covers_less _ _ _ _ S C))|]. exact (JoProxy PX ORG once c _ r o _ (X.PSide _ _ _ _ _ _ _ S) C U). Qed.
Lemma go_proxy c p p' r o : X.pstep cdw (ReqLineStep.zs hostb) p p' -> covers_down (X.p_n p') c -> X.up_covers p' (s_wire o) -> Goes (J c p r o) (J c p' r o).
Proof. intros S C U. eapply GoS; [apply Go0|]. exact (JoProxy PX ORG once c p r o p' S C U). Qed.

(** ** The exchange *)
Definition wback : list Z := Eval vm_compute in octz wtext.
Definition part : nat := 20.
Definition whead_read : X.uhead := Eval vm_compute in match X.read_head wback with Some h => h | None => X.Uh 0 [] 0 [] 0 end.
Lemma head_ok : X.read_head wback = Some whead_read /\ X.uh_code whead_read = 200%Z /\ X.decide_head whead_read = Some (X.Deci (Some 5%Z) false false) /\ X.read_head (firstn part wback) = None. Proof. vm_compute. auto. Qed.
Definition whello : bytes := [x68; x65; x6c; x6c; x6f].
Definition wdown : bytes := Eval vm_compute in firstn (X.uh_len whead_read) wtext.
Lemma down_ok : X.down_head whead_read [] [(n_length, [x35])] [] [] true = wdown /\ (wdown ++ whello)%list = wtext /\ X.uh_len whead_read = List.length wdown. Proof. vm_compute. auto. Qed.
Definition wconn : X.uconn := X.Uc wback (List.length wback) wup true [X.Att 0 0 wup] [X.Rd 0 (Some (List.length wback)) true 0].
Definition says_p (j : joint PX ORG) : fact -> Prop := XF.px_says (cd_mem cdw) (jo_px j).
Definition says_o (j : joint PX ORG) : fact -> Prop := ngx_says (cd_mem cdo) (jo_or j).
Lemma go_net c p r x o : starts (r ++ x) (X.up_gives p) -> Goes (J c p r o) (J c p (r ++ x) o).
Proof. intros S. eapply GoS; [apply Go0|]. exact (JoNet PX ORG once c p r o x S). Qed.
Lemma go_answer c p r a b h t m w : answer h t false a b -> resp_ok w -> h ++ t = resp_text m w -> holds a (fun o => Meth (o_c o) m /\ r_keep w = o_keep o /\ (o_left o = false -> whole (o_c o))) ->
  (Z.of_nat (List.length (r_body w)) < 2 ^ 63)%Z -> covers_down b r -> Goes (J c p r a) (J c p r b).
Proof. intros A Ok T H L C. eapply GoS; [apply Go0|]. exact (JoOrigin PX ORG once c p r a b (RP.ZAnswer _ _ _ _ _ _ _ A Ok T H L) C). Qed.

Definition start : joint PX ORG := J [] X.p0 [] s0.
(** The proxy has read the client's request whole.  Of its own request it has
    written 20 octets, 10 have arrived, and the origin has looked at none. *)
Record Sending (j : joint PX ORG) : Prop := {
  se_read : says_p j (Ends (rq 0) 47); se_wrote : X.up_gives (jo_px j) = firstn 20 wup; se_more : 20 < List.length wup;
  se_net : jo_net j = firstn 10 wup; se_origin : jo_or j = s0 }.
(** The proxy has written its request whole and waits for a response.  The
    origin has all octets and has read the head; its handler waits for the
    body, and no request is read whole. *)
Record Waiting (j : joint PX ORG) : Prop := {
  wa_wrote : X.up_gives (jo_px j) = wup; wa_net : jo_net j = wup; wa_proxy : X.p_tx (jo_px j) = Some (X.Tx 0 wup (List.length wup) (X.THead 0 false));
  wa_origin : exists o, s_cur (jo_or j) = Some o /\ o_hand o = true /\ o_left o = true /\ to_come (o_c o) = 2%Z; wa_none : s_lives (jo_or j) = [] /\ s_resp (jo_or j) = [] }.
(** The origin has read the request whole and has given its response, but
    written only 40 octets of it.  The proxy has 20 of them, which is not
    yet a head, and its client has nothing. *)
Record Answering (j : joint PX ORG) : Prop := {
  an_read : says_o j (Ends (rq 0) (List.length wup)); an_gave : s_resp (jo_or j) = [OutEv 0 true wtext Whole]; an_wrote : s_wire (jo_or j) = firstn 40 wtext; an_more : 40 < List.length wtext;
  an_proxy : exists u, X.p_cs (jo_px j) = [u] /\ X.u_got u = firstn part wback /\ X.read_head (X.there u) = None /\ X.u_rd u = []; an_client : s_wire (X.p_n (jo_px j)) = [] }.
(** All is through, by what each role says of itself. *)
Record Completed (j : joint PX ORG) : Prop := {
  (* the proxy read the client's request, and wrote its own for it *)
  co_client : jo_client j = zoct wreq /\ says_p j (Ends (rq 0) 47);
  co_wrote : X.up_gives (jo_px j) = wup /\ says_p j (MadeFrom (XF.uq 0 0) (rq 0)) /\ says_p j (Ends (XF.uq 0 0) (List.length wup));
  (* the origin read it, its handler took the body, and it answered *)
  co_net : jo_net j = wup /\ s_got (jo_or j) = octz (jo_net j);
  co_read : says_o j (Begins (rq 0) 0) /\ says_o j (Ends (rq 0) (List.length wup)) /\ exists x y, In (Took 0 Processed x y) (s_octs (jo_or j));
  co_gave : s_wire (jo_or j) = wtext /\ says_o j (Answers (rs 0) (rq 0)) /\ says_o j (IsKind (rs 0) Final) /\ says_o j (Ends (rs 0) (List.length wtext));
  (* the proxy read this response for its request, and gave its own for it *)
  co_back : (exists u, X.p_cs (jo_px j) = [u] /\ X.u_got u = octz (s_wire (jo_or j)) /\ X.there u = []) /\ says_p j (Answers (XF.us 0 0) (XF.uq 0 0)) /\ says_p j (Ends (XF.us 0 0) (List.length wtext));
  co_down : s_wire (X.p_n (jo_px j)) = wtext /\ says_p j (MadeFrom (rs 0) (XF.us 0 0)) /\ says_p j (Answers (rs 0) (rq 0)) /\ says_p j (Ends (rs 0) (List.length wtext));
  (* both go on *)
  co_keep : s_cur (X.p_n (jo_px j)) = None /\ X.p_tx (jo_px j) = None /\ s_cur (jo_or j) = None /\ says_p j (GoesOn Down 0) /\ says_o j (GoesOn Down 0) }.

Lemma cover_flat s c : s_got s = octz c -> lost (s_octs s) = 0%Z -> covers_down s c.
Proof. intros G L. split; [exists []; rewrite G, app_nil_r; reflexivity|]. unfold read_to. rewrite G, L. unfold octz. rewrite length_map. lia. Qed.
Local Ltac cov Lo := apply cover_flat; [vm_compute; reflexivity|exact Lo].
Local Ltac ucov n := split; [exists (skipn n wback); vm_compute; reflexivity|constructor].
Theorem exchange : exists j1 j2 j3 j4, Goes start j1 /\ Goes j1 j2 /\ Goes j2 j3 /\ Goes j3 j4 /\ Sending j1 /\ Waiting j2 /\ Answering j3 /\ Completed j4 /\ RQ.Reach hostb (jo_px j4).
Proof.
  destruct to_body as (s1 & m0 & F & ou & R & E1 & Mt & Lf & Gg & Sm & Cl & Gw & Ln & Ls). cbv zeta in R. set (l := Life _ _ _ _ _) in R. set (o := Obj s1 true false false [] false true _ (Some m0) wreq) in R.
  destruct up_body as (m0' & s1' & mid & om & F' & ou' & Z1 & (V1 & V2 & V3 & V4 & V5 & V6 & V7) & Z2 & E1' & Mt' & Lf' & Gg' & Gw' & Ln' & Ls' & Tk). cbv zeta in Z2. set (l' := Life _ _ _ _ _) in Z2. set (o' := Obj s1' true false false [] false true _ (Some m0') wupz) in Z2.
  pose proof (none_lost _ _ R eq_refl) as Lo. pose proof (none_lost _ _ (zsides_sides _ _ (zsides_app _ _ _ Z1 Z2)) eq_refl) as Lo'. cbn [s_octs] in Lo, Lo'.
  assert (Ut : X.up_text (ReqLineStep.zs hostb) o wup).
  { exists wline. split; [exact Ln|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o o_c o_at]. rewrite (proj2 Cl), (proj1 Cl), Ls, Gw, Sm. unfold stands. rewrite E1. vm_compute. reflexivity. }
  set (n1 := N (Some o) None [] false wreq [] false kback [l] [] F) in *. set (n1' := N (Some o') None [] false wupz [] false kback [l'] [] F') in *.
  set (cl := zoct wreq). assert (C1 : covers_down n1 cl) by cov Lo.
  assert (C0 : covers_down n1' wup) by cov Lo'.
  set (px := fun k u ph => X.P n1 [u] (Some (X.Tx 0 wup k ph)) []). set (uc := fun g w => X.Uc g 0 w true [X.Att 0 0 wup] []).
  assert (G1 : Goes start (J cl (px 20 (uc [] (firstn 20 wup)) (X.THead 0 false)) (firstn 10 wup) s0)).
  { eapply goes_app; [eapply GoS; [apply Go0|exact (JoClient PX ORG once [] _ _ _ cl (conj eq_refl eq_refl))]|].
    eapply goes_app; [exact (go_sides cl _ _ [] None [] [] s0 R C1 Logic.I)|].
    eapply goes_app; [eapply go_proxy; [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact Ut]|exact C1|exact Logic.I]|].
    eapply goes_app; [eapply go_proxy; [eapply X.PConnect|exact C1|split; [exists []; reflexivity|constructor]]|].
    eapply goes_app; [eapply go_proxy; [eapply (X.PWrite _ _ _ _ _ _ _ _ _ _ _ (firstn 20 wup)); [reflexivity|reflexivity|reflexivity|discriminate|exists (skipn 20 wup); vm_compute; reflexivity]|exact C1|split; [exists []; reflexivity|constructor]]|].
    apply (go_net _ _ [] (firstn 10 wup)). exists (skipn 10 (firstn 20 wup)). vm_compute. reflexivity. }
  assert (G2 : Goes (J cl (px 20 (uc [] (firstn 20 wup)) (X.THead 0 false)) (firstn 10 wup) s0) (J cl (px (List.length wup) (uc [] wup) (X.THead 0 false)) wup mid)).
  { eapply goes_app; [eapply go_proxy; [eapply (X.PWrite _ _ _ _ _ _ _ _ _ _ _ (skipn 20 wup)); [reflexivity|reflexivity|reflexivity|discriminate|apply starts_refl]|exact C1|split; [exists []; reflexivity|constructor]]|].
    eapply goes_app; [apply (go_net _ _ (firstn 10 wup) (skipn 10 wup)); exists []; vm_compute; reflexivity|].
    apply go_origin; [exact Z1|]. clear - Z2 C0. induction Z2 as [|b c _ IH S _]; [exact C0|exact (IH (covers_less _ _ _ _ S C0))]. }
  set (n2' := fun a b => N (Some (Obj s1' true false true [] false true ustart (Some m0') wupz)) None b false wupz a false kback [l'] [OutEv 0 true wtext Whole] F').
  assert (G3 : Goes (J cl (px (List.length wup) (uc [] wup) (X.THead 0 false)) wup mid) (J cl (px (List.length wup) (uc (firstn part wback) wup) (X.THead 0 false)) wup (n2' (firstn 40 wtext) (skipn 40 wtext)))).
  { eapply goes_app; [exact (go_origin _ _ _ _ _ Z2 C0)|].
    eapply goes_app; [eapply (go_answer _ _ _ _ (n2' [] wtext) wtext [] wpost wresp); [exact (NAnswer wtext [] false s1' false true ustart (Some m0') wupz None [] wupz [] false kback [l'] [] F' ltac:(discriminate))|exact wresp_ok|vm_compute; reflexivity| |vm_compute; reflexivity|cov Lo']|].
    { eexists. split; [reflexivity|]. split; [exact Mt'|]. split; [reflexivity|]. intros _. do 3 eexists. exact E1'. }
    eapply goes_app; [apply (go_origin _ _ _ _ (n2' (firstn 40 wtext) (skipn 40 wtext))); [apply zone; [exact (NSend cdo _ None (firstn 40 wtext) (skipn 40 wtext) wupz [] false kback [l'] _ F' ltac:(discriminate))|intros ? [= <-]; unfold Fine; cbn [o_c]; rewrite E1'; exact Logic.I]|cov Lo']|].
    apply go_proxy; [exact (X.PRecv cdw _ n1 [uc [] wup] [] (Some (X.Tx 0 wup (List.length wup) (X.THead 0 false))) 0 (uc [] wup) (firstn part wback) eq_refl eq_refl eq_refl ltac:(discriminate))|exact C1|split; [eexists; vm_compute; reflexivity|constructor]]. }
  destruct head_ok as (H1 & H2 & H3 & H4).
  set (kept' := N None (Some ukept) [] false wupz wtext false c0 [l'] [OutEv 0 true wtext Whole] (F' ++ [Kept 0])).
  assert (Fi : forall sn rs, Fine (o_c (Obj s1' true false sn rs false true ustart (Some m0') wupz))) by (intros; unfold Fine; cbn [o_c]; rewrite E1'; exact Logic.I).
  assert (G4 : Goes (J cl (px (List.length wup) (uc (firstn part wback) wup) (X.THead 0 false)) wup (n2' (firstn 40 wtext) (skipn 40 wtext))) (J cl (px (List.length wup) (uc wback wup) (X.THead 0 false)) wup kept')).
  { assert (Lk : lost (F' ++ [Kept 0]) = 0%Z) by (rewrite lost_app, Lo'; reflexivity).
    eapply goes_app; [apply (go_origin _ _ _ _ (n2' wtext [])); [apply zone; [exact (NSend cdo _ None (skipn 40 wtext) [] wupz (firstn 40 wtext) false kback [l'] _ F' ltac:(discriminate))|intros ? [= <-]; apply (Fi true [])]|cov Lo']|].
    eapply goes_app; [apply (go_origin _ _ _ _ kept'); [|cov Lk]|].
    { eapply zsides_app; [apply zone; [apply (NFinResp cdo); [reflexivity|discriminate|discriminate]|intros ? [= <-]; apply (Fi true [])]|]. apply zone; [|discriminate].
      eapply (NKeep cdo s1' _ m0' wupz None wupz); try reflexivity; try eassumption. }
    apply go_proxy; [exact (X.PRecv cdw _ n1 [uc (firstn part wback) wup] [] (Some (X.Tx 0 wup (List.length wup) (X.THead 0 false))) 0 (uc (firstn part wback) wup) (skipn part wback) eq_refl eq_refl eq_refl ltac:(discriminate))|exact C1|ucov 99]. }
  set (n3 := N (Some (Obj s1 true false true [] true true (start_in [] wreq fresh0) (Some m0) wreq)) None wdown false wreq [] false kback [l] [OutEv 0 true wdown Open] F).
  set (n4 := N (Some (Obj s1 true false true whello false true (start_in [] wreq fresh0) (Some m0) wreq)) None wdown false wreq [] false kback [l] [OutEv 0 true wtext Whole] F).
  set (u3 := X.Uc wback (List.length wdown) wup true [X.Att 0 0 wup] [X.Rd 0 None true 0]).
  set (n5 := N None (Some wkept) [] false wreq wtext false c0 [l] [OutEv 0 true wtext Whole] (F ++ [Kept 0])).
  assert (S6 : X.pstep cdw (ReqLineStep.zs hostb) (px (List.length wup) (uc wback wup) (X.THead 0 false)) (X.P n3 [u3] (Some (X.Tx 0 wup (List.length wup) (X.TBody 0 (X.FLen 5) X.Plain false))) [(0, Some (0, 0))])).
  { refine (eq_rect _ (X.pstep cdw (ReqLineStep.zs hostb) (px (List.length wup) (uc wback wup) (X.THead 0 false))) (X.PHead cdw (ReqLineStep.zs hostb) n1 n3 [uc wback wup] [] 0 wup (List.length wup) 0 false (uc wback wup) whead_read (X.Deci (Some 5%Z) false false) wpost o wline X.Plain [(n_length, [x35])] false [] [] [] eq_refl H1 _ _ H3 eq_refl Mt Ln eq_refl _ (Forall_nil _) _) _ _); [rewrite H2; discriminate|rewrite H2; discriminate|discriminate| |].
    - cbv zeta. rewrite (proj1 down_ok : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o) = wdown). exact (NAnswer wdown [] true s1 false true (start_in [] wreq fresh0) (Some m0) wreq None [] wreq [] false kback [l] [] F ltac:(discriminate)).
    - reflexivity. }
  assert (S7 : X.pstep cdw (ReqLineStep.zs hostb) (X.P n3 [u3] (Some (X.Tx 0 wup (List.length wup) (X.TBody 0 (X.FLen 5) X.Plain false))) [(0, Some (0, 0))]) (X.P n4 [wconn] (Some (X.Tx 0 wup (List.length wup) (X.TDone 0 false))) [(0, Some (0, 0))])).
  { refine (X.PData cdw (ReqLineStep.zs hostb) n3 n4 [u3] [(0, Some (0, 0))] 0 wup (List.length wup) 0 (X.FLen 5) X.Plain false u3 5 whello (X.FLen 0) eq_refl (X.EatLen 5 (SW.codes "hello") [] ltac:(discriminate) ltac:(vm_compute; discriminate)) _).
    cbv zeta. change (X.piece whello Whole n3 n4). apply (X.NPiece whello Whole s1 false [] true (start_in [] wreq fresh0) (Some m0) wreq None wdown wreq [] false kback [l] [] F 0 wdown). left. discriminate. }
  assert (C2 : covers_down n5 cl) by (apply cover_flat; [vm_compute; reflexivity|cbn [n5 s_octs]; rewrite lost_app, Lo; reflexivity]).
  assert (Sd : sides cdw n4 n5).
  { eapply SdS; [eapply SdS; [eapply SdS; [eapply SdS; [apply Sd0|]|]|]|].
    - exact (NPass cdw s1 true false true whello [] false true _ (Some m0) wreq None wdown wreq [] false kback [l] _ F ltac:(discriminate)).
    - exact (NSend cdw (Obj s1 true false true [] false true _ (Some m0) wreq) None wtext [] wreq [] false kback [l] _ F ltac:(discriminate)).
    - apply (NFinResp cdw); [reflexivity|discriminate|discriminate].
    - eapply (NKeep cdw s1 _ m0 wreq None wreq); try reflexivity; try eassumption. }
  assert (G5 : Goes (J cl (px (List.length wup) (uc wback wup) (X.THead 0 false)) wup kept') (J cl (X.P n5 [wconn] None [(0, Some (0, 0))]) wup kept')).
  { eapply goes_app; [apply (go_proxy _ _ _ _ _ S6); [cov Lo|ucov 99]|]. eapply goes_app; [apply (go_proxy _ _ _ _ _ S7); [cov Lo|ucov 99]|].
    eapply goes_app; [apply (go_proxy _ _ _ _ _ (X.PKeep cdw _ n4 [wconn] _ 0 wup 0 wconn eq_refl eq_refl)); [cov Lo|ucov 99]|]. apply (go_sides _ _ _ _ _ _ _ _ Sd C2). ucov 99. }
  do 4 eexists. split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact (goes_app _ _ _ G4 G5)|]. split; [|split; [|split; [|split]]].
  - split; [|reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity|reflexivity|reflexivity].
    apply XF.PxDown. refine (eq_rect _ (fun z => ngx_says _ n1 (Ends (rq 0) z)) (SayEnd _ n1 0 l eq_refl) _ _). cbn [l l_beg l_tb l_end]. unfold stands. rewrite E1. reflexivity.
  - split; [reflexivity|reflexivity|reflexivity|exists om; auto|auto].
  - assert (Er : forall s, s_lives s = [l'] -> ngx_says (cd_mem cdo) s (Ends (rq 0) (List.length wup))).
    { intros s Es. refine (eq_rect _ (fun z => ngx_says _ s (Ends (rq 0) z)) (SayEnd _ s 0 l' ltac:(rewrite Es; reflexivity)) _ _). cbn [l' l_beg l_tb l_end]. unfold stands. rewrite E1'. vm_compute. reflexivity. }
    split; [apply Er; reflexivity|reflexivity|reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity| |reflexivity]. eexists. split; [reflexivity|]. split; [reflexivity|]. split; [exact H4|reflexivity].
  - set (je := J cl _ wup kept'). assert (Eu : nth_error (X.p_cs (jo_px je)) 0 = Some wconn) by reflexivity. assert (Ee : nth_error (s_resp (X.p_n (jo_px je))) 0 = Some (OutEv 0 true wtext Whole)) by reflexivity. assert (Eo : nth_error (s_resp (jo_or je)) 0 = Some (OutEv 0 true wtext Whole)) by reflexivity.
    split.
    + split; [reflexivity|]. apply XF.PxDown. refine (eq_rect _ (fun z => ngx_says _ n5 (Ends (rq 0) z)) (SayEnd _ n5 0 l eq_refl) _ _). cbn [l l_beg l_tb l_end]. unfold stands. rewrite E1. reflexivity.
    + split; [reflexivity|]. split; apply XF.PxUp; [exact (XF.UqFrom _ _ _ 0 (X.Att 0 0 wup) Eu eq_refl)|exact (XF.UqEnds _ _ _ 0 (X.Att 0 0 wup) Eu eq_refl (le_n _))].
    + split; reflexivity.
    + split; [exact (SayBegin _ kept' 0 ustart wupz eq_refl)|]. split.
      * refine (eq_rect _ (fun z => ngx_says _ kept' (Ends (rq 0) z)) (SayEnd _ kept' 0 l' eq_refl) _ _). cbn [l' l_beg l_tb l_end]. unfold stands. rewrite E1'. vm_compute. reflexivity.
      * destruct Tk as (x & y & I). exists x, y. apply in_or_app. left. exact I.
    + split; [reflexivity|]. split; [exact (SayAnswers _ kept' 0 _ Eo)|]. split; [exact (SayKind _ kept' 0 _ Eo)|exact (SayRespEnd _ kept' 0 _ Eo eq_refl)].
    + split; [exists wconn; repeat split; reflexivity|]. split; apply XF.PxUp; [exact (XF.UsFor _ _ _ 0 (X.Rd 0 (Some (List.length wback)) true 0) Eu eq_refl)|exact (XF.UsEnds _ _ _ 0 (X.Rd 0 (Some (List.length wback)) true 0) _ Eu eq_refl eq_refl)].
    + split; [reflexivity|]. split; [apply (XF.PxFrom _ _ 0 0 0); left; reflexivity|]. split; apply XF.PxDown; [exact (SayAnswers _ n5 0 _ Ee)|exact (SayRespEnd _ n5 0 _ Ee eq_refl)].
    + do 3 (split; [reflexivity|]). split; [apply XF.PxDown|]; apply SayKept; apply in_or_app; right; left; reflexivity.
  - split; [|vm_compute; discriminate]. constructor; [|constructor]. cbn [l l_end]. exists wpost, [x2f], [([x48; x6f; x73; x74], [x61]); (n_length, [x32])]. split; [exists wline; split; [exact Ln|split; reflexivity]|]. split; [rewrite Ls; reflexivity|vm_compute; reflexivity].
Qed.

(** ** The theorems speak of this execution *)
Lemma cdw_contracts : RQ.Contracts cdw.
Proof.
  apply (RQ.Ct no_mod gHost (gCall 1001) (gDisp gT) gPrh gKeep _ _ (fun _ => False) [] (fun _ => False)); [exact (g_calls no_mod gT (S.run_table_exists no_mod))|auto|intros x ->; exact wkept_ok|intros x ->; vm_compute; lia|contradiction|auto].
Qed.
Lemma cdo_contracts : RQ.Contracts cdo.
Proof.
  apply (RQ.Ct no_mod gHost (gCall 1001) (gDisp gT) gPrh gKeep _ _ (fun _ => False) [] (fun _ => False)); [exact (g_calls no_mod gT (S.run_table_exists no_mod))|auto|intros x ->; exact ukept_ok|intros x ->; vm_compute; lia|contradiction|auto].
Qed.
Lemma cdo_expecting : RP.Expecting cdo. Proof. intros c []. Qed.
Lemma goes_reach a b : Goes a b -> RQ.Reach hostb (jo_px b) -> RQ.Reach hostb (jo_px a).
Proof. induction 1 as [|k l _ IH S]; [auto|]. intros R. apply IH. destruct S; cbn [jo_px] in *; try exact R. destruct (RP.asked_step _ _ _ _ H) as (M1 & M2). exact (RP.reach_less _ _ _ M1 M2 R). Qed.
Lemma start_run : jo_run PX ORG once [] start.
Proof. apply JoInit; [reflexivity|reflexivity|]. split; [exists []; reflexivity|vm_compute; discriminate]. Qed.
(** What the two general theorems say of one state of this system. *)
Definition Agree (j : joint PX ORG) : Prop :=
  (List.length (s_lives (jo_or j)) <= List.length (RQ.asked (jo_px j)) /\ forall n l, nth_error (s_lives (jo_or j)) n = Some l -> exists a, nth_error (RQ.asked (jo_px j)) n = Some a /\ RQ.SameRequest cdo hostb (jo_px j) n l a) /\
  (List.length (RP.answered (jo_px j)) <= List.length (s_resp (jo_or j)) /\ forall n r, nth_error (RP.answered (jo_px j)) n = Some r -> exists e, nth_error (s_resp (jo_or j)) n = Some e /\ RP.SameResponse hostb (jo_px j) (jo_or j) n r e).
Theorem agree_here j : Goes start j -> RQ.Reach hostb (jo_px j) -> Agree j.
Proof.
  intros G Rc. pose proof (goes_run _ _ start_run G) as Ru. assert (Nh : hostb <> []) by discriminate. split.
  - exact (RQ.request_agree cdw cdo hostb once [] cdw_contracts cdo_contracts Nh _ (RP.sized_joined _ _ _ _ _ _ Ru) Rc).
  - exact (RP.response_agree cdw cdo hostb once [] cdw_contracts cdo_contracts Nh cdo_expecting _ Ru Rc).
Qed.
Theorem exchange_fits : exists j1 j2 j3 j4, Sending j1 /\ Waiting j2 /\ Answering j3 /\ Completed j4 /\ Forall (fun j => Goes start j /\ RQ.Reach hostb (jo_px j) /\ Agree j) [j1; j2; j3; j4].
Proof.
  destruct exchange as (j1 & j2 & j3 & j4 & G1 & G2 & G3 & G4 & A1 & A2 & A3 & A4 & Rc). exists j1, j2, j3, j4. do 4 (split; [assumption|]).
  pose proof (goes_reach _ _ G4 Rc) as R3. pose proof (goes_reach _ _ G3 R3) as R2. pose proof (goes_reach _ _ G2 R2) as R1. pose proof (goes_app _ _ _ G1 G2) as H2. pose proof (goes_app _ _ _ H2 G3) as H3. pose proof (goes_app _ _ _ H3 G4) as H4.
  repeat (apply Forall_cons; [split; [assumption|split; [assumption|apply agree_here; assumption]]|]). apply Forall_nil.
Qed.
