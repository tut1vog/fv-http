(** * DELTA08: nginx reads a request, by itself

    A connection whose client sends one POST with a body of two octets.  The
    model runs on it from its first state, with functions [cdw] that keep
    the contracts of the C code ([IVNgxCallerRun]), and nothing else: no
    proxy and no other program is named.

    - [to_body]: up to the end of the body.  Both roles go on from here;
    - [origin_normal]: the origin answers, the response is written whole, and
      the connection is kept for the next request.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Module SW := NginxFV.SpecJoinWit.
Definition whead : list Z := Eval vm_compute in SW.line "POST / HTTP/1.1" ++ SW.field "Host" "a" ++ SW.field "Content-Length" "2" ++ [13; 10]%Z.
Definition wbody : list Z := Eval vm_compute in SW.codes "hi".
Definition wreq : list Z := whead ++ wbody.
(** The buffer as the parsers leave it, and what keepalive hands on. *)
Definition wmem : list Z := Eval vm_compute in SW.line "POST / HTTP/1.1" ++ SW.field_nul "Host" "a" ++ SW.field_nul "Content-Length" "2" ++ [13; 10]%Z ++ wbody.
Definition whand : SH.handoff := SH.mkHand wmem (List.length wreq) [] SI.new_request.
Definition wkept : SE.kept := SE.mkKept wmem (List.length whead) 2 whand.
Lemma wkept_ok : SE.kept_ok wkept. Proof. split; [reflexivity|]. split; reflexivity. Qed.
Definition cdw : code := Code Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (fun i => i = SI.new_request) (fun x => x = wkept) (fun _ => False) (fun _ => False) [].
Definition fresh0 : Q.req := Q.mkReq [] RL.fresh 0 0 S.hst0 (-1) 0 (-1) 0.

(** ** Steps of the caller in which nothing is read *)
Local Abbreviation Step := (CStep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Inductive quiet (P : cst -> cst -> Prop) : cst -> cst -> Prop :=
| Q0 s : quiet P s s
| Q1 s s' s'' : Step s s' -> P s s' -> got (c_ph s') = got (c_ph s) -> quiet P s' s'' -> quiet P s s''.
Definition Quick (s _ : cst) : Prop := forall h i, c_ph s <> PClose h i.
Definition Body (s s' : cst) : Prop := by_length s /\ by_length s' /\ Quick s s'.
Lemma quiet_norm P p p' q ls tr s : p = p' -> quiet P (St p' q ls tr) s -> quiet P (St p q ls tr) s. Proof. intros ->. exact (fun H => H). Qed.
Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|intros ? ?; discriminate|vm_compute; reflexivity|].
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].

(** What the parsers show of the head. *)
Definition wline : lobs := mkLobs 8 (RL.str "POST") 1001 (RL.str "/") (RL.str "/").
Definition wls : list S.line := [(SW.codes "Host", SW.codes "a"); (SW.codes "Content-Length", SW.codes "2")].
Definition wpost : bytes := [x50; x4f; x53; x54].
Lemma head_run : exists h k q lh tr, quiet Quick (start_in [] wreq fresh0) (St (PClose h k) q lh tr) /\ got (PClose h k) = wreq /\ gKeep (Q.ka_of q) 1%Z /\ Left (St (PClose h k) q lh tr) wkept /\
  exists c, body_of q h k = PLen c /\ Meth (St (PLen c) (with_keep q 1) lh (tr ++ [CaClose])) wpost /\ stands (St (PClose h k) q lh tr) = 45%Z /\ to_come (St (PLen c) (with_keep q 1) lh (tr ++ [CaClose])) = 2%Z /\
  exists ou tr', quiet Body (St (PLen c) (with_keep q 1) lh (tr ++ [CaClose])) (St (PEnd (EAcc wreq 47 ou)) (with_keep q 1) lh tr') /\ (Q.rq_cl q = 2%Z /\ Q.rq_ch q = 0%Z) /\ LineShown q wline /\ lh = wls.
Proof.
  do 5 eexists. split.
  { unfold start_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. step store. step (eapply SEmpty; vm_compute; reflexivity).
    step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]). norm. apply Q0. }
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  { do 2 eexists. split; [reflexivity|]. split; [split; vm_compute; try reflexivity; repeat split; discriminate|]. split; [vm_compute; discriminate|vm_compute; reflexivity]. }
  eexists. split; [vm_compute; reflexivity|]. split.
  { eexists. split; [do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|reflexivity]|vm_compute; reflexivity]. }
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. do 2 eexists. split; [|split; [split; vm_compute; reflexivity|split; [do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|vm_compute; reflexivity]|vm_compute; reflexivity]]].
  eapply Q1; [apply SLen; apply (BSC.LTake _ 2); vm_compute; [split; [reflexivity|discriminate]|discriminate]|split; [exact Logic.I|split; [exact Logic.I|intros ? ?; discriminate]]|vm_compute; reflexivity|].
  norm. eapply Q1; [apply SLenEnd; vm_compute; reflexivity|split; [exact Logic.I|split; [exact Logic.I|intros ? ?; discriminate]]|vm_compute; reflexivity|]. norm. apply Q0.
Qed.

(** ** The same in the model *)
Inductive sides (cd : code) (a : st) : st -> Prop := Sd0 : sides cd a a | SdS b c : sides cd a b -> side cd b c -> sides cd a c.
Lemma sides_app cd a b c : sides cd a b -> sides cd b c -> sides cd a c. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma lift_read a b lf sn rs mo kp bg at0 tb nx out g w t ls E F : quiet Quick a b ->
  sides cdw (N (Some (Obj a false lf sn rs mo kp bg at0 tb)) nx out false g w t c0 ls E F) (N (Some (Obj b false lf sn rs mo kp bg at0 tb)) nx out false g w t c0 ls E F).
Proof.
  intros R. induction R as [s|s s' s'' S P G R IH]; [apply Sd0|]. refine (sides_app _ _ _ _ (SdS _ _ _ _ (Sd0 _ _) _) IH).
  pose proof (NRead cdw s s' lf sn rs mo kp bg at0 tb nx out g w t c0 ls E F [] S P ltac:(rewrite app_nil_r; exact G) eq_refl) as X. rewrite app_nil_r in X. exact X.
Qed.
Lemma lift_body a b sn rs mo kp bg at0 tb nx out g w t k ls E F : quiet Body a b -> at_work k -> exists F', got (c_ph b) = got (c_ph a) /\
  sides cdw (N (Some (Obj a true true sn rs mo kp bg at0 tb)) nx out false g w t k ls E F) (N (Some (Obj b true true sn rs mo kp bg at0 tb)) nx out false g w t k ls E F').
Proof.
  intros R W. revert F. induction R as [s|s s' s'' S P G R IH]; intros F; [exists F; split; [reflexivity|apply Sd0]|]. destruct P as (B1 & B2 & P).
  pose proof (NBody cdw s s' sn rs mo kp bg at0 tb nx out g w t k ls E F [] S P ltac:(rewrite app_nil_r; exact G) B1 B2 W) as X. rewrite app_nil_r in X.
  match type of X with side _ _ (N _ _ _ _ _ _ _ _ _ _ ?f) => destruct (IH f) as (F' & G' & Y) end. exists F'. split; [congruence|]. exact (sides_app _ _ _ _ (SdS _ _ _ _ (Sd0 _ _) X) Y).
Qed.

Definition kback : ctl := with_call c1 (Back Processed).
(** The request is read whole, and the handler has the body. *)
Theorem to_body : exists s1 m0 F ou, let o := Obj s1 true false false [] false true (start_in [] wreq fresh0) (Some m0) wreq in let l := Life (start_in [] wreq fresh0) m0 s1 wreq wreq in
  sides cdw s0 (N (Some o) None [] false wreq [] false kback [l] [] F) /\ c_ph s1 = PEnd (EAcc wreq 47 ou) /\ Meth s1 wpost /\ Left m0 wkept /\ got (c_ph s1) = got (c_ph m0) /\ stands m0 = 45%Z /\ (Q.rq_cl (c_rq s1) = 2%Z /\ Q.rq_ch (c_rq s1) = 0%Z) /\ got (c_ph s1) = wreq /\
  LineShown (c_rq s1) wline /\ c_ls s1 = wls.
Proof.
  destruct head_run as (h & k & q & lh & tr & R1 & G1 & Kr & Lf & c & Bo & Mt & Sm & Tc & ou & tr' & R2 & Cl & Vr). set (m0 := St (PClose h k) q lh tr) in *. set (s1 := St (PEnd (EAcc wreq 47 ou)) (with_keep q 1) lh tr').
  destruct (lift_body _ _ false [] false true (start_in [] wreq fresh0) (Some m0) wreq None [] wreq [] false (with_call c1 (Inside Processed)) [] [] [] R2 ltac:(split; [split; reflexivity|left; eexists; reflexivity])) as (F & G2 & B).
  exists s1, m0, F, ou. cbv zeta. split; [|split; [reflexivity|split; [exact Mt|split; [exact Lf|split; [|split; [exact Sm|split; [exact Cl|split; [reflexivity|exact Vr]]]]]]]]; [|exact (eq_sym G1)].
  eapply SdS; [|refine (NBodyEnd cdw s1 false [] false true (start_in [] wreq fresh0) m0 wreq None [] wreq [] false (with_call c1 (Inside Processed)) [] [] F _ _); [do 3 eexists; reflexivity|split; [split; reflexivity|left; eexists; reflexivity]]].
  refine (sides_app _ _ _ _ _ B). eapply SdS; [|apply NCall; reflexivity].
  eapply SdS; [|pose proof (NHandler cdw h k q lh tr true false [] false false (start_in [] wreq fresh0) None wreq None [] wreq [] false c0 [] [] [] 1 Kr) as X; cbv zeta in X; rewrite Bo in X; exact (X Logic.I eq_refl)].
  refine (sides_app _ _ _ _ _ (lift_read _ _ true false [] false false (start_in [] wreq fresh0) None wreq None [] wreq [] false [] [] [] R1)).
  eapply SdS; [apply Sd0|]. refine (NNew cdw None [] [] [] false c0 [] [] [] _ wreq _ eq_refl). apply (StFirst cdw SI.new_request); [reflexivity|]. repeat split.
Qed.

(** ** The origin *)
Definition wresp : resp := Resp 200 [x4f; x4b] [] [] true [] [x68; x65; x6c; x6c; x6f].
Lemma wresp_ok : resp_ok wresp. Proof. split; try reflexivity; [cbn; lia|discriminate]. Qed.
Definition wtext : bytes := Eval vm_compute in resp_text wpost wresp.
Lemma origin_sides cd a b : origin_run cd a -> sides cd a b -> origin_run cd b.
Proof. intros A. induction 1 as [|b c _ IH S]; [exact A|]. exact (ORS _ _ _ IH (OSide _ _ _ S)). Qed.
Theorem origin_normal : exists s, origin_run cdw s /\ s_got s = wreq /\ s_wire s = wtext /\ s_shut s = false /\ let says := ngx_says (cd_mem cdw) s in
  says (Begins (rq 0) 0) /\ says (Ends (rq 0) 47) /\ says (Answers (rs 0) (rq 0)) /\ says (IsKind (rs 0) Final) /\ says (Begins (rs 0) 0) /\ says (Ends (rs 0) (List.length wtext)) /\ says (GoesOn Down 0).
Proof.
  destruct to_body as (s1 & m0 & F & ou & R & E1 & Mt & Lf & Gg & _). cbv zeta in R. set (l := Life _ _ _ _ _) in R.
  eexists. split; [|split; [|split; [|split]]].
  - eapply ORS; [eapply origin_sides; [eapply ORS; [exact (origin_sides _ _ _ (OR0 _) R)|]|]|].
    + eapply (OAnswer _ _ _ wtext [] wpost wresp); [apply NAnswer; discriminate|exact wresp_ok|vm_compute; reflexivity| |vm_compute; reflexivity]. eexists. split; [reflexivity|]. split; [exact Mt|]. split; [reflexivity|]. intros _. do 3 eexists. exact E1.
    + eapply SdS; [eapply SdS; [apply Sd0|]|]; [pose proof (NSend cdw (Obj s1 true false true [] false true (start_in [] wreq fresh0) (Some m0) wreq) None wtext [] wreq [] false kback [l] [OutEv 0 true (wtext ++ []) Whole] F) as X; rewrite !app_nil_r in *; exact (X ltac:(discriminate))|].
      apply (NFinResp cdw); [reflexivity|discriminate|discriminate].
    + apply OSide. eapply (NKeep cdw s1 _ m0 wreq None wreq); try reflexivity; try eassumption.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - cbv zeta. split; [|split; [|split; [|split; [|split; [|split]]]]].
    + refine (SayBegin _ _ 0 (start_in [] wreq fresh0) wreq _). reflexivity.
    + match goal with |- ngx_says _ ?s _ => refine (eq_rect _ (fun z => ngx_says _ s (Ends (rq 0) z)) (SayEnd _ s 0 l eq_refl) _ _) end. cbn [l l_beg l_tb l_end]. unfold stands. rewrite E1. reflexivity.
    + match goal with |- ngx_says _ ?s _ => exact (SayAnswers _ s 0 (OutEv 0 true (wtext ++ []) Whole) eq_refl) end.
    + match goal with |- ngx_says _ ?s _ => exact (SayKind _ s 0 (OutEv 0 true (wtext ++ []) Whole) eq_refl) end.
    + match goal with |- ngx_says _ ?s _ => exact (SayResp _ s 0 (OutEv 0 true (wtext ++ []) Whole) eq_refl) end.
    + match goal with |- ngx_says _ ?s _ => exact (SayRespEnd _ s 0 (OutEv 0 true (wtext ++ []) Whole) eq_refl eq_refl) end.
    + apply SayKept. cbn [s_octs]. apply in_or_app. right. left. reflexivity.
Qed.
