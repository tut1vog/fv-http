(** * DELTA53, DELTA55, DELTA56: a refusal, HTTP/0.9 and HTTP/1.0 at the proxy

    Executions of [NgxProxyWide.pwide] from the first state.  The octets of
    the server are given; no model of a server is used.

    - [proxy_refuses]: a line that is no request.  The client gets the page,
      no server is asked, and the connection is closed;
    - [proxy_nine]: "GET /" without a version.  The server gets a request of
      HTTP/1.1, and gives a head and a body; the client gets the body and no
      head;
    - [proxy_ten]: a request of HTTP/1.0 without a Host.  The server gets one
      of HTTP/1.1 with one, and gives its body in chunks; the client gets it
      without them, and its end is the end of the connection;
    - [proxy_ten_kept]: with "Connection: keep-alive" and a response with a
      length, the connection goes on.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From NginxFV Require SpecRequestInit SpecRequestLine SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse NgxRefuseNormal.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyNormal NgxProxyWide.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation Clo := IVNgxCaller.PClose.

(** ** Tools *)
Lemma headed_more n n' : Headed n n' -> List.length (s_resp n') = S (List.length (s_resp n)).
Proof. intros (h & b & u & A). destruct A. subst a. cbn [s_resp]. rewrite length_app. cbn. lia. Qed.
Lemma side_unheaded cd n n' : side cd n n' -> ~ Headed n n'.
Proof.
  intros S (h & b & u & A). assert (E : exists x, s_resp n' = s_resp n ++ [OutEv (now n) true x (if u then Open else Whole)]) by (destruct A; eexists; reflexivity).
  destruct E as (x & E). destruct S; cbn [s_resp] in E; try (apply (f_equal (@List.length out_ev)) in E; rewrite length_app in E; cbn in E; lia).
  apply app_inv_head in E. discriminate E.
Qed.
Section LIFT.
Variables (cd : code) (host : list Z).
Local Abbreviation Wide := (pwide_run cd host).
Lemma pw_side a b cs t sr : Wide (P a cs t sr) -> side cd a b -> Wide (P b cs t sr).
Proof. intros R S. refine (PWS _ _ _ _ R (WBase _ _ _ _ (PSide _ _ _ _ _ _ _ S) _)). intros _. exact (side_unheaded _ _ _ S). Qed.
Lemma pw_sides a b cs t sr : Wide (P a cs t sr) -> sides cd a b -> Wide (P b cs t sr).
Proof. intros R. induction 1 as [|b c _ IH S]; [exact R|exact (pw_side _ _ _ _ _ IH S)]. Qed.
Lemma pw_same n cs t sr cs' t' sr' : Wide (P n cs t sr) -> pstep cd host (P n cs t sr) (P n cs' t' sr') -> Wide (P n cs' t' sr').
Proof. intros R S. refine (PWS _ _ _ _ R (WBase _ _ _ _ S _)). intros _ A. apply headed_more in A. cbn [p_n] in A. lia. Qed.
Lemma pw_piece n n' x u cs t sr cs' t' sr' : Wide (P n cs t sr) -> pstep cd host (P n cs t sr) (P n' cs' t' sr') -> piece x u n n' -> Wide (P n' cs' t' sr').
Proof. intros R S Pc. refine (PWS _ _ _ _ R (WBase _ _ _ _ S _)). intros _ A. apply headed_more in A. cbn [p_n] in A. destruct Pc. cbn [s_resp] in A. rewrite !length_app in A. cbn in A. lia. Qed.
End LIFT.

(** ** A refusal *)
Theorem proxy_refuses : exists s, pwide_run cdw whost s /\ s_got (p_n s) = bad_line /\ s_wire (p_n s) = refusal false false (refuser 400) /\ s_resp (p_n s) = [OutEv 0 true (refusal false false (refuser 400)) Whole] /\
  s_lives (p_n s) = [] /\ p_cs s = [] /\ p_tx s = None /\ p_src s = [(0, None)] /\ s_shut (p_n s) = true.
Proof.
  set (x := refusal false false (refuser 400)). assert (Nx : x <> []) by (vm_compute; discriminate). set (b := start_in [] bad_line fresh0).
  assert (R0 : pwide_run cdw whost (P (N (Some (Obj b false true false [] false false b None bad_line)) None [] false bad_line [] false c0 [] [] []) [] None [])).
  { eapply pw_side; [apply PW0|]. refine (NNew cdw None [] [] [] false c0 [] [] [] _ bad_line _ eq_refl). apply (StFirst cdw SI.new_request); [reflexivity|]. repeat split. }
  set (s2 := St (PEnd (ELine bad_line (RL.r_rc (line_call (CL.Cfg bad_line 0 0 RL.PNull 0 RL.fresh))))) fresh0 [] []).
  assert (Rf : refuses cdw b s2 400 false false) by (refine (RfLine cdw (CL.Cfg bad_line 0 0 RL.PNull 0 RL.fresh) fresh0 [] [] _ _); vm_compute; discriminate).
  pose proof (LRefuse cdw b s2 400 false false false b None bad_line None [] bad_line [] false [] [] [] x [] (refuser 400) Rf (refuser_ok 400 ltac:(lia)) eq_refl ltac:(cbn; lia) eq_refl (app_nil_r _) Nx ltac:(reflexivity)) as L.
  eexists. split; [eapply pw_sides; [eapply PWS; [exact R0|apply WRefuse; [exact L|]]|]|].
  - intros (o & v & E & _ & P). injection E as <-. vm_compute in P. discriminate P.
  - rewrite !app_nil_r. eapply SdS; [eapply SdS; [eapply SdS; [eapply SdS; [apply Sd0|]|]|]|].
    + pose proof (NSend cdw (Obj s2 false true true [] false false b None bad_line) None x [] bad_line [] false kr [] [OutEv 0 true x Whole] [] Nx) as X. rewrite app_nil_r in X. exact X.
    + apply NFinResp; [reflexivity|discriminate|discriminate].
    + apply NLinger. reflexivity.
    + apply NShut.
  - cbn. repeat split.
Qed.

(** ** Requests without a body *)
Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|intros ? ?; discriminate|vm_compute; reflexivity|].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac line := do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|vm_compute; reflexivity].
Definition get : bytes := [x47; x45; x54].
(** As [to_body], for [w] with no body, up to the handler at rest. *)
Section BARE.
Variables (x : SE.kept) (w : list Z).
Definition cdk : code := Code Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (fun i => i = SI.new_request) (fun y => y = x) (fun _ => False) (fun _ => False) [].
Lemma lift_k a b lf sn rs mo kp bg at0 tb nx out g w1 t ls E F : quiet Quick a b ->
  sides cdk (N (Some (Obj a false lf sn rs mo kp bg at0 tb)) nx out false g w1 t c0 ls E F) (N (Some (Obj b false lf sn rs mo kp bg at0 tb)) nx out false g w1 t c0 ls E F).
Proof.
  intros R. induction R as [s|s s' s'' S P G R IH]; [apply Sd0|]. refine (sides_app _ _ _ _ (SdS _ _ _ _ (Sd0 _ _) _) IH).
  pose proof (NRead cdk s s' lf sn rs mo kp bg at0 tb nx out g w1 t c0 ls E F [] S P ltac:(rewrite app_nil_r; exact G) eq_refl) as X. rewrite app_nil_r in X. exact X.
Qed.
Lemma begin_k : sides cdk s0 (N (Some (Obj (start_in [] w fresh0) false true false [] false false (start_in [] w fresh0) None w)) None [] false w [] false c0 [] [] []).
Proof. eapply SdS; [apply Sd0|]. refine (NNew cdk None [] [] [] false c0 [] [] [] _ w _ eq_refl). apply (StFirst cdk SI.new_request); [reflexivity|]. repeat split. Qed.
Lemma to_handler m0 s1 r h k q lh tr : m0 = St (Clo h k) q lh tr -> s1 = St (body_of q h k) (with_keep q r) lh (tr ++ [CaClose]) -> quiet Quick (start_in [] w fresh0) m0 -> gKeep (Q.ka_of q) r -> whole s1 ->
  let b := start_in [] w fresh0 in sides cdk s0 (N (Some (Obj s1 true false false [] false (negb (r =? 0)%Z) b (Some m0) w)) None [] false w [] false kback [Life b m0 s1 w w] [] []).
Proof.
  intros Em Es Q K Wh. cbv zeta. refine (sides_app _ _ _ _ begin_k (sides_app _ _ _ _ (lift_k _ _ true false [] false false _ None w None [] w [] false [] [] [] Q) _)). subst m0.
  eapply SdS; [eapply SdS; [eapply SdS; [apply Sd0|]|]|].
  - pose proof (NHandler cdk h k q lh tr true false [] false false (start_in [] w fresh0) None w None [] w [] false c0 [] [] [] r K) as X. cbv zeta in X. rewrite <- Es in X. apply X; [|reflexivity]. destruct Wh as (? & ? & ? & E). unfold by_length. rewrite E. exact Logic.I.
  - apply (NCall cdk _ _ _ _ _ _ _ _ _ _ Processed); reflexivity.
  - pose proof (NBodyEnd cdk s1 false [] false (negb (r =? 0)%Z) (start_in [] w fresh0) (St (Clo h k) q lh tr) w None [] w [] false (with_call c1 (Inside Processed)) [] [] [] Wh) as X. apply X. split; [split; reflexivity|left; eexists; reflexivity].
Qed.
End BARE.

(** ** HTTP/1.0 *)
Definition ten : list Z := Eval vm_compute in SW.line "GET / HTTP/1.0" ++ [13; 10]%Z.
Definition ten_kept : list Z := Eval vm_compute in SW.line "GET / HTTP/1.0" ++ SW.field "Connection" "keep-alive" ++ [13; 10]%Z.
Definition ten_line : lobs := mkLobs 2 (RL.str "GET") 1000 (RL.str "/") (RL.str "/").
(** The text that nginx makes of both, and of "GET /". *)
Definition get_up : bytes := Eval vm_compute in zoct (SW.line "GET / HTTP/1.1" ++ SW.field "Host" " backend" ++ [13; 10]%Z).
Definition none_kept : SE.kept := SE.mkKept [] 0 0 (SH.mkHand [] 0 [] SI.new_request).
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [apply HK.HpNone; left; vm_compute; reflexivity|vm_compute; discriminate].
Theorem ten_read x : exists m0 s1, let o := Obj s1 true false false [] false false (start_in [] ten fresh0) (Some m0) ten in let l := Life (start_in [] ten fresh0) m0 s1 ten ten in
  sides (cdk x) s0 (N (Some o) None [] false ten [] false kback [l] [] []) /\ Meth s1 get /\ LineShown (c_rq s1) ten_line /\ up_text whost o get_up /\ whole s1.
Proof.
  assert (A : exists h k q lh tr, quiet Quick (start_in [] ten fresh0) (St (Clo h k) q lh tr) /\ gKeep (Q.ka_of q) 0%Z /\ let s1 := St (body_of q h k) (with_keep q 0) lh (tr ++ [CaClose]) in whole s1 /\ Meth s1 get /\ LineShown (c_rq s1) ten_line /\
    up_text whost (Obj s1 true false false [] false false (start_in [] ten fresh0) (Some (St (Clo h k) q lh tr)) ten) get_up).
  { do 5 eexists. split.
    { unfold start_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step (eapply SEmpty; vm_compute; reflexivity). step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]). norm. apply Q0. }
    split; [vm_compute; reflexivity|]. cbv zeta. split; [do 3 eexists; vm_compute; reflexivity|]. split; [eexists; split; [line|vm_compute; reflexivity]|]. split; [line|]. exists ten_line. split; [line|vm_compute; reflexivity]. }
  destruct A as (h & k & q & lh & tr & Q & K & Wh & Me & Ln & Up). eexists _, _. cbv zeta. split; [exact (to_handler x ten _ _ 0 h k q lh tr eq_refl eq_refl Q K Wh)|]. auto.
Qed.

(** The request is made and written on a new connection, and [back] comes. *)
Section ASK.
Variables (cd : code) (n : st) (o : obj) (x : bytes) (back : list Z).
Lemma asked_up : pwide_run cd whost (P n [] None []) -> s_shut n = false -> s_cur n = Some o -> o_hand o = true -> o_left o = false -> o_sent o = false -> k_call (s_ctl n) = Back Processed -> up_text whost o x -> x <> [] -> back <> [] ->
  pwide_run cd whost (P n [Uc back 0 x true [Att (now n) 0 x] []] (Some (Tx (now n) x (List.length x) (THead 0 false))) []).
Proof.
  intros R H1 H2 H3 H4 H5 H6 U Nx Nb. eapply pw_same; [eapply pw_same; [eapply pw_same; [eapply pw_same; [exact R|eapply PStart; eassumption]|apply PConnect]|eapply (PWrite _ _ _ _ _ _ _ _ _ _ _ x); [reflexivity|reflexivity|reflexivity|exact Nx|exists []; rewrite app_nil_r; reflexivity]]|].
  exact (PRecv cd whost n [Uc [] 0 x true [Att (now n) 0 x] []] [] (Some (Tx (now n) x (List.length x) (THead 0 false))) 0 (Uc [] 0 x true [Att (now n) 0 x] []) back eq_refl eq_refl eq_refl Nb).
Qed.
End ASK.

(** The server gives its body in chunks. *)
Definition chd : list Z := Eval vm_compute in SW.line "HTTP/1.1 200 OK" ++ SW.field "Transfer-Encoding" " chunked" ++ [13; 10]%Z.
Definition cbody : list Z := Eval vm_compute in SW.line "5" ++ SW.line "hello" ++ SW.line "0" ++ [13; 10]%Z.
Definition cback : list Z := Eval vm_compute in chd ++ cbody.
Definition chead_read : uhead := Eval vm_compute in match read_head cback with Some h => h | None => Uh 0 [] 0 [] 0 end.
Lemma chead_ok : read_head cback = Some chead_read /\ uh_code chead_read = 200%Z /\ decide_head chead_read = Some (Deci None true false) /\ uh_len chead_read = List.length chd. Proof. vm_compute. auto. Qed.
Definition cdown : bytes := Eval vm_compute in zoct (SW.line "HTTP/1.1 200 OK" ++ SW.field "Connection" " close" ++ [13; 10]%Z).
Definition cconn : uconn := Uc cback (List.length cback) get_up true [Att 0 0 get_up] [Rd 0 (Some (List.length cback)) true 0].
Theorem proxy_ten : exists s, pwide_run cdw whost s /\ s_got (p_n s) = ten /\ p_cs s = [cconn] /\ p_tx s = None /\ s_wire (p_n s) = cdown ++ whello /\ s_shut (p_n s) = true /\
  p_src s = [(0, Some (0, 0))] /\ s_resp (p_n s) = [OutEv 0 true (cdown ++ whello) Whole] /\ (forall i, ~ In (Kept i) (s_octs (p_n s))).
Proof.
  destruct (ten_read wkept) as (m0 & s1 & R & Mt & Ln & Up & Wh). cbv zeta in R. set (l := Life _ _ _ _ _) in R. set (o := Obj s1 true false false [] false false _ _ _) in *. set (n1 := N (Some o) None [] false ten [] false kback [l] [] []) in *.
  destruct chead_ok as (H1 & H2 & H3 & H4). set (uw := Uc cback 0 get_up true [Att 0 0 get_up] []).
  assert (R1 : pwide_run cdw whost (P n1 [] None [])) by exact (pw_sides _ _ _ _ _ _ _ (PW0 _ _) R).
  pose proof (asked_up cdw n1 o get_up cback R1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Up ltac:(discriminate) ltac:(discriminate)) as R2. clear R R1. change (now n1) with 0 in R2.
  set (n2 := N (Some (Obj s1 true false true [] true false (start_in [] ten fresh0) (Some m0) ten)) None cdown false ten [] false kback [l] [OutEv 0 true cdown Open] []).
  assert (R3 : pwide_run cdw whost (P n2 [Uc cback (List.length chd) get_up true [Att 0 0 get_up] [Rd 0 None true 0]] (Some (Tx 0 get_up (List.length get_up) (TBody 0 (FChunk CK.CStart 0) Plain false))) [(0, Some (0, 0))])).
  { refine (PWS _ _ _ _ R2 (WBase _ _ _ _ _ _)); [|intros (o' & v & E & _ & P); injection E as <-; destruct Wh as (? & ? & ? & Wh); cbn [o o_c] in P; congruence].
    refine (eq_rect _ (pstep cdw whost (P n1 _ _ _)) (PHead cdw whost n1 n2 [uw] [] 0 get_up (List.length get_up) 0 false uw chead_read (Deci None true false) get o ten_line Plain [] true [] [] [] eq_refl H1 _ _ H3 eq_refl Mt Ln eq_refl _ (Forall_nil _) _) _ _); [rewrite H2; discriminate|rewrite H2; discriminate|reflexivity| |reflexivity].
    exact (NAnswer cdown [] true s1 false false (start_in [] ten fresh0) (Some m0) ten None [] ten [] false kback [l] [] [] ltac:(discriminate)). }
  set (n3 := N (Some (Obj s1 true false true whello true false (start_in [] ten fresh0) (Some m0) ten)) None cdown false ten [] false kback [l] [OutEv 0 true (cdown ++ whello) Open] []).
  set (ua := Uc cback (List.length chd) get_up true [Att 0 0 get_up] [Rd 0 None true 0]). set (ub := Uc cback (List.length chd + 8) get_up true [Att 0 0 get_up] [Rd 0 None true 0]). set (cs3 := [ub]).
  assert (R4 : exists q, pwide_run cdw whost (P n3 cs3 (Some (Tx 0 get_up (List.length get_up) (TBody 0 (FChunk q 0) Plain false))) [(0, Some (0, 0))]) /\ eat (FChunk q 0) (skipn 8 cbody) 7 [] (FLen 0)).
  { eexists. split.
    - assert (Pc : piece whello Open n2 n3) by (refine (NPiece _ _ s1 false [] false _ _ _ _ _ _ _ _ _ _ [] _ 0 _ _); left; discriminate).
      refine (pw_piece _ _ _ _ _ _ _ _ _ _ _ _ R3 _ Pc). refine (PData cdw whost n2 n3 [ua] _ 0 get_up _ 0 _ Plain false ua 8 whello (FChunk _ 0) eq_refl _ _).
      + refine (EatChunk CK.CStart 0 cbody 3 _ 5 _ _); [vm_compute; reflexivity|vm_compute; discriminate].
      + right. split; [discriminate|exact Pc].
    - refine (EatDone _ 0 _ 6 _ _). vm_compute. reflexivity. }
  destruct R4 as (q & R4 & Ea).
  set (n4 := N (Some (Obj s1 true false true whello false false (start_in [] ten fresh0) (Some m0) ten)) None cdown false ten [] false kback [l] [OutEv 0 true (cdown ++ whello) Whole] []).
  assert (R5 : pwide_run cdw whost (P n4 [cconn] None [(0, Some (0, 0))])).
  { assert (Pc : piece [] Whole n3 n4) by (refine (NPiece _ _ s1 false whello false _ _ _ _ _ _ _ _ _ _ [] _ 0 _ _); right; discriminate).
    eapply pw_same; [refine (pw_piece _ _ _ _ _ _ _ _ _ _ _ _ R4 (PData cdw whost n3 n4 [ub] _ 0 get_up _ 0 _ Plain false ub 7 [] (FLen 0) eq_refl Ea Pc) Pc)|].
    exact (PKeep cdw whost n4 [cconn] _ 0 get_up 0 cconn eq_refl eq_refl). }
  eexists. split; [eapply pw_sides; [exact R5|]|].
  { eapply SdS; [eapply SdS; [eapply SdS; [eapply SdS; [eapply SdS; [apply Sd0|]|]|]|]|].
    - exact (NPass cdw s1 true false true whello [] false false _ (Some m0) ten None cdown ten [] false kback [l] _ [] ltac:(discriminate)).
    - exact (NSend cdw (Obj s1 true false true [] false false _ (Some m0) ten) None (cdown ++ whello) [] ten [] false kback [l] _ [] ltac:(discriminate)).
    - apply (NFinResp cdw); [reflexivity|discriminate|discriminate].
    - apply NLinger. reflexivity.
    - apply NShut. }
  cbn. repeat split. intros i [H|[]]. discriminate H.
Qed.

(** ** HTTP/1.0 with keep-alive *)
Definition ten_mem : list Z := Eval vm_compute in SW.line "GET / HTTP/1.0" ++ SW.field_nul "Connection" "keep-alive" ++ [13; 10]%Z.
Definition ten_rec : SE.kept := SE.mkKept ten_mem (List.length ten_kept) (-1) (SH.mkHand ten_mem (List.length ten_kept) [] SI.new_request).
Definition gconn : uconn := Uc wback (List.length wback) get_up true [Att 0 0 get_up] [Rd 0 (Some (List.length wback)) true 0].
Theorem proxy_ten_kept : exists s, pwide_run (cdk ten_rec) whost s /\ s_got (p_n s) = ten_kept /\ p_cs s = [gconn] /\ p_tx s = None /\ s_wire (p_n s) = wdown ++ whello /\ s_shut (p_n s) = false /\
  p_src s = [(0, Some (0, 0))] /\ s_resp (p_n s) = [OutEv 0 true (wdown ++ whello) Whole] /\ In (Kept 0) (s_octs (p_n s)) /\ s_cur (p_n s) = None.
Proof.
  assert (A : exists h k q lh tr, quiet Quick (start_in [] ten_kept fresh0) (St (Clo h k) q lh tr) /\ gKeep (Q.ka_of q) 1%Z /\ Left (St (Clo h k) q lh tr) ten_rec /\ let s1 := St (body_of q h k) (with_keep q 1) lh (tr ++ [CaClose]) in whole s1 /\ got (c_ph s1) = got (Clo h k) /\ Meth s1 get /\ LineShown (c_rq s1) ten_line /\
    up_text whost (Obj s1 true false false [] false true (start_in [] ten_kept fresh0) (Some (St (Clo h k) q lh tr)) ten_kept) get_up).
  { do 5 eexists. split.
    { unfold start_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. step (eapply SEmpty; vm_compute; reflexivity). step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]). norm. apply Q0. }
    split; [vm_compute; reflexivity|]. split; [do 2 eexists; split; [reflexivity|]; split; [split; vm_compute; try reflexivity; repeat split; discriminate|]; split; [vm_compute; discriminate|vm_compute; reflexivity]|].
    cbv zeta. split; [do 3 eexists; vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [eexists; split; [line|vm_compute; reflexivity]|]. split; [line|]. exists ten_line. split; [line|vm_compute; reflexivity]. }
  destruct A as (h & k & q & lh & tr & Q & K & Lf & Wh & Gt & Mt & Ln & Up). pose proof (to_handler ten_rec ten_kept _ _ 1 h k q lh tr eq_refl eq_refl Q K Wh) as R. cbv zeta in R, Up, Wh, Gt, Mt, Ln.
  set (m0 := St (Clo h k) q lh tr) in *. set (s1 := St (body_of q h k) (with_keep q 1) lh (tr ++ [CaClose])) in *. set (l := Life _ _ _ _ _) in R. change (negb (1 =? 0)%Z) with true in R. set (o := Obj s1 true false false [] false true _ _ _) in *. set (n1 := N (Some o) None [] false ten_kept [] false kback [l] [] []) in *. set (cd := cdk ten_rec) in *.
  destruct head_ok as (H1 & H2 & H3 & H4). set (uw := Uc wback 0 get_up true [Att 0 0 get_up] []). set (b := start_in [] ten_kept fresh0) in *.
  assert (R1 : pwide_run cd whost (P n1 [] None [])) by exact (pw_sides _ _ _ _ _ _ _ (PW0 _ _) R).
  pose proof (asked_up cd n1 o get_up wback R1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Up ltac:(discriminate) ltac:(discriminate)) as R2. clear R R1. change (now n1) with 0 in R2.
  set (n2 := N (Some (Obj s1 true false true [] true true b (Some m0) ten_kept)) None wdown false ten_kept [] false kback [l] [OutEv 0 true wdown Open] []).
  set (ua := Uc wback (List.length whd) get_up true [Att 0 0 get_up] [Rd 0 None true 0]).
  assert (R3 : pwide_run cd whost (P n2 [ua] (Some (Tx 0 get_up (List.length get_up) (TBody 0 (FLen 5) Plain false))) [(0, Some (0, 0))])).
  { refine (PWS _ _ _ _ R2 (WBase _ _ _ _ _ _)); [|intros (o' & v & E & _ & P); injection E as <-; destruct Wh as (? & ? & ? & Wh); cbn [o o_c] in P; congruence].
    refine (eq_rect _ (pstep cd whost (P n1 _ _ _)) (PHead cd whost n1 n2 [uw] [] 0 get_up (List.length get_up) 0 false uw whead_read (Deci (Some 5%Z) false false) get o ten_line Plain [(n_length, [x35])] false [([x53; x65; x72; x76; x65; x72], [x73])] [] [] eq_refl H1 _ _ H3 eq_refl Mt Ln eq_refl _ _ _) _ _); [rewrite H2; discriminate|rewrite H2; discriminate|discriminate| | |cbv zeta; rewrite H4; reflexivity].
    - cbn [app]. apply Forall_cons; [|apply Forall_nil]. left. eexists. split; [left; reflexivity|]. split; [reflexivity|]. vm_compute. intuition discriminate.
    - exact (NAnswer wdown [] true s1 false true b (Some m0) ten_kept None [] ten_kept [] false kback [l] [] [] ltac:(discriminate)). }
  set (n3 := N (Some (Obj s1 true false true whello false true b (Some m0) ten_kept)) None wdown false ten_kept [] false kback [l] [OutEv 0 true (wdown ++ whello) Whole] []).
  assert (R4 : pwide_run cd whost (P n3 [gconn] None [(0, Some (0, 0))])).
  { assert (Pc : piece whello Whole n2 n3) by (refine (NPiece _ _ s1 false [] true _ _ _ _ _ _ _ _ _ _ [] _ 0 _ _); left; discriminate).
    eapply pw_same; [refine (pw_piece _ _ _ _ _ _ _ _ _ _ _ _ R3 (PData cd whost n2 n3 [ua] _ 0 get_up _ 0 _ Plain false ua 5 whello (FLen 0) eq_refl (EatLen 5 (SW.codes "hello") [] ltac:(discriminate) ltac:(vm_compute; discriminate)) Pc) Pc)|].
    exact (PKeep cd whost n3 [gconn] _ 0 get_up 0 gconn eq_refl eq_refl). }
  eexists. split; [eapply pw_sides; [exact R4|]|].
  { eapply SdS; [eapply SdS; [eapply SdS; [eapply SdS; [apply Sd0|]|]|]|].
    - exact (NPass cd s1 true false true whello [] false true _ (Some m0) ten_kept None wdown ten_kept [] false kback [l] _ [] ltac:(discriminate)).
    - exact (NSend cd (Obj s1 true false true [] false true _ (Some m0) ten_kept) None (wdown ++ whello) [] ten_kept [] false kback [l] _ [] ltac:(discriminate)).
    - apply (NFinResp cd); [reflexivity|discriminate|discriminate].
    - eapply (NKeep cd s1 _ m0 ten_kept None ten_kept); try reflexivity; try eassumption. }
  cbn. repeat split. left. reflexivity.
Qed.

(** ** HTTP/0.9 *)
Definition nine_line : lobs := mkLobs 2 (RL.str "GET") 9 (RL.str "/") (RL.str "/").
Theorem proxy_nine : exists s, pwide_run cdw whost s /\ s_got (p_n s) = get_nine /\ p_cs s = [gconn] /\ p_tx s = None /\ s_wire (p_n s) = whello /\ s_shut (p_n s) = true /\
  p_src s = [(0, Some (0, 0))] /\ s_resp (p_n s) = [OutEv 0 true whello Whole] /\ exists l v, s_lives (p_n s) = [l] /\ c_ph (l_end l) = PEnd (E09 v).
Proof.
  set (b := start_in [] get_nine fresh0).
  assert (A : exists s v, c_ph s = PEnd (E09 v) /\ quiet Quick b s /\ Meth s get /\ LineShown (c_rq s) nine_line /\ up_text whost (Obj s true false false [] false false b (Some s) get_nine) get_up).
  { do 2 eexists. split; [|split; [eapply Q1; [eapply SLineOk; vm_compute; reflexivity|intros ? ?; discriminate|vm_compute; reflexivity|eapply Q1; [eapply (SHost09 _ _ _ _ _ _ _ _ _ 0); [apply HK.HpNone; left; vm_compute; reflexivity|vm_compute; reflexivity]|intros ? ?; discriminate|vm_compute; reflexivity|apply Q0]]|]]; [reflexivity|].
    split; [eexists; split; [line|vm_compute; reflexivity]|]. split; [line|]. exists nine_line. split; [line|vm_compute; reflexivity]. }
  destruct A as (s1 & v & Ph & Q & Mt & Ln & Up). set (o := Obj s1 true false false [] false false b (Some s1) get_nine) in *. set (l := Life b s1 s1 get_nine get_nine). set (n1 := N (Some o) None [] false get_nine [] false kback [l] [] []).
  destruct head_ok as (H1 & H2 & H3 & H4). set (uw := Uc wback 0 get_up true [Att 0 0 get_up] []).
  assert (R1 : pwide_run cdw whost (P n1 [] None [])).
  { eapply PWS; [exact (pw_sides _ _ _ _ _ _ _ (pw_sides _ _ _ _ _ _ _ (PW0 _ _) (begin_k wkept get_nine)) (lift_k wkept _ _ true false [] false false b None get_nine None [] get_nine [] false [] [] [] Q))|].
    apply WNine. exact (NNine cdw s1 v false b None get_nine None [] get_nine [] false [] [] [] Ph). }
  pose proof (asked_up cdw n1 o get_up wback R1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Up ltac:(discriminate) ltac:(discriminate)) as R2. clear R1. change (now n1) with 0 in R2.
  set (n2 := N (Some (Obj s1 true false true [] true false b (Some s1) get_nine)) None [] false get_nine [] false kback [l] [OutEv 0 true [] Open] []).
  set (ua := Uc wback (List.length whd) get_up true [Att 0 0 get_up] [Rd 0 None true 0]).
  assert (R3 : pwide_run cdw whost (P n2 [ua] (Some (Tx 0 get_up (List.length get_up) (TBody 0 (FLen 5) Plain false))) [(0, Some (0, 0))])).
  { refine (PWS _ _ _ _ R2 _).
    refine (eq_rect _ (pwide cdw whost (P n1 _ _ _)) (WHead9 cdw whost n1 n2 [uw] [] 0 get_up (List.length get_up) 0 false uw whead_read (Deci (Some 5%Z) false false) get o nine_line Plain [(n_length, [x35])] false _ eq_refl H1 _ _ H3 eq_refl Mt Ln eq_refl _ _) _ _); [exists o, v; auto|rewrite H2; discriminate|rewrite H2; discriminate|reflexivity| |cbv zeta; rewrite H4; reflexivity].
    exact (NAnswer9 [] true s1 false false b (Some s1) get_nine None [] get_nine [] false kback [l] [] []). }
  set (n3 := N (Some (Obj s1 true false true whello false false b (Some s1) get_nine)) None [] false get_nine [] false kback [l] [OutEv 0 true whello Whole] []).
  assert (R4 : pwide_run cdw whost (P n3 [gconn] None [(0, Some (0, 0))])).
  { assert (Pc : piece whello Whole n2 n3) by (refine (NPiece _ _ s1 false [] false _ _ _ _ _ _ _ _ _ _ [] _ 0 [] _); left; discriminate).
    eapply pw_same; [refine (pw_piece _ _ _ _ _ _ _ _ _ _ _ _ R3 (PData cdw whost n2 n3 [ua] _ 0 get_up _ 0 _ Plain false ua 5 whello (FLen 0) eq_refl (EatLen 5 (SW.codes "hello") [] ltac:(discriminate) ltac:(vm_compute; discriminate)) Pc) Pc)|].
    exact (PKeep cdw whost n3 [gconn] _ 0 get_up 0 gconn eq_refl eq_refl). }
  eexists. split; [eapply pw_sides; [exact R4|]|].
  { eapply SdS; [eapply SdS; [eapply SdS; [eapply SdS; [eapply SdS; [apply Sd0|]|]|]|]|].
    - exact (NPass cdw s1 true false true whello [] false false _ (Some s1) get_nine None [] get_nine [] false kback [l] _ [] ltac:(discriminate)).
    - exact (NSend cdw (Obj s1 true false true [] false false _ (Some s1) get_nine) None whello [] get_nine [] false kback [l] _ [] ltac:(discriminate)).
    - apply (NFinResp cdw); [reflexivity|discriminate|discriminate].
    - apply NLinger. reflexivity.
    - apply NShut. }
  cbn. do 7 (split; [reflexivity|]). exists l, v. auto.
Qed.
