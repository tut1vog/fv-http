(** * DELTA08: nginx as a proxy passes one request and one response on

    The run of [NgxNormal.to_body], and then the life of the request toward
    the server: the request is made and written on a new connection, a
    response comes, its head and its body go to the client, and both
    connections are kept.

    The octets of the server are given ([wback]); no model of a server and
    no name of one is used.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition whost : list Z := Eval vm_compute in SW.codes "backend".
Definition wup : bytes := Eval vm_compute in zoct (SW.line "POST / HTTP/1.1" ++ SW.field "Host" " backend" ++ SW.field "Content-Length" " 2" ++ [13; 10]%Z ++ wbody).
Definition whd : list Z := Eval vm_compute in SW.line "HTTP/1.1 200 OK" ++ SW.field "Server" " s" ++ SW.field "Content-Length" " 5" ++ [13; 10]%Z.
Definition wback : list Z := Eval vm_compute in whd ++ SW.codes "hello".
Definition wdown : bytes := Eval vm_compute in zoct (SW.line "HTTP/1.1 200 OK" ++ SW.field "Server" " s" ++ SW.field "Content-Length" " 5" ++ SW.field "Connection" " keep-alive" ++ [13; 10]%Z).
Definition whead_read : uhead := Eval vm_compute in match read_head wback with Some h => h | None => Uh 0 [] 0 [] 0 end.
Definition whello : bytes := [x68; x65; x6c; x6c; x6f].
(** The server connection at the end: one request, one response. *)
Definition wconn : uconn := Uc wback (List.length wback) wup true [Att 0 0 wup] [Rd 0 (Some (List.length wback)) true 0].
Lemma head_ok : read_head wback = Some whead_read /\ uh_code whead_read = 200%Z /\ decide_head whead_read = Some (Deci (Some 5%Z) false false) /\ uh_len whead_read = List.length whd. Proof. vm_compute. auto. Qed.

Local Abbreviation Run := (prun cdw whost).
Lemma px_sides a b cs t sr : Run (P a cs t sr) -> sides cdw a b -> Run (P b cs t sr).
Proof. intros A. induction 1 as [|b c _ IH S]; [exact A|]. exact (PRS _ _ _ _ IH (PSide _ _ _ _ _ _ _ S)). Qed.
Theorem proxy_normal : exists s u, Run s /\ p_tx s = None /\ p_cs s = [u] /\ u_open u = true /\ u_wire u = wup /\ u_got u = wback /\ there u = [] /\
  s_got (p_n s) = wreq /\ s_wire (p_n s) = wdown ++ whello /\ s_shut (p_n s) = false /\ let says := px_says (cd_mem cdw) s in
  says (Ends (rq 0) 47) /\ says (MadeFrom (uq 0 0) (rq 0)) /\ says (Ends (uq 0 0) (List.length wup)) /\ says (Answers (us 0 0) (uq 0 0)) /\ says (Ends (us 0 0) (List.length wback)) /\
  says (MadeFrom (rs 0) (us 0 0)) /\ says (Answers (rs 0) (rq 0)) /\ says (Ends (rs 0) (List.length wdown + 5)) /\ says (GoesOn Down 0).
Proof.
  destruct to_body as (s1 & m0 & F & ou & R & E1 & Mt & Lf & Gg & Sm & Cl & Gw & Ln & Ls). cbv zeta in R. set (l := Life _ _ _ _ _) in R. set (o := Obj s1 true false false [] false true _ (Some m0) wreq) in R.
  assert (Ut : up_text whost o wup).
  { exists wline. split; [exact Ln|]. unfold up_head, up_len, body_octs, body_chunked. cbn [o o_c o_at]. rewrite (proj2 Cl), (proj1 Cl), Ls, Gw, Sm. unfold stands. rewrite E1. vm_compute. reflexivity. }
  destruct head_ok as (H1 & H2 & H3 & H4).
  assert (R1 : Run (P _ [] None [])) by exact (px_sides _ _ _ _ _ (PR0 _ _) R).
  eassert (R2 : Run _) by (eapply PRS; [exact R1|]; eapply PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact Ut]).
  eassert (R3 : Run _) by (eapply PRS; [exact R2|]; eapply PConnect).
  eassert (R4 : Run _) by (eapply PRS; [exact R3|]; eapply (PWrite _ _ _ _ _ _ _ _ _ _ _ wup); [reflexivity|reflexivity|reflexivity|discriminate|apply starts_refl]).
  eassert (R5 : Run _) by (eapply PRS; [exact R4|]; eapply (PRecv _ _ _ _ _ _ _ _ wback); [reflexivity|reflexivity|reflexivity|discriminate]).
  eassert (R6 : Run _).
  { eapply PRS; [exact R5|]. eapply (PHead _ _ _ _ _ _ _ _ _ _ _ _ whead_read _ wpost o wline Plain [(n_length, [x35])] false [([x53; x65; x72; x76; x65; x72], [x73])] [] []);
      [reflexivity|exact H1|rewrite H2; discriminate|rewrite H2; discriminate|exact H3|reflexivity|exact Mt|exact Ln|reflexivity|discriminate| |].
    - cbn [app]. apply Forall_cons; [|apply Forall_nil]. left. eexists. split; [left; reflexivity|]. split; [reflexivity|]. vm_compute. intuition discriminate.
    - apply NAnswer. discriminate. }
  eassert (R7 : Run _).
  { eapply PRS; [exact R6|]. rewrite H4. eapply (PData _ _ _ _ _ _ _ _ _ _ _ _ _ _ 5 [x68; x65; x6c; x6c; x6f] (FLen 0)); [reflexivity| |].
    - exact (EatLen 5 (SW.codes "hello") [] ltac:(discriminate) ltac:(vm_compute; discriminate)).
    - cbv zeta. apply (NPiece _ _ s1 false [] true _ _ _ _ _ _ _ _ _ _ [] _ 0 _). left. discriminate. }
  assert (R8 : Run (P (N (Some (Obj s1 true false true whello false true (start_in [] wreq fresh0) (Some m0) wreq)) None wdown false wreq [] false kback [l] [OutEv 0 true (wdown ++ whello) Whole] F) [wconn] None [(0, Some (0, 0))])).
  { eapply PRS; [exact R7|]. exact (PKeep cdw whost _ [wconn] _ 0 wup 0 wconn eq_refl eq_refl). }
  clear R2 R3 R4 R5 R6 R7. eexists. exists wconn. split.
  { refine (px_sides _ _ _ _ _ R8 _). eapply SdS; [eapply SdS; [eapply SdS; [eapply SdS; [apply Sd0|]|]|]|].
    - exact (NPass cdw s1 true false true whello [] false true _ (Some m0) wreq None wdown wreq [] false kback [l] _ F ltac:(discriminate)).
    - exact (NSend cdw (Obj s1 true false true [] false true _ (Some m0) wreq) None (wdown ++ whello) [] wreq [] false kback [l] _ F ltac:(discriminate)).
    - apply (NFinResp cdw); [reflexivity|discriminate|discriminate].
    - eapply (NKeep cdw s1 _ m0 wreq None wreq); try reflexivity; try eassumption. }
  do 9 (split; [reflexivity|]). cbv zeta. match goal with |- px_says _ ?s _ /\ _ => set (e := s) end.
  assert (Eu : nth_error (p_cs e) 0 = Some wconn) by reflexivity. assert (Ee : nth_error (s_resp (p_n e)) 0 = Some (OutEv 0 true (wdown ++ whello) Whole)) by reflexivity.
  repeat match goal with |- _ /\ _ => split end.
  - apply PxDown. refine (eq_rect _ (fun z => ngx_says _ (p_n e) (Ends (rq 0) z)) (SayEnd _ (p_n e) 0 l eq_refl) _ _). cbn [l l_beg l_tb l_end]. unfold stands. rewrite E1. reflexivity.
  - apply PxUp. exact (UqFrom _ _ _ 0 (Att 0 0 wup) Eu eq_refl).
  - apply PxUp. exact (UqEnds _ _ _ 0 (Att 0 0 wup) Eu eq_refl (le_n _)).
  - apply PxUp. exact (UsFor _ _ _ 0 (Rd 0 (Some (List.length wback)) true 0) Eu eq_refl).
  - apply PxUp. exact (UsEnds _ _ _ 0 (Rd 0 (Some (List.length wback)) true 0) _ Eu eq_refl eq_refl).
  - apply (PxFrom _ _ 0 0 0). left. reflexivity.
  - apply PxDown. exact (SayAnswers _ (p_n e) 0 _ Ee).
  - apply PxDown. exact (SayRespEnd _ (p_n e) 0 _ Ee eq_refl).
  - apply PxDown. apply SayKept. cbn [e p_n s_octs]. apply in_or_app. right. left. reflexivity.
Qed.
