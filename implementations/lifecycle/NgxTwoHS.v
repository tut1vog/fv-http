(** * IV266, IV267: two requests on one nginx connection

    [ngx_two_requests]: for EVERY execution [e] of [NgxTwo.TwoExec], that is,
    for given runs of the caller that end in two accepted requests, if the
    records of the C calls describe its states ([NgxTwo.TwoRepr]) and the
    calls meet their contracts, then [TwoConform]:

    - each request corresponds to the one that the client wrote and ends
      where that ends ([NgxHF.Corresponds], [tc_end1], [tc_end2]).
      [Corresponds] compares method, target, version, body and the fields
      that nginx keeps, not the whole record: that takes [NgxHF.Plain];
    - in HS the two commits cover the two writes, one each
      ([SFDiscard.ProcOrigin]);
    - [tc_cont]: when the first request was ended without another read,
      which is what the C function that skips the body does, HS goes on from
      the state at the first request's end to the one at the second's.

    [ngx_two_texts], [ngx_two_texts_continuous] (IV389, IV390) are about any
    two texts that the strict grammar reads as two requests
    ([HFOctets.ReqOctets]); the theorems for [ser q1], [ser q2] are their
    instances.

    [ngx_two_requests_continuous] (IV-F79): with [NgxTwo.Continuous] the two
    runs read one stretch of the connection, what the first leaves is what
    the second begins with, and HS goes on without a condition.

    The runs are given, not built.  A run without another read is built in
    the proof ([NgxTwo.request_here]) and only compared with the given one.
    What stays assumed of the program: docs/iv-vi-d.md.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HSKeep HSObs.
From FvHttp Require SFDiscard.
From FvHttp Require Import HFOctets.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import ConnSafe LifeHS NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo ConnHS.
From IVLife Require NgxLife.
Import ListNotations.
Local Open Scope Z_scope.

(** What is said of an execution whose client wrote the texts [u1], [u2] of
    the requests [q1], [q2], then [later] (IV389, IV390).  [t1], [t2]: the
    two ends without the octets before each request; HS sees those
    ([NgxEntry.srel]). *)
Record TextConform (strictd : bool) (u1 u2 : bytes) (q1 q2 : request) (later : list bytes) (e : exec) : Prop := mkTextConform {
  xc_end1 : forall W p o, c_ph (e_s1 e) = PEnd (EAcc W p o) -> Z.to_nat p = (length (e_k0 e) + length u1)%nat;
  xc_end2 : forall W p o, c_ph (e_s2 e) = PEnd (EAcc W p o) -> Z.to_nat p = (length (e_k e) + length u2)%nat;
  xc_req1 : exists r o, Agrees (e_k0 e ++ enc (xs (u1 :: u2 :: later))) (e_s1 e) (RsAcc r o (enc (xs (u2 :: later)))) /\ NgxHF.Corresponds q1 (NgxHF.ngx_reads r o);
  xc_req2 : exists r o, Agrees (e_k e ++ enc (xs (u2 :: later))) (e_s2 e) (RsAcc r o (enc (xs later))) /\ NgxHF.Corresponds q2 (NgxHF.ngx_reads r o);
  xc_proc : let ws := u1 :: u2 :: later in exists t1 t2, srel (e_k0 e) (e_s1 e) t1 /\ srel (e_k e) (e_s2 e) t2 /\
    let h := ngx_hs_at (length u1) [length u1] [0%nat] t2 in
    OReach strictd ws RelRfc (ngx_hs t1) /\ OReach strictd ws RelRfc h /\
    ND.ospans h = [(0, length u1); (length u1, length u1 + length u2)]%nat /\ ND.ProcOrigin ws h /\
    (* [xc_cont] *) (got (c_ph (e_s1 e)) = got (c_ph (e_s0 e)) -> ND.OStar strictd ws RelRfc (ngx_hs t1) h) }.

(** The same with [ser q1], [ser q2] for the texts. *)
Record TwoConform (strictd : bool) (q1 q2 : request) (later : list bytes) (e : exec) : Prop := mkTwoConform {
  tc_end1 : forall W p o, c_ph (e_s1 e) = PEnd (EAcc W p o) -> Z.to_nat p = (length (e_k0 e) + length (ser q1))%nat;
  tc_end2 : forall W p o, c_ph (e_s2 e) = PEnd (EAcc W p o) -> Z.to_nat p = (length (e_k e) + length (ser q2))%nat;
  tc_req1 : exists r o, Agrees (e_k0 e ++ enc (xs (ser q1 :: ser q2 :: later))) (e_s1 e) (RsAcc r o (enc (xs (ser q2 :: later)))) /\ NgxHF.Corresponds q1 (NgxHF.ngx_reads r o);
  tc_req2 : exists r o, Agrees (e_k e ++ enc (xs (ser q2 :: later))) (e_s2 e) (RsAcc r o (enc (xs later))) /\ NgxHF.Corresponds q2 (NgxHF.ngx_reads r o);
  tc_proc : let ws := ser q1 :: ser q2 :: later in exists t1 t2, srel (e_k0 e) (e_s1 e) t1 /\ srel (e_k e) (e_s2 e) t2 /\
    let h := ngx_hs_at (length (ser q1)) [length (ser q1)] [0%nat] t2 in
    OReach strictd ws RelRfc (ngx_hs t1) /\ OReach strictd ws RelRfc h /\
    ND.ospans h = [(0, length (ser q1)); (length (ser q1), length (ser q1) + length (ser q2))]%nat /\ ND.ProcOrigin ws h /\
    (* [tc_cont] *) (got (c_ph (e_s1 e)) = got (c_ph (e_s0 e)) -> ND.OStar strictd ws RelRfc (ngx_hs t1) h) }.

Lemma skip_front {A} (a b : list A) n : skipn (length a + n) (a ++ b) = skipn n b.
Proof. rewrite skipn_app, skipn_all2 by lia. cbn [app]. f_equal. lia. Qed.

Lemma enc_isb x : Forall ST.isb (enc x).
Proof. apply Forall_forall. intros z I. apply in_map_iff in I as (b & <- & _). destruct b; vm_compute; split; congruence. Qed.

Theorem ngx_two_texts
    (IR : SI.req_init -> Prop) (IRm : forall i, IR i -> i = SI.new_request)
    (BR : SE.kept -> Prop) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x)
    on V Call Disp PCall KR (CS : Calls on V Call Disp PCall ST.TargetP KR)
    strictd u1 u2 q1 q2 c1 c2 later (O1 : ReqOctets strict u1 q1 c1) (O2 : ReqOctets strict u2 q2 c2) (Sh : NgxHF.Short (xs (u1 :: u2 :: later))) e x :
  TwoExec Q.conf_default V Call Disp PCall KR (enc (xs (u1 :: u2 :: later))) e -> TwoRepr IR BR x e ->
  TextConform strictd u1 u2 q1 q2 later e.
Proof.
  set (ws := u1 :: u2 :: later) in *. set (w := enc (xs ws)).
  intros [Hd (h & k & Eh) Bo A1 Kp Nx A2 (z & I1) I2] [(i & Ii & Ri) B Ex Ek Er Rn].
  pose proof (kept_answer _ _ _ _ _ _ _ _ _ _ Eh Bo A1) as Kr. destruct A1 as (W1 & p1 & o1 & E1). destruct A2 as (W2 & p2 & o2 & E2).
  assert (F1 : Q.Fresh (e_q1 e)) by (apply init_fresh; rewrite <- (IRm _ Ii); exact Ri).
  destruct (star_reads _ _ _ _ _ _ _ _ Nx) as (d2 & G2). rewrite E2 in G2.
  change (got (PEnd (EAcc W2 p2 o2)) = (e_k e ++ e_r e) ++ d2) in G2. rewrite <- app_assoc in G2. rewrite E2 in I2. cbn [got] in I2. cbn [got] in G2. destruct (I2 _ G2) as (z2 & I2'). clear I2. rewrite E1 in I1. cbn [got] in I1.
  (* the given end of the first request, as a run on its own octets *)
  destruct (entry_refines (e_k0 e) _ _ _ _ _ _ _ _ _ F1 (cstar_trans _ _ _ _ _ _ _ _ _ Hd Bo)) as (t1 & T1 & R1).
  pose proof (sr_ph _ _ _ R1) as P1. rewrite E1 in P1. destruct (c_ph t1) as [| | | | | | |e1] eqn:Et1; try contradiction P1. cbn [prel] in P1.
  destruct e1 as [| | | | | | |W1' p1' o1'|]; try discriminate P1. injection P1 as EW1 Ep1 <-.
  assert (Iw : w = W1' ++ z) by (rewrite EW1, <- app_assoc in I1; exact (app_inv_head _ _ _ I1)).
  assert (Run1 : CallerRun Q.conf_default V Call Disp PCall KR w t1).
  { exists (e_w1 e), (e_q1 e). split; [exact F1|]. split; [exact T1|]. exists z. rewrite Et1. exact Iw. }
  destruct (ngx_first_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ CS O1 Sh Run1 Et1) as (L1 & _ & _ & r1 & Ag1 & Co1).
  destruct (ngx_client_text _ _ _ _ _ _ strictd _ _ _ _ _ _ _ _ CS O1 Sh Run1 Et1) as (_ & Rc1 & _).
  destruct (NgxLife.accept_parts _ _ _ _ _ _ _ _ _ _ _ Run1 Et1) as (_ & _ & _ & _ & _ & _ & _ & Pp1 & _).
  assert (Lp1 : Z.to_nat p1 = (length (e_k0 e) + length u1)%nat) by (rewrite Ep1; unfold PL.blen; lia).
  (* the end without another read, and the start of the second request *)
  destruct (request_here _ _ _ _ _ _ BR BRm BRi (e_k0 e) (e_w1 e) (e_q1 e) (e_s0 e) x _ (e_q2 e) F1 Hd B Ex Kr Kp Rn)
    as (t & W' & p' & o' & Tt & Et & G0 & Sk & Bp & Re).
  destruct (star_reads _ _ _ _ _ _ _ _ Bo) as (d & Gd). rewrite E1, G0, EW1 in Gd. cbn [got] in Gd. rewrite <- app_assoc in Gd. apply app_inv_head in Gd.
  assert (Iw' : w = W' ++ (d ++ z)) by (rewrite Iw, Gd, app_assoc; reflexivity).
  assert (Run0 : CallerRun Q.conf_default V Call Disp PCall KR w t).
  { exists (e_w1 e), (e_q1 e). split; [exact F1|]. split; [exact Tt|]. exists (d ++ z). rewrite Et. exact Iw'. }
  destruct (ngx_first_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ CS O1 Sh Run0 Et) as (L0 & _).
  (* so the second buffer holds the connection's octets from that end on *)
  assert (I2 : e_k e ++ skipn (length u1) w = W2 ++ z2).
  { rewrite G0, <- app_assoc in I2'. apply app_inv_head in I2'.
    rewrite I2', G2, <- !app_assoc, <- L0, skipn_app, Sk, <- Er. unfold PL.blen in Bp.
    replace (Z.to_nat p' - length W')%nat with 0%nat by lia. reflexivity. }
  rewrite <- Ek, <- Er in Re.
  assert (T : TwoIn Q.conf_default V Call Disp PCall KR (e_k e) w t (e_s2 e)).
  { exists (e_w1 e), (e_q1 e), (start_in (e_k e) (e_r e) (e_q2 e)), W', p', o', (d ++ z), z2.
    split; [exact F1|]. split; [exact Tt|]. split; [exact Et|]. split; [exact Re|]. split; [exact Nx|]. split; [exact Iw'|].
    rewrite E2. cbn [got]. rewrite <- I2, L0. reflexivity. }
  destruct (ngx_two_in_text _ _ _ _ _ _ strictd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CS O1 O2 Sh T Et E2) as (_ & L2 & _ & (r2 & Ag2 & Co2) & t2 & R2 & H1 & H2 & H3 & H4).
  constructor.
  - intros W p o E. rewrite E1 in E. injection E as <- <- <-. exact Lp1.
  - intros W p o E. rewrite E2 in E. injection E as <- <- <-. exact L2.
  - exists r1, o1. split; [|exact Co1]. exact (shows_same (e_k0 e) _ _ _ _ _ _ _ _ _ _ Run1 R1 (enc_isb _) Ag1).
  - exists r2, o2. split; [exact Ag2|exact Co2].
  - cbv zeta. exists t1, t2. split; [exact R1|]. split; [exact R2|]. split; [exact Rc1|]. split; [exact (proj1 (ND.ostar_ext _ _ _ _ _ H1 H2))|].
    split; [exact H3|]. split; [exact H4|]. intros G. rewrite E1, G0, EW1 in G. cbn [got] in G. apply app_inv_head in G.
    assert (Eq : ngx_hs t1 = ngx_hs t) by (unfold ngx_hs, ngx_hs_at; rewrite Et1, Et; cbn [got]; rewrite L1, L0, G; reflexivity). rewrite Eq. exact H2.
Qed.

(** The theorem for [ser q1], [ser q2]. *)
Theorem ngx_two_requests
    (IR : SI.req_init -> Prop) (IRm : forall i, IR i -> i = SI.new_request)
    (BR : SE.kept -> Prop) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x)
    on V Call Disp PCall KR (CS : Calls on V Call Disp PCall ST.TargetP KR)
    strictd q1 q2 later (O1 : ser_ok q1 = true) (O2 : ser_ok q2 = true) (Sh : NgxHF.Short (xs (ser q1 :: ser q2 :: later))) e x :
  TwoExec Q.conf_default V Call Disp PCall KR (enc (xs (ser q1 :: ser q2 :: later))) e -> TwoRepr IR BR x e ->
  TwoConform strictd q1 q2 later e.
Proof. intros T R. destruct (ngx_two_texts IR IRm BR BRm BRi on V Call Disp PCall KR CS strictd (ser q1) (ser q2) q1 q2 _ _ later (ser_octets q1 O1) (ser_octets q2 O2) Sh e x T R). constructor; assumption. Qed.

(** ** One reading of the connection (IV-F79)

    [xj_input], [tj_input]: without the octets before each request, the first run got
    [W1] and the second read [d]; on the connection they are next to each
    other.  [xj_rest], [tj_rest]: the second begins with what the first left. *)
Record TextJoined (strictd : bool) (u1 u2 : bytes) (q1 q2 : request) (later : list bytes) (e : exec) : Prop := mkTextJoined {
  xj_conform : TextConform strictd u1 u2 q1 q2 later e;
  xj_rest : forall W p o, c_ph (e_s1 e) = PEnd (EAcc W p o) -> e_r e = skipn (Z.to_nat p) W;
  xj_input : exists W1 d z, got (c_ph (e_s1 e)) = e_k0 e ++ W1 /\ got (c_ph (e_s2 e)) = e_k e ++ e_r e ++ d /\
    enc (xs (u1 :: u2 :: later)) = W1 ++ d ++ z;
  xj_hs : let ws := u1 :: u2 :: later in exists t1 t2, srel (e_k0 e) (e_s1 e) t1 /\ srel (e_k e) (e_s2 e) t2 /\
    let h := ngx_hs_at (length u1) [length u1] [0%nat] t2 in
    OReach strictd ws RelRfc (ngx_hs t1) /\ ND.OStar strictd ws RelRfc (ngx_hs t1) h /\
    ND.ospans h = [(0, length u1); (length u1, length u1 + length u2)]%nat /\ ND.ProcOrigin ws h }.
Record TwoJoined (strictd : bool) (q1 q2 : request) (later : list bytes) (e : exec) : Prop := mkTwoJoined {
  tj_conform : TwoConform strictd q1 q2 later e;
  tj_rest : forall W p o, c_ph (e_s1 e) = PEnd (EAcc W p o) -> e_r e = skipn (Z.to_nat p) W;
  tj_input : exists W1 d z, got (c_ph (e_s1 e)) = e_k0 e ++ W1 /\ got (c_ph (e_s2 e)) = e_k e ++ e_r e ++ d /\
    enc (xs (ser q1 :: ser q2 :: later)) = W1 ++ d ++ z;
  tj_hs : let ws := ser q1 :: ser q2 :: later in exists t1 t2, srel (e_k0 e) (e_s1 e) t1 /\ srel (e_k e) (e_s2 e) t2 /\
    let h := ngx_hs_at (length (ser q1)) [length (ser q1)] [0%nat] t2 in
    OReach strictd ws RelRfc (ngx_hs t1) /\ ND.OStar strictd ws RelRfc (ngx_hs t1) h /\
    ND.ospans h = [(0, length (ser q1)); (length (ser q1), length (ser q1) + length (ser q2))]%nat /\ ND.ProcOrigin ws h }.

Theorem ngx_two_texts_continuous
    (IR : SI.req_init -> Prop) (IRm : forall i, IR i -> i = SI.new_request)
    (BR : SE.kept -> Prop) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x)
    on V Call Disp PCall KR (CS : Calls on V Call Disp PCall ST.TargetP KR)
    strictd u1 u2 q1 q2 c1 c2 later (O1 : ReqOctets strict u1 q1 c1) (O2 : ReqOctets strict u2 q2 c2) (Sh : NgxHF.Short (xs (u1 :: u2 :: later))) e x :
  TwoExec Q.conf_default V Call Disp PCall KR (enc (xs (u1 :: u2 :: later))) e -> TwoRepr IR BR x e -> Continuous e ->
  TextJoined strictd u1 u2 q1 q2 later e.
Proof.
  intros T R G. pose proof (ngx_two_texts IR IRm BR BRm BRi _ _ _ _ _ _ CS strictd u1 u2 q1 q2 c1 c2 later O1 O2 Sh e x T R) as Cf.
  set (w := enc (xs (u1 :: u2 :: later))) in *. unfold Continuous in G.
  destruct T as [Hd (h & k & Eh) Bo A1 Kp Nx _ _ I2]. destruct R as [(i & Ii & Ri) B Ex Ek Er Rn].
  pose proof (kept_answer _ _ _ _ _ _ _ _ _ _ Eh Bo A1) as Kr. destruct A1 as (W1 & p1 & o1 & E1).
  assert (F1 : Q.Fresh (e_q1 e)) by (apply init_fresh; rewrite <- (IRm _ Ii); exact Ri).
  destruct (star_reads _ _ _ _ _ _ _ _ Nx) as (d & G2).
  change (got (c_ph (e_s2 e)) = (e_k e ++ e_r e) ++ d) in G2. rewrite <- app_assoc in G2.
  destruct (I2 _ G2) as (z & I2'). clear I2.
  destruct (request_here _ _ _ _ _ _ BR BRm BRi (e_k0 e) (e_w1 e) (e_q1 e) (e_s0 e) x _ (e_q2 e) F1 Hd B Ex Kr Kp Rn)
    as (t & W' & p' & o' & Tt & Et & G0 & Sk & Bp & _).
  assert (Iw : w = W' ++ d ++ z) by (rewrite G0, <- app_assoc in I2'; exact (app_inv_head _ _ _ I2')).
  assert (Run0 : CallerRun Q.conf_default V Call Disp PCall KR w t).
  { exists (e_w1 e), (e_q1 e). split; [exact F1|]. split; [exact Tt|]. exists (d ++ z). rewrite Et. exact Iw. }
  destruct (ngx_first_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ CS O1 Sh Run0 Et) as (L0 & _).
  constructor.
  - exact Cf.
  - intros W p o E. rewrite (xc_end1 _ _ _ _ _ _ _ Cf _ _ _ E). rewrite E, G0 in G. cbn [got] in G. rewrite G, skip_front, Er, <- Sk, L0. reflexivity.
  - exists W', d, z. split; [rewrite G; exact G0|]. split; [exact G2|exact Iw].
  - cbv zeta. destruct (xc_proc _ _ _ _ _ _ _ Cf) as (t1 & t2 & R1 & R2 & H1 & _ & H3 & H4 & Go). exists t1, t2.
    split; [exact R1|]. split; [exact R2|]. split; [exact H1|]. split; [exact (Go G)|]. split; [exact H3|exact H4].
Qed.
Theorem ngx_two_requests_continuous
    (IR : SI.req_init -> Prop) (IRm : forall i, IR i -> i = SI.new_request)
    (BR : SE.kept -> Prop) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x)
    on V Call Disp PCall KR (CS : Calls on V Call Disp PCall ST.TargetP KR)
    strictd q1 q2 later (O1 : ser_ok q1 = true) (O2 : ser_ok q2 = true) (Sh : NgxHF.Short (xs (ser q1 :: ser q2 :: later))) e x :
  TwoExec Q.conf_default V Call Disp PCall KR (enc (xs (ser q1 :: ser q2 :: later))) e -> TwoRepr IR BR x e -> Continuous e ->
  TwoJoined strictd q1 q2 later e.
Proof.
  intros T R G. destruct (ngx_two_texts_continuous IR IRm BR BRm BRi on V Call Disp PCall KR CS strictd (ser q1) (ser q2) q1 q2 _ _ later (ser_octets q1 O1) (ser_octets q2 O2) Sh e x T R G).
  constructor; try assumption. exact (ngx_two_requests IR IRm BR BRm BRi on V Call Disp PCall KR CS strictd q1 q2 later O1 O2 Sh e x T R).
Qed.
