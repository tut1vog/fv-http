(** * DELTA-D3-B (file NgxServerTwo): a worker serves two requests on one connection

    The pieces of an execution of [NgxServer], for [HapFileTwo].  The request
    is "GET / HTTP/1.1" with "host: a", as HAProxy writes it; the file has the
    content "hello" ([NgxFileTwo]).

    - [exchange]: the steps of the role from the first octet of a request to
      the kept connection: the head is read, the body is thrown away (there is
      none), the handler answers as [NgxFile.reply] has it, the response is
      written, the connection is kept.  On any connection: with a request
      before it or with none ([first_one], [next_one]);
    - [inner_run]: one worker takes these steps, at one moment of its clock,
      with the timers that belong to them, and nothing else changes;
    - [idle_timer]: behind them the keepalive timer is set, and no other.

    The octets and the file are chosen, the steps are those of the model; no
    program was run.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Conditional Range Origin.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose Service Hist.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxContent NgxChunk NgxBodies NgxNormal NgxChunkNormal NgxServe NgxFile NgxFileRun NgxFileTwo NgxHand NgxFileRole NgxFileRoleTwo NgxTimes NgxCaps NgxServer.
From DMNginx Require NgxOctets.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Reading the request, twice *)
Definition g_up : list Z := Eval vm_compute in SW.line "GET / HTTP/1.1" ++ SW.field "host" " a" ++ [13; 10]%Z.
(** The buffer as the parsers leave it. *)
Definition g_mem : list Z := Eval vm_compute in SW.line "GET / HTTP/1.1" ++ SW.field_nul "host" " a" ++ [13; 10]%Z.
Definition kept_of (m : list Z) : SE.kept := SE.mkKept m (List.length m) (-1) (SH.mkHand m (List.length m) [] SI.new_request).
Definition kept_a : SE.kept := kept_of g_mem.
Definition kept_b : SE.kept := kept_of (g_mem ++ g_mem).
Definition cdk : code := coded (fun x => x = kept_a \/ x = kept_b) (fun _ => False).
Lemma kept_fine x : cd_set cdk x -> SE.kept_ok x. Proof. intros [->| ->]; vm_compute; repeat split. Qed.
Lemma late_fine x : cd_late cdk x -> SE.copied_ok x. Proof. intros []. Qed.
Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|intros ? ?; discriminate|vm_compute; reflexivity|].
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac prh := step (eapply SEmpty; vm_compute; reflexivity); step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]); norm; apply Q0.
Local Ltac rest_ok := split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [do 2 eexists; vm_compute; reflexivity|split; [|
  do 2 eexists; split; [reflexivity|]; split; [split; vm_compute; try reflexivity; repeat split; discriminate|]; split; [vm_compute; discriminate|vm_compute; reflexivity]]]]];
  intros ? ? ?; split; [split; [eexists; split; [do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|reflexivity]|vm_compute; reflexivity]|reflexivity]|..]; vm_compute; reflexivity.
(** From [a] the caller reads a head; [W]: all that was in the buffer; [x]: what
    is there for the next request. *)
Definition Bared (a : cst) (W : list Z) (x : SE.kept) (k : ask) : Prop := exists h i q lh tr, quiet Quick a (St (PClose h i) q lh tr) /\ got (PClose h i) = W /\ gKeep (Q.ka_of q) 1%Z /\
  (exists p ou, body_of q h i = PEnd (EAcc W p ou)) /\ (forall p r t, Asked (St p (with_keep q r) lh t) s_GET k) /\ Left (St (PClose h i) q lh tr) x.
Definition more_of (m y : list Z) : cst := St (PLine (CL.Cfg ((m ++ []) ++ y) 0 (Z.of_nat (List.length m)) RL.PNull (Z.of_nat (List.length m)) RL.fresh)) fresh0 [] [].
Lemma up_first : Bared (start_in [] g_up fresh0) g_up kept_a ask_plain.
Proof. do 5 eexists. split; [unfold start_in; step (eapply SLineOk; vm_compute; reflexivity); step host_ok; step store; prh|rest_ok]. Qed.
Lemma up_second : Bared (more_of g_mem g_up) (g_mem ++ g_up) kept_b ask_plain.
Proof. do 5 eexists. split; [unfold more_of; step (eapply SLineOk; vm_compute; reflexivity); step host_ok; step store; prh|rest_ok]. Qed.

(** ** The steps of the role *)
Local Abbreviation rstep := (role_step cdk no_date a_page a_tag).
Local Abbreviation the_role := (file_role cdk no_date a_page a_tag).
(** A state at which the worker goes on with it. *)
Record Calm (i : bytes) (n : st) : Prop := mkCalm {
  cm_shut : s_shut n = false; cm_ling : k_ling (s_ctl n) = false; cm_gone : k_gone (s_ctl n) = false; cm_disc : k_disc (s_ctl n) = false; cm_in : covers_down n i; cm_few : kepts n <= 2;
  cm_sent : forall o, s_cur n = Some o -> o_sent o = true -> o_hand o = true }.
Inductive calms (i : bytes) (x : role_st) : role_st -> Prop := Cl0 : calms i x x | ClS y z : calms i x y -> rstep y z -> Calm i (f_st z) -> calms i x z.
Lemma calms_app i x y z : calms i x y -> calms i y z -> calms i x z. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma calms_one i x y : rstep x y -> Calm i (f_st y) -> calms i x y. Proof. intros S C. exact (ClS _ _ _ _ (Cl0 _ _) S C). Qed.
Lemma quiet_role a b L : side cdk a b -> s_resp b = s_resp a -> (forall h, k_call (s_ctl a) = NotCalled -> k_call (s_ctl b) = Inside h -> h = Discarded) -> rstep (Role a Live L) (Role b Live L).
Proof.
  intros S R K. apply HsOld, RsQuiet; [|exact R]. apply FGo; [|intros o x _ _ E; rewrite R in E; destruct (no_add _ _ E)]. split.
  - apply BOld; [exact (WBase _ _ _ _ (OSide _ _ _ S))|]. intros o e x _ _ _ E. rewrite R in E. destruct (no_add _ _ E).
  - split; [exact K|intros o x _ _ E|intros x E]; rewrite R in E; destruct (no_add _ _ E).
Qed.
Lemma cover_all g i z F : octz i = g ++ z -> lost F = 0%Z -> forall cur nx out sh w t k ls E, covers_down (N cur nx out sh g w t k ls E F) i.
Proof. intros G L cur nx out sh w t k ls E. split; [exists z; exact G|]. unfold read_to. cbn [s_got s_octs]. rewrite L. apply (f_equal (@List.length Z)) in G. unfold octz in G. rewrite length_map, length_app in G. lia. Qed.

Section EXCHANGE.
Variables (i : bytes) (g z : list Z).
Hypothesis G : octz i = g ++ z.
Lemma calms_head a b bg tb nx w ls E F L : lost F = 0%Z -> List.length (filter is_kept F) <= 2 -> quiet Quick a b ->
  calms i (Role (N (Some (Obj a false true false [] false false bg None tb)) nx [] false g w false c0 ls E F) Live L) (Role (N (Some (Obj b false true false [] false false bg None tb)) nx [] false g w false c0 ls E F) Live L).
Proof.
  intros Lo Few R. induction R as [s|s s' s'' S P Gt R IH]; [apply Cl0|]. refine (calms_app _ _ _ _ (calms_one _ _ _ _ _) IH).
  - apply quiet_role; [|reflexivity|cbn; discriminate]. pose proof (NRead cdk s s' true false [] false false bg None tb nx [] g w false c0 ls E F [] S P ltac:(rewrite app_nil_r; exact Gt) eq_refl) as Y. rewrite app_nil_r in Y. exact Y.
  - split; cbn [f_st s_ctl s_cur]; try reflexivity; [exact (cover_all _ _ _ _ G Lo _ _ _ _ _ _ _ _ _)|exact Few|intros o [= <-]; discriminate].
Qed.
Definition the_entry : why := entry ask_plain r_200.
Theorem exchange a W x bg tb nx w ls E F L : Bared a W x ask_plain -> x = kept_a \/ x = kept_b -> lost F = 0%Z -> List.length (filter is_kept F) <= 1 ->
  exists m0 s1, whole s1 /\ calms i (Role (N (Some (Obj a false true false [] false false bg None tb)) nx [] false g w false c0 ls E F) Live L)
    (Role (N None (Some x) [] false g (w ++ t_200) false c0 (ls ++ [Life bg m0 s1 tb g]) (E ++ [OutEv (List.length ls) true t_200 Whole]) (F ++ [Kept (List.length ls)])) Live (L ++ [the_entry])).
Proof.
  intros (h & j & q & lh & tr & R & Gt & Kr & (p & ou & Bo) & As & Lf) Sx Lo Few. set (m0 := St (PClose h j) q lh tr) in *. set (s1 := St (PEnd (EAcc W p ou)) (with_keep q 1) lh (tr ++ [CaClose])).
  exists m0, s1. assert (Wh : whole s1) by (do 3 eexists; reflexivity). split; [exact Wh|]. pose proof (as_meth _ _ _ (As (PEnd (EAcc W p ou)) 1%Z (tr ++ [CaClose]))) as (Mt & _). fold s1 in Mt.
  assert (Fs : forall cur nx' out w' t k ls' E', covers_down (N cur nx' out false g w' t k ls' E' F) i) by (intros; exact (cover_all _ _ _ _ G Lo _ _ _ _ _ _ _ _ _)).
  refine (calms_app _ _ _ _ (calms_head _ _ bg tb nx w ls E F L Lo ltac:(lia) R) _).
  (* the handler *)
  refine (calms_app _ _ (Role (N (Some (Obj s1 true true false [] false true bg (Some m0) tb)) nx [] false g w false c1 ls E F) Live L) _ (calms_one _ _ _ _ _) _).
  { apply quiet_role; [|reflexivity|cbn; discriminate]. pose proof (NHandler cdk h j q lh tr true false [] false false bg None tb nx [] g w false c0 ls E F 1 Kr) as X. cbv zeta in X. rewrite Bo in X. exact (X Logic.I eq_refl). }
  { split; cbn [f_st s_ctl s_cur]; try reflexivity; [apply Fs|unfold kepts; cbn; lia|intros o [= <-]; reflexivity]. }
  (* it throws the body away *)
  refine (calms_app _ _ (Role (N (Some (Obj s1 true true false [] false true bg (Some m0) tb)) nx [] false g w false (catch Discarded) ls E F) Live L) _ (calms_one _ _ _ _ _) _).
  { apply quiet_role; [exact (NCall cdk (Obj s1 true true false [] false true bg (Some m0) tb) nx [] g w false c1 ls E F Discarded eq_refl eq_refl eq_refl)|reflexivity|cbn; congruence]. }
  { split; cbn [f_st s_ctl s_cur]; try reflexivity; [apply Fs|unfold kepts; cbn; lia|intros o [= <-]; reflexivity]. }
  refine (calms_app _ _ (Role (N (Some (Obj s1 true false false [] false true bg (Some m0) tb)) nx [] false g w false k_ready (ls ++ [Life bg m0 s1 tb g]) E F) Live L) _ (calms_one _ _ _ _ _) _).
  { apply quiet_role; [exact (NBodyEnd cdk s1 false [] false true bg m0 tb nx [] g w false (catch Discarded) ls E F Wh (work_in _))|reflexivity|cbn; discriminate]. }
  { split; cbn [f_st s_ctl s_cur]; try reflexivity; [apply Fs|unfold kepts; cbn; lia|intros o [= <-]; reflexivity]. }
  (* the answer *)
  set (ls' := ls ++ [Life bg m0 s1 tb g]). set (o1 := Obj s1 true false false [] false true bg (Some m0) tb). set (o2 := Obj s1 true false true [] false true bg (Some m0) tb). set (ev := OutEv (List.length ls) true t_200 Whole).
  set (a0 := N (Some o1) nx [] false g w false k_ready ls' E F). set (b0 := N (Some o2) nx t_200 false g w false k_ready ls' (E ++ [ev]) F).
  assert (Nw : now a0 = List.length ls) by (unfold now, a0, ls'; cbn; rewrite length_app; cbn; lia).
  assert (An : answer t_200 [] false a0 b0) by (pose proof (NAnswer t_200 [] false s1 false true bg (Some m0) tb nx [] g w false k_ready ls' E F ltac:(discriminate)) as A; cbv zeta in A; rewrite app_nil_r in A; fold o1 o2 a0 in A; rewrite Nw in A; exact A).
  assert (Ok : resp_ok r_200) by (split; try reflexivity; [cbn; lia|discriminate]). assert (Co : counted r_200) by (vm_compute; reflexivity).
  assert (Sv : serves cdk (fun c => In c (codes_of Files)) a0 b0).
  { split.
    - refine (BOld _ _ _ (WBase _ _ _ _ (OAnswer cdk _ _ _ _ s_GET r_200 An Ok (app_nil_r _) _ Co)) _).
      + eexists. split; [reflexivity|]. cbn [o_c o_keep o_left]. auto.
      + intros o e y [= <-] _ Pe _ _. cbn [o1 o_c s1 c_ph] in Pe. injection Pe as <-. exact Logic.I.
    - split; [discriminate| |].
      + intros o y _ _ Ey _. cbn [a0 b0 s_resp] in Ey. apply app_inv_head in Ey. injection Ey as <-. split; [reflexivity|]. exists s_GET, r_200. split; [reflexivity|cbn; auto 12].
      + intros y Ey Fi. cbn [a0 b0 s_resp] in Ey. apply app_inv_head in Ey. injection Ey as <-. discriminate Fi. }
  assert (Re : Renders (reply no_date a_page [] a_mark a_tag ask_plain the_world) r_200) by (split; [vm_compute; reflexivity|vm_compute; repeat constructor|vm_compute; reflexivity]).
  refine (calms_app _ _ (Role b0 Live (L ++ [the_entry])) _ (calms_one _ _ _ _ _) _).
  { apply HsOld, (RsGives _ _ _ _ _ _ _ _ ev); [|exact Sv|reflexivity|].
    - apply FGo; [exact Sv|]. intros o y [= <-] _ Ey _. cbn [a0 b0 s_resp] in Ey. apply app_inv_head in Ey. injection Ey as <-. apply (FromReply no_date a_page a_tag _ _ s_GET r_200 ask_plain the_world [] a_mark); [reflexivity|reflexivity|apply As|vm_compute; discriminate|reflexivity|exact Re].
    - apply (BcReply cdk no_date a_page a_tag _ _ ev o1 s_GET r_200 ask_plain the_world [] a_mark); try reflexivity; try exact Re; [split; [reflexivity|auto]|apply As|vm_compute; discriminate]. }
  { split; cbn [f_st b0 s_ctl s_cur]; try reflexivity; [apply Fs|unfold kepts; cbn; lia|intros o [= <-]; reflexivity]. }
  (* it is written *)
  refine (calms_app _ _ (Role (N (Some o2) nx [] false g (w ++ t_200) false k_ready ls' (E ++ [ev]) F) Live (L ++ [the_entry])) _ (calms_one _ _ _ _ _) _).
  { apply quiet_role; [|reflexivity|cbn; discriminate]. pose proof (NSend cdk o2 nx t_200 [] g w false k_ready ls' (E ++ [ev]) F ltac:(discriminate)) as X. rewrite app_nil_r in X. exact X. }
  { split; cbn [f_st s_ctl s_cur]; try reflexivity; [apply Fs|unfold kepts; cbn; lia|intros o [= <-]; reflexivity]. }
  refine (calms_app _ _ (Role (N (Some o2) nx [] false g (w ++ t_200) false (final k_ready false (k_open k_ready)) ls' (E ++ [ev]) F) Live (L ++ [the_entry])) _ (calms_one _ _ _ _ _) _).
  { apply quiet_role; [|reflexivity|cbn; discriminate]. apply (NFinResp cdk s1 true false true bg (Some m0) tb nx); [reflexivity|discriminate|discriminate]. }
  { split; cbn [f_st s_ctl s_cur]; try reflexivity; [apply Fs|unfold kepts; cbn; lia|intros o [= <-]; reflexivity]. }
  (* and the connection is kept *)
  apply calms_one.
  { apply quiet_role; [|reflexivity|cbn; discriminate]. replace (List.length ls) with (pred (List.length ls')) at 1 by (unfold ls'; rewrite length_app; cbn; lia).
    apply (NKeep cdk s1 bg m0 tb nx g (w ++ t_200) false (final k_ready false (k_open k_ready)) ls' (E ++ [ev]) F x Sx Lf); try reflexivity. cbn [s1 c_ph m0]. symmetry. exact Gt. }
  { split; cbn [f_st s_ctl s_cur]; try reflexivity; [apply (cover_all g i z); [exact G|rewrite NgxOctets.lost_app, Lo; reflexivity]|unfold kepts; cbn [s_octs]; rewrite filter_app, length_app; cbn; lia|discriminate]. }
Qed.
End EXCHANGE.
Lemma new_calm i g z F cur nx out w ls E : octz i = g ++ z -> lost F = 0%Z -> List.length (filter is_kept F) <= 2 -> (forall o, cur = Some o -> o_sent o = false) -> Calm i (N cur nx out false g w false c0 ls E F).
Proof. intros G L Few S. split; cbn [s_ctl s_cur]; try reflexivity; [exact (cover_all _ _ _ _ G L _ _ _ _ _ _ _ _ _)|exact Few|intros o Eo So; rewrite (S o Eo) in So; discriminate So]. Qed.
(** A connection with nothing on it yet. *)
Theorem first_one : exists l, whole (l_end l) /\ calms (zoct g_up) role0 (Role (N None (Some kept_a) [] false g_up t_200 false c0 [l] [OutEv 0 true t_200 Whole] [Kept 0]) Live [the_entry]).
Proof.
  destruct (exchange (zoct g_up) g_up [] ltac:(vm_compute; reflexivity) _ _ _ (start_in [] g_up fresh0) g_up None [] [] [] [] [] up_first (or_introl eq_refl) eq_refl ltac:(cbn; lia)) as (m0 & s1 & W & C). exists (Life (start_in [] g_up fresh0) m0 s1 g_up g_up). split; [exact W|]. refine (calms_app _ _ _ _ (calms_one _ _ _ _ _) C).
  - apply quiet_role; [|reflexivity|cbn; discriminate]. refine (NNew cdk None [] [] [] false c0 [] [] [] _ g_up _ eq_refl). apply (StFirst cdk SI.new_request); [reflexivity|]. repeat split.
  - apply (new_calm _ _ []); [vm_compute; reflexivity|reflexivity|cbn; lia|intros o [= <-]; reflexivity].
Qed.
(** One that was kept behind the first request. *)
Theorem next_one l : exists l', whole (l_end l') /\ calms (zoct g_up ++ zoct g_up) (Role (N None (Some kept_a) [] false g_up t_200 false c0 [l] [OutEv 0 true t_200 Whole] [Kept 0]) Live [the_entry])
  (Role (N None (Some kept_b) [] false (g_up ++ g_up) (t_200 ++ t_200) false c0 [l; l'] [OutEv 0 true t_200 Whole; OutEv 1 true t_200 Whole] [Kept 0; Kept 1]) Live [the_entry; the_entry]).
Proof.
  destruct (exchange (zoct g_up ++ zoct g_up) (g_up ++ g_up) [] ltac:(vm_compute; reflexivity) _ _ _ (start_in g_mem [] fresh0) g_up (Some kept_a) t_200 [l] [OutEv 0 true t_200 Whole] [Kept 0] [the_entry] up_second (or_intror eq_refl) eq_refl ltac:(cbn; lia)) as (m0 & s1 & W & C).
  exists (Life (start_in g_mem [] fresh0) m0 s1 g_up (g_up ++ g_up)). split; [exact W|]. refine (calms_app _ _ _ _ _ C). refine (calms_app _ _ (Role (N (Some (Obj (start_in g_mem [] fresh0) false true false [] false false (start_in g_mem [] fresh0) None g_up)) (Some kept_a) [] false g_up t_200 false c0 [l] [OutEv 0 true t_200 Whole] [Kept 0]) Live [the_entry]) _ (calms_one _ _ _ _ _) (calms_one _ _ _ _ _)).
  - apply quiet_role; [|reflexivity|cbn; discriminate]. pose proof (StNext cdk kept_a fresh0 ltac:(repeat split)) as St. pose proof (NNew cdk (Some kept_a) [] g_up t_200 false c0 [l] [OutEv 0 true t_200 Whole] [Kept 0] _ [] St eq_refl) as X. rewrite app_nil_r in X. exact X.
  - apply (new_calm _ _ g_up); [vm_compute; reflexivity|reflexivity|cbn; lia|intros o [= <-]; reflexivity].
  - apply quiet_role; [|reflexivity|cbn; discriminate]. apply (NRead cdk (start_in g_mem [] fresh0) (more_of g_mem g_up)); [apply SLine; exact (CL.LRead (CL.Cfg (g_mem ++ []) 0 (Z.of_nat (List.length g_mem)) RL.PNull (Z.of_nat (List.length g_mem)) RL.fresh) g_up)|intros ? ?; discriminate|reflexivity|reflexivity].
  - apply (new_calm _ _ []); [vm_compute; reflexivity|reflexivity|cbn; lia|intros o [= <-]; reflexivity].
Qed.

(** ** The worker takes them *)
Section WORKER.
Context {Tm : times}.
Local Abbreviation Sstep := (sstep dcaps 0 cdk no_date a_page a_tag).
Local Abbreviation Good_ := (Good dcaps 0 cdk no_date a_page a_tag).
(** Only the role of connection [c] goes on, and its timers. *)
Record Only (c : nat) (s s' : server) : Prop := mkOnly {
  ol_now : w_now s' = w_now s; ol_clk : w_clk s' = w_clk s; ol_ph : w_ph s' = w_ph s; ol_off : forall d, d <> c -> w_ln s' d = w_ln s d;
  ol_in : a_in (w_ln s' c) = a_in (w_ln s c); ol_end : a_end (w_ln s' c) = a_end (w_ln s c); ol_out : a_out (w_ln s' c) = a_out (w_ln s c); ol_told : a_told (w_ln s' c) = a_told (w_ln s c);
  ol_acc : a_acc (w_ln s' c) = a_acc (w_ln s c); ol_why : a_why (w_ln s' c) = a_why (w_ln s c) }.
Lemma only_refl c s : Only c s s. Proof. split; auto. Qed.
Lemma only_on c a b d : Only c a b -> Only c b d -> Only c a d.
Proof. intros [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10] [B1 B2 B3 B4 B5 B6 B7 B8 B9 B10]. split; try congruence. intros e N. rewrite (B4 e N). exact (A4 e N). Qed.
Inductive inner (c : nat) (s : server) : server -> Prop := In0 : inner c s s | InS a b : inner c s a -> Sstep a b -> Only c a b -> inner c s b.
Lemma inner_only c s s' : inner c s s' -> Only c s s'. Proof. induction 1 as [|a b _ IH _ O]; [apply only_refl|exact (only_on _ _ _ _ IH O)]. Qed.
Lemma one_req : 0 < cp_req dcaps. Proof. apply Nat.ltb_lt. vm_compute. reflexivity. Qed.
Lemma inner_good c s s' : Good_ s -> inner c s s' -> Good_ s'. Proof. intros G. induction 1 as [|a b _ IH S _]; [exact G|exact (good_step _ _ _ _ _ _ one_req _ _ S IH)]. Qed.
Lemma calm_throws i n : Calm i n -> throws n = None.
Proof. intros [A B _ D _ _ F]. unfold throws. rewrite A, B, D. destruct (k_resp _); [reflexivity|]. destruct (s_cur n) as [o|]; [|reflexivity]. cbn [orb]. destruct (o_sent o) eqn:S; [rewrite (F o eq_refl S)|rewrite andb_false_r]; reflexivity. Qed.
(** At the time 0 of its clock, and while it runs. *)
Record Ready (s : server) (c : nat) : Prop := mkReady {
  rd_good : Good_ s; rd_ph : w_ph s 0 = Run; rd_clk : w_clk s 0 = 0; rd_acc : a_acc (w_ln s c) = Some 0; rd_end : a_end (w_ln s c) = None;
  rd_ok : forall o, s_cur (side_of (w_ln s c)) = Some o -> o_hand o = true -> a_ok (w_ln s c) = true; rd_calm : Calm (a_in (w_ln s c)) (side_of (w_ln s c)) }.
Lemma ready_step s c y : Ready s c -> rstep (a_or (w_ln s c)) y -> Calm (a_in (w_ln s c)) (f_st y) -> exists s', Sstep s s' /\ Only c s s' /\ a_or (w_ln s' c) = y /\ Ready s' c.
Proof.
  intros [G P Ck A E Ok Ca] St Cy. set (a := w_ln s c) in *. pose proof (go_ln _ _ _ _ _ _ _ G c) as F. fold a in F. destruct (fn_born _ _ _ _ _ _ _ _ _ F ltac:(congruence)) as (b & B & Lb).
  assert (La : a_last a = None) by (pose proof (fn_last _ _ _ _ _ _ _ _ _ F) as X; rewrite (calm_throws _ _ Ca) in X; exact X).
  assert (Yo : young dcaps 0 a = true).
  { unfold young. rewrite B. assert (Re : reqs (side_of a) <= 3) by (unfold reqs; pose proof (cm_few _ _ Ca); destruct (s_cur _); lia). apply andb_true_iff. split; [apply Nat.ltb_lt; apply (Nat.le_lt_trans _ 3); [exact Re|apply Nat.ltb_lt; vm_compute; reflexivity]|reflexivity]. }
  assert (Kk : forall o', s_cur (f_st y) = Some o' -> o_hand o' = true -> forall o, s_cur (side_of a) = Some o -> ok_then dcaps 0 a (f_st y) = true).
  { intros o' E' H' o Eo. unfold ok_then, ok_after. rewrite Eo, E', H', Yo. destruct (o_hand o) eqn:Ho; [exact (Ok o Eo Ho)|reflexivity]. }
  assert (Wk : works dcaps 0 cdk no_date a_page a_tag 0 Run (fun _ => First_due s 0) a (worked dcaps 0 0 a y (set_to 0 (a_rd a) (side_read (f_st y))) (set_to 0 (a_wr a) (side_write (f_st y))) (a_why a))).
  { apply Works; [exact St| | | | |exact (set_to_reset _ _ _)|exact (set_to_reset _ _ _)].
    - split; [exact (cm_in _ _ Cy)|right; split; [unfold no_more; rewrite (cm_shut _ _ Ca); exact (cm_ling _ _ Ca)|left; exact E]|rewrite (cm_gone _ _ Cy); discriminate].
    - exact Logic.I.
    - apply CsNot. rewrite (cm_shut _ _ Cy), (cm_shut _ _ Ca). reflexivity.
    - split; [intros o o' Eo Eo' _ So _; exact (Kk o' Eo' (cm_sent _ _ Cy o' Eo' So) o Eo)|rewrite La; discriminate|]. unfold last_then, last_after. rewrite (calm_throws _ _ Cy). intros x z X. discriminate X. }
  set (a' := worked _ _ _ _ _ _ _ _) in Wk. set (s' := Server (w_now s) (w_clk s) (w_ph s) (at_ c a' (w_ln s))). assert (S : Sstep s s') by (apply (SsWork _ _ _ _ _ _ s 0 c a'); [exact A|rewrite Ck, P; exact Wk]).
  exists s'. split; [exact S|]. assert (El : w_ln s' c = a') by apply at_at. split; [|split; [rewrite El; reflexivity|]].
  - split; try reflexivity; rewrite ?El; try reflexivity. intros d N. exact (at_off _ _ _ _ N).
  - split; rewrite ?El; auto; [exact (good_step _ _ _ _ _ _ one_req _ _ S G)|]. cbn [a' worked a_ok]. intros o' Eo' H'. change (side_of a') with (f_st y) in Eo'. destruct (role_deed _ _ _ _ _ _ St) as [Q|De]; [|].
    + destruct (s_cur (f_st (a_or a))) as [o|] eqn:Eo; [exact (Kk o' Eo' H' o Eo)|]. congruence.
    + fold (side_of a) in De. destruct De as [X1 X2 _|o X1 X2 H2 _ _ _|o o2 X1 X2 _ _ _|o X1 _ _ X2 _ _]; [congruence|rewrite X2 in Eo'; injection Eo' as <-; congruence|exact (Kk o' Eo' H' o X1)|congruence].
Qed.
Theorem inner_run s c y : Ready s c -> calms (a_in (w_ln s c)) (a_or (w_ln s c)) y -> exists s', inner c s s' /\ a_or (w_ln s' c) = y /\ Ready s' c.
Proof.
  intros R C. induction C as [|y z _ (s1 & I & E & R1) St Ca]; [exists s; split; [apply In0|]; split; [reflexivity|exact R]|]. rewrite <- E in St. rewrite <- (ol_in _ _ _ (inner_only _ _ _ I)) in Ca.
  destruct (ready_step _ _ _ R1 St Ca) as (s2 & S & O & E2 & R2). exists s2. split; [exact (InS _ _ _ _ I S O)|]. split; assumption.
Qed.
(** Behind them it waits for the next request, with the keepalive timer. *)
Theorem idle_timer s c : Ready s c -> side_read (side_of (w_ln s c)) = Some KKeep -> s_out (side_of (w_ln s c)) = [] -> a_rd (w_ln s c) = Some (Ent KKeep 0 keep_ms) /\ a_wr (w_ln s c) = None.
Proof.
  intros [G P Ck A _ _ Ca] Sr So. pose proof (fn_ent _ _ _ _ _ _ _ _ _ (go_ln _ _ _ _ _ _ _ G c)) as F. unfold Right, has, kind_in, ph_of, clk_of in F. rewrite A, P, Ck in F. cbn [alive] in F. split.
  - specialize (F false). cbn [ent_of] in F. rewrite Sr in F. destruct (a_rd _) as [[k x d]|]; [|discriminate F]. destruct F as ([= <-] & (B & _ & _ & D)). cbn in *. rewrite (D eq_refl). replace x with 0 by lia. reflexivity.
  - specialize (F true). cbn [ent_of] in F. unfold side_write in F. rewrite (cm_shut _ _ Ca), So in F. destruct (a_wr _); [|reflexivity]. destruct F as (F & _). discriminate F.
Qed.
End WORKER.
