(** * DELTA48: refusals that happen

    Four first requests on a connection, each refused at its first line, and
    what goes out: executions of [nginx_wide] from the first state to the
    close.

    - [refused_400]: a line that is no request: a page, by its length;
    - [refused_head]: "HEAD / HTTP/2.0": 505, the length and no page;
    - [refused_nine]: "HEAD /" without a version: the page and no head;
    - [served_nine]: "GET /": HTTP/0.9, a response without a head.

    In each no request was read whole, and nothing was kept.  No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From NginxFV Require SpecRequestLine SpecRequestInit SpecJoinWit.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition page : bytes := [x6e; x6f].
Definition refuser (z : nat) : resp := Resp z [x4e; x6f] [] [] false [] page.
Lemma refuser_ok z : 400 <= z < 600 -> resp_ok (refuser z).
Proof. intros H. split; try reflexivity; cbn [refuser r_code r_body]; [lia|]. unfold no_body. rewrite orb_true_iff, !Nat.eqb_eq. lia. Qed.
Local Abbreviation Wrun := (wide_run cdw (origin_step cdw)).
(** What a connection shows on which one request came, and was refused. *)
Definition Refused (w : list Z) (x : bytes) : Prop := exists s, Wrun s /\ s_got s = w /\ s_wire s = x /\ s_resp s = [OutEv 0 true x Whole] /\ s_lives s = [] /\ s_shut s = true /\ s_next s = None /\ (forall n, ~ In (Kept n) (s_octs s)).
Lemma wide_sides a b : Wrun a -> sides cdw a b -> Wrun b.
Proof. intros A. induction 1 as [|b c _ IH S]; [exact A|]. exact (WRS _ _ _ _ IH (WBase _ _ _ _ (OSide _ _ _ S))). Qed.
Lemma send_close x s bg tb w : x <> [] ->
  Wrun (N (Some (Obj s false true true [] false false bg None tb)) None x false w [] false kr [] [OutEv 0 true x Whole] []) -> Refused w x.
Proof.
  intros Nx R. eexists. split; [eapply WRS; [eapply WRS; [eapply WRS; [eapply WRS; [exact R|]|]|]|]|].
  - apply WBase, OSide. pose proof (NSend cdw (Obj s false true true [] false false bg None tb) None x [] w [] false kr [] [OutEv 0 true x Whole] [] Nx) as X. rewrite app_nil_r in X. exact X.
  - apply WBase, OSide, NFinResp; [reflexivity|discriminate|discriminate].
  - apply WBase, OSide, NLinger. reflexivity.
  - apply WBase, OSide, NShut.
  - cbn. repeat split. intros n [H|[]]. discriminate H.
Qed.
Lemma begun_on w : Wrun (N (Some (Obj (start_in [] w fresh0) false true false [] false false (start_in [] w fresh0) None w)) None [] false w [] false c0 [] [] []).
Proof.
  eapply WRS; [constructor|]. apply WBase, OSide. refine (NNew cdw None [] [] [] false c0 [] [] [] _ w _ eq_refl). apply (StFirst cdw SI.new_request); [reflexivity|]. repeat split.
Qed.
Lemma refused_first w z hd nine s2 : refuses cdw (start_in [] w fresh0) s2 z hd nine -> 400 <= z < 600 -> refusal hd nine (refuser z) <> [] -> Refused w (refusal hd nine (refuser z)).
Proof.
  intros R B Nx. eapply send_close; [exact Nx|]. eapply WRS; [apply begun_on|]. apply WLast.
  pose proof (LRefuse cdw _ _ _ _ _ false (start_in [] w fresh0) None w None [] w [] false [] [] [] (refusal hd nine (refuser z)) [] (refuser z) R (refuser_ok z B) eq_refl ltac:(lia) eq_refl (app_nil_r _) Nx) as X. rewrite app_nil_r in X. refine (X _). reflexivity.
Qed.
Local Ltac at_line := match goal with |- Refused ?w (refusal ?hd ?nine _) => eapply (refused_first w _ hd nine); [refine (RfLine cdw (CL.Cfg w 0 0 RL.PNull 0 RL.fresh) fresh0 [] [] _ _); vm_compute; discriminate|cbn; lia|vm_compute; discriminate] end.

Definition bad_line : list Z := Eval vm_compute in SW.line "?".
Theorem refused_400 : Refused bad_line (refusal false false (refuser 400)).
Proof. at_line. Qed.
Definition bad_version : list Z := Eval vm_compute in SW.line "HEAD / HTTP/2.0".
Theorem refused_head : Refused bad_version (refusal true false (refuser 505)).
Proof. at_line. Qed.
Definition head_nine : list Z := Eval vm_compute in SW.line "HEAD /".
Theorem refused_nine : Refused head_nine (refusal true true (refuser 400)) /\ refusal true true (refuser 400) = page.
Proof. split; [|reflexivity]. at_line. Qed.
(** The three texts. *)
Theorem refused_texts : refusal false false (refuser 400) = resp_text [] (refuser 400) /\ refusal true false (refuser 505) = resp_text s_HEAD (refuser 505) /\
  resp_body [] (refuser 400) = page /\ resp_body s_HEAD (refuser 505) = [] /\ In (n_length, [x32]) (resp_fields (refuser 505)) /\ In (n_connection, v_close) (resp_fields (refuser 505)).
Proof. repeat split; vm_compute; auto. Qed.

Definition get_nine : list Z := Eval vm_compute in SW.line "GET /".
Theorem served_nine : Refused get_nine page.
Proof.
  assert (R : exists s v, c_ph s = PEnd (E09 v) /\ quiet Quick (start_in [] get_nine fresh0) s).
  { do 2 eexists. split; [|eapply Q1; [eapply SLineOk; vm_compute; reflexivity|intros ? ?; discriminate|vm_compute; reflexivity|eapply Q1; [eapply (SHost09 _ _ _ _ _ _ _ _ _ 0); [apply HK.HpNone; left; vm_compute; reflexivity|vm_compute; reflexivity]|intros ? ?; discriminate|vm_compute; reflexivity|apply Q0]]]. reflexivity. }
  destruct R as (s & v & E & R). eapply send_close; [discriminate|]. eapply WRS; [|apply WLast].
  2: exact (LNine cdw s v false (start_in [] get_nine fresh0) None get_nine None [] get_nine [] false [] [] [] page [] E).
  exact (wide_sides _ _ (begun_on _) (lift_read _ _ true false [] false false (start_in [] get_nine fresh0) None get_nine None [] get_nine [] false [] [] [] R)).
Qed.
