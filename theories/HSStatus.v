(** * HS-V-C, HS561-HS565 (file HSStatus): the status range is not in the domain

    The HF line's answer to HS-F235 (see [theories/HSRange.v]) is that a
    final response in 200-599 is the role entry's obligation, checked at
    [HFIngressTransaction.session], and that the connection layer does not
    check it.  These two runs, that line's work, show what that means for
    this line: a complete run of [HSBoth.DomBoth] whose final response has
    status 042, and one with 700.  So [HSBoth.DomBoth] does not give
    [100 <= st], and the premise [HSResolve.finalok_of_run] carries stays
    explicit; [HCCv1] is not changed.

    [any_status] is the general run: any response that parses strictly,
    is not interim, is not 101 and does not ask to close. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole H1Ser RSer Server
  HFContext HFUri HFReceive HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFLimits HFDuplexEx HFMultiEx
  HSClose HSFixed HSHccFix HSBoth.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Section Any.
Variables (T : bytes) (R : response).
Hypothesis RE : resp_exec rstrict false 200 (B "GET") T = Ok (R, CKeep) [].
Hypothesis RF : interim (rsp_status R) = false.
Hypothesis R1 : rsp_status R <> 101.
Hypothesis RC : says_close (rsp_fields R) = false.

Definition k1 := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend.
Definition k2 := mkCconn [] [] EOpen [gq] [gq] [] gu [] MSend.
Definition k3 := mkCconn T T EOpen [gq] [gq] [] gu [] MSend.
Definition k4 := mkCconn T [] EOpen [gq] [] [(0, R)] gu [] MSend.
Definition s1 := mkSconn gu gu EOpen [] Reading false 0 [] [] [] WOpen [].
Definition s2 := mkSconn gu [] EOpen [Took gq] Reading false 0 [] [] [] WOpen [].
Definition s3 := mkSconn gu [] EOpen [Took gq] Reading false 1 [[R]] [] T WOpen [].
Definition s4 := mkSconn gu [] EOpen [Took gq] Reading false 1 [[R]] T [] WOpen [].

Theorem any_status : DomBoth cl2 origin_idle (k4, s4) [s4; s3; s2; s1; sfresh].
Proof.
  split; [split; [exact no_limits_ok|]|split; exact I].
  assert (V : ReqOctets strict gu gq false)
    by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Rq : forall z, Req lenient_req (gu ++ z) gq z false)
    by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ V) z)).
  assert (G : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq []))]).
  assert (U : RspOctets rstrict (B "GET") T R CKeep).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") T R [] CKeep RE) as X.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) X) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr : Replied (Took gq) [R] T CKeep)
    by (exists false; apply W_final; [exact U|exact RF|intros X; destruct (R1 X)]).
  assert (Cs : ClientSays RoleUA EOpen (B "GET") T (CRead R [] CKeep)).
  { apply CS_read. rewrite <- (app_nil_r T).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) [])). }
  assert (C0 : forall a, Begins ([] : bytes) a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a : bytes, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  assert (Fi : is_final gq R = true) by (apply final_interim; [exact RF|intros X; destruct (R1 X)]).
  refine (JG_client _ _ _ _ k3 k4 s4 _ _ (K_final cl2 k3 gq [] R [] CKeep (or_introl eq_refl) eq_refl Cs Fi) (Cr _) (fin_same _ _ _ _) I).
  refine (JG_client _ _ _ _ k2 k3 s4 _ _ (K_arrive cl2 k2 T eq_refl ltac:(discriminate)) (Cr _) (fin_same _ _ _ _) I).
  refine (JG_server _ _ _ _ k2 s3 s4 _ _ (W_write origin_idle s3 T [] (eq_sym (app_nil_r _)) (or_introl eq_refl)) (Cr _) (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle s3 s4 eq_refl))).
  refine (JG_server _ _ _ _ k2 s2 s3 _ _
     (W_answer origin_idle s2 (Took gq) [R] T CKeep false eq_refl eq_refl eq_refl Wr
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(intros _ X; discriminate X) ltac:(discriminate) ltac:(discriminate))
     (Cr _) (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle s2 s3 eq_refl))).
  assert (Q2 : RefusalStep origin_idle s1 s2).
  { intros a E. injection E as <-. exact I. }
  refine (JG_server _ _ _ _ k2 s1 s2 _ _
     (W_take origin_idle s1 (Took gq) Reading [] false eq_refl (R1_take _ _ _ _ _ _ _ _ _ (or_intror (conj eq_refl G))) _) (Cr _) (fin_same _ _ _ _) Q2).
  2: { pose proof (Rq []) as X. rewrite app_nil_r in X. exact X. }
  2: { apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  refine (JG_server _ _ _ _ k2 sfresh s1 _ _ (W_arrive origin_idle sfresh gu eq_refl ltac:(discriminate)) (Cr _) (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle sfresh s1 eq_refl))).
  refine (JG_client _ _ _ _ k1 k2 sfresh _ _ (K_write cl2 k1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _))) (C0 _) (fin_same _ _ _ _) I).
  exact (JG_client _ _ _ _ cfresh k1 sfresh _ (JG_here _ _ _ _)
     (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)) (C0 _) (fin_same _ _ _ _) I).
Qed.
End Any.

Definition T42 := lines [B "HTTP/1.1 042 X"; B "Content-Length: 0"; []].
Definition R42 := mkResponse (1,1) 42 (B "X") [(B "Content-Length", B "0")] [] [].
Definition T700 := lines [B "HTTP/1.1 700 X"; B "Content-Length: 0"; []].
Definition R700 := mkResponse (1,1) 700 (B "X") [(B "Content-Length", B "0")] [] [].
Theorem below : DomBoth cl2 origin_idle (k4 T42 R42, s4 T42 R42) [s4 T42 R42; s3 T42 R42; s2; s1; sfresh].
Proof. apply any_status; vm_compute; first [reflexivity|discriminate|congruence]. Qed.
Theorem above : DomBoth cl2 origin_idle (k4 T700 R700, s4 T700 R700) [s4 T700 R700; s3 T700 R700; s2; s1; sfresh].
Proof. apply any_status; vm_compute; first [reflexivity|discriminate|congruence]. Qed.
Print Assumptions below. Print Assumptions above.
