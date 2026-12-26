(** A complete single-request switching path decomposed at each write,
    receive and parse boundary. Usable on either side of a proxy. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Exec Response RRole Server HFContext
  HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFProxy HFRequestFields
  HFSeq HFServerConn HFClientConn HFConn HFExpectConn HFInterleave.
Import ListNotations.

Record plan := Plan { request_of : request; outgoing : bytes; response_of : response; incoming : bytes }.
Section Path.
Variable l : line.
Variable z : plan.
Let q := request_of z.
Let u := outgoing z.
Let r := response_of z.
Let v := incoming z.

Definition queue := mkCconn [] [] EOpen [q] [q] [] [] u MSend.
Definition sent := mkCconn [] [] EOpen [q] [q] [] u [] MSend.
Definition got := mkCconn v v EOpen [q] [q] [] u [] MSend.
Definition read := mkCconn v [] EOpen [q] [] [(0,r)] u [] MSwitched.
Definition arrived := mkSconn u u EOpen [] Reading false 0 [] [] [] WOpen [].
Definition taken := mkSconn u [] EOpen [Took q] Halted false 0 [] [] [] WOpen [].
Definition decided := mkSconn u [] EOpen [Took q] Halted false 1 [[r]] [] v WSwitched [].
Definition wrote := mkSconn u [] EOpen [Took q] Halted false 1 [[r]] v [] WSwitched [].
Definition a1 := Pt queue sfresh [].
Definition a2 := Pt sent sfresh [].
Definition a3 := Pt sent arrived [sfresh].
Definition a4 := Pt sent taken [arrived;sfresh].
Definition a5 := Pt sent decided [taken;arrived;sfresh].
Definition a6 := Pt sent wrote [decided;taken;arrived;sfresh].
Definition a7 := Pt got wrote (past a6).
Definition a8 := Pt read wrote (past a6).

Record ready : Prop := {
  rq : ReqOctets strict u q false;
  rs : RspOctets rstrict (req_method q) v r CTunnel;
  version : snd (req_version q) = 1;
  continuing : says_close (req_fields q) = false;
  no_wait : expects q = false;
  persistent : c_persist (cli l) = true;
  invited : rsp_status r = 101 -> offers_upgrade q = true;
  status : interim (rsp_status r) = false;
  final : is_final q r = true;
  closes : rsp_status r <> 101 -> SaysAlways (k_persist (srv l)) (rsp_fields r);
  switched : SwitchOk q [r]
}.

Hypothesis P : ready.
Lemma m1 : move l start a1.
Proof.
  apply client_move. apply J_client; [|eexists; reflexivity|apply fin_same].
  pose proof (K_start (cli l) cfresh q u false eq_refl eq_refl eq_refl (rq P)
    ltac:(unfold SaysAlways; rewrite (persistent P); discriminate) ltac:(reflexivity)) as H.
  rewrite (continuing P) in H. exact H.
Qed.
Lemma m2 : move l a1 a2.
Proof.
  apply client_move. apply J_client; [|eexists; reflexivity|apply fin_same].
  exact (K_write (cli l) queue u [] (or_introl eq_refl) (eq_sym (app_nil_r _))).
Qed.
Lemma m3 : move l a2 a3.
Proof.
  pose proof (W_arrive (srv l) sfresh u eq_refl (ltac:(discriminate))) as S.
  apply server_move; [apply J_server; [exact S|exists []; symmetry; apply app_nil_r|apply fin_same]|exact S| |].
  - apply quiet_step. intros s rest E. inversion E. reflexivity.
  - intros q0 r0 t. discriminate.
Qed.
Lemma m4 : move l a3 a4.
Proof.
  pose proof (proj2 (octets_strict lenient_req _ _ _ (rq P)) []) as R.
  rewrite app_nil_r in R.
  assert (S : SStep (srv l) arrived taken).
  { apply (W_take (srv l) arrived (Took q) Halted [] false eq_refl
      (R1_take _ _ _ _ _ _ _ _ R (or_introl eq_refl))).
    apply E_took; [intros N; exfalso; apply N; apply P_11;
      [exact (continuing P)|rewrite (version P); lia]|discriminate]. }
  apply server_move; [apply J_server; [exact S|exists []; symmetry; apply app_nil_r|apply fin_same]|exact S| |].
  - apply unowed_step. intros s rest q0 E. inversion E; subst.
    intros F. change ([Took q] = [Took q0]) in F. injection F as <-.
    intros [X _]. rewrite (no_wait P) in X. discriminate.
  - intros q0 r0 t. discriminate.
Qed.
Lemma m5 : move l a4 a5.
Proof.
  assert (W : Replied (Took q) [r] v CTunnel).
  { exists false. apply W_final; [exact (rs P)|exact (status P)|exact (invited P)]. }
  assert (S : SStep (srv l) taken decided).
  { refine (W_switch (srv l) taken (Took q) [r] v eq_refl eq_refl eq_refl eq_refl W
      (closes P) _ eq_refl). intros a E. injection E as <-. exact (switched P). }
  apply server_move; [apply J_server; [exact S|exists []; symmetry; apply app_nil_r|apply fin_same]|exact S| |].
  - apply quiet_step. intros s rest E. inversion E. reflexivity.
  - intros q0 r0 t. discriminate.
Qed.
Lemma m6 : move l a5 a6.
Proof.
  pose proof (W_write (srv l) decided v [] (eq_sym (app_nil_r _))
    (or_intror (or_intror eq_refl))) as S.
  apply server_move; [apply J_server; [exact S|exists []; symmetry; apply app_nil_r|apply fin_same]|exact S| |].
  - apply quiet_step. intros s rest E. inversion E. reflexivity.
  - intros q0 r0 t. discriminate.
Qed.
Lemma m7 : move l a6 a7.
Proof.
  apply client_move. apply J_client; [|exists []; symmetry; apply app_nil_r|apply fin_same].
  exact (K_arrive (cli l) sent v eq_refl (ltac:(discriminate))).
Qed.
Lemma m8 : move l a7 a8.
Proof.
  apply client_move. apply J_client; [|exists []; symmetry; apply app_nil_r|apply fin_same].
  refine (K_final (cli l) got q [] r [] CTunnel (or_introl eq_refl) eq_refl _ (final P)).
  apply CS_read. change (c_in got) with v. rewrite <- (app_nil_r v).
  exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (rs P false) [])).
Qed.
End Path.
