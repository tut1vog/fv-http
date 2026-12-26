(** A non-buffering request head, RFC 9110 §10.1.1. No local response
    is available. Both bodies remain entirely unwritten. *)
From Stdlib Require Import List.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Sound Response RRole HFContext HFUri HFPersist HFOctets
  HFServerRead HFClientRead HFSeq HFServerConn HFClientConn HFConn HFMultiEx
  HFExpect HFExpectConn HFExpectConnEx HFProxyRunEx HFRoles HFInterleave.
From Stdlib Require String. Import ListNotations String.StringSyntax. Local Open Scope string_scope.

Definition pair_cfg := Link (Line cl2 px dec_e BySent)
  (Line (mkCcfg RoleProxy true Should) oe dec_e BySent)
  IProxy Should px0 kc (fun j => j) (fun j h => Relayed j h) (fun _ _ _ _ => False).

Definition queued q hd := mkCconn [] [] EOpen [q] [q] [] [] (hd ++ B "xy") MSend.
Definition written q hd := mkCconn [] [] EOpen [q] [q] [] hd (B "xy") MSend.
Definition incoming := mkSconn hde1 hde1 EOpen [] Reading false 0 [] [] [] WOpen [].
Definition parsed := mkSconn hde1 hde1 EOpen [] (Bodying qe1) false 0 [] [] [] WOpen [].
Definition front := Pt (written qe1 hde1) parsed [incoming;sfresh].
Definition back := Pt (written qe2 hde2) sfresh [].

Lemma queue l q hd : c_persist (cli l) = true ->
  says_close (req_fields q) = false -> PlanOk (mkPlan q hd (B "xy") false) -> move l start (Pt (queued q hd) sfresh []).
Proof.
  intros P C [Q _]. apply client_move. apply J_client.
  - pose proof (K_start (cli l) cfresh q (hd ++ B "xy") false eq_refl eq_refl eq_refl Q ltac:(unfold SaysAlways; rewrite P; discriminate) ltac:(reflexivity)) as K. rewrite C in K. exact K.
  - exists []; reflexivity.
  - apply fin_same.
Qed.

Lemma write_head l q hd :
  move l (Pt (queued q hd) sfresh []) (Pt (written q hd) sfresh []).
Proof.
  apply client_move. apply J_client.
  - exact (K_write _ (queued q hd) hd (B "xy") (or_introl eq_refl) eq_refl).
  - exists []; reflexivity.
  - apply fin_same.
Qed.

Lemma received : move (down pair_cfg) (Pt (written qe1 hde1) sfresh [])
    (Pt (written qe1 hde1) incoming [sfresh]).
Proof.
  assert (S : SStep px sfresh incoming) by (apply (W_arrive px sfresh hde1); [reflexivity|discriminate]).
  apply server_move; [apply J_server; [exact S|exists []; symmetry; apply app_nil_r|apply fin_same]|
    exact S|apply proxy_free; reflexivity|intros q r t; discriminate].
Qed.

Lemma parsed_head : move (down pair_cfg) (Pt (written qe1 hde1) incoming [sfresh]) front.
Proof.
  assert (H : head_loop lenient_req 100 hde1 = Ok ((req_method qe1, req_target qe1, (1,1)), req_fields qe1) [])
    by (vm_compute; reflexivity).
  assert (S : SStep px incoming parsed).
  { apply (W_pass px incoming (Bodying qe1) hde1); [reflexivity|]. apply R1_head. exists []. split; [apply head_loop_sound in H; exact H|].
    repeat split; vm_compute; reflexivity. }
  apply server_move; [apply J_server; [exact S|exists []; symmetry; apply app_nil_r|apply fin_same]|
    exact S|apply proxy_free; reflexivity|intros q r t; discriminate].
Qed.

Lemma front_only : run pair_cfg front start.
Proof.
  eapply downstream; [|exact parsed_head|].
  eapply downstream; [|exact received|].
  eapply downstream; [|exact (write_head _ qe1 hde1)|].
  eapply downstream; [|exact (queue (down pair_cfg) qe1 hde1 eq_refl eq_refl plane1)|].
  apply initial. repeat split; discriminate.
  all: constructor; intros [|j]; discriminate.
Qed.

Lemma with_request b : c_sent (reader b) = [qe2] -> aligned pair_cfg front b.
Proof.
  intros E. constructor.
  - rewrite E. intros [|[|j]] q N; try discriminate. injection N as <-.
    exists qe1. split; [right; split; [reflexivity|exists parsed; split; [left; reflexivity|split; reflexivity]]|].
    intros rr. split; [reflexivity|exact fwd_ee].
  - intros [|i]; discriminate.
Qed.

Theorem expect_relay : run pair_cfg front back /\
  s_log (writer front) = [] /\ s_pre (writer front) = [] /\
  c_out (reader front) = hde1 /\ c_out (reader back) = hde2 /\
  c_left (reader front) = B "xy" /\ c_left (reader back) = B "xy".
Proof.
  split; [|repeat split].
  eapply upstream; [|exact (write_head _ qe2 hde2)|apply with_request; reflexivity].
  eapply upstream; [exact front_only|exact (queue (up pair_cfg) qe2 hde2 eq_refl eq_refl plane2)|apply with_request; reflexivity].
Qed.
