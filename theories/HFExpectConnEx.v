(** * HF-III-H1: Expect on a persistent connection, on concrete octets (HF-R4)

    The POST of HF-III-E ([HFExpectEx.q_e]: "Expect: 100-continue",
    two octets of content), on a connection of an origin server
    ([oe]), from a fresh state.  Each run is a [HFExpectConn.SPath];
    the compliant ones are [EPath]s.

    - [continue_then_body]: the header section is in, bare; the server
      sends a 100, writes it; the content comes and is read; the final
      response goes out as one group with the 100; the next request is
      read where this one ended ([continue_reuse]);
    - [early_final_read]: a 200 on the header section alone, before the
      content; the content is then read (RFC 9112 §9.3) and the
      connection goes on to the next request ([early_reuse]);
    - [early_final_dropped]: the same 200, then the server stops reading
      ([HFSeq.R1_drop]): the request is answered and never recorded, and
      no next request is read ([HFExpectConn.halted_fixed]);
    - [early_close]: a 417 that closes, on the header section alone:
      the connection halts, with no record ([early_close_halts]);
    - [waiting_breaks]: the reverse case.  The server waits: it lets
      the content come and reads it with nothing sent.  Every step is a
      step of the connection ([SPath]), and the run is not compliant
      ([~ EPath]); the same run is compliant for a proxy
      ([waiting_proxy]), which §10.1.1 lets forward without a 100.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole H1Ser RSer Server HFContext HFUri HFOctets
  HFServerRead HFClientRead HFDuplex HFDuplexEx HFGiven HFRequestFields HFProxy HFPersist HFClient HFExpect HFExpectEx HFSeq HFServerConn HFMulti HFExpectConn.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition oe : scfg := mkScfg false true no_limits Should (fun _ => False).
Definition px : scfg := mkScfg true true no_limits Should (fun _ => False).
Definition bd : bytes := B "xy".
(** The next request on the connection. *)
Definition q_n : request := q_of (B "GET").
Definition u_n : bytes := ser q_n.

Lemma head_e : forall z, Head lenient_req (hd_e ++ z) (req_method q_e, req_target q_e, req_version q_e) (req_fields q_e) z.
Proof.
  assert (H : head_loop lenient_req 100 hd_e = Ok ((B "POST", B "/", (1, 1)), req_fields q_e) []) by (vm_compute; reflexivity).
  apply head_loop_sound in H. destruct (head_cut _ _ _ _ _ H) as (u & E & _ & K). rewrite app_nil_r in E. subst u. exact K.
Qed.
Lemma head_of_e z : HeadOf (hd_e ++ z) q_e.
Proof. exists z. split; [exact (head_e z)|]. vm_compute. auto. Qed.
Lemma bare_e : Head lenient_req hd_e (req_method q_e, req_target q_e, req_version q_e) (req_fields q_e) [].
Proof. pose proof (head_e []) as H. rewrite app_nil_r in H. exact H. Qed.
Lemma req_e z : Req lenient_req (hd_e ++ bd ++ z) q_e z false.
Proof.
  assert (V : ReqOctets strict (ser q_e) q_e false) by (split; [vm_compute; discriminate|]; intros y; exact (ser_roundtrip q_e y ltac:(vm_compute; reflexivity))).
  rewrite ser_e in V. rewrite app_assoc. exact (proj2 (octets_strict lenient_req _ _ _ V) z).
Qed.
Lemma go_e : MayGoOn false q_e false.
Proof. split; [reflexivity|]. apply (kept_req (hd_e ++ bd ++ []) q_e []). exact (req_e []). Qed.
Lemma req_n z : Req lenient_req (u_n ++ z) q_n z false.
Proof.
  assert (V : ReqOctets strict u_n q_n false) by (split; [vm_compute; discriminate|]; intros y; exact (ser_roundtrip q_n y ltac:(vm_compute; reflexivity))).
  exact (proj2 (octets_strict lenient_req _ _ _ V) z).
Qed.
Lemma go_n : MayGoOn false q_n false.
Proof. split; [reflexivity|]. apply (kept_req (u_n ++ []) q_n []). exact (req_n []). Qed.
Lemma owed_e : Owed q_e true.
Proof. split; [vm_compute; reflexivity|]. split; [cbn; lia|reflexivity]. Qed.
Lemma persists_e : ReqPersists false q_e.
Proof. exact (proj2 go_e). Qed.

(** The states the runs share: the header section comes, and is read. *)
Definition e1 : sconn := mkSconn hd_e hd_e EOpen [] Reading false 0 [] [] [] WOpen [].
Definition e2 : sconn := mkSconn hd_e hd_e EOpen [] (Bodying q_e) false 0 [] [] [] WOpen [].
Lemma path_e2 c : SPath c [e2; e1; sfresh].
Proof.
  apply SP_step; [apply SP_step; [apply SP_one|exact (W_arrive c sfresh hd_e eq_refl ltac:(discriminate))]|].
  pose proof (W_pass c e1 (Bodying q_e) hd_e eq_refl (R1_head _ _ _ q_e hd_e ltac:(rewrite <- (app_nil_r hd_e); exact (head_of_e [])))) as H. exact H.
Qed.
Lemma epath_e2 : EPath oe [e2; e1; sfresh].
Proof.
  apply EP_step; [apply EP_step; [apply EP_one|exact (W_arrive oe sfresh hd_e eq_refl ltac:(discriminate))|apply quiet_step; intros s r E; injection E as <- _; reflexivity]| |].
  - exact (W_pass oe e1 (Bodying q_e) hd_e eq_refl (R1_head _ _ _ q_e hd_e ltac:(rewrite <- (app_nil_r hd_e); exact (head_of_e [])))).
  - apply quiet_step. intros s r E. injection E as <- _. reflexivity.
Qed.
Lemma bare_e2 : HeadBare q_e e2.
Proof. split; [reflexivity|exact bare_e]. Qed.

(** ** A 100, then the content, then the final response *)
Definition c3 : sconn := mkSconn hd_e hd_e EOpen [] (Bodying q_e) false 0 [] [] t100 WOpen [(r100, t100)].
Definition c4 : sconn := mkSconn hd_e hd_e EOpen [] (Bodying q_e) false 0 [] t100 [] WOpen [(r100, t100)].
Definition c5 : sconn := mkSconn (hd_e ++ bd) (hd_e ++ bd) EOpen [] (Bodying q_e) false 0 [] t100 [] WOpen [(r100, t100)].
Definition c6 : sconn := mkSconn (hd_e ++ bd) [] EOpen [Took q_e] Reading false 0 [] t100 [] WOpen [(r100, t100)].
Definition c7 : sconn := mkSconn (hd_e ++ bd) [] EOpen [Took q_e] Reading false 1 [[r100; ok3_r]] t100 ok3 WOpen [].
Definition c8 : sconn := mkSconn (hd_e ++ bd) [] EOpen [Took q_e] Reading false 1 [[r100; ok3_r]] (t100 ++ ok3) [] WOpen [].
Definition c9 : sconn := mkSconn ((hd_e ++ bd) ++ u_n) u_n EOpen [Took q_e] Reading false 1 [[r100; ok3_r]] (t100 ++ ok3) [] WOpen [].
Definition c10 : sconn := mkSconn ((hd_e ++ bd) ++ u_n) [] EOpen [Took q_e; Took q_n] Reading false 1 [[r100; ok3_r]] (t100 ++ ok3) [] WOpen [].

Theorem continue_then_body : EPath oe [c10; c9; c8; c7; c6; c5; c4; c3; e2; e1; sfresh] /\
  s_said c10 = [[r100; ok3_r]] /\ s_out c10 = t100 ++ ok3 /\ s_log c10 = [Took q_e; Took q_n].
Proof.
  assert (H3 : SStep oe e2 c3).
  { apply (W_early oe e2 q_e r100 t100 CKeep false eq_refl eq_refl eq_refl eq_refl eq_refl u100 ltac:(discriminate)); [|intros E; discriminate E|intros E; discriminate E].
    intros _. split; [cbn; lia|split; reflexivity]. }
  assert (H4 : SStep oe c3 c4) by exact (W_write oe c3 t100 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H5 : SStep oe c4 c5) by exact (W_arrive oe c4 bd eq_refl ltac:(discriminate)).
  assert (H6 : SStep oe c5 c6).
  { pose proof (req_e []) as R0. rewrite app_nil_r in R0.
    apply (W_take oe c5 (Took q_e) Reading [] false eq_refl (R1_rest _ _ _ q_e [] false Reading _ R0 (or_intror (conj eq_refl go_e)))).
    apply E_took; [intros N; destruct (N persists_e)|discriminate]. }
  assert (Wr : Replied (Took q_e) ([r100] ++ [ok3_r]) (t100 ++ ok3) CKeep).
  { exists false. apply W_interim with (k0 := CKeep); [exact u100|reflexivity|reflexivity|]. apply W_final; [exact u200|reflexivity|discriminate]. }
  assert (H7 : SStep oe c6 c7).
  { refine (W_answer oe c6 (Took q_e) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate) (fun X => ltac:(discriminate X))).
    intros _ E. discriminate E. }
  assert (H8 : SStep oe c7 c8) by exact (W_write oe c7 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H9 : SStep oe c8 c9) by exact (W_arrive oe c8 u_n eq_refl ltac:(discriminate)).
  assert (H10 : SStep oe c9 c10).
  { pose proof (req_n []) as R0. rewrite app_nil_r in R0.
    apply (W_take oe c9 (Took q_n) Reading [] false eq_refl (R1_take _ _ _ q_n [] false Reading _ R0 (or_intror (conj eq_refl go_n)))).
    apply E_took; [intros N; destruct (N (proj2 go_n))|discriminate]. }
  split; [|split; [reflexivity|split; reflexivity]].
  assert (Q : forall s0 r0 s', s_log s' = s_log s0 -> True -> ExpectStep oe (s0 :: r0) s').
  { intros s0 r0 s' L _. apply quiet_step. intros s r E. injection E as <- _. exact L. }
  apply EP_step; [|exact H10|apply not_bodying_step; intros q E; discriminate E].
  apply EP_step; [|exact H9|apply Q; [reflexivity|exact I]].
  apply EP_step; [|exact H8|apply Q; [reflexivity|exact I]].
  apply EP_step; [|exact H7|apply not_bodying_step; intros q E; discriminate E].
  apply EP_step; [|exact H6|].
  2: { intros s rest q l1 s0 l2 E _ _ _ _ _ _ _ _. injection E as <- _. exists (r100, t100). split; [left; reflexivity|left; reflexivity]. }
  apply EP_step; [|exact H5|apply Q; [reflexivity|exact I]].
  apply EP_step; [|exact H4|apply Q; [reflexivity|exact I]].
  apply EP_step; [exact epath_e2|exact H3|apply Q; [reflexivity|exact I]].
Qed.

(** The next request is read from where this one ended. *)
Corollary continue_reuse : s_mode c8 = Reading /\ s_in c8 = [] /\ s_log c10 = s_log c8 ++ [Took q_n].
Proof. auto. Qed.

(** ** A final response on the header section alone, then the content *)
Definition f3 : sconn := mkSconn hd_e hd_e EOpen [] (Bodying q_e) false 0 [] [] ok3 WOpen [(ok3_r, ok3)].
Definition f4 : sconn := mkSconn hd_e hd_e EOpen [] (Bodying q_e) false 0 [] ok3 [] WOpen [(ok3_r, ok3)].
Definition f5 : sconn := mkSconn (hd_e ++ bd) (hd_e ++ bd) EOpen [] (Bodying q_e) false 0 [] ok3 [] WOpen [(ok3_r, ok3)].
Definition f6 : sconn := mkSconn (hd_e ++ bd) [] EOpen [Took q_e] Reading false 0 [] ok3 [] WOpen [(ok3_r, ok3)].
Definition f7 : sconn := mkSconn (hd_e ++ bd) [] EOpen [Took q_e] Reading false 1 [[ok3_r]] ok3 [] WOpen [].
Definition f8 : sconn := mkSconn ((hd_e ++ bd) ++ u_n) u_n EOpen [Took q_e] Reading false 1 [[ok3_r]] ok3 [] WOpen [].
Definition f9 : sconn := mkSconn ((hd_e ++ bd) ++ u_n) [] EOpen [Took q_e; Took q_n] Reading false 1 [[ok3_r]] ok3 [] WOpen [].
(** Stopping instead of reading the content. *)
Definition d5 : sconn := mkSconn hd_e hd_e EOpen [] Halted false 0 [] ok3 [] WOpen [(ok3_r, ok3)].

Lemma early_f3 : SStep oe e2 f3.
Proof.
  apply (W_early oe e2 q_e ok3_r ok3 CKeep false eq_refl eq_refl eq_refl eq_refl eq_refl u200 ltac:(discriminate)); [|intros E; discriminate E|intros E; discriminate E].
  intros E. discriminate E.
Qed.

Theorem early_final_read : EPath oe [f9; f8; f7; f6; f5; f4; f3; e2; e1; sfresh] /\
  s_said f9 = [[ok3_r]] /\ s_out f9 = ok3 /\ s_log f9 = [Took q_e; Took q_n] /\ vdone f4 = 1 /\ s_done f4 = 0.
Proof.
  assert (H4 : SStep oe f3 f4) by exact (W_write oe f3 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H5 : SStep oe f4 f5) by exact (W_arrive oe f4 bd eq_refl ltac:(discriminate)).
  assert (H6 : SStep oe f5 f6).
  { pose proof (req_e []) as R0. rewrite app_nil_r in R0.
    apply (W_take oe f5 (Took q_e) Reading [] false eq_refl (R1_rest _ _ _ q_e [] false Reading _ R0 (or_intror (conj eq_refl go_e)))).
    apply E_took; [intros N; destruct (N persists_e)|discriminate]. }
  assert (Wr : Replied (Took q_e) ([ok3_r] ++ []) (ok3 ++ []) CKeep).
  { exists false. rewrite app_nil_r. apply W_final; [exact u200|reflexivity|discriminate]. }
  assert (H7 : SStep oe f6 f7).
  { refine (W_answer oe f6 (Took q_e) [] [] CKeep false eq_refl eq_refl eq_refl Wr ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate) (fun _ => conj eq_refl eq_refl)).
    intros _ E. discriminate E. }
  assert (H8 : SStep oe f7 f8) by exact (W_arrive oe f7 u_n eq_refl ltac:(discriminate)).
  assert (H9 : SStep oe f8 f9).
  { pose proof (req_n []) as R0. rewrite app_nil_r in R0.
    apply (W_take oe f8 (Took q_n) Reading [] false eq_refl (R1_take _ _ _ q_n [] false Reading _ R0 (or_intror (conj eq_refl go_n)))).
    apply E_took; [intros N; destruct (N (proj2 go_n))|discriminate]. }
  split; [|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; reflexivity]]]].
  assert (Q : forall s0 r0 s', s_log s' = s_log s0 -> True -> ExpectStep oe (s0 :: r0) s').
  { intros s0 r0 s' L _. apply quiet_step. intros s r E. injection E as <- _. exact L. }
  apply EP_step; [|exact H9|apply not_bodying_step; intros q E; discriminate E].
  apply EP_step; [|exact H8|apply Q; [reflexivity|exact I]].
  apply EP_step; [|exact H7|apply not_bodying_step; intros q E; discriminate E].
  apply EP_step; [|exact H6|].
  2: { intros s rest q l1 s0 l2 E _ _ _ _ _ _ _ _. injection E as <- _. exists (ok3_r, ok3). split; [left; reflexivity|right; reflexivity]. }
  apply EP_step; [|exact H5|apply Q; [reflexivity|exact I]].
  apply EP_step; [|exact H4|apply Q; [reflexivity|exact I]].
  apply EP_step; [exact epath_e2|exact early_f3|apply Q; [reflexivity|exact I]].
Qed.

Corollary early_reuse : s_mode f7 = Reading /\ s_in f7 = [] /\ s_log f9 = s_log f7 ++ [Took q_n].
Proof. auto. Qed.

Theorem early_final_dropped : EPath oe [d5; f4; f3; e2; e1; sfresh] /\ s_log d5 = [] /\ vdone d5 = 1 /\ s_out d5 = ok3 /\
  forall s', SRun oe d5 s' -> s_log s' = [].
Proof.
  assert (H4 : SStep oe f3 f4) by exact (W_write oe f3 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H5 : SStep oe f4 d5) by exact (W_pass oe f4 Halted hd_e eq_refl (R1_drop _ _ _ q_e hd_e)).
  split.
  - assert (Q : forall s0 r0 s', s_log s' = s_log s0 -> True -> ExpectStep oe (s0 :: r0) s').
    { intros s0 r0 s' L _. apply quiet_step. intros s r E. injection E as <- _. exact L. }
    apply EP_step; [|exact H5|apply Q; [reflexivity|exact I]].
    apply EP_step; [|exact H4|apply Q; [reflexivity|exact I]].
    apply EP_step; [exact epath_e2|exact early_f3|apply Q; [reflexivity|exact I]].
  - split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
    intros s' R. exact (proj2 (halted_fixed _ _ _ R eq_refl)).
Qed.

(** ** A 417 that closes, on the header section alone *)
Definition x3 : sconn := mkSconn hd_e hd_e EOpen [] Halted false 0 [] [] t417 WLast [(r417, t417)].
Theorem early_close : EPath oe [x3; e2; e1; sfresh] /\ s_mode x3 = Halted /\ s_log x3 = [] /\ vdone x3 = 1 /\
  forall s', SRun oe x3 s' -> s_log s' = [].
Proof.
  assert (H3 : SStep oe e2 x3).
  { apply (W_early oe e2 q_e r417 t417 CClose true eq_refl eq_refl eq_refl eq_refl eq_refl u417 ltac:(discriminate)); [intros E; discriminate E|intros _; reflexivity|].
    intros _. split; [intros _ _; vm_compute; reflexivity|intros E; discriminate E]. }
  split; [apply EP_step; [exact epath_e2|exact H3|apply quiet_step; intros s r E; injection E as <- _; reflexivity]|].
  split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
  intros s' R. exact (proj2 (halted_fixed _ _ _ R eq_refl)).
Qed.

(** ** The server that waits *)
Definition w3 : sconn := mkSconn (hd_e ++ bd) (hd_e ++ bd) EOpen [] (Bodying q_e) false 0 [] [] [] WOpen [].
Definition w4 : sconn := mkSconn (hd_e ++ bd) [] EOpen [Took q_e] Halted true 0 [] [] [] WOpen [].
Lemma waiting_steps c : SStep c e2 w3 /\ SStep c w3 w4.
Proof.
  split; [exact (W_arrive c e2 bd eq_refl ltac:(discriminate))|].
  pose proof (req_e []) as R0. rewrite app_nil_r in R0.
  apply (W_take c w3 (Took q_e) Halted [] true eq_refl (R1_rest _ _ _ q_e [] false Halted _ R0 (or_introl eq_refl))).
  apply E_took; auto.
Qed.

Theorem waiting_breaks : SPath oe [w4; w3; e2; e1; sfresh] /\ ~ EPath oe [w4; w3; e2; e1; sfresh].
Proof.
  destruct (waiting_steps oe) as [H3 H4]. split; [exact (SP_step _ _ _ _ (SP_step _ _ _ _ (path_e2 _) H3) H4)|].
  intros P. inversion P as [|s ss s' _ _ X]; subst.
  destruct (X w3 [e2; e1; sfresh] q_e [w3] e2 [e1; sfresh] eq_refl eq_refl eq_refl owed_e eq_refl ltac:(repeat constructor) bare_e2 eq_refl) as (e & I & _).
  - vm_compute. lia.
  - destruct I.
Qed.

Theorem waiting_proxy : EPath px [w4; w3; e2; e1; sfresh].
Proof.
  destruct (waiting_steps px) as [H3 H4]. apply proxy_free; [reflexivity|]. exact (SP_step _ _ _ _ (SP_step _ _ _ _ (path_e2 _) H3) H4).
Qed.
