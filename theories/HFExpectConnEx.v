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
      ([HFSeq.R1_drop]), and closes: the request is answered and never
      recorded, no next request is read ([HFExpectConn.halted_fixed]),
      and the run ends settled only once closed ([ConnSettled], HF-F102);
    - [early_close]: a 417 that closes, on the header section alone:
      the connection halts, with no record ([early_close_halts]);
    - [waiting_breaks]: the server waits: it lets the content come and
      reads it with nothing decided.  Every step is a step of the
      connection ([SPath]); the run is compliant at no level; for a
      proxy it is ([waiting_proxy]), which §10.1.1 lets forward;
    - HF-F97: [next_not_answered]: two expecting POSTs; the first one's
      100 is written and its content read, its group not yet made; the
      second's header section comes alone and its content is read with
      only that 100 in [s_pre]: not compliant.  [two_expect]: the first
      group made, the second request gets its own 100: compliant at
      every level, with pipelining left as it is;
    - HF-F98: [late_continue]: the content came, then the 100 was
      decided, then the content read: [ByRead], not [ByArrival];
      [decided_not_written]: the 100 decided in time, still in [s_left]
      when the content is read: [ByArrival], not [BySent];
    - HF-F99: [direct_take_breaks]: the header section came alone, then
      the content, and the server read the whole request at once
      ([R1_take]): not compliant; [together_ok]: the same read when the
      content came with the header section: compliant;
    - HF-F100: [dec_e], an application's decision on the request head,
      kept by every early response above;
    - HF-F101: [joint_two_expect], [joint_early_reuse],
      [joint_early_dropped]: one run of the whole connection each, the
      client sending its requests without waiting for a 100 (§10.1.1
      "MAY proceed"), whose server steps are the compliant runs above;
      [joint_waiting_breaks]: no client makes the waiting server's run
      compliant.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole H1Ser RSer Server HFContext HFUri HFOctets
  HFServerRead HFClientRead HFDuplex HFDuplexEx HFGiven HFRequestFields HFProxy HFPersist HFClient HFExpect HFExpectEx HFSeq HFServerConn HFMulti HFClientConn HFConn HFMultiEx HFExpectConn.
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
(** An application that decides early on the header section alone
    (HF-F100): an external relation, as [HFExpect.x_by] is in HF-III-E. *)
Definition dec_e : dec_t := fun h r => fst (fst (fst h)) = B "POST" /\ (rsp_status r = 200 \/ rsp_status r = 417).

(** ** Tools for the runs below *)
Lemma not_alone_nil q s : HeadAlone q s -> s_in s = [] -> False.
Proof. intros H E. unfold HeadAlone in H. rewrite E in H. destruct (head_cut _ _ _ _ _ H) as (u & X & N & _). destruct u; [contradiction|discriminate X]. Qed.
Lemma not_alone_more q s y : HeadAlone q s -> s_in s = hd_e ++ y -> y <> [] -> False.
Proof. intros H E N. unfold HeadAlone in H. rewrite E in H. destruct (head_one _ _ _ _ _ _ _ _ (head_e y) H) as (_ & _ & X). contradiction. Qed.
Lemma alone_e s : s_in s = hd_e -> HeadAlone q_e s.
Proof. intros E. unfold HeadAlone. rewrite E. exact bare_e. Qed.
Lemma answered_100 l : Answered ((r100, t100) :: l).
Proof. exists (r100, t100). split; [left; reflexivity|left; reflexivity]. Qed.
Lemma answered_ok3 l : Answered ((ok3_r, ok3) :: l).
Proof. exists (ok3_r, ok3). split; [left; reflexivity|right; reflexivity]. Qed.
Lemma not_answered_nil : ~ Answered [].
Proof. intros (e & [] & _). Qed.
Lemma quiet c lv s0 r0 s' : s_log s' = s_log s0 -> ExpectStep c lv (s0 :: r0) s'.
Proof. intros L. apply quiet_step. intros s r E. injection E as <- _. exact L. Qed.
Lemma took_last s' s q : s_log s' = s_log s ++ [Took q] -> last (s_log s') (Took q) = Took q_e -> q = q_e.
Proof. intros E X. rewrite E, last_last in X. congruence. Qed.

(** What [Owes] gives, to refute it. *)
Lemma owes_read_now q ss s : Owes ByRead q ss s -> AnsweredNow s.
Proof. exact (fun H => H). Qed.
Lemma owes_arrival_some lv q ss s : Owes lv q ss s -> lv <> ByRead -> exists t, In t ss /\ s_log t = s_log s /\ HeadAlone q t /\ AnsweredNow t.
Proof.
  intros O N. assert (O' : Owes ByArrival q ss s) by (destruct lv; [contradiction|exact O|exact (owes_sent_arrival _ _ _ O)]).
  destruct O' as (l1 & t & l2 & E & F & H & A). exists t. split; [rewrite E; apply in_or_app; right; left; reflexivity|].
  split; [exact (proj1 (onreq_split _ _ _ _ F))|auto].
Qed.

Ltac onreq := repeat (apply Forall_cons; [split; [first [left; reflexivity|right; reflexivity]|reflexivity]|]); apply Forall_nil.

(** The states the runs share: the header section comes, and is read. *)
Lemma path_e2 c : SPath c [e2; e1; sfresh].
Proof.
  apply SP_step; [apply SP_step; [apply SP_one|exact (W_arrive c sfresh hd_e eq_refl ltac:(discriminate))]|].
  exact (W_pass c e1 (Bodying q_e) hd_e eq_refl (R1_head _ _ _ q_e hd_e ltac:(rewrite <- (app_nil_r hd_e); exact (head_of_e [])))).
Qed.
Lemma epath_e2 c dec lv : EPath c dec lv [e2; e1; sfresh].
Proof.
  apply EP_step; [apply EP_step; [apply EP_one|exact (W_arrive c sfresh hd_e eq_refl ltac:(discriminate))|apply quiet; reflexivity|apply dec_same; reflexivity]| | |].
  - exact (W_pass c e1 (Bodying q_e) hd_e eq_refl (R1_head _ _ _ q_e hd_e ltac:(rewrite <- (app_nil_r hd_e); exact (head_of_e [])))).
  - apply quiet. reflexivity.
  - apply dec_same. reflexivity.
Qed.

(** ** A 100, then the content, then the final response *)
Definition c3 : sconn := mkSconn hd_e hd_e EOpen [] (Bodying q_e) false 0 [] [] t100 WOpen [(r100, t100)].
Definition c4 : sconn := mkSconn hd_e hd_e EOpen [] (Bodying q_e) false 0 [] t100 [] WOpen [(r100, t100)].
Definition c5 : sconn := mkSconn (hd_e ++ bd) (hd_e ++ bd) EOpen [] (Bodying q_e) false 0 [] t100 [] WOpen [(r100, t100)].
Definition c6 : sconn := mkSconn (hd_e ++ bd) [] EOpen [Took q_e] Reading false 0 [] t100 [] WOpen [(r100, t100)].
Definition c7 : sconn := mkSconn (hd_e ++ bd) [] EOpen [Took q_e] Reading false 1 [[r100; ok3_r]] t100 ok3 WOpen [].
Definition c8 : sconn := mkSconn (hd_e ++ bd) [] EOpen [Took q_e] Reading false 1 [[r100; ok3_r]] (t100 ++ ok3) [] WOpen [].
Definition c9 : sconn := mkSconn ((hd_e ++ bd) ++ u_n) u_n EOpen [Took q_e] Reading false 1 [[r100; ok3_r]] (t100 ++ ok3) [] WOpen [].
Definition c10 : sconn := mkSconn ((hd_e ++ bd) ++ u_n) [] EOpen [Took q_e; Took q_n] Reading false 1 [[r100; ok3_r]] (t100 ++ ok3) [] WOpen [].

Lemma early_c3 c : SStep c e2 c3.
Proof.
  apply (W_early c e2 q_e r100 t100 CKeep false eq_refl eq_refl eq_refl eq_refl eq_refl u100 ltac:(discriminate)); [|intros E; discriminate E|intros E; discriminate E].
  intros _. split; [cbn; lia|split; reflexivity].
Qed.
Lemma rest_e c s0 : k_proxy c = false -> s_write s0 = WOpen -> s_mode s0 = Bodying q_e -> s_in s0 = hd_e ++ bd -> SStep c s0
  (mkSconn (s_all s0) [] (s_end s0) (s_log s0 ++ [Took q_e]) Reading false (s_done s0) (s_said s0) (s_out s0) (s_left s0) (s_write s0) (s_pre s0)).
Proof.
  intros Px W M I. pose proof (req_e []) as R0. rewrite app_nil_r, <- I in R0.
  apply (W_take c s0 (Took q_e) Reading [] false W); [rewrite M, Px; exact (R1_rest _ _ _ q_e [] false Reading _ R0 (or_intror (conj eq_refl go_e)))|].
  apply E_took; [rewrite Px; intros N; destruct (N persists_e)|discriminate].
Qed.
Lemma take_n c s0 : k_proxy c = false -> s_write s0 = WOpen -> s_mode s0 = Reading -> s_in s0 = u_n -> SStep c s0
  (mkSconn (s_all s0) [] (s_end s0) (s_log s0 ++ [Took q_n]) Reading false (s_done s0) (s_said s0) (s_out s0) (s_left s0) (s_write s0) (s_pre s0)).
Proof.
  intros Px W M I. pose proof (req_n []) as R0. rewrite app_nil_r, <- I in R0.
  apply (W_take c s0 (Took q_n) Reading [] false W); [rewrite M, Px; exact (R1_take _ _ _ q_n [] false Reading _ R0 (or_intror (conj eq_refl go_n)))|].
  apply E_took; [rewrite Px; intros N; destruct (N (proj2 go_n))|discriminate].
Qed.
Lemma replied_100 : Replied (Took q_e) ([r100] ++ [ok3_r]) (t100 ++ ok3) CKeep.
Proof. exists false. apply W_interim with (k0 := CKeep); [exact u100|reflexivity|reflexivity|]. apply W_final; [exact u200|reflexivity|discriminate]. Qed.

Theorem continue_then_body : EPath oe dec_e BySent [c10; c9; c8; c7; c6; c5; c4; c3; e2; e1; sfresh] /\
  s_said c10 = [[r100; ok3_r]] /\ s_out c10 = t100 ++ ok3 /\ s_log c10 = [Took q_e; Took q_n] /\ ConnSettled c8.
Proof.
  assert (H4 : SStep oe c3 c4) by exact (W_write oe c3 t100 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H5 : SStep oe c4 c5) by exact (W_arrive oe c4 bd eq_refl ltac:(discriminate)).
  assert (H6 : SStep oe c5 c6) by exact (rest_e oe c5 eq_refl eq_refl eq_refl eq_refl).
  assert (H7 : SStep oe c6 c7).
  { refine (W_answer oe c6 (Took q_e) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl replied_100 ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate) (fun X => ltac:(discriminate X))).
    intros _ E. discriminate E. }
  assert (H8 : SStep oe c7 c8) by exact (W_write oe c7 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H9 : SStep oe c8 c9) by exact (W_arrive oe c8 u_n eq_refl ltac:(discriminate)).
  assert (H10 : SStep oe c9 c10) by exact (take_n oe c9 eq_refl eq_refl eq_refl eq_refl).
  split; [|split; [reflexivity|split; [reflexivity|split; [reflexivity|right; repeat split]]]].
  apply EP_step; [|exact H10|apply unowed_step; intros s r q E L; injection E as <- _; injection L as <-; intros [X _]; discriminate X|apply dec_same; reflexivity].
  apply EP_step; [|exact H9|apply quiet; reflexivity|apply dec_same; reflexivity].
  apply EP_step; [|exact H8|apply quiet; reflexivity|apply dec_same; reflexivity].
  apply EP_step; [|exact H7|apply quiet; reflexivity|apply dec_nil; reflexivity].
  apply EP_step; [|exact H6| |apply dec_same; reflexivity].
  2: { apply owes_step. intros s r q E L. injection E as <- _. pose proof (took_last _ _ _ L eq_refl) as Q. subst q.
       exists [c5], c4, [c3; e2; e1; sfresh]. split; [reflexivity|]. split; [onreq|]. split; [apply alone_e; reflexivity|]. split; [|reflexivity].
       split; [reflexivity|apply answered_100]. }
  apply EP_step; [|exact H5|apply quiet; reflexivity|apply dec_same; reflexivity].
  apply EP_step; [|exact H4|apply quiet; reflexivity|apply dec_same; reflexivity].
  apply EP_step; [exact (epath_e2 _ _ _)|exact (early_c3 oe)|apply quiet; reflexivity|apply (dec_interim _ _ _ r100 t100); reflexivity].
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
(** Stopping instead of reading the content, then closing. *)
Definition d5 : sconn := mkSconn hd_e hd_e EOpen [] Halted false 0 [] ok3 [] WOpen [(ok3_r, ok3)].
Definition d6 : sconn := mkSconn hd_e hd_e EOpen [] Halted false 0 [] ok3 [] WShut [(ok3_r, ok3)].
Definition d7 : sconn := mkSconn hd_e hd_e EOpen [] Halted false 0 [] ok3 [] WGone [(ok3_r, ok3)].

Lemma early_f3 c : SStep c e2 f3.
Proof.
  apply (W_early c e2 q_e ok3_r ok3 CKeep false eq_refl eq_refl eq_refl eq_refl eq_refl u200 ltac:(discriminate)); [|intros E; discriminate E|intros E; discriminate E].
  intros E. discriminate E.
Qed.
Lemma dec_f3 : EarlyDec dec_e e2 f3.
Proof. intros q r t M E _. injection M as <-. cbn in E. injection E as <- _. split; [reflexivity|left; reflexivity]. Qed.

Theorem early_final_read : EPath oe dec_e BySent [f9; f8; f7; f6; f5; f4; f3; e2; e1; sfresh] /\
  s_said f9 = [[ok3_r]] /\ s_out f9 = ok3 /\ s_log f9 = [Took q_e; Took q_n] /\ vdone f4 = 1 /\ s_done f4 = 0 /\ ConnSettled f7.
Proof.
  assert (H4 : SStep oe f3 f4) by exact (W_write oe f3 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H5 : SStep oe f4 f5) by exact (W_arrive oe f4 bd eq_refl ltac:(discriminate)).
  assert (H6 : SStep oe f5 f6) by exact (rest_e oe f5 eq_refl eq_refl eq_refl eq_refl).
  assert (Wr : Replied (Took q_e) ([ok3_r] ++ []) (ok3 ++ []) CKeep).
  { exists false. rewrite app_nil_r. apply W_final; [exact u200|reflexivity|discriminate]. }
  assert (H7 : SStep oe f6 f7).
  { refine (W_answer oe f6 (Took q_e) [] [] CKeep false eq_refl eq_refl eq_refl Wr ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate) (fun _ => conj eq_refl eq_refl)).
    intros _ E. discriminate E. }
  assert (H8 : SStep oe f7 f8) by exact (W_arrive oe f7 u_n eq_refl ltac:(discriminate)).
  assert (H9 : SStep oe f8 f9) by exact (take_n oe f8 eq_refl eq_refl eq_refl eq_refl).
  split; [|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|right; repeat split]]]]]].
  apply EP_step; [|exact H9|apply unowed_step; intros s r q E L; injection E as <- _; injection L as <-; intros [X _]; discriminate X|apply dec_same; reflexivity].
  apply EP_step; [|exact H8|apply quiet; reflexivity|apply dec_same; reflexivity].
  apply EP_step; [|exact H7|apply quiet; reflexivity|apply dec_nil; reflexivity].
  apply EP_step; [|exact H6| |apply dec_same; reflexivity].
  2: { apply owes_step. intros s r q E L. injection E as <- _. pose proof (took_last _ _ _ L eq_refl) as Q. subst q.
       exists [f5], f4, [f3; e2; e1; sfresh]. split; [reflexivity|]. split; [onreq|]. split; [apply alone_e; reflexivity|]. split; [|reflexivity].
       split; [reflexivity|apply answered_ok3]. }
  apply EP_step; [|exact H5|apply quiet; reflexivity|apply dec_same; reflexivity].
  apply EP_step; [|exact H4|apply quiet; reflexivity|apply dec_same; reflexivity].
  apply EP_step; [exact (epath_e2 _ _ _)|exact (early_f3 oe)|apply quiet; reflexivity|exact dec_f3].
Qed.

Corollary early_reuse : s_mode f7 = Reading /\ s_in f7 = [] /\ s_log f9 = s_log f7 ++ [Took q_n].
Proof. auto. Qed.

(** HF-F102: abandoned, and the connection closed: the run is settled. *)
Theorem early_final_dropped : EPath oe dec_e BySent [d7; d6; d5; f4; f3; e2; e1; sfresh] /\ s_log d5 = [] /\ vdone d5 = 1 /\ s_out d5 = ok3 /\
  (forall s', SRun oe d5 s' -> s_log s' = []) /\ ~ ConnSettled d5 /\ ConnSettled d7.
Proof.
  assert (H4 : SStep oe f3 f4) by exact (W_write oe f3 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H5 : SStep oe f4 d5) by exact (W_pass oe f4 Halted hd_e eq_refl (R1_drop _ _ _ q_e hd_e)).
  assert (H6 : SStep oe d5 d6) by exact (W_shut oe d5 ltac:(discriminate)).
  assert (H7 : SStep oe d6 d7) by exact (W_gone oe d6 eq_refl).
  split.
  - apply EP_step; [|exact H7|apply quiet; reflexivity|apply dec_same; reflexivity].
    apply EP_step; [|exact H6|apply quiet; reflexivity|apply dec_same; reflexivity].
    apply EP_step; [|exact H5|apply quiet; reflexivity|apply dec_same; reflexivity].
    apply EP_step; [|exact H4|apply quiet; reflexivity|apply dec_same; reflexivity].
    apply EP_step; [exact (epath_e2 _ _ _)|exact (early_f3 oe)|apply quiet; reflexivity|exact dec_f3].
  - split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
    split; [intros s' R; exact (proj2 (halted_fixed _ _ _ R eq_refl))|].
    split; [intros [[X|X]|(X & _)]; discriminate X|left; right; reflexivity].
Qed.

(** ** A 417 that closes, on the header section alone *)
Definition x3 : sconn := mkSconn hd_e hd_e EOpen [] Halted false 0 [] [] t417 WLast [(r417, t417)].
Theorem early_close : EPath oe dec_e BySent [x3; e2; e1; sfresh] /\ s_mode x3 = Halted /\ s_log x3 = [] /\ vdone x3 = 1 /\
  forall s', SRun oe x3 s' -> s_log s' = [].
Proof.
  assert (H3 : SStep oe e2 x3).
  { apply (W_early oe e2 q_e r417 t417 CClose true eq_refl eq_refl eq_refl eq_refl eq_refl u417 ltac:(discriminate)); [intros E; discriminate E|intros _; reflexivity|].
    intros _. split; [intros _ _; vm_compute; reflexivity|intros E; discriminate E]. }
  split.
  { apply EP_step; [exact (epath_e2 _ _ _)|exact H3|apply quiet; reflexivity|].
    intros q r t M E _. injection M as <-. cbn in E. injection E as <- _. split; [reflexivity|right; reflexivity]. }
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

Theorem waiting_breaks lv : SPath oe [w4; w3; e2; e1; sfresh] /\ ~ EPath oe dec_e lv [w4; w3; e2; e1; sfresh].
Proof.
  destruct (waiting_steps oe) as [H3 H4]. split; [exact (SP_step _ _ _ _ (SP_step _ _ _ _ (path_e2 _) H3) H4)|].
  intros P. inversion P as [|s ss s' _ _ X _]; subst.
  pose proof (X w3 [e2; e1; sfresh] q_e [w3] e2 [e1; sfresh] eq_refl eq_refl eq_refl owed_e ltac:(onreq) ltac:(apply alone_e; reflexivity) eq_refl ltac:(vm_compute; lia)) as O.
  destruct lv.
  - destruct O as [_ A]. exact (not_answered_nil A).
  - destruct (owes_arrival_some _ _ _ _ O ltac:(discriminate)) as (t & I & _ & _ & _ & A). cbn in I. intuition subst; exact (not_answered_nil A).
  - destruct (owes_arrival_some _ _ _ _ O ltac:(discriminate)) as (t & I & _ & _ & _ & A). cbn in I. intuition subst; exact (not_answered_nil A).
Qed.

Theorem waiting_proxy lv : EPath px dec_e lv [w4; w3; e2; e1; sfresh].
Proof.
  destruct (waiting_steps px) as [H3 H4].
  apply EP_step; [|exact H4|exact (proxy_free px _ _ _ eq_refl)|apply dec_same; reflexivity].
  apply EP_step; [exact (epath_e2 _ _ _)|exact H3|exact (proxy_free px _ _ _ eq_refl)|apply dec_same; reflexivity].
Qed.

(** ** HF-F97: the 100 of one request does not answer the next

    The first request has its 100, decided and written, and its content
    read; its group is not made yet, so the 100 is still in [s_pre].
    The second request's header section comes alone; the server reads
    its content with nothing decided for it.  Every step is a step of
    the connection; the run is compliant at no level, because the 100
    is the first request's ([s_done] is behind the log). *)
Definition g7 : sconn := mkSconn ((hd_e ++ bd) ++ hd_e) hd_e EOpen [Took q_e] Reading false 0 [] t100 [] WOpen [(r100, t100)].
Definition g8 : sconn := mkSconn ((hd_e ++ bd) ++ hd_e) hd_e EOpen [Took q_e] (Bodying q_e) false 0 [] t100 [] WOpen [(r100, t100)].
Definition g9 : sconn := mkSconn (((hd_e ++ bd) ++ hd_e) ++ bd) (hd_e ++ bd) EOpen [Took q_e] (Bodying q_e) false 0 [] t100 [] WOpen [(r100, t100)].
Definition g10 : sconn := mkSconn (((hd_e ++ bd) ++ hd_e) ++ bd) [] EOpen [Took q_e; Took q_e] Reading false 0 [] t100 [] WOpen [(r100, t100)].

Lemma path_c6 c : k_proxy c = false -> SPath c [c6; c5; c4; c3; e2; e1; sfresh].
Proof.
  intros Px. apply SP_step; [|exact (rest_e c c5 Px eq_refl eq_refl eq_refl)].
  apply SP_step; [|exact (W_arrive c c4 bd eq_refl ltac:(discriminate))].
  apply SP_step; [|exact (W_write c c3 t100 [] (eq_sym (app_nil_r _)) (or_introl eq_refl))].
  apply SP_step; [exact (path_e2 c)|exact (early_c3 c)].
Qed.

Theorem next_not_answered lv : SPath oe [g10; g9; g8; g7; c6; c5; c4; c3; e2; e1; sfresh] /\ ~ EPath oe dec_e lv [g10; g9; g8; g7; c6; c5; c4; c3; e2; e1; sfresh].
Proof.
  assert (P : SPath oe [g10; g9; g8; g7; c6; c5; c4; c3; e2; e1; sfresh]).
  { apply SP_step; [|exact (rest_e oe g9 eq_refl eq_refl eq_refl eq_refl)].
    apply SP_step; [|exact (W_arrive oe g8 bd eq_refl ltac:(discriminate))].
    apply SP_step; [|exact (W_pass oe g7 (Bodying q_e) hd_e eq_refl (R1_head _ _ _ q_e hd_e ltac:(rewrite <- (app_nil_r hd_e); exact (head_of_e []))))].
    apply SP_step; [exact (path_c6 oe eq_refl)|exact (W_arrive oe c6 hd_e eq_refl ltac:(discriminate))]. }
  split; [exact P|]. intros E. inversion E as [|s ss s' _ _ X _]; subst.
  pose proof (X g9 _ q_e [g9; g8] g7 _ eq_refl eq_refl eq_refl owed_e ltac:(onreq) ltac:(apply alone_e; reflexivity) eq_refl ltac:(vm_compute; lia)) as O.
  destruct lv.
  - destruct O as [D _]. discriminate D.
  - destruct (owes_arrival_some _ _ _ _ O ltac:(discriminate)) as (t & I & L & _ & D & _). cbn in I. intuition subst; discriminate.
  - destruct (owes_arrival_some _ _ _ _ O ltac:(discriminate)) as (t & I & L & _ & D & _). cbn in I. intuition subst; discriminate.
Qed.

(** Once the first group is made, the second request gets its own 100,
    and the run is compliant at every level. *)
Definition h9 : sconn := mkSconn ((hd_e ++ bd) ++ hd_e) hd_e EOpen [Took q_e] Reading false 1 [[r100; ok3_r]] (t100 ++ ok3) [] WOpen [].
Definition h10 : sconn := mkSconn ((hd_e ++ bd) ++ hd_e) hd_e EOpen [Took q_e] (Bodying q_e) false 1 [[r100; ok3_r]] (t100 ++ ok3) [] WOpen [].
Definition h11 : sconn := mkSconn ((hd_e ++ bd) ++ hd_e) hd_e EOpen [Took q_e] (Bodying q_e) false 1 [[r100; ok3_r]] (t100 ++ ok3) t100 WOpen [(r100, t100)].
Definition h12 : sconn := mkSconn ((hd_e ++ bd) ++ hd_e) hd_e EOpen [Took q_e] (Bodying q_e) false 1 [[r100; ok3_r]] ((t100 ++ ok3) ++ t100) [] WOpen [(r100, t100)].
Definition h13 : sconn := mkSconn (((hd_e ++ bd) ++ hd_e) ++ bd) (hd_e ++ bd) EOpen [Took q_e] (Bodying q_e) false 1 [[r100; ok3_r]] ((t100 ++ ok3) ++ t100) [] WOpen [(r100, t100)].
Definition h14 : sconn := mkSconn (((hd_e ++ bd) ++ hd_e) ++ bd) [] EOpen [Took q_e; Took q_e] Reading false 1 [[r100; ok3_r]] ((t100 ++ ok3) ++ t100) [] WOpen [(r100, t100)].
Definition h15 : sconn := mkSconn (((hd_e ++ bd) ++ hd_e) ++ bd) [] EOpen [Took q_e; Took q_e] Reading false 2 [[r100; ok3_r]; [r100; ok3_r]] ((t100 ++ ok3) ++ t100) ok3 WOpen [].
Definition h16 : sconn := mkSconn (((hd_e ++ bd) ++ hd_e) ++ bd) [] EOpen [Took q_e; Took q_e] Reading false 2 [[r100; ok3_r]; [r100; ok3_r]] (((t100 ++ ok3) ++ t100) ++ ok3) [] WOpen [].
Definition two_path : list sconn := [h16; h15; h14; h13; h12; h11; h10; h9; c8; c7; c6; c5; c4; c3; e2; e1; sfresh].

Theorem two_expect lv : EPath oe dec_e lv two_path /\ s_said h16 = [[r100; ok3_r]; [r100; ok3_r]] /\ ConnSettled h16.
Proof.
  assert (H10 : SStep oe h9 h10) by exact (W_pass oe h9 (Bodying q_e) hd_e eq_refl (R1_head _ _ _ q_e hd_e ltac:(rewrite <- (app_nil_r hd_e); exact (head_of_e [])))).
  assert (H11 : SStep oe h10 h11).
  { apply (W_early oe h10 q_e r100 t100 CKeep false eq_refl eq_refl eq_refl eq_refl eq_refl u100 ltac:(discriminate)); [|intros E; discriminate E|intros E; discriminate E].
    intros _. split; [cbn; lia|split; reflexivity]. }
  assert (H12 : SStep oe h11 h12) by exact (W_write oe h11 t100 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H13 : SStep oe h12 h13) by exact (W_arrive oe h12 bd eq_refl ltac:(discriminate)).
  assert (H14 : SStep oe h13 h14) by exact (rest_e oe h13 eq_refl eq_refl eq_refl eq_refl).
  assert (H15 : SStep oe h14 h15).
  { refine (W_answer oe h14 (Took q_e) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl replied_100 ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate) (fun X => ltac:(discriminate X))).
    intros _ E. discriminate E. }
  assert (H16 : SStep oe h15 h16) by exact (W_write oe h15 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H9 : SStep oe c8 h9) by exact (W_arrive oe c8 hd_e eq_refl ltac:(discriminate)).
  (* the first request, at any level *)
  assert (B' : EPath oe dec_e lv [c8; c7; c6; c5; c4; c3; e2; e1; sfresh]).
  { apply EP_step; [|exact (W_write oe c7 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl))|apply quiet; reflexivity|apply dec_same; reflexivity].
    apply EP_step; [|refine (W_answer oe c6 (Took q_e) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl replied_100 ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate) (fun X => ltac:(discriminate X))); intros _ E; discriminate E|apply quiet; reflexivity|apply dec_nil; reflexivity].
    apply EP_step; [|exact (rest_e oe c5 eq_refl eq_refl eq_refl eq_refl)| |apply dec_same; reflexivity].
    2: { apply owes_step. intros s r q E L. injection E as <- _. pose proof (took_last _ _ _ L eq_refl) as Q. subst q.
         assert (O : Owes BySent q_e [c5; c4; c3; e2; e1; sfresh] c5).
         { exists [c5], c4, [c3; e2; e1; sfresh]. split; [reflexivity|]. split; [onreq|]. split; [apply alone_e; reflexivity|]. split; [|reflexivity]. split; [reflexivity|apply answered_100]. }
         destruct lv; [|exact (owes_sent_arrival _ _ _ O)|exact O].
         split; [reflexivity|apply answered_100]. }
    apply EP_step; [|exact (W_arrive oe c4 bd eq_refl ltac:(discriminate))|apply quiet; reflexivity|apply dec_same; reflexivity].
    apply EP_step; [|exact (W_write oe c3 t100 [] (eq_sym (app_nil_r _)) (or_introl eq_refl))|apply quiet; reflexivity|apply dec_same; reflexivity].
    apply EP_step; [exact (epath_e2 _ _ _)|exact (early_c3 oe)|apply quiet; reflexivity|apply (dec_interim _ _ _ r100 t100); reflexivity]. }
  split; [|split; [reflexivity|right; repeat split]]. unfold two_path.
  apply EP_step; [|exact H16|apply quiet; reflexivity|apply dec_same; reflexivity].
  apply EP_step; [|exact H15|apply quiet; reflexivity|apply dec_nil; reflexivity].
  apply EP_step; [|exact H14| |apply dec_same; reflexivity].
  2: { apply owes_step. intros s r q E L. injection E as <- _. pose proof (took_last _ _ _ L eq_refl) as Q. subst q.
       assert (O : Owes BySent q_e [h13; h12; h11; h10; h9; c8; c7; c6; c5; c4; c3; e2; e1; sfresh] h13).
       { exists [h13], h12, [h11; h10; h9; c8; c7; c6; c5; c4; c3; e2; e1; sfresh]. split; [reflexivity|]. split; [onreq|].
         split; [apply alone_e; reflexivity|]. split; [|reflexivity]. split; [reflexivity|apply answered_100]. }
       destruct lv; [|exact (owes_sent_arrival _ _ _ O)|exact O].
       split; [reflexivity|apply answered_100]. }
  apply EP_step; [|exact H13|apply quiet; reflexivity|apply dec_same; reflexivity].
  apply EP_step; [|exact H12|apply quiet; reflexivity|apply dec_same; reflexivity].
  apply EP_step; [|exact H11|apply quiet; reflexivity|apply (dec_interim _ _ _ r100 t100); reflexivity].
  apply EP_step; [|exact H10|apply quiet; reflexivity|apply dec_same; reflexivity].
  apply EP_step; [exact B'|exact H9|apply quiet; reflexivity|apply dec_same; reflexivity].
Qed.

(** ** HF-F98: the content came first, then the 100

    The header section comes alone and is taken; the content comes; only
    then does the server decide a 100, and it reads the content.  The
    answer is decided before the content is consumed ([ByRead]), not
    before it came ([ByArrival]). *)
Definition l3 : sconn := mkSconn (hd_e ++ bd) (hd_e ++ bd) EOpen [] (Bodying q_e) false 0 [] [] t100 WOpen [(r100, t100)].
Definition l4 : sconn := mkSconn (hd_e ++ bd) (hd_e ++ bd) EOpen [] (Bodying q_e) false 0 [] t100 [] WOpen [(r100, t100)].
Definition l5 : sconn := mkSconn (hd_e ++ bd) [] EOpen [Took q_e] Reading false 0 [] t100 [] WOpen [(r100, t100)].

Theorem late_continue : EPath oe dec_e ByRead [l5; l4; l3; w3; e2; e1; sfresh] /\ ~ EPath oe dec_e ByArrival [l5; l4; l3; w3; e2; e1; sfresh].
Proof.
  assert (H3 : SStep oe e2 w3) by exact (W_arrive oe e2 bd eq_refl ltac:(discriminate)).
  assert (H4 : SStep oe w3 l3).
  { apply (W_early oe w3 q_e r100 t100 CKeep false eq_refl eq_refl eq_refl eq_refl eq_refl u100 ltac:(discriminate)); [|intros E; discriminate E|intros E; discriminate E].
    intros _. split; [cbn; lia|split; reflexivity]. }
  assert (H5 : SStep oe l3 l4) by exact (W_write oe l3 t100 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H6 : SStep oe l4 l5) by exact (rest_e oe l4 eq_refl eq_refl eq_refl eq_refl).
  split.
  - apply EP_step; [|exact H6|apply owes_step; intros s r q E L; injection E as <- _; split; [reflexivity|apply answered_100]|apply dec_same; reflexivity].
    apply EP_step; [|exact H5|apply quiet; reflexivity|apply dec_same; reflexivity].
    apply EP_step; [|exact H4|apply quiet; reflexivity|apply (dec_interim _ _ _ r100 t100); reflexivity].
    apply EP_step; [exact (epath_e2 _ _ _)|exact H3|apply quiet; reflexivity|apply dec_same; reflexivity].
  - intros P. inversion P as [|s ss s' _ _ X _]; subst.
    pose proof (X l4 _ q_e [l4; l3; w3] e2 _ eq_refl eq_refl eq_refl owed_e ltac:(onreq) ltac:(apply alone_e; reflexivity) eq_refl ltac:(vm_compute; lia)) as O.
    destruct (owes_arrival_some _ _ _ _ O ltac:(discriminate)) as (t & I & _ & Al & [_ A]). cbn in I.
    intuition subst; first [exact (not_answered_nil A)|exact (not_alone_more _ _ bd Al eq_refl ltac:(discriminate))].
Qed.

(** ** The 100 decided, not yet written, when the content comes

    A 100 decided on the header section alone is still in [s_left] when
    the content comes, and the server reads the content before writing
    it.  Decided in time ([ByArrival]), not written in time ([BySent]):
    HF's [W_early] is the decision (RFC 9110's "send" as the server's
    act), [W_write] the octets going out (as HS-F121 keeps them apart). *)
Definition n4 : sconn := mkSconn (hd_e ++ bd) (hd_e ++ bd) EOpen [] (Bodying q_e) false 0 [] [] t100 WOpen [(r100, t100)].
Definition n5 : sconn := mkSconn (hd_e ++ bd) [] EOpen [Took q_e] Reading false 0 [] [] t100 WOpen [(r100, t100)].

Theorem decided_not_written : EPath oe dec_e ByArrival [n5; n4; c3; e2; e1; sfresh] /\ ~ EPath oe dec_e BySent [n5; n4; c3; e2; e1; sfresh] /\
  s_out n5 = [] /\ s_left n5 = t100.
Proof.
  assert (H4 : SStep oe c3 n4) by exact (W_arrive oe c3 bd eq_refl ltac:(discriminate)).
  assert (H5 : SStep oe n4 n5) by exact (rest_e oe n4 eq_refl eq_refl eq_refl eq_refl).
  split; [|split; [|split; reflexivity]].
  - apply EP_step; [|exact H5| |apply dec_same; reflexivity].
    2: { apply owes_step. intros s r q E L. injection E as <- _. pose proof (took_last _ _ _ L eq_refl) as Q. subst q.
         exists [n4], c3, [e2; e1; sfresh]. split; [reflexivity|]. split; [onreq|]. split; [apply alone_e; reflexivity|]. split; [reflexivity|apply answered_100]. }
    apply EP_step; [|exact H4|apply quiet; reflexivity|apply dec_same; reflexivity].
    apply EP_step; [exact (epath_e2 _ _ _)|exact (early_c3 oe)|apply quiet; reflexivity|apply (dec_interim _ _ _ r100 t100); reflexivity].
  - intros P. inversion P as [|s ss s' _ _ X _]; subst.
    pose proof (X n4 _ q_e [n4; c3] e2 _ eq_refl eq_refl eq_refl owed_e ltac:(onreq) ltac:(apply alone_e; reflexivity) eq_refl ltac:(vm_compute; lia)) as O.
    destruct O as (l1 & t & l2 & E & _ & Al & [_ A] & Lf). assert (I : In t [n4; c3; e2; e1; sfresh]) by (rewrite E; apply in_or_app; right; left; reflexivity).
    cbn in I. intuition subst; first [discriminate Lf|exact (not_alone_more _ _ bd Al eq_refl ltac:(discriminate))|exact (not_alone_nil _ _ Al eq_refl)|exact (not_answered_nil A)].
Qed.

(** ** HF-F99: the duty is set off by the octets, whichever way they are read

    The header section comes alone; the server does not take it apart
    from the content: it waits, the content comes, and it reads the
    whole request at once ([R1_take]).  Not compliant at any level.
    The same atomic read is compliant when the content came with the
    header section ([together_ok]): the server never had the header
    section alone. *)
Definition r2 : sconn := mkSconn (hd_e ++ bd) (hd_e ++ bd) EOpen [] Reading false 0 [] [] [] WOpen [].
Definition r3 : sconn := mkSconn (hd_e ++ bd) [] EOpen [Took q_e] Reading false 0 [] [] [] WOpen [].
Definition a1 : sconn := mkSconn (hd_e ++ bd) (hd_e ++ bd) EOpen [] Reading false 0 [] [] [] WOpen [].
Lemma take_e c s0 : k_proxy c = false -> s_write s0 = WOpen -> s_mode s0 = Reading -> s_in s0 = hd_e ++ bd -> SStep c s0
  (mkSconn (s_all s0) [] (s_end s0) (s_log s0 ++ [Took q_e]) Reading false (s_done s0) (s_said s0) (s_out s0) (s_left s0) (s_write s0) (s_pre s0)).
Proof.
  intros Px W M I. pose proof (req_e []) as R0. rewrite app_nil_r, <- I in R0.
  apply (W_take c s0 (Took q_e) Reading [] false W); [rewrite M, Px; exact (R1_take _ _ _ q_e [] false Reading _ R0 (or_intror (conj eq_refl go_e)))|].
  apply E_took; [rewrite Px; intros N; destruct (N persists_e)|discriminate].
Qed.

Theorem direct_take_breaks lv : SPath oe [r3; r2; e1; sfresh] /\ ~ EPath oe dec_e lv [r3; r2; e1; sfresh].
Proof.
  assert (H2 : SStep oe e1 r2) by exact (W_arrive oe e1 bd eq_refl ltac:(discriminate)).
  assert (H3 : SStep oe r2 r3) by exact (take_e oe r2 eq_refl eq_refl eq_refl eq_refl).
  assert (P1 : SPath oe [e1; sfresh]) by exact (SP_step _ _ _ _ (SP_one _) (W_arrive oe sfresh hd_e eq_refl ltac:(discriminate))).
  split; [exact (SP_step _ _ _ _ (SP_step _ _ _ _ P1 H2) H3)|].
  intros P. inversion P as [|s ss s' _ _ X _]; subst.
  pose proof (X r2 _ q_e [r2] e1 _ eq_refl eq_refl eq_refl owed_e ltac:(onreq) ltac:(apply alone_e; reflexivity) eq_refl ltac:(vm_compute; lia)) as O.
  destruct lv.
  - destruct O as [_ A]. exact (not_answered_nil A).
  - destruct (owes_arrival_some _ _ _ _ O ltac:(discriminate)) as (t & I & _ & _ & _ & A). cbn in I. intuition subst; exact (not_answered_nil A).
  - destruct (owes_arrival_some _ _ _ _ O ltac:(discriminate)) as (t & I & _ & _ & _ & A). cbn in I. intuition subst; exact (not_answered_nil A).
Qed.

Theorem together_ok lv : EPath oe dec_e lv [r3; a1; sfresh].
Proof.
  apply EP_step; [|exact (take_e oe a1 eq_refl eq_refl eq_refl eq_refl)| |apply dec_same; reflexivity].
  2: { apply alone_none_step. intros q t I Al. cbn in I. intuition subst; first [exact (not_alone_more _ _ bd Al eq_refl ltac:(discriminate))|exact (not_alone_nil _ _ Al eq_refl)]. }
  apply EP_step; [apply EP_one|exact (W_arrive oe sfresh (hd_e ++ bd) eq_refl ltac:(discriminate))|apply quiet; reflexivity|apply dec_same; reflexivity].
Qed.

(** ** HF-F101: on the whole connection

    A client that sends two expecting POSTs at once (it does not wait,
    as §10.1.1 lets it), and the server of [two_expect]; and a client
    that sends a POST and a GET, with the server of [early_final_read]
    and of [early_final_dropped].  Each is one run of [JStep] whose
    server steps are the compliant ones. *)
(** ** HF-F101: on the whole connection

    The client sends its requests at once, before any response: it does
    not wait for a 100, as RFC 9110 §10.1.1 lets it.  The server then
    runs [two_expect], [early_final_read] or [early_final_dropped].  Each
    is one run of [JStep]; its server steps are those compliant runs, the
    same steps. *)
Lemma begins_firstn x y : firstn (length x) y = x -> Begins x y.
Proof. intros E. exists (skipn (length x) y). rewrite <- (firstn_skipn (length x) y) at 1. rewrite E. reflexivity. Qed.
Lemma v_e : ReqOctets strict (hd_e ++ bd) q_e false.
Proof. replace (hd_e ++ bd) with (ser q_e) by exact ser_e. split; [vm_compute; discriminate|]. intros y. exact (ser_roundtrip q_e y ltac:(vm_compute; reflexivity)). Qed.
Lemma v_n : ReqOctets strict u_n q_n false.
Proof. split; [vm_compute; discriminate|]. intros y. exact (ser_roundtrip q_n y ltac:(vm_compute; reflexivity)). Qed.

Definition ke1 : cconn := mkCconn [] [] EOpen [q_e] [q_e] [] [] (hd_e ++ bd) MSend.
Definition ke2 : cconn := mkCconn [] [] EOpen [q_e] [q_e] [] (hd_e ++ bd) [] MSend.
Definition kee3 : cconn := mkCconn [] [] EOpen [q_e; q_e] [q_e; q_e] [] (hd_e ++ bd) (hd_e ++ bd) MSend.
Definition kee4 : cconn := mkCconn [] [] EOpen [q_e; q_e] [q_e; q_e] [] ((hd_e ++ bd) ++ (hd_e ++ bd)) [] MSend.
Definition ken3 : cconn := mkCconn [] [] EOpen [q_e; q_n] [q_e; q_n] [] (hd_e ++ bd) u_n MSend.
Definition ken4 : cconn := mkCconn [] [] EOpen [q_e; q_n] [q_e; q_n] [] ((hd_e ++ bd) ++ u_n) [] MSend.

Lemma client_e dec lv : EJPath cl2 oe dec lv (ke2, sfresh) [sfresh].
Proof.
  assert (C0 : forall a, Begins [] a) by (intros a; exists a; reflexivity).
  apply (EJ_client _ _ _ _ ke1); [apply (EJ_client _ _ _ _ cfresh); [exact (EJ_one _ _ _ _)|]|].
  - exact (J_client cl2 oe cfresh ke1 sfresh (K_start cl2 cfresh q_e (hd_e ++ bd) false eq_refl eq_refl eq_refl v_e ltac:(discriminate) ltac:(reflexivity)) (C0 _) (fin_same _ _ _ _)).
  - exact (J_client cl2 oe ke1 ke2 sfresh (K_write cl2 ke1 (hd_e ++ bd) [] (or_introl eq_refl) (eq_sym (app_nil_r _))) (C0 _) (fin_same _ _ _ _)).
Qed.
Lemma client_ee dec lv : EJPath cl2 oe dec lv (kee4, sfresh) [sfresh].
Proof.
  assert (C0 : forall a, Begins [] a) by (intros a; exists a; reflexivity).
  apply (EJ_client _ _ _ _ kee3); [apply (EJ_client _ _ _ _ ke2); [exact (client_e _ _)|]|].
  - exact (J_client cl2 oe ke2 kee3 sfresh (K_start cl2 ke2 q_e (hd_e ++ bd) false eq_refl eq_refl eq_refl v_e ltac:(discriminate) ltac:(discriminate)) (C0 _) (fin_same _ _ _ _)).
  - exact (J_client cl2 oe kee3 kee4 sfresh (K_write cl2 kee3 (hd_e ++ bd) [] (or_introl eq_refl) (eq_sym (app_nil_r _))) (C0 _) (fin_same _ _ _ _)).
Qed.
Lemma client_en dec lv : EJPath cl2 oe dec lv (ken4, sfresh) [sfresh].
Proof.
  assert (C0 : forall a, Begins [] a) by (intros a; exists a; reflexivity).
  apply (EJ_client _ _ _ _ ken3); [apply (EJ_client _ _ _ _ ke2); [exact (client_e _ _)|]|].
  - exact (J_client cl2 oe ke2 ken3 sfresh (K_start cl2 ke2 q_n u_n false eq_refl eq_refl eq_refl v_n ltac:(discriminate) ltac:(discriminate)) (C0 _) (fin_same _ _ _ _)).
  - exact (J_client cl2 oe ken3 ken4 sfresh (K_write cl2 ken3 u_n [] (or_introl eq_refl) (eq_sym (app_nil_r _))) (C0 _) (fin_same _ _ _ _)).
Qed.

Ltac within := intros t I; cbn [In] in I; intuition subst; first [apply begins_firstn; vm_compute; reflexivity|reflexivity].

Theorem joint_two_expect lv : EJPath cl2 oe dec_e lv (kee4, h16) two_path /\ JRun cl2 oe jfresh (kee4, h16) /\ EPath oe dec_e lv two_path.
Proof.
  destruct (two_expect lv) as [P _].
  assert (J : EJPath cl2 oe dec_e lv (kee4, h16) two_path) by (refine (lift_epath _ _ _ _ _ _ P (client_ee _ _) _ _ _ eq_refl); unfold two_path; within).
  exact (conj J (conj (ejpath_jrun _ _ _ _ _ _ J) (ejpath_epath _ _ _ _ _ _ J))).
Qed.

Theorem joint_early_reuse : EJPath cl2 oe dec_e BySent (ken4, f9) [f9; f8; f7; f6; f5; f4; f3; e2; e1; sfresh] /\ JRun cl2 oe jfresh (ken4, f9).
Proof.
  destruct early_final_read as [P _].
  assert (J : EJPath cl2 oe dec_e BySent (ken4, f9) [f9; f8; f7; f6; f5; f4; f3; e2; e1; sfresh]) by (refine (lift_epath _ _ _ _ _ _ P (client_en _ _) _ _ _ eq_refl); within).
  exact (conj J (ejpath_jrun _ _ _ _ _ _ J)).
Qed.

Theorem joint_early_dropped : EJPath cl2 oe dec_e BySent (ke2, d7) [d7; d6; d5; f4; f3; e2; e1; sfresh] /\ JRun cl2 oe jfresh (ke2, d7) /\ ConnSettled d7.
Proof.
  destruct early_final_dropped as [P (_ & _ & _ & _ & _ & S)].
  assert (J : EJPath cl2 oe dec_e BySent (ke2, d7) [d7; d6; d5; f4; f3; e2; e1; sfresh]) by (refine (lift_epath _ _ _ _ _ _ P (client_e _ _) _ _ _ eq_refl); within).
  exact (conj J (conj (ejpath_jrun _ _ _ _ _ _ J) S)).
Qed.

(** The server that waits is no compliant run of the connection either,
    whatever the client did: [EJPath] carries the server's own steps. *)
Corollary joint_waiting_breaks k lv : ~ EJPath cl2 oe dec_e lv (k, w4) [w4; w3; e2; e1; sfresh].
Proof. intros J. exact (proj2 (waiting_breaks lv) (ejpath_epath _ _ _ _ _ _ J)). Qed.
