(** * DELTA-D2-A (file OuterSides): what the client side of nginx can do with
      some octets

    Runs of the client side of one nginx from its first state ([csides]), for
    octets that are chosen.  [OuterWorld.beside] puts each of them into a joint
    execution, beside whatever the others do.

    - [large_side] (D2-08, DELTA-O71): a chunk of which the size is said to be
      2 MiB.  nginx refuses the body with 413 when it has read the size: it
      compares what is announced ([NgxChunk.CutLarge]), so one octet of the
      content is enough, and no body of that size has to come;
    - [frames_side] (D2-08, DELTA-O71): a chunk of one octet with a long
      extension; when the framing is over 8 MiB and eight times the content,
      nginx refuses with 400 ([NgxChunk.CutFrames]).  It is said for each
      length [n] of the extension that is long enough;
    - [trailer_side] (D1-B-F03): a body in chunks with a field behind it, read
      to its end.  [trailer_strict]: it is a message of the strict grammar
      with that field as its trailer;
    - [hundred_side] (D1-B-F03): a request that asks for 100 (Continue); nginx
      writes it while the body is open.  [cdx]: the code of the proxy with the
      test for it ([asks]), which the codes of the other executions leave out;
    - [nine_side], [nine_step] (DELTA-O68): a request line without a version.
    The octets are chosen, the steps are those of the model.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Abnf Grammar Spec HFOctets.
From FvHttp Require Exec Sound.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit SpecChunked SpecBodyCaller.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxContent NgxChunk NgxBodies NgxNormal NgxChunkNormal.
From DMNgxProxy Require NgxProxy NgxProxyChunk NgxProxyWide.
From DMJoint Require ReqAgree PairRun.
From IVPair Require Import Near PoolChunk.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module PR := DMJoint.PairRun.
Module YW := DMNgxProxy.NgxProxyWide.

(** ** The code with the test for 100 (Continue) *)
(** ngx_http_test_expect: the field Expect is there with this value.  The
    version is one that has chunks, so it is 1.1. *)
Definition asks (s : cst) : Prop := In (SW.codes "Expect", SW.codes "100-continue") (c_ls s).
Definition codex (K : SE.kept -> Prop) (L : SE.copied -> Prop) (X : cst -> Prop) : code := Code Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (fun i => i = SI.new_request) K L X [].
Lemma codex_none K L : codex K L (fun _ => False) = coded K L. Proof. reflexivity. Qed.
Section MORE.
Variables (K : SE.kept -> Prop) (L : SE.copied -> Prop) (X : cst -> Prop).
Lemma starts_x nx s d : NgxSide.Starts (coded K L) nx s d -> NgxSide.Starts (codex K L X) nx s d.
Proof. intros S. destruct S; [eapply (NgxSide.StFirst (codex K L X)); eassumption|apply (NgxSide.StNext (codex K L X)); assumption]. Qed.
Lemma side_more a b : side (coded K L) a b -> side (codex K L X) a b.
Proof.
  intros S. destruct S; try (match goal with H : cd_expect _ _ |- _ => destruct H end); try solve [econstructor; eassumption].
  - match goal with A : NgxSide.Starts _ _ _ _, B : _ = _ |- _ => exact (NgxSide.NNew (codex K L X) _ _ _ _ _ _ _ _ _ _ _ (starts_x _ _ _ A) B) end.
  - match goal with A : whole _, B : at_work _ |- _ => exact (NBodyEnd (codex K L X) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A B) end.
Qed.
Lemma chunk_more a b : chunk (coded K L) a b -> chunk (codex K L X) a b.
Proof. intros S. destruct S; econstructor; eassumption. Qed.
Lemma csides_x a b : csides (coded K L) a b -> csides (codex K L X) a b.
Proof. induction 1 as [|b c _ IH S|b c _ IH S]; [apply Cs0|exact (CsS _ _ _ _ IH (side_more _ _ S))|exact (CsC _ _ _ _ IH (chunk_more _ _ S))]. Qed.
End MORE.

(** ** The octets *)
Definition zlarge : list Z := Eval vm_compute in chead ++ SW.line "200000" ++ SW.codes "h".
Definition ztrail : list Z := Eval vm_compute in chead ++ SW.line "2" ++ SW.codes "hi" ++ [13; 10]%Z ++ SW.line "0" ++ SW.field "A" "b" ++ [13; 10]%Z.
Definition zexpect : list Z := Eval vm_compute in SW.line "POST / HTTP/1.1" ++ SW.field "Host" "a" ++ SW.field "Transfer-Encoding" "chunked" ++ SW.field "Expect" "100-continue" ++ [13; 10]%Z.
Definition znine : list Z := Eval vm_compute in SW.line "GET /".
Definition blarge : bytes := Eval vm_compute in zoct zlarge.
Definition btrail : bytes := Eval vm_compute in zoct ztrail.
Definition bexpect : bytes := Eval vm_compute in zoct zexpect.
Definition bnine : bytes := Eval vm_compute in zoct znine.
Definition bbad : bytes := Eval vm_compute in zoct cbad.
Definition bhead : bytes := Eval vm_compute in zoct chead.
(** "1", a chunk extension of [n] octets, and one octet of the content. *)
Definition zext (n : nat) : list Z := [49; 59]%Z ++ repeat 97%Z n ++ [13; 10; 104]%Z.
Definition bframes (n : nat) : bytes := bhead ++ [x31; x3b] ++ repeat x61 n ++ [x0d; x0a; x68].
Lemma frames_octets n : octz (bframes n) = chead ++ zext n.
Proof. unfold bframes, zext, octz. rewrite !map_app, map_repeat. f_equal. Qed.
Lemma octets_ok : octz blarge = zlarge /\ octz btrail = ztrail /\ octz bexpect = zexpect /\ octz bnine = znine /\ octz bbad = cbad. Proof. vm_compute. auto 6. Qed.

(** ** The head *)
Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|intros ? ?; discriminate|vm_compute; reflexivity|].
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
(** The head ends at [n], and the body is in chunks. *)
Definition HeadAt (w : list Z) (n : Z) (ls : list S.line) : Prop := exists h k q lh tr, quiet Quick (start_in [] w fresh0) (St (PClose h k) q lh tr) /\ got (PClose h k) = w /\ gKeep (Q.ka_of q) 1%Z /\ Q.rq_ch q = 1%Z /\
  body_of q h k = PChunk (BSC.KC w 0 n CK.CStart 0 []) /\ stands (St (PClose h k) q lh tr) = n /\ lh = ls.
Local Ltac ends := step (eapply SEmpty; vm_compute; reflexivity); step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]); norm; apply Q0.
Local Ltac rest := split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; vm_compute; reflexivity]]]].
Lemma head_two w : w = chead \/ w = zlarge \/ w = ztrail -> HeadAt w 54 cls.
Proof.
  intros [->|[->| ->]]; do 5 eexists; (split; [unfold start_in; step (eapply SLineOk; vm_compute; reflexivity); step host_ok; step store; step store; ends|rest]).
Qed.
Definition lexpect : list S.line := (cls ++ [(SW.codes "Expect", SW.codes "100-continue")])%list.
Lemma head_expect : HeadAt zexpect (Z.of_nat (List.length zexpect)) lexpect.
Proof. do 5 eexists; (split; [unfold start_in; step (eapply SLineOk; vm_compute; reflexivity); step host_ok; step store; step store; step store; ends|rest]). Qed.

Section ANY.
Variables (K0 : SE.kept -> Prop) (L0 : SE.copied -> Prop).
Local Abbreviation cd := (coded K0 L0).
(** Up to the body, with the handler not yet in it, or in it. *)
Theorem to_body w n ls h : HeadAt w n ls -> exists m0 q tr, got (c_ph m0) = w /\ stands m0 = n /\ chunked m0 = true /\
  csides cd s0 (cstate (cobj w m0 (PChunk (BSC.KC w 0 n CK.CStart 0 [])) q ls tr true false [] false true) w c1 [] []) /\
  csides cd s0 (cstate (cobj w m0 (PChunk (BSC.KC w 0 n CK.CStart 0 [])) q ls tr true false [] false true) w (catch h) [] []).
Proof.
  intros (hd & k & q & lh & tr & R & G & Kr & Ch & Bo & Sm & ->). exists (St (PClose hd k) q ls tr), (with_keep q 1), (tr ++ [CaClose]). split; [exact G|]. split; [exact Sm|]. split; [unfold chunked; cbn [c_rq]; rewrite Ch; reflexivity|].
  assert (A : csides cd s0 (cstate (cobj w (St (PClose hd k) q ls tr) (PChunk (BSC.KC w 0 n CK.CStart 0 [])) (with_keep q 1) ls (tr ++ [CaClose]) true false [] false true) w c1 [] [])).
  { eapply CsC; [|pose proof (CHandler cd hd k q ls tr true false [] false false (start_in [] w fresh0) None w None [] w [] false c0 [] [] [] 1 Kr Ch eq_refl) as X; cbv zeta in X; rewrite Bo in X; exact X].
    apply sides_c. refine (sides_app _ _ _ _ _ (lift_head _ _ _ _ true false [] false false (start_in [] w fresh0) None w None [] w [] false [] [] [] R)).
    eapply SdS; [apply Sd0|]. refine (NNew cd None [] [] [] false c0 [] [] [] _ w _ eq_refl). apply (StFirst cd SI.new_request); [reflexivity|]. repeat split. }
  split; [exact A|]. eapply CsS; [exact A|apply NCall; reflexivity].
Qed.
Lemma lost_reads a b n h c d : (0 + (lost (came a b) + lost (took n h c d)))%Z = 0%Z.
Proof. unfold came, took. destruct (_ <? _)%Z, (_ <? _)%Z; reflexivity. Qed.
(** One call of the reader, with what came for it. *)
Lemma more_part w m0 q lh tr h c c' d g F : BSC.KStep c c' -> BSC.k_w c = g -> BSC.k_w c' = g ++ d -> (BSC.k_out c' = BSC.k_out c \/ held_in c + BSC.k_sz c <= max_body)%Z -> lost F = 0%Z -> exists F', lost F' = 0%Z /\
  chunk cd (N (Some (Obj (St (PChunk c) q lh tr) true true false [] false true (start_in [] w fresh0) (Some m0) w)) None [] false g [] false (catch h) [] [] F)
    (N (Some (Obj (St (PChunk c') q lh tr) true true false [] false true (start_in [] w fresh0) (Some m0) w)) None [] false (g ++ d) [] false (catch h) [] [] F').
Proof.
  intros S W W' L Lo. eexists. split; [|pose proof (CBody cd (St (PChunk c) q lh tr) (St (PChunk c') q lh tr) false [] false true (start_in [] w fresh0) m0 w None [] g [] false (catch h) [] [] F d) as X;
    refine (X (SChunk _ _ _ _ _ _ _ _ _ _ _ S) _ _ _ _ (work_in h)); [cbn [c_ph got]; rewrite W, W'; reflexivity|eexists; reflexivity|left; eexists; reflexivity|intros _; exact L]].
  cbn beta. rewrite !PR.lost_app, Lo. exact (lost_reads _ _ _ _ _ _).
Qed.
(** The reader refuses. *)
Lemma cut_part w g m0 q lh tr c e z F : refuses_body Processed (stands m0) c e z -> let a := N (Some (Obj (St (PChunk c) q lh tr) true true false [] false true (start_in [] w fresh0) (Some m0) w)) None [] false g [] false (catch Processed) [] [] F in
  exists b, chunk cd a b /\ Cuts a b z /\ s_got b = g /\ s_octs b = F /\ s_lives b = [] /\ s_resp b = [] /\ Near b.
Proof.
  intros Rf a. eexists. split; [exact (CRefuse cd c e z q lh tr false [] false true (start_in [] w fresh0) m0 w None [] g [] false (catch Processed) [] [] F Rf (work_in _))|].
  split; [|do 4 (split; [reflexivity|]); near]. do 5 eexists. split; [reflexivity|]. do 4 (split; [reflexivity|]). split; [exact Rf|]. repeat split.
Qed.

(** What is said of a body that is refused in the middle: before, and after
    the last call.  Nothing of the line is left unread for it. *)
Record Refused_at (a b : st) (z : nat) (c : BSC.kcfg) (w : list Z) : Prop := mkRefusedAt {
  ra_cut : Cuts a b z; ra_at : exists o, s_cur a = Some o /\ c_ph (o_c o) = PChunk c; ra_got : s_got a = w /\ s_got b = w; ra_none : s_lives b = [] /\ s_resp b = []; ra_lost : lost (s_octs b) = 0%Z; ra_near : Near b }.
Definition klarge : BSC.kcfg := BSC.KC zlarge 0 54 CK.CStart 0 [].
Lemma large_call : exists k q, BSC.kcall klarge = CK.OEnd CK.NGX_OK k q 2097152. Proof. do 2 eexists. vm_compute. reflexivity. Qed.
(** 413, for the size that is announced: 2 MiB, and one octet came. *)
Theorem large_side : exists a b, csides cd s0 a /\ chunk cd a b /\ Refused_at a b 413 klarge zlarge.
Proof.
  destruct (to_body zlarge 54 cls Processed (head_two _ (or_intror (or_introl eq_refl)))) as (m0 & q & tr & _ & Sm & _ & _ & R). destruct large_call as (k & q1 & E).
  destruct (cut_part zlarge zlarge m0 q cls tr klarge (EEarly zlarge CutAfter) 413 []) as (b & C & Cu & G & O & L & Rs & Nr); [exact (CutLarge _ _ klarge k q1 2097152 eq_refl E ltac:(vm_compute; reflexivity))|].
  do 2 eexists. split; [exact R|]. split; [exact C|]. split; [exact Cu|eexists; split; reflexivity|split; [reflexivity|exact G]|split; assumption|rewrite O; reflexivity|exact Nr].
Qed.
(** The extension is passed over octet by octet. *)
Lemma ext_run n : forall k sz l, CK.run false k (repeat 97%Z n ++ l) CK.CExt sz = CK.run false (k + Z.of_nat n) l CK.CExt sz.
Proof.
  induction n as [|n IH]; intros k sz l; [cbn [repeat app]; f_equal; lia|]. cbn [repeat app CK.run]. change (CK.step false CK.CExt sz 97) with (CK.RCont CK.CExt sz). cbv iota. rewrite IH. f_equal. lia.
Qed.
Definition kfr0 (n : nat) : BSC.kcfg := BSC.KC (chead ++ zext n) 0 54 CK.CStart 0 [].
Definition kframes (n : nat) : BSC.kcfg := BSC.KC (chead ++ zext n) 0 (58 + Z.of_nat n) CK.CData 1 [].
Lemma frames_call n : BSC.kcall (kfr0 n) = CK.OEnd CK.NGX_OK (58 + Z.of_nat n) CK.CData 1.
Proof.
  unfold BSC.kcall, BSC.kbuf, kfr0. cbn [BSC.k_p BSC.k_d BSC.k_w BSC.k_q BSC.k_sz]. change (Z.to_nat 0) with 0. cbn [skipn].
  replace (skipn (Z.to_nat 54) (chead ++ zext n)) with (zext n) by reflexivity. change (CK.adjust CK.CStart 0) with CK.CStart. unfold zext. cbn [app CK.run].
  change (CK.step false CK.CStart 0 49) with (CK.RCont CK.CSize 1). cbv iota. change (CK.step false CK.CSize 1 59) with (CK.RCont CK.CExt 1). cbv iota. rewrite ext_run. cbn [CK.run].
  change (CK.step false CK.CExt 1 13) with (CK.RCont CK.CExtAlmost 1). cbv iota. change (CK.step false CK.CExtAlmost 1 10) with (CK.RCont CK.CData 1). cbv iota. change (CK.step false CK.CData 1 104) with CK.RData. cbv iota. f_equal. lia.
Qed.
Lemma ext_bytes n : CK.bytes_ok (zext n).
Proof. unfold zext, CK.bytes_ok. apply Forall_app. split; [repeat constructor; lia|]. apply Forall_app. split; [apply Forall_forall; intros x I; apply repeat_spec in I; lia|repeat constructor; lia]. Qed.
(** 400, for the framing.  [n] is any length that is over the limit. *)
Theorem frames_side n : (8 * max_body + 4 <= Z.of_nat n)%Z -> exists a b, csides cd s0 a /\ chunk cd a b /\ Refused_at a b 400 (kframes n) (chead ++ zext n).
Proof.
  intros Ln. destruct (to_body chead 54 cls Processed (head_two _ (or_introl eq_refl))) as (m0 & q & tr & _ & Sm & _ & _ & R).
  destruct (more_part chead m0 q cls tr Processed (BSC.KC chead 0 54 CK.CStart 0 []) (kfr0 n) (zext n) chead [] (BSC.KRead _ _ (ext_bytes n)) eq_refl eq_refl (or_introl eq_refl) eq_refl) as (F1 & L1 & C1).
  destruct (more_part chead m0 q cls tr Processed (kfr0 n) (kframes n) [] (chead ++ zext n) F1 (BSC.KData (kfr0 n) _ _ _ (frames_call n)) eq_refl (eq_sym (app_nil_r _)) (or_introl eq_refl) L1) as (F2 & L2 & C2).
  rewrite app_nil_r in C2.
  assert (Rf : refuses_body Processed (stands m0) (kframes n) (EEarly (chead ++ zext n) CutAfter) 400).
  { refine (CutFrames _ _ (kframes n) (58 + Z.of_nat n) eq_refl (or_introl _) _); [unfold stands_k, kframes; cbn [BSC.k_d BSC.k_p]; lia|]. rewrite Sm. unfold held_in, kframes. cbn [BSC.k_out length].
    assert (max_body + 1 <= (58 + Z.of_nat n - 54) / 8)%Z by (apply Z.div_le_lower_bound; lia). change (Z.of_nat (List.length (@nil Z))) with 0%Z. lia. }
  destruct (cut_part chead (chead ++ zext n) m0 q cls tr (kframes n) _ 400 F2 Rf) as (b & C & Cu & G & O & L & Rs & Nr).
  do 2 eexists. split; [exact (CsC _ _ _ _ (CsC _ _ _ _ R C1) C2)|]. split; [exact C|]. split; [exact Cu|eexists; split; reflexivity|split; [reflexivity|exact G]|split; assumption|rewrite O; exact L2|exact Nr].
Qed.

(** ** A field behind the last chunk *)
Definition kt (p : Z) (sz : Z) (out : list Z) : BSC.kcfg := BSC.KC ztrail 0 p (if (p =? 54)%Z then CK.CStart else CK.CData) sz out.
Definition ztend : Z := Eval vm_compute in Z.of_nat (List.length ztrail).
Lemma trail_done : BSC.kcall (kt 59 0 chi) = CK.ODone (ztend - 1) 0. Proof. vm_compute. reflexivity. Qed.
(** Read to its last octet, which is behind the field; the content is "hi",
    and no field of the trailer is in the request that nginx has. *)
Theorem trailer_side : exists b l, csides cd s0 b /\ s_lives b = [l] /\ c_ph (l_end l) = PEnd (EAcc ztrail ztend chi) /\ l_beg l = start_in [] ztrail fresh0 /\ l_tb l = ztrail /\ chunked (l_at l) = true /\ c_ls (l_end l) = cls /\ s_got b = ztrail /\ lost (s_octs b) = 0%Z /\ Near b.
Proof.
  destruct (to_body ztrail 54 cls Processed (head_two _ (or_intror (or_intror eq_refl)))) as (m0 & q & tr & _ & Sm & Ch & _ & R).
  assert (S1 : BSC.KStep (kt 54 0 []) (kt 57 2 [])) by (refine (BSC.KData (kt 54 0 []) 57 CK.CData 2 _); vm_compute; reflexivity).
  assert (S2 : BSC.KStep (kt 57 2 []) (kt 59 0 chi)) by (refine (BSC.KTake (kt 57 2 []) 2 _ _ _); vm_compute; [reflexivity|split; [reflexivity|discriminate]|discriminate]).
  destruct (more_part ztrail m0 q cls tr Processed (kt 54 0 []) (kt 57 2 []) [] ztrail [] S1 eq_refl (eq_sym (app_nil_r _)) (or_introl eq_refl) eq_refl) as (F1 & L1 & C1).
  assert (Hb : (held_in (kt 57 2 []) + BSC.k_sz (kt 57 2 []) <= max_body)%Z) by (vm_compute; discriminate).
  destruct (more_part ztrail m0 q cls tr Processed (kt 57 2 []) (kt 59 0 chi) [] ztrail F1 S2 eq_refl (eq_sym (app_nil_r _)) (or_intror Hb) L1) as (F2 & L2 & C2). rewrite app_nil_r in C1, C2.
  pose proof (CBody cd (St (PChunk (kt 59 0 chi)) q cls tr) (St (PEnd (EAcc ztrail (0 + (ztend - 1) + 1) chi)) q cls tr) false [] false true (start_in [] ztrail fresh0) m0 ztrail None [] ztrail [] false (catch Processed) [] [] F2 []) as C3.
  specialize (C3 (SChunkEnd _ _ _ _ _ _ (kt 59 0 chi) _ 0 q cls tr trail_done) (eq_sym (app_nil_r _)) (ex_intro _ _ eq_refl) (or_intror (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ eq_refl))))).
  specialize (C3 ltac:(intros _; cbn [c_ph]; rewrite Sm; vm_compute; discriminate) (work_in _)). rewrite app_nil_r in C3.
  match type of C3 with chunk _ _ (N _ _ _ _ _ _ _ _ _ _ ?f) => set (F3 := f) in * end.
  assert (L3 : lost F3 = 0%Z) by (unfold F3; rewrite !PR.lost_app, L2; apply lost_reads).
  eexists. eexists. split; [eapply CsS; [exact (CsC _ _ _ _ (CsC _ _ _ _ (CsC _ _ _ _ R C1) C2) C3)|]|].
  - refine (NBodyEnd cd (St (PEnd (EAcc ztrail (0 + (ztend - 1) + 1) chi)) q cls tr) false [] false true (start_in [] ztrail fresh0) m0 ztrail None [] ztrail [] false (catch Processed) [] [] F3 _ (work_in _)). do 3 eexists. reflexivity.
  - split; [reflexivity|]. split; [reflexivity|]. do 2 (split; [reflexivity|]). split; [exact Ch|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact L3|near].
Qed.

(** ** No version *)
Theorem nine_side : exists s v, c_ph s = PEnd (E09 v) /\ Meth s [x47; x45; x54] /\ let b := start_in [] znine fresh0 in let a := N (Some (Obj s false true false [] false false b None znine)) None [] false znine [] false c0 [] [] [] in
  csides cd s0 a /\ YW.nines cd a (N (Some (Obj s true false false [] false false b (Some s) znine)) None [] false znine [] false (ended (with_call c1 (Inside Processed))) [Life b s s znine znine] [] []).
Proof.
  assert (A : exists s v, c_ph s = PEnd (E09 v) /\ quiet Quick (start_in [] znine fresh0) s /\ Meth s [x47; x45; x54]).
  { do 2 eexists. split; [|split; [eapply Q1; [eapply SLineOk; vm_compute; reflexivity|intros ? ?; discriminate|vm_compute; reflexivity|eapply Q1; [eapply (SHost09 _ _ _ _ _ _ _ _ _ 0); [apply HK.HpNone; left; vm_compute; reflexivity|vm_compute; reflexivity]|intros ? ?; discriminate|vm_compute; reflexivity|apply Q0]]|]]; [reflexivity|].
    eexists. split; [do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|vm_compute; reflexivity]|vm_compute; reflexivity]. }
  destruct A as (s & v & Ph & Q & Mt). exists s, v. split; [exact Ph|]. split; [exact Mt|]. cbv zeta. split.
  - apply sides_c. refine (sides_app _ _ _ _ _ (lift_head _ _ _ _ true false [] false false (start_in [] znine fresh0) None znine None [] znine [] false [] [] [] Q)).
    eapply SdS; [apply Sd0|]. refine (NNew cd None [] [] [] false c0 [] [] [] _ znine _ eq_refl). apply (StFirst cd SI.new_request); [reflexivity|]. repeat split.
  - exact (YW.NNine cd s v false (start_in [] znine fresh0) None znine None [] znine [] false [] [] [] Ph).
Qed.
End ANY.

(** ** 100 (Continue) *)
(** The head came and nothing of the body; nginx writes the interim response
    and goes on to wait for the body. *)
Theorem hundred_side K L : let cd := codex K L asks in exists a b, csides cd s0 a /\ side cd a b /\ s_got b = zexpect /\ lost (s_octs b) = 0%Z /\
  s_wire a = [] /\ s_wire b = s100 /\ s_resp b = [OutEv 0 false s100 Whole] /\ s_lives b = [] /\ (s_shut b = false /\ Near b) /\ exists o c, s_cur b = Some o /\ o_hand o = true /\ o_left o = true /\ c_ph (o_c o) = PChunk c.
Proof.
  intros cd. destruct (to_body K L zexpect _ lexpect Processed head_expect) as (m0 & q & tr & _ & _ & _ & R & _).
  do 2 eexists. split; [exact (csides_x K L asks _ _ R)|]. split; [apply (NHundred cd); [reflexivity|reflexivity|]|].
  - unfold cd, codex, asks. cbn. auto.
  - do 6 (split; [reflexivity|]). split; [split; [reflexivity|near]|]. do 2 eexists. repeat split.
Qed.
Lemma codex_contracts K L : (forall x, K x -> SE.kept_ok x) -> (forall x, K x -> SE.kept_in x) -> (forall x, L x -> SE.copied_ok x) -> DMJoint.ReqAgree.Contracts (codex K L asks).
Proof.
  intros K1 K2 L1. apply (DMJoint.ReqAgree.Ct no_mod gHost (gCall 1001) (gDisp gT) gPrh gKeep _ _ L [] asks); [exact (g_calls no_mod gT (S.run_table_exists no_mod))|auto|exact K1|exact K2|exact L1|].
  intros s s' _ E A. unfold asks in *. rewrite E. exact A.
Qed.

(** ** What RFC 9112 says of the octets with a trailer *)
Definition tmsg : request := Eval vm_compute in match Exec.exec_fuel strict (S (List.length btrail)) btrail with Exec.Ok (q, _) [] => q | _ => mkRequest [] [] (1, 1) [] [] [] end.
Theorem trailer_strict : ReqOctets strict btrail tmsg false /\ req_body tmsg = [x68; x69] /\ req_trailers tmsg = [([x41], [x62])].
Proof.
  split; [|vm_compute; auto]. assert (E : Exec.exec_fuel strict (S (List.length btrail)) btrail = Exec.Ok (tmsg, false) []) by (vm_compute; reflexivity).
  apply Sound.exec_fuel_sound in E. apply req_octets in E as (v & Ev & H). rewrite app_nil_r in Ev. subst v. exact H.
Qed.
