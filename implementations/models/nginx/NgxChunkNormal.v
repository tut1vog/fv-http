(** * DELTA69: executions of nginx with a chunked body

    One request, POST with the content "hi" in one chunk, and four ways in
    which its body can end:

    - [chunk_normal]: the handler reads the body whole, answers, and the
      connection is kept;
    - [chunk_partial]: one octet of the content is given to the handler, the
      other waits, and the client goes away: it is never consumed;
    - [chunk_refused]: behind the content no line end comes: the reader gives
      up, and the answer is 400 and the last one;
    - [chunk_discarded]: the handler does not want the body, and the same
      octets are discarded.

    [csides] are the steps of the client side alone; the proxy has them too
    (joint/ChunkRun).  The octets are chosen, the steps are those of the
    model.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Spec.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit SpecChunked SpecBodyCaller.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxContent NgxChunk NgxBodies NgxNormal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The octets *)
Definition chead : list Z := Eval vm_compute in SW.line "POST / HTTP/1.1" ++ SW.field "Host" "a" ++ SW.field "Transfer-Encoding" "chunked" ++ [13; 10]%Z.
Definition cfirst : list Z := Eval vm_compute in SW.line "2" ++ SW.codes "hi".
Definition cfull : list Z := Eval vm_compute in chead ++ cfirst ++ [13; 10]%Z ++ SW.line "0" ++ [13; 10]%Z.
Definition cpart : list Z := Eval vm_compute in chead ++ cfirst.
Definition cbad : list Z := Eval vm_compute in chead ++ cfirst ++ SW.codes "X".
Definition cmem : list Z := Eval vm_compute in SW.line "POST / HTTP/1.1" ++ SW.field_nul "Host" "a" ++ SW.field_nul "Transfer-Encoding" "chunked" ++ [13; 10]%Z ++ cfirst ++ [13; 10]%Z ++ SW.line "0" ++ [13; 10]%Z.
Definition ccop : SE.copied := SE.mkCopied [] [] (SH.mkHand cmem (List.length cmem) [] SI.new_request).
Lemma ccop_ok : SE.copied_ok ccop. Proof. split; [reflexivity|]. split; reflexivity. Qed.
Definition cdc : code := Code Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (fun i => i = SI.new_request) (fun _ => False) (fun x => x = ccop) (fun _ => False) [].
Definition chi : list Z := Eval vm_compute in SW.codes "hi".
Definition cls : list S.line := [(SW.codes "Host", SW.codes "a"); (SW.codes "Transfer-Encoding", SW.codes "chunked")].

(** ** The head *)
Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|intros ? ?; discriminate|vm_compute; reflexivity|].
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Definition k0 (w : list Z) : BSC.kcfg := BSC.KC w 0 54 CK.CStart 0 [].
Definition HeadRead (w : list Z) : Prop := exists h k q lh tr, quiet Quick (start_in [] w fresh0) (St (PClose h k) q lh tr) /\ got (PClose h k) = w /\ gKeep (Q.ka_of q) 1%Z /\ Q.rq_ch q = 1%Z /\
  body_of q h k = PChunk (k0 w) /\ stands (St (PClose h k) q lh tr) = 54%Z /\ (forall p r t, Meth (St p (with_keep q r) lh t) wpost) /\ LineShown q wline /\ lh = cls.
Local Ltac head_go := do 5 eexists; split;
  [unfold start_in; step (eapply SLineOk; vm_compute; reflexivity); step host_ok; step store; step store; step (eapply SEmpty; vm_compute; reflexivity);
   step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]); norm; apply Q0
  |split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split;
    [intros ? ? ?; eexists; split; [do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|reflexivity]|vm_compute; reflexivity]
    |split; [do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|vm_compute; reflexivity]|vm_compute; reflexivity]]]]]]]].
Lemma full_head : HeadRead cfull. Proof. head_go. Qed.
Lemma part_head : HeadRead cpart. Proof. head_go. Qed.
Lemma bad_head : HeadRead cbad. Proof. head_go. Qed.

(** ** The body *)
Definition k1 (w : list Z) : BSC.kcfg := BSC.KC w 0 57 CK.CData 2 [].
Definition kh (w : list Z) : BSC.kcfg := BSC.KC w 0 58 CK.CData 1 [104]%Z.
Definition k2 (w : list Z) : BSC.kcfg := BSC.KC w 0 59 CK.CData 0 chi.
Lemma to_k1 w : w = cfull \/ w = cpart \/ w = cbad -> BSC.KStep (k0 w) (k1 w).
Proof. intros [->|[->| ->]]; refine (BSC.KData (k0 _) 57 CK.CData 2 _); vm_compute; reflexivity. Qed.
Lemma to_k2 w : w = cfull \/ w = cpart \/ w = cbad -> BSC.KStep (k1 w) (k2 w).
Proof. intros [->|[->| ->]]; (refine (BSC.KTake (k1 _) 2 _ _ _); vm_compute; [reflexivity|split; [reflexivity|discriminate]|discriminate]). Qed.
Lemma to_kh : BSC.KStep (k1 cpart) (kh cpart).
Proof. (refine (BSC.KTake (k1 _) 1 _ _ _); vm_compute; [reflexivity|split; [reflexivity|discriminate]|discriminate]). Qed.
Lemma k2_done : BSC.kcall (k2 cfull) = CK.ODone 65 0. Proof. vm_compute. reflexivity. Qed.
Lemma k2_bad : exists z, BSC.kcall (k2 cbad) = CK.OInval z. Proof. eexists. vm_compute. reflexivity. Qed.

(** ** Runs of the client side *)
Inductive csides (cd : code) (a : st) : st -> Prop :=
| Cs0 : csides cd a a | CsS b c : csides cd a b -> side cd b c -> csides cd a c | CsC b c : csides cd a b -> chunk cd b c -> csides cd a c.
Lemma csides_app cd a b c : csides cd a b -> csides cd b c -> csides cd a c. Proof. intros A. induction 1; [exact A|eapply CsS; eauto|eapply CsC; eauto]. Qed.
Lemma sides_c cd a b : sides cd a b -> csides cd a b. Proof. induction 1; [apply Cs0|eapply CsS; eauto]. Qed.
Lemma quiet_error s s' : s_resp s' = s_resp s -> Answers_error s s'.
Proof. intros E o e x _ _ _ R _. rewrite E in R. apply (f_equal (@List.length _)) in R. rewrite length_app in R. cbn in R. lia. Qed.
Lemma side_resp cd s s' : side cd s s' -> Answers_error s s'.
Proof.
  intros S. destruct S; try (apply quiet_error; reflexivity).
  intros o' e x _ _ _ R Fi. cbn [s_resp] in R. apply app_inv_head in R. injection R as <-. discriminate Fi.
Qed.
Lemma side_body cd s s' : side cd s s' -> body_step cd s s'.
Proof. intros S. exact (BOld _ _ _ (WBase _ _ _ _ (OSide _ _ _ S)) (side_resp _ _ _ S)). Qed.
Lemma csides_run cd a b : body_run cd a -> csides cd a b -> body_run cd b.
Proof. intros A. induction 1 as [|b c _ IH S|b c _ IH S]; [exact A|exact (BdRS _ _ _ IH (side_body _ _ _ S))|exact (BdRS _ _ _ IH (BChunk _ _ _ S))]. Qed.

(** The codes of these executions, with the values of ngx_http_set_keepalive
    left open. *)
Definition coded (K : SE.kept -> Prop) (L : SE.copied -> Prop) : code := Code Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (fun i => i = SI.new_request) K L (fun _ => False) [].
(** No step up to the end of a body needs more of them, so these parts are
    there for each. *)
Section ANY.
Variables (K0 : SE.kept -> Prop) (L0 : SE.copied -> Prop).
Lemma lift_head a b lf sn rs mo kp bg at0 tb nx out g w t ls E F : quiet Quick a b ->
  sides (coded K0 L0) (N (Some (Obj a false lf sn rs mo kp bg at0 tb)) nx out false g w t c0 ls E F) (N (Some (Obj b false lf sn rs mo kp bg at0 tb)) nx out false g w t c0 ls E F).
Proof.
  intros R. induction R as [s|s s' s'' S P G R IH]; [apply Sd0|]. refine (sides_app _ _ _ _ (SdS _ _ _ _ (Sd0 _ _) _) IH).
  pose proof (NRead (coded K0 L0) s s' lf sn rs mo kp bg at0 tb nx out g w t c0 ls E F [] S P ltac:(rewrite app_nil_r; exact G) eq_refl) as X. rewrite app_nil_r in X. exact X.
Qed.
(** Up to the body: the handler has called the reader or the discarder. *)
Definition cstate (o : obj) (g : list Z) (k : ctl) (ls : list life) (F : list oct_ev) : st := N (Some o) None [] false g [] false k ls [] F.
Definition catch (h : how) : ctl := with_call c1 (Inside h).
Lemma work_in h : at_work (catch h). Proof. split; [split; reflexivity|left; eexists; reflexivity]. Qed.
Record Start (w : list Z) (m0 : cst) (q : Q.req) (lh : list S.line) (tr : list call) : Prop := mkStart {
  st_got : got (c_ph m0) = w; st_at : stands m0 = 54%Z; st_ch : chunked m0 = true; st_ch1 : Q.rq_ch (c_rq m0) = 1%Z; st_meth : forall p, Meth (St p q lh tr) wpost; st_line : LineShown q wline; st_ls : lh = cls; st_ch2 : Q.rq_ch q = 1%Z }.
Definition cobj (w : list Z) (m0 : cst) (p : phase) (q : Q.req) (lh : list S.line) (tr : list call) (lf sn : bool) (rs : bytes) (mo kp : bool) : obj :=
  Obj (St p q lh tr) true lf sn rs mo kp (start_in [] w fresh0) (Some m0) w.
Theorem to_reader w h : HeadRead w -> exists m0 q lh tr, Start w m0 q lh tr /\ csides (coded K0 L0) s0 (cstate (cobj w m0 (PChunk (k0 w)) q lh tr true false [] false true) w (catch h) [] []).
Proof.
  intros (hd & k & q & lh & tr & R & G & Kr & Ch & Bo & Sm & Mt & Ln & Ls). exists (St (PClose hd k) q lh tr), (with_keep q 1), lh, (tr ++ [CaClose]). split.
  - split; [exact G|exact Sm|unfold chunked; cbn [c_rq]; rewrite Ch; reflexivity|exact Ch|intros p; apply Mt|destruct Ln as (f & a & e & L); exists f, a, e; exact L|exact Ls|exact Ch].
  - eapply CsS; [|apply NCall; reflexivity]. eapply CsC; [|pose proof (CHandler (coded K0 L0) hd k q lh tr true false [] false false (start_in [] w fresh0) None w None [] w [] false c0 [] [] [] 1 Kr Ch eq_refl) as X; cbv zeta in X; rewrite Bo in X; exact X].
    apply sides_c. refine (sides_app _ _ _ _ _ (lift_head _ _ true false [] false false (start_in [] w fresh0) None w None [] w [] false [] [] [] R)).
    eapply SdS; [apply Sd0|]. refine (NNew (coded K0 L0) None [] [] [] false c0 [] [] [] _ w _ eq_refl). apply (StFirst (coded K0 L0) SI.new_request); [reflexivity|]. repeat split.
Qed.
Lemma one_part w m0 q lh tr h c c' F : BSC.KStep c c' -> BSC.k_w c = w -> BSC.k_w c' = w -> (BSC.k_out c' = BSC.k_out c \/ held_in c + BSC.k_sz c <= max_body)%Z ->
  chunk (coded K0 L0) (cstate (cobj w m0 (PChunk c) q lh tr true false [] false true) w (catch h) [] F) (cstate (cobj w m0 (PChunk c') q lh tr true false [] false true) w (catch h) [] (F ++ took 0 h (stands_k c) (stands_k c'))).
Proof.
  intros S W W' L. pose proof (CBody (coded K0 L0) (St (PChunk c) q lh tr) (St (PChunk c') q lh tr) false [] false true (start_in [] w fresh0) m0 w None [] w [] false (catch h) [] [] F []) as X.
  cbn [c_ph got] in X. rewrite W, W', !app_nil_r in X. unfold came in X. rewrite Z.ltb_irrefl in X. refine (X (SChunk _ _ _ _ _ _ _ _ _ _ _ S) eq_refl _ _ _ (work_in h)); [eexists; reflexivity|left; eexists; reflexivity|intros _; exact L].
Qed.
Definition cend (w : list Z) : phase := PEnd (EAcc w 66 chi).
Lemma small_part : (held_in (k1 cfull) + 2 <= max_body)%Z. Proof. vm_compute. discriminate. Qed.
Lemma last_part m0 q lh tr h F : stands m0 = 54%Z -> chunk (coded K0 L0) (cstate (cobj cfull m0 (PChunk (k2 cfull)) q lh tr true false [] false true) cfull (catch h) [] F) (cstate (cobj cfull m0 (cend cfull) q lh tr true false [] false true) cfull (catch h) [] (F ++ [Took 0 h 59 66])).
Proof.
  intros A. pose proof (CBody (coded K0 L0) (St (PChunk (k2 cfull)) q lh tr) (St (cend cfull) q lh tr) false [] false true (start_in [] cfull fresh0) m0 cfull None [] cfull [] false (catch h) [] [] F []) as X.
  cbn [c_ph got cend k2 BSC.k_w] in X. rewrite !app_nil_r in X. unfold came in X. rewrite Z.ltb_irrefl in X. refine (X _ eq_refl _ _ _ (work_in h)); [exact (SChunkEnd _ _ _ _ _ _ (k2 cfull) 65 0 q lh tr k2_done)|eexists; reflexivity|right; do 3 eexists; reflexivity|].
  intros _. cbn [c_ph cend]. rewrite A. vm_compute. discriminate.
Qed.
Definition cevents (h : how) : list oct_ev := [Took 0 h 54 57; Took 0 h 57 59; Took 0 h 59 66].
Definition cback (h : how) : ctl := with_call c1 (Back h).
(** The body is through, and the handler goes on. *)
Theorem to_end_any h : exists m0 q lh tr, let s1 := St (cend cfull) q lh tr in Start cfull m0 q lh tr /\
  csides (coded K0 L0) s0 (cstate (Obj s1 true false false [] false true (start_in [] cfull fresh0) (Some m0) cfull) cfull (cback h) [Life (start_in [] cfull fresh0) m0 s1 cfull cfull] (cevents h)).
Proof.
  destruct (to_reader cfull h full_head) as (m0 & q & lh & tr & St0 & R). exists m0, q, lh, tr. cbv zeta. split; [exact St0|].
  eapply CsS; [|refine (NBodyEnd (coded K0 L0) (St (cend cfull) q lh tr) false [] false true (start_in [] cfull fresh0) m0 cfull None [] cfull [] false (catch h) [] [] (cevents h) _ (work_in h)); do 3 eexists; reflexivity].
  refine (CsC _ _ _ _ (CsC _ _ _ _ (CsC _ _ _ _ R (one_part cfull m0 q lh tr h _ _ [] (to_k1 _ (or_introl eq_refl)) eq_refl eq_refl (or_introl eq_refl))) (one_part cfull m0 q lh tr h _ _ _ (to_k2 _ (or_introl eq_refl)) eq_refl eq_refl (or_intror small_part))) (last_part m0 q lh tr h _ (st_at _ _ _ _ _ St0))).
Qed.
(** In the middle of the body: one octet of the content was given to the
    handler, and the other waits in the buffer.  The client is still there. *)
Definition halfway (m0 : cst) (q : Q.req) (lh : list S.line) (tr : list call) : st := cstate (cobj cpart m0 (PChunk (kh cpart)) q lh tr true false [] false true) cpart (catch Processed) [] [Took 0 Processed 54 57; Took 0 Processed 57 58].
Theorem to_halfway : exists m0 q lh tr, Start cpart m0 q lh tr /\ csides (coded K0 L0) s0 (halfway m0 q lh tr).
Proof.
  destruct (to_reader cpart Processed part_head) as (m0 & q & lh & tr & St0 & R). exists m0, q, lh, tr. split; [exact St0|].
  exact (CsC _ _ _ _ (CsC _ _ _ _ R (one_part cpart m0 q lh tr Processed _ _ [] (to_k1 _ (or_intror (or_introl eq_refl))) eq_refl eq_refl (or_introl eq_refl))) (one_part cpart m0 q lh tr Processed _ _ _ to_kh eq_refl eq_refl (or_intror small_part))).
Qed.
End ANY.
Theorem to_end h : exists m0 q lh tr, let s1 := St (cend cfull) q lh tr in Start cfull m0 q lh tr /\
  csides cdc s0 (cstate (Obj s1 true false false [] false true (start_in [] cfull fresh0) (Some m0) cfull) cfull (cback h) [Life (start_in [] cfull fresh0) m0 s1 cfull cfull] (cevents h)).
Proof. exact (to_end_any (fun _ => False) (fun x => x = ccop) h). Qed.

(** ** What the content is *)
Lemma content_two m0 w : chunked m0 = true -> stands m0 = 54%Z -> w = cfull \/ w = cpart \/ w = cbad -> content_places m0 w = [57; 58]%Z.
Proof. intros C A W. unfold content_places. rewrite C, A. destruct W as [->|[->| ->]]; vm_compute; reflexivity. Qed.

(** ** Read whole, and answered *)
Definition Finished (h : how) (s : st) : Prop := exists l, s_lives s = [l] /\ c_ph (l_end l) = PEnd (EAcc cfull 66 chi) /\ s_got s = cfull /\ s_wire s = wtext /\ s_cur s = None /\ s_shut s = false /\ In (Kept 0) (s_octs s) /\
  content_places (l_at l) cfull = [57; 58]%Z /\ forall z, In z [57; 58]%Z -> Covered (s_octs s) 0 h z.
Theorem whole_run h : exists s, body_run cdc s /\ Finished h s.
Proof.
  destruct (to_end h) as (m0 & q & lh & tr & [A1 A2 A3 A4 A5 A6 A7 A8] & R). cbv zeta in R. set (s1 := St (cend cfull) q lh tr) in *. set (l := Life _ _ _ _ _) in R.
  eexists. split.
  - eapply csides_run; [eapply BdRS; [exact (csides_run _ _ _ (BdR0 _) R)|]|].
    + refine (BOld _ _ _ (WBase _ _ _ _ (OAnswer cdc _ _ wtext [] wpost wresp _ wresp_ok _ _ _)) _); [apply (NAnswer wtext [] false s1 false true); discriminate|vm_compute; reflexivity| |vm_compute; reflexivity|].
      * eexists. split; [reflexivity|]. split; [exact (A5 _)|]. split; [reflexivity|]. intros _. do 3 eexists. reflexivity.
      * intros o e x [= <-] _ [= <-] _ _. exact I.
    + eapply CsC; [eapply CsS; [eapply CsS; [apply Cs0|]|]|].
      * pose proof (NSend cdc (Obj s1 true false true [] false true (start_in [] cfull fresh0) (Some m0) cfull) None wtext [] cfull [] false (cback h) [l] [OutEv 0 true (wtext ++ []) Whole] (cevents h)) as X. rewrite !app_nil_r in *. exact (X ltac:(discriminate)).
      * apply (NFinResp cdc); [reflexivity|discriminate|discriminate].
      * eapply (CKeep cdc s1 _ m0 cfull None cfull _ _ _ _ _ _ (SE.mkKept cfull 54 0 (SE.cp_hand ccop))); try reflexivity; [exact A4|]. exists ccop. split; [reflexivity|]. split; [reflexivity|]. vm_compute. reflexivity.
  - exists l. repeat (split; [reflexivity|]). split; [apply in_or_app; right; left; reflexivity|]. split; [exact (content_two _ _ A3 A2 (or_introl eq_refl))|].
    intros z I. exists 57%Z, 59%Z. split; [right; left; reflexivity|]. cbn in I. lia.
Qed.
Theorem chunk_normal : exists s, body_run cdc s /\ Finished Processed s. Proof. exact (whole_run Processed). Qed.
Theorem chunk_discarded : exists s, body_run cdc s /\ Finished Discarded s. Proof. exact (whole_run Discarded). Qed.

(** ** Read in part, and given up *)
(** The octet 54 was taken, but it is the size of the chunk; 59 did not come,
    and no event is of it.  Neither is content that is present, so neither has
    a class. *)
Definition Classless (s : st) (z : Z) : Prop := ~ RequestContentProcessed s 0 z /\ ~ RequestContentDiscarded s 0 z /\ ~ RequestContentPending s 0 z.
Definition HalfRead (s : st) : Prop := exists o m0, Stopped s o /\ o_at o = Some m0 /\ in_chunks (o_c o) /\ s_got s = cpart /\ s_lives s = [] /\ s_wire s = [] /\ content_places m0 (s_got s) = [57; 58]%Z /\
  (RequestContentProcessed s 0 57 /\ RequestContentPending s 0 58) /\ (Covered (s_octs s) 0 Processed 54 /\ Classless s 54) /\ Untaken s 0 59 /\ Classless s 59.
Theorem to_half : exists s, csides cdc s0 s /\ HalfRead s.
Proof.
  destruct (to_halfway (fun _ => False) (fun x => x = ccop)) as (m0 & q & lh & tr & [A1 A2 A3 A4 A5 A6 A7 A8] & R).
  eexists. split.
  - eapply CsS; [exact R|apply NGone; [reflexivity|exact (work_in _)]].
  - match goal with |- HalfRead ?s => assert (Pr : forall z, ContentPresent s 0 z <-> In z [57; 58]%Z) end.
    { intros z. rewrite <- (content_two _ cpart A3 A2 (or_intror (or_introl eq_refl))). apply present_in. eapply OfCur; [reflexivity|reflexivity|split; reflexivity|reflexivity|reflexivity]. }
    do 2 eexists. split; [split; [reflexivity|split; [split; reflexivity|right; right; left; reflexivity]]|]. split; [reflexivity|]. split; [eexists; reflexivity|]. do 3 (split; [reflexivity|]). split; [exact (content_two _ _ A3 A2 (or_intror (or_introl eq_refl)))|].
    assert (No : forall z, ~ In z [57; 58]%Z -> Classless _ z) by (intros z N; apply absent_no_class; rewrite Pr; exact N). split; [split|split; [split|split]].
    + split; [apply Pr; cbn; auto|]. exists 57%Z, 58%Z. split; [right; left; reflexivity|lia].
    + split; [apply Pr; cbn; auto|]. intros h (a & b & I & L). cbn in I. destruct I as [I|[I|[]]]; injection I as <- <- <-; lia.
    + exists 54%Z, 57%Z. split; [left; reflexivity|lia].
    + apply No. cbn. lia.
    + intros h (a & b & I & L). cbn in I. destruct I as [I|[I|[]]]; injection I as <- <- <-; lia.
    + apply No. cbn. lia.
Qed.
Theorem chunk_partial : exists s, body_run cdc s /\ HalfRead s.
Proof. destruct to_half as (s & R & H). exists s. split; [exact (csides_run _ _ _ (BdR0 _) R)|exact H]. Qed.
(** Whatever happens then, the octet that waited is not consumed. *)
Theorem half_for_ever s s' : HalfRead s -> goes cdc s s' -> RequestContentPending s' 0 58.
Proof.
  intros (o & m0 & St0 & A & _ & _ & Lv & _ & _ & (_ & P) & _) Go.
  pose proof (abandoned_stays_pending cdc s s' o m0 58 St0 A Go) as X. rewrite Lv in X. exact (proj2 (proj2 (proj2 X)) P).
Qed.

(** ** A body that is no body *)
Definition wrefuse : resp := Resp 400 [x42; x61; x64] [] [] false [] [].
Definition Refused (s : st) : Prop := exists o, s_cur s = Some o /\ c_ph (o_c o) = PEnd (EBody cbad) /\ o_keep o = false /\ s_lives s = [] /\ s_wire s = resp_text wpost wrefuse /\ s_resp s = [OutEv 0 true (resp_text wpost wrefuse) Whole].
(** The reader's last call, whatever the choices of [coded] are. *)
Theorem to_bad K0 L0 : exists s1 s2, csides (coded K0 L0) s0 s1 /\ chunk (coded K0 L0) s1 s2 /\ exists q lh tr m0, s2 = N (Some (Obj (St (PEnd (EBody cbad)) q lh tr) true true false [] false false (start_in [] cbad fresh0) (Some m0) cbad)) None [] false cbad [] false (ended (catch Processed)) [] [] [Took 0 Processed 54 57; Took 0 Processed 57 59] /\ forall p, Meth (St p q lh tr) wpost.
Proof.
  destruct (to_reader K0 L0 cbad Processed bad_head) as (m0 & q & lh & tr & [A1 A2 A3 A4 A5 A6 A7 A8] & R). destruct k2_bad as (z & B).
  do 2 eexists. split; [|split; [|exists q, lh, tr, m0; split; [reflexivity|exact A5]]].
  - exact (CsC _ _ _ _ (CsC _ _ _ _ R (one_part _ _ cbad m0 q lh tr Processed _ _ [] (to_k1 _ (or_intror (or_intror eq_refl))) eq_refl eq_refl (or_introl eq_refl))) (one_part _ _ cbad m0 q lh tr Processed _ _ _ (to_k2 _ (or_intror (or_intror eq_refl))) eq_refl eq_refl (or_intror small_part))).
  - exact (CRefuse (coded K0 L0) (k2 cbad) _ 400 q lh tr false [] false true _ m0 cbad None [] cbad [] false (catch Processed) [] [] _ (CutBad _ _ _ _ B) (work_in _)).
Qed.
Theorem to_refusal : exists s, csides cdc s0 s /\ exists q lh tr m0, s = N (Some (Obj (St (PEnd (EBody cbad)) q lh tr) true true false [] false false (start_in [] cbad fresh0) (Some m0) cbad)) None [] false cbad [] false (ended (catch Processed)) [] [] [Took 0 Processed 54 57; Took 0 Processed 57 59] /\ forall p, Meth (St p q lh tr) wpost.
Proof. destruct (to_bad (fun _ => False) (fun x => x = ccop)) as (s1 & s2 & R & C & E). exists s2. split; [exact (CsC _ _ _ _ R C)|exact E]. Qed.
Theorem chunk_refused : exists s, body_run cdc s /\ Refused s.
Proof.
  destruct to_refusal as (s & R & q & lh & tr & m0 & -> & Mt). eexists. split.
  - eapply csides_run; [eapply BdRS; [exact (csides_run _ _ _ (BdR0 _) R)|]|].
    + refine (BOld _ _ _ (WBase _ _ _ _ (OAnswer cdc _ _ (resp_text wpost wrefuse) [] wpost wrefuse _ _ (app_nil_r _) _ _)) _); [apply NAnswer; discriminate|split; try reflexivity; cbn; lia| |vm_compute; reflexivity|].
      * eexists. split; [reflexivity|]. split; [exact (Mt _)|]. split; [reflexivity|discriminate].
      * intros o e x [= <-] _ [= <-] Rs _. cbn [s_resp] in Rs. apply app_inv_head in Rs. injection Rs as <-. exists wpost, wrefuse. split; [vm_compute; reflexivity|split; reflexivity].
    + eapply CsS; [apply Cs0|]. match goal with |- side _ (N (Some ?o) _ _ _ _ _ _ _ _ ?e ?f) _ => pose proof (NSend cdc o None (resp_text wpost wrefuse) [] cbad [] false (ended (catch Processed)) [] e f) as X end. rewrite app_nil_r in X at 1. exact (X ltac:(discriminate)).
  - eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [s_resp]. rewrite app_nil_r. reflexivity.
Qed.

(** ** The same octets, with more that a kept connection may leave *)
Section MORE.
Variables (K K' : SE.kept -> Prop) (L L' : SE.copied -> Prop).
Hypothesis KK : forall x, K x -> K' x.
Hypothesis LL : forall x, L x -> L' x.
Lemma later_more x d : Later L x d -> Later L' x d.
Proof. intros (cr & r & A & B). exists cr, r. split; [exact (LL _ A)|exact B]. Qed.
Lemma behind_more s x : Behind L s x -> Behind L' s x.
Proof. intros (cr & A & B). exists cr. split; [exact (LL _ A)|exact B]. Qed.
Lemma starts_more nx s d : Starts (coded K L) nx s d -> Starts (coded K' L') nx s d.
Proof. intros S. destruct S; [eapply (StFirst (coded K' L')); eassumption|apply (StNext (coded K' L')); assumption]. Qed.
Lemma side_more a b : side (coded K L) a b -> side (coded K' L') a b.
Proof.
  intros S. destruct S; try solve [econstructor; eassumption].
  - match goal with A : Starts _ _ _ _, B : _ = c0 |- _ => exact (NNew (coded K' L') _ _ _ _ _ _ _ _ _ _ _ (starts_more _ _ _ A) B) end.
  - match goal with A : whole _, B : at_work _ |- _ => exact (NBodyEnd (coded K' L') _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A B) end.
  - eapply NKeep; try eassumption. apply KK. assumption.
  - eapply NKeepLate; try eassumption. apply later_more. assumption.
Qed.
Lemma chunk_more a b : chunk (coded K L) a b -> chunk (coded K' L') a b.
Proof. intros S. destruct S; try solve [econstructor; eassumption]. eapply CKeep; try eassumption. apply behind_more. assumption. Qed.
Theorem csides_more a b : csides (coded K L) a b -> csides (coded K' L') a b.
Proof. induction 1 as [|b c _ IH S|b c _ IH S]; [apply Cs0|eapply CsS; [exact IH|exact (side_more _ _ S)]|eapply CsC; [exact IH|exact (chunk_more _ _ S)]]. Qed.
End MORE.
