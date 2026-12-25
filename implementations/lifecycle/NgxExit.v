(** * IV253-IV259: a request from any place in the buffer to the next one

    [NgxBody.InPlace] compares the buffer at the empty line with the bytes
    that the C function then finds, and assumes that nothing was read from
    the connection since.  Here the first follows, and for the second a run
    without a read is built.

    - [start_in_at] (IV253, IV254): the state in which the line loop's
      contract begins at [p0] of the buffer [W] ([SpecJoin.start_cfg], in
      e2e/SemEntry.v) is [NgxEntry.start_in], so [entry_refines] is about it;
    - [ExitAt s0 x] (IV257): the caller is behind the header processing, at
      the empty line; the record [x] of the C call names the buffer in
      memory there ([SpecJoin.ExitRep], from the header loop's contract in
      e2e/SemEntry.v), and [content_length_n] is the caller's;
    - [body_inside] (IV258): if the body is inside that buffer
      ([SpecBodyEnd.kept_in], from the C call's entry), some run of the
      caller ends the request without another read.  It is built here;
      nothing says that every run reads no more (IV-F75);
    - [exit_in_place]: so [NgxBody.InPlace] holds;
    - [prh_step], [prh_exit] (IV-F76): the call between the empty line and
      the entry of the body;
    - [exit_hand] (IV258): and [NgxHand.HandInit], with the bytes of the body
      as memory holds them;
    - [request_next] (IV256): for a request at any place in the buffer: it
      is a request on its own octets ([entry_refines]), and the next one
      begins behind its body, in the same terms;
    - [two_exit]: a case of [NgxBody.TwoBody].

    What the premises still say is that two C functions see the same
    memory: docs/iv-vi-d5.md.  No axiom. *)
From Stdlib Require Import ZArith List Lia.
From NginxFV Require SpecBodyEnd SpecJoin.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody.
Import ListNotations.
Local Open Scope Z_scope.

Module SJ := NginxFV.SpecJoin.
Local Abbreviation blen := PL.blen.

Lemma start_in_at W p0 q0 : 0 <= p0 <= blen W ->
  start_in (firstn (Z.to_nat p0) W) (skipn (Z.to_nat p0) W) q0 = St (PLine (SJ.start_cfg W p0)) q0 [] [].
Proof.
  intros B. unfold start_in, SJ.start_cfg. rewrite firstn_skipn. replace (blen (firstn (Z.to_nat p0) W)) with p0; [reflexivity|].
  unfold PL.blen in *. rewrite length_firstn. lia.
Qed.

Definition ExitAt (s0 : cst) (x : SE.kept) : Prop :=
  exists h k, c_ph s0 = PClose h k /\ SJ.ExitRep h k (SE.kp_parsed x) (SE.kp_head x) /\ Q.rq_ch (c_rq s0) <> 1 /\ SE.kp_body x = Q.rq_cl (c_rq s0).

Section Exit.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Local Abbreviation Star := (CStar C V Call Disp PCall KR).

  (** ** From the empty line to the entry of the body (IV-F76)

      Between the two is one call, [ngx_http_process_request_header].  With
      a record that the request's fields give, and an answer NGX_OK, the
      caller goes on with the same buffer and the same position.  The length
      and the chunked flag of the body are the answer's: [PCall] is the
      relation of that function's contract. *)
  Theorem prh_step h k q i o ls tr : Q.Rec q i -> Q.Env C i -> PCall i o -> P.out_ret o = P.NGX_OK ->
    Star (St (PPrh h k) q ls tr) (St (PClose h k) (Q.with_prh q o) ls (tr ++ [CaPrh])) /\
    Q.rq_cl (Q.with_prh q o) = P.out_content_length_n o /\ Q.rq_ch (Q.with_prh q o) = P.out_chunked o.
  Proof. intros A B H R. split; [exact (cstar_one _ _ _ _ _ _ _ _ (SPrhOk _ _ _ _ _ _ h k q i o ls tr A B H R))|]. split; reflexivity. Qed.

  (** There is no other way there. *)
  Theorem prh_only h k q ls tr s h' k' : CStep C V Call Disp PCall KR (St (PPrh h k) q ls tr) s -> c_ph s = PClose h' k' ->
    h' = h /\ k' = k /\ exists i o, Q.Rec q i /\ Q.Env C i /\ PCall i o /\ P.out_ret o = P.NGX_OK /\ c_rq s = Q.with_prh q o.
  Proof. intros St E. inversion St; subst; cbn [c_ph c_rq] in *; try discriminate E. injection E as <- <-. split; [reflexivity|]. split; [reflexivity|]. eauto 10. Qed.

  (** [ExitRep] at the empty line gives [ExitAt] behind the call.  The two
      premises on [o] are the scope (not chunked) and the field that two C
      units see: [content_length_n] at the entry of the body is what the
      header processing answered.  That the call leaves the buffer in memory
      as it was is in [ExitRep]'s being about [kp_parsed x], the bytes at the
      entry of the body. *)
  Theorem prh_exit h k q i o ls tr x : Q.Rec q i -> Q.Env C i -> PCall i o -> P.out_ret o = P.NGX_OK ->
    SJ.ExitRep h k (SE.kp_parsed x) (SE.kp_head x) -> P.out_chunked o <> 1 -> SE.kp_body x = P.out_content_length_n o ->
    exists s0, Star (St (PPrh h k) q ls tr) s0 /\ c_ph s0 = PClose h k /\ ExitAt s0 x.
  Proof.
    intros A B H R X N Cl. destruct (prh_step h k q i o ls tr A B H R) as (St1 & E1 & E2). eexists. split; [exact St1|]. split; [reflexivity|].
    exists h, k. split; [reflexivity|]. split; [exact X|]. split; [exact N|exact Cl].
  Qed.

  (** The end of the request: [W] is what had been read at the empty line. *)
  Definition ended (h : HSC.hcfg) (k r : Z) (s0 : cst) : cst :=
    let n := Z.max 0 (Q.rq_cl (c_rq s0)) in
    St (PEnd (EAcc (HSC.h_w h) (HSC.h_d h + (k + 1) + n) (PL.seg (HSC.hbuf h) (k + 1) (k + 1 + n)))) (with_keep (c_rq s0) r) (c_ls s0) (c_tr s0 ++ [CaClose]).

  Theorem body_inside s0 h k r : c_ph s0 = PClose h k -> Q.rq_ch (c_rq s0) <> 1 -> k + 1 + Z.max 0 (Q.rq_cl (c_rq s0)) <= blen (HSC.hbuf h) ->
    KR (Q.ka_of (c_rq s0)) r -> Star s0 (ended h k r s0).
  Proof.
    intros E N B Kr. destruct s0 as [p q ls tr]. cbn [c_ph c_rq c_ls c_tr] in *. subst p. unfold ended. cbn [c_rq c_ls c_tr]. cbv zeta.
    eapply CS1; [apply SClose; exact Kr|]. unfold body_of. destruct (Z.eqb_spec (Q.rq_ch q) 1) as [X|_]; [contradiction|].
    destruct (Z.ltb_spec (Q.rq_cl q) 0) as [L|L].
    - rewrite Z.max_l by lia. rewrite !Z.add_0_r. unfold PL.seg. rewrite Z.sub_diag. cbn [Z.to_nat firstn]. constructor.
    - rewrite Z.max_r in * by lia. destruct (Z.eq_dec (Q.rq_cl q) 0) as [Z0|Nz].
      + rewrite Z0, !Z.add_0_r. unfold PL.seg. rewrite Z.sub_diag. cbn [Z.to_nat firstn].
        eapply CS1; [apply SLenEnd; reflexivity|]. cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_out]. constructor.
      + eapply CS1; [apply SLen; apply (BSC.LTake _ (Q.rq_cl q)); cbn [BSC.l_rest BSC.l_p]; [lia|exact B]|]. cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out].
        eapply CS1; [apply SLenEnd; cbn [BSC.l_rest]; lia|]. cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_out app]. rewrite Z.add_assoc. constructor.
  Qed.

  (** ** From the record of the C call *)
  Variable BR : SE.kept -> Prop.
  Hypothesis BR_model : forall x, BR x -> SE.kept_ok x.
  Hypothesis BR_in : forall x, BR x -> SE.kept_in x.

  (** The record's two numbers and the caller's. *)
  Lemma exit_nums s0 h k x : BR x -> SJ.ExitRep h k (SE.kp_parsed x) (SE.kp_head x) -> SE.kp_body x = Q.rq_cl (c_rq s0) ->
    0 <= k + 1 /\ k + 1 + Z.max 0 (Q.rq_cl (c_rq s0)) <= blen (HSC.hbuf h).
  Proof.
    intros B X Cl. pose proof (BR_in x B) as I. unfold SE.kept_in in I. destruct X as [_ Ln Ps Lo _]. rewrite Cl in I. unfold PL.blen. rewrite <- Ln. lia.
  Qed.

  Theorem exit_in_place s0 h k x r : BR x -> c_ph s0 = PClose h k -> SJ.ExitRep h k (SE.kp_parsed x) (SE.kp_head x) ->
    Q.rq_ch (c_rq s0) <> 1 -> SE.kp_body x = Q.rq_cl (c_rq s0) -> InPlace BR h k (ended h k r s0) (HSC.h_w h) (SE.kp_hand x).
  Proof.
    intros B E X N Cl. pose proof (SJ.xr_d _ _ _ _ X) as D. exists x. split; [exact B|]. split; [reflexivity|]. split; [exact N|]. split; [exact Cl|]. split; [|reflexivity].
    destruct (exit_nums _ _ _ _ B X Cl) as (K0 & _). rewrite (SJ.exit_rest _ _ _ _ X). unfold HSC.hbuf, head_end. rewrite skipn_skipn. f_equal. lia.
  Qed.

  (** The body is the bytes that memory holds behind the head, and the next
      request gets the bytes behind the body. *)
  Lemma exit_ends s0 h k x : BR x -> SJ.ExitRep h k (SE.kp_parsed x) (SE.kp_head x) -> SE.kp_body x = Q.rq_cl (c_rq s0) ->
    let n := Z.max 0 (Q.rq_cl (c_rq s0)) in
    skipn (Z.to_nat (HSC.h_d h + (k + 1) + n)) (HSC.h_w h) = SH.hd_next (SE.kp_hand x) /\
    PL.seg (HSC.hbuf h) (k + 1) (k + 1 + n) = firstn (Z.to_nat (SE.kp_body x)) (skipn (SE.kp_head x) (SE.kp_parsed x)).
  Proof.
    intros B X Cl n. pose proof (SJ.xr_d _ _ _ _ X) as D. destruct (exit_nums _ _ _ _ B X Cl) as (K0 & _). pose proof (SJ.exit_rest _ _ _ _ X) as Er. destruct (BR_model x B) as [Fo [En _]]. split.
    - rewrite En. unfold SE.found in Fo. rewrite Fo, Nat.add_comm, <- skipn_skipn, Er. unfold HSC.hbuf. rewrite !skipn_skipn. f_equal. unfold n. rewrite <- Cl. lia.
    - rewrite Er. unfold PL.seg. f_equal. unfold n. rewrite <- Cl. lia.
  Qed.

  Theorem exit_hand s0 x r q1 : BR x -> ExitAt s0 x -> KR (Q.ka_of (c_rq s0)) r -> r <> 0 -> InitRep (SH.hd_init (SE.kp_hand x)) q1 ->
    let K := firstn (SH.hd_used (SE.kp_hand x)) (SH.hd_before (SE.kp_hand x)) in
    exists s1 W pos, Star s0 s1 /\ c_ph s1 = PEnd (EAcc W pos (firstn (Z.to_nat (SE.kp_body x)) (skipn (SE.kp_head x) (SE.kp_parsed x)))) /\
      skipn (Z.to_nat pos) W = SH.hd_next (SE.kp_hand x) /\
      HandInit SH.handed K s1 (start_in K (SH.hd_next (SE.kp_hand x)) q1).
  Proof.
    intros B (h & k & E & X & N & Cl) Kr R0 Ir K. destruct (exit_nums _ _ _ _ B X Cl) as (_ & Bd). destruct (exit_ends s0 h k x B X Cl) as [En Eo].
    exists (ended h k r s0), (HSC.h_w h), (HSC.h_d h + (k + 1) + Z.max 0 (Q.rq_cl (c_rq s0))). split; [exact (body_inside _ _ _ _ E N Bd Kr)|].
    split; [unfold ended; cbn [c_ph]; rewrite Eo; reflexivity|]. split; [exact En|]. destruct (BR_model x B) as [_ H].
    do 3 eexists. exists (SE.kp_hand x), q1. split; [reflexivity|]. split; [exact R0|]. split; [exact H|]. split; [|split; [exact Ir|split; reflexivity]].
    unfold NgxHand.Left. rewrite <- (proj1 H). symmetry. exact En.
  Qed.

  (** ** One request, wherever it begins in the buffer (IV256) *)

  (** [K] lies before the request, [w1] is what the buffer holds of it.  The
      request ends; it is, step for step, a request on its own octets, with
      the same result; and the next one begins in the state that this
      theorem begins in, with the fields of a new request. *)
  Theorem request_next K w1 q0 s0 x r q1 : Q.Fresh q0 -> Star (start_in K w1 q0) s0 ->
    BR x -> ExitAt s0 x -> KR (Q.ka_of (c_rq s0)) r -> r <> 0 -> InitRep (SH.hd_init (SE.kp_hand x)) q1 ->
    exists s1 W pos t, Star (start_in K w1 q0) s1 /\ c_ph s1 = PEnd (EAcc W pos (firstn (Z.to_nat (SE.kp_body x)) (skipn (SE.kp_head x) (SE.kp_parsed x)))) /\
      Star (start w1 q0) t /\ srel K s1 t /\
      let K' := firstn (SH.hd_used (SE.kp_hand x)) (SH.hd_before (SE.kp_hand x)) in
      Q.Fresh q1 /\ skipn (Z.to_nat pos) W = SH.hd_next (SE.kp_hand x) /\ ReuseIn K' s1 (start_in K' (skipn (Z.to_nat pos) W) q1).
  Proof.
    intros F St B Ex Kr R0 Ir. destruct (exit_hand s0 x r q1 B Ex Kr R0 Ir) as (s1 & W & pos & Sb & E1 & En & Hi).
    pose proof (cstar_trans _ _ _ _ _ _ _ _ _ St Sb) as St1. destruct (entry_refines K _ _ _ _ _ _ _ _ _ F St1) as (t & St2 & R).
    exists s1, W, pos, t. split; [exact St1|]. split; [exact E1|]. split; [exact St2|]. split; [exact R|]. cbv zeta.
    assert (F1 : Q.Fresh q1) by (apply init_fresh; rewrite <- (proj2 (proj2 (BR_model x B))); exact Ir).
    split; [exact F1|]. split; [exact En|]. destruct Hi as (W2 & p2 & o2 & h2 & q2 & E2 & Kp & _).
    exists W, pos, (firstn (Z.to_nat (SE.kp_body x)) (skipn (SE.kp_head x) (SE.kp_parsed x))), q1. split; [exact E1|]. split; [exact Kp|]. split; [|reflexivity].
    unfold Zeroed. destruct F1. constructor; try assumption; reflexivity.
  Qed.

  (** ** Two requests (IV249 without [InPlace]) *)
  Variable IR : SI.req_init -> Prop.
  Hypothesis IR_model : forall i, IR i -> i = SI.new_request.
  Variable CR : SE.copied -> Prop.

  (** [s0]: the first request behind its header processing; [x]: the calls
      that end its body and hand on; [z1]: what the connection brings after
      the first buffer. *)
  Definition TwoExit (x : SE.kept) (w : list Z) (s0 s2 : cst) : Prop :=
    let hd := SE.kp_hand x in let K := firstn (SH.hd_used hd) (SH.hd_before hd) in
    exists w1 i1 q1 r q2 z1 z2, IR i1 /\ InitRep i1 q1 /\ Star (start w1 q1) s0 /\ BR x /\ ExitAt s0 x /\ KR (Q.ka_of (c_rq s0)) r /\ r <> 0 /\
      InitRep (SH.hd_init hd) q2 /\ Star (start_in K (SH.hd_next hd) q2) s2 /\ w = got (c_ph s0) ++ z1 /\ K ++ SH.hd_next hd ++ z1 = got (c_ph s2) ++ z2.

  Theorem two_exit x w s0 s2 : TwoExit x w s0 s2 -> exists s1, Star s0 s1 /\
    TwoBody IR BR CR C V Call Disp PCall KR (firstn (SH.hd_used (SE.kp_hand x)) (SH.hd_before (SE.kp_hand x))) w s1 s2.
  Proof.
    intros (w1 & i1 & q1 & r & q2 & z1 & z2 & I1 & R1 & St & B & (h & k & E & X & N & Cl) & Kr & R0 & R2 & St2 & Ew & Er).
    destruct (exit_nums _ _ _ _ B X Cl) as (_ & Bd). destruct (exit_ends s0 h k x B X Cl) as [En _]. pose proof (body_inside _ _ _ _ E N Bd Kr) as Sb.
    exists (ended h k r s0). split; [exact Sb|]. rewrite E in Ew. cbn [got] in Ew.
    exists w1, i1, q1, s0. eexists. exists (HSC.h_w h), (HSC.h_d h + (k + 1) + Z.max 0 (Q.rq_cl (c_rq s0))). eexists. exists z1, z2.
    split; [exact I1|]. split; [exact R1|]. split; [exact St|]. split; [reflexivity|]. split.
    { exists h, k. do 3 eexists. exists (SE.kp_hand x), q2. split; [exact E|]. split; [exact Sb|]. split; [reflexivity|]. split; [exact R0|].
      split; [left; exact (exit_in_place _ _ _ _ _ B E X N Cl)|]. split; [exact R2|]. split; reflexivity. }
    split; [exact St2|]. split; [exact Ew|]. rewrite <- Er, Ew. f_equal. rewrite skipn_app, En. f_equal.
    pose proof (exit_nums _ _ _ _ B X Cl) as [K0 _]. pose proof (SJ.xr_d _ _ _ _ X) as Hd. unfold PL.blen, HSC.hbuf in *. rewrite length_skipn in Bd.
    replace (_ - _)%nat with 0%nat by lia. reflexivity.
  Qed.
End Exit.
