(** * IV249: the bytes behind a body, without [NgxHand.Left]

    [NgxHand.HandInit] assumes [Left]: when [ngx_http_set_keepalive] is
    called, the buffer holds, behind [pos], what the first request has not
    consumed.  Here that is a consequence of C theorems, for two ways in
    which a body ends.

    - [BR] and [CR] are parameters: [BodyModel.KeptRun] and
      [BodyModel.CopiedRun] of the unit ngx_http_create_request-proof;
      their contracts are [BodyModel.kept_model] and
      [BodyModel.copied_model];
    - [InPlace]: no body or a body with a length, ended by
      [ngx_http_discard_request_body] in the buffer of the header.  What
      remains to be shown is of the header parser: at the empty line, the
      buffer behind [pos] holds what was read behind the empty line; and
      that nothing more was read from the connection since;
    - [Copied]: the body was read into a buffer of its own.  What remains is
      of the body reader: its two buffers hold, behind the body, what was
      read behind it;
    - [close_pos]: between the empty line and the end of the request, the
      semantics moves the position by the body's length;
    - [body_left], [body_hand]: so [Left], and a case of
      [NgxHand.HandInit];
    - [two_body]: a case of [NgxHand.TwoHand].

    No axiom. *)
From Stdlib Require Import ZArith List Lia.
From NginxFV Require SpecBodyEnd.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand.
Import ListNotations.
Local Open Scope Z_scope.

Module SE := NginxFV.SpecBodyEnd.
Local Abbreviation blen := PL.blen.

Section Body.
  Variable IR : SI.req_init -> Prop.
  Hypothesis IR_model : forall i, IR i -> i = SI.new_request.
  Variable BR : SE.kept -> Prop.
  Hypothesis BR_model : forall x, BR x -> SE.kept_ok x.
  Variable CR : SE.copied -> Prop.
  Hypothesis CR_model : forall x, CR x -> SE.copied_ok x.

  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Local Abbreviation Step := (CStep C V Call Disp PCall KR).
  Local Abbreviation Star := (CStar C V Call Disp PCall KR).
  Local Abbreviation At := (IVNgxCallerRun.At C V Call Disp PCall KR).

  (** The stream position behind the empty line. *)
  Definition head_end (h : HSC.hcfg) (k : Z) : Z := HSC.h_d h + (k + 1).

  Definition Ended (h : HSC.hcfg) (k : Z) (s : cst) : Prop :=
    let n := Q.rq_cl (c_rq s) in
    match c_ph s with
    | PClose h' k' => h' = h /\ k' = k
    | PLen c => LenAt [] (head_end h k) n c /\ 0 <= n
    | PChunk _ => Q.rq_ch (c_rq s) = 1
    | PEnd (EAcc _ pos _) => Q.rq_ch (c_rq s) = 1 \/ pos = head_end h k + Z.max 0 n
    | PEnd _ => True
    | _ => False
    end.

  Lemma ended_step h k s s' : HI h -> 0 <= k + 1 <= blen (HSC.hbuf h) -> Ended h k s -> Step s s' -> Ended h k s'.
  Proof.
    intros I Ek J X. assert (D : 0 <= HSC.h_d h <= blen (HSC.h_w h)) by apply I. unfold Ended in *.
    destruct X; cbn [c_ph c_rq] in *; try contradiction.
    - destruct J as [-> ->]. unfold body_of, with_keep. cbn [Q.rq_cl Q.rq_ch]. destruct (Z.eqb_spec (Q.rq_ch q) 1) as [E|N]; [exact E|]. destruct (Z.ltb_spec (Q.rq_cl q) 0) as [L|L].
      + right. unfold head_end. lia.
      + split; [|exact L]. split; [split; [exact D|exact Ek]|]. unfold head_end. cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out]. split; [lia|]. split; [exact L|]. split; [lia|]. unfold PL.seg. rewrite Z.sub_diag. reflexivity.
    - destruct J as [J L]. split; [|exact L]. eapply len_step; [|exact J|eassumption]. unfold head_end. lia.
    - destruct J as [(_ & _ & _ & E & _) L]. right. lia.
    - exact J.
    - left. exact J.
    - exact Logic.I.
    - exact Logic.I.
  Qed.

  Lemma ended_star h k s s' : HI h -> 0 <= k + 1 <= blen (HSC.hbuf h) -> Star s s' -> Ended h k s -> Ended h k s'.
  Proof. intros I Ek. induction 1 as [s|s s1 s2 X _ IH]; intros J; [exact J|exact (IH (ended_step _ _ _ _ I Ek J X))]. Qed.

  Theorem close_pos s0 s h k W pos out : At s0 -> c_ph s0 = PClose h k -> Star s0 s -> c_ph s = PEnd (EAcc W pos out) -> Q.rq_ch (c_rq s) <> 1 ->
    pos = head_end h k + Z.max 0 (Q.rq_cl (c_rq s)).
  Proof.
    intros A E0 Sr E N. destruct s0 as [p q ls tr]. cbn [c_ph] in E0. subst p. destruct A as (Hd & _). destruct (headed_in _ _ _ _ _ _ _ _ _ Hd) as (I & Ek).
    assert (J' : Ended h k s) by (apply (ended_star h k _ _ I Ek Sr); split; reflexivity).
    unfold Ended in J'. rewrite E in J'. destruct J' as [J'|J']; [contradiction|exact J'].
  Qed.

  (** ** The two ways *)

  Definition InPlace (h : HSC.hcfg) (k : Z) (s : cst) (W : list Z) (hd : SH.handoff) : Prop :=
    exists x, BR x /\ SE.kp_hand x = hd /\ Q.rq_ch (c_rq s) <> 1 /\ SE.kp_body x = Q.rq_cl (c_rq s) /\
      skipn (SE.kp_head x) (SE.kp_parsed x) = skipn (Z.to_nat (head_end h k)) (HSC.h_w h) /\ W = HSC.h_w h.
  Definition Copied (W : list Z) (pos : Z) (hd : SH.handoff) : Prop :=
    exists x, CR x /\ SE.cp_hand x = hd /\ SE.cp_unread x ++ SE.cp_extra x = skipn (Z.to_nat pos) W.

  (** From the empty line of one request, at [s0], over its end, at [s], to
      the start of the next. *)
  Definition BodyInit (K : list Z) (s0 s s' : cst) : Prop :=
    exists h k W pos out hd q0, c_ph s0 = PClose h k /\ Star s0 s /\ c_ph s = PEnd (EAcc W pos out) /\ Q.rq_keep (c_rq s) <> 0 /\
      (InPlace h k s W hd \/ Copied W pos hd) /\ InitRep (SH.hd_init hd) q0 /\ K = firstn (SH.hd_used hd) (SH.hd_before hd) /\ s' = start_in K (SH.hd_next hd) q0.

  Theorem body_left s0 s h k W pos out hd : At s0 -> c_ph s0 = PClose h k -> Star s0 s -> c_ph s = PEnd (EAcc W pos out) ->
    InPlace h k s W hd \/ Copied W pos hd -> NgxHand.Left W pos hd /\ SH.handed hd.
  Proof.
    intros A E0 St E [(x & B & <- & N & Cl & Fr & ->)|(x & B & <- & Fr)]; unfold NgxHand.Left.
    - destruct (BR_model x B) as [Eb H]. split; [|exact H]. unfold SE.found in Eb. rewrite Eb, Nat.add_comm, <- skipn_skipn, Fr, skipn_skipn.
      pose proof (close_pos _ _ _ _ _ _ _ A E0 St E N) as ->. rewrite Cl. f_equal.
      destruct s0 as [p q ls tr]. cbn [c_ph] in E0. subst p. destruct A as (Hd & _). destruct (headed_in _ _ _ _ _ _ _ _ _ Hd) as ((D & _) & Ek). unfold head_end. lia.
    - destruct (CR_model x B) as [Eb H]. split; [|exact H]. unfold SE.found in Eb. rewrite Eb. exact Fr.
  Qed.

  Theorem body_hand K s0 s s' : At s0 -> BodyInit K s0 s s' -> NgxHand.HandInit SH.handed K s s'.
  Proof.
    intros A (h & k & W & pos & out & hd & q0 & E0 & St & E & Kp & Way & R & EK & Es). destruct (body_left _ _ _ _ _ _ _ _ A E0 St E Way) as [L H].
    exists W, pos, out, hd, q0. auto 10.
  Qed.

  (** [NgxHand.TwoHand], with the first request's body followed too. *)
  Definition TwoBody (K w : list Z) (s1 s2 : cst) : Prop :=
    exists w1 i1 q1 s0 s' W pos out z1 z2, IR i1 /\ InitRep i1 q1 /\ Star (start w1 q1) s0 /\ c_ph s1 = PEnd (EAcc W pos out) /\ BodyInit K s0 s1 s' /\ Star s' s2 /\
      w = W ++ z1 /\ K ++ skipn (Z.to_nat pos) w = got (c_ph s2) ++ z2.

  Theorem two_body K w s1 s2 : TwoBody K w s1 s2 -> TwoHand IR SH.handed C V Call Disp PCall KR K w s1 s2.
  Proof.
    intros (w1 & i1 & q1 & s0 & s' & W & pos & out & z1 & z2 & I1 & R1 & St0 & E & B & St2 & Ew & Er).
    assert (A : At s0). { apply (at_star _ _ _ _ _ _ _ _ St0), at_start. apply init_fresh. rewrite <- (IR_model _ I1). exact R1. }
    exists w1, i1, q1, s', W, pos, out, z1, z2. split; [exact I1|]. split; [exact R1|]. split.
    { destruct B as (h & k & W' & pos' & out' & hd & q0 & _ & St & _). exact (cstar_trans _ _ _ _ _ _ _ _ _ St0 St). }
    split; [exact E|]. split; [exact (body_hand _ _ _ _ A B)|]. auto.
  Qed.
End Body.
