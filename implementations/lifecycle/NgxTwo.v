(** * IV261-IV265: an execution of two requests, and what is assumed of it

    The parts that IV-VI-D1 to IV-VI-D5 proved, put together for two
    requests on one connection.

    - [exec]: the states of one execution.  The first request begins behind
      any octets [e_k0] of the buffer; [e_s0] is at the entry of its body,
      [e_s1] at its end; the second begins behind [e_k], on [e_r];
    - [TwoExec w e] (IV261): [e] is a pair of given runs of the caller on
      the connection's octets [w], both accepted.  Nothing in it is about C;
    - [Continuous] (IV-F79): the first run reads nothing while it ends its body;
    - [TwoRepr] (IV262): what the records of the C calls have to do with the
      states of [e].  These are premises, one field each;
    - [kept_answer], [kept_keep]: from the entry of the body to the end, the
      caller asks once whether to keep the connection, and the answer
      stays: so the premise that it answered is read off [e];
    - [request_here] (IV264, IV265): from the same [e_s0] there is a run that
      ends the request without another read, and behind it the buffer that
      keepalive hands on is the start of the next request
      ([NgxEntry.ReuseIn]).

    NgxTwoHS.v has the theorem about every such [e].  No HTTP theory is
    loaded here.  No axiom. *)
From Stdlib Require Import ZArith List Lia.
From NginxFV Require SpecBodyEnd SpecJoin.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit.
Import ListNotations.
Local Open Scope Z_scope.

Record exec : Type := mkExec {
  e_k0 : list Z; e_w1 : list Z; e_q1 : Q.req;   (* consumed before; read so far; the first request's fields *)
  e_s0 : cst;                                   (* behind the header processing *)
  e_s1 : cst;                                   (* the first request's end *)
  e_k : list Z; e_r : list Z; e_q2 : Q.req;     (* the same three for the second *)
  e_s2 : cst }.

Section Two.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Local Abbreviation Step := (CStep C V Call Disp PCall KR).
  Local Abbreviation Star := (CStar C V Call Disp PCall KR).

  Definition accepted (s : cst) : Prop := exists W pos out, c_ph s = PEnd (EAcc W pos out).

  (** The last field: what the second run reads from the connection are the
      octets behind those received up to [e_s0].  It says nothing of [e_r],
      nor of where the first request ends: that the second begins there is
      proved from [TwoRepr].  If the first run reads on while it ends its
      body, these octets and those of the second run are at the same place
      of [w]: the premise is then true of no real connection, but it is not
      excluded here.  [Continuous] excludes it. *)
  Record TwoExec (w : list Z) (e : exec) : Prop := mkTwoExec {
    te_head : Star (start_in (e_k0 e) (e_w1 e) (e_q1 e)) (e_s0 e);
    te_entry : exists h k, c_ph (e_s0 e) = PClose h k;
    te_body : Star (e_s0 e) (e_s1 e);
    te_acc1 : accepted (e_s1 e);
    te_keep : Q.rq_keep (c_rq (e_s1 e)) <> 0;
    te_next : Star (start_in (e_k e) (e_r e) (e_q2 e)) (e_s2 e);
    te_acc2 : accepted (e_s2 e);
    te_in1 : exists z, e_k0 e ++ w = got (c_ph (e_s1 e)) ++ z;
    te_in2 : forall d, got (c_ph (e_s2 e)) = e_k e ++ e_r e ++ d -> exists z, e_k0 e ++ w = got (c_ph (e_s0 e)) ++ d ++ z }.

  (** The first run reads nothing behind the entry of its body.  The two runs
      are then the two halves of one reading of the connection
      ([NgxTwoHS.ngx_two_requests_continuous]). *)
  Definition Continuous (e : exec) : Prop := got (c_ph (e_s1 e)) = got (c_ph (e_s0 e)).

  (** [IR], [BR]: the relations of [ngx_http_create_request] and of the two
      calls that end the body and hand on.  [x]: the record of the latter. *)
  Record TwoRepr (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (x : SE.kept) (e : exec) : Prop := mkTwoRepr {
    tr_new : exists i, IR i /\ InitRep i (e_q1 e);
    tr_call : BR x;
    tr_exit : ExitAt (e_s0 e) x;
    tr_used : e_k e = firstn (SH.hd_used (SE.kp_hand x)) (SH.hd_before (SE.kp_hand x));
    tr_rest : e_r e = SH.hd_next (SE.kp_hand x);
    tr_next : InitRep (SH.hd_init (SE.kp_hand x)) (e_q2 e) }.

  (** ** The answer to keep the connection *)
  Definition in_body (r : Z) (s : cst) : Prop :=
    Q.rq_keep (c_rq s) = r /\ match c_ph s with PLen _ | PChunk _ | PEnd _ => True | _ => False end.
  Lemma in_body_step r s s' : in_body r s -> Step s s' -> in_body r s'.
  Proof. intros [E Ph] X. destruct X; cbn [c_rq c_ph] in *; try contradiction; split; try exact E; exact Logic.I. Qed.
  Lemma in_body_star r s s' : Star s s' -> in_body r s -> in_body r s'.
  Proof. induction 1 as [s|s s1 s2 X _ IH]; intros I; [exact I|exact (IH (in_body_step _ _ _ I X))]. Qed.

  Theorem kept_answer s0 s h k : c_ph s0 = PClose h k -> Star s0 s -> accepted s -> KR (Q.ka_of (c_rq s0)) (Q.rq_keep (c_rq s)).
  Proof.
    intros E Sr (W & pos & out & A). destruct Sr as [s|s s1 s2 X Sr]; [rewrite E in A; discriminate A|].
    destruct X; cbn [c_ph c_rq] in *; try discriminate E.
    - assert (I : in_body r (St (body_of q h0 k0) (with_keep q r) ls (tr ++ [CaClose]))).
      { split; [reflexivity|]. cbn [c_ph]. unfold body_of. destruct (_ =? 1); [exact Logic.I|]. destruct (_ <? 0); exact Logic.I. }
      rewrite (proj1 (in_body_star _ _ _ Sr I)). exact H.
    - exfalso. inversion Sr as [s E1 E2|s s1 s3 X _]; subst; [cbn [c_ph] in A; discriminate A|]. exact (end_stuck _ _ _ _ _ _ _ _ _ _ _ X).
  Qed.

  (** ** The first request, to the start of the second *)
  Variable BR : SE.kept -> Prop.
  Hypothesis BR_model : forall x, BR x -> SE.kept_ok x.
  Hypothesis BR_in : forall x, BR x -> SE.kept_in x.

  Theorem request_here K w1 q0 s0 x r q1 : Q.Fresh q0 -> Star (start_in K w1 q0) s0 ->
    BR x -> ExitAt s0 x -> KR (Q.ka_of (c_rq s0)) r -> r <> 0 -> InitRep (SH.hd_init (SE.kp_hand x)) q1 ->
    exists t W' pos' out, Star (start w1 q0) t /\ c_ph t = PEnd (EAcc W' pos' out) /\ got (c_ph s0) = K ++ W' /\
      skipn (Z.to_nat pos') W' = SH.hd_next (SE.kp_hand x) /\ 0 <= pos' <= PL.blen W' /\
      ReuseIn (firstn (SH.hd_used (SE.kp_hand x)) (SH.hd_before (SE.kp_hand x))) t
        (start_in (firstn (SH.hd_used (SE.kp_hand x)) (SH.hd_before (SE.kp_hand x))) (SH.hd_next (SE.kp_hand x)) q1).
  Proof.
    intros F St B (h & k & E & X & N & Cl) Kr R0 Ir.
    destruct (exit_nums BR BR_in _ _ _ _ B X Cl) as (K0 & Bd). destruct (exit_ends BR BR_model BR_in s0 h k x B X Cl) as [En _].
    pose proof (body_inside C V Call Disp PCall KR _ _ _ _ E N Bd Kr) as Sb. pose proof (cstar_trans _ _ _ _ _ _ _ _ _ St Sb) as St1.
    destruct (entry_refines K _ _ _ _ _ _ _ _ _ F St1) as (t & St2 & R). pose proof (sr_ph _ _ _ R) as Ph. pose proof (sr_rq _ _ _ R) as Rq.
    unfold ended in Ph, Rq. cbn [c_ph c_rq] in Ph, Rq. destruct (c_ph t) as [| | | | | | |et] eqn:Et; try contradiction Ph. cbn [prel] in Ph.
    destruct et as [| | | | | | |W' pos' out|]; try discriminate Ph. injection Ph as EW Ep Eo.
    destruct (accept_parts C V Call Disp PCall KR W' t W' pos' out ltac:(exists w1, q0; split; [exact F|]; split; [exact St2|]; exists []; rewrite Et, app_nil_r; reflexivity) Et)
      as (hd & bd & lat & z & EW1 & _ & _ & Pp & Lp & _).
    assert (Sk : skipn (Z.to_nat pos') W' = SH.hd_next (SE.kp_hand x)).
    { rewrite <- En, Ep, EW. unfold PL.blen. symmetry. replace (Z.to_nat (Z.of_nat (length K) + pos')) with (length K + Z.to_nat pos')%nat by lia. rewrite skipn_app, skipn_all2 by lia. cbn [app]. f_equal. lia. }
    exists t, W', pos', out. split; [exact St2|]. split; [exact Et|]. split; [rewrite E; cbn [got]; exact EW|]. split; [exact Sk|].
    split; [apply (f_equal (@length Z)) in EW1; rewrite !length_app in EW1; unfold PL.blen in *; rewrite length_app in Lp; lia|].
    exists W', pos', out, q1. split; [exact Et|]. split; [destruct Rq as (_ & _ & _ & _ & _ & _ & _ & Kq); rewrite Kq; exact R0|].
    split; [|rewrite Sk; reflexivity]. apply fresh_zeroed, init_fresh. rewrite <- (proj2 (proj2 (BR_model x B))). exact Ir.
  Qed.
End Two.
