(** * IV228, IV229: the next request's fields, from what the C function returns

    [NgxEntry.ReuseIn] asks that the fields of the next request are the
    initial ones ([NgxEntry.Zeroed]).  Here that is a consequence:

    - [InitRep i q]: the model's fields [q] are those that the record [i]
      of [SpecRequestInit] gives; [init_fresh], [rep_fresh]: at
      [new_request] they are exactly [Fresh];
    - [ReuseInit IR K s s']: as [ReuseIn], with the fields given by a
      record that [IR] allows.  [IR] is a parameter:  [CreateRun.InitRun]
      of the unit ngx_http_create_request-proof, "some call of
      [ngx_http_create_request] returned a request that reads [i]";
    - [reuse_init], [two_init]: with the contract of that unit
      ([CreateRun.init_model]: [IR i] only for [new_request]) this is a case
      of [ReuseIn] and of [TwoIn].

    The unit is compiled by the VST toolchain, this file by dune; they meet
    at the record and at the statement of the contract, as the other
    contracts of nginx's functions do.  No axiom. *)
From Stdlib Require Import String ZArith List Lia.
From NginxFV Require SpecRequestInit.
From FvNgxBridge Require Import IVNgxCaller.
From IVLife Require Import NgxLife NgxReuse NgxEntry.
Import ListNotations.
Local Open Scope Z_scope.

Module SI := NginxFV.SpecRequestInit.

(** No header pointer is set: no line is stored.  ([SemLink.new_state]
    says the same of the memory: with the fields NULL and
    [connection_type] 0 it is the state [hst0].) *)
Record InitRep (i : SI.req_init) (q : Q.req) : Prop := mkInitRep {
  ir_srv : Q.rq_srv q = SI.ri_server_len i;
  ir_hin : (forall f, In f SI.header_names -> ~ In f (SI.ri_set i)) -> Q.rq_hin q = S.mkHst (fun _ => []) (SI.ri_ctype i) [];
  ir_cl : Q.rq_cl q = SI.ri_clen i;
  ir_ch : Q.rq_ch q = SI.ri_chunked i;
  ir_ka : Q.rq_ka q = SI.ri_ka_n i;
  ir_keep : Q.rq_keep q = SI.ri_keepalive i }.

Theorem init_fresh q : InitRep SI.new_request q -> Q.Fresh q.
Proof. intros [E1 E2 E3 E4 E5 E6]. split; try assumption. apply E2. intros f _ []. Qed.
Lemma rep_fresh q : Q.Fresh q -> InitRep SI.new_request q.
Proof. intros [E1 E2 E3 E4 E5 E6]. split; try assumption. intros _. exact E1. Qed.
Lemma fresh_zeroed q : Q.Fresh q -> Zeroed q.
Proof. intros [E1 E2 E3 E4 E5 E6]. split; try assumption. reflexivity. Qed.

Section Init.
  Variable IR : SI.req_init -> Prop.

  Definition ReuseInit (K : list Z) (s s' : cst) : Prop :=
    exists W pos out i q0, c_ph s = PEnd (EAcc W pos out) /\ Q.rq_keep (c_rq s) <> 0 /\ IR i /\ InitRep i q0 /\
      s' = start_in K (skipn (Z.to_nat pos) W) q0.

  (** The contract of [ngx_http_create_request]. *)
  Hypothesis IR_model : forall i, IR i -> i = SI.new_request.

  Theorem reuse_init K s s' : ReuseInit K s s' -> ReuseIn K s s'.
  Proof.
    intros (W & pos & out & i & q0 & E & N & I & R & ->). rewrite (IR_model i I) in R.
    exists W, pos, out, q0. split; [exact E|]. split; [exact N|]. split; [exact (fresh_zeroed _ (init_fresh _ R))|reflexivity].
  Qed.

  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Local Abbreviation Star := (CStar C V Call Disp PCall KR).

  (** [NgxEntry.TwoIn], with the fields of both requests given by the C
      function. *)
  Definition TwoInit (K w : list Z) (s1 s2 : cst) : Prop :=
    exists w1 i1 q1 s' W pos out z1 z2, IR i1 /\ InitRep i1 q1 /\ Star (start w1 q1) s1 /\ c_ph s1 = PEnd (EAcc W pos out) /\ ReuseInit K s1 s' /\ Star s' s2 /\
      w = W ++ z1 /\ K ++ skipn (Z.to_nat pos) w = got (c_ph s2) ++ z2.

  Theorem two_init K w s1 s2 : TwoInit K w s1 s2 -> TwoIn C V Call Disp PCall KR K w s1 s2.
  Proof.
    intros (w1 & i1 & q1 & s' & W & pos & out & z1 & z2 & I1 & R1 & St1 & E & Re & St2 & Ew & Er). rewrite (IR_model i1 I1) in R1.
    exists w1, q1, s', W, pos, out, z1, z2. split; [exact (init_fresh _ R1)|]. split; [exact St1|]. split; [exact E|]. split; [exact (reuse_init _ _ _ Re)|]. auto.
  Qed.
End Init.
