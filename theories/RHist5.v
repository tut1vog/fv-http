(** * SD-II-R-V (R125–R127): PH-23 from its historical representation to the unified verdict

    The review asked for at least one historical unit carried the whole
    way: from the event representation that SD-II-L fixed for the
    registered facts to the violation of the unified candidate, with the
    boundary fact kept apart from the F-026 consequence.

    - The historical representation is SD-II-L's ([SLHist]):
      [F_h x] = [SLHist.TwoInOne (x_cw x) (x_sr x)] on a joint execution
      [x : H1Joint.jexec], the front end's writes and the back end's
      reads (F-025, F-110: one request became two), with the
      representation convention [M_h] = [H1Joint.WF x].
    - The map to the observation is [Rep]: the upstream observation's
      writer wrote [x_cw x] and its reader read [x_sr x].  Only the
      request side of [x] is used; the boundary fact needs no response.
    - [ph23_viol5], [ph23_violv]: for every well-formed observation of the
      fifth round (and of its response layer) whose upstream connection
      represents such an [x], the verdict is Viol.  No premise mentions a
      client connection, a relay or a response: the boundary fact alone
      gives the violation.
    - [ph23_inhabited]: SD-II-L's premise, the representation and the
      well-formedness hold together on one observation; the implication
      is not vacuous.
    - The F-026 consequence is a separate statement on one concrete
      execution ([ph23_consequence], from [RHop3Ex.t_f026]): both client
      connections are consistent on their own, so the violation shows only
      on the upstream connection.  It is a consequence, not a premise.

    The audited external basis stays what SD-II-L declared: that the
    representation is faithful to the sources is not proved. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import RHccI RHop4 RResolve RHop5 RResp5.
From FvHttp Require SLHist H1Joint RHop3 RHccIEx RHop2Ex RHop3Ex.
Import ListNotations.

Section Hist.
  Context {V : Type}.

  Definition Rep (x : H1Joint.jexec) (o : @iobs V) : Prop :=
    (exists w, iw o = Some w /\ map fst w = H1Joint.x_cw x) /\ map fst (ir o) = H1Joint.x_sr x.

  Lemma hccix_hcci' ok (o : @iobs V) xs : HCCIx ok o xs -> HCCI ok o.
  Proof. intros (H & Vh & W & R & _). exists H. split; [exact Vh|split; [exact W|exact R]]. Qed.

  Theorem ph23_hcci ok x (o : @iobs V) : Rep x o -> SLHist.TwoInOne (H1Joint.x_cw x) (H1Joint.x_sr x) -> ~ HCCI ok o.
  Proof.
    intros ((w & Ew & Mw) & Mr) F S. apply (RHop3.hcci_no_two_in_one ok o w Ew S). rewrite Mw, Mr. exact F.
  Qed.

  (** The 408 exception does not help: it changes only the writer's
      records, not the reads. *)
  Theorem ph23_hccixr ok x (o : @iobs V) xs rend rst : Rep x o -> SLHist.TwoInOne (H1Joint.x_cw x) (H1Joint.x_sr x) ->
    ~ HCCIxR ok o xs rend rst.
  Proof.
    intros Rp F [X|(c & i & s & _ & X & _)].
    - exact (ph23_hcci ok x o Rp F (hccix_hcci' ok o xs X)).
    - apply (ph23_hcci ok x (strip o c)); [exact Rp|exact F|exact (hccix_hcci' ok _ xs X)].
  Qed.

  (** PH-01 (F-007), SD-II-L's other request fact: a read starting inside
      a write. *)
  Theorem ph01_hccixr ok x (o : @iobs V) xs rend rst : Rep x o -> SLHist.StartInside (H1Joint.x_cw x) (H1Joint.x_sr x) ->
    ~ HCCIxR ok o xs rend rst.
  Proof.
    intros ((w & Ew & Mw) & Mr) F [X|(c & i & s & _ & X & _)].
    - apply (RHop3.hcci_no_start_inside ok o w Ew (hccix_hcci' ok o xs X)). rewrite Mw, Mr. exact F.
    - apply (RHop3.hcci_no_start_inside ok (strip o c) w Ew (hccix_hcci' ok _ xs X)). cbn. rewrite Mw, Mr. exact F.
  Qed.

  Context (ok1 ok2 fwdok : V -> V -> Prop).

  Theorem ph01_viol5 e x : WF5 e -> Rep x (up (h4 e)) -> SLHist.StartInside (H1Joint.x_cw x) (H1Joint.x_sr x) -> Viol5 ok1 ok2 fwdok e.
  Proof. intros W Rp F. split; [exact W|intros (_ & U & _)]. exact (ph01_hccixr ok2 x _ _ _ _ Rp F U). Qed.

  Theorem ph23_viol5 e x : WF5 e -> Rep x (up (h4 e)) -> SLHist.TwoInOne (H1Joint.x_cw x) (H1Joint.x_sr x) -> Viol5 ok1 ok2 fwdok e.
  Proof. intros W Rp F. split; [exact W|intros (_ & U & _)]. exact (ph23_hccixr ok2 x _ _ _ _ Rp F U). Qed.

  Theorem ph23_violv {R} (rok rfwd : R -> R -> Prop) mV mR mC (e : @rhop V R) x : WFV mV mR mC e -> Rep x (up (hx e)) ->
    SLHist.TwoInOne (H1Joint.x_cw x) (H1Joint.x_sr x) -> ViolV ok1 ok2 fwdok rok rfwd mV mR mC e.
  Proof.
    intros W Rp F. apply (viol5_violv _ _ _ _ _ _ _ _ _ W). exact (ph23_viol5 (h5 e) x (proj1 W) Rp F).
  Qed.
End Hist.

(** ** Not vacuous *)
Definition x23 : H1Joint.jexec :=
  H1Joint.JExec [(0, 8); (8, 12)] [(0, 4); (4, 8); (8, 12)] [0; 1; 2] [true; true; true]
    [(0, 5); (5, 10); (10, 15)] [(0, 5); (5, 10)] [true; true].

Definition e23 : @hop5 RHccIEx.fv := lift (Hop4 [] RHop2Ex.up23 [] [] [] [] [] [] [] false false []).

Theorem ph23_inhabited :
  H1Joint.WF x23 /\ SLHist.TwoInOne (H1Joint.x_cw x23) (H1Joint.x_sr x23) /\ Rep x23 (up (h4 e23)) /\ WF5 e23.
Proof.
  split; [repeat split|split; [exists 0, 0, 1; vm_compute; lia|split]].
  - split; [eexists; split; reflexivity|reflexivity].
  - apply lift_wf. split; [intros c o xs N; destruct c; discriminate N|split; [split; [RHccIEx.obswf|constructor]|]].
    split; [intros E; discriminate E|split; [intros E; discriminate E|]].
    split; [intros a k []|split; [intros k []|split; [intros a m k n []|]]].
    split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros y s1 s2 []|intros a []]]]].
Qed.

Theorem ph23_verdict : Viol5 eq eq eq e23.
Proof. destruct ph23_inhabited as (_ & F & Rp & W). exact (ph23_viol5 eq eq eq e23 x23 W Rp F). Qed.

Definition x01 : H1Joint.jexec :=
  H1Joint.JExec [(0, 4); (4, 6)] [(0, 2); (2, 6)] [0; 1] [true; true] [(0, 1); (1, 2)] [(0, 1); (1, 2)] [true; true].

Definition up01 : @iobs RHccIEx.fv :=
  IObs (Some [((0, 4), RHccIEx.va); ((4, 6), RHccIEx.va)]) [((0, 2), RHccIEx.va); ((2, 6), RHccIEx.va)] None [] [].

Definition e01 : @hop5 RHccIEx.fv := lift (Hop4 [] up01 [] [] [] [] [] [] [] false false []).

Theorem ph01_inhabited :
  H1Joint.WF x01 /\ SLHist.StartInside (H1Joint.x_cw x01) (H1Joint.x_sr x01) /\ Rep x01 (up (h4 e01)) /\ WF5 e01 /\ Viol5 eq eq eq e01.
Proof.
  assert (W : WF5 e01).
  { apply lift_wf. split; [intros c o xs N; destruct c; discriminate N|split; [split; [RHccIEx.obswf|constructor]|]].
    split; [intros E; discriminate E|split; [intros E; discriminate E|]].
    split; [intros a k []|split; [intros k []|split; [intros a m k n []|]]].
    split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros y s1 s2 []|intros a []]]]]. }
  assert (F : SLHist.StartInside (H1Joint.x_cw x01) (H1Joint.x_sr x01)) by (exists 1, 0; cbn; lia).
  assert (Rp : Rep x01 (up (h4 e01))) by (split; [eexists; split; reflexivity|reflexivity]).
  split; [repeat split|split; [exact F|split; [exact Rp|split; [exact W|exact (ph01_viol5 eq eq eq e01 x01 W Rp F)]]]].
Qed.

(** ** The F-026 consequence, apart *)
Theorem ph23_consequence : XSafe eq RHop3Ex.u0 [] /\
  RHop3.Viol3 eq eq eq (RHop3.Hop3 [(RHop3Ex.u0, []); (RHop3Ex.u0, [])] RHop3Ex.up23 [] RHop3Ex.f2 [] RHop3Ex.f2 [] true true).
Proof. exact RHop3Ex.t_f026. Qed.
