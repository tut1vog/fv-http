(** * SAT07: the request-line call of the end-to-end theorem is satisfiable

    [Link.rl_call] shows the pure part ([Link.rl_pre], the PROP of the
    contract) of [ngx_http_parse_request_line]'s precondition at the call
    the composed theorem uses: the C buffer [cbytes x], [cap = |s| + 1],
    [pos = 0], the fresh request.  [Joint.nginx_c_sat] takes it on the
    decision's buffer [xw].  This file adds the rest of the precondition:
    the whole [Pre] of the same funspec ([SatParseLine.rl_Pre], read off
    [Verif_request_line_defs.ngx_http_parse_request_line_spec]: PROP,
    PARAMS, GLOBALS and SEP) holds in a real memory for those same
    [s], [cap], [pos] and request state (docs/sat.md).

    - [rl_call_sat]: for every [x] with [|x| + 1 < Ptrofs.modulus], an
      instance of the remaining WITH values (shares [Ews], the objects of
      the witness program [SatParseLine.sat_prog]) at which [Link.rl_pre]
      holds and the whole precondition is satisfiable ([SatPre], SAT-B);
    - [nginx_c_sat_mem]: the same on the decision's buffer
      [Joint.xw] (the run of [Joint.nginx_c_sat]).

    What it does not say: that nginx's own heap holds such a state when
    it makes the call (SAT-C, from the initial or a reachable state;
    docs/sat.md, deferred to EX/L3). *)

Require Import VST.floyd.proofauto.
From NginxFV Require SpecRequestLine.
From NginxFV.RL Require Verif_request_line_defs SatPre SatParseLine.
From FvNgxE2E Require Link Joint.

Module L := FvNgxE2E.Link.
Module J := FvNgxE2E.Joint.
Module RLm := NginxFV.SpecRequestLine.
Module SP := NginxFV.RL.SatParseLine.

Ltac psplit := cbn [fold_right]; repeat lazymatch goal with |- _ /\ _ => split | |- True => exact I end.

Theorem rl_call_sat (x : list Init.Byte.byte) :
  Zlength (L.cbytes x) + 1 < Ptrofs.modulus ->
  let s := L.cbytes x in
  exists shr shb shs shu r b buf fx gv,
    L.rl_pre shr shb shs shu r b buf s (Zlength s + 1) 0 RLm.fresh fx gv /\
    NginxFV.RL.SatPre.SatPre
      (SP.rl_Pre (shr, shb, shs, shu, r, b, buf, s, Zlength s + 1, 0, RLm.fresh, fx, gv)).
Proof.
  intros H s.
  exists Ews, Ews, Ews, Ews, (SP.sat_gv s SP._sat_req), (SP.sat_gv s SP._sat_b),
    (SP.sat_gv s SP._sat_buf), SP.fx0, (SP.sat_gv s).
  split; [|exact (SP.rl_pre_sat s H)].
  unfold L.rl_pre. pose proof (Zlength_nonneg s).
  psplit; first [ lazymatch goal with |- RLm.safe _ _ _ => apply RLm.safe_fresh end
                  | apply writable_Ews | apply writable_readable_share, writable_Ews | lia ].
Qed.

Lemma xw_fits : Zlength (L.cbytes J.xw) + 1 < Ptrofs.modulus.
Proof. rewrite L.zlength_cbytes. vm_compute. reflexivity. Qed.

Theorem nginx_c_sat_mem :
  let s := L.cbytes J.xw in
  exists shr shb shs shu r b buf fx gv,
    L.rl_pre shr shb shs shu r b buf s (Zlength s + 1) 0 RLm.fresh fx gv /\
    NginxFV.RL.SatPre.SatPre
      (SP.rl_Pre (shr, shb, shs, shu, r, b, buf, s, Zlength s + 1, 0, RLm.fresh, fx, gv)).
Proof. exact (rl_call_sat J.xw xw_fits). Qed.
