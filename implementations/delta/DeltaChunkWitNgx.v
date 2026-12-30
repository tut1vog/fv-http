(** * IV1061, nginx's half (file DeltaChunkWitNgx): nginx's caller model does
      take a chunked request

    [NgxHFWitness.once_run] gives a run of [IVNgxSemObs.WRun] for octets that
    are all there, without the chunked coding.  Here is the same with it.

    - [body_then]: nginx's decision on the header section, computed, and any
      run of its body reader behind it, are a run of [WRun];
    - [hello_taken]: the text that HAProxy's writer makes of a request with
      the content "hello" in one chunk is taken, whole, with that content.

    Runs of function models: no octet was sent to a real program.  No
    axiom. *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith List Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Main SpRun H1Ser HFTargetUri HFMessage.
From FvHttp Require NgxReq.
From NginxFV Require SpecRequestLine SpecHeader SpecHeaderCaller SpecLineCaller SpecBodyCaller SpecChunked SpecTarget SpecPrhHeader SpecHeadersIn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs.
From FvNgxBridge Require IVNgxState.
From IVHF Require Import NgxHF NgxHFWitness.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Goal Selector "!".

(** nginx's decision on the header section. *)
Definition section (w : list Z) : option (Q.req * list Z * bool * list (list Z * list Z) * Z) :=
  let r := RL.parse w 0 RL.fresh in
  if negb (RL.r_rc r =? RL.NGX_OK) || (RL.s_method (RL.r_st r) =? P.NGX_HTTP_CONNECT) then None else
  match RL.r_pos r with
  | Some k1 => match lines_at (length w) w k1 with
      | Some (ls, e) => match sem_fun no_mod true 0 0 w ls with Some (Q.Acc q t _ c) => Some (q, t, c, ls, e) | _ => None end
      | None => None end
  | None => None
  end.
Theorem body_then w q0 t0 c0 ls e out e3 : Forall ST.isb w -> section w = Some (q0, t0, c0, ls, e) -> BodyRun (Q.rq_cl q0) (Q.rq_ch q0) w (e + 1) w out e3 -> run w (RsAcc (obs_of ls q0 t0 c0) out (skipn (Z.to_nat e3) w)).
Proof.
  intros B H Bd. unfold section in H. set (r1 := RL.parse w 0 RL.fresh) in H.
  destruct (Z.eqb_spec (RL.r_rc r1) RL.NGX_OK) as [Ok|]; [|discriminate]. cbn [negb orb] in H.
  destruct (Z.eqb_spec (RL.s_method (RL.r_st r1)) P.NGX_HTTP_CONNECT) as [|M]; [discriminate|].
  destruct (RL.r_pos r1) as [k1|] eqn:Pk; [|discriminate]. destruct (lines_at (length w) w k1) as [[ls1 e1]|] eqn:L; [|discriminate].
  destruct (sem_fun no_mod true 0 0 w ls1) as [j0|] eqn:F; [|discriminate]. destruct j0 as [| | | |q1 t1 o0 c1]; try discriminate. injection H as -> -> -> -> ->.
  destruct (lines_run _ _ _ _ _ 0%nat [] L) as (c2 & m2 & R2 & W2 & D2 & F2 & H2). cbn [app] in F2.
  assert (Bl : Forall bytes_line ls).
  { rewrite <- F2. assert (X : Forall (fun f => Forall ST.isb (fst f) /\ Forall ST.isb (snd f)) (HSC.h_fs c2))
      by (apply (IVNgxState.hstar_bytes _ _ R2); [rewrite W2; exact B|constructor]).
    eapply Forall_impl; [|exact X]. intros f [_ Y]. eapply Forall_impl; [|exact Y]. intros z Hz. unfold ST.isb in Hz. lia. }
  destruct (model_run Q.conf_default w ls eq_refl (ex_intro _ 0 eq_refl) B Bl Ok) as [j J].
  pose proof (g_calls no_mod gT (S.run_table_exists no_mod)) as CS.
  destruct (run_is_fun _ _ _ _ _ _ _ _ _ CS _ _ _ J) as (vs & a & n & E & A).
  pose proof (same_stage _ _ _ _ _ _ _ _ _ _ _ E F) as X.
  assert (A1 : n = 0 -> vs = true) by (destruct j; try discriminate X; exact (proj1 A)).
  assert (V : blur j = blur (Q.Acc q0 t0 o0 c0)).
  { pose proof (srv_free no_mod vs a n w ls A1) as G. rewrite E in G. cbn [option_map] in G.
    assert (G' : sem_fun no_mod true a 0 w ls = sem_fun no_mod true 0 0 w ls).
    { unfold sem_fun. fold r1. destruct (RL.r_version r1) as [ver|]; [|reflexivity]. destruct (lines_fun no_mod ls S.hst0) as [h|]; [|reflexivity].
      cbv zeta. enough (Y : P.spec_process_request_header (rec_of (at_prh w (RL.r_st r1) ver 0 h) true a) =
        P.spec_process_request_header (rec_of (at_prh w (RL.r_st r1) ver 0 h) true 0)) by (rewrite Y; reflexivity).
      exact (spec_connect _ _ _ _ _ _ _ _ _ _ _ _ a 0 M). }
    rewrite G', F in G. cbn [option_map] in G. congruence. }
  destruct j as [| |o|t|q t o c]; try discriminate V. cbn [blur] in V.
  pose proof (f_equal (fun j => match j with Q.Acc q _ _ _ => q | _ => fresh_req end) V) as Vq.
  pose proof (f_equal (fun j => match j with Q.Acc _ t _ _ => t | _ => [] end) V) as Vt.
  pose proof (f_equal (fun j => match j with Q.Acc _ _ _ c => c | _ => false end) V) as Vc. cbv beta iota in Vq, Vt, Vc. subst t c. clear V.
  assert (Vo : obs_of ls q t0 c0 = obs_of ls q0 t0 c0) by exact (f_equal (fun q => obs_of ls q t0 c0) Vq).
  assert (Vl : Q.rq_cl q = Q.rq_cl q0) by exact (f_equal Q.rq_cl Vq). assert (Vh : Q.rq_ch q = Q.rq_ch q0) by exact (f_equal Q.rq_ch Vq).
  assert (B2 : HSC.hbuf c2 = w) by (unfold HSC.hbuf; rewrite W2, D2; reflexivity).
  rewrite <- Vo. rewrite <- Vl, <- Vh in Bd. rewrite <- F2 in J |- *. replace (skipn (Z.to_nat e3) w) with (skipn (Z.to_nat e3) (w ++ [])) by (rewrite app_nil_r; reflexivity).
  apply (WAcc _ _ _ _ _ _ _ _ w w (line_init w) k1 c2 e m2 w out e3 [] q t0 o c0); [apply CL.LS0|exact Ok|exact Pk|exact R2|exact H2| |exact J|rewrite B2; exact Bd].
  unfold stream. rewrite D2, app_nil_r. reflexivity.
Qed.

(** ** The text of HAProxy's writer, with "hello" in one chunk *)
Definition crlf : bytes := [CR; LF].
Definition hello_head : bytes := b "POST /form HTTP/1.1" ++ crlf ++ b "host: a.example" ++ crlf ++ b "transfer-encoding: chunked" ++ crlf ++ crlf.
Definition hello_text : bytes := Eval vm_compute in hello_head ++ b "5" ++ crlf ++ b "hello" ++ crlf ++ b "0" ++ crlf ++ crlf.
Theorem hello_taken : exists r, accepts hello_text r (ReqLineStep.zs (b "hello")) [].
Proof.
  set (w := ReqLineStep.zs hello_text). assert (Bw : Forall ST.isb w) by apply enc_isb.
  destruct (section w) as [[[[[q t] c] ls] e]|] eqn:S0; [|vm_compute in S0; discriminate S0]. exists (obs_of ls q t c).
  assert (Bk : SpecChunked.bytes_ok w) by (vm_compute; repeat constructor; discriminate).
  refine (body_then w q t c ls e (ReqLineStep.zs (b "hello")) (Z.of_nat (length w)) Bw S0 _). vm_compute in S0. injection S0 as <- <- <- <- <-.
  cbn [Q.rq_cl Q.rq_ch]. unfold w in *. clear w Bw.
  change (67 + 1) with 68. set (w := ReqLineStep.zs hello_text) in *. set (h := ReqLineStep.zs (b "hello")).
  replace (BodyRun (-1) 1 w 68 w h (Z.of_nat (length w))) with (BodyRun (-1) 1 w 68 (BSC.k_w (BSC.KC w 0 76 SpecChunked.CData 0 h)) (BSC.k_out (BSC.KC w 0 76 SpecChunked.CData 0 h)) (BSC.k_d (BSC.KC w 0 76 SpecChunked.CData 0 h) + 82 + 1)) by (f_equal; vm_compute; reflexivity).
  apply (BRChunked _ _ _ _ _ 82 0); [reflexivity|exact Bk| |vm_compute; reflexivity].
  eapply BSC.KS1; [apply (BSC.KData _ 71 SpecChunked.CData 5); vm_compute; reflexivity|]. cbn [BSC.k_w BSC.k_d BSC.k_out].
  replace h with ([] ++ BSC.seg (BSC.kbuf (BSC.KC w 0 71 SpecChunked.CData 5 [])) 71 (71 + 5)) by (vm_compute; reflexivity).
  apply BSC.kstar_one. exact (BSC.KTake (BSC.KC w 0 71 SpecChunked.CData 5 []) 5 eq_refl ltac:(cbn; lia) ltac:(vm_compute; discriminate)).
Qed.
