(** * IV188, IV190: the premises of [NgxHF] hold together

    - [once]: nginx's decision on octets that are all there, computed from
      nginx's own semantics; [once_run]: it is a run of
      [IVNgxSemObs.WRun];
    - [get_witness], [post_witness]: a GET without content and a POST with
      a content of a given length, each followed by other octets: every
      premise of [NgxHF.first_same] holds, and what it says is not
      trivial;
    - [drops_name]: the condition on field names is needed: nginx accepts
      a request that HF reads and does not keep its field "x_a";
    - [keeps_tab]: so is [ows_free]: nginx stores a tab that HF does not
      count to the value;
    - [accepts_more]: the other direction is false: nginx accepts octets
      in which no profile of HF finds a request.

    Octets and runs of the model, at the function models of nginx's calls.
    No axiom. *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith List Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Main SpRun H1Ser HFTargetUri HFMessage.
From FvHttp Require NgxReq.
From NginxFV Require SpecRequestLine SpecHeader SpecHeaderCaller SpecLineCaller SpecBodyCaller SpecTarget SpecPrhHeader SpecHeadersIn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs.
From FvNgxBridge Require IVNgxState.
From IVHF Require Import NgxHF.
Import ListNotations.
Local Open Scope Z_scope.

(** ** nginx on octets that are all there *)

(** The header lines from [p] on, one parser call per line, and the
    position of the last LF. *)
Fixpoint lines_at (fuel : nat) (w : list Z) (p : Z) : option (list (list Z * list Z) * Z) :=
  match fuel with
  | O => None
  | S f =>
      match SpecHeader.parse false false w p SpecHeader.fresh with
      | SpecHeader.OHDone k _ => Some ([], k)
      | SpecHeader.ODone k m =>
          match SpecHeader.hns m, SpecHeader.hne m, SpecHeader.hvs m, SpecHeader.hve m, SpecHeader.inv m with
          | Some _, Some _, Some _, Some _, Some _ =>
              match lines_at f w (k + 1) with Some (ls, e) => Some (HSC.field w m ++ ls, e) | None => None end
          | _, _, _, _, _ => None
          end
      | _ => None
      end
  end.

Lemma lines_run f : forall w p ls e n fs, lines_at f w p = Some (ls, e) ->
  exists c m, HSC.HStar (HSC.HC w 0 p p SpecHeader.fresh n fs) c /\ HSC.h_w c = w /\ HSC.h_d c = 0 /\ HSC.h_fs c = fs ++ ls /\ head_call c = SpecHeader.OHDone e m.
Proof.
  induction f as [|f IH]; intros w p ls e n fs H; [discriminate|]. cbn [lines_at] in H.
  destruct (SpecHeader.parse false false w p SpecHeader.fresh) as [m|k m|k m|m] eqn:E; try discriminate.
  - destruct (SpecHeader.hns m) as [a|] eqn:E1; [|discriminate]. destruct (SpecHeader.hne m) as [b|] eqn:E2; [|discriminate].
    destruct (SpecHeader.hvs m) as [v|] eqn:E3; [|discriminate]. destruct (SpecHeader.hve m) as [t|] eqn:E4; [|discriminate].
    destruct (SpecHeader.inv m) as [z|] eqn:E5; [|discriminate]. destruct (lines_at f w (k + 1)) as [[ls' e']|] eqn:L; [|discriminate]. injection H as <- <-.
    destruct (IH _ _ _ _ (S n) (fs ++ HSC.field w m) L) as (c & m' & R & W & D0 & F & H'). exists c, m'. rewrite F, app_assoc.
    split; [|auto]. eapply HSC.HS1; [|exact R]. exact (HSC.HLine (HSC.HC w 0 p p SpecHeader.fresh n fs) k m E ltac:(exists a, b, v, t, z; auto)).
  - injection H as <- <-. exists (HSC.HC w 0 p p SpecHeader.fresh n fs), m. split; [apply HSC.HS0|]. rewrite app_nil_r. auto.
Qed.

(** The whole decision: accepted requests without the chunked coding,
    other than CONNECT. *)
Definition once (w : list Z) : option (obs * list Z * list Z) :=
  let r := RL.parse w 0 RL.fresh in
  if negb (RL.r_rc r =? RL.NGX_OK) || (RL.s_method (RL.r_st r) =? P.NGX_HTTP_CONNECT) then None else
  match RL.r_pos r with
  | Some k1 =>
      match lines_at (length w) w k1 with
      | Some (ls, e) =>
          match sem_fun no_mod true 0 0 w ls with
          | Some (Q.Acc q t o c) =>
              if Q.rq_ch q =? 1 then None
              else if Q.rq_cl q <? 0 then Some (obs_of ls q t c, [], skipn (Z.to_nat (e + 1)) w)
              else if (Q.rq_cl q =? 0) || (e + 1 + Q.rq_cl q <=? BSC.blen w) then
                Some (obs_of ls q t c, BSC.seg w (e + 1) (e + 1 + Q.rq_cl q), skipn (Z.to_nat (e + 1 + Q.rq_cl q)) w)
              else None
          | _ => None
          end
      | None => None
      end
  | None => None
  end.

(** nginx's calls as functions ([IVNgxSemCall]). *)
Abbreviation run w := (WRun Q.conf_default Q.any_srv gHost (gCall 1001) (gDisp gT) gPrh ST.TargetP gKeep w).

Theorem once_run w r body rest : Forall ST.isb w -> once w = Some (r, body, rest) -> run w (RsAcc r body rest).
Proof.
  intros B H. unfold once in H. set (r1 := RL.parse w 0 RL.fresh) in H.
  destruct (Z.eqb_spec (RL.r_rc r1) RL.NGX_OK) as [Ok|]; [|discriminate]. cbn [negb orb] in H.
  destruct (Z.eqb_spec (RL.s_method (RL.r_st r1)) P.NGX_HTTP_CONNECT) as [|M]; [discriminate|].
  destruct (RL.r_pos r1) as [k1|] eqn:Pk; [|discriminate]. destruct (lines_at (length w) w k1) as [[ls e]|] eqn:L; [|discriminate].
  destruct (sem_fun no_mod true 0 0 w ls) as [j0|] eqn:F; [|discriminate]. destruct j0 as [| | | |q0 t0 o0 c0]; try discriminate.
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
  assert (Fin : forall out e3, BodyRun (Q.rq_cl q) (Q.rq_ch q) w (e + 1) w out e3 -> run w (RsAcc (obs_of ls q0 t0 c0) out (skipn (Z.to_nat e3) w))).
  { intros out e3 Bd. rewrite <- Vo. rewrite <- F2 in J |- *. replace (skipn (Z.to_nat e3) w) with (skipn (Z.to_nat e3) (w ++ [])) by (rewrite app_nil_r; reflexivity).
    apply (WAcc _ _ _ _ _ _ _ _ w w (line_init w) k1 c2 e m2 w out e3 [] q t0 o c0); [apply CL.LS0|exact Ok|exact Pk|exact R2|exact H2| |exact J|rewrite B2; exact Bd].
    unfold stream. rewrite D2, app_nil_r. reflexivity. }
  destruct (Z.eqb_spec (Q.rq_ch q0) 1) as [|Nc]; [discriminate|]. rewrite <- Vh in Nc.
  destruct (Z.ltb_spec (Q.rq_cl q0) 0) as [Lc|Lc]; rewrite <- Vl in Lc.
  - injection H as <- <- <-. apply Fin. apply BRNone; [exact Nc|exact Lc].
  - rewrite <- Vl in H. destruct (Z.eqb_spec (Q.rq_cl q) 0) as [Z0|Z0]; cbn [orb] in H.
    + injection H as <- <- <-. apply Fin. rewrite Z0, Z.add_0_r. unfold BSC.seg. rewrite Z.sub_diag. cbn [Z.to_nat firstn].
      exact (BRLength 0 (Q.rq_ch q) w (e + 1) (BSC.LC w 0 (e + 1) 0 []) Nc ltac:(lia) (BSC.LB0 _) eq_refl).
    + destruct (Z.leb_spec (e + 1 + Q.rq_cl q) (BSC.blen w)) as [Le|]; [|discriminate]. injection H as <- <- <-. apply Fin.
      set (l := Q.rq_cl q) in *.
      pose proof (BRLength l (Q.rq_ch q) w (e + 1) (BSC.LC w 0 (e + 1 + l) (l - l) ([] ++ BSC.seg w (e + 1) (e + 1 + l))) Nc Lc) as Y. cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_out BSC.l_rest app] in Y. rewrite Z.add_0_l in Y. apply Y; [|lia].
      eapply BSC.LB1; [exact (BSC.LTake (BSC.LC w 0 (e + 1) l []) l ltac:(cbn; lia) Le)|]. apply BSC.LB0.
Qed.

Lemma enc_isb x : Forall ST.isb (ReqLineStep.zs x).
Proof. apply Forall_forall. intros z I. apply in_map_iff in I as (b & <- & _). destruct b; vm_compute; split; congruence. Qed.

(** [NgxHF.Accepts] at these calls. *)
Abbreviation accepts := (Accepts Q.any_srv gHost (gCall 1001) (gDisp gT) gPrh ST.TargetP gKeep).
Definition calls : Calls no_mod gHost (gCall 1001) (gDisp gT) gPrh ST.TargetP gKeep := g_calls no_mod gT (S.run_table_exists no_mod).
Corollary once_accepts x r body rest : once (ReqLineStep.zs x) = Some (r, body, rest) -> accepts x r body rest.
Proof. apply once_run, enc_isb. Qed.

(** ** The premises of the theorems hold together (IV190) *)

Local Open Scope string_scope.
Local Open Scope list_scope.
Abbreviation b := String.list_byte_of_string (only parsing).
Definition crlf : bytes := [CR; LF].

Definition q_get : request := mkRequest (b "GET") (b "/index.html?x=1") (1%nat, 1%nat) [(b "Host", b "a.example"); (b "Accept", b "*/*")] [] [].
Definition q_post : request :=
  mkRequest (b "POST") (b "/form") (1%nat, 1%nat) [(b "Host", b "a.example"); (b "Content-Type", b "text/plain"); (b "Content-Length", b "5")] (b "hello") [].
(** The first octets of what follows on the connection. *)
Definition more : bytes := b "GET /next HTTP/1.1".

(** nginx accepts the octets of [q], followed by [more], and HF reads
    them. *)
Definition Witness (q : request) : Prop := First q /\ ser_ok q = true /\ Short (ser q ++ more) /\
  (exists c, Req strict (ser q ++ more) q more c) /\ exists r body rest, accepts (ser q ++ more) r body rest /\ ngx_reads r body = q /\ rest = ReqLineStep.zs more.

Lemma witness_of q : First q -> ser_ok q = true -> Short (ser q ++ more) ->
  (match once (ReqLineStep.zs (ser q ++ more)) with Some _ => true | None => false end) = true -> Witness q.
Proof.
  intros F O Sh X. destruct (once _) as [[[r body] rest]|] eqn:E; [|discriminate X]. apply once_accepts in E.
  pose proof (ser_roundtrip q more O) as Rd. split; [exact F|]. split; [exact O|]. split; [exact Sh|]. split; [eexists; exact Rd|].
  exists r, body, rest. split; [exact E|]. destruct (first_same _ _ _ _ _ _ _ _ calls _ _ _ _ _ _ _ Sh F Rd E) as (A & _ & A'). exact (conj A A').
Qed.

Theorem get_witness : Witness q_get /\ req_body q_get = [].
Proof.
  split; [|reflexivity]. apply witness_of; [|vm_compute; reflexivity|unfold Short; vm_compute; discriminate|vm_compute; reflexivity].
  constructor; [reflexivity|left; reflexivity|apply matchb_spec; vm_compute; reflexivity|reflexivity|reflexivity|split; reflexivity].
Qed.
Theorem post_witness : Witness q_post /\ req_body q_post = b "hello".
Proof.
  split; [|reflexivity]. apply witness_of; [|vm_compute; reflexivity|unfold Short; vm_compute; discriminate|vm_compute; reflexivity].
  constructor; [reflexivity|right; reflexivity|apply matchb_spec; vm_compute; reflexivity|reflexivity|reflexivity|split; reflexivity].
Qed.

(** ** The conditions are needed *)

(** RFC 9110 §5.1 allows the name "x_a"; nginx accepts the request and
    drops the field. *)
Definition q_us : request := mkRequest (b "GET") (b "/") (1%nat, 1%nat) [(b "Host", b "a"); (b "x_a", b "1")] [] [].
Theorem drops_name : ser_ok q_us = true /\ exists r body rest, accepts (ser q_us) r body rest /\
  req_fields (ngx_reads r body) = [(b "Host", b "a")] /\ ngx_reads r body <> q_us.
Proof.
  split; [vm_compute; reflexivity|]. destruct (once (ReqLineStep.zs (ser q_us))) as [[[r body] rest]|] eqn:E; [|vm_compute in E; discriminate E].
  exists r, body, rest. split; [exact (once_accepts _ _ _ _ E)|]. vm_compute in E. injection E as <- <- <-. split; [vm_compute; reflexivity|]. vm_compute. discriminate.
Qed.

(** "X: <tab>1": the tab is in what nginx stores, and not in HF's value. *)
Definition x_tab : bytes := b "GET / HTTP/1.1" ++ crlf ++ b "Host: a" ++ crlf ++ b "X: " ++ [x09] ++ b "1" ++ crlf ++ crlf.
Theorem keeps_tab : exists q c r body rest, Req strict x_tab q [] c /\ accepts x_tab r body rest /\
  field_values (b "x") (req_fields q) = [b "1"] /\ field_values (b "x") (req_fields (ngx_request r body)) = [x09 :: b "1"] /\ ngx_reads r body = q.
Proof.
  destruct (once (ReqLineStep.zs x_tab)) as [[[r body] rest]|] eqn:E; [|vm_compute in E; discriminate E].
  set (q := mkRequest (b "GET") (b "/") (1%nat, 1%nat) [(b "Host", b "a"); (b "X", b "1")] [] []).
  destruct (spec strict x_tab) as [q' y c| |] eqn:S0; [|vm_compute in S0; discriminate S0..].
  assert (X : q' = q /\ y = []) by (vm_compute in S0; injection S0 as <- <- _; split; reflexivity). destruct X as [-> ->].
  exists q, c, r, body, rest. split; [apply spec_accept; exact S0|]. split; [exact (once_accepts _ _ _ _ E)|]. vm_compute in E. injection E as <- <- <-.
  split; [reflexivity|]. split; vm_compute; reflexivity.
Qed.

(** The other direction: "Host: a%zz", which nginx's Host check lets
    through and the grammar of RFC 3986 does not. *)
Theorem accepts_more : (exists r body rest, accepts NgxReq.w_host_pct r body rest) /\ forall p q y c, ~ Req p NgxReq.w_host_pct q y c.
Proof.
  split; [|intros p q y c H; exact (proj2 NgxReq.ngx_dev_host_pct p (ex_intro _ q (ex_intro _ y (ex_intro _ c H))))].
  destruct (once (ReqLineStep.zs NgxReq.w_host_pct)) as [[[r body] rest]|] eqn:E; [|vm_compute in E; discriminate E].
  exists r, body, rest. exact (once_accepts _ _ _ _ E).
Qed.
