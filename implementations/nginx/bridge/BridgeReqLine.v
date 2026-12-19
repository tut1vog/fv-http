(** * The nginx request line: the fv-http model is what the C code computes.

    Two models of [ngx_http_parse_request_line] (nginx 1.31.10) exist:
    - [NgxReqLine.ngx_reqline] (fv-http), read from the source by hand; its
      refinement to the deviation grammar [NgxRL] and the profile
      theorems are stated about it;
    - [SpecRequestLine.parse] (fv-nginx, pinned in [bridge/nginx/]), which
      the VST proof [Verif_request_line.body_ngx_http_parse_request_line]
      shows the compiled C code computes, call by call.

    [reqline_bridge]: on a whole request line, starting from a new request
    ([fresh]) at offset 0, the two agree on everything fv-http uses: the
    outcome (accept, reject, need more bytes), the bytes consumed, the
    method bytes ([request_start .. method_end]) and the method code
    [r->method] ([ReqLineStep.mval] of those bytes), the version, and the
    host that [ngx_http_process_request_line] hands to
    [ngx_http_validate_host] ([host_start .. host_end], [NgxReq.rl_host]).

    With [SpecProcessLine.reach_parse] (fv-nginx) a line that arrives in
    several reads, or is moved to a larger buffer, gives the same result
    as one call on the whole line, so this covers the caller too. *)

From Stdlib Require Import String List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require NgxReqLine NgxReq.
From NginxFV Require Import SpecRequestLine.
From FvNgxBridge Require Import ReqLineStep.
Import ListNotations.
Local Open Scope list_scope.

Module N := FvHttp.NgxReqLine.
Local Open Scope nat_scope.

(** ** The loop *)

Lemma sim x : forall fuel k r s, length x - k < fuel -> k <= length x -> R x k r s ->
  match N.rrun fuel r (skipn k x), run (zs x) (Z.of_nat k) (zs (skipn k x)) s with
  | N.LMore, OAgain _ _ => True
  | N.LErr, OErr _ _ => True
  | o, ODone kd s' => exists m t maj mi kd', kd = Z.of_nat kd' /\ kd' < length x /\
      Fin x m t maj mi s' /\ o = N.rfin m t maj mi (skipn (S kd') x)
  | _, _ => False
  end.
Proof.
  induction fuel as [|f IH]; intros k r s Hf Hk HR; [lia|].
  destruct (Nat.eq_dec k (length x)) as [->|Hlt].
  - rewrite skipn_all. reflexivity.
  - assert (Hk' : k < length x) by lia.
    rewrite (skipn_cons_nth x k Hk').
    change (zs (nth k x x00 :: skipn (S k) x)) with (bz (nth k x x00) :: zs (skipn (S k) x)). cbn [run].
    rewrite N.rrun_cons.
    pose proof (step_ok x k r s Hk' HR) as Hs0. unfold step_rel in Hs0.
    destruct (N.rstep r (nth k x x00)) as [r'|m t maj mi|];
      destruct (step (zs x) (Z.of_nat k) s (bz (nth k x x00))) as [s'|s'|rc s']; try contradiction.
    + replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) by lia.
      exact (IH (S k) r' s' ltac:(lia) ltac:(lia) Hs0).
    + destruct (N.rfin m t maj mi (skipn (S k) x)) eqn:Ef; exists m, t, maj, mi, k; auto.
    + exact I.
Qed.

(** ** The theorem *)

Lemma is_connect_s2b m : N.is_connect m = bytes_eqb (rev m) (NgxReq.s2b "CONNECT"%string).
Proof.
  apply eq_true_iff_eq. unfold N.is_connect, N.connect_rev. rewrite !bytes_eqb_iff. split.
  - intros ->. reflexivity.
  - intro H. rewrite <- (rev_involutive m), H. reflexivity.
Qed.

Lemma after_scheme_css sch r : nocs sch -> NgxReq.after_scheme (sch ++ css ++ r) = Some r.
Proof.
  induction 1 as [|b sch [H1 H2] _ IH]; [reflexivity|].
  rewrite <- app_comm_cons.
  destruct b; try (exfalso; apply H1; reflexivity); exact IH.
Qed.

Lemma rl_host_abs m sch r : bytes_eqb m (NgxReq.s2b "CONNECT"%string) = false -> sch <> [] -> nocs sch ->
  NgxReq.rl_host m (sch ++ css ++ r) = Some (NgxReq.upto_path r).
Proof.
  intros Hm Hs Hn. unfold NgxReq.rl_host. rewrite Hm, (after_scheme_css sch r Hn).
  destruct sch as [|b sch]; [congruence|]. inversion Hn as [|? ? [H1 H2] _]; subst.
  rewrite <- app_comm_cons. destruct b; try (exfalso; apply H2; reflexivity); reflexivity.
Qed.

(** What [ngx_http_process_request_line] gives [ngx_http_validate_host]:
    [host_start .. host_end) when both are set. *)
Definition c_host (x : bytes) (s : st) : option bytes :=
  match s_hs s, s_he s with
  | PAt i, PAt j => Some (sl x (Z.to_nat i) (Z.to_nat j))
  | _, _ => None
  end.

Theorem reqline_bridge x :
  let r := parse (zs x) 0 fresh in
  match N.ngx_reqline x with
  | N.LMore => r_rc r = NGX_AGAIN
  | N.LErr => r_rc r = INVALID_METHOD \/ r_rc r = INVALID_REQUEST \/ r_rc r = INVALID_VERSION \/
              r_rc r = INVALID_09_METHOD
  | N.LDone (m, t, (maj, mi)) x' =>
      r_rc r = NGX_OK /\
      r_pos r = Some (Z.of_nat (length x - length x')) /\
      r_version r = Some (Z.of_nat (maj * 1000 + mi)) /\
      s_method (r_st r) = mval m /\
      (exists a, s_rs (r_st r) = PAt (Z.of_nat a) /\
                 s_me (r_st r) = PAt (Z.of_nat (a + length m) - 1)%Z /\ sl x a (a + length m) = m) /\
      c_host x (r_st r) = NgxReq.rl_host m t
  end.
Proof.
  cbv zeta. unfold N.ngx_reqline, parse.
  assert (HR : R x 0 N.RStart fresh).
  { cbn [R]. unfold Pre, Maj0, fresh. st_simpl. repeat split; reflexivity. }
  pose proof (sim x (S (length x)) 0 N.RStart fresh ltac:(lia) ltac:(lia) HR) as H.
  rewrite skipn_O in H. change (Z.of_nat 0) with 0%Z in H.
  change (Z.to_nat 0) with 0%nat. rewrite skipn_O.
  destruct (N.rrun (S (length x)) N.RStart x) as [[[m t] [maj mi]] x'| |] eqn:E;
    destruct (run (zs x) 0 (zs x) fresh) as [k s|k s|rc s] eqn:Er; cbv beta iota in H; try contradiction.
  - (* done *)
    destruct H as (m0 & t0 & maj0 & mi0 & kd & -> & Hkd & (Hmaj & Hmi & HM & HE) & Hfin).
    unfold N.rfin in Hfin.
    destruct HM as (a & Hrs & Hme & Hm & Hmv & Hne).
    destruct ((maj0 * 1000 + mi0 =? 9) && negb (bytes_eqb (rev m0) N.get_bytes)) eqn:Ev; [discriminate|].
    injection Hfin as -> -> -> -> ->.
    cbn [finish r_rc r_pos r_version r_st].
    rewrite is_get_mval, <- Hmv in Ev.
    assert (Hv : ((s_major s * 1000 + s_minor s =? 9)%Z && negb (s_method s =? M_GET)%Z) = false).
    { rewrite Hmaj, Hmi, <- Ev. f_equal. apply eq_true_iff_eq. rewrite Z.eqb_eq, Nat.eqb_eq. lia. }
    rewrite Hv, Hmaj, Hmi.
    change (match x with [] => [] | _ :: l => skipn kd l end) with (skipn (S kd) x).
    rewrite length_skipn.
    split; [reflexivity|]. split; [f_equal; lia|]. split; [f_equal; lia|].
    split; [destruct (s_re s); st_simpl; exact Hmv|].
    split.
    + exists a. rewrite length_rev.
      destruct (s_re s); st_simpl; rewrite Hrs, Hme; repeat split; try reflexivity.
      all: try (rewrite <- Hm; reflexivity).
    + unfold c_host. assert (Hq : forall s1, s_hs s1 = s_hs s -> s_he s1 = s_he s -> c_host x s1 = c_host x s)
        by (intros s1 E1 E2; unfold c_host; rewrite E1, E2; reflexivity).
      fold (c_host x (set_q (match s_re s with PNull => set_re s (PAt (Z.of_nat kd)) | _ => s end) QStart)).
      rewrite Hq by (destruct (s_re s); reflexivity).
      unfold EndF in HE. rewrite is_connect_s2b in HE.
      destruct (bytes_eqb (rev m0) (NgxReq.s2b "CONNECT"%string)) eqn:Ec.
      * destruct HE as (ts & _ & H1 & H2 & H3).
        unfold c_host, NgxReq.rl_host. rewrite H1, H2, Ec, !Nat2Z.id, H3. reflexivity.
      * destruct HE as [((P1 & P2 & P3) & u & U) | (h & z & sch & rr & H1 & H2 & U & Hs & Hn & Hup)].
        -- unfold c_host, NgxReq.rl_host. rewrite P2, Ec, U. reflexivity.
        -- unfold c_host. rewrite H1, H2, !Nat2Z.id, U, (rl_host_abs _ sch rr Ec Hs Hn), Hup.
           reflexivity.
  - (* rfin said no: HTTP/0.9 with another method than GET *)
    destruct H as (m0 & t0 & maj0 & mi0 & kd & -> & Hkd & (Hmaj & Hmi & HM & HE) & Hfin).
    unfold N.rfin in Hfin.
    destruct ((maj0 * 1000 + mi0 =? 9) && negb (bytes_eqb (rev m0) N.get_bytes)) eqn:Ev; [|discriminate].
    cbn [finish r_rc]. right; right; right.
    rewrite Hmaj, Hmi, (mf_method _ _ _ HM), <- is_get_mval.
    replace ((Z.of_nat maj0 * 1000 + Z.of_nat mi0 =? 9)%Z) with (maj0 * 1000 + mi0 =? 9).
    + rewrite Ev. reflexivity.
    + apply eq_true_iff_eq. rewrite Z.eqb_eq, Nat.eqb_eq. lia.
  - (* error *)
    cbn [finish r_rc]. apply run_err_rc in Er. unfold INVALID_METHOD, INVALID_REQUEST, INVALID_VERSION. lia.
  - cbn [finish r_rc]. reflexivity.
  - (* rfin never asks for more *)
    destruct H as (m0 & t0 & maj0 & mi0 & kd & _ & _ & _ & Hfin).
    unfold N.rfin in Hfin. destruct (_ && _); discriminate.
Qed.

Print Assumptions reqline_bridge.
