(** * RI: nginx's upstream response reader against the response contract

    See docs/response-implementation.md for the coverage matrix (RI01)
    and the findings.

    - RI02 [ngx_exchange]: nginx's reader of one exchange, as an
      [xreader].  It is built from the single-response model
      [NgxResp.ngx_resp] (status line [srun], header lines [urun],
      handlers [uhandle], framing, 103 skipped) and an observation of the
      status line nginx keeps ([final_line], [sl_reason]); it never calls
      [spec_exchange].
    - RI03 [ngx_exchange_resp]: [ngx_exchange] reads exactly what
      [ngx_resp] reads, with one response per exchange; what is lost.
    - RI04 [srun_rser], [c_status_rser]: on the status line of a
      serialised response, nginx's status-line machine and the C function
      [ngx_http_parse_status_line] (VST, fv-nginx) give version 1.1, the
      status code and the end of the line.
    - RI05 [urun_ser], [sl_reason_rser]: the header machine reads the
      serialised fields back exactly; the reason phrase is recovered from
      the status line.
    - RI06 [uhandle_close], [ngx_conn]: the connection state.
    - RI07 [ngx_exchange_rser]: a serialised final response is read back
      exactly, with the right connection state and remainder; and the
      witnesses where the exchange semantics differ: [ngx_reads_100]
      (a 100 is read as a final response), [ngx_drops_103] (a 103 is
      dropped), [ngx_conn_substring] ("close" as a substring).
    - RI08 [ngx_not_refines_on], [ngx_guarded], [guarded_refines_on]:
      nginx's reader does not meet [ExchangeRefinesOn ResponseDomain];
      nginx's reader made to refuse exactly those three cases does.
    - RI09 [guarded_adequate], [guarded_not_vacuous]: coverage on the
      domain of final, non-CONNECT, framing-representable responses.
    - RI10 [guarded_xsafe]: the end-to-end theorem for the guarded
      reader. *)

From Stdlib Require Import List Bool Arith Lia ZArith NArith.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Response RSer Server H1Ser.
From FvHttp Require Import CompSpec CompStream CompTrace ReqFwd ReqFwdSp InstH1 SpFull SDControls SDSpec.
From FvHttp Require Client NgxResp NgxRespAgree NgxHeaders NgxReq NgxReqLine EnvoyReq ReqFwdDev HapReqLine Deviation.
From FvNgxBridge Require ReqLineStep BridgeStatusLine ImplRR ImplRC ImplRRWit ImplEA ImplEA3 ImplBi ImplExact.
From NginxFV Require SpecStatusLine.
Import ListNotations.
Import FvNgxBridge.ImplRR.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope string_scope.

Module N := FvHttp.NgxResp.
Module NA := FvHttp.NgxRespAgree.
Module H := FvHttp.NgxHeaders.
Module C := NginxFV.SpecStatusLine.
Module B := FvNgxBridge.BridgeStatusLine.
Module RW := FvNgxBridge.ImplRRWit.

(** ** RI02: the exchange reader *)

(** The status line of the final response nginx reads: [srun] again past
    each skipped 103, as [ngx_resp_go] does. *)
Fixpoint final_line (fuel : nat) (x : bytes) : bytes :=
  match fuel with
  | 0 => []
  | S f =>
      match N.srun N.SStart x with
      | N.SOk _ _ code x1 =>
          if code =? 103 then
            match N.urun (N.UH H.HStart) x1 with
            | N.UDone _ x2 => final_line f x2
            | _ => []
            end
          else firstn (length x - length x1) x
      | _ => []
      end
  end.

(** Up to and including the first SP. *)
Fixpoint after_sp (l : bytes) : bytes :=
  match l with [] => [] | b :: l' => if byte_eqb b SP then l' else after_sp l' end.

(** Without the line end (LF, or CR LF). *)
Definition strip_eol (l : bytes) : bytes :=
  match rev l with
  | b :: r => if byte_eqb b LF then
                match r with c :: r' => if byte_eqb c CR then rev r' else rev r | [] => [] end
              else l
  | [] => []
  end.

(** The reason phrase: nginx keeps the status line from the code to the
    line end ([u->headers_in.status_line] in
    [ngx_http_proxy_process_status_line]); the reason is what follows the
    three digits and the separator. *)
Definition sl_reason (line : bytes) : bytes := skipn 4 (strip_eol (after_sp line)).

Definition ngx_lim : nat := N.lim0.

(** nginx's reader of one exchange.  nginx reads one response per
    exchange: a 103 is skipped, every other status ends the exchange.
    Nothing read before the upstream closes is an error (502,
    "upstream prematurely closed connection"). *)
Definition ngx_exchange : xreader := fun eof _ m x =>
  match x with
  | [] => if eof then Err 502 else More
  | _ =>
      let line := final_line (S (length x)) x in
      match N.ngx_resp ngx_lim eof m x with
      | N.NRAccept ver st fs b r close =>
          Ok ([mkResponse ver st (sl_reason line) fs b []], if close then Response.CClose else Response.CKeep) r
      | N.NRTunnel st fs r => Ok ([mkResponse (1, 1) st (sl_reason line) fs [] []], Response.CTunnel) r
      | N.NRErr => Err 502
      | N.NRMore => More
      end
  end.

(** ** RI04: the status line *)

Lemma dg_facts k : k < 10 -> N.digit (dg k) = true /\ N.dv (dg k) = k /\ byte_eqb (dg k) SP = false.
Proof.
  intros H. do 10 (destruct k as [|k]; [vm_compute; auto|]). lia.
Qed.

Lemma reason_nocrlf r : matchb reason_phrase r = true -> HapReqLine.all HapReqLine.nocrlf r.
Proof.
  intros H. apply matchb_spec in H. unfold HapReqLine.all.
  refine (alpha_ok_sound _ _ _ _ H). vm_compute. reflexivity.
Qed.

Lemma srun_step st ch st' x : N.sstep st ch = Some (inl st') -> N.srun st (ch :: x) = N.srun st' x.
Proof. intros E. cbn [N.srun]. rewrite E. reflexivity. Qed.

Lemma srun_rser st reason z : 100 <= st < 1000 -> matchb reason_phrase reason = true ->
  N.srun N.SStart (s_HTTP11 ++ SP :: st_bytes st ++ SP :: reason ++ CRLF_b ++ z) = N.SOk 1 1 st z.
Proof.
  intros Hs Hr.
  assert (Ha : st / 100 < 10) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Hb : st / 10 mod 10 < 10) by (apply Nat.mod_upper_bound; lia).
  assert (Hc : st mod 10 < 10) by (apply Nat.mod_upper_bound; lia).
  destruct (dg_facts _ Ha) as (Da & Va & Sa). destruct (dg_facts _ Hb) as (Db & Vb & Sb).
  destruct (dg_facts _ Hc) as (Dc & Vc & Sc).
  unfold st_bytes. cbn [s_HTTP11 app].
  do 9 (erewrite srun_step by reflexivity).
  erewrite srun_step by (cbn [N.sstep]; rewrite Sa, Da; reflexivity).
  erewrite srun_step by (cbn [N.sstep]; rewrite Sb, Db; reflexivity).
  erewrite srun_step by (cbn [N.sstep]; rewrite Sc, Dc; reflexivity).
  erewrite srun_step by reflexivity.
  rewrite Va, Vb, Vc.
  assert (Ec : ((0 * 10 + st / 100) * 10 + st / 10 mod 10) * 10 + st mod 10 = st).
  { pose proof (Nat.div_mod_eq st 10). pose proof (Nat.div_mod_eq (st / 10) 10).
    assert (st / 10 / 10 = st / 100) by (rewrite Nat.Div0.div_div; reflexivity). lia. }
  rewrite Ec.
  eapply NA.stext_fwd; [exact (reason_nocrlf _ Hr)|left; reflexivity|reflexivity].
Qed.

(** The C function, through [BridgeStatusLine.status_bridge] and the VST
    proof of [ngx_http_parse_status_line] in fv-nginx, agrees. *)
Theorem c_status_rser st reason z s0 : B.fresh s0 -> 100 <= st < 1000 -> matchb reason_phrase reason = true ->
  let x := s_HTTP11 ++ SP :: st_bytes st ++ SP :: reason ++ CRLF_b ++ z in
  let r := C.parse (ReqLineStep.zs x) 0 s0 in
  C.r_rc r = C.NGX_OK /\ C.r_pos r = Some (Z.of_nat (length x - length z)) /\
  C.r_major r = 1%Z /\ C.r_minor r = 1%Z /\ C.r_code r = Z.of_nat st.
Proof.
  intros F Hs Hr x r. pose proof (B.status_bridge x s0 F) as A. unfold x in A at 2.
  rewrite (srun_rser st reason z Hs Hr) in A. cbn [B.agree] in A.
  destruct A as (A1 & A2 & A3 & A4 & A5 & _). repeat split; assumption.
Qed.

(** ** RI05: header lines and the reason phrase *)

Lemma ltrim_len u : length (ltrim u) <= length u.
Proof. induction u as [|b u IH]; cbn; [lia|]. destruct (is_sp_htab b); cbn; lia. Qed.

Lemma ltrim_id u : length (ltrim u) = length u -> ltrim u = u.
Proof.
  destruct u as [|b u]; [reflexivity|]. cbn. destruct (is_sp_htab b) eqn:E; [|reflexivity].
  pose proof (ltrim_len u). intros L. cbn in L. lia.
Qed.

Lemma ltrim_sp_id u : ltrim u = u -> Deviation.ltrim_sp u = u.
Proof.
  destruct u as [|b u]; [reflexivity|]. cbn. destruct (is_sp_htab b) eqn:E.
  - intros L. pose proof (ltrim_len u). apply (f_equal (@length byte)) in L. cbn in L. lia.
  - intros _. unfold is_sp_htab in E. apply orb_false_iff in E as [E _]. rewrite E. reflexivity.
Qed.

Lemma trim_sp_id v : trim v = v -> Deviation.sp_trim v = v.
Proof.
  intros T. unfold trim, rtrim in T.
  assert (L1 : length (ltrim v) = length v).
  { apply Nat.le_antisymm; [apply ltrim_len|].
    apply (f_equal (@length byte)) in T. rewrite length_rev in T.
    pose proof (ltrim_len (rev (ltrim v))). rewrite length_rev in H. lia. }
  pose proof (ltrim_id _ L1) as E1. rewrite E1 in T.
  assert (L2 : length (ltrim (rev v)) = length (rev v)).
  { apply (f_equal (@length byte)) in T. rewrite !length_rev in T. rewrite length_rev. exact T. }
  pose proof (ltrim_id _ L2) as E2.
  unfold Deviation.sp_trim. rewrite (ltrim_sp_id _ E1), (ltrim_sp_id _ E2), rev_involutive. reflexivity.
Qed.

Definition vbyte_b (b : byte) : bool := negb (byte_eqb b x00) && negb (byte_eqb b CR) && negb (byte_eqb b LF).

Lemma vbyte_b_ok b : vbyte_b b = true -> H.vbyte b.
Proof.
  unfold vbyte_b, H.vbyte. rewrite !andb_true_iff, !negb_true_iff. intros [[A B] C].
  split; [|split]; intros ->; [discriminate A|discriminate B|discriminate C].
Qed.

Lemma field_facts n v : field_ok (n, v) = true ->
  n <> [] /\ Forall (fun b => Deviation.name_byte b = true) n /\ Forall H.vbyte v /\
  (forall n2, n <> N.s_HTTP_sl ++ n2) /\ Deviation.sp_trim v = v.
Proof.
  intros Hf. pose proof Hf as Hf'. unfold field_ok in Hf'. cbn [fst snd] in Hf'.
  rewrite !andb_true_iff in Hf'. destruct Hf' as [[Hn Hv] _]. apply matchb_spec in Hn, Hv.
  destruct (EnvoyReq.field_line_shape n v (ReqFwdDev.field_ok_ctl_wider _ Hf)) as (_ & Hne & _ & _ & Ht & _).
  split; [exact Hne|]. split; [refine (alpha_ok_sound _ _ _ _ Hn); vm_compute; reflexivity|].
  split.
  { assert (A : Forall (fun b => vbyte_b b = true) v) by (refine (alpha_ok_sound _ _ _ _ Hv); vm_compute; reflexivity).
    revert A. apply Forall_impl. exact vbyte_b_ok. }
  split; [|exact (trim_sp_id _ Ht)].
  intros n2 E. assert (A : Forall (fun b => negb (byte_eqb b x2f) = true) n)
    by (refine (alpha_ok_sound _ _ _ _ Hn); vm_compute; reflexivity).
  rewrite E, Forall_app in A. destruct A as [A _]. vm_compute in A.
  inversion A as [|? ? _ A1]; subst. inversion A1 as [|? ? _ A2]; subst. inversion A2 as [|? ? _ A3]; subst.
  inversion A3 as [|? ? _ A4]; subst. inversion A4 as [|? ? A5 _]; subst. discriminate A5.
Qed.

Lemma urun_ser fs z : forallb field_ok fs = true ->
  N.urun (N.UH H.HStart) (flat_map ser_field fs ++ CRLF_b ++ z) = N.UDone fs z.
Proof.
  induction fs as [|[n v] fs IH]; intros Hok; [reflexivity|].
  cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hf Hfs].
  destruct (field_facts n v Hf) as (Hne & Hn & Hv & Hh & Ht).
  assert (E : flat_map ser_field ((n, v) :: fs) ++ CRLF_b ++ z =
             n ++ COLON :: v ++ repeat CR 1 ++ LF :: (flat_map ser_field fs ++ CRLF_b ++ z)).
  { cbn [flat_map]. unfold ser_field at 1. cbn [fst snd]. unfold CRLF_b at 1. rewrite <- !app_assoc. cbn [app repeat]. rewrite <- ?app_assoc. reflexivity. }
  transitivity (N.urun (N.UH H.HStart) (n ++ COLON :: v ++ repeat CR 1 ++ LF :: (flat_map ser_field fs ++ CRLF_b ++ z)));
    [exact (f_equal (N.urun (N.UH H.HStart)) E)|].
  rewrite (N.line_fwd_u n v 1 _ Hne Hn Hv Hh), (IH Hfs). cbn [N.ucons]. rewrite !rev_involutive, Ht. reflexivity.
Qed.

Lemma after_sp_http l : after_sp (s_HTTP11 ++ SP :: l) = l.
Proof. reflexivity. Qed.

Lemma strip_eol_crlf u : strip_eol (u ++ [CR; LF]) = u.
Proof.
  unfold strip_eol. rewrite rev_app_distr. cbn [rev app].
  change (byte_eqb LF LF) with true. change (byte_eqb CR CR) with true. cbv iota beta. apply rev_involutive.
Qed.

Lemma sl_reason_rser st reason : st < 1000 ->
  sl_reason (s_HTTP11 ++ SP :: st_bytes st ++ SP :: reason ++ CRLF_b) = reason.
Proof.
  intros _. unfold sl_reason. rewrite after_sp_http.
  replace (st_bytes st ++ SP :: reason ++ CRLF_b) with ((st_bytes st ++ SP :: reason) ++ [CR; LF])
    by (rewrite <- app_assoc; reflexivity).
  rewrite strip_eol_crlf. reflexivity.
Qed.

(** ** RI06: the connection state *)

(** nginx closes when a Connection value contains "close" anywhere
    ([ngx_strlcasestrn] in [ngx_http_upstream_process_connection]). *)
Definition s_conn_n : bytes := N.s2b "connection".
Definition s_close_n : bytes := N.s2b "close".

Definition has_close (fs : list field) : bool :=
  existsb (fun f => bytes_eqb (lower (fst f)) s_conn_n && NgxReq.has_sub s_close_n (snd f)) fs.

Lemma uhandle_close fs : forall s s', N.uhandle_all s fs = Some s' -> N.u_close s' = N.u_close s || has_close fs.
Proof.
  induction fs as [|[n v] fs IH]; intros s s' H.
  - injection H as <-. cbn. rewrite orb_false_r. reflexivity.
  - cbn [N.uhandle_all] in H. destruct (N.uhandle s (n, v)) as [s1|] eqn:E1; [|discriminate].
    rewrite (IH _ _ H). cbn [has_close existsb fst snd]. unfold N.uhandle in E1. cbn [fst snd] in E1.
    destruct (bytes_eqb (lower n) (N.s2b "content-length")) eqn:Ec.
    + apply bytes_eqb_eq in Ec. rewrite Ec. destruct (_ || _); [discriminate|].
      destruct (NgxReq.atoof v); [|discriminate]. injection E1 as <-. cbn [N.u_close]. reflexivity.
    + destruct (bytes_eqb (lower n) (N.s2b "transfer-encoding")) eqn:Et.
      * apply bytes_eqb_eq in Et. rewrite Et. destruct (_ || _); [discriminate|].
        destruct (N.ieq v _); [|discriminate]. injection E1 as <-. cbn [N.u_close]. reflexivity.
      * unfold s_conn_n. destruct (bytes_eqb (lower n) (N.s2b "connection")) eqn:Ecn.
        -- injection E1 as <-. cbn [N.u_close andb]. unfold s_close_n. rewrite orb_assoc. reflexivity.
        -- injection E1 as <-. reflexivity.
Qed.

(** The Content-Length values nginx can represent ([ngx_atoof]: no
    overflow of [off_t]). *)
Definition CLFits (fs : list field) : Prop :=
  forall v, In v (field_values s_content_length fs) -> exists k, NgxReq.atoof v = Some k.

Lemma uhandle_ok fs : forall s, N.u_seen_te s = false -> field_values s_transfer_encoding fs = [] ->
  (N.u_seen_cl s = true -> field_values s_content_length fs = []) ->
  length (field_values s_content_length fs) <= 1 -> CLFits fs ->
  exists s', N.uhandle_all s fs = Some s'.
Proof.
  induction fs as [|[n v] fs IH]; intros s Hte Htf Hcl Hlen Hfit; [eexists; reflexivity|].
  cbn [N.uhandle_all]. rewrite NA.field_values_cons in Htf, Hlen, Hcl.
  assert (Hfit' : CLFits fs).
  { intros w Hw. apply Hfit. rewrite NA.field_values_cons. destruct (bytes_eqb (lower n) s_content_length); [right|]; exact Hw. }
  unfold N.uhandle at 1. cbn [fst snd].
  destruct (bytes_eqb (lower n) (N.s2b "content-length")) eqn:Ec.
  - rewrite <- NA.s_cl_b in Ec. rewrite Ec in Hlen, Hcl. cbn [length] in Hlen.
    destruct (N.u_seen_cl s) eqn:Es; [specialize (Hcl eq_refl); discriminate|].
    rewrite Hte. cbn [orb].
    destruct (Hfit v ltac:(rewrite NA.field_values_cons, Ec; left; reflexivity)) as [k Ek]. rewrite Ek.
    assert (Htf' : field_values s_transfer_encoding fs = []) by (pose proof Ec as E'; apply bytes_eqb_eq in E'; rewrite E' in Htf; exact Htf).
    apply IH; cbn [N.u_seen_te N.u_seen_cl]; [reflexivity|exact Htf'| |lia|exact Hfit'].
    intros _. destruct (field_values s_content_length fs); [reflexivity|cbn in Hlen; lia].
  - rewrite <- NA.s_cl_b in Ec. rewrite Ec in Hlen, Hcl.
    destruct (bytes_eqb (lower n) (N.s2b "transfer-encoding")) eqn:Et.
    + rewrite <- NA.s_te_b in Et. rewrite Et in Htf. discriminate.
    + rewrite <- NA.s_te_b in Et. rewrite Et in Htf.
      destruct (bytes_eqb (lower n) (N.s2b "connection")).
      * apply IH; cbn [N.u_seen_te N.u_seen_cl]; auto.
      * apply IH; auto.
Qed.

(** ** RI07: one serialised final response *)

Lemma rser_split r y : rser r ++ y =
  s_HTTP11 ++ SP :: st_bytes (rsp_status r) ++ SP :: rsp_reason r ++ CRLF_b ++
  (flat_map ser_field (rsp_fields r) ++ CRLF_b ++ rsp_body r ++ y).
Proof. unfold rser. rewrite <- !app_assoc. rewrite <- app_comm_cons. rewrite <- !app_assoc. rewrite <- app_comm_cons. rewrite <- !app_assoc. reflexivity. Qed.

Lemma rser_ok_facts m r : rser_ok m r = true ->
  rsp_version r = (1, 1) /\ 100 <= rsp_status r < 600 /\ matchb reason_phrase (rsp_reason r) = true /\
  forallb field_ok (rsp_fields r) = true /\ field_values s_transfer_encoding (rsp_fields r) = [] /\
  rsp_trailers r = [] /\ rframe_ok m r = true.
Proof.
  unfold rser_ok. rewrite !andb_true_iff. intros (((((((((V1 & V2) & S1) & S2) & Rp) & _) & Fo) & Te) & Tr) & Fr).
  apply Nat.eqb_eq in V1, V2. apply Nat.leb_le in S1. apply Nat.ltb_lt in S2.
  split; [destruct (rsp_version r); cbn in *; subst; reflexivity|]. split; [lia|]. split; [exact Rp|].
  split; [exact Fo|]. split; [destruct (field_values _ _); [reflexivity|discriminate]|].
  split; [destruct (rsp_trailers r); [reflexivity|discriminate]|exact Fr].
Qed.

Lemma firstn_len_app (a z : bytes) : firstn (length (a ++ z) - length z) (a ++ z) = a.
Proof. rewrite length_app. replace (length a + length z - length z) with (length a) by lia. apply HapChunked.firstn_app_len. Qed.

Lemma ngx_resp_rser lim eof m r y : rser_ok m r = true -> 200 <= rsp_status r -> bytes_eqb m s_CONNECT = false ->
  N.ngx_resp lim eof m (rser r ++ y) =
  match N.uhandle_all N.uix0 (rsp_fields r) with
  | None => N.NRErr
  | Some _ => N.NRAccept (1, 1) (rsp_status r) (rsp_fields r) (rsp_body r) y (has_close (rsp_fields r))
  end.
Proof.
  intros Ok Hst Hcn. destruct (rser_ok_facts m r Ok) as (Hv & Hs & Hr & Hf & Hte & Htr & Hfr).
  rewrite rser_split. unfold N.ngx_resp. cbn [N.ngx_resp_go].
  rewrite (srun_rser (rsp_status r) (rsp_reason r) _ ltac:(lia) Hr). cbv zeta.
  replace (rsp_status r =? 103) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [andb].
  rewrite (urun_ser _ _ Hf).
  destruct (N.uhandle_all N.uix0 (rsp_fields r)) as [s|] eqn:Eu; [|reflexivity].
  rewrite (uhandle_close _ _ _ Eu). cbn [N.u_close orb]. replace (1001 <=? 1 * 1000 + 1) with true by reflexivity.
  cbn [negb orb]. rewrite orb_false_r.
  replace (rsp_status r =? 101) with false by (symmetry; apply Nat.eqb_neq; lia).
  assert (Htun : tunnel m (rsp_status r) = false).
  { unfold tunnel. rewrite Hcn. replace (rsp_status r =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
  unfold rframe_ok, bodiless in Hfr. rewrite Htun in Hfr. cbn [orb] in Hfr.
  assert (Hnb : no_body m (rsp_status r) = (rsp_status r =? 204) || (rsp_status r =? 304) || bytes_eqb m N.s_HEAD_n).
  { unfold no_body. rewrite NA.s_head_eq.
    replace ((100 <=? rsp_status r) && (rsp_status r <? 200)) with false
      by (replace (rsp_status r <? 200) with false by (symmetry; apply Nat.ltb_ge; lia); rewrite andb_false_r; reflexivity).
    destruct (bytes_eqb m s_HEAD), (rsp_status r =? 204), (rsp_status r =? 304); reflexivity. }
  rewrite Hnb in Hfr.
  destruct ((rsp_status r =? 204) || (rsp_status r =? 304) || bytes_eqb m N.s_HEAD_n).
  - apply andb_true_iff in Hfr as [Hb _]. destruct (rsp_body r) eqn:Eb; [reflexivity|discriminate].
  - apply andb_true_iff in Hfr as [Hcl Hclk].
    destruct (proj2 (NA.uhandle_te _ _ _ Eu) eq_refl eq_refl) as [[Ets _]|[_ (v & Fte & _)]];
      [|rewrite Hte in Fte; discriminate].
    rewrite Ets.
    destruct (proj2 (NA.uhandle_cl _ _ _ Eu) eq_refl eq_refl) as [[_ Fcl]|(v & k & Ecl & Fcl & Ea)];
      [rewrite Fcl in Hcl; discriminate|].
    rewrite Ecl. unfold cl_ok in Hclk. rewrite Fcl in Hclk. apply andb_true_iff in Hclk as [_ Hn].
    apply Nat.eqb_eq in Hn. destruct (NgxReq.atoof_spec v k Ea) as (_ & _ & Hk).
    rewrite Hk, Hn. rewrite length_app. replace (length (rsp_body r) <=? length (rsp_body r) + length y) with true
      by (symmetry; apply Nat.leb_le; lia).
    rewrite HapChunked.firstn_app_len, HapChunked.skipn_app_len. reflexivity.
Qed.

Definition status_line (r : response) : bytes :=
  s_HTTP11 ++ SP :: st_bytes (rsp_status r) ++ SP :: rsp_reason r ++ CRLF_b.

Lemma status_line_split r z :
  s_HTTP11 ++ SP :: st_bytes (rsp_status r) ++ SP :: rsp_reason r ++ CRLF_b ++ z = status_line r ++ z.
Proof. unfold status_line. rewrite <- !app_assoc. rewrite <- app_comm_cons. rewrite <- !app_assoc. rewrite <- app_comm_cons. rewrite <- !app_assoc. reflexivity. Qed.

Lemma final_line_rser n m r y : rser_ok m r = true -> 200 <= rsp_status r ->
  final_line (S n) (rser r ++ y) = status_line r.
Proof.
  intros Ok Hst. destruct (rser_ok_facts m r Ok) as (_ & Hs & Hr & _).
  cbn [final_line]. rewrite rser_split.
  rewrite (srun_rser (rsp_status r) (rsp_reason r) _ ltac:(lia) Hr).
  replace (rsp_status r =? 103) with false by (symmetry; apply Nat.eqb_neq; lia).
  rewrite status_line_split. apply firstn_len_app.
Qed.

Lemma ngx_exchange_cons eof up m b l : ngx_exchange eof up m (b :: l) =
  match N.ngx_resp ngx_lim eof m (b :: l) with
  | N.NRAccept ver st fs bd r close =>
      Ok ([mkResponse ver st (sl_reason (final_line (S (length (b :: l))) (b :: l))) fs bd []],
          if close then Response.CClose else Response.CKeep) r
  | N.NRTunnel st fs r =>
      Ok ([mkResponse (1, 1) st (sl_reason (final_line (S (length (b :: l))) (b :: l))) fs [] []], Response.CTunnel) r
  | N.NRErr => Err 502
  | N.NRMore => More
  end.
Proof. reflexivity. Qed.

(** RI07: nginx reads a serialised final response (not to CONNECT) back
    exactly: the same response, stopping right after it, keeping the
    connection unless a Connection value contains "close".  It fails
    only where [ngx_http_upstream_headers_in]'s handlers refuse the
    fields (a Content-Length [ngx_atoof] cannot represent). *)
Theorem ngx_exchange_rser eof up m r y : rser_ok m r = true -> 200 <= rsp_status r -> bytes_eqb m s_CONNECT = false ->
  ngx_exchange eof up m (rser r ++ y) =
  match N.uhandle_all N.uix0 (rsp_fields r) with
  | None => Err 502
  | Some _ => Ok ([r], if has_close (rsp_fields r) then Response.CClose else Response.CKeep) y
  end.
Proof.
  intros Ok Hst Hcn.
  destruct (rser_ok_facts m r Ok) as (Hv & Hs & Hr & _ & _ & Htr & _).
  assert (E : exists b l, rser r ++ y = b :: l) by (rewrite rser_split; do 2 eexists; reflexivity).
  destruct E as (b & l & E). rewrite E, ngx_exchange_cons, <- E.
  rewrite (ngx_resp_rser ngx_lim eof m r y Ok Hst Hcn).
  destruct (N.uhandle_all N.uix0 (rsp_fields r)); [|reflexivity].
  rewrite (final_line_rser _ m r y Ok Hst). unfold status_line. rewrite (sl_reason_rser (rsp_status r) (rsp_reason r) ltac:(lia)).
  destruct r as [ver st rs fs bd tr]. cbn [rsp_version rsp_trailers rsp_status rsp_reason rsp_fields rsp_body] in *.
  subst ver tr. reflexivity.
Qed.

Corollary ngx_exchange_rser_ok eof up m r y : rser_ok m r = true -> 200 <= rsp_status r -> bytes_eqb m s_CONNECT = false ->
  CLFits (rsp_fields r) ->
  ngx_exchange eof up m (rser r ++ y) = Ok ([r], if has_close (rsp_fields r) then Response.CClose else Response.CKeep) y.
Proof.
  intros Ok Hst Hcn Hfit. rewrite (ngx_exchange_rser eof up m r y Ok Hst Hcn).
  destruct (rser_ok_facts m r Ok) as (_ & _ & _ & _ & Hte & _ & Hfr).
  assert (L : length (field_values s_content_length (rsp_fields r)) <= 1).
  { unfold rframe_ok in Hfr. destruct (bodiless m (rsp_status r)).
    - rewrite !andb_true_iff in Hfr. destruct Hfr as (_ & _ & Hc). unfold cl_fwd_ok in Hc.
      apply andb_true_iff in Hc as [_ Hc]. apply Nat.leb_le in Hc. exact Hc.
    - apply andb_true_iff in Hfr as [_ Hc]. unfold cl_ok in Hc.
      destruct (field_values s_content_length (rsp_fields r)) as [|? [|]]; cbn; [lia|lia|discriminate]. }
  destruct (uhandle_ok (rsp_fields r) N.uix0 eq_refl Hte (fun H => ltac:(discriminate H)) L Hfit) as [s' Es].
  rewrite Es. reflexivity.
Qed.

(** The RFC reader on the same bytes, with its connection state. *)
Lemma resp_exec_conn rp eof m x r y c : Resp rp eof m x r y c ->
  exists r' c0, resp_exec rp eof (S (length x)) m x = Ok (r', conn_exec c0 (snd (rsp_version r)) (rsp_fields r')) y /\
    rsp_sim r r' /\ conn_ok c0 (snd (rsp_version r)) (rsp_fields r) c.
Proof.
  intros H. inversion H as [x0 maj minor st rs fs x1 body tr x0' c0 c1 Hh Hmaj Hb Hc]; subst.
  unfold resp_exec. destruct (rhead_exec_complete rp _ _ _ _ _ _ Hh (S (length x)) ltac:(lia)) as (fs' & Eh & Hs).
  rewrite Eh. simpl. pose proof (RHead_length _ _ _ _ _ _ _ Hh).
  destruct (rbody_exec_complete rp _ _ _ _ _ _ _ _ _ _ _ Hb Hs (S (length x))) as (tr' & Eb & Ht); [lia|].
  rewrite Eb. simpl. exists (mkResponse (1, minor) st rs fs' body tr'), c0.
  split; [reflexivity|]. split; [repeat split; auto|exact Hc].
Qed.

Lemma spec_exchange_rser rp eof up m r y : rser_ok m r = true -> 200 <= rsp_status r -> bytes_eqb m s_CONNECT = false ->
  exists r', spec_exchange rp eof up m (rser r ++ y) =
             Ok ([r'], if persistent 1 (rsp_fields r) then Response.CKeep else Response.CClose) y /\ rsp_sim r r'.
Proof.
  intros Ok Hst Hcn. destruct (rser_ok_facts m r Ok) as (Hv & _).
  pose proof (Resp_mono rstrict rp (rprofile_le_strict rp) _ _ _ _ _ _ (rser_roundtrip m r eof y Ok)) as HR.
  assert (Htun : tunnel m (rsp_status r) = false).
  { unfold tunnel. rewrite Hcn. replace (rsp_status r =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
  rewrite Htun in HR.
  destruct (resp_exec_conn _ _ _ _ _ _ _ HR) as (r' & c0 & E & Sim & Cok).
  exists r'. split; [|exact Sim].
  unfold spec_exchange. cbn [exchange_exec]. rewrite E.
  assert (Hs' : rsp_status r' = rsp_status r) by (symmetry; apply Sim).
  replace (interim_up up (rsp_status r')) with false.
  2:{ symmetry. unfold interim_up, interim. rewrite Hs'.
      replace (rsp_status r <? 200) with false by (symmetry; apply Nat.ltb_ge; lia).
      replace (rsp_status r =? 101) with false by (symmetry; apply Nat.eqb_neq; lia).
      rewrite andb_false_r, andb_false_r. reflexivity. }
  destruct Sim as (_ & _ & _ & Hfs & _).
  assert (P : persistent 1 (rsp_fields r') = persistent 1 (rsp_fields r)) by (symmetry; apply Client.persistent_sim; exact Hfs).
  replace (snd (rsp_version r)) with 1 in * by (rewrite Hv; reflexivity).
  destruct c0; cbn [conn_ok conn_exec] in *; try rewrite P.
  - destruct Cok as [Ec|[Ec Hp]]; [|rewrite Hp; reflexivity].
    destruct (persistent 1 (rsp_fields r)); [discriminate|reflexivity].
  - destruct (persistent 1 (rsp_fields r)); [discriminate|reflexivity].
  - destruct (persistent 1 (rsp_fields r)); discriminate.
Qed.

(** ** RI03: the exchange reader and the single-response model *)

(** [ngx_exchange] reads exactly what [ngx_resp] reads: the response
    record adds the reason phrase (observed from the status line) and no
    trailers; the connection state is [ngx_resp]'s close flag, or a
    tunnel.  Every exchange is one response: nginx keeps no interim
    responses (a 103 is skipped, any other status ends the exchange). *)
Theorem ngx_exchange_resp eof up m x rs c x' : ngx_exchange eof up m x = Ok (rs, c) x' ->
  x <> [] /\ exists ver st fs b,
    rs = [mkResponse ver st (sl_reason (final_line (S (length x)) x)) fs b []] /\
    ((exists close, N.ngx_resp ngx_lim eof m x = N.NRAccept ver st fs b x' close /\
                    c = if close then Response.CClose else Response.CKeep) \/
     (N.ngx_resp ngx_lim eof m x = N.NRTunnel st fs x' /\ c = Response.CTunnel /\ ver = (1, 1) /\ b = [])).
Proof.
  destruct x as [|b0 l]; [destruct eof; discriminate|]. rewrite ngx_exchange_cons.
  intros X. split; [discriminate|].
  destruct (N.ngx_resp ngx_lim eof m (b0 :: l)) as [ver st fs b r close|st fs r| |]; try discriminate;
    injection X as <- <- <-.
  - exists ver, st, fs, b. split; [reflexivity|]. left. exists close. auto.
  - exists (1, 1), st, fs, []. split; [reflexivity|]. right. auto.
Qed.

Theorem resp_ngx_exchange eof up m x ver st fs b r close : x <> [] ->
  N.ngx_resp ngx_lim eof m x = N.NRAccept ver st fs b r close ->
  ngx_exchange eof up m x =
    Ok ([mkResponse ver st (sl_reason (final_line (S (length x)) x)) fs b []],
        if close then Response.CClose else Response.CKeep) r.
Proof. destruct x as [|b0 l]; [congruence|]. intros _ E. rewrite ngx_exchange_cons, E. reflexivity. Qed.

Corollary ngx_exchange_single eof up m x rs c x' : ngx_exchange eof up m x = Ok (rs, c) x' -> length rs = 1.
Proof. intros X. destruct (ngx_exchange_resp _ _ _ _ _ _ _ X) as (_ & ver & st & fs & b & -> & _). reflexivity. Qed.

Lemma ngx_exchange_err eof up m x : x <> [] ->
  (ngx_exchange eof up m x = Err 502 <-> N.ngx_resp ngx_lim eof m x = N.NRErr) /\
  (ngx_exchange eof up m x = More <-> N.ngx_resp ngx_lim eof m x = N.NRMore).
Proof.
  destruct x as [|b0 l]; [congruence|]. intros _. rewrite ngx_exchange_cons.
  destruct (N.ngx_resp ngx_lim eof m (b0 :: l)); split; split; intros H; try discriminate; reflexivity.
Qed.

(** ** RI07: where the exchange semantics differ *)

Definition r103 : response := mkResponse (1, 1) 103 (N.s2b "Early Hints") [] [] [].
Definition rX : response :=
  mkResponse (1, 1) 200 (N.s2b "OK") [ExpectResp.fCL1; (N.s2b "Connection", N.s2b "x-close")] (N.s2b "B") [].
Definition a0 : request := got RW.t12 0 0.
Definition a1 : request := got RW.t16 0 1.

Lemma ok103 : server_ok a0 [r103; RW.rA] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma okX : server_ok a1 [rX] = true.
Proof. vm_compute. reflexivity. Qed.

(** A 100 followed by the final response: nginx waits for the upstream
    to close, then reads the 100 as the final response and the real
    final response as its content. *)
Theorem ngx_reads_100 up :
  ngx_exchange false up (req_method a0) (concat (map rser [RW.r100; RW.rA])) = More /\
  ngx_exchange true up (req_method a0) (concat (map rser [RW.r100; RW.rA])) =
    Ok ([mkResponse (1, 1) 100 (N.s2b "Continue") [] (rser RW.rA) []], Response.CClose) [].
Proof. split; vm_compute; reflexivity. Qed.

(** A 103 followed by the final response: nginx drops the 103. *)
Theorem ngx_drops_103 eof up :
  ngx_exchange eof up (req_method a0) (concat (map rser [r103; RW.rA])) = Ok ([RW.rA], Response.CKeep) [].
Proof. destruct eof; vm_compute; reflexivity. Qed.

(** "x-close" is not the connection option "close", but contains it:
    nginx closes, the RFC reader keeps the connection. *)
Theorem ngx_conn_substring eof up rp :
  ngx_exchange eof up (req_method a1) (rser rX) = Ok ([rX], Response.CClose) [] /\
  exists r', spec_exchange rp eof up (req_method a1) (rser rX) = Ok ([r'], Response.CKeep) [] /\ rsp_sim rX r'.
Proof.
  split; [destruct eof; vm_compute; reflexivity|].
  assert (Ok : rser_ok (req_method a1) rX = true) by (vm_compute; reflexivity).
  destruct (spec_exchange_rser rp eof up (req_method a1) rX [] Ok ltac:(cbn; lia) ltac:(vm_compute; reflexivity))
    as (r' & E & S). rewrite List.app_nil_r in E. exists r'. split; [|exact S].
  rewrite E. replace (persistent 1 (rsp_fields rX)) with true by (vm_compute; reflexivity). reflexivity.
Qed.

(** ** RI08: the contract *)

(** nginx's reader does not meet the restricted contract, whatever the
    profile: the "x-close" response is in [ResponseDomain]. *)
Theorem ngx_not_refines_on rp : ~ ExchangeRefinesOn ResponseDomain ngx_exchange rp.
Proof.
  intros H.
  assert (Dx : ResponseDomain false (offers_upgrade a1) (req_method a1) (concat (map rser [rX]) ++ []))
    by exact (RDAns _ _ _ a1 [rX] [] okX eq_refl eq_refl ImplRC.btail_nil).
  replace (concat (map rser [rX]) ++ []) with (rser rX) in Dx by (cbn [map concat]; rewrite !List.app_nil_r; reflexivity).
  destruct (ngx_conn_substring false (offers_upgrade a1) rp) as [Xn (r' & Xs & _)].
  destruct (H _ _ _ _ _ _ _ Dx Xn) as (rs' & Xs' & _). rewrite Xs in Xs'. discriminate Xs'.
Qed.

(** nginx's reader made to refuse (502) the three cases where it parts
    from the RFC reader on the domain: an interim status (1xx), a
    CONNECT exchange, and a Connection value whose "close" substring
    test disagrees with the RFC's "close" option. *)
Definition conn_agrees (r : response) : bool :=
  Bool.eqb (has_close (rsp_fields r)) (negb (persistent (snd (rsp_version r)) (rsp_fields r))).

Definition ngx_guarded : xreader := fun eof up m x =>
  if bytes_eqb m s_CONNECT then Err 502 else
  let go := match ngx_exchange eof up m x with
            | Ok ([r], c) rest => if conn_agrees r then Ok ([r], c) rest else Err 502
            | o => o
            end in
  match N.srun N.SStart x with
  | N.SOk _ _ code _ => if (100 <=? code) && (code <? 200) then Err 502 else go
  | _ => go
  end.

Lemma srun_rser_r m r z : rser_ok m r = true ->
  N.srun N.SStart (rser r ++ z) = N.SOk 1 1 (rsp_status r) (flat_map ser_field (rsp_fields r) ++ CRLF_b ++ rsp_body r ++ z).
Proof.
  intros Ok. destruct (rser_ok_facts m r Ok) as (_ & Hs & Hr & _).
  rewrite rser_split. apply srun_rser; [lia|exact Hr].
Qed.

Lemma ngx_exchange_nil_not_ok eof up m rs c x' : ngx_exchange eof up m [] <> Ok (rs, c) x'.
Proof. destruct eof; discriminate. Qed.

Theorem guarded_refines_on rp : ExchangeRefinesOn ResponseDomain ngx_guarded rp.
Proof.
  intros eof up m x rs c x' Dx X. unfold ngx_guarded in X.
  destruct (bytes_eqb m s_CONNECT) eqn:Ecn; [discriminate|]. cbv zeta in X.
  destruct Dx as [a ans y Ok Eu Em Ty|a cur Eu Em Fi|].
  - subst m. pose proof Ok as Ok'. unfold server_ok in Ok'. rewrite !andb_true_iff in Ok'.
    destruct Ok' as [[Hsh Hall] _].
    destruct ans as [|r0 rest]; [discriminate|].
    assert (Or : rser_ok (req_method a) r0 = true).
    { apply one_ok_rser. cbn [forallb] in Hall. apply andb_true_iff in Hall. tauto. }
    replace (concat (map rser (r0 :: rest)) ++ y) with (rser r0 ++ (concat (map rser rest) ++ y)) in X
      by (cbn [map concat]; rewrite app_assoc; reflexivity).
    rewrite (srun_rser_r _ _ _ Or) in X.
    destruct (rser_ok_facts _ _ Or) as (Hv & Hs & _).
    destruct ((100 <=? rsp_status r0) && (rsp_status r0 <? 200)) eqn:E1; [discriminate|].
    assert (Hst : 200 <= rsp_status r0).
    { apply andb_false_iff in E1 as [E1|E1]; [apply Nat.leb_gt in E1; lia|apply Nat.ltb_ge in E1; lia]. }
    assert (Er : rest = []).
    { destruct rest as [|r1 rest]; [reflexivity|]. exfalso. cbn [shape_ok] in Hsh.
      unfold interim in Hsh. replace (rsp_status r0 <? 200) with false in Hsh by (symmetry; apply Nat.ltb_ge; lia).
      rewrite andb_false_r in Hsh. discriminate Hsh. }
    subst rest. cbn [map concat app] in X.
    rewrite (ngx_exchange_rser eof up (req_method a) r0 y Or Hst Ecn) in X.
    destruct (N.uhandle_all N.uix0 (rsp_fields r0)); [|discriminate].
    destruct (conn_agrees r0) eqn:Eca; [|discriminate]. injection X as <- <- <-.
    destruct (spec_exchange_rser rp eof up (req_method a) r0 y Or Hst Ecn) as (r' & E & S).
    exists [r']. split; [|constructor; [exact S|constructor]].
    replace (concat (map rser [r0]) ++ y) with (rser r0 ++ y) by (cbn; rewrite List.app_nil_r; reflexivity).
    rewrite E. unfold conn_agrees in Eca. rewrite Hv in Eca. cbn [snd] in Eca.
    apply Bool.eqb_prop in Eca. rewrite Eca. destruct (persistent 1 (rsp_fields r0)); reflexivity.
  - destruct cur as [|r0 cur]; cbn [map concat] in X.
    + cbn [N.srun] in X. destruct (ngx_exchange eof up m []) eqn:E; try discriminate.
      destruct eof; discriminate E.
    + inversion Fi as [|? ? [Hi Ho] _]; subst.
      rewrite (srun_rser_r _ _ _ (one_ok_rser _ _ Ho)) in X.
      unfold interim in Hi. apply andb_true_iff in Hi as [Hi _]. rewrite Hi in X. discriminate.
  - cbn [N.srun] in X. destruct (ngx_exchange eof up m []) eqn:E; try discriminate.
    destruct eof; discriminate E.
Qed.

(** ** RI09: coverage *)

(** On a final response of the domain, outside CONNECT, whose
    Connection header nginx and the RFC read alike and whose
    Content-Length nginx can parse, the guarded reader reads it. *)
Lemma guarded_rser eof up m r y : rser_ok m r = true -> 200 <= rsp_status r -> bytes_eqb m s_CONNECT = false ->
  CLFits (rsp_fields r) -> conn_agrees r = true ->
  ngx_guarded eof up m (rser r ++ y) = Ok ([r], if has_close (rsp_fields r) then Response.CClose else Response.CKeep) y.
Proof.
  intros Ok Hst Hcn Hfit Hca. unfold ngx_guarded. rewrite Hcn. cbv zeta.
  rewrite (srun_rser_r _ _ _ Ok).
  replace ((100 <=? rsp_status r) && (rsp_status r <? 200)) with false
    by (symmetry; apply andb_false_iff; right; apply Nat.ltb_ge; lia).
  rewrite (ngx_exchange_rser_ok eof up m r y Ok Hst Hcn Hfit), Hca. reflexivity.
Qed.

(** The coverage domain: a single final answer, not to CONNECT, with
    the two header readings agreeing.  It is defined from the request,
    the answer and nginx's parser alone, without [ngx_guarded]. *)
Inductive CoverDomain : bool -> bool -> bytes -> bytes -> Prop :=
| CD eof a r y : server_ok a [r] = true -> 200 <= rsp_status r ->
    bytes_eqb (req_method a) s_CONNECT = false -> conn_agrees r = true -> CLFits (rsp_fields r) -> BTail y ->
    CoverDomain eof (offers_upgrade a) (req_method a) (rser r ++ y).

Lemma one_ok_single a r : server_ok a [r] = true -> rser_ok (req_method a) r = true.
Proof.
  intros Ok. unfold server_ok in Ok. rewrite !andb_true_iff in Ok. destruct Ok as [[_ Hall] _].
  apply one_ok_rser. cbn [forallb] in Hall. apply andb_true_iff in Hall. tauto.
Qed.

Theorem cover_sub eof up m x : CoverDomain eof up m x -> ResponseDomain eof up m x.
Proof.
  intros [eof' a r y Ok Hst Hcn Hca Hfit Ty].
  replace (rser r ++ y) with (concat (map rser [r]) ++ y) by (cbn [map concat]; rewrite List.app_nil_r; reflexivity).
  exact (RDAns _ _ _ a [r] y Ok eq_refl eq_refl Ty).
Qed.

Theorem guarded_adequate rp : ExchangeAdequate ngx_guarded rp CoverDomain.
Proof.
  intros eof up m x rs c x' D E. destruct D as [eof a r y Ok Hst Hcn Hca Hfit Ty].
  pose proof (one_ok_single a r Ok) as Or.
  destruct (spec_exchange_rser rp eof (offers_upgrade a) (req_method a) r y Or Hst Hcn) as (r' & E' & _).
  rewrite E' in E. injection E as <- <- <-. exists [r].
  rewrite (guarded_rser eof _ _ r y Or Hst Hcn Hfit Hca).
  destruct (rser_ok_facts _ _ Or) as (Hv & _).
  unfold conn_agrees in Hca. rewrite Hv in Hca. cbn [snd] in Hca. apply Bool.eqb_prop in Hca.
  rewrite Hca. destruct (persistent 1 (rsp_fields r)); reflexivity.
Qed.

(** The domain holds an ordinary 200 with a Content-Length body. *)
Lemma rB_fits : CLFits (rsp_fields RW.rB).
Proof.
  intros v Hv. vm_compute in Hv. destruct Hv as [<-|[]]. eexists. vm_compute. reflexivity.
Qed.

Theorem cover_nonempty eof : CoverDomain eof (offers_upgrade a1) (req_method a1) (rser RW.rB).
Proof.
  rewrite <- (List.app_nil_r (rser RW.rB)).
  apply CD; [exact RW.ok1|vm_compute; lia|vm_compute; reflexivity|vm_compute; reflexivity|exact rB_fits|exact ImplRC.btail_nil].
Qed.

Theorem guarded_not_vacuous eof :
  ngx_guarded eof (offers_upgrade a1) (req_method a1) (rser RW.rB) = Ok ([RW.rB], Response.CKeep) [].
Proof. destruct eof; vm_compute; reflexivity. Qed.

(** Adequacy on the coverage domain excludes every reader that never
    reads, the never-reading reader of RC among them. *)
Theorem cover_excludes_refuse xr rp :
  ExchangeAdequate xr rp CoverDomain -> exists eof up m x rs c x', CoverDomain eof up m x /\ xr eof up m x = Ok (rs, c) x'.
Proof.
  intros Ha. pose proof (cover_nonempty false) as D.
  assert (Or : rser_ok (req_method a1) RW.rB = true) by exact (one_ok_single _ _ RW.ok1).
  destruct (spec_exchange_rser rp false (offers_upgrade a1) (req_method a1) RW.rB [] Or ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity))
    as (r' & E & _).
  rewrite <- (List.app_nil_r (rser RW.rB)) in D.
  destruct (Ha _ _ _ _ _ _ _ D E) as (rs & X).
  do 7 eexists. split; [exact D|exact X].
Qed.

Corollary never_not_cover rp : ~ ExchangeAdequate RW.xnever rp CoverDomain.
Proof. intros Ha. destruct (cover_excludes_refuse _ _ Ha) as (? & ? & ? & ? & ? & ? & ? & _ & X). discriminate X. Qed.

(** What the guard gives up: the three divergences are in
    [ResponseDomain] and the guarded reader refuses each of them. *)
Theorem guarded_refuses eof up :
  ngx_guarded eof up (req_method a0) (concat (map rser [RW.r100; RW.rA])) = Err 502 /\
  ngx_guarded eof up (req_method a0) (concat (map rser [r103; RW.rA])) = Err 502 /\
  ngx_guarded eof up (req_method a1) (rser rX) = Err 502.
Proof. destruct eof; repeat split; vm_compute; reflexivity. Qed.

(** ** RI10: the end-to-end theorem for nginx's guarded reader *)

From FvNgxBridge Require ImplScope ImplPool ImplSD ImplEA2.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplSD FvNgxBridge.ImplEA FvNgxBridge.ImplEA2
  FvNgxBridge.ImplEA3 FvNgxBridge.ImplBi FvNgxBridge.ImplExact.
Module S := FvNgxBridge.ImplScope.

Theorem guarded_xsafe early hostv part prof x :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  IR bst binit (BStep early hostv part (spec_full_mr prof) ngx_guarded) x -> DepB x ->
  XSafe early hostv part prof (boix x).
Proof.
  intros Hc Hp. exact (ImplRC.bi_impl_secure_exact_on early hostv part prof rstrict ngx_guarded x Hc Hp (guarded_refines_on rstrict)).
Qed.
