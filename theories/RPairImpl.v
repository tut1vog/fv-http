(** * The response direction for the modelled implementations

    [RPair] reduces "no response desynchronisation through a pair" to two
    facts: the back end's writes are [rw_ok], and the front end's response
    parser is [rfaithful].  This file proves both for the implementations
    that have models.

    Front ends (readers):
    - nginx 1.31.10 reading an upstream response ([NgxResp.ngx_resp]):
      [rfaithful_ngx].  The HTTP/0.9 fallback never fires on a written
      status line ([srun_oser]).
    - HAProxy 3.5.0 ([HapResp.hap_resp]): [rfaithful_hap].
    - Pingora 0.9.1 ([PingoraResp.pg_resp]): [rfaithful_pg].
    - Node.js 26.15.0 as an HTTP client, llhttp ([LlhttpResp.ll_resp]):
      [rfaithful_node].
    Each comes from the implementation's agreement theorem against the
    RFC client ([NgxRespAgree.ngx_resp_agree], [HapResp.hap_resp_agree],
    [PingoraRespAgree.pg_resp_agree], [LlhttpResp.node_resp_agree]) and
    [FwdSer.oser_roundtrip]; the hypotheses of those theorems that exclude
    known deviations (CONNECT, interim responses, odd Transfer-Encoding
    values) are all discharged by [rw_ok].

    Back ends (writers):
    - nginx writing a proxied response to its client ([NgxFwd.ngx_emit]):
      [ngx_writes_ok].
    - HAProxy ([HapFwd.hap_fwd]): [hap_writes_ok].

    Pair theorems (both directions, one connection): [rpair_*]. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Response H1Ser RSer FwdSer ReqFwd RPair.
From FvHttp Require NgxReq NgxReqLine HapReqLine NgxResp NgxRespAgree HapResp PingoraResp PingoraRespAgree
  Llhttp LlhttpResp NgxFwd HapFwd.
Import ListNotations.

(** ** Digits of a written status code *)

Lemma dg_digit k : k < 10 -> NgxResp.digit (dg k) = true /\ NgxResp.dv (dg k) = k.
Proof.
  intros H. do 10 (destruct k as [|k]; [vm_compute; split; reflexivity|]). lia.
Qed.

Lemma code_digits code : code < 1000 ->
  (NgxResp.dv (dg (code / 100)) * 10 + NgxResp.dv (dg (code / 10 mod 10))) * 10 + NgxResp.dv (dg (code mod 10)) = code.
Proof.
  intros H.
  assert (H1 : code / 100 < 10) by (apply Nat.Div0.div_lt_upper_bound; lia).
  rewrite (proj2 (dg_digit _ H1)), (proj2 (dg_digit _ (Nat.mod_upper_bound _ 10 ltac:(lia)))),
    (proj2 (dg_digit _ (Nat.mod_upper_bound _ 10 ltac:(lia)))).
  pose proof (Nat.div_mod_eq code 10). pose proof (Nat.div_mod_eq (code / 10) 10).
  assert (H3 : code / 10 / 10 = code / 100) by (rewrite Nat.Div0.div_div; reflexivity).
  rewrite H3 in H2. lia.
Qed.

Lemma nocrlf_reason : alpha_ok HapReqLine.nocrlf reason_phrase = true.
Proof. vm_compute. reflexivity. Qed.

(** ** nginx reads a written status line *)

Lemma srun_oser v minor code rs x1 :
  ver_ok v minor -> code < 1000 -> matches reason_phrase rs ->
  NgxResp.srun NgxResp.SStart (v ++ SP :: st_bytes code ++ SP :: rs ++ CRLF_b ++ x1) =
  NgxResp.SOk 1 minor code x1.
Proof.
  intros Hv Hc Hr.
  assert (H1 : code / 100 < 10) by (apply Nat.Div0.div_lt_upper_bound; lia).
  destruct (dg_digit _ H1) as [Da _].
  destruct (dg_digit (code / 10 mod 10) (Nat.mod_upper_bound _ 10 ltac:(lia))) as [Db _].
  destruct (dg_digit (code mod 10) (Nat.mod_upper_bound _ 10 ltac:(lia))) as [Dc _].
  pose proof (alpha_ok_sound _ _ _ nocrlf_reason Hr) as Hn.
  assert (E : forall maj mi, NgxResp.srun (NgxResp.SCode maj mi 0 0) (st_bytes code ++ SP :: rs ++ CRLF_b ++ x1) =
                            NgxResp.SOk maj mi code x1).
  { intros maj mi. unfold st_bytes. cbn [app NgxResp.srun NgxResp.sstep].
    rewrite (NgxRespAgree.digit_not_sp _ Da), Da. cbn [Nat.eqb NgxResp.srun NgxResp.sstep].
    rewrite (NgxRespAgree.digit_not_sp _ Db), Db. cbn [Nat.eqb NgxResp.srun NgxResp.sstep].
    rewrite (NgxRespAgree.digit_not_sp _ Dc), Dc. cbn [Nat.eqb NgxResp.srun NgxResp.sstep].
    change (byte_eqb SP SP) with true. cbn [orb NgxResp.srun].
    replace ((0 * 10 + NgxResp.dv (dg (code / 100))) * 10) with (NgxResp.dv (dg (code / 100)) * 10) by lia.
    rewrite code_digits by exact Hc.
    exact (NgxRespAgree.stext_fwd _ _ _ rs [CR; LF] x1 _ Hn (or_introl eq_refl) eq_refl). }
  destruct Hv as [[-> ->]|[-> ->]]; exact (E _ _).
Qed.

(** [ngx_resp] reads the version of the status line when it parses. *)
Lemma ngx_resp_ver lim eof m x maj mi code x1 ver code' fs b r c :
  NgxResp.srun NgxResp.SStart x = NgxResp.SOk maj mi code x1 -> code <> 103 ->
  NgxResp.ngx_resp lim eof m x = NgxResp.NRAccept ver code' fs b r c -> ver = (maj, mi).
Proof.
  intros Hs Hc H. unfold NgxResp.ngx_resp in H. cbn [NgxResp.ngx_resp_go] in H. rewrite Hs in H.
  replace (code =? 103) with false in H by (symmetry; apply Nat.eqb_neq; exact Hc). cbn [andb] in H.
  repeat (match type of H with context [match ?e with _ => _ end] => destruct e end; try discriminate);
    try (injection H; intros; subst; reflexivity);
    try (destruct eof; discriminate).
Qed.

(** nginx refuses an upstream that closes before sending anything
    ([ngx_http_upstream_process_header]: "upstream prematurely closed
    connection"); the HTTP/0.9 fallback needs at least one byte. *)
Definition rd_ngx (lim : nat) : rreader := fun eof m x =>
  match x with
  | [] => None
  | _ :: _ =>
      match NgxResp.ngx_resp lim eof m x with
      | NgxResp.NRAccept _ code _ b r c => Some (code, b, r, negb c)
      | _ => None
      end
  end.

Lemma rfaithful_ngx lim : rfaithful (rd_ngx lim).
Proof.
  split; [reflexivity|].
  intros w eof y Hw Hc.
  unfold rd_ngx.
  destruct (rw_bytes w ++ y) as [|b0 x0] eqn:Ex; [exact I|]. rewrite <- Ex.
  destruct (rw_strict w eof y Hw Hc) as [c0 HR].
  destruct Hw as (Hx & Hv & [Hlo Hhi] & Hcn & Hr & Htr & Hfs & Hte & Hf).
  destruct (NgxResp.ngx_resp lim eof (rw_m w) (rw_bytes w ++ y)) as [ver code fs b r c| | |] eqn:E; try exact I.
  assert (Hs : NgxResp.srun NgxResp.SStart (rw_bytes w ++ y) =
               NgxResp.SOk 1 (rw_minor w) (rw_code w)
                 (flat_map ser_field (rw_fs w) ++ CRLF_b ++ opayload (rw_hx w) (rw_fr w) (rw_body w) ++ y)).
  { unfold rw_bytes, oser. apply matchb_spec in Hr.
    replace ((rw_v w ++ SP :: st_bytes (rw_code w) ++ SP :: rw_rs w ++ CRLF_b ++ flat_map ser_field (rw_fs w) ++
              CRLF_b ++ opayload (rw_hx w) (rw_fr w) (rw_body w)) ++ y)
      with (rw_v w ++ SP :: st_bytes (rw_code w) ++ SP :: rw_rs w ++ CRLF_b ++
            (flat_map ser_field (rw_fs w) ++ CRLF_b ++ opayload (rw_hx w) (rw_fr w) (rw_body w) ++ y))
      by (repeat (cbn [app]; repeat rewrite <- app_assoc); reflexivity).
    apply srun_oser; assumption. }
  pose proof (ngx_resp_ver _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs ltac:(lia) E) as Ever.
  destruct (NgxRespAgree.ngx_resp_agree rstrict lim eof (rw_m w) (rw_bytes w ++ y) ver code fs b r c _ y c0
              ReqFwd.strict_ngx_agree Hcn E ltac:(rewrite Ever; discriminate) HR ltac:(cbn; lia))
    as (E1 & E2 & E3).
  cbn [rsp_status rsp_body] in E1, E2. unfold rw_view. rewrite <- E1, <- E2, <- E3. auto.
Qed.

(** ** HAProxy *)

(** [q11]: the request HAProxy forwarded was HTTP/1.1 (it only matters
    for interim responses). *)
Definition rd_hap (q11 : bool) : rreader := fun eof m x =>
  match HapResp.hap_resp eof q11 m x with
  | HapResp.HRAccept _ code _ b _ r c => Some (code, b, r, negb c)
  | _ => None
  end.

Lemma rfaithful_hap q11 : rfaithful (rd_hap q11).
Proof.
  split; [intros eof m; destruct eof; reflexivity|].
  intros w eof y Hw Hc. unfold rd_hap.
  destruct (rw_strict w eof y Hw Hc) as [c0 HR].
  destruct Hw as (Hx & Hv & [Hlo Hhi] & Hcn & Hr & Htr & Hfs & Hte & Hf).
  destruct (HapResp.hap_resp eof q11 (rw_m w) (rw_bytes w ++ y)) as [v code fs b tr r c| | |] eqn:E; try exact I.
  destruct (HapResp.hap_resp_agree rstrict eof q11 _ _ v code fs b tr r c _ y c0 E HR ltac:(cbn; lia))
    as (E1 & E2 & E3).
  cbn [rsp_status rsp_body] in E1, E2. unfold rw_view. rewrite <- E1, <- E2, <- E3. auto.
Qed.

(** The Transfer-Encoding a written response carries: none, or exactly
    "chunked". *)
Lemma rw_te w : rw_ok w ->
  field_values s_transfer_encoding (rw_fs w) = [] \/ field_values s_transfer_encoding (rw_fs w) = [s_chunked].
Proof. intros (_ & _ & _ & _ & _ & _ & _ & Hte & _). exact Hte. Qed.

(** ** Pingora *)

(** [upg]: the request was an upgrade request. *)
Definition rd_pg (upg : bool) : rreader := fun eof m x =>
  match PingoraResp.pg_resp eof upg m x with
  | PingoraResp.PRAccept code _ b r k => Some (code, b, r, k)
  | _ => None
  end.

Lemma rfaithful_pg upg : rfaithful (rd_pg upg).
Proof.
  split; [intros eof m; destruct eof; reflexivity|].
  intros w eof y Hw Hc. unfold rd_pg.
  pose proof (rw_te w Hw) as Hte'.
  destruct (rw_strict w eof y Hw Hc) as [c0 HR].
  destruct Hw as (Hx & Hv & [Hlo Hhi] & Hcn & Hr & Htr & Hfs & Hte & Hf).
  destruct (PingoraResp.pg_resp eof upg (rw_m w) (rw_bytes w ++ y)) as [code fs b r k| | |] eqn:E; try exact I.
  assert (Hcons : PingoraRespAgree.te_consistent (field_values s_transfer_encoding (rsp_fields
            (mkResponse (1, rw_minor w) (rw_code w) (rw_rs w) (rw_fs w) (obody (rw_fr w) (rw_body w)) (otr (rw_fr w)))))).
  { cbn [rsp_fields]. destruct Hte' as [-> | ->]; [intros H; congruence|intros _; vm_compute; reflexivity]. }
  destruct (PingoraRespAgree.pg_resp_agree rstrict eof upg _ _ code fs b r k _ y c0 Hcn E HR ltac:(cbn; lia) Hcons)
    as (E1 & _ & E2 & E3).
  cbn [rsp_status rsp_body] in E1, E2. unfold rw_view. rewrite <- E1, <- E2, <- E3. auto.
Qed.

(** ** Node.js as a client (llhttp) *)

Definition rd_node : rreader := fun eof m x =>
  match LlhttpResp.ll_resp m x with
  | LlhttpResp.RAcc _ _ _ st _ _ _ b _ r Llhttp.MKeep => Some (st, b, r, true)
  | LlhttpResp.RAcc _ _ _ st _ _ _ b _ r Llhttp.MClose => Some (st, b, r, false)
  | _ => None
  end.

Lemma te_plain_chunked : LlhttpResp.TePlain s_chunked.
Proof. exists [s_chunked]. constructor. split; [discriminate|]. repeat constructor. Qed.

Lemma rfaithful_node : rfaithful rd_node.
Proof.
  split; [reflexivity|].
  intros w eof y Hw Hc. unfold rd_node.
  pose proof (rw_te w Hw) as Hte'.
  destruct (rw_strict w eof y Hw Hc) as [c0 HR].
  destruct Hw as (Hx & Hv & [Hlo Hhi] & Hcn & Hr & Htr & Hfs & Hte & Hf).
  destruct (LlhttpResp.ll_resp (rw_m w) (rw_bytes w ++ y)) as [p maj mn st rs fs s b tr r e| |] eqn:E; try exact I.
  assert (Hp : Forall LlhttpResp.TePlain (field_values s_transfer_encoding (rsp_fields
            (mkResponse (1, rw_minor w) (rw_code w) (rw_rs w) (rw_fs w) (obody (rw_fr w) (rw_body w)) (otr (rw_fr w)))))).
  { cbn [rsp_fields]. destruct Hte' as [-> | ->]; [constructor|constructor; [exact te_plain_chunked|constructor]]. }
  destruct (LlhttpResp.node_resp_agree rstrict eof _ _ p maj mn st rs fs s b tr r e _ y c0 E HR
              ltac:(cbn; intros H; rewrite Hcn in H; discriminate) Hp)
    as (_ & _ & E1 & _ & _ & E2 & _ & E3).
  cbn [rsp_status rsp_body] in E1, E2. unfold rw_view.
  destruct e; try exact I; rewrite <- E1, <- E2, <- E3; auto.
Qed.

(** ** nginx as the back end: what it writes to its client *)

Module NgxW.
Import NgxFwd.
Import String.StringSyntax.
Local Open Scope string_scope.

(** The front end's request was HTTP/1.1 ([ReqFwd.qser] writes it), so
    nginx answers with chunked or Content-Length, and with
    chunked_transfer_encoding off delimits by closing. *)
Definition ngx_rw (o : ngx_out) (m : bytes) (code : nat) (rs : bytes) (fs : list field) (b : bytes)
    (part : bytes -> list bytes) : rwrite :=
  mkRw hex m s_HTTP11 1 code rs (ngx_fields o 1 m code fs b part) (snd (ngx_frame o 1 m code fs b part)) b.

Lemma ngx_rw_bytes o m code rs fs b part :
  rw_bytes (ngx_rw o m code rs fs b part) = ngx_emit o 1 m code rs fs b part.
Proof. reflexivity. Qed.

(** A response nginx writes after reading an upstream response it
    accepted: the hypotheses of [NgxFwd.ngx_fwd_no_split]. *)
Definition ngx_writes (w : rwrite) : Prop :=
  exists o lim eof x ver m code rs fs b r c part,
    NgxResp.ngx_resp lim eof m x = NgxResp.NRAccept ver code fs b r c /\
    w = ngx_rw o m code rs fs b part /\
    bytes_eqb m s_CONNECT = false /\ 200 <= code < 1000 /\
    (forall d, concat (part d) = d) /\
    matchb reason_phrase rs = true /\ bytes_eqb (trim_lws (SP :: rs)) rs = true /\
    field_ok (s2b "Server", no_server o) = true /\ field_ok (s2b "Date", no_date o) = true /\
    forallb field_ok (ngx_kept fs) = true.

Lemma ngx_writes_ok w : ngx_writes w -> rw_ok w.
Proof.
  intros (o & lim & eof & x & ver & m & code & rs & fs & b & r & c & part & Hn & -> & Hm & [Hlo Hhi] & Hpart & Hr & Htr & Hs & Hd & Hk).
  destruct (ngx_accept_inv _ _ _ _ _ _ _ _ _ _ _ Hn) as (s & Eu & Hlen).
  assert (Htn : tunnel m code = false).
  { unfold tunnel. rewrite Hm. replace (code =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
  unfold rw_ok, ngx_rw. cbn [rw_hx rw_m rw_v rw_minor rw_code rw_rs rw_fs rw_fr rw_body].
  split; [exact hex_hx_ok|]. split; [left; auto|]. split; [lia|]. split; [exact Hm|].
  split; [exact Hr|]. split; [exact Htr|]. split; [exact (fields_ok o 1 m code fs b part Hs Hd Hk)|].
  split.
  { rewrite fv_te. unfold ngx_frame.
    destruct (hdr_only m code); [destruct (ngx_cl fs)|destruct (ngx_cl fs); [|destruct (_ && _)]];
      cbn [fst]; first [left; reflexivity|right; reflexivity]. }
  unfold ofr_ok. split; [exact Htn|]. rewrite (hdr_only_no_body m code Hlo), fv_te, fv_cl.
  unfold ngx_frame, ngx_cl, ngx_state. rewrite Eu.
  destruct (hdr_only m code) eqn:Eh; [destruct (NgxResp.u_te s); [|destruct (NgxResp.u_cl s)]; cbn [snd]; auto|].
  destruct (NgxResp.u_te s) eqn:Ete.
  - destruct ((1 <=? 1) && no_chunked o); cbn [fst snd]; repeat split; auto; reflexivity.
  - destruct (NgxResp.u_cl s) as [k|] eqn:Ecl.
    + cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
      exists (dec (N.to_nat k)). split; [reflexivity|]. destruct (dec_ok (N.to_nat k)) as [Hw Hv].
      split; [exact Hw|]. rewrite Hv. symmetry. exact (Hlen eq_refl eq_refl k eq_refl).
    + destruct ((1 <=? 1) && no_chunked o); cbn [fst snd]; repeat split; auto; reflexivity.
Qed.

Lemma ngx_writes_m o m code rs fs b part : rw_m (ngx_rw o m code rs fs b part) = m.
Proof. reflexivity. Qed.

End NgxW.

(** ** HAProxy as the back end: what it writes to its client *)

Module HapW.
Import HapReqLine HapHeaders HapChunked HapFwd.

Lemma hap_out_te o q11 m v code s fs k :
  field_values s_transfer_encoding (hap_out_fields o q11 m v code s fs k) = [] \/
  field_values s_transfer_encoding (hap_out_fields o q11 m v code s fs k) = [s_chunked].
Proof.
  unfold hap_out_fields. cbv zeta. rewrite !field_values_app, fv_conn by discriminate. cbn [app].
  destruct (ix_te s && q11 && negb (code =? 204)) eqn:Ec.
  - match goal with |- context [hap_hdrs true ?cl false false fs] =>
      destruct (hdrs_te_on cl false false fs) as [E|[_ E]]; rewrite E end;
    cbn [orb is_nil_list andb]; right; reflexivity.
  - rewrite hdrs_te_off. cbn [orb is_nil_list]. rewrite andb_true_r.
    match goal with |- context [if ?h then _ else _] => destruct h end; [right|left]; reflexivity.
Qed.

(** Every response HAProxy writes after reading an upstream response is
    an [rw_ok] write that answers the request's method, with the status
    and content of [HapFwd.hap_fwd_no_split]; it is close-delimited
    exactly when HAProxy chose to close ([HClose]). *)
Theorem hap_fwd_rw o hx part rs f eof q11 m x v code k fso tr b out rest :
  hap_fwd_go f o hx part rs eof q11 m x = HFOut v code k fso tr b out rest ->
  hx_ok hx -> (forall d, concat (part d) = d) ->
  bytes_eqb m s_CONNECT = false -> v_ok v k ->
  matchb reason_phrase rs = true -> bytes_eqb (trim_lws (SP :: rs)) rs = true ->
  forallb field_ok fso = true -> forallb field_ok tr = true ->
  exists w, rw_ok w /\ rw_bytes w = out /\ rw_m w = m /\
    (rw_fr w = OClose <-> k = HClose) /\ rw_view w = (code, if hap_bodiless m code then [] else b).
Proof.
  revert x. induction f as [|f IH]; intros x H Hx Hp Hm Hv Hr Htr Hfs Htrs; [discriminate|].
  cbn [hap_fwd_go] in H.
  destruct (HapResp.prun HapResp.PBefore x) as [v0 code0 r0 x1| |]; try discriminate.
  destruct (hap_headers false ix0r x1) as [s fs x2| |] eqn:Eh; try discriminate.
  destruct (HapResp.head_ok code0 v0 s fs) eqn:Eok; cbn [negb] in H; [|discriminate].
  destruct ((code0 <? 200) && negb (q11 && HapReq.ver11 v0)); [discriminate|].
  destruct ((code0 =? 101) || (HapReq.is_connect (HapReq.find_meth m) && (code0 <? 300) && (200 <=? code0))) eqn:Etn;
    [discriminate|].
  destruct (code0 <? 200) eqn:Elt; [exact (IH _ H Hx Hp Hm Hv Hr Htr Hfs Htrs)|].
  apply Nat.ltb_ge in Elt.
  assert (Htun : tunnel m code0 = false).
  { unfold tunnel. rewrite Hm. replace (code0 =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
  destruct (proj1 (hap_headers_refines false ix0r x1 s fs x2 true) Eh) as (fs0 & _ & Ei).
  destruct (index_all_cl_out _ _ _ _ _ Ei) as [_ Hcl0]. specialize (Hcl0 eq_refl).
  assert (Hclte : ix_te s = true -> ix_clen s = None).
  { unfold HapResp.head_ok in Eok. intros Ht. rewrite Ht in Eok.
    destruct (ix_clen s); [|reflexivity]. cbn [negb andb] in Eok.
    rewrite !andb_false_r in Eok. cbn in Eok. discriminate. }
  assert (Hlt1000 : code0 < 1000).
  { unfold HapResp.head_ok in Eok. rewrite !andb_true_iff in Eok.
    destruct Eok as [[[[[[[_ _] H599] _] _] _] _] _]. apply Nat.leb_le in H599. lia. }
  assert (G : forall kk bb trr rr, hfout o hx part q11 m v0 code0 rs s fs kk bb trr rr = HFOut v code k fso tr b out rest ->
     (kk = HBodiless -> hap_bodiless m code0 = true) ->
     (kk <> HBodiless -> hap_bodiless m code0 = false) ->
     (kk = HChunk -> ix_te s = true /\ q11 = true /\ concat (part bb) = bb) ->
     (kk = HLen -> ix_te s = false /\ exists n, ix_clen s = Some n /\ length bb = N.to_nat n) ->
     (kk = HClose -> (ix_te s = true /\ q11 = false) \/ (ix_te s = false /\ ix_clen s = None)) ->
     exists w, rw_ok w /\ rw_bytes w = out /\ rw_m w = m /\
       (rw_fr w = OClose <-> k = HClose) /\ rw_view w = (code, if hap_bodiless m code then [] else b)).
  { intros kk bb trr rr Ho Hb1 Hb2 Hk1 Hk2 Hk3. unfold hfout in Ho. injection Ho as <- <- <- <- <- <- <- _.
    destruct (out_ver v0 kk Hv) as [Hver Hv11].
    assert (Hok : ofr_ok m code0 (if HapReq.ver11 v0 then 1 else 0) (hap_out_fields o q11 m v0 code0 s fs kk)
                    (ofr_of kk (part bb) trr) bb true []).
    { split; [exact Htun|]. rewrite (bodiless_no_body m code0 Elt).
      unfold hap_out_fields. cbv zeta. rewrite !field_values_app, !fv_conn by discriminate.
      destruct kk; cbn [ofr_of]; [apply Hb1; reflexivity| | |].
      all: assert (Hb : hap_bodiless m code0 = false) by (apply Hb2; discriminate).
      all: assert (H204 : (code0 =? 204) = false)
             by (unfold hap_bodiless in Hb; destruct (code0 =? 204); [discriminate|reflexivity]).
      all: assert (Hh : is_head m = false)
             by (unfold hap_bodiless in Hb; destruct (is_head m); [rewrite orb_true_r in Hb; discriminate|reflexivity]).
      all: rewrite H204, Hh; split; [exact Hb|].
      - destruct (Hk2 eq_refl) as (Hte & n & Hn & Hlen). rewrite Hn in Hcl0. destruct Hcl0 as (w & Hw & Hwm & Hwv).
        rewrite Hte, Hn. cbn [andb negb orb]. cbv iota beta.
        rewrite hdrs_te_off, (hdrs_cl_on _ false fs w Hw).
        split; [reflexivity|]. exists w. split; [reflexivity|]. split; [exact Hwm|]. rewrite Hwv. symmetry. exact Hlen.
      - destruct (Hk1 eq_refl) as (Hte & Hq & Hcat). rewrite Hte, Hq, (Hclte Hte). cbn [andb negb orb].
        rewrite hdrs_cl_off. split; [rewrite (Hv11 eq_refl); reflexivity|].
        destruct (hdrs_te_on false false false fs) as [E|[_ E]]; rewrite E; cbv iota beta; cbn [is_nil_list andb app].
        + split; [reflexivity|]. split; [reflexivity|]. auto.
        + split; [reflexivity|]. split; [reflexivity|]. auto.
      - assert (Hnc : ix_te s && q11 = false /\ match ix_clen s with Some _ => true | None => false end = false).
        { destruct (Hk3 eq_refl) as [[Ht Hq]|[Ht Hc]].
          - rewrite Ht, Hq, (Hclte Ht). auto.
          - rewrite Ht, Hc. auto. }
        destruct Hnc as [Hn1 Hn2]. rewrite Hn1, Hn2. cbn [andb negb orb]. cbv iota beta.
        rewrite hdrs_te_off, hdrs_cl_off. auto. }
    exists (mkRw hx m (if HapReq.ver11 v0 then s_HTTP11 else v0) (if HapReq.ver11 v0 then 1 else 0) code0 rs
              (hap_out_fields o q11 m v0 code0 s fs kk) (ofr_of kk (part bb) trr) bb).
    split.
    { unfold rw_ok. cbn [rw_hx rw_m rw_v rw_minor rw_code rw_rs rw_fs rw_fr rw_body].
      split; [exact Hx|]. split; [exact Hver|]. split; [lia|]. split; [exact Hm|].
      split; [exact Hr|]. split; [exact Htr|]. split; [exact Hfs|]. split; [apply hap_out_te|exact Hok]. }
    split; [reflexivity|]. split; [reflexivity|].
    split; [destruct kk; cbn [ofr_of]; split; intros E; first [reflexivity|discriminate]|].
    unfold rw_view. cbn [rw_code rw_fr rw_body]. f_equal.
    destruct kk; cbn [ofr_of obody]; [rewrite (Hb1 eq_refl); reflexivity| | |];
      rewrite (Hb2 ltac:(discriminate)); reflexivity. }
  destruct (hap_bodiless m code0) eqn:Eb.
  { exact (G _ _ _ _ H (fun _ => eq_refl) (fun E => ltac:(contradiction)) (fun E => ltac:(discriminate))
            (fun E => ltac:(discriminate)) (fun E => ltac:(discriminate))). }
  destruct (ix_te s) eqn:Ete.
  { destruct (hap_chunked x2) as [bb trr rr| |]; try discriminate.
    destruct q11 eqn:Eq.
    - apply (G _ _ _ _ H); intros E; try discriminate; auto.
    - apply (G _ _ _ _ H); intros E; try discriminate; auto. }
  destruct (ix_clen s) as [n|] eqn:Ecl.
  { destruct (length x2 <? N.to_nat n) eqn:Lt; [discriminate|]. apply Nat.ltb_ge in Lt.
    apply (G _ _ _ _ H); intros E; try discriminate; auto.
    split; [reflexivity|]. exists n. split; [reflexivity|]. apply firstn_length_le. exact Lt. }
  destruct eof; [|discriminate].
  apply (G _ _ _ _ H); intros E; try discriminate; auto.
Qed.

(** A write of HAProxy's, as an [rwrite]: by [hap_fwd_rw] every response
    HAProxy writes under the hypotheses of [HapFwd.hap_fwd_no_split] is
    one ([hap_writes_cover]). *)
Definition hap_writes (w : rwrite) : Prop :=
  rw_ok w /\ exists o hx part rs f eof q11 x v code k fso tr b rest,
    hap_fwd_go f o hx part rs eof q11 (rw_m w) x = HFOut v code k fso tr b (rw_bytes w) rest.

Lemma hap_writes_ok w : hap_writes w -> rw_ok w.
Proof. intros [H _]. exact H. Qed.

Theorem hap_writes_cover o hx part rs f eof q11 m x v code k fso tr b out rest :
  hap_fwd_go f o hx part rs eof q11 m x = HFOut v code k fso tr b out rest ->
  hx_ok hx -> (forall d, concat (part d) = d) ->
  bytes_eqb m s_CONNECT = false -> v_ok v k ->
  matchb reason_phrase rs = true -> bytes_eqb (trim_lws (SP :: rs)) rs = true ->
  forallb field_ok fso = true -> forallb field_ok tr = true ->
  exists w, hap_writes w /\ rw_bytes w = out /\ rw_m w = m /\
    (rw_fr w = OClose <-> k = HClose) /\ rw_view w = (code, if hap_bodiless m code then [] else b).
Proof.
  intros H Hx Hp Hm Hv Hr Htr Hfs Htrs.
  destruct (hap_fwd_rw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hx Hp Hm Hv Hr Htr Hfs Htrs)
    as (w & Hw & Eb & Em & Ec & Ev).
  exists w. split; [|auto]. split; [exact Hw|].
  exists o, hx, part, rs, f, eof, q11, x, v, code, k, fso, tr, b, rest. rewrite Em, Eb. exact H.
Qed.

End HapW.
