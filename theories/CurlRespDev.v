(** * curl 8.24.0: deviations and limits, proved on the model

    Each row of the deviation (C), limit (L) and note (N) tables of
    [docs/curl-profile.md] that concerns a single exchange is stated here
    against the model [CurlResp.curl_resp], with the witness of the table.
    Every witness was also run on the curl command line built from tag
    curl-8_24_0 ([diff/curl.py]); the model and curl read them the same.

    Three kinds of statement:
    - curl accepts and every response profile rejects ([forall rp, ~ ...]):
      curl is wider than any RFC reading, but no RFC recipient cuts the
      bytes differently;
    - curl accepts and an RFC profile accepts too but reads a different
      status, body or end ([C5], [C9], [C13]): the bytes are cut
      differently;
    - curl rejects and every profile, the strict one included, accepts:
      a limit, harmless for framing. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Response CurlCore CurlResp CurlProfile.
From FvHttp Require SpRun Client.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Definition crlf : bytes := [CR; LF].
(** A response: its head lines (escapes allowed), the empty line, the body. *)
Definition resp_of (ls : list String.string) (body : String.string) : bytes :=
  flat_map (fun s => w2b s ++ crlf) ls ++ crlf ++ w2b body.

Definition get : bytes := s2b "GET".

Definition accepts_c (o : cresp) : Prop :=
  match o with CAccept _ _ _ _ _ _ _ _ _ => True | _ => False end.

(** What curl reads: interim codes, final code, body, the bytes after the
    response, whether the connection closes, whether the head was cut. *)
Definition cview (o : cresp) : option (list nat * nat * bytes * bytes * bool * bool) :=
  match o with
  | CAccept ks _ code _ b _ r c t => Some (ks, code, b, r, c, t)
  | _ => None
  end.

Definition sview (o : routcome) : option (nat * bytes * bytes * conn) :=
  match o with RAccept r rest c => Some (rsp_status r, rsp_body r, rest, c) | _ => None end.

(** ** Every profile rejects, or every profile reads alike *)

Lemma no_rprofile eof m w : (forall r rest c, spec_resp rlenient eof m w <> RAccept r rest c) ->
  forall rp, ~ exists r rest c, Resp rp eof m w r rest c.
Proof.
  intros H rp (r & rest & c & HR). apply (Resp_mono rp rlenient (rprofile_le_lenient rp)) in HR.
  destruct (spec_resp_complete rlenient _ _ _ _ _ _ HR) as (r' & c' & E & _). exact (H _ _ _ E).
Qed.

Lemma spec_resp_Resp p eof m x r rest c : spec_resp p eof m x = RAccept r rest c -> Resp p eof m x r rest c.
Proof.
  unfold spec_resp. destruct (resp_exec p eof (S (length x)) m x) as [[r0 c0] rest0| | |] eqn:E;
    try (destruct eof; discriminate). intros H; inversion H; subst. eapply resp_exec_sound; eauto.
Qed.

(** If the strict profile reads [w], every profile that accepts [w] reads
    the same status and body and stops at the same byte. *)
Lemma all_rprofiles eof m w r0 rest0 c0 : spec_resp rstrict eof m w = RAccept r0 rest0 c0 ->
  forall rp r rest c, Resp rp eof m w r rest c ->
  rsp_status r = rsp_status r0 /\ rsp_body r = rsp_body r0 /\ rest = rest0.
Proof.
  intros E rp r rest c HR. apply spec_resp_Resp in E.
  destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ HR E) as [(_ & Hs & _ & _ & Hb & _) ->]. auto.
Qed.

Ltac rwitness := split; [vm_compute; exact I|apply no_rprofile; intros r rest c; vm_compute; discriminate].

(** ** C1, C2: chunk lines *)

(** C1: after the hex digits every byte up to LF is skipped: an extension
    that is not one, a lone LF, a bare CR. *)
Definition w_ch_ext_junk := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked"] "2 junk!\r\nhi\r\n0\r\n\r\n".
Definition w_ch_size_lf := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked"] "2\nhi\r\n0\r\n\r\n".
Definition w_ch_size_cr := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked"] "2\rX\nhi\r\n0\r\n\r\n".

Theorem curl_dev_ch_ext_junk : accepts_c (curl_resp true get w_ch_ext_junk) /\
  forall rp, ~ exists r rest c, Resp rp true get w_ch_ext_junk r rest c.
Proof. rwitness. Qed.
Theorem curl_dev_ch_size_lf : accepts_c (curl_resp true get w_ch_size_lf) /\
  forall rp, ~ exists r rest c, Resp rp true get w_ch_size_lf r rest c.
Proof. rwitness. Qed.
Theorem curl_dev_ch_size_cr : cview (curl_resp true get w_ch_size_cr) = Some ([], 200, s2b "hi", [], false, false) /\
  forall rp, ~ exists r rest c, Resp rp true get w_ch_size_cr r rest c.
Proof. split; [vm_compute; reflexivity|]. apply no_rprofile; intros r rest c; vm_compute; discriminate. Qed.

(** C2: after the chunk data, any number of CR then LF. *)
Definition w_ch_data_lf := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked"] "2\r\nhi\n0\r\n\r\n".
Definition w_ch_data_crcr := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked"] "2\r\nhi\r\r\n0\r\n\r\n".
Definition w_ch_last_lf := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked"] "2\r\nhi\r\n0\n\n".

Theorem curl_dev_ch_data_lf : accepts_c (curl_resp true get w_ch_data_lf) /\
  forall rp, ~ exists r rest c, Resp rp true get w_ch_data_lf r rest c.
Proof. rwitness. Qed.
Theorem curl_dev_ch_data_crcr : accepts_c (curl_resp true get w_ch_data_crcr) /\
  forall rp, ~ exists r rest c, Resp rp true get w_ch_data_crcr r rest c.
Proof. rwitness. Qed.
Theorem curl_dev_ch_last_lf : accepts_c (curl_resp true get w_ch_last_lf) /\
  forall rp, ~ exists r rest c, Resp rp true get w_ch_last_lf r rest c.
Proof. rwitness. Qed.

(** ** C3: the connection stays open where every profile closes it *)

(** A profile keeps the connection after a response with a body only if
    the response is persistent and not framed by Transfer-Encoding with
    Content-Length or in HTTP/1.0. *)
Lemma resp_keep rp eof m x r rest :
  Resp rp eof m x r rest CKeep -> no_body m (rsp_status r) = false ->
  persistent (snd (rsp_version r)) (rsp_fields r) = true /\
  (field_values s_transfer_encoding (rsp_fields r) <> [] ->
   field_values s_content_length (rsp_fields r) = [] /\ snd (rsp_version r) <> 0).
Proof.
  intros HR Hnb.
  inversion HR as [x0 maj minor st rs fs x1 body tr x' c0 c Hh Hmaj Hb Hc]; subst. cbn [rsp_status rsp_version rsp_fields snd] in *.
  destruct c0; cbn [conn_ok] in Hc; [destruct Hc as [E|[_ Hp]]; [discriminate|]|discriminate|discriminate].
  split; [exact Hp|]. intros Hte.
  inversion Hb as [? Ht | ? Ht Hnb' | ? Ht Hnb' Htc Heof | ? Ht Hnb' Hte' Hcl Heof | ? body1 tr1 x1' f1 Ht Hnb' Hor Hbody E]; subst;
    try congruence.
  destruct f1; [discriminate|].
  inversion Hbody as [? ? ? ? Hte2 _ _ _ _ _ _ _ _ Hch F | ? ? ? ? Hte2 | ? Hte2 _]; subst; try congruence.
  destruct (field_values s_content_length fs); [|discriminate]. split; [reflexivity|].
  destruct (minor =? 0) eqn:Em; [discriminate|]. apply Nat.eqb_neq in Em. exact Em.
Qed.

(** Every profile that accepts [w] reads it as the reference profile [p0]
    does, up to runs of SP in field values. *)
Lemma like_ref p0 eof m w r0 rest0 c0 : spec_resp p0 eof m w = RAccept r0 rest0 c0 ->
  forall rp r rest c, Resp rp eof m w r rest c ->
  rsp_status r = rsp_status r0 /\ rsp_body r = rsp_body r0 /\ rest = rest0 /\
  SpRun.fs_sim (rsp_fields r) (rsp_fields r0) /\ rsp_version r = rsp_version r0.
Proof.
  intros E rp r rest c HR. apply spec_resp_Resp in E.
  destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ HR E) as [(Hv & Hs & _ & Hf & Hb & _) ->]. auto.
Qed.

Lemma nil_sim nm fs fs' : SpRun.fs_sim fs fs' -> (field_values nm fs = [] <-> field_values nm fs' = []).
Proof.
  intros H. pose proof (SpRun.field_values_sim nm _ _ H) as E.
  destruct (field_values nm fs), (field_values nm fs'); simpl in E; split; congruence.
Qed.

(** Every profile closes after [w], read as [p0] reads it, when [p0]'s
    reading is not persistent or is framed by chunked with
    Content-Length or in HTTP/1.0. *)
Lemma all_close p0 eof m w r0 rest0 c0 :
  spec_resp p0 eof m w = RAccept r0 rest0 c0 ->
  tunnel m (rsp_status r0) = false -> no_body m (rsp_status r0) = false ->
  (persistent (snd (rsp_version r0)) (rsp_fields r0) = false \/
   (field_values s_transfer_encoding (rsp_fields r0) <> [] /\
    (field_values s_content_length (rsp_fields r0) <> [] \/ snd (rsp_version r0) = 0))) ->
  forall rp r rest c, Resp rp eof m w r rest c -> c = CClose.
Proof.
  intros E Ht Hnb Hcl rp r rest c HR.
  destruct (like_ref _ _ _ _ _ _ _ E _ _ _ _ HR) as (Hs & _ & _ & Hf & Hv).
  destruct c; [|reflexivity|].
  - exfalso. rewrite <- Hs in Hnb. destruct (resp_keep _ _ _ _ _ _ HR Hnb) as [Hp Hte].
    rewrite (Client.persistent_sim _ _ _ Hf), Hv in Hp.
    destruct Hcl as [Hcl|[Hte0 Hor]]; [congruence|].
    assert (Hte1 : field_values s_transfer_encoding (rsp_fields r) <> []) by
      (intros E1; apply Hte0, (nil_sim _ _ _ Hf); exact E1).
    destruct (Hte Hte1) as [Hcl1 Hmin]. rewrite Hv in Hmin.
    destruct Hor as [Hor|Hor]; [apply Hor; apply (nil_sim _ _ _ Hf); exact Hcl1|contradiction].
  - exfalso. inversion HR as [x0 maj minor st rs fs x1 body tr x' c0' c Hh Hmaj Hb Hc]; subst.
    cbn [rsp_status] in Hs. subst st.
    destruct c0'; cbn [conn_ok] in Hc; [destruct Hc as [E1|[E1 _]]; discriminate|discriminate|].
    inversion Hb; subst; try congruence. destruct forced; discriminate.
Qed.

Ltac close_by p0 :=
  match goal with |- forall rp r rest c, Resp rp ?eof ?m ?w r rest c -> c = CClose =>
    let o := eval vm_compute in (spec_resp p0 eof m w) in
    match o with RAccept ?r0 ?x0 ?c0 =>
      apply (all_close p0 eof m w r0 x0 c0); [vm_compute; reflexivity|reflexivity|reflexivity|]
    end
  end.

Definition ckeep (o : cresp) : option bool :=
  match o with CAccept _ _ _ _ _ _ _ c _ => Some (negb c) | _ => None end.

(** Transfer-Encoding with Content-Length: curl decodes chunked and keeps
    the connection; RFC 9112 §6.3 makes every recipient close it. *)
Definition w_te_cl := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked"; "Content-Length: 50"] "2\r\nhi\r\n0\r\n\r\n".
Theorem curl_dev_te_cl_keep : ckeep (curl_resp false get w_te_cl) = Some true /\
  forall rp r rest c, Resp rp false get w_te_cl r rest c -> c = CClose.
Proof.
  split; [vm_compute; reflexivity|].
  close_by rlenient.
  right. split; [discriminate|left; discriminate].
Qed.

(** HTTP/1.0 with Transfer-Encoding and keep-alive: §6.1 says close. *)
Definition w_10_te_keep := resp_of ["HTTP/1.0 200 OK"; "Transfer-Encoding: chunked"; "Connection: keep-alive"] "2\r\nhi\r\n0\r\n\r\n".
Theorem curl_dev_10_te_keep : ckeep (curl_resp false get w_10_te_keep) = Some true /\
  forall rp r rest c, Resp rp false get w_10_te_keep r rest c -> c = CClose.
Proof.
  split; [vm_compute; reflexivity|].
  close_by rlenient.
  right. split; [discriminate|right; reflexivity].
Qed.

(** HTTP/1.0: "Connection: close" on one line and "keep-alive" on a later
    one; curl takes the last.  Every profile sees "close". *)
Definition w_10_close_keep := resp_of ["HTTP/1.0 200 OK"; "Connection: close"; "Connection: keep-alive"; "Content-Length: 2"] "hi".
Theorem curl_dev_10_close_keep : ckeep (curl_resp false get w_10_close_keep) = Some true /\
  forall rp r rest c, Resp rp false get w_10_close_keep r rest c -> c = CClose.
Proof.
  split; [vm_compute; reflexivity|].
  close_by rstrict. left; reflexivity.
Qed.

(** HTTP/1.0: "keep-alive x" is one element that is not keep-alive, but
    curl matches the word followed by a blank. *)
Definition w_10_keep_x := resp_of ["HTTP/1.0 200 OK"; "Connection: keep-alive x"; "Content-Length: 2"] "hi".
Theorem curl_dev_10_keep_x : ckeep (curl_resp false get w_10_keep_x) = Some true /\
  forall rp r rest c, Resp rp false get w_10_keep_x r rest c -> c = CClose.
Proof.
  split; [vm_compute; reflexivity|].
  close_by rstrict. left; reflexivity.
Qed.

(** HTTP/1.1: a leading comma hides "close" from [Curl_compareheader]. *)
Definition w_11_comma_close := resp_of ["HTTP/1.1 200 OK"; "Connection: ,close"; "Content-Length: 2"] "hi".
Theorem curl_dev_11_comma_close : ckeep (curl_resp false get w_11_comma_close) = Some true /\
  forall rp r rest c, Resp rp false get w_11_comma_close r rest c -> c = CClose.
Proof.
  split; [vm_compute; reflexivity|].
  close_by rstrict. left; reflexivity.
Qed.

(** ** C4: nothing after the three digits is checked *)
Definition w_code_glued := resp_of ["HTTP/1.1 200OK"; "Content-Length: 2"] "hi".
Definition w_code_four := resp_of ["HTTP/1.1 2000 OK"; "Content-Length: 2"] "hi".
Theorem curl_dev_code_glued : cview (curl_resp true get w_code_glued) = Some ([], 200, s2b "hi", [], false, false) /\
  forall rp, ~ exists r rest c, Resp rp true get w_code_glued r rest c.
Proof. split; [vm_compute; reflexivity|]. apply no_rprofile; intros r rest c; vm_compute; discriminate. Qed.
Theorem curl_dev_code_four : cview (curl_resp true get w_code_four) = Some ([], 200, s2b "hi", [], false, false) /\
  forall rp, ~ exists r rest c, Resp rp true get w_code_four r rest c.
Proof. split; [vm_compute; reflexivity|]. apply no_rprofile; intros r rest c; vm_compute; discriminate. Qed.

(** ** C5: whitespace before the colon

    "Content-Length : 2" is not Content-Length for curl, which reads until
    the connection closes; a profile that removes the whitespace, as RFC
    9112 §5.1 tells a proxy to, reads two bytes and a second response.
    The same bytes are cut in two places: this is why
    [CurlRespAgree.curl_resp_agree] needs [ws_colon = false]. *)
Definition w_after := "HTTP/1.1 404 After\r\nContent-Length: 5\r\n\r\nafter".
Definition w_ws_colon := resp_of ["HTTP/1.1 200 OK"; "Content-Length : 2"] (String.append "hi" w_after).
Theorem curl_dev_ws_colon :
  cview (curl_resp true get w_ws_colon) = Some ([], 200, w2b (String.append "hi" w_after), [], true, false) /\
  sview (spec_resp rlenient true get w_ws_colon) = Some (200, s2b "hi", w2b w_after, CKeep).
Proof. split; vm_compute; reflexivity. Qed.

(** ** C6: names and the reason phrase are not checked *)
Definition w_bad_name := resp_of ["HTTP/1.1 200 OK"; "a@b: 1"; "Content-Length: 2"] "hi".
Definition w_name_sp := resp_of ["HTTP/1.1 200 OK"; "X Y: 1"; "Content-Length: 2"] "hi".
Definition w_empty_name := resp_of ["HTTP/1.1 200 OK"; ": 1"; "Content-Length: 2"] "hi".
Definition w_reason_ctl := resp_of ["HTTP/1.1 200 O\x01K"; "Content-Length: 2"] "hi".
Theorem curl_dev_bad_name : accepts_c (curl_resp true get w_bad_name) /\
  forall rp, ~ exists r rest c, Resp rp true get w_bad_name r rest c.
Proof. rwitness. Qed.
Theorem curl_dev_name_sp : accepts_c (curl_resp true get w_name_sp) /\
  forall rp, ~ exists r rest c, Resp rp true get w_name_sp r rest c.
Proof. rwitness. Qed.
Theorem curl_dev_empty_name : accepts_c (curl_resp true get w_empty_name) /\
  forall rp, ~ exists r rest c, Resp rp true get w_empty_name r rest c.
Proof. rwitness. Qed.
Theorem curl_dev_reason_ctl : accepts_c (curl_resp true get w_reason_ctl) /\
  forall rp, ~ exists r rest c, Resp rp true get w_reason_ctl r rest c.
Proof. rwitness. Qed.

(** ** C7: Content-Length above 2^63 - 1 is ignored

    Alone, curl reads until the connection closes; next to a valid
    Content-Length, curl uses that one, in either order.  Every profile
    needs 10^20 bytes of content here (not computed: the spec counts in
    unary); [CurlRespAgree] assumes inputs shorter than 2^63 bytes, so
    the difference never shows there. *)
Definition w_cl_overflow := resp_of ["HTTP/1.1 200 OK"; "Content-Length: 99999999999999999999"] "hi".
Definition w_cl_5_overflow := resp_of ["HTTP/1.1 200 OK"; "Content-Length: 5"; "Content-Length: 99999999999999999999"] "helloTAIL".
Definition w_cl_overflow_5 := resp_of ["HTTP/1.1 200 OK"; "Content-Length: 99999999999999999999"; "Content-Length: 5"] "helloTAIL".
Theorem curl_dev_cl_overflow : cview (curl_resp true get w_cl_overflow) = Some ([], 200, s2b "hi", [], true, false).
Proof. vm_compute; reflexivity. Qed.
Theorem curl_dev_cl_5_overflow : cview (curl_resp true get w_cl_5_overflow) = Some ([], 200, s2b "hello", s2b "TAIL", true, false).
Proof. vm_compute; reflexivity. Qed.
Theorem curl_dev_cl_overflow_5 : cview (curl_resp true get w_cl_overflow_5) = Some ([], 200, s2b "hello", s2b "TAIL", true, false).
Proof. vm_compute; reflexivity. Qed.

(** ** C8: bytes up to SP and from 0x80 after "chunked" *)
Definition w_te_vt := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked\x0b"] "2\r\nhi\r\n0\r\n\r\n".
Definition w_te_x80 := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked\x80"] "2\r\nhi\r\n0\r\n\r\n".
Theorem curl_dev_te_vt : cview (curl_resp true get w_te_vt) = Some ([], 200, s2b "hi", [], false, false) /\
  forall rp, ~ exists r rest c, Resp rp true get w_te_vt r rest c.
Proof. split; [vm_compute; reflexivity|]. apply no_rprofile; intros r rest c; vm_compute; discriminate. Qed.
Theorem curl_dev_te_x80 : cview (curl_resp true get w_te_x80) = Some ([], 200, s2b "hi", [], false, false) /\
  forall rp, ~ exists r rest c, Resp rp true get w_te_x80 r rest c.
Proof. split; [vm_compute; reflexivity|]. apply no_rprofile; intros r rest c; vm_compute; discriminate. Qed.

(** ** C9: a 101 nobody asked for is final

    RFC 9110 §15.2 lets a client ignore an unexpected 1xx, and the
    exchange model does: every profile reads the 200 after it.  curl reads
    the 101 as the final response, the 200 as its body. *)
Definition w_200 := "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi".
Definition w_101 := resp_of ["HTTP/1.1 101 Switching Protocols"] w_200.
Theorem curl_dev_101 :
  cview (curl_resp true get w_101) = Some ([], 101, w2b w_200, [], true, false) /\
  forall rp rs rest c, Exchange rp true false get w_101 rs rest c ->
    map rsp_status rs = [101; 200] /\ rsp_body (last rs (mkResponse (0, 0) 0 [] [] [] [])) = s2b "hi".
Proof.
  split; [vm_compute; reflexivity|]. intros rp rs rest c HX.
  assert (HS : exists rs0 rest0 c0, spec_exchange rstrict true false get w_101 = Ok (rs0, c0) rest0) by
    (vm_compute; eauto).
  destruct HS as (rs0 & rest0 & c0 & HS). pose proof HS as HS'. vm_compute in HS'. injection HS' as <- <- <-.
  apply exchange_exec_sound in HS.
  destruct (exchange_unique _ _ _ _ _ _ _ _ _ _ _ _ HX HS) as [Hf _].
  inversion Hf as [|r1 r2 l1 l2 (_ & S1 & _) Hf2]; subst. inversion Hf2 as [|r3 r4 l3 l4 (_ & S3 & _ & _ & B3 & _) Hf3]; subst.
  inversion Hf3; subst. simpl. rewrite S1, S3, B3. split; reflexivity.
Qed.

(** ** C10: an unparsed "HTTP/" line is "HTTP/1.0 200" *)
Definition w_h2_404 := resp_of ["HTTP/2.0 404 Not Found"; "Content-Length: 2"] "hi".
Definition w_h2_404_bare := resp_of ["HTTP/2 404"; "Content-Length: 2"] "hi".
Definition w_lower_500 := resp_of ["http/1.1 500 Internal"; "Content-Length: 2"] "hi".
Theorem curl_dev_h2_404 : cview (curl_resp true get w_h2_404) = Some ([], 200, s2b "hi", [], true, false) /\
  forall rp, ~ exists r rest c, Resp rp true get w_h2_404 r rest c.
Proof. split; [vm_compute; reflexivity|]. apply no_rprofile; intros r rest c; vm_compute; discriminate. Qed.
Theorem curl_dev_h2_404_bare : cview (curl_resp true get w_h2_404_bare) = Some ([], 200, s2b "hi", [], true, false) /\
  forall rp, ~ exists r rest c, Resp rp true get w_h2_404_bare r rest c.
Proof. split; [vm_compute; reflexivity|]. apply no_rprofile; intros r rest c; vm_compute; discriminate. Qed.
Theorem curl_dev_lower_500 : cview (curl_resp true get w_lower_500) = Some ([], 200, s2b "hi", [], true, false) /\
  forall rp, ~ exists r rest c, Resp rp true get w_lower_500 r rest c.
Proof. split; [vm_compute; reflexivity|]. apply no_rprofile; intros r rest c; vm_compute; discriminate. Qed.

(** ** N6 (was C11): "chunked" twice is read as by [curl_rprofile]

    curl decodes chunked once; so does every profile that accepts other
    codings before the final chunked ([other_codings]), [curl_rprofile]
    included: same body, same end. *)
Definition w_te_twice := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked, chunked"] "2\r\nhi\r\n0\r\n\r\nTAIL".
Definition w_te_identity_chunked := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: identity"; "Transfer-Encoding: chunked"] "2\r\nhi\r\n0\r\n\r\nTAIL".
Theorem curl_note_te_twice :
  cview (curl_resp true get w_te_twice) = Some ([], 200, s2b "hi", s2b "TAIL", false, false) /\
  sview (spec_resp curl_rprofile true get w_te_twice) = Some (200, s2b "hi", s2b "TAIL", CKeep).
Proof. split; vm_compute; reflexivity. Qed.
Theorem curl_note_te_identity_chunked :
  cview (curl_resp true get w_te_identity_chunked) = Some ([], 200, s2b "hi", s2b "TAIL", true, false) /\
  sview (spec_resp curl_rprofile true get w_te_identity_chunked) = Some (200, s2b "hi", s2b "TAIL", CKeep).
Proof. split; vm_compute; reflexivity. Qed.

(** ** C12: the connection closes inside the header section

    curl reports success with the status code read so far, without
    looking at the line it still held: here a 404 that [--fail] does not
    see (the check is in [http_on_response]), a NUL that
    [Curl_verify_header] never sees, and a 100 reported as the final
    code. *)
Definition w_trunc_404 := w2b "HTTP/1.1 404 Not Found\r\nX: 1\r\n".
Definition w_trunc_nul := w2b "HTTP/1.1 200 OK\r\nX: \x00\r\n".
Definition w_trunc_100 := w2b "HTTP/1.1 100 Continue\r\n".
Theorem curl_dev_trunc_404 : cview (curl_resp true get w_trunc_404) = Some ([], 404, [], [], true, true) /\
  forall rp, ~ exists r rest c, Resp rp true get w_trunc_404 r rest c.
Proof. split; [vm_compute; reflexivity|]. apply no_rprofile; intros r rest c; vm_compute; discriminate. Qed.
Theorem curl_dev_trunc_nul : cview (curl_resp true get w_trunc_nul) = Some ([], 200, [], [], true, true) /\
  forall rp, ~ exists r rest c, Resp rp true get w_trunc_nul r rest c.
Proof. split; [vm_compute; reflexivity|]. apply no_rprofile; intros r rest c; vm_compute; discriminate. Qed.
Theorem curl_dev_trunc_100 : cview (curl_resp true get w_trunc_100) = Some ([], 100, [], [], true, true) /\
  forall rp, ~ exists r rest c, Resp rp true get w_trunc_100 r rest c.
Proof. split; [vm_compute; reflexivity|]. apply no_rprofile; intros r rest c; vm_compute; discriminate. Qed.

(** ** C13: chunked on one Transfer-Encoding line, identity on a later one

    [Curl_build_unencoding_stack] runs once per line and forgets that an
    earlier line had chunked, so "identity" after it is skipped instead
    of refused; the chunked decoder stays.  For every profile, the strict
    one included, chunked is not the final coding, so the response runs
    until the connection closes (RFC 9112 §6.3 item 3).  curl stops after
    the chunked body: the same bytes are cut in two places, and no
    profile agrees with curl. *)
Definition w_te_chunked_identity :=
  resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked"; "Transfer-Encoding: identity"] "2\r\nhi\r\n0\r\n\r\nTAIL".
Theorem curl_dev_te_chunked_identity :
  cview (curl_resp true get w_te_chunked_identity) = Some ([], 200, s2b "hi", s2b "TAIL", false, false) /\
  forall rp r rest c, Resp rp true get w_te_chunked_identity r rest c ->
    rsp_body r = w2b "2\r\nhi\r\n0\r\n\r\nTAIL" /\ rest = [].
Proof.
  split; [vm_compute; reflexivity|]. intros rp r rest c HR.
  assert (E : spec_resp rstrict true get w_te_chunked_identity = RAccept (mkResponse (1, 1) 200 (s2b "OK") [(s2b "Transfer-Encoding", s2b "chunked"); (s2b "Transfer-Encoding", s2b "identity")] (w2b "2\r\nhi\r\n0\r\n\r\nTAIL") []) [] CClose) by (vm_compute; reflexivity).
  destruct (like_ref rstrict _ _ _ _ _ _ E _ _ _ _ HR) as (_ & Hb & -> & _). rewrite Hb. split; reflexivity.
Qed.

(** ** C14: an empty Transfer-Encoding value

    No coding at all: curl adds no decoder, so it reads until the
    connection closes and ignores Content-Length.  Every profile rejects
    the empty list (RFC 9112 §6.1: 1#transfer-coding). *)
Definition w_te_empty := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: "; "Content-Length: 2"] "hiTAIL".
Theorem curl_dev_te_empty : cview (curl_resp true get w_te_empty) = Some ([], 200, s2b "hiTAIL", [], true, false) /\
  forall rp, ~ exists r rest c, Resp rp true get w_te_empty r rest c.
Proof. split; [vm_compute; reflexivity|]. apply no_rprofile; intros r rest c; vm_compute; discriminate. Qed.

(** ** Limits: curl fails, every profile (the strict one too) accepts *)

Lemma all_accept eof m w : (exists r rest c, spec_resp rstrict eof m w = RAccept r rest c) ->
  forall rp, exists r rest c, Resp rp eof m w r rest c.
Proof.
  intros (r & rest & c & E) rp. apply spec_resp_Resp in E.
  exists r, rest, c. exact (Resp_mono _ _ (rprofile_le_strict rp) _ _ _ _ _ _ E).
Qed.

Ltac lwitness := split; [vm_compute; reflexivity|apply all_accept; vm_compute; eauto].

(** L1: the status line: two spaces, a leading space or empty line,
    HTTP/1.2, a code below 100. *)
Definition w_two_sp := resp_of ["HTTP/1.1  200 OK"; "Content-Length: 2"] "hi".
Definition w_http12 := resp_of ["HTTP/1.2 200 OK"; "Content-Length: 2"] "hi".
Definition w_code_099 := resp_of ["HTTP/1.1 099 X"; "Content-Length: 2"] "hi".
Theorem curl_lim_two_sp : curl_resp true get w_two_sp = CErr /\
  exists r rest c, Resp curl_rprofile true get w_two_sp r rest c.
Proof. split; [vm_compute; reflexivity|]. eexists _, _, _. apply spec_resp_Resp. vm_compute. reflexivity. Qed.
Theorem curl_lim_http12 : curl_resp true get w_http12 = CErr /\
  forall rp, exists r rest c, Resp rp true get w_http12 r rest c.
Proof. lwitness. Qed.
Theorem curl_lim_code_099 : curl_resp true get w_code_099 = CErr /\
  forall rp, exists r rest c, Resp rp true get w_code_099 r rest c.
Proof. lwitness. Qed.

(** L2: transfer codings other than chunked and identity. *)
Definition w_te_gzip := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: gzip"] "hi".
Theorem curl_lim_te_gzip : curl_resp true get w_te_gzip = CErr /\
  forall rp, exists r rest c, Resp rp true get w_te_gzip r rest c.
Proof. lwitness. Qed.
Definition w_te_gzip_chunked := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: gzip, chunked"] "2\r\nhi\r\n0\r\n\r\n".
Theorem curl_lim_te_gzip_chunked : curl_resp true get w_te_gzip_chunked = CErr /\
  exists r rest c, Resp curl_rprofile true get w_te_gzip_chunked r rest c.
Proof. split; [vm_compute; reflexivity|]. eexists _, _, _. apply spec_resp_Resp. vm_compute. reflexivity. Qed.

(** L3: at most 17 hex digits, leading zeros included. *)
Definition w_ch_18 := resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked"] "000000000000000002\r\nhi\r\n0\r\n\r\n".
Theorem curl_lim_ch_18 : curl_resp true get w_ch_18 = CErr /\
  forall rp, exists r rest c, Resp rp true get w_ch_18 r rest c.
Proof. lwitness. Qed.

(** L4: a whitespace line right after the status line needs a colon. *)
Definition w_ws_nocolon := resp_of ["HTTP/1.1 200 OK"; " junk"; "Content-Length: 2"] "hi".
Theorem curl_lim_ws_nocolon : curl_resp true get w_ws_nocolon = CErr /\
  exists r rest c, Resp curl_rprofile true get w_ws_nocolon r rest c.
Proof. split; [vm_compute; reflexivity|]. eexists _, _, _. apply spec_resp_Resp. vm_compute. reflexivity. Qed.
