(** * HAProxy 3.5.0: a request, from the first byte to the end of its body.

    [hap_req] composes the pieces modelled in [HapReqLine], [HapHeaders]
    and [HapChunked] with the checks HAProxy makes once the header section
    is complete, transcribed from haproxy v3.5.0 (commit cf7df90c):
    - the request-target and authority checks at the end of
      [h1_headers_to_hdr_list] (src/h1.c, state H1_MSG_LAST_LF), with
      [http_uri_parser_init], [http_parse_scheme], [http_parse_authority],
      [http_get_host_port], [http_is_default_port] (src/http.c),
      [h1_validate_connect_authority] and [h1_validate_mismatch_authority];
    - the Transfer-Encoding / Content-Length decision that follows
      (REJ_CL_TE is in the default hardening set, so both together reject);
    - [h1_process_req_vsn] and [h1_postparse_req_hdrs] (src/h1_htx.c): only
      "HTTP/1.0" and "HTTP/1.1", and a CONNECT request has no body;
    - [h1_handle_headers] (src/mux_h1.c): see [mux_ok];
    - [h1_parse_msg_data]: a Content-Length body, a chunked body
      ([HapChunked]), or no body.

    Main results:
    - [hap_req_agree]: framing agreement.  When HAProxy and a receiver with
      any profile both accept a request, they read the same method, target
      and body and stop at the same byte.
    - [hap_dev_*]: each deviation is used.  HAProxy accepts the input and no
      profile does, so the refinement to the spec fails exactly there.
      Every witness was also run against haproxy 3.5.0 built from the tag
      (bind with "http-hardening untrusted"); that run found three checks
      of [h1_handle_headers] the first model lacked ([mux_ok]). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation Exec Main Mono Complete Ambiguity
  HapReqLine HapHeaders HapChunked.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** Methods: [find_http_meth] (case-sensitive) *)

Inductive meth := MGet | MPut | MHead | MPost | MTrace | MDelete | MConnect | MOptions | MOther.

Definition find_meth (m : bytes) : meth :=
  if bytes_eqb m (s2b "GET") then MGet
  else if bytes_eqb m (s2b "PUT") then MPut
  else if bytes_eqb m (s2b "HEAD") then MHead
  else if bytes_eqb m (s2b "POST") then MPost
  else if bytes_eqb m (s2b "TRACE") then MTrace
  else if bytes_eqb m (s2b "DELETE") then MDelete
  else if bytes_eqb m (s2b "CONNECT") then MConnect
  else if bytes_eqb m (s2b "OPTIONS") then MOptions
  else MOther.

Definition is_connect (mt : meth) : bool := match mt with MConnect => true | _ => false end.

(** ** The URI parser *)

Definition is_alpha (b : byte) : bool := rng 65 90 b || rng 97 122 b.
Definition is_digit (b : byte) : bool := rng 48 57 b.
Definition is_alnum (b : byte) : bool := is_alpha b || is_digit b.

(** [http_parse_scheme]: the scheme with its "://", and what follows. *)
Fixpoint scheme_tail (acc : bytes) (u : bytes) : option (bytes * bytes) :=
  match u with
  | c :: u' =>
      if is_alnum c || byte_eqb c x2b || byte_eqb c x2d || byte_eqb c x2e then scheme_tail (c :: acc) u'
      else match u with
           | c1 :: c2 :: c3 :: r =>
               if byte_eqb c1 COLON && byte_eqb c2 x2f && byte_eqb c3 x2f
               then Some (rev acc ++ [c1; c2; c3], r) else None
           | _ => None
           end
  | [] => None
  end.

Definition parse_scheme (u : bytes) : option (bytes * bytes) :=
  match u with
  | c :: u' => if is_alpha c then scheme_tail [c] u' else None
  | [] => None
  end.

(** [http_parse_authority(parser, 1)]: up to '/', '?', '#' or the end; a
    userinfo ending in '@' is skipped.  The authority is a set [ist] even
    when empty. *)
Fixpoint auth_take (start : bytes) (u : bytes) : bytes :=
  match u with
  | [] => rev start
  | c :: u' =>
      if byte_eqb c x2f || byte_eqb c x3f || byte_eqb c x23 then rev start
      else if byte_eqb c x40 then auth_take [] u'
      else auth_take (c :: start) u'
  end.

Definition parse_authority (u : bytes) : bytes := auth_take [] u.

(** [http_get_host_port]: [None] is IST_NULL; [Some []] a set empty port. *)
Definition host_port (h : bytes) : option bytes :=
  match h with
  | [] => None
  | _ =>
      let (ds, r) := span is_digit (rev h) in
      match r with
      | c :: _ => if byte_eqb c COLON then Some (rev ds) else None
      | [] => None
      end
  end.

(** The host part: without ":port" when a port is set. *)
Definition host_part (h : bytes) : bytes :=
  match host_port h with
  | Some p => firstn (length h - length p - 1) h
  | None => h
  end.

Definition s_http_sch : bytes := s2b "http://".
Definition s_https_sch : bytes := s2b "https://".
Definition s_443 : bytes := s2b "443".
Definition s_80 : bytes := s2b "80".

(** [http_is_default_port] *)
Definition default_port (schm : option bytes) (port : bytes) : bool :=
  if is_nil port then true
  else match schm with
       | None => bytes_eqb port s_443 || bytes_eqb port s_80
       | Some s => (bytes_eqb port s_443 && ieq2 s s_https_sch) || (bytes_eqb port s_80 && ieq2 s s_http_sch)
       end.

(** [h1_validate_connect_authority] (no scheme here): [true] for 0. *)
Definition connect_auth_ok (auth : bytes) (host : option bytes) : bool :=
  match host_port auth with
  | None => false
  | Some up =>
      if is_nil up then false
      else
        let uh := host_part auth in
        if is_nil uh then false
        else match host with
             | None => true
             | Some h =>
                 let hp := host_port h in
                 let hh := host_part h in
                 match hp with
                 | Some p => if is_nil p then default_port None up && ieq2 hh uh
                             else ieq2 hh uh && bytes_eqb p up
                 | None => default_port None up && ieq2 hh uh
                 end
             end
  end.

(** [h1_validate_mismatch_authority] (a scheme is set): [true] for 0. *)
Definition mismatch_ok (schm : bytes) (auth h : bytes) : bool :=
  let up := host_port auth in
  let hp := host_port h in
  match up, hp with
  | None, None => false
  | _, _ =>
      if match up with Some p => negb (default_port (Some schm) p) | None => false end then false
      else if match hp with Some p => negb (default_port (Some schm) p) | None => false end then false
      else ieq2 (host_part auth) (host_part h)
  end.

(** The checks at H1_MSG_LAST_LF: [None] rejects; otherwise the Host field
    to add when there is none. *)
Definition uri_check (mt : meth) (u : bytes) (host : option bytes) : option (list field) :=
  match u with
  | [] => None                                            (* URI_PARSER_FORMAT_EMPTY *)
  | c :: u' =>
      if byte_eqb c x2a then                             (* ASTERISK *)
        match mt with
        | MOther | MOptions => if is_nil u' then Some [] else None
        | _ => None
        end
      else if byte_eqb c x2f then                        (* ABSPATH *)
        if is_connect mt then None else Some []
      else                                               (* ABSURI_OR_AUTHORITY *)
        let sch := parse_scheme u in
        let auth := parse_authority (match sch with Some (_, r) => r | None => u end) in
        if auth_forbidden auth then None
        else
          let ok :=
            match sch with
            | None =>                                    (* MUST be an authority *)
                is_connect mt && connect_auth_ok auth host && bytes_eqb auth u
            | Some (s, _) =>                             (* MUST be an absolute-URI *)
                negb (is_connect mt) &&
                negb (is_nil (host_part auth) && (ieq2 s s_http_sch || ieq2 s s_https_sch)) &&
                match host with
                | Some h => ieq2 auth h || mismatch_ok s auth h
                | None => true
                end
            end in
          if negb ok then None
          else match host with
               | Some _ => Some []
               | None =>
                   if is_nil auth then Some []
                   else
                     let nh := match host_port auth with
                               | Some p => if default_port (option_map fst sch) p then host_part auth else auth
                               | None => auth
                               end in
                     Some [(s_host, nh)]
               end
  end.

(** ** Version: [h1_process_req_vsn], strict branch *)

Definition vsn_ok (v : bytes) : bool := bytes_eqb v (s2b "HTTP/1.0") || bytes_eqb v (s2b "HTTP/1.1").

(** [H1_MF_VER_11] *)
Definition ver11 (v : bytes) : bool :=
  (length v =? 8) && ((49 <? bnat (nth 5 v x00)) || ((bnat (nth 5 v x00) =? 49) && (49 <=? bnat (nth 7 v x00)))).

(** ** The checks of [h1_handle_headers] (src/mux_h1.c)

    Once the head is parsed: an HTTP/1.0 GET, HEAD or DELETE request with a
    payload is refused (413); any transfer-coding other than chunked is
    refused (422, [H1_MF_TE_OTHER]); a websocket upgrade
    ([H1_MF_CONN_UPG] kept by [h1_postparse_req_hdrs] and
    [H1_MF_UPG_WEBSOCKET]) needs a Sec-WebSocket-Key of 24 bytes
    ([h1_search_websocket_key]). *)

Definition s_ws_key : bytes := s2b "sec-websocket-key".

Definition payload_forbidden (mt : meth) (v : bytes) (s : ix) : bool :=
  negb (ver11 v) &&
  (match ix_clen s with Some n => negb (n =? 0)%N | None => false end || (ix_te s && ix_chnk s)) &&
  match mt with MGet | MHead | MDelete => true | _ => false end.

Definition ws_key_missing (s : ix) (fs : list field) : bool :=
  ix_upg s && ix_upghdr s && ix_ws s &&
  negb (existsb (fun f => ieq (fst f) s_ws_key && (length (snd f) =? 24)) fs).

Definition mux_ok (mt : meth) (v : bytes) (s : ix) (fs : list field) : bool :=
  negb (payload_forbidden mt v s) && negb (ix_teo s) && negb (ws_key_missing s fs).

(** ** The request *)

Inductive rres :=
| RAccept (m u v : bytes) (fs : list field) (body : bytes) (tr : list field) (rest : bytes) (close : bool)
| RErr
| RMore.

Definition hap_req (x : bytes) : rres :=
  match hap_reqline x with
  | QErr => RErr
  | QMore => RMore
  | QDone (m, u, v) x1 =>
      match hap_headers false ix0 x1 with
      | HErr => RErr
      | HMore => RMore
      | HDone s fs x2 =>
          let mt := find_meth m in
          match uri_check mt u (ix_host s) with
          | None => RErr
          | Some addh =>
              let fs1 := fs ++ addh in
              if ix_te s && match ix_clen s with Some _ => true | None => false end then RErr   (* REJ_CL_TE *)
              else if ix_te s && negb (ix_chnk s) then RErr     (* T-E without chunked *)
              else if negb (vsn_ok v) then RErr
              else if negb (mux_ok mt v s fs1) then RErr
              else
                let close := ix_clo s || (ix_te s && negb (ver11 v)) || (negb (ver11 v) && negb (ix_kal s)) in
                if is_connect mt then RAccept m u v fs1 [] [] x2 close        (* no body *)
                else if ix_te s then
                  match hap_chunked x2 with
                  | CDone b tr r => RAccept m u v fs1 b tr r close
                  | CErr => RErr
                  | CMore => RMore
                  end
                else match ix_clen s with
                     | Some n =>
                         let k := N.to_nat n in
                         if length x2 <? k then RMore
                         else RAccept m u v fs1 (firstn k x2) [] (skipn k x2) close
                     | None => RAccept m u v fs1 [] [] x2 close
                     end
          end
      end
  end.

(** *** Smoke tests *)

Definition crlf : bytes := [CR; LF].
Definition req_of (ls : list String.string) (body : bytes) : bytes :=
  flat_map (fun l => s2b l ++ crlf) ls ++ crlf ++ body.

Example hap_req_smoke_cl :
  match hap_req (req_of ["POST /p HTTP/1.1"; "Host: a"; "Content-Length: 3"] (s2b "abcX")) with
  | RAccept _ _ _ _ b _ r c => b = s2b "abc" /\ r = s2b "X" /\ c = false
  | _ => False
  end.
Proof. vm_compute. auto. Qed.

Example hap_req_smoke_clte :
  hap_req (req_of ["POST /p HTTP/1.1"; "Host: a"; "Content-Length: 3"; "Transfer-Encoding: chunked"] []) = RErr.
Proof. vm_compute. reflexivity. Qed.

Example hap_req_smoke_abs_mismatch :
  hap_req (req_of ["GET http://b/ HTTP/1.1"; "Host: a"] []) = RErr.
Proof. vm_compute. reflexivity. Qed.

Example hap_req_smoke_abs_default_port :
  match hap_req (req_of ["GET http://a:80/ HTTP/1.1"; "Host: a"] []) with RAccept _ _ _ _ _ _ _ _ => True | _ => False end.
Proof. vm_compute. exact I. Qed.

Example hap_req_smoke_09 : hap_req (s2b "GET /" ++ crlf) = RErr.
Proof. vm_compute. reflexivity. Qed.

Example hap_req_smoke_v12 : hap_req (req_of ["GET / HTTP/1.2"; "Host: a"] []) = RErr.
Proof. vm_compute. reflexivity. Qed.

(** ** Field sections: HAProxy's and any receiver's agree *)

Lemma pline_any p pos c e y : all nocrlf c -> eol_ok e ->
  forall c' y', pline p pos (c ++ e ++ y) = LOk c' y' -> c' = c /\ y' = y.
Proof.
  intros Hc He c' y' H. unfold pline, line, next_line in H. rewrite (no_crlf_split c e y Hc He) in H.
  destruct He as [-> | ->]; simpl in H.
  - rewrite strip_cr_app' in H. injection H as <- <-. split; [|reflexivity].
    destruct (bare_cr p pos); [apply map_sub_nocr; exact Hc|reflexivity].
  - rewrite app_nil_r, strip_cr_no in H by exact Hc. destruct (bare_lf p pos); [|discriminate].
    injection H as <- <-. split; [|reflexivity]. destruct (bare_cr p pos); [apply map_sub_nocr; exact Hc|reflexivity].
Qed.

Definition colf (b : byte) : bool := negb (byte_eqb b COLON).
Lemma colf_name : alpha_ok colf field_name = true. Proof. vm_compute. reflexivity. Qed.

Lemma colon_split n1 r1 n2 r2 : Forall (fun b => colf b = true) n1 -> Forall (fun b => colf b = true) n2 ->
  n1 ++ COLON :: r1 = n2 ++ COLON :: r2 -> n1 = n2 /\ r1 = r2.
Proof.
  intros H1. revert n2. induction H1 as [|a n1 Ha _ IH]; intros [|b n2] H2 E; simpl in E.
  - injection E as ->. auto.
  - injection E as <- _. inversion H2; subst. discriminate.
  - injection E as -> _. discriminate.
  - injection E as <- E. inversion H2 as [|? ? Hb Hn2]; subst. destruct (IH n2 Hn2 E) as [-> ->]. auto.
Qed.

Lemma name_head_not_ws n r b c : matches field_name n -> b :: c = n ++ COLON :: r -> is_sp_htab b = false.
Proof.
  intros Hn E. destruct (plus_charclass _ _ (eq_refl : charclass tchar = true) Hn) as [Hne Hf].
  destruct n as [|a n]; [congruence|]. injection E as <- _. inversion Hf; subst.
  rewrite m_tchar in H1. rewrite <- spht_is. exact (tok_not_spht b H1).
Qed.

Lemma vb_nonul r : all vb r -> Forall (fun b => negb (byte_eqb b x00) = true) r.
Proof. intros H. eapply Forall_impl; [|exact H]. intros b. destruct b; vm_compute; congruence. Qed.

Lemma fvalue_vb q pos r : all vb r -> fvalue q pos r = r.
Proof. intros H. unfold fvalue. destruct (nul_sp q pos); [apply Mono.map_sub_id, vb_nonul, H|reflexivity]. Qed.

(** Once HAProxy has read a field section, any receiver that reads one at
    the same place reads the same field lines and stops at the same byte:
    HAProxy's lines contain no CR and no line starts with whitespace, so no
    profile choice (bare LF, bare CR, obs-fold, whitespace lines, NUL) can
    apply. *)
Lemma hap_det q tlr : forall x fsH r, XFields rfc_hdev hap_profile (hpos tlr) x fsH r ->
  forall cur first fs' r', Fields q (hpos tlr) cur first x fs' r' ->
  exists o, flush q (hpos tlr) cur = Some o /\ fs' = o ++ fsH /\ r' = r.
Proof.
  induction 1 as [x x' E | x x1 n r0 fs x' E Hn Hv HX IH | ? ? ? ? ? ? ? ? Hxd _ _ _ _ _ _]; try discriminate Hxd; intros cur first fs' r' HF.
  - destruct (pline_hap_inv tlr x [] x' E (Forall_nil _)) as (e & He & ->).
    inversion HF as [cur0 first0 x0 x0' o E' Ho | cur0 first0 x0 x1' n' r'' o fs0 x0' E' Hn' Ho _
                    | cur0 first0 x0 x1' n' w r'' o fs0 x0' _ E' Hn' _ _ Ho _
                    | x0 x1' b c fs0 x0' _ E' _ _ | first0 x0 x1' n' r'' b c k fs0 x0' _ E' _ _]; subst;
      destruct (pline_any _ _ [] e x' (Forall_nil _) He _ _ E') as [Ec Ey]; try discriminate.
    + subst. eexists. split; [eassumption|]. rewrite app_nil_r. auto.
    + destruct n'; discriminate.
    + destruct n', w; discriminate.
  - rewrite xline_rfc in E. assert (Hn0 : matches field_name n) by exact Hn.
    apply name_iff in Hn. apply value_ok_hap in Hv.
    pose proof (fline_nocrlf n r0 (proj2 Hn) Hv) as Hnc.
    destruct (pline_hap_inv tlr x _ x1 E Hnc) as (e & He & ->).
    change ((if name_kept rfc_hdev n then [(n, vtrim rfc_hdev hap_profile (hpos tlr) r0)] else []) ++ fs)
      with ([(n, vtrim rfc_hdev hap_profile (hpos tlr) r0)] ++ fs). rewrite vtrim_hap.
    inversion HF as [cur0 first0 x0 x0' o E' Ho | cur0 first0 x0 x1' n' r'' o fs0 x0' E' Hn' Ho HF'
                    | cur0 first0 x0 x1' n' w r'' o fs0 x0' _ E' Hn' Hw Hwf Ho HF'
                    | x0 x1' b c fs0 x0' _ E' Hb _ | first0 x0 x1' n' r'' b c k fs0 x0' _ E' Hb _]; subst;
      destruct (pline_any _ _ _ e x1 Hnc He _ _ E') as [Ec Ey].
    + destruct n; discriminate.
    + subst x1'. destruct (colon_split n' r'' n r0 (alpha_ok_sound _ _ _ colf_name Hn') (alpha_ok_sound _ _ _ colf_name Hn0) Ec) as [-> ->].
      destruct (IH _ _ _ _ HF') as (o' & Ho' & -> & ->). exists o. split; [exact Ho|split; [|reflexivity]].
      simpl in Ho'. rewrite (fvalue_vb q _ r0 Hv) in Ho'. destruct (matchb (frule q (hpos tlr)) r0); [|discriminate].
      injection Ho' as <-. reflexivity.
    + exfalso. subst x1'. rewrite app_assoc in Ec.
      assert (Hcw : Forall (fun b => colf b = true) (n' ++ w)).
      { apply Forall_app. split; [exact (alpha_ok_sound _ _ _ colf_name Hn')|].
        apply Forall_forall. intros b Hb. eapply forallb_forall in Hwf; [|exact Hb].
        unfold colf. destruct (byte_eqb b COLON) eqn:Eb; [|reflexivity].
        apply byte_eqb_eq in Eb. subst b. discriminate Hwf. }
      destruct (colon_split _ _ _ _ Hcw (alpha_ok_sound _ _ _ colf_name Hn0) Ec) as [En _].
      pose proof (alpha_ok_sound _ _ _ token_not_sp_htab Hn0) as Hnw. rewrite <- En in Hnw.
      apply Forall_app in Hnw as [_ Hnw]. destruct w as [|b w]; [congruence|].
      inversion Hnw as [|? ? Hb _]; subst. simpl in Hwf. apply andb_true_iff in Hwf as [Hb' _].
      unfold not_sp_htab in Hb. rewrite Hb' in Hb. discriminate.
    + rewrite (name_head_not_ws n r0 b c Hn0 Ec) in Hb. discriminate.
    + rewrite (name_head_not_ws n r0 b c Hn0 Ec) in Hb. discriminate.
Qed.

Lemma all_trim (P : byte -> bool) u : all P u -> all P (trim u).
Proof.
  intros H. unfold trim. destruct (Mono.ltrim_split u) as (w & Ew & _).
  assert (H1 : all P (ltrim u)) by (unfold all in *; rewrite Ew in H; apply Forall_app in H as [_ H]; exact H).
  destruct (Mono.rtrim_split (ltrim u)) as (w2 & Ew2 & _). unfold all in *. rewrite Ew2 in H1.
  apply Forall_app in H1 as [H1 _]. exact H1.
Qed.

Lemma xfields_vals tlr x fsH r : XFields rfc_hdev hap_profile (hpos tlr) x fsH r ->
  Forall (fun f => all nocrlf (snd f)) fsH.
Proof.
  induction 1 as [x x' E | x x1 n r0 fs x' E Hn Hv HX IH | ? ? ? ? ? ? ? ? Hxd _ _ _ _ _ _]; try discriminate Hxd; [constructor|].
  change ((if name_kept rfc_hdev n then [(n, vtrim rfc_hdev hap_profile (hpos tlr) r0)] else []) ++ fs)
    with ((n, vtrim rfc_hdev hap_profile (hpos tlr) r0) :: fs). rewrite vtrim_hap.
  constructor; [|exact IH]. apply value_ok_hap in Hv. simpl. apply all_trim.
  eapply all_impl; [exact vb_nocrlf|exact Hv].
Qed.

(** ** What the flags say about the fields *)

Lemma field_values_ieq nm fs : field_values nm fs = map snd (filter (fun f => ieq (fst f) nm) fs).
Proof. reflexivity. Qed.

Lemma lower_us b : byte_eqb (lower_byte b) x5f = byte_eqb b x5f. Proof. destruct b; reflexivity. Qed.

Lemma has_us_lower n : has_us (lower n) = has_us n.
Proof. induction n as [|b n IH]; [reflexivity|]. simpl. rewrite lower_us, IH. reflexivity. Qed.

Lemma us_not_ieq n s : has_us n = true -> has_us s = false -> ieq n s = false.
Proof.
  intros H1 H2. unfold ieq. destruct (bytes_eqb (lower n) s) eqn:E; [|reflexivity].
  apply bytes_eqb_eq in E. rewrite <- E, has_us_lower, H1 in H2. discriminate.
Qed.

Lemma ieq_excl n s1 s2 : ieq n s1 = true -> bytes_eqb s1 s2 = false -> ieq n s2 = false.
Proof.
  unfold ieq. intros H1 H2. apply bytes_eqb_eq in H1. rewrite H1. exact H2.
Qed.

Lemma te_word_te s w s' : te_word s w = Some s' -> ix_te s' = ix_te s /\ ix_clen s' = ix_clen s.
Proof.
  unfold te_word. destruct (is_nil w); [discriminate|].
  destruct (ieq w s_chunked); simpl; destruct (ix_tec s); try discriminate; intros H; injection H as <-; auto.
Qed.

Lemma te_loop_te f : forall s x s', te_loop f s x = Some s' -> ix_te s' = ix_te s /\ ix_clen s' = ix_clen s.
Proof.
  induction f as [|f IH]; intros s x s' H; simpl in H; [injection H as <-; auto|].
  destruct x as [|c x']; [injection H as <-; auto|].
  destruct (hap_lws c); [exact (IH _ _ _ H)|].
  destruct (fve false false (c :: x')) as [w r]. destruct r as [|a [|b r]]; try discriminate;
    destruct (te_word s (rtrim_lws w)) as [s1|] eqn:Ew; try discriminate;
    destruct (te_word_te _ _ _ Ew) as [E1 E2]; destruct (IH _ _ _ H) as [E3 E4]; rewrite E3, E4; auto.
Qed.

Lemma te_parse_te s v s' : te_parse s v = Some s' -> ix_te s' = true /\ ix_clen s' = ix_clen s.
Proof.
  unfold te_parse. destruct (is_nil v); [discriminate|]. intros H. apply te_loop_te in H as [-> ->]. auto.
Qed.

Lemma cl_loop_prev f b x : cl_loop f (Some b) x = None.
Proof.
  revert x. induction f as [|f IH]; intros x; [reflexivity|]. cbn [cl_loop]. destruct x as [|c x']; [reflexivity|].
  destruct (hap_lws c); [apply IH|]. destruct (cl_digits (S (length (c :: x'))) true 0 [] (c :: x')) as [[[cl w] r]|]; [|reflexivity].
  destruct (cl_tail r) as [[more r']|]; [|reflexivity]. unfold rej_cl_dup. rewrite orb_true_r. reflexivity.
Qed.

Lemma index_flags tlr s n v s' o : index tlr s (n, v) = Some (s', o) ->
  ix_te s' = ix_te s || ieq n s_transfer_encoding /\
  (if ieq n s_content_length then ix_clen s = None /\ exists cl w, cl_parse None v = Some (cl, w, true) /\ ix_clen s' = Some cl
   else ix_clen s' = ix_clen s).
Proof.
  unfold index. destruct (has_us n) eqn:Hu.
  - intros H. injection H as <- _. rewrite (us_not_ieq n s_transfer_encoding Hu eq_refl), (us_not_ieq n s_content_length Hu eq_refl), orb_false_r. auto.
  - destruct (ieq n s_transfer_encoding) eqn:Ete.
    + rewrite (ieq_excl n _ s_content_length Ete eq_refl).
      destruct (te_parse s v) as [s1|] eqn:Et; [|discriminate]. intros H. injection H as <- _.
      destruct (te_parse_te _ _ _ Et) as [-> ->]. rewrite orb_true_r. auto.
    + rewrite orb_false_r. destruct (ieq n s_content_length) eqn:Ecl.
      * destruct (ix_clen s) as [b|] eqn:Ec.
        { unfold cl_parse. rewrite cl_loop_prev. discriminate. }
        unfold cl_parse. destruct (cl_loop _ None v) as [[cl w]|] eqn:El; [|discriminate].
        intros H. injection H as <- _. simpl. split; [reflexivity|split; [reflexivity|]].
        exists cl, w. auto.
      * destruct (ieq n s_connection).
        { unfold conn_parse. simpl. destruct (is_nil _); intros H; injection H as <- _; split; reflexivity. }
        destruct (ieq n s_upgrade).
        { unfold upg_parse. simpl. destruct (is_nil _); intros H; injection H as <- _; split; reflexivity. }
        destruct (negb (ix_resp s) && ieq n s_host).
        { destruct (ix_host s); [destruct (ieq2 v b)|destruct (auth_forbidden v)]; intros H; try discriminate; injection H as <- _; auto. }
        intros H. injection H as <- _. auto.
Qed.

Lemma index_all_te tlr fs : forall s0 s out, index_all tlr s0 fs = Some (s, out) ->
  ix_te s = ix_te s0 || negb (is_nil_list (field_values s_transfer_encoding fs)).
Proof.
  induction fs as [|[n v] fs IH]; intros s0 s out H; cbn [index_all] in H.
  - injection H as <- _. rewrite orb_false_r. reflexivity.
  - destruct (index tlr s0 (n, v)) as [[s1 o]|] eqn:Ei; [|discriminate].
    destruct (index_all tlr s1 fs) as [[s2 out']|] eqn:Ea; [|discriminate]. injection H as <- _.
    rewrite (IH _ _ _ Ea). destruct (index_flags _ _ _ _ _ _ Ei) as [Et _]. rewrite Et.
    unfold field_values at 2. cbn [filter map fst].
    change (bytes_eqb (lower n) s_transfer_encoding) with (ieq n s_transfer_encoding).
    destruct (ieq n s_transfer_encoding); destruct (ix_te s0); reflexivity.
Qed.

Lemma index_all_cl tlr fs : forall s0 s out, index_all tlr s0 fs = Some (s, out) ->
  match ix_clen s0 with
  | Some b => field_values s_content_length fs = [] /\ ix_clen s = Some b
  | None => (field_values s_content_length fs = [] /\ ix_clen s = None) \/
            exists v cl w, field_values s_content_length fs = [v] /\ cl_parse None v = Some (cl, w, true) /\ ix_clen s = Some cl
  end.
Proof.
  induction fs as [|[n v] fs IH]; intros s0 s out H; cbn [index_all] in H.
  - injection H as <- _. destruct (ix_clen s0); auto.
  - destruct (index tlr s0 (n, v)) as [[s1 o]|] eqn:Ei; [|discriminate].
    destruct (index_all tlr s1 fs) as [[s2 out']|] eqn:Ea; [|discriminate]. injection H as <- _.
    specialize (IH _ _ _ Ea). destruct (index_flags _ _ _ _ _ _ Ei) as [_ Ec].
    unfold field_values. cbn [filter map fst].
    change (bytes_eqb (lower n) s_content_length) with (ieq n s_content_length).
    destruct (ieq n s_content_length).
    + destruct Ec as [E0 (cl & w & Hp & E1)]. rewrite E0. rewrite E1 in IH. unfold field_values in IH.
      destruct IH as [E2 ->]. cbn [map snd]. rewrite E2. right. exists v, cl, w. repeat split; auto.
    + rewrite Ec in IH. exact IH.
Qed.

Lemma cl_digits_ok f : forall first cl0 w x cl w' r, cl_digits f first cl0 w x = Some (cl, w', r) ->
  exists ds, x = ds ++ r /\ Forall (fun b => is_dig b = true) ds /\
    cl = fold_left (fun a b => a * 10 + dval b)%N ds cl0 /\ (first = true -> ds <> []) /\
    match r with [] => True | c :: _ => is_dig c = false end.
Proof.
  induction f as [|f IH]; intros first cl0 w x cl w' r H; simpl in H; [discriminate|].
  destruct x as [|c x'].
  - destruct first; [discriminate|]. injection H as <- _ <-. exists []. repeat split; auto. discriminate.
  - destruct (is_dig c) eqn:Ed.
    + destruct ((cl0 =? 0)%N && negb first && rej_cl_lead_zero); [discriminate|].
      destruct (ullong_max / 10 <? cl0)%N; [discriminate|].
      destruct (ullong_max <? cl0 * 10 + dval c)%N; [discriminate|].
      destruct (IH _ _ _ _ _ _ _ H) as (ds & -> & Hd & -> & _ & Hr).
      exists (c :: ds). repeat split; auto. discriminate.
    + destruct first; [discriminate|]. injection H as <- _ <-. exists []. repeat split; auto. discriminate.
Qed.

Lemma cl_tail_ok x r : cl_tail x = Some (false, r) -> Forall (fun b => hap_lws b = true) x.
Proof.
  induction x as [|c x IH]; simpl; intros H; [constructor|].
  destruct (hap_lws c) eqn:E; [constructor; auto|]. destruct (byte_eqb c COMMA); discriminate.
Qed.

Lemma cl_loop_ok f : forall x cl w, cl_loop f None x = Some (cl, w) ->
  exists ws1 ds ws2, x = ws1 ++ ds ++ ws2 /\ Forall (fun b => hap_lws b = true) ws1 /\
    Forall (fun b => hap_lws b = true) ws2 /\ ds <> [] /\ Forall (fun b => is_dig b = true) ds /\
    cl = fold_left (fun a b => a * 10 + dval b)%N ds 0%N.
Proof.
  induction f as [|f IH]; intros x cl w H; cbn [cl_loop] in H; [discriminate|].
  destruct x as [|c x']; [discriminate|].
  destruct (hap_lws c) eqn:El.
  - destruct (IH _ _ _ H) as (ws1 & ds & ws2 & -> & H1 & H2 & H3 & H4 & H5).
    exists (c :: ws1), ds, ws2. repeat split; auto.
  - destruct (cl_digits (S (length (c :: x'))) true 0 [] (c :: x')) as [[[cl0 w0] r]|] eqn:Ed; [|discriminate].
    destruct (cl_tail r) as [[more r']|] eqn:Et; [|discriminate].
    destruct more; [rewrite cl_loop_prev in H; discriminate|]. injection H as <- _.
    destruct (cl_digits_ok _ _ _ _ _ _ _ _ Ed) as (ds & E & Hd & -> & Hne & _).
    exists [], ds, r. repeat split; auto. apply (cl_tail_ok r r'), Et.
Qed.

Lemma lws_sp b : nocrlf b = true -> hap_lws b = true -> is_sp_htab b = true.
Proof. intros H1 H2. rewrite <- (lws_spht b H1). exact H2. Qed.

Lemma dig_not_sp b : is_dig b = true -> is_sp_htab b = false. Proof. destruct b; vm_compute; congruence. Qed.
Lemma dig_not_comma b : is_dig b = true -> byte_eqb b COMMA = false. Proof. destruct b; vm_compute; congruence. Qed.
Lemma sp_not_comma b : is_sp_htab b = true -> byte_eqb b COMMA = false. Proof. destruct b; vm_compute; congruence. Qed.

Lemma split_on_none c u : Forall (fun b => byte_eqb b c = false) u -> split_on c u = [u].
Proof. induction 1 as [|b u Hb _ IH]; [reflexivity|]. simpl. rewrite Hb, IH. reflexivity. Qed.

Lemma ltrim_nonws' d : forall u, d <> [] -> Forall (fun b => is_sp_htab b = false) d -> ltrim (d ++ u) = d ++ u.
Proof. intros u Hne Hd. destruct d as [|b d]; [congruence|]. inversion Hd; subst. simpl. rewrite H1. reflexivity. Qed.

Lemma trim_mid ws1 ds ws2 : Forall (fun b => is_sp_htab b = true) ws1 -> Forall (fun b => is_sp_htab b = true) ws2 ->
  ds <> [] -> Forall (fun b => is_sp_htab b = false) ds -> trim (ws1 ++ ds ++ ws2) = ds.
Proof.
  intros H1 H2 Hne Hd. unfold trim, rtrim. rewrite ltrim_ws by exact H1. rewrite ltrim_nonws' by assumption.
  rewrite rev_app_distr, ltrim_ws by (apply Forall_rev; exact H2).
  assert (Hne' : rev ds <> []) by (intros E; apply Hne; apply (f_equal (@rev _)) in E; rewrite rev_involutive in E; exact E).
  pose proof (ltrim_nonws' (rev ds) [] Hne' (Forall_rev Hd)) as E. rewrite app_nil_r in E.
  rewrite E, rev_involutive. reflexivity.
Qed.

Lemma dval_nat b : is_dig b = true -> dval b = N.of_nat (bnat b - 48).
Proof. intros H. unfold dval. destruct b; vm_compute in H |- *; first [discriminate H | reflexivity]. Qed.

Lemma fold_dec ds : forall acc, Forall (fun b => is_dig b = true) ds ->
  fold_left (fun a b => a * 10 + dval b)%N ds (N.of_nat acc) =
  N.of_nat (fold_left (fun a b => a * 10 + (bnat b - 48)) ds acc).
Proof.
  induction ds as [|b ds IH]; intros acc H; [reflexivity|]. inversion H; subst. simpl. rewrite <- IH by assumption.
  f_equal. rewrite dval_nat by assumption. rewrite Nat2N.inj_add, Nat2N.inj_mul. reflexivity.
Qed.

(** An accepted Content-Length value: one element, its digits and value. *)
Lemma cl_value v cl w : cl_parse None v = Some (cl, w, true) -> all nocrlf v ->
  cl_elems [v] <> [] /\ Forall (fun e => decimal_value e = N.to_nat cl) (cl_elems [v]).
Proof.
  unfold cl_parse. destruct (cl_loop _ None v) as [[cl0 w0]|] eqn:El; [|discriminate]. intros H Hv.
  injection H as <- _. destruct (cl_loop_ok _ _ _ _ El) as (ws1 & ds & ws2 & -> & H1 & H2 & Hne & Hd & ->).
  unfold all in Hv. apply Forall_app in Hv as [Hv1 Hv]. apply Forall_app in Hv as [_ Hv2].
  assert (S1 : Forall (fun b => is_sp_htab b = true) ws1)
    by (rewrite Forall_forall in *; intros b Hb; apply lws_sp; auto).
  assert (S2 : Forall (fun b => is_sp_htab b = true) ws2)
    by (rewrite Forall_forall in *; intros b Hb; apply lws_sp; auto).
  unfold cl_elems, cl_pieces. simpl. rewrite app_nil_r, split_on_none.
  - simpl. rewrite trim_mid; auto.
    + assert (Hnil : is_nil ds = false) by (destruct ds; [congruence|reflexivity]).
      rewrite Hnil. simpl. split; [discriminate|]. constructor; [|constructor]. unfold decimal_value.
      rewrite <- (Nat2N.id (fold_left _ ds 0)), <- fold_dec by exact Hd. reflexivity.
    + eapply Forall_impl; [|exact Hd]. exact dig_not_sp.
  - repeat (apply Forall_app; split).
    + eapply Forall_impl; [|exact S1]. exact sp_not_comma.
    + eapply Forall_impl; [|exact Hd]. exact dig_not_comma.
    + eapply Forall_impl; [|exact S2]. exact sp_not_comma.
Qed.

Lemma field_values_in nm fs w : In w (field_values nm fs) -> exists f, In f fs /\ snd f = w.
Proof. unfold field_values. intros H. apply in_map_iff in H as (f & <- & Hf). apply filter_In in Hf as [Hf _]. eauto. Qed.

Lemma find_meth_connect m : is_connect (find_meth m) = false -> find_meth m <> MConnect.
Proof. intros H E. rewrite E in H. discriminate. Qed.

Lemma is_connect_find m : is_connect (find_meth m) = bytes_eqb m s_CONNECT.
Proof.
  unfold find_meth.
  repeat match goal with |- context [if bytes_eqb m ?c then _ else _] =>
    let E := fresh in destruct (bytes_eqb m c) eqn:E; [apply bytes_eqb_eq in E; subst m; reflexivity|] end.
  simpl. destruct (bytes_eqb m s_CONNECT) eqn:E; [|reflexivity].
  apply bytes_eqb_eq in E. subst m. vm_compute in *. congruence.
Qed.

(** ** Framing agreement

    When HAProxy accepts a request and a receiver with any profile accepts
    the same input, both read the same method, target and body and stop at
    the same byte.  (A CONNECT request has no content on both sides:
    HAProxy's [h1_postparse_req_hdrs], and RFC 9110 §9.3.6 in
    [Spec.ReqBody].) *)
Theorem hap_req_agree q x m u v fs b tr r c rq r' c' :
  hap_req x = RAccept m u v fs b tr r c -> Req q x rq r' c' ->
  req_method rq = m /\ req_target rq = u /\ req_body rq = b /\ r' = r.
Proof.
  intros H HR. unfold hap_req in H.
  destruct (hap_reqline x) as [[[m0 u0] v0] x1| |] eqn:Erl; try discriminate.
  destruct (hap_headers false ix0 x1) as [s fs0 x2| |] eqn:Eh; try discriminate.
  destruct (uri_check (find_meth m0) u0 (ix_host s)) as [addh|]; [|discriminate].
  destruct (ix_te s && match ix_clen s with Some _ => true | None => false end) eqn:Etc; [discriminate|].
  destruct (ix_te s && negb (ix_chnk s)) eqn:Etn; [discriminate|].
  destruct (vsn_ok v0); [|discriminate]. cbn [negb] in H.
  destruct (mux_ok (find_meth m0) v0 s (fs0 ++ addh)); [|discriminate]. cbn [negb] in H.
  apply hap_reqline_refines in Erl.
  destruct (hap_fields_back false _ x1 ix0 [] s fs0 x2 Eh) as (fsH & out & HX & Hi & _).
  inversion HR as [x0 mq t maj minor fsq x1q body trq x' forced close Hhead Hmaj Ht Hh _ Hb0 Hcl]; subst.
  destruct (hap_rl_agree q x m0 u0 v0 x1 _ fsq x1q Erl Hhead) as (Erl' & _ & _ & HF).
  injection Erl' as -> -> E3.
  destruct (hap_det q false x1 fsH x2 HX None true fsq x1q HF) as (o & Ho & -> & ->).
  injection Ho as <-. cbn [app] in *.
  pose proof (index_all_te false fsH ix0 s out Hi) as Ete. cbn [ix_te ix0 orb] in Ete.
  pose proof (index_all_cl false fsH ix0 s out Hi) as Ecl. cbn [ix_clen ix0] in Ecl.
  pose proof (xfields_vals false _ _ _ HX) as Hvals.
  cbn [req_method req_target req_body req_fields] in *.
  unfold ReqBody in Hb0. rewrite <- is_connect_find in Hb0.
  destruct (is_connect (find_meth m0)) eqn:Ecn.
  - injection H as <- <- <- <- <- <- <- _. destruct Hb0 as (-> & _ & -> & _). auto.
  - rename Hb0 into Hb. destruct (ix_te s) eqn:Ets.
    + destruct (hap_chunked x2) as [b1 tr1 r1| |] eqn:Ech; try discriminate.
      injection H as <- <- <- <- <- <- <- _. apply hap_chunked_refines in Ech.
      inversion Hb as [? ? ? ? Hte1 _ _ _ _ _ _ _ _ Hch | ? ? ? ? Hte1 | ? Hte1 _]; subst.
      * destruct (hap_chunked_agree _ _ _ _ _ _ _ _ Ech Hch) as [-> ->]. auto.
      * rewrite Hte1 in Ete. discriminate.
      * rewrite Hte1 in Ete. discriminate.
    + assert (Hte : field_values s_transfer_encoding fsH = []) by
        (destruct (field_values s_transfer_encoding fsH); [reflexivity|discriminate]).
      destruct (ix_clen s) as [n|] eqn:En.
      * destruct Ecl as [[_ E]|(v1 & cl & w & Hcv & Hp & E)]; [discriminate|]. injection E as <-.
        destruct (length x2 <? N.to_nat n) eqn:Elen; [discriminate|].
        injection H as <- <- <- <- <- <- <- _.
        assert (Hv1 : all nocrlf v1).
        { destruct (field_values_in s_content_length fsH v1) as (f & Hf & <-); [rewrite Hcv; left; reflexivity|].
          rewrite Forall_forall in Hvals. apply Hvals, Hf. }
        destruct (cl_value v1 n w Hp Hv1) as [Hne Hall].
        inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 _ Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst.
        -- congruence.
        -- rewrite Hcv in Hdec. destruct (cl_elems [v1]) as [|e es] eqn:Ee; [congruence|].
           inversion Hdec as [|? ? He1 _]; inversion Hall as [|? ? He2 _]; subst.
           rewrite He2 in He1. rewrite He1. try rewrite <- Hlen. rewrite firstn_app_len, skipn_app_len. auto.
        -- rewrite Hcv in Hcl1. discriminate.
      * destruct Ecl as [[Hcv _]|(v1 & cl & w & _ & _ & E)]; [|discriminate].
        injection H as <- <- <- <- <- <- <- _.
        inversion Hb as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 | ? Hte1 Hcl1]; subst.
        -- congruence.
        -- rewrite Hcv in Hcl1. exfalso. apply Hcl1. reflexivity.
        -- auto.
Qed.

(** ** The deviations, each used

    For each input below HAProxy accepts the request, and no profile does:
    [Req p] implies [Req lenient] ([Req_mono]), which the executable spec
    decides ([spec_complete]).  So the refinement of HAProxy to [Req p]
    fails exactly at these points, whatever profile is chosen. *)

Lemma no_profile w : (forall r rest c, spec lenient w <> OAccept r rest c) ->
  forall p, ~ exists r rest c, Req p w r rest c.
Proof.
  intros H p (r & rest & c & HR). apply (Req_mono p lenient (profile_le_lenient p)) in HR.
  destruct (spec_complete lenient _ _ _ _ HR) as (r' & c' & E & _). exact (H _ _ _ E).
Qed.

Definition accepts (o : rres) : Prop := match o with RAccept _ _ _ _ _ _ _ _ => True | _ => False end.

Ltac witness := split; [vm_compute; exact I|apply no_profile; intros r rest c; vm_compute; discriminate].

(** A target byte outside request-target: HAProxy takes any byte 0x21-0x7E
    but '#' ([uri_ok]); here a DQUOTE. *)
Definition w_target : bytes := req_of ["GET /a""b HTTP/1.1"; "Host: a"] [].
Theorem hap_dev_target : accepts (hap_req w_target) /\ forall p, ~ exists r rest c, Req p w_target r rest c.
Proof. witness. Qed.

(** asterisk-form with a method other than OPTIONS: HAProxy refuses it only
    for the methods it knows ([HTTP_METH_OTHER] passes, for "PRI * HTTP/2.0"). *)
Definition w_asterisk : bytes := req_of ["FOO * HTTP/1.1"; "Host: a"] [].
Theorem hap_dev_asterisk : accepts (hap_req w_asterisk) /\ forall p, ~ exists r rest c, Req p w_asterisk r rest c.
Proof. witness. Qed.

(** Not a deviation: HAProxy's header loop only looks for "chunked" and
    marks any other element as another coding, but [h1_handle_headers]
    then refuses the request (422).  Found by running the witness on the
    real binary; the model was missing that check. *)
Definition w_te_elem : bytes :=
  req_of ["POST / HTTP/1.1"; "Host: a"; "Transfer-Encoding: a@b, chunked"] (s2b "0" ++ crlf ++ crlf).
Example hap_te_elem_rejected : hap_req w_te_elem = RErr.
Proof. vm_compute. reflexivity. Qed.

Example hap_req_smoke_413 : hap_req (req_of ["GET / HTTP/1.0"; "Content-Length: 1"] (s2b "x")) = RErr.
Proof. vm_compute. reflexivity. Qed.

Example hap_req_smoke_ws :
  hap_req (req_of ["GET / HTTP/1.1"; "Host: a"; "Connection: upgrade"; "Upgrade: websocket"] []) = RErr.
Proof. vm_compute. reflexivity. Qed.

Example hap_req_smoke_ws_ok :
  accepts (hap_req (req_of ["GET / HTTP/1.1"; "Host: a"; "Connection: upgrade"; "Upgrade: websocket";
                            "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ=="] [])).
Proof. vm_compute. exact I. Qed.

(** An invalid Host value (RFC 9110 §7.2): HAProxy only refuses the bytes of
    [http_authority_has_forbidden_char]. *)
Definition w_host_value : bytes := req_of ["GET / HTTP/1.1"; "Host: a:b:c"] [].
Theorem hap_dev_host_value : accepts (hap_req w_host_value) /\ forall p, ~ exists r rest c, Req p w_host_value r rest c.
Proof. witness. Qed.

(** No Host in an HTTP/1.1 request (RFC 9112 §3.2): HAProxy does not check. *)
Definition w_host_missing : bytes := req_of ["GET / HTTP/1.1"] [].
Theorem hap_dev_host_missing : accepts (hap_req w_host_missing) /\ forall p, ~ exists r rest c, Req p w_host_missing r rest c.
Proof. witness. Qed.

(** Two identical Host lines (RFC 9112 §3.2): HAProxy drops the second
    (REJ_DUP_HOST_HDR is not in the default hardening set). *)
Definition w_host_dup : bytes := req_of ["GET / HTTP/1.1"; "Host: a"; "Host: a"] [].
Theorem hap_dev_host_dup : accepts (hap_req w_host_dup) /\ forall p, ~ exists r rest c, Req p w_host_dup r rest c.
Proof. witness. Qed.

(** ** CONNECT with a body

    HAProxy reads no body for CONNECT and leaves the byte after the header
    section in the stream ([h1_postparse_req_hdrs]); so does every profile
    since the spec follows RFC 9110 §9.3.6 ([Spec.ReqBody]).  This was a
    framing divergence until the spec singled CONNECT out; it is now a
    case of [hap_req_agree].  On the real binary the request is accepted
    and then not forwarded (502): the server side refuses to send a
    CONNECT with a Content-Length. *)
Definition w_connect : bytes := req_of ["CONNECT a:1 HTTP/1.1"; "Host: a:1"; "Content-Length: 1"] (s2b "X").

Theorem connect_body_agrees :
  match hap_req w_connect with RAccept _ _ _ _ b _ r _ => b = [] /\ r = s2b "X" | _ => False end /\
  (exists rq c, Req lenient w_connect rq (s2b "X") c /\ req_body rq = []) /\
  (forall p rq rest c, Req p w_connect rq rest c -> rest = s2b "X").
Proof.
  assert (A : exists rq c, Req lenient w_connect rq (s2b "X") c /\ req_body rq = []).
  { destruct (spec lenient w_connect) as [rq rest c| |] eqn:E; vm_compute in E; try discriminate.
    pose proof (spec_accept lenient w_connect _ _ _ E) as H.
    injection E as Er Erest Ec. subst rest. exists rq, c. split; [exact H|]. rewrite <- Er. vm_compute. reflexivity. }
  split; [vm_compute; auto|split; [exact A|]].
  intros p rq rest c H. destruct A as (rq' & c' & H' & _).
  destruct (req_unique p lenient _ _ _ _ _ _ _ H H') as [_ ->]. reflexivity.
Qed.
