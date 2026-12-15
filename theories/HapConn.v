(** * HAProxy 3.5.0: keeping the client connection open

    RFC 9112 §9.3: an HTTP/1.1 request persists unless a "close"
    connection option is present; an HTTP/1.0 request persists only with
    "keep-alive" ([Spec.persistent]).  §6.1: a server that receives a
    request with Transfer-Encoding in HTTP/1.0 MUST close the connection
    after responding (the [forced] flag of [Spec.Body]).  §9.6: after
    "close" the server MUST close.  Closing earlier is always allowed.

    HAProxy ([h1_parse_connection_header], src/h1.c) splits every
    Connection field line into words and ORs the flags [H1_MF_CONN_CLO]
    and [H1_MF_CONN_KAL] over all lines ([HapHeaders.conn_parse]).
    [h1_set_cli_conn_mode] (src/mux_h1.c) then closes the request side
    when the request is not HTTP/1.1 and has no keep-alive, or has close;
    [HapReq.hap_req] carries this as its [close] flag, together with the
    Transfer-Encoding-in-HTTP/1.0 rule.  On the response side HAProxy can
    only add reasons to close (a response of unknown length, a close in
    the response, a stopping frontend).

    Results:
    - [hap_keep_rfc]: for any field section HAProxy accepts, its decision
      is exactly RFC 9112 §9.3 [persistent]; several Connection lines are
      one list (RFC 9110 §5.3), unlike nginx ([NgxConn]).
    - [hap_req_close]: when HAProxy accepts a request and the RFC reads it,
      HAProxy closes exactly when the RFC says the connection does not
      persist or must close (§6.1), and that choice is one [Req] allows.
    - [hap_conn_two_lines]: "Connection: close" then "Connection:
      keep-alive" closes, as §9.6 requires (nginx keeps it open). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts HapReqLine HapHeaders HapChunked.
From FvHttp Require HapReq HapResp.
Import ListNotations.
Import String.StringSyntax.

Local Open Scope string_scope.

(** The two flags. *)
Definition ck (s : ix) : bool * bool := (ix_clo s, ix_kal s).

Lemma te_word_ck s w s' : te_word s w = Some s' -> ck s' = ck s.
Proof.
  unfold te_word. destruct (is_nil w); [discriminate|].
  destruct (ieq w s_chunked); simpl; destruct (ix_tec s); try discriminate; intros H; injection H as <-; reflexivity.
Qed.

Lemma te_loop_ck f : forall s x s', te_loop f s x = Some s' -> ck s' = ck s.
Proof.
  induction f as [|f IH]; intros s x s' H; simpl in H; [injection H as <-; reflexivity|].
  destruct x as [|c x']; [injection H as <-; reflexivity|].
  destruct (hap_lws c); [exact (IH _ _ _ H)|].
  destruct (fve false false (c :: x')) as [w r]. destruct r as [|a [|b r]]; try discriminate;
    destruct (te_word s (rtrim_lws w)) as [s1|] eqn:Ew; try discriminate;
    rewrite (IH _ _ _ H); exact (te_word_ck _ _ _ Ew).
Qed.

Lemma te_parse_ck s v s' : te_parse s v = Some s' -> ck s' = ck s.
Proof.
  unfold te_parse. destruct (is_nil v); [discriminate|]. intros H. rewrite (te_loop_ck _ _ _ _ H). reflexivity.
Qed.

(** One field line: only a Connection line moves the flags, by the words
    of its value. *)
Lemma index_ck tlr s n v s' o : index tlr s (n, v) = Some (s', o) ->
  ck s' = (ix_clo s || ieq n s_connection && existsb (fun w => ieq w s_close) (list_words (S (length v)) v),
           ix_kal s || ieq n s_connection && existsb (fun w => ieq w s_keep_alive) (list_words (S (length v)) v)).
Proof.
  unfold index. destruct (has_us n) eqn:Hu.
  - intros H. injection H as <- _. rewrite (HapReq.us_not_ieq n s_connection Hu eq_refl). cbn [andb].
    rewrite !orb_false_r. reflexivity.
  - destruct (ieq n s_transfer_encoding) eqn:Ete.
    + rewrite (HapReq.ieq_excl n _ s_connection Ete eq_refl). cbn [andb]. rewrite !orb_false_r.
      destruct (te_parse s v) as [s1|] eqn:Et; [|discriminate]. intros H. injection H as <- _.
      exact (te_parse_ck _ _ _ Et).
    + destruct (ieq n s_content_length) eqn:Ecl.
      * rewrite (HapReq.ieq_excl n _ s_connection Ecl eq_refl). cbn [andb]. rewrite !orb_false_r.
        destruct (cl_parse (ix_clen s) v) as [[[cl w] []]|]; intros H;
          [injection H as <- _ | injection H as <- _ | discriminate]; reflexivity.
      * destruct (ieq n s_connection) eqn:Ec.
        { unfold conn_parse. simpl. destruct (is_nil _); intros H; injection H as <- _; reflexivity. }
        cbn [andb]. rewrite !orb_false_r.
        destruct (ieq n s_upgrade).
        { unfold upg_parse. simpl. destruct (is_nil _); intros H; injection H as <- _; reflexivity. }
        destruct (negb (ix_resp s) && ieq n s_host).
        { destruct (ix_host s); [destruct (ieq2 v b)|destruct (auth_forbidden v)]; intros H; try discriminate;
            injection H as <- _; reflexivity. }
        intros H. injection H as <- _. reflexivity.
Qed.

(** HAProxy's words are the RFC's list elements (RFC 9110 §5.6.1), up to
    empty ones. *)
Lemma list_words_nil f : list_words f [] = [].
Proof. destruct f; reflexivity. Qed.

Lemma words_E f : forall x, all nocrlf x -> length x < f ->
  filter (fun w => negb (is_nil w)) (list_words f x) = HapResp.E x.
Proof.
  induction f as [|f IH]; intros x Hx Hlen; [lia|].
  destruct x as [|c x]; [reflexivity|].
  pose proof (Forall_inv Hx) as Hc. pose proof (Forall_inv_tail Hx) as Hx'. cbv beta in Hc.
  cbn [list_words]. destruct (hap_lws c) eqn:El.
  - assert (Ee : HapResp.E (c :: x) = HapResp.E x).
    { unfold HapResp.E, split_list. cbn [split_list_aux].
      replace (byte_eqb c COMMA) with false by (destruct c; vm_compute in Hc, El |- *; congruence).
      replace (byte_eqb c x22) with false by (destruct c; vm_compute in Hc, El |- *; congruence).
      destruct (split_list_aux false false x) as [|w0 l] eqn:Es; [exfalso; exact (HapResp.split_ne _ _ _ Es)|].
      cbn [cons_hd map]. replace (trim (c :: w0)) with (trim w0); [reflexivity|].
      symmetry. exact (trim_lead [c] w0 (Forall_cons _ (HapResp.nocrlf_spht c Hc El) (Forall_nil _))). }
    rewrite Ee. exact (IH _ Hx' ltac:(simpl in Hlen; lia)).
  - pose proof (HapResp.fve_app (c :: x) false false) as Ea.
    pose proof (HapResp.fve_split (c :: x) false false (fun _ => eq_refl)) as Es.
    destruct (fve false false (c :: x)) as [w r]. cbn [fst snd] in Ea.
    assert (Hr : all nocrlf r) by (rewrite <- Ea in Hx; exact (HapResp.all_app_r _ _ _ Hx)).
    assert (Hh : rtrim_lws w = trim w).
    { destruct w as [|c0 w']; [reflexivity|]. injection Ea as Ec0 Ea. subst c0.
      symmetry. apply HapResp.trim_rtrim_lws; [exact Hc|exact El|].
      rewrite <- Ea in Hx'. exact (HapResp.all_app_l _ _ _ Hx'). }
    unfold HapResp.E, split_list. rewrite Es. rewrite Hh.
    destruct r as [|b r].
    + cbn [tl]. rewrite list_words_nil. reflexivity.
    + cbn [tl map filter]. pose proof (Forall_inv_tail Hr) as Hr'.
      assert (Hl : length r < f).
      { rewrite <- Ea in Hlen. rewrite length_app in Hlen. cbn [length] in Hlen. lia. }
      pose proof (IH r Hr' Hl) as IHr. unfold HapResp.E, split_list in IHr.
      destruct (negb (is_nil (trim w))); [f_equal|]; exact IHr.
Qed.

Lemma ex_words p v : p <> [] -> all nocrlf v ->
  existsb (fun w => ieq w p) (list_words (S (length v)) v) = existsb (bytes_eqb p) (map lower (HapResp.E v)).
Proof.
  intros Hp Hv. rewrite <- (words_E (S (length v)) v Hv ltac:(lia)).
  generalize (list_words (S (length v)) v) as l. induction l as [|w l IH]; [reflexivity|].
  cbn [filter]. destruct (is_nil w) eqn:En; cbn [negb existsb map].
  - destruct w; [|discriminate]. replace (ieq [] p) with false; [exact IH|].
    unfold ieq. destruct p; [congruence|reflexivity].
  - rewrite IH. f_equal. unfold ieq.
    destruct (bytes_eqb (lower w) p) eqn:E1, (bytes_eqb p (lower w)) eqn:E2; try reflexivity;
      [apply bytes_eqb_eq in E1; subst p | apply bytes_eqb_eq in E2; rewrite E2 in E1];
      [rewrite <- E2; symmetry; apply bytes_eqb_eq; reflexivity | rewrite <- E1; apply bytes_eqb_eq; reflexivity].
Qed.

Lemma close_ne : s_close <> [].
Proof. intros H. discriminate H. Qed.
Lemma keep_alive_ne : s_keep_alive <> [].
Proof. intros H. discriminate H. Qed.

(** A whole field section: the flags are the RFC's connection options. *)
Lemma index_all_ck tlr fs : forall s s' out, index_all tlr s fs = Some (s', out) ->
  Forall (fun f => all nocrlf (snd f)) fs ->
  ck s' = (ix_clo s || existsb (bytes_eqb s_close) (conn_options fs),
           ix_kal s || existsb (bytes_eqb s_keep_alive) (conn_options fs)).
Proof.
  induction fs as [|[n v] fs IH]; intros s s' out H Hv; cbn [index_all] in H.
  - injection H as <- _. change (conn_options []) with (@nil bytes). cbn [existsb]. rewrite !orb_false_r. reflexivity.
  - destruct (index tlr s (n, v)) as [[s1 o]|] eqn:Ei; [|discriminate].
    destruct (index_all tlr s1 fs) as [[s2 o2]|] eqn:Ea; [|discriminate]. injection H as <- _.
    pose proof (Forall_inv Hv) as Hv0. cbn [snd] in Hv0.
    rewrite (IH _ _ _ Ea (Forall_inv_tail Hv)).
    pose proof (index_ck _ _ _ _ _ _ Ei) as Hk.
    rewrite (ex_words s_close v close_ne Hv0), (ex_words s_keep_alive v keep_alive_ne Hv0) in Hk.
    unfold ck in Hk. apply pair_equal_spec in Hk as [E1 E2]. rewrite E1, E2.
    unfold conn_options. rewrite HapResp.field_values_cons.
    change (bytes_eqb (lower n) s_connection) with (ieq n s_connection).
    destruct (ieq n s_connection).
    + rewrite HapResp.list_elems_cons, !map_app, !existsb_app.
      cbn [andb]. rewrite !orb_assoc. reflexivity.
    + cbn [andb]. rewrite !orb_false_r. reflexivity.
Qed.

(** ** The decision *)

(** [h1_set_cli_conn_mode], request pass: keep unless close, or not
    HTTP/1.1 and no keep-alive. *)
Definition hap_keep (q11 : bool) (s : ix) : bool := negb (ix_clo s) && (q11 || ix_kal s).

Theorem hap_keep_rfc minor fs s out : index_all false ix0 fs = Some (s, out) ->
  Forall (fun f => all nocrlf (snd f)) fs -> hap_keep (1 <=? minor) s = persistent minor fs.
Proof.
  intros H Hv. pose proof (index_all_ck _ _ _ _ _ H Hv) as Hk. unfold ck in Hk. injection Hk as E1 E2.
  unfold hap_keep, persistent. rewrite E1, E2. reflexivity.
Qed.

(** ** The request: [HapReq.hap_req]'s close flag *)

Lemma vsn_ver11 v : HapReq.vsn_ok v = true -> HapReq.ver11 v = (1 <=? snd (version_of v)).
Proof.
  unfold HapReq.vsn_ok. intros H. apply orb_true_iff in H as [H|H]; apply bytes_eqb_eq in H; subst v; vm_compute; reflexivity.
Qed.

Lemma framing_forced p minor fs f : Framing p minor fs f ->
  f = negb (is_nil_list (field_values s_transfer_encoding fs)) &&
      (negb (is_nil_list (field_values s_content_length fs)) || (minor =? 0)).
Proof.
  intros H; inversion H as [Hte | ? Hte | Hte]; subst.
  - destruct (field_values s_transfer_encoding fs); [congruence|reflexivity].
  - rewrite Hte. reflexivity.
  - rewrite Hte. reflexivity.
Qed.

Lemma reqbody_forced p m minor fs x b tr x' f : ReqBody p m minor fs x b tr x' f ->
  f = negb (is_nil_list (field_values s_transfer_encoding fs)) &&
      (negb (is_nil_list (field_values s_content_length fs)) || (minor =? 0)).
Proof.
  unfold ReqBody. destruct (bytes_eqb m s_CONNECT).
  - intros (_ & _ & _ & HF). exact (framing_forced _ _ _ _ HF).
  - intros HB. exact (framing_forced _ _ _ _ (Body_framing _ _ _ _ _ _ _ _ HB)).
Qed.

(** When HAProxy accepts a request that the RFC reads (under any request
    profile [q]), HAProxy closes exactly when RFC 9112 §9.3 says the
    connection does not persist, or §6.1 says it must close (chunked in
    HTTP/1.0); and the RFC's [Req] holds with HAProxy's choice. *)
Theorem hap_req_close q x m u v fs b tr r c rq r' c' :
  HapReq.hap_req x = HapReq.RAccept m u v fs b tr r c -> Req q x rq r' c' ->
  c = negb (persistent (snd (req_version rq)) (req_fields rq)) ||
      ((snd (req_version rq) =? 0) && negb (is_nil_list (field_values s_transfer_encoding (req_fields rq)))) /\
  Req q x rq r' c.
Proof.
  intros H HR. unfold HapReq.hap_req in H.
  destruct (hap_reqline x) as [[[m0 u0] v0] x1| |] eqn:Erl; try discriminate.
  destruct (hap_headers false ix0 x1) as [s fs0 x2| |] eqn:Eh; try discriminate.
  destruct (HapReq.uri_check (HapReq.find_meth m0) u0 (ix_host s)) as [addh|]; [|discriminate].
  destruct (ix_te s && match ix_clen s with Some _ => true | None => false end) eqn:Etc; [discriminate|].
  destruct (ix_te s && negb (ix_chnk s)) eqn:Etn; [discriminate|].
  destruct (HapReq.vsn_ok v0) eqn:Evs; [|discriminate]. cbn [negb] in H.
  destruct (HapReq.mux_ok (HapReq.find_meth m0) v0 s (fs0 ++ addh)); [|discriminate]. cbn [negb] in H.
  assert (Hc : c = ix_clo s || ix_te s && negb (HapReq.ver11 v0) || negb (HapReq.ver11 v0) && negb (ix_kal s)).
  { cbv zeta in H.
    repeat match type of H with
      | context [if ?e then _ else _] => destruct e
      | context [match ?e with _ => _ end] => destruct e
    end; try discriminate; injection H; intros; subst; reflexivity. }
  clear H. revert Hc. apply hap_reqline_refines in Erl.
  destruct (hap_fields_back false _ x1 ix0 [] s fs0 x2 Eh) as (fsH & out & HX & Hi & _).
  inversion HR as [x0 mq t maj minor fsq x1q body trq x' forced close Hhead Hmaj Ht Hh Hco Hb0 Hcl]; subst.
  destruct (hap_rl_agree q x m0 u0 v0 x1 _ fsq x1q Erl Hhead) as (Erl' & _ & _ & HF).
  injection Erl' as -> -> E3.
  destruct (HapReq.hap_det q false x1 fsH x2 HX None true fsq x1q HF) as (o & Ho & -> & ->).
  injection Ho as <-. cbn [app] in *. intros Hc.
  pose proof (HapReq.xfields_vals false _ _ _ HX) as Hvals.
  pose proof (hap_keep_rfc minor fsH s out Hi Hvals) as Hk.
  pose proof (HapReq.index_all_te false fsH ix0 s out Hi) as Ete. cbn [ix_te ix0 orb] in Ete.
  pose proof (HapReq.index_all_cl false fsH ix0 s out Hi) as Ecl. cbn [ix_clen ix0] in Ecl.
  rewrite (vsn_ver11 v0 Evs) in Hc. unfold version_of in Hc. cbn [snd] in Hc. rewrite <- H in Hc.
  pose proof (reqbody_forced _ _ _ _ _ _ _ _ _ Hb0) as Hf.
  cbn [req_version req_fields snd].
  assert (Heq : c = negb (persistent minor fsH) ||
      ((minor =? 0) && negb (is_nil_list (field_values s_transfer_encoding fsH)))).
  { rewrite Hc, <- Hk, <- Ete. unfold hap_keep.
    destruct (ix_clo s), (ix_te s), (ix_kal s), minor; reflexivity. }
  split; [exact Heq|].
  econstructor; try eassumption.
  1: reflexivity.   intros Hc0. rewrite Hc0 in Heq. symmetry in Heq. apply orb_false_iff in Heq as [Hp Ht0].
  split; [|destruct (persistent minor fsH); [reflexivity|discriminate]].
  rewrite Hf. rewrite <- Ete in Ht0 |- *.
  destruct (ix_te s) eqn:Ets; [|reflexivity]. cbn [andb].
  destruct Ecl as [[Hcv _]|(v1 & cl & w & _ & _ & Ecl')]; [|rewrite Ecl' in Etc; discriminate].
  rewrite Hcv. cbn. rewrite andb_true_r in Ht0. exact Ht0.
Qed.

(** ** Several Connection lines are one list *)

Definition w_two_lines : bytes :=
  HapReq.req_of ["GET / HTTP/1.1"; "Host: a"; "Connection: close"; "Connection: keep-alive"] [].

Theorem hap_conn_two_lines :
  match HapReq.hap_req w_two_lines with HapReq.RAccept _ _ _ _ _ _ _ c => c = true | _ => False end.
Proof. vm_compute. reflexivity. Qed.
