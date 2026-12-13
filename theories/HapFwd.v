(** * HAProxy 3.5.0 as a reverse proxy: what it sends to the client

    [HapResp] models how HAProxy reads the upstream response.  This file
    models what [mux_h1] then writes to an HTTP/1 client (default
    configuration, http-keep-alive mode), and checks it against the RFC.

    - Status line ([h1_format_htx_stline]): "HTTP/1.1" if the upstream
      version is 1.1 or later ([HTX_SL_F_VER_11]), otherwise the upstream
      version bytes as received ("HTTP/1.0"); the code; the reason (the
      upstream's, or the standard one when empty), taken as [rs].
    - Fields ([h1_make_headers]): the fields [HapResp] keeps (Connection
      already cleaned of "close" and "keep-alive", names with "_"
      dropped).  The first Transfer-Encoding is rewritten to "chunked" and
      the others dropped, and all are dropped unless the output is chunked
      ([H1_MF_CHNK]); the first Content-Length is kept and the others
      dropped, and all are dropped unless the output has [H1_MF_CLEN].
      Everything else, including a Connection header that still lists
      other options and the fields it names, and Keep-Alive, is copied.
      Names are written lowercase by HTX; case is not modelled.
    - At the end of the header section ([h1_make_eoh]): "Connection: close"
      (HTTP/1.1 output) or "Connection: keep-alive" (HTTP/1.0 output or
      HTTP/1.0 client) per the connection mode, then "Transfer-Encoding:
      chunked" if the output is chunked and none was written.  A HEAD
      response with no length to a 1.1 client also gets it.
    - Framing ([h1_make_stline], [h1_make_data]): no content after 204,
      304 and HEAD; a chunked upstream is re-chunked for an HTTP/1.1
      client (sizes in hexadecimal, uppercase and possibly zero-padded:
      any [hx_ok] writer), with its trailers, and delimited by close for an
      HTTP/1.0 client; a Content-Length is kept; otherwise close.

    [hap_fwd_go] follows [HapResp.hap_resp_go] step by step and returns
    what is written ([HFOut]).

    Results:
    - [hap_fwd_no_split]: every RFC client profile reads HAProxy's output
      as one response with the same status and content, ending where
      HAProxy stopped, provided the written field lines are in the strict
      grammar and the output is not an HTTP/1.0 status line over chunked
      content.
    - Deviations, each with a witness:
      [hap_fwd_dev_version]: an HTTP/1.0 upstream's version is forwarded
      (RFC 9110 §6.2: an intermediary MUST send its own version); with a
      chunked HTTP/1.0 upstream the output is an HTTP/1.0 response with
      Transfer-Encoding, which a strict client rejects (RFC 9112 §6.1);
      [hap_fwd_dev_conn_opt]: a field named in Connection is forwarded
      (RFC 9110 §7.6.1), together with the Connection header naming it;
      [hap_fwd_dev_keep_alive]: Keep-Alive is forwarded after the
      "keep-alive" option that made it hop-by-hop has been removed. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Response H1Ser RSer FwdSer
  HapReqLine HapHeaders HapChunked.
From FvHttp Require HapReq HapResp.
Import ListNotations.
Import String.StringSyntax.

Local Open Scope string_scope.

Definition s2b (s : String.string) : bytes := HapReqLine.s2b s.

(** ** The fields written *)

Fixpoint hap_hdrs (chnk clen ste scl : bool) (fs : list field) : list field :=
  match fs with
  | [] => []
  | (n, v) :: fs' =>
      if ieq n s_transfer_encoding then
        if chnk && negb ste then (n, s_chunked) :: hap_hdrs chnk clen true scl fs'
        else hap_hdrs chnk clen ste scl fs'
      else if ieq n s_content_length then
        if clen && negb scl then (n, v) :: hap_hdrs chnk clen ste true fs'
        else hap_hdrs chnk clen ste scl fs'
      else (n, v) :: hap_hdrs chnk clen ste scl fs'
  end.

Inductive hfr := HBodiless | HLen | HChunk | HClose.

Record hap_out := mkHapOut { ho_ka : bool (** keep-alive mode toward the client *) }.

Definition is_head (m : bytes) : bool := match HapReq.find_meth m with HapReq.MHead => true | _ => false end.
Definition hap_bodiless (m : bytes) (code : nat) : bool := (code =? 204) || (code =? 304) || is_head m.

Definition te_f : field := (s2b "transfer-encoding", s_chunked).
Definition conn_f (v : bytes) : field := (s2b "connection", v).

Definition hap_conn (o : hap_out) (q11 v11 chnk : bool) (k : hfr) : list field :=
  let kal := ho_ka o && match k with HClose => false | _ => true end && negb (negb v11 && chnk) in
  if kal then (if negb v11 || negb q11 then [conn_f (s2b "keep-alive")] else [])
  else (if v11 then [conn_f (s2b "close")] else []).

Definition ofr_of (k : hfr) (cs : list bytes) (tr : list field) : ofr :=
  match k with HBodiless => OBodiless | HLen => OLen | HChunk => OChunk cs tr | HClose => OClose end.

(** The fields written, for upstream flags [s], fields [fs], client version
    [q11] and output kind [k]. *)
Definition hap_out_fields (o : hap_out) (q11 : bool) (m v : bytes) (code : nat) (s : ix) (fs : list field) (k : hfr) : list field :=
  let v11 := HapReq.ver11 v in
  let chnk := ix_te s && q11 && negb (code =? 204) in
  let clen := match ix_clen s with Some _ => true | None => false end && negb (code =? 204) in
  let fo := hap_hdrs chnk clen false false fs in
  let head_add := is_head m && negb (code =? 204) && negb (code =? 304) && v11 && q11 &&
                  negb (ix_te s) && negb clen in
  fo ++ hap_conn o q11 v11 chnk k ++
  (if (chnk || head_add) && is_nil_list (field_values s_transfer_encoding fo) then [te_f] else []).

Definition hap_emit (o : hap_out) (hx : nat -> bytes) (part : bytes -> list bytes) (q11 : bool) (m v : bytes)
    (code : nat) (rs : bytes) (s : ix) (fs : list field) (k : hfr) (b : bytes) (tr : list field) : bytes :=
  oser hx (if HapReq.ver11 v then s_HTTP11 else v) code rs (hap_out_fields o q11 m v code s fs k)
    (ofr_of k (part b) tr) b.

(** ** The forwarding run *)

(** [HFOut v code k fso tr b out rest]: upstream version [v], status
    [code], output kind [k], the fields [fso] and trailers [tr] written,
    the content [b], the bytes [out] written, and the upstream bytes
    [rest] left. *)
Inductive hfwd :=
| HFOut (v : bytes) (code : nat) (k : hfr) (fso tr : list field) (b out rest : bytes)
| HFNone.

Definition hfout (o : hap_out) (hx : nat -> bytes) (part : bytes -> list bytes) (q11 : bool) (m v : bytes)
    (code : nat) (rs : bytes) (s : ix) (fs : list field) (k : hfr) (b : bytes) (tr : list field) (rest : bytes) : hfwd :=
  HFOut v code k (hap_out_fields o q11 m v code s fs k) tr b (hap_emit o hx part q11 m v code rs s fs k b tr) rest.

Fixpoint hap_fwd_go (fuel : nat) (o : hap_out) (hx : nat -> bytes) (part : bytes -> list bytes) (rs : bytes)
    (eof q11 : bool) (m x : bytes) : hfwd :=
  match fuel with
  | 0 => HFNone
  | S f =>
      match HapResp.prun HapResp.PBefore x with
      | HapResp.PDone v code _ x1 =>
          match hap_headers false ix0r x1 with
          | HDone s fs x2 =>
              let v11 := HapReq.ver11 v in
              let mt := HapReq.find_meth m in
              if negb (HapResp.head_ok code v s fs) then HFNone
              else if (code <? 200) && negb (q11 && v11) then HFNone
              else if (code =? 101) || (HapReq.is_connect mt && (code <? 300) && (200 <=? code)) then HFNone
              else if code <? 200 then hap_fwd_go f o hx part rs eof q11 m x2
              else if hap_bodiless m code then hfout o hx part q11 m v code rs s fs HBodiless [] [] x2
              else if ix_te s then
                match hap_chunked x2 with
                | CDone b tr r => hfout o hx part q11 m v code rs s fs (if q11 then HChunk else HClose) b tr r
                | _ => HFNone
                end
              else match ix_clen s with
                   | Some n =>
                       let k := N.to_nat n in
                       if length x2 <? k then HFNone
                       else hfout o hx part q11 m v code rs s fs HLen (firstn k x2) [] (skipn k x2)
                   | None => if eof then hfout o hx part q11 m v code rs s fs HClose x2 [] [] else HFNone
                   end
          | _ => HFNone
          end
      | _ => HFNone
      end
  end.

Definition hap_fwd (o : hap_out) (hx : nat -> bytes) (part : bytes -> list bytes) (rs : bytes)
    (eof q11 : bool) (m x : bytes) : hfwd :=
  hap_fwd_go (S (length x)) o hx part rs eof q11 m x.

(** ** Field values of what is written *)

Lemma ieq_te_cl n : ieq n s_transfer_encoding = true -> ieq n s_content_length = false.
Proof. intros H. apply (HapReq.ieq_excl n _ _ H). reflexivity. Qed.

Lemma fv_cons nm (n v : bytes) (fs : list field) :
  field_values nm (@cons field (n, v) fs) = (if ieq n nm then [v] else []) ++ field_values nm fs.
Proof. unfold field_values, ieq. cbn [filter fst]. destruct (bytes_eqb (lower n) nm); reflexivity. Qed.

Lemma hdrs_te_off clen ste scl fs : field_values s_transfer_encoding (hap_hdrs false clen ste scl fs) = [].
Proof.
  revert ste scl. induction fs as [|[n v] fs IH]; intros ste scl; [reflexivity|]. cbn [hap_hdrs].
  destruct (ieq n s_transfer_encoding) eqn:E1; [apply IH|].
  destruct (ieq n s_content_length); [destruct (clen && negb scl)|]; rewrite ?fv_cons, ?E1; apply IH.
Qed.

Lemma hdrs_cl_off chnk ste scl fs : field_values s_content_length (hap_hdrs chnk false ste scl fs) = [].
Proof.
  revert ste scl. induction fs as [|[n v] fs IH]; intros ste scl; [reflexivity|]. cbn [hap_hdrs].
  destruct (ieq n s_transfer_encoding) eqn:E1.
  - destruct (chnk && negb ste); rewrite ?fv_cons, ?(ieq_te_cl n E1); apply IH.
  - destruct (ieq n s_content_length) eqn:E2; [apply IH|]. rewrite fv_cons, E2. apply IH.
Qed.

Lemma hdrs_te_on clen ste scl fs :
  field_values s_transfer_encoding (hap_hdrs true clen ste scl fs) = [] \/
  (ste = false /\ field_values s_transfer_encoding (hap_hdrs true clen ste scl fs) = [s_chunked]).
Proof.
  revert ste scl. induction fs as [|[n v] fs IH]; intros ste scl; [left; reflexivity|]. cbn [hap_hdrs].
  destruct (ieq n s_transfer_encoding) eqn:E1.
  - destruct ste; cbn [negb andb].
    + apply IH.
    + right. split; [reflexivity|]. rewrite fv_cons, E1. destruct (IH true scl) as [->|[E _]]; [reflexivity|discriminate].
  - destruct (ieq n s_content_length); [destruct (clen && negb scl)|]; rewrite ?fv_cons, ?E1; apply IH.
Qed.

Lemma hdrs_cl_gen chnk fs : forall ste scl, field_values s_content_length (hap_hdrs chnk true ste scl fs) =
  if scl then [] else firstn 1 (field_values s_content_length fs).
Proof.
  induction fs as [|[n v] fs IH]; intros ste scl; [destruct scl; reflexivity|]. cbn [hap_hdrs].
  rewrite (fv_cons s_content_length n v fs).
  destruct (ieq n s_transfer_encoding) eqn:E1.
  - rewrite (ieq_te_cl n E1). cbn [app]. destruct (chnk && negb ste); rewrite ?fv_cons, ?(ieq_te_cl n E1); apply IH.
  - destruct (ieq n s_content_length) eqn:E2.
    + destruct scl; cbn [andb negb].
      * rewrite IH. reflexivity.
      * rewrite fv_cons, E2, IH. reflexivity.
    + cbn [app]. rewrite fv_cons, E2, IH. reflexivity.
Qed.

Lemma hdrs_cl_on chnk ste fs w : field_values s_content_length fs = [w] ->
  field_values s_content_length (hap_hdrs chnk true ste false fs) = [w].
Proof. intros H. rewrite hdrs_cl_gen, H. reflexivity. Qed.

Lemma fv_conn nm o q11 v11 chnk k : nm <> s2b "connection" ->
  field_values nm (hap_conn o q11 v11 chnk k) = [].
Proof.
  intros Hn. assert (E : bytes_eqb (lower (s2b "connection")) nm = false).
  { destruct (bytes_eqb _ nm) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E. exfalso. apply Hn. rewrite <- E. reflexivity. }
  unfold hap_conn. destruct (_ && _ && _); [destruct (_ || _)|destruct v11];
    unfold field_values, conn_f; cbn [filter fst]; rewrite ?E; reflexivity.
Qed.

(** ** Content-Length values from the indexing *)

Lemma is_dig_digit b : is_dig b = true -> matchb DIGIT [b] = true.
Proof.
  unfold is_dig, rng. intros H. apply andb_true_iff in H as [H1 H2].
  apply Nat.leb_le in H1, H2. apply matchb_spec. apply MRange. cbn. lia.
Qed.

Lemma cl_digits_w f : forall first cl0 acc x cl w r, cl_digits f first cl0 acc x = Some (cl, w, r) ->
  exists ds, w = rev acc ++ ds /\ Forall (fun b => is_dig b = true) ds /\
    cl = fold_left (fun a b => a * 10 + dval b)%N ds cl0 /\ (first = true -> ds <> []).
Proof.
  induction f as [|f IH]; intros first cl0 acc x cl w r H; [discriminate|]. cbn [cl_digits] in H.
  destruct x as [|c x'].
  - destruct first; [discriminate|]. injection H as <- <- _. exists []. rewrite app_nil_r. repeat split; auto.
    intros E; discriminate.
  - destruct (is_dig c) eqn:Ed.
    + destruct ((cl0 =? 0)%N && negb first && rej_cl_lead_zero); [discriminate|].
      destruct (ullong_max / 10 <? cl0)%N; [discriminate|].
      destruct (ullong_max <? cl0 * 10 + dval c)%N; [discriminate|].
      destruct (IH _ _ _ _ _ _ _ H) as (ds & -> & F & Hc & _). exists (c :: ds).
      split; [cbn [rev]; rewrite <- app_assoc; reflexivity|]. split; [constructor; assumption|].
      split; [exact Hc|discriminate].
    + destruct first; [discriminate|]. injection H as <- <- _. exists []. rewrite app_nil_r. repeat split; auto.
      intros E; discriminate.
Qed.

Lemma cl_loop_w f : forall x cl w, cl_loop f None x = Some (cl, w) ->
  w <> [] /\ Forall (fun b => is_dig b = true) w /\ cl = fold_left (fun a b => a * 10 + dval b)%N w 0%N.
Proof.
  induction f as [|f IH]; intros x cl w H; [discriminate|]. cbn [cl_loop] in H.
  destruct x as [|c x']; [discriminate|].
  destruct (hap_lws c); [exact (IH _ _ _ H)|].
  destruct (cl_digits (S (length (c :: x'))) true 0 [] (c :: x')) as [[[cl0 w0] r]|] eqn:Ed; [|discriminate].
  destruct (cl_tail r) as [[more r']|]; [|discriminate].
  destruct more; [rewrite HapReq.cl_loop_prev in H; discriminate|].
  injection H as <- <-. destruct (cl_digits_w _ _ _ _ _ _ _ _ Ed) as (ds & -> & F & -> & Hne).
  cbn [rev app]. auto.
Qed.

Lemma cl_parse_w v cl w : cl_parse None v = Some (cl, w, true) ->
  matches content_length w /\ decimal_value w = N.to_nat cl.
Proof.
  unfold cl_parse. destruct (cl_loop _ None v) as [[cl0 w0]|] eqn:El; [|discriminate].
  intros H. injection H as <- <-. destruct (cl_loop_w _ _ _ _ El) as (Hne & F & ->).
  split.
  - apply plus_of; [exact Hne|]. eapply Forall_impl; [|exact F]. exact is_dig_digit.
  - change 0%N with (N.of_nat 0). rewrite (HapReq.fold_dec w0 0 F), Nat2N.id. reflexivity.
Qed.

Lemma index_out_cl tlr s n v s' o : index tlr s (n, v) = Some (s', o) ->
  field_values s_content_length o =
  if ieq n s_content_length then match cl_parse (ix_clen s) v with Some (_, w, true) => [w] | _ => [] end else [].
Proof.
  unfold index. destruct (has_us n) eqn:Hu.
  { intros H. injection H as _ <-. rewrite (HapReq.us_not_ieq n s_content_length Hu eq_refl). reflexivity. }
  destruct (ieq n s_transfer_encoding) eqn:Ete.
  { rewrite (ieq_te_cl n Ete). destruct (te_parse s v); [|discriminate]. intros H. injection H as _ <-.
    rewrite fv_cons, (ieq_te_cl n Ete). reflexivity. }
  destruct (ieq n s_content_length) eqn:Ecl.
  { destruct (cl_parse (ix_clen s) v) as [[[cl w] []]|]; intros H; [| |discriminate]; injection H as _ <-;
      [rewrite fv_cons, Ecl|]; reflexivity. }
  destruct (ieq n s_connection).
  { destruct (conn_parse (negb tlr) s v) as [s1 v']. destruct (is_nil v'); intros H; injection H as _ <-;
      [|rewrite fv_cons, Ecl]; reflexivity. }
  destruct (ieq n s_upgrade).
  { destruct (upg_parse (negb tlr) s v) as [s1 v']. destruct (is_nil v'); intros H; injection H as _ <-;
      [|rewrite fv_cons, Ecl]; reflexivity. }
  destruct (negb (ix_resp s) && ieq n s_host).
  { destruct (ix_host s); [destruct (ieq2 v b)|destruct (auth_forbidden v)]; intros H; try discriminate;
      injection H as _ <-; rewrite ?fv_cons, ?Ecl; reflexivity. }
  intros H. injection H as _ <-. rewrite fv_cons, Ecl. reflexivity.
Qed.

Lemma index_all_cl_out tlr fs0 : forall s0 s out, index_all tlr s0 fs0 = Some (s, out) ->
  (forall b, ix_clen s0 = Some b -> field_values s_content_length out = [] /\ ix_clen s = Some b) /\
  (ix_clen s0 = None ->
   match ix_clen s with
   | None => field_values s_content_length out = []
   | Some n => exists w, field_values s_content_length out = [w] /\ matches content_length w /\ decimal_value w = N.to_nat n
   end).
Proof.
  induction fs0 as [|[n v] fs0 IH]; intros s0 s out H; cbn [index_all] in H.
  - injection H as <- <-. split; [intros b ->; auto|intros ->; reflexivity].
  - destruct (index tlr s0 (n, v)) as [[s1 o]|] eqn:Ei; [|discriminate].
    destruct (index_all tlr s1 fs0) as [[s2 out']|] eqn:Ea; [|discriminate]. injection H as <- <-.
    destruct (IH _ _ _ Ea) as [IHs IHn]. pose proof (index_out_cl _ _ _ _ _ _ Ei) as Ho.
    destruct (HapReq.index_flags _ _ _ _ _ _ Ei) as [_ Hf]. rewrite field_values_app, Ho.
    destruct (ieq n s_content_length).
    + destruct Hf as (E0 & cl & w & Hp & E1). rewrite E0, Hp.
      split; [intros b Hb; discriminate Hb|intros _].
      destruct (IHs cl E1) as [-> ->]. exists w. split; [reflexivity|]. exact (cl_parse_w _ _ _ Hp).
    + rewrite Hf in IHs, IHn. split; [exact IHs|exact IHn].
Qed.

(** ** No response splitting *)

Lemma is_head_eqb m : is_head m = bytes_eqb m s_HEAD.
Proof.
  unfold is_head, HapReq.find_meth.
  repeat match goal with |- context [if bytes_eqb m ?c then _ else _] =>
    let E := fresh in destruct (bytes_eqb m c) eqn:E; [apply bytes_eqb_eq in E; subst m; reflexivity|] end.
  destruct (bytes_eqb m s_HEAD) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E. subst m. discriminate.
Qed.

Lemma bodiless_no_body m code : 200 <= code -> no_body m code = hap_bodiless m code.
Proof.
  intros H. unfold no_body, hap_bodiless. rewrite is_head_eqb.
  replace (code <? 200) with false by (symmetry; apply Nat.ltb_ge; exact H).
  rewrite andb_false_r, orb_false_r. destruct (bytes_eqb m s_HEAD), (code =? 204), (code =? 304); reflexivity.
Qed.

Definition v_ok (v : bytes) (k : hfr) : Prop :=
  HapReq.ver11 v = true \/ (v = s_HTTP10 /\ k <> HChunk).

Lemma out_ver v k : v_ok v k ->
  ver_ok (if HapReq.ver11 v then s_HTTP11 else v) (if HapReq.ver11 v then 1 else 0) /\
  (k = HChunk -> HapReq.ver11 v = true).
Proof.
  intros [H|[-> Hk]].
  - rewrite H. split; [left; auto|auto].
  - split; [right; auto|intros E; contradiction].
Qed.

Theorem hap_fwd_no_split rq o hx part rs f eof q11 m x v code k fso tr b out rest eof' y :
  hap_fwd_go f o hx part rs eof q11 m x = HFOut v code k fso tr b out rest ->
  hx_ok hx -> (forall d, concat (part d) = d) ->
  bytes_eqb m s_CONNECT = false -> v_ok v k ->
  matchb reason_phrase rs = true -> bytes_eqb (trim_lws (SP :: rs)) rs = true ->
  forallb field_ok fso = true -> forallb field_ok tr = true ->
  (k = HClose -> eof' = true /\ y = []) ->
  exists r' c', spec_resp rq eof' m (out ++ y) = RAccept r' y c' /\
    rsp_status r' = code /\ rsp_reason r' = rs /\ rsp_body r' = (if hap_bodiless m code then [] else b).
Proof.
  revert x. induction f as [|f IH]; intros x H Hx Hp Hm Hv Hr Htr Hfs Htrs Hcl; [discriminate|].
  cbn [hap_fwd_go] in H.
  destruct (HapResp.prun HapResp.PBefore x) as [v0 code0 r0 x1| |]; try discriminate.
  destruct (hap_headers false ix0r x1) as [s fs x2| |] eqn:Eh; try discriminate.
  destruct (HapResp.head_ok code0 v0 s fs) eqn:Eok; cbn [negb] in H; [|discriminate].
  destruct ((code0 <? 200) && negb (q11 && HapReq.ver11 v0)); [discriminate|].
  destruct ((code0 =? 101) || (HapReq.is_connect (HapReq.find_meth m) && (code0 <? 300) && (200 <=? code0))) eqn:Etn;
    [discriminate|].
  destruct (code0 <? 200) eqn:Elt; [exact (IH _ H Hx Hp Hm Hv Hr Htr Hfs Htrs Hcl)|].
  apply Nat.ltb_ge in Elt.
  assert (Htun : tunnel m code0 = false).
  { unfold tunnel. rewrite Hm. replace (code0 =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
  (* the Content-Length the upstream sent, as HAProxy keeps it *)
  destruct (proj1 (hap_headers_refines false ix0r x1 s fs x2 true) Eh) as (fs0 & _ & Ei).
  destruct (index_all_cl_out _ _ _ _ _ Ei) as [_ Hcl0]. specialize (Hcl0 eq_refl).
  (* REJ_CL_TE *)
  assert (Hclte : ix_te s = true -> ix_clen s = None).
  { unfold HapResp.head_ok in Eok. intros Ht. rewrite Ht in Eok.
    destruct (ix_clen s); [|reflexivity]. cbn [negb andb] in Eok.
    rewrite !andb_false_r in Eok. cbn in Eok. discriminate. }
  assert (Hlt1000 : code0 < 1000).
  { unfold HapResp.head_ok in Eok. rewrite !andb_true_iff in Eok.
    destruct Eok as [[[[[[[_ _] H599] _] _] _] _] _]. apply Nat.leb_le in H599. lia. }
  (* every output goes through [hfout]; collect what it needs *)
  assert (G : forall kk bb trr rr, hfout o hx part q11 m v0 code0 rs s fs kk bb trr rr = HFOut v code k fso tr b out rest ->
     (kk = HBodiless -> hap_bodiless m code0 = true) ->
     (kk <> HBodiless -> hap_bodiless m code0 = false) ->
     (kk = HChunk -> ix_te s = true /\ q11 = true /\ concat (part bb) = bb) ->
     (kk = HLen -> ix_te s = false /\ exists n, ix_clen s = Some n /\ length bb = N.to_nat n) ->
     (kk = HClose -> (ix_te s = true /\ q11 = false) \/ (ix_te s = false /\ ix_clen s = None)) ->
     exists r' c', spec_resp rq eof' m (out ++ y) = RAccept r' y c' /\
       rsp_status r' = code /\ rsp_reason r' = rs /\ rsp_body r' = (if hap_bodiless m code then [] else b)).
  { intros kk bb trr rr Ho Hb1 Hb2 Hk1 Hk2 Hk3. unfold hfout in Ho. injection Ho as <- <- <- <- <- <- <- _.
    destruct (out_ver v0 kk Hv) as [Hver Hv11].
    assert (Hok : ofr_ok m code0 (if HapReq.ver11 v0 then 1 else 0) (hap_out_fields o q11 m v0 code0 s fs kk)
                    (ofr_of kk (part bb) trr) bb eof' y).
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
        rewrite hdrs_te_off, hdrs_cl_off. destruct (Hcl eq_refl) as [-> ->]. auto. }
    assert (Hfs' := Hfs).
    destruct (oser_all_profiles rq hx m _ _ code0 rs _ _ bb eof' y Hx Hver Hlt1000 Hr Htr Hfs' Hok)
      as (r' & c' & E & Hs & Hrs & Hbd).
    exists r', c'. split; [exact E|]. split; [exact Hs|]. split; [exact Hrs|]. rewrite Hbd.
    destruct kk; cbn [ofr_of obody]; [rewrite (Hb1 eq_refl); reflexivity| | |];
      rewrite (Hb2 ltac:(discriminate)); reflexivity. }
  (* the branches *)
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

(** ** Deviations *)

Definition o0 : hap_out := mkHapOut true.
Definition part1 (d : bytes) : list bytes := [d].
Definition get : bytes := s2b "GET".
Definition reason_ok : bytes := s2b "OK".
Definition crlf : bytes := [CR; LF].
Definition resp_of (ls : list String.string) (body : bytes) : bytes :=
  flat_map (fun l => s2b l ++ crlf) ls ++ crlf ++ body.

Definition w_v10_te : bytes :=
  resp_of ["HTTP/1.0 200 OK"; "Transfer-Encoding: chunked"] (s2b "1" ++ crlf ++ s2b "a" ++ crlf ++ s2b "0" ++ crlf ++ crlf).

Example hap_fwd_dev_version :
  match hap_fwd o0 hex part1 reason_ok true true get w_v10_te with
  | HFOut v code k fso _ b out _ =>
      v = s_HTTP10 /\ k = HChunk /\ b = s2b "a" /\ firstn 8 out = s_HTTP10 /\
      field_values s_transfer_encoding fso = [s_chunked] /\
      spec_resp rstrict true get out = RReject
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

Definition w_conn : bytes := resp_of ["HTTP/1.1 200 OK"; "Connection: X-Secret"; "X-Secret: 1"; "Content-Length: 0"] [].

Example hap_fwd_dev_conn_opt :
  match hap_fwd o0 hex part1 reason_ok false true get w_conn with
  | HFOut _ _ _ fso _ _ _ _ =>
      field_values (s2b "x-secret") fso = [s2b "1"] /\ field_values s_connection fso = [s2b "X-Secret"]
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

Definition w_ka : bytes := resp_of ["HTTP/1.1 200 OK"; "Connection: keep-alive"; "Keep-Alive: timeout=5"; "Content-Length: 0"] [].

Example hap_fwd_dev_keep_alive :
  match hap_fwd o0 hex part1 reason_ok false true get w_ka with
  | HFOut _ _ _ fso _ _ _ _ =>
      field_values (s2b "keep-alive") fso = [s2b "timeout=5"] /\ field_values s_connection fso = []
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.
