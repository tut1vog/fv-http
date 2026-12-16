(** * HTTP/2 message semantics, the rest of it (H2-S5)

    Stage H2-S5 of [docs/h2-requirements.md]: the clauses of RFC 9113
    §8 that [theories/H2Msg.v] left out because the smuggling query did
    not need them -- the response direction (§8.3.2), interim responses
    (§8.1), the CONNECT method (§8.5), cookie concatenation (§8.2.3)
    and the remaining pseudo-header rules of §8.3.1.

    [theories/H2Msg.v] is untouched: it holds the request direction and
    is depended on by the translation layer, so the new material is
    built on top of it rather than inside it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec H2Wire H2Frame H2Msg.
Import ListNotations.

(** ** The response's one pseudo-header (§8.3.2)

    ":status" is the only pseudo-header defined for responses, and
    "MUST be included in all responses, including interim responses;
    otherwise, the response is malformed".  §8.3 adds the other half:
    "Pseudo-header fields defined for requests MUST NOT appear in
    responses; pseudo-header fields defined for responses MUST NOT
    appear in requests." *)

Definition status_name : bytes := [COLON; x73; x74; x61; x74; x75; x73].

Record h2resp := mkH2Resp {
  p_status : bytes;
  p_fields : list field;
  p_body : bytes;
  p_trailers : list field
}.

(** The same shape as [H2Msg.split_pseudo]: pseudo-headers first, one
    of them at most, and any name other than ":status" -- a request
    pseudo-header included -- is malformed. *)
Fixpoint split_status (seen_regular : bool) (st : option bytes)
  (fs : list field) : option (option bytes * list field) :=
  match fs with
  | [] => Some (st, [])
  | (n, v) :: fs' =>
      if is_pseudo n then
        if seen_regular then None
        else if bytes_eqb n status_name then
          match st with
          | None => split_status false (Some v) fs'
          | Some _ => None                     (** repeated :status *)
          end
        else None                              (** request pseudo, or unknown *)
      else
        match split_status true st fs' with
        | None => None
        | Some (st', rest) => Some (st', (n, v) :: rest)
        end
  end.

(** §8.3.2: the status is the three-digit code, so a value that is not
    three digits is malformed. *)
Definition status_code (v : bytes) : option nat :=
  match v with
  | [_; _; _] => decimal v
  | _ => None
  end.

Definition informational (c : nat) : bool := Nat.leb 100 c && Nat.leb c 199.

(** ** Which responses have no content (RFC 9110 §6.4.1)

    §8.1.1: "A response that is defined to have no content, as described
    in [HTTP] Section 6.4.1, MAY have a non-zero content-length header
    field, even though no content is included in DATA frames."  RFC 9110
    §6.4.1 defines that set by the status *and the request*: "All 1xx
    (Informational), 204 (No Content), and 304 (Not Modified) responses
    do not include content", "Responses to the HEAD request method never
    include content", and a 2xx response to CONNECT switches the stream
    to tunnel mode instead of carrying content.  So the response reading
    takes the request method [m] as an argument, as the HTTP/1.1
    response relation [Response.Resp] already does.

    Two separate things follow from the set, and they are kept apart:

    - [cl_consistent_resp]: whether Content-Length has to match the DATA
      that arrived -- not for any response in the set;
    - [resp_content_ok]: whether DATA may carry content at all -- not for
      1xx, 204, 304 or a response to HEAD.  A 2xx to CONNECT is the
      exception within the set: its DATA frames are the tunnel, not
      content, so they are not constrained here ([H2Connect]). *)
Definition head_method : bytes := [x48; x45; x41; x44].        (** HEAD *)
Definition connect_m : bytes := [x43; x4f; x4e; x4e; x45; x43; x54].  (** CONNECT *)

Definition successful (c : nat) : bool := Nat.leb 200 c && Nat.leb c 299.

Definition is_head (m : bytes) : bool := bytes_eqb m head_method.
Definition connect_tunnel (m : bytes) (c : nat) : bool :=
  bytes_eqb m connect_m && successful c.

(** No content by status alone. *)
Definition no_content_status (c : nat) : bool :=
  informational c || Nat.eqb c 204 || Nat.eqb c 304.

(** The whole §6.4.1 set. *)
Definition no_content (m : bytes) (c : nat) : bool :=
  no_content_status c || is_head m || connect_tunnel m c.

Definition cl_consistent_resp (m : bytes) (c : nat) (fs : list field)
  (data : list bytes) : bool :=
  if no_content m c then true else cl_consistent fs data.

(** A response that "does not include content" with non-empty DATA is
    not a response of that kind; the client does not accept it.  (An
    empty DATA frame, e.g. one that only carries END_STREAM, is fine.) *)
Definition resp_content_ok (m : bytes) (c : nat) (data : list bytes) : bool :=
  if no_content_status c || is_head m then Nat.eqb (length (concat data)) 0
  else true.

Definition project_resp (fs : list field) (data : list bytes)
  (tr : list field) : option (nat * h2resp) :=
  if existsb (fun f => is_pseudo (fst f)) tr then None   (** §8.3 *)
  else
    match split_status false None fs with
    | Some (Some s, regular) =>
        match status_code s with
        | None => None
        | Some c => Some (c, mkH2Resp s regular (concat data) tr)
        end
    | _ => None                 (** §8.3.2: :status is mandatory *)
    end.

(** §8.1.1: "Clients MUST NOT accept a malformed response."  The guard
    is the same one the request direction uses, with §8.1.1's
    content-length exemption in place of the plain check.  [m] is the
    method of the request this response answers. *)
Definition accept_resp (p : mprofile) (m : bytes) (fs : list field)
  (data : list bytes) (tr : list field) : option h2resp :=
  match project_resp fs data tr with
  | None => None
  | Some (c, r) =>
      if field_checks p (p_fields r)
         && field_checks p (p_trailers r)
         && cl_consistent_resp m c (p_fields r) data
         && resp_content_ok m c data
      then Some r else None
  end.

Theorem malformed_response_rejected p m fs data tr :
  project_resp fs data tr = None -> accept_resp p m fs data tr = None.
Proof. unfold accept_resp. intros H. rewrite H. reflexivity. Qed.

(** A request pseudo-header in a response is malformed whatever the
    profile says -- it is rejected by the projection, which no profile
    reaches. *)
Theorem request_pseudo_in_response_rejected p m v fs data tr :
  accept_resp p m ((pname PkMethod, v) :: fs) data tr = None.
Proof.
  unfold accept_resp, project_resp.
  destruct (existsb (fun f => is_pseudo (fst f)) tr); [reflexivity|].
  cbn. reflexivity.
Qed.

(** A response to HEAD may carry any Content-Length and no content: the
    content-length check is off, and DATA has to be empty. *)
Theorem head_response_cl_exempt c fs data :
  cl_consistent_resp head_method c fs data = true.
Proof.
  unfold cl_consistent_resp, no_content, is_head.
  assert (bytes_eqb head_method head_method = true) as -> by reflexivity.
  rewrite orb_true_r. reflexivity.
Qed.

Theorem head_response_no_content p fs data tr :
  length (concat data) <> 0 -> accept_resp p head_method fs data tr = None.
Proof.
  intros N. unfold accept_resp.
  destruct (project_resp fs data tr) as [[c r]|]; [|reflexivity].
  unfold resp_content_ok, is_head.
  assert (bytes_eqb head_method head_method = true) as -> by reflexivity.
  rewrite orb_true_r.
  apply Nat.eqb_neq in N. rewrite N, !andb_false_r. reflexivity.
Qed.

(** The same status and fields read as an answer to GET are held to the
    Content-Length: the method changes the verdict, which is why the
    reading needs it. *)
Theorem method_matters_for_content_length :
  exists c fs data,
    cl_consistent_resp head_method c fs data = true
    /\ cl_consistent_resp [x47; x45; x54] c fs data = false.
Proof.
  exists 200, [(cl_name, [x33])], [].
  split; vm_compute; reflexivity.
Qed.

(** ** Interim responses and the HEADERS sequence (§8.1)

    "For a response only, a server MAY send any number of interim
    responses before the HEADERS frame containing a final response", and
    "an endpoint that receives a HEADERS frame without the END_STREAM
    flag set after receiving the HEADERS frame that opens a request or
    after receiving a final (non-informational) response MUST treat the
    corresponding request or response as malformed".  Two more
    sentences constrain the interim responses themselves:

    - §8.1: "A HEADERS frame with the END_STREAM flag set that carries
      an informational status code is malformed" -- an interim response
      cannot end the stream, so zero or more interim responses are
      always followed by a final one;
    - §8.6: "HTTP/2 removes support for the 101 (Switching Protocols)
      informational status code".  RFC 9113 does not name the error, so
      the model reads a 101 as a response the client cannot process and
      does not accept it (the same reading [DowngradeAgree.up_translate]
      takes on the sending side, and RFC 9114 §4.5 for HTTP/3).

    The stages separate "final response headers received" ([RFinal])
    from "complete response received" ([RDone]): only END_STREAM, on
    the final HEADERS, on DATA or on the trailers, completes it. *)

Inductive rstage := RStart | RInterim | RFinal | RDone.

Definition resp_headers (st : rstage) (es : bool) (c : nat) : option rstage :=
  match st with
  | RStart | RInterim =>
      if Nat.eqb c 101 then None                   (** §8.6 *)
      else if informational c
      then (if es then None else Some RInterim)    (** §8.1: malformed *)
      else (if es then Some RDone else Some RFinal)
  | RFinal => if es then Some RDone else None   (** §8.1: malformed *)
  | RDone => None
  end.

(** The request direction of the same sentence: after the HEADERS that
    opens a request, a further HEADERS is the trailer section, so it
    must carry END_STREAM. *)
Definition req_headers (opened : bool) (es : bool) : option bool :=
  if opened then (if es then Some true else None) else Some true.

(** Any number of interim responses may precede the final one: the
    stage does not count them, so there is no bound to reach. *)
Fixpoint interim_chain (n : nat) (st : rstage) : option rstage :=
  match n with
  | 0 => Some st
  | S n' =>
      match resp_headers st false 100 with
      | None => None
      | Some s => interim_chain n' s
      end
  end.

Lemma interim_chain_fix n : interim_chain n RInterim = Some RInterim.
Proof. induction n as [|n IH]; [reflexivity|cbn; exact IH]. Qed.

Theorem interim_responses_unbounded n :
  interim_chain (S n) RStart = Some RInterim.
Proof. cbn. apply interim_chain_fix. Qed.

Theorem headers_after_final_is_malformed c :
  resp_headers RFinal false c = None.
Proof. reflexivity. Qed.

Theorem headers_after_request_is_malformed :
  req_headers true false = None.
Proof. reflexivity. Qed.

(** Trailers are the exception in both directions. *)
Theorem trailers_allowed c :
  resp_headers RFinal true c = Some RDone /\ req_headers true true = Some true.
Proof. split; reflexivity. Qed.

(** §8.1: an interim response that ends the stream is malformed, so a
    stream never completes without a final response. *)
Theorem interim_end_stream_is_malformed st c :
  (st = RStart \/ st = RInterim) -> informational c = true ->
  resp_headers st true c = None.
Proof.
  intros Hst Hi. unfold resp_headers.
  destruct Hst as [-> | ->]; rewrite Hi; destruct (Nat.eqb c 101); reflexivity.
Qed.

(** §8.6: 101 is never accepted, interim or not. *)
Theorem switching_protocols_rejected st es :
  (st = RStart \/ st = RInterim) -> resp_headers st es 101 = None.
Proof. intros [-> | ->]; destruct es; reflexivity. Qed.

(** The only way to [RDone] from before the final response is a final
    status. *)
Theorem done_needs_final st c st' :
  (st = RStart \/ st = RInterim) -> resp_headers st true c = Some st' ->
  informational c = false /\ st' = RDone.
Proof.
  intros Hst. unfold resp_headers.
  destruct Hst as [-> | ->]; destruct (Nat.eqb c 101); try discriminate;
    destruct (informational c); try discriminate; intros E; injection E as <-; split; reflexivity.
Qed.

(** ** A response already delivered stays delivered (§8.1)

    "A server can send a complete response prior to the client sending
    an entire request ... Clients MUST NOT discard responses as a result
    of receiving such a RST_STREAM" -- the RST_STREAM(NO_ERROR) a server
    may send after a *complete* response, i.e. after END_STREAM.  A reset
    that arrives once the final response's header section is in but
    before END_STREAM truncates the content, so that response is not
    complete and the clause does not protect it; a reset before the final
    response leaves nothing to keep.  The model therefore carries what
    has been delivered and whether it was completed.

    DATA carries its END_STREAM flag.  DATA before the final response's
    header section is malformed (§8.1: a response is the HEADERS of the
    final response, then DATA); DATA after END_STREAM arrives on a
    closed stream, a stream error (§5.1) that does not touch the
    response already completed, so it is not added to it. *)

Inductive revent :=
| EvHeaders (es : bool) (c : nat)
| EvData (es : bool) (b : bytes)
| EvRst (e : errcode).

Record rrun := mkRRun {
  rr_stage : rstage;
  rr_data : list bytes;
  rr_lost : bool
}.

Definition rr0 := mkRRun RStart [] false.

Definition rstep (s : rrun) (ev : revent) : rrun :=
  match ev with
  | EvHeaders es c =>
      match resp_headers (rr_stage s) es c with
      | None => mkRRun (rr_stage s) (rr_data s) true   (** malformed *)
      | Some st' => mkRRun st' (rr_data s) (rr_lost s)
      end
  | EvData es b =>
      match rr_stage s with
      | RFinal => mkRRun (if es then RDone else RFinal) (rr_data s ++ [b]) (rr_lost s)
      | RDone => s                                     (** §5.1: closed stream *)
      | _ => mkRRun (rr_stage s) (rr_data s) true      (** §8.1: malformed *)
      end
  | EvRst _ =>
      (** §8.1: a reset after the complete response does not discard
          it; before END_STREAM, the response is incomplete. *)
      match rr_stage s with
      | RDone => s
      | _ => mkRRun (rr_stage s) (rr_data s) true
      end
  end.

Definition rrun_of (l : list revent) : rrun := fold_left rstep l rr0.

(** A complete response: END_STREAM seen, nothing malformed or reset
    on the way. *)
Definition rr_complete (s : rrun) : bool :=
  match rr_stage s with RDone => negb (rr_lost s) | _ => false end.

Theorem rst_no_error_keeps_response l :
  rr_stage (rrun_of l) = RDone ->
  rrun_of (l ++ [EvRst NO_ERROR]) = rrun_of l.
Proof.
  unfold rrun_of. rewrite fold_left_app. intros H. cbn.
  destruct (fold_left rstep l rr0) as [st d lost] eqn:E.
  cbn in H. subst st. reflexivity.
Qed.

(** Any reset, whatever its code, leaves a complete response complete. *)
Theorem rst_keeps_complete l e :
  rr_complete (rrun_of l) = true -> rr_complete (rrun_of (l ++ [EvRst e])) = true.
Proof.
  unfold rrun_of, rr_complete. rewrite fold_left_app. cbn.
  destruct (fold_left rstep l rr0) as [[] d lost]; cbn; congruence.
Qed.

(** Final headers in but the stream not ended: a reset loses the
    response.  "Final response headers received" is not "complete
    response received". *)
Theorem rst_before_end_stream_loses_it l e :
  rr_stage (rrun_of l) = RFinal ->
  rr_lost (rrun_of (l ++ [EvRst e])) = true
  /\ rr_complete (rrun_of (l ++ [EvRst e])) = false.
Proof.
  unfold rrun_of, rr_complete. rewrite fold_left_app. intros H. cbn.
  destruct (fold_left rstep l rr0) as [st d lost] eqn:E.
  cbn in H. subst st. split; reflexivity.
Qed.

Lemma interim_fold n :
  fold_left rstep (repeat (EvHeaders false 100) n) (mkRRun RInterim [] false)
  = mkRRun RInterim [] false.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [repeat fold_left]. exact IH. Qed.

(** No run of interim responses completes a response by itself, whatever
    the last one says about END_STREAM. *)
Theorem interim_only_never_complete n es :
  rr_complete (rrun_of (repeat (EvHeaders false 100) n ++ [EvHeaders es 100])) = false.
Proof.
  unfold rrun_of. rewrite fold_left_app.
  destruct n as [|n]; [destruct es; reflexivity|].
  cbn [repeat fold_left].
  change (rstep rr0 (EvHeaders false 100)) with (mkRRun RInterim [] false).
  rewrite interim_fold. destruct es; reflexivity.
Qed.

(** A reset before the response is a different matter, and the model
    says so rather than quietly keeping half a message. *)
Theorem rst_before_response_loses_it e :
  rr_lost (rrun_of [EvRst e]) = true.
Proof. reflexivity. Qed.

(** ** CONNECT (§8.5)

    "The ':scheme' and ':path' pseudo-header fields MUST be omitted",
    and §8.3.1's "All HTTP/2 requests MUST include exactly one valid
    value for the ':method', ':scheme', and ':path' pseudo-header
    fields" carries the exception "unless they are CONNECT requests".
    [H2Msg.project] implements the general rule; this is the other
    branch, so the two together are §8.3.1 as written. *)

Definition connect_method : bytes :=
  [x43; x4f; x4e; x4e; x45; x43; x54].     (** CONNECT *)

Definition options_method : bytes :=
  [x4f; x50; x54; x49; x4f; x4e; x53].     (** OPTIONS *)

Definition asterisk : bytes := [x2a].

Definition is_connect (fs : list field) : bool :=
  existsb (fun f => bytes_eqb (fst f) (pname PkMethod)
                    && bytes_eqb (snd f) connect_method) fs.

Record h2connect := mkH2Connect {
  k_authority : bytes;
  k_fields : list field
}.

(** The CONNECT shape: a :method of CONNECT, an :authority, and neither
    :scheme nor :path. *)
Fixpoint connect_pseudo (m a : option bytes) (fs : list field)
  : option (bytes * list field) :=
  match fs with
  | [] => match m, a with
          | Some _, Some av => Some (av, [])
          | _, _ => None
          end
  | (n, v) :: fs' =>
      if is_pseudo n then
        if bytes_eqb n (pname PkMethod) then
          match m with None => connect_pseudo (Some v) a fs' | _ => None end
        else if bytes_eqb n (pname PkAuthority) then
          match a with None => connect_pseudo m (Some v) fs' | _ => None end
        else None            (** §8.5: :scheme and :path MUST be omitted *)
      else
        match connect_pseudo m a fs' with
        | None => None
        | Some (av, rest) => Some (av, (n, v) :: rest)
        end
  end.

Definition project_connect (fs : list field) : option h2connect :=
  match connect_pseudo None None fs with
  | None => None
  | Some (a, regular) => Some (mkH2Connect a regular)
  end.

Theorem connect_rejects_scheme v fs :
  project_connect ((pname PkMethod, connect_method)
                     :: (pname PkScheme, v) :: fs) = None.
Proof. reflexivity. Qed.

Theorem connect_rejects_path v fs :
  project_connect ((pname PkMethod, connect_method)
                     :: (pname PkPath, v) :: fs) = None.
Proof. reflexivity. Qed.

Theorem connect_needs_authority :
  project_connect [(pname PkMethod, connect_method)] = None.
Proof. reflexivity. Qed.

(** §8.5: "Frame types other than DATA or stream management frames
    (RST_STREAM, WINDOW_UPDATE, and PRIORITY) MUST NOT be sent on a
    connected stream and MUST be treated as a stream error of type
    PROTOCOL_ERROR if received." *)
Definition connect_frame_verdict (sid t : nat) : verdict :=
  if Nat.eqb t FT_DATA || Nat.eqb t FT_RST_STREAM
     || Nat.eqb t FT_WINDOW_UPDATE || Nat.eqb t FT_PRIORITY
  then VAccept
  else VStreamErr sid PROTOCOL_ERROR.

Theorem connect_refuses_headers sid :
  connect_frame_verdict sid FT_HEADERS = VStreamErr sid PROTOCOL_ERROR.
Proof. reflexivity. Qed.

Theorem connect_allows_data sid :
  connect_frame_verdict sid FT_DATA = VAccept.
Proof. reflexivity. Qed.

(** §8.3.1's other exception: "an OPTIONS request for an 'http' or
    'https' URI that does not include a path component ... MUST include
    a ':path' pseudo-header field with a value of '*'".  On the
    receiving side that means "*" is a valid path exactly for OPTIONS. *)
Definition path_ok_for (method path : bytes) : bool :=
  if bytes_eqb path asterisk then bytes_eqb method options_method
  else negb (bytes_eqb path []).

Theorem asterisk_only_for_options m :
  bytes_eqb m options_method = false ->
  path_ok_for m asterisk = false.
Proof. unfold path_ok_for. cbn. intros H. rewrite H. reflexivity. Qed.

Theorem asterisk_ok_for_options : path_ok_for options_method asterisk = true.
Proof. reflexivity. Qed.

(** ** Cookie (§8.2.3)

    "If there are multiple Cookie header fields after decompression,
    these MUST be concatenated into a single octet string using the
    two-octet delimiter of 0x3b, 0x20 (the ASCII string '; ')." *)

Definition cookie_name : bytes := [x63; x6f; x6f; x6b; x69; x65].
Definition cookie_delim : bytes := [x3b; x20].

Fixpoint join_delim (l : list bytes) : bytes :=
  match l with
  | [] => []
  | [v] => v
  | v :: l' => v ++ cookie_delim ++ join_delim l'
  end.

Definition cookie_values (fs : list field) : list bytes :=
  map snd (filter (fun f => bytes_eqb (fst f) cookie_name) fs).

Definition cookie_join (fs : list field) : bytes :=
  join_delim (cookie_values fs).

(** One field is carried through unchanged: the delimiter appears only
    between fields, never around them. *)
Theorem cookie_single v : join_delim [v] = v.
Proof. reflexivity. Qed.

(** The order is the field order, and splitting the field list splits
    the result at a delimiter -- which is what makes the concatenation
    a function of the ordered values alone, so two receivers that read
    the same fields build the same cookie. *)
Theorem join_delim_cons v l :
  l <> [] -> join_delim (v :: l) = v ++ cookie_delim ++ join_delim l.
Proof. destruct l; [contradiction|reflexivity]. Qed.

Theorem join_delim_app l1 l2 :
  l1 <> [] -> l2 <> [] ->
  join_delim (l1 ++ l2) = join_delim l1 ++ cookie_delim ++ join_delim l2.
Proof.
  revert l2. induction l1 as [|v l1' IH]; intros l2 H1 H2; [contradiction|].
  destruct l1' as [|v' l1''].
  - cbn [app]. rewrite (join_delim_cons v l2 H2). reflexivity.
  - assert (Hne : v' :: l1'' <> []) by discriminate.
    assert (Hne2 : v' :: (l1'' ++ l2) <> []) by discriminate.
    pose proof (IH l2 Hne H2) as HI. cbn [app] in HI |- *.
    rewrite (join_delim_cons v (v' :: (l1'' ++ l2)) Hne2).
    rewrite HI.
    rewrite (join_delim_cons v (v' :: l1'') Hne).
    rewrite !app_assoc. reflexivity.
Qed.

Theorem cookie_join_length_two u v :
  length (join_delim [u; v]) = length u + 2 + length v.
Proof.
  cbn [join_delim]. rewrite length_app. cbn. lia.
Qed.

(** ** Examples *)

Definition f_ (n v : bytes) : field := (n, v).
Definition st_ (v : bytes) : field := (status_name, v).
Definition n200 : bytes := [x32; x30; x30].
Definition n204 : bytes := [x32; x30; x34].
Definition n100 : bytes := [x31; x30; x30].
Definition cl3 : bytes := [x33].

Example ex_status_required :
  project_resp [f_ cookie_name cl3] [] [] = None.
Proof. vm_compute. reflexivity. Qed.

Example ex_status_three_digits :
  project_resp [st_ [x32; x30]] [] [] = None.
Proof. vm_compute. reflexivity. Qed.

Example ex_response_ok :
  match project_resp [st_ n200] [[x61; x62; x63]] [] with
  | Some (c, r) => (c, p_body r)
  | None => (0, [])
  end = (200, [x61; x62; x63]).
Proof. vm_compute. reflexivity. Qed.

(** §8.3: a request pseudo-header in a response is malformed. *)
Example ex_method_in_response :
  project_resp [st_ n200; f_ (pname PkMethod) [x47; x45; x54]] [] [] = None.
Proof. vm_compute. reflexivity. Qed.

(** §8.1.1: a 204 may carry a content-length that no DATA frame
    matches; a 200 may not. *)
Example ex_204_content_length :
  cl_consistent_resp [x47; x45; x54] 204 [f_ cl_name cl3] [] = true.
Proof. vm_compute. reflexivity. Qed.

Example ex_200_content_length :
  cl_consistent_resp [x47; x45; x54] 200 [f_ cl_name cl3] [] = false.
Proof. vm_compute. reflexivity. Qed.

(** RFC 9110 §6.4.1 through §8.1.1: a 200 to HEAD may announce three
    octets and send none; the same 200 with content is not accepted. *)
Example ex_head_200 :
  accept_resp p_strict head_method [st_ n200; f_ cl_name cl3] [] []
  = Some (mkH2Resp n200 [f_ cl_name cl3] [] [])
  /\ accept_resp p_strict head_method [st_ n200; f_ cl_name cl3] [[x61; x62; x63]] [] = None
  /\ accept_resp p_strict [x47; x45; x54] [st_ n200; f_ cl_name cl3] [] [] = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** A 2xx to CONNECT: the Content-Length is not checked and DATA is the
    tunnel, so it is not constrained either. *)
Example ex_connect_200 :
  accept_resp p_strict connect_m [st_ n200] [[x61]] [] = Some (mkH2Resp n200 [] [x61] []).
Proof. vm_compute. reflexivity. Qed.

(** §8.1: two interim responses, then the final one, then trailers. *)
Example ex_interim_then_final :
  match resp_headers RStart false 100 with
  | Some s1 =>
      match resp_headers s1 false 100 with
      | Some s2 =>
          match resp_headers s2 false 200 with
          | Some s3 => resp_headers s3 true 200
          | None => None
          end
      | None => None
      end
  | None => None
  end = Some RDone.
Proof. vm_compute. reflexivity. Qed.

(** A non-final HEADERS after the final response is malformed. *)
Example ex_headers_after_final :
  match resp_headers RStart false 200 with
  | Some s => resp_headers s false 200
  | None => None
  end = None.
Proof. vm_compute. reflexivity. Qed.

(** §8.1: the server resets with NO_ERROR after a complete response
    (END_STREAM on the DATA frame); the client keeps the response.  The
    same reset one frame earlier, before END_STREAM, truncates it. *)
Example ex_rst_after_response :
  rrun_of [EvHeaders false 200; EvData true [x61]; EvRst NO_ERROR]
  = mkRRun RDone [[x61]] false
  /\ rr_lost (rrun_of [EvHeaders false 200; EvData false [x61]; EvRst NO_ERROR]) = true.
Proof. split; vm_compute; reflexivity. Qed.

(** §8.1 and §8.6: a 100 with END_STREAM, and a 101, are not accepted. *)
Example ex_interim_rules :
  rr_lost (rrun_of [EvHeaders true 100]) = true
  /\ rr_lost (rrun_of [EvHeaders false 101; EvHeaders true 200]) = true
  /\ rr_complete (rrun_of [EvHeaders false 103; EvHeaders true 204]) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** §8.5: a CONNECT request, and the same request with a :path. *)
Example ex_connect :
  project_connect [f_ (pname PkMethod) connect_method;
                   f_ (pname PkAuthority) [x61; x3a; x31]]
  = Some (mkH2Connect [x61; x3a; x31] []).
Proof. vm_compute. reflexivity. Qed.

Example ex_connect_with_path :
  project_connect [f_ (pname PkMethod) connect_method;
                   f_ (pname PkAuthority) [x61];
                   f_ (pname PkPath) [x2f]] = None.
Proof. vm_compute. reflexivity. Qed.

Example ex_is_connect :
  is_connect [f_ (pname PkMethod) connect_method] = true.
Proof. vm_compute. reflexivity. Qed.

(** §8.2.3: three Cookie fields become one octet string. *)
Example ex_cookie_join :
  cookie_join [f_ cookie_name [x61]; f_ cl_name cl3;
               f_ cookie_name [x62]; f_ cookie_name [x63]]
  = [x61; x3b; x20; x62; x3b; x20; x63].
Proof. vm_compute. reflexivity. Qed.

Example ex_cookie_one :
  cookie_join [f_ cookie_name [x61; x3d; x62]] = [x61; x3d; x62].
Proof. vm_compute. reflexivity. Qed.

(** §8.5: what may arrive on a connected stream. *)
Example ex_connect_frames :
  (connect_frame_verdict 1 FT_DATA, connect_frame_verdict 1 FT_SETTINGS)
  = (VAccept, VStreamErr 1 PROTOCOL_ERROR).
Proof. vm_compute. reflexivity. Qed.
