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

(** §8.1.1: "A response that is defined to have no content ... MAY have
    a non-zero content-length header field, even though no content is
    included in DATA frames."  The statuses so defined are 1xx, 204 and
    304 (RFC 9110 §6.4.1). *)
Definition no_content (c : nat) : bool :=
  informational c || Nat.eqb c 204 || Nat.eqb c 304.

Definition cl_consistent_resp (c : nat) (fs : list field) (data : list bytes)
  : bool :=
  if no_content c then true else cl_consistent fs data.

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
    content-length exemption in place of the plain check. *)
Definition accept_resp (p : mprofile) (fs : list field) (data : list bytes)
  (tr : list field) : option h2resp :=
  match project_resp fs data tr with
  | None => None
  | Some (c, r) =>
      if field_checks p (p_fields r)
         && field_checks p (p_trailers r)
         && cl_consistent_resp c (p_fields r) data
      then Some r else None
  end.

Theorem malformed_response_rejected p fs data tr :
  project_resp fs data tr = None -> accept_resp p fs data tr = None.
Proof. unfold accept_resp. intros H. rewrite H. reflexivity. Qed.

(** A request pseudo-header in a response is malformed whatever the
    profile says -- it is rejected by the projection, which no profile
    reaches. *)
Theorem request_pseudo_in_response_rejected p v fs data tr :
  accept_resp p ((pname PkMethod, v) :: fs) data tr = None.
Proof.
  unfold accept_resp, project_resp.
  destruct (existsb (fun f => is_pseudo (fst f)) tr); [reflexivity|].
  cbn. reflexivity.
Qed.

(** ** Interim responses and the HEADERS sequence (§8.1)

    "For a response only, a server MAY send any number of interim
    responses before the HEADERS frame containing a final response", and
    "an endpoint that receives a HEADERS frame without the END_STREAM
    flag set after receiving the HEADERS frame that opens a request or
    after receiving a final (non-informational) response MUST treat the
    corresponding request or response as malformed". *)

Inductive rstage := RStart | RInterim | RFinal | RDone.

Definition resp_headers (st : rstage) (es : bool) (c : nat) : option rstage :=
  match st with
  | RStart | RInterim =>
      if informational c
      then (if es then Some RDone else Some RInterim)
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

(** ** A response already delivered stays delivered (§8.1)

    "Clients MUST NOT discard responses as a result of receiving such a
    RST_STREAM" -- the RST_STREAM(NO_ERROR) a server may send after a
    complete response.  A reset before the final response does lose it;
    after it, it does not.  So the model has to carry what has been
    delivered, and the clause is that the reset does not touch it. *)

Inductive revent :=
| EvHeaders (es : bool) (c : nat)
| EvData (b : bytes)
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
  | EvData b => mkRRun (rr_stage s) (rr_data s ++ [b]) (rr_lost s)
  | EvRst _ =>
      (** §8.1: a reset after the final response does not discard it;
          before it, there is no response to keep. *)
      match rr_stage s with
      | RFinal | RDone => s
      | _ => mkRRun (rr_stage s) (rr_data s) true
      end
  end.

Definition rrun_of (l : list revent) : rrun := fold_left rstep l rr0.

Theorem rst_no_error_keeps_response l :
  rr_stage (rrun_of l) = RDone ->
  rrun_of (l ++ [EvRst NO_ERROR]) = rrun_of l.
Proof.
  unfold rrun_of. rewrite fold_left_app. intros H. cbn.
  destruct (fold_left rstep l rr0) as [st d lost] eqn:E.
  cbn in H. subst st. reflexivity.
Qed.

(** The same for a response that is final but whose trailers have not
    arrived: it is kept too, which is the case §8.1 is actually about
    (the server resets while the client is still reading). *)
Theorem rst_no_error_keeps_final l :
  rr_stage (rrun_of l) = RFinal ->
  rrun_of (l ++ [EvRst NO_ERROR]) = rrun_of l.
Proof.
  unfold rrun_of. rewrite fold_left_app. intros H. cbn.
  destruct (fold_left rstep l rr0) as [st d lost] eqn:E.
  cbn in H. subst st. reflexivity.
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
  cl_consistent_resp 204 [f_ cl_name cl3] [] = true.
Proof. vm_compute. reflexivity. Qed.

Example ex_200_content_length :
  cl_consistent_resp 200 [f_ cl_name cl3] [] = false.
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

(** §8.1: the server resets with NO_ERROR after a complete response;
    the client keeps the response. *)
Example ex_rst_after_response :
  rrun_of [EvHeaders false 200; EvData [x61]; EvRst NO_ERROR]
  = mkRRun RFinal [[x61]] false.
Proof. vm_compute. reflexivity. Qed.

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
