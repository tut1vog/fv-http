(** * nginx's HTTP/3 receiver: the request header section

    Source: nginx master, commit 8da8aff9182886683c47e312b8c90670508cf4a7,
    src/http/v3/ngx_http_v3_request.c ([ngx_http_v3_process_header],
    [ngx_http_v3_validate_header], [ngx_http_v3_process_pseudo_header],
    [ngx_http_v3_init_pseudo_headers], [ngx_http_v3_process_request_header]).

    The checks are the HTTP/2 ones of [NgxH2], byte for byte, with three
    differences:

    - the "invalid field" test comes *before* the pseudo-header branch,
      so a pseudo-header whose name has, say, an underscore is dropped
      like a regular field, where the HTTP/2 code refuses it as unknown;
    - CONNECT and TRACE are refused (405);
    - the RFC side is stricter: RFC 9114 leaves one conforming
      message-layer profile ([H3Msg.h3_mp_ok]), so nginx's choices that
      conform for HTTP/2 need not conform here.  The shared :path check
      is the example ([ngx3_path_is_not_h3_conforming]): one validator,
      [PlByteClass], conforming in [NgxH2] and not here -- the asymmetry
      A2 of [Downgrade.h3_pseudo_rfc_strictly_stronger], in a real
      implementation. *)

From Stdlib Require Import List Bool Arith.
From Stdlib Require String.
From FvHttp Require NgxReq.
From FvHttp Require Import Bytes Spec Downgrade H2Msg H3Msg NgxH2.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Fixpoint ngx3_fields (seen : bool) (ps : pseudos) (fs : list field) : option (pseudos * list field) :=
  match fs with
  | [] => Some (ps, [])
  | (n, v) :: fs' =>
      match ngx_name n with
      | None => None
      | Some inv =>
          if negb (ngx_value_ok v) then None
          else if inv then ngx3_fields seen ps fs'          (** dropped, pseudo or not *)
          else if is_pseudo n then
            if seen then None
            else match pkind_of n with
                 | None => None
                 | Some k => if ngx_pseudo_ok k v then
                               match set_ps k v ps with
                               | Some ps' => ngx3_fields false ps' fs'
                               | None => None
                               end
                             else None
                 end
          else
            match ngx3_fields true ps fs' with
            | None => None
            | Some (ps', kept) => Some (ps', (n, v) :: kept)
            end
      end
  end.

Definition s_CONNECT : bytes := s2b "CONNECT".
Definition s_TRACE : bytes := s2b "TRACE".

Definition ngx3_section (fs : list field) : option (pseudos * list field) :=
  match ngx3_fields false ps_empty fs with
  | Some (ps, kept) =>
      if ngx_section_ok ps kept
         && match ps_method ps with
            | Some m => negb (bytes_eqb m s_CONNECT || bytes_eqb m s_TRACE)
            | None => false
            end
      then Some (ps, kept) else None
  | None => None
  end.

Definition ngx3_accepts (fs : list field) : bool :=
  match ngx3_section fs with Some _ => true | None => false end.

Definition ngx3_kept (fs : list field) : option (list field) :=
  option_map snd (ngx3_section fs).

(** ** The RFC side: one conforming profile *)
Theorem h3_conforming_is_p_h3 p : h3_mp_ok p = true -> p = p_h3.
Proof. destruct p as [[] [] [] []]; cbn; first [reflexivity | discriminate]. Qed.

Definition h3_rejects (fs : list field) : bool :=
  match h3_accept p_h3 fs [] [] with None => true | Some _ => false end.

Theorem h3_rejects_all fs :
  h3_rejects fs = true -> forall p, h3_mp_ok p = true -> h3_accept p fs [] [] = None.
Proof.
  unfold h3_rejects. intros H p C. rewrite (h3_conforming_is_p_h3 p C).
  destruct (h3_accept p_h3 fs [] []); [discriminate|reflexivity].
Qed.

Definition h3_accepts (fs : list field) : bool := negb (h3_rejects fs).

(** ** Deviations *)

(** [DropInvalidPseudo]: ":x_y" is not a defined pseudo-header, which
    RFC 9114 §4.3 makes malformed; nginx drops it before it looks at the
    colon.  The HTTP/2 code refuses the same field. *)
Definition w_bad_pseudo_first : list field := (s2b ":x_y", s2b "1") :: req_fields [].

Theorem ngx3_dev_drop_pseudo :
  ngx3_kept w_bad_pseudo_first = Some []
  /\ h3_rejects w_bad_pseudo_first = true
  /\ ngx_accepts w_bad_pseudo_first = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** [DropInvalid] and [AcceptEdgeWs], as in HTTP/2. *)
Theorem ngx3_dev_drop_name :
  ngx3_kept w_name_at = Some [] /\ h3_rejects w_name_at = true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem ngx3_dev_edge_ws :
  ngx3_kept w_edge_ws = Some [(s2b "a", s2b " b")] /\ h3_rejects w_edge_ws = true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem ngx3_dev_proxy_connection :
  ngx3_accepts w_proxy_conn = true /\ h3_rejects w_proxy_conn = true.
Proof. split; vm_compute; reflexivity. Qed.

(** The shared :path validator: [PlByteClass], conforming for HTTP/2
    ([NgxH2.ngx_path_is_byte_class]) and not for HTTP/3. *)
Theorem ngx3_path_is_not_h3_conforming :
  ngx3_accepts w_path_high = true /\ h3_rejects w_path_high = true
  /\ conformsH2 H2PseudoValueValidation PlByteClass = true
  /\ conformsH3 H3PseudoValueValidation PlByteClass = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** The Host rule: nginx meets RFC 9114 §4.3.1 here *)
Theorem ngx3_host_same_value :
  ngx3_accepts w_host_differs = false /\ ngx3_accepts w_host_spelling = false
  /\ h3_rejects w_host_spelling = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** Limits *)
Definition w_trace : list field :=
  [(pname PkMethod, s2b "TRACE"); (pname PkScheme, s2b "https");
   (pname PkAuthority, s2b "a"); (pname PkPath, s2b "/")].

Theorem ngx3_lim_trace :
  ngx3_accepts w_trace = false /\ h3_accepts w_trace = true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem ngx3_lim_method :
  ngx3_accepts w_method_lower = false /\ h3_accepts w_method_lower = true.
Proof. split; vm_compute; reflexivity. Qed.

(** ** nginx's HTTP/3 profile at the message layer *)
Definition ngx_h3_at (k : PointH3) : option (XChoice (XH3 k)) :=
  match k return option (XChoice (XH3 k)) with
  | H3FieldValidation => Some (@Dev (XH3 H3FieldValidation) DropInvalid)             (** [ngx3_dev_drop_name] *)
  | H3PseudoValueValidation => Some (@Dev (XH3 H3PseudoValueValidation) DropInvalidPseudo) (** [ngx3_dev_drop_pseudo]; the level is [PlByteClass] *)
  | H3AuthorityHostAgree => Some (@Rfc (XH3 H3AuthorityHostAgree) true)              (** [ngx3_host_same_value] *)
  | _ => None
  end.
