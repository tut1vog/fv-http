(** * HTTP/2 and HTTP/3 through nginx: where it fails, and computed cases

    Companion of [NgxH2Pair]: computed witnesses with HTTP/2 (HTTP/3)
    input.  The theorems of [NgxH2Pair] are for [Pair.ngx_fwd], nginx's
    default request writer.  Two configurations take nginx out of it,
    and with them an HTTP/2 client smuggles just as an HTTP/1.1 client
    does ([NgxNgx.ngx_ngx_set_cl_smuggles],
    [NgxNgx.ngx_ngx_uri_var_smuggles]).  In HTTP/2 the client has no
    framing to play with -- the content is the DATA frames -- so it is
    the configuration alone that turns the content into a request
    upstream. *)

From Stdlib Require Import List Bool Arith.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec H1Ser FwdSer ReqFwd Pair ReqFwdDev NgxH2Pair.
From FvHttp Require H2Msg NgxH2 NgxH3 NgxNgx NgxUri DowngradeUnchecked.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Definition h2_req (m p : bytes) : list field :=
  [(H2Msg.pname H2Msg.PkMethod, m); (H2Msg.pname H2Msg.PkScheme, s2b "https");
   (H2Msg.pname H2Msg.PkAuthority, s2b "a"); (H2Msg.pname H2Msg.PkPath, p)].

Definition one_part (b : bytes) : list bytes := [b].

Definition post_p : list field := h2_req (s2b "POST") (s2b "/p").

(** [proxy_set_header Content-Length 0], upstream keep-alive: an HTTP/2
    POST whose DATA is a complete request.  nginx accepts the stream, and
    HTTP/3 reads the same header block the same way; nginx's default
    write is read as one request; the configured write ([NgxNgx.cl0_ka]:
    the same request with "Content-Length: 0") is read as two, the second
    never forwarded. *)
Definition post_w : qwrite := ngx_fwd (s2b "b") true one_part (s2b "POST") (s2b "/p") [] false NgxNgx.admin.

Theorem h2_set_cl_smuggles :
  ngx_v2_fwd NgxH2.ngx_h2_section (s2b "b") true one_part post_p false NgxNgx.admin = Some post_w /\
  NgxH3.ngx3_section post_p = NgxH2.ngx_h2_section post_p /\
  NgxNgx.rd1 (qw_bytes post_w) = [(s2b "POST", s2b "/p", NgxNgx.admin)] /\
  NgxNgx.rd1 (qw_bytes NgxNgx.cl0_ka) = [(s2b "POST", s2b "/p", []); (s2b "GET", s2b "/admin", [])].
Proof. repeat split; vm_compute; reflexivity. Qed.

(** [proxy_pass http://b$uri]: an HTTP/2 [:path] with "%0D%0A" passes
    nginx's [:path] check (no raw byte <= 0x20), [$uri] decodes it into
    CR LF on the forwarded request line ([NgxNgx.uri_write]), and the
    back end reads a second request even in the default configuration. *)
Theorem h2_uri_var_smuggles :
  option_map (fun r => H2Msg.ps_path (fst r)) (NgxH2.ngx_h2_section (h2_req (s2b "GET") NgxNgx.uri_t))
    = Some (Some NgxNgx.uri_t) /\
  NgxUri.ngx_norm NgxNgx.uri_t = NgxUri.NOk NgxNgx.uri_dec None /\
  NgxNgx.rd1 (qw_bytes NgxNgx.uri_write) = [(s2b "GET", s2b "/a", []); (s2b "GET", s2b "/admin", [])].
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The two smuggling witnesses of [DowngradeUnchecked] for a translator
    that does not check its rendering ([:method] with HTAB, CONNECT with
    [:path]) have no input through nginx: its HTTP/2 and HTTP/3 readers
    refuse both header blocks. *)
Theorem ngx_refuses_unchecked_witnesses :
  NgxH2.ngx_h2_section DowngradeUnchecked.fl_method_ws = None /\
  NgxH2.ngx_h2_section DowngradeUnchecked.fl_connect_path = None /\
  NgxH3.ngx3_section DowngradeUnchecked.fl_method_ws = None /\
  NgxH3.ngx3_section DowngradeUnchecked.fl_connect_path = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The edge-whitespace deviation ([NgxH2.ngx_dev_edge_ws]) is inside the
    theorems of [NgxH2Pair]: nginx's write for it is in [qw_ok_ws], is
    not in [ReqFwdDev]'s class, and is read as the one request. *)
Definition ews : qwrite := ngx_fwd (s2b "b") true one_part (s2b "GET") (s2b "/") [(s2b "a", s2b " b")] false [].

Theorem edge_ws_covered :
  ngx_v2_fwd NgxH2.ngx_h2_section (s2b "b") true one_part NgxH2.w_edge_ws false [] = Some ews /\
  qw_ok_ws ews /\ ~ qw_ok_dev ews /\
  NgxNgx.rd1 (qw_bytes ews) = [(s2b "GET", s2b "/", [])].
Proof.
  assert (E : ngx_v2_fwd NgxH2.ngx_h2_section (s2b "b") true one_part NgxH2.w_edge_ws false [] = Some ews)
    by (vm_compute; reflexivity).
  split; [exact E|]. split; [|split].
  - apply ngx_h2_front_ws. exists (s2b "b"), true, one_part, NgxH2.w_edge_ws, false, [].
    split; [exact E|]. split; [vm_compute; reflexivity|discriminate].
  - intros (_ & Hq & _). assert (F : qser_ok_dev (qw_m ews) (qw_t ews) (qw_fs ews) = false)
      by (vm_compute; reflexivity). congruence.
  - vm_compute. reflexivity.
Qed.
