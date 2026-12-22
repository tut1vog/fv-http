(** * IV13, IV14: the program side of the keep-alive decision

    [f_ngx_http_handler] is clightgen's translation of nginx 1.31.10's
    function (extract.sh: the function and the structs of [*r] are the
    release's own text, with the bitfields).  The relation [KaRun ge i k]
    is about its Clight executions only; it names neither
    [SpecKeepalive.handler_keepalive] nor fv-http's reader:

    - [ReqRep ge m r i]: in memory [m], [r] points to a request whose
      fields, read by the C expressions [r->method], [r->http_version],
      [r->headers_in.connection_type], [r->keepalive], hold [i], and
      [r->internal] is 0 (a client's request).  The rest is what the
      function needs to run: [*r] and [log->action] are writable, the log is
      not inside [*r], the other fields it reads are initialised;
    - [KaRun ge i k]: from such a memory, the execution that enters the
      function with [r] ([Callstate]) goes on, step by step of CompCert's
      [Clight.step2], until the first call of
      [ngx_http_core_run_phases], and at that moment the C expression
      [r->keepalive] reads [k].

    [ge] is the global environment of any program with this unit's
    composites ([Unit ge fd]) in which [ngx_http_core_run_phases] is the
    function [fd]. *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memory Globalenvs.
From compcert Require Import Ctypes Cop Clight.
From compcert Require Import Clightdefs.
From NginxFV Require Import ngx_http_handler_extract ClightDet.
From NginxFV Require SpecKeepalive.
Import ListNotations.
Local Open Scope Z_scope.

Module K := NginxFV.SpecKeepalive.

Notation treq := (Tstruct _ngx_http_request_s noattr).
Notation thin := (Tstruct _ngx_http_headers_in_t_s noattr).
Notation tconn := (Tstruct _ngx_connection_s noattr).
Notation tlog := (Tstruct _ngx_log_s noattr).

Definition cenv : composite_env := prog_comp_env prog.

(** ** C expressions over the parameter [r] *)
Definition r_ (f : ident) (ty : type) : expr := Efield (Ederef (Etempvar _r (tptr treq)) treq) f ty.
Definition r_hin (f : ident) (ty : type) : expr := Efield (r_ _headers_in thin) f ty.
Definition r_log : expr := Efield (Ederef (r_ _connection (tptr tconn)) tconn) _log (tptr tlog).

(** The expression [a], with the variable [r] bound to [rv], evaluates to
    [v] in [m]. *)
Definition reads (ge : genv) (m : mem) (rv : val) (a : expr) (v : val) : Prop :=
  eval_expr ge empty_env (PTree.set _r rv (PTree.empty val)) m a v.

Definition trun : type := Tfunction [tptr treq] tvoid cc_default.

Record Unit (ge : genv) (fd : fundef) : Prop := {
  un_cenv : genv_cenv ge = cenv;
  un_rp : exists b, Genv.find_symbol ge _ngx_http_core_run_phases = Some b /\ Genv.find_funct_ptr ge b = Some fd;
  un_ty : type_of_fundef fd = trun;
  un_ne : fd <> Internal f_ngx_http_handler }.

(** The offset of [log->action] in [ngx_log_t]. *)
Definition action_off : Z := match field_offset cenv _action (match cenv ! _ngx_log_s with Some co => co_members co | None => nil end) with
                             | Errors.OK (d, _) => d | Errors.Error _ => 0 end.

Record ReqRep (ge : genv) (m : mem) (b : block) (o : ptrofs) (i : K.ka_in) : Prop := {
  rr_method : reads ge m (Vptr b o) (r_ _method tulong) (Vlong (Int64.repr (K.ka_method i)));
  rr_method_r : 0 <= K.ka_method i <= Int64.max_unsigned;
  rr_version : reads ge m (Vptr b o) (r_ _http_version tulong) (Vlong (Int64.repr (K.ka_version i)));
  rr_version_r : 0 <= K.ka_version i <= Int64.max_unsigned;
  rr_ctype : reads ge m (Vptr b o) (r_hin _connection_type tint) (Vint (Int.repr (K.ka_ctype i)));
  rr_ctype_r : 0 <= K.ka_ctype i <= 3;
  rr_old : reads ge m (Vptr b o) (r_ _keepalive tint) (Vint (Int.repr (K.ka_old i)));
  rr_old_r : 0 <= K.ka_old i <= 1;
  rr_internal : reads ge m (Vptr b o) (r_ _internal tint) (Vint Int.zero);
  (* the other fields the function reads *)
  rr_clen : exists n, reads ge m (Vptr b o) (r_hin _content_length_n tlong) (Vlong n);
  rr_valid : exists n, reads ge m (Vptr b o) (r_ _valid_location tint) (Vint n);
  rr_gzip : exists n, reads ge m (Vptr b o) (r_ _gzip_tested tint) (Vint n);
  (* [*r] can be written, and lies in the address space *)
  rr_perm : Mem.range_perm m b (Ptrofs.unsigned o) (Ptrofs.unsigned o + sizeof cenv treq) Cur Writable;
  rr_align : (8 | Ptrofs.unsigned o);
  rr_fit : Ptrofs.unsigned o + sizeof cenv treq <= Ptrofs.max_unsigned;
  (* the log, in another block *)
  rr_log : exists bl ol, reads ge m (Vptr b o) r_log (Vptr bl ol) /\ bl <> b /\
             Ptrofs.unsigned (Ptrofs.add ol (Ptrofs.repr action_off)) + 8 <= Ptrofs.modulus /\
             Mem.valid_access m Mptr bl (Ptrofs.unsigned (Ptrofs.add ol (Ptrofs.repr action_off))) Writable }.

Definition KaRun (ge : genv) (i : K.ka_in) (k : Z) : Prop :=
  exists fd b o K0 m args K1 m1,
    Unit ge fd /\ ReqRep ge m b o i /\
    first_call ge fd (Callstate (Internal f_ngx_http_handler) [Vptr b o] K0 m) (Callstate fd args K1 m1) /\
    args = [Vptr b o] /\
    exists n, reads ge m1 (Vptr b o) (r_ _keepalive tint) (Vint n) /\ k = Int.unsigned n.
