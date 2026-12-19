(** * ngx_http_process_connection: the connection type as a function of the value bytes

    Independent of C, CompCert and VST.  Bytes are their unsigned values
    (a [Z] in [0,255]).  [ConnTypePure.conn_type_pure] proves that
    [HdrModel.conn_type], the function the VST proof
    [Verif_conn.body_ngx_http_process_connection] shows the C code
    computes, is [conn_type] here on [map ub vb].

    [conn_type v]: [Some 1] (NGX_HTTP_CONNECTION_CLOSE) when "close"
    occurs in the C string of the value array [v] (its bytes before the
    first NUL) ignoring the case of A-Z; else [Some 2]
    (NGX_HTTP_CONNECTION_KEEP_ALIVE) when "keep-alive" occurs; else [None]
    ([r->headers_in.connection_type] unchanged). *)

From Stdlib Require Import ZArith List Bool.
Import ListNotations.
Open Scope Z_scope.

Definition lc (z : Z) : Z := if andb (65 <=? z) (z <=? 90) then z + 32 else z.

(** [t] is a prefix of [s], up to the case of A-Z. *)
Fixpoint pre_ci (t s : list Z) : bool :=
  match t, s with
  | [], _ => true
  | a :: t', b :: s' => (lc a =? lc b) && pre_ci t' s'
  | _ :: _, [] => false
  end.

(** [t] occurs in [s] at some offset, up to the case of A-Z. *)
Fixpoint has_ci (t s : list Z) : bool :=
  match s with
  | [] => false
  | _ :: s' => pre_ci t s || has_ci t s'
  end.

Fixpoint cstr (l : list Z) : list Z :=
  match l with
  | [] => []
  | b :: l' => if b =? 0 then [] else b :: cstr l'
  end.

Definition s_close : list Z := [99; 108; 111; 115; 101].
Definition s_keep_alive : list Z := [107; 101; 101; 112; 45; 97; 108; 105; 118; 101].

Definition conn_type (v : list Z) : option Z :=
  if has_ci s_close (cstr v) then Some 1
  else if has_ci s_keep_alive (cstr v) then Some 2
  else None.
