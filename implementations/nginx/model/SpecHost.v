(** * ngx_http_validate_host: a model of the C code

    Independent of C, CompCert and VST.  Bytes are their unsigned values
    (a [Z] in [0,255]).

    C contract (nginx-1.30.6, src/http/ngx_http_request.c):
      ngx_int_t ngx_http_validate_host(ngx_str_t *host, in_port_t *portp,
                                       ngx_pool_t *pool, ngx_uint_t alloc);
    Validates the Host header / request-line host / SNI name in [*host].
    Returns NGX_DECLINED (-5) if it is malformed.  Otherwise strips the port
    and one trailing dot, lowercases (copying into the pool if [alloc] or an
    upper-case letter was seen; NGX_ERROR (-1) if that allocation fails),
    stores the port in [*portp] (if non-NULL) and returns NGX_OK (0).

    [host_model] mirrors the C state machine one byte at a time.
    [Verif_host.v] proves the C code computes exactly this;
    [HostProps.v] proves what the accepted output looks like. *)

From Stdlib Require Import ZArith List Bool.
Import ListNotations.
Open Scope Z_scope.

Definition NGX_OK : Z := 0.
Definition NGX_ERR : Z := -1.
Definition NGX_DECLINED : Z := -5.

Inductive hst := HStart | HName | HLit | HEnd | HPort.

(** The C enum values of [state]. *)
Definition hst_code (q : hst) : Z :=
  match q with HStart => 0 | HName => 1 | HLit => 2 | HEnd => 3 | HPort => 4 end.

(** The C locals [state], [dot_pos], [host_len], [port], and whether an
    upper-case letter was seen (the C sets [alloc = 1]). *)
Record acc := Acc { st : hst; dot : Z; hl : Z; port : Z; up : bool }.

Definition set_st q a    := Acc q (dot a) (hl a) (port a) (up a).
Definition set_dot d a   := Acc (st a) d (hl a) (port a) (up a).
Definition set_hl q h a  := Acc q (dot a) h (port a) (up a).
Definition set_port v a  := Acc (st a) (dot a) (hl a) v (up a).
Definition set_up a      := Acc (st a) (dot a) (hl a) (port a) true.

Definition is_upper c := (65 <=? c) && (c <=? 90).    (* 'A'..'Z' *)
Definition is_lower c := (97 <=? c) && (c <=? 122).   (* 'a'..'z' *)
Definition is_digit c := (48 <=? c) && (c <=? 57).    (* '0'..'9' *)

(** - _ ~ ! $ & ' ( ) * + , ; =   (accepted in both name and IP literal) *)
Definition punct : list Z := [45;95;126;33;36;38;39;40;41;42;43;44;59;61].
Definition is_punct c := existsb (Z.eqb c) punct.

(** [case '.']: two adjacent dots are rejected. [i - 1] is computed in
    [size_t]; the precondition [|s| < SIZE_MAX] makes [Z] arithmetic exact. *)
Definition dot_step (i : Z) (a : acc) : option acc :=
  if dot a =? i - 1 then None else Some (set_dot i a).

(** [case sw_host:] *)
Definition name_step (i c : Z) (a : acc) : option acc :=
  if is_upper c then Some (set_up a)
  else if is_lower c || is_digit c then Some a
  else if c =? 58 then Some (set_hl HPort i a)                 (* ':' *)
  else if c =? 46 then dot_step i a                            (* '.' *)
  else if is_punct c || (c =? 37) then Some a                  (* '%' *)
  else None.

(** [case sw_host_ip_literal:] *)
Definition lit_step (i c : Z) (a : acc) : option acc :=
  if is_upper c then Some (set_up a)
  else if is_lower c || is_digit c || (c =? 58) then Some a    (* ':' *)
  else if c =? 93 then Some (set_hl HEnd (i + 1) a)            (* ']' *)
  else if c =? 46 then dot_step i a
  else if is_punct c then Some a
  else None.

(** One iteration of the [for] loop, on byte [c] at index [i]. *)
Definition step (i c : Z) (a : acc) : option acc :=
  match st a with
  | HStart => if c =? 91 then Some (set_st HLit a)             (* '[' *)
              else name_step i c (set_st HName a)              (* fall through *)
  | HName  => name_step i c a
  | HLit   => lit_step i c a
  | HEnd   => if c =? 58 then Some (set_st HPort a) else None
  | HPort  => if is_digit c then
                if 65535 <? port a * 10 + (c - 48) then None
                else Some (set_port (port a * 10 + (c - 48)) a)
              else None
  end.

Fixpoint run (i : Z) (s : list Z) (a : acc) : option acc :=
  match s with
  | [] => Some a
  | c :: s' => match step i c a with
               | Some a' => run (i + 1) s' a'
               | None => None
               end
  end.

Definition init (n : Z) : acc := Acc HStart n n 0 false.

(** After the loop: reject an unterminated IP literal, strip one trailing
    dot, reject an empty name. *)
Definition finish (a : acc) : option (Z * Z * bool) :=
  match st a with
  | HLit => None
  | _ =>
      let h := if dot a =? hl a - 1 then hl a - 1 else hl a in
      if h =? 0 then None else Some (h, port a, up a)
  end.

(** [None]: NGX_DECLINED.  [Some (h, port, up)]: the host is the first [h]
    bytes (lowercased), [port] goes to [*portp], [up] = an upper-case
    letter was seen. *)
Definition host_model (s : list Z) : option (Z * Z * bool) :=
  match run 0 s (init (Z.of_nat (length s))) with
  | Some a => finish a
  | None => None
  end.

Definition tolower (c : Z) : Z := if is_upper c then c + 32 else c.

(** Sanity checks. *)
From Stdlib Require Import String Ascii.
Definition str (s : string) : list Z :=
  map (fun c => Z.of_N (N_of_ascii c)) (list_ascii_of_string s).

Example ex_plain : host_model (str "example.com") = Some (11, 0, false).  Proof. reflexivity. Qed.
Example ex_port  : host_model (str "Example.COM.:8080") = Some (11, 8080, true). Proof. reflexivity. Qed.
Example ex_v6    : host_model (str "[::1]:443") = Some (5, 443, false).    Proof. reflexivity. Qed.
Example ex_maxp  : host_model (str "a:65535") = Some (1, 65535, false).    Proof. reflexivity. Qed.
Example ex_bigp  : host_model (str "a:65536") = None.                      Proof. reflexivity. Qed.
Example ex_noprt : host_model (str "a:") = Some (1, 0, false).             Proof. reflexivity. Qed.
Example ex_dd    : host_model (str "a..b") = None.                         Proof. reflexivity. Qed.
Example ex_slash : host_model (str "a/b") = None.                          Proof. reflexivity. Qed.
Example ex_dot   : host_model (str ".") = None.                            Proof. reflexivity. Qed.
Example ex_empty : host_model [] = None.                                   Proof. reflexivity. Qed.
Example ex_lit   : host_model (str "[::1") = None.                         Proof. reflexivity. Qed.
Example ex_emptyl: host_model (str "[]") = Some (2, 0, false).             Proof. reflexivity. Qed.
Example ex_lead  : host_model (str ".a") = Some (2, 0, false).             Proof. reflexivity. Qed.
Example ex_zeros : host_model (str "a:0080") = Some (1, 80, false).        Proof. reflexivity. Qed.
Example ex_manyz : host_model (str "a:00000000000000000000080") = Some (1, 80, false).
Proof. reflexivity. Qed.
Example ex_port0 : host_model (str "a:0") = Some (1, 0, false).            Proof. reflexivity. Qed.
Example ex_pct   : host_model (str "a%") = Some (2, 0, false).             Proof. reflexivity. Qed.
Example ex_pctzz : host_model (str "%zz.example") = Some (11, 0, false).   Proof. reflexivity. Qed.
Example ex_litnm : host_model (str "[evil.example]") = Some (14, 0, false). Proof. reflexivity. Qed.
Example ex_pct2e : host_model (str "%2e%2e") = Some (6, 0, false).         Proof. reflexivity. Qed.
