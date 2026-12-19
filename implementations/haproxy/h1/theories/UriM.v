(** * Models of the URI helpers [http_msg_last_lf] calls

    Byte-level functions, written after the C code of [http_parse_scheme],
    [http_parse_authority], [http_get_host_port], [http_is_default_port],
    [h1_validate_connect_authority] and [h1_validate_mismatch_authority]
    (c/hap_h1.c).  A [struct ist] in the buffer is a pair (offset, length)
    from the buffer start; [None] is [IST_NULL]. *)
From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Ist.
Import ListNotations.
Local Open Scope Z_scope.

Definition bu (c : byte) : Z := Byte.unsigned c.
Definition isdigit_z (c : Z) : bool := (48 <=? c) && (c <=? 57).
Definition isalpha_z (c : Z) : bool := ((97 <=? c) && (c <=? 122)) || ((65 <=? c) && (c <=? 90)).
Definition isalnum_z (c : Z) : bool := isalpha_z c || isdigit_z c.

(** Exact comparison ([isteq]). *)
Fixpoint beqb (s t : list byte) : bool :=
  match s, t with
  | [], [] => true
  | a :: s', b :: t' => (bu a =? bu b) && beqb s' t'
  | _, _ => false
  end.

Definition lit (l : list Z) : list byte := map Byte.repr l.
Definition s_443 := lit [52; 52; 51].
Definition s_80 := lit [56; 48].
Definition s_http := lit [104; 116; 116; 112; 58; 47; 47].
Definition s_https := lit [104; 116; 116; 112; 115; 58; 47; 47].

Section URI.
Variable x : list byte.
Definition ub (i : Z) : Z := bu (nth (Z.to_nat i) x Byte.zero).
Definition usub (a l : Z) : list byte := firstn (Z.to_nat l) (skipn (Z.to_nat a) x).

(** [http_parse_scheme] on the URI [(u, n)]: [Some (u, k)] when the URI
    starts with [ALPHA *( ALNUM / "+" / "-" / "." ) "://"], [k] counting
    the "://"; the parser's URI becomes [(u + k, n - k)]. *)
Fixpoint sch_span (f : nat) (i e : Z) : Z :=
  match f with
  | O => i
  | S f' => if (i <? e) && (isalnum_z (ub i) || (ub i =? 43) || (ub i =? 45) || (ub i =? 46))
            then sch_span f' (i + 1) e else i
  end.

Definition scheme_m (u n : Z) : option (Z * Z) :=
  let e := u + n in
  if isalpha_z (ub u) then
    let p := sch_span (Z.to_nat n) (u + 1) e in
    if (p <? e) && (ub p =? 58) && (p + 1 <? e) && (ub (p + 1) =? 47) && (p + 2 <? e) && (ub (p + 2) =? 47)
    then Some (u, p + 3 - u) else None
  else None.

(** [http_parse_authority(parser, 1)] on the URI [(u, n)]: up to the
    first '/', '?' or '#', from after the last '@'. *)
Fixpoint auth_scan (f : nat) (i e st : Z) : Z * Z :=
  match f with
  | O => (st, i)
  | S f' => if (i <? e) && negb ((ub i =? 47) || (ub i =? 63) || (ub i =? 35))
            then auth_scan f' (i + 1) e (if ub i =? 64 then i + 1 else st) else (st, i)
  end.

Definition auth_m (u n : Z) : Z * Z :=
  let '(st, p) := auth_scan (Z.to_nat n) u (u + n) u in (st, p - st).

(** [http_get_host_port]: the digits after the last ':' at the end. *)
Fixpoint nd_back (f : nat) (st p : Z) : Z :=
  match f with
  | O => p
  | S f' => if st <? p then (if isdigit_z (ub (p - 1)) then nd_back f' st (p - 1) else p - 1) else p
  end.

Definition port_m (a l : Z) : option (Z * Z) :=
  if l =? 0 then None
  else
    let p := nd_back (Z.to_nat l) a (a + l) in
    if negb (ub p =? 58) then None
    else if p + 1 =? a + l then Some (a, 0)
    else Some (p + 1, a + l - p - 1).

Definition plen (o : option (Z * Z)) : Z := match o with Some (_, l) => l | None => 0 end.

(** [http_is_default_port]; the scheme is given by its bytes. *)
Definition defport_m (sch : option (list byte)) (pa pl : Z) : bool :=
  if pl =? 0 then true
  else
    let p := usub pa pl in
    match sch with
    | None => beqb p s_443 || beqb p s_80
    | Some s => (beqb p s_443 && ieqb s s_https) || (beqb p s_80 && ieqb s s_http)
    end.

Definition sch_bytes (o : option (Z * Z)) : option (list byte) :=
  match o with Some (a, l) => Some (usub a l) | None => None end.

(** [h1_validate_connect_authority(scheme, authority, host)]: the return
    value and the host header value afterwards (it may be normalized). *)
Definition vconn_m (sch : option (Z * Z)) (aa al : Z) (host : option (Z * Z)) : Z * option (Z * Z) :=
  match sch with
  | Some _ => (-1, host)
  | None =>
      let up := port_m aa al in
      if plen up =? 0 then (-1, host)
      else
        let uhl := al - (plen up + 1) in
        if uhl =? 0 then (-1, host)
        else
          match host with
          | None => (0, host)
          | Some (ha, hl) =>
              let hp := port_m ha hl in
              let hl' := match hp with Some (_, pl) => hl - (pl + 1) | None => hl end in
              let '(upa, upl) := match up with Some p => p | None => (0, 0) end in
              if negb (plen hp =? 0) then
                let '(hpa, hpl) := match hp with Some p => p | None => (0, 0) end in
                if negb (ieqb (usub ha hl') (usub aa uhl)) || negb (beqb (usub hpa hpl) (usub upa upl)) then (-2, host)
                else if defport_m None upa upl then (0, Some (ha, hl')) else (0, host)
              else
                if negb (defport_m None upa upl) || negb (ieqb (usub ha hl') (usub aa uhl)) then (-2, host)
                else (0, host)
          end
  end.

(** [h1_validate_mismatch_authority(scheme, authority, host)]. *)
Definition vmis_m (sch : option (Z * Z)) (aa al ha hl : Z) : Z :=
  match sch with
  | None => -1
  | Some _ =>
      let up := port_m aa al in
      let uhl := match up with Some (_, pl) => al - (pl + 1) | None => al end in
      let hp := port_m ha hl in
      let hl' := match hp with Some (_, pl) => hl - (pl + 1) | None => hl end in
      let sb := sch_bytes sch in
      match up, hp with
      | None, None => -1
      | Some (upa, upl), _ =>
          if negb (defport_m sb upa upl) then -1
          else match hp with
               | Some (hpa, hpl) => if negb (defport_m sb hpa hpl) then -1
                                    else if ieqb (usub aa uhl) (usub ha hl') then 0 else -1
               | None => if ieqb (usub aa uhl) (usub ha hl') then 0 else -1
               end
      | None, Some (hpa, hpl) =>
          if negb (defport_m sb hpa hpl) then -1
          else if ieqb (usub aa uhl) (usub ha hl') then 0 else -1
      end
  end.
End URI.
