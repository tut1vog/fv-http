(** * [http_msg_last_lf] on the machine state

    From the label [http_msg_last_lf] to the [return] at the end of
    [h1_headers_to_hdr_list] (or a jump to [http_msg_invalid] /
    [http_output_full]).  Written after the C code, case by case, for the
    request profile ([err_pos = -2], so every "accept with a recorded
    error" branch rejects).  Paths that need another setting end in
    [LUnsup]: [H1_MF_HDRS_ONLY]/[H1_MF_RESP] set, and Transfer-Encoding
    with Content-Length when [HTTP_HRD_REJ_CL_TE] is off (the path that
    calls [http_del_hdr]). *)
From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Ist Callee Mach MachH MachC UriM.
Import ListNotations.
Local Open Scope Z_scope.

(** An entry of the header table at the end: a header parsed from the
    buffer, the "host" header added from the authority (name: the
    literal "host"), or the terminating empty header (value: the literal
    ""). *)
Inductive ent := EBuf (h : hdrent) | EHost (vp vl : Z) | ETerm (np : Z).

Inductive lres :=
| LOut (L : hlbl) (s : hs)
| LUnsup
| LDone (st : Z) (s : hs) (tbl : list ent).

Definition set_hvl (l : list hdrent) (i : nat) (vl : Z) : list hdrent :=
  match nth_error l i with
  | Some (np, nl, vp, _) => firstn i l ++ [(np, nl, vp, vl)] ++ skipn (S i) l
  | None => l
  end.

Definition hset_hl (s : hs) l := mkHs (hpi s) (hsol s) (hcol s) (hsov s) (heol s) (hhc s) (hst s) (hflags s) (hfound s) (hfixed s) (hidx s) l (hcl s) (hbl s).
Definition hset_hc (s : hs) c := mkHs (hpi s) (hsol s) (hcol s) (hsov s) (heol s) c (hst s) (hflags s) (hfound s) (hfixed s) (hidx s) (hl s) (hcl s) (hbl s).

Section MACHL.
Variable cc : ccs.
Variable rules : int.
Variable hnum : int.
Variable sl : sls.
Variable x : list byte.

Notation sgn i := (Byte.signed (nth (Z.to_nat i) x Byte.zero)).
Definition lsub := sub x.

(** The host header's value, when there is one. *)
Definition host_of (s : hs) : option (Z * Z) :=
  if hidx s =? -1 then None
  else let '(_, _, hp, hln) := nth (Z.to_nat (hidx s)) (hl s) (0, 0, 0, 0) in Some (hp, hln).

(** After the [switch] on the URI format: [state = H1_MSG_DATA] and the
    Transfer-Encoding / Content-Length rules. *)
Definition ltail (s : hs) (tbl : list ent) : lres :=
  let fl := hflags s in
  if iand fl 512 then
    if iand fl 1 then
      let '(s1, r) := hharden rules s 2048 in
      if r then LOut HInvalid (hset_st s1 27) else LUnsup
    else
      let fl := if iand fl 16 then fl else Int.or fl (Int.repr 32) in
      let s := hset_fl s fl in
      if iand fl 2 then LDone 26 s tbl
      else LOut HInvalid (hset_st s 27)
  else LDone 27 s tbl.

(** Adding a Host header from the authority [(aa, al)]. *)
Definition ladd (sch : option (Z * Z)) (aa al : Z) (s : hs) (ret : Z) (tbl : list ent) : lres :=
  if (ret =? 0) && (hidx s =? -1) && negb (al =? 0) then
    if Int.unsigned hnum <=? hhc s + 1 then LOut HFull (hset_st s 25)
    else
      let port := port_m x aa al in
      let nl := match port with
                | Some (pa, pl) => if defport_m x (sch_bytes x sch) pa pl then al - (pl + 1) else al
                | None => al end in
      ltail (hset_hc s (hhc s + 2)) (map EBuf (hl s) ++ [EHost aa nl; ETerm (hsol s)])
  else ltail (hset_hc s (hhc s + 1)) tbl.

Definition lstep (s : hs) : lres :=
  let i := hpi s in
  if negb (sgn i =? 10) then LOut HInvalid (hset_st s 25)
  else
    let s := hset_pi s (i + 1) in
    if Int.unsigned hnum <=? hhc s then LOut HFull (hset_st s 25)
    else
      let tbl := map EBuf (hl s) ++ [ETerm (hsol s)] in
      if iand (hflags s) 2052 then LUnsup
      else
        let u := up sl in let n := ul sl in
        let m := match meth sl with Some m => m | None => -1 end in
        if n =? 0 then LOut HInvalid (hset_pi s u)
        else if sgn u =? 42 then
          if negb ((m =? 8) || (m =? 0)) || negb (n =? 1) then LOut HInvalid (hset_pi s u)
          else ltail (hset_hc s (hhc s + 1)) tbl
        else if sgn u =? 47 then
          if m =? 7 then LOut HInvalid (hset_pi s u)
          else ltail (hset_hc s (hhc s + 1)) tbl
        else
          let sch := scheme_m x u n in
          let '(ua, un) := match sch with Some (_, k) => (u + k, n - k) | None => (u, n) end in
          let '(aa, al) := auth_m x ua un in
          if auth_c cc (lsub aa al) then LOut HInvalid (hset_st (hset_pi s u) 25)
          else
            match sch with
            | None =>
                if negb (m =? 7) then LOut HInvalid (hset_pi s u)
                else
                  let '(ret, host') := vconn_m x None aa al (host_of s) in
                  let ret := if (ret =? 0) && negb ((aa =? u) && (al =? n)) then -1 else ret in
                  if ret <? 0 then
                    LOut HInvalid (hset_st (hset_pi s (if ret =? -1 then u
                                                       else match host_of s with Some (ha, _) => ha | None => u end)) 25)
                  else
                    let s := match host' with
                             | Some (_, hl') => hset_hl s (set_hvl (hl s) (Z.to_nat (hidx s)) hl')
                             | None => s end in
                    ladd sch aa al s ret (map EBuf (hl s) ++ [ETerm (hsol s)])
            | Some (sa, sln) =>
                if m =? 7 then LOut HInvalid (hset_pi s u)
                else
                  let uhl := match port_m x aa al with Some (_, pl) => al - (pl + 1) | None => al end in
                  if (uhl =? 0) && (ieqb (lsub sa sln) s_http || ieqb (lsub sa sln) s_https) then
                    LOut HInvalid (hset_st (hset_pi s u) 25)
                  else
                    let ret := match host_of s with
                               | Some (ha, hln) => if ieqb (lsub aa al) (lsub ha hln) then 0 else vmis_m x sch aa al ha hln
                               | None => 0 end in
                    if ret <? 0 then
                      LOut HInvalid (hset_st (hset_pi s (match host_of s with Some (ha, _) => ha | None => u end)) 25)
                    else ladd sch aa al s ret tbl
            end.
End MACHL.
