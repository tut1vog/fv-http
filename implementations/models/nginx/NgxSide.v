(** * DELTA04, DELTA06: nginx 1.31.10 toward its client

    The part of nginx that both roles have: one client connection with its
    request object, the caller of the parsers ([IVNgxCaller]), the readers of
    a body, "100 Continue", the output, and the end of a request: kept,
    lingering or closed.  What makes the response is not here.  [answer] is
    the one place where a response enters, and each role says when it is
    taken ([NgxOrigin], [DMNgxProxy.NgxProxy]).

    This is one step relation on one state.  It says nothing of the client,
    of what stands between, or of when octets arrive: [NRead], [NBody] and
    [NLost] read any octets, and the composition says which are there
    ([DMCommon.Compose.covers]).

    Where it comes from: the request side is the caller model over the
    contracts of the C functions; the control of the body readers, of the
    finalization and of keepalive is read from the source by hand
    (docs/delta-i.md has each with its lines).

    [code]: what the C functions are known to do, as relations.  A theorem
    about nginx names the contracts it needs of them; the model has none
    built in.

    Outside, on purpose: a body with chunked coding ([by_length]), HTTP/2,
    timeouts as such, pipelining beyond what is in the buffer.  A handler
    calls the reader of the body or the discarder before it finalizes
    ([NFinResp]); this is a contract of the handlers that were read, not a
    result.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Module SI := NginxFV.SpecRequestInit.
Module SH := NginxFV.SpecHandoff.
Module SE := NginxFV.SpecBodyEnd.
Module SJ := NginxFV.SpecJoin.

(** Octets as C reads them, and back. *)
Definition octz (x : bytes) : list Z := map (fun b => Z.of_nat (Byte.to_nat b)) x.
Definition zoct (x : list Z) : bytes := map (fun z => match Byte.of_nat (Z.to_nat z) with Some b => b | None => x00 end) x.

(** ** What the C functions do *)
Record code := Code {
  cd_conf : Q.conf;
  cd_host : list Z -> bool -> Prop;                    (* ngx_http_validate_host *)
  cd_hand : S.CallR; cd_disp : S.DispR;                (* the header handlers, and their table *)
  cd_prh : P.prh_in -> P.prh_out -> Prop;              (* ngx_http_process_request_header *)
  cd_keep : IVNgxCaller.K.ka_in -> Z -> Prop;          (* ngx_http_handler: r->keepalive *)
  cd_init : SI.req_init -> Prop;                       (* ngx_http_create_request *)
  cd_set : SE.kept -> Prop;                            (* ngx_http_set_keepalive, the body in the header's buffer *)
  cd_late : SE.copied -> Prop;                         (* the same, with a part read later *)
  cd_expect : cst -> Prop;                             (* ngx_http_test_expect writes a 100 *)
  cd_mem : list Z                                      (* in the buffer before the first octet *) }.

(** ** One request *)
Definition start_in (K r : list Z) (q0 : Q.req) : cst := St (PLine (CL.Cfg (K ++ r) 0 (Z.of_nat (length K)) RL.PNull (Z.of_nat (length K)) RL.fresh)) q0 [] [].
Record Init (i : SI.req_init) (q : Q.req) : Prop := mkInit {
  in_srv : Q.rq_srv q = SI.ri_server_len i;
  in_hin : (forall f, In f SI.header_names -> ~ In f (SI.ri_set i)) -> Q.rq_hin q = S.mkHst (fun _ => []) (SI.ri_ctype i) [];
  in_cl : Q.rq_cl q = SI.ri_clen i; in_ch : Q.rq_ch q = SI.ri_chunked i; in_ka : Q.rq_ka q = SI.ri_ka_n i; in_keep : Q.rq_keep q = SI.ri_keepalive i }.
Definition whole (s : cst) : Prop := exists W pos out, c_ph s = PEnd (EAcc W pos out).
Definition Meth (s : cst) (m : bytes) : Prop := exists l, LineShown (c_rq s) l /\ m = zoct (lo_method l).
(** Where the reader of a body stands in the buffer, and what is to come. *)
Definition stands (s : cst) : Z := match c_ph s with PLen c => (BSC.l_d c + BSC.l_p c)%Z | PEnd (EAcc _ p _) => p | PClose h k => (HSC.h_d h + (k + 1))%Z | _ => 0%Z end.
Definition to_come (s : cst) : Z := match c_ph s with PLen c => BSC.l_rest c | _ => 0%Z end.
Definition by_length (s : cst) : Prop := match c_ph s with PLen _ | PEnd (EAcc _ _ _) => True | _ => False end.

(** What keepalive finds and leaves.  [Left]: the record of the call is of
    the buffer in which the header section ended.  [Later]: octets [d] of the
    body were read after that, by [ngx_http_discard_request_body] or the
    reader, each into the buffer it uses. *)
Definition Left (s0 : cst) (x : SE.kept) : Prop :=
  exists h k, c_ph s0 = PClose h k /\ SJ.ExitRep h k (SE.kp_parsed x) (SE.kp_head x) /\ Q.rq_ch (c_rq s0) <> 1%Z /\ SE.kp_body x = Q.rq_cl (c_rq s0).
Record rst := Rst { r_hin : list Z; r_went : bool; r_buf : list Z; r_rest : Z; r_out : list Z; r_rd : list Z }.
Definition many (n : Z) (l : list Z) : nat := Nat.min (Z.to_nat n) (length l).
Inductive rstep : rst -> rst -> Prop :=
| RIn h b n o d : rstep (Rst h false b n o d) (Rst (skipn (many n h) h) true b (n - Z.of_nat (many n h)) (o ++ firstn (many n h) h) d)
| RRecv h b n o d x : (0 < n)%Z -> x <> [] -> rstep (Rst h true b n o d) (Rst h true (b ++ x) n o (d ++ x))
| RTake h b n o d : rstep (Rst h true b n o d) (Rst h true (skipn (many n b) b) (n - Z.of_nat (many n b)) (o ++ firstn (many n b) b) d).
Inductive rrun (h0 : list Z) (n0 : Z) : rst -> Prop :=
| RR0 : rrun h0 n0 (Rst h0 false [] (Z.max 0 n0) [] [])
| RRS r r' : rrun h0 n0 r -> rstep r r' -> rrun h0 n0 r'.
Definition Later (CR : SE.copied -> Prop) (x : SE.kept) (d : list Z) : Prop :=
  exists cr r, CR cr /\ rrun (skipn (SE.kp_head x) (SE.kp_parsed x)) (SE.kp_body x) r /\ r_rest r = 0%Z /\ r_rd r = d /\
    SE.cp_unread cr = r_hin r /\ SE.cp_extra cr = r_buf r /\ SE.cp_hand cr = SE.kp_hand x.

(** ** The fields that decide on the connection *)
Inductive how := Processed | Discarded.                       (* the reader, or the discarder *)
Inductive called := NotCalled | Inside (h : how) | Back (h : how).
Record ctl := Ctl {
  k_cnt : nat;                       (* r->main->count *)
  k_call : called;                   (* the handler's call for the body *)
  k_disc : bool; k_read : bool;      (* r->discard_body, r->reading_body *)
  k_gone : bool;                     (* recv gave 0 or an error *)
  k_resp : bool; k_open : bool;      (* finalizations still to come: of the handler, of the discarder *)
  k_end : bool;                      (* the request is finished *)
  k_ling : bool }.                   (* the lingering close has begun *)
Definition c0 : ctl := Ctl 0 NotCalled false false false false false false false.
Definition c1 : ctl := Ctl 1 NotCalled false false false true false false false.
Definition with_call (k : ctl) (c : called) : ctl := Ctl (k_cnt k) c (k_disc k) (k_read k) (k_gone k) (k_resp k) (k_open k) (k_end k) (k_ling k).
Definition came_back (c : called) : called := match c with Inside h => Back h | _ => c end.
Definition ended (k : ctl) : ctl := Ctl (k_cnt k) (came_back (k_call k)) false false (k_gone k) (k_resp k) (k_open k) (k_end k) (k_ling k).
Definition again (k : ctl) (h : how) : ctl := match h with
  | Discarded => Ctl (S (k_cnt k)) (Back Discarded) true (k_read k) (k_gone k) (k_resp k) true (k_end k) (k_ling k)
  | Processed => Ctl (k_cnt k) (Back Processed) (k_disc k) true (k_gone k) (k_resp k) (k_open k) (k_end k) (k_ling k) end.
Definition gone (k : ctl) : ctl := Ctl (k_cnt k) (came_back (k_call k)) false (k_read k) true (k_resp k) (k_open k) (k_end k) (k_ling k).
(** ngx_http_finalize_connection: finished only with a count of 1. *)
Definition final (k : ctl) (resp open : bool) : ctl :=
  if k_cnt k =? 1 then Ctl 1 (k_call k) (k_disc k) (k_read k) (k_gone k) resp open true (k_ling k) else Ctl (pred (k_cnt k)) (k_call k) (k_disc k) (k_read k) (k_gone k) resp open (k_end k) (k_ling k).
Definition lingers (k : ctl) : ctl := Ctl (k_cnt k) (k_call k) (k_disc k) (k_read k) (k_gone k) (k_resp k) (k_open k) (k_end k) true.
Definition at_work (k : ctl) : Prop := (k_gone k = false /\ k_ling k = false) /\ ((exists h, k_call k = Inside h) \/ k_disc k = true \/ k_read k = true).
Definition way (k : ctl) : how := match k_call k with Inside h | Back h => h | NotCalled => Discarded end.

(** ** The state *)
(** A request object.  [o_more]: the handler has not given its last buffer.
    Behind the bar, records of the past, which no step reads but to say of
    which request a call is. *)
Record obj := Obj { o_c : cst; o_hand : bool; o_left : bool; o_sent : bool; o_rest : bytes; o_more : bool; o_keep : bool; o_beg : cst; o_at : option cst; o_tb : list Z }.
(** A request that was read whole: from where, the state at its handler, its
    end, and all octets of the connection then. *)
Record life := Life { l_beg : cst; l_at : cst; l_end : cst; l_tb : list Z; l_te : list Z }.
Inductive upto := Open | Whole | Cut.
Record out_ev := OutEv { e_no : nat; e_final : bool; e_text : bytes; e_upto : upto }.
Inductive oct_ev :=
| Took (n : nat) (h : how) (a b : Z)       (* of the body of request [n]; places in its buffer *)
| Came (a b : Z)
| Lost (a b : Z)                           (* read by the lingering close; places on the connection *)
| Kept (n : nat)
| Closed.
Record st := N {
  s_cur : option obj; s_next : option SE.kept;       (* the request; what keepalive left in the buffer *)
  s_out : bytes; s_shut : bool;
  s_got : list Z; s_wire : bytes;                    (* from and to the kernel *)
  s_test : bool;                                     (* r->expect_tested *)
  s_ctl : ctl;
  s_lives : list life; s_resp : list out_ev; s_octs : list oct_ev }.
Definition s0 : st := N None None [] false [] [] false c0 [] [] [].

Definition now (s : st) : nat := match s_cur s with Some o => if o_left o then length (s_lives s) else pred (length (s_lives s)) | None => length (s_lives s) end.
Definition lost (F : list oct_ev) : Z := fold_right (fun e z => match e with Lost a b => (b - a + z)%Z | _ => z end) 0%Z F.
Definition read_to (s : st) : Z := (Z.of_nat (length (s_got s)) + lost (s_octs s))%Z.
Definition came (a b : Z) : list oct_ev := if (a <? b)%Z then [Came a b] else [].
Definition took (n : nat) (h : how) (a b : Z) : list oct_ev := if (a <? b)%Z then [Took n h a b] else [].
(** "HTTP/1.1 100 Continue", CR LF, CR LF *)
Definition s100 : bytes := [x48; x54; x54; x50; x2f; x31; x2e; x31; x20; x31; x30; x30; x20; x43; x6f; x6e; x74; x69; x6e; x75; x65; x0d; x0a; x0d; x0a].

(** ** The steps *)
Section RUN.
Variable cd : code.
Local Abbreviation Step := (CStep (cd_conf cd) (cd_host cd) (cd_hand cd) (cd_disp cd) (cd_prh cd) (cd_keep cd)).
Local Abbreviation K0 := (cd_mem cd).
(** A request begins on the first octets, or on what keepalive left. *)
Inductive Starts : option SE.kept -> cst -> list Z -> Prop :=
| StFirst i q w : cd_init cd i -> Init i q -> Starts None (start_in K0 w q) w
| StNext x q : Init (SH.hd_init (SE.kp_hand x)) q -> Starts (Some x) (start_in (firstn (SH.hd_used (SE.kp_hand x)) (SH.hd_before (SE.kp_hand x))) (SH.hd_next (SE.kp_hand x)) q) [].

Inductive side : st -> st -> Prop :=
(* ngx_http_create_request *)
| NNew nx out g w t k ls E F s d : Starts nx s d -> k = c0 ->
    side (N None nx out false g w t k ls E F) (N (Some (Obj s false true false [] false false s None (K0 ++ g ++ d))) nx out false (g ++ d) w false k ls E F)
(* up to ngx_http_handler *)
| NRead s s' lf sn rs mo kp bg at0 tb nx out g w t k ls E F d : Step s s' -> (forall h i, c_ph s <> PClose h i) -> got (c_ph s') = got (c_ph s) ++ d -> k = c0 ->
    side (N (Some (Obj s false lf sn rs mo kp bg at0 tb)) nx out false g w t k ls E F) (N (Some (Obj s' false lf sn rs mo kp bg at0 tb)) nx out false (g ++ d) w t k ls E F)
| NHandler h i q lh tr lf sn rs mo kp bg at0 tb nx out g w t k ls E F r : let s := St (PClose h i) q lh tr in let s' := St (body_of q h i) (with_keep q r) lh (tr ++ [CaClose]) in
    cd_keep cd (Q.ka_of q) r -> by_length s' -> k = c0 ->
    side (N (Some (Obj s false lf sn rs mo kp bg at0 tb)) nx out false g w t k ls E F) (N (Some (Obj s' true lf sn rs mo (negb (r =? 0)%Z) bg (Some s) tb)) nx out false g w t c1 ls E F)
(* the handler calls the reader of the body, or the discarder: once *)
| NCall o nx out g w t k ls E F h : o_hand o = true -> k_call k = NotCalled -> k_resp k = true ->
    side (N (Some o) nx out false g w t k ls E F) (N (Some o) nx out false g w t (with_call k (Inside h)) ls E F)
| NHundred o nx out g w k ls E F : o_hand o = true -> o_sent o = false -> cd_expect cd (o_c o) ->
    side (N (Some o) nx out false g w false k ls E F) (N (Some o) nx out false g (w ++ s100) true k ls (E ++ [OutEv (now (N (Some o) nx out false g w false k ls E F)) false s100 Whole]) F)
| NNoKeep s hd lf sn rs mo kp bg at0 tb nx out g w t k ls E F :
    side (N (Some (Obj s hd lf sn rs mo kp bg at0 tb)) nx out false g w t k ls E F) (N (Some (Obj s hd lf sn rs mo false bg at0 tb)) nx out false g w t k ls E F)
(* the output filters, and send *)
| NPass s hd lf sn x y mo kp bg at0 tb nx out g w t k ls E F : x <> [] ->
    side (N (Some (Obj s hd lf sn (x ++ y) mo kp bg at0 tb)) nx out false g w t k ls E F) (N (Some (Obj s hd lf sn y mo kp bg at0 tb)) nx (out ++ x) false g w t k ls E F)
| NSend o nx x y g w t k ls E F : x <> [] -> side (N (Some o) nx (x ++ y) false g w t k ls E F) (N (Some o) nx y false g (w ++ x) t k ls E F)
(* the body *)
| NBody s s' sn rs mo kp bg at0 tb nx out g w t k ls E F d : Step s s' -> (forall h i, c_ph s <> PClose h i) -> got (c_ph s') = got (c_ph s) ++ d -> by_length s -> by_length s' -> at_work k ->
    side (N (Some (Obj s true true sn rs mo kp bg at0 tb)) nx out false g w t k ls E F)
      (N (Some (Obj s' true true sn rs mo kp bg at0 tb)) nx out false (g ++ d) w t k ls E (F ++ came (Z.of_nat (length (got (c_ph s)))) (Z.of_nat (length (got (c_ph s')))) ++ took (length ls) (way k) (stands s) (stands s')))
| NBodyEnd s sn rs mo kp bg at0 tb nx out g w t k ls E F : whole s -> at_work k ->
    side (N (Some (Obj s true true sn rs mo kp bg (Some at0) tb)) nx out false g w t k ls E F)
      (N (Some (Obj s true false sn rs mo kp bg (Some at0) tb)) nx out false g w t (ended k) (ls ++ [Life bg at0 s tb (K0 ++ g)]) E F)
| NAgain o nx out g w t k ls E F h : (0 < to_come (o_c o))%Z -> k_call k = Inside h ->
    side (N (Some o) nx out false g w t k ls E F) (N (Some o) nx out false g w t (again k h) ls E F)
| NGone o nx out g w t k ls E F : o_hand o = true -> at_work k -> side (N (Some o) nx out false g w t k ls E F) (N (Some o) nx out false g w t (gone k) ls E F)
(* ngx_http_finalize_connection *)
| NFinResp s hd lf kp bg at0 tb nx g w t k ls E F : k_resp k = true -> (forall h, k_call k <> Inside h) -> k_call k <> NotCalled ->
    side (N (Some (Obj s hd lf true [] false kp bg at0 tb)) nx [] false g w t k ls E F) (N (Some (Obj s hd lf true [] false kp bg at0 tb)) nx [] false g w t (final k false (k_open k)) ls E F)
| NFinDrop o nx out g w t k ls E F : o_hand o = true -> k_open k = true -> k_disc k = false ->
    side (N (Some o) nx out false g w t k ls E F) (N (Some o) nx out false g w t (final k (k_resp k) false) ls E F)
(* ngx_http_set_keepalive *)
| NKeep s bg at0 tb nx g w t k ls E F x : cd_set cd x -> Left at0 x -> got (c_ph s) = got (c_ph at0) -> k_end k = true -> k_gone k = false -> k_read k = false -> k_ling k = false ->
    side (N (Some (Obj s true false true [] false true bg (Some at0) tb)) nx [] false g w t k ls E F) (N None (Some x) [] false g w t c0 ls E (F ++ [Kept (pred (length ls))]))
| NKeepLate s bg at0 tb nx g w t k ls E F x d : Left at0 x -> got (c_ph s) = got (c_ph at0) ++ d -> Later (cd_late cd) x d -> k_end k = true -> k_gone k = false -> k_read k = false -> k_ling k = false ->
    side (N (Some (Obj s true false true [] false true bg (Some at0) tb)) nx [] false g w t k ls E F) (N None (Some x) [] false g w t c0 ls E (F ++ [Kept (pred (length ls))]))
(* ngx_http_set_lingering_close, its reads, and the close *)
| NLinger o nx out g w t k ls E F : k_end k = true -> side (N (Some o) nx out false g w t k ls E F) (N (Some o) nx out false g w t (lingers k) ls E F)
| NLost o nx out g w t k ls E F a b : k_ling k = true -> (a < b)%Z -> a = (Z.of_nat (length g) + lost F)%Z -> k_gone k = false ->
    side (N (Some o) nx out false g w t k ls E F) (N (Some o) nx out false g w t k ls E (F ++ [Lost a b]))
| NShut cur nx out g w t k ls E F : side (N cur nx out false g w t k ls E F) (N cur nx out true g w t k ls E (F ++ [Closed])).

(** A response enters: its first octets [h] go to the output, [b] waits in
    the filters, and [u] says if there is more to come. *)
Inductive answer (h b : bytes) (u : bool) : st -> st -> Prop :=
| NAnswer s lf kp bg at0 tb nx out g w t k ls E F : h <> [] ->
    let a := N (Some (Obj s true lf false [] false kp bg at0 tb)) nx out false g w t k ls E F in
    answer h b u a (N (Some (Obj s true lf true b u kp bg at0 tb)) nx (out ++ h) false g w t k ls (E ++ [OutEv (now a) true (h ++ b) (if u then Open else Whole)]) F).
End RUN.

(** ** The port toward the client *)
Definition covers_down (s : st) (c : bytes) : Prop := (exists z, octz c = s_got s ++ z) /\ (read_to s <= Z.of_nat (length c))%Z.
Definition down_port : port st := Port covers_down s_wire.
