(** * IV82: nginx's caller of one request, as steps

    [IVNgxReqState.JRun] is one request through the stages, and
    [IVNgxSemObs.WRun] adds the reads around them: both say what a
    finished request looks like.  This file is the caller itself: the
    control flow of [ngx_http_process_request_line],
    [ngx_http_process_request_headers], [ngx_http_process_request],
    [ngx_http_handler] and the body filters, one step for one read, one
    parser call, one buffer change or one call of a callee.  It uses
    neither relation, and its state is what the program has at that point:

    - one stream: [got] is everything read from the connection so far;
      each phase has the buffer as a suffix of it, and [b->pos];
    - one request [c_rq]: the parser's fields with the pointers into the
      buffer in which the line ended ([rq_line] is that buffer, not the
      stream), and the fields that the handlers and the header processing
      write, changed by each call as it is made;
    - [c_ls]: the header lines stored so far; [c_tr]: the callees called
      so far, in order.

    The phases ([phase]):

    - [PLine]: the loop of [ngx_http_process_request_line];
    - [PHost]: the line is parsed, [ngx_http_validate_host] comes next;
    - [PHead]: the loop of [ngx_http_process_request_headers].  A line that
      ends is handled in the same step: skipped if the parser marked it
      invalid, else stored, looked up and given to its handler, before the
      next call of the parser;
    - [PPrh]: the empty line was read; [ngx_http_process_request_header]
      comes next;
    - [PClose]: it returned NGX_OK; [ngx_http_handler] comes next;
    - [PLen], [PChunk]: the two body filters;
    - [PEnd]: the caller is done with the request ([ending]).

    A step inside a loop is [LStep], [HStep], [KStep] of model/: what the loops of
    the C functions do between two callees, as projected from their VST
    contracts (Verif_process_line_proj, PrhProj, RbProj).  That one phase
    follows the other, and that nothing else writes the fields, is the
    source read by hand, except where e2e/SemCaller.v derives it from a
    contract; docs/iv-v9.md has the list.

    No axiom. *)
From Stdlib Require Import ZArith List Bool.
From NginxFV Require SpecRequestLine SpecHeadersIn SpecHostCheck SpecPrhHeader SpecKeepalive.
From NginxFV Require SpecLineCaller SpecHeader SpecHeaderCaller SpecChunked SpecBodyCaller.
From FvNgxBridge Require IVNgxReqState.
Import ListNotations.
Local Open Scope Z_scope.

Module Q := FvNgxBridge.IVNgxReqState.
Module RL := NginxFV.SpecRequestLine.
Module S := NginxFV.SpecHeadersIn.
Module P := NginxFV.SpecPrhHeader.
Module K := NginxFV.SpecKeepalive.
Module HK := NginxFV.SpecHostCheck.
Module CL := NginxFV.SpecLineCaller.
Module HD := NginxFV.SpecHeader.
Module HSC := NginxFV.SpecHeaderCaller.
Module BC := NginxFV.SpecChunked.
Module BSC := NginxFV.SpecBodyCaller.

(** ** The state *)

(** Why a request ended with no result of the semantics.  [CutRead],
    [CutMem] are the environment, [CutCap] a configured limit; for the
    others the semantics has no account of what the callee decided: the
    caller's contract gives its return code only. *)
Inductive cut : Type :=
| CutRead     (* a read failed: the peer closed, an error, or the read event could not be registered *)
| CutMem      (* no memory *)
| CutCap      (* a configured limit: the buffers' size or number, the number of header lines *)
| CutUri      (* ngx_http_process_request_uri refused *)
| CutServer   (* ngx_http_set_virtual_server failed *)
| CutAfter.   (* anything that ends the request after the header loop and is not in the semantics *)

(** How the caller ended.  [w]: what it had read. *)
Inductive ending : Type :=
| ELine (w : list Z) (rc : Z)                 (* the request-line parser's error *)
| EHost (w : list Z)                          (* the Host check of the line refused *)
| E09 (w : list Z)                            (* HTTP/0.9: no header, no body *)
| EHeader (w : list Z)                        (* an invalid header line *)
| EHand (w : list Z)                          (* a handler refused *)
| EPrh (w : list Z) (o : P.prh_out)           (* the header processing refused *)
| EBody (w : list Z)                          (* malformed chunked body *)
| EAcc (w : list Z) (pos : Z) (out : list Z)  (* accepted: the next byte's offset in [w]; the body *)
| EEarly (w : list Z) (y : cut).              (* ended with no result of the semantics *)

Inductive phase : Type :=
| PLine (c : CL.cfg)
| PHost (c : CL.cfg) (k : Z)
| PHead (h : HSC.hcfg)
| PPrh (h : HSC.hcfg) (k : Z)
| PClose (h : HSC.hcfg) (k : Z)
| PLen (c : BSC.lcfg)
| PChunk (c : BSC.kcfg)
| PEnd (e : ending).

Definition got (p : phase) : list Z :=
  match p with
  | PLine c | PHost c _ => CL.c_w c
  | PHead h | PPrh h _ | PClose h _ => HSC.h_w h
  | PLen c => BSC.l_w c
  | PChunk c => BSC.k_w c
  | PEnd (ELine w _ | EHost w | E09 w | EHeader w | EHand w | EPrh w _ | EBody w | EAcc w _ _ | EEarly w _) => w
  end.

Definition is_end (p : phase) : bool := match p with PEnd _ => true | _ => false end.

(** The endings by what they say of the request (IV-F20): a complete one,
    a refusal that the semantics describes, a limit of the configuration,
    the environment, or a decision it does not describe. *)
Inductive outcome : Type := OComplete | ORefused | OLimit | OEnvironment | OUnknown.
Definition outcome_of (e : ending) : outcome :=
  match e with
  | EAcc _ _ _ | E09 _ => OComplete
  | ELine _ _ | EHost _ | EHeader _ | EHand _ | EPrh _ _ | EBody _ => ORefused
  | EEarly _ CutCap => OLimit
  | EEarly _ (CutRead | CutMem) => OEnvironment
  | EEarly _ (CutUri | CutServer | CutAfter) => OUnknown
  end.

(** The callees, as they are called. *)
Inductive call : Type :=
| CaHost (b : bool)      (* ngx_http_validate_host on the line's host (or no host), and the answer *)
| CaHand (l : S.line)    (* a stored line: the lookup, and the handler if there is one *)
| CaPrh                  (* ngx_http_process_request_header *)
| CaClose.               (* ngx_http_handler: the keep-alive decision *)

Record cst : Type := St { c_ph : phase; c_rq : Q.req; c_ls : list S.line; c_tr : list call }.

Definition line_call (c : CL.cfg) : RL.result := RL.parse (CL.cbuf c) (CL.c_pos c) (CL.c_m c).
Definition head_call (h : HSC.hcfg) : HD.out := HD.parse false false (HSC.hbuf h) (HSC.h_pos h) (HSC.h_m h).

(** When the caller can end with no result.  In the two loops: only while
    the parser asks for more bytes, or, in the header, at a line that is to
    be stored (its number, its memory); so never at a line that the parser
    ended or refused, and never at the empty line.  Before the Host check:
    the URI, the memory or the virtual server.  After the header loop: with
    [CutAfter] only, at any point (by reading, docs/iv-final.md). *)
Definition may_cut (p : phase) (y : cut) : Prop :=
  match p with
  | PLine c => RL.r_rc (line_call c) = RL.NGX_AGAIN /\ (y = CutRead \/ y = CutMem \/ y = CutCap)
  | PHost _ _ => y = CutUri \/ y = CutMem \/ y = CutServer
  | PHead h => ((exists m, head_call h = HD.OAgain m) /\ (y = CutRead \/ y = CutMem \/ y = CutCap)) \/
      ((exists k m l, head_call h = HD.ODone k m /\ HSC.field (HSC.hbuf h) m = [l]) /\ (y = CutMem \/ y = CutCap))
  | PPrh _ _ | PClose _ _ | PLen _ | PChunk _ => y = CutAfter
  | PEnd _ => False
  end.

(** The header loop starts on the buffer the line ended in, at its
    [b->pos]. *)
Definition head_of (c : CL.cfg) (k : Z) : HSC.hcfg := HSC.HC (CL.c_w c) (CL.c_d c) k k HD.fresh 0 [].
(** After a header line that ends at [k]. *)
Definition next_line (h : HSC.hcfg) (k : Z) (m : HD.pm) : HSC.hcfg :=
  HSC.HC (HSC.h_w h) (HSC.h_d h) (k + 1) (k + 1) HD.fresh (S (HSC.h_n h)) (HSC.h_fs h ++ HSC.field (HSC.hbuf h) m).

(** The body's first phase, by the fields that the header processing left,
    from the byte after the empty line, in the same buffer. *)
Definition body_of (q : Q.req) (h : HSC.hcfg) (k : Z) : phase :=
  if Q.rq_ch q =? 1 then PChunk (BSC.KC (HSC.h_w h) (HSC.h_d h) (k + 1) BC.CStart 0 [])
  else if Q.rq_cl q <? 0 then PEnd (EAcc (HSC.h_w h) (HSC.h_d h + (k + 1)) [])
  else PLen (BSC.LC (HSC.h_w h) (HSC.h_d h) (k + 1) (Q.rq_cl q) []).

(** [ngx_http_handler] sets [r->keepalive]. *)
Definition with_keep (q : Q.req) (r : Z) : Q.req :=
  Q.mkReq (Q.rq_line q) (Q.rq_p q) (Q.rq_ver q) (Q.rq_srv q) (Q.rq_hin q) (Q.rq_cl q) (Q.rq_ch q) (Q.rq_ka q) r.

(** ** The steps *)

Section Caller.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.                 (* ngx_http_validate_host *)
  Variable Call : S.CallR.                             (* the header handlers *)
  Variable Disp : S.DispR.                             (* the table lookup *)
  Variable PCall : P.prh_in -> P.prh_out -> Prop.      (* ngx_http_process_request_header *)
  Variable KR : K.ka_in -> Z -> Prop.                  (* ngx_http_handler *)

  Inductive CStep : cst -> cst -> Prop :=
  (* the request line: a read, NGX_AGAIN, the buffer emptied or moved *)
  | SLine c c' q ls tr : CL.LStep c c' -> CStep (St (PLine c) q ls tr) (St (PLine c') q ls tr)
  | SLineErr c q ls tr : RL.r_rc (line_call c) <> RL.NGX_AGAIN -> RL.r_rc (line_call c) <> RL.NGX_OK ->
      CStep (St (PLine c) q ls tr) (St (PEnd (ELine (CL.c_w c) (RL.r_rc (line_call c)))) q ls tr)
  | SLineOk c k ver q ls tr : RL.r_rc (line_call c) = RL.NGX_OK -> RL.r_pos (line_call c) = Some k -> RL.r_version (line_call c) = Some ver ->
      CStep (St (PLine c) q ls tr) (St (PHost c k) (Q.with_line q (CL.cbuf c) (RL.r_st (line_call c)) ver) ls tr)
  (* the Host check, on the request's own pointers; the server name's length is free (N8t2) *)
  | SHostNo c k q ls tr : HK.HostP V (Q.rq_line q) (Q.rq_p q) false ->
      CStep (St (PHost c k) q ls tr) (St (PEnd (EHost (CL.c_w c))) q ls (tr ++ [CaHost false]))
  | SHost09 c k q n ls tr : HK.HostP V (Q.rq_line q) (Q.rq_p q) true -> Q.rq_ver q < 1000 ->
      CStep (St (PHost c k) q ls tr) (St (PEnd (E09 (CL.c_w c))) (Q.with_srv q n) ls (tr ++ [CaHost true]))
  | SHostOk c k q n ls tr : HK.HostP V (Q.rq_line q) (Q.rq_p q) true -> 1000 <= Q.rq_ver q ->
      CStep (St (PHost c k) q ls tr) (St (PHead (head_of c k)) (Q.with_srv q n) ls (tr ++ [CaHost true]))
  (* the header: a read, NGX_AGAIN, the buffer emptied or moved: no line ends *)
  | SHead h h' q ls tr : HSC.HStep h h' -> HSC.h_n h' = HSC.h_n h -> CStep (St (PHead h) q ls tr) (St (PHead h') q ls tr)
  (* a line ends: skipped; stored and handled; stored and refused *)
  | SSkip h k m q ls tr : head_call h = HD.ODone k m -> HSC.Fields m -> HSC.field (HSC.hbuf h) m = [] ->
      CStep (St (PHead h) q ls tr) (St (PHead (next_line h k m)) q ls tr)
  | SStore h k m l x n q ls tr : head_call h = HD.ODone k m -> HSC.Fields m -> HSC.field (HSC.hbuf h) m = [l] ->
      S.Handle1 Call Disp l (Q.rq_hin q) (Some x) ->
      CStep (St (PHead h) q ls tr) (St (PHead (next_line h k m)) (Q.with_srv (Q.with_hin q x) n) (ls ++ [l]) (tr ++ [CaHand l]))
  | SRefuse h k m l q ls tr : head_call h = HD.ODone k m -> HSC.Fields m -> HSC.field (HSC.hbuf h) m = [l] ->
      S.Handle1 Call Disp l (Q.rq_hin q) None ->
      CStep (St (PHead h) q ls tr) (St (PEnd (EHand (HSC.h_w h))) q (ls ++ [l]) (tr ++ [CaHand l]))
  | SInval h m q ls tr : head_call h = HD.OInval m -> CStep (St (PHead h) q ls tr) (St (PEnd (EHeader (HSC.h_w h))) q ls tr)
  | SEmpty h k m q ls tr : head_call h = HD.OHDone k m -> CStep (St (PHead h) q ls tr) (St (PPrh h k) q ls tr)
  (* the header processing, on a record read from the request *)
  | SPrhNo h k q x o ls tr : Q.Rec q x -> Q.Env C x -> PCall x o -> P.out_ret o <> P.NGX_OK ->
      CStep (St (PPrh h k) q ls tr) (St (PEnd (EPrh (HSC.h_w h) o)) (Q.with_prh q o) ls (tr ++ [CaPrh]))
  | SPrhOk h k q x o ls tr : Q.Rec q x -> Q.Env C x -> PCall x o -> P.out_ret o = P.NGX_OK ->
      CStep (St (PPrh h k) q ls tr) (St (PClose h k) (Q.with_prh q o) ls (tr ++ [CaPrh]))
  (* the keep-alive decision, then the body *)
  | SClose h k q r ls tr : KR (Q.ka_of q) r ->
      CStep (St (PClose h k) q ls tr) (St (body_of q h k) (with_keep q r) ls (tr ++ [CaClose]))
  | SLen c c' q ls tr : BSC.LStep c c' -> CStep (St (PLen c) q ls tr) (St (PLen c') q ls tr)
  | SLenEnd c q ls tr : BSC.l_rest c = 0 ->
      CStep (St (PLen c) q ls tr) (St (PEnd (EAcc (BSC.l_w c) (BSC.l_d c + BSC.l_p c) (BSC.l_out c))) q ls tr)
  | SChunk c c' q ls tr : BSC.KStep c c' -> CStep (St (PChunk c) q ls tr) (St (PChunk c') q ls tr)
  | SChunkEnd c kb sz q ls tr : BSC.kcall c = BC.ODone kb sz ->
      CStep (St (PChunk c) q ls tr) (St (PEnd (EAcc (BSC.k_w c) (BSC.k_d c + kb + 1) (BSC.k_out c))) q ls tr)
  | SChunkBad c sz q ls tr : BSC.kcall c = BC.OInval sz -> CStep (St (PChunk c) q ls tr) (St (PEnd (EBody (BSC.k_w c))) q ls tr)
  (* what the semantics does not model ends the request where it is, but only where [may_cut] says *)
  | SEarly p y q ls tr : may_cut p y -> CStep (St p q ls tr) (St (PEnd (EEarly (got p) y)) q ls tr).

  Inductive CStar : cst -> cst -> Prop :=
  | CS0 s : CStar s s
  | CS1 s s' s'' : CStep s s' -> CStar s' s'' -> CStar s s''.

  Lemma cstar_trans s1 s2 s3 : CStar s1 s2 -> CStar s2 s3 -> CStar s1 s3.
  Proof. induction 1 as [s|s s' s'' X _ IH]; intros H; [exact H|]. exact (CS1 _ _ _ X (IH H)). Qed.

  Lemma cstar_one s s' : CStep s s' -> CStar s s'.
  Proof. intros X. exact (CS1 _ _ _ X (CS0 _)). Qed.

  (** A new request, with [w1] in the buffer. *)
  Definition start (w1 : list Z) (q0 : Q.req) : cst := St (PLine (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh)) q0 [] [].

  (** The caller ran to [s] on a connection whose bytes are [w]: it read a
      first part of them, in any pieces. *)
  Definition CallerRun (w : list Z) (s : cst) : Prop :=
    exists w1 q0, Q.Fresh q0 /\ CStar (start w1 q0) s /\ exists z, w = got (c_ph s) ++ z.

  (** A caller that is done takes no step. *)
  Lemma end_stuck e q ls tr s : ~ CStep (St (PEnd e) q ls tr) s.
  Proof. intros H. inversion H; subst. contradiction. Qed.
End Caller.
