(** * ES-VI-D3, part 2: the bidirectional execution (ES231–ES235)

    [bstate] joins the response-direction frame layer [ESFrame.xstate]
    (server to client, ES-VI-D1 and D2, unchanged) with a request
    direction (client to server) that has its own state:

    - per connection [qconn]: the client-to-server frame queue [qwq], the
      client's sender field-block state [qso], the server's open block
      [qro], the server's request decoder state [qdst] (of its own type
      [E], with its own decoder [qdec]: HPACK keeps one table per
      direction), the client's and the server's connection windows
      [qcw]/[qsw], the server's WINDOW_UPDATEs in flight [qup], four
      counters (bytes sent, bytes received, window given, window applied)
      and a connection-error flag [qerr];
    - per stream [qstr]: key [qkey] and submission [qsub] (the same key
      and submission as the core stream and the response record), the
      client's sender automaton [qsp] over [qsent] (ESFrame's [sauto]),
      the frames the server received [qgot], the request's reassembly
      phase [qph] and message [qacc], the decoded events [qevs], the
      stream windows [qcws]/[qsws] and the stream window counters.

    The two directions share the stream identity (key, submission) and
    the lifecycle of the core stream ([ESMux]); everything else is
    separate: field-block state, decoder state and windows of one
    direction are never read by the other.

    ES231 events: [BX e] is an ESFrame event (response frames, the
    lifted ESFlow/ESMux events); [BQSend k f] the client sends a request
    frame; [BQRecv k] the server receives the next one; [BQUpd k o n] the
    server sends a WINDOW_UPDATE for the connection ([o = None]) or a
    stream; [BQArr k] it reaches the client.

    ES232/ES233 the server's receiver: [qnext] is [ESFrame.rnext] on the
    request direction; a complete block is decoded by [qdec]; a decoding
    failure is a connection error ([qerr]).  The message step is
    [ESMsgFrame.mev] with [ESReq.nf] (no interim part).  A frame for a
    stream whose core state is reset ([qlate]) still consumes window and
    still goes through the decoder, but changes no message: the stream's
    phase becomes [RBad].

    ES234 flow control: the client sends DATA only within its connection
    and stream windows; the server checks the same limits on receipt and
    signals a flow-control error ([qerr]) otherwise (INV124 shows a
    conforming client never triggers it).  Sender terminal state: after
    END_STREAM [sauto] refuses HEADERS and DATA; on a reset stream the
    client sends nothing ([qsendable]).

    ES235 and the method context.  [qmeth y]: the method of the request
    on [y], defined only once the header section has been processed and
    passed [ESReq.req_head]: a value computed from the stream's own
    verified fields, not supplied from outside.  Two gates use it: the
    server may move its core stream to the response stage ([MEnd]) and
    may send a response frame ([XSend]) only on a stream whose method is
    known.  The request is delivered ([bqdel]) on the step that completes
    it, when [H2Msg.accept] accepts the reassembled message ([req_of]).
    A response delivered by [ESFrame] is validated ([bresp]) against
    [ESMsg.resp_check] for the method of its own stream's request, read
    from the state of the same execution.

    The core stream's [MEnd] thus means "the request's header section has
    been verified", not "the request is complete": the request body may
    still be in transit while the response is sent and delivered (early
    response, RFC 9113 §8.1). *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxTerm ESFlow ESFrame ESMsg ESMsgFrame ESReq.
Import ListNotations.

(** ** State *)

Record qconn (E : Type) := mkQC {
  qwq : list xframe; qso : H2Frame.cont_state; qro : option (nat * bool * bytes); qdst : E;
  qcw : nat; qsw : nat; qup : list (option nat * nat);
  qsn : nat; qrn : nat; qgv : nat; qap : nat; qerr : bool }.
Arguments mkQC {E}. Arguments qwq {E}. Arguments qso {E}. Arguments qro {E}. Arguments qdst {E}.
Arguments qcw {E}. Arguments qsw {E}. Arguments qup {E}. Arguments qsn {E}. Arguments qrn {E}.
Arguments qgv {E}. Arguments qap {E}. Arguments qerr {E}.

Record qstr := mkQS {
  qkey : key; qsub : nat; qsp : sph; qsent : list xframe; qgot : list xframe;
  qph : rph; qacc : xmsg; qevs : list dev; qcws : nat; qsws : nat; qgvs : nat; qaps : nat }.

Record bstate (Q D E : Type) := mkB { bx : xstate Q D; bqc : list (qconn E); bqs : list qstr }.
Arguments mkB {Q D E}. Arguments bx {Q D E}. Arguments bqc {Q D E}. Arguments bqs {Q D E}.

Inductive bev (Q : Type) :=
| BX (e : xev Q)
| BQSend (k : nat) (f : xframe)
| BQRecv (k : nat)
| BQUpd (k : nat) (o : option nat) (n : nat)
| BQArr (k : nat).
Arguments BX {Q}. Arguments BQSend {Q}. Arguments BQRecv {Q}. Arguments BQUpd {Q}. Arguments BQArr {Q}.

(** Labels: the ESFrame label of a [BX] step, the validated response
    delivery (key, method, message), the request frame sent or received,
    the request field block decoded, the method verified on this step,
    the request delivered (key, message, request), a connection error. *)
Record blbl (Q : Type) := mkBL {
  blev : bev Q; bxl : option (xlbl Q); bresp : option (key * bytes * xmsg);
  bqf : option (key * xframe); bqblk : option bytes; bqhead : option (key * bytes);
  bqdel : option (key * xmsg * H2Msg.h2req); bqerr : bool }.
Arguments mkBL {Q}. Arguments blev {Q}. Arguments bxl {Q}. Arguments bresp {Q}. Arguments bqf {Q}.
Arguments bqblk {Q}. Arguments bqhead {Q}. Arguments bqdel {Q}. Arguments bqerr {Q}.

Definition qfind (l : list qstr) (x : key) : option qstr := find (fun y => keyeq (qkey y) x) l.
Definition qset (l : list qstr) (x : key) (y' : qstr) : list qstr := map (fun y => if keyeq (qkey y) x then y' else y) l.

Definition has {A} (o : option A) : bool := match o with Some _ => true | None => false end.
Definition isdone (r : rph) : bool := match r with RDone => true | _ => false end.

(** ** Record updates *)

Definition qc_snd {E} (qc : qconn E) (f : xframe) st' : qconn E :=
  mkQC (qwq qc ++ [f]) st' (qro qc) (qdst qc) (qcw qc - fclen f) (qsw qc) (qup qc)
    (qsn qc + fclen f) (qrn qc) (qgv qc) (qap qc) (qerr qc).
Definition qc_rcv {E} (qc : qconn E) rest ro' (e' : E) (f : xframe) : qconn E :=
  mkQC rest (qso qc) ro' e' (qcw qc) (qsw qc - fclen f) (qup qc) (qsn qc) (qrn qc + fclen f) (qgv qc) (qap qc) (qerr qc).
Definition qc_bad {E} (qc : qconn E) rest : qconn E :=
  mkQC rest (qso qc) (qro qc) (qdst qc) (qcw qc) (qsw qc) (qup qc) (qsn qc) (qrn qc) (qgv qc) (qap qc) true.
Definition cn (o : option nat) (n : nat) : nat := match o with None => n | Some _ => 0 end.
Definition qc_upd {E} (qc : qconn E) o n : qconn E :=
  mkQC (qwq qc) (qso qc) (qro qc) (qdst qc) (qcw qc) (qsw qc + cn o n) (qup qc ++ [(o, n)])
    (qsn qc) (qrn qc) (qgv qc + cn o n) (qap qc) (qerr qc).
Definition qc_arr {E} (qc : qconn E) rest o n : qconn E :=
  mkQC (qwq qc) (qso qc) (qro qc) (qdst qc) (qcw qc + cn o n) (qsw qc) rest
    (qsn qc) (qrn qc) (qgv qc) (qap qc + cn o n) (qerr qc).

Definition qs_snd (y : qstr) p' f : qstr :=
  mkQS (qkey y) (qsub y) p' (qsent y ++ [f]) (qgot y) (qph y) (qacc y) (qevs y) (qcws y - fclen f) (qsws y) (qgvs y) (qaps y).
Definition qs_rcv (y : qstr) f r m evs : qstr :=
  mkQS (qkey y) (qsub y) (qsp y) (qsent y) (qgot y ++ [f]) r m evs (qcws y) (qsws y - fclen f) (qgvs y) (qaps y).
Definition qs_upd (y : qstr) n : qstr :=
  mkQS (qkey y) (qsub y) (qsp y) (qsent y) (qgot y) (qph y) (qacc y) (qevs y) (qcws y) (qsws y + n) (qgvs y + n) (qaps y).
Definition qs_arr (y : qstr) n : qstr :=
  mkQS (qkey y) (qsub y) (qsp y) (qsent y) (qgot y) (qph y) (qacc y) (qevs y) (qcws y + n) (qsws y) (qgvs y) (qaps y + n).

(** ** The server's receiver on the request direction *)

Definition qrst {E} (qc : qconn E) : H2Frame.cont_state :=
  match qro qc with Some (sid, _, _) => H2Frame.CExpect sid | None => H2Frame.CNone end.

Definition qnext (ro : option (nat * bool * bytes)) (f : xframe) : option (nat * bool * bytes) * option (bool * bytes) :=
  match xk f with
  | XHead fr eh es _ => if eh then (None, Some (es, fr)) else (Some (xsid f, es, fr), None)
  | XCont fr eh =>
      match ro with
      | Some (sid, es, acc) => if eh then (None, Some (es, acc ++ fr)) else (Some (sid, es, acc ++ fr), None)
      | None => (None, None)
      end
  | XData _ _ _ => (None, None)
  end.

Theorem qnext_rnext {D} (xc : xconn D) f : qnext (ropen xc) f = rnext xc f.
Proof. reflexivity. Qed.

Inductive qres (E : Type) :=
| QOk (ro : option (nat * bool * bytes)) (e : E) (ev : option dev) (blk : option bytes)
| QErr (raw : bytes).
Arguments QOk {E}. Arguments QErr {E}.

Section Bi.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W : nat.

Definition qc0 : qconn E := mkQC [] H2Frame.CNone None qd0 W W [] 0 0 0 0 false.
Definition qs0 (x : key) (g : nat) : qstr := mkQS x g SP0 [] [] RHead m0 [] W W 0 0.

(** The decoding part of a received frame: framing, then the decoder
    for a complete block. *)
Definition qrout (qc : qconn E) (f : xframe) : qres E :=
  match xk f with
  | XData d es _ => QOk None (qdst qc) (Some (DDat es d)) None
  | _ =>
      match qnext (qro qc) f with
      | (ro', None) => QOk ro' (qdst qc) None None
      | (ro', Some (es, raw)) =>
          match qdec (qdst qc) raw with
          | Some (e', fs) => QOk ro' e' (Some (DBlk es fs)) (Some raw)
          | None => QErr raw
          end
      end
  end.

(** ES235: the method of a stream's request: known once the header
    section has been processed and verified. *)
Definition qmeth (y : qstr) : option bytes :=
  match qph y with RHead => None | _ => hmeth p (mhead (qacc y)) end.

Definition qmeth_at (l : list qstr) (x : key) : option bytes :=
  match qfind l x with Some y => qmeth y | None => None end.

(** The message step of a received frame on stream [y]. *)
Definition qmsg (late : bool) (y : qstr) (ev : option dev) : rph * xmsg * list dev :=
  match ev with
  | None => (qph y, qacc y, qevs y)
  | Some v => if late then (RBad, qacc y, qevs y) else let '(r, m) := mev nf (qph y, qacc y) v in (r, m, qevs y ++ [v])
  end.

Definition qlate (b : tst Q) (x : key) : bool := match sstat (core b) x with Some SRst => true | _ => false end.

(** The client sends request frames on a stream the core knows and has
    not reset. *)
Definition qsendable (b : tst Q) (x : key) : bool :=
  match sstat (core b) x with Some SRst | None => false | _ => true end.

Definition qdel (x : key) (late : bool) (ev : option dev) (r : rph) (m : xmsg) : option (key * xmsg * H2Msg.h2req) :=
  if has ev && negb late && isdone r then match req_of p m with Some q => Some (x, m, q) | None => None end else None.

Definition qhd (x : key) (y y' : qstr) : option (key * bytes) :=
  match qph y, qmeth y' with RHead, Some mt => Some (x, mt) | _, _ => None end.

Definition ql0 (e : bev Q) : blbl Q := mkBL e None None None None None None false.

(** ** The request direction's steps *)

Definition qsend (s : bstate Q D E) (k : nat) (f : xframe) : option (bstate Q D E * blbl Q) :=
  match slot_at (fl (bx s)) k, nth_error (bqc s) k with
  | Some sl, Some qc =>
      let x := (k, sgen sl, xsid f) in
      match qfind (bqs s) x with
      | Some y =>
          match cstep (qso qc) f, sauto (qsp y) f with
          | Some st', Some p' =>
              if slive sl && negb (qerr qc) && qsendable (base (fl (bx s))) x &&
                 Nat.leb (fclen f) (qcw qc) && Nat.leb (fclen f) (qcws y) then
                Some (mkB (bx s) (set_nth k (qc_snd qc f st') (bqc s)) (qset (bqs s) x (qs_snd y p' f)),
                      mkBL (BQSend k f) None None (Some (x, f)) None None None false)
              else None
          | _, _ => None
          end
      | None => None
      end
  | _, _ => None
  end.

Definition qrecv (s : bstate Q D E) (k : nat) : option (bstate Q D E * blbl Q) :=
  match slot_at (fl (bx s)) k, nth_error (bqc s) k with
  | Some sl, Some qc =>
      match qwq qc with
      | f :: rest =>
          let x := (k, sgen sl, xsid f) in
          match qfind (bqs s) x, cstep (qrst qc) f with
          | Some y, Some _ =>
              if slive sl && negb (qerr qc) then
                if Nat.leb (fclen f) (qsw qc) && Nat.leb (fclen f) (qsws y) then
                  match qrout qc f with
                  | QOk ro' e' ev blk =>
                      let late := qlate (base (fl (bx s))) x in
                      let '(r, m, evs) := qmsg late y ev in
                      let y' := qs_rcv y f r m evs in
                      Some (mkB (bx s) (set_nth k (qc_rcv qc rest ro' e' f) (bqc s)) (qset (bqs s) x y'),
                            mkBL (BQRecv k) None None (Some (x, f)) blk (qhd x y y') (qdel x late ev r m) false)
                  | QErr raw =>
                      Some (mkB (bx s) (set_nth k (qc_bad qc rest) (bqc s)) (bqs s),
                            mkBL (BQRecv k) None None (Some (x, f)) (Some raw) None None true)
                  end
                else Some (mkB (bx s) (set_nth k (qc_bad qc rest) (bqc s)) (bqs s),
                           mkBL (BQRecv k) None None (Some (x, f)) None None None true)
              else None
          | _, _ => None
          end
      | [] => None
      end
  | _, _ => None
  end.

Definition qupd (s : bstate Q D E) (k : nat) (o : option nat) (n : nat) : option (bstate Q D E * blbl Q) :=
  match slot_at (fl (bx s)) k, nth_error (bqc s) k with
  | Some sl, Some qc =>
      if slive sl && negb (qerr qc) && Nat.ltb 0 n then
        match o with
        | None => Some (mkB (bx s) (set_nth k (qc_upd qc o n) (bqc s)) (bqs s), ql0 (BQUpd k o n))
        | Some sid =>
            match qfind (bqs s) (k, sgen sl, sid) with
            | Some y => Some (mkB (bx s) (set_nth k (qc_upd qc o n) (bqc s)) (qset (bqs s) (k, sgen sl, sid) (qs_upd y n)),
                              ql0 (BQUpd k o n))
            | None => None
            end
        end
      else None
  | _, _ => None
  end.

Definition qarr (s : bstate Q D E) (k : nat) : option (bstate Q D E * blbl Q) :=
  match slot_at (fl (bx s)) k, nth_error (bqc s) k with
  | Some sl, Some qc =>
      if slive sl && negb (qerr qc) then
        match qup qc with
        | (o, n) :: rest =>
            match o with
            | None => Some (mkB (bx s) (set_nth k (qc_arr qc rest o n) (bqc s)) (bqs s), ql0 (BQArr k))
            | Some sid =>
                match qfind (bqs s) (k, sgen sl, sid) with
                | Some y => Some (mkB (bx s) (set_nth k (qc_arr qc rest o n) (bqc s))
                                    (qset (bqs s) (k, sgen sl, sid) (qs_arr y n)), ql0 (BQArr k))
                | None => None
                end
            end
        | [] => None
        end
      else None
  | _, _ => None
  end.

(** ** Response-direction steps, gated by the method context *)

Definition bx_ok (s : bstate Q D E) (e : xev Q) : bool :=
  match e with
  | XSend k f => match slot_at (fl (bx s)) k with Some sl => has (qmeth_at (bqs s) (k, sgen sl, xsid f)) | None => false end
  | XLift (FT (TCore (MEnd k sid)))
      => match slot_at (fl (bx s)) k with Some sl => has (qmeth_at (bqs s) (k, sgen sl, sid)) | None => false end
  | _ => true
  end.

Definition qnew (s : bstate Q D E) (e : xev Q) : list qstr :=
  match e with
  | XLift (FT (TCore (MStart g k))) =>
      match slot_at (fl (bx s)) k, fc_at (fl (bx s)) k with
      | Some sl, Some _ => [qs0 (k, sgen sl, 2 * snext sl + 1) g]
      | _, _ => []
      end
  | _ => []
  end.

Definition qlift (s : bstate Q D E) (e : xev Q) : list (qconn E) :=
  match e with
  | XLift (FT (TCore (MOpen k))) | XLift (FT (TDrop k)) => set_nth k qc0 (bqc s)
  | _ => bqc s
  end.

(** The validated response delivery: the message [ESFrame] delivered,
    checked against the method of its own stream's request. *)
Definition bresp_of (s : bstate Q D E) (l : xlbl Q) : option (key * bytes * xmsg) :=
  match xdel l with
  | Some (x, m) =>
      match qmeth_at (bqs s) x with
      | Some mt => if resp_check p mt m then Some (x, mt, m) else None
      | None => None
      end
  | None => None
  end.

Definition bxstep (s : bstate Q D E) (e : xev Q) : option (bstate Q D E * blbl Q) :=
  if bx_ok s e then
    match xstep lim d0 dec info (bx s) e with
    | Some (x', l) => Some (mkB x' (qlift s e) (bqs s ++ qnew s e), mkBL (BX e) (Some l) (bresp_of s l) None None None None false)
    | None => None
    end
  else None.

Definition bstep (s : bstate Q D E) (e : bev Q) : option (bstate Q D E * blbl Q) :=
  match e with
  | BX e0 => bxstep s e0
  | BQSend k f => qsend s k f
  | BQRecv k => qrecv s k
  | BQUpd k o n => qupd s k o n
  | BQArr k => qarr s k
  end.

Fixpoint brun (s : bstate Q D E) (es : list (bev Q)) : option (bstate Q D E * list (blbl Q)) :=
  match es with
  | [] => Some (s, [])
  | e :: es' =>
      match bstep s e with
      | Some (s1, l) => match brun s1 es' with Some (s2, ls) => Some (s2, l :: ls) | None => None end
      | None => None
      end
  end.

Definition BInit (s : bstate Q D E) : Prop := XInit d0 (bx s) /\ bqc s = map (fun _ => qc0) (xcs (bx s)) /\ bqs s = [].

(** ** ES231: the client's sender *)

(** The client keeps request field blocks contiguous and follows the
    sender automaton; it stays within both windows. *)
Theorem qsend_shape s k f s' l : qsend s k f = Some (s', l) ->
  exists sl qc y st' p', slot_at (fl (bx s)) k = Some sl /\ slive sl = true /\ nth_error (bqc s) k = Some qc /\
    qerr qc = false /\ qfind (bqs s) (k, sgen sl, xsid f) = Some y /\
    H2Frame.cont_step (qso qc) (xwire f) = Some st' /\ sauto (qsp y) f = Some p' /\
    qsendable (base (fl (bx s))) (k, sgen sl, xsid f) = true /\ fclen f <= qcw qc /\ fclen f <= qcws y /\
    s' = mkB (bx s) (set_nth k (qc_snd qc f st') (bqc s)) (qset (bqs s) (k, sgen sl, xsid f) (qs_snd y p' f)) /\
    bqf l = Some ((k, sgen sl, xsid f), f).
Proof.
  unfold qsend. destruct (slot_at (fl (bx s)) k) as [sl|]; [|discriminate].
  destruct (nth_error (bqc s) k) as [qc|]; [|discriminate].
  destruct (qfind (bqs s) _) as [y|] eqn:Y; [|discriminate].
  destruct (cstep (qso qc) f) as [st'|] eqn:C; [|discriminate]. destruct (sauto (qsp y) f) as [p'|] eqn:A; [|discriminate].
  destruct (slive sl) eqn:L; [|discriminate]. destruct (qerr qc) eqn:Er; [discriminate|].
  destruct (qsendable _ _) eqn:Sd; [|discriminate].
  destruct (Nat.leb (fclen f) (qcw qc)) eqn:W1; [|discriminate]. destruct (Nat.leb (fclen f) (qcws y)) eqn:W2; [|discriminate].
  intros H. injection H as <- <-. apply Nat.leb_le in W1, W2.
  exists sl, qc, y, st', p'. rewrite cont_xwire. repeat split; auto.
Qed.

(** While a request field block is open, the client sends only its
    CONTINUATION frames. *)
Theorem qsend_interleave s k f sl qc sid : slot_at (fl (bx s)) k = Some sl -> nth_error (bqc s) k = Some qc ->
  qso qc = H2Frame.CExpect sid -> (forall fr eh, xk f <> XCont fr eh) \/ xsid f <> sid -> qsend s k f = None.
Proof.
  intros S X O N. unfold qsend. rewrite S, X. destruct (qfind _ _); [|reflexivity]. rewrite O. unfold cstep.
  destruct f as [fs [fr eh es pd|fr eh|d es pd]]; cbn; try reflexivity.
  destruct N as [N|N]; [exfalso; exact (N fr eh eq_refl)|]. cbn in N. apply Nat.eqb_neq in N. rewrite N. reflexivity.
Qed.

(** ES234 sender terminal state: after END_STREAM no HEADERS or DATA;
    on a reset stream nothing at all. *)
Theorem qsend_after_end s k f sl y : slot_at (fl (bx s)) k = Some sl -> qfind (bqs s) (k, sgen sl, xsid f) = Some y ->
  (qsp y = SPEnd \/ qsp y = SPBlk true) -> isdata f = true \/ (exists fr eh es pd, xk f = XHead fr eh es pd) ->
  qsend s k f = None.
Proof.
  intros S Y P K. unfold qsend. rewrite S. destruct (nth_error (bqc s) k); [|reflexivity]. rewrite Y.
  destruct (cstep _ _); [|reflexivity].
  replace (sauto (qsp y) f) with (@None sph); [reflexivity|].
  destruct P as [P|P]; rewrite P; destruct f as [sid [fr eh es pd|fr eh|d es pd]]; cbn; try reflexivity.
  destruct K as [K|(? & ? & ? & ? & K)]; discriminate.
Qed.

Theorem qsend_reset s k f sl : slot_at (fl (bx s)) k = Some sl ->
  sstat (core (base (fl (bx s)))) (k, sgen sl, xsid f) = Some SRst -> qsend s k f = None.
Proof.
  intros S R. unfold qsend. rewrite S. destruct (nth_error (bqc s) k) as [qc|]; [|reflexivity].
  destruct (qfind _ _) as [y|]; [|reflexivity]. destruct (cstep _ _); [|reflexivity]. destruct (sauto _ _); [|reflexivity].
  unfold qsendable. rewrite R. rewrite andb_false_r. cbn. reflexivity.
Qed.

(** ** ES232–ES233: the server's receiver *)

Theorem qrecv_shape s k s' l : qrecv s k = Some (s', l) ->
  exists sl qc f rest y st1, slot_at (fl (bx s)) k = Some sl /\ slive sl = true /\ nth_error (bqc s) k = Some qc /\
    qerr qc = false /\ qwq qc = f :: rest /\ qfind (bqs s) (k, sgen sl, xsid f) = Some y /\ cstep (qrst qc) f = Some st1 /\
    bqf l = Some ((k, sgen sl, xsid f), f) /\ bx s' = bx s /\
    ((bqerr l = true /\ bqs s' = bqs s /\ bqc s' = set_nth k (qc_bad qc rest) (bqc s) /\ bqdel l = None /\ bqhead l = None) \/
     (bqerr l = false /\ fclen f <= qsw qc /\ fclen f <= qsws y /\
      exists ro' e' ev blk, qrout qc f = QOk ro' e' ev blk /\
        let late := qlate (base (fl (bx s))) (k, sgen sl, xsid f) in
        let '(r, m, evs) := qmsg late y ev in
        bqc s' = set_nth k (qc_rcv qc rest ro' e' f) (bqc s) /\
        bqs s' = qset (bqs s) (k, sgen sl, xsid f) (qs_rcv y f r m evs) /\ bqblk l = blk /\
        bqhead l = qhd (k, sgen sl, xsid f) y (qs_rcv y f r m evs) /\
        bqdel l = qdel (k, sgen sl, xsid f) late ev r m)).
Proof.
  unfold qrecv. destruct (slot_at (fl (bx s)) k) as [sl|]; [|discriminate].
  destruct (nth_error (bqc s) k) as [qc|]; [|discriminate]. destruct (qwq qc) as [|f rest] eqn:Wq; [discriminate|].
  destruct (qfind (bqs s) _) as [y|] eqn:Y; [|discriminate]. destruct (cstep (qrst qc) f) as [st1|] eqn:C; [|discriminate].
  destruct (slive sl) eqn:L; [|discriminate]. destruct (qerr qc) eqn:Er; [discriminate|]. cbn [negb andb].
  destruct (Nat.leb (fclen f) (qsw qc) && Nat.leb (fclen f) (qsws y)) eqn:Wf.
  2: { intros H; injection H as <- <-; exists sl, qc, f, rest, y, st1; repeat split; auto; left; repeat split; reflexivity. }
  apply andb_true_iff in Wf as (W1 & W2). apply Nat.leb_le in W1, W2.
  destruct (qrout qc f) as [ro' e' ev blk|raw] eqn:Ro.
  2: { intros H; injection H as <- <-; exists sl, qc, f, rest, y, st1; repeat split; auto; left; repeat split; reflexivity. }
  destruct (qmsg _ y ev) as [[r m] evs] eqn:Qm; intros H; injection H as <- <-.
  exists sl, qc, f, rest, y, st1. do 8 (split; [first [reflexivity|assumption]|]). split; [reflexivity|].
  right. split; [reflexivity|]. split; [exact W1|]. split; [exact W2|]. exists ro', e', ev, blk. split; [exact Ro|].
  cbn zeta. rewrite Qm. repeat split; reflexivity.
Qed.

(** ES232: a complete request field block is the concatenation of the
    fragments of a HEADERS frame and the CONTINUATION frames that follow
    it on the connection, all of one stream. *)
Theorem qnext_block ro f st1 es raw : cstep (match ro with Some (sid, _, _) => H2Frame.CExpect sid | None => H2Frame.CNone end) f = Some st1 ->
  snd (qnext ro f) = Some (es, raw) ->
  (exists fr pd, xk f = XHead fr true es pd /\ raw = fr) \/
  (exists fr sid acc, xk f = XCont fr true /\ ro = Some (sid, es, acc) /\ sid = xsid f /\ raw = acc ++ fr).
Proof.
  unfold qnext. destruct (xk f) as [fr eh e pd|fr eh|d e pd] eqn:K; cbn; intros C.
  - destruct eh; [|discriminate]. intros H. injection H as <- <-. left. exists fr, pd. auto.
  - destruct ro as [((sid, e), acc)|]; [|discriminate]. destruct eh; [|discriminate].
    intros H. injection H as <- <-. right. exists fr, sid, acc. split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
    unfold cstep in C. rewrite K in C. destruct (Nat.eqb (xsid f) sid) eqn:Eq; [|discriminate].
    apply Nat.eqb_eq in Eq. symmetry. exact Eq.
  - discriminate.
Qed.

(** ES233: DATA consumes window by its whole payload and contributes its
    content, without padding, to the body. *)
Theorem qrout_data qc f d es pd : xk f = XData d es pd ->
  qrout qc f = QOk None (qdst qc) (Some (DDat es d)) None /\ fclen f = length d + padover pd.
Proof. intros K. unfold qrout. rewrite K. split; [reflexivity|]. rewrite (len3 f). unfold clen, fpad, dcon. rewrite K. reflexivity. Qed.

(** ES235: a request is delivered exactly when its reassembly completes
    and [H2Msg.accept] accepts it. *)
Theorem qdel_iff x late ev r m x' m' q : qdel x late ev r m = Some (x', m', q) <->
  x' = x /\ m' = m /\ has ev = true /\ late = false /\ r = RDone /\ req_of p m = Some q.
Proof.
  unfold qdel. destruct (has ev) eqn:H, late, r; cbn; try (split; [intros E0; discriminate E0|intros (_ & _ & A & B & C & _); discriminate]).
  destruct (req_of p m) as [q'|] eqn:R.
  - split; [intros E0; injection E0 as <- <- <-; repeat split; auto|intros (-> & -> & _ & _ & _ & E0); injection E0 as ->; reflexivity].
  - split; [intros E0; discriminate E0|intros (_ & _ & _ & _ & _ & E0); congruence].
Qed.

(** The method verified on a step is the method of the request header
    section just decoded. *)
Theorem qhd_meth x y y' mt : qhd x y y' = Some (x, mt) -> qph y = RHead /\ qmeth y' = Some mt.
Proof. unfold qhd. destruct (qph y), (qmeth y') as [m|]; try discriminate. intros H. injection H as ->. auto. Qed.

End Bi.
