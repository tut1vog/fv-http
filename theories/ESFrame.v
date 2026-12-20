(** * ES211–ES218: HTTP/2 frame-level execution and message reassembly

    ES-VI-D1.  [xstate] puts a frame layer on top of the flow-control
    model [ESFlow] (ES-VI-C), in the server-to-client direction: the
    server sends a response as HEADERS, CONTINUATION and DATA frames and
    the client reassembles field blocks and messages.

    ES211 frames.  [xframe] is an abstract HTTP/2 frame: stream identity
    [xsid] and a kind ([XHead], [XCont], [XData]) with its END_HEADERS and
    END_STREAM flags and optional padding.  [xwire] encodes it as an
    [H2Wire.frame] (type, flag bits, stream identifier, payload with the
    Pad Length octet and zero padding).  Three lengths are kept apart:
    the frame payload length [plen], the flow-controlled length [fclen]
    (the whole payload of DATA, padding included; zero for other frames)
    and the message content length [clen] (DATA content without padding);
    [len3] relates them.

    ES212 two lifecycles.  The sender's lifecycle of a stream is [ssp], an
    automaton [sauto] over the frames it sent ([SP0]: between messages
    parts, [SPBlk es]: inside a field block whose HEADERS carried
    END_STREAM = es, [SPEnd]: END_STREAM done).  The receiver's lifecycle
    is the same automaton over the frames it received ([got]); the two
    are not assumed equal, they differ by the frames in flight.  For
    HEADERS and DATA, [sauto] agrees with [H2State.send_step] of a server
    ([sauto_h2state]).

    ES213, ES214 field blocks.  The connection keeps one sender-side and
    one receiver-side field-block state, each an [H2Frame.cont_state],
    advanced by [H2Frame.cont_step] on the encoded frame: while a block is
    open only CONTINUATION frames of its stream may follow (RFC 9113
    §4.3, §6.10).  The receiver accumulates fragments in [ropen] and hands
    the complete block to an abstract decoder [dec] with a
    connection-level state [rdec] (HPACK is not unfolded): every complete
    block is decoded, whatever the state of its stream, so the decoder
    state stays in step with the sender's; a decoding failure is a
    connection error ([TDrop]).

    ES215 DATA.  A DATA frame is flow controlled by its whole payload
    ([FSend], [FRecv] of [ESFlow] with [plen]); only its content goes into
    the message body.

    ES216 END_HEADERS and END_STREAM are separate: a HEADERS frame with
    END_STREAM and without END_HEADERS ends the stream only when the last
    CONTINUATION arrives ([SPBlk true]).

    ES217 message order.  The receiver's message phase [rph]: [RHead]
    (interim 1xx field blocks may arrive, as decided by the abstract
    classifier [info]), [RBody] (after the final field block), [RDone]
    (after END_STREAM), [RBad] (malformed or reset).  Trailers need
    END_STREAM and no pseudo-header ([H2Msg.is_pseudo]); DATA before the
    final field block, an interim block with END_STREAM or a trailer
    block without END_STREAM is malformed: the client resets the stream
    ([TRstLocal]), RFC 9113 §8.1.1.  A message is delivered ([xdel]) only
    on the step that makes the phase [RDone].

    ES218 resets and closing.  Frames of a stream the client reset arrive
    late: DATA still counts against the windows ([FRecv], [TLate]) and
    field blocks are still decoded, but nothing is delivered and the phase
    becomes [RBad].  A RST_STREAM or GOAWAY from the server ([TRstRemote],
    [TGoaway]) may not interrupt a field block.  A connection drop
    ([TDrop]) or a new connection ([MOpen]) clears the connection's frame
    state.

    The client's own frames (requests, WINDOW_UPDATE, SETTINGS) are not
    framed here; [XLift] passes the [ESFlow] events other than DATA and
    responses through.  Not modelled: HPACK encoding, PUSH_PROMISE,
    priorities, frame size limits, retries. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require Spec H2Wire H2Frame H2State H2Msg.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxTerm ESFlow.
Import ListNotations.

Definition field : Type := Spec.field.

(** ** ES211: frames and lengths *)

Inductive xkind :=
| XHead (frag : bytes) (eh es : bool) (pad : option byte)
| XCont (frag : bytes) (eh : bool)
| XData (d : bytes) (es : bool) (pad : option byte).

Record xframe := mkXF { xsid : nat; xk : xkind }.

Definition b2n (b : bool) (v : nat) : nat := if b then v else 0.
Definition padded (p : option byte) : bool := match p with Some _ => true | None => false end.
Definition padb (p : option byte) (body : bytes) : bytes :=
  match p with None => body | Some n => n :: body ++ repeat Byte.x00 (bnat n) end.
Definition padover (p : option byte) : nat := match p with None => 0 | Some n => S (bnat n) end.

Definition xtype (f : xframe) : nat :=
  match xk f with XHead _ _ _ _ => H2Wire.FT_HEADERS | XCont _ _ => H2Wire.FT_CONTINUATION | XData _ _ _ => H2Wire.FT_DATA end.

Definition xflags (f : xframe) : nat :=
  match xk f with
  | XHead _ eh es p => b2n es 1 + b2n eh 4 + b2n (padded p) 8
  | XCont _ eh => b2n eh 4
  | XData _ es p => b2n es 1 + b2n (padded p) 8
  end.

Definition xpayload (f : xframe) : bytes :=
  match xk f with XHead fr _ _ p => padb p fr | XCont fr _ => fr | XData d _ p => padb p d end.

Definition xwire (f : xframe) : H2Wire.frame := H2Wire.mkFrame (xtype f) (xflags f) (xsid f) (xpayload f).

Definition xes (f : xframe) : bool := match xk f with XHead _ _ es _ | XData _ es _ => es | XCont _ _ => false end.
Definition xeh (f : xframe) : bool := match xk f with XHead _ eh _ _ | XCont _ eh => eh | XData _ _ _ => false end.
Definition isdata (f : xframe) : bool := match xk f with XData _ _ _ => true | _ => false end.
Definition frag (f : xframe) : bytes := match xk f with XHead fr _ _ _ | XCont fr _ => fr | XData _ _ _ => [] end.
Definition dcon (f : xframe) : bytes := match xk f with XData d _ _ => d | _ => [] end.

Definition plen (f : xframe) : nat := length (xpayload f).
Definition fclen (f : xframe) : nat := if isdata f then plen f else 0.
Definition clen (f : xframe) : nat := length (dcon f).
Definition fpad (f : xframe) : nat := match xk f with XData _ _ p => padover p | _ => 0 end.

Lemma padb_length p u : length (padb p u) = length u + padover p.
Proof. destruct p as [n|]; cbn; [rewrite length_app, repeat_length; lia|lia]. Qed.

(** The three lengths of a frame. *)
Theorem len3 f : fclen f = clen f + fpad f.
Proof. destruct f as [sid [fr eh es p|fr eh|d es p]]; unfold fclen, clen, fpad, plen; cbn; [lia|lia|apply padb_length]. Qed.

Theorem len3_data f : isdata f = true -> plen f = fclen f /\ plen f = clen f + fpad f.
Proof. intros H. pose proof (len3 f) as E. unfold fclen in *. rewrite H in *. split; [reflexivity|exact E]. Qed.

Lemma flag_bits a b c :
  H2Wire.has_flag (b2n a 1 + b2n b 4 + b2n c 8) H2Wire.FL_END_STREAM = a /\
  H2Wire.has_flag (b2n a 1 + b2n b 4 + b2n c 8) H2Wire.FL_END_HEADERS = b /\
  H2Wire.has_flag (b2n a 1 + b2n b 4 + b2n c 8) H2Wire.FL_PADDED = c /\
  H2Wire.has_flag (b2n a 1 + b2n b 4 + b2n c 8) H2Wire.FL_PRIORITY = false.
Proof. destruct a, b, c; vm_compute; auto. Qed.

Lemma flag_bits_d a c :
  H2Wire.has_flag (b2n a 1 + b2n c 8) H2Wire.FL_END_STREAM = a /\
  H2Wire.has_flag (b2n a 1 + b2n c 8) H2Wire.FL_END_HEADERS = false /\
  H2Wire.has_flag (b2n a 1 + b2n c 8) H2Wire.FL_PADDED = c /\
  H2Wire.has_flag (b2n a 1 + b2n c 8) H2Wire.FL_PRIORITY = false.
Proof. destruct a, c; vm_compute; auto. Qed.

Lemma flag_bits_c b :
  H2Wire.has_flag (b2n b 4) H2Wire.FL_END_STREAM = false /\
  H2Wire.has_flag (b2n b 4) H2Wire.FL_END_HEADERS = b /\
  H2Wire.has_flag (b2n b 4) H2Wire.FL_PADDED = false /\
  H2Wire.has_flag (b2n b 4) H2Wire.FL_PRIORITY = false.
Proof. destruct b; vm_compute; auto. Qed.

(** The encoding carries the flags. *)
Theorem xwire_es f : H2State.ends_stream (xwire f) = xes f.
Proof.
  destruct f as [sid [fr eh es p|fr eh|d es p]]; unfold H2State.ends_stream, xwire, xes, xflags, xtype; cbn.
  - destruct (flag_bits es eh (padded p)) as (A & _). exact A.
  - reflexivity.
  - destruct (flag_bits_d es (padded p)) as (A & _). exact A.
Qed.

Theorem xwire_eh f : isdata f = false -> H2Wire.has_flag (H2Wire.f_flags (xwire f)) H2Wire.FL_END_HEADERS = xeh f.
Proof.
  destruct f as [sid [fr eh es p|fr eh|d es p]]; cbn; try discriminate; intros _.
  - destruct (flag_bits es eh (padded p)) as (_ & A & _). exact A.
  - destruct (flag_bits_c eh) as (_ & A & _). exact A.
Qed.

(** Padding is removed by [H2Wire.strip_pad], with or without checking
    that it is zero. *)
Lemma take_app (u v : bytes) : H2Wire.take (length u) (u ++ v) = Some (u, v).
Proof. induction u as [|b u IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma all_zero_repeat n : H2Wire.all_zero (repeat Byte.x00 n) = true.
Proof. induction n as [|n IH]; cbn; [reflexivity|exact IH]. Qed.

Theorem strip_xwire v f : isdata f = true -> H2Wire.strip_pad v (H2Wire.has_flag (xflags f) H2Wire.FL_PADDED) (xpayload f) = Some (dcon f).
Proof.
  destruct f as [sid [fr eh es p|fr eh|d es p]]; unfold isdata; cbn [xk]; try discriminate; intros _.
  unfold xflags, xpayload, dcon; cbn [xk].
  destruct (flag_bits_d es (padded p)) as (_ & _ & P & _). rewrite P.
  destruct p as [n|]; [|reflexivity]. unfold H2Wire.strip_pad, padb, padded.
  rewrite length_app, repeat_length.
  replace (length d + bnat n <? bnat n) with false by (symmetry; apply Nat.ltb_ge; lia).
  replace (length d + bnat n - bnat n) with (length d) by lia. rewrite take_app.
  rewrite all_zero_repeat. destruct v; reflexivity.
Qed.

Theorem strip_headers_xwire v f : isdata f = false ->
  H2Wire.strip_headers v (xflags f) (xpayload f) = Some (frag f).
Proof.
  destruct f as [sid [fr eh es p|fr eh|d es p]]; unfold isdata; cbn [xk]; try discriminate; intros _;
    unfold H2Wire.strip_headers, xflags, xpayload, frag; cbn [xk].
  - destruct (flag_bits es eh (padded p)) as (_ & _ & P & R). rewrite P, R. unfold H2Wire.strip_prio.
    destruct p as [n|]; [|reflexivity]. unfold H2Wire.strip_pad, padb, padded.
    rewrite length_app, repeat_length.
    replace (length fr + bnat n <? bnat n) with false by (symmetry; apply Nat.ltb_ge; lia).
    replace (length fr + bnat n - bnat n) with (length fr) by lia. rewrite take_app.
    rewrite all_zero_repeat. destruct v; reflexivity.
  - destruct (flag_bits_c eh) as (_ & _ & P & R). rewrite P, R. reflexivity.
Qed.

(** ** ES214: connection-level field-block state

    [cstep] is [H2Frame.cont_step] on encoded frames ([cont_xwire]). *)
Definition cstep (st : H2Frame.cont_state) (f : xframe) : option H2Frame.cont_state :=
  match st, xk f with
  | H2Frame.CNone, XCont _ _ => None
  | H2Frame.CNone, XHead _ false _ _ => Some (H2Frame.CExpect (xsid f))
  | H2Frame.CNone, _ => Some H2Frame.CNone
  | H2Frame.CExpect s, XCont _ eh => if Nat.eqb (xsid f) s then Some (if eh then H2Frame.CNone else H2Frame.CExpect s) else None
  | H2Frame.CExpect _, _ => None
  end.

Theorem cont_xwire st f : H2Frame.cont_step st (xwire f) = cstep st f.
Proof.
  destruct f as [sid [fr eh es p|fr eh|d es p]]; destruct st as [|s];
    unfold H2Frame.cont_step, H2Frame.opens_block, cstep, xwire, xtype, xflags; cbn [xk xsid H2Wire.f_type H2Wire.f_flags H2Wire.f_sid].
  - destruct (flag_bits es eh (padded p)) as (_ & A & _). rewrite A. destruct eh; reflexivity.
  - reflexivity.
  - reflexivity.
  - destruct (flag_bits_c eh) as (_ & A & _). cbn. rewrite A.
    destruct (Nat.eqb sid s), eh; reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Fixpoint cscan (st : H2Frame.cont_state) (fs : list xframe) : option H2Frame.cont_state :=
  match fs with
  | [] => Some st
  | f :: fs' => match cstep st f with Some st' => cscan st' fs' | None => None end
  end.

Lemma cscan_app st fs1 fs2 : cscan st (fs1 ++ fs2) = match cscan st fs1 with Some st' => cscan st' fs2 | None => None end.
Proof.
  revert st. induction fs1 as [|f fs1 IH]; intros st; cbn; [reflexivity|].
  destruct (cstep st f); [apply IH|reflexivity].
Qed.

(** ** ES212: the per-stream framing automaton *)

Inductive sph := SP0 | SPBlk (es : bool) | SPEnd.

Definition sauto (p : sph) (f : xframe) : option sph :=
  match p, xk f with
  | SP0, XHead _ eh es _ => Some (if eh then (if es then SPEnd else SP0) else SPBlk es)
  | SP0, XData _ es _ => Some (if es then SPEnd else SP0)
  | SPBlk es, XCont _ eh => Some (if eh then (if es then SPEnd else SP0) else SPBlk es)
  | _, _ => None
  end.

Fixpoint sfold (p : sph) (fs : list xframe) : option sph :=
  match fs with
  | [] => Some p
  | f :: fs' => match sauto p f with Some p' => sfold p' fs' | None => None end
  end.

Lemma sfold_app p fs1 fs2 : sfold p (fs1 ++ fs2) = match sfold p fs1 with Some p' => sfold p' fs2 | None => None end.
Proof.
  revert p. induction fs1 as [|f fs1 IH]; intros p; cbn; [reflexivity|].
  destruct (sauto p f); [apply IH|reflexivity].
Qed.

Lemma sfold_end fs p : sfold SPEnd fs = Some p -> fs = [] /\ p = SPEnd.
Proof. destruct fs as [|f fs]; cbn; [intros H; injection H as <-; auto|]. destruct (xk f); discriminate. Qed.

(** Sender's view in [H2State]: a server's stream is half-closed (remote)
    until END_STREAM is sent, closed after. *)
Definition h2s (p : sph) : H2State.sstate :=
  match p with SP0 | SPBlk false => H2State.StHCRemote | SPBlk true | SPEnd => H2State.StClosed end.

Theorem sauto_h2state p f p' : isdata f = true \/ (exists fr eh es pd, xk f = XHead fr eh es pd) ->
  sauto p f = Some p' -> H2State.send_step H2State.RServer (h2s p) (xwire f) = H2State.StepTo (h2s p').
Proof.
  intros K. destruct p as [|b|]; destruct f as [sid [fr eh es pd|fr eh|d es pd]]; cbn; try discriminate;
    try (destruct K as [K|(? & ? & ? & ? & K)]; discriminate).
  - intros H. injection H as <-. unfold H2State.send_step, H2State.send_step_core. cbn [xwire H2Wire.f_type xtype xk].
    pose proof (xwire_es (mkXF sid (XHead fr eh es pd))) as E. cbn in E. unfold xwire, xtype in E. cbn in E. rewrite E.
    destruct eh, es; reflexivity.
  - intros H. injection H as <-. unfold H2State.send_step, H2State.send_step_core. cbn [xwire H2Wire.f_type xtype xk].
    pose proof (xwire_es (mkXF sid (XData d es pd))) as E. cbn in E. unfold xwire, xtype in E. cbn in E. rewrite E.
    destruct es; reflexivity.
Qed.

(** Once the sender's stream is closed, [H2State] forbids HEADERS and
    DATA, as [sauto] does. *)
Theorem h2state_closed_forbids f : isdata f = true \/ (exists fr eh es pd, xk f = XHead fr eh es pd) ->
  H2State.send_step H2State.RServer H2State.StClosed (xwire f) = H2State.StepForbidden /\ sauto SPEnd f = None.
Proof.
  intros K. destruct f as [sid [fr eh es p|fr eh|d es p]]; [split; reflexivity| |split; reflexivity].
  destruct K as [K|(? & ? & ? & ? & K)]; discriminate.
Qed.

(** The gap ES221 removed from [H2State]: a HEADERS frame with
    END_STREAM and without END_HEADERS closes the stream there, and the
    old table, kept as [H2State.send_step_core], then forbids the
    CONTINUATION frames that RFC 9113 §6.10 requires to finish the field
    block.  [sauto] lets them through, and so does the corrected
    [H2State.send_step]. *)
Theorem h2state_cont_gap sid fr eh :
  H2State.send_step_core H2State.RServer (h2s (SPBlk true)) (xwire (mkXF sid (XCont fr eh))) = H2State.StepForbidden /\
  sauto (SPBlk true) (mkXF sid (XCont fr eh)) = Some (if eh then SPEnd else SPBlk true) /\
  H2State.send_step H2State.RServer (h2s (SPBlk true)) (xwire (mkXF sid (XCont fr eh))) =
    H2State.StepTo (h2s (if eh then SPEnd else SPBlk true)).
Proof. destruct eh; repeat split; reflexivity. Qed.

(** ES221: after the correction, every step of [sauto] (HEADERS,
    CONTINUATION and DATA) is a step of [H2State.send_step]. *)
Theorem sauto_h2state_all p f p' :
  sauto p f = Some p' -> H2State.send_step H2State.RServer (h2s p) (xwire f) = H2State.StepTo (h2s p').
Proof.
  intros H. destruct f as [sid [fr eh es pd|fr eh|d es pd]] eqn:F.
  - rewrite <- F in H. rewrite <- F. assert (K : isdata f = true \/ exists fr eh es pd, xk f = XHead fr eh es pd)
      by (right; subst f; do 4 eexists; reflexivity). exact (sauto_h2state p f p' K H).
  - destruct p as [|b|]; cbn in H; try discriminate. injection H as <-.
    unfold H2State.send_step. cbn [xwire H2Wire.f_type xtype xk]. destruct b, eh; reflexivity.
  - rewrite <- F in H. rewrite <- F. assert (K : isdata f = true \/ exists fr eh es pd, xk f = XHead fr eh es pd)
      by (left; subst f; reflexivity). exact (sauto_h2state p f p' K H).
Qed.

(** ** ES217: messages *)

Inductive hk := HInterim | HFinal | HTrailer.
Inductive piece := PHead (h : hk) (fs : list field) | PBody (d : bytes).
Inductive rph := RHead | RBody | RDone | RBad.

Record xmsg := mkXM { minfo : list (list field); mhead : list field; mbody : bytes; mtrail : list field }.
Definition m0 : xmsg := mkXM [] [] [] [].
Definition add_info (m : xmsg) fs := mkXM (minfo m ++ [fs]) (mhead m) (mbody m) (mtrail m).
Definition set_head (m : xmsg) fs := mkXM (minfo m) fs (mbody m) (mtrail m).
Definition add_body (m : xmsg) d := mkXM (minfo m) (mhead m) (mbody m ++ d) (mtrail m).
Definition set_trail (m : xmsg) fs := mkXM (minfo m) (mhead m) (mbody m) fs.

Record xstr := mkXS { xkey : key; ssp : sph; sent : list xframe; got : list xframe; rp : rph; racc : xmsg }.
Definition xs0 (x : key) : xstr := mkXS x SP0 [] [] RHead m0.

Record xconn (D : Type) := mkXC { wq : list xframe; sopen : H2Frame.cont_state; ropen : option (nat * bool * bytes); rdec : D }.
Arguments mkXC {D}. Arguments wq {D}. Arguments sopen {D}. Arguments ropen {D}. Arguments rdec {D}.

Record xstate (Q D : Type) := mkXst { fl : fstate Q piece; xcs : list (xconn D); xss : list xstr }.
Arguments mkXst {Q D}. Arguments fl {Q D}. Arguments xcs {Q D}. Arguments xss {Q D}.

Inductive xev (Q : Type) := XLift (e : fev Q piece) | XSend (k : nat) (f : xframe) | XRecv (k : nat).
Arguments XLift {Q}. Arguments XSend {Q}. Arguments XRecv {Q}.

(** Labels: the [ESFlow] labels of the step, the frame sent or received,
    the field block handed to the decoder, the message delivered, whether
    the stream was found malformed, whether the connection failed. *)
Record xlbl (Q : Type) := mkXL { xlev : xev Q; xflow : list (flbl Q piece); xfo : option (key * xframe);
  xblk : option bytes; xdel : option (key * xmsg); xmal : bool; xcerr : bool }.
Arguments mkXL {Q}. Arguments xlev {Q}. Arguments xflow {Q}. Arguments xfo {Q}. Arguments xblk {Q}.
Arguments xdel {Q}. Arguments xmal {Q}. Arguments xcerr {Q}.

Definition toflow (f : xframe) : ESFlow.frame piece := mkF (xsid f) (Z.of_nat (plen f)) (PBody (dcon f)) (xes f).

Definition xfind (l : list xstr) (x : key) : option xstr := find (fun y => keyeq (xkey y) x) l.
Definition xset (l : list xstr) (x : key) (y' : xstr) : list xstr := map (fun y => if keyeq (xkey y) x then y' else y) l.

Definition is_cnone (st : H2Frame.cont_state) : bool := match st with H2Frame.CNone => true | _ => false end.

Definition rst {D} (xc : xconn D) : H2Frame.cont_state :=
  match ropen xc with Some (sid, _, _) => H2Frame.CExpect sid | None => H2Frame.CNone end.

Section Frame.
Context {Q D : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.

Definition xc0 : xconn D := mkXC [] H2Frame.CNone None d0.

(** ** Lifted events *)

Definition lift_ok (s : xstate Q D) (e : fev Q piece) : bool :=
  match e with
  | FT (TCore (MResp _ _ _ _)) => false
  | FT (TRstRemote k sid _) =>
      match nth_error (xcs s) k with
      | Some xc => negb (existsb (fun f => Nat.eqb (xsid f) sid) (wq xc)) && is_cnone (sopen xc)
      | None => true
      end
  | FT (TGoaway k L) =>
      match nth_error (xcs s) k with
      | Some xc => forallb (fun f => Nat.leb (xsid f) L) (wq xc) && is_cnone (sopen xc)
      | None => true
      end
  | FT _ => true
  | FSend _ _ _ _ _ | FRecv _ => false
  | _ => true
  end.

Definition lift_xcs (s : xstate Q D) (e : fev Q piece) : list (xconn D) :=
  match e with
  | FT (TCore (MOpen k)) | FT (TDrop k) => set_nth k xc0 (xcs s)
  | _ => xcs s
  end.

Definition xnew (s : xstate Q D) (e : fev Q piece) : list xstr :=
  match e with
  | FT (TCore (MStart _ k)) =>
      match slot_at (fl s) k, fc_at (fl s) k with
      | Some sl, Some _ => [xs0 (k, sgen sl, 2 * snext sl + 1)]
      | _, _ => []
      end
  | _ => []
  end.

(** ** Sending *)

Definition send_fes (k : nat) (f : xframe) : list (fev Q piece) :=
  if isdata f then [FSend k (xsid f) (Z.of_nat (plen f)) (PBody (dcon f)) (xes f)] else [].

Definition xsend (s : xstate Q D) (k : nat) (f : xframe) : option (xstate Q D * xlbl Q) :=
  match slot_at (fl s) k, nth_error (xcs s) k with
  | Some sl, Some xc =>
      let x := (k, sgen sl, xsid f) in
      match xfind (xss s) x, H2Frame.cont_step (sopen xc) (xwire f) with
      | Some y, Some st' =>
          match sauto (ssp y) f with
          | Some p' =>
              if slive sl && sendable (base (fl s)) x then
                match frun lim (fl s) (send_fes k f) with
                | Some (fl', ls) =>
                    Some (mkXst fl' (set_nth k (mkXC (wq xc ++ [f]) st' (ropen xc) (rdec xc)) (xcs s))
                            (xset (xss s) x (mkXS (xkey y) p' (sent y ++ [f]) (got y) (rp y) (racc y))),
                          mkXL (XSend k f) ls (Some (x, f)) None None false false)
                | None => None
                end
              else None
          | None => None
          end
      | _, _ => None
      end
  | _, _ => None
  end.

(** ** Receiving *)

Definition is_late (b : tst Q) (x : key) : bool := match why_of b x with Some RLocal => true | _ => false end.

(** The receiver's field-block state after a frame, and the block it
    completes, with the END_STREAM flag of its HEADERS. *)
Definition rnext (xc : xconn D) (f : xframe) : option (nat * bool * bytes) * option (bool * bytes) :=
  match xk f with
  | XHead fr eh es _ => if eh then (None, Some (es, fr)) else (Some (xsid f, es, fr), None)
  | XCont fr eh =>
      match ropen xc with
      | Some (sid, es, acc) => if eh then (None, Some (es, acc ++ fr)) else (Some (sid, es, acc ++ fr), None)
      | None => (None, None)
      end
  | XData _ _ _ => (None, None)
  end.

(** A complete field block, decoded to [fs], on a stream that was not
    reset by the client. *)
Definition on_block (k sid : nat) (y : xstr) (es : bool) (fs : list field) : list (fev Q piece) * rph * xmsg * bool * bool :=
  let bad := ([FT (TRstLocal k sid)], RBad, racc y, false, true) in
  match rp y with
  | RHead =>
      if info fs then
        if es then bad
        else ([FT (TCore (MResp k sid (PHead HInterim fs) false))], RHead, add_info (racc y) fs, false, false)
      else ([FT (TCore (MResp k sid (PHead HFinal fs) es))], (if es then RDone else RBody), set_head (racc y) fs, es, false)
  | RBody =>
      if es && negb (existsb (fun p => H2Msg.is_pseudo (fst p)) fs)
      then ([FT (TCore (MResp k sid (PHead HTrailer fs) true))], RDone, set_trail (racc y) fs, true, false)
      else bad
  | _ => bad
  end.

Definition on_data (k sid : nat) (y : xstr) (d : bytes) (es : bool) : list (fev Q piece) * rph * xmsg * bool * bool :=
  match rp y with
  | RBody => ([FRecv k], (if es then RDone else RBody), add_body (racc y) d, es, false)
  | _ => ([FT (TRstLocal k sid); FRecv k], RBad, racc y, false, true)
  end.

Inductive rres :=
| ROk (fes : list (fev Q piece)) (ro : option (nat * bool * bytes)) (dd : D) (r : rph) (m : xmsg) (dl ml : bool) (blk : option bytes)
| RErr (raw : bytes).

Definition rout (late : bool) (k : nat) (xc : xconn D) (y : xstr) (f : xframe) : rres :=
  match xk f with
  | XData d es _ =>
      if late then ROk [FRecv k] None (rdec xc) RBad (racc y) false false None
      else let '(fes, r', m', dl, ml) := on_data k (xsid f) y d es in ROk fes None (rdec xc) r' m' dl ml None
  | _ =>
      match rnext xc f with
      | (ro', None) => ROk [] ro' (rdec xc) (rp y) (racc y) false false None
      | (ro', Some (es, raw)) =>
          match dec (rdec xc) raw with
          | None => RErr raw
          | Some (d', fs) =>
              if late then ROk [] ro' d' RBad (racc y) false false (Some raw)
              else let '(fes, r', m', dl, ml) := on_block k (xsid f) y es fs in ROk fes ro' d' r' m' dl ml (Some raw)
          end
      end
  end.

Definition xrecv (s : xstate Q D) (k : nat) : option (xstate Q D * xlbl Q) :=
  match slot_at (fl s) k, nth_error (xcs s) k with
  | Some sl, Some xc =>
      match wq xc with
      | f :: rest =>
          let x := (k, sgen sl, xsid f) in
          match xfind (xss s) x, H2Frame.cont_step (rst xc) (xwire f) with
          | Some y, Some _ =>
              if slive sl then
                match rout (is_late (base (fl s)) x) k xc y f with
                | ROk fes ro' d' r' m' dl ml blk =>
                    match frun lim (fl s) fes with
                    | Some (fl', ls) =>
                        Some (mkXst fl' (set_nth k (mkXC rest (sopen xc) ro' d') (xcs s))
                                (xset (xss s) x (mkXS (xkey y) (ssp y) (sent y) (got y ++ [f]) r' m')),
                              mkXL (XRecv k) ls (Some (x, f)) blk (if dl then Some (x, m') else None) ml false)
                    | None => None
                    end
                | RErr raw =>
                    match frun lim (fl s) [FT (TDrop k)] with
                    | Some (fl', ls) =>
                        Some (mkXst fl' (set_nth k xc0 (xcs s)) (xss s), mkXL (XRecv k) ls (Some (x, f)) (Some raw) None false true)
                    | None => None
                    end
                end
              else None
          | _, _ => None
          end
      | [] => None
      end
  | _, _ => None
  end.

(** ** The step *)

Definition xstep (s : xstate Q D) (e : xev Q) : option (xstate Q D * xlbl Q) :=
  match e with
  | XLift e0 =>
      if lift_ok s e0 then
        match fstep lim (fl s) e0 with
        | Some (fl', l) => Some (mkXst fl' (lift_xcs s e0) (xss s ++ xnew s e0), mkXL e [l] None None None false false)
        | None => None
        end
      else None
  | XSend k f => xsend s k f
  | XRecv k => xrecv s k
  end.

Definition XInit (s : xstate Q D) : Prop := FInit (fl s) /\ xcs s = map (fun _ => xc0) (fcs (fl s)) /\ xss s = [].

Fixpoint xrun (s : xstate Q D) (es : list (xev Q)) : option (xstate Q D * list (xlbl Q)) :=
  match es with
  | [] => Some (s, [])
  | e :: es' =>
      match xstep s e with
      | Some (s1, l) => match xrun s1 es' with Some (s2, ls) => Some (s2, l :: ls) | None => None end
      | None => None
      end
  end.

(** ** ES220 (part): every frame step is a run of [ESFlow] *)

Lemma fstep_flev (s : fstate Q piece) e s' l : fstep lim s e = Some (s', l) -> flev l = e.
Proof.
  intros H. destruct e as [e0|k sid n r fin|k|k u|k sid u|k v|k]; cbn -[tstep] in H.
  - destruct (ft_ok s e0); [|discriminate]. destruct (tstep _ _ _) as [(?, ?)|]; [|discriminate]. injection H as _ <-. reflexivity.
  - destruct (slot_at s k); [|discriminate]. destruct (fc_at s k); [|discriminate]. destruct (wfind _ _); [|discriminate].
    destruct (_ && _); [|discriminate]. injection H as _ <-. reflexivity.
  - destruct (slot_at s k); [|discriminate]. destruct (fc_at s k); [|discriminate]. destruct (dq _) as [|? ?]; [discriminate|].
    destruct (tstep _ _ _) as [(?, ?)|]; [|discriminate]. injection H as _ <-. reflexivity.
  - destruct (slot_at s k); [|discriminate]. destruct (fc_at s k); [|discriminate]. destruct (_ && _); [|discriminate].
    injection H as _ <-. reflexivity.
  - destruct (slot_at s k); [|discriminate]. destruct (fc_at s k); [|discriminate]. destruct (wfind _ _); [|discriminate].
    destruct (_ && _); [|discriminate]. injection H as _ <-. reflexivity.
  - destruct (slot_at s k); [|discriminate]. destruct (fc_at s k); [|discriminate]. destruct (_ && _); [|discriminate].
    injection H as _ <-. reflexivity.
  - destruct (slot_at s k); [|discriminate]. destruct (fc_at s k); [|discriminate]. destruct (slive _); [|discriminate].
    destruct (uq _) as [|[u|sid u|d] rest]; try discriminate.
    + destruct (Z.leb _ _); [|discriminate]. injection H as _ <-. reflexivity.
    + destruct (wfind _ _); [|discriminate]. destruct (Z.leb _ _); [|discriminate]. injection H as _ <-. reflexivity.
    + destruct (_ && _); [|discriminate]. injection H as _ <-. reflexivity.
Qed.

Lemma frun_flev (s : fstate Q piece) es s' ls : frun lim s es = Some (s', ls) -> map flev ls = es.
Proof.
  revert s ls. induction es as [|e es IH]; cbn -[fstep]; intros s ls H.
  - injection H as _ <-. reflexivity.
  - destruct (fstep lim s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (frun lim s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as -> <-.
    cbn. rewrite (fstep_flev _ _ _ _ E), (IH _ _ F). reflexivity.
Qed.

Lemma frun_app (s : fstate Q piece) es1 es2 s1 ls1 s2 ls2 :
  frun lim s es1 = Some (s1, ls1) -> frun lim s1 es2 = Some (s2, ls2) -> frun lim s (es1 ++ es2) = Some (s2, ls1 ++ ls2).
Proof.
  revert s ls1. induction es1 as [|e es1 IH]; cbn -[fstep]; intros s ls1 H1 H2.
  - injection H1 as <- <-. exact H2.
  - destruct (fstep lim s e) as [(s0, l)|]; [|discriminate].
    destruct (frun lim s0 es1) as [(s3, ls3)|] eqn:F; [|discriminate]. injection H1 as <- <-.
    rewrite (IH s0 ls3 F H2). reflexivity.
Qed.

Theorem xstep_flow s e s' l : xstep s e = Some (s', l) -> frun lim (fl s) (map flev (xflow l)) = Some (fl s', xflow l).
Proof.
  intros H. destruct e as [e0|k f|k]; cbn -[fstep frun] in H.
  - destruct (lift_ok s e0); [|discriminate]. destruct (fstep lim (fl s) e0) as [(f', l0)|] eqn:E; [|discriminate].
    injection H as <- <-. cbn -[fstep]. rewrite (fstep_flev _ _ _ _ E), E. reflexivity.
  - unfold xsend in H. destruct (slot_at (fl s) k) as [sl|]; [|discriminate]. destruct (nth_error (xcs s) k) as [xc|]; [|discriminate].
    destruct (xfind _ _) as [y|]; [|discriminate]. destruct (H2Frame.cont_step _ _) as [st'|]; [|discriminate].
    destruct (sauto _ _) as [p'|]; [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (frun lim (fl s) (send_fes k f)) as [(f', ls)|] eqn:F; [|discriminate].
    injection H as <- <-. cbn. rewrite (frun_flev _ _ _ _ F). exact F.
  - unfold xrecv in H. destruct (slot_at (fl s) k) as [sl|]; [|discriminate]. destruct (nth_error (xcs s) k) as [xc|]; [|discriminate].
    destruct (wq xc) as [|f rest]; [discriminate|].
    destruct (xfind _ _) as [y|]; [|discriminate]. destruct (H2Frame.cont_step _ _) as [st'|]; [|discriminate].
    destruct (slive sl); [|discriminate].
    destruct (rout _ _ _ _ _) as [fes ro' d' r' m' dl ml blk|raw].
    + destruct (frun lim (fl s) fes) as [(f', ls)|] eqn:F; [|discriminate].
      injection H as <- <-. cbn. rewrite (frun_flev _ _ _ _ F). exact F.
    + destruct (frun lim (fl s) [FT (TDrop k)]) as [(f', ls)|] eqn:F; [|discriminate].
      injection H as <- <-. cbn. rewrite (frun_flev _ _ _ _ F). exact F.
Qed.

Theorem xrun_flow s es s' ls : xrun s es = Some (s', ls) ->
  frun lim (fl s) (flat_map (fun l => map flev (xflow l)) ls) = Some (fl s', flat_map xflow ls).
Proof.
  revert s ls. induction es as [|e es IH]; cbn -[xstep]; intros s ls H.
  - injection H as <- <-. reflexivity.
  - destruct (xstep s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (xrun s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- <-.
    cbn [flat_map]. exact (frun_app _ _ _ _ _ _ _ (xstep_flow s e s1 l E) (IH s1 ls' F)).
Qed.

(** ** ES214: the sender keeps field blocks contiguous *)

Theorem send_contig s k f s' l : xsend s k f = Some (s', l) ->
  exists sl xc st', slot_at (fl s) k = Some sl /\ nth_error (xcs s) k = Some xc /\
    cstep (sopen xc) f = Some st' /\ nth_error (xcs s') k = Some (mkXC (wq xc ++ [f]) st' (ropen xc) (rdec xc)).
Proof.
  unfold xsend. destruct (slot_at (fl s) k) as [sl|]; [|discriminate]. destruct (nth_error (xcs s) k) as [xc|] eqn:Xc; [|discriminate].
  destruct (xfind _ _) as [y|]; [|discriminate]. destruct (H2Frame.cont_step _ _) as [st'|] eqn:C; [|discriminate].
  destruct (sauto _ _) as [p'|]; [|discriminate]. destruct (_ && _); [|discriminate].
  destruct (frun _ _ _) as [(f', ls)|]; [|discriminate]. intros H. injection H as <- <-.
  exists sl, xc, st'. rewrite <- cont_xwire. repeat split; auto. cbn. exact (set_nth_eq _ _ _ _ Xc).
Qed.

(** While a field block is open on the connection, only a CONTINUATION
    of the same stream can be sent. *)
Theorem send_interleave s k f sl xc sid : slot_at (fl s) k = Some sl -> nth_error (xcs s) k = Some xc ->
  sopen xc = H2Frame.CExpect sid -> (forall fr eh, xk f <> XCont fr eh) \/ xsid f <> sid -> xsend s k f = None.
Proof.
  intros S Xc O N. unfold xsend. rewrite S, Xc. destruct (xfind _ _); [|reflexivity].
  rewrite cont_xwire, O. unfold cstep.
  destruct f as [fs [fr eh es p|fr eh|d es p]]; cbn; try reflexivity.
  destruct N as [N|N]; [exfalso; exact (N fr eh eq_refl)|]. cbn in N. apply Nat.eqb_neq in N. rewrite N. reflexivity.
Qed.

(** ** ES202 refined, INV107: END_STREAM ends the sender's stream *)

Theorem send_after_end s k f sl y : slot_at (fl s) k = Some sl -> xfind (xss s) (k, sgen sl, xsid f) = Some y ->
  (ssp y = SPEnd \/ ssp y = SPBlk true) -> isdata f = true \/ (exists fr eh es p, xk f = XHead fr eh es p) ->
  xsend s k f = None.
Proof.
  intros S Y P K. unfold xsend. rewrite S. destruct (nth_error (xcs s) k); [|reflexivity]. rewrite Y.
  destruct (H2Frame.cont_step _ _); [|reflexivity].
  replace (sauto (ssp y) f) with (@None sph); [reflexivity|].
  destruct P as [P|P]; rewrite P; destruct f as [sid [fr eh es p|fr eh|d es p]]; cbn; try reflexivity.
  destruct K as [K|(? & ? & ? & ? & K)]; discriminate.
Qed.

(** ** ES215, ES218: what a received frame does *)

Theorem recv_data_flow s k s' l sl xc f rest : slot_at (fl s) k = Some sl -> nth_error (xcs s) k = Some xc ->
  wq xc = f :: rest -> isdata f = true -> xrecv s k = Some (s', l) -> xcerr l = false ->
  exists pre, map flev (xflow l) = pre ++ [FRecv k] /\ (pre = [] \/ pre = [FT (TRstLocal k (xsid f))]).
Proof.
  intros S Xc W Df. unfold xrecv. rewrite S, Xc, W.
  destruct (xfind _ _) as [y|]; [|discriminate]. destruct (H2Frame.cont_step _ _); [|discriminate].
  destruct (slive sl); [|discriminate].
  destruct f as [sid [fr eh es p|fr eh|d es p]]; try discriminate. unfold rout. cbn [xk].
  destruct (is_late _ _).
  - destruct (frun lim (fl s) [FRecv k]) as [(f', ls)|] eqn:F; [|discriminate]. intros H _. injection H as <- <-.
    cbn. rewrite (frun_flev _ _ _ _ F). exists []. auto.
  - unfold on_data. destruct (rp y).
    1, 3, 4: destruct (frun lim (fl s) _) as [(f', ls)|] eqn:F; [|discriminate]; intros H _; injection H as <- <-;
      cbn; rewrite (frun_flev _ _ _ _ F); exists [FT (TRstLocal k sid)]; auto.
    destruct (frun lim (fl s) [FRecv k]) as [(f', ls)|] eqn:F; [|discriminate]. intros H _. injection H as <- <-.
    cbn. rewrite (frun_flev _ _ _ _ F). exists []. auto.
Qed.

(** ES218: a frame of a stream the client reset delivers nothing and
    marks the stream; a complete field block on it is still decoded. *)
Theorem recv_late_frame s k s' l sl xc f rest : slot_at (fl s) k = Some sl -> nth_error (xcs s) k = Some xc ->
  wq xc = f :: rest -> is_late (base (fl s)) (k, sgen sl, xsid f) = true -> xrecv s k = Some (s', l) ->
  xdel l = None /\ xmal l = false /\
  (forall es raw, snd (rnext xc f) = Some (es, raw) -> isdata f = false -> xblk l = Some raw).
Proof.
  intros S Xc W Lt. unfold xrecv. rewrite S, Xc, W.
  destruct (xfind _ _) as [y|]; [|discriminate]. destruct (H2Frame.cont_step _ _); [|discriminate].
  destruct (slive sl); [|discriminate]. rewrite Lt. unfold rout.
  destruct f as [sid [fr eh es p|fr eh|d es p]]; cbn [xk isdata].
  - destruct (rnext xc _) as [ro' [(es', raw')|]] eqn:Rn.
    + destruct (dec (rdec xc) raw') as [(d', fs)|].
      * destruct (frun _ _ _) as [(f', ls)|]; [|discriminate]. intros H. injection H as <- <-. cbn.
        split; [reflexivity|]. split; [reflexivity|]. intros es0 raw0 E _. cbn in E. injection E as _ <-. reflexivity.
      * destruct (frun _ _ _) as [(f', ls)|]; [|discriminate]. intros H. injection H as <- <-. cbn.
        split; [reflexivity|]. split; [reflexivity|]. intros es0 raw0 E _. cbn in E. injection E as _ <-. reflexivity.
    + destruct (frun _ _ _) as [(f', ls)|]; [|discriminate]. intros H. injection H as <- <-. cbn.
      split; [reflexivity|]. split; [reflexivity|]. intros es0 raw0 E _. cbn in E. discriminate.
  - destruct (rnext xc _) as [ro' [(es', raw')|]] eqn:Rn.
    + destruct (dec (rdec xc) raw') as [(d', fs)|].
      * destruct (frun _ _ _) as [(f', ls)|]; [|discriminate]. intros H. injection H as <- <-. cbn.
        split; [reflexivity|]. split; [reflexivity|]. intros es0 raw0 E _. cbn in E. injection E as _ <-. reflexivity.
      * destruct (frun _ _ _) as [(f', ls)|]; [|discriminate]. intros H. injection H as <- <-. cbn.
        split; [reflexivity|]. split; [reflexivity|]. intros es0 raw0 E _. cbn in E. injection E as _ <-. reflexivity.
    + destruct (frun _ _ _) as [(f', ls)|]; [|discriminate]. intros H. injection H as <- <-. cbn.
      split; [reflexivity|]. split; [reflexivity|]. intros es0 raw0 E _. cbn in E. discriminate.
  - destruct (frun _ _ _) as [(f', ls)|]; [|discriminate]. intros H. injection H as <- <-. cbn.
    split; [reflexivity|]. split; [reflexivity|]. intros es0 raw0 _ E. discriminate.
Qed.

(** ES217: a delivered message closes the phase; it is delivered by a
    frame that carries or completes END_STREAM. *)
Theorem recv_deliver s k s' l x m : xrecv s k = Some (s', l) -> xdel l = Some (x, m) ->
  exists sl xc f rest y, slot_at (fl s) k = Some sl /\ slive sl = true /\ nth_error (xcs s) k = Some xc /\ wq xc = f :: rest /\
    x = (k, sgen sl, xsid f) /\ xfind (xss s) x = Some y /\ is_late (base (fl s)) x = false /\
    (rp y = RHead \/ rp y = RBody) /\
    xss s' = xset (xss s) x (mkXS (xkey y) (ssp y) (sent y) (got y ++ [f]) RDone m) /\
    ((exists d p, xk f = XData d true p /\ rp y = RBody /\ m = add_body (racc y) d) \/
     (exists raw fs d', snd (rnext xc f) = Some (true, raw) /\ dec (rdec xc) raw = Some (d', fs) /\ isdata f = false)).
Proof.
  unfold xrecv. destruct (slot_at (fl s) k) as [sl|] eqn:S; [|discriminate].
  destruct (nth_error (xcs s) k) as [xc|] eqn:Xc; [|discriminate]. destruct (wq xc) as [|f rest] eqn:W; [discriminate|].
  destruct (xfind _ _) as [y|] eqn:Y; [|discriminate]. destruct (H2Frame.cont_step _ _); [|discriminate].
  destruct (slive sl) eqn:L; [|discriminate].
  destruct (rout _ _ _ _ _) as [fes ro' d' r' m' dl ml blk|raw] eqn:Ro.
  2: { destruct (frun _ _ _) as [(f', ls)|]; [|discriminate]. intros H. injection H as <- <-. cbn. discriminate. }
  destruct (frun _ _ _) as [(f', ls)|]; [|discriminate]. intros H. injection H as <- <-. cbn.
  destruct dl; [|discriminate]. intros E. injection E as <- <-.
  exists sl, xc, f, rest, y. do 6 (split; [reflexivity || assumption|]).
  unfold rout in Ro. destruct (is_late _ _) eqn:Lt.
  { destruct (xk f) eqn:K.
    - destruct (rnext xc f) as [? [(?, ?)|]]; [destruct (dec _ _) as [(?, ?)|]|]; try discriminate; injection Ro; intros; discriminate.
    - destruct (rnext xc f) as [? [(?, ?)|]]; [destruct (dec _ _) as [(?, ?)|]|]; try discriminate; injection Ro; intros; discriminate.
    - injection Ro; intros; discriminate. }
  split; [reflexivity|].
  destruct (xk f) as [fr eh es p|fr eh|d es p] eqn:K.
  - destruct (rnext xc f) as [ro0 [(es0, raw0)|]] eqn:Rn.
    2: { injection Ro; intros; discriminate. }
    destruct (dec _ _) as [(d0', fs)|] eqn:Dc; [|discriminate].
    unfold on_block in Ro. destruct (rp y) eqn:Rp.
    + destruct (info fs); [destruct es0|]; injection Ro; intros; subst; try discriminate.
      split; [left; reflexivity|]. split; [reflexivity|]. right. do 3 eexists. split; [cbn; reflexivity|]. split; [eassumption|]. unfold isdata; rewrite K; reflexivity.
    + destruct (es0 && _) eqn:T; injection Ro; intros; subst; try discriminate.
      apply andb_true_iff in T. destruct T as [T _]. subst.
      split; [right; reflexivity|]. split; [reflexivity|]. right. do 3 eexists. split; [cbn; reflexivity|]. split; [eassumption|]. unfold isdata; rewrite K; reflexivity.
    + injection Ro; intros; discriminate.
    + injection Ro; intros; discriminate.
  - destruct (rnext xc f) as [ro0 [(es0, raw0)|]] eqn:Rn.
    2: { injection Ro; intros; discriminate. }
    destruct (dec _ _) as [(d0', fs)|] eqn:Dc; [|discriminate].
    unfold on_block in Ro. destruct (rp y) eqn:Rp.
    + destruct (info fs); [destruct es0|]; injection Ro; intros; subst; try discriminate.
      split; [left; reflexivity|]. split; [reflexivity|]. right. do 3 eexists. split; [cbn; reflexivity|]. split; [eassumption|]. unfold isdata; rewrite K; reflexivity.
    + destruct (es0 && _) eqn:T; injection Ro; intros; subst; try discriminate.
      apply andb_true_iff in T. destruct T as [T _]. subst.
      split; [right; reflexivity|]. split; [reflexivity|]. right. do 3 eexists. split; [cbn; reflexivity|]. split; [eassumption|]. unfold isdata; rewrite K; reflexivity.
    + injection Ro; intros; discriminate.
    + injection Ro; intros; discriminate.
  - unfold on_data in Ro. destruct (rp y) eqn:Rp; injection Ro; intros; subst; try discriminate.
    split; [right; reflexivity|]. split; [reflexivity|]. left. do 2 eexists. split; [reflexivity|]. auto.
Qed.

End Frame.
