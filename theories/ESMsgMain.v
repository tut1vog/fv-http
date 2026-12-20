(** * ES-VI-D2, part 3: validated delivery and the main theorem (ES228,
      ES230, INV112, INV115, INV116, INV119, INV120)

    [ESFrame] delivers a message when its stream completes ([xdel]).
    That is structural completeness: the message may still be malformed
    as an HTTP response (no [:status], a Content-Length that disagrees
    with the body, ...; see [ESMsgWitness.fx_complete_invalid]).  A
    client must not accept such a response (RFC 9113 §8.1.1), so the
    delivery an application sees is [vdel]: the structural delivery,
    kept only when [ESMsg.resp_check] accepts it for the method of the
    request the stream carried ([meth], a context the environment
    supplies; the request direction is ES-VI-D3).

    Four levels, from weakest to strongest guarantee:

    | level | meaning | in the model |
    | Frame complete | the stream's frame sequence ended | [ssp = SPEnd], [got = sent] |
    | Message complete | reassembly finished | [rp = RDone] |
    | Message valid | the response is well-formed | [ESMsg.RespValid] |
    | Delivered | handed to the application | [vdel] |

    [es228_step]: a validated delivery is a structural delivery whose
    message is valid, complete and frame-complete, with every ES220
    guarantee.  [es230]: over every finite run, [MsgInv] holds, ES220
    holds, and every validated delivery in the trace has those
    properties and denotes a response ([ESMsg.to_rmsg]) whose body is
    the DATA content of the stream's frames. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESMuxTermMain ESFlow INVFlow ESFlowMain
  ESFrame INVFrame ESFrameMain ESMsg ESMsgFrame INVMsg.
Import ListNotations.

Section Main.
Context {Q D : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable p : H2Msg.mprofile.
Variable meth : key -> bytes.

(** ** Validated delivery *)

Definition vdel (l : xlbl Q) : option (key * xmsg) :=
  match xdel l with
  | Some (x, m) => if resp_check p (meth x) m then Some (x, m) else None
  | None => None
  end.

Theorem vdel_iff l x m : vdel l = Some (x, m) <-> xdel l = Some (x, m) /\ RespValid p (meth x) m.
Proof.
  unfold vdel. destruct (xdel l) as [[x' m']|]; [|split; [discriminate|intros (H & _); discriminate]].
  destruct (resp_check p (meth x') m') eqn:C.
  - apply resp_check_iff in C. split; [intros H; injection H as -> ->; auto|intros (H & _); injection H as -> ->; auto].
  - split; [discriminate|]. intros (H & V). injection H as -> ->. apply resp_check_iff in V. congruence.
Qed.

(** INV119 (validated level): a structurally complete message that
    fails the semantic check is not delivered. *)
Theorem invalid_not_delivered l x m : xdel l = Some (x, m) -> ~ RespValid p (meth x) m -> vdel l = None.
Proof.
  intros H N. unfold vdel. rewrite H. destruct (resp_check p (meth x) m) eqn:C; [|reflexivity].
  exfalso. apply N. apply resp_check_iff. exact C.
Qed.

(** INV115: the body of every stream that is not malformed has the
    length of its DATA contents. *)
Theorem body_len (s : xstate Q D) k sl xc y : XInv lim s -> slot_at (fl s) k = Some sl -> slive sl = true ->
  nth_error (xcs s) k = Some xc -> In y (xss s) -> kslot (xkey y) = k -> kgen (xkey y) = sgen sl ->
  rp y <> RBad -> length (mbody (racc y)) = nsum (map clen (got y)).
Proof.
  intros I S L X Hy A B N. destruct (body_order lim s k sl xc y I S L X Hy A B N) as (E & _).
  rewrite E. apply concat_len.
Qed.

Lemma xstep_del (s : xstate Q D) e s' l x m : xstep lim d0 dec info s e = Some (s', l) -> xdel l = Some (x, m) ->
  exists k, xrecv lim d0 dec info s k = Some (s', l).
Proof.
  intros H Dl. destruct e as [e0|k f|k]; cbn -[fstep xsend xrecv] in H.
  - destruct (lift_ok s e0); [|discriminate]. destruct (fstep lim (fl s) e0) as [(b, l0)|]; [|discriminate].
    injection H as _ <-. discriminate.
  - unfold xsend in H. destruct (slot_at (fl s) k); [|discriminate]. destruct (nth_error (xcs s) k); [|discriminate].
    destruct (xfind _ _); [|discriminate]. destruct (H2Frame.cont_step _ _); [|discriminate].
    destruct (sauto _ _); [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (frun lim (fl s) _) as [(f', ls)|]; [|discriminate]. injection H as _ <-. discriminate.
  - exists k. exact H.
Qed.

(** ** ES228: soundness of validated delivery *)

Theorem es228_step (s : xstate Q D) k s' l x m : XInv lim s -> xrecv lim d0 dec info s k = Some (s', l) ->
  vdel l = Some (x, m) ->
  RespValid p (meth x) m /\ xdel l = Some (x, m) /\
  exists sl xc y r, slot_at (fl s') k = Some sl /\ slive sl = true /\ nth_error (xcs s') k = Some xc /\
    xfind (xss s') x = Some y /\ rp y = RDone /\ racc y = m /\ got y = sent y /\ ssp y = SPEnd /\
    filter (fun f => Nat.eqb (xsid f) (ksid x)) (wq xc) = [] /\
    (forall es acc, ropen xc <> Some (ksid x, es, acc)) /\
    to_rmsg m = Some r /\ r_body r = concat (map dcon (sent y)) /\ length (r_body r) = nsum (map clen (sent y)) /\
    Forall np (r_fields r) /\ Forall np (r_trailers r).
Proof.
  intros I H V. apply vdel_iff in V as (Dl & Vm). split; [exact Vm|]. split; [exact Dl|].
  destruct (deliver_complete lim d0 dec info s k s' l x m I H Dl)
    as (sl & xc & y & S & L & X & Y & _ & Rp & Ra & Gs & Sp & W & Ro & Bd).
  destruct (valid_project p (meth x) m Vm) as (r & st & Tr & Hh & _ & _ & Fr & Rb & Rt & Ft & _).
  exists sl, xc, y, r. repeat split; auto;
    try (rewrite Rb; exact Bd); try (rewrite Rb, Bd; apply concat_len); try (rewrite Rt; exact Ft).
Qed.

(** ** Traces *)

Lemma xrun_label (s0 : xstate Q D) es s ls l : xrun lim d0 dec info s0 es = Some (s, ls) -> In l ls ->
  exists es1 si ls1 e si', xrun lim d0 dec info s0 es1 = Some (si, ls1) /\ xstep lim d0 dec info si e = Some (si', l).
Proof.
  revert s0 ls. induction es as [|e es IH]; cbn -[xstep]; intros s0 ls H Hl.
  - injection H as _ <-. contradiction.
  - destruct (xstep lim d0 dec info s0 e) as [(s1, l1)|] eqn:E; [|discriminate].
    destruct (xrun lim d0 dec info s1 es) as [(s2, ls2)|] eqn:R; [|discriminate]. injection H as -> <-.
    destruct Hl as [<-|Hl].
    + exists [], s0, [], e, s1. split; [reflexivity|exact E].
    + destruct (IH s1 ls2 R Hl) as (es1 & si & ls1 & e' & si' & R1 & E1).
      exists (e :: es1), si, (l1 :: ls1), e', si'. split; [|exact E1]. cbn -[xstep]. rewrite E, R1. reflexivity.
Qed.

(** ** ES230 *)

(** Over every finite run from an initial state:
    1. the message-phase invariant [MsgInv] (which contains [XInv]);
    2. every conclusion of ES220 (flow control, ES210, ES200);
    3. every validated delivery in the trace is a structural delivery of
       a valid, complete, frame-complete message, which denotes a
       response whose body is the stream's DATA content, with no
       pseudo-header among its regular fields or trailers. *)
Theorem es230 (s0 : xstate Q D) (es : list (xev Q)) s ls : XInit d0 s0 -> xrun lim d0 dec info s0 es = Some (s, ls) ->
  MsgInv lim info s /\
  frun lim (fl s0) (flat_map (fun l => map flev (xflow l)) ls) = Some (fl s, flat_map xflow ls) /\
  (exists tes, trun lim (base (fl s0)) tes = Some (base (fl s), flat_map fbase (flat_map xflow ls))) /\
  (forall k c, fc_at (fl s) k = Some c -> (0 <= rcw c)%Z /\ (scw c + sumDall (dq c) + sumUC (uq c))%Z = rcw c /\
     (rinit c - sinit c)%Z = sumSet (uq c)) /\
  (forall l x m, In l ls -> vdel l = Some (x, m) ->
     RespValid p (meth x) m /\ xdel l = Some (x, m) /\
     exists si si' k sl xc y r, XInv lim si /\ xrecv lim d0 dec info si k = Some (si', l) /\
       slot_at (fl si') k = Some sl /\ nth_error (xcs si') k = Some xc /\ xfind (xss si') x = Some y /\
       rp y = RDone /\ racc y = m /\ got y = sent y /\ ssp y = SPEnd /\
       filter (fun f => Nat.eqb (xsid f) (ksid x)) (wq xc) = [] /\
       to_rmsg m = Some r /\ r_body r = concat (map dcon (sent y)) /\ length (r_body r) = nsum (map clen (sent y))).
Proof.
  intros Hi H. split; [exact (msginv_reach lim d0 dec info s0 es s ls Hi H)|].
  destruct (es220 lim d0 dec info s0 es s ls Hi H) as (_ & F & T & A & _).
  split; [exact F|]. split; [exact T|]. split; [exact A|].
  intros l x m Hl V. destruct (xrun_label s0 es s ls l H Hl) as (es1 & si & ls1 & e & si' & R1 & E1).
  pose proof (xinv_reach lim d0 dec info s0 es1 si ls1 Hi R1) as Ii.
  pose proof (proj1 (vdel_iff l x m) V) as (Dl & _).
  destruct (xstep_del si e si' l x m E1 Dl) as (k & Hk).
  destruct (es228_step si k si' l x m Ii Hk V)
    as (Vm & Dl' & sl & xc & y & r & S & _ & X & Y & Rp & Ra & Gs & Sp & W & _ & Tr & Rb & Rl & _ & _).
  split; [exact Vm|]. split; [exact Dl'|]. exists si, si', k, sl, xc, y, r.
  split; [exact Ii|]. split; [exact Hk|]. repeat split; assumption.
Qed.

(** INV120: ES230 contains ES220's invariant and conclusions, and adds
    the message invariant. *)
Corollary es230_es220 (s0 : xstate Q D) es s ls : XInit d0 s0 -> xrun lim d0 dec info s0 es = Some (s, ls) ->
  XInv lim s /\ MsgInv lim info s.
Proof. intros Hi H. pose proof (msginv_reach lim d0 dec info s0 es s ls Hi H) as M. split; [exact (proj1 M)|exact M]. Qed.

(** The levels, step by step: a validated delivery is a delivery; a
    delivery is a complete message on a frame-complete stream. *)
Theorem levels (s : xstate Q D) k s' l x m : XInv lim s -> xrecv lim d0 dec info s k = Some (s', l) ->
  (vdel l = Some (x, m) -> xdel l = Some (x, m)) /\
  (xdel l = Some (x, m) -> exists y, xfind (xss s') x = Some y /\ rp y = RDone /\ ssp y = SPEnd /\ got y = sent y).
Proof.
  intros I H. split; [intros V; exact (proj1 (proj1 (vdel_iff l x m) V))|].
  intros Dl. destruct (deliver_complete lim d0 dec info s k s' l x m I H Dl)
    as (sl & xc & y & _ & _ & _ & Y & _ & Rp & _ & Gs & Sp & _). exists y. auto.
Qed.

End Main.
