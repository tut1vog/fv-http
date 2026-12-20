(** * ES201–ES206: flow control on the multiplexed termination model

    ES-VI-C.  The state [fstate] keeps an [ESMuxTerm] state [base] and
    adds, per connection slot, the flow-control state of RFC 9113 §5.2 and
    §6.9 on both ends, and per stream the stream-level windows of both
    ends.  The server is the sender of DATA (response bodies); the client
    is the receiver and the sender of WINDOW_UPDATE and SETTINGS.

    ES201 state.  Per slot [fconn]: the sender's connection window [scw],
    the receiver's [rcw], the initial stream window as the sender knows it
    ([sinit]) and as the receiver set it ([rinit]), the DATA frames in
    flight from server to client [dq] and the updates in flight from
    client to server [uq] (WINDOW_UPDATE for the connection or a stream,
    SETTINGS_INITIAL_WINDOW_SIZE as a delta).  Per stream [wins]: (key,
    sender window, receiver window).  All windows are [Z]: a stream
    window can be negative after SETTINGS lowers the initial size.  The
    two ends' windows differ by what is in flight; they are not assumed
    equal.

    ES202 DATA.  [FSend] (server sends): needs 0 <= n <= sender's
    connection window and n <= sender's stream window, deducts both,
    queues the frame.  [FRecv] (client receives the oldest frame):
    deducts both receiver windows and then, as a step of [ESMuxTerm],
    either delivers the response ([TCore (MResp ..)]) or, if the client
    had reset the stream itself, takes the frame as a late arrival
    ([TLate]) with no delivery.

    ES203 WINDOW_UPDATE.  [FUpdConn], [FUpdStr]: the client raises its
    receiver window by u >= 1 (never above 2^31-1) and queues the update;
    [FUArr] applies the oldest queued update at the sender.

    ES204 SETTINGS_INITIAL_WINDOW_SIZE.  [FSet k v]: the client sets the
    initial window to v (0 <= v <= 2^31-1); every stream window of the
    current connection on the client side changes by v - old value; the
    delta is queued and applied to the sender's stream windows on
    arrival.  New streams start with the initial window each end knows.

    ES205 exhaustion and recovery: with a sender window of 0 a stream can
    send at most empty DATA ([send_nonpos]: a necessary condition, not a
    guarantee that the frame is enabled); with a negative window it can
    send no DATA at all, not even empty DATA ([send_negative]), as RFC
    9113 §6.9.2 requires (no flow-controlled frame until the window is
    positive again); WINDOW_UPDATE recovers it (instances in
    [ESFlowWitness]).

    ES206 late DATA after a reset: [FRecv] on a stream the client reset
    consumes receiver connection and stream window like any other frame
    and delivers nothing ([recv_late]).

    Every step changes [base] by at most one [ESMuxTerm] step
    ([fstep_base]); so ES200 applies to the projection of every run.
    Events of [ESMuxTerm] other than [TLate] are lifted by [FT]; a
    response carried by [FT] has no body (HEADERS only) and is not flow
    controlled.  Not modelled: HPACK, frame parsing, padding, request
    bodies (the client sends no DATA), priorities, retries. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxTerm.
Import ListNotations.

Definition MAXW : Z := 2147483647%Z.
Definition INITW : Z := 65535%Z.

Inductive upd := UConn (u : Z) | UStr (sid : nat) (u : Z) | USet (d : Z).

Record frame (R : Type) := mkF { fsid : nat; flen : Z; fresp : R; ffin : bool }.
Arguments mkF {R}. Arguments fsid {R}. Arguments flen {R}. Arguments fresp {R}. Arguments ffin {R}.

Record fconn (R : Type) := mkFC { scw : Z; rcw : Z; sinit : Z; rinit : Z; dq : list (frame R); uq : list upd }.
Arguments mkFC {R}. Arguments scw {R}. Arguments rcw {R}. Arguments sinit {R}. Arguments rinit {R}.
Arguments dq {R}. Arguments uq {R}.

Definition fresh {R} : fconn R := mkFC INITW INITW INITW INITW [] [].

Record fstate (Q R : Type) := mkFS { base : tst Q; fcs : list (fconn R); wins : list (key * Z * Z) }.
Arguments mkFS {Q R}. Arguments base {Q R}. Arguments fcs {Q R}. Arguments wins {Q R}.

Inductive fev (Q R : Type) :=
| FT (e : tev Q R)
| FSend (k sid : nat) (n : Z) (r : R) (fin : bool)
| FRecv (k : nat)
| FUpdConn (k : nat) (u : Z)
| FUpdStr (k sid : nat) (u : Z)
| FSet (k : nat) (v : Z)
| FUArr (k : nat).
Arguments FT {Q R}. Arguments FSend {Q R}. Arguments FRecv {Q R}. Arguments FUpdConn {Q R}.
Arguments FUpdStr {Q R}. Arguments FSet {Q R}. Arguments FUArr {Q R}.

(** Per-stream observations of flow events. *)
Inductive fob (R : Type) := OSend (n : Z) (r : R) (fin : bool) | ORecv (n : Z) (r : R) (fin delivered : bool) | OUpd (u : Z).
Arguments OSend {R}. Arguments ORecv {R}. Arguments OUpd {R}.

Record flbl (Q R : Type) := mkFL { flev : fev Q R; flob : option (key * fob R); fbase : list (tlbl Q R) }.
Arguments mkFL {Q R}. Arguments flev {Q R}. Arguments flob {Q R}. Arguments fbase {Q R}.

(** Windows *)
Definition wkey (w : key * Z * Z) : key := fst (fst w).
Definition wsw (w : key * Z * Z) : Z := snd (fst w).
Definition wrw (w : key * Z * Z) : Z := snd w.

Definition wfind (ws : list (key * Z * Z)) (x : key) : option (key * Z * Z) := find (fun w => keyeq (wkey w) x) ws.

Definition wupd (ws : list (key * Z * Z)) (x : key) (da db : Z) : list (key * Z * Z) :=
  map (fun w => if keyeq (wkey w) x then (wkey w, (wsw w + da)%Z, (wrw w + db)%Z) else w) ws.

Definition oncur (k gn : nat) (x : key) : bool := Nat.eqb (kslot x) k && Nat.eqb (kgen x) gn.

Definition wall (ws : list (key * Z * Z)) (k gn : nat) (da db : Z) : list (key * Z * Z) :=
  map (fun w => if oncur k gn (wkey w) then (wkey w, (wsw w + da)%Z, (wrw w + db)%Z) else w) ws.

Definition wbound (ws : list (key * Z * Z)) (k gn : nat) (pick : key * Z * Z -> Z) (d : Z) : bool :=
  forallb (fun w => negb (oncur k gn (wkey w)) || Z.leb (pick w + d) MAXW) ws.

Section Flow.
Context {Q R : Type}.
Variable lim : nat.

Definition slot_at (s : fstate Q R) (k : nat) : option slot := nth_error (mslots (core (base s))) k.
Definition fc_at (s : fstate Q R) (k : nat) : option (fconn R) := nth_error (fcs s) k.

Definition sendable (b : tst Q) (x : key) : bool :=
  match sstat (core b) x with
  | Some SHalf | Some SPart => true
  | Some SRst => match why_of b x with Some RLocal => true | _ => false end
  | _ => false
  end.

Definition ft_ok (s : fstate Q R) (e : tev Q R) : bool :=
  match e with
  | TLate _ _ => false
  | TRstRemote k sid _ =>
      match fc_at s k with Some c => negb (existsb (fun f => Nat.eqb (fsid f) sid) (dq c)) | None => true end
  | TGoaway k L =>
      match fc_at s k with Some c => forallb (fun f => Nat.leb (fsid f) L) (dq c) | None => true end
  | _ => true
  end.

Definition ft_fcs (s : fstate Q R) (e : tev Q R) : list (fconn R) :=
  match e with
  | TCore (MOpen k) | TDrop k => set_nth k fresh (fcs s)
  | _ => fcs s
  end.

Definition ft_wins (s : fstate Q R) (e : tev Q R) : list (key * Z * Z) :=
  match e with
  | TCore (MStart _ k) =>
      match slot_at s k, fc_at s k with
      | Some sl, Some c => wins s ++ [((k, sgen sl, 2 * snext sl + 1), sinit c, rinit c)]
      | _, _ => wins s
      end
  | _ => wins s
  end.

Definition recv_ev (b : tst Q) (k gn : nat) (f : frame R) : tev Q R :=
  match why_of b (k, gn, fsid f) with
  | Some RLocal => TLate k (fsid f)
  | _ => TCore (MResp k (fsid f) (fresp f) (ffin f))
  end.

Definition fstep (s : fstate Q R) (e : fev Q R) : option (fstate Q R * flbl Q R) :=
  match e with
  | FT e0 =>
      if ft_ok s e0 then
        match tstep lim (base s) e0 with
        | Some (b', l) => Some (mkFS b' (ft_fcs s e0) (ft_wins s e0), mkFL e None [l])
        | None => None
        end
      else None
  | FSend k sid n r fin =>
      match slot_at s k, fc_at s k with
      | Some sl, Some c =>
          let x := (k, sgen sl, sid) in
          match wfind (wins s) x with
          | Some w =>
              if slive sl && sendable (base s) x && Z.leb 0 n && Z.leb n (scw c) && Z.leb n (wsw w) then
                Some (mkFS (base s)
                        (set_nth k (mkFC (scw c - n)%Z (rcw c) (sinit c) (rinit c) (dq c ++ [mkF sid n r fin]) (uq c)) (fcs s))
                        (wupd (wins s) x (- n)%Z 0%Z),
                      mkFL e (Some (x, OSend n r fin)) [])
              else None
          | None => None
          end
      | _, _ => None
      end
  | FRecv k =>
      match slot_at s k, fc_at s k with
      | Some sl, Some c =>
          match dq c with
          | f :: rest =>
              let x := (k, sgen sl, fsid f) in
              match tstep lim (base s) (recv_ev (base s) k (sgen sl) f) with
              | Some (b', l) =>
                  Some (mkFS b'
                          (set_nth k (mkFC (scw c) (rcw c - flen f)%Z (sinit c) (rinit c) rest (uq c)) (fcs s))
                          (wupd (wins s) x 0%Z (- flen f)%Z),
                        mkFL e (Some (x, ORecv (flen f) (fresp f) (ffin f) (negb (tlate l)))) [l])
              | None => None
              end
          | [] => None
          end
      | _, _ => None
      end
  | FUpdConn k u =>
      match slot_at s k, fc_at s k with
      | Some sl, Some c =>
          if slive sl && Z.leb 1 u && Z.leb (rcw c + u) MAXW then
            Some (mkFS (base s) (set_nth k (mkFC (scw c) (rcw c + u)%Z (sinit c) (rinit c) (dq c) (uq c ++ [UConn u])) (fcs s))
                    (wins s), mkFL e None [])
          else None
      | _, _ => None
      end
  | FUpdStr k sid u =>
      match slot_at s k, fc_at s k with
      | Some sl, Some c =>
          let x := (k, sgen sl, sid) in
          match wfind (wins s) x with
          | Some w =>
              if slive sl && Z.leb 1 u && Z.leb (wrw w + u) MAXW then
                Some (mkFS (base s) (set_nth k (mkFC (scw c) (rcw c) (sinit c) (rinit c) (dq c) (uq c ++ [UStr sid u])) (fcs s))
                        (wupd (wins s) x 0%Z u), mkFL e (Some (x, OUpd u)) [])
              else None
          | None => None
          end
      | _, _ => None
      end
  | FSet k v =>
      match slot_at s k, fc_at s k with
      | Some sl, Some c =>
          let d := (v - rinit c)%Z in
          if slive sl && Z.leb 0 v && Z.leb v MAXW && wbound (wins s) k (sgen sl) wrw d then
            Some (mkFS (base s) (set_nth k (mkFC (scw c) (rcw c) (sinit c) v (dq c) (uq c ++ [USet d])) (fcs s))
                    (wall (wins s) k (sgen sl) 0%Z d), mkFL e None [])
          else None
      | _, _ => None
      end
  | FUArr k =>
      match slot_at s k, fc_at s k with
      | Some sl, Some c =>
          if slive sl then
            match uq c with
            | UConn u :: rest =>
                if Z.leb (scw c + u) MAXW then
                  Some (mkFS (base s) (set_nth k (mkFC (scw c + u)%Z (rcw c) (sinit c) (rinit c) (dq c) rest) (fcs s)) (wins s),
                        mkFL e None [])
                else None
            | UStr sid u :: rest =>
                match wfind (wins s) (k, sgen sl, sid) with
                | Some w =>
                    if Z.leb (wsw w + u) MAXW then
                      Some (mkFS (base s) (set_nth k (mkFC (scw c) (rcw c) (sinit c) (rinit c) (dq c) rest) (fcs s))
                              (wupd (wins s) (k, sgen sl, sid) u 0%Z), mkFL e None [])
                    else None
                | None => None
                end
            | USet d :: rest =>
                if Z.leb 0 (sinit c + d) && Z.leb (sinit c + d) MAXW && wbound (wins s) k (sgen sl) wsw d then
                  Some (mkFS (base s) (set_nth k (mkFC (scw c) (rcw c) (sinit c + d)%Z (rinit c) (dq c) rest) (fcs s))
                          (wall (wins s) k (sgen sl) d 0%Z), mkFL e None [])
                else None
            | [] => None
            end
          else None
      | _, _ => None
      end
  end.

Definition FStep (s : fstate Q R) (e : fev Q R) (s' : fstate Q R) : Prop := exists l, fstep s e = Some (s', l).

Definition FInit (s : fstate Q R) : Prop :=
  TInit (base s) /\ fcs s = map (fun _ => fresh) (mslots (core (base s))) /\ wins s = [].

Fixpoint frun (s : fstate Q R) (es : list (fev Q R)) : option (fstate Q R * list (flbl Q R)) :=
  match es with
  | [] => Some (s, [])
  | e :: es' =>
      match fstep s e with
      | Some (s1, l) => match frun s1 es' with Some (s2, ls) => Some (s2, l :: ls) | None => None end
      | None => None
      end
  end.

(** ** The base moves by at most one [ESMuxTerm] step *)

Definition base_evs (s : fstate Q R) (e : fev Q R) : list (tev Q R) :=
  match e with
  | FT e0 => [e0]
  | FRecv k =>
      match slot_at s k, fc_at s k with
      | Some sl, Some c => match dq c with f :: _ => [recv_ev (base s) k (sgen sl) f] | [] => [] end
      | _, _ => []
      end
  | _ => []
  end.

Lemma trun_one (b : tst Q) (e : tev Q R) b' l : tstep lim b e = Some (b', l) -> trun lim b [e] = Some (b', [l]).
Proof. intros H. cbn. rewrite H. reflexivity. Qed.

Lemma trun_app_some (b : tst Q) (es1 es2 : list (tev Q R)) b1 ls1 b2 ls2 :
  trun lim b es1 = Some (b1, ls1) -> trun lim b1 es2 = Some (b2, ls2) -> trun lim b (es1 ++ es2) = Some (b2, ls1 ++ ls2).
Proof.
  revert b ls1. induction es1 as [|e es1 IH]; cbn -[tstep]; intros b ls1 H1 H2.
  - injection H1 as <- <-. exact H2.
  - destruct (tstep lim b e) as [(b0, l)|]; [|discriminate].
    destruct (trun lim b0 es1) as [(b3, ls3)|] eqn:F; [|discriminate]. injection H1 as <- <-.
    rewrite (IH b0 ls3 F H2). reflexivity.
Qed.

Theorem fstep_base s e s' l : fstep s e = Some (s', l) -> trun lim (base s) (base_evs s e) = Some (base s', fbase l).
Proof.
  intros H. destruct e as [e0|k sid n r fin|k|k u|k sid u|k v|k]; cbn -[tstep] in H |- *.
  - destruct (ft_ok s e0); [|discriminate]. destruct (tstep lim (base s) e0) as [(b', l0)|] eqn:E; [|discriminate].
    injection H as <- <-. reflexivity.
  - destruct (slot_at s k) as [sl|]; [|discriminate]. destruct (fc_at s k) as [c|]; [|discriminate].
    destruct (wfind _ _) as [w|]; [|discriminate]. destruct (_ && _); [|discriminate]. injection H as <- <-. reflexivity.
  - destruct (slot_at s k) as [sl|]; [|discriminate]. destruct (fc_at s k) as [c|]; [|discriminate].
    destruct (dq c) as [|f rest]; [discriminate|].
    destruct (tstep lim (base s) _) as [(b', l0)|] eqn:E; [|discriminate]. injection H as <- <-. cbn -[tstep]. rewrite E. reflexivity.
  - destruct (slot_at s k) as [sl|]; [|discriminate]. destruct (fc_at s k) as [c|]; [|discriminate].
    destruct (_ && _); [|discriminate]. injection H as <- <-. reflexivity.
  - destruct (slot_at s k) as [sl|]; [|discriminate]. destruct (fc_at s k) as [c|]; [|discriminate].
    destruct (wfind _ _) as [w|]; [|discriminate]. destruct (_ && _); [|discriminate]. injection H as <- <-. reflexivity.
  - destruct (slot_at s k) as [sl|]; [|discriminate]. destruct (fc_at s k) as [c|]; [|discriminate].
    destruct (_ && _); [|discriminate]. injection H as <- <-. reflexivity.
  - destruct (slot_at s k) as [sl|]; [|discriminate]. destruct (fc_at s k) as [c|]; [|discriminate].
    destruct (slive sl); [|discriminate]. destruct (uq c) as [|[u|sid u|d] rest]; try discriminate.
    + destruct (Z.leb _ _); [|discriminate]. injection H as <- <-. reflexivity.
    + destruct (wfind _ _) as [w|]; [|discriminate]. destruct (Z.leb _ _); [|discriminate]. injection H as <- <-. reflexivity.
    + destruct (_ && _); [|discriminate]. injection H as <- <-. reflexivity.
Qed.

Theorem frun_base s es s' ls : frun s es = Some (s', ls) ->
  exists tes, trun lim (base s) tes = Some (base s', flat_map fbase ls).
Proof.
  revert s ls. induction es as [|e es IH]; cbn -[fstep]; intros s ls H.
  - injection H as <- <-. exists []. reflexivity.
  - destruct (fstep s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (frun s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- <-.
    destruct (IH s1 ls' F) as (tes & T). exists (base_evs s e ++ tes).
    exact (trun_app_some (base s) (base_evs s e) tes (base s1) (fbase l) (base s2) (flat_map fbase ls') (fstep_base s e s1 l E) T).
Qed.

(** ** ES202, ES205: DATA needs both windows *)

Theorem send_windows s k sid n r fin s' l : fstep s (FSend k sid n r fin) = Some (s', l) ->
  exists sl c w, slot_at s k = Some sl /\ fc_at s k = Some c /\ wfind (wins s) (k, sgen sl, sid) = Some w /\
    slive sl = true /\ sendable (base s) (k, sgen sl, sid) = true /\
    (0 <= n)%Z /\ (n <= scw c)%Z /\ (n <= wsw w)%Z /\ base s' = base s /\ fbase l = [].
Proof.
  cbn. destruct (slot_at s k) as [sl|]; [|discriminate]. destruct (fc_at s k) as [c|]; [|discriminate].
  destruct (wfind _ _) as [w|] eqn:W; [|discriminate].
  destruct (slive sl) eqn:V, (sendable _ _) eqn:Sd, (Z.leb 0 n) eqn:A, (Z.leb n (scw c)) eqn:B, (Z.leb n (wsw w)) eqn:C;
    cbn; try discriminate.
  intros H. injection H as <- <-. apply Z.leb_le in A, B, C. exists sl, c, w. repeat split; auto.
Qed.

Theorem send_nonpos s k sid n r fin s' l sl w : slot_at s k = Some sl -> wfind (wins s) (k, sgen sl, sid) = Some w ->
  (wsw w <= 0)%Z -> fstep s (FSend k sid n r fin) = Some (s', l) -> n = 0%Z.
Proof.
  intros S W N H. destruct (send_windows s k sid n r fin s' l H) as (sl' & c & w' & S' & _ & W' & _ & _ & A & _ & C & _).
  rewrite S in S'. injection S' as <-. rewrite W in W'. injection W' as <-. lia.
Qed.

(** A negative stream window disables every DATA frame of the stream,
    including an empty one. *)
Theorem send_negative s k sid n r fin sl w : slot_at s k = Some sl -> wfind (wins s) (k, sgen sl, sid) = Some w ->
  (wsw w < 0)%Z -> fstep s (FSend k sid n r fin) = None.
Proof.
  intros S W N. destruct (fstep s (FSend k sid n r fin)) as [(s', l)|] eqn:H; [|reflexivity]. exfalso.
  destruct (send_windows s k sid n r fin s' l H) as (sl' & c & w' & S' & _ & W' & _ & _ & A & _ & C & _).
  rewrite S in S'. injection S' as <-. rewrite W in W'. injection W' as <-. lia.
Qed.

(** ** ES206: late DATA consumes windows and delivers nothing *)

Theorem recv_late s k s' l sl c f rest : slot_at s k = Some sl -> fc_at s k = Some c -> dq c = f :: rest ->
  why_of (base s) (k, sgen sl, fsid f) = Some RLocal -> fstep s (FRecv k) = Some (s', l) ->
  core (base s') = core (base s) /\ flat_map tcore (fbase l) = [] /\
  fc_at s' k = Some (mkFC (scw c) (rcw c - flen f)%Z (sinit c) (rinit c) rest (uq c)) /\
  wins s' = wupd (wins s) (k, sgen sl, fsid f) 0%Z (- flen f)%Z /\
  flob l = Some ((k, sgen sl, fsid f), ORecv (flen f) (fresp f) (ffin f) false).
Proof.
  intros S C D W H. cbn -[tstep] in H. rewrite S, C, D in H. unfold recv_ev in H. rewrite W in H.
  destruct (tstep lim (base s) (TLate k (fsid f))) as [(b', l0)|] eqn:E; [|discriminate].
  injection H as <- <-. destruct (late_no_delivery lim _ _ _ _ _ E) as (Ec & Et & Tl & _).
  cbn. split; [exact Ec|]. split; [rewrite Et; reflexivity|]. split.
  - unfold fc_at. cbn. apply (set_nth_eq _ _ _ c). exact C.
  - split; [reflexivity|]. rewrite Tl. reflexivity.
Qed.

End Flow.
