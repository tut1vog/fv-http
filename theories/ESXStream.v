(** * ES-VI-F2 (file ESXStream): the streaming front end joined to HTTP/2
      frame execution (ES331–ES338, ES340, INV221–INV230)

    ES300/ES306 ([ESStreamResp], [ESStreamRoute]) model the streaming
    front end (requests received, translated and written while they
    arrive; back-end final and early responses; the forwarding record
    [sfw]) with an abstract client side.  ES330 ([ESXSync]) proved the
    codec in sync and the delivered message preserved, but only on the
    fully buffered path of ES250.  Here the two meet:

    - ES331 [zst], [zstep]: one joint state: the front end [zw], ES240's
      bidirectional HTTP/2 execution [zb], the record of what was sent
      [zrt] and the encoder state per connection slot and generation
      [zen].  ES240 moves by its own steps (response frames only through
      [ZSend]); the front end moves by ES306's steps under [zguard]:
      a request starts only for an existing HTTP/2 stream; a head is
      accepted only if it is the stream's verified header section; body
      bytes only up to the DATA the stream received; validation only once
      the stream's request is complete; an abort only once the stream can
      no longer take a response.  [ZSend] takes the next forwarded entry,
      final or early alike, converts it ([cv_final]) for the method ES240
      verified on the stream, frames it with the stream's encoder state
      ([pframes]) and sends it with ES240's send step; an entry whose
      stream is gone, reset, of another generation or whose request was
      aborted is dropped before encoding.
    - INV221–INV224, INV227 [ZInv]: ES306's routing invariant, ES240's
      [BInv], one-to-one request/stream identity (ES332), the head's
      method is the stream's verified method (ES333), the body taken is a
      prefix of the stream's DATA (ES334), every sent entry carries the
      verified method and its frames, and ES330's [CSync] for the plan
      [zplan] (ES337): no new codec theory, [csync_step2] and
      [csync_sends] are reused; INV229 [zinv_reach].
    - ES340 [es340_deliv]: a response the client validates and delivers
      on a stream is the conversion of the one response sent to it, for
      the verified method, preserved ([RespPreserved]); it answers the
      request that stream started.  Normal ([es335], [FinalSrc]): that
      request was validated by the front end and committed by the back
      end at the same position.  Early ([es336], [EarlySrc]): it has no
      back-end commit in any connection generation, and no validation is
      claimed: no commit witness is made up for an early response.
    - ES338 [es338_abort], [es338_send], [es338_fresh]: an aborted
      request's stream receives nothing more; frames go only to an
      eligible stream of the current generation; a new generation starts
      from the initial encoder state.
    - INV230 [Concl340], [es340]: the invariant, ES300's conclusion for
      the front end, and ES340 at every reachable state.

    Assumed: ES300's contracts ([Mo] .. [EfC]), ES321's codec contract
    ([Sy], [sy_init], [sy_step]), [HvC] (the front end's head validation
    and ES240's verification agree on the method; on the HTTP instance
    they are the same function), and the receiver's interim test
    [info_st] ([Hinfo]).  The back end answers each request with one
    response: no interim responses on the streaming path. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec.
From FvHttp Require H2Frame H2Msg H2Resp Response.
From FvHttp Require Import CompStream ESStream ESStreamLife ESStreamResp ESStreamRoute.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESFlow INVFlow
  ESFrame INVFrame ESFrameMain ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import ESXRoute ESRespConv ESXResp ESXSync.
Import ListNotations.

(** ** Decidable comparisons used by the joint guards *)
Fixpoint prefb (a b : bytes) : bool :=
  match a, b with
  | [], _ => true
  | x :: a', y :: b' => Byte.eqb x y && prefb a' b'
  | _ :: _, [] => false
  end.

Lemma prefb_ok a b : prefb a b = true -> prefix a b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [apply prefix_nil|apply prefix_nil|].
  apply andb_true_iff in H as (H1 & H2). rewrite (Byte.byte_dec_bl x y H1). destruct (IH b H2) as (c & ->). exists c. reflexivity.
Qed.

Fixpoint beqz (a b : bytes) : bool :=
  match a, b with [], [] => true | x :: a', y :: b' => Byte.eqb x y && beqz a' b' | _, _ => false end.

Lemma beqz_ok a b : beqz a b = true -> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as (H1 & H2). rewrite (Byte.byte_dec_bl x y H1), (IH b H2). reflexivity.
Qed.

Fixpoint feqz (a b : list field) : bool :=
  match a, b with
  | [], [] => true
  | (n, v) :: a', (n', v') :: b' => beqz n n' && beqz v v' && feqz a' b'
  | _, _ => false
  end.

Lemma feqz_ok a b : feqz a b = true -> a = b.
Proof.
  revert b. induction a as [|(n, v) a IH]; intros [|(n', v') b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as (H & H3). apply andb_true_iff in H as (H1 & H2).
  rewrite (beqz_ok _ _ H1), (beqz_ok _ _ H2), (IH b H3). reflexivity.
Qed.

Definition isRHead (r : rph) : bool := match r with RHead => true | _ => false end.
Definition isRDone (r : rph) : bool := match r with RDone => true | _ => false end.

(** ** ES334 (request side): what a step of the front end's streaming
    record does to a request's head and received body *)
Section LFacts.
Variables (H R B : Type).
Variable hv : list field -> option H.
Variable sfin : H -> bytes -> list field -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.
Variable iv : H -> bytes -> bool.
Variable slim : H -> nat.
Variable bp : mreader B byte.

Local Abbreviation LSTEP := (ESStreamLife.lstep (list field) H R (list field) B hv sfin Tf Tp iv slim bp true true true).
Local Abbreviation sR := (s_r H R B).

Lemma sr_setl s i r j : sR (setl H R B s i r) j = if Nat.eqb j i then Some r else sR s j.
Proof. reflexivity. Qed.

Lemma sr_setids s b g l : sR (setids H R B s b g l) = sR s.
Proof. reflexivity. Qed.

Lemma kill_facts s i r j r' : sR (kill H R B s i r) j = Some r' ->
  (j = i /\ l_h H R r' = l_h H R r /\ l_in H R r' = l_in H R r) \/ (j <> i /\ sR s j = Some r').
Proof.
  unfold kill. destruct (l_wr H R r) as [|w ws]; [destruct (l_c H R r) as [[b g]|]|];
    rewrite ?sr_setids, sr_setl; destruct (Nat.eqb_spec j i) as [->|N]; intros Ej;
    try (injection Ej as <-; left; auto); right; auto.
Qed.

(** A request's head and received body change only by its own [LHead]
    (from nothing to the validated head) and [LData] (the body grows by
    the chunk); a request that is new has neither. *)
Definition LFact (s : ls H R B) (e : ESStreamLife.lev (list field) (list field)) (j : nat) (r' : lr H R) : Prop :=
  (exists r, sR s j = Some r /\ l_h H R r' = l_h H R r /\ l_in H R r' = l_in H R r) \/
  (e = ESStreamLife.LStart (list field) (list field) j /\ l_h H R r' = None /\ l_in H R r' = []) \/
  (exists x, e = ESStreamLife.LHead (list field) (list field) j x /\ hv x = l_h H R r' /\ l_in H R r' = []) \/
  (exists r d, e = ESStreamLife.LData (list field) (list field) j d /\ sR s j = Some r /\ l_h H R r' = l_h H R r /\ l_in H R r' = l_in H R r ++ d).

Lemma lstep_facts s e s' j r' : LSTEP s e = Some s' -> sR s' j = Some r' -> LFact s e j r'.
Proof.
  intros Ls Ej. unfold LFact.
  destruct e as [i|i x|i d|i d|i t|i|i|i b|i n|i t|i|b|b g]; cbn [ESStreamLife.lstep] in Ls;
    repeat (match type of Ls with
            | context [match ?t with _ => _ end] => let E := fresh "E" in destruct t eqn:E
            | context [if ?c then _ else _] => let G := fresh "G" in destruct c eqn:G
            end; try discriminate Ls); injection Ls as <-;
    try (rewrite ?sr_setids, sr_setl in Ej; destruct (Nat.eqb_spec j i) as [->|N];
         [injection Ej as <-|left; exists r'; auto]);
    try (apply kill_facts in Ej as [(-> & Eh & Ei)|(N & Ej)];
         [left; eexists; split; [eassumption|rewrite Eh, Ei; split; reflexivity]|left; exists r'; auto]);
    try (left; exists r'; split; [exact Ej|auto]).
  all: first [ left; eexists; split; [eassumption|split; reflexivity]
             | right; left; split; [reflexivity|split; reflexivity]
             | right; right; left; eexists; split; [reflexivity|split; [cbn; first [eassumption|symmetry; eassumption]|reflexivity]]
             | right; right; right; do 2 eexists; split; [reflexivity|split; [eassumption|split; reflexivity]] ].
Qed.

End LFacts.

(** ** The front end's per-request facts and the HTTP/2 side's per-stream
    facts along one step *)
Section Keep.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.

Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).
Local Abbreviation run2 := (ESBi.brun lim d0 dec info qd0 qdec p W2).

(** The data the HTTP/2 server received on a stream, in order. *)
Definition dbody (y : qstr) : bytes := concat (map dcon (qgot y)).

Definition Kept (y y' : qstr) : Prop :=
  qsub y' = qsub y /\ (forall m, qmeth p y = Some m -> qmeth p y' = Some m) /\ prefix (qgot y) (qgot y').

Lemma kept_trans y1 y2 y3 : Kept y1 y2 -> Kept y2 y3 -> Kept y1 y3.
Proof.
  intros (S1 & M1 & P1) (S2 & M2 & P2). split; [congruence|]. split; [intros m M; exact (M2 m (M1 m M))|exact (prefix_trans _ _ _ P1 P2)].
Qed.

Lemma kept_body y y' : Kept y y' -> prefix (dbody y) (dbody y').
Proof. unfold dbody. intros (_ & _ & c & Ec). rewrite Ec, map_app, concat_app. apply prefix_app. Qed.

(** ES240's streams persist, keep their submission and verified method,
    and only gain received frames. *)
Lemma bstep_kept (s : bstate Q D E) e s' l x y : step2 s e = Some (s', l) -> qfind (bqs s) x = Some y ->
  exists y', qfind (bqs s') x = Some y' /\ Kept y y'.
Proof.
  intros H Y. destruct (qfind_in _ _ _ Y) as (Hy & Ky).
  assert (Rf : Kept y y) by (split; [reflexivity|split; [auto|apply prefix_refl]]).
  assert (Gen : forall x0 y0 y1, qfind (bqs s) x0 = Some y0 -> qkey y1 = x0 -> Kept y0 y1 ->
             exists y', qfind (qset (bqs s) x0 y1) x = Some y' /\ Kept y y').
  { intros x0 y0 y1 Y0 K1 Kp. destruct (keyeq x0 x) eqn:Ex.
    - apply keyeq_iff in Ex. rewrite Ex in Y0, K1 |- *. assert (Ey : y0 = y) by congruence. subst y0. exists y1. rewrite (qfind_qset_same _ _ _ _ Y K1). auto.
    - exists y. rewrite qfind_qset_other; [|exact K1|intros C; rewrite C, keyeq_refl in Ex; discriminate]. auto. }
  destruct e as [e0|k f|k|k o n|k]; cbn [ESBi.bstep] in H.
  - unfold bxstep in H. destruct (bx_ok p s e0); [|discriminate]. destruct (xstep _ _ _ _ _ _) as [(x', l0)|]; [|discriminate].
    injection H as <- _. exists y. cbn [bqs]. rewrite (qfind_app _ _ _ _ Y). auto.
  - destruct (qsend_shape s k f s' l H) as (sl & qc & y0 & st' & p' & _ & _ & _ & _ & Y0 & _ & _ & _ & _ & _ & -> & _).
    cbn [bqs]. apply (Gen _ y0 (qs_snd y0 p' f) Y0 (proj2 (qfind_in _ _ _ Y0))). split; [reflexivity|split; [auto|apply prefix_refl]].
  - destruct (qrecv_shape qdec p s k s' l H) as (sl & qc & f & rest & y0 & st1 & _ & _ & _ & _ & _ & Y0 & _ & _ & _ & Br).
    destruct Br as [(_ & -> & _)|(_ & _ & _ & ro' & e' & ev & blk & _ & Rest)]; [exists y; auto|].
    cbv zeta in Rest. destruct (qmsg (qlate (base (fl (bx s))) (k, sgen sl, xsid f)) y0 ev) as [[r m] evs] eqn:Qm. destruct Rest as (_ & Qs & _). rewrite Qs.
    apply (Gen _ y0 (qs_rcv y0 f r m evs) Y0 (proj2 (qfind_in _ _ _ Y0))).
    split; [reflexivity|split; [exact (fun mt M => qmsg_meth p y0 f _ ev r m evs mt Qm M)|apply prefix_app]].
  - unfold qupd in H. destruct (slot_at _ k) as [sl|]; [|discriminate]. destruct (nth_error (bqc s) k) as [qc|]; [|discriminate].
    destruct (_ && _ && _); [|discriminate]. destruct o as [sid|].
    + destruct (qfind (bqs s) _) as [y0|] eqn:Y0; [|discriminate]. injection H as <- _.
      cbn [bqs]. apply (Gen _ y0 (qs_upd y0 n) Y0 (proj2 (qfind_in _ _ _ Y0))). split; [reflexivity|split; [auto|apply prefix_refl]].
    + injection H as <- _. exists y. auto.
  - unfold qarr in H. destruct (slot_at _ k) as [sl|]; [|discriminate]. destruct (nth_error (bqc s) k) as [qc|]; [|discriminate].
    destruct (_ && _); [|discriminate]. destruct (qup qc) as [|(o, n) rest]; [discriminate|]. destruct o as [sid|].
    + destruct (qfind (bqs s) _) as [y0|] eqn:Y0; [|discriminate]. injection H as <- _.
      cbn [bqs]. apply (Gen _ y0 (qs_arr y0 n) Y0 (proj2 (qfind_in _ _ _ Y0))). split; [reflexivity|split; [auto|apply prefix_refl]].
    + injection H as <- _. exists y. auto.
Qed.

Lemma brun_kept (s : bstate Q D E) es s' ls x y : run2 s es = Some (s', ls) -> qfind (bqs s) x = Some y ->
  exists y', qfind (bqs s') x = Some y' /\ Kept y y'.
Proof.
  revert s ls y. induction es as [|e es IH]; cbn -[ESBi.bstep]; intros s ls y H Y.
  - injection H as <- _. exists y. split; [exact Y|]. split; [reflexivity|split; [auto|apply prefix_refl]].
  - destruct (step2 s e) as [(s1, l)|] eqn:E1; [|discriminate].
    destruct (run2 s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    destruct (bstep_kept s e s1 l x y E1 Y) as (y1 & Y1 & K1). destruct (IH s1 ls' y1 F Y1) as (y2 & Y2 & K2).
    exists y2. split; [exact Y2|exact (kept_trans _ _ _ K1 K2)].
Qed.

Lemma qmeth_at_kept (s s' : bstate Q D E) x m : (forall y, qfind (bqs s) x = Some y -> exists y', qfind (bqs s') x = Some y' /\ Kept y y') ->
  qmeth_at p (bqs s) x = Some m -> qmeth_at p (bqs s') x = Some m.
Proof.
  intros K M. unfold qmeth_at in *. destruct (qfind (bqs s) x) as [y|] eqn:Y; [|discriminate].
  destruct (K y eq_refl) as (y' & -> & _ & Km & _). exact (Km m M).
Qed.

End Keep.

(** ** ES331: the joint state *)
Section Joint.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
Variable Ex : Type.
Variable enc : Ex -> list field -> Ex * bytes.
Variable en0 : Ex.
Variable Sy : Ex -> D -> Prop.
Hypothesis sy_init : Sy en0 d0.
Hypothesis sy_step : forall e d fs, Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d'.

(** The streaming front end (ES300, ES306): heads and trailers are field
    lists, the stream record's keys are ES240's stream keys. *)
Variables (H R B P : Type).
Variable hv : list field -> option H.
Variable hd : R -> H.
Variable bd : R -> bytes.
Variable sfin : H -> bytes -> list field -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.
Variable iv : H -> bytes -> bool.
Variable slim : H -> nat.
Variable bp : mreader B byte.
Variable Obs : R -> B -> Prop.
Variable rf : B -> P.
Variable ef : bytes -> option P.
Hypotheses (Mo : Mono H Tp) (Pc : PrefixC H R hd bd Tf Tp) (Fc : FinC H R (list field) hd bd sfin).
Hypotheses (Iv : IVSound H R (list field) sfin iv) (Lc : LimC H R (list field) sfin Tf slim)
  (Fa : Faith H R (list field) B sfin Tf bp Obs) (St : Stab B bp).
Hypothesis EfC : ef [] = None.
(** The method of a validated head, and the back-end response as an
    HTTP/1.1 response. *)
Variable hm : H -> bytes.
Hypothesis HvC : forall fs h, hv fs = Some h -> hmeth p fs = Some (hm h).
Variable rof : P -> Response.response.

Local Abbreviation srs := (srs H R B P key).
Local Abbreviation sev := (sev (list field) (list field) key).
Local Abbreviation SSTEP := (sstep (list field) H R (list field) B P key hv sfin Tf Tp iv slim bp rf ef keyeq).
Local Abbreviation SRINV := (SRInv H R (list field) B P key sfin Tf Tp slim Obs rf).
Local Abbreviation sr := (sr H R B P key).
Local Abbreviation sm := (sm H R B P key).
Local Abbreviation sfw := (sfw H R B P key).
Local Abbreviation look := (look key).
Local Abbreviation rstep := (ESStreamResp.rstep (list field) H R (list field) B P hv sfin Tf Tp iv slim bp rf ef).
Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).
Local Abbreviation run2 := (ESBi.brun lim d0 dec info qd0 qdec p W2).
Local Abbreviation LSTEP := (ESStreamLife.lstep (list field) H R (list field) B hv sfin Tf Tp iv slim bp true true true).
Local Abbreviation lh := (l_h H R).
Local Abbreviation lin := (l_in H R).

Definition sR (W : srs) (j : nat) : option (lr H R) := s_r H R B (r_l H R B P (sr W)) j.

(** [zw]: the front end (requests, back-end responses, forwarding record);
    [zb]: ES240's bidirectional HTTP/2 execution; [zrt]: per forwarded
    entry of [sfw], the method and frames sent ([None]: not sent);
    [zen]: the encoder state per connection slot and generation. *)
Record zst := ZS { zw : srs; zb : bstate Q D E; zrt : list (key * option (bytes * P * list xframe)); zen : nat -> nat -> Ex }.

Inductive zev := ZB (e : bev Q) | ZW (e : sev) | ZSend.

Definition is_xsend (e : bev Q) : bool := match e with BX (XSend _ _) => true | _ => false end.

(** The HTTP/2 stream of front-end request [i]. *)
Definition zqs (b : bstate Q D E) (W : srs) (i : nat) : option qstr :=
  match look (sm W) i with Some x => qfind (bqs b) x | None => None end.

(** ES332–ES334: what the front end may do, given the HTTP/2 execution:
    start a request only for an existing HTTP/2 stream; accept a head only
    if it is that stream's verified header section; take body bytes only
    up to the DATA the stream received; validate only a request the
    stream received completely; abort only a request whose stream can no
    longer take a response. *)
Definition zguard (b : bstate Q D E) (W : srs) (e : sev) : bool :=
  match e with
  | SStart _ _ _ _ x => has (qfind (bqs b) x)
  | SR _ _ _ (RL _ _ (ESStreamLife.LHead _ _ i fs)) =>
      match zqs b W i with Some y => negb (isRHead (qph y)) && feqz (mhead (qacc y)) fs | None => false end
  | SR _ _ _ (RL _ _ (ESStreamLife.LData _ _ i d)) =>
      match zqs b W i, sR W i with Some y, Some r => prefb (lin r ++ d) (dbody y) | _, _ => false end
  | SR _ _ _ (RL _ _ (ESStreamLife.LEnd _ _ i t)) =>
      match zqs b W i, sR W i with
      | Some y, Some r => isRDone (qph y) && beqz (lin r) (dbody y) && feqz t (mtrail (qacc y))
      | _, _ => false
      end
  | SR _ _ _ (RL _ _ (ESStreamLife.LAbort _ _ i)) =>
      match look (sm W) i with Some x => negb (ESXRoute.elig b x) | None => false end
  | _ => true
  end.

(** The front end still serves stream [x]: its request was not aborted. *)
Definition zalive (W : srs) (x : key) : bool :=
  existsb (fun a => keyeq (snd a) x && selig H R B (r_l H R B P (sr W)) (fst a)) (sm W).

(** ES335, ES336: one joint step.  The HTTP/2 execution moves by ES240's
    steps, except that response frames are sent only by [ZSend]; the
    front end moves by ES306's steps under [zguard]; [ZSend] takes the
    next forwarded entry (final or early alike), converts it for the
    method ES240 verified on its stream, frames it with the stream's
    encoder state and sends the frames with ES240's own send step. *)
Definition zstep (Z : zst) (e : zev) : option zst :=
  match e with
  | ZB e0 =>
      if is_xsend e0 then None else
      match step2 (zb Z) e0 with Some (b', _) => Some (ZS (zw Z) b' (zrt Z) (zen Z)) | None => None end
  | ZW e0 =>
      if zguard (zb Z) (zw Z) e0 then
        match SSTEP (zw Z) e0 with Some W' => Some (ZS W' (zb Z) (zrt Z) (zen Z)) | None => None end
      else None
  | ZSend =>
      match nth_error (sfw (zw Z)) (length (zrt Z)) with
      | Some (x, r, _, el) =>
          let drop := Some (ZS (zw Z) (zb Z) (zrt Z ++ [(x, None)]) (zen Z)) in
          if el && zalive (zw Z) x && ESXRoute.elig (zb Z) x && gen_ok (zb Z) x then
            match qmeth_at p (bqs (zb Z)) x with
            | Some m =>
                match pframes p Ex enc (ksid x) (zen Z (kslot x) (kgen x)) m true (rof r) with
                | Some (e', F) =>
                    match run2 (zb Z) (sends (kslot x) F) with
                    | Some (b', _) => Some (ZS (zw Z) b' (zrt Z ++ [(x, Some (m, r, F))]) (updf Ex (zen Z) (kslot x) (kgen x) e'))
                    | None => None
                    end
                | None => drop
                end
            | None => drop
            end
          else drop
      | None => None
      end
  end.

Fixpoint zrun (Z : zst) (es : list zev) : option zst :=
  match es with [] => Some Z | e :: es' => match zstep Z e with Some Z' => zrun Z' es' | None => None end end.

Definition ZInit (Z : zst) : Prop :=
  zw Z = sr0 H R B P key /\ BInit d0 qd0 W2 (zb Z) /\ zrt Z = [] /\ zen Z = (fun _ _ => en0).

Inductive ZR : zst -> Prop :=
  | ZR0 Z : ZInit Z -> ZR Z
  | ZRS Z e Z' : ZR Z -> zstep Z e = Some Z' -> ZR Z'.

(** ES337: the plan of stream [x]: the responses sent to it, in order,
    each as a final item for its method. *)
Definition zsel (x : key) (a : key * option (bytes * P * list xframe)) : list (bool * bytes * Response.response) :=
  match a with (x', Some (m, r, _)) => if keyeq x x' then [(true, m, rof r)] else [] | _ => [] end.
Definition zitems (rt : list (key * option (bytes * P * list xframe))) (x : key) := flat_map (zsel x) rt.
Definition zplan (rt : list (key * option (bytes * P * list xframe))) (x : key) : list dev := concat (map (pev3 p) (zitems rt x)).

Lemma zplan_none rt x z : zplan (rt ++ [(x, None)]) z = zplan rt z.
Proof. unfold zplan, zitems. rewrite flat_map_app. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma zplan_some rt x m r F z :
  zplan (rt ++ [(x, Some (m, r, F))]) z = zplan rt z ++ (if keyeq z x then pev p m true (rof r) else []).
Proof.
  unfold zplan, zitems. rewrite flat_map_app, map_app, concat_app. cbn [flat_map zsel]. destruct (keyeq z x); cbn; rewrite ?app_nil_r; reflexivity.
Qed.

Lemma zplan_init x : zplan [] x = [].
Proof. reflexivity. Qed.

(** ** Facts of the front end's steps *)
Ltac zbreak Se :=
  repeat (match type of Se with
          | context [match ?t with _ => _ end] => let E := fresh "E" in destruct t eqn:E
          | context [if ?c then _ else _] => let G := fresh "G" in destruct c eqn:G
          end; try discriminate Se).

Lemma sstep_shape W e W' : SSTEP W e = Some W' ->
  ((sm W' = sm W /\ forall i x, e <> SStart _ _ _ i x) \/ exists i x, e = SStart _ _ _ i x /\ look (sm W) i = None /\ sm W' = sm W ++ [(i, x)]) /\
  exists l, sfw W' = sfw W ++ l.
Proof.
  intros Se. destruct W as [s m fc fe fw]. destruct e as [i x|e|b g|b g]; cbn [sstep ESStreamRoute.sr ESStreamRoute.sm ESStreamRoute.sfc ESStreamRoute.sfe ESStreamRoute.sfw] in Se.
  - destruct (ESStreamRoute.look key m i) eqn:Li; [cbn [andb] in Se; discriminate Se|]. destruct (existsb _ m); [cbn [andb negb] in Se; discriminate Se|]. cbn [andb negb] in Se.
    destruct (rstep s _) as [s'|]; [|discriminate Se]. injection Se as <-. cbn.
    split; [right; exists i, x; auto|exists []; rewrite app_nil_r; reflexivity].
  - destruct (is_start _ _ e); [discriminate Se|]. destruct (rstep s e); [|discriminate Se]. injection Se as <-. cbn.
    split; [left; split; [reflexivity|discriminate]|exists []; rewrite app_nil_r; reflexivity].
  - zbreak Se. injection Se as <-. cbn. split; [left; split; [reflexivity|discriminate]|eexists; reflexivity].
  - zbreak Se. injection Se as <-. cbn. split; [left; split; [reflexivity|discriminate]|eexists; reflexivity].
Qed.

(** ES332–ES334: along one front-end step, a request's head and received
    body change only by its own start, head or data event. *)
Lemma sstep_rfact W e W' j r' : SSTEP W e = Some W' -> sR W' j = Some r' ->
  (exists r, sR W j = Some r /\ lh r' = lh r /\ lin r' = lin r) \/
  (exists x, e = SStart _ _ _ j x /\ lh r' = None /\ lin r' = []) \/
  (exists fs, e = SR _ _ _ (RL _ _ (ESStreamLife.LHead _ _ j fs)) /\ hv fs = lh r' /\ lin r' = []) \/
  (exists r d, e = SR _ _ _ (RL _ _ (ESStreamLife.LData _ _ j d)) /\ sR W j = Some r /\ lh r' = lh r /\ lin r' = lin r ++ d).
Proof.
  intros Se Ej. unfold sR in *. destruct W as [s m fc fe fw]. destruct e as [i x|e|b g|b g]; cbn [sstep ESStreamRoute.sr ESStreamRoute.sm ESStreamRoute.sfc ESStreamRoute.sfe ESStreamRoute.sfw] in Se; cbn [ESStreamRoute.sr] in *.
  - destruct (ESStreamRoute.look key m i); [cbn [andb] in Se; discriminate Se|]. destruct (existsb _ m); [cbn [andb negb] in Se; discriminate Se|]. cbn [andb negb] in Se.
    destruct (rstep s _) as [s'|] eqn:Rs; [|discriminate Se]. injection Se as <-. cbn [ESStreamRoute.sr] in Ej.
    pose proof (proj_rstep (list field) H R (list field) B P hv sfin Tf Tp iv slim bp rf ef _ _ _ Rs) as Pr. cbn [levs flat_map app lrun] in Pr.
    destruct (LSTEP (r_l H R B P s) (ESStreamLife.LStart (list field) (list field) i)) as [l'|] eqn:Ls; [|discriminate Pr]. injection Pr as Pr. rewrite <- Pr in Ej.
    destruct (lstep_facts H R B hv sfin Tf Tp iv slim bp _ _ _ j r' Ls Ej) as [A|[(Ee & A)|[(x0 & Ee & _)|(r0 & d & Ee & _)]]];
      [left; exact A| |discriminate Ee|discriminate Ee].
    injection Ee as ->. right; left. exists x. auto.
  - destruct (is_start _ _ e) eqn:Is; [discriminate Se|]. destruct (rstep s e) as [s'|] eqn:Rs; [|discriminate Se].
    injection Se as <-. cbn [ESStreamRoute.sr] in Ej.
    pose proof (proj_rstep (list field) H R (list field) B P hv sfin Tf Tp iv slim bp rf ef _ _ _ Rs) as Pr.
    destruct e as [e0|b g|b g|b g|b g]; cbn [levs flat_map app lrun] in Pr; [|injection Pr as Pr; rewrite <- Pr in Ej; left; exists r'; auto..].
    destruct (LSTEP (r_l H R B P s) e0) as [l'|] eqn:Ls; [|discriminate Pr]. injection Pr as Pr. rewrite <- Pr in Ej.
    destruct (lstep_facts H R B hv sfin Tf Tp iv slim bp _ _ _ j r' Ls Ej) as [A|[(Ee & A)|[(x0 & Ee & A)|(r0 & d & Ee & A)]]].
    + left. exact A.
    + subst e0. discriminate Is.
    + subst e0. right; right; left. exists x0. auto.
    + subst e0. right; right; right. exists r0, d. auto.
  - zbreak Se. injection Se as <-. cbn [ESStreamRoute.sr] in Ej. left. exists r'. auto.
  - zbreak Se. injection Se as <-. cbn [ESStreamRoute.sr] in Ej. left. exists r'. auto.
Qed.

(** ** INV221–INV224: the joint invariant *)

(** INV222–INV224 and the forwarding record: every front-end request
    has a stream key, every key an HTTP/2 stream (INV222); a validated
    head's method is the stream's verified method (INV223); the body the
    front end took is a prefix of the DATA the stream received (INV224);
    each sent entry carries the stream's verified method and the frames
    of the conversion. *)
Definition ZCore (W : srs) (b : bstate Q D E) (rt : list (key * option (bytes * P * list xframe))) : Prop :=
  (forall j r, sR W j = Some r -> exists x, look (sm W) j = Some x) /\
  (forall j x, look (sm W) j = Some x -> exists y, qfind (bqs b) x = Some y) /\
  (forall j r x y h, sR W j = Some r -> look (sm W) j = Some x -> qfind (bqs b) x = Some y -> lh r = Some h -> qmeth p y = Some (hm h)) /\
  (forall j r x y, sR W j = Some r -> look (sm W) j = Some x -> qfind (bqs b) x = Some y -> prefix (lin r) (dbody y)) /\
  length rt <= length (sfw W) /\
  (forall n x o, nth_error rt n = Some (x, o) -> exists r f el, nth_error (sfw W) n = Some (x, r, f, el) /\
     forall m r' F, o = Some (m, r', F) -> r' = r /\ el = true /\ qmeth_at p (bqs b) x = Some m /\
       exists e1 e2, pframes p Ex enc (ksid x) e1 m true (rof r) = Some (e2, F)).

(** INV221 (with INV227: the codec stays in sync for the streams' plans). *)
Definition ZInv (Z : zst) : Prop :=
  SRINV (zw Z) /\ INVBi.BInv lim p W2 (zb Z) /\ ZCore (zw Z) (zb Z) (zrt Z) /\
  CSync dec info en0 Sy (zplan (zrt Z)) (zen Z) (bx (zb Z)).

Lemma zcsync_ext pl1 pl2 en (s : xstate Q D) : (forall x, pl1 x = pl2 x) ->
  CSync dec info en0 Sy pl1 en s -> CSync dec info en0 Sy pl2 en s.
Proof.
  intros Ep [Cn Fr Pl]. split; [|exact Fr|intros x Nx; apply Pl; rewrite Ep; exact Nx].
  intros k sl xc S L X. destruct (Cn k sl xc S L X) as (dend & EV & Rr & Se & Sr). exists dend, EV. split; [exact Rr|]. split; [exact Se|].
  intros y Hy K G Nb. rewrite <- Ep. exact (Sr y Hy K G Nb).
Qed.

Lemma zcore_kept W b b' rt : ZCore W b rt -> (forall x y, qfind (bqs b) x = Some y -> exists y', qfind (bqs b') x = Some y' /\ Kept p y y') ->
  ZCore W b' rt.
Proof.
  intros (I1 & I2 & Ih & Ib & Ln & Rt) K. split; [exact I1|].
  split; [intros j x L; destruct (I2 j x L) as (y & Y); destruct (K x y Y) as (y' & Y' & _); exists y'; exact Y'|].
  split.
  { intros j r x y' h Ej L Y' Eh. destruct (I2 j x L) as (y & Y). destruct (K x y Y) as (y'' & Y'' & _ & Km & _).
    rewrite Y' in Y''. injection Y'' as <-. exact (Km _ (Ih j r x y h Ej L Y Eh)). }
  split.
  { intros j r x y' Ej L Y'. destruct (I2 j x L) as (y & Y). destruct (K x y Y) as (y'' & Y'' & Kp).
    rewrite Y' in Y''. injection Y'' as <-. exact (prefix_trans _ _ _ (Ib j r x y Ej L Y) (kept_body p y y' Kp)). }
  split; [exact Ln|].
  intros n x o En. destruct (Rt n x o En) as (r & f & el & Ef & Eo). exists r, f, el. split; [exact Ef|].
  intros m r' F Eq. destruct (Eo m r' F Eq) as (A1 & A2 & A3 & A4). split; [exact A1|]. split; [exact A2|].
  split; [exact (qmeth_at_kept p b b' x m (K x) A3)|exact A4].
Qed.

Lemma zcore_snoc W b rt x r f el o : ZCore W b rt -> nth_error (sfw W) (length rt) = Some (x, r, f, el) ->
  (forall m r' F, o = Some (m, r', F) -> r' = r /\ el = true /\ qmeth_at p (bqs b) x = Some m /\
     exists e1 e2, pframes p Ex enc (ksid x) e1 m true (rof r) = Some (e2, F)) ->
  ZCore W b (rt ++ [(x, o)]).
Proof.
  intros (I1 & I2 & Ih & Ib & Ln & Rt) Ef Eo. do 4 (split; [assumption|]).
  split; [rewrite length_app; cbn; assert (length rt < length (sfw W)) by (apply nth_error_Some; congruence); lia|].
  intros n x' o' En. apply nth_snoc in En as [En|(-> & Ee)]; [exact (Rt n x' o' En)|]. injection Ee as <- <-.
  exists r, f, el. split; [exact Ef|exact Eo].
Qed.

Lemma zcore_w W b rt e W' : ZCore W b rt -> zguard b W e = true -> SSTEP W e = Some W' -> ZCore W' b rt.
Proof.
  intros (I1 & I2 & Ih & Ib & Ln & Rt) G Ss. destruct (sstep_shape W e W' Ss) as (Sm & l & Fw).
  assert (Lk : forall j x, look (sm W) j = Some x -> look (sm W') j = Some x).
  { intros j x L. destruct Sm as [(-> & _)|(i & x0 & _ & _ & ->)]; [exact L|]. apply look_app_some. exact L. }
  assert (Lb : forall j x, look (sm W') j = Some x -> look (sm W) j = Some x \/ (e = SStart _ _ _ j x /\ look (sm W) j = None)).
  { intros j x L. destruct Sm as [(Sm & _)|(i & x0 & Ee & Li & Sm)]; [left; rewrite <- Sm; exact L|].
    destruct (look (sm W) j) as [x1|] eqn:Lj.
    - left. rewrite Sm, (look_app_some _ _ _ _ _ Lj) in L. exact L.
    - right. rewrite Sm, (look_app_none _ _ i j x0 Lj) in L. destruct (Nat.eqb_spec i j) as [<-|N]; [|discriminate L].
      injection L as <-. auto. }
  (* the stream of a request that took a head or data is the one the guard read *)
  assert (Gs : forall j x, (forall i x0, e <> SStart _ _ _ i x0) -> look (sm W') j = Some x -> look (sm W) j = Some x).
  { intros j x Ns L. destruct (Lb j x L) as [L0|(Ee & _)]; [exact L0|exfalso; exact (Ns j x Ee)]. }
  split.
  { intros j r' Ej'. destruct (sstep_rfact W e W' j r' Ss Ej') as [(r & Ej & _)|[(x & Ee & _)|[(fs & Ee & _)|(r & d & Ee & Ej & _)]]].
    - destruct (I1 j r Ej) as (x & L). exists x. exact (Lk j x L).
    - subst e. destruct Sm as [(_ & Ns)|(i & x0 & Ee & Li & Sm)]; [exfalso; exact (Ns j x eq_refl)|].
      injection Ee as <- <-. exists x. rewrite Sm, (look_app_none _ _ j j x Li), Nat.eqb_refl. reflexivity.
    - subst e. cbn [zguard] in G. unfold zqs in G. destruct (look (sm W) j) as [x|] eqn:L; [|discriminate G].
      exists x. exact (Lk j x L).
    - destruct (I1 j r Ej) as (x & L). exists x. exact (Lk j x L). }
  split.
  { intros j x L. destruct (Lb j x L) as [L0|(Ee & _)]; [exact (I2 j x L0)|]. subst e. cbn [zguard] in G.
    destruct (qfind (bqs b) x) as [y|]; [exists y; reflexivity|discriminate G]. }
  split.
  { intros j r' x y h Ej' L Y Eh. destruct (sstep_rfact W e W' j r' Ss Ej') as [(r & Ej & Eh' & _)|[(x0 & Ee & Eh' & _)|[(fs & Ee & Ehv & _)|(r & d & Ee & Ej & Eh' & _)]]].
    - rewrite Eh' in Eh. destruct (I1 j r Ej) as (x1 & L1). rewrite (Lk j x1 L1) in L. injection L as <-. exact (Ih j r x1 y h Ej L1 Y Eh).
    - rewrite Eh' in Eh. discriminate Eh.
    - subst e. rewrite Eh in Ehv. cbn [zguard] in G. unfold zqs in G.
      rewrite (Gs j x ltac:(discriminate) L), Y in G. apply andb_true_iff in G as (G1 & G2). apply feqz_ok in G2.
      unfold qmeth. destruct (qph y); cbn in G1; try discriminate G1; rewrite G2; exact (HvC fs h Ehv).
    - rewrite Eh' in Eh. destruct (I1 j r Ej) as (x1 & L1). rewrite (Lk j x1 L1) in L. injection L as <-. exact (Ih j r x1 y h Ej L1 Y Eh). }
  split.
  { intros j r' x y Ej' L Y. destruct (sstep_rfact W e W' j r' Ss Ej') as [(r & Ej & _ & Ei)|[(x0 & Ee & _ & Ei)|[(fs & Ee & _ & Ei)|(r & d & Ee & Ej & _ & Ei)]]].
    - rewrite Ei. destruct (I1 j r Ej) as (x1 & L1). rewrite (Lk j x1 L1) in L. injection L as <-. exact (Ib j r x1 y Ej L1 Y).
    - rewrite Ei. apply prefix_nil.
    - rewrite Ei. apply prefix_nil.
    - subst e. rewrite Ei. cbn [zguard] in G. unfold zqs in G. rewrite (Gs j x ltac:(discriminate) L), Y, Ej in G. exact (prefb_ok _ _ G). }
  split; [rewrite Fw, length_app; lia|].
  intros n x o En. destruct (Rt n x o En) as (r & f & el & Ef & Eo). exists r, f, el. split; [|exact Eo].
  rewrite Fw, nth_error_app1; [exact Ef|apply nth_error_Some; congruence].
Qed.

Lemma zinv_init Z : ZInit Z -> ZInv Z.
Proof.
  intros (Ew & Bi & Er & En). destruct Z as [W b rt en]; cbn [zw zb zrt zen] in *. subst W rt en.
  split; [apply srinv_init|]. split; [eapply binv_init; exact Bi|].
  split; [|exact (csync_init d0 dec info en0 Sy sy_init (bx b) (proj1 Bi))].
  split; [intros j r Ej; discriminate Ej|]. split; [intros j x L; discriminate L|].
  split; [intros j r x y h Ej; discriminate Ej|]. split; [intros j r x y Ej; discriminate Ej|].
  split; [cbn; lia|]. intros [|n] x o En; discriminate En.
Qed.

(** INV229 (one step): every joint step keeps the invariant. *)
Theorem zinv_step Z e Z' : ZInv Z -> zstep Z e = Some Z' -> ZInv Z'.
Proof.
  intros (Si & Bi & Co & Cs) Zs. destruct Z as [W b rt en]. cbn [zw zb zrt zen] in *.
  destruct e as [e0|e0|]; cbn [zstep zw zb zrt zen] in Zs.
  - destruct (is_xsend e0) eqn:Xs; [discriminate Zs|]. destruct (step2 b e0) as [(b', l)|] eqn:S2; [|discriminate Zs].
    injection Zs as <-. split; [exact Si|]. split; [exact (binv_step lim d0 dec info qd0 qdec p W2 b e0 b' l Bi S2)|].
    split; [exact (zcore_kept W b b' rt Co (fun x y Y => bstep_kept lim d0 dec info qd0 qdec p W2 b e0 b' l x y S2 Y))|].
    apply (csync_step2 lim d0 dec info qd0 qdec p W2 en0 Sy sy_init _ _ b e0 b' l S2); [|exact (bi_x lim p W2 _ Bi)|exact Cs].
    intros k f ->. discriminate Xs.
  - destruct (zguard b W e0) eqn:G; [|discriminate Zs]. destruct (SSTEP W e0) as [W'|] eqn:Ss; [|discriminate Zs].
    injection Zs as <-. split; [exact (srinv_step (list field) H R (list field) B P key hv hd bd sfin Tf Tp iv slim bp Obs rf ef keyeq keyeq_iff
                                         Mo Pc Fc Iv Lc Fa St EfC W e0 W' Si Ss)|].
    split; [exact Bi|]. split; [exact (zcore_w W b rt e0 W' Co G Ss)|exact Cs].
  - destruct (nth_error (sfw W) (length rt)) as [[[[x r] f] el]|] eqn:Ef; [|discriminate Zs].
    assert (Drop : ZInv (ZS W b (rt ++ [(x, None)]) en)).
    { split; [exact Si|]. split; [exact Bi|]. split; [apply (zcore_snoc W b rt x r f el None Co Ef); discriminate|].
      apply (zcsync_ext (zplan rt)); [intros z; symmetry; apply zplan_none|exact Cs]. }
    destruct (el && zalive W x && ESXRoute.elig b x && gen_ok b x) eqn:C; [|injection Zs as <-; exact Drop].
    destruct (qmeth_at p (bqs b) x) as [m|] eqn:Qm; [|injection Zs as <-; exact Drop].
    destruct (pframes p Ex enc (ksid x) (en (kslot x) (kgen x)) m true (rof r)) as [(e', F)|] eqn:Pf; [|injection Zs as <-; exact Drop].
    destruct (run2 b (sends (kslot x) F)) as [(b', ls)|] eqn:Rn; [|discriminate Zs]. injection Zs as <-.
    apply andb_true_iff in C as (C & Go). apply andb_true_iff in C as (C & _). apply andb_true_iff in C as (El & _). subst el.
    pose proof (fun x0 y Y => brun_kept lim d0 dec info qd0 qdec p W2 b _ b' ls x0 y Rn Y) as K.
    split; [exact Si|]. split; [exact (binv_run lim d0 dec info qd0 qdec p W2 b _ b' ls Bi Rn)|].
    split.
    { apply (zcore_snoc W b' rt x r f true); [exact (zcore_kept W b b' rt Co K)|exact Ef|].
      intros m' r' F' Eq. injection Eq as <- <- <-. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (qmeth_at_kept p b b' x m (K x) Qm)|]. exists (en (kslot x) (kgen x)), e'. exact Pf. }
    apply (zcsync_ext (fun z => zplan rt z ++ (if keyeq z x then pev p m true (rof r) else []))); [intros z; symmetry; apply zplan_some|].
    exact (csync_sends lim d0 dec info qd0 qdec p W2 enc en0 Sy sy_step _ _ b x m true (rof r) e' F b' ls Cs Go Pf Rn).
Qed.

Lemma zrun_reach Z es Z' : ZR Z -> zrun Z es = Some Z' -> ZR Z'.
Proof.
  revert Z. induction es as [|e es IH]; intros Z Hr Rn; cbn in Rn; [injection Rn as <-; exact Hr|].
  destruct (zstep Z e) as [Z1|] eqn:S1; [|discriminate Rn]. exact (IH Z1 (ZRS Z e Z1 Hr S1) Rn).
Qed.

(** INV229: every reachable joint state satisfies the invariant. *)
Theorem zinv_reach Z : ZR Z -> ZInv Z.
Proof. intros Hr. induction Hr as [Z Hi|Z e Z' _ IH S]; [exact (zinv_init Z Hi)|exact (zinv_step Z e Z' IH S)]. Qed.

(** ** ES332–ES334: identity, method context and body at every reachable state *)

(** ES332, INV222: request [j] of the front end and HTTP/2 stream [x]
    correspond one to one; [x] is an ES240 stream whose core stream
    carries its original submission. *)
Theorem es332 Z j x : ZR Z -> look (sm (zw Z)) j = Some x ->
  (exists y, qfind (bqs (zb Z)) x = Some y /\ qkey y = x /\
     (exists t, In t (core_of (zb Z)) /\ skey t = x /\ ssub t = qsub y)) /\
  (forall j', look (sm (zw Z)) j' = Some x -> j' = j).
Proof.
  intros Hr L. destruct (zinv_reach Z Hr) as ((_ & Nf & Ns & _) & Bi & (_ & I2 & _) & _).
  destruct (I2 j x L) as (y & Y). destruct (shared_identity lim p W2 _ x y Bi Y) as (K & _ & C & _).
  split; [exists y; auto|]. intros j' L'. exact (nodup_snd_inj key _ j' j x Nf Ns (look_in _ _ _ _ L') (look_in _ _ _ _ L)).
Qed.

(** ES333, INV223: a head the front end validated carries the method
    ES240 verified on the request's own HTTP/2 stream. *)
Theorem es333 Z j r x y h : ZR Z -> sR (zw Z) j = Some r -> look (sm (zw Z)) j = Some x -> qfind (bqs (zb Z)) x = Some y ->
  lh r = Some h -> qmeth p y = Some (hm h) /\ exists g, RequestMethod p (zb Z) x g (hm h).
Proof.
  intros Hr Ej L Y Eh. destruct (zinv_reach Z Hr) as (_ & Bi & (_ & _ & Ih & _) & _).
  pose proof (Ih j r x y h Ej L Y Eh) as Qm. split; [exact Qm|].
  apply (meth_rm lim p W2 _ x (hm h) Bi). unfold qmeth_at. rewrite Y. exact Qm.
Qed.

(** ES334, INV224: the body the front end took is a prefix of the DATA
    the HTTP/2 stream received, which is the body of the stream's
    reassembled request while that is not bad. *)
Theorem es334 Z j r x y : ZR Z -> sR (zw Z) j = Some r -> look (sm (zw Z)) j = Some x -> qfind (bqs (zb Z)) x = Some y ->
  prefix (lin r) (dbody y) /\ (qph y <> RBad -> mbody (qacc y) = dbody y).
Proof.
  intros Hr Ej L Y. destruct (zinv_reach Z Hr) as (_ & Bi & (_ & _ & _ & Ib & _) & _).
  split; [exact (Ib j r x y Ej L Y)|]. destruct (qfind_in _ _ _ Y) as (Hy & _).
  pose proof (bi_rec lim p W2 _ Bi y Hy) as [_ _ _ Qb _]. exact Qb.
Qed.

(** ** ES335–ES337, ES340: the delivered response *)
Hypothesis Hinfo : forall fs, info fs = info_st fs.

Local Abbreviation rl := (fun W : srs => r_l H R B P (sr W)).

(** What a final (normal) response answers: a request the front end
    validated ([sfin]), wrote completely, and the back end committed at
    the same position. *)
Definition FinalSrc (W : srs) (j : nat) (rq : lr H R) (h : H) (r : P) : Prop :=
  exists b g k q m a e t, nth_error (s_ids H R B (rl W) b g) k = Some j /\ nth_error (s_bc H R B (rl W) b g) k = Some (m, a, e) /\
    l_q H R rq = Some q /\ sfin h (lin rq) t = Some q /\ l_wr H R rq = Tf q /\ Obs q m /\ r = rf m /\ k < r_dv H R B P (sr W) b g.

(** What an early response answers: the request the back end was reading
    when it answered on its connection generation, which has written
    bytes; no back-end commit of that request exists anywhere (INV226). *)
Definition EarlySrc (W : srs) (j : nat) (rq : lr H R) (r : P) : Prop :=
  exists b g, l_c H R rq = Some (b, g) /\ nth_error (s_ids H R B (rl W) b g) (length (s_bc H R B (rl W) b g)) = Some j /\
    r_stop H R B P (sr W) b g = true /\ l_wr H R rq <> [] /\ r_er H R B P (sr W) b g = Some r /\ r_ed H R B P (sr W) b g = true /\
    forall b' g' k, nth_error (s_ids H R B (rl W) b' g') k = Some j -> nth_error (s_bc H R B (rl W) b' g') k = None.

(** ES340 (delivery part): a response the HTTP/2 client validates and
    delivers on stream [x] is the conversion of the one response the
    front end sent to [x] ([zitems]): of the request [j] that [x] started,
    for the method ES240 verified on [x], which is the method of [j]'s
    validated head; the conversion preserves the response
    ([RespPreserved]).  A final response answers a validated, committed
    request (ES335); an early one answers a request without any commit,
    and nothing is claimed about its validation (ES336). *)
Definition Deliv340 (Z : zst) (x : key) (mt : bytes) (M : xmsg) : Prop :=
  exists n r f F j rq h y,
    nth_error (zrt Z) n = Some (x, Some (mt, r, F)) /\ zitems (zrt Z) x = [(true, mt, rof r)] /\
    nth_error (sfw (zw Z)) n = Some (x, r, f, true) /\
    look (sm (zw Z)) j = Some x /\ (forall j', look (sm (zw Z)) j' = Some x -> j' = j) /\
    sR (zw Z) j = Some rq /\ lh rq = Some h /\ hm h = mt /\
    qfind (bqs (zb Z)) x = Some y /\ prefix (lin rq) (dbody y) /\ (exists g, RequestMethod p (zb Z) x g mt) /\
    RespValid p mt M /\ cv_seq p mt [] (rof r) = Some M /\ RespPreserved mt [] (rof r) M /\
    (f = false -> FinalSrc (zw Z) j rq h r) /\ (f = true -> EarlySrc (zw Z) j rq r).

Lemma zitems_in rt x it : In it (zitems rt x) -> exists n m r F, it = (true, m, rof r) /\ nth_error rt n = Some (x, Some (m, r, F)).
Proof.
  unfold zitems. intros Hi. apply in_flat_map in Hi as (a & Ha & Hs). destruct a as [x' [((m, r), F)|]]; cbn in Hs; [|destruct Hs].
  destruct (keyeq x x') eqn:K; [|destruct Hs]. destruct Hs as [<-|[]]. apply keyeq_iff in K. subst x'.
  apply In_nth_error in Ha as (n & Hn). exists n, m, r, F. auto.
Qed.

Theorem es340_deliv Z e2 s' l x mt M : ZR Z -> step2 (zb Z) e2 = Some (s', l) -> bresp l = Some (x, mt, M) -> Deliv340 Z x mt M.
Proof.
  intros Hr S2 Br. destruct (zinv_reach Z Hr) as (Si & Bi & Co & Cs). pose proof Co as (I1 & I2 & Ih & Ib & _ & Rt).
  destruct Z as [W b rt en]. cbn [zw zb zrt zen] in *. unfold Deliv340. cbn [zw zb zrt zen].
  destruct (deliv_plan lim d0 dec info qd0 qdec p W2 en0 Sy _ _ b e2 s' l x mt M Bi Cs S2 Br) as (Hf & V & Qm).
  set (L := zitems rt x).
  assert (FL : Forall (ItemOK p) L).
  { apply Forall_forall. intros it Hit. destruct (zitems_in rt x it Hit) as (n & m & r & F & -> & En).
    destruct (Rt n x _ En) as (r0 & f & el & _ & Eo). destruct (Eo m r F eq_refl) as (-> & _ & _ & e1 & e2' & Pf).
    unfold ItemOK. unfold pframes, option_map in Pf. destruct (cv_final p m (rof r0)) as [xm|]; [exists xm; reflexivity|discriminate Pf]. }
  assert (Hf' : mfold info (RHead, mkXM [] [] [] []) (concat (map (pev3 p) L)) = (RDone, M)) by exact Hf.
  destruct (fold_items info p Hinfo [] L M FL Hf') as (pre & mt' & r' & EL & xm & l1 & Cf & Ci & EM).
  destruct pre as [|(m1, r1) pre].
  2: { exfalso. assert (Hin : In (false, m1, r1) L) by (rewrite EL; left; reflexivity).
       destruct (zitems_in rt x _ Hin) as (n & m & r & F & Ee & _). discriminate Ee. }
  cbn [map app] in EL. assert (Hin : In (true, mt', r') L) by (rewrite EL; left; reflexivity).
  destruct (zitems_in rt x _ Hin) as (n & m & r & F & Ee & En). injection Ee as -> ->.
  destruct (Rt n x _ En) as (r0 & f & el & Ef & Eo). destruct (Eo m r F eq_refl) as (-> & -> & Qm' & _).
  rewrite Qm in Qm'. injection Qm' as <-.
  assert (Sq : cv_seq p mt [] (rof r0) = Some M) by (cbn [map] in Ci; unfold cv_seq; rewrite Ci, Cf, EM; reflexivity).
  assert (Rm : exists g, RequestMethod p b x g mt) by exact (meth_rm lim p W2 b x mt Bi Qm).
  pose proof Si as ((Li & _) & _). pose proof Li as (Lr & Lid & Lnd & _).
  assert (Common : forall j rq, look (sm W) j = Some x -> sR W j = Some rq -> lh rq <> None ->
            exists h y, lh rq = Some h /\ hm h = mt /\ qfind (bqs b) x = Some y /\ prefix (lin rq) (dbody y)).
  { intros j rq Lj Ej Nh. destruct (lh rq) as [h|] eqn:Eh; [|contradiction]. destruct (I2 j x Lj) as (y & Y).
    pose proof (Ih j rq x y h Ej Lj Y Eh) as Qy. unfold qmeth_at in Qm. rewrite Y in Qm. rewrite Qm in Qy. injection Qy as Qy.
    exists h, y. split; [reflexivity|]. split; [symmetry; exact Qy|]. split; [exact Y|exact (Ib j rq x y Ej Lj Y)]. }
  destruct f.
  - destruct (early_route H R (list field) B P key sfin Tf Tp slim Obs rf W n x r0 true Si Ef)
      as (bb & g & j & rq & Eid & Ej & Ec & Est & Ew & _ & Er & Ed & Lj & Uj).
    assert (Nh : lh rq <> None).
    { intros Eh. destruct (Lr j rq Ej) as (L1 & _). destruct (L1 Eh) as (_ & _ & Ew0 & _). exact (Ew Ew0). }
    destruct (Common j rq Lj Ej Nh) as (h & y & Eh & Hm & Y & Pb).
    exists n, r0, true, F, j, rq, h, y. do 14 (split; [first [assumption|reflexivity|exact (cv_preserved p mt [] (rof r0) M Sq)]|]).
    split; [intros C; discriminate C|]. intros _. exists bb, g. do 6 (split; [assumption|]).
    intros b' g' k Ek. assert (Ik : In j (s_ids H R B (rl W) b' g')) by exact (nth_error_In _ _ Ek).
    apply Lid in Ik as (r2 & Ej2 & Ec2). unfold sR in Ej. cbn beta in Ej2. rewrite Ej in Ej2. injection Ej2 as <-. rewrite Ec in Ec2. injection Ec2 as <- <-.
    assert (Kk : k = length (s_bc H R B (rl W) bb g)).
    { apply (proj1 (NoDup_nth_error _) (Lnd bb g)); [apply nth_error_Some; congruence|congruence]. }
    subst k. apply nth_error_None. lia.
  - destruct (final_route H R (list field) B P key sfin Tf Tp slim Obs rf W n x r0 true Si Ef)
      as (bb & g & k & j & rq & q & mm & a & e & Eid & Ej & Ebc & Eq & Ewq & Ob & Erf & Lk & Lj & Uj).
    destruct (Lr j rq Ej) as (L1 & _ & _ & _ & L5 & _).
    assert (Nh : lh rq <> None) by (intros Eh; destruct (L1 Eh) as (_ & _ & _ & Eq0 & _); cbn in Eq; congruence).
    destruct (Common j rq Lj Ej Nh) as (h & y & Eh & Hm & Y & Pb).
    exists n, r0, false, F, j, rq, h, y. do 14 (split; [first [assumption|reflexivity|exact (cv_preserved p mt [] (rof r0) M Sq)]|]).
    split; [|intros C; discriminate C]. intros _.
    destruct (L5 q Eq) as (h2 & t & Eh2 & Fq). cbn in Eh2. rewrite Eh in Eh2. injection Eh2 as <-.
    exists bb, g, k, q, mm, a, e, t. repeat (split; [assumption|]). exact Lk.
Qed.

(** ES335: the normal path.  If the entry sent to [x] was a final
    response, the delivered message is its conversion for the verified
    method and it answers a validated, completely written request that the
    back end committed. *)
Corollary es335 Z e2 s' l x mt M : ZR Z -> step2 (zb Z) e2 = Some (s', l) -> bresp l = Some (x, mt, M) ->
  exists n r F j rq h, nth_error (zrt Z) n = Some (x, Some (mt, r, F)) /\ zitems (zrt Z) x = [(true, mt, rof r)] /\
    look (sm (zw Z)) j = Some x /\ sR (zw Z) j = Some rq /\ lh rq = Some h /\ hm h = mt /\
    cv_seq p mt [] (rof r) = Some M /\ RespPreserved mt [] (rof r) M /\
    (nth_error (sfw (zw Z)) n = Some (x, r, false, true) -> FinalSrc (zw Z) j rq h r).
Proof.
  intros Hr S2 Br. destruct (es340_deliv Z e2 s' l x mt M Hr S2 Br)
    as (n & r & f & F & j & rq & h & y & En & Zi & Ef & Lj & _ & Ej & Eh & Hm & _ & _ & _ & _ & Sq & Pr & Fs & _).
  exists n, r, F, j, rq, h. do 8 (split; [assumption|]). intros Ef'. rewrite Ef in Ef'. injection Ef' as ->. exact (Fs eq_refl).
Qed.

(** ES336: the early path.  If the entry sent to [x] was an early
    response, the delivered message is its conversion for the verified
    method of [x], it has a unique source request, and that request has
    no back-end commit anywhere; no validation is claimed. *)
Corollary es336 Z e2 s' l x mt M : ZR Z -> step2 (zb Z) e2 = Some (s', l) -> bresp l = Some (x, mt, M) ->
  exists n r F j rq h, nth_error (zrt Z) n = Some (x, Some (mt, r, F)) /\ zitems (zrt Z) x = [(true, mt, rof r)] /\
    look (sm (zw Z)) j = Some x /\ (forall j', look (sm (zw Z)) j' = Some x -> j' = j) /\
    sR (zw Z) j = Some rq /\ lh rq = Some h /\ hm h = mt /\
    cv_seq p mt [] (rof r) = Some M /\ RespPreserved mt [] (rof r) M /\
    (nth_error (sfw (zw Z)) n = Some (x, r, true, true) -> EarlySrc (zw Z) j rq r).
Proof.
  intros Hr S2 Br. destruct (es340_deliv Z e2 s' l x mt M Hr S2 Br)
    as (n & r & f & F & j & rq & h & y & En & Zi & Ef & Lj & Uj & Ej & Eh & Hm & _ & _ & _ & _ & Sq & Pr & _ & Es).
  exists n, r, F, j, rq, h. do 9 (split; [assumption|]). intros Ef'. rewrite Ef in Ef'. injection Ef' as ->. exact (Es eq_refl).
Qed.

(** ** ES338, INV228: abort, reset, connection close and generations *)

(** A request the front end aborted keeps its record and its stream, and
    from then on nothing is sent to its stream: every later forwarded
    entry for it is dropped. *)
Lemma zabort_step Z e Z' j r x : ZInv Z -> zstep Z e = Some Z' -> sR (zw Z) j = Some r -> l_ab H R r = true -> look (sm (zw Z)) j = Some x ->
  sR (zw Z') j = Some r /\ look (sm (zw Z')) j = Some x /\ exists l, zrt Z' = zrt Z ++ l /\ forall o, In (x, o) l -> o = None.
Proof.
  intros (Si & _ & _ & _) Zs Ej Ab Lj. pose proof Si as (Ri & Nf & Ns & _). destruct Z as [W b rt en]. cbn [zw zb zrt zen] in *.
  assert (Nil : exists l, rt = rt ++ l /\ forall o, In (x, o) l -> o = None) by (exists []; split; [rewrite app_nil_r; reflexivity|intros o []]).
  destruct e as [e0|e0|]; cbn [zstep zw zb zrt zen] in Zs.
  - destruct (is_xsend e0); [discriminate Zs|]. destruct (step2 b e0) as [(b', l)|]; [|discriminate Zs]. injection Zs as <-. cbn. auto.
  - destruct (zguard b W e0); [|discriminate Zs]. destruct (SSTEP W e0) as [W'|] eqn:Ss; [|discriminate Zs]. injection Zs as <-. cbn [zw zrt].
    destruct (sstep_shape W e0 W' Ss) as (Sm & _).
    split; [|split; [destruct Sm as [(-> & _)|(i & x0 & _ & _ & ->)]; [exact Lj|apply look_app_some; exact Lj]|exact Nil]].
    unfold sR in *. destruct W as [s m fc fe fw]. destruct e0 as [i x0|e0|bb g|bb g];
      cbn [sstep ESStreamRoute.sr ESStreamRoute.sm ESStreamRoute.sfc ESStreamRoute.sfe ESStreamRoute.sfw] in Ss; cbn [ESStreamRoute.sr] in *.
    + destruct (ESStreamRoute.look key m i); [cbn [andb] in Ss; discriminate Ss|]. destruct (existsb _ m); [cbn [andb negb] in Ss; discriminate Ss|].
      cbn [andb negb] in Ss. destruct (rstep s _) as [s'|] eqn:Rs; [|discriminate Ss]. injection Ss as <-. cbn [ESStreamRoute.sr].
      exact (r_keep_abort (list field) H R (list field) B P hv sfin Tf Tp iv slim bp Obs rf ef s _ s' j r Ri Rs Ej Ab).
    + destruct (is_start _ _ e0); [discriminate Ss|]. destruct (rstep s e0) as [s'|] eqn:Rs; [|discriminate Ss]. injection Ss as <-. cbn [ESStreamRoute.sr].
      exact (r_keep_abort (list field) H R (list field) B P hv sfin Tf Tp iv slim bp Obs rf ef s e0 s' j r Ri Rs Ej Ab).
    + zbreak Ss. injection Ss as <-. exact Ej.
    + zbreak Ss. injection Ss as <-. exact Ej.
  - destruct (nth_error (sfw W) (length rt)) as [[[[x' r'] f] el]|] eqn:Ef; [|discriminate Zs].
    assert (Drop : exists l, rt ++ [(x', None)] = rt ++ l /\ forall o, In (x, o) l -> o = None)
      by (exists [(x', None)]; split; [reflexivity|intros o [Eo|[]]; injection Eo as _ <-; reflexivity]).
    destruct (el && zalive W x' && ESXRoute.elig b x' && gen_ok b x') eqn:C; [|injection Zs as <-; cbn; auto].
    destruct (qmeth_at p (bqs b) x') as [m|]; [|injection Zs as <-; cbn; auto].
    destruct (pframes p Ex enc (ksid x') (en (kslot x') (kgen x')) m true (rof r')) as [(e', F)|]; [|injection Zs as <-; cbn; auto].
    destruct (run2 b (sends (kslot x') F)) as [(b', ls)|]; [|discriminate Zs]. injection Zs as <-. cbn [zw zrt].
    split; [exact Ej|]. split; [exact Lj|]. exists [(x', Some (m, r', F))]. split; [reflexivity|]. intros o [Eo|[]]. injection Eo as Ex' _.
    subst x'. exfalso. apply andb_true_iff in C as (C & _). apply andb_true_iff in C as (C & _). apply andb_true_iff in C as (_ & Al).
    unfold zalive in Al. apply existsb_exists in Al as ((j', x2) & Hj & Hs). apply andb_true_iff in Hs as (Kx & Sl). cbn [fst snd] in Kx, Sl.
    apply keyeq_iff in Kx. subst x2. rewrite (nodup_snd_inj key _ j' j x Nf Ns Hj (look_in _ _ _ _ Lj)) in Sl.
    unfold selig in Sl. unfold sR in Ej. rewrite Ej, Ab in Sl. discriminate Sl.
Qed.

Theorem es338_abort Z es Z' j r x : ZInv Z -> zrun Z es = Some Z' -> sR (zw Z) j = Some r -> l_ab H R r = true -> look (sm (zw Z)) j = Some x ->
  exists l, zrt Z' = zrt Z ++ l /\ forall o, In (x, o) l -> o = None.
Proof.
  revert Z. induction es as [|e es IH]; intros Z I Rn Ej Ab Lj; cbn in Rn.
  { injection Rn as <-. exists []. split; [rewrite app_nil_r; reflexivity|intros o []]. }
  destruct (zstep Z e) as [Z1|] eqn:S1; [|discriminate Rn].
  destruct (zabort_step Z e Z1 j r x I S1 Ej Ab Lj) as (Ej1 & Lj1 & l1 & E1 & B1).
  destruct (IH Z1 (zinv_step Z e Z1 I S1) Rn Ej1 Ab Lj1) as (l2 & E2 & B2).
  exists (l1 ++ l2). rewrite E2, E1, app_assoc. split; [reflexivity|]. intros o Hi. apply in_app_or in Hi as [Hi|Hi]; eauto.
Qed.

(** Frames are sent only to a stream that ES240 still lets take a
    response, in its own connection generation, whose request the front
    end still serves, for the method ES240 verified, from the encoder
    state of that slot and generation, with ES240's send step. *)
Theorem es338_send Z Z' x m r F : zstep Z ZSend = Some Z' -> zrt Z' = zrt Z ++ [(x, Some (m, r, F))] ->
  ESXRoute.elig (zb Z) x = true /\ gen_ok (zb Z) x = true /\ zalive (zw Z) x = true /\ qmeth_at p (bqs (zb Z)) x = Some m /\
  exists e' ls, pframes p Ex enc (ksid x) (zen Z (kslot x) (kgen x)) m true (rof r) = Some (e', F) /\
    run2 (zb Z) (sends (kslot x) F) = Some (zb Z', ls) /\ zen Z' = updf Ex (zen Z) (kslot x) (kgen x) e'.
Proof.
  intros Zs Er. destruct Z as [W b rt en]. cbn [zstep zw zb zrt zen] in *.
  destruct (nth_error (sfw W) (length rt)) as [[[[x' r'] f] el]|]; [|discriminate Zs].
  assert (Nd : forall Z0, Some (ZS W b (rt ++ [(x', None)]) en) = Some Z0 -> zrt Z0 = rt ++ [(x, Some (m, r, F))] -> False).
  { intros Z0 E0 E1. injection E0 as <-. cbn in E1. apply app_inv_head in E1. discriminate E1. }
  destruct (el && zalive W x' && ESXRoute.elig b x' && gen_ok b x') eqn:C; [|exfalso; exact (Nd Z' Zs Er)].
  destruct (qmeth_at p (bqs b) x') as [m'|] eqn:Qm; [|exfalso; exact (Nd Z' Zs Er)].
  destruct (pframes p Ex enc (ksid x') (en (kslot x') (kgen x')) m' true (rof r')) as [(e', F')|] eqn:Pf; [|exfalso; exact (Nd Z' Zs Er)].
  destruct (run2 b (sends (kslot x') F')) as [(b', ls)|] eqn:Rn; [|discriminate Zs]. injection Zs as <-. cbn in Er.
  apply app_inv_head in Er. injection Er as <- <- <- <-.
  apply andb_true_iff in C as (C & Go). apply andb_true_iff in C as (C & El). apply andb_true_iff in C as (_ & Al).
  split; [exact El|]. split; [exact Go|]. split; [exact Al|]. split; [exact Qm|]. exists e', ls. auto.
Qed.

(** INV228: a slot and generation that has no stream yet has the initial
    encoder state: a reopened connection starts from scratch, and nothing
    encoded for one generation reaches another. *)
Theorem es338_fresh Z k g : ZR Z -> (forall y, In y (xss (bx (zb Z))) -> kslot (xkey y) = k -> kgen (xkey y) = g -> False) -> zen Z k g = en0.
Proof. intros Hr N. destruct (zinv_reach Z Hr) as (_ & _ & _ & Cs). exact (cs_fresh _ _ _ _ _ _ _ Cs k g N). Qed.

(** ** ES337: the codec stays in sync on the streaming path *)
Theorem es337 Z : ZR Z -> CSync dec info en0 Sy (zplan (zrt Z)) (zen Z) (bx (zb Z)).
Proof. intros Hr. exact (proj2 (proj2 (proj2 (zinv_reach Z Hr)))). Qed.

(** ** ES340: the main theorem *)
Lemma rrun_app' s es1 es2 :
  ESStreamResp.rrun (list field) H R (list field) B P hv sfin Tf Tp iv slim bp rf ef s (es1 ++ es2) =
  match ESStreamResp.rrun (list field) H R (list field) B P hv sfin Tf Tp iv slim bp rf ef s es1 with
  | Some s' => ESStreamResp.rrun (list field) H R (list field) B P hv sfin Tf Tp iv slim bp rf ef s' es2
  | None => None
  end.
Proof. revert s. induction es1 as [|e es1 IH]; intros s; [reflexivity|]. cbn [app ESStreamResp.rrun]. destruct (rstep s e); [apply IH|reflexivity]. Qed.

Lemma sstep_rrun W e W' : SSTEP W e = Some W' ->
  exists es, ESStreamResp.rrun (list field) H R (list field) B P hv sfin Tf Tp iv slim bp rf ef (sr W) es = Some (sr W').
Proof.
  intros Se. destruct W as [s m fc fe fw]. destruct e as [i x|e|b g|b g];
    cbn [sstep ESStreamRoute.sr ESStreamRoute.sm ESStreamRoute.sfc ESStreamRoute.sfe ESStreamRoute.sfw] in Se; cbn [ESStreamRoute.sr].
  - destruct (ESStreamRoute.look key m i); [cbn [andb] in Se; discriminate Se|]. destruct (existsb _ m); [cbn [andb negb] in Se; discriminate Se|].
    cbn [andb negb] in Se. destruct (rstep s _) as [s'|] eqn:Rs; [|discriminate Se]. injection Se as <-.
    exists [RL _ _ (ESStreamLife.LStart _ _ i)]. cbn [ESStreamResp.rrun]. rewrite Rs. reflexivity.
  - destruct (is_start _ _ e); [discriminate Se|]. destruct (rstep s e) as [s'|] eqn:Rs; [|discriminate Se]. injection Se as <-.
    exists [e]. cbn [ESStreamResp.rrun]. rewrite Rs. reflexivity.
  - zbreak Se. injection Se as <-. exists []. reflexivity.
  - zbreak Se. injection Se as <-. exists []. reflexivity.
Qed.

Lemma zr_rrun Z : ZR Z -> exists es, ESStreamResp.rrun (list field) H R (list field) B P hv sfin Tf Tp iv slim bp rf ef (rs0 H R B P) es = Some (sr (zw Z)).
Proof.
  intros Hr. induction Hr as [Z (Ew & _)|Z e Z' _ (es & Ru) S].
  - exists []. rewrite Ew. reflexivity.
  - destruct Z as [W b rt en]. cbn [zw] in Ru. destruct e as [e0|e0|]; cbn [zstep zw zb zrt zen] in S.
    + destruct (is_xsend e0); [discriminate S|]. destruct (step2 b e0) as [(b', l)|]; [|discriminate S]. injection S as <-. exists es. exact Ru.
    + destruct (zguard b W e0); [|discriminate S]. destruct (SSTEP W e0) as [W'|] eqn:Ss; [|discriminate S]. injection S as <-.
      destruct (sstep_rrun W e0 W' Ss) as (es1 & R1). exists (es ++ es1). rewrite rrun_app', Ru. exact R1.
    + destruct (nth_error (sfw W) (length rt)) as [[[[x r] f] el]|]; [|discriminate S].
      destruct (_ && _ && _ && _); [|injection S as <-; exists es; exact Ru].
      destruct (qmeth_at p (bqs b) x) as [m|]; [|injection S as <-; exists es; exact Ru].
      destruct (pframes _ _ _ _ _ _ _ _) as [(e', F)|]; [|injection S as <-; exists es; exact Ru].
      destruct (run2 b _) as [(b', ls)|]; [|discriminate S]. injection S as <-. exists es. exact Ru.
Qed.

(** INV230: at every reachable state of the joint execution: the joint
    invariant (INV221–INV224, INV227); ES300's conclusion for the front
    end's request and response side; and every response the HTTP/2
    client validates and delivers is the conversion of the one response
    sent to its stream, owned by the request that stream started, with
    the normal and early guarantees kept apart (ES335, ES336). *)
Definition Concl340 (Z : zst) : Prop :=
  ZInv Z /\ Concl300 (list field) H R (list field) B P hv sfin Tf Tp iv slim bp Obs rf ef (sr (zw Z)) /\
  (forall e2 s' l x mt M, step2 (zb Z) e2 = Some (s', l) -> bresp l = Some (x, mt, M) -> Deliv340 Z x mt M).

Theorem es340 Z : ZR Z -> Concl340 Z.
Proof.
  intros Hr. split; [exact (zinv_reach Z Hr)|]. split.
  - destruct (zr_rrun Z Hr) as (es & Ru).
    exact (es300 (list field) H R (list field) B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef Mo Pc Fc Iv Lc Fa St EfC es _ Ru).
  - intros e2 s' l x mt M S2 Br. exact (es340_deliv Z e2 s' l x mt M Hr S2 Br).
Qed.

End Joint.
