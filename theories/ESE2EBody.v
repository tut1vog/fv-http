(** * ES-VI-F3 (file ESE2EBody): the whole body on the streaming normal path

    INV235 (strengthening of ES334 and of [Deliv340]'s body clause).  On
    the streaming joint execution of ES340 the front end's received body
    was only known to be a prefix of the DATA the HTTP/2 stream received.
    Here, once the front end has validated a request ([l_q] set by its
    [LEnd] step, under [zguard]), the two are equal for as long as the
    HTTP/2 stream's reassembled request is not bad:
    - [bstep_done]: a stream whose request is complete ([RDone]) or bad
      ([RBad]) either keeps its phase and its DATA, or becomes bad;
    - [lstep_qfact], [sstep_qfact]: a validated request keeps its body,
      and validation happens only by the request's own [LEnd];
    - [body_reach] (INV235): at every reachable state, for every validated
      request, either the stream's request is complete and the front
      end's body equals the DATA the stream received, or the stream's
      request is bad;
    - [es345_body]: a normal response delivery ([f = false], [FinalSrc])
      answers a request whose validated body, the body the front end
      took and the body of the stream's reassembled request are all the
      DATA the stream received, unless that stream's request is bad.
    The bad branch is not excluded: the model does not constrain the
    client to stop sending DATA after END_STREAM, and a later frame makes
    the server's stream request bad ([mblock], [mdata], [qlate]).  The
    early path keeps the prefix relation of [Deliv340]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDMsg
  ESRetry ESPool ESRes INVCore INVOblig ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC ESJoint INVJLife.
From FvHttp Require H2Frame H2Msg H2Resp.
From FvHttp Require Import INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESFlow INVFlow ESFrame INVFrame ESFrameMain
  ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXRoute ESRespConv ESXResp ESXSync.
From FvHttp Require Import ESStream ESStreamLife ESStreamResp ESStreamRoute ESXStream.
Import ListNotations.

(** ** ES240's streams: a complete or bad request stays so *)
Section Done.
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

Definition Fixed (y : qstr) : Prop := qph y = RDone \/ qph y = RBad.

(** From [y] to [y']: the phase and the DATA received stay, or the
    request becomes bad. *)
Definition DoneKept (y y' : qstr) : Prop := (qph y' = qph y /\ dbody y' = dbody y) \/ qph y' = RBad.

Lemma donekept_trans y1 y2 y3 : Fixed y1 -> DoneKept y1 y2 -> DoneKept y2 y3 -> DoneKept y1 y3.
Proof.
  intros _ [(P1 & B1)|P1] [(P2 & B2)|P2]; unfold DoneKept.
  - left. split; congruence.
  - right. exact P2.
  - right. congruence.
  - right. exact P2.
Qed.

Lemma donekept_fixed y y' : Fixed y -> DoneKept y y' -> Fixed y'.
Proof. intros [F|F] [(P & _)|P]; unfold Fixed; rewrite ?P, ?F; auto. Qed.

Lemma qmsg_done (qc : qconn E) f ro' e' ev blk late y r m evs :
  qrout qdec qc f = QOk ro' e' ev blk -> qmsg late y ev = (r, m, evs) -> Fixed y ->
  DoneKept y (qs_rcv y f r m evs).
Proof.
  intros Ro Qm Fx. unfold DoneKept, dbody. cbn [qph qgot qs_rcv].
  destruct ev as [v|].
  - right. unfold qmsg in Qm. destruct late; [injection Qm as <- _ _; reflexivity|].
    destruct (mev _ (qph y, qacc y) v) as [r0 m0] eqn:Mv. injection Qm as <- _ _.
    destruct Fx as [Fx|Fx]; rewrite Fx in Mv; destruct v as [es fs|es d]; cbn in Mv; injection Mv as <- _; reflexivity.
  - left. cbn in Qm. injection Qm as <- _ _. split; [reflexivity|].
    unfold qrout in Ro. assert (Dc : dcon f = []).
    { unfold dcon. destruct (xk f) as [fr eh es pd|fr eh|d es pd]; [reflexivity|reflexivity|discriminate Ro]. }
    rewrite map_app, concat_app. cbn. rewrite Dc. rewrite !app_nil_r. reflexivity.
Qed.

Lemma bstep_done (s : bstate Q D E) e s' l x y : step2 s e = Some (s', l) -> qfind (bqs s) x = Some y -> Fixed y ->
  exists y', qfind (bqs s') x = Some y' /\ DoneKept y y'.
Proof.
  intros H Y Fx. destruct (qfind_in _ _ _ Y) as (Hy & Ky).
  assert (Rf : DoneKept y y) by (left; split; reflexivity).
  assert (Gen : forall x0 y0 y1, qfind (bqs s) x0 = Some y0 -> qkey y1 = x0 -> (Fixed y0 -> DoneKept y0 y1) ->
             exists y', qfind (qset (bqs s) x0 y1) x = Some y' /\ DoneKept y y').
  { intros x0 y0 y1 Y0 K1 Kp. destruct (keyeq x0 x) eqn:Ex.
    - apply keyeq_iff in Ex. rewrite Ex in Y0, K1 |- *. assert (Ey : y0 = y) by congruence. subst y0. exists y1. rewrite (qfind_qset_same _ _ _ _ Y K1). auto.
    - exists y. rewrite qfind_qset_other; [|exact K1|intros C; rewrite C, keyeq_refl in Ex; discriminate]. auto. }
  destruct e as [e0|k f|k|k o n|k]; cbn [ESBi.bstep] in H.
  - unfold bxstep in H. destruct (bx_ok p s e0); [|discriminate]. destruct (xstep _ _ _ _ _ _) as [(x', l0)|]; [|discriminate].
    injection H as <- _. exists y. cbn [bqs]. rewrite (qfind_app _ _ _ _ Y). auto.
  - destruct (qsend_shape s k f s' l H) as (sl & qc & y0 & st' & p' & _ & _ & _ & _ & Y0 & _ & _ & _ & _ & _ & -> & _).
    cbn [bqs]. apply (Gen _ y0 (qs_snd y0 p' f) Y0 (proj2 (qfind_in _ _ _ Y0))). intros _. left. split; reflexivity.
  - destruct (qrecv_shape qdec p s k s' l H) as (sl & qc & f & rest & y0 & st1 & _ & _ & _ & _ & _ & Y0 & _ & _ & _ & Br).
    destruct Br as [(_ & -> & _)|(_ & _ & _ & ro' & e' & ev & blk & Ro & Rest)]; [exists y; auto|].
    cbv zeta in Rest. destruct (qmsg (qlate (base (fl (bx s))) (k, sgen sl, xsid f)) y0 ev) as [[r m] evs] eqn:Qm. destruct Rest as (_ & Qs & _). rewrite Qs.
    apply (Gen _ y0 (qs_rcv y0 f r m evs) Y0 (proj2 (qfind_in _ _ _ Y0))). exact (qmsg_done qc f ro' e' ev blk _ y0 r m evs Ro Qm).
  - unfold qupd in H. destruct (slot_at _ k) as [sl|]; [|discriminate]. destruct (nth_error (bqc s) k) as [qc|]; [|discriminate].
    destruct (_ && _ && _); [|discriminate]. destruct o as [sid|].
    + destruct (qfind (bqs s) _) as [y0|] eqn:Y0; [|discriminate]. injection H as <- _.
      cbn [bqs]. apply (Gen _ y0 (qs_upd y0 n) Y0 (proj2 (qfind_in _ _ _ Y0))). intros _. left. split; reflexivity.
    + injection H as <- _. exists y. auto.
  - unfold qarr in H. destruct (slot_at _ k) as [sl|]; [|discriminate]. destruct (nth_error (bqc s) k) as [qc|]; [|discriminate].
    destruct (_ && _); [|discriminate]. destruct (qup qc) as [|(o, n) rest]; [discriminate|]. destruct o as [sid|].
    + destruct (qfind (bqs s) _) as [y0|] eqn:Y0; [|discriminate]. injection H as <- _.
      cbn [bqs]. apply (Gen _ y0 (qs_arr y0 n) Y0 (proj2 (qfind_in _ _ _ Y0))). intros _. left. split; reflexivity.
    + injection H as <- _. exists y. auto.
Qed.

Lemma brun_done (s : bstate Q D E) es s' ls x y : run2 s es = Some (s', ls) -> qfind (bqs s) x = Some y -> Fixed y ->
  exists y', qfind (bqs s') x = Some y' /\ DoneKept y y'.
Proof.
  revert s ls y. induction es as [|e es IH]; cbn -[ESBi.bstep]; intros s ls y H Y Fx.
  - injection H as <- _. exists y. split; [exact Y|left; split; reflexivity].
  - destruct (step2 s e) as [(s1, l)|] eqn:E1; [|discriminate].
    destruct (run2 s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    destruct (bstep_done s e s1 l x y E1 Y Fx) as (y1 & Y1 & K1).
    destruct (IH s1 ls' y1 F Y1 (donekept_fixed y y1 Fx K1)) as (y2 & Y2 & K2).
    exists y2. split; [exact Y2|exact (donekept_trans _ _ _ Fx K1 K2)].
Qed.

End Done.

(** ** The front end: a validated request keeps its body *)
Section QFacts.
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
Local Abbreviation lq := (ESStreamLife.l_q H R).
Local Abbreviation lin := (ESStreamLife.l_in H R).

Lemma kill_q s i r j r' : sR (kill H R B s i r) j = Some r' ->
  (j = i /\ lq r' = lq r /\ lin r' = lin r) \/ (j <> i /\ sR s j = Some r').
Proof.
  unfold kill. destruct (ESStreamLife.l_wr H R r) as [|w ws]; [destruct (ESStreamLife.l_c H R r) as [[b g]|]|];
    rewrite ?sr_setids, sr_setl; destruct (Nat.eqb_spec j i) as [->|N]; intros Ej;
    try (injection Ej as <-; left; auto); right; auto.
Qed.

(** A request is validated only by its own [LEnd], which keeps its body;
    a validated request keeps its body. *)
Definition QFact (s : ls H R B) (e : ESStreamLife.lev (list field) (list field)) (j : nat) (r' : lr H R) : Prop :=
  (exists r, sR s j = Some r /\ lq r <> None /\ lin r' = lin r) \/
  (exists t r, e = ESStreamLife.LEnd (list field) (list field) j t /\ sR s j = Some r /\ lin r' = lin r).

Lemma lstep_qfact s e s' j r' : LSTEP s e = Some s' -> sR s' j = Some r' -> lq r' <> None -> QFact s e j r'.
Proof.
  intros Ls Ej Nq. unfold QFact.
  destruct e as [i|i x|i d|i d|i t|i|i|i b|i n|i t|i|b|b g]; cbn [ESStreamLife.lstep] in Ls;
    repeat (match type of Ls with
            | context [match ?t with _ => _ end] => let E := fresh "E" in destruct t eqn:E
            | context [if ?c then _ else _] => let G := fresh "G" in destruct c eqn:G
            end; try discriminate Ls); injection Ls as <-;
    try (rewrite ?sr_setids, sr_setl in Ej; destruct (Nat.eqb_spec j i) as [->|N];
         [injection Ej as <-|left; exists r'; split; [exact Ej|split; [exact Nq|reflexivity]]]);
    try (apply kill_q in Ej as [(-> & Eq & Ei)|(N & Ej)];
         [left; eexists; split; [eassumption|split; [rewrite <- Eq; exact Nq|exact Ei]]
         |left; exists r'; split; [exact Ej|split; [exact Nq|reflexivity]]]);
    try (left; exists r'; split; [exact Ej|split; [exact Nq|reflexivity]]);
    cbn [ESStreamLife.l_q ESStreamLife.l_in] in Nq |- *; try (exfalso; exact (Nq eq_refl)).
  all: first [ left; eexists; split; [eassumption|split; [cbn; first [discriminate|exact Nq]|reflexivity]]
             | right; do 2 eexists; split; [reflexivity|split; [eassumption|reflexivity]] ].
Qed.

End QFacts.

(** ** INV235: the joint streaming execution *)
Section Body.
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
Variable hm : H -> bytes.
Hypothesis HvC : forall fs h, hv fs = Some h -> hmeth p fs = Some (hm h).
Variable rof : P -> Response.response.
Hypothesis Hinfo : forall fs, info fs = info_st fs.

Local Abbreviation zst := (@zst Q D E Ex H R B P).
Local Abbreviation zw := (@zw Q D E Ex H R B P).
Local Abbreviation zb := (@zb Q D E Ex H R B P).
Local Abbreviation zrt := (@zrt Q D E Ex H R B P).
Local Abbreviation srs := (ESStreamRoute.srs H R B P key).
Local Abbreviation sm := (ESStreamRoute.sm H R B P key).
Local Abbreviation sfw := (ESStreamRoute.sfw H R B P key).
Local Abbreviation look := (ESStreamRoute.look key).
Local Abbreviation sR := (ESXStream.sR H R B P).
Local Abbreviation lh := (ESStreamLife.l_h H R).
Local Abbreviation lin := (ESStreamLife.l_in H R).
Local Abbreviation lq := (ESStreamLife.l_q H R).
Local Abbreviation ZRx := (@ZR Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 H R B P hv sfin Tf Tp iv slim bp rf ef rof).
Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).
Local Abbreviation SSTEP := (sstep (list field) H R (list field) B P key hv sfin Tf Tp iv slim bp rf ef keyeq).
Local Abbreviation LSTEP := (ESStreamLife.lstep (list field) H R (list field) B hv sfin Tf Tp iv slim bp true true true).

Local Ltac zbreak Se :=
  repeat (match type of Se with
          | context [match ?t with _ => _ end] => let E := fresh "E" in destruct t eqn:E
          | context [if ?c then _ else _] => let G := fresh "G" in destruct c eqn:G
          end; try discriminate Se).

Lemma sstep_qfact W e W' j r' : SSTEP W e = Some W' -> sR W' j = Some r' -> lq r' <> None ->
  (exists r, sR W j = Some r /\ lq r <> None /\ lin r' = lin r) \/
  (exists t r, e = SR _ _ _ (RL _ _ (ESStreamLife.LEnd _ _ j t)) /\ sR W j = Some r /\ lin r' = lin r).
Proof.
  intros Se Ej Nq. unfold sR in *. destruct W as [s m fc fe fw]. destruct e as [i x|e|b g|b g]; cbn [sstep ESStreamRoute.sr ESStreamRoute.sm ESStreamRoute.sfc ESStreamRoute.sfe ESStreamRoute.sfw] in Se; cbn [ESStreamRoute.sr] in *.
  - destruct (ESStreamRoute.look key m i); [cbn [andb] in Se; discriminate Se|]. destruct (existsb _ m); [cbn [andb negb] in Se; discriminate Se|]. cbn [andb negb] in Se.
    destruct (rstep (list field) H R (list field) B P hv sfin Tf Tp iv slim bp rf ef s _) as [s'|] eqn:Rs; [|discriminate Se]. injection Se as <-. cbn [ESStreamRoute.sr] in Ej.
    pose proof (proj_rstep (list field) H R (list field) B P hv sfin Tf Tp iv slim bp rf ef _ _ _ Rs) as Pr. cbn [levs flat_map app lrun] in Pr.
    destruct (LSTEP (r_l H R B P s) (ESStreamLife.LStart (list field) (list field) i)) as [l'|] eqn:Ls; [|discriminate Pr]. injection Pr as Pr. rewrite <- Pr in Ej.
    destruct (lstep_qfact H R B hv sfin Tf Tp iv slim bp _ _ _ j r' Ls Ej Nq) as [A|(t & r0 & Ee & _)]; [left; exact A|discriminate Ee].
  - destruct (is_start _ _ e) eqn:Is; [discriminate Se|].
    destruct (rstep (list field) H R (list field) B P hv sfin Tf Tp iv slim bp rf ef s e) as [s'|] eqn:Rs; [|discriminate Se].
    injection Se as <-. cbn [ESStreamRoute.sr] in Ej.
    pose proof (proj_rstep (list field) H R (list field) B P hv sfin Tf Tp iv slim bp rf ef _ _ _ Rs) as Pr.
    destruct e as [e0|b g|b g|b g|b g]; cbn [levs flat_map app lrun] in Pr; [|injection Pr as Pr; rewrite <- Pr in Ej; left; exists r'; auto..].
    destruct (LSTEP (r_l H R B P s) e0) as [l'|] eqn:Ls; [|discriminate Pr]. injection Pr as Pr. rewrite <- Pr in Ej.
    destruct (lstep_qfact H R B hv sfin Tf Tp iv slim bp _ _ _ j r' Ls Ej Nq) as [A|(t & r0 & Ee & A)].
    + left. exact A.
    + subst e0. right. exists t, r0. auto.
  - zbreak Se. injection Se as <-. cbn [ESStreamRoute.sr] in Ej. left. exists r'. auto.
  - zbreak Se. injection Se as <-. cbn [ESStreamRoute.sr] in Ej. left. exists r'. auto.
Qed.

(** INV235: at every reachable state, a validated request's body is the
    DATA its HTTP/2 stream received, while the stream's request is
    complete; otherwise that request is bad. *)
Definition VBody (Z : zst) : Prop :=
  forall j rq x y, sR (zw Z) j = Some rq -> lq rq <> None -> look (sm (zw Z)) j = Some x -> qfind (bqs (zb Z)) x = Some y ->
    (qph y = RDone /\ lin rq = dbody y) \/ qph y = RBad.

Lemma vbody_fixed Z j rq x y : VBody Z -> sR (zw Z) j = Some rq -> lq rq <> None -> look (sm (zw Z)) j = Some x ->
  qfind (bqs (zb Z)) x = Some y -> Fixed y.
Proof. intros V Ej Nq L Y. destruct (V j rq x y Ej Nq L Y) as [(Pd & _)|Pb]; [left; exact Pd|right; exact Pb]. Qed.

Lemma vbody_bq Z Z' : zw Z' = zw Z -> (forall j x, look (sm (zw Z)) j = Some x -> exists y, qfind (bqs (zb Z)) x = Some y) ->
  (forall x y, qfind (bqs (zb Z)) x = Some y -> Fixed y -> exists y', qfind (bqs (zb Z')) x = Some y' /\ DoneKept y y') ->
  VBody Z -> VBody Z'.
Proof.
  intros Ew I2 K V j rq x y' Ej Nq L Y'. rewrite Ew in Ej, L. destruct (I2 j x L) as (y & Y).
  pose proof (vbody_fixed Z j rq x y V Ej Nq L Y) as Fx. destruct (K x y Y Fx) as (y1 & Y1 & Kp).
  rewrite Y' in Y1. injection Y1 as <-.
  destruct (V j rq x y Ej Nq L Y) as [(Pd & Eb)|Pb]; destruct Kp as [(Ph & Bd)|Pb'].
  - left. split; congruence.
  - right. exact Pb'.
  - right. congruence.
  - right. exact Pb'.
Qed.

Lemma vbody_step Z e Z' : ZRx Z -> VBody Z -> zstep lim d0 dec info qd0 qdec p W2 Ex enc H R B P hv sfin Tf Tp iv slim bp rf ef rof Z e = Some Z' -> VBody Z'.
Proof.
  intros Hr V S. destruct (zinv_reach lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy sy_init sy_step H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
    Mo Pc Fc Iv Lc Fa St EfC hm HvC rof Z Hr) as (_ & _ & (I1 & I2 & _) & _).
  destruct Z as [W b rt en]. cbn [ESXStream.zw ESXStream.zb ESXStream.zrt ESXStream.zen] in *.
  destruct e as [e0|e0|]; cbn [zstep ESXStream.zw ESXStream.zb ESXStream.zrt ESXStream.zen] in S.
  - destruct (ESXStream.is_xsend e0); [discriminate S|]. destruct (step2 b e0) as [(b', l)|] eqn:S2; [|discriminate S]. injection S as <-.
    refine (vbody_bq (ESXStream.ZS Ex H R B P W b rt en) (ESXStream.ZS Ex H R B P W b' rt en) eq_refl I2 _ V). intros x y Y Fx. exact (bstep_done lim d0 dec info qd0 qdec p W2 b e0 b' l x y S2 Y Fx).
  - destruct (zguard H R B P b W e0) eqn:G; [|discriminate S]. destruct (SSTEP W e0) as [W'|] eqn:Se; [|discriminate S]. injection S as <-.
    intros j rq x y Ej Nq L Y. cbn [ESXStream.zw ESXStream.zb] in *.
    destruct (sstep_shape H R B P hv sfin Tf Tp iv slim bp rf ef W e0 W' Se) as (Sm & _).
    destruct (sstep_qfact W e0 W' j rq Se Ej Nq) as [(r & Ej0 & Nq0 & Ei)|(t & r & Ee & Ej0 & Ei)].
    + destruct (I1 j r Ej0) as (x0 & L0).
      assert (L1 : look (sm W') j = Some x0).
      { destruct Sm as [(-> & _)|(i & x' & _ & _ & ->)]; [exact L0|exact (look_app_some _ _ _ _ _ L0)]. }
      rewrite L in L1. injection L1 as <-. rewrite Ei. exact (V j r x y Ej0 Nq0 L0 Y).
    + subst e0. destruct Sm as [(Sm & _)|(i & x' & Ee & _)]; [|discriminate Ee]. rewrite Sm in L.
      cbn [zguard] in G. unfold zqs in G. rewrite L, Y, Ej0 in G.
      apply andb_true_iff in G as (G & _). apply andb_true_iff in G as (G1 & G2).
      left. split; [destruct (qph y); first [reflexivity|discriminate G1]|]. rewrite Ei. exact (beqz_ok _ _ G2).
  - destruct (nth_error (sfw W) (length rt)) as [[[[x r] f] el]|]; [|discriminate S].
    assert (Same : forall b', b' = b -> VBody (ESXStream.ZS Ex H R B P W b' (rt ++ [(x, None)]) en)).
    { intros b' ->. refine (vbody_bq (ESXStream.ZS Ex H R B P W b rt en) _ eq_refl I2 _ V). intros x0 y Y _. exists y. split; [exact Y|left; split; reflexivity]. }
    destruct (_ && _ && _ && _); [|injection S as <-; exact (Same b eq_refl)].
    destruct (qmeth_at p (bqs b) x) as [m|]; [|injection S as <-; exact (Same b eq_refl)].
    destruct (pframes p Ex enc _ _ m true (rof r)) as [(e', F)|]; [|injection S as <-; exact (Same b eq_refl)].
    destruct (ESBi.brun lim d0 dec info qd0 qdec p W2 b _) as [(b', ls)|] eqn:Rn; [|discriminate S]. injection S as <-.
    refine (vbody_bq (ESXStream.ZS Ex H R B P W b rt en) (ESXStream.ZS Ex H R B P W b' (rt ++ [(x, Some (m, r, F))]) _) eq_refl I2 _ V). intros x0 y Y Fx. exact (brun_done lim d0 dec info qd0 qdec p W2 b _ b' ls x0 y Rn Y Fx).
Qed.

Theorem body_reach Z : ZRx Z -> VBody Z.
Proof.
  intros Hr. induction Hr as [Z Hi|Z e Z' Hr IH S].
  - destruct Hi as (Hw & _). intros j rq x y Ej. rewrite Hw in Ej. discriminate Ej.
  - exact (vbody_step Z e Z' Hr IH S).
Qed.

(** INV235 for one validated request: the body the front end took, the
    body of the request it validated and the body of the HTTP/2 stream's
    reassembled request are all the DATA the stream received, unless the
    stream's request is bad. *)
Theorem inv235_body Z j rq q h t x y : ZRx Z -> sR (zw Z) j = Some rq -> lq rq = Some q -> sfin h (lin rq) t = Some q ->
  look (sm (zw Z)) j = Some x -> qfind (bqs (zb Z)) x = Some y ->
  bd q = lin rq /\
  ((qph y = RDone /\ lin rq = dbody y /\ bd q = dbody y /\ mbody (qacc y) = dbody y) \/ qph y = RBad).
Proof.
  intros Hr Ej Eq Fq L Y. assert (Bq : bd q = lin rq) by exact (proj2 (Fc _ _ _ _ Fq)). split; [exact Bq|].
  assert (Nq : lq rq <> None) by (rewrite Eq; discriminate).
  destruct (body_reach Z Hr j rq x y Ej Nq L Y) as [(Pd & Eb)|Pb]; [left|right; exact Pb].
  destruct (es334 lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy sy_init sy_step H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
              Mo Pc Fc Iv Lc Fa St EfC hm HvC rof Z j rq x y Hr Ej L Y) as (_ & Mb).
  split; [exact Pd|]. split; [exact Eb|]. split; [congruence|]. apply Mb. rewrite Pd. discriminate.
Qed.

(** ES345 (body, normal path): a response the client delivers on a
    stream, whose forwarding entry is final ([f = false]), answers a
    request whose whole body (not only a prefix) is the DATA the stream
    received, unless the stream's request is bad.  The early path keeps
    [Deliv340]'s prefix. *)
Theorem es345_body Z e2 s' l x mt M : ZRx Z -> step2 (zb Z) e2 = Some (s', l) -> bresp l = Some (x, mt, M) ->
  exists n r f F j rq h y,
    nth_error (zrt Z) n = Some (x, Some (mt, r, F)) /\ nth_error (sfw (zw Z)) n = Some (x, r, f, true) /\
    look (sm (zw Z)) j = Some x /\ sR (zw Z) j = Some rq /\ lh rq = Some h /\ hm h = mt /\
    qfind (bqs (zb Z)) x = Some y /\ prefix (lin rq) (dbody y) /\
    RespValid p mt M /\ cv_seq p mt [] (rof r) = Some M /\
    (f = false -> exists q, lq rq = Some q /\ bd q = lin rq /\
       ((qph y = RDone /\ lin rq = dbody y /\ bd q = dbody y /\ mbody (qacc y) = dbody y) \/ qph y = RBad)).
Proof.
  intros Hr S2 Br.
  destruct (@es340_deliv Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy sy_init sy_step H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
              Mo Pc Fc Iv Lc Fa St EfC hm HvC rof Hinfo Z e2 s' l x mt M Hr S2 Br)
    as (n & r & f & F & j & rq & h & y & En & Zi & Ef & Lj & Uj & Ej & Eh & Hm & Y & Pf & Rm & V & Sq & Pr & Fin & Ear).
  exists n, r, f, F, j, rq, h, y. do 10 (split; [assumption|]).
  intros Hf. destruct (Fin Hf) as (b & g & k & q & m & a & e & t & _ & _ & Eq & Fq & _).
  exists q. split; [exact Eq|]. exact (inv235_body Z j rq q h t x y Hr Ej Eq Fq Lj Y).
Qed.

End Body.
