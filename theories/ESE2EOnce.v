(** * ES-F01 (file ESE2EOnce): at most one final delivery event per stream

    [Safe7.s7_once] and ES347 ([es347_once_buffered],
    [es347_once_streaming]) say that the validated deliveries on one
    stream all answer the same forwarded response.  This file proves the
    event-level statement: along any execution of either path, the
    client's validated final deliveries on one stream happen at most
    once, counted over the execution's history.

    - [xstep_fin], [bstep_fin], [brun_fin]: once the client's message on
      a stream is complete ([RDone]) or bad ([RBad]), it stays so, and no
      step delivers on that stream;
    - [bstep_deliv_fin]: a delivery on a stream leaves its message
      complete;
    - [Tr], [dcount], [tr_once]: the deliveries of an execution, in
      order, and the generic count argument;
    - [es_f01_streaming], [es_f01_buffered]: every execution of the
      streaming path (ES340's [zstep]) and of the full-buffering path
      (ES330's [YStep]) has at most one validated final delivery on each
      stream.  The executions start anywhere; in particular from the
      initial state ([ZInit], [YInit]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDMsg
  ESRetry ESPool ESRes INVCore INVOblig ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC ESJoint INVJLife.
From FvHttp Require H2Frame H2Msg H2Resp.
From FvHttp Require Import INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESFlow INVFlow ESFrame INVFrame ESFrameMain
  ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXRoute ESRespConv ESXResp ESXSync.
From FvHttp Require Import ESStream ESStreamLife ESStreamResp ESStreamRoute ESXStream.
Import ListNotations.

(** ** The client's message on a stream, once complete or bad, stays so *)
Section XFin.
Context {Q D : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.

Definition Fin (r : rph) : Prop := r = RDone \/ r = RBad.
Definition XFin (l : list xstr) (x : key) : Prop := exists y, xfind l x = Some y /\ Fin (rp y).

Lemma xfind_xset_other l x y' z : xkey y' = x -> x <> z -> xfind (xset l x y') z = xfind l z.
Proof.
  intros K N. unfold xfind, xset. induction l as [|y0 l IH]; cbn; [reflexivity|].
  destruct (keyeq (xkey y0) x) eqn:Ee; cbn.
  - rewrite K. replace (keyeq x z) with false by (symmetry; apply Bool.not_true_iff_false; intros C; apply keyeq_iff in C; contradiction).
    apply keyeq_iff in Ee. subst x. replace (keyeq (xkey y0) z) with false
      by (symmetry; apply Bool.not_true_iff_false; intros C; apply keyeq_iff in C; congruence). exact IH.
  - destruct (keyeq (xkey y0) z); [reflexivity|exact IH].
Qed.

Lemma xfind_xset_same l x y0 y' : xfind l x = Some y0 -> xkey y' = x -> xfind (xset l x y') x = Some y'.
Proof.
  unfold xfind, xset. induction l as [|y l IH]; intros H K; [discriminate|].
  cbn [find map] in H |- *. destruct (keyeq (xkey y) x) eqn:Ek.
  - cbn [find]. rewrite K, keyeq_refl. reflexivity.
  - cbn [find]. rewrite Ek. exact (IH H K).
Qed.

Lemma xfin_set l x0 y0 y1 x : xfind l x0 = Some y0 -> xkey y1 = x0 -> XFin l x -> (x0 = x -> Fin (rp y1)) -> XFin (xset l x0 y1) x.
Proof.
  intros Y0 K (y & Y & Fy) Hf. destruct (keyeq x0 x) eqn:Ek.
  - apply keyeq_iff in Ek. subst x. exists y1. split; [exact (xfind_xset_same _ _ _ _ Y0 K)|exact (Hf eq_refl)].
  - exists y. rewrite xfind_xset_other; [split; assumption|exact K|].
    intros C. rewrite C, keyeq_refl in Ek. discriminate.
Qed.

Lemma rout_fin late k (xc : xconn D) y f fes ro d r m dl ml blk :
  rout (Q := Q) dec info late k xc y f = ROk fes ro d r m dl ml blk -> Fin (rp y) -> Fin r /\ dl = false.
Proof.
  intros Ro Fy. unfold rout, on_data, on_block in Ro. unfold Fin in *.
  destruct Fy as [Fy|Fy]; rewrite Fy in Ro;
    repeat (match type of Ro with
            | context [match ?t with _ => _ end] => let Ee := fresh "Ee" in destruct t eqn:Ee
            | context [if ?c then _ else _] => let G := fresh "G" in destruct c eqn:G
            end; try discriminate Ro); injection Ro; intros; subst; auto.
Qed.

Lemma xstep_fin (s : xstate Q D) e s' l x : xstep lim d0 dec info s e = Some (s', l) -> XFin (xss s) x ->
  XFin (xss s') x /\ forall m, xdel l <> Some (x, m).
Proof.
  intros H Fx. destruct e as [e0|k f|k]; cbn [xstep] in H.
  - destruct (lift_ok s e0); [|discriminate]. destruct (fstep _ _ _) as [(fl', l0)|]; [|discriminate].
    injection H as <- <-. cbn. split; [|discriminate]. destruct Fx as (y & Y & Fy). exists y. split; [exact (xfind_app _ _ _ _ Y)|exact Fy].
  - unfold xsend in H. destruct (slot_at (fl s) k) as [sl|]; [|discriminate]. destruct (nth_error (xcs s) k) as [xc|]; [|discriminate].
    destruct (xfind (xss s) _) as [y|] eqn:Y; [|discriminate]. destruct (H2Frame.cont_step _ _) as [st'|]; [|discriminate].
    destruct (sauto (ssp y) f) as [p'|]; [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (frun _ _ _) as [(fl', ls)|]; [|discriminate]. injection H as <- <-. cbn. split; [|discriminate].
    apply (xfin_set _ _ y); [exact Y|exact (proj2 (xfind_in _ _ _ Y))|exact Fx|].
    intros Ee. rewrite <- Ee in Fx. destruct Fx as (y1 & Y1 & F1). rewrite Y in Y1. injection Y1 as <-. exact F1.
  - unfold xrecv in H. destruct (slot_at (fl s) k) as [sl|]; [|discriminate]. destruct (nth_error (xcs s) k) as [xc|]; [|discriminate].
    destruct (wq xc) as [|f rest]; [discriminate|].
    destruct (xfind (xss s) _) as [y|] eqn:Y; [|discriminate]. destruct (H2Frame.cont_step _ _) as [st'|]; [|discriminate].
    destruct (slive sl); [|discriminate].
    destruct (rout _ _ _ _ _ _) as [fes ro' d' r' m' dl ml blk|raw] eqn:Ro.
    + destruct (frun _ _ _) as [(fl', ls)|]; [|discriminate]. injection H as <- <-. cbn.
      destruct (keyeq (k, sgen sl, xsid f) x) eqn:Ek.
      * apply keyeq_iff in Ek. rewrite Ek in Y, Ro |- *.
        destruct Fx as (y1 & Y1 & F1). rewrite Y in Y1. injection Y1 as <-.
        destruct (rout_fin _ _ _ _ _ _ _ _ _ _ _ _ _ Ro F1) as (Fr & ->). split; [|discriminate].
        exists (mkXS (xkey y) (ssp y) (sent y) (got y ++ [f]) r' m'). split; [|exact Fr].
        apply (xfind_xset_same _ _ y); [exact Y|exact (proj2 (xfind_in _ _ _ Y))].
      * assert (Nx : (k, sgen sl, xsid f) <> x) by (intros C; rewrite C, keyeq_refl in Ek; discriminate).
        split.
        -- destruct Fx as (y1 & Y1 & F1). exists y1. rewrite xfind_xset_other; [split; assumption|exact (proj2 (xfind_in _ _ _ Y))|exact Nx].
        -- intros m. destruct dl; [|discriminate]. intros C. injection C as C _. exact (Nx C).
    + destruct (frun _ _ _) as [(fl', ls)|]; [|discriminate]. injection H as <- <-. cbn. split; [exact Fx|discriminate].
Qed.

(** A delivery on a stream completes the client's message there. *)
Lemma xstep_deliv_fin (s : xstate Q D) e s' l x m : xstep lim d0 dec info s e = Some (s', l) -> xdel l = Some (x, m) ->
  XFin (xss s') x.
Proof.
  intros H Dl. destruct e as [e0|k f|k]; cbn [xstep] in H.
  - destruct (lift_ok s e0); [|discriminate]. destruct (fstep _ _ _) as [(fl', l0)|]; [|discriminate].
    injection H as <- <-. discriminate Dl.
  - unfold xsend in H. destruct (slot_at (fl s) k) as [sl|]; [|discriminate]. destruct (nth_error (xcs s) k) as [xc|]; [|discriminate].
    destruct (xfind (xss s) _) as [y|]; [|discriminate]. destruct (H2Frame.cont_step _ _) as [st'|]; [|discriminate].
    destruct (sauto (ssp y) f) as [p'|]; [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (frun _ _ _) as [(fl', ls)|]; [|discriminate]. injection H as <- <-. discriminate Dl.
  - destruct (recv_deliver lim d0 dec info s k s' l x m H Dl) as (sl & xc & f & rest & y & _ & _ & _ & _ & -> & Y & _ & _ & Xs & _).
    rewrite Xs. exists (mkXS (xkey y) (ssp y) (sent y) (got y ++ [f]) RDone m). split; [|left; reflexivity].
    apply (xfind_xset_same _ _ y); [exact Y|exact (proj2 (xfind_in _ _ _ Y))].
Qed.

End XFin.

(** ** ES240: the same on the bidirectional execution *)
Section BFin.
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

Definition BFin (s : bstate Q D E) (x : key) : Prop := XFin (xss (bx s)) x.

Local Ltac bbreak H :=
  repeat (match type of H with
          | context [match ?t with _ => _ end] => let Ee := fresh "Ee" in destruct t eqn:Ee
          | context [if ?c then _ else _] => let G := fresh "G" in destruct c eqn:G
          end; try discriminate H).

Lemma bresp_del (s : bstate Q D E) l0 x mt M : bresp_of p s l0 = Some (x, mt, M) -> xdel l0 = Some (x, M).
Proof.
  unfold bresp_of. destruct (xdel l0) as [(x0, m0)|]; [|discriminate]. destruct (qmeth_at p (bqs s) x0); [|discriminate].
  destruct (resp_check p _ m0); [|discriminate]. intros H. injection H as -> _ ->. reflexivity.
Qed.

(** Once the client's message on [x] is complete or bad, it stays so,
    and no step delivers on [x]. *)
Lemma bstep_fin (s : bstate Q D E) e s' l x : step2 s e = Some (s', l) -> BFin s x ->
  BFin s' x /\ forall mt M, bresp l <> Some (x, mt, M).
Proof.
  intros H Fx. destruct e as [e0|k f|k|k o n|k]; cbn [ESBi.bstep] in H.
  - unfold bxstep in H. destruct (bx_ok p s e0); [|discriminate].
    destruct (xstep lim d0 dec info (bx s) e0) as [(x', l0)|] eqn:X; [|discriminate]. injection H as <- <-.
    destruct (xstep_fin lim d0 dec info _ _ _ _ x X Fx) as (F' & Nd). split; [exact F'|].
    intros mt M C. cbn [bresp] in C. exact (Nd M (bresp_del s l0 x mt M C)).
  - unfold qsend in H. bbreak H. injection H as <- <-. split; [exact Fx|discriminate].
  - unfold qrecv in H. bbreak H; injection H as <- <-; (split; [exact Fx|discriminate]).
  - unfold qupd in H. bbreak H; injection H as <- <-; (split; [exact Fx|discriminate]).
  - unfold qarr in H. bbreak H; injection H as <- <-; (split; [exact Fx|discriminate]).
Qed.

Lemma brun_fin (s : bstate Q D E) es s' ls x : run2 s es = Some (s', ls) -> BFin s x -> BFin s' x.
Proof.
  revert s ls. induction es as [|e es IH]; cbn -[ESBi.bstep]; intros s ls H Fx.
  - injection H as <- _. exact Fx.
  - destruct (step2 s e) as [(s1, l)|] eqn:E1; [|discriminate].
    destruct (run2 s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    exact (IH s1 ls' F (proj1 (bstep_fin s e s1 l x E1 Fx))).
Qed.

(** A delivery on [x] leaves the client's message on [x] complete. *)
Lemma bstep_deliv_fin (s : bstate Q D E) e s' l x mt M : step2 s e = Some (s', l) -> bresp l = Some (x, mt, M) -> BFin s' x.
Proof.
  intros H Br. destruct e as [e0|k f|k|k o n|k]; cbn [ESBi.bstep] in H.
  - unfold bxstep in H. destruct (bx_ok p s e0); [|discriminate].
    destruct (xstep lim d0 dec info (bx s) e0) as [(x', l0)|] eqn:X; [|discriminate]. injection H as <- <-.
    cbn [bresp] in Br. exact (xstep_deliv_fin lim d0 dec info _ _ _ _ x M X (bresp_del s l0 x mt M Br)).
  - unfold qsend in H. bbreak H. injection H as <- <-. discriminate Br.
  - unfold qrecv in H. bbreak H; injection H as <- <-; discriminate Br.
  - unfold qupd in H. bbreak H; injection H as <- <-; discriminate Br.
  - unfold qarr in H. bbreak H; injection H as <- <-; discriminate Br.
Qed.

End BFin.

(** ** Counting the deliveries of an execution *)
Section Trace.
Variables (S Ev : Type) (St : S -> Ev -> S -> Prop) (lab : S -> Ev -> option (key * bytes * xmsg)) (F : S -> key -> Prop).

(** [Tr s L s']: an execution from [s] to [s'] whose validated
    deliveries are [L], in order. *)
Inductive Tr : S -> list (key * bytes * xmsg) -> S -> Prop :=
  | Tr0 s : Tr s [] s
  | TrS s L s1 e s2 : Tr s L s1 -> St s1 e s2 -> Tr s (L ++ match lab s1 e with Some d => [d] | None => [] end) s2.

(** The deliveries on stream [x]. *)
Definition dcount (x : key) (L : list (key * bytes * xmsg)) : nat := length (filter (fun d => keyeq (fst (fst d)) x) L).

Lemma dcount_app x L1 L2 : dcount x (L1 ++ L2) = dcount x L1 + dcount x L2.
Proof. unfold dcount. rewrite filter_app, length_app. reflexivity. Qed.

Hypothesis Hkeep : forall s e s' x, St s e s' -> F s x -> F s' x /\ forall mt M, lab s e <> Some (x, mt, M).
Hypothesis Hdel : forall s e s' x mt M, St s e s' -> lab s e = Some (x, mt, M) -> F s' x.

Theorem tr_once s L s' x : Tr s L s' -> dcount x L <= 1 /\ (dcount x L = 1 -> F s' x) /\ (F s x -> dcount x L = 0 /\ F s' x).
Proof.
  intros T. induction T as [s|s L s1 e s2 T (IH1 & IH2 & IH3) S1].
  - split; [cbn; lia|]. split; [cbn; discriminate|]. intros Fx. split; [reflexivity|exact Fx].
  - rewrite dcount_app.
    assert (Step : forall c, (c = 1 -> F s1 x) -> c <= 1 -> c + dcount x (match lab s1 e with Some d => [d] | None => [] end) <= 1 /\
              (c + dcount x (match lab s1 e with Some d => [d] | None => [] end) = 1 -> F s2 x)).
    { intros c Hc Lc. destruct (lab s1 e) as [((x', mt), M)|] eqn:Lb.
      - assert (Dc : dcount x [(x', mt, M)] = if keyeq x' x then 1 else 0) by (unfold dcount; cbn; destruct (keyeq x' x); reflexivity).
        rewrite Dc. destruct (keyeq x' x) eqn:Ek.
        + apply keyeq_iff in Ek. subst x'.
          destruct c as [|c].
          * split; [lia|]. intros _. exact (Hdel s1 e s2 x mt M S1 Lb).
          * exfalso. assert (c = 0) by lia. subst c. exact (proj2 (Hkeep s1 e s2 x S1 (Hc eq_refl)) mt M Lb).
        + rewrite Nat.add_0_r. split; [exact Lc|]. intros C. exact (proj1 (Hkeep s1 e s2 x S1 (Hc C))).
      - unfold dcount at 2. cbn. rewrite Nat.add_0_r. split; [exact Lc|]. intros C. exact (proj1 (Hkeep s1 e s2 x S1 (Hc C))). }
    destruct (Step _ IH2 IH1) as (A1 & A2). split; [exact A1|]. split; [exact A2|].
    intros Fx. destruct (IH3 Fx) as (Z0 & F1). rewrite Z0. cbn [Nat.add].
    destruct (Hkeep s1 e s2 x S1 F1) as (F2 & Nd). split; [|exact F2].
    destruct (lab s1 e) as [((x', mt), M)|] eqn:Lb; [|reflexivity].
    unfold dcount. cbn. destruct (keyeq x' x) eqn:Ek; [|reflexivity].
    apply keyeq_iff in Ek. subst x'. exfalso. exact (Nd mt M eq_refl).
Qed.

End Trace.

(** ** ES-F01 on the streaming path *)
Section Streaming.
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
Variables (H R B P : Type).
Variable hv : list field -> option H.
Variable sfin : H -> bytes -> list field -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.
Variable iv : H -> bytes -> bool.
Variable slim : H -> nat.
Variable bp : mreader B byte.
Variable rf : B -> P.
Variable ef : bytes -> option P.
Variable rof : P -> Response.response.

Local Abbreviation zst := (@zst Q D E Ex H R B P).
Local Abbreviation zb := (@ESXStream.zb Q D E Ex H R B P).
Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).
Local Abbreviation zstepx := (zstep lim d0 dec info qd0 qdec p W2 Ex enc H R B P hv sfin Tf Tp iv slim bp rf ef rof).

(** The step relation of the streaming path and the validated delivery
    a step makes: an ES240 step of the joint execution ([ZB]) whose
    label carries a validated response. *)
Definition ZSt (Z : zst) (e : zev) (Z' : zst) : Prop := zstepx Z e = Some Z'.
Definition zlab (Z : zst) (e : zev) : option (key * bytes * xmsg) :=
  match e with
  | ZB e0 => match step2 (zb Z) e0 with Some (_, l) => bresp l | None => None end
  | _ => None
  end.
Definition ZFin (Z : zst) (x : key) : Prop := BFin (zb Z) x.

Lemma zst_keep Z e Z' x : ZSt Z e Z' -> ZFin Z x -> ZFin Z' x /\ forall mt M, zlab Z e <> Some (x, mt, M).
Proof.
  unfold ZSt, ZFin. intros S Fx. destruct Z as [W b rt en]. destruct e as [e0|e0|]; cbn [zstep zlab ESXStream.zw ESXStream.zb ESXStream.zrt ESXStream.zen] in S |- *.
  - destruct (ESXStream.is_xsend e0); [discriminate S|]. destruct (step2 b e0) as [(b', l)|] eqn:S2; [|discriminate S]. injection S as <-.
    exact (bstep_fin lim d0 dec info qd0 qdec p W2 b e0 b' l x S2 Fx).
  - destruct (zguard H R B P b W e0); [|discriminate S]. destruct (sstep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W e0) as [W'|]; [|discriminate S].
    injection S as <-. split; [exact Fx|discriminate].
  - split; [|discriminate]. destruct (nth_error _ (length rt)) as [[[[x0 r] f] el]|]; [|discriminate S].
    destruct (_ && _ && _ && _); [|injection S as <-; exact Fx].
    destruct (qmeth_at p (bqs b) x0) as [m|]; [|injection S as <-; exact Fx].
    destruct (pframes p Ex enc _ _ m true (rof r)) as [(e', F)|]; [|injection S as <-; exact Fx].
    destruct (ESBi.brun lim d0 dec info qd0 qdec p W2 b _) as [(b', ls)|] eqn:Rn; [|discriminate S]. injection S as <-.
    exact (brun_fin lim d0 dec info qd0 qdec p W2 b _ b' ls x Rn Fx).
Qed.

Lemma zst_del Z e Z' x mt M : ZSt Z e Z' -> zlab Z e = Some (x, mt, M) -> ZFin Z' x.
Proof.
  unfold ZSt, ZFin. intros S Lb. destruct Z as [W b rt en]. destruct e as [e0| |]; cbn [zstep zlab ESXStream.zw ESXStream.zb] in S, Lb; try discriminate Lb.
  destruct (ESXStream.is_xsend e0); [discriminate S|]. destruct (step2 b e0) as [(b', l)|] eqn:S2; [|discriminate S]. injection S as <-.
  exact (bstep_deliv_fin lim d0 dec info qd0 qdec p W2 b e0 b' l x mt M S2 Lb).
Qed.

(** ES-F01 (streaming): along any execution of the streaming joint
    model, from any state (in particular from [ZInit]), at most one step
    makes a validated final delivery on stream [x]; after it, the
    client's message on [x] is complete or bad. *)
Theorem es_f01_streaming Z L Z' x : Tr zst zev ZSt zlab Z L Z' -> dcount x L <= 1 /\ (dcount x L = 1 -> ZFin Z' x).
Proof.
  intros T. destruct (tr_once zst zev ZSt zlab ZFin zst_keep zst_del Z L Z' x T) as (A & B' & _). split; [exact A|exact B'].
Qed.

End Streaming.

(** ** ES-F01 on the full-buffering path *)
Section Buffered.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
Variable t : tprofile.
Variables (A Wr Q' : Type) (wb : Wr -> list A) (P : Wr -> Prop) (mr : mreader Q' A).
Variable fwd : request -> Wr.
Variable N : nat.
Variable Rsp : Type.
Variable fin : Rsp -> bool.
Variables (B Ctx : Type) (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
Variables (qctx : Q' -> Ctx) (lctx : request -> Ctx).
Variable rof : Rsp -> Response.response.
Variable Ex : Type.
Variable enc : Ex -> list field -> Ex * bytes.

Local Abbreviation yrsx := (@yrs Q D E A Wr Q' Rsp B Ctx Ex).
Local Abbreviation yevx := (@yev Q Wr Rsp).
Local Abbreviation YStepx := (YStep lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc).
Local Abbreviation yj := (@yj Q D E A Wr Q' Rsp B Ctx Ex).
Local Abbreviation xh2 := (@ESXJoint.xh2 Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).

(** The validated delivery a step of the full-buffering path makes: an
    ES240 step of the joint execution whose label carries a validated
    response. *)
Definition ylab (Y : yrsx) (e : yevx) : option (key * bytes * xmsg) :=
  match e with
  | YJ _ _ (ESXJoint.X2 _ _ e0) => match step2 (xh2 (yj Y)) e0 with Some (_, l) => bresp l | None => None end
  | _ => None
  end.
Definition YFin (Y : yrsx) (x : key) : Prop := BFin (xh2 (yj Y)) x.

Lemma yst_keep Y e Y' x : YStepx Y e Y' -> YFin Y x -> YFin Y' x /\ forall mt M, ylab Y e <> Some (x, mt, M).
Proof.
  unfold YFin. intros S Fx. destruct S as [J e0 J' rt en lg Xs _|J rt en lg d x0 _ _ _|J rt en lg d x0 q _ _ _|J rt en lg d x0 q dd F s' ls _ _ _ _ _ Rn];
    cbn [ylab ESXResp.yj] in *.
  - destruct Xs as [s e1 s' l b m S2 _|s e1 s' l b b' m x1 mq q S2 _ _|s b e1 b' m _ _]; cbn [ESXJoint.xh2] in *.
    + rewrite S2. exact (bstep_fin lim d0 dec info qd0 qdec p W2 s e1 s' l x S2 Fx).
    + rewrite S2. exact (bstep_fin lim d0 dec info qd0 qdec p W2 s e1 s' l x S2 Fx).
    + split; [exact Fx|discriminate].
  - split; [exact Fx|discriminate].
  - split; [exact Fx|discriminate].
  - split; [|discriminate]. exact (brun_fin lim d0 dec info qd0 qdec p W2 _ _ s' ls x Rn Fx).
Qed.

Lemma yst_del Y e Y' x mt M : YStepx Y e Y' -> ylab Y e = Some (x, mt, M) -> YFin Y' x.
Proof.
  unfold YFin. intros S Lb. destruct S as [J e0 J' rt en lg Xs _|J rt en lg d x0 _ _ _|J rt en lg d x0 q _ _ _|J rt en lg d x0 q dd F s' ls _ _ _ _ _ Rn];
    cbn [ylab ESXResp.yj] in *; try discriminate Lb.
  destruct Xs as [s e1 s' l b m S2 _|s e1 s' l b b' m x1 mq q S2 _ _|s b e1 b' m _ _]; cbn [ESXJoint.xh2] in *; try discriminate Lb.
  - rewrite S2 in Lb. exact (bstep_deliv_fin lim d0 dec info qd0 qdec p W2 s e1 s' l x mt M S2 Lb).
  - rewrite S2 in Lb. exact (bstep_deliv_fin lim d0 dec info qd0 qdec p W2 s e1 s' l x mt M S2 Lb).
Qed.

(** ES-F01 (full buffering): along any execution of the full-buffering
    joint model (in particular from [YInit]), at most one step makes a
    validated final delivery on stream [x]. *)
Theorem es_f01_buffered Y L Y' x : Tr yrsx yevx YStepx ylab Y L Y' -> dcount x L <= 1 /\ (dcount x L = 1 -> YFin Y' x).
Proof.
  intros T. destruct (tr_once yrsx yevx YStepx ylab YFin yst_keep yst_del Y L Y' x T) as (Ca & Cb & _). split; [exact Ca|exact Cb].
Qed.

End Buffered.
