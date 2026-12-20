(** * ES-VI-E3-B, part 2: routed responses sent and delivered on HTTP/2 (ES318, ES320, INV201, INV208–INV210)

    [ESXRoute]'s forwarding step only recorded (stream, delivered?).
    Here the proxy actually sends: when it forwards the next HTTP/1.1
    response handed out on the back-end side, it converts it
    ([ESRespConv]: [cv_info] for an interim response, [cv_final] for the
    final one, with the method of the original request, read from its
    own record [xmap]), frames it canonically ([ESMsgFrame.canon]) with
    its field-block encoder, and sends the frames on the routed stream
    with ES240's own send step ([ESBi.bstep (BX (XSend k f))]).  The
    client's receive steps are ES240's, unchanged; the response it
    accepts is ES240's validated delivery [bresp].

    Five levels, kept apart:

    | level | event |
    | route decided | [route] (ES310) |
    | may deliver | [elig] (ES307) |
    | frames sent | [YSSend]: [XSend] steps of ES240 |
    | frames received | [XRecv] steps of ES240 (free) |
    | delivered, validated | [bresp] (ES240), [vdel] (ES230) |

    - [yinv_step]: the forwarding invariant (INV201, INV209): each
      record entry was routed by [route]; the frames every HTTP/2 stream
      has sent are exactly the frames the proxy sent for it
      ([SentLog]), and those are the frames of the entries routed to it,
      in order ([LogPlan]).
    - [deliv_source] (ES318, INV208): every validated delivery on the
      HTTP/2 side answers a forwarded final HTTP/1.1 response routed to
      that stream, with ES310's whole identity chain; it is validated
      for the method of the original request; its body is the converted
      body of that response, byte for byte.
    - The other direction (every forwarded response is eventually
      delivered) needs windows, scheduling and a live connection; it is
      not claimed.  The field section of the delivered message equals
      the converted one only if the client's field-block decoder state
      matches the proxy's encoder state ([ESRespConv.cv_realize] gives
      it from a matching state); that synchronisation is a bridge
      obligation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec.
From FvHttp Require H2Frame H2Msg H2Resp Response.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify ESResp
  INVCore INVEvent INVChain INVInterval INVOblig INVJoint ESGen ESBytes ESTerm ESLife ESJoint INVJLife ESJointMain.
From FvHttp Require Import ESMux INVMux ESMuxTerm INVMuxTerm ESMuxMain ESFlow INVFlow
  ESFrame INVFrame ESFrameMain ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXRoute ESRespConv.
Import ListNotations.

Section YResp.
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
(** The back-end response as an HTTP/1.1 response (the identity on the
    RFC instance). *)
Variable rof : Rsp -> Response.response.
(** The proxy's field-block encoder, its state type and initial state
    (one state per connection slot and generation). *)
Variable Ex : Type.
Variable enc : Ex -> list field -> Ex * bytes.
Variable en0 : Ex.

Local Abbreviation XSt := (XStep lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation XR := (XReach lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation xst := (@ESXJoint.xst Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation XS := (@ESXJoint.XS Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xh2 := (@ESXJoint.xh2 Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xh1 := (@ESXJoint.xh1 Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xmap := (@ESXJoint.xmap Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation vdl := (fun J : xst => v_dl A Wr Q' request Rsp (f_v A Wr Q' request Rsp (b_f A Wr Q' request Rsp B Ctx (xh1 J)))).
Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).
Local Abbreviation run2 := (ESBi.brun lim d0 dec info qd0 qdec p W2).
Local Abbreviation route := (@ESXRoute.route Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation elig := (@ESXRoute.elig Q D E).
Local Abbreviation RCHAIN := (route_chain lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation RFIN := (route_final_unique lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation XH2 := (x_h2 lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation XSTP := (xstep_prefix lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).

(** ** The proxy's sending function *)

(** The frames of one forwarded HTTP/1.1 response on stream [sid], from
    encoder state [dd], for request method [m]: an interim response is
    one HEADERS frame; a final one is the canonical framing of its
    conversion.  [None]: no translation (101, a tunnel, a bad status or
    field). *)
Definition pframes (sid : nat) (dd : Ex) (m : bytes) (fn : bool) (r : Response.response) : option (Ex * list xframe) :=
  if fn then option_map (canon enc sid dd) (cv_final p m r)
  else option_map (fun fs => let '(d1, raw) := enc dd fs in (d1, [hframe sid raw false])) (cv_info p r).

Definition updf (f : nat -> nat -> Ex) (k g : nat) (v : Ex) : nat -> nat -> Ex :=
  fun j h => if Nat.eqb j k && Nat.eqb h g then v else f j h.

(** The slot of [x] is still in [x]'s generation. *)
Definition gen_ok (s : bstate Q D E) (x : key) : bool :=
  match slot_at (fl (bx s)) (kslot x) with Some sl => Nat.eqb (sgen sl) (kgen x) | None => false end.

Definition sends (k : nat) (F : list xframe) : list (bev Q) := map (fun f => BX (XSend k f)) F.

(** ** ES318: the joint state with actual sending *)

(** [yrt]: per forwarded response, the stream and the frames sent
    ([None]: dropped).  [yen]: the encoder state per connection slot and generation:
    a new generation of a slot starts from [en0].
    [ylog]: every frame the proxy sent, with its stream. *)
Record yrs := YRS { yj : xst; yrt : list (key * option (list xframe)); yen : nat -> nat -> Ex; ylog : list (key * xframe) }.

Inductive yev := YJ (e : @ESXJoint.xev Q Wr Rsp) | YFwd.

Definition is_send (e : @ESXJoint.xev Q Wr Rsp) : bool :=
  match e with ESXJoint.X2 _ _ (BX (XSend _ _)) => true | _ => false end.

Inductive YStep : yrs -> yev -> yrs -> Prop :=
  (** A step of ES250 other than a response frame sent: response frames
      are sent only by the proxy's forwarding. *)
  | YSJ J e J' rt en lg : XSt J e J' -> is_send e = false -> YStep (YRS J rt en lg) (YJ e) (YRS J' rt en lg)
  (** The stream can no longer take a response: dropped. *)
  | YSDrop J rt en lg d x : nth_error (vdl J) (length rt) = Some d -> route J d = Some x -> elig (xh2 J) x = false ->
      YStep (YRS J rt en lg) YFwd (YRS J (rt ++ [(x, None)]) en lg)
  (** No translation: dropped (the proxy answers otherwise). *)
  | YSNone J rt en lg d x q : nth_error (vdl J) (length rt) = Some d -> nth_error (xmap J) (d_cl Rsp d) = Some (x, q) ->
      pframes (ksid x) (en (kslot x) (kgen x)) (H2Msg.q_method q) (d_fin Rsp d) (rof (d_rsp Rsp d)) = None ->
      YStep (YRS J rt en lg) YFwd (YRS J (rt ++ [(x, None)]) en lg)
  (** Converted, framed and sent on the routed stream with ES240's send step. *)
  | YSSend J rt en lg d x q dd F s' ls : nth_error (vdl J) (length rt) = Some d -> nth_error (xmap J) (d_cl Rsp d) = Some (x, q) ->
      elig (xh2 J) x = true -> gen_ok (xh2 J) x = true ->
      pframes (ksid x) (en (kslot x) (kgen x)) (H2Msg.q_method q) (d_fin Rsp d) (rof (d_rsp Rsp d)) = Some (dd, F) ->
      run2 (xh2 J) (sends (kslot x) F) = Some (s', ls) ->
      YStep (YRS J rt en lg) YFwd (YRS (XS s' (xh1 J) (xmap J)) (rt ++ [(x, Some F)]) (updf en (kslot x) (kgen x) dd) (lg ++ map (fun f => (x, f)) F)).

Definition YInit (Y : yrs) : Prop :=
  @ESXJoint.XInit Q D E d0 qd0 W2 A Wr Q' N Rsp B Ctx (yj Y) /\ yrt Y = [] /\ yen Y = (fun _ _ => en0) /\ ylog Y = [].
Definition YR := Reach yrs yev YInit YStep.

(** ** The invariant *)

Definition onx (x : key) (a : key * xframe) : bool := keyeq (fst a) x.
Definition sel (x : key) (e : key * option (list xframe)) : list xframe :=
  match e with (x', Some F) => if keyeq x' x then F else [] | _ => [] end.

Definition Entry (J : xst) (x : key) (o : option (list xframe)) (d : dlv Rsp) : Prop :=
  route J d = Some x /\
  forall F, o = Some F -> exists q dd dd', nth_error (xmap J) (d_cl Rsp d) = Some (x, q) /\
    pframes (ksid x) dd (H2Msg.q_method q) (d_fin Rsp d) (rof (d_rsp Rsp d)) = Some (dd', F).

(** INV201 *)
Definition YInv (Y : yrs) : Prop :=
  XR (yj Y) /\ length (yrt Y) <= length (vdl (yj Y)) /\
  (forall n x o, nth_error (yrt Y) n = Some (x, o) -> exists d, nth_error (vdl (yj Y)) n = Some d /\ Entry (yj Y) x o d) /\
  (** SentLog: what each HTTP/2 stream sent is what the proxy sent on it. *)
  (forall y, In y (xss (bx (xh2 (yj Y)))) -> sent y = map snd (filter (onx (xkey y)) (ylog Y))) /\
  (forall a, In a (ylog Y) -> In (fst a) (map xkey (xss (bx (xh2 (yj Y)))))) /\
  (** LogPlan: and that is the frames of the entries routed to it, in order. *)
  (forall x, map snd (filter (onx x) (ylog Y)) = concat (map (sel x) (yrt Y))).

(** ** Frame-level facts *)

Lemma xfind_xset l x y0 y' : xfind l x = Some y0 -> xkey y' = x -> xfind (xset l x y') x = Some y'.
Proof.
  unfold xfind, xset. induction l as [|y l IH]; intros H K; [discriminate|].
  cbn [find map] in H |- *. destruct (keyeq (xkey y) x) eqn:Ek.
  - cbn [find]. rewrite K. rewrite (proj2 (keyeq_iff x x) eq_refl). reflexivity.
  - cbn [find]. rewrite Ek. exact (IH H K).
Qed.

Lemma filter_onx_map x x' F : filter (onx x') (map (fun f => (x, f)) F) = if keyeq x x' then map (fun f => (x, f)) F else [].
Proof.
  induction F as [|f F IH]; cbn; [destruct (keyeq x x'); reflexivity|]. unfold onx at 1. cbn [fst].
  rewrite IH. destruct (keyeq x x'); reflexivity.
Qed.

Lemma snd_pair_map (x : key) (F : list xframe) : map snd (map (fun f : xframe => (x, f)) F) = F.
Proof. rewrite map_map. apply map_id. Qed.

Lemma xnew_sent (s : xstate Q D) e y : In y (xnew s e) -> sent y = [].
Proof.
  unfold xnew. intros Hy. repeat match type of Hy with context[match ?x with _ => _ end] => destruct x end;
    try (destruct Hy as [<-|[]]; reflexivity); destruct Hy.
Qed.

(** A step of ES240 that is not a response frame sent keeps, for every
    HTTP/2 stream, the frames it sent; streams are never removed; a new
    stream has sent nothing and a new key. *)
Lemma step_keep (s : bstate Q D E) e s' l : step2 s e = Some (s', l) -> (forall k f, e <> BX (XSend k f)) ->
  NoDup (map xkey (xss (bx s'))) ->
  (forall y', In y' (xss (bx s')) -> (exists y, In y (xss (bx s)) /\ xkey y = xkey y' /\ sent y = sent y') \/
                                       (sent y' = [] /\ ~ In (xkey y') (map xkey (xss (bx s))))) /\
  (forall z, In z (map xkey (xss (bx s))) -> In z (map xkey (xss (bx s')))).
Proof.
  intros H Ns Nd. destruct e as [e0|k f|k|k o n|k].
  - cbn [ESBi.bstep] in H. unfold bxstep in H. destruct (bx_ok p s e0); [|discriminate].
    destruct (xstep lim d0 dec info (bx s) e0) as [(x', l0)|] eqn:Xs; [|discriminate]. injection H as <- _. cbn [bx] in *.
    destruct e0 as [f0|k f|k]; cbn -[fstep] in Xs.
    + destruct (lift_ok (bx s) f0); [|discriminate]. destruct (fstep lim (fl (bx s)) f0) as [(fl', l1)|]; [|discriminate].
      injection Xs as <- _. cbn [xss] in *. split.
      * intros y' Hy. apply in_app_or in Hy as [Hy|Hy]; [left; exists y'; auto|right].
        split; [exact (xnew_sent _ _ _ Hy)|]. intros Hin. rewrite map_app in Nd.
        exact (nodup_app_disj _ _ _ Nd Hin (in_map xkey _ _ Hy)).
      * intros z Hz. rewrite map_app. apply in_or_app. left. exact Hz.
    + exfalso. exact (Ns k f eq_refl).
    + unfold xrecv in Xs. destruct (slot_at (fl (bx s)) k) as [sl|]; [|discriminate].
      destruct (nth_error (xcs (bx s)) k) as [xc|]; [|discriminate]. destruct (wq xc) as [|f rest]; [discriminate|].
      destruct (xfind (xss (bx s)) (k, sgen sl, xsid f)) as [y|] eqn:Fy; [|discriminate].
      destruct (H2Frame.cont_step (rst xc) (xwire f)); [|discriminate]. destruct (slive sl); [|discriminate].
      destruct (rout _ _ _ k xc y f) as [fes ro' d' r' m' dl ml blk|raw].
      * destruct (frun lim (fl (bx s)) fes) as [(fl', ls)|]; [|discriminate]. injection Xs as <- _. cbn [xss].
        destruct (xfind_in _ _ _ Fy) as (Iy & Ky). split.
        -- intros y' Hy. left. apply in_xset in Hy as [->|(Hy & _)]; [exists y; cbn; auto|exists y'; auto].
        -- intros z Hz. rewrite xset_keys by (cbn; exact Ky). exact Hz.
      * destruct (frun lim (fl (bx s)) [FT (TDrop k)]) as [(fl', ls)|]; [|discriminate]. injection Xs as <- _. cbn [xss].
        split; [intros y' Hy; left; exists y'; auto|auto].
  - cbn [ESBi.bstep] in H. unfold qsend in H.
    repeat match type of H with
           | context[match ?x with _ => _ end] => destruct x; try discriminate
           end; injection H as <- _; cbn [bx]; (split; [intros y' Hy; left; exists y'; auto|auto]).
  - cbn [ESBi.bstep] in H. unfold qrecv in H.
    repeat match type of H with
           | context[match ?x with _ => _ end] => destruct x; try discriminate
           end; injection H as <- _; cbn [bx]; (split; [intros y' Hy; left; exists y'; auto|auto]).
  - cbn [ESBi.bstep] in H. unfold qupd in H.
    repeat match type of H with
           | context[match ?x with _ => _ end] => destruct x; try discriminate
           end; injection H as <- _; cbn [bx]; (split; [intros y' Hy; left; exists y'; auto|auto]).
  - cbn [ESBi.bstep] in H. unfold qarr in H.
    repeat match type of H with
           | context[match ?x with _ => _ end] => destruct x; try discriminate
           end; injection H as <- _; cbn [bx]; (split; [intros y' Hy; left; exists y'; auto|auto]).
Qed.

Lemma keyeq_sym a b : keyeq a b = keyeq b a.
Proof.
  destruct (keyeq a b) eqn:K1, (keyeq b a) eqn:K2; try reflexivity.
  - apply keyeq_iff in K1. subst. rewrite (proj2 (keyeq_iff b b) eq_refl) in K2. discriminate.
  - apply keyeq_iff in K2. subst. rewrite (proj2 (keyeq_iff a a) eq_refl) in K1. discriminate.
Qed.

(** One response frame sent by ES240: only the stream it belongs to
    changes, by one frame; slots and keys are unchanged; no request is
    delivered. *)
Lemma send_one (s : bstate Q D E) k f s' l : step2 s (BX (XSend k f)) = Some (s', l) ->
  bqdel l = None /\ exists sl, slot_at (fl (bx s)) k = Some sl /\ In (k, sgen sl, xsid f) (map xkey (xss (bx s))) /\
  map xkey (xss (bx s')) = map xkey (xss (bx s)) /\
  (forall j, option_map sgen (slot_at (fl (bx s')) j) = option_map sgen (slot_at (fl (bx s)) j)) /\
  forall y', In y' (xss (bx s')) -> exists y, In y (xss (bx s)) /\ xkey y = xkey y' /\
    sent y' = sent y ++ (if keyeq (xkey y') (k, sgen sl, xsid f) then [f] else []).
Proof.
  intros H. cbn [ESBi.bstep] in H. unfold bxstep in H. destruct (bx_ok p s (XSend k f)); [|discriminate].
  destruct (xstep lim d0 dec info (bx s) (XSend k f)) as [(x', l0)|] eqn:Xs; [|discriminate].
  injection H as <- <-. split; [reflexivity|]. cbn [bx]. cbn -[xsend] in Xs. unfold xsend in Xs.
  destruct (slot_at (fl (bx s)) k) as [sl|] eqn:Sl; [|discriminate].
  destruct (nth_error (xcs (bx s)) k) as [xc|]; [|discriminate].
  destruct (xfind (xss (bx s)) (k, sgen sl, xsid f)) as [y|] eqn:Fy; [|discriminate].
  destruct (H2Frame.cont_step (sopen xc) (xwire f)) as [st'|]; [|discriminate].
  destruct (sauto (ssp y) f) as [p'|]; [|discriminate].
  destruct (slive sl && sendable (base (fl (bx s))) (k, sgen sl, xsid f)); [|discriminate].
  destruct (frun lim (fl (bx s)) (send_fes k f)) as [(fl', ls)|] eqn:Fr; [|discriminate].
  injection Xs as <- _. cbn [xss fl]. destruct (xfind_in _ _ _ Fy) as (Iy & Ky).
  exists sl. split; [reflexivity|]. split; [rewrite <- Ky; apply in_map; exact Iy|].
  split; [apply xset_keys; cbn; exact Ky|]. split.
  - intros j. pose proof (send_fes_same lim _ _ _ _ _ Fr) as Sm. destruct (slot_at fl' j) as [sl'|] eqn:Sj.
    + destruct (slot_same _ _ _ _ j sl' Sm Sj) as (sl0 & S0 & G & _). rewrite S0. cbn. rewrite G. reflexivity.
    + pose proof (sm_slot _ _ _ _ Sm j) as E1. rewrite Sj in E1. destruct (slot_at (fl (bx s)) j); [discriminate|reflexivity].
  - intros y' Hy. apply in_xset in Hy as [->|(Hy & Nk)].
    + exists y. cbn [xkey sent]. split; [exact Iy|]. split; [reflexivity|]. rewrite Ky, (proj2 (keyeq_iff _ _) eq_refl). reflexivity.
    + exists y'. split; [exact Hy|]. split; [reflexivity|]. destruct (keyeq (xkey y') (k, sgen sl, xsid f)) eqn:K.
      * apply keyeq_iff in K. contradiction.
      * rewrite app_nil_r. reflexivity.
Qed.

Lemma gen_key (s : bstate Q D E) x sl : gen_ok s x = true -> slot_at (fl (bx s)) (kslot x) = Some sl -> (kslot x, sgen sl, ksid x) = x.
Proof.
  unfold gen_ok. intros G S. rewrite S in G. apply Nat.eqb_eq in G. rewrite G. symmetry. apply key_split.
Qed.

(** The proxy's frames for one response, sent in a row on stream [x]. *)
Lemma sends_run (s : bstate Q D E) x F s' ls : gen_ok s x = true -> Forall (fun f => xsid f = ksid x) F ->
  run2 s (sends (kslot x) F) = Some (s', ls) ->
  (forall b m, XR (XS s b m) -> XR (XS s' b m)) /\ map xkey (xss (bx s')) = map xkey (xss (bx s)) /\
  (F <> [] -> In x (map xkey (xss (bx s)))) /\ gen_ok s' x = true /\
  forall y', In y' (xss (bx s')) -> exists y, In y (xss (bx s)) /\ xkey y = xkey y' /\
    sent y' = sent y ++ (if keyeq (xkey y') x then F else []).
Proof.
  revert s ls. induction F as [|f F IH]; intros s ls G Fs Rn; unfold sends in Rn; cbn [map ESBi.brun] in Rn; try fold (sends (kslot x) F) in Rn.
  - injection Rn as <- _. split; [auto|]. split; [reflexivity|]. split; [intros C; exfalso; exact (C eq_refl)|].
    split; [exact G|]. intros y' Hy. exists y'. split; [exact Hy|]. split; [reflexivity|].
    destruct (keyeq (xkey y') x); rewrite app_nil_r; reflexivity.
  - inversion Fs as [|? ? Sf Fs']; subst.
    destruct (step2 s (BX (XSend (kslot x) f))) as [(s1, l1)|] eqn:S1; [|discriminate].
    destruct (run2 s1 (sends (kslot x) F)) as [(s2, ls2)|] eqn:R2; [|discriminate]. injection Rn as <- _.
    destruct (send_one s _ _ _ _ S1) as (Bq & sl & Sl & Ik & Ks & Gs & Ys).
    assert (Kx : (kslot x, sgen sl, xsid f) = x) by (rewrite Sf; exact (gen_key s x sl G Sl)).
    rewrite Kx in Ik, Ys.
    assert (G1 : gen_ok s1 x = true).
    { unfold gen_ok in *. specialize (Gs (kslot x)). rewrite Sl in Gs. destruct (slot_at (fl (bx s1)) (kslot x)); [|discriminate].
      cbn in Gs. injection Gs as Gs. rewrite Gs. rewrite Sl in G. exact G. }
    destruct (IH s1 ls2 G1 Fs' R2) as (Xr & Ks2 & _ & G2 & Ys2).
    split; [|split; [rewrite Ks2; exact Ks|split; [intros _; exact Ik|split; [exact G2|]]]].
    + intros b m H. apply Xr. eapply RNext; [exact H|]. eapply ESXJoint.XS2; [exact S1|exact Bq].
    + intros y' Hy. destruct (Ys2 y' Hy) as (y1 & I1 & K1 & E1). destruct (Ys y1 I1) as (y0 & I0 & K0 & E0).
      exists y0. split; [exact I0|]. split; [congruence|]. rewrite E1, E0, K1, <- app_assoc.
      destruct (keyeq (xkey y') x); reflexivity.
Qed.

(** The frames of one forwarded response are on its stream and not empty. *)
Lemma canon_info_sid sid (dd : Ex) l : Forall (fun f => xsid f = sid) (snd (canon_info enc sid dd l)).
Proof.
  revert dd. induction l as [|fs l IH]; intros dd; cbn; [constructor|].
  destruct (enc dd fs) as [d1 raw]. specialize (IH d1). destruct (canon_info enc sid d1 l) as [d2 F]. cbn in *.
  constructor; [reflexivity|exact IH].
Qed.

Lemma canon_sid sid (dd : Ex) x : Forall (fun f => xsid f = sid) (snd (canon enc sid dd x)) /\ snd (canon enc sid dd x) <> [].
Proof.
  unfold canon. pose proof (canon_info_sid sid dd (minfo x)) as Ci.
  destruct (canon_info enc sid dd (minfo x)) as [d1 Fi]. cbn in Ci. destruct (enc d1 (mhead x)) as [d2 rh].
  destruct (mtrail x) as [|t0 tr].
  - destruct (mbody x) as [|b bd]; cbn; (split; [apply Forall_app; split; [exact Ci|repeat constructor]|]);
      intros C; apply app_eq_nil in C as (_ & C); discriminate.
  - destruct (enc d2 (t0 :: tr)) as [d3 rt]. destruct (mbody x) as [|b bd]; cbn;
      (split; [apply Forall_app; split; [exact Ci|repeat constructor]|]); intros C; apply app_eq_nil in C as (_ & C); discriminate.
Qed.

Lemma pframes_sid sid dd m fn r dd' F : pframes sid dd m fn r = Some (dd', F) -> Forall (fun f => xsid f = sid) F /\ F <> [].
Proof.
  unfold pframes. destruct fn.
  - destruct (cv_final p m r) as [xm|]; [|discriminate]. cbn [option_map]. intros H. injection H as H.
    pose proof (canon_sid sid dd xm) as Cs. rewrite H in Cs. exact Cs.
  - destruct (cv_info p r) as [fs|]; [|discriminate]. cbn [option_map]. destruct (enc dd fs) as [d1 raw]. intros H. injection H as _ <-.
    split; [repeat constructor|discriminate].
Qed.

Lemma nth_app_l {T} (l m : list T) i a : nth_error l i = Some a -> nth_error (l ++ m) i = Some a.
Proof. intros H. rewrite nth_error_app1; [exact H|apply nth_error_Some; congruence]. Qed.

Lemma nth_snoc_inv {T} (l : list T) a n b : nth_error (l ++ [a]) n = Some b -> nth_error l n = Some b \/ (n = length l /\ b = a).
Proof.
  intros H. destruct (Nat.lt_ge_cases n (length l)) as [Lt|Ge].
  - left. rewrite nth_error_app1 in H by exact Lt. exact H.
  - right. rewrite nth_error_app2 in H by exact Ge. destruct (n - length l) as [|k] eqn:K; cbn in H.
    + split; [lia|congruence].
    + destruct k; discriminate.
Qed.

Lemma entry_ext J J' x o d : (exists l, xmap J' = xmap J ++ l) -> Entry J x o d -> Entry J' x o d.
Proof.
  intros (l & El) (Er & Ef). split; [exact (route_ext A Wr Q' Rsp B Ctx J J' d x (ex_intro _ l El) Er)|].
  intros F Eo. destruct (Ef F Eo) as (q & dd & dd' & Eq & Pf). exists q, dd, dd'. split; [|exact Pf].
  rewrite El. apply nth_app_l. exact Eq.
Qed.

Lemma yinv_init Y : YInit Y -> YInv Y.
Proof.
  intros (I & Er & _ & El). split; [apply RInit; exact I|]. rewrite Er, El. split; [cbn; lia|].
  split; [intros n x o H; destruct n; discriminate|]. split.
  - destruct I as ((Xi & _) & _). intros y Hy. destruct Xi as (_ & _ & Xs). rewrite Xs in Hy. destruct Hy.
  - split; [intros a []|]. intros x. reflexivity.
Qed.

(** INV201, INV209: one step keeps the invariant. *)
Theorem yinv_step Y e Y' : YInv Y -> YStep Y e Y' -> YInv Y'.
Proof.
  intros (Xr & Ln & En & Sl & Lk & Lp) St.
  destruct St as [J e0 J' rt en lg Xs Ns|J rt en lg d x Ed Er El|J rt en lg d x q Ed Eq Pn|J rt en lg d x q dd F s' ls Ed Eq El Go Pf Rn];
    unfold YInv; cbn [yj yrt ylog yen] in *; cbv beta in *.
  - (* an ES250 step *)
    assert (Xr' : XR J') by (eapply RNext; [exact Xr|exact Xs]).
    destruct (XSTP J e0 J' Xs) as ((lv & Ev) & (lm & Em) & _).
    split; [exact Xr'|]. split; [rewrite Ev, length_app; lia|]. split.
    + intros n x o H. destruct (En n x o H) as (d & Ed & Ent). exists d. split; [rewrite Ev; apply nth_app_l; exact Ed|].
      exact (entry_ext J J' x o d (ex_intro _ lm Em) Ent).
    + assert (Keep : (forall y', In y' (xss (bx (xh2 J'))) -> (exists y, In y (xss (bx (xh2 J))) /\ xkey y = xkey y' /\ sent y = sent y') \/
                        (sent y' = [] /\ ~ In (xkey y') (map xkey (xss (bx (xh2 J)))))) /\
                     (forall z, In z (map xkey (xss (bx (xh2 J)))) -> In z (map xkey (xss (bx (xh2 J')))))).
      { destruct Xs as [s0 e2 s1 l0 b0 m0 S0 Dl|s0 e2 s1 l0 b0 b1 m0 x0 mq q0 S0 Dl Bs|s0 b0 e2 b1 m0 Bs Nsb];
          cbn [ESXJoint.xh2] in *.
        - apply (step_keep s0 e2 s1 l0 S0).
          + intros k f ->. discriminate Ns.
          + destruct (XH2 _ Xr') as (Bi & _). exact (xinv_nodup lim _ (bi_x lim p W2 _ Bi)).
        - apply (step_keep s0 e2 s1 l0 S0).
          + intros k f ->. discriminate Ns.
          + destruct (XH2 _ Xr') as (Bi & _). exact (xinv_nodup lim _ (bi_x lim p W2 _ Bi)).
        - split; [intros y' Hy; left; exists y'; auto|auto]. }
      destruct Keep as (Kp & Kk). split; [|split; [intros a Ha; exact (Kk _ (Lk a Ha))|exact Lp]].
      intros y' Hy. destruct (Kp y' Hy) as [(y & Iy & Ky & Sy)|(S0 & Ni)].
      * rewrite <- Sy, <- Ky. exact (Sl y Iy).
      * rewrite S0. symmetry. rewrite filter_none; [reflexivity|]. intros a Ha. unfold onx.
        destruct (keyeq (fst a) (xkey y')) eqn:K; [|reflexivity]. apply keyeq_iff in K. rewrite <- K in Ni.
        exfalso. exact (Ni (Lk a Ha)).
  - (* dropped: the stream cannot take it *)
    split; [exact Xr|]. split; [rewrite length_app; cbn; assert (Ln2 : nth_error (vdl J) (length rt) <> None) by congruence; apply nth_error_Some in Ln2; lia|]. split.
    + intros n x' o H. apply nth_snoc_inv in H as [H|(-> & Hb)]; [exact (En n x' o H)|].
      injection Hb as -> ->. exists d. split; [exact Ed|]. split; [exact Er|]. intros F C; discriminate C.
    + split; [exact Sl|]. split; [exact Lk|]. intros x'. rewrite Lp, map_app, concat_app. cbn. rewrite !app_nil_r. reflexivity.
  - (* dropped: no translation *)
    split; [exact Xr|]. split; [rewrite length_app; cbn; assert (Ln2 : nth_error (vdl J) (length rt) <> None) by congruence; apply nth_error_Some in Ln2; lia|]. split.
    + intros n x' o H. apply nth_snoc_inv in H as [H|(-> & Hb)]; [exact (En n x' o H)|].
      injection Hb as -> ->. exists d. split; [exact Ed|]. split; [unfold ESXRoute.route; rewrite Eq; reflexivity|]. intros F C; discriminate C.
    + split; [exact Sl|]. split; [exact Lk|]. intros x'. rewrite Lp, map_app, concat_app. cbn. rewrite !app_nil_r. reflexivity.
  - (* converted and sent *)
    destruct (pframes_sid _ _ _ _ _ _ _ Pf) as (Fs & Fne).
    destruct (sends_run _ x F s' ls Go Fs Rn) as (Xl & Ks & Ix & _ & Ys).
    split; [destruct J; exact (Xl _ _ Xr)|]. cbn [ESXJoint.xh1 ESXJoint.xmap ESXJoint.xh2].
    split; [rewrite length_app; cbn; assert (Ln2 : nth_error (vdl J) (length rt) <> None) by congruence; apply nth_error_Some in Ln2; lia|]. split.
    + intros n x' o H. apply nth_snoc_inv in H as [H|(-> & Hb)]; [exact (En n x' o H)|].
      injection Hb as -> ->. exists d. split; [exact Ed|]. split; [unfold ESXRoute.route; cbn; rewrite Eq; reflexivity|].
      intros F' E'. injection E' as <-. exists q, (en (kslot x) (kgen x)), dd. split; [exact Eq|exact Pf].
    + split; [|split].
      * intros y' Hy. destruct (Ys y' Hy) as (y & Iy & Ky & Sy). rewrite Sy, (Sl y Iy), Ky, filter_app, map_app, filter_onx_map.
        rewrite (keyeq_sym x (xkey y')). destruct (keyeq (xkey y') x); [rewrite snd_pair_map; reflexivity|cbn; reflexivity].
      * intros a Ha. rewrite Ks. apply in_app_or in Ha as [Ha|Ha]; [exact (Lk a Ha)|].
        apply in_map_iff in Ha as (f & <- & _). exact (Ix Fne).
      * intros x'. rewrite filter_app, map_app, Lp, filter_onx_map, map_app, concat_app. cbn [map concat sel].
        destruct (keyeq x x'); [rewrite snd_pair_map, app_nil_r; reflexivity|cbn; rewrite app_nil_r; reflexivity].
Qed.

Theorem yinv_reach Y : YR Y -> YInv Y.
Proof. induction 1 as [Y I|Y e Y' _ IH St]; [exact (yinv_init Y I)|exact (yinv_step Y e Y' IH St)]. Qed.

(** ** ES318, INV208: a validated delivery answers a forwarded response *)

(** The stream a delivery completes: the frames it sent and its sender
    state are unchanged by the receive step, and the sender automaton
    over those frames ended where the stream is. *)
Lemma recv_info (s : xstate Q D) k s1 l x m : INVFrame.XInv lim s -> xrecv lim d0 dec info s k = Some (s1, l) -> xdel l = Some (x, m) ->
  exists y0, In y0 (xss s) /\ xkey y0 = x /\ sfold SP0 (sent y0) = Some (ssp y0) /\
    forall y, xfind (xss s1) x = Some y -> sent y = sent y0 /\ ssp y = ssp y0.
Proof.
  intros I H Dl. unfold xrecv in H. destruct (slot_at (fl s) k) as [sl|] eqn:Sl; [|discriminate].
  destruct (nth_error (xcs s) k) as [xc|] eqn:Xc; [|discriminate]. destruct (wq xc) as [|f rest]; [discriminate|].
  destruct (xfind (xss s) (k, sgen sl, xsid f)) as [y|] eqn:Fy; [|discriminate].
  destruct (H2Frame.cont_step (rst xc) (xwire f)); [|discriminate]. destruct (slive sl) eqn:Lv; [|discriminate].
  destruct (rout _ _ _ k xc y f) as [fes ro' d' r' m' dl ml blk|raw].
  - destruct (frun lim (fl s) fes) as [(fl', ls)|]; [|discriminate]. injection H as <- <-. cbn [xdel xss] in *.
    destruct dl; [|discriminate]. injection Dl as <- _. destruct (xfind_in _ _ _ Fy) as (Iy & Ky).
    exists y. split; [exact Iy|]. split; [exact Ky|]. split.
    + pose proof (sx_str _ _ _ _ _ (xi_slot lim s I k sl xc Sl Xc) Lv y Iy) as So.
      rewrite Ky in So. specialize (So eq_refl eq_refl). exact (so_ssp _ _ So).
    + intros y1 F1. rewrite (xfind_xset _ _ y _ Fy) in F1 by (cbn; exact Ky). injection F1 as <-. cbn. auto.
  - destruct (frun lim (fl s) [FT (TDrop k)]) as [(fl', ls)|]; [|discriminate]. injection H as _ <-. discriminate Dl.
Qed.

Definition IsInterim (x : key) (e : key * option (list xframe)) : Prop :=
  sel x e = [] \/ exists raw, sel x e = [hframe (ksid x) raw false].

Lemma sfold_interim x rt : Forall (IsInterim x) rt -> sfold SP0 (concat (map (sel x) rt)) = Some SP0 /\
  concat (map dcon (concat (map (sel x) rt))) = [].
Proof.
  induction 1 as [|e rt He _ IH]; [split; reflexivity|]. cbn [map concat]. rewrite sfold_app, map_app, concat_app.
  destruct He as [He|(raw & He)]; rewrite He; cbn; exact IH.
Qed.

Lemma concat_dcon (L : list (list xframe)) : concat (map dcon (concat L)) = concat (map (fun F => concat (map dcon F)) L).
Proof. induction L as [|F L IH]; cbn; [reflexivity|]. rewrite map_app, concat_app, IH. reflexivity. Qed.

Lemma concat_single {T} (L : list (list T)) n b : nth_error L n = Some b -> (forall i a, nth_error L i = Some a -> i <> n -> a = []) ->
  concat L = b.
Proof.
  revert n. induction L as [|a L IH]; intros n H Z; [destruct n; discriminate|]. destruct n as [|n]; cbn in H.
  - injection H as ->. cbn. rewrite (proj2 (concat_nil_Forall L)); [apply app_nil_r|].
    apply Forall_forall. intros c Hc. apply In_nth_error in Hc as (i & Hi). exact (Z (S i) c Hi ltac:(lia)).
  - cbn. rewrite (Z 0 a eq_refl ltac:(lia)). cbn. apply (IH n H). intros i c Hi Ni. exact (Z (S i) c Hi ltac:(lia)).
Qed.

(** The frames of an interim entry: one HEADERS frame without END_STREAM. *)
Lemma pframes_interim sid dd m r dd' F : pframes sid dd m false r = Some (dd', F) -> exists raw, F = [hframe sid raw false].
Proof.
  unfold pframes. destruct (cv_info p r) as [fs|]; [|discriminate]. cbn [option_map]. destruct (enc dd fs) as [d1 raw].
  intros H. injection H as _ <-. exists raw. reflexivity.
Qed.

Lemma pframes_final sid dd m r dd' F : pframes sid dd m true r = Some (dd', F) ->
  exists xm, cv_final p m r = Some xm /\ F = snd (canon enc sid dd xm) /\ concat (map dcon F) = cvb m r.
Proof.
  unfold pframes. destruct (cv_final p m r) as [xm|] eqn:Cf; [|discriminate]. cbn [option_map]. intros H. injection H as H.
  exists xm. split; [reflexivity|]. assert (Fe : F = snd (canon enc sid dd xm)) by (rewrite H; reflexivity).
  split; [exact Fe|]. rewrite Fe, cv_frames_body. destruct (cv_final_ok p m r xm Cf) as (_ & _ & Eb & _). exact Eb.
Qed.

Lemma find_final x rt (Pf : nat -> Prop) :
  (forall i e, nth_error rt i = Some e -> IsInterim x e \/ exists F, e = (x, Some F) /\ Pf i) ->
  (exists i F, nth_error rt i = Some (x, Some F) /\ Pf i) \/ Forall (IsInterim x) rt.
Proof.
  revert Pf. induction rt as [|e rt IH]; intros Pf H; [right; constructor|].
  destruct (H 0 e eq_refl) as [He|(F & -> & P0)]; [|left; exists 0, F; auto].
  destruct (IH (fun i => Pf (S i))) as [(i & F & Ei & Pi)|Al].
  - intros i e' Ei. exact (H (S i) e' Ei).
  - left. exists (S i), F. auto.
  - right. constructor; assumption.
Qed.

(** ES318, INV208: every response the HTTP/2 client accepts (ES240's
    [bresp]) on stream [x] answers a final HTTP/1.1 response the proxy
    forwarded and sent on [x]; ES310's whole chain holds for it; it was
    validated for the method of the original request, which is the
    method the proxy converted with; its body is the converted body of
    that HTTP/1.1 response; every other response sent on [x] was
    interim. *)
Definition DelivOK (Y : yrs) (x : key) (mt : bytes) (M : xmsg) : Prop :=
  RespValid p mt M /\
  exists n d q F, nth_error (yrt Y) n = Some (x, Some F) /\ nth_error (vdl (yj Y)) n = Some d /\ d_fin Rsp d = true /\
    nth_error (xmap (yj Y)) (d_cl Rsp d) = Some (x, q) /\ mt = H2Msg.q_method q /\ route (yj Y) d = Some x /\
    (exists g1 pp k gn j, Owner A Wr Q' request Rsp B Ctx (xh1 (yj Y)) d g1 /\ d_cl Rsp d = g1 /\
       ESJoint.dpos g1 (jdisp A Wr Q' request Rsp B Ctx (xh1 (yj Y))) = Some pp /\
       JId A Wr Q' request Rsp B Ctx (xh1 (yj Y)) g1 pp k gn j /\ (d_k Rsp d, d_g Rsp d, d_j Rsp d) = (k, gn, j)) /\
    (exists dd dd' xm, pframes (ksid x) dd mt true (rof (d_rsp Rsp d)) = Some (dd', F) /\ cv_final p mt (rof (d_rsp Rsp d)) = Some xm /\
       F = snd (canon enc (ksid x) dd xm)) /\
    (forall r, to_rmsg M = Some r -> r_body r = cvb mt (rof (d_rsp Rsp d))) /\
    (forall n' F', nth_error (yrt Y) n' = Some (x, Some F') -> n' <> n -> exists d', nth_error (vdl (yj Y)) n' = Some d' /\ d_fin Rsp d' = false).

Theorem deliv_source Y e2 s' l x mt M : YR Y -> step2 (xh2 (yj Y)) e2 = Some (s', l) -> bresp l = Some (x, mt, M) ->
  DelivOK Y x mt M.
Proof.
  intros Hy S2 Br. unfold DelivOK. pose proof (yinv_reach Y Hy) as (Xr & Ln & En & Sl & Lk & Lp).
  set (J := yj Y) in *. destruct (XH2 J Xr) as (Bi & _).
  destruct (bresp_sound lim d0 dec info qd0 qdec p W2 _ _ _ _ x mt M Bi S2 Br) as (e0 & l0 & g & -> & Bl & Xs & Dl & V & _ & Rm & _).
  split; [exact V|].
  destruct (xstep_del lim d0 dec info _ _ _ _ x M Xs Dl) as (k & Hr).
  pose proof (bi_x lim p W2 _ Bi) as Xi.
  assert (Vd : vdel p (fun _ => mt) l0 = Some (x, M)) by (apply vdel_iff; split; [exact Dl|exact V]).
  destruct (es228_step lim d0 dec info p (fun _ => mt) _ k _ l0 x M Xi Hr Vd)
    as (_ & _ & sl & xc & y & r0 & _ & _ & _ & Fy & _ & _ & _ & Sp & _ & _ & Tr & Rb & _).
  destruct (recv_info _ k _ l0 x M Xi Hr Dl) as (y0 & Iy0 & Ky0 & Sf0 & Same).
  destruct (Same y Fy) as (Sy & Py).
  assert (Plan : sent y0 = concat (map (sel x) (yrt Y))) by (rewrite (Sl y0 Iy0), Ky0; apply Lp).
  (* classify the entries routed to x *)
  assert (Cls : forall i e, nth_error (yrt Y) i = Some e -> IsInterim x e \/
            exists F d, e = (x, Some F) /\ nth_error (vdl J) i = Some d /\ d_fin Rsp d = true).
  { intros i (x', o) Ei. destruct (En i x' o Ei) as (d & Ed & _ & Ef).
    destruct o as [F|]; [|left; left; reflexivity]. unfold IsInterim, sel. destruct (keyeq x' x) eqn:K; [|left; left; reflexivity].
    apply keyeq_iff in K. subst x'. destruct (Ef F eq_refl) as (q & dd & dd' & _ & Pf).
    destruct (d_fin Rsp d) eqn:Fd.
    - right. exists F, d. auto.
    - left. right. exact (pframes_interim _ _ _ _ _ _ Pf). }
  (* a final entry exists: otherwise the stream would not have ended *)
  destruct (find_final x (yrt Y) (fun i => exists d, nth_error (vdl J) i = Some d /\ d_fin Rsp d = true)) as [(n & F & En0 & d & Ed & Fd)|Al].
  { intros i e Ei. destruct (Cls i e Ei) as [C|(F & d & -> & Ed & Fd)]; [left; exact C|right; exists F; split; [reflexivity|exists d; auto]]. }
  2:{ exfalso. destruct (sfold_interim x _ Al) as (Sf & _). rewrite <- Plan, Sf0 in Sf. injection Sf as Sf. congruence. }
  destruct (En n x (Some F) En0) as (d' & Ed' & Er & Ef). rewrite Ed in Ed'. injection Ed' as <-.
  destruct (Ef F eq_refl) as (q & dd & dd' & Eq & Pf). rewrite Fd in Pf.
  assert (Id : In d (vdl J)) by (exact (nth_error_In _ _ Ed)).
  destruct (RCHAIN J d Xr Id) as (g1 & pp & k0 & gn & j & x1 & q1 & m1 & g2 & Ow & Cl & Dp & Ji & Pos & Em & _ & _ & Rm1 & _).
  rewrite <- Cl, Eq in Em. injection Em as <- <-.
  assert (Mt : mt = H2Msg.q_method q) by exact (proj2 (rm_unique p _ x g mt g2 _ Rm Rm1)).
  rewrite <- Mt in Pf. destruct (pframes_final _ _ _ _ _ _ Pf) as (xm & Cf & Fe & Fb).
  assert (Other : forall n' F', nth_error (yrt Y) n' = Some (x, Some F') -> n' <> n ->
            exists d', nth_error (vdl J) n' = Some d' /\ d_fin Rsp d' = false).
  { intros n' F' E' Nn. destruct (En n' x (Some F') E') as (d2 & Ed2 & Er2 & _). exists d2. split; [exact Ed2|].
    destruct (d_fin Rsp d2) eqn:F2; [|reflexivity]. exfalso. apply Nn. exact (RFIN J n' n d2 d x Xr Ed2 Ed F2 Fd Er2 Er). }
  exists n, d, q, F. split; [exact En0|]. split; [exact Ed|]. split; [exact Fd|]. split; [exact Eq|]. split; [exact Mt|].
  split; [exact Er|]. split; [exists g1, pp, k0, gn, j; auto|]. split; [exists dd, dd', xm; auto|]. split; [|exact Other].
  intros r Tr'. rewrite Tr in Tr'. injection Tr' as <-. rewrite Rb, Sy, Plan, concat_dcon.
  apply (concat_single _ n). { rewrite !nth_error_map, En0. cbn. rewrite (proj2 (keyeq_iff x x) eq_refl). rewrite Fb. reflexivity. }
  intros i c Ei Ni. rewrite !nth_error_map in Ei. destruct (nth_error (yrt Y) i) as [e|] eqn:Eie; [|discriminate]. injection Ei as <-.
  destruct (Cls i e Eie) as [[C|(raw & C)]|(F2 & d2 & -> & Ed2 & F2d)]; [rewrite C; reflexivity|rewrite C; reflexivity|].
  exfalso. destruct (En i x (Some F2) Eie) as (d3 & Ed3 & Er3 & _). rewrite Ed2 in Ed3. injection Ed3 as <-.
  apply Ni. exact (RFIN J i n d2 d x Xr Ed2 Ed F2d Fd Er3 Er).
Qed.


(** ** ES320, INV210: the main theorem *)

(** What a sent entry carries: the converted message of the HTTP/1.1
    response, for the method of the original request, preserved
    ([RespPreserved]) and valid for ES230 ([RespValid]); an interim
    response is one valid interim field block. *)
Definition SentOK (J : xst) (x : key) (F : list xframe) (d : dlv Rsp) : Prop :=
  exists q, nth_error (xmap J) (d_cl Rsp d) = Some (x, q) /\
    ((d_fin Rsp d = true /\ exists xm dd, cv_final p (H2Msg.q_method q) (rof (d_rsp Rsp d)) = Some xm /\
        RespPreserved (H2Msg.q_method q) [] (rof (d_rsp Rsp d)) xm /\ RespValid p (H2Msg.q_method q) xm /\ F = snd (canon enc (ksid x) dd xm)) \/
     (d_fin Rsp d = false /\ exists fs, cv_info p (rof (d_rsp Rsp d)) = Some fs /\ InterimOK p fs /\ BlockOf (rof (d_rsp Rsp d)) fs)).

Definition Concl320 (Y : yrs) : Prop :=
  YInv Y /\ XInv lim p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx (yj Y) /\
  (** every entry: ES310's chain; every sent entry: the converted response *)
  (forall n x o, nth_error (yrt Y) n = Some (x, o) -> exists d, nth_error (vdl (yj Y)) n = Some d /\ route (yj Y) d = Some x /\
     forall F, o = Some F -> SentOK (yj Y) x F d) /\
  (** a stream nothing was forwarded to has sent no response frame *)
  (forall y, In y (xss (bx (xh2 (yj Y)))) -> (forall n F, nth_error (yrt Y) n = Some (xkey y, Some F) -> False) -> sent y = []) /\
  (** every validated delivery, at any next step *)
  (forall e2 s' l x mt M, step2 (xh2 (yj Y)) e2 = Some (s', l) -> bresp l = Some (x, mt, M) -> DelivOK Y x mt M) /\
  (** a forwarding step sends only on an eligible stream, only its own frames *)
  (forall Y', YStep Y YFwd Y' -> ylog Y' = ylog Y \/
     exists x F, yrt Y' = yrt Y ++ [(x, Some F)] /\ elig (xh2 (yj Y)) x = true /\ ylog Y' = ylog Y ++ map (fun f => (x, f)) F).

Lemma sel_none x rt : (forall n F, nth_error rt n = Some (x, Some F) -> False) -> concat (map (sel x) rt) = [].
Proof.
  induction rt as [|(x', o) rt IH]; intros H; [reflexivity|]. cbn [map concat].
  rewrite IH by (intros n F En1; exact (H (S n) F En1)). rewrite app_nil_r. unfold sel.
  destruct o as [F|]; [|reflexivity]. destruct (keyeq x' x) eqn:K; [|reflexivity].
  apply keyeq_iff in K. subst x'. exfalso. exact (H 0 F eq_refl).
Qed.

Theorem es320 Y : YR Y -> Concl320 Y.
Proof.
  intros Hy. pose proof (yinv_reach Y Hy) as Yi. pose proof Yi as (Xr & Ln & En & Sl & Lk & Lp).
  split; [exact Yi|]. split; [exact (x_inv lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ Xr)|].
  split; [|split; [|split; [intros e2 s' l x mt M S2 Br; exact (deliv_source Y e2 s' l x mt M Hy S2 Br)|]]].
  - intros n x o Eo0. destruct (En n x o Eo0) as (d & Ed & Er & Ef). exists d. split; [exact Ed|]. split; [exact Er|].
    intros F Eo. destruct (Ef F Eo) as (q & dd & dd' & Eq & Pf). exists q. split; [exact Eq|]. unfold pframes in Pf.
    destruct (d_fin Rsp d) eqn:Fd.
    + left. split; [reflexivity|]. destruct (cv_final p (H2Msg.q_method q) (rof (d_rsp Rsp d))) as [xm|] eqn:Cf; [|discriminate].
      cbn [option_map] in Pf. injection Pf as Pf. exists xm, dd.
      assert (Cs : cv_seq p (H2Msg.q_method q) [] (rof (d_rsp Rsp d)) = Some xm).
      { unfold cv_seq. cbn [cv_infos]. rewrite Cf. destruct (cv_final_ok p _ _ xm Cf) as (Ei & _).
        destruct xm as [i h b tr]. cbn in Ei |- *. rewrite Ei. reflexivity. }
      split; [reflexivity|]. split; [exact (cv_preserved p _ [] _ xm Cs)|]. split; [exact (cv_valid p _ [] _ xm Cs)|].
      rewrite Pf. reflexivity.
    + right. split; [reflexivity|]. destruct (cv_info p (rof (d_rsp Rsp d))) as [fs|] eqn:Ci; [|discriminate].
      exists fs. destruct (cv_info_ok p _ fs Ci) as (_ & _ & B0 & Io). auto.
  - intros y Hy1 Nf. rewrite (Sl y Hy1), Lp. exact (sel_none _ _ Nf).
  - intros Y' St. inversion St as [| J rt en lg d x Ed Er El E1 E2 | J rt en lg d x q Ed Eq Pn E1 E2 |
                                    J rt en lg d x q dd F s' ls Ed Eq El Go Pf Rn E1 E2]; subst; cbn [ylog yrt yj].
    + left. reflexivity.
    + left. reflexivity.
    + right. exists x, F. auto.
Qed.

(** ** Lifting runs without response frames into the forwarding model *)

Definition is_send2 (e : bev Q) : bool := match e with BX (XSend _ _) => true | _ => false end.

Theorem y_lift2 s b m rt en lg es s' ls : YR (YRS (XS s b m) rt en lg) -> run2 s es = Some (s', ls) ->
  forallb (fun e => negb (is_send2 e)) es = true ->
  YR (YRS (XS s' (ESXJoint.bsubs t A Wr Q' Rsp B Ctx b (length m) (ESXJoint.dels ls)) (m ++ ESXJoint.dels ls)) rt en lg).
Proof.
  revert s b m ls. induction es as [|e es IH]; intros s b m ls H Rn Ns; cbn -[ESBi.bstep] in Rn.
  - injection Rn as <- <-. cbn. rewrite app_nil_r. exact H.
  - cbn [forallb] in Ns. apply andb_true_iff in Ns as (N1 & Ns).
    destruct (step2 s e) as [(s1, l)|] eqn:E1; [|discriminate].
    destruct (run2 s1 es) as [(s2, ls2)|] eqn:R2; [|discriminate]. injection Rn as <- <-.
    rewrite ESXJoint.dels_cons. destruct (bqdel l) as [((x, mq), q)|] eqn:Dq.
    + assert (H1 : YR (YRS (XS s1 (ESXJoint.bsub A Wr Q' Rsp B Ctx b (length m) (h1_req t q)) (m ++ [(x, q)])) rt en lg)).
      { eapply RNext; [exact H|]. apply YSJ.
        - exact (ESXJoint.XS2d lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx
                   s e s1 l b _ m x mq q E1 Dq (ESXJoint.bsub_step A Wr Q' wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx _ _ _)).
        - destruct e as [[]| | | |]; cbn in N1 |- *; try reflexivity; discriminate N1. }
      pose proof (IH s1 _ _ ls2 H1 R2 Ns) as H2. rewrite length_app, <- app_assoc in H2. cbn in H2.
      rewrite Nat.add_1_r in H2. exact H2.
    + apply (IH s1 b m ls2); [|exact R2|exact Ns]. eapply RNext; [exact H|]. apply YSJ.
      * exact (ESXJoint.XS2 lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx s e s1 l b m E1 Dq).
      * destruct e as [[]| | | |]; cbn in N1 |- *; try reflexivity; discriminate N1.
Qed.

Theorem y_lift1 s b0 m b rt en lg : YR (YRS (XS s b0 m) rt en lg) ->
  Reach (ESBytes.bstate A Wr Q' request Rsp B Ctx) (ESBytes.bev Wr request Rsp) (fun b1 => b1 = b0)
    (fun b1 e b2 => BStep A Wr Q' request wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx b1 e b2 /\
                    ESXJoint.NoSub Wr Rsp e) b ->
  YR (YRS (XS s b m) rt en lg).
Proof.
  intros H Rb. induction Rb as [b1 ->|b1 e b2 _ IH (St & Ns)]; [exact H|].
  eapply RNext; [exact IH|]. apply (YSJ _ (ESXJoint.X1 Wr Rsp e)); [|reflexivity].
  exact (ESXJoint.XS1 lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx s b1 e b2 m St Ns).
Qed.

End YResp.
