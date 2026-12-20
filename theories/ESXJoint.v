(** * ES-VI-E1, part 1: one execution across HTTP/2 and HTTP/1.1
      (ES241–ES247)

    The front end is ES240's bidirectional HTTP/2 model ([ESBi.bstep]);
    the back end is ES180's HTTP/1.1 model ([ESBytes.BStep]), whose
    request type is here the HTTP/1.1 request [Spec.request] produced by
    the downgrade ([DowngradeAgree.h1_req]).  The proxy buffers whole
    requests: on the step where the HTTP/2 side delivers a request
    ([bqdel]), the same joint step submits its translation to the
    HTTP/1.1 side ([UESubmit]) as a fresh client, and records which
    HTTP/2 stream the submission came from ([xmap]).  Dispatch, writes,
    commits and responses on the HTTP/1.1 side are ES180's own steps.

    - ES241 [xst], [XInit]: the joint state.
    - ES242 [xev], [XStep]: the joint events and their schedule; the two
      sides interleave freely.
    - ES243 the identity relation: [xmap] is built by the steps (it is
      the list of requests the HTTP/2 side delivered, in delivery order,
      [xmap_dels]); every HTTP/1.1 submission [g1] is the translation of
      the request delivered on [fst (nth g1 xmap)]; see [ESXMain] for
      the chain to the dispatch position and connection.
    - ES246 [x_proj2]: the HTTP/2 side of every joint execution is an
      ES240 run.
    - ES247 [x_proj1]: the HTTP/1.1 side of every joint execution is an
      ES180 execution, whose submissions are exactly the translated
      requests ([xsub_ok]).

    Also: [dels_once]: the HTTP/2 side delivers each stream's request at
    most once (a second delivery would need the record to leave
    [RDone]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify ESResp
  INVCore INVEvent INVChain INVInterval INVOblig INVJoint ESGen ESBytes ESTerm ESLife ESJoint.
From FvHttp Require Import ESMux INVMux ESMuxTerm ESMuxMain ESFlow INVFlow
  ESFrame INVFrame ESFrameMain ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree.
Import ListNotations.

(** ** The HTTP/2 side delivers each stream's request at most once *)
Section Once.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W : nat.

Definition fph (r : rph) : Prop := r = RDone \/ r = RBad.

(** The delivered requests of a list of labels, in order. *)
Definition dels (ls : list (blbl Q)) : list (key * H2Msg.h2req) :=
  flat_map (fun l => match bqdel l with Some (x, _, q) => [(x, q)] | None => [] end) ls.

Lemma dels_app l1 l2 : dels (l1 ++ l2) = dels l1 ++ dels l2.
Proof. unfold dels. apply flat_map_app. Qed.

Lemma dels_cons l ls : dels (l :: ls) = match bqdel l with Some (x, _, q) => [(x, q)] | None => [] end ++ dels ls.
Proof. reflexivity. Qed.

Lemma mev_fin st v : fph (fst st) -> fst (mev nf st v) = RBad.
Proof. destruct st as [r m]. intros [H|H]; cbn in H; subst r; destruct v; reflexivity. Qed.

Lemma qmsg_fin late y ev r m evs : qmsg late y ev = (r, m, evs) -> fph (qph y) -> fph r.
Proof.
  unfold qmsg. intros H F. destruct ev as [v|]; [|injection H as <- _ _; exact F].
  destruct late; [injection H as <- _ _; right; reflexivity|].
  destruct (mev nf (qph y, qacc y) v) as [r0 m0] eqn:Ev. injection H as <- _ _.
  right. pose proof (mev_fin (qph y, qacc y) v F) as B. rewrite Ev in B. exact B.
Qed.

Lemma qmsg_done y v r m evs : qmsg false y (Some v) = (r, m, evs) -> r = RDone -> ~ fph (qph y).
Proof.
  unfold qmsg. destruct (mev nf (qph y, qacc y) v) as [r0 m0] eqn:Ev. intros H. injection H as <- _ _. intros -> F.
  pose proof (mev_fin (qph y, qacc y) v F) as B. rewrite Ev in B. discriminate B.
Qed.

(** A finished record stays finished. *)
Lemma bstep_fin (s : bstate Q D E) e s' l x y : ESBi.bstep lim d0 dec info qd0 qdec p W s e = Some (s', l) ->
  qfind (bqs s) x = Some y -> fph (qph y) -> exists y', qfind (bqs s') x = Some y' /\ fph (qph y').
Proof.
  intros H Y F.
  assert (Gen : forall x0 y0 y1, qfind (bqs s) x0 = Some y0 -> qkey y1 = x0 -> (fph (qph y0) -> fph (qph y1)) ->
             exists y', qfind (qset (bqs s) x0 y1) x = Some y' /\ fph (qph y')).
  { intros x0 y0 y1 Y0 K1 F1. destruct (keyeq x0 x) eqn:Ex.
    - apply keyeq_iff in Ex. rewrite Ex in Y0, K1 |- *. assert (Ey : y0 = y) by congruence. subst y0.
      exists y1. rewrite (qfind_qset_same _ _ _ _ Y K1). auto.
    - exists y. rewrite qfind_qset_other; [|exact K1|intros C; rewrite C, keyeq_refl in Ex; discriminate]. auto. }
  destruct e as [e0|k f|k|k o n|k]; cbn [ESBi.bstep] in H.
  - unfold bxstep in H. destruct (bx_ok p s e0); [|discriminate]. destruct (xstep _ _ _ _ _ _) as [(x', l0)|]; [|discriminate].
    injection H as <- _. exists y. cbn [bqs]. rewrite (qfind_app _ _ _ _ Y). auto.
  - destruct (qsend_shape s k f s' l H) as (sl & qc & y0 & st' & p' & _ & _ & _ & _ & Y0 & _ & _ & _ & _ & _ & -> & _).
    cbn [bqs]. exact (Gen _ y0 (qs_snd y0 p' f) Y0 (proj2 (qfind_in _ _ _ Y0)) (fun Fy => Fy)).
  - destruct (qrecv_shape qdec p s k s' l H) as (sl & qc & f & rest & y0 & st1 & _ & _ & _ & _ & _ & Y0 & _ & _ & _ & Br).
    destruct Br as [(_ & -> & _)|(_ & _ & _ & ro' & e' & ev & blk & _ & Rest)]; [exists y; auto|].
    cbv zeta in Rest. destruct (qmsg (qlate (base (fl (bx s))) (k, sgen sl, xsid f)) y0 ev) as [[r m] evs] eqn:Qm.
    destruct Rest as (_ & Qs & _). rewrite Qs.
    exact (Gen _ y0 (qs_rcv y0 f r m evs) Y0 (proj2 (qfind_in _ _ _ Y0)) (qmsg_fin _ _ _ _ _ _ Qm)).
  - unfold qupd in H. destruct (slot_at _ k) as [sl|]; [|discriminate]. destruct (nth_error (bqc s) k) as [qc|]; [|discriminate].
    destruct (_ && _ && _); [|discriminate]. destruct o as [sid|].
    + destruct (qfind (bqs s) _) as [y0|] eqn:Y0; [|discriminate]. injection H as <- _.
      cbn [bqs]. exact (Gen _ y0 (qs_upd y0 n) Y0 (proj2 (qfind_in _ _ _ Y0)) (fun Fy => Fy)).
    + injection H as <- _. exists y. auto.
  - unfold qarr in H. destruct (slot_at _ k) as [sl|]; [|discriminate]. destruct (nth_error (bqc s) k) as [qc|]; [|discriminate].
    destruct (_ && _); [|discriminate]. destruct (qup qc) as [|(o, n) rest]; [discriminate|]. destruct o as [sid|].
    + destruct (qfind (bqs s) _) as [y0|] eqn:Y0; [|discriminate]. injection H as <- _.
      cbn [bqs]. exact (Gen _ y0 (qs_arr y0 n) Y0 (proj2 (qfind_in _ _ _ Y0)) (fun Fy => Fy)).
    + injection H as <- _. exists y. auto.
Qed.

(** A request is delivered on the step its record enters [RDone] from an
    unfinished phase. *)
Lemma bstep_del (s : bstate Q D E) e s' l x m q : ESBi.bstep lim d0 dec info qd0 qdec p W s e = Some (s', l) ->
  bqdel l = Some (x, m, q) ->
  (exists y, qfind (bqs s) x = Some y /\ ~ fph (qph y)) /\ (exists y', qfind (bqs s') x = Some y' /\ fph (qph y')).
Proof.
  intros H Dq. destruct e as [e0|k f|k|k o n|k]; cbn [ESBi.bstep] in H.
  - unfold bxstep in H. destruct (bx_ok p s e0); [|discriminate]. destruct (xstep _ _ _ _ _ _) as [(x', l0)|]; [|discriminate].
    injection H as _ <-. discriminate.
  - unfold qsend in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k); [|discriminate].
    destruct (qfind _ _); [|discriminate]. destruct (cstep _ _); [|discriminate]. destruct (sauto _ _); [|discriminate].
    destruct (_ && _); [|discriminate]. injection H as _ <-. discriminate.
  - destruct (qrecv_shape qdec p s k s' l H) as (sl & qc & f & rest & y0 & st1 & _ & _ & _ & _ & _ & Y0 & _ & _ & _ & Br).
    destruct Br as [(_ & _ & _ & Dn & _)|(_ & _ & _ & ro' & e' & ev & blk & _ & Rest)]; [rewrite Dn in Dq; discriminate|].
    cbv zeta in Rest. destruct (qmsg (qlate (base (fl (bx s))) (k, sgen sl, xsid f)) y0 ev) as [[r m1] evs] eqn:Qm.
    destruct Rest as (_ & Qs & _ & _ & Dl). rewrite Dl in Dq.
    destruct (qlate (base (fl (bx s))) (k, sgen sl, xsid f)) eqn:Lt.
    { unfold qdel in Dq. cbn in Dq. rewrite andb_false_r in Dq. discriminate. }
    apply qdel_iff in Dq as (-> & <- & Hv & _ & -> & _).
    destruct ev as [v|]; [|discriminate Hv].
    destruct (qfind_in _ _ _ Y0) as (_ & Ky0). split.
    + exists y0. split; [exact Y0|exact (qmsg_done y0 v RDone m evs Qm eq_refl)].
    + exists (qs_rcv y0 f RDone m evs). rewrite Qs. split; [exact (qfind_qset_same _ _ y0 (qs_rcv y0 f RDone m evs) Y0 Ky0)|left; reflexivity].
  - unfold qupd in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k); [|discriminate].
    destruct (_ && _ && _); [|discriminate]. destruct o; [destruct (qfind _ _); [|discriminate]|]; injection H as _ <-; discriminate.
  - unfold qarr in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k) as [qc|]; [|discriminate].
    destruct (_ && _); [|discriminate]. destruct (qup qc) as [|(o, n) rest]; [discriminate|].
    destruct o; [destruct (qfind _ _); [|discriminate]|]; injection H as _ <-; discriminate.
Qed.

Definition OnceInv (s : bstate Q D E) (ls : list (blbl Q)) : Prop :=
  NoDup (map fst (dels ls)) /\ forall x q, In (x, q) (dels ls) -> exists y, qfind (bqs s) x = Some y /\ fph (qph y).

Lemma once_step (s : bstate Q D E) ls e s' l : OnceInv s ls -> ESBi.bstep lim d0 dec info qd0 qdec p W s e = Some (s', l) ->
  OnceInv s' (ls ++ [l]).
Proof.
  intros (Nd & Fi) H. unfold OnceInv. rewrite dels_app, dels_cons. change (dels []) with (@nil (key * H2Msg.h2req)). rewrite app_nil_r.
  destruct (bqdel l) as [((x, m), q)|] eqn:Dq.
  - destruct (bstep_del s e s' l x m q H Dq) as ((y & Y & Nf) & (y' & Y' & F')). split.
    + rewrite map_app. cbn [map fst]. apply NoDup_app; [exact Nd|constructor; [intro Hc; exact (False_ind _ Hc)|constructor]|].
      intros z Iz Ez. cbn in Ez. destruct Ez as [Ez|Ez]; [|destruct Ez]. subst z. apply in_map_iff in Iz as ((z0 & q0) & Ez & Iz). cbn in Ez. subst z0.
      destruct (Fi x q0 Iz) as (y0 & Y0 & F0). rewrite Y in Y0. injection Y0 as <-. exact (Nf F0).
    + intros z q0 Iz. apply in_app_or in Iz as [Iz|Ez].
      * destruct (Fi z q0 Iz) as (y0 & Y0 & F0). exact (bstep_fin s e s' l z y0 H Y0 F0).
      * cbn in Ez. destruct Ez as [Ez|Ez]; [|destruct Ez]. injection Ez as <- <-. exists y'. auto.
  - rewrite !app_nil_r. split; [exact Nd|]. intros z q0 Iz. destruct (Fi z q0 Iz) as (y0 & Y0 & F0).
    exact (bstep_fin s e s' l z y0 H Y0 F0).
Qed.

Lemma brun_snoc (s : bstate Q D E) es e : ESBi.brun lim d0 dec info qd0 qdec p W s (es ++ [e]) =
  match ESBi.brun lim d0 dec info qd0 qdec p W s es with
  | Some (s1, ls) => match ESBi.bstep lim d0 dec info qd0 qdec p W s1 e with Some (s2, l) => Some (s2, ls ++ [l]) | None => None end
  | None => None
  end.
Proof.
  revert s. induction es as [|e0 es IH]; intros s; cbn -[ESBi.bstep].
  - destruct (ESBi.bstep _ _ _ _ _ _ _ _ s e) as [(s2, l)|]; reflexivity.
  - destruct (ESBi.bstep _ _ _ _ _ _ _ _ s e0) as [(s1, l1)|]; [|reflexivity]. rewrite IH.
    destruct (ESBi.brun _ _ _ _ _ _ _ _ s1 es) as [(s2, ls)|]; [|reflexivity].
    destruct (ESBi.bstep _ _ _ _ _ _ _ _ s2 e) as [(s3, l)|]; reflexivity.
Qed.

Lemma once_run (s : bstate Q D E) es s' ls ls0 : OnceInv s ls0 -> ESBi.brun lim d0 dec info qd0 qdec p W s es = Some (s', ls) ->
  OnceInv s' (ls0 ++ ls).
Proof.
  revert s ls0 ls. induction es as [|e es IH]; intros s ls0 ls I H; cbn -[ESBi.bstep] in H.
  - injection H as <- <-. rewrite app_nil_r. exact I.
  - destruct (ESBi.bstep _ _ _ _ _ _ _ _ s e) as [(s1, l)|] eqn:E1; [|discriminate].
    destruct (ESBi.brun _ _ _ _ _ _ _ _ s1 es) as [(s2, ls2)|] eqn:R; [|discriminate]. injection H as <- <-.
    replace (ls0 ++ l :: ls2) with ((ls0 ++ [l]) ++ ls2) by (rewrite <- app_assoc; reflexivity).
    exact (IH s1 (ls0 ++ [l]) ls2 (once_step s ls0 e s1 l I E1) R).
Qed.

(** Each stream's request is delivered at most once along a run. *)
Theorem dels_once (s0 : bstate Q D E) es s ls : ESBi.brun lim d0 dec info qd0 qdec p W s0 es = Some (s, ls) ->
  NoDup (map fst (dels ls)).
Proof.
  intros H. assert (I0 : OnceInv s0 []) by (split; [constructor|intros x q []]).
  exact (proj1 (once_run s0 es s ls [] I0 H)).
Qed.

End Once.

(** ** The HTTP/1.1 side: submissions change only on [UESubmit] *)
Section H1.
Variables (A Wr Q' L : Type) (wb : Wr -> list A) (P : Wr -> Prop) (mr : mreader Q' A) (fwd : L -> Wr).
Variable Rsp : Type.
Variable fin : Rsp -> bool.
Variables (B Ctx : Type) (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
Variables (qctx : Q' -> Ctx) (lctx : L -> Ctx).

Definition IsSub (e : uev Wr L) : Prop := exists cl r, e = UESubmit Wr L cl r.

Lemma ustep_sub u e u' : UStep A Wr Q' L wb P mr fwd u e u' ->
  (~ IsSub e -> u_sub A Wr Q' L u' = u_sub A Wr Q' L u) /\
  (forall cl r, e = UESubmit Wr L cl r -> u_sub A Wr Q' L u' = u_sub A Wr Q' L u ++ [(cl, r)]).
Proof.
  intros H. destruct H; cbn [u_sub]; split; try (intros; reflexivity); try (intros cl0 r0 Ee; discriminate Ee).
  - intros N. exfalso. apply N. exists cl, r. reflexivity.
  - intros cl0 r0 Ee. injection Ee as <- <-. reflexivity.
Qed.

Lemma vstep_sub v e v' : VStep A Wr Q' L wb P mr fwd Rsp fin v e v' ->
  ((forall e0, e = VEU Wr L Rsp e0 -> ~ IsSub e0) -> u_sub A Wr Q' L (v_u A Wr Q' L Rsp v') = u_sub A Wr Q' L (v_u A Wr Q' L Rsp v)) /\
  (forall cl r, e = VEU Wr L Rsp (UESubmit Wr L cl r) ->
     u_sub A Wr Q' L (v_u A Wr Q' L Rsp v') = u_sub A Wr Q' L (v_u A Wr Q' L Rsp v) ++ [(cl, r)]).
Proof.
  intros H. destruct H; cbn [v_u u_sub].
  - split; [reflexivity|intros cl r Ee; discriminate Ee].
  - split; [reflexivity|intros cl0 r0 Ee; discriminate Ee].
  - destruct (ustep_sub _ _ _ H) as (S1 & S2). split.
    + intros N. exact (S1 (N e eq_refl)).
    + intros cl r Ee. injection Ee as Ee. exact (S2 cl r Ee).
  - split; [reflexivity|intros cl0 r0 Ee; discriminate Ee].
  - split; [reflexivity|intros cl0 r0 Ee; discriminate Ee].
Qed.

Local Abbreviation BSt := (BStep A Wr Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation jsb := (jsub A Wr Q' L Rsp B Ctx).

Ltac vsub := match goal with V : VStep _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct (vstep_sub _ _ _ V) as (S1 & S2) end.

Lemma bstep_sub b e b' : BSt b e b' ->
  ((forall e0, e = BReq Wr L Rsp e0 -> ~ IsSub e0) -> jsb b' = jsb b) /\
  (forall cl r, e = BReq Wr L Rsp (UESubmit Wr L cl r) -> jsb b' = jsb b ++ [(cl, r)]).
Proof.
  unfold jsub. intros H. destruct H; cbn [b_f].
  - inversion H; subst; cbn [f_v]; vsub; split;
      (intros N; apply S1; intros e1 Ee; injection Ee as <-; exact (N _ eq_refl)) ||
      (intros cl r Ee; injection Ee as Ee; first [discriminate Ee|apply S2; f_equal; exact Ee]).
  - inversion H; subst; cbn [f_v].
    + vsub. split.
      * intros _. apply S1. intros e1 Ee. injection Ee as <-. intros (cl & r & Ee). discriminate Ee.
      * intros cl r Ee. discriminate Ee.
    + exfalso. match goal with Hn : forall k1, _ <> UEOpen _ _ k1 |- _ => exact (Hn _ eq_refl) end.
  - inversion H; subst; cbn [f_v]. vsub.
    split; [intros _; apply S1; intros e1 Ee; discriminate Ee|intros cl r Ee; discriminate Ee].
  - split; [reflexivity|intros cl r Ee; discriminate Ee].
  - split; [reflexivity|intros cl r Ee; discriminate Ee].
  - match goal with Hf : ESGen.FStep _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => inversion Hf; subst end; cbn [f_v]. vsub.
    split; [intros _; apply S1; intros e1 Ee; discriminate Ee|intros cl1 r1 Ee; discriminate Ee].
Qed.

End H1.

(** ** ES241–ES243: the joint model *)
Section X.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
(** The downgrade's translation profile. *)
Variable t : tprofile.
(** ES180's parameters, with [Spec.request] as the request type. *)
Variables (A Wr Q' : Type) (wb : Wr -> list A) (P : Wr -> Prop) (mr : mreader Q' A).
Variable fwd : request -> Wr.
Variable N : nat.
Variable Rsp : Type.
Variable fin : Rsp -> bool.
Variables (B Ctx : Type) (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
Variables (qctx : Q' -> Ctx) (lctx : request -> Ctx).

Local Abbreviation HB := (ESBytes.bstate A Wr Q' request Rsp B Ctx).
Local Abbreviation HE := (ESBytes.bev Wr request Rsp).
Local Abbreviation BSt := (BStep A Wr Q' request wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation BI := (fun b0 : HB => b0 = binit A Wr Q' request N Rsp B Ctx).
Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).
Local Abbreviation run2 := (ESBi.brun lim d0 dec info qd0 qdec p W2).

(** ES241: the HTTP/2 front end, the HTTP/1.1 back end, and the proxy's
    forwarding record: the [g]-th entry of [xmap] is the stream whose
    request became HTTP/1.1 submission [g]. *)
Record xst := XS { xh2 : bstate Q D E; xh1 : HB; xmap : list (key * H2Msg.h2req) }.

(** ES242: an event of either side. *)
Inductive xev := X2 (e : bev Q) | X1 (e : HE).

(** The proxy's submission of a delivered request. *)
Definition xsubmit (n : nat) (q : H2Msg.h2req) : HE := BReq Wr request Rsp (UESubmit Wr request n (h1_req t q)).

Inductive XStep : xst -> xev -> xst -> Prop :=
  (** An HTTP/2 step that delivers no request. *)
  | XS2 s e s' l b m : step2 s e = Some (s', l) -> bqdel l = None -> XStep (XS s b m) (X2 e) (XS s' b m)
  (** An HTTP/2 step that delivers request [q] on stream [x]: the proxy
      submits its translation, as a new client, in the same step. *)
  | XS2d s e s' l b b' m x mq q : step2 s e = Some (s', l) -> bqdel l = Some (x, mq, q) ->
      BSt b (xsubmit (length m) q) b' -> XStep (XS s b m) (X2 e) (XS s' b' (m ++ [(x, q)]))
  (** Any HTTP/1.1 step other than a submission: dispatch, write, commit,
      response, flush, read, open, close, wipe. *)
  | XS1 s b e b' m : BSt b e b' -> (forall e0, e = BReq Wr request Rsp e0 -> ~ IsSub Wr request e0) ->
      XStep (XS s b m) (X1 e) (XS s b' m).

Definition XInit (J : xst) : Prop :=
  ESBi.BInit d0 qd0 W2 (xh2 J) /\ xh1 J = binit A Wr Q' request N Rsp B Ctx /\ xmap J = [].

Definition XReach := Reach xst xev XInit XStep.

(** The submissions the proxy made, from its record. *)
Fixpoint tsub (n : nat) (m : list (key * H2Msg.h2req)) : list (nat * request) :=
  match m with
  | [] => []
  | (x, q) :: m' => (n, h1_req t q) :: tsub (S n) m'
  end.

Lemma tsub_snoc n m x q : tsub n (m ++ [(x, q)]) = tsub n m ++ [(n + length m, h1_req t q)].
Proof.
  revert n. induction m as [|(x0, q0) m IH]; intros n; cbn [tsub app length].
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. replace (S n + length m) with (n + S (length m)) by lia. reflexivity.
Qed.

Lemma tsub_nth n m g : nth_error (tsub n m) g = option_map (fun a => (n + g, h1_req t (snd a))) (nth_error m g).
Proof.
  revert n g. induction m as [|(x0, q0) m IH]; intros n g; [destruct g; reflexivity|].
  destruct g as [|g]; cbn [tsub nth_error].
  - cbn. rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. destruct (nth_error m g); cbn; [|reflexivity]. do 3 f_equal. lia.
Qed.

(** ES246: the HTTP/2 side of a joint execution is an ES240 run, and the
    proxy's record is the list of requests it delivered. *)
Theorem x_proj2 J : XReach J ->
  exists s0 es ls, ESBi.BInit d0 qd0 W2 s0 /\ run2 s0 es = Some (xh2 J, ls) /\ xmap J = dels ls.
Proof.
  induction 1 as [J (I2 & _ & Im)|J ev J' _ IH St].
  - exists (xh2 J), [], []. split; [exact I2|split; [reflexivity|exact Im]].
  - destruct IH as (s0 & es & ls & I0 & Rn & Em). destruct St as [s e s' l b m H Dq|s e s' l b b' m x mq q H Dq _|s b e b' m _ _];
      cbn [xh2 xmap] in *.
    + exists s0, (es ++ [e]), (ls ++ [l]). split; [exact I0|]. rewrite brun_snoc, Rn, H. split; [reflexivity|].
      rewrite dels_app, dels_cons, Dq, Em. cbn. rewrite app_nil_r. reflexivity.
    + exists s0, (es ++ [e]), (ls ++ [l]). split; [exact I0|]. rewrite brun_snoc, Rn, H. split; [reflexivity|].
      rewrite dels_app, dels_cons, Dq, Em. reflexivity.
    + exists s0, es, ls. auto.
Qed.

(** ES247: the HTTP/1.1 side of a joint execution is an ES180 execution,
    and its submissions are exactly the proxy's translations. *)
Theorem x_proj1 J : XReach J ->
  Reach HB HE BI BSt (xh1 J) /\ jsub A Wr Q' request Rsp B Ctx (xh1 J) = tsub 0 (xmap J).
Proof.
  induction 1 as [J (_ & I1 & Im)|J ev J' _ IH St].
  - rewrite I1, Im. split; [apply RInit; reflexivity|reflexivity].
  - destruct IH as (Hb & Es). destruct St as [s e s' l b m H Dq|s e s' l b b' m x mq q H Dq Hs|s b e b' m Hs Ns];
      cbn [xh1 xmap] in *.
    + split; [exact Hb|exact Es].
    + split; [exact (RNext _ _ _ _ _ _ _ Hb Hs)|].
      rewrite (proj2 (bstep_sub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs) _ _ eq_refl), Es, tsub_snoc. reflexivity.
    + split; [exact (RNext _ _ _ _ _ _ _ Hb Hs)|].
      rewrite (proj1 (bstep_sub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs) Ns). exact Es.
Qed.

(** ES243 (first link): HTTP/1.1 submission [g] is a fresh client [g]
    carrying the translation of the request delivered on stream [x]. *)
Theorem x_sub_src J g cl r : XReach J -> nth_error (jsub A Wr Q' request Rsp B Ctx (xh1 J)) g = Some (cl, r) ->
  exists x q, nth_error (xmap J) g = Some (x, q) /\ cl = g /\ r = h1_req t q.
Proof.
  intros H Eg. rewrite (proj2 (x_proj1 J H)), tsub_nth in Eg. destruct (nth_error (xmap J) g) as [(x, q)|]; [|discriminate].
  injection Eg as <- <-. exists x, q. auto.
Qed.

(** ** Building joint executions from one-sided ones *)

(** The HTTP/1.1 state after a submission. *)
Definition bsub (b : HB) (cl : nat) (r : request) : HB :=
  match b with
  | ESBytes.BS _ _ _ _ _ _ _ f o w eo st wc la dl =>
      match f with
      | ESGen.FS _ _ _ _ _ v gs bn rdd =>
          match v with
          | ESResp.VS _ _ _ _ _ u fr sn dl' =>
              match u with
              | ESUnify.US _ _ _ _ sb ds sl lg =>
                  ESBytes.BS _ _ _ _ _ _ _
                    (ESGen.FS _ _ _ _ _ (ESResp.VS _ _ _ _ _ (ESUnify.US _ _ _ _ (sb ++ [(cl, r)]) ds sl lg) fr sn dl') gs bn rdd)
                    o w eo st wc la dl
              end
          end
      end
  end.

Lemma bsub_step b cl r : BSt b (BReq Wr request Rsp (UESubmit Wr request cl r)) (bsub b cl r).
Proof.
  destruct b as [[[[sb ds sl lg] fr sn dl'] gs bn rdd] o w eo st wc la dl]. cbn.
  eapply BSReq; [eapply FReq; [eapply VOther; [apply USubmit|intros k Ek; discriminate Ek|intros k g Ek; discriminate Ek]
                |intros k Ek; discriminate Ek]|intros k Ek; discriminate Ek].
Qed.

Fixpoint bsubs (b : HB) (n : nat) (m : list (key * H2Msg.h2req)) : HB :=
  match m with
  | [] => b
  | (x, q) :: m' => bsubs (bsub b n (h1_req t q)) (S n) m'
  end.

(** An HTTP/2 run lifts to a joint execution: each delivered request is
    submitted on its own step. *)
Theorem x_lift2 s b m es s' ls : XReach (XS s b m) -> run2 s es = Some (s', ls) ->
  XReach (XS s' (bsubs b (length m) (dels ls)) (m ++ dels ls)).
Proof.
  revert s b m ls. induction es as [|e es IH]; intros s b m ls H Rn; cbn -[ESBi.bstep] in Rn.
  - injection Rn as <- <-. cbn. rewrite app_nil_r. exact H.
  - destruct (step2 s e) as [(s1, l)|] eqn:E1; [|discriminate].
    destruct (run2 s1 es) as [(s2, ls2)|] eqn:R2; [|discriminate]. injection Rn as <- <-.
    rewrite dels_cons. destruct (bqdel l) as [((x, mq), q)|] eqn:Dq.
    + assert (H1 : XReach (XS s1 (bsub b (length m) (h1_req t q)) (m ++ [(x, q)]))).
      { apply (RNext _ _ _ _ _ (X2 e) _ H). exact (XS2d s e s1 l b _ m x mq q E1 Dq (bsub_step b _ _)). }
      pose proof (IH s1 _ _ ls2 H1 R2) as H2. rewrite length_app, <- app_assoc in H2. cbn in H2.
      rewrite Nat.add_1_r in H2. exact H2.
    + apply (IH s1 b m ls2); [|exact R2]. apply (RNext _ _ _ _ _ (X2 e) _ H). exact (XS2 s e s1 l b m E1 Dq).
Qed.

Definition NoSub (e : HE) : Prop := forall e0, e = BReq Wr request Rsp e0 -> ~ IsSub Wr request e0.

(** An HTTP/1.1 execution without submissions lifts to a joint execution. *)
Theorem x_lift1 s b0 m b : XReach (XS s b0 m) -> Reach HB HE (fun b1 => b1 = b0) (fun b1 e b2 => BSt b1 e b2 /\ NoSub e) b ->
  XReach (XS s b m).
Proof.
  intros H Rb. induction Rb as [b1 ->|b1 e b2 _ IH (St & Ns)]; [exact H|].
  exact (RNext _ _ _ _ _ (X1 e) _ IH (XS1 s b1 e b2 m St Ns)).
Qed.

End X.
