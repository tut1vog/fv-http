(** * INV58-INV59 (file INVLife): the close and abort models and the byte-level lifecycle in INV-VI

    INV-VI, applications.  The generic lifecycle of [INVOblig] is
    instantiated; the existing proofs are reused, not repeated.

    INV58 [ESClose]'s request completion states ([rstat]: not enqueued,
    queued, cancelled, aborted, written, delivered, committed) map to the
    generic ones ([rst_life]: committed is completed; cancelled and
    aborted are terminated; written and delivered are partial -- the
    request is on its way; queued waits); [adv_life]: [ESClose.adv]
    implies [INVOblig.ladv]; [close_life] (clean close, [YStep] runs) and
    [abort_life] (aborts, [ESAbort.XStep] runs, through
    [ESClose.es_y_embed]): along any run every request's state advances
    in the generic order, and its terminal states stay ([close_terminal]).
    [adv_finer]: [ESClose.adv] is strictly finer (a written request is
    never cancelled there).
    INV59 [ESLife.blstat] (ES-V-H) is [INVOblig.lclass] of four
    observations; [bytes_life_star], [bytes_terminal_star]: through
    [INVOblig.ladv_star], along any run from a reachable state;
    [bytes_term_unique]: one final response per request is
    [INVChain.TermUnique] (a safety property, [INVOblig.final_amo_safety]).
    Eventual response or termination is not an invariant of any of these
    models: a request may wait for ever ([ESTerm.drained_run]); it is a
    liveness obligation, represented only by its finite prefixes
    ([INVOblig.settle_extend], [INVOblig.next_decides]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompStream CompTrace ESAsync ESAbort ESClose INVCore INVEvent INVChain INVOblig
  ESRes ESUnify ESResp ESGen ESBytes ESTerm ESLife.
Import ListNotations.

(** ** INV58 *)
Definition rst_life (s : rstat) : lst :=
  match s with
  | SUnenq => LUnborn | SQueued => LWait | SWritten | SDelivered => LPart | SCommitted => LDone
  | SCancelled | SAborted _ => LTerm
  end.

Theorem adv_life s s' : ESClose.adv s s' -> ladv (rst_life s) (rst_life s').
Proof. intros [<-|A]; [apply ladv_refl|]. destruct s, s'; cbn in *; try contradiction; first [left; reflexivity|right; exact I]. Qed.

Theorem adv_finer : ladv (rst_life SWritten) (rst_life SCancelled) /\ ~ ESClose.adv SWritten SCancelled.
Proof. split; [right; exact I|intros [E|A]; [discriminate E|exact A]]. Qed.

Theorem close_terminal s : lterminal (rst_life s) <-> s = SCommitted \/ s = SCancelled \/ exists k, s = SAborted k.
Proof.
  destruct s; cbn; split; intros H; try (destruct H as [H|H]; discriminate H); eauto;
    try (destruct H as [H|[H|(k & H)]]; discriminate H); try (left; reflexivity); try (right; reflexivity).
Qed.

Section Close.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).

  Theorem close_life y' H : YRunH X x0 StpX s1 fwd wb3 P3 mr3 y' H -> forall y, In y (map fst H ++ [y']) ->
    forall j, ladv (rst_life (ESClose.rst X wb3 y j)) (rst_life (ESClose.rst X wb3 y' j)).
  Proof. intros R y I j. apply adv_life. exact (es_rst_adv X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 y' H R y I j). Qed.

  Theorem abort_life a hs : XRunH X x0 StpX s1 fwd wb3 P3 mr3 a hs -> forall x, In x (map fst hs ++ [a]) ->
    forall j, ladv (rst_life (ESClose.rstx X wb3 x j)) (rst_life (ESClose.rstx X wb3 a j)).
  Proof.
    intros R x I j. pose proof (es_y_embed X x0 StpX s1 fwd wb3 P3 mr3 a hs R) as Ry.
    apply (close_life _ _ Ry (yl X x)). rewrite map_map. cbn.
    apply in_app_or in I as [I|[<-|[]]]; apply in_or_app; [left|right; left; reflexivity].
    apply in_map_iff. apply in_map_iff in I as (p & <- & Ip). exists p. auto.
  Qed.
End Close.

(** ** INV59 *)
Section ByteLife.
  Variables (A W Q' L : Type).
  Variables (wb : W -> list A) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Variable N : nat.
  Variable Rsp : Type.
  Variable fin : Rsp -> bool.
  Variables (B Ctx : Type) (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
  Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
  Variables (qctx : Q' -> Ctx) (lctx : L -> Ctx).

  Local Abbreviation bst := (bstate A W Q' L Rsp B Ctx).
  Local Abbreviation BSt := (BStep A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).
  Local Abbreviation BI := (fun b : bst => b = binit A W Q' L N Rsp B Ctx).
  Local Abbreviation blstat := (blstat A W Q' L Rsp B Ctx).
  Local Abbreviation fv := (f_v A W Q' L Rsp).
  Local Abbreviation bf := (b_f A W Q' L Rsp B Ctx).

  Theorem bytes_life_star p b b' : Reach bst (bev W L Rsp) BI BSt b -> Star bst (bev W L Rsp) BSt b b' ->
    ladv (blstat b p) (blstat b' p).
  Proof.
    apply (ladv_star bst (bev W L Rsp) BI BSt (fun b0 => blstat b0 p)). intros s e s' H St.
    exact (blife_adv A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx s e s' p H St).
  Qed.

  Theorem bytes_terminal_star p b b' : Reach bst (bev W L Rsp) BI BSt b -> Star bst (bev W L Rsp) BSt b b' ->
    lterminal (blstat b p) -> blstat b' p = blstat b p.
  Proof. intros H St T0. exact (ladv_terminal _ _ T0 (bytes_life_star p b b' H St)). Qed.

  Theorem bytes_term_unique b : Reach bst (bev W L Rsp) BI BSt b ->
    TermUnique nat (dlv Rsp) (fun p d => Corresponds A W Q' L Rsp (fv (bf b)) d p) (d_fin Rsp) (v_dl A W Q' L Rsp (fv (bf b))).
  Proof.
    intros H. exact (resp_amo_final A W Q' L wb P mr fwd N Rsp fin _
                       (gen_vreach A W Q' L wb P mr fwd N Rsp fin _ (bytes_freach A W Q' L wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx b H))).
  Qed.
End ByteLife.
