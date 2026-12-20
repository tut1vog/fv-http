(** * ES162-ES164 (file ESTerm): how a response read ends, the EOF contract, and the reader's stop

    ES-V-H.  On top of [ESBytes] (ES-V-G); nothing there is changed.

    ES162 the ends of a read.  A read ([BRead]) returns a response and
    either keeps the connection ([kp = true], the next response follows)
    or stops it ([kp = false]: in HTTP a protocol switch, a tunnel, or a
    close).  A close-delimited response ([cls]) ends with the back end's
    close.  When the reader returns nothing, the front end waits; with
    the back end closed and nothing left on the wire ([Drained]) it waits
    for ever: [drained_run] (early EOF: no read of the slot until the slot
    is opened again).
    ES163 [RdEof]: the reader's EOF contract, separate from [RdOnline]:
    the reader accepts a close-delimited response only once the
    connection is closed.  [RdOnline] alone does not give it (see
    [ESTermRFC.online_not_eof]).  [bread_cls_eof]: a close-delimited
    response is read only when the back end has closed; with [RdOnline]
    and a writer-side close-delimited response ([bread_written_cls]), it
    is read after the close, takes every byte left, and [cls_last]: it
    is the last response the back end wrote on that connection.
    ES164 [ReadCtx]: the contexts the front end may read with (the head of
    the queue, by its dispatch record); [reader_stop_next]: if the reader,
    on the bytes and EOF flag of the slot, returns "stop" in every such
    context, the read stops the slot; [reader_keep_next] the converse
    case; [stop_iff]: the next stop flag is exactly the reader's answer;
    [readctx_unique]: on reachable states the context is unique, so
    [reader_stop_next_reach] needs one context only.  The scope of
    "stop" (protocol switch, tunnel, close) is the reader's: for HTTP it
    is [ESTermRFC.rfc_stop_scope].  Model only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify ESResp
  INVCore INVEvent INVChain INVInterval ESGen ESBytes.
Import ListNotations.

Section Term.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Variable N : nat.
  Variable Rsp : Type.
  Variable fin : Rsp -> bool.
  Variables (B Ctx : Type) (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
  Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
  Variable eqv : Rsp -> Rsp -> Prop.
  Variables (qctx : Q' -> Ctx) (lctx : L -> Ctx).

  Local Abbreviation bst := (bstate A W Q' L Rsp B Ctx).
  Local Abbreviation bevt := (bev W L Rsp).
  Local Abbreviation BSt := (BStep A W Q' L wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).
  Local Abbreviation BI := (fun b : bst => b = binit A W Q' L N Rsp B Ctx).
  Local Abbreviation BReach := (Reach bst bevt BI BSt).
  Local Abbreviation bf := (b_f A W Q' L Rsp B Ctx).
  Local Abbreviation bout := (b_out A W Q' L Rsp B Ctx).
  Local Abbreviation bwire := (b_wire A W Q' L Rsp B Ctx).
  Local Abbreviation beof := (b_eof A W Q' L Rsp B Ctx).
  Local Abbreviation bstop := (b_stop A W Q' L Rsp B Ctx).
  Local Abbreviation bwc := (b_wc A W Q' L Rsp B Ctx).
  Local Abbreviation blast := (b_last A W Q' L Rsp B Ctx).
  Local Abbreviation bdl := (b_dl A W Q' L Rsp B Ctx).
  Local Abbreviation fv := (f_v A W Q' L Rsp).
  Local Abbreviation vu := (v_u A W Q' L Rsp).
  Local Abbreviation vr := (v_r A W Q' L Rsp).
  Local Abbreviation vsent := (v_sent A W Q' L Rsp).
  Local Abbreviation uslots := (u_slots A W Q' L).
  Local Abbreviation udisp := (u_disp A W Q' L).
  Local Abbreviation SL := (SL A W Q').
  Local Abbreviation rq := (rq Rsp).
  Local Abbreviation rg := (rg Rsp).
  Local Abbreviation rin := (rin Rsp).
  Local Abbreviation rpos := (rpos Rsp).

  (** ** ES164: the reader's contexts and the next stop flag *)
  Definition ReadCtx (b : bst) (k : nat) (cx : Ctx) : Prop :=
    exists g c j cl rest p g0 r, nth_error (uslots (vu (fv (bf b)))) k = Some (SL g (Some c)) /\
      rq (vr (fv (bf b)) k) = (j, cl) :: rest /\ In (k, rg (vr (fv (bf b)) k), j, p) (vsent (fv (bf b))) /\
      nth_error (udisp (vu (fv (bf b)))) p = Some (g0, r) /\ cx = lctx r.

  Lemma bread_inv b k b' : BSt b (BRead W L Rsp k) b' ->
    exists cx x rest kp, ReadCtx b k cx /\ bstop b k = false /\ rd cx (beof b k) (bwire b k) = Some (x, rest, kp) /\
      bwire b' k = rest /\ bstop b' k = negb kp /\ bdl b' = bdl b ++ [x] /\ beof b' = beof b /\ bout b' = bout b /\ bwc b' = bwc b.
  Proof.
    intros St. inversion St as [| | | | |f f' o w eo st wc la dl k0 g c j cl rest p g0 r x rest' kp Ek Eq Is Ed Stp Er Sf E0 E1 E2]; subst.
    exists (lctx r), x, rest', kp. cbn. rewrite !fupd_same. repeat split; try reflexivity; try assumption.
    exists g, c, j, cl, rest, p, g0, r. auto.
  Qed.

  Theorem stop_iff b k b' : BSt b (BRead W L Rsp k) b' ->
    exists cx x rest kp, ReadCtx b k cx /\ rd cx (beof b k) (bwire b k) = Some (x, rest, kp) /\ (bstop b' k = true <-> kp = false).
  Proof.
    intros St. destruct (bread_inv b k b' St) as (cx & x & rest & kp & C & _ & Er & _ & Es & _).
    exists cx, x, rest, kp. split; [exact C|split; [exact Er|]]. rewrite Es. destruct kp; cbn; split; intros H; congruence.
  Qed.

  (** "The reader returns stop" implies "the next state is stopped". *)
  Theorem reader_stop_next b k b' : BSt b (BRead W L Rsp k) b' ->
    (forall cx, ReadCtx b k cx -> exists x rest, rd cx (beof b k) (bwire b k) = Some (x, rest, false)) -> bstop b' k = true.
  Proof.
    intros St H. destruct (bread_inv b k b' St) as (cx & x & rest & kp & C & _ & Er & _ & Es & _).
    destruct (H cx C) as (x' & rest' & Er'). rewrite Er in Er'. injection Er' as _ _ ->. exact Es.
  Qed.

  Theorem reader_keep_next b k b' : BSt b (BRead W L Rsp k) b' ->
    (forall cx, ReadCtx b k cx -> exists x rest, rd cx (beof b k) (bwire b k) = Some (x, rest, true)) -> bstop b' k = false.
  Proof.
    intros St H. destruct (bread_inv b k b' St) as (cx & x & rest & kp & C & _ & Er & _ & Es & _).
    destruct (H cx C) as (x' & rest' & Er'). rewrite Er in Er'. injection Er' as _ _ ->. exact Es.
  Qed.

  (** ** ES162: a drained, closed slot is never read again before it is opened again *)
  Definition Drained (b : bst) (k : nat) : Prop := beof b k = true /\ bwire b k = [] /\ bout b k = [].

  Inductive BRun : bst -> list bevt -> bst -> Prop :=
  | BRNil b : BRun b [] b
  | BRCons b e b1 es b2 : BSt b e b1 -> BRun b1 es b2 -> BRun b (e :: es) b2.

  Lemma brun_reach b es b' : BReach b -> BRun b es b' -> BReach b'.
  Proof. intros H Rn. induction Rn as [b|b e b1 es b2 St _ IH]; [exact H|exact (IH (RNext _ _ _ _ _ _ _ H St))]. Qed.

  Lemma drained_step (Hnil : forall cx eof, rd cx eof [] = None) b e b' k :
    BSt b e b' -> e <> BReq W L Rsp (UEOpen W L k) -> Drained b k -> Drained b' k /\ e <> BRead W L Rsp k.
  Proof.
    intros St Ne (D1 & D2 & D3). unfold Drained. destruct St; cbn [b_eof b_wire b_out] in *.
    - split; [split; [exact D1|split; [exact D2|exact D3]]|discriminate].
    - assert (Nk : k <> k0) by (intros ->; exact (Ne eq_refl)). rewrite !fupd_other by exact Nk.
      split; [split; [exact D1|split; [exact D2|exact D3]]|discriminate].
    - destruct (Nat.eqb_spec k k0) as [->|Nk]; [match goal with H : eo k0 = false |- _ => rewrite D1 in H; discriminate H end|].
      rewrite fupd_other by exact Nk. split; [split; [exact D1|split; [exact D2|exact D3]]|discriminate].
    - destruct (Nat.eqb_spec k k0) as [->|Nk]; [rewrite !fupd_same, D2, D3; destruct n; cbn|rewrite !fupd_other by exact Nk];
        (split; [split; [exact D1|split; [reflexivity || exact D2|reflexivity || exact D3]]|discriminate]).
    - destruct (Nat.eqb_spec k k0) as [->|Nk]; [rewrite fupd_same|rewrite fupd_other by exact Nk];
        (split; [split; [first [reflexivity|exact D1]|split; [exact D2|exact D3]]|discriminate]).
    - destruct (Nat.eqb_spec k k0) as [->|Nk].
      + exfalso. match goal with H : rd _ _ (w k0) = Some _ |- _ => rewrite D2, Hnil in H; discriminate H end.
      + rewrite fupd_other by exact Nk. split; [split; [exact D1|split; [exact D2|exact D3]]|intros E; injection E as E; exact (Nk (eq_sym E))].
  Qed.

  (** Early EOF: the back end closed with nothing left for the front end
      to read; whatever happens next, the slot is not read before it is
      opened again. *)
  Theorem drained_run (Hnil : forall cx eof, rd cx eof [] = None) b es b' k :
    BRun b es b' -> ~ In (BReq W L Rsp (UEOpen W L k)) es -> Drained b k -> Drained b' k /\ ~ In (BRead W L Rsp k) es.
  Proof.
    induction 1 as [b|b e b1 es b2 St _ IH]; intros Ni D; [split; [exact D|intros []]|].
    assert (Ne : e <> BReq W L Rsp (UEOpen W L k)) by (intros E; apply Ni; left; exact E).
    destruct (drained_step Hnil b e b1 k St Ne D) as (D1 & Nr).
    destruct (IH (fun I => Ni (or_intror I)) D1) as (D2 & Nr2). split; [exact D2|].
    intros [E|I]; [exact (Nr E)|exact (Nr2 I)].
  Qed.

  (** ** ES163: the EOF contract *)
  Definition RdEof : Prop := forall cx eof w x rest kp, rd cx eof w = Some (x, rest, kp) -> cls cx x = true -> eof = true.

  Theorem bread_cls_eof (He : RdEof) b k b' : BSt b (BRead W L Rsp k) b' ->
    exists cx x, ReadCtx b k cx /\ bdl b' = bdl b ++ [x] /\ (cls cx x = true -> beof b k = true).
  Proof.
    intros St. destruct (bread_inv b k b' St) as (cx & x & rest & kp & C & _ & Er & _ & _ & Ed & _).
    exists cx, x. split; [exact C|split; [exact Ed|]]. intros Cl. exact (He _ _ _ _ _ _ Er Cl).
  Qed.

  Section Reach.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).
    Hypotheses (Hrd : RdOnline Rsp B Ctx ser wok cls rd eqv) (Hfin : forall a b, eqv a b -> fin a = fin b)
               (Hcx : forall q l, R q (view (fwd l)) -> qctx q = lctx l).

    (** On reachable states the front end has one context for a read. *)
    Theorem readctx_unique b k b' cx1 cx2 : BReach b -> BSt b (BRead W L Rsp k) b' -> ReadCtx b k cx1 -> ReadCtx b k cx2 ->
      cx1 = cx2 /\ nth_error (bwc b k) (rpos (vr (fv (bf b)) k)) = Some cx1.
    Proof.
      intros H St (g1 & c1 & j1 & cl1 & rest1 & p1 & g01 & r1 & Ek1 & Eq1 & Is1 & Ed1 & ->) (g2 & c2 & j2 & cl2 & rest2 & p2 & g02 & r2 & Ek2 & Eq2 & Is2 & Ed2 & ->).
      destruct (bread_exact A W Q Q' L wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd eqv qctx lctx Hf Hs Hrd Hfin Hcx b k b' H St)
        as (cx & x0 & x & Ec & Ex & _).
      pose proof (binv A W Q Q' L wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd eqv qctx lctx Hf Hs Hrd Hcx b H) as (Sl & _).
      assert (Lp : rpos (vr (fv (bf b)) k) < length (rin (vr (fv (bf b)) k))) by exact (nth_some_lt _ _ _ Ex).
      pose proof (head_ctx A W Q Q' L wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx Hf Hs Hcx b k g1 c1 j1 cl1 rest1 p1 g01 r1 _ cx
                    H (Sl k g1 c1 Ek1) Ek1 Eq1 Is1 Ed1 eq_refl Ec Lp) as E1.
      pose proof (head_ctx A W Q Q' L wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx Hf Hs Hcx b k g2 c2 j2 cl2 rest2 p2 g02 r2 _ cx
                    H (Sl k g2 c2 Ek2) Ek2 Eq2 Is2 Ed2 eq_refl Ec Lp) as E2.
      split; [congruence|rewrite <- E1; exact Ec].
    Qed.

    Theorem reader_stop_next_reach b k b' cx x rest : BReach b -> BSt b (BRead W L Rsp k) b' -> ReadCtx b k cx ->
      rd cx (beof b k) (bwire b k) = Some (x, rest, false) -> bstop b' k = true.
    Proof.
      intros H St C Er. apply (reader_stop_next b k b' St). intros cx' C'.
      destruct (readctx_unique b k b' cx cx' H St C C') as (<- & _). eauto.
    Qed.

    (** A writer-side close-delimited response: read only after the back
        end closed, and nothing is left after it. *)
    Theorem bread_written_cls (He : RdEof) (Hcls : forall cx a b, eqv a b -> cls cx a = cls cx b) b k b' cx x0 :
      BReach b -> BSt b (BRead W L Rsp k) b' ->
      nth_error (bwc b k) (rpos (vr (fv (bf b)) k)) = Some cx -> nth_error (rin (vr (fv (bf b)) k)) (rpos (vr (fv (bf b)) k)) = Some x0 ->
      cls cx x0 = true -> beof b k = true /\ bwire b' k = [] /\ bout b k = [].
    Proof.
      intros H St Ec Ex Cl.
      destruct (bread_inv b k b' St) as (cx' & x & rest & kp & C & _ & Er & Ew & _ & Ed & _).
      destruct (readctx_unique b k b' cx' cx' H St C C) as (_ & Ec'). rewrite Ec in Ec'. injection Ec' as <-.
      destruct (bread_exact A W Q Q' L wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd eqv qctx lctx Hf Hs Hrd Hfin Hcx b k b' H St)
        as (cx1 & x1 & x2 & Ec1 & Ex1 & Ew1 & Ed1 & Eq1 & _).
      rewrite Ec in Ec1. injection Ec1 as <-. rewrite Ex in Ex1. injection Ex1 as <-.
      rewrite Ed in Ed1. apply app_inv_head in Ed1. injection Ed1 as <-.
      assert (Ef : beof b k = true) by (apply (He _ _ _ _ _ _ Er); rewrite (Hcls cx x x0 Eq1); exact Cl).
      split; [exact Ef|].
      pose proof (binv A W Q Q' L wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd eqv qctx lctx Hf Hs Hrd Hcx b H) as (Sl & _).
      destruct C as (g & c & j & cl & rest0 & p & g0 & r & Ek & _).
      destruct (Sl k g c Ek) as (S1 & S2 & S3 & S4). cbn zeta in S2.
      assert (Lp : rpos (vr (fv (bf b)) k) < length (rin (vr (fv (bf b)) k))) by exact (nth_some_lt _ _ _ Ex).
      destruct (S3 _ _ _ Ec Ex) as (_ & W2 & _).
      rewrite (skipn_combine_nth _ _ _ _ _ Ec Ex), sers_cons in S2.
      rewrite (W2 Cl), skipn_all2 in S2 by (rewrite length_combine; lia). cbn in S2. rewrite app_nil_r in S2.
      rewrite (S4 Ef), app_nil_r in S2. rewrite S2 in Ew1. split; [|exact (S4 Ef)].
      rewrite <- (app_nil_r (ser cx x0)) in Ew1 at 1. apply app_inv_head in Ew1. symmetry. exact Ew1.
    Qed.

    (** A close-delimited response is the last the back end writes on the
        connection: no write follows it. *)
    Theorem cls_last b k g c i cx x : BReach b -> nth_error (uslots (vu (fv (bf b)))) k = Some (SL g (Some c)) ->
      nth_error (bwc b k) i = Some cx -> nth_error (rin (vr (fv (bf b)) k)) i = Some x -> cls cx x = true ->
      S i = length (rin (vr (fv (bf b)) k)) /\ blast b k = true /\ forall y b', ~ BSt b (BGen W L Rsp k y) b'.
    Proof.
      intros H Ek Ec Ex Cl.
      pose proof (binv A W Q Q' L wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd eqv qctx lctx Hf Hs Hrd Hcx b H) as (Sl & _).
      destruct (Sl k g c Ek) as (_ & _ & S3 & _). destruct (S3 i cx x Ec Ex) as (_ & W2 & W3 & _).
      assert (La : blast b k = true) by (destruct (blast b k) eqn:E; [reflexivity|rewrite (W3 eq_refl) in Cl; discriminate Cl]).
      split; [exact (W2 Cl)|split; [exact La|]].
      intros y b' St. inversion St; subst. cbn in La. congruence.
    Qed.
  End Reach.
End Term.
