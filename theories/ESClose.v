(** * ES32-ES35 (file ESClose): clean close, request completion states

    ES32 [YStep]: the extended steps of ES-III ([ESAbort.XStep]) with a
    clean close of the write side: [YZ] closes when the queue is empty and
    nothing was aborted -- no request is aborted to close -- and sets the
    connection flag [yz].  [CompTrace] has no clean-close event (its only
    closing events are [EAbort] and [EBClose], and SD is frozen), so the
    clean close is recorded at the connection level: after it, no write or
    abort is possible ([YC] admits only steps without them, [NoWA]), and
    queued requests are cancelled ([YK]).  [wcl]: the write side is closed
    (by an abort, or cleanly); [bcl]: the read side is closed.

    [es_yinv] (ES24 for [YStep]): written ++ aborted ++ cancelled ++ queued
    = enqueued, with the written ones on the wire; aborted and clean close
    exclude each other; nothing is cancelled before a close.

    [dinv_reach] (any [CompTrace] run): the back end stands at or after
    the end of the requests it committed, and not past what was delivered.

    ES34 [rst]: the completion state of request [j], one of
      not enqueued, queued, cancelled, aborted after [k] bytes, written
      (not wholly delivered), delivered (not committed), committed;
    [es_rst_spec]: each state is characterised by the run's quantities.
    ES35 [es_rst_impl]: what implies what (committed -> delivered ->
      written; aborted and cancelled exclude the three; committed carries
      the reader's relation); [es_rst_adv]: along any run, the state of
      every request only moves forward in the order
      not enqueued < queued < {written < delivered < committed, aborted k, cancelled},
      so the three outcomes are exclusive and terminal. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompStream CompAgree CompRefine CompTrace SDMsg SDObsJoint SDTransJoint
  ESAsync ESTrace ESAbort.
Import ListNotations.

(** ** Delivery invariant of [CompTrace] *)
Section Deliv.
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Hypotheses (Hf : faithful_tr wbytes view R P mr) (Hs : accept_stable mr).

  Local Abbreviation St := (CompTrace.st A W Q').
  Local Abbreviation Step := (CompTrace.Step A W Q' wbytes P mr).
  Local Abbreviation Inv := (CompTrace.Inv A W Q Q' wbytes view R P).
  Local Abbreviation avail := (CompTrace.avail A W Q' wbytes).
  Local Abbreviation wire := (CompTrace.wire A W Q' wbytes).

  (** A commit consumes at least the whole next write. *)
  Lemma read_consumes s q r c :
    Inv s -> s_bclosed _ _ _ s = false -> mr (avail s) = MAcc q r c ->
    exists pre w post, s_fwd _ _ _ s = pre ++ w :: post /\ length pre = length (s_got _ _ _ s) /\
      length (wbytes w) <= length (avail s) - length r.
  Proof.
    intros (I0 & I1 & I2 & I3) B E. specialize (I2 B).
    set (k := length (s_got _ _ _ s)) in *.
    pose proof (prefix_by_length _ _ _ I1) as Lk. rewrite length_map in Lk.
    assert (Sk : skipn (s_pos _ _ _ s) (wire s) = carrier wbytes (skipn k (s_fwd _ _ _ s)) ++ s_tail _ _ _ s).
    { unfold wire, CompTrace.wire. rewrite I2.
      rewrite <- (firstn_skipn k (s_fwd _ _ _ s)) at 2. rewrite carrier_app, <- app_assoc. apply skipn_len_app. }
    destruct (firstn_prefix A (skipn (s_pos _ _ _ s) (wire s)) (s_dlv _ _ _ s - s_pos _ _ _ s)) as [z Ez].
    change (firstn (s_dlv _ _ _ s - s_pos _ _ _ s) (skipn (s_pos _ _ _ s) (wire s))) with (avail s) in Ez. rewrite Sk in Ez.
    pose proof (Hs _ z _ _ _ E) as E'. rewrite <- Ez in E'.
    destruct (skipn k (s_fwd _ _ _ s)) as [|w post] eqn:Ek.
    - exfalso. destruct Hf as [Hn Hw]. cbn [carrier flat_map app] in E'. unfold carrier in E'. cbn in E'.
      destruct I3 as [Tn|(_ & w & j & Pw & Lj & Tj)].
      + rewrite Tn in E'. exact (Hn _ _ _ E').
      + rewrite Tj in E'.
        assert (Ew : wbytes w = firstn j (wbytes w) ++ skipn j (wbytes w)) by (symmetry; apply firstn_skipn).
        pose proof (Hs _ (skipn j (wbytes w)) _ _ _ E') as E2. rewrite <- Ew in E2.
        assert (E3 : mr (wbytes w ++ []) = MAcc q ((r ++ z) ++ skipn j (wbytes w)) c) by (rewrite app_nil_r; exact E2).
        destruct (Hw _ _ _ _ _ Pw E3) as [_ [Hr|(_ & y1 & Hy)]].
        * apply (f_equal (@length A)) in Hr. rewrite !length_app, length_skipn in Hr. cbn in Hr. lia.
        * symmetry in Hy. apply app_eq_nil in Hy as [_ Hy]. apply app_eq_nil in Hy as [_ Hy].
          apply (f_equal (@length A)) in Hy. rewrite length_skipn in Hy. cbn in Hy. lia.
    - exists (firstn k (s_fwd _ _ _ s)), w, post. split; [rewrite <- Ek; symmetry; apply firstn_skipn|].
      split; [rewrite length_firstn; unfold k in *; lia|].
      cbn [carrier flat_map] in Ez, E'. unfold carrier in Ez, E'. cbn [flat_map] in Ez, E'.
      rewrite <- app_assoc in E'. destruct Hf as [_ Hw].
      assert (Pw : P w).
      { rewrite <- (firstn_skipn k (s_fwd _ _ _ s)), Ek in I0. apply Forall_app in I0 as [_ I0]. inversion I0; assumption. }
      destruct (Hw _ _ _ _ _ Pw E') as [_ Hr].
      apply (f_equal (@length A)) in Ez. rewrite !length_app in Ez.
      destruct Hr as [Hr|(_ & y1 & Hr)]; apply (f_equal (@length A)) in Hr; rewrite !length_app in Hr; lia.
  Qed.

  Definition DInv (s : St) : Prop :=
    s_pos _ _ _ s <= s_dlv _ _ _ s /\
    length (carrier wbytes (firstn (length (s_got _ _ _ s)) (s_fwd _ _ _ s))) <= s_pos _ _ _ s.

  Theorem dinv_reach s : Reach A W Q' wbytes P mr s -> DInv s.
  Proof.
    induction 1 as [|s e s' Hr (D1 & D2) St]; [unfold DInv; cbn; split; lia|].
    pose proof (trace_safe A W Q Q' wbytes view R P mr Hf Hs s Hr) as I. pose proof I as (_ & I1 & I2 & _).
    pose proof (prefix_by_length _ _ _ I1) as Lk. rewrite length_map in Lk.
    destruct St as [s w Pw Fc|s w k Pw Fc Lk'|s d Ld Lw|s q r c B E|s B E|s|s B E]; unfold DInv; cbn [s_fwd s_got s_pos s_dlv].
    - rewrite firstn_app. replace (length (s_got _ _ _ s) - length (s_fwd _ _ _ s)) with 0 by lia. rewrite firstn_O, app_nil_r. auto.
    - auto.
    - lia.
    - destruct (read_consumes s q r c I B E) as (pre & w & post & Ef & Lp & Lw).
      assert (La : length (avail s) <= s_dlv _ _ _ s - s_pos _ _ _ s) by (unfold avail, CompTrace.avail; rewrite length_firstn; lia).
      split; [lia|]. rewrite (I2 B), Ef, length_app, <- Lp. cbn [length].
      assert (F1 : firstn (length pre) (pre ++ w :: post) = pre)
        by (rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all; reflexivity).
      assert (F2 : firstn (length pre + 1) (pre ++ w :: post) = pre ++ [w]).
      { rewrite firstn_app, firstn_all2 by lia. replace (length pre + 1 - length pre) with 1 by lia. reflexivity. }
      rewrite F1, F2, carrier_app, length_app. unfold carrier at 2. cbn. rewrite app_nil_r. lia.
    - auto.
    - auto.
    - auto.
  Qed.

  Lemma carrier_firstn_mono (l : list W) m m' : m <= m' ->
    length (carrier wbytes (firstn m l)) <= length (carrier wbytes (firstn m' l)).
  Proof.
    intros L. rewrite <- (firstn_skipn m (firstn m' l)), firstn_firstn, Nat.min_l by exact L.
    rewrite carrier_app, length_app. lia.
  Qed.

  (** A committed request has been delivered whole. *)
  Corollary committed_delivered s j : Reach A W Q' wbytes P mr s -> j < length (s_got _ _ _ s) ->
    length (carrier wbytes (firstn (S j) (s_fwd _ _ _ s))) <= s_dlv _ _ _ s.
  Proof.
    intros H L. destruct (dinv_reach s H) as (D1 & D2).
    pose proof (carrier_firstn_mono (s_fwd _ _ _ s) (S j) (length (s_got _ _ _ s)) L). lia.
  Qed.
End Deliv.

(** ** ES32: clean close *)
Section Close1.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (P3 : qwrite -> Prop) (mr3 : mreader request byte).

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation tail s := (s_tail byte qwrite request s).
  Local Abbreviation fcl s := (s_fclosed byte qwrite request s).
  Local Abbreviation xst := (xst X).
  Local Abbreviation XStep := (XStep X StpX s1 fwd wb3 P3 mr3).

  Record yst := YS { ya : xst; yz : bool }.

  Definition yinit : yst := YS (xinit X x0) false.

  (** No write and no abort among the hop-2 events of a label. *)
  Definition NoWA (l : list (obs X)) : Prop := forall e, In (OH e) l -> bev e.

  Inductive YStep : yst -> list (obs X) -> yst -> Prop :=
  | YN a l a' : XStep a l a' -> YStep (YS a false) l (YS a' false)
  | YC a l a' : XStep a l a' -> NoWA l -> YStep (YS a true) l (YS a' true)
  | YZ a : xq X a = [] -> xa X a = None -> fcl (xb X a) = false -> YStep (YS a false) [] (YS a true)
  | YK x r q n s ab c : YStep (YS (XS X x (r :: q) n s ab c) true) [] (YS (XS X x q n s ab (c ++ [r])) true).

  Inductive YRunH : yst -> list (yst * list (obs X)) -> Prop :=
  | YRH0 : YRunH yinit []
  | YRHS y y' hs l : YRunH y hs -> YStep y l y' -> YRunH y' (hs ++ [(y, l)]).

  (** The write side is closed (by an abort or cleanly); the read side is closed. *)
  Definition wcl (y : yst) : bool := fcl (xb X (ya y)) || yz y.
  Definition bcl (y : yst) : bool := s_bclosed _ _ _ (xb X (ya y)).

  Definition YInv (y : yst) : Prop :=
    let a := ya y in let C := got (s1 (xx X a)) in let b := xb X a in
    Reach byte qwrite request wb3 P3 mr3 b /\
    (exists W, firstn (xn X a) C = W ++ olist (xa X a) ++ xc X a ++ xq X a /\ fwds b = map fwd W) /\ xn X a <= length C /\
    ((xa X a = None /\ fcl b = false /\ tail b = [] /\ (yz y = false -> xc X a = [])) \/
     (yz y = false /\ exists r k, xa X a = Some r /\ fcl b = true /\ P3 (fwd r) /\ k < length (wb3 (fwd r)) /\
        tail b = firstn k (wb3 (fwd r)))).

  Lemma nowa_write w : ~ NoWA [OH (EWrite qwrite w)].
  Proof. intros N. exact (N _ (or_introl eq_refl)). Qed.

  Lemma nowa_abort w k : ~ NoWA [OH (EAbort qwrite w k)].
  Proof. intros N. exact (N _ (or_introl eq_refl)). Qed.

  Lemma yinv_step y l y' : YInv y -> YStep y l y' -> YInv y'.
  Proof.
    intros (R & (W & E & F) & L & Cl) St.
    destruct St as [a l a' Sx|a l a' Sx Nw|a Eq Ea Fc|x r q n s ab c].
    2: assert (Cl' : xa X a = None /\ fcl (xb X a) = false /\ tail (xb X a) = []) by
         (destruct Cl as [(? & ? & ? & _)|(D & _)]; [auto|discriminate D]).
    1,2: destruct Sx as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                       |x r q n s s' k c Ab|x r q n s ab c Fc];
         unfold YInv in *; cbn [ya yz xx xq xn xb xa xc] in *.
    - rewrite G. split; [exact R|]. split; [exists W; auto|]. auto.
    - rewrite G, length_app, firstn_grow by exact L. split; [exact R|]. split; [exists W; auto|]. split; [lia|exact Cl].
    - assert (Ln : n < length (got (s1 x))) by (apply nth_error_Some; congruence).
      split; [exact R|]. split; [exists W; rewrite (firstn_S_nth _ _ _ Er), E, <- !app_assoc; auto|]. split; [lia|exact Cl].
    - destruct (write_fwds _ _ _ _ _ _ Wr) as (Fw & Tw & Cw & _).
      assert (Ab : ab = None /\ c = [] /\ fcl s = false /\ tail s = []).
      { destruct Cl as [(-> & Fc & Tl & Hc)|(_ & r' & k & _ & Fc & _)]; [auto|]. inversion Wr; subst. cbn in *. congruence. }
      destruct Ab as (-> & -> & Fc & Tl).
      split; [econstructor; eassumption|].
      split; [exists (W ++ [r]); rewrite Fw, F, map_app; split; [rewrite E; cbn; rewrite <- app_assoc; reflexivity|reflexivity]|].
      split; [exact L|]. left. rewrite Tw, Cw, Tl. auto.
    - destruct (bev_fwds _ _ _ _ _ _ Bv Wr) as (Fw & Tw & Cw).
      split; [econstructor; eassumption|]. split; [exists W; rewrite Fw; auto|]. split; [exact L|]. rewrite Tw, Cw. exact Cl.
    - inversion Ab; subst. cbn in *.
      destruct Cl as [(_ & _ & Tl & Hc)|(_ & r' & k' & D & _)]; [|discriminate D]. rewrite (Hc eq_refl) in *.
      split; [econstructor; eassumption|]. split; [exists W; cbn; split; [exact E|exact F]|]. split; [exact L|].
      right. split; [reflexivity|]. exists r, k. auto.
    - split; [exact R|]. destruct Cl as [(_ & D & _)|(_ & r' & k & Ea & Cl)]; [congruence|].
      split; [exists W; rewrite E, <- !app_assoc; auto|]. split; [exact L|]. right. split; [reflexivity|]. exists r', k. auto.
    - rewrite G. split; [exact R|]. split; [exists W; auto|]. auto.
    - rewrite G, length_app, firstn_grow by exact L. split; [exact R|]. split; [exists W; auto|]. split; [lia|exact Cl].
    - assert (Ln : n < length (got (s1 x))) by (apply nth_error_Some; congruence).
      split; [exact R|]. split; [exists W; rewrite (firstn_S_nth _ _ _ Er), E, <- !app_assoc; auto|]. split; [lia|exact Cl].
    - exfalso. exact (nowa_write _ Nw).
    - destruct (bev_fwds _ _ _ _ _ _ Bv Wr) as (Fw & Tw & Cw).
      split; [econstructor; eassumption|]. split; [exists W; rewrite Fw; auto|]. split; [exact L|]. rewrite Tw, Cw. exact Cl.
    - exfalso. exact (nowa_abort _ _ Nw).
    - destruct Cl' as (_ & D & _). congruence.
    - unfold YInv in *; cbn [ya yz xx xq xn xb xa xc] in *. split; [exact R|]. split; [exists W; auto|]. split; [exact L|].
      left. destruct Cl as [(? & ? & ? & _)|(_ & r0 & k0 & D & _)]; [|congruence].
      split; [assumption|]. split; [assumption|]. split; [assumption|discriminate].
    - unfold YInv in *; cbn [ya yz xx xq xn xb xa xc] in *. split; [exact R|].
      split; [exists W; rewrite E, <- !app_assoc; auto|]. split; [exact L|].
      destruct Cl as [(? & ? & ? & _)|(D & _)]; [|discriminate D].
      left. split; [assumption|]. split; [assumption|]. split; [assumption|discriminate].
  Qed.

  Theorem es_yinv y hs : YRunH y hs -> YInv y.
  Proof.
    induction 1 as [|y y' hs l H IH St]; [|exact (yinv_step _ _ _ IH St)].
    unfold YInv. cbn. split; [constructor|]. split; [exists []; cbn; auto|]. split; [lia|]. left. auto.
  Qed.

  (** ES27 for [YStep]: every extended run is a run here, without the clean close. *)
  Definition yl (a : xst) : yst := YS a false.

  Theorem es_y_embed a hs : XRunH X x0 StpX s1 fwd wb3 P3 mr3 a hs -> YRunH (yl a) (map (fun p => (yl (fst p), snd p)) hs).
  Proof.
    induction 1 as [|a a' hs l H IH St]; [constructor|]. rewrite map_app. cbn. eapply YRHS; [exact IH|]. apply YN. exact St.
  Qed.

  Theorem es_y_restrict y hs : YRunH y hs -> yz y = false -> XRunH X x0 StpX s1 fwd wb3 P3 mr3 (ya y) (map (fun p => (ya (fst p), snd p)) hs).
  Proof.
    intros H. induction H as [|y y' hs l H IH St]; intros Z; [constructor|].
    rewrite map_app. cbn. destruct St as [a l a' Sx|a l a' Sx Nw|a Eq Ea Fc|x r q n s ab c]; cbn in Z |- *; try discriminate Z.
    eapply XRHS; [exact (IH eq_refl)|exact Sx].
  Qed.

  (** After a close of the write side, nothing is written or aborted; the clean close never aborts. *)
  Theorem es_wclosed_frozen y l y' : YInv y -> YStep y l y' -> wcl y = true ->
    wcl y' = true /\ fwds (xb X (ya y')) = fwds (xb X (ya y)) /\ xa X (ya y') = xa X (ya y) /\ yz y' = yz y /\
    (forall w, l <> [OH (EWrite qwrite w)]) /\ (forall w k, l <> [OH (EAbort qwrite w k)]).
  Proof.
    intros I St Wc. destruct St as [a l a' Sx|a l a' Sx Nw|a Eq Ea Fc|x r q n s ab c]; unfold wcl in *; cbn [ya yz] in *.
    - rewrite orb_false_r in Wc |- *.
      destruct (es_closed_frozen X StpX s1 fwd wb3 P3 mr3 a l a' Sx Wc) as (W1 & W2 & W3 & W4 & W5). split; [exact W1|]. split; [exact W2|]. split; [exact W3|]. split; [reflexivity|]. split; [exact W4|exact W5].
    - split; [apply orb_true_r|]. destruct I as (_ & _ & _ & [(Ea & Fc & _)|(D & _)]); [|discriminate D].
      cbn [ya] in *.
      destruct Sx as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                     |x r q n s s' k c Ab|x r q n s ab c Fk]; cbn [xb xa] in *;
        try (split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; intros; discriminate).
      + exfalso. exact (nowa_write _ Nw).
      + destruct (bev_fwds _ _ _ _ _ _ Bv Wr) as (Fw & _). split; [exact Fw|]. split; [reflexivity|].
        split; [reflexivity|]. split; [intros w0 D|intros w0 k0 D]; injection D as D; rewrite D in Bv; exact Bv.
      + exfalso. exact (nowa_abort _ _ Nw).
    - exfalso. rewrite Fc in Wc. discriminate Wc.
    - split; [exact Wc|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; intros; discriminate.
  Qed.

  Lemma wcl_persist y l y' : YInv y -> YStep y l y' -> wcl y = true -> wcl y' = true.
  Proof. intros I St W. exact (proj1 (es_wclosed_frozen y l y' I St W)). Qed.
End Close1.

(** ** ES34: request completion states *)
Inductive rstat := SUnenq | SQueued | SCancelled | SAborted (k : nat) | SWritten | SDelivered | SCommitted.

(** The order in which a request's state may move: one path to committed, two terminal side exits. *)
Definition adv (s s' : rstat) : Prop :=
  s = s' \/
  match s, s' with
  | SUnenq, SUnenq => False
  | SUnenq, _ => True
  | SQueued, (SUnenq | SQueued) => False
  | SQueued, _ => True
  | SWritten, (SDelivered | SCommitted) => True
  | SDelivered, SCommitted => True
  | _, _ => False
  end.

Lemma adv_refl s : adv s s.
Proof. left. reflexivity. Qed.

Lemma adv_trans s s' s'' : adv s s' -> adv s' s'' -> adv s s''.
Proof.
  intros [<-|A] [<-|A']; [left; reflexivity|right; exact A'|right; exact A|right].
  destruct s, s', s''; cbn in *; tauto.
Qed.

Definition rrest (m n j : nat) : rstat := if j <? m then SCancelled else if j <? n then SQueued else SUnenq.

Definition obool {T} (o : option T) : bool := match o with Some _ => true | None => false end.

Lemma adv_rrest_n m n n' j : n <= n' -> adv (rrest m n j) (rrest m n' j).
Proof.
  intros L. unfold rrest. destruct (Nat.ltb_spec j m); [apply adv_refl|].
  destruct (Nat.ltb_spec j n), (Nat.ltb_spec j n'); try lia; try apply adv_refl. right. exact I.
Qed.

Lemma adv_rrest_m m m' n j : m <= m' <= n -> adv (rrest m n j) (rrest m' n j).
Proof.
  intros L. unfold rrest. destruct (Nat.ltb_spec j m), (Nat.ltb_spec j m'); try lia; try apply adv_refl.
  destruct (Nat.ltb_spec j n); [right; exact I|lia].
Qed.

Section Close2.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation tail s := (s_tail byte qwrite request s).
  Local Abbreviation fcl s := (s_fclosed byte qwrite request s).
  Local Abbreviation dlv s := (s_dlv byte qwrite request s).
  Local Abbreviation xst := (xst X).
  Local Abbreviation yst := (yst X).
  Local Abbreviation XStep := (XStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation YStep := (YStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation YRunH := (YRunH X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation YInv := (YInv X s1 fwd wb3 P3 mr3).
  Local Abbreviation C a := (got (s1 (xx X a))).

  Definition nres (a : xst) : nat := length (fwds (xb X a)) + length (olist (xa X a)) + length (xc X a).

  Definition rstp (g : nat) (fw : list qwrite) (dv : nat) (ab : bool) (tl m n j : nat) : rstat :=
    if j <? g then SCommitted
    else if j <? length fw then (if length (carrier wb3 (firstn (S j) fw)) <=? dv then SDelivered else SWritten)
    else if ab && (j =? length fw) then SAborted tl else rrest m n j.

  Definition rstx (a : xst) (j : nat) : rstat :=
    let s := xb X a in
    rstp (length (got s)) (fwds s) (dlv s) (obool (xa X a)) (length (tail s)) (nres a) (xn X a) j.

  (** The completion state of request [j]. *)
  Definition rst (y : yst) (j : nat) : rstat := rstx (ya X y) j.

  (** The propositions of the research question. *)
  Definition Written (y : yst) (j : nat) : Prop := j < length (fwds (xb X (ya X y))).
  Definition Delivered (y : yst) (j : nat) : Prop :=
    Written y j /\ length (carrier wb3 (firstn (S j) (fwds (xb X (ya X y))))) <= dlv (xb X (ya X y)).
  Definition Committed (y : yst) (j : nat) : Prop := j < length (got (xb X (ya X y))).
  Definition Aborted (y : yst) (j : nat) : Prop := xa X (ya X y) <> None /\ j = length (fwds (xb X (ya X y))).
  Definition Cancelled (y : yst) (j : nat) : Prop :=
    length (fwds (xb X (ya X y))) + length (olist (xa X (ya X y))) <= j < nres (ya X y).
  Definition Queued (y : yst) (j : nat) : Prop := nres (ya X y) <= j < xn X (ya X y).

  (** Facts of a reachable state used below. *)
  Lemma yfacts y hs : YRunH y hs ->
    let a := ya X y in let s := xb X a in
    length (got s) <= length (fwds s) /\ xn X a = nres a + length (xq X a) /\ xn X a <= length (C a) /\
    (forall r, xa X a = Some r -> exists k, k < length (wb3 (fwd r)) /\ tail s = firstn k (wb3 (fwd r)) /\ fcl s = true /\ yz X y = false) /\
    (xa X a = None -> tail s = []) /\
    Reach byte qwrite request wb3 P3 mr3 s.
  Proof.
    intros H a s. destruct (es_yinv _ _ _ _ _ _ _ _ _ _ H) as (R & (W & E & F) & Ln & Cl). fold a s in R, E, F, Ln, Cl.
    destruct (trace_safe _ _ _ _ wb3 view3 R3 P3 mr3 Hf3 Hs3 _ R) as (_ & Pg & _).
    pose proof (prefix_by_length _ _ _ Pg) as Lg. rewrite length_map in Lg.
    split; [exact Lg|]. split.
    { pose proof (f_equal (@length _) E) as LE. rewrite length_firstn, Nat.min_l in LE by exact Ln.
      rewrite !length_app in LE. unfold nres. fold s. rewrite F, length_map. lia. }
    split; [exact Ln|].
    split; [intros r Er; destruct Cl as [(D & _)|(Z & r' & k & Er' & Fc & _ & Lk & Tl)]; [congruence|];
            rewrite Er in Er'; injection Er' as <-; exists k; auto|].
    split; [intros En; destruct Cl as [(_ & _ & Tl & _)|(_ & r' & k & D & _)]; [exact Tl|congruence]|].
    exact R.
  Qed.

  (** ** ES34: each state, characterised *)
  Theorem es_rst_spec y hs j : YRunH y hs ->
    (rst y j = SCommitted <-> Committed y j) /\
    (rst y j = SDelivered <-> Delivered y j /\ ~ Committed y j) /\
    (rst y j = SWritten <-> Written y j /\ ~ Delivered y j /\ ~ Committed y j) /\
    (forall k, rst y j = SAborted k <->
       exists r, xa X (ya X y) = Some r /\ j = length (fwds (xb X (ya X y))) /\ k < length (wb3 (fwd r)) /\
         tail (xb X (ya X y)) = firstn k (wb3 (fwd r))) /\
    (rst y j = SCancelled <-> Cancelled y j) /\
    (rst y j = SQueued <-> Queued y j) /\
    (rst y j = SUnenq <-> xn X (ya X y) <= j).
  Proof.
    intros H. destruct (yfacts y hs H) as (Lg & Qn & _ & Ab & _ & _).
    unfold rst, rstx, rstp, rrest, Committed, Delivered, Written, Cancelled, Queued.
    destruct y as [a z]. cbn [ya yz] in *.
    set (g := length (got (xb X a))) in *. set (w := length (fwds (xb X a))) in *.
    assert (Ln : nres a = w + length (olist (xa X a)) + length (xc X a)) by reflexivity.
    destruct (Nat.ltb_spec j g) as [Jg|Jg].
    { repeat split; intros; try discriminate; try lia; try tauto.
      - destruct H0 as (r & _ & -> & _). lia. }
    destruct (Nat.ltb_spec j w) as [Jw|Jw].
    { destruct (Nat.leb_spec (length (carrier wb3 (firstn (S j) (fwds (xb X a))))) (dlv (xb X a))) as [D|D];
        repeat split; intros; try discriminate; try lia; try tauto;
        match goal with Hx : exists r, _ |- _ => destruct Hx as (r & _ & -> & _); lia | _ => idtac end. }
    destruct (xa X a) as [r|] eqn:Ea; cbn [obool andb olist length] in *.
    - destruct (Ab r eq_refl) as (k0 & Lk & Tl & _).
      destruct (Nat.eqb_spec j w) as [->|Jn].
      + assert (Lt : length (tail (xb X a)) = k0) by (rewrite Tl, length_firstn; lia).
        repeat split; intros; try discriminate; try lia; try tauto.
        * injection H0 as <-. exists r. rewrite Lt. auto.
        * destruct H0 as (r' & Er & _ & Lk' & Tl'). injection Er as <-. rewrite Tl' in Tl.
          assert (k = k0).
          { apply (f_equal (@length _)) in Tl. rewrite !length_firstn in Tl. lia. }
          congruence.
      + destruct (Nat.ltb_spec j (nres a)), (Nat.ltb_spec j (xn X a));
          repeat split; intros; try discriminate; try lia; try tauto;
          match goal with Hx : exists r, _ |- _ => destruct Hx as (r' & _ & E' & _); lia | _ => idtac end.
    - destruct (Nat.ltb_spec j (nres a)), (Nat.ltb_spec j (xn X a));
        repeat split; intros; try discriminate; try lia; try tauto;
        match goal with Hx : exists r, _ |- _ => destruct Hx as (r' & D & _); discriminate D | _ => idtac end.
  Qed.
End Close2.

(** ** ES35: the states only move forward *)
Section RstStep.
  Variable wb3 : qwrite -> bytes.
  Local Abbreviation rstp := (rstp wb3).

  Lemma rstp_write g fw f dv tl m m' n j : g <= length fw -> m = length fw -> m' = S (length fw) -> m < n ->
    adv (rstp g fw dv false tl m n j) (rstp g (fw ++ [f]) dv false tl m' n j).
  Proof.
    intros Lg Em Em' Ln. unfold ESClose.rstp, rrest. rewrite length_app. cbn [length andb].
    destruct (Nat.ltb_spec j g); [apply adv_refl|].
    destruct (Nat.ltb_spec j (length fw)) as [J|J].
    - destruct (Nat.ltb_spec j (length fw + 1)); [|lia].
      rewrite firstn_app. replace (S j - length fw) with 0 by lia. rewrite firstn_O, app_nil_r. apply adv_refl.
    - destruct (Nat.ltb_spec j (length fw + 1)).
      + destruct (Nat.ltb_spec j m); [lia|]. destruct (Nat.ltb_spec j n); [|lia]. right. destruct (_ <=? _); exact I.
      + destruct (Nat.ltb_spec j m), (Nat.ltb_spec j m'); try lia. apply adv_refl.
  Qed.

  Lemma rstp_abort g fw dv tl tl' m m' n j : g <= length fw -> m = length fw -> m' = S (length fw) -> m < n ->
    adv (rstp g fw dv false tl m n j) (rstp g fw dv true tl' m' n j).
  Proof.
    intros Lg Em Em' Ln. unfold ESClose.rstp, rrest. cbn [andb].
    destruct (Nat.ltb_spec j g); [apply adv_refl|]. destruct (Nat.ltb_spec j (length fw)); [apply adv_refl|].
    destruct (Nat.eqb_spec j (length fw)) as [E|E].
    - destruct (Nat.ltb_spec j m); [lia|]. destruct (Nat.ltb_spec j n); [|lia]. right. exact I.
    - destruct (Nat.ltb_spec j m), (Nat.ltb_spec j m'); try lia. apply adv_refl.
  Qed.

  Lemma rstp_bev g g' fw dv dv' ab tl m n j : g <= g' -> g' <= length fw -> dv <= dv' ->
    adv (rstp g fw dv ab tl m n j) (rstp g' fw dv' ab tl m n j).
  Proof.
    intros L1 L2 L3. unfold ESClose.rstp.
    destruct (Nat.ltb_spec j g); [destruct (Nat.ltb_spec j g'); [apply adv_refl|lia]|].
    destruct (Nat.ltb_spec j g').
    - destruct (Nat.ltb_spec j (length fw)); [|lia]. right. destruct (_ <=? _); exact I.
    - destruct (Nat.ltb_spec j (length fw)); [|apply adv_refl].
      destruct (Nat.leb_spec (length (carrier wb3 (firstn (S j) fw))) dv),
               (Nat.leb_spec (length (carrier wb3 (firstn (S j) fw))) dv'); try lia; try apply adv_refl. right. exact I.
  Qed.

  Lemma rstp_cancel g fw dv ab tl m m' n j : m <= m' <= n ->
    adv (rstp g fw dv ab tl m n j) (rstp g fw dv ab tl m' n j).
  Proof.
    intros L. unfold ESClose.rstp. destruct (j <? g); [apply adv_refl|]. destruct (j <? length fw); [apply adv_refl|].
    destruct (ab && _); [apply adv_refl|]. apply adv_rrest_m. exact L.
  Qed.

  Lemma rstp_enq g fw dv ab tl m n n' j : n <= n' ->
    adv (rstp g fw dv ab tl m n j) (rstp g fw dv ab tl m n' j).
  Proof.
    intros L. unfold ESClose.rstp. destruct (j <? g); [apply adv_refl|]. destruct (j <? length fw); [apply adv_refl|].
    destruct (ab && _); [apply adv_refl|]. apply adv_rrest_n. exact L.
  Qed.
End RstStep.

Section Close3.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation tail s := (s_tail byte qwrite request s).
  Local Abbreviation fcl s := (s_fclosed byte qwrite request s).
  Local Abbreviation dlv s := (s_dlv byte qwrite request s).
  Local Abbreviation xst := (xst X).
  Local Abbreviation yst := (yst X).
  Local Abbreviation XStep := (XStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation YStep := (YStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation YRunH := (YRunH X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation C a := (got (s1 (xx X a))).
  Local Abbreviation rstx := (rstx X wb3).
  Local Abbreviation rst := (rst X wb3).
  Local Abbreviation nres := (nres X).

  Lemma bev_mono s e s' : bev e -> Step3 s e s' ->
    fwds s' = fwds s /\ tail s' = tail s /\ dlv s <= dlv s' /\ length (got s) <= length (got s').
  Proof. intros B St. inversion St; subst; cbn in *; try contradiction; rewrite ?length_app; repeat split; lia. Qed.

  Lemma xstep_adv a l a' j :
    length (got (xb X a)) <= length (fwds (xb X a)) ->
    xn X a = nres a + length (xq X a) ->
    length (got (xb X a')) <= length (fwds (xb X a')) ->
    (fcl (xb X a) = false -> NoWA X l \/ (xa X a = None /\ tail (xb X a) = [] /\ xc X a = [])) ->
    XStep a l a' -> adv (rstx a j) (rstx a' j).
  Proof.
    intros Lg0 Qn Lg OW St.
    destruct St as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                   |x r q n s s' k c Ab|x r q n s ab c Fc]; unfold ESClose.rstx, ESClose.nres in *; cbn [xb xa xc xn xq length] in *.
    - apply adv_refl.
    - apply adv_refl.
    - apply rstp_enq. lia.
    - assert (Fs : fcl s = false) by (inversion Wr; subst; assumption).
      destruct (OW Fs) as [Nw|(-> & Tl & ->)]; [exfalso; exact (nowa_write X _ Nw)|].
      inversion Wr; subst. cbn [s_fwd s_got s_dlv s_tail s_fclosed] in *. rewrite Tl. cbn [olist length obool] in *.
      rewrite length_app in Lg. cbn in Lg. apply rstp_write; rewrite ?length_app; cbn; lia.
    - destruct (bev_mono s e s' Bv Wr) as (Fw & Tw & Dw & Gw). rewrite Fw, Tw. apply rstp_bev; [exact Gw|rewrite <- Fw; exact Lg|exact Dw].
    - assert (Fs : fcl s = false) by (inversion Ab; subst; assumption).
      destruct (OW Fs) as [Nw|(_ & Tl & ->)]; [exfalso; exact (nowa_abort X _ _ Nw)|].
      inversion Ab; subst. cbn [s_fwd s_got s_dlv s_tail s_fclosed] in *. cbn [olist length obool] in *.
      apply rstp_abort; cbn; lia.
    - apply rstp_cancel. rewrite length_app. cbn. lia.
  Qed.

  Lemma yinv_qn y : YInv X s1 fwd wb3 P3 mr3 y -> xn X (ya X y) = nres (ya X y) + length (xq X (ya X y)).
  Proof.
    intros (_ & (W & E & F) & Ln & _). pose proof (f_equal (@length _) E) as LE. rewrite length_firstn, Nat.min_l in LE by exact Ln.
    rewrite !length_app in LE. unfold ESClose.nres. rewrite F, length_map. lia.
  Qed.

  Lemma yinv_lg y : YInv X s1 fwd wb3 P3 mr3 y -> length (got (xb X (ya X y))) <= length (fwds (xb X (ya X y))).
  Proof.
    intros (R & _). destruct (trace_safe _ _ _ _ wb3 view3 R3 P3 mr3 Hf3 Hs3 _ R) as (_ & Pg & _).
    pose proof (prefix_by_length _ _ _ Pg) as Lg. rewrite length_map in Lg. exact Lg.
  Qed.

  Theorem ystep_adv y l y' j : YInv X s1 fwd wb3 P3 mr3 y -> YStep y l y' -> adv (rst y j) (rst y' j).
  Proof.
    intros I St. pose proof (yinv_step _ _ _ _ _ _ _ _ _ _ I St) as I'. pose proof (yinv_qn y I) as Qn. pose proof (yinv_lg y' I') as Lg.
    pose proof I as (_ & _ & _ & Cl).
    destruct St as [a l a' Sx|a l a' Sx Nw|a Eq Ea Fc|x r q n s ab c]; unfold ESClose.rst in *; cbn [ya yz] in *.
    - apply (xstep_adv a l a'); [exact (yinv_lg _ I)|exact Qn|exact Lg| |exact Sx].
      intros Fc. destruct Cl as [(Ea & _ & Tl & Hc)|(_ & r & k & _ & D & _)]; [right; auto|congruence].
    - apply (xstep_adv a l a'); [exact (yinv_lg _ I)|exact Qn|exact Lg| |exact Sx]. intros _. left. exact Nw.
    - apply adv_refl.
    - unfold ESClose.rstx, ESClose.nres in *. cbn [xb xa xc xn xq length] in *. apply rstp_cancel. rewrite length_app. cbn. lia.
  Qed.

  (** Along any run, the state of every request only moves forward. *)
  Theorem es_rst_adv y' H : YRunH y' H -> forall y, In y (map fst H ++ [y']) -> forall j, adv (rst y j) (rst y' j).
  Proof.
    induction 1 as [|b y' H0 l HH IH St]; intros y I j.
    - destruct I as [<-|[]]. apply adv_refl.
    - rewrite map_app in I. cbn in I. rewrite <- app_assoc in I. cbn in I.
      pose proof (ystep_adv b l y' j (es_yinv _ _ _ _ _ _ _ _ _ _ HH) St) as A.
      apply in_app_or in I as [I|[<-|[<-|[]]]].
      + exact (adv_trans _ _ _ (IH y (in_or_app _ _ _ (or_introl I)) j) A).
      + exact A.
      + apply adv_refl.
  Qed.

  Lemma forall2_nth {T U} (Rl : T -> U -> Prop) l1 l2 j x : Forall2 Rl l1 l2 -> nth_error l1 j = Some x ->
    exists y, nth_error l2 j = Some y /\ Rl x y.
  Proof. intros F. revert j. induction F as [|a b l1 l2 Hab F IH]; intros [|j] E; cbn in *; try discriminate E; [injection E as <-; eauto|exact (IH j E)]. Qed.

  (** ES35: what implies what. *)
  Theorem es_rst_impl y hs j : YRunH y hs ->
    let a := ya X y in let s := xb X a in
    (Committed X y j -> Delivered X wb3 y j) /\
    (Delivered X wb3 y j -> Written X y j) /\
    (Written X y j -> exists r, nth_error (C a) j = Some r /\ nth_error (fwds s) j = Some (fwd r)) /\
    (forall q, nth_error (got s) j = Some q -> exists w, nth_error (fwds s) j = Some w /\ R3 q (view3 w)) /\
    (Aborted X y j -> nth_error (C a) j = xa X a /\ ~ Written X y j /\ ~ Committed X y j /\ ~ Cancelled X y j /\
                      fcl s = true /\ yz X y = false) /\
    (Cancelled X y j -> ~ Written X y j /\ ~ Aborted X y j /\ ~ Committed X y j /\ wcl X y = true /\
                        nth_error (C a) j = nth_error (xc X a) (j - (length (fwds s) + length (olist (xa X a))))).
  Proof.
    intros H a s. pose proof (es_yinv _ _ _ _ _ _ _ _ _ _ H) as I. pose proof (yinv_lg y I) as Lg.
    destruct I as (R & (W & E & F) & Ln & Cl). fold a s in R, E, F, Ln, Cl, Lg.
    assert (Nth : forall i, i < xn X a -> nth_error (C a) i = nth_error (W ++ olist (xa X a) ++ xc X a ++ xq X a) i).
    { intros i Li. rewrite <- E. symmetry. apply nth_firstn'. exact Li. }
    pose proof (f_equal (@length _) E) as LE. rewrite length_firstn, Nat.min_l in LE by exact Ln. rewrite !length_app in LE.
    assert (LW : length (fwds s) = length W) by (rewrite F, length_map; reflexivity).
    unfold Committed, Delivered, Written, Aborted, Cancelled, ESClose.nres. fold a s.
    split; [intros Lj; split; [lia|exact (committed_delivered _ _ _ _ wb3 view3 R3 P3 mr3 Hf3 Hs3 s j R Lj)]|].
    split; [intros (Wj & _); exact Wj|].
    split.
    { intros Lj. rewrite (Nth j ltac:(lia)), nth_error_app1 by lia. rewrite F, nth_error_map.
      destruct (nth_error W j) as [r|] eqn:Ew; [|apply nth_error_None in Ew; lia]. exists r. auto. }
    split.
    { intros q Eq. destruct (trace_safe _ _ _ _ wb3 view3 R3 P3 mr3 Hf3 Hs3 _ R) as (_ & Pg & _).
      apply prefix_by_k in Pg. destruct (forall2_nth _ _ _ j q Pg Eq) as (v & Ev & Rv).
      assert (Lj : j < length (got s)) by (apply nth_error_Some; congruence).
      rewrite nth_firstn' in Ev by exact Lj. rewrite nth_error_map in Ev.
      destruct (nth_error (fwds s) j) as [w|]; [|discriminate Ev]. injection Ev as <-. exists w. auto. }
    split.
    { intros (Na & ->). destruct (xa X a) as [r|] eqn:Ea; [|contradiction].
      destruct Cl as [(D & _)|(Z & r' & k & Er & Fc & _)]; [discriminate D|].
      split; [rewrite (Nth (length (fwds s)) ltac:(cbn in LE; lia)), nth_error_app2 by lia; rewrite LW, Nat.sub_diag; reflexivity|].
      split; [lia|]. split; [lia|]. split; [cbn; lia|]. auto. }
    intros (L1 & L2). unfold a, s in *. split; [lia|]. split; [intros (Na & ->); destruct (xa X (ya X y)); [cbn in L1; lia|contradiction]|]. split; [lia|]. split.
    - unfold wcl. destruct Cl as [(Ea & _ & _ & Hc)|(_ & r' & k & _ & Fc & _)]; [|unfold a, s in Fc; rewrite Fc; reflexivity].
      destruct (yz X y); [apply orb_true_r|]. rewrite (Hc eq_refl) in L2. rewrite Ea in L1, L2. cbn in L1, L2. lia.
    - rewrite (Nth j ltac:(lia)), nth_error_app2 by lia. rewrite nth_error_app2 by (rewrite <- LW; lia).
      rewrite nth_error_app1 by (rewrite <- LW; lia). f_equal. lia.
  Qed.
End Close3.
