(** * ES23-ES27 (file ESAbort): partial writes, aborts and closing, on the asynchronous FIFO model

    ES21 (audit, see docs/execution-semantics-v3.md): [CompTrace] already
    has the two closing events -- [EAbort w k], the intermediary writes the
    first [k < |wbytes w|] bytes of [w] and closes its side ([s_fclosed]),
    after which no write is possible ([SWrite] needs [s_fclosed = false]);
    and [EBClose], the back end stops reading ([s_bclosed]).  [trace_safe]
    covers every reachable state, aborted ones included.  ES-I/ES-II
    excluded [EAbort] from hop 2 ([SDTransJoint.bev]).

    ES23 [XStep]: the five steps of [ESAsync.AStep] plus
    - [XA]: abort -- take the queue head [r], write a strict prefix of
      [fwd r] and close; the state records [r] as the aborted request;
    - [XK]: cancel -- once hop 2 is closed, drop the queue head and record
      it as cancelled.
    Enqueueing stays possible after the close (and is then followed by a
    cancel); there is no retry.  [XRunH]: runs with their history.

    ES24 [es_xinv]: in every reachable state, with [C] the hop-1 commits,
      [W ++ A ++ K ++ Q ++ U = C]  (written, aborted (0 or 1), cancelled,
      queued, not enqueued) and [fwds = map fwd W] (request level), and
      [wire = carrier (map fwd W) ++ firstn k (wbytes (fwd r))] with
      [k < |wbytes (fwd r)|] when [r] is aborted, [wire = carrier (map fwd W)]
      otherwise (byte level); closed iff aborted; nothing cancelled before
      the close.
    ES25 [es_xstatus]: each committed request is in exactly one of the five
      states, with its content.
    ES26 [es_closed_frozen] (after the close nothing is written or aborted
      again, the written prefix and the aborted request are fixed),
      [es_x_received] (the back end has received only whole written
      requests, never the aborted one), [es_cleanup] (termination: from any
      closed state, enqueue and cancel steps alone resolve every committed
      request, in |Q| + 2|U| steps).
    ES27 [es_x_embed], [es_x_restrict]: every asynchronous run is an
      extended run, and every extended run that has not closed is an
      asynchronous run, so every ES-I/ES-II theorem applies to it;
      [es_x_not_sync]: a closed state is the hop-2 state of no synchronous
      run, so the FIFO simulation stops at the close. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompStream CompRefine CompTrace SDMsg SDObsJoint SDTransJoint ESAsync ESTrace.
Import ListNotations.

Definition olist {T} (o : option T) : list T := match o with Some x => [x] | None => [] end.

Section Abort1.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (P3 : qwrite -> Prop) (mr3 : mreader request byte).
  Hypothesis X0 : s_got _ _ _ (s1 x0) = [].

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation tail s := (s_tail byte qwrite request s).
  Local Abbreviation fcl s := (s_fclosed byte qwrite request s).
  Local Abbreviation ini := (CompTrace.init byte qwrite request).

  (** ** ES23: the extended state and steps *)
  Record xst := XS { xx : X; xq : list request; xn : nat; xb : St; xa : option request; xc : list request }.

  Definition xinit : xst := XS x0 [] 0 ini None [].

  Inductive XStep : xst -> list (obs X) -> xst -> Prop :=
  | XF x x' q n s ab c : StpX x x' -> got (s1 x') = got (s1 x) ->
      XStep (XS x q n s ab c) [OF x x'] (XS x' q n s ab c)
  | XC x x' q n s ab c r : StpX x x' -> got (s1 x') = got (s1 x) ++ [r] ->
      XStep (XS x q n s ab c) [OF x x'] (XS x' q n s ab c)
  | XE x q n s ab c r : nth_error (got (s1 x)) n = Some r ->
      XStep (XS x q n s ab c) [] (XS x (q ++ [r]) (S n) s ab c)
  | XD x r q n s s' ab c : Step3 s (EWrite qwrite (fwd r)) s' ->
      XStep (XS x (r :: q) n s ab c) [OH (EWrite qwrite (fwd r))] (XS x q n s' ab c)
  | XB x q n s s' ab c e : bev e -> Step3 s e s' ->
      XStep (XS x q n s ab c) [OH e] (XS x q n s' ab c)
  | XA x r q n s s' k c : Step3 s (EAbort qwrite (fwd r) k) s' ->
      XStep (XS x (r :: q) n s None c) [OH (EAbort qwrite (fwd r) k)] (XS x q n s' (Some r) c)
  | XK x r q n s ab c : fcl s = true ->
      XStep (XS x (r :: q) n s ab c) [] (XS x q n s ab (c ++ [r])).

  Inductive XRunH : xst -> list (xst * list (obs X)) -> Prop :=
  | XRH0 : XRunH xinit []
  | XRHS a a' hs l : XRunH a hs -> XStep a l a' -> XRunH a' (hs ++ [(a, l)]).

  (** ** ES24: request-level and byte-level conservation *)
  Definition XInv (a : xst) : Prop :=
    let C := got (s1 (xx a)) in let b := xb a in
    Reach byte qwrite request wb3 P3 mr3 b /\
    (exists W, firstn (xn a) C = W ++ olist (xa a) ++ xc a ++ xq a /\ fwds b = map fwd W) /\ xn a <= length C /\
    ((xa a = None /\ fcl b = false /\ tail b = [] /\ xc a = []) \/
     (exists r k, xa a = Some r /\ fcl b = true /\ P3 (fwd r) /\ k < length (wb3 (fwd r)) /\ tail b = firstn k (wb3 (fwd r)))).

  Lemma firstn_grow (l d : list request) n : n <= length l -> firstn n (l ++ d) = firstn n l.
  Proof. intros L. rewrite firstn_app. replace (n - length l) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity. Qed.

  Theorem es_xinv a hs : XRunH a hs -> XInv a.
  Proof.
    induction 1 as [|a a' hs l H (R & (W & E & F) & L & Cl) St].
    - split; [constructor|]. split; [exists []; cbn; auto|]. split; [cbn; lia|]. left. auto.
    - destruct St as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                     |x r q n s s' k c Ab|x r q n s ab c Fc];
        unfold XInv in *; cbn [xx xq xn xb xa xc] in *.
      + rewrite G. split; [exact R|]. split; [exists W; auto|]. auto.
      + rewrite G, length_app, firstn_grow by exact L. split; [exact R|]. split; [exists W; auto|]. split; [lia|exact Cl].
      + assert (Ln : n < length (got (s1 x))) by (apply nth_error_Some; congruence).
        split; [exact R|]. split; [exists W; rewrite (firstn_S_nth _ _ _ Er), E, <- !app_assoc; auto|]. split; [lia|exact Cl].
      + destruct (write_fwds _ _ _ _ _ _ Wr) as (Fw & Tw & Cw & _).
        assert (Ab : ab = None /\ c = [] /\ fcl s = false /\ tail s = []).
        { destruct Cl as [(-> & Fc & Tl & ->)|(r' & k & _ & Fc & _)]; [auto|]. inversion Wr; subst. cbn in *. congruence. }
        destruct Ab as (-> & -> & Fc & Tl).
        split; [econstructor; eassumption|].
        split; [exists (W ++ [r]); rewrite Fw, F, map_app; split; [rewrite E; cbn; rewrite <- app_assoc; reflexivity|reflexivity]|].
        split; [exact L|]. left. rewrite Tw, Cw, Tl. auto.
      + destruct (bev_fwds _ _ _ _ _ _ Bv Wr) as (Fw & Tw & Cw).
        split; [econstructor; eassumption|]. split; [exists W; rewrite Fw; auto|]. split; [exact L|]. rewrite Tw, Cw. exact Cl.
      + inversion Ab; subst. cbn in *.
        destruct Cl as [(_ & _ & Tl & ->)|(r' & k' & D & _)]; [|discriminate D].
        split; [econstructor; eassumption|]. split; [exists W; cbn; split; [exact E|exact F]|]. split; [exact L|].
        right. exists r, k. auto.
      + split; [exact R|]. destruct Cl as [(_ & D & _)|(r' & k & Ea & Cl)]; [congruence|].
        split; [exists W; rewrite E, <- !app_assoc; auto|]. split; [exact L|]. right. exists r', k. auto.
  Qed.
End Abort1.

Section Abort2.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Hypothesis X0 : s_got _ _ _ (s1 x0) = [].

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation tail s := (s_tail byte qwrite request s).
  Local Abbreviation fcl s := (s_fclosed byte qwrite request s).
  Local Abbreviation XRunH := (XRunH X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation XStep := (XStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation xst := (xst X).
  Local Abbreviation C a := (got (s1 (xx X a))).

  (** ES24, request level: written ++ aborted ++ cancelled ++ queued ++ not enqueued = committed. *)
  Corollary es_xconserve a hs : XRunH a hs ->
    exists W, W ++ olist (xa X a) ++ xc X a ++ xq X a ++ skipn (xn X a) (C a) = C a /\ fwds (xb X a) = map fwd W.
  Proof.
    intros H. destruct (es_xinv _ _ _ _ _ _ _ _ _ _ H) as (_ & (W & E & F) & _).
    exists W. split; [|exact F]. transitivity (firstn (xn X a) (C a) ++ skipn (xn X a) (C a)); [rewrite E, <- !app_assoc; reflexivity|apply firstn_skipn].
  Qed.

  (** ES24, byte level: the wire is the written requests, then a strict prefix of the aborted one. *)
  Corollary es_xbytes a hs : XRunH a hs ->
    exists W, fwds (xb X a) = map fwd W /\
      match xa X a with
      | None => wire _ _ _ wb3 (xb X a) = carrier wb3 (map fwd W) /\ fcl (xb X a) = false
      | Some r => exists k, k < length (wb3 (fwd r)) /\ fcl (xb X a) = true /\
                   wire _ _ _ wb3 (xb X a) = carrier wb3 (map fwd W) ++ firstn k (wb3 (fwd r))
      end.
  Proof.
    intros H. destruct (es_xinv _ _ _ _ _ _ _ _ _ _ H) as (_ & (W & _ & F) & _ & Cl).
    exists W. split; [exact F|]. unfold wire. rewrite F.
    destruct Cl as [(-> & Fc & Tl & _)|(r & k & -> & Fc & _ & Lk & Tl)]; [rewrite Tl, app_nil_r; auto|].
    exists k. rewrite Tl. auto.
  Qed.

  Lemma nth_firstn' {T} (l : list T) n i : i < n -> nth_error (firstn n l) i = nth_error l i.
  Proof. revert l i. induction n as [|n IH]; intros [|x l] [|i] L; cbn; try lia; try reflexivity. apply IH. lia. Qed.

  (** ES25: the five states of a committed request. *)
  Theorem es_xstatus a hs i : XRunH a hs -> i < length (C a) ->
    let w := length (fwds (xb X a)) in let na := length (olist (xa X a)) in let nc := length (xc X a) in
    (i < w /\ exists r, nth_error (C a) i = Some r /\ nth_error (fwds (xb X a)) i = Some (fwd r)) \/
    (i = w /\ exists r, xa X a = Some r /\ nth_error (C a) i = Some r) \/
    (w + na <= i < w + na + nc /\ nth_error (xc X a) (i - (w + na)) = nth_error (C a) i) \/
    (w + na + nc <= i < xn X a /\ nth_error (xq X a) (i - (w + na + nc)) = nth_error (C a) i) \/
    xn X a <= i.
  Proof.
    intros H Li w na nc. destruct (es_xinv _ _ _ _ _ _ _ _ _ _ H) as (_ & (W & E & F) & Ln & _).
    assert (Lw : w = length W) by (unfold w; rewrite F, length_map; reflexivity).
    assert (LE : length (firstn (xn X a) (C a)) = xn X a) by (rewrite length_firstn; lia).
    rewrite E, !length_app in LE.
    destruct (Nat.lt_ge_cases i (xn X a)) as [Lt|Ge]; [|right; right; right; right; exact Ge].
    pose proof (nth_firstn' (C a) _ _ Lt) as Ei. rewrite E in Ei.
    destruct (Nat.lt_ge_cases i w) as [L1|G1].
    - left. split; [exact L1|]. rewrite nth_error_app1 in Ei by lia.
      destruct (nth_error W i) as [r|] eqn:Er; [|apply nth_error_None in Er; lia].
      exists r. split; [congruence|]. rewrite F, nth_error_map, Er. reflexivity.
    - rewrite nth_error_app2 in Ei by lia. rewrite <- Lw in Ei.
      unfold na. destruct (xa X a) as [r|] eqn:Ea; cbn [olist length] in *.
      + destruct (Nat.eq_dec i w) as [->|Ne].
        * right. left. split; [reflexivity|]. exists r. split; [reflexivity|]. rewrite Nat.sub_diag in Ei. cbn in Ei. congruence.
        * replace (i - w) with (S (i - S w)) in Ei by lia. cbn [nth_error app] in Ei.
          destruct (Nat.lt_ge_cases i (w + 1 + nc)) as [L2|G2].
          -- right. right. left. split; [lia|]. rewrite nth_error_app1 in Ei by (unfold nc in *; lia).
             replace (i - (w + 1)) with (i - S w) by lia. congruence.
          -- right. right. right. left. split; [unfold nc in *; lia|]. rewrite nth_error_app2 in Ei by (unfold nc in *; lia).
             replace (i - (w + 1 + nc)) with (i - S w - length (xc X a)) by (unfold nc; lia). congruence.
      + destruct (Nat.lt_ge_cases i (w + 0 + nc)) as [L2|G2].
        * right. right. left. split; [lia|]. cbn [app] in Ei. rewrite nth_error_app1 in Ei by (unfold nc in *; lia).
          replace (i - (w + 0)) with (i - w) by lia. congruence.
        * right. right. right. left. split; [unfold nc in *; lia|]. cbn [app] in Ei. rewrite nth_error_app2 in Ei by (unfold nc in *; lia).
          replace (i - (w + 0 + nc)) with (i - w - length (xc X a)) by (unfold nc; lia). congruence.
  Qed.
End Abort2.

Section Abort3.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Hypothesis X0 : s_got _ _ _ (s1 x0) = [].

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation fcl s := (s_fclosed byte qwrite request s).
  Local Abbreviation XRunH := (XRunH X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation XStep := (XStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation C a := (got (s1 (xx X a))).

  (** ** ES26: after the close *)
  Theorem es_closed_frozen a l a' : XStep a l a' -> fcl (xb X a) = true ->
    fcl (xb X a') = true /\ fwds (xb X a') = fwds (xb X a) /\ xa X a' = xa X a /\
    (forall w, l <> [OH (EWrite qwrite w)]) /\ (forall w k, l <> [OH (EAbort qwrite w k)]).
  Proof.
    intros St Fc. destruct St as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                     |x r q n s s' k c Ab|x r q n s ab c Fk]; cbn [xb xa] in *;
      try (split; [exact Fc|]; split; [reflexivity|]; split; [reflexivity|]; split; intros; discriminate).
    - inversion Wr; subst. cbn in Fc. congruence.
    - destruct (bev_fwds _ _ _ _ _ _ Bv Wr) as (Fw & _ & Cw). rewrite Cw, Fw. split; [exact Fc|]. split; [reflexivity|].
      split; [reflexivity|]. split; intros; intros E; injection E as Ee; subst; cbn in Bv; contradiction.
    - inversion Ab; subst. cbn in Fc. congruence.
  Qed.

  Lemma closed_persist a l a' : XStep a l a' -> fcl (xb X a) = true -> fcl (xb X a') = true.
  Proof. intros St Fc. exact (proj1 (es_closed_frozen a l a' St Fc)). Qed.

  (** The back end has taken only whole written requests; the aborted one never. *)
  Theorem es_x_received a hs : XRunH a hs ->
    prefix_by R3 (got (xb X a)) (map view3 (fwds (xb X a))) /\ length (got (xb X a)) <= length (fwds (xb X a)).
  Proof.
    intros H. destruct (es_xinv _ _ _ _ _ _ _ _ _ _ H) as (R & _).
    destruct (trace_safe _ _ _ _ wb3 view3 R3 P3 mr3 Hf3 Hs3 _ R) as (_ & P & _).
    split; [exact P|]. pose proof (prefix_by_length _ _ _ P) as L. rewrite length_map in L. exact L.
  Qed.

  (** Termination of the clean-up: cancel the queue, then enqueue and cancel each remaining commit. *)
  Lemma cancel_all q : forall x n s ab c hs, XRunH (XS X x q n s ab c) hs -> fcl s = true ->
    exists ext, XRunH (XS X x [] n s ab (c ++ q)) (hs ++ ext) /\ length ext = length q.
  Proof.
    induction q as [|r q IH]; intros x n s ab c hs H Fc.
    - exists []. rewrite !app_nil_r. auto.
    - pose proof (XRHS _ _ _ _ _ _ _ _ _ _ _ _ H (XK X StpX s1 fwd wb3 P3 mr3 x r q n s ab c Fc)) as H1.
      destruct (IH x n s ab (c ++ [r]) _ H1 Fc) as (ext & H2 & L). rewrite <- !app_assoc in H2.
      exists ([(XS X x (r :: q) n s ab c, [])] ++ ext). split; [exact H2|]. cbn. lia.
  Qed.

  Lemma skipn_nth_cons' {T} (l : list T) n r : nth_error l n = Some r -> skipn n l = r :: skipn (S n) l.
  Proof. revert l. induction n as [|n IH]; intros [|x l] E; cbn in *; try discriminate E; [injection E as ->; reflexivity|exact (IH l E)]. Qed.

  Lemma enq_cancel m : forall x n s ab c hs, XRunH (XS X x [] n s ab c) hs -> fcl s = true ->
    length (got (s1 x)) - n = m -> n <= length (got (s1 x)) ->
    exists ext, XRunH (XS X x [] (length (got (s1 x))) s ab (c ++ skipn n (got (s1 x)))) (hs ++ ext) /\ length ext = 2 * m.
  Proof.
    induction m as [|m IH]; intros x n s ab c hs H Fc Em Ln.
    - assert (n = length (got (s1 x))) as -> by lia. rewrite skipn_all, !app_nil_r. exists []. rewrite app_nil_r. auto.
    - destruct (nth_error (got (s1 x)) n) as [r|] eqn:Er; [|apply nth_error_None in Er; lia].
      pose proof (XRHS _ _ _ _ _ _ _ _ _ _ _ _ H (XE X StpX s1 fwd wb3 P3 mr3 x [] n s ab c r Er)) as H1. cbn [app] in H1.
      pose proof (XRHS _ _ _ _ _ _ _ _ _ _ _ _ H1 (XK X StpX s1 fwd wb3 P3 mr3 x r [] (S n) s ab c Fc)) as H2.
      destruct (IH x (S n) s ab (c ++ [r]) _ H2 Fc ltac:(lia) ltac:(lia)) as (ext & H3 & L).
      rewrite <- !app_assoc in H3. rewrite (skipn_nth_cons' _ n r Er). cbn [app] in H3 |- *.
      eexists. split; [exact H3|]. cbn. lia.
  Qed.

  (** ES26 (termination): from a closed state, [|Q| + 2 |U|] enqueue/cancel steps resolve every committed request. *)
  Theorem es_cleanup a hs : XRunH a hs -> fcl (xb X a) = true ->
    exists ext a', XRunH a' (hs ++ ext) /\ length ext = length (xq X a) + 2 * (length (C a) - xn X a) /\
      xx X a' = xx X a /\ xb X a' = xb X a /\ xa X a' = xa X a /\ xq X a' = [] /\ xn X a' = length (C a) /\
      xc X a' = xc X a ++ xq X a ++ skipn (xn X a) (C a).
  Proof.
    intros H Fc. destruct (es_xinv _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & Ln & _).
    destruct a as [x q n s ab c]. cbn [xx xq xn xb xa xc] in *.
    destruct (cancel_all q x n s ab c hs H Fc) as (e1 & H1 & L1).
    destruct (enq_cancel _ x n s ab (c ++ q) _ H1 Fc eq_refl Ln) as (e2 & H2 & L2).
    rewrite <- (app_assoc hs e1 e2) in H2. exists (e1 ++ e2). eexists. split; [exact H2|]. rewrite length_app, L1, L2.
    cbn. rewrite <- app_assoc. repeat split; try reflexivity; lia.
  Qed.

  (** ** ES27: conservative extension *)
  Definition xl (a : ast X) : xst X := XS X (ax X a) (aq X a) (an X a) (ab X a) None [].
  Definition xp (a : xst X) : ast X := AS (xx X a) (xq X a) (xn X a) (xb X a).

  Theorem es_x_embed a hs : ARunH X x0 StpX s1 fwd wb3 P3 mr3 a hs -> XRunH (xl a) (map (fun p => (xl (fst p), snd p)) hs).
  Proof.
    induction 1 as [|a a' hs l H IH St]; [constructor|]. rewrite map_app. cbn. eapply XRHS; [exact IH|].
    destruct St as [x x' q n s Sx G|x x' q n s r Sx G|x q n s r Er|x r q n s s' W|x q n s s' e Bv W]; unfold xl; cbn.
    - apply XF; assumption.
    - eapply XC; eassumption.
    - apply XE; assumption.
    - apply XD; assumption.
    - apply XB; assumption.
  Qed.

  Theorem es_x_restrict a hs : XRunH a hs -> fcl (xb X a) = false ->
    xa X a = None /\ xc X a = [] /\ ARunH X x0 StpX s1 fwd wb3 P3 mr3 (xp a) (map (fun p => (xp (fst p), snd p)) hs).
  Proof.
    intros H. induction H as [|a a' hs l H IH St]; intros Fc; [split; [reflexivity|]; split; [reflexivity|constructor]|].
    assert (Fa : fcl (xb X a) = false).
    { destruct (fcl (xb X a)) eqn:E; [|reflexivity]. rewrite (closed_persist _ _ _ St E) in Fc. discriminate Fc. }
    destruct (IH Fa) as (Ea & Ec & HA). rewrite map_app. cbn.
    destruct St as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                   |x r q n s s' k c Ab|x r q n s ab c Fk]; cbn [xa xc xb] in *; subst;
      try (split; [reflexivity|]; split; [reflexivity|]; eapply ARHS; [exact HA|]; unfold xp; cbn).
    - apply AF; assumption.
    - eapply AC; eassumption.
    - apply AE; assumption.
    - apply AD; assumption.
    - apply AB; assumption.
    - inversion Ab; subst. cbn in Fc. discriminate Fc.
    - congruence.
  Qed.

  (** The FIFO simulation stops at the close: a closed hop-2 state is that of no synchronous run. *)
  Theorem es_x_not_sync a hs : XRunH a hs -> fcl (xb X a) = true ->
    forall K h, ReachH _ (k0 X x0) (KStep X StpX s1 fwd wb3 P3 mr3) K h -> snd K <> xb X a.
  Proof.
    intros _ Fc K h Hh E. destruct (kinv X x0 StpX s1 fwd wb3 P3 mr3 X0 K h Hh) as (_ & _ & _ & F). rewrite E in F. congruence.
  Qed.
End Abort3.
