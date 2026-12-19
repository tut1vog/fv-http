(** * ES52-ES55, ES57 (file ESRetryConc): a concrete retry execution model

    The identity model of ES-IV-A ([ESRetry]) is abstract: an attempt is
    a status and a read-side flag, a commit is a pair (attempt, request).
    This file gives it a concrete counterpart and relates the two.

    ES52, the mapping.  Four kinds of object and how they are linked:
    - a logical request is an index [l] into [zc z], the requests the
      front end committed, in order;
    - an attempt is an entry of [za z]; its identity is its index [i] in
      [za z], it carries the logical request it serves ([z_lid]) and
      whether it is the first attempt or a retry ([z_kind]);
    - a connection execution is the attempt's own hop-3 connection: a
      state of [CompTrace] ([z_s]) and its history ([z_t]), one fresh
      connection per attempt, never shared;
    - a back-end commit is an entry [(i, q)] of [zk z]: the back end of
      attempt [i]'s connection accepted [q].
    The map to the identity model is [abs]: same logical requests, one
    abstract attempt per concrete attempt (status [cst], read side
    [s_bclosed]), same commit log.

    ES53, the model ([ZStep]).  Connections are used one after another:
    a first attempt or a retry opens a fresh connection only when no
    attempt is current ([Idle]); the current attempt is the only one
    the front end writes to or aborts; [ZEnd] lets it go.  The back end
    of any connection, current or not, may still deliver, read and close:
    an old connection the front end has given up on can still commit,
    which is where a duplicate comes from.  No pool, no concurrent
    attempts, no connection carries two attempts.

    ES54: every attempt's connection is a legal single-connection
    execution: [es_zinv] gives [SDMsg.Exec (z_s x :: z_t x)], with the
    states, events and close semantics of [CompTrace], the same as an
    ES-III-B hop-3 connection; it carries at most one write, of the
    request its attempt serves.

    ES55, simulation ([es_z_rrun]): for a reader under its contract
    ([faithful_tr], [accept_stable]), every concrete run is matched by a
    run of the identity model ending in [abs z], with internal steps:
    a step of the front end, an opening, a commit map to one abstract
    step ([RFront], [RFirst]/[RRetry], [RBack]), every other step to a
    path of [RAdv] and [RClose] ([ESRetrySim.es_sync]); a commit may
    also close the read side, one more [RClose].  Retries map to retries
    and the abstract history is authorized under a policy as soon as the
    concrete one is ([ZAuth], [es_z_auth]).  The contract is needed: a
    reader that accepts two requests from one write commits one attempt
    twice, which the identity model cannot express.

    ES57 ([es_z_attempt_level]): from the connection executions alone,
    attempt-level source integrity (an attempt commits only what it
    wrote, and what it wrote is its logical request), at-most-once per
    attempt, and state consistency (every attempt's abstract state
    matches its connection).  [RInv] and [AttemptAMO] of [abs z] then
    follow from ES-IV-A, not assumed.

    Model only: no implementation is run. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDGeneric SDTrans SDMsg SDTransChain ESClose ESRetry ESRetrySim.
Import ListNotations.

Section Conc.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.

  Local Abbreviation St := (CompTrace.st A W Q').
  Local Abbreviation Stp := (CompTrace.Step A W Q' wb P mr).
  Local Abbreviation Ex := (SDMsg.Exec A W Q' wb P mr).
  Local Abbreviation got s := (s_got A W Q' s).
  Local Abbreviation fwds s := (s_fwd A W Q' s).
  Local Abbreviation dlv s := (s_dlv A W Q' s).
  Local Abbreviation fcl s := (s_fclosed A W Q' s).
  Local Abbreviation tl s := (s_tail A W Q' s).
  Local Abbreviation bcl s := (s_bclosed A W Q' s).
  Local Abbreviation ARS := (rs L Q').

  (** ** ES52-ES53: the concrete model *)
  Record zat := ZA { z_lid : nat; z_kind : akind; z_cur : bool; z_s : St; z_t : list St }.
  Record zs := ZS { zc : list L; zn : nat; za : list zat; zk : list (nat * Q') }.

  Definition zinit : zs := ZS [] 0 [] [].
  Definition zfresh (l : nat) (k : akind) : zat := ZA l k true (CompTrace.init A W Q') [].
  Definition zmove (x : zat) (s' : St) : zat := ZA (z_lid x) (z_kind x) (z_cur x) s' (z_s x :: z_t x).
  Definition zend (x : zat) : zat := ZA (z_lid x) (z_kind x) false (z_s x) (z_t x).

  Definition Idle (a : list zat) : Prop := forall x, In x a -> z_cur x = false.

  (** The back-end events: delivery, read, close of the read side. *)
  Definition zbev (e : CompTrace.ev W) : Prop :=
    match e with EWrite _ _ | EAbort _ _ _ => False | _ => True end.

  Inductive zev := ZEFront (q : L) | ZEFirst | ZERetry (l : nat) | ZEWrite (i : nat) | ZEAbort (i k : nat)
                 | ZEBack (i : nat) (e : CompTrace.ev W) | ZEEnd (i : nat).

  Inductive ZStep : zs -> zev -> zs -> Prop :=
  | ZFront c n a k q : ZStep (ZS c n a k) (ZEFront q) (ZS (c ++ [q]) n a k)
  | ZFirst c n a k : Idle a -> n < length c -> ZStep (ZS c n a k) ZEFirst (ZS c (S n) (a ++ [zfresh n AFirst]) k)
  | ZRetry c n a k l : Idle a -> l < n -> ZStep (ZS c n a k) (ZERetry l) (ZS c n (a ++ [zfresh l ARetry]) k)
  | ZWrite c n a k i x r s' : nth_error a i = Some x -> z_cur x = true -> fwds (z_s x) = [] ->
      nth_error c (z_lid x) = Some r -> Stp (z_s x) (EWrite W (fwd r)) s' ->
      ZStep (ZS c n a k) (ZEWrite i) (ZS c n (upd a i (zmove x s')) k)
  | ZAbort c n a k i x r k0 s' : nth_error a i = Some x -> z_cur x = true -> fwds (z_s x) = [] ->
      nth_error c (z_lid x) = Some r -> Stp (z_s x) (EAbort W (fwd r) k0) s' ->
      ZStep (ZS c n a k) (ZEAbort i k0) (ZS c n (upd a i (zmove x s')) k)
  | ZBack c n a k i x e s' : nth_error a i = Some x -> zbev e -> Stp (z_s x) e s' -> got s' = got (z_s x) ->
      ZStep (ZS c n a k) (ZEBack i e) (ZS c n (upd a i (zmove x s')) k)
  | ZCommit c n a k i x q s' : nth_error a i = Some x -> Stp (z_s x) (ERead W) s' -> got s' = got (z_s x) ++ [q] ->
      ZStep (ZS c n a k) (ZEBack i (ERead W)) (ZS c n (upd a i (zmove x s')) (k ++ [(i, q)]))
  | ZEnd c n a k i x : nth_error a i = Some x -> z_cur x = true ->
      ZStep (ZS c n a k) (ZEEnd i) (ZS c n (upd a i (zend x)) k).

  Inductive ZRun : zs -> list (zs * zev) -> Prop :=
  | ZR0 : ZRun zinit []
  | ZRS z z' h e : ZRun z h -> ZStep z e z' -> ZRun z' (h ++ [(z, e)]).

  (** ** The abstraction *)
  (** An attempt's state, read off its connection (the [rstp] order of ES-III-B for one request). *)
  Definition cst (x : zat) : rstat :=
    let s := z_s x in
    if Nat.ltb 0 (length (got s)) then SCommitted
    else match fwds s with
         | w :: _ => if Nat.leb (length (wb w)) (dlv s) then SDelivered else SWritten
         | [] => if fcl s then SAborted (length (tl s)) else if z_cur x then SQueued else SCancelled
         end.

  Definition babs (x : zat) : att := At (z_lid x) (z_kind x) (cst x) (bcl (z_s x)).
  Definition abs (z : zs) : ARS := RS _ _ (zc z) (map babs (za z)) (zk z).

  (** Concrete retries are authorized when the abstract policy allows them on the abstract state. *)
  Definition ZAuth (Pol : RetryPolicy) (h : list (zs * zev)) : Prop :=
    forall z l, In (z, ZERetry l) h -> rp_allow Pol (ra _ _ (abs z)) l.

  (** ** The invariant (ES54, ES57) *)
  Definition AttOK (c : list L) (n : nat) (x : zat) : Prop :=
    z_lid x < n /\ Ex (z_s x :: z_t x) /\ length (fwds (z_s x)) <= 1 /\
    (forall w, In w (fwds (z_s x)) -> exists r, nth_error c (z_lid x) = Some r /\ w = fwd r).

  Definition ZInv (z : zs) : Prop :=
    zn z <= length (zc z) /\
    (forall x, In x (za z) -> AttOK (zc z) (zn z) x) /\
    (forall l, l < zn z -> exists x, In x (za z) /\ z_lid x = l) /\
    (forall c i q, nth_error (zk z) c = Some (i, q) -> exists x, nth_error (za z) i = Some x /\ got (z_s x) = [q]) /\
    (forall i x q, nth_error (za z) i = Some x -> got (z_s x) = [q] -> exists c, nth_error (zk z) c = Some (i, q)).

  (** *** Facts on one connection step *)
  Lemma stp_bev s e s' : Stp s e s' -> zbev e ->
    fwds s' = fwds s /\ fcl s' = fcl s /\ tl s' = tl s /\ dlv s <= dlv s' /\ (bcl s = true -> bcl s' = true).
  Proof.
    intros St B. destruct St; cbn in B |- *; try contradiction B; repeat split; intros; cbn in *; try congruence; try lia.
  Qed.

  Lemma stp_write s w s' : Stp s (EWrite W w) s' ->
    fwds s' = fwds s ++ [w] /\ got s' = got s /\ fcl s = false /\ fcl s' = false /\ tl s' = tl s /\ dlv s' = dlv s /\ bcl s' = bcl s.
  Proof. intros St. inversion St; subst; cbn. repeat split; auto. Qed.

  Lemma stp_abort s w k s' : Stp s (EAbort W w k) s' ->
    fwds s' = fwds s /\ got s' = got s /\ fcl s = false /\ fcl s' = true /\ bcl s' = bcl s.
  Proof. intros St. inversion St; subst; cbn. repeat split; auto. Qed.

  Lemma stp_commit s s' q : Stp s (ERead W) s' -> got s' = got s ++ [q] ->
    fwds s' = fwds s /\ dlv s' = dlv s /\ bcl s = false.
  Proof.
    intros St E. inversion St; subst; cbn in *.
    - repeat split; auto.
    - pose proof (f_equal (@length _) E) as LE. rewrite length_app in LE. cbn in LE. lia.
    - pose proof (f_equal (@length _) E) as LE. rewrite length_app in LE. cbn in LE. lia.
  Qed.

  Lemma nth_app_old {T} (a : list T) y i x : nth_error a i = Some x -> nth_error (a ++ [y]) i = Some x.
  Proof. intros E. rewrite nth_error_app1; [exact E|exact (nth_some_lt _ _ _ E)]. Qed.

  Lemma nth_app_inv {T} (a : list T) y i x : nth_error (a ++ [y]) i = Some x ->
    nth_error a i = Some x \/ (i = length a /\ x = y).
  Proof.
    intros E. destruct (Nat.ltb_spec i (length a)).
    - left. rewrite nth_error_app1 in E by exact H. exact E.
    - right. rewrite nth_error_app2 in E by exact H. destruct (i - length a) as [|m] eqn:D.
      + cbn in E. injection E as <-. split; [lia|reflexivity].
      + destruct m; discriminate E.
  Qed.

  Lemma in_skipn_S {T} (a : list T) i x : In x (skipn (S i) a) -> In x (skipn i a).
  Proof.
    revert i. induction a as [|z r IH]; intros i I; [destruct i; destruct I|].
    destruct i as [|i]; [cbn in I |- *; right; exact I|]. cbn in I |- *. exact (IH i I).
  Qed.

  Lemma in_upd {T} (a : list T) i y x : In x (upd a i y) -> x = y \/ In x a.
  Proof.
    unfold upd. intros I. rewrite <- (firstn_skipn i a). apply in_app_or in I as [I|[<-|I]].
    - right. apply in_or_app. left. exact I.
    - left. reflexivity.
    - right. apply in_or_app. right. exact (in_skipn_S _ _ _ I).
  Qed.

  Lemma zinv_init : ZInv zinit.
  Proof.
    split; [cbn; lia|]. split; [intros x []|]. split; [intros l Ll; cbn in Ll; lia|].
    split; [intros c i q E; destruct c; discriminate E|]. intros i x q E. destruct i; discriminate E.
  Qed.

  (** Updating one attempt with a connection step that keeps its commits. *)
  Lemma zinv_upd c n a k i x x' : ZInv (ZS c n a k) -> nth_error a i = Some x -> AttOK c n x' ->
    z_lid x' = z_lid x -> got (z_s x') = got (z_s x) -> ZInv (ZS c n (upd a i x') k).
  Proof.
    intros (Ln & Ok & Fi & Cs & Cc) E O El Eg. cbn [zc zn za zk] in *. unfold ZInv. cbn [zc zn za zk]. assert (Li : i < length a) by exact (nth_some_lt _ _ _ E).
    split; [exact Ln|]. split.
    { intros y Iy. apply in_upd in Iy as [->|Iy]; [exact O|exact (Ok y Iy)]. }
    split.
    { intros l Ll. destruct (Fi l Ll) as (y & Iy & Ey). apply In_nth_error in Iy as (j & Ej).
      destruct (Nat.eqb_spec j i) as [->|N].
      - exists x'. split; [unfold upd; apply in_or_app; right; left; reflexivity|]. rewrite El. congruence.
      - exists y. split; [|exact Ey]. apply (nth_error_In (upd a i _) j). rewrite nth_upd by exact Li.
        destruct (Nat.eqb_spec j i); [lia|exact Ej]. }
    split.
    { intros c0 j q E0. destruct (Cs c0 j q E0) as (y & Ey & Gy). destruct (Nat.eqb_spec j i) as [->|N].
      - exists x'. rewrite nth_upd, Nat.eqb_refl by exact Li. split; [reflexivity|]. congruence.
      - exists y. rewrite nth_upd by exact Li. destruct (Nat.eqb_spec j i); [lia|]. auto. }
    intros j y q Ey Gy. rewrite nth_upd in Ey by exact Li. destruct (Nat.eqb_spec j i) as [->|N].
    - injection Ey as <-. apply (Cc i x q E). congruence.
    - exact (Cc j y q Ey Gy).
  Qed.

  Lemma attok_move c n x s' e : AttOK c n x -> Stp (z_s x) e s' ->
    length (fwds s') <= 1 -> (forall w, In w (fwds s') -> exists r, nth_error c (z_lid x) = Some r /\ w = fwd r) ->
    AttOK c n (zmove x s').
  Proof.
    intros (Ll & Xe & _ & _) St L1 Sw. split; [exact Ll|]. split; [exact (XStep _ _ _ _ _ _ _ _ _ _ Xe St)|].
    split; [exact L1|exact Sw].
  Qed.

  Section Contract.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    Lemma got_le_fwds s h : Ex (s :: h) -> length (got s) <= length (fwds s).
    Proof.
      intros Xe. destruct (trace_safe _ _ _ _ wb view R P mr Hf Hs _ (exec_reach _ _ _ _ _ _ _ _ Xe)) as (_ & Pg & _).
      pose proof (prefix_by_length _ _ _ Pg) as Lg. rewrite length_map in Lg. exact Lg.
    Qed.

    Lemma zinv_step z e z' : ZInv z -> ZStep z e z' -> ZInv z'.
    Proof.
      intros I St. destruct St as [c n a k q|c n a k Id Ln|c n a k l Id Ll|c n a k i x r s' E Cu F0 Er Sw
                                  |c n a k i x r k0 s' E Cu F0 Er Sa|c n a k i x e s' E B Sb Eg|c n a k i x q s' E Sr Eg
                                  |c n a k i x E Cu].
      - destruct I as (Ln & Ok & Fi & Cs & Cc). cbn [zc zn za zk] in *. unfold ZInv. cbn [zc zn za zk]. split; [rewrite length_app; cbn; lia|].
        split; [|split; [exact Fi|split; [exact Cs|exact Cc]]].
        intros x Ix. destruct (Ok x Ix) as (Ll & Xe & L1 & Sw). split; [exact Ll|]. split; [exact Xe|]. split; [exact L1|].
        intros w Iw. destruct (Sw w Iw) as (r & Er & ->). exists r. split; [|reflexivity]. rewrite nth_error_app1; [exact Er|lia].
      - destruct I as (Ln' & Ok & Fi & Cs & Cc). cbn [zc zn za zk] in *. unfold ZInv. cbn [zc zn za zk]. split; [lia|]. split.
        { intros x Ix. apply in_app_or in Ix as [Ix|[<-|[]]].
          - destruct (Ok x Ix) as (Ll & Xe & L1 & Sw). split; [lia|]. auto.
          - split; [cbn; lia|]. split; [exact (XInit _ _ _ _ _ _)|]. split; [cbn; lia|intros w []]. }
        split.
        { intros l Ll. destruct (Nat.ltb_spec l n).
          - destruct (Fi l H) as (y & Iy & Ey). exists y. split; [apply in_or_app; left; exact Iy|exact Ey].
          - exists (zfresh n AFirst). split; [apply in_or_app; right; left; reflexivity|cbn; lia]. }
        split.
        { intros c0 i q E0. destruct (Cs c0 i q E0) as (y & Ey & Gy). exists y. split; [exact (nth_app_old _ _ _ _ Ey)|exact Gy]. }
        intros i y q Ey Gy. apply nth_app_inv in Ey as [Ey|(_ & ->)]; [exact (Cc i y q Ey Gy)|discriminate Gy].
      - destruct I as (Ln' & Ok & Fi & Cs & Cc). cbn [zc zn za zk] in *. unfold ZInv. cbn [zc zn za zk]. split; [lia|]. split.
        { intros x Ix. apply in_app_or in Ix as [Ix|[<-|[]]]; [exact (Ok x Ix)|].
          split; [cbn; lia|]. split; [exact (XInit _ _ _ _ _ _)|]. split; [cbn; lia|intros w []]. }
        split.
        { intros l0 L0. destruct (Fi l0 L0) as (y & Iy & Ey). exists y. split; [apply in_or_app; left; exact Iy|exact Ey]. }
        split.
        { intros c0 i q E0. destruct (Cs c0 i q E0) as (y & Ey & Gy). exists y. split; [exact (nth_app_old _ _ _ _ Ey)|exact Gy]. }
        intros i y q Ey Gy. apply nth_app_inv in Ey as [Ey|(_ & ->)]; [exact (Cc i y q Ey Gy)|discriminate Gy].
      - destruct (stp_write _ _ _ Sw) as (Ef & Eg & _). apply (zinv_upd _ _ _ _ _ x); [exact I|exact E| |reflexivity|exact Eg].
        destruct I as (_ & Ok & _). apply (attok_move _ _ _ _ _ (Ok x (nth_error_In _ _ E)) Sw).
        + rewrite Ef, F0. cbn. lia.
        + intros w Iw. rewrite Ef, F0 in Iw. destruct Iw as [<-|[]]. exists r. auto.
      - destruct (stp_abort _ _ _ _ Sa) as (Ef & Eg & _). apply (zinv_upd _ _ _ _ _ x); [exact I|exact E| |reflexivity|exact Eg].
        destruct I as (_ & Ok & _). destruct (Ok x (nth_error_In _ _ E)) as (Ll & Xe & L1 & Sw).
        apply (attok_move _ _ _ _ _ (conj Ll (conj Xe (conj L1 Sw))) Sa); rewrite Ef; assumption.
      - destruct (stp_bev _ _ _ Sb B) as (Ef & _). apply (zinv_upd _ _ _ _ _ x); [exact I|exact E| |reflexivity|exact Eg].
        destruct I as (_ & Ok & _). destruct (Ok x (nth_error_In _ _ E)) as (Ll & Xe & L1 & Sw).
        apply (attok_move _ _ _ _ _ (conj Ll (conj Xe (conj L1 Sw))) Sb); rewrite Ef; assumption.
      - destruct (stp_commit _ _ _ Sr Eg) as (Ef & _).
        destruct I as (Ln & Ok & Fi & Cs & Cc). cbn [zc zn za zk] in *. unfold ZInv. cbn [zc zn za zk]. destruct (Ok x (nth_error_In _ _ E)) as (Ll & Xe & L1 & Sw).
        pose proof (got_le_fwds _ _ (XStep _ _ _ _ _ _ _ _ _ _ Xe Sr)) as Lg. rewrite Ef, Eg, length_app in Lg. cbn in Lg.
        assert (G0 : got (z_s x) = []) by (destruct (got (z_s x)); [reflexivity|cbn in Lg; lia]).
        rewrite G0 in Eg. cbn in Eg. assert (Li : i < length a) by exact (nth_some_lt _ _ _ E).
        set (x' := zmove x s'). assert (O : AttOK c n x') by (apply (attok_move _ _ _ _ _ (conj Ll (conj Xe (conj L1 Sw))) Sr); rewrite Ef; assumption).
        split; [exact Ln|]. split.
        { intros y Iy. apply in_upd in Iy as [->|Iy]; [exact O|exact (Ok y Iy)]. }
        split.
        { intros l Ll'. destruct (Fi l Ll') as (y & Iy & Ey). apply In_nth_error in Iy as (j & Ej).
          destruct (Nat.eqb_spec j i) as [->|N].
          - exists x'. split; [unfold upd; apply in_or_app; right; left; reflexivity|]. rewrite E in Ej. injection Ej as ->. exact Ey.
          - exists y. split; [|exact Ey]. apply (nth_error_In (upd a i _) j). rewrite nth_upd by exact Li.
            destruct (Nat.eqb_spec j i); [lia|exact Ej]. }
        split.
        { intros c0 j q0 E0. apply nth_app_inv in E0 as [E0|(_ & E0)].
          - destruct (Cs c0 j q0 E0) as (y & Ey & Gy).
            destruct (Nat.eqb_spec j i) as [->|N]; [rewrite E in Ey; injection Ey as <-; rewrite G0 in Gy; discriminate Gy|].
            exists y. rewrite nth_upd by exact Li. destruct (Nat.eqb_spec j i); [lia|]. auto.
          - injection E0 as <- <-. exists x'. rewrite nth_upd by exact Li. rewrite Nat.eqb_refl. split; [reflexivity|exact Eg]. }
        intros j y q0 Ey Gy. rewrite nth_upd in Ey by exact Li. destruct (Nat.eqb_spec j i) as [->|N].
        + injection Ey as <-. cbn in Gy. rewrite Eg in Gy. injection Gy as <-. exists (length k).
          rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
        + destruct (Cc j y q0 Ey Gy) as (c0 & Ec). exists c0. exact (nth_app_old _ _ _ _ Ec).
      - apply (zinv_upd _ _ _ _ _ x); [exact I|exact E| |reflexivity|reflexivity].
        destruct I as (_ & Ok & _). destruct (Ok x (nth_error_In _ _ E)) as (Ll & Xe & L1 & Sw). split; auto.
    Qed.

    Theorem es_zinv z h : ZRun z h -> ZInv z.
    Proof. induction 1; [exact zinv_init|exact (zinv_step _ _ _ IHZRun H0)]. Qed.

    (** *** ES55: the simulation *)
    Local Abbreviation RStarN := (ESRetrySim.RStarN L Q').
    Local Abbreviation NoRetryH := (ESRetrySim.NoRetryH L Q').

    Lemma syncok_refl y : SyncOK y y.
    Proof. split; [reflexivity|]. split; [reflexivity|]. split; [auto|]. split; [apply adv_refl|auto]. Qed.

    Lemma cst_committed x : cst x = SCommitted <-> 0 < length (got (z_s x)).
    Proof.
      unfold cst. destruct (Nat.ltb_spec 0 (length (got (z_s x)))); [tauto|]. split; [|lia]. intros E. exfalso.
      destruct (fwds (z_s x)) as [|w r]; [destruct (fcl (z_s x)); [discriminate E|destruct (z_cur x); discriminate E]|].
      destruct (Nat.leb _ _); discriminate E.
    Qed.

    Lemma syncok_babs x x' : z_lid x' = z_lid x -> z_kind x' = z_kind x -> (bcl (z_s x) = true -> bcl (z_s x') = true) ->
      got (z_s x') = got (z_s x) -> adv (cst x) (cst x') -> SyncOK (babs x) (babs x').
    Proof.
      intros El Ek B Eg Ad. unfold SyncOK, babs. cbn [a_lid a_kind a_rcl a_st].
      split; [exact El|]. split; [exact Ek|]. split; [exact B|]. split; [exact Ad|].
      intros C. apply cst_committed in C. apply cst_committed. rewrite <- Eg. exact C.
    Qed.

    Lemma sync_one c k a i x x' : nth_error a i = Some x -> SyncOK (babs x) (babs x') ->
      exists h, RStarN (RS _ _ c (map babs a) k) h (RS _ _ c (map babs (upd a i x')) k) /\ NoRetryH h.
    Proof.
      intros E S. assert (Li : i < length a) by exact (nth_some_lt _ _ _ E). apply es_sync.
      split; [reflexivity|]. split; [reflexivity|]. split; [cbn [ra]; rewrite !length_map, upd_length by exact Li; reflexivity|].
      intros j y y' Ey Ey'. cbn [ra] in Ey, Ey'. rewrite nth_error_map in Ey, Ey'. rewrite nth_upd in Ey' by exact Li.
      destruct (Nat.eqb_spec j i) as [->|N].
      - rewrite E in Ey. cbn in Ey, Ey'. injection Ey as <-. injection Ey' as <-. exact S.
      - rewrite Ey in Ey'. injection Ey' as <-. apply syncok_refl.
    Qed.

    Lemma nr_none h : NoRetryH h -> forall (s : rs L Q') l, In (s, RRetry L Q' l) h -> False.
    Proof. intros N s l I. exact (N s l I). Qed.

    Definition RetryMatch (z : zs) (e : zev) (h : list (rs L Q' * rev L Q')) : Prop :=
      forall s l, In (s, RRetry L Q' l) h -> s = abs z /\ e = ZERetry l.

    Lemma rm_nr z e h : NoRetryH h -> RetryMatch z e h.
    Proof. intros N s l I. destruct (N s l I). Qed.

    Lemma rm_one z e s e' : (forall l, e' = RRetry L Q' l -> s = abs z /\ e = ZERetry l) -> RetryMatch z e [(s, e')].
    Proof. intros H s0 l [E|[]]. injection E as <- E. exact (H l E). Qed.

    Lemma rm_app z e h h' : RetryMatch z e h -> RetryMatch z e h' -> RetryMatch z e (h ++ h').
    Proof. intros M1 M2 s l I. apply in_app_or in I as [I|I]; [exact (M1 s l I)|exact (M2 s l I)]. Qed.

    Lemma cst_fresh l kd : babs (zfresh l kd) = At l kd SQueued false.
    Proof. reflexivity. Qed.

    Theorem zsim_step z e z' : ZInv z -> ZStep z e z' -> exists h, RStarN (abs z) h (abs z') /\ RetryMatch z e h.
    Proof.
      intros I St. destruct I as (Ln & Ok & Fi & Cs & Cc).
      destruct St as [c n a k q|c n a k Id Lc|c n a k l Id Ll|c n a k i x r s' E Cu F0 Er Sw
                     |c n a k i x r k0 s' E Cu F0 Er Sa|c n a k i x e s' E B Sb Eg|c n a k i x q s' E Sr Eg
                     |c n a k i x E Cu]; cbn [zc zn za zk] in *.
      - eexists. split; [exact (rstar_one _ _ _ _ _ (SFront _ _ c (map babs a) k q))|].
        apply rm_one. intros l D. discriminate D.
      - assert (F : RStep L Q' (abs (ZS c n a k)) (RFirst L Q' n) (abs (ZS c (S n) (a ++ [zfresh n AFirst]) k))).
        { unfold abs. cbn [zc za zk]. rewrite map_app. cbn [map]. rewrite cst_fresh. apply SFirst; [exact Lc|].
          intros y Iy. apply in_map_iff in Iy as (x & <- & Ix). destruct (Ok x Ix) as (Lx & _). cbn. lia. }
        eexists. split; [exact (rstar_one _ _ _ _ _ F)|]. apply rm_one. intros l D. discriminate D.
      - assert (F : RStep L Q' (abs (ZS c n a k)) (RRetry L Q' l) (abs (ZS c n (a ++ [zfresh l ARetry]) k))).
        { unfold abs. cbn [zc za zk]. rewrite map_app. cbn [map]. rewrite cst_fresh. apply SRetry.
          destruct (Fi l Ll) as (x & Ix & Ex). exists (babs x). split; [apply in_map, Ix|exact Ex]. }
        eexists. split; [exact (rstar_one _ _ _ _ _ F)|]. apply rm_one. intros l0 D. injection D as <-. split; reflexivity.
      - destruct (stp_write _ _ _ Sw) as (Ef & Eg & Fc & Fc' & _ & _ & Eb).
        destruct (Ok x (nth_error_In _ _ E)) as (_ & Xe & _).
        assert (G0 : got (z_s x) = []) by (pose proof (got_le_fwds _ _ Xe) as Lg; rewrite F0 in Lg; destruct (got (z_s x)); [reflexivity|cbn in Lg; lia]).
        destruct (sync_one c k a i x (zmove x s') E) as (h & Ph & Nh).
        { apply syncok_babs; try reflexivity; [cbn; rewrite Eb; auto|cbn; exact Eg|].
          unfold cst. cbn [zmove z_s z_cur]. rewrite Eg, G0, Ef, F0, Fc, Cu. cbn. destruct (Nat.leb _ _); right; exact I. }
        exists h. split; [exact Ph|exact (rm_nr _ _ _ Nh)].
      - destruct (stp_abort _ _ _ _ Sa) as (Ef & Eg & Fc & Fc' & Eb).
        destruct (Ok x (nth_error_In _ _ E)) as (_ & Xe & _).
        assert (G0 : got (z_s x) = []) by (pose proof (got_le_fwds _ _ Xe) as Lg; rewrite F0 in Lg; destruct (got (z_s x)); [reflexivity|cbn in Lg; lia]).
        destruct (sync_one c k a i x (zmove x s') E) as (h & Ph & Nh).
        { apply syncok_babs; try reflexivity; [cbn; rewrite Eb; auto|cbn; exact Eg|].
          unfold cst. cbn [zmove z_s z_cur]. rewrite Eg, G0, Ef, F0, Fc, Fc', Cu. cbn. right. exact I. }
        exists h. split; [exact Ph|exact (rm_nr _ _ _ Nh)].
      - destruct (stp_bev _ _ _ Sb B) as (Ef & Efc & Et & Ld & Eb).
        destruct (sync_one c k a i x (zmove x s') E) as (h & Ph & Nh).
        { apply syncok_babs; try reflexivity; [cbn; exact Eb|cbn; exact Eg|].
          unfold cst. cbn [zmove z_s z_cur]. rewrite Eg, Ef, Efc, Et.
          destruct (Nat.ltb _ _); [apply adv_refl|]. destruct (fwds (z_s x)) as [|w r]; [apply adv_refl|].
          destruct (Nat.leb_spec (length (wb w)) (dlv (z_s x))), (Nat.leb_spec (length (wb w)) (dlv s')); try apply adv_refl; [lia|].
          right. exact I. }
        exists h. split; [exact Ph|exact (rm_nr _ _ _ Nh)].
      - destruct (stp_commit _ _ _ Sr Eg) as (Ef & Ed & Bc).
        destruct (Ok x (nth_error_In _ _ E)) as (_ & Xe & L1 & _).
        pose proof (XStep _ _ _ _ _ _ _ _ _ _ Xe Sr) as Xe'.
        pose proof (got_le_fwds _ _ Xe') as Lg. rewrite Ef, Eg, length_app in Lg. cbn in Lg.
        assert (G0 : got (z_s x) = []) by (destruct (got (z_s x)); [reflexivity|cbn in Lg; lia]).
        destruct (fwds (z_s x)) as [|w [|w' r]] eqn:Fx; cbn [length] in Lg, L1; try lia.
        assert (Dl : length (wb w) <= dlv (z_s x)).
        { pose proof (committed_delivered _ _ _ _ wb view R P mr Hf Hs s' 0 (exec_reach _ _ _ _ _ _ _ _ Xe')) as D.
          rewrite Eg, G0 in D. specialize (D ltac:(cbn; lia)). rewrite Ef in D; try rewrite Fx in D; rewrite Ed in D. cbn in D. rewrite app_nil_r in D. exact D. }
        assert (Cx : cst x = SDelivered).
        { unfold cst. rewrite G0, Fx. cbn. destruct (Nat.leb_spec (length (wb w)) (dlv (z_s x))); [reflexivity|lia]. }
        assert (Bk : RStep L Q' (abs (ZS c n a k)) (RBack L Q' i q)
                       (RS _ _ c (upd (map babs a) i (At (z_lid x) (z_kind x) SCommitted false)) (k ++ [(i, q)]))).
        { replace (At (z_lid x) (z_kind x) SCommitted false) with (At (a_lid (babs x)) (a_kind (babs x)) SCommitted false) by reflexivity.
          apply SBack; [rewrite nth_error_map, E; reflexivity|exact Cx|exact Bc]. }
        assert (Li : i < length a) by exact (nth_some_lt _ _ _ E).
        assert (S2 : exists h, RStarN (RS _ _ c (upd (map babs a) i (At (z_lid x) (z_kind x) SCommitted false)) (k ++ [(i, q)])) h
                                      (abs (ZS c n (upd a i (zmove x s')) (k ++ [(i, q)]))) /\ NoRetryH h).
        { apply es_sync. split; [reflexivity|]. split; [reflexivity|].
          split; [cbn [ra abs za]; rewrite length_map, !upd_length, length_map by (rewrite ?length_map; exact Li); reflexivity|].
          intros j y y' Ey Ey'. cbn [ra abs za] in Ey, Ey'. rewrite nth_error_map in Ey'.
          rewrite nth_upd in Ey by (rewrite length_map; exact Li). rewrite nth_upd in Ey' by exact Li.
          destruct (Nat.eqb_spec j i) as [->|N].
          - injection Ey as <-. cbn in Ey'. injection Ey' as <-. unfold SyncOK, babs. cbn [a_lid a_kind a_rcl a_st zmove z_lid z_kind z_s].
            split; [reflexivity|]. split; [reflexivity|]. split; [intros D; discriminate D|].
            assert (C' : cst (zmove x s') = SCommitted) by (apply cst_committed; cbn; rewrite Eg, G0; cbn; lia).
            rewrite C'. split; [apply adv_refl|auto].
          - rewrite nth_error_map in Ey. rewrite Ey in Ey'. injection Ey' as <-. apply syncok_refl. }
        destruct S2 as (h2 & P2 & N2). exists ([(abs (ZS c n a k), RBack L Q' i q)] ++ h2). split.
        + exact (rstar_trans _ _ _ _ _ _ _ (rstar_one _ _ _ _ _ Bk) P2).
        + apply rm_app; [apply rm_one; intros l D; discriminate D|exact (rm_nr _ _ _ N2)].
      - destruct (sync_one c k a i x (zend x) E) as (h & Ph & Nh).
        { apply syncok_babs; try reflexivity; [cbn; auto|].
          unfold cst. cbn [zend z_s z_cur]. rewrite Cu.
          destruct (Nat.ltb _ _); [apply adv_refl|]. destruct (fwds (z_s x)); [|apply adv_refl].
          destruct (fcl (z_s x)); [apply adv_refl|right; exact I]. }
        exists h. split; [exact Ph|exact (rm_nr _ _ _ Nh)].
    Qed.

    (** ES55: every concrete run is matched by a run of the identity model; concrete retries become abstract retries. *)
    Theorem es_z_rrun z h : ZRun z h -> exists ha, RRun L Q' (abs z) ha /\
      forall s l, In (s, RRetry L Q' l) ha -> exists z0, In (z0, ZERetry l) h /\ s = abs z0.
    Proof.
      induction 1 as [|z z' h e Zr IH St].
      - exists []. split; [exact (RR0 _ _)|intros s l []].
      - destruct IH as (ha & Ra & Rm). destruct (zsim_step z e z' (es_zinv _ _ Zr) St) as (h' & P' & M').
        exists (ha ++ h'). split; [exact (rrun_ext _ _ _ _ _ _ Ra P')|].
        intros s l I. apply in_app_or in I as [I|I].
        + destruct (Rm s l I) as (z0 & I0 & ->). exists z0. split; [apply in_or_app; left; exact I0|reflexivity].
        + destruct (M' s l I) as (-> & ->). exists z. split; [apply in_or_app; right; left; reflexivity|reflexivity].
    Qed.

    Corollary es_z_auth z h Pol : ZRun z h -> ZAuth Pol h -> exists ha, RRun L Q' (abs z) ha /\ Authorized L Q' Pol ha.
    Proof.
      intros Zr Au. destruct (es_z_rrun z h Zr) as (ha & Ra & Rm). exists ha. split; [exact Ra|].
      intros s l I. destruct (Rm s l I) as (z0 & I0 & ->). exact (Au z0 l I0).
    Qed.

    (** *** ES57: attempt-level properties, derived from the connections *)
    Lemma attempt_commit z h c i q : ZRun z h -> nth_error (zk z) c = Some (i, q) ->
      exists x r, nth_error (za z) i = Some x /\ nth_error (zc z) (z_lid x) = Some r /\
        fwds (z_s x) = [fwd r] /\ got (z_s x) = [q] /\ R q (view (fwd r)).
    Proof.
      intros Zr E. destruct (es_zinv _ _ Zr) as (_ & Ok & _ & Cs & _). destruct (Cs c i q E) as (x & Ex & Gx).
      destruct (Ok x (nth_error_In _ _ Ex)) as (_ & Xe & L1 & Sw).
      pose proof (got_le_fwds _ _ Xe) as Lg. rewrite Gx in Lg. cbn in Lg.
      destruct (fwds (z_s x)) as [|w [|w' r']] eqn:Fx; cbn [length] in Lg, L1; try lia.
      destruct (Sw w (or_introl eq_refl)) as (r & Er & ->). exists x, r. split; [exact Ex|]. split; [exact Er|].
      split; [exact Fx|]. split; [exact Gx|].
      destruct (trace_safe _ _ _ _ wb view R P mr Hf Hs _ (exec_reach _ _ _ _ _ _ _ _ Xe)) as (_ & (kk & Lk & F2) & _).
      rewrite Gx, Fx in F2. rewrite Fx in Lk. cbn in Lk, F2. destruct kk as [|[|kk]]; cbn in F2; [inversion F2| |lia].
      inversion F2. assumption.
    Qed.

    Theorem es_z_attempt_level z h : ZRun z h ->
      (forall c i q, nth_error (zk z) c = Some (i, q) -> exists x r, nth_error (za z) i = Some x /\
         nth_error (zc z) (z_lid x) = Some r /\ fwds (z_s x) = [fwd r] /\ got (z_s x) = [q] /\ R q (view (fwd r))) /\
      (forall x, In x (za z) -> Ex (z_s x :: z_t x) /\ length (got (z_s x)) <= length (fwds (z_s x)) <= 1 /\
         forall w, In w (fwds (z_s x)) -> exists r, nth_error (zc z) (z_lid x) = Some r /\ w = fwd r) /\
      RInv L Q' (abs z) /\ AttemptAMO L Q' (abs z).
    Proof.
      intros Zr. split; [intros c i q E; exact (attempt_commit z h c i q Zr E)|].
      split.
      - intros x Ix. destruct (es_zinv _ _ Zr) as (_ & Ok & _). destruct (Ok x Ix) as (_ & Xe & L1 & Sw).
        split; [exact Xe|]. split; [split; [exact (got_le_fwds _ _ Xe)|exact L1]|exact Sw].
      - destruct (es_z_rrun z h Zr) as (ha & Ra & _). split; [exact (es_r_inv _ _ _ _ Ra)|exact (es_attempt_amo _ _ _ _ Ra)].
    Qed.

    (** *** ES58: abstract boundary consistency on concrete executions *)
    Theorem es_z_boundaryok z h : ZRun z h -> BoundaryOK L Q' (fun q p => R q (view (fwd p))) (abs z).
    Proof.
      intros Zr c i q y E Ey. cbn [abs rk ra rc] in E, Ey |- *. destruct (attempt_commit z h c i q Zr E) as (x & r & Ex & Er & _ & _ & Rq).
      rewrite nth_error_map, Ex in Ey. cbn in Ey. injection Ey as <-. exists r. split; [exact Er|exact Rq].
    Qed.

    Section SD.
      Variable me : list A -> nat.
      Hypothesis Hmf : MsgFaithful A W Q' wb P mr me.
      Hypothesis Hne : forall w, P w -> wb w <> [].

      (** SD's boundary integrity of an attempt's connection: [HopSI] and [Exclusive] of its hop. *)
      Definition ZHop (x : zat) : hop nat := h1hop A W Q' wb me (z_s x :: z_t x) (z_s x).
      Definition SDBoundary (x : zat) : Prop := HopSI (ZHop x) /\ Exclusive (hr (ZHop x)).

      Theorem es_z_sd_boundary z h : ZRun z h -> forall x, In x (za z) -> SDBoundary x.
      Proof.
        intros Zr x Ix. destruct (es_zinv _ _ Zr) as (_ & Ok & _). destruct (Ok x Ix) as (_ & Xe & _).
        split; [exact (exec_hop_si _ _ _ _ wb view R P mr Hf Hs me Hmf _ _ Xe)|exact (exec_hop_excl _ _ _ _ wb view R P mr Hf Hs me Hmf _ _ Hne Xe)].
      Qed.

      (** ES58: under the whole reader contract both hold; each comes from its own part of it. *)
      Theorem es58_both z h : ZRun z h ->
        (forall x, In x (za z) -> SDBoundary x) /\ BoundaryOK L Q' (fun q p => R q (view (fwd p))) (abs z).
      Proof. intros Zr. split; [exact (es_z_sd_boundary z h Zr)|exact (es_z_boundaryok z h Zr)]. Qed.
    End SD.

    (** *** ES59: SafeRetry on concrete executions *)
    Definition ZLogicalAMO (z : zs) : Prop :=
      forall c c' i i' q q' x x', nth_error (zk z) c = Some (i, q) -> nth_error (zk z) c' = Some (i', q') ->
        nth_error (za z) i = Some x -> nth_error (za z) i' = Some x' -> z_lid x = z_lid x' -> c = c'.

    Lemma zlogical_iff z : ZLogicalAMO z <-> LogicalAMO L Q' (abs z).
    Proof.
      split.
      - intros H c c' i i' q q' y y' E E' Ey Ey' El. cbn [abs ra rk] in *. rewrite nth_error_map in Ey, Ey'.
        destruct (nth_error (za z) i) as [x|] eqn:Ex; [|discriminate Ey]. destruct (nth_error (za z) i') as [x'|] eqn:Ex'; [|discriminate Ey'].
        injection Ey as <-. injection Ey' as <-. exact (H c c' i i' q q' x x' E E' Ex Ex' El).
      - intros H c c' i i' q q' x x' E E' Ex Ex' El. apply (H c c' i i' q q' (babs x) (babs x') E E'); cbn [abs ra];
          [rewrite nth_error_map, Ex; reflexivity|rewrite nth_error_map, Ex'; reflexivity|exact El].
    Qed.

    Theorem es_z_safe z h : ZRun z h -> ZAuth SafeRetry h -> ZLogicalAMO z.
    Proof.
      intros Zr Au. destruct (es_z_auth z h SafeRetry Zr Au) as (ha & Ra & Aa). apply zlogical_iff.
      exact (es_safe_logical_amo _ _ _ _ Ra Aa).
    Qed.

    Theorem es_z_noretry z h : ZRun z h -> (forall z0 l, ~ In (z0, ZERetry l) h) -> ZLogicalAMO z.
    Proof.
      intros Zr N. destruct (es_z_auth z h NoRetry Zr (fun z0 l I => N z0 l I)) as (ha & Ra & Aa). apply zlogical_iff.
      exact (proj1 (proj2 (proj2 (es_noretry _ _ _ _ Ra Aa)))).
    Qed.
  End Contract.

  (** ** ES56 for this model: which abstract runs are realized *)
  Definition CurUnique (z : zs) : Prop :=
    forall i j x y, nth_error (za z) i = Some x -> nth_error (za z) j = Some y -> z_cur x = true -> z_cur y = true -> i = j.

  Lemma curunique_step z e z' : CurUnique z -> ZStep z e z' -> CurUnique z'.
  Proof.
    intros U St. destruct St as [c n a k q|c n a k Id Ln|c n a k l Id Ll|c n a k i x r s' E Cu F0 Er Sw
                                |c n a k i x r k0 s' E Cu F0 Er Sa|c n a k i x e s' E B Sb Eg|c n a k i x q s' E Sr Eg
                                |c n a k i x E Cu]; unfold CurUnique in *; cbn [za] in *; try exact U.
    1,2: intros i j y y' Ey Ey' C C'; apply nth_app_inv in Ey as [Ey|(-> & ->)]; apply nth_app_inv in Ey' as [Ey'|(-> & ->)];
         [exact (U i j y y' Ey Ey' C C')|rewrite (Id y (nth_error_In _ _ Ey)) in C; discriminate C
         |rewrite (Id y' (nth_error_In _ _ Ey')) in C'; discriminate C'|reflexivity].
    all: intros i0 j y y' Ey Ey' C C'; assert (Li : i < length a) by exact (nth_some_lt _ _ _ E);
         rewrite nth_upd in Ey, Ey' by exact Li;
         destruct (Nat.eqb_spec i0 i) as [->|N]; destruct (Nat.eqb_spec j i) as [->|N']; try reflexivity;
         [injection Ey as <-; cbn [z_cur zmove zend] in C|injection Ey' as <-; cbn [z_cur zmove zend] in C'|];
         first [discriminate C|discriminate C'|eapply U; eassumption].
  Qed.

  Lemma es_z_curunique z h : ZRun z h -> CurUnique z.
  Proof.
    induction 1 as [|z z' h e Zr IH St]; [intros i j x y E; destruct i; discriminate E|exact (curunique_step _ _ _ IH St)].
  Qed.

  Lemma cst_queued x : cst x = SQueued -> z_cur x = true.
  Proof.
    unfold cst. destruct (Nat.ltb _ _); [discriminate|]. destruct (fwds (z_s x)); [|destruct (Nat.leb _ _); discriminate].
    destruct (fcl (z_s x)); [discriminate|]. destruct (z_cur x); [reflexivity|discriminate].
  Qed.

  (** Necessary condition for an abstract state to be an image: at most one queued attempt. *)
  Theorem es_z_one_queued z h : ZRun z h -> forall i j y y', nth_error (ra _ _ (abs z)) i = Some y ->
    nth_error (ra _ _ (abs z)) j = Some y' -> a_st y = SQueued -> a_st y' = SQueued -> i = j.
  Proof.
    intros Zr i j y y' Ey Ey' Q1 Q2. cbn [abs ra] in Ey, Ey'. rewrite nth_error_map in Ey, Ey'.
    destruct (nth_error (za z) i) as [x|] eqn:Ex; [|discriminate Ey]. destruct (nth_error (za z) j) as [x'|] eqn:Ex'; [|discriminate Ey'].
    injection Ey as <-. injection Ey' as <-. cbn in Q1, Q2.
    exact (es_z_curunique z h Zr i j x x' Ex Ex' (cst_queued x Q1) (cst_queued x' Q2)).
  Qed.

  (** ** What the front end observes of an attempt, and what it does not *)
  (** Its own connection's write side, the delivery count, whether the back end closed: not what the back end committed. *)
  Definition ZObs (x : zat) := (z_lid x, z_kind x, z_cur x, fwds (z_s x), tl (z_s x), fcl (z_s x), dlv (z_s x), bcl (z_s x)).

End Conc.
