(** * SD-II-R-IV (R76–R91): per-instance relay and the fixed core observation

    The review of #755 asked for three changes to the two-hop candidate
    [RHop3]:

    - F166: a record must refer to something that exists.  A forwarding
      record naming a client connection or request that is not there, a
      proxy-originated request that is not there, or one upstream request
      recorded both as the proxy's own and as forwarded, is an ill-formed
      observation ([WF4], conjuncts on references).
    - F169, R87–R91: the relay record names, response by response, which
      upstream response instance the proxy wrote as which client response
      ([fr] : client request, its m-th response, upstream request, its
      n-th response).  The count equality of [RHop3.Cons3] is replaced by:
      no merge, no duplicate, order kept, and no silent drop.  An upstream
      response of a relayed request that is not relayed is allowed only
      when the proxy itself asked for it ([pexp]: it added the expectation,
      RFC 9110 §15.2) and the response is a 100.  The statuses are the
      proxy's own record [ust]; an unknown status is missing evidence.
    - R82–R86: the interpretation domain is fixed ([cview]) instead of a
      parameter the caller may coarsen ([RHop3Ex.coarse_safe]).  Every
      component is optional; a missing one makes the observation
      incomplete, so it can give a gap, never a safe verdict
      ([core_safe_full]).

    [Proc] and [wof] are those of [RHop3]. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes RHccI.
From FvHttp Require RHop3 HFUri.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Section Hop4.
  Context {V : Type} (ok1 ok2 fwdok : V -> V -> Prop) (full : V -> Prop).

  Notation wof := (@RHop3.wof V).
  Notation Proc := (@RHop3.Proc V).

  Record hop4 := Hop4 {
    cs : list (@iobs V * list cobs); up : @iobs V; ux : list cobs;
    fq : list ((nat * nat) * nat); fo : list nat;
    fr : list ((nat * nat) * nat * (nat * nat)); fl : list (nat * nat);
    pexp : list nat; ust : list ((nat * nat) * nat);
    fqc : bool; frc : bool; fe : list (nat * nat) }.

  (** The responses the proxy wrote on client connection [c] for request
      [i], and those it took upstream for request [k]. *)
  Definition cinst (e : hop4) (c i : nat) : list span :=
    match nth_error (cs e) c with Some (o, _) => inst_at (ig o) i | None => [] end.
  Definition uinst (e : hop4) (k : nat) : list span := recs_at (ic (up e)) k.

  Definition RefA (e : hop4) (a : nat * nat) : Prop :=
    fst a < length (cs e) /\ forall o xs w, nth_error (cs e) (fst a) = Some (o, xs) -> iw o = Some w -> snd a < length w.
  Definition RefK (e : hop4) (k : nat) : Prop := forall w, iw (up e) = Some w -> k < length w.

  (** F171: when may a missing relay be judged?  Only once the transaction
      can no longer receive it: a later instance of the same upstream
      request was relayed to it (the proxy skipped this one), the proxy
      recorded that it ended the transaction ([fe]: it closed the client
      connection or gave up the exchange), or it already wrote a response
      for a later request on that client connection (it moved on).  Before
      that, an upstream response not yet relayed is a normal prefix. *)
  Definition Ended (e : hop4) (a : nat * nat) (k n' : nat) : Prop :=
    (exists m n'', In (a, m, (k, n'')) (fr e) /\ n' < n'') \/ In a (fe e) \/
    (exists i', snd a < i' /\ cinst e (fst a) i' <> []).

  Definition WF4 (e : hop4) : Prop :=
    (forall c o xs, nth_error (cs e) c = Some (o, xs) -> XObsWF o xs) /\ XObsWF (up e) (ux e) /\
    (fqc e = true -> forall k, k < length (wof (up e)) -> In k (fo e) \/ exists a, In (a, k) (fq e)) /\
    (frc e = true -> forall c i m, m < length (cinst e c i) -> (exists s, In ((c, i), m, s) (fr e)) \/ In (c, i) (fl e)) /\
    (forall a k, In (a, k) (fq e) -> RefA e a /\ RefK e k) /\
    (forall k, In k (fo e) -> RefK e k /\ forall a, ~ In (a, k) (fq e)) /\
    (forall a m k n, In (a, m, (k, n)) (fr e) -> RefA e a /\ m < length (cinst e (fst a) (snd a)) /\ n < length (uinst e k)) /\
    (forall a, In a (fl e) -> RefA e a) /\
    (forall k, In k (pexp e) -> RefK e k) /\
    (forall k n st, In ((k, n), st) (ust e) -> n < length (uinst e k)) /\
    (forall x s1 s2, In (x, s1) (ust e) -> In (x, s2) (ust e) -> s1 = s2) /\
    (forall a, In a (fe e) -> RefA e a).

  Definition cval (e : hop4) (c i : nat) : option V :=
    match nth_error (cs e) c with Some (o, _) => option_map snd (nth_error (wof o) i) | None => None end.
  Definition pval (e : hop4) (k : nat) : option V := option_map snd (nth_error (wof (up e)) k).

  Definition Cons4 (e : hop4) : Prop :=
    (forall c o xs, nth_error (cs e) c = Some (o, xs) -> HCCIx ok1 o xs) /\ HCCIx ok2 (up e) (ux e) /\
    (forall c i k v v', In ((c, i), k) (fq e) -> cval e c i = Some v -> pval e k = Some v' -> fwdok v v') /\
    (fqc e = true -> forall a m k n, In (a, m, (k, n)) (fr e) -> In (a, k) (fq e)) /\
    (forall a m s s', In (a, m, s) (fr e) -> In (a, m, s') (fr e) -> s = s') /\
    (forall a m m' s, In (a, m, s) (fr e) -> In (a, m', s) (fr e) -> m = m') /\
    (forall a m m' k n k' n', In (a, m, (k, n)) (fr e) -> In (a, m', (k', n')) (fr e) -> m < m' -> k < k' \/ (k = k' /\ n < n')) /\
    (frc e = true -> forall a m k n, In (a, m, (k, n)) (fr e) -> forall n', n' < length (uinst e k) -> Ended e a k n' ->
       (exists m', In (a, m', (k, n')) (fr e)) \/ (In k (pexp e) /\ forall st, In ((k, n'), st) (ust e) -> st = 100)) /\
    (forall a m s, In (a, m, s) (fr e) -> ~ In a (fl e)) /\
    (forall a m k n sp v, In (a, m, (k, n)) (fr e) -> nth_error (wof (up e)) k = Some (sp, v) -> Proc (up e) k sp).

  Definition Views (o : @iobs V) : Prop :=
    (forall x, In x (wof o) -> full (snd x)) /\ (forall x, In x (ir o) -> full (snd x)).

  Definition Complete4 (e : hop4) : Prop :=
    (forall c o xs, nth_error (cs e) c = Some (o, xs) -> (exists w, iw o = Some w) /\ Views o) /\
    (exists w, iw (up e) = Some w) /\ Views (up e) /\ fqc e = true /\ frc e = true /\
    (forall a m k n n', In (a, m, (k, n)) (fr e) -> n' < length (uinst e k) ->
       (exists m', In (a, m', (k, n')) (fr e)) \/ exists st, In ((k, n'), st) (ust e)).

  Definition Safe4 e : Prop := WF4 e /\ Complete4 e /\ Cons4 e.
  Definition Viol4 e : Prop := WF4 e /\ ~ Cons4 e.
  Definition Gap4 e : Prop := WF4 e /\ ~ Complete4 e /\ Cons4 e.
  Definition Ill4 e : Prop := ~ WF4 e.

  Theorem verdicts4_disjoint e :
    ~ (Safe4 e /\ Viol4 e) /\ ~ (Safe4 e /\ Gap4 e) /\ ~ (Viol4 e /\ Gap4 e) /\ ~ (Ill4 e /\ (Safe4 e \/ Viol4 e \/ Gap4 e)).
  Proof.
    split; [intros ((_ & _ & C) & (_ & N)); exact (N C)|].
    split; [intros ((_ & K & _) & (_ & N & _)); exact (N K)|].
    split; [intros ((_ & N) & (_ & _ & C)); exact (N C)|].
    intros (I & [(W & _)|[(W & _)|(W & _)]]); exact (I W).
  Qed.

  (** A safe verdict needs every view complete: the interpretation cannot
      be coarsened away (R82–R86). *)
  Theorem core_safe_full e : Safe4 e -> Views (up e) /\ forall c o xs, nth_error (cs e) c = Some (o, xs) -> Views o.
  Proof. intros (_ & (Cc & _ & Vu & _) & _). split; [exact Vu|]. intros c o xs N. exact (proj2 (Cc c o xs N)). Qed.

  (** ** The end-to-end guarantee, per response instance *)
  Theorem e2e4 e : WF4 e -> Cons4 e -> forall c i m k n o xs s,
    In ((c, i), m, (k, n)) (fr e) -> nth_error (cs e) c = Some (o, xs) -> nth_error (recs_at (ic o) i) m = Some s ->
    nth_error (inst_at (ig o) i) m = Some s /\
    exists s', nth_error (uinst e k) n = Some s' /\ In (s', Some k) (ig (up e)) /\ (fqc e = true -> In ((c, i), k) (fq e)) /\
      (forall sp v, nth_error (wof (up e)) k = Some (sp, v) -> Proc (up e) k sp).
  Proof.
    intros (_ & _ & _ & _ & _ & _ & Rf & _) (Cc & Cu & _ & Rq & _ & _ & _ & _ & _ & Rp) c i m k n o xs s I Nc N.
    split; [exact (RHop3.hccix_recs ok1 o xs i m s (Cc c o xs Nc) N)|].
    destruct (Rf _ _ _ _ I) as (_ & _ & L).
    destruct (nth_error (uinst e k) n) as [s'|] eqn:Ns; [|apply nth_error_None in Ns; lia].
    exists s'. split; [reflexivity|]. split; [exact (RHop3.nth_in_inst _ _ _ _ (RHop3.hccix_recs ok2 _ _ k n s' Cu Ns))|].
    split; [intros Q; exact (Rq Q _ _ _ _ I)|]. intros sp v Nw. exact (Rp _ _ _ _ sp v I Nw).
  Qed.

  (** With the upstream writer known, the source request was written and
      processed.  As in [RHop3.e2e3_proc], what is derived stops at
      positions: that the octets of the client's response carry those of
      the upstream instance is the record [fr] itself (IV's obligation). *)
  Theorem e2e4_proc e w : WF4 e -> Cons4 e -> iw (up e) = Some w -> forall c i m k n o xs s,
    In ((c, i), m, (k, n)) (fr e) -> nth_error (cs e) c = Some (o, xs) -> nth_error (recs_at (ic o) i) m = Some s ->
    exists s' sp v, nth_error (uinst e k) n = Some s' /\ In (s', Some k) (ig (up e)) /\ nth_error w k = Some (sp, v) /\ Proc (up e) k sp.
  Proof.
    intros W C Ew c i m k n o xs s I Nc N.
    destruct (e2e4 e W C c i m k n o xs s I Nc N) as (_ & s' & Ns & G & _ & P).
    destruct C as (_ & Cu & _).
    destruct (RHop3.hccix_written ok2 _ _ w k n s' Cu Ew Ns) as (sp & v & Nw).
    exists s', sp, v. split; [exact Ns|]. split; [exact G|]. split; [exact Nw|].
    apply (P sp v). unfold RHop3.wof. rewrite Ew. exact Nw.
  Qed.

  (** ** Determinate conflicts *)
  Theorem relay_merge e a m s s' : WF4 e -> In (a, m, s) (fr e) -> In (a, m, s') (fr e) -> s <> s' -> Viol4 e.
  Proof. intros W I I' N. split; [exact W|]. intros (_ & _ & _ & _ & U & _). exact (N (U _ _ _ _ I I')). Qed.

  (** F170: a silent drop is a violation only on a relay record claimed
      complete, and (F171) only once the transaction has ended. *)
  Theorem relay_drop e a m k n n' : WF4 e -> frc e = true -> In (a, m, (k, n)) (fr e) -> n' < length (uinst e k) -> Ended e a k n' ->
    (forall m', ~ In (a, m', (k, n')) (fr e)) -> (~ In k (pexp e) \/ exists st, In ((k, n'), st) (ust e) /\ st <> 100) -> Viol4 e.
  Proof.
    intros W Q I L En N D. split; [exact W|]. intros (_ & _ & _ & _ & _ & _ & _ & Dr & _).
    destruct (Dr Q _ _ _ _ I n' L En) as [(m' & I')|(P & S)]; [exact (N m' I')|].
    destruct D as [D|(st & Is & Ns)]; [exact (D P)|exact (Ns (S st Is))].
  Qed.

  Theorem relay_unforwarded4 e a m k n : WF4 e -> fqc e = true -> In (a, m, (k, n)) (fr e) -> ~ In (a, k) (fq e) -> Viol4 e.
  Proof. intros W Q I N. split; [exact W|]. intros (_ & _ & _ & Rq & _). exact (N (Rq Q _ _ _ _ I)). Qed.

  (** ** F166: dangling references are ill-formed *)
  Theorem fq_dangling_conn e c i k : In ((c, i), k) (fq e) -> length (cs e) <= c -> Ill4 e.
  Proof. intros I L (_ & _ & _ & _ & Fq & _). destruct (Fq _ _ I) as ((Lc & _) & _). cbn in Lc. lia. Qed.

  Theorem fq_dangling_req e c i k o xs w : In ((c, i), k) (fq e) -> nth_error (cs e) c = Some (o, xs) -> iw o = Some w ->
    length w <= i -> Ill4 e.
  Proof. intros I N Ew L (_ & _ & _ & _ & Fq & _). destruct (Fq _ _ I) as ((_ & Li) & _). specialize (Li o xs w N Ew). cbn in Li. lia. Qed.

  Theorem fq_dangling_up e a k w : In (a, k) (fq e) -> iw (up e) = Some w -> length w <= k -> Ill4 e.
  Proof. intros I Ew L (_ & _ & _ & _ & Fq & _). destruct (Fq _ _ I) as (_ & Lk). specialize (Lk w Ew). lia. Qed.

  Theorem fo_dangling e k w : In k (fo e) -> iw (up e) = Some w -> length w <= k -> Ill4 e.
  Proof. intros I Ew L (_ & _ & _ & _ & _ & Fo & _). destruct (Fo _ I) as (Lk & _). specialize (Lk w Ew). lia. Qed.

  Theorem fo_and_fq e a k : In k (fo e) -> In (a, k) (fq e) -> Ill4 e.
  Proof. intros I J (_ & _ & _ & _ & _ & Fo & _). exact (proj2 (Fo _ I) a J). Qed.

  (** ** One connection is the special case *)
  Definition single4 (o : @iobs V) (xs : list cobs) : hop4 :=
    Hop4 [] o xs [] (seq 0 (length (wof o))) [] [] [] [] true true [].

  Lemma single4_wf o xs : WF4 (single4 o xs) <-> XObsWF o xs.
  Proof.
    split; [intros (_ & X & _); exact X|]. intros X.
    split; [intros [|c] ? ? N; discriminate N|split; [exact X|]].
    split; [intros _ k L; left; cbn in L |- *; apply in_seq; lia|].
    split; [intros _ c i m L; unfold cinst in L; destruct c; cbn in L; lia|].
    split; [intros a k []|].
    split; [intros k I; cbn in I; apply in_seq in I; split; [intros w Ew; cbn in Ew; unfold RHop3.wof in I; rewrite Ew in I; lia|intros a []]|].
    split; [intros a m k n []|split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros x s1 s2 []|intros a []]]]]].
  Qed.

  Lemma single4_cons o xs : Cons4 (single4 o xs) <-> HCCIx ok2 o xs.
  Proof.
    split; [intros (_ & C & _); exact C|]. intros C.
    split; [intros [|c] ? ? N; discriminate N|split; [exact C|]].
    split; [intros c i k v v' []|].
    split; [intros _ a m k n []|].
    split; [intros a m s s' []|split; [intros a m m' s []|split; [intros a m m' k n k' n' []|]]].
    split; [intros _ a m k n []|split; [intros a m s []|intros a m k n sp v []]].
  Qed.

  Lemma single4_complete o xs : Complete4 (single4 o xs) <-> (exists w, iw o = Some w) /\ Views o.
  Proof.
    split; [intros (_ & E & Vw & _); split; [exact E|exact Vw]|].
    intros (E & Vw). split; [intros [|c] ? ? N; discriminate N|split; [exact E|split; [exact Vw|split; [reflexivity|split; [reflexivity|]]]]].
    intros a m k n n' [].
  Qed.

  Theorem single4_verdicts o xs :
    (Safe4 (single4 o xs) <-> XSafe ok2 o xs /\ Views o) /\ (Viol4 (single4 o xs) <-> XViol ok2 o xs) /\
    (Ill4 (single4 o xs) <-> XIll o xs).
  Proof.
    split; [|split].
    - unfold Safe4, XSafe. rewrite single4_wf, single4_complete, single4_cons. tauto.
    - unfold Viol4, XViol. rewrite single4_wf, single4_cons. tauto.
    - unfold Ill4, XIll. rewrite single4_wf. tauto.
  Qed.
End Hop4.

(** ** R82–R86: the fixed core observation of an HTTP/1.1 request

    Each component's interpretation of a request: the method it applies,
    the target identity it selected (authority and path, whichever field
    or form it took them from), the names of the fields it sees in order,
    and where its content starts relative to the message start (the role
    division of PH-24).  [None]: the component did not record it. *)
Record cview := CV { cm : option bytes; ct : option bytes; cf : option (list bytes); cr : option nat }.

Definition agree {A} (r : A -> A -> Prop) (x y : option A) : Prop := forall a b, x = Some a -> y = Some b -> r a b.

(** On one connection the reader's interpretation must be the writer's. *)
Definition cok (a b : cview) : Prop :=
  agree eq (cm a) (cm b) /\ agree eq (ct a) (ct b) /\ agree eq (cf a) (cf b) /\ agree eq (cr a) (cr b).

Lemma cok_refl a : cok a a.
Proof. repeat split; intros x y E E'; rewrite E in E'; injection E' as <-; reflexivity. Qed.

(** A proxy forwarding a request keeps the method and the target identity,
    and the end-to-end fields; it may change the hop-by-hop and framing
    fields (RFC 9110 §7.6.1, RFC 9112 §6–§7), add [Via] (RFC 9110 §7.6.3)
    and its own [Expect] (RFC 9110 §15.2).  The content start moves with
    the header section and is not compared. *)
Definition hop_names : list bytes :=
  [HFUri.B "connection"; HFUri.B "keep-alive"; HFUri.B "proxy-connection"; HFUri.B "te"; HFUri.B "trailer"; HFUri.B "transfer-encoding"; HFUri.B "upgrade"; HFUri.B "content-length"; HFUri.B "via"; HFUri.B "expect"].

Definition e2e_names (l : list bytes) : list bytes := filter (fun x => negb (existsb (bytes_eqb x) hop_names)) l.

Definition fwdc (a b : cview) : Prop :=
  agree eq (cm a) (cm b) /\ agree eq (ct a) (ct b) /\ agree (fun x y => e2e_names x = e2e_names y) (cf a) (cf b).

Definition cfull (a : cview) : Prop := cm a <> None /\ ct a <> None /\ cf a <> None /\ cr a <> None.


Definition CSafe := Safe4 cok cok fwdc cfull.
Definition CViol := Viol4 cok cok fwdc.
Definition CGap := Gap4 cok cok fwdc cfull.
Definition CIll := @Ill4 cview.
