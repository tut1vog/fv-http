(** * SD-II-R-II (R31–R50): the common communication history on two hops

    A proxy reads requests on client connections [cs] (it is the reader
    there) and writes them on one upstream connection [up] (it is the
    writer there).  Besides what each component records on each connection
    ([RHccI.iobs]), the proxy records what it did as an intermediary:

    - [fq]: client request [(c, i)] forwarded as upstream request [k]
      (a request not listed was answered without forwarding: a cache hit,
      a local response, a rejection);
    - [fr]: the responses the proxy wrote for [(c, i)] relay the responses
      it took for upstream request [k].

    Both records are the proxy's own decisions, made under its HTTP duties
    as an intermediary (RFC 9110 §3.7, §7.6; RFC 9112 §9.3: the response
    to a forwarded request goes back to that request).  The relation
    [fwdok] between a client request and its forwarded form is fixed
    beforehand (for instance HF's [HFProxy.FwdReq], or a conversion).

    [HCC2]: one logical history per hop, every hop compatible, and the
    forwarding association holds on the histories.  Results:
    - [hcc2_local] (result B of the review): with the writers known, [HCC2]
      is exactly per-hop [HCCI] plus the forwarding association [FwdC]
      stated on the observations.  The existential adds nothing once the
      forwarding is observed.
    - [hcc2_e2e]: per-hop consistency upstream and the relay record give an
      end-to-end guarantee [E2E]: the responses a client request receives
      were written by the origin for the request forwarded from it.
      F-026 (each user served the previous user's response) is a failure
      of [E2E] while every client connection is consistent
      ([RHop2Ex.f026]).
    - Per-hop consistency alone does not give [HCC2] ([RHop2Ex.v2_swap]):
      the missing guarantee is the association of relayed responses with
      forwarded requests. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import RHccI.
Import ListNotations.

Section Hop2.
  Context {V : Type} (ok1 ok2 fwdok : V -> V -> Prop).

  Record hop2 := Hop2 { cs : list (@iobs V); up : @iobs V; fq : list ((nat * nat) * nat); fr : list ((nat * nat) * nat) }.

  Definition wof (o : @iobs V) : list (span * V) := match iw o with Some w => w | None => [] end.
  Definition cval (e : hop2) (c i : nat) : option V :=
    match nth_error (cs e) c with Some o => option_map snd (nth_error (wof o) i) | None => None end.
  Definition pval (e : hop2) (k : nat) : option V := option_map snd (nth_error (wof (up e)) k).

  (** The forwarding association on the observations. *)
  Definition FwdC (e : hop2) : Prop :=
    (forall c i k, In ((c, i), k) (fq e) -> exists v v', cval e c i = Some v /\ pval e k = Some v' /\ fwdok v v') /\
    (forall a b k, In (a, k) (fq e) -> In (b, k) (fq e) -> a = b) /\
    (forall k, k < length (wof (up e)) -> exists a, In (a, k) (fq e)) /\
    (forall a k, In (a, k) (fr e) -> In (a, k) (fq e)).

  Definition HCC2 (e : hop2) : Prop :=
    exists (Hs : nat -> list itx) (H2 : list itx),
      (forall c o, nth_error (cs e) c = Some o -> ValidI (Hs c) /\ CompatWI o (Hs c) /\ CompatRI ok1 o (Hs c)) /\
      ValidI H2 /\ CompatWI (up e) H2 /\ CompatRI ok2 (up e) H2 /\
      (forall c i k, In ((c, i), k) (fq e) -> exists o x y, nth_error (cs e) c = Some o /\ nth_error (Hs c) i = Some x /\ nth_error H2 k = Some y /\ fwdok (ival x) (ival y)) /\
      (forall a b k, In (a, k) (fq e) -> In (b, k) (fq e) -> a = b) /\
      (forall k, k < length H2 -> exists a, In (a, k) (fq e)) /\
      (forall a k, In (a, k) (fr e) -> In (a, k) (fq e)).

  (** Every hop's writer known, its observation well-formed and known. *)
  Definition Known2 (e : hop2) : Prop :=
    (forall c o, nth_error (cs e) c = Some o -> exists w, iw o = Some w /\ ObsWF o /\ Known o w) /\
    (exists w, iw (up e) = Some w /\ ObsWF (up e) /\ Known (up e) w).

  Lemma compat_val (o : @iobs V) w H i x : iw o = Some w -> CompatWI o H -> nth_error H i = Some x -> option_map snd (nth_error w i) = Some (ival x).
  Proof. intros Ew (W & _) N. destruct (W w Ew) as (Sp & Vl). rewrite (hw_nth w H Sp Vl i x N). reflexivity. Qed.

  Lemma compat_len (o : @iobs V) w H : iw o = Some w -> CompatWI o H -> length H = length w.
  Proof. intros Ew (W & _). destruct (W w Ew) as (Sp & _). rewrite <- (length_map isp H), <- Sp, length_map. reflexivity. Qed.

  Theorem hcc2_local e : Known2 e ->
    (HCC2 e <-> (forall c o, nth_error (cs e) c = Some o -> HCCI ok1 o) /\ HCCI ok2 (up e) /\ FwdC e).
  Proof.
    intros (Kc & (w2 & E2 & Wf2 & Kn2)). split.
    - intros (Hs & H2 & C & V2 & W2 & R2 & F1 & F2 & F3 & F4).
      split; [intros c o N; exists (Hs c); exact (C c o N)|]. split; [exists H2; auto|].
      split; [|split; [exact F2|split; [|exact F4]]].
      + intros c i k I. destruct (F1 c i k I) as (o & x & y & Nc & Nx & Ny & F). exists (ival x), (ival y).
        unfold cval, pval. rewrite Nc.
        destruct (Kc c o Nc) as (w & Ew & _ & _). destruct (C c o Nc) as (_ & Wc & _).
        unfold wof. rewrite Ew, E2. split; [exact (compat_val o w _ i x Ew Wc Nx)|split; [exact (compat_val _ w2 _ k y E2 W2 Ny)|exact F]].
      + intros k L. apply F3. unfold wof in L. rewrite E2 in L. rewrite (compat_len _ w2 H2 E2 W2). exact L.
    - intros (Sc & S2 & (F1 & F2 & F3 & F4)).
      exists (fun c => match nth_error (cs e) c with Some o => mkHI o (wof o) | None => [] end), (mkHI (up e) w2).
      destruct (hcci_mkHI ok2 (up e) w2 E2 Wf2 Kn2 S2) as (V2 & W2 & R2).
      split; [|split; [exact V2|split; [exact W2|split; [exact R2|split; [|split; [exact F2|split; [|exact F4]]]]]]].
      + intros c o N. rewrite N. destruct (Kc c o N) as (w & Ew & Wf & Kn). unfold wof. rewrite Ew.
        exact (hcci_mkHI ok1 o w Ew Wf Kn (Sc c o N)).
      + intros c i k I. destruct (F1 c i k I) as (v & v' & Cv & Pv & F). unfold cval in Cv. unfold pval in Pv.
        destruct (nth_error (cs e) c) as [o|] eqn:Nc; [|discriminate].
        destruct (nth_error (wof o) i) as [(s, v0)|] eqn:Ni; [|discriminate]. cbn in Cv. injection Cv as ->.
        unfold wof in Pv. rewrite E2 in Pv. destruct (nth_error w2 k) as [(s', v1)|] eqn:Nk; [|discriminate]. cbn in Pv. injection Pv as ->.
        exists o, (s, v, inst_at (ig o) i), (s', v', inst_at (ig (up e)) k).
        split; [reflexivity|split; [rewrite mkHI_nth, Ni; reflexivity|split; [rewrite mkHI_nth, Nk; reflexivity|exact F]]].
      + intros k L. rewrite mkHI_len in L. apply F3. unfold wof. rewrite E2. exact L.
  Qed.

  (** Violations carry over from any hop. *)
  Theorem hop2_up_viol e : ~ HCCI ok2 (up e) -> ~ HCC2 e.
  Proof. intros N (Hs & H2 & _ & V2 & W2 & R2 & _). apply N. exists H2. auto. Qed.

  Theorem hop2_cs_viol e c o : nth_error (cs e) c = Some o -> ~ HCCI ok1 o -> ~ HCC2 e.
  Proof. intros Nc N (Hs & H2 & C & _). apply N. exists (Hs c). exact (C c o Nc). Qed.

  (** ** The end-to-end guarantee

      The responses the proxy relays to a client request are responses the
      origin wrote for the upstream request forwarded from it, and that
      upstream request is the message the origin read. *)
  Definition E2E (e : hop2) : Prop :=
    forall a k s, In (a, k) (fr e) -> In s (recs_at (ic (up e)) k) ->
      In (s, Some k) (ig (up e)) /\ In (a, k) (fq e) /\
      (forall sp v, nth_error (ir (up e)) k = Some (sp, v) -> exists v', nth_error (wof (up e)) k = Some (sp, v')).

  Lemma in_inst_at g k s : In s (inst_at g k) -> In (s, Some k) g.
  Proof.
    unfold inst_at. intros I. apply in_map_iff in I as ((s', a) & E & I). cbn in E. subst s'.
    apply filter_In in I as (I & B). destruct a as [k'|]; [|discriminate]. apply PeanoNat.Nat.eqb_eq in B. subst k'. exact I.
  Qed.

  Lemma prefix_in a b s : Prefix a b -> In s a -> In s b.
  Proof. unfold Prefix. intros P I. rewrite <- P in I. rewrite <- (firstn_skipn (length a) b). apply in_or_app. left. exact I. Qed.

  Theorem hcc2_e2e e w : iw (up e) = Some w -> HCC2 e -> E2E e.
  Proof.
    intros Ew (Hs & H2 & _ & _ & (W & Cp & _) & (R & _ & G) & _ & _ & _ & F4). intros a k s If Is.
    assert (Ne : recs_at (ic (up e)) k <> []) by (intros E; rewrite E in Is; destruct Is).
    destruct (Cp k Ne) as (_ & P). rewrite <- (G k) in P.
    split; [exact (in_inst_at _ _ _ (prefix_in _ _ _ P Is))|split; [exact (F4 a k If)|]].
    intros sp v N. destruct (R k sp v N) as (v0 & g & Nh & _). destruct (W w Ew) as (Sp & Vl).
    unfold wof. rewrite Ew. exists v0. exact (hw_nth w H2 Sp Vl k _ Nh).
  Qed.

  Corollary e2e_viol e w : iw (up e) = Some w -> ~ E2E e -> ~ HCC2 e.
  Proof. intros Ew N S. exact (N (hcc2_e2e e w Ew S)). Qed.
End Hop2.
