(** * IV531, IV532: the request part of SD-II's judgements

    [RHccI.HCCI] asks for one history of a connection that fits all that its
    writer and its reader recorded: requests and responses.  Here is the part
    that speaks of requests, clause for clause:

    - [WroteReq]: the first clause of [CompatWI]: the history's requests are
      the writer's, places and values;
    - [ReadReq]: the first two of [CompatRI]: each complete read is at the
      place of the request of its number and has a value that [ok] allows; a
      read that has begun begins there too and is no longer;
    - [ReqHCCI], [ReqHCC2]: a history that fits these; for two hops with the
      three clauses of [FwdC] on requests.

    How they relate to the whole (none of this is a new notion of
    consistency):
    - [hcci_req], [hcc2_req]: the whole gives the part;
    - [req_only]: the part looks at [iw], [ir] and [ip] alone;
    - [req_local], [req2_local]: with the writers known, the part is said on
      the observation itself;
    - [hcci_split], [hcc2_split]: what the whole asks beyond the part is
      [LRespI] on each hop, and [RelayC];
    - [not_the_whole]: and that is not empty: a connection whose requests are
      consistent and whose responses are not.

    No implementation here.  No axiom. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import RHccI RHop2.
From FvHttp Require H1Joint SMCore.
From IVLife Require Import HapFwdC.
Import ListNotations.
Local Open Scope list_scope.

Section ONE.
Context {V : Type} (ok : V -> V -> Prop).
Definition WroteReq (o : @iobs V) (H : list itx) : Prop := forall w, iw o = Some w -> map fst w = map isp H /\ map snd w = map ival H.
Definition ReadReq (o : @iobs V) (H : list itx) : Prop :=
  (forall j sp v, nth_error (ir o) j = Some (sp, v) -> exists v0 g, nth_error H j = Some (sp, v0, g) /\ ok v0 v) /\
  (forall sp, ip o = Some sp -> exists sp0 v0 g, nth_error H (length (ir o)) = Some (sp0, v0, g) /\ fst sp = fst sp0 /\ snd sp <= snd sp0).
Definition ReqHCCI (o : @iobs V) : Prop := exists H, ValidI H /\ WroteReq o H /\ ReadReq o H.

Theorem hcci_req o : HCCI ok o -> ReqHCCI o.
Proof. intros (H & Vd & (W & _) & (R & P & _)). exists H. split; [exact Vd|]. split; [exact W|split; assumption]. Qed.
Theorem req_only o o' : iw o = iw o' -> ir o = ir o' -> ip o = ip o' -> (ReqHCCI o <-> ReqHCCI o').
Proof. intros E1 E2 E3. unfold ReqHCCI, WroteReq, ReadReq. rewrite E1, E2, E3. tauto. Qed.

(** The history of a known writer. *)
Lemma of_writer o w : iw o = Some w -> Seq (map fst w) -> ILAlign o w -> ILSem ok o w -> ValidI (mkHI o w) /\ WroteReq o (mkHI o w) /\ ReadReq o (mkHI o w).
Proof.
  intros Ew S (Al & Pa) Sm. split; [unfold ValidI; rewrite mkHI_sp; exact S|]. split; [|split].
  - intros w' E. rewrite Ew in E. injection E as <-. rewrite mkHI_sp, mkHI_val. auto.
  - intros j sp v N. destruct (Al j sp v N) as (v0 & Nw). exists v0, (inst_at (ig o) j). split; [rewrite mkHI_nth, Nw; reflexivity|exact (Sm _ _ _ _ _ N Nw)].
  - intros sp P. destruct (Pa sp P) as (sp0 & v0 & Nw & A & L). exists sp0, v0, (inst_at (ig o) (length (ir o))). split; [rewrite mkHI_nth, Nw; reflexivity|auto].
Qed.
Lemma to_writer o w H : iw o = Some w -> WroteReq o H -> ReadReq o H -> ILAlign o w /\ ILSem ok o w.
Proof.
  intros Ew W (R & P). destruct (W w Ew) as (Sp & Vl). pose proof (hw_nth w H Sp Vl) as Hw. split; [split|].
  - intros j sp v N. destruct (R j sp v N) as (v0 & g & Nh & _). exists v0. exact (Hw _ _ Nh).
  - intros sp Ps. destruct (P sp Ps) as (sp0 & v0 & g & Nh & A). exists sp0, v0. split; [exact (Hw _ _ Nh)|exact A].
  - intros j sp v sp0 v0 N Nw. destruct (R j sp v N) as (v1 & g & Nh & O). rewrite (Hw _ _ Nh) in Nw. injection Nw as _ <-. exact O.
Qed.
Theorem req_local o w : iw o = Some w -> Seq (map fst w) -> (ReqHCCI o <-> ILAlign o w /\ ILSem ok o w).
Proof. intros Ew S. split; [intros (H & _ & W & R); exact (to_writer o w H Ew W R)|]. intros (A & Sm). exists (mkHI o w). exact (of_writer o w Ew S A Sm). Qed.
Theorem hcci_split o w : iw o = Some w -> ObsWF o -> Known o w -> (HCCI ok o <-> ReqHCCI o /\ LRespI o w).
Proof. intros Ew Wf Kn. rewrite (hcci_local ok o w Ew Wf Kn), (req_local o w Ew (proj1 Wf w Ew)). tauto. Qed.
End ONE.

(** ** Two hops *)
Section TWO.
Context {V : Type} (ok1 ok2 fwdok : V -> V -> Prop).
Implicit Type h : @hop2 V.
Definition ReqHCC2 h : Prop := exists (Hs : nat -> list itx) (H2 : list itx),
  (forall c o, nth_error (cs h) c = Some o -> ValidI (Hs c) /\ WroteReq o (Hs c) /\ ReadReq ok1 o (Hs c)) /\
  ValidI H2 /\ WroteReq (up h) H2 /\ ReadReq ok2 (up h) H2 /\
  (forall c i k, In ((c, i), k) (fq h) -> exists o x y, nth_error (cs h) c = Some o /\ nth_error (Hs c) i = Some x /\ nth_error H2 k = Some y /\ fwdok (ival x) (ival y)) /\
  (forall a b k, In (a, k) (fq h) -> In (b, k) (fq h) -> a = b) /\
  (forall k, k < length H2 -> exists a, In (a, k) (fq h)).
Theorem hcc2_req h : HCC2 ok1 ok2 fwdok h -> ReqHCC2 h.
Proof.
  intros (Hs & H2 & C & V2 & (W2 & _) & (R2 & P2 & _) & F1 & F2 & F3 & _). exists Hs, H2. split; [|split; [exact V2|split; [exact W2|split; [split; assumption|auto]]]].
  intros c o N. destruct (C c o N) as (Vd & (W & _) & (R & P & _)). split; [exact Vd|]. split; [exact W|split; assumption].
Qed.

(** The writers are known and their places in order. *)
Definition Writers h : Prop := (forall c o, nth_error (cs h) c = Some o -> exists w, iw o = Some w /\ Seq (map fst w)) /\ exists w, iw (up h) = Some w /\ Seq (map fst w).
Lemma known_writers h : Known2 h -> Writers h.
Proof.
  intros (Kc & (w2 & E2 & Wf & _)). split; [|exists w2; split; [exact E2|exact (proj1 Wf _ E2)]]. intros c o N. destruct (Kc c o N) as (w & Ew & Wf' & _). exists w. split; [exact Ew|exact (proj1 Wf' _ Ew)].
Qed.
Lemma wrote_at (o : @iobs V) w H i x : iw o = Some w -> WroteReq o H -> nth_error H i = Some x -> option_map snd (nth_error w i) = Some (ival x).
Proof. intros Ew W N. destruct (W w Ew) as (Sp & Vl). rewrite (hw_nth w H Sp Vl i x N). reflexivity. Qed.
Lemma wrote_len (o : @iobs V) w H : iw o = Some w -> WroteReq o H -> length H = length w.
Proof. intros Ew W. destruct (W w Ew) as (Sp & _). rewrite <- (length_map isp H), <- Sp. apply length_map. Qed.

Theorem req2_local h : Writers h ->
  (ReqHCC2 h <-> (forall c o, nth_error (cs h) c = Some o -> ReqHCCI ok1 o) /\ ReqHCCI ok2 (up h) /\ ReqFwdC fwdok h).
Proof.
  intros (Kc & (w2 & E2 & S2)). split.
  - intros (Hs & H2 & C & V2 & W2 & R2 & F1 & F2 & F3). split; [intros c o N; exists (Hs c); exact (C c o N)|]. split; [exists H2; auto|]. split; [|split; [exact F2|]].
    + intros c i k I. destruct (F1 c i k I) as (o & x & y & Nc & Nx & Ny & F). exists (ival x), (ival y). destruct (Kc c o Nc) as (w & Ew & _). destruct (C c o Nc) as (_ & Wc & _).
      unfold cval, pval, wof. rewrite Nc, Ew, E2. split; [exact (wrote_at o w _ i x Ew Wc Nx)|]. split; [exact (wrote_at _ w2 _ k y E2 W2 Ny)|exact F].
    + intros k L. apply F3. unfold wof in L. rewrite E2 in L. rewrite (wrote_len _ w2 H2 E2 W2). exact L.
  - intros (Sc & Su & (F1 & F2 & F3)). exists (fun c => match nth_error (cs h) c with Some o => mkHI o (wof o) | None => [] end), (mkHI (up h) w2).
    apply (req_local ok2 _ _ E2 S2) in Su as (A2 & M2). destruct (of_writer ok2 _ _ E2 S2 A2 M2) as (V2 & W2 & R2).
    split; [|split; [exact V2|split; [exact W2|split; [exact R2|split; [|split; [exact F2|]]]]]].
    + intros c o N. rewrite N. destruct (Kc c o N) as (w & Ew & S). unfold wof. rewrite Ew. destruct (proj1 (req_local ok1 _ _ Ew S) (Sc c o N)) as (A & M). exact (of_writer ok1 _ _ Ew S A M).
    + intros c i k I. destruct (F1 c i k I) as (v & v' & Cv & Pv & F). unfold cval in Cv. unfold pval in Pv.
      destruct (nth_error (cs h) c) as [o|] eqn:Nc; [|discriminate]. destruct (nth_error (wof o) i) as [(s, v0)|] eqn:Ni; [|discriminate]. cbn in Cv. injection Cv as ->.
      unfold wof in Pv. rewrite E2 in Pv. destruct (nth_error w2 k) as [(s', v1)|] eqn:Nk; [|discriminate]. cbn in Pv. injection Pv as ->.
      exists o, (s, v, inst_at (ig o) i), (s', v', inst_at (ig (up h)) k). split; [reflexivity|]. split; [rewrite mkHI_nth, Ni; reflexivity|]. split; [rewrite mkHI_nth, Nk; reflexivity|exact F].
    + intros k L. rewrite mkHI_len in L. apply F3. unfold wof. rewrite E2. exact L.
Qed.

(** What the whole asks beyond the requests (IV559). *)
Definition Answers h : Prop := (forall c o w, nth_error (cs h) c = Some o -> iw o = Some w -> LRespI o w) /\ (forall w, iw (up h) = Some w -> LRespI (up h) w) /\ RelayC h.
Theorem hcc2_split h : Known2 h -> (HCC2 ok1 ok2 fwdok h <-> ReqHCC2 h /\ Answers h).
Proof.
  intros Kn. rewrite (hcc2_local ok1 ok2 fwdok h Kn), (req2_local h (known_writers h Kn)), fwdc_split. destruct Kn as (Kc & (w2 & E2 & Wf2 & Kn2)). rewrite (hcci_split ok2 _ w2 E2 Wf2 Kn2). unfold Answers. split.
  - intros (Sc & (S2 & L2) & F & Rl). split; [split; [|auto]|split; [|split; [|exact Rl]]].
    + intros c o N. exact (hcci_req ok1 o (Sc c o N)).
    + intros c o w N Ew. destruct (Kc c o N) as (w' & Ew' & Wf & Kn). rewrite Ew in Ew'. injection Ew' as <-. exact (proj2 (proj1 (hcci_split ok1 o w Ew Wf Kn) (Sc c o N))).
    + intros w Ew. rewrite E2 in Ew. injection Ew as <-. exact L2.
  - intros ((Sc & S2 & F) & (Lc & L2 & Rl)). split; [|auto]. intros c o N. destruct (Kc c o N) as (w & Ew & Wf & Kn). apply (hcci_split ok1 o w Ew Wf Kn). split; [exact (Sc c o N)|exact (Lc c o w N Ew)].
Qed.
End TWO.

(** The writer took a response that the reader never wrote. *)
Theorem not_the_whole {V : Type} (ok : V -> V -> Prop) (v : V) : ok v v -> let o := IObs (Some [((0, 1), v)]) [((0, 1), v)] None [] [(0, (0, 1))] in ObsWF o /\ Known o [((0, 1), v)] /\ ReqHCCI ok o /\ ~ HCCI ok o.
Proof.
  intros O o. assert (S1 : Seq [(0, 1)]) by (split; [intros i j L Lj; cbn in Lj; lia|intros [|j] L; cbn in *; lia]).
  assert (S0 : Seq []) by (split; [intros i j L Lj; cbn in Lj; lia|intros j L; cbn in L; lia]).
  assert (Wf : ObsWF o) by (split; [intros w E; injection E as <-; exact S1|]; split; [exact S1|]; split; [exact S0|exact S1]).
  assert (Kn : Known o [((0, 1), v)]) by (split; [intros s j []|intros i s [E|[]]; injection E as <- _; cbn; lia]).
  split; [exact Wf|]. split; [exact Kn|]. split.
  - apply (req_local ok o _ eq_refl S1). split; [split; [|discriminate]|].
    + intros [|j] sp v' N; [injection N as <- <-; exists v; reflexivity|destruct j; discriminate N].
    + intros [|j] sp v1 sp0 v0 N N0; [injection N as _ <-; injection N0 as _ <-; exact O|destruct j; discriminate N].
  - intros H. apply (hcci_split ok o _ eq_refl Wf Kn) in H as (_ & L). destruct (L 0 ltac:(cbn; lia)) as (P & _). discriminate P.
Qed.
