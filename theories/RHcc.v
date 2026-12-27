(** * SD-II-R: a minimal candidate of HTTP communication consistency on one connection

    One HTTP/1.1 connection with two components: the writer (the client,
    or a proxy on its downstream connection) writes requests and reads
    responses; the reader (the server) reads requests and writes responses.
    Each component's observation is what it actually did and decided:

    - [hw]: the writer's messages, each with its byte interval and its own
      interpretation of the request ([None]: no span evidence, F129);
    - [hr]: the reader's complete reads, each with its interval and its own
      interpretation (PH-13: the reader's own choice, not a view fixed for
      both sides);
    - [hp]: the reader's last read, if it is incomplete (a legal close);
    - [hg]: the reader's written response groups, each with its interval
      and the request it answers ([None]: a connection-level response such
      as an idle 408; PH-42: the answered request is the reader's own
      record, not the position);
    - [hc]: the writer's response records: request index and interval.

    A logical history is a list of transactions: the request's interval,
    its logical value and the interval of the group that answers it.  The
    candidate [HCC]: some valid history agrees with both observations, the
    reader's interpretation being an allowed one ([ok], the policy fixed
    beforehand, not chosen with the history).

    Results: [hcc_local] shows that on one connection [HCC] is equivalent
    to three local properties (request alignment, semantic agreement,
    response attribution); the event predicates of the historical units give
    [~ HCC] ([hcc_no_start_inside], [hcc_no_straddles], [hcc_no_two_in_one]);
    the verdicts keep Safe, Violation and Gap apart ([verdicts_disjoint],
    [unknown_not_safe]).  Witnesses are in the second half. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require H1Joint SMCore SLHist SNSource.
Import ListNotations.

Notation span := (nat * nat)%type.
Notation d0 := (0, 0).

Section Hcc.
  Context {V : Type} (ok : V -> V -> Prop).

  Record hobs := HObs {
    hw : option (list (span * V)); hr : list (span * V); hp : option span;
    hg : list (span * option nat); hc : list (nat * span) }.

  Definition ltx : Type := (span * V * option span)%type.
  Definition lsp (x : ltx) : span := fst (fst x).
  Definition lval (x : ltx) : V := snd (fst x).
  Definition lresp (x : ltx) : option span := snd x.

  (** The logical requests are disjoint, in order and not empty. *)
  Definition Valid (H : list ltx) : Prop := H1Joint.Excl (map lsp H) /\ SMCore.NonEmptyReads (map lsp H).

  (** The writer wrote exactly the logical requests (no invented request)
      with their logical values; each response interval it attributed to
      its request [i] lies inside the group the history gives [i]. *)
  Definition CompatW (o : hobs) (H : list ltx) : Prop :=
    (forall w, hw o = Some w -> map fst w = map lsp H /\ map snd w = map lval H) /\
    (forall i a e, In (i, (a, e)) (hc o) -> a < e -> exists g, nth_error (map lresp H) i = Some (Some g) /\ fst g <= a /\ e <= snd g).

  (** The reader read the logical requests in order, its own interpretation
      allowed for the logical value; its last read may stop early; the
      groups it wrote as answers are exactly the history's (no invented
      response). *)
  Definition CompatR (o : hobs) (H : list ltx) : Prop :=
    (forall j sp v, nth_error (hr o) j = Some (sp, v) -> exists v0 g, nth_error H j = Some (sp, v0, g) /\ ok v0 v) /\
    (forall sp, hp o = Some sp -> exists sp0 v0 g, nth_error H (length (hr o)) = Some (sp0, v0, g) /\ fst sp = fst sp0 /\ snd sp <= snd sp0) /\
    (forall j g, nth_error (map lresp H) j = Some (Some g) -> In (g, Some j) (hg o)) /\
    (forall g j, In (g, Some j) (hg o) -> nth_error (map lresp H) j = Some (Some g)).

  Definition HCC (o : hobs) : Prop := exists H, Valid H /\ CompatW o H /\ CompatR o H.

  (** ** Three verdicts: unknown is not consistent *)
  Definition HSafe (o : hobs) : Prop := (exists w, hw o = Some w) /\ HCC o.
  Definition HViol (o : hobs) : Prop := ~ HCC o.
  Definition HGap (o : hobs) : Prop := hw o = None /\ HCC o.

  Theorem verdicts_disjoint o : ~ (HSafe o /\ HViol o) /\ ~ (HGap o /\ HViol o) /\ ~ (HSafe o /\ HGap o).
  Proof.
    split; [intros ((_ & S) & V0); exact (V0 S)|split; [intros ((_ & S) & V0); exact (V0 S)|]].
    intros (((w & E) & _) & (N & _)). rewrite N in E. discriminate E.
  Qed.

  Theorem unknown_not_safe o : hw o = None -> ~ HSafe o.
  Proof. intros N ((w & E) & _). rewrite N in E. discriminate E. Qed.

  (** ** The three local properties *)
  Definition LAlign (o : hobs) (w : list (span * V)) : Prop :=
    (forall j sp v, nth_error (hr o) j = Some (sp, v) -> exists v0, nth_error w j = Some (sp, v0)) /\
    (forall sp, hp o = Some sp -> exists sp0 v0, nth_error w (length (hr o)) = Some (sp0, v0) /\ fst sp = fst sp0 /\ snd sp <= snd sp0).
  Definition LSem (o : hobs) (w : list (span * V)) : Prop :=
    forall j sp v sp0 v0, nth_error (hr o) j = Some (sp, v) -> nth_error w j = Some (sp0, v0) -> ok v0 v.
  Definition LResp (o : hobs) : Prop :=
    forall i a e, In (i, (a, e)) (hc o) -> a < e -> exists g, In (g, Some i) (hg o) /\ fst g <= a /\ e <= snd g.

  (** Well-formed observations: the writer's messages are disjoint and not
      empty, the reader answers a request with at most one group, and only
      requests the writer wrote are answered or recorded. *)
  Definition WF (o : hobs) (w : list (span * V)) : Prop :=
    H1Joint.Excl (map fst w) /\ SMCore.NonEmptyReads (map fst w) /\
    (forall g g' j, In (g, Some j) (hg o) -> In (g', Some j) (hg o) -> g = g') /\
    (forall g j, In (g, Some j) (hg o) -> j < length w) /\
    (forall i a e, In (i, (a, e)) (hc o) -> i < length w).

  Definition fg (o : hobs) (j : nat) : option span :=
    option_map fst (find (fun x => match snd x with Some j' => Nat.eqb j' j | None => false end) (hg o)).

  Fixpoint mkH (o : hobs) (j : nat) (w : list (span * V)) : list ltx :=
    match w with [] => [] | (sp, v) :: w' => (sp, v, fg o j) :: mkH o (S j) w' end.

  Lemma mkH_nth o w : forall j i, nth_error (mkH o j w) i = option_map (fun x => (fst x, snd x, fg o (j + i))) (nth_error w i).
  Proof.
    induction w as [|(sp, v) w IH]; intros j [|i]; cbn; [reflexivity|reflexivity|rewrite Nat.add_0_r; reflexivity|].
    rewrite IH. replace (S j + i) with (j + S i) by lia. reflexivity.
  Qed.
  Lemma mkH_sp o w : forall j, map lsp (mkH o j w) = map fst w.
  Proof. induction w as [|(sp, v) w IH]; intros j; [reflexivity|cbn; f_equal; apply IH]. Qed.
  Lemma mkH_val o w : forall j, map lval (mkH o j w) = map snd w.
  Proof. induction w as [|(sp, v) w IH]; intros j; [reflexivity|cbn; f_equal; apply IH]. Qed.

  Lemma fg_some o j g : fg o j = Some g -> In (g, Some j) (hg o).
  Proof.
    unfold fg. destruct (find _ _) as [(g' & a)|] eqn:F; cbn; [|discriminate]. intros E. injection E as <-.
    apply find_some in F as (I & B). destruct a as [j'|]; [|discriminate]. apply Nat.eqb_eq in B. subst j'. exact I.
  Qed.
  Lemma fg_in o j g : In (g, Some j) (hg o) -> exists g', fg o j = Some g' /\ In (g', Some j) (hg o).
  Proof.
    intros I. unfold fg. destruct (find _ _) as [(g' & a)|] eqn:F.
    - exists g'. split; [reflexivity|]. apply find_some in F as (I' & B). destruct a as [j'|]; [|discriminate]. apply Nat.eqb_eq in B. subst j'. exact I'.
    - exfalso. pose proof (find_none _ _ F _ I) as B. cbn in B. rewrite Nat.eqb_refl in B. discriminate B.
  Qed.

  Lemma nth_map_resp o w i : nth_error (map lresp (mkH o 0 w)) i = option_map (fun _ => fg o i) (nth_error w i).
  Proof. rewrite nth_error_map, mkH_nth. destruct (nth_error w i); reflexivity. Qed.

  (** On one connection the candidate is the conjunction of three local
      properties. *)
  Theorem hcc_local o w : hw o = Some w -> WF o w -> (HCC o <-> LAlign o w /\ LSem o w /\ LResp o).
  Proof.
    intros Ew (Ex & Ne & U & Gj & Ci). split.
    - intros (H & _ & (W & C) & (R & P & G & _)). destruct (W w Ew) as (Sp & Vl).
      assert (Hw : forall j x, nth_error H j = Some x -> exists v0, nth_error w j = Some (lsp x, v0) /\ v0 = lval x).
      { intros j x N. assert (N1 : nth_error (map lsp H) j = Some (lsp x)) by (rewrite nth_error_map, N; reflexivity).
        assert (N2 : nth_error (map lval H) j = Some (lval x)) by (rewrite nth_error_map, N; reflexivity).
        rewrite <- Sp, nth_error_map in N1. rewrite <- Vl, nth_error_map in N2.
        destruct (nth_error w j) as [(s & v)|]; [|discriminate]. cbn in N1, N2. injection N1 as ->. injection N2 as ->.
        exists (lval x). split; reflexivity. }
      split; [split|split].
      + intros j sp v N. destruct (R j sp v N) as (v0 & g & Nh & _). destruct (Hw j _ Nh) as (v1 & Nw & _). exists v1. exact Nw.
      + intros sp Ps. destruct (P sp Ps) as (sp0 & v0 & g & Nh & A & B). destruct (Hw _ _ Nh) as (v1 & Nw & _).
        exists sp0, v1. split; [exact Nw|split; assumption].
      + intros j sp v sp0 v0 N Nw. destruct (R j sp v N) as (v1 & g & Nh & O). destruct (Hw j _ Nh) as (v2 & Nw' & E).
        rewrite Nw in Nw'. injection Nw' as _ <-. cbn in E. subst v1. exact O.
      + intros i a e I L. destruct (C i a e I L) as (g & Ng & A & B). exists g. split; [exact (G i g Ng)|split; assumption].
    - intros ((Al & Pa) & Sm & Rs). exists (mkH o 0 w). split; [|split; [split|split; [|split; [|split]]]].
      + unfold Valid. rewrite mkH_sp. split; assumption.
      + intros w' E. rewrite Ew in E. injection E as <-. split; symmetry; [apply mkH_sp|apply mkH_val].
      + intros i a e I L. destruct (Rs i a e I L) as (g & Ig & A & B). destruct (fg_in o i g Ig) as (g' & Fg & Ig').
        rewrite (U g g' i Ig Ig') in A, B. exists g'. split; [|split; assumption].
        rewrite nth_map_resp. pose proof (Ci i a e I) as Li. apply nth_error_Some in Li.
        destruct (nth_error w i); [cbn; rewrite Fg; reflexivity|contradiction].
      + intros j sp v N. destruct (Al j sp v N) as (v0 & Nw). exists v0, (fg o j). split; [rewrite mkH_nth, Nw; reflexivity|].
        exact (Sm j sp v sp v0 N Nw).
      + intros sp Ps. destruct (Pa sp Ps) as (sp0 & v0 & Nw & A & B). exists sp0, v0, (fg o (length (hr o))).
        split; [rewrite mkH_nth, Nw; reflexivity|split; assumption].
      + intros j g N. rewrite nth_map_resp in N. destruct (nth_error w j); [|discriminate]. cbn in N. injection N as N.
        exact (fg_some o j g N).
      + intros g j I. rewrite nth_map_resp. pose proof (Gj g j I) as Lj. apply nth_error_Some in Lj.
        destruct (fg_in o j g I) as (g' & Fg & Ig'). rewrite (U g g' j I Ig').
        destruct (nth_error w j); [cbn; rewrite Fg; reflexivity|contradiction].
  Qed.

  (** ** The request event predicates of the historical units give [~ HCC] *)
  Lemma hcc_aligned o w : hw o = Some w -> HCC o ->
    H1Joint.Excl (map fst w) /\ SMCore.NonEmptyReads (map fst w) /\
    forall j, j < length (hr o) -> j < length w /\ nth j (map fst (hr o)) d0 = nth j (map fst w) d0.
  Proof.
    intros Ew (H & (Ex & Ne) & (W & _) & (R & _)). destruct (W w Ew) as (Sp & _).
    rewrite <- Sp in Ex, Ne. split; [exact Ex|split; [exact Ne|]].
    intros j L. destruct (nth_error (hr o) j) as [(sp, v)|] eqn:N; [|apply nth_error_None in N; lia].
    destruct (R j sp v N) as (v0 & g & Nh & _).
    assert (Nw : nth_error (map fst w) j = Some sp) by (rewrite Sp, nth_error_map, Nh; reflexivity).
    split; [rewrite <- (length_map fst); apply nth_error_Some; rewrite Nw; discriminate|].
    rewrite (nth_error_nth _ _ _ Nw). apply nth_error_nth. rewrite nth_error_map, N. reflexivity.
  Qed.

  Theorem hcc_no_start_inside o w : hw o = Some w -> HCC o -> ~ SLHist.StartInside (map fst w) (map fst (hr o)).
  Proof.
    intros Ew S (j & k & Lj & Lk & Nr & A & B). rewrite length_map in Lj.
    destruct (hcc_aligned o w Ew S) as (Ex & Ne & Al). destruct (Al j Lj) as (Lw & E). rewrite E in Nr, A, B.
    destruct (Nat.lt_trichotomy k j) as [C|[C|C]].
    - pose proof (Ex k j C ltac:(rewrite length_map; exact Lw)). lia.
    - subst. lia.
    - pose proof (Ex j k C Lk). lia.
  Qed.

  Theorem hcc_no_straddles o w : hw o = Some w -> HCC o -> ~ SNSource.Straddles (map fst w) (map fst (hr o)).
  Proof.
    intros Ew S (j & k & Lj & Lk & A & B). rewrite length_map in Lj.
    destruct (hcc_aligned o w Ew S) as (Ex & Ne & Al). destruct (Al j Lj) as (Lw & E). rewrite E in A, B.
    destruct (Nat.lt_trichotomy k j) as [C|[C|C]].
    - pose proof (Ex k j C ltac:(rewrite length_map; exact Lw)). pose proof (Ne k Lk). lia.
    - subst. lia.
    - pose proof (Ex j k C Lk). lia.
  Qed.

  Theorem hcc_no_two_in_one o w : hw o = Some w -> HCC o -> ~ SLHist.TwoInOne (map fst w) (map fst (hr o)).
  Proof.
    intros Ew S (k & j0 & j1 & (L01 & L1) & Lk & (A0 & B0 & C0) & (A1 & B1 & C1)). rewrite length_map in L1.
    destruct (hcc_aligned o w Ew S) as (Ex & Ne & Al).
    destruct (Al j0 ltac:(lia)) as (Lw0 & E0). destruct (Al j1 L1) as (Lw1 & E1).
    rewrite E0 in A0, B0, C0. rewrite E1 in A1, B1, C1.
    pose proof (Ex j0 j1 L01 ltac:(rewrite length_map; exact Lw1)) as X01.
    destruct (Nat.lt_trichotomy k j1) as [C|[C|C]].
    - pose proof (Ex k j1 C ltac:(rewrite length_map; exact Lw1)). lia.
    - subst. lia.
    - pose proof (Ex j1 k C Lk). lia.
  Qed.

  (** ** Other components' message divisions (PH-03, PH-07)

      A component that does not write on the connection, such as a
      transparent firewall, still divides the same bytes into messages, and
      acts on that division.  [HCCx o xs]: one history agrees with the writer,
      the reader and every such division in [xs] (each a prefix of the
      logical requests).  No writer span is needed for these units: the
      evidence is two parse views ([hw o = None] is allowed). *)
  Definition Aligned (a l : list span) : Prop := forall j, j < length a -> j < length l /\ nth j a d0 = nth j l d0.

  Definition HCCx (o : hobs) (xs : list (list span)) : Prop :=
    exists H, Valid H /\ CompatW o H /\ CompatR o H /\ Forall (fun x => Aligned x (map lsp H)) xs.

  Lemma hccx_hcc o xs : HCCx o xs -> HCC o.
  Proof. intros (H & V0 & W & R & _). exists H. split; [exact V0|split; assumption]. Qed.

  Lemma reads_aligned o H : CompatR o H -> Aligned (map fst (hr o)) (map lsp H).
  Proof.
    intros (R & _) j L. rewrite length_map in L. destruct (nth_error (hr o) j) as [(sp, v)|] eqn:N; [|apply nth_error_None in N; lia].
    destruct (R j sp v N) as (v0 & g & Nh & _).
    assert (Nl : nth_error (map lsp H) j = Some sp) by (rewrite nth_error_map, Nh; reflexivity).
    split; [apply nth_error_Some; rewrite Nl; discriminate|].
    rewrite (nth_error_nth _ _ _ Nl). apply nth_error_nth. rewrite nth_error_map, N. reflexivity.
  Qed.

  Lemma aligned_no_start_inside l x r : H1Joint.Excl l -> SMCore.NonEmptyReads l -> Aligned x l -> Aligned r l -> ~ SLHist.StartInside x r.
  Proof.
    intros Ex Ne Ax Ar (j & k & Lj & Lk & Nr & A & B). destruct (Ar j Lj) as (Lr & Er). destruct (Ax k Lk) as (Lx & Ex').
    rewrite Er in Nr, A, B. rewrite Ex' in A, B.
    destruct (Nat.lt_trichotomy k j) as [C|[C|C]]; [pose proof (Ex k j C Lr); lia|subst; lia|pose proof (Ex j k C Lx); lia].
  Qed.

  Lemma aligned_no_two_in_one l x r : H1Joint.Excl l -> SMCore.NonEmptyReads l -> Aligned x l -> Aligned r l -> ~ SLHist.TwoInOne x r.
  Proof.
    intros Ex Ne Ax Ar (k & j0 & j1 & (L01 & L1) & Lk & (A0 & B0 & C0) & (A1 & B1 & C1)).
    destruct (Ar j0 ltac:(lia)) as (Lr0 & E0). destruct (Ar j1 L1) as (Lr1 & E1). destruct (Ax k Lk) as (Lx & Ek).
    rewrite E0 in A0, B0, C0. rewrite E1 in A1, B1, C1. rewrite Ek in A0, B0, A1, B1.
    pose proof (Ex j0 j1 L01 Lr1) as X01.
    destruct (Nat.lt_trichotomy k j1) as [C|[C|C]]; [pose proof (Ex k j1 C Lr1); lia|subst; lia|pose proof (Ex j1 k C Lx); lia].
  Qed.

  (** Two parse views of the same bytes: a division [x] in which a read of
      the reader starts strictly inside one of [x]'s messages (PH-03), or in
      which two reads fall inside one (PH-07), is a violation without any
      writer span. *)
  Theorem parse_start_inside o x : SLHist.StartInside x (map fst (hr o)) -> ~ HCCx o [x].
  Proof.
    intros S (H & (Ex & Ne) & _ & R & F). apply Forall_cons_iff in F as (Ax & _).
    exact (aligned_no_start_inside _ _ _ Ex Ne Ax (reads_aligned o H R) S).
  Qed.

  Theorem parse_two_in_one o x : SLHist.TwoInOne x (map fst (hr o)) -> ~ HCCx o [x].
  Proof.
    intros S (H & (Ex & Ne) & _ & R & F). apply Forall_cons_iff in F as (Ax & _).
    exact (aligned_no_two_in_one _ _ _ Ex Ne Ax (reads_aligned o H R) S).
  Qed.

  (** ** Message roles (PH-24): one message on each side, interpreted
      differently, is a violation whatever the two intervals are. *)
  Theorem one_message_differs o s s' v v' : (forall a b, ok a b -> a = b) -> hw o = Some [(s, v)] -> hr o = [(s', v')] -> v <> v' -> ~ HCC o.
  Proof.
    intros Ok Ew Er D (H & _ & (W & _) & (R & _)). destruct (W _ Ew) as (Sp & Vl).
    rewrite Er in R. destruct (R 0 s' v' eq_refl) as (v0 & g & N & O). apply Ok in O. subst v0.
    destruct H as [|y H]; [discriminate N|]. cbn in N. injection N as N. subst y. cbn in Vl. unfold lval in Vl. cbn in Vl.
    injection Vl as E _. exact (D E).
  Qed.
End Hcc.

Arguments HObs {V}.
