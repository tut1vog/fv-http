(** * SD-II-T-II: HCC-X1, the cross-version candidate with message instances (T21-T23, T31, T37; F213-F217, F219)

    HCC-X0 ([XCand], [XStream]) compares, per correlation key, the views
    of the messages two sides recorded; it drops which message instance a
    side took, so two histories that exchange two responses of the same
    content give one observation ([XInst.x0_instance_gap]), and a
    changed content cannot be told from a misattribution
    ([XInst.misattributed_ambiguous]).  It also drops the lifecycle
    ([XRun.x0_lifecycle_gap]) and accepts a mirrored side ([XH2.hf_safe]).

    HCC-X1 keeps four things apart for every message (T22):

    - generation: the writer's record of the instance, its identity [wi]
      and the exchange [wk] it wrote it for ([None]: a connection-level
      message, written for no exchange);
    - delivery: the instance the reader actually took, [rs] ([None] when
      there is no evidence of it), and the reader's own position [rp] of
      that take;
    - attribution: the exchange [rk] the reader gave it to;
    - content: each side's view of it.

    An instance identity is structured (F213): a carrier and an ordinal
    on it, [(s, n)] for the [n]-th message on HTTP/2 or HTTP/3 stream
    [s], [(0, n)] for the [n]-th on an HTTP/1.1 connection.  Two
    different streams or positions never give one identity.

    Each direction also says whether the writer's record and the
    reader's record are complete ([wc], [rc], F215): a missing record is
    not a record of absence.  An instance the reader took and the writer
    did not record is a violation only when the writer's record is
    complete ([Unwritten]); otherwise it is a gap ([untraced_gap]).

    Per side and per exchange, a lifecycle record for each direction:
    still going, ended, aborted (T31).  Each side's record carries its
    origin (F214): from HF, an external input, an ideal record built
    under a completion assumption, or mirrored from the other side; a
    mirrored side never makes a safe verdict, and only a side from HF on
    both ends makes an unconditional one ([SafeHF]).

    Verdicts (T37): [Ill] for an ill-formed observation, [Viol] for a
    well-formed one with a conflict, [Gap] for a consistent one that is
    incomplete, [Safe] otherwise.  [PrefixOK] is a consistent observation
    whose evidence is complete and whose exchanges may still be going:
    safe up to now, not a completed exchange ([prefix_not_safe]).

    Record faults and communication faults are kept apart (F216): the
    same take recorded twice (one reader position twice) is ill-formed;
    one instance taken at two positions is a violation ([Dup]); two final
    responses taken for one exchange are a violation ([ExtraFinal]); a
    response written or taken for an exchange no request opened is a
    violation ([Orphan]); a connection-level response ([wk = None],
    taken as [rk = None]) is legal. *)
From Stdlib Require Import List Arith Bool Lia.
Import ListNotations.

Inductive st := Going | Ended | Aborted.
Inductive origin := FromHF | External | Ideal | Mirrored.

Definition closed (s : st) : bool := match s with Going => false | _ => true end.

(** Instance identities: carrier and ordinal. *)
Definition iid := (nat * nat)%type.
Definition iid_dec : forall a b : iid, {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition okey_dec : forall a b : option nat, {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Lemma iid_inj (s n s' n' : nat) : ((s, n) : iid) = (s', n') -> s = s' /\ n = n'.
Proof. intros E. injection E as -> ->. split; reflexivity. Qed.

Record wrec {V : Type} := Wr { wi : iid; wk : option nat; wv : V }.
Record rrec {V : Type} := Rd { rp : nat; rk : option nat; rs : option iid; rv : V }.
Record dir {V : Type} := Dir { w : list (@wrec V); r : list (@rrec V); wc : bool; rc : bool }.
Record obs {V : Type} := Obs {
  rqs : @dir V;                   (* requests: client writes, server reads *)
  rsp : @dir V;                   (* responses: server writes, client reads *)
  cq : list (nat * st);           (* client: request sending *)
  cr : list (nat * st);           (* client: response receiving *)
  sq : list (nat * st);           (* server: request reading *)
  sr : list (nat * st);           (* server: response writing *)
  pc : origin; ps : origin }.
Arguments Wr {V}. Arguments Rd {V}. Arguments Dir {V}. Arguments Obs {V}.

Fixpoint somes (l : list (option nat)) : list nat :=
  match l with [] => [] | Some k :: t => k :: somes t | None :: t => somes t end.

Lemma somes_in k l : In k (somes l) <-> In (Some k) l.
Proof.
  induction l as [|[a|] t IH]; cbn; [tauto| |].
  - split; [intros [<-|I]; [left; reflexivity|right; apply IH, I]|intros [E|I]; [injection E as <-; left; reflexivity|right; apply IH, I]].
  - split; [intros I; right; apply IH, I|intros [E|I]; [discriminate E|apply IH, I]].
Qed.

Definition lookup (l : list (nat * st)) (k : nat) : option st :=
  match find (fun x => Nat.eqb (fst x) k) l with Some x => Some (snd x) | None => None end.

Lemma lookup_in (l : list (nat * st)) k s : lookup l k = Some s -> In (k, s) l.
Proof.
  unfold lookup. induction l as [|[k1 s1] l IH]; cbn; [discriminate|]. destruct (Nat.eqb k1 k) eqn:E.
  - intros X. injection X as <-. apply Nat.eqb_eq in E. subst. left. reflexivity.
  - intros X. right. exact (IH X).
Qed.

Lemma lookup_key (l : list (nat * st)) k s : lookup l k = Some s -> In k (map fst l).
Proof. intros L. apply lookup_in in L. exact (in_map fst _ _ L). Qed.

(** Numbering a list: the reader's positions. *)
Definition indexed {A} (l : list A) : list (nat * A) := combine (seq 0 (length l)) l.

Lemma combine_seq_nth {A} (l : list A) b n a : In (n, a) (combine (seq b (length l)) l) -> b <= n /\ nth_error l (n - b) = Some a.
Proof.
  revert b. induction l as [|c l IH]; intros b I; [destruct I|]. cbn in I. destruct I as [E|I].
  - injection E as <- <-. rewrite Nat.sub_diag. split; [lia|reflexivity].
  - destruct (IH (S b) I) as (L & E). split; [lia|]. replace (n - b) with (S (n - S b)) by lia. exact E.
Qed.

Lemma indexed_nth {A} (l : list A) n a : In (n, a) (indexed l) -> nth_error l n = Some a.
Proof. intros I. destruct (combine_seq_nth l 0 n a I) as (_ & E). rewrite Nat.sub_0_r in E. exact E. Qed.

Lemma indexed_in {A} (l : list A) n a : In (n, a) (indexed l) -> In a l.
Proof. intros I. exact (nth_error_In _ _ (indexed_nth _ _ _ I)). Qed.

(** One element per position: in a list without duplicates of [flat_map
    f l], an item in [f x] and [f y] means [x] and [y] are one element. *)
Lemma nodup_app_both {A} (l1 l2 : list A) a : NoDup (l1 ++ l2) -> In a l1 -> In a l2 -> False.
Proof.
  intros D I1 I2. apply in_split in I2 as (p & q & ->). rewrite app_assoc in D. apply NoDup_remove_2 in D.
  apply D. apply in_or_app. left. apply in_or_app. left. exact I1.
Qed.

Lemma flat_nodup {A B} (f : A -> list B) (l : list A) x y b : NoDup (flat_map f l) -> In x l -> In y l -> In b (f x) -> In b (f y) -> x = y.
Proof.
  induction l as [|a t IH]; [intros _ []|]. cbn. intros D X Y Bx By.
  destruct X as [<-|X], Y as [<-|Y]; [reflexivity| | |exact (IH (NoDup_app_remove_l _ _ D) X Y Bx By)]; exfalso.
  - apply (nodup_app_both _ _ b D Bx). apply in_flat_map. exists y. auto.
  - apply (nodup_app_both _ _ b D By). apply in_flat_map. exists x. auto.
Qed.

Section X1.
  Context {V : Type} (ok : V -> V -> Prop) (full : V -> Prop) (final : V -> bool).

  Definition wkeys (d : @dir V) : list nat := somes (map wk (w d)).
  Definition rkeys (d : @dir V) : list nat := somes (map rk (r d)).

  (** ** Well-formed: otherwise [Ill]. *)

  (** Writer identities are unique; a reader position is one take. *)
  Definition DirWF (d : @dir V) : Prop := NoDup (map wi (w d)) /\ NoDup (map rp (r d)).

  (** Requests belong to exchanges. *)
  Definition Keyed (d : @dir V) : Prop := (forall y, In y (w d) -> wk y <> None) /\ (forall x, In x (r d) -> rk x <> None).

  Definition StWF (l : list (nat * st)) (keys : list nat) : Prop :=
    NoDup (map fst l) /\ forall k, In k (map fst l) -> In k keys.

  Definition WF (o : @obs V) : Prop :=
    DirWF (rqs o) /\ DirWF (rsp o) /\ Keyed (rqs o) /\
    StWF (cq o) (wkeys (rqs o)) /\ StWF (cr o) (wkeys (rqs o)) /\
    StWF (sq o) (rkeys (rqs o)) /\ StWF (sr o) (rkeys (rqs o)).

  (** ** Conflicts: otherwise consistent. *)

  (** The reader took instance [wi y] for an exchange other than the one
      it was written for: a misattribution, whatever the contents. *)
  Definition Misattr (d : @dir V) : Prop :=
    exists x y, In x (r d) /\ In y (w d) /\ rs x = Some (wi y) /\ rk x <> wk y.

  (** The reader took instance [wi y] for the exchange it was written
      for, and its view disagrees with the writer's: a changed content. *)
  Definition Changed (d : @dir V) : Prop :=
    exists x y, In x (r d) /\ In y (w d) /\ rs x = Some (wi y) /\ rk x = wk y /\ ~ ok (wv y) (rv x).

  (** One instance taken at two positions: delivered twice. *)
  Definition Dup (d : @dir V) : Prop :=
    exists x y i, In x (r d) /\ In y (r d) /\ rp x <> rp y /\ rs x = Some i /\ rs y = Some i.

  (** The writer's record is complete and has no such instance. *)
  Definition Unwritten (d : @dir V) : Prop :=
    wc d = true /\ exists x i, In x (r d) /\ rs x = Some i /\ ~ In i (map wi (w d)).

  (** Without delivery evidence, the writer's record is complete and no
      instance written for that exchange agrees with the view. *)
  Definition Unmatched (d : @dir V) : Prop :=
    wc d = true /\ exists x, In x (r d) /\ rs x = None /\ forall y, In y (w d) -> wk y = rk x -> ~ ok (wv y) (rv x).

  Definition DirConflict (d : @dir V) : Prop := Misattr d \/ Changed d \/ Dup d \/ Unwritten d \/ Unmatched d.

  (** A response written for an exchange the server never read (its
      request read record complete), or taken for an exchange the client
      never opened (its request write record complete).  A missing record
      is not a record of absence (F220). *)
  Definition Orphan (o : @obs V) : Prop :=
    (rc (rqs o) = true /\ exists k, In k (wkeys (rsp o)) /\ ~ In k (rkeys (rqs o))) \/
    (wc (rqs o) = true /\ exists k, In k (rkeys (rsp o)) /\ ~ In k (wkeys (rqs o))).

  (** Two takes of final responses for one exchange. *)
  Definition ExtraFinal (o : @obs V) : Prop :=
    exists x y k, In x (r (rsp o)) /\ In y (r (rsp o)) /\ rp x <> rp y /\ rk x = Some k /\ rk y = Some k /\ final (rv x) = true /\ final (rv y) = true.

  (** The reader saw the end of a message the writer did not end. *)
  Definition EndConflict (wl rl : list (nat * st)) : Prop :=
    exists k s, lookup rl k = Some Ended /\ lookup wl k = Some s /\ s <> Ended.

  Definition Conflict (o : @obs V) : Prop :=
    DirConflict (rqs o) \/ DirConflict (rsp o) \/ Orphan o \/ ExtraFinal o \/ EndConflict (cq o) (sq o) \/ EndConflict (sr o) (cr o).

  (** ** Complete *)
  Definition Recorded (d : @dir V) : Prop := wc d = true /\ rc d = true.
  Definition Sourced (d : @dir V) : Prop := forall x, In x (r d) -> rs x <> None.
  Definition Traced (d : @dir V) : Prop := forall x i, In x (r d) -> rs x = Some i -> In i (map wi (w d)).
  Definition Full (d : @dir V) : Prop := (forall y, In y (w d) -> full (wv y)) /\ (forall x, In x (r d) -> full (rv x)).
  Definition Indep (o : @obs V) : Prop := pc o <> Mirrored /\ ps o <> Mirrored.

  (** Evidence complete for what is recorded: no mirrored side, both
      records complete, every take with its instance, traced to the
      writer's record, every view full. *)
  Definition Evidence (o : @obs V) : Prop :=
    Indep o /\ Recorded (rqs o) /\ Recorded (rsp o) /\ Sourced (rqs o) /\ Sourced (rsp o) /\
    Traced (rqs o) /\ Traced (rsp o) /\ Full (rqs o) /\ Full (rsp o).

  Definition Closed (l : list (nat * st)) (keys : list nat) : Prop :=
    forall k, In k keys -> exists s, lookup l k = Some s /\ closed s = true.

  (** Every written instance was taken, or its exchange aborted by one
      of the two sides. *)
  Definition Taken (d : @dir V) (wl rl : list (nat * st)) : Prop :=
    forall y, In y (w d) -> (exists x, In x (r d) /\ rs x = Some (wi y)) \/
      exists k, wk y = Some k /\ (lookup wl k = Some Aborted \/ lookup rl k = Some Aborted).

  (** Every exchange the client opened is over on the client's side; on
      the server's side it is over, or the server never read it and the
      client aborted it (F217: with a complete server record, which
      [Evidence] asks for, that the server never read it is a fact);
      every written instance was taken or its exchange aborted; every
      exchange whose response was received in full has a final response. *)
  Definition Finished (o : @obs V) : Prop :=
    let ks := wkeys (rqs o) in let rd := rkeys (rqs o) in
    Closed (cq o) ks /\ Closed (cr o) ks /\
    (forall k, In k ks -> (In k rd /\ Closed (sq o) [k] /\ Closed (sr o) [k]) \/ (~ In k rd /\ lookup (cq o) k = Some Aborted)) /\
    Taken (rqs o) (cq o) (sq o) /\ Taken (rsp o) (sr o) (cr o) /\
    (forall k, lookup (cr o) k = Some Ended -> exists x, In x (r (rsp o)) /\ rk x = Some k /\ final (rv x) = true).

  Definition Complete (o : @obs V) : Prop := Evidence o /\ Finished o.

  Definition Ill (o : @obs V) := ~ WF o.
  Definition Viol (o : @obs V) := WF o /\ Conflict o.
  Definition Gap (o : @obs V) := WF o /\ ~ Conflict o /\ ~ Complete o.
  Definition Safe (o : @obs V) := WF o /\ ~ Conflict o /\ Complete o.
  Definition PrefixOK (o : @obs V) := WF o /\ ~ Conflict o /\ Evidence o.

  (** Safe with both sides from HF: no external, ideal or mirrored side
      (F214). *)
  Definition SafeHF (o : @obs V) := Safe o /\ pc o = FromHF /\ ps o = FromHF.

  Theorem verdicts_disjoint o :
    ~ (Safe o /\ Viol o) /\ ~ (Safe o /\ Gap o) /\ ~ (Safe o /\ Ill o) /\
    ~ (Viol o /\ Gap o) /\ ~ (Viol o /\ Ill o) /\ ~ (Gap o /\ Ill o).
  Proof. unfold Safe, Viol, Gap, Ill. tauto. Qed.

  (** Up to a decision of the conflict and completeness facts, every
      observation has a verdict. *)
  Theorem verdicts_cover o : (WF o \/ ~ WF o) -> (Conflict o \/ ~ Conflict o) -> (Complete o \/ ~ Complete o) ->
    Safe o \/ Viol o \/ Gap o \/ Ill o.
  Proof. unfold Safe, Viol, Gap, Ill. tauto. Qed.

  (** A safe prefix is not a completed exchange: with one exchange still
      going on either side, the verdict is a gap. *)
  Theorem prefix_not_safe o k : PrefixOK o -> In k (wkeys (rqs o)) ->
    (lookup (cq o) k = Some Going \/ lookup (cr o) k = Some Going \/ lookup (sq o) k = Some Going \/ lookup (sr o) k = Some Going) ->
    Gap o /\ ~ Safe o.
  Proof.
    intros (W & C & E) K G. assert (N : ~ Complete o).
    { intros (_ & F). unfold Finished in F. cbv zeta in F. destruct F as (C1 & C2 & C3 & _).
      destruct W as (_ & _ & _ & _ & _ & (_ & S3) & (_ & S4)).
      destruct G as [G|[G|[G|G]]].
      - destruct (C1 k K) as (s & L & X). rewrite G in L. injection L as <-. discriminate X.
      - destruct (C2 k K) as (s & L & X). rewrite G in L. injection L as <-. discriminate X.
      - destruct (C3 k K) as [(_ & Cs & _)|(R & _)]; [|exact (R (S3 k (lookup_key _ _ _ G)))].
        destruct (Cs k (or_introl eq_refl)) as (s & L & X). rewrite G in L. injection L as <-. discriminate X.
      - destruct (C3 k K) as [(_ & _ & Cs)|(R & _)]; [|exact (R (S4 k (lookup_key _ _ _ G)))].
        destruct (Cs k (or_introl eq_refl)) as (s & L & X). rewrite G in L. injection L as <-. discriminate X. }
    split; [exact (conj W (conj C N))|intros (_ & _ & X); exact (N X)].
  Qed.

  (** A mirrored side is never safe (T26, T28). *)
  Theorem mirror_not_safe o : (pc o = Mirrored \/ ps o = Mirrored) -> ~ Safe o.
  Proof. intros M (_ & _ & (E & _)). destruct E as ((P1 & P2) & _). destruct M as [M|M]; [exact (P1 M)|exact (P2 M)]. Qed.

  (** An external or ideal side is never unconditionally safe (F214): the
      label [External] or [Ideal] is not evidence of independence. *)
  Theorem nonhf_not_safehf o : (pc o <> FromHF \/ ps o <> FromHF) -> ~ SafeHF o.
  Proof. intros [N|N] (_ & P & Q); auto. Qed.

  (** Missing delivery evidence is never safe (T23).  It is not always a
      gap: with the writer's record complete and no compatible instance,
      it is a violation ([Unmatched]). *)
  Theorem unsourced_not_safe o x : In x (r (rsp o)) -> rs x = None -> ~ Safe o.
  Proof. intros I N (_ & _ & (E & _)). destruct E as (_ & _ & _ & _ & S & _). exact (S _ I N). Qed.

  (** A take the writer's record does not have, with that record not
      known to be complete, is a gap, not a violation (F215). *)
  Theorem untraced_gap o x i : WF o -> ~ Conflict o -> In x (r (rsp o)) -> rs x = Some i -> ~ In i (map wi (w (rsp o))) ->
    Gap o /\ wc (rsp o) = false.
  Proof.
    intros W C I S N. split.
    - split; [exact W|split; [exact C|]]. intros ((_ & _ & _ & _ & _ & _ & T & _) & _). exact (N (T _ _ I S)).
    - destruct (wc (rsp o)) eqn:E; [|reflexivity]. exfalso. apply C. right. left. right. right. right. left. split; [exact E|exists x, i; auto].
  Qed.

  Theorem misattr_viol o : WF o -> Misattr (rsp o) -> Viol o.
  Proof. intros W M. split; [exact W|right; left; left; exact M]. Qed.

  Theorem changed_viol o : WF o -> Changed (rsp o) -> Viol o.
  Proof. intros W M. split; [exact W|right; left; right; left; exact M]. Qed.

  Lemma wi_unique (l : list (@wrec V)) y y' : NoDup (map wi l) -> In y l -> In y' l -> wi y = wi y' -> y = y'.
  Proof.
    intros D A B E. apply (flat_nodup (fun z => [wi z]) l y y' (wi y)); [|exact A|exact B|left; reflexivity|left; exact (eq_sym E)].
    rewrite flat_map_concat_map. replace (concat (map (fun z => [wi z]) l)) with (map wi l); [exact D|].
    clear. induction l as [|a l IH]; cbn; [reflexivity|rewrite IH; reflexivity].
  Qed.

  (** One take is not both: a misattribution names another exchange, a
      change the same one (T24: the two conflicts are told apart). *)
  Theorem misattr_changed_apart (d : @dir V) (x : @rrec V) i : NoDup (map wi (w d)) -> rs x = Some i ->
    ~ ((exists y, In y (w d) /\ wi y = i /\ rk x <> wk y) /\ (exists y, In y (w d) /\ wi y = i /\ rk x = wk y)).
  Proof.
    intros D _ ((y & Y & Ey & N) & (y' & Y' & Ey' & E)). rewrite (wi_unique _ _ _ D Y Y' (eq_trans Ey (eq_sym Ey'))) in N. exact (N E).
  Qed.
End X1.

(** ** F219: what a violation means when the records are true

    A direction's ground truth: the instances generated, and the takes,
    each with the instance it actually was.  The observation is truthful
    when the writer's record is the generation, complete, and the
    reader's records are the takes with their real instances.  Then a
    misattribution is exactly a take of an instance generated for another
    exchange, and an unwritten take exactly a take that no generation
    event of this communication accounts for.  [consistent_history] is a
    one-direction statement of source and attribution (F222): with
    identities unique ([NoDup]), records truthful ([Truthful]) and the
    view comparison decidable ([okdec]), a direction without conflict
    gives every take an instance generated for the exchange it was given
    to, with an agreeing view, and every other take of that instance at
    the same position.  It says nothing of the two directions together,
    of the lifecycle, or of takes being unique beyond that (positions are
    unique only by [DirWF]). *)
Section Truth.
  Context {V : Type} (ok : V -> V -> Prop).

  Record take := Tk { tp : nat; ti : iid; tk : option nat; tv : V }.

  Definition as_read (t : take) : @rrec V := Rd (tp t) (tk t) (Some (ti t)) (tv t).

  Definition Truthful (d : @dir V) (gen : list (@wrec V)) (tks : list take) : Prop :=
    w d = gen /\ wc d = true /\ r d = map as_read tks.

  Theorem misattr_means d gen tks : Truthful d gen tks ->
    (Misattr d <-> exists t g, In t tks /\ In g gen /\ ti t = wi g /\ tk t <> wk g).
  Proof.
    intros (Ew & _ & Er). unfold Misattr. rewrite Ew, Er. split.
    - intros (x & y & X & Y & S & N). apply in_map_iff in X as (t & <- & T). cbn in S, N. injection S as S. exists t, y. auto.
    - intros (t & g & T & G & S & N). exists (as_read t), g. split; [apply in_map; exact T|]. cbn. rewrite S. auto.
  Qed.

  Theorem unwritten_means d gen tks : Truthful d gen tks ->
    (Unwritten d <-> exists t, In t tks /\ ~ In (ti t) (map wi gen)).
  Proof.
    intros (Ew & Ec & Er). unfold Unwritten. rewrite Ew, Ec, Er. split.
    - intros (_ & x & i & X & S & N). apply in_map_iff in X as (t & <- & T). cbn in S. injection S as <-. exists t. auto.
    - intros (t & T & N). split; [reflexivity|]. exists (as_read t), (ti t). split; [apply in_map; exact T|]. auto.
  Qed.

  Theorem consistent_history (okdec : forall a b, ok a b \/ ~ ok a b) d gen tks : NoDup (map wi gen) -> Truthful d gen tks -> ~ DirConflict ok d ->
    forall t, In t tks -> exists g, In g gen /\ wi g = ti t /\ wk g = tk t /\ ok (wv g) (tv t) /\
      forall t', In t' tks -> ti t' = ti t -> tp t' = tp t.
  Proof.
    intros D Tr C t T. pose proof Tr as (Ew & Ec & Er).
    assert (X : In (as_read t) (r d)) by (rewrite Er; apply in_map; exact T).
    destruct (in_dec iid_dec (ti t) (map wi gen)) as [I|I].
    2:{ exfalso. apply C. right. right. right. left. apply (unwritten_means d gen tks Tr). exists t. auto. }
    apply in_map_iff in I as (g & Eg & G). exists g. split; [exact G|split; [exact Eg|]].
    assert (Y : In g (w d)) by (rewrite Ew; exact G).
    destruct (okey_dec (wk g) (tk t)) as [K|K].
    2:{ exfalso. apply C. left. exists (as_read t), g. cbn. rewrite Eg. auto. }
    split; [exact K|split].
    - destruct (okdec (wv g) (tv t)) as [O|O]; [exact O|]. exfalso. apply C. right. left. exists (as_read t), g. cbn. rewrite Eg. auto.
    - intros t' T' E. destruct (Nat.eq_dec (tp t') (tp t)) as [P|P]; [exact P|]. exfalso. apply C. right. right. left.
      exists (as_read t'), (as_read t), (ti t). split; [rewrite Er; apply in_map; exact T'|]. split; [exact X|]. cbn. rewrite E. auto.
  Qed.
End Truth.
Arguments Tk {V}.

(** ** Sufficient conditions, for runs *)
Section Suff.
  Context {V : Type} (ok : V -> V -> Prop).

  (** A take is fine: its instance was written for its exchange with an
      agreeing view; or it has no delivery evidence and some instance
      written for its exchange agrees; or the writer's record is not known
      to be complete and has no instance for it. *)
  Definition Fine (d : @dir V) (x : @rrec V) : Prop :=
    (exists y, In y (w d) /\ rs x = Some (wi y) /\ rk x = wk y /\ ok (wv y) (rv x)) \/
    (rs x = None /\ exists y, In y (w d) /\ wk y = rk x /\ ok (wv y) (rv x)) \/
    (wc d = false /\ forall i, rs x = Some i -> ~ In i (map wi (w d))).

  Definition SrcOnce (d : @dir V) : Prop := forall x y i, In x (r d) -> In y (r d) -> rs x = Some i -> rs y = Some i -> rp x = rp y.

  Lemma noconf_dir (d : @dir V) : NoDup (map wi (w d)) -> SrcOnce d -> (forall x, In x (r d) -> Fine d x) -> ~ DirConflict ok d.
  Proof.
    intros D U H [C|[C|[C|[C|C]]]].
    - destruct C as (x & y & X & Y & S & N). destruct (H x X) as [(y' & Y' & S' & K & _)|[(S' & _)|(_ & Ni)]].
      + rewrite S in S'. injection S' as E. rewrite (wi_unique _ _ _ D Y Y' E) in N. exact (N K).
      + rewrite S in S'. discriminate S'.
      + exact (Ni _ S (in_map wi _ _ Y)).
    - destruct C as (x & y & X & Y & S & _ & N). destruct (H x X) as [(y' & Y' & S' & _ & O)|[(S' & _)|(_ & Ni)]].
      + rewrite S in S'. injection S' as E. rewrite (wi_unique _ _ _ D Y Y' E) in N. exact (N O).
      + rewrite S in S'. discriminate S'.
      + exact (Ni _ S (in_map wi _ _ Y)).
    - destruct C as (x & y & i & X & Y & P & Sx & Sy). exact (P (U x y i X Y Sx Sy)).
    - destruct C as (Wc & x & i & X & S & N). destruct (H x X) as [(y' & Y' & S' & _)|[(S' & _)|(F & _)]].
      + rewrite S in S'. injection S' as ->. exact (N (in_map wi _ _ Y')).
      + rewrite S in S'. discriminate S'.
      + rewrite Wc in F. discriminate F.
    - destruct C as (Wc & x & X & S & A). destruct (H x X) as [(y' & _ & S' & _)|[(_ & y & Y & K & O)|(F & _)]].
      + rewrite S in S'. discriminate S'.
      + exact (A y Y K O).
      + rewrite Wc in F. discriminate F.
  Qed.

  Lemma noend (wl rl : list (nat * st)) : (forall k, lookup rl k = Some Ended -> lookup wl k = Some Ended) -> ~ EndConflict wl rl.
  Proof. intros H (k & s & R & W & N). rewrite (H k R) in W. injection W as <-. exact (N eq_refl). Qed.

  (** Delivery as written: the reader takes the writer's instances in
      order, each for the exchange it was written for. *)
  Definition delivered (l : list (@wrec V)) : list (@rrec V) :=
    map (fun p => Rd (fst p) (wk (snd p)) (Some (wi (snd p))) (wv (snd p))) (indexed l).

  Lemma delivered_in l x : In x (delivered l) -> exists n y, In (n, y) (indexed l) /\ x = Rd n (wk y) (Some (wi y)) (wv y).
  Proof. unfold delivered. intros I. apply in_map_iff in I as ([n y] & <- & I). exists n, y. auto. Qed.

  Lemma delivered_once ww l wcv rcv : NoDup (map wi l) -> SrcOnce (Dir ww (delivered l) wcv rcv).
  Proof.
    intros D x y i X Y Sx Sy. cbn in X, Y. apply delivered_in in X as (n & a & A & ->). apply delivered_in in Y as (m & b & B & ->). cbn in Sx, Sy |- *.
    injection Sx as Ea. injection Sy as Eb. apply indexed_nth in A, B.
    apply (proj1 (NoDup_nth_error (map wi l))); [exact D| |].
    - rewrite length_map. apply nth_error_Some. rewrite A. discriminate.
    - rewrite !nth_error_map, A, B. cbn. rewrite Ea, Eb. reflexivity.
  Qed.

  Lemma delivered_fine (ok_refl : forall v, ok v v) l wcv rcv : forall x, In x (delivered l) -> Fine (Dir l (delivered l) wcv rcv) x.
  Proof.
    intros x X. apply delivered_in in X as (n & y & I & ->). left. exists y. cbn. split; [exact (indexed_in _ _ _ I)|]. auto.
  Qed.

  Lemma delivered_noconf (ok_refl : forall v, ok v v) l wcv rcv : NoDup (map wi l) -> ~ DirConflict ok (Dir l (delivered l) wcv rcv).
  Proof. intros D. apply noconf_dir; [exact D|apply delivered_once, D|apply delivered_fine, ok_refl]. Qed.

  Lemma delivered_sourced l : forall x, In x (delivered l) -> rs x <> None.
  Proof. intros x X. apply delivered_in in X as (n & y & _ & ->). discriminate. Qed.
End Suff.
