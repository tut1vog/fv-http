(** * ES71-ES80 (file ESObsDec): which observation policies can be computed, and the exact maximal one per level

    ES71, three properties of a policy, kept apart.  An [OPol] is a
    predicate on the observation history: by its type it depends only on
    what the front end observes ([Observational]).  That alone does not
    make it decidable or executable: [KS] quantifies over every run with
    the history and is not, as written, a program.  [Decidable]: every
    instance is true or false ([Pol o l \/ ~ Pol o l]); a classical
    logic gives this for free.  [Executable]: a program, a [bool]
    function on histories, reflects it ([Executable]); this is what a
    front end can run.  [ExecOn lv f Pol]: [f] reflects [Pol] on every
    history a run can produce at a point where a retry can be decided,
    the only histories a front end ever asks about.

    ES72, executable policies: [KDb lv] (the [KD] test as a [bool]
    function) reflects [KDP lv] ([kdb_spec]).

    ES73, observation-preserving surgery.  At a level that sees no close
    and no commit ([lcls] and [lcom] false: [O0], [O1]), erase from a run
    every read and every close of one attempt.  What stays is a run
    ([es_surgery]), with the same observation history, the same
    requests and decisions, every other attempt untouched, and the
    erased attempt with nothing read, its read side open, at the
    same write, abort and delivery state.  The hidden events that can
    change without the history or the run's legality noticing are thus
    exactly the attempt's reads and closes; deliveries stay (at [O1]
    they are seen; at [O0] they could go too, but need not).

    ES74-ES75, [O0] and [O1]: [KD] is complete ([es_kd_complete01]): at a
    reachable decision point, [KS] implies [KD]; with [kd_ks] they agree
    ([es_ks_kd01]), and as [KD] reads the same fields at both levels,
    [KS O0] and [KS O1] agree on every reachable history
    ([es_ks_o0_o1], conjecture A).  Deliveries add nothing to retry
    safety: the attempts [O0] cannot clear are written ones, and a
    written attempt's read side may be open whatever was delivered.

    ES76, [O2]: [KD O2] is not complete ([ESObsDecWitness.kd_o2_incomplete]):
    it reads the final delivery count, but what matters is the count when
    the read side closed.  [KD2] adds a flag read off the history
    ([early]): the attempt's read side closed while its request was not
    delivered whole (or not written).  It is sound under the contract
    ([kd2_sound]), and, when the reader accepts every complete request
    ([AccAll]), complete ([es_kd2_complete], by the surgery
    [es_surgery2]: a late close becomes a commit followed by the close).
    What trusted close information adds is thus exactly: an attempt
    closed before its request was delivered whole is dead.

    ES77-ES78, [O3]: [KDb O3] reflects [KS O3] and [SafeRetry]
    ([es_exec_o3]), without the contract.  Executable exact policies:
    [es_exec_o01] ([O0], [O1], contract), [es_exec_o2] ([O2], contract
    and [AccAll]), [es_exec_o3].

    ES79, maximality.  A policy is AMO-sound at a level when every run
    it authorizes, under every schedule, commits each logical request at
    most once ([AMOSound]); one run that happens not to duplicate proves
    nothing.  [SafeRetry]-soundness on the authorized runs ([SoundOn])
    implies it ([es_soundon_amo]).  The converse needs a reader that
    accepts: [ESObsDecWitness.amo_not_safe] gives a reader that never
    accepts, under which every policy is AMO-sound and [KS] is not the
    largest.  With [AccAll] and every logical request writable ([HP]),
    an AMO-sound policy allows a retry only where [SafeRetry] does, on
    every run it authorizes ([es_amo_safe]): a retry past a live attempt
    extends, by back-end steps and one write, to a run with the same
    authorization that commits the request twice.  Authorization is a
    property of the observation history, since retries are seen
    ([zoauth_hist]); hence on every history its runs produce, an
    AMO-sound policy is contained in [KS] ([es_amo_ks]), and [KS] is
    AMO-sound ([es_ks_amo]): the two maximalities coincide.

    Model only: nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDMsg ESClose ESRetry ESRetrySim ESRetryConc ESObs.
Import ListNotations.

(** ** ES71 *)
Definition Decidable (Pol : OPol) : Prop := forall o l, Pol o l \/ ~ Pol o l.
Definition Executable (Pol : OPol) : Type := { f : list oev -> nat -> bool | forall o l, f o l = true <-> Pol o l }.

Lemma executable_decidable Pol : Executable Pol -> Decidable Pol.
Proof. intros (f & Hf) o l. destruct (f o l) eqn:E; [left; apply Hf, E|right; intros H; apply Hf in H; congruence]. Qed.

(** ** ES72 *)
Definition KDP (lv : lvl) : OPol := fun o l => forall v, In v (snd (recon o)) -> v_lid v = l -> KD lv v = true.
Definition KDb (lv : lvl) (o : list oev) (l : nat) : bool :=
  forallb (fun v => negb (Nat.eqb (v_lid v) l) || KD lv v) (snd (recon o)).

Theorem kdb_spec lv o l : KDb lv o l = true <-> KDP lv o l.
Proof.
  unfold KDb, KDP. rewrite forallb_forall. split.
  - intros H v Iv El. specialize (H v Iv). rewrite El, Nat.eqb_refl in H. exact H.
  - intros H v Iv. destruct (Nat.eqb_spec (v_lid v) l) as [El|]; [rewrite (H v Iv El); reflexivity|reflexivity].
Qed.

Definition kd_exec lv : Executable (KDP lv) := exist _ (KDb lv) (kdb_spec lv).

(** ** ES76: the early-close flag *)
Definition earlyv (v : vw) : bool := match v_wl v with None => true | Some n => Nat.ltb (v_dlv v) n end.

Fixpoint earlyf (st : nat * list vw) (o : list oev) (i : nat) : bool :=
  match o with
  | [] => false
  | e :: r => (match e with
               | OClose j => Nat.eqb j i && match nth_error (snd st) i with Some v => earlyv v | None => false end
               | _ => false end) || earlyf (vstep st e) r i
  end.

Definition early (o : list oev) (i : nat) : bool := earlyf (0, []) o i.

Lemma earlyf_app st o1 o2 i : earlyf st (o1 ++ o2) i = earlyf st o1 i || earlyf (fold_left vstep o1 st) o2 i.
Proof. revert st. induction o1 as [|e r IH]; intros st; [reflexivity|]. cbn [app earlyf fold_left]. rewrite IH, orb_assoc. reflexivity. Qed.

Definition KD2 (o : list oev) (i : nat) (v : vw) : bool := KD O2 v || early o i.

Definition KDP2 : OPol := fun o l => forall i v, nth_error (snd (recon o)) i = Some v -> v_lid v = l -> KD2 o i v = true.

Definition KDb2 (o : list oev) (l : nat) : bool :=
  forallb (fun i => match nth_error (snd (recon o)) i with Some v => negb (Nat.eqb (v_lid v) l) || KD2 o i v | None => true end)
          (seq 0 (length (snd (recon o)))).

Theorem kdb2_spec o l : KDb2 o l = true <-> KDP2 o l.
Proof.
  unfold KDb2, KDP2. rewrite forallb_forall. split.
  - intros H i v E El. assert (Ii : In i (seq 0 (length (snd (recon o))))).
    { apply in_seq. split; [lia|]. exact (nth_some_lt _ _ _ E). }
    specialize (H i Ii). rewrite E, El, Nat.eqb_refl in H. exact H.
  - intros H i _. destruct (nth_error (snd (recon o)) i) as [v|] eqn:E; [|reflexivity].
    destruct (Nat.eqb_spec (v_lid v) l) as [El|]; [rewrite (H i v E El); reflexivity|reflexivity].
Qed.

Definition kd2_exec : Executable KDP2 := exist _ KDb2 kdb2_spec.

Section Dec.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.

  Local Abbreviation St := (CompTrace.st A W Q').
  Local Abbreviation Stp := (CompTrace.Step A W Q' wb P mr).
  Local Abbreviation got s := (s_got A W Q' s).
  Local Abbreviation fwds s := (s_fwd A W Q' s).
  Local Abbreviation tl s := (s_tail A W Q' s).
  Local Abbreviation dlv s := (s_dlv A W Q' s).
  Local Abbreviation pos s := (s_pos A W Q' s).
  Local Abbreviation fcl s := (s_fclosed A W Q' s).
  Local Abbreviation bcl s := (s_bclosed A W Q' s).
  Local Abbreviation zat := (zat A W Q').
  Local Abbreviation zs := (zs A W Q' L).
  Local Abbreviation zev := (zev W L).
  Local Abbreviation ZS := (ZS A W Q' L).
  Local Abbreviation ZA := (ZA A W Q').
  Local Abbreviation zc := (zc A W Q' L).
  Local Abbreviation za := (za A W Q' L).
  Local Abbreviation zn := (zn A W Q' L).
  Local Abbreviation zk := (zk A W Q' L).
  Local Abbreviation z_s := (z_s A W Q').
  Local Abbreviation z_cur := (z_cur A W Q').
  Local Abbreviation z_lid := (z_lid A W Q').
  Local Abbreviation z_kind := (z_kind A W Q').
  Local Abbreviation zmove := (zmove A W Q').
  Local Abbreviation zend := (zend A W Q').
  Local Abbreviation zfresh := (zfresh A W Q').
  Local Abbreviation ZStep := (ZStep A W Q' L wb P mr fwd).
  Local Abbreviation ZRun := (ZRun A W Q' L wb P mr fwd).
  Local Abbreviation abs := (abs A W Q' L wb).
  Local Abbreviation babs := (babs A W Q' wb).
  Local Abbreviation Idle := (Idle A W Q').
  Local Abbreviation OH := (ohist A W Q' L wb).
  Local Abbreviation KS := (KS A W Q' L wb P mr fwd).
  Local Abbreviation zview := (zview A W Q' wb).
  Local Abbreviation wl := (wl A W Q' wb).
  Local Abbreviation oback := (ESObs.oback A W Q').
  Local Abbreviation oev_of := (oev_of A W Q' L wb).

  Definition SafeAt (z : zs) (l : nat) : Prop := rp_allow SafeRetry (ra _ _ (abs z)) l.

  (** [f] reflects [Pol] on every history a run produces at a decision point. *)
  Definition ExecOn (lv : lvl) (f : list oev -> nat -> bool) (Pol : OPol) : Prop :=
    forall z h l, ZRun z h -> Idle (za z) -> l < zn z -> (f (OH lv h z) l = true <-> Pol (OH lv h z) l).

  Lemma idle_dec (a : list zat) : Idle a \/ ~ Idle a.
  Proof.
    induction a as [|x a [I|I]]; [left; intros _ []|..].
    - destruct (z_cur x) eqn:C; [right; intros H; rewrite (H x (or_introl eq_refl)) in C; discriminate|].
      left. intros y [<-|Iy]; [exact C|exact (I y Iy)].
    - right. intros H. apply I. intros y Iy. exact (H y (or_intror Iy)).
  Qed.

  (** Away from a decision point [KS] holds vacuously, at every level. *)
  Lemma ks_nondec lv z h l : ZRun z h -> ~ (Idle (za z) /\ l < zn z) -> KS lv (OH lv h z) l.
  Proof.
    intros Rz N z' h' Rz' E I' Lt'. exfalso. apply N.
    apply (proj2 (obseq_decision A W Q' L wb P mr fwd lv z h z' h' l Rz Rz' (eq_sym E))). split; assumption.
  Qed.

  (** ES71: a policy on runs is observational at [lv] when runs with the same history get the same answer;
      every [OPol] read through [ohist] is, by its type. *)
  Definition Observational (lv : lvl) (Pi : zs -> list (zs * zev) -> nat -> Prop) : Prop :=
    forall z h z' h' l, ZRun z h -> ZRun z' h' -> ObsEq A W Q' L wb lv z h z' h' -> (Pi z h l <-> Pi z' h' l).

  Lemma opol_observational lv (Pol : OPol) : Observational lv (fun z h l => Pol (OH lv h z) l).
  Proof. intros z h z' h' l _ _ E. unfold ObsEq in E. rewrite E. reflexivity. Qed.

  Lemma safe_list_dec (a : list zat) l : (forall y, In y (map babs a) -> a_lid y = l -> deadb y = true) \/
    exists x, In x a /\ z_lid x = l /\ deadb (babs x) = false.
  Proof.
    induction a as [|x a [I|(y & Iy & Ey & Dy)]]; [left; intros _ []|..].
    - destruct (Nat.eqb_spec (z_lid x) l) as [El|Nl]; [destruct (deadb (babs x)) eqn:D|].
      + left. intros y [<-|Iy]; [intros _; exact D|exact (I y Iy)].
      + right. exists x. split; [left; reflexivity|split; assumption].
      + left. intros y [<-|Iy]; [intros El; cbn in El; contradiction|exact (I y Iy)].
    - right. exists y. split; [right; exact Iy|split; assumption].
  Qed.

  Lemma safe_at_dec z l : SafeAt z l \/ exists x, In x (za z) /\ z_lid x = l /\ deadb (babs x) = false.
  Proof. exact (safe_list_dec (za z) l). Qed.

  Lemma safe_at_not z l x : In x (za z) -> z_lid x = l -> deadb (babs x) = false -> ~ SafeAt z l.
  Proof. intros Ix El D S. rewrite (S (babs x) (in_map _ _ _ Ix) El) in D. discriminate D. Qed.

  (** ** ES73: erasing an attempt's reads and closes *)
  Definition clr (s : St) : St := CompTrace.St A W Q' (fwds s) (tl s) (fcl s) (dlv s) [] 0 false.
  Definition cl (i j : nat) (s : St) : St := if Nat.eqb j i then clr s else s.
  Definition ar (i j : nat) (x x' : zat) : Prop :=
    z_lid x' = z_lid x /\ z_kind x' = z_kind x /\ z_cur x' = z_cur x /\ z_s x' = cl i j (z_s x).
  Definition Rel1 (i : nat) (a a' : list zat) : Prop :=
    length a' = length a /\ forall j x, nth_error a j = Some x -> exists x', nth_error a' j = Some x' /\ ar i j x x'.

  Lemma cl_fields i j s : fwds (cl i j s) = fwds s /\ tl (cl i j s) = tl s /\ fcl (cl i j s) = fcl s /\ dlv (cl i j s) = dlv s.
  Proof. unfold cl. destruct (Nat.eqb j i); repeat split. Qed.

  Lemma rel1_nth i a a' j x : Rel1 i a a' -> nth_error a j = Some x -> exists x', nth_error a' j = Some x' /\ ar i j x x'.
  Proof. intros (_ & H). exact (H j x). Qed.

  Lemma rel1_none i a a' j : Rel1 i a a' -> nth_error a j = None -> nth_error a' j = None.
  Proof. intros (Ln & _) E. apply nth_error_None in E. apply nth_error_None. lia. Qed.

  Lemma rel1_idle i a a' : Rel1 i a a' -> Idle a -> Idle a'.
  Proof.
    intros Rl I y Iy. apply In_nth_error in Iy as (j & Ej).
    destruct (nth_error a j) as [x|] eqn:E; [|rewrite (rel1_none i a a' j Rl E) in Ej; discriminate].
    destruct (rel1_nth i a a' j x Rl E) as (x' & E' & _ & _ & Cu & _). rewrite Ej in E'. injection E' as ->.
    rewrite Cu. exact (I x (nth_error_In _ _ E)).
  Qed.

  Lemma rel1_app i a a' y y' : Rel1 i a a' -> ar i (length a) y y' -> Rel1 i (a ++ [y]) (a' ++ [y']).
  Proof.
    intros (Ln & H) Ay. split; [rewrite !length_app; cbn; lia|]. intros j x E.
    apply nth_app_inv in E as [E|(-> & ->)].
    - destruct (H j x E) as (x' & E' & Ax). exists x'. split; [exact (nth_app_old _ _ _ _ E')|exact Ax].
    - exists y'. split; [rewrite nth_error_app2, Ln, Nat.sub_diag by lia; reflexivity|exact Ay].
  Qed.

  Lemma rel1_upd i a a' j x x' y y' : Rel1 i a a' -> nth_error a j = Some x -> nth_error a' j = Some x' -> ar i j y y' ->
    Rel1 i (upd a j y) (upd a' j y').
  Proof.
    intros (Ln & H) E E' Ay. pose proof (nth_some_lt _ _ _ E) as Lj. pose proof (nth_some_lt _ _ _ E') as Lj'.
    split; [rewrite !upd_length by lia; exact Ln|]. intros m z0 Em. rewrite nth_upd in Em |- * by lia.
    destruct (Nat.eqb_spec m j) as [->|]; [injection Em as <-; exists y'; split; [reflexivity|exact Ay]|exact (H m z0 Em)].
  Qed.

  Lemma rel1_upd_left i a a' j x x' y : Rel1 i a a' -> nth_error a j = Some x -> nth_error a' j = Some x' -> ar i j y x' ->
    Rel1 i (upd a j y) a'.
  Proof. intros Rl E E' Ay. rewrite <- (upd_same a' j x' E'). exact (rel1_upd i a a' j x x' y x' Rl E E' Ay). Qed.

  Lemma ar_wl i j x x' : ar i j x x' -> wl x' = wl x.
  Proof. intros (_ & _ & _ & Es). unfold wl, ESObs.wl. rewrite Es, (proj1 (cl_fields i j (z_s x))). reflexivity. Qed.

  Lemma ar_dlv i j x x' : ar i j x x' -> dlv (z_s x') = dlv (z_s x).
  Proof. intros (_ & _ & _ & Es). rewrite Es. exact (proj2 (proj2 (proj2 (cl_fields i j (z_s x))))). Qed.

  Lemma oev_rel lv i z e z1 z' z1' : lcls lv = false -> lcom lv = false ->
    Rel1 i (za z) (za z') -> Rel1 i (za z1) (za z1') -> oev_of lv z e z1 = oev_of lv z' e z1'.
  Proof.
    intros C1 C2 Ra Rb. destruct e as [q| |l|j|j k|j e|j]; try reflexivity; cbn [oev_of ESObs.oev_of].
    - destruct (nth_error (za z1) j) as [x|] eqn:E; [|rewrite (rel1_none _ _ _ _ Rb E); reflexivity].
      destruct (rel1_nth _ _ _ _ _ Rb E) as (x' & -> & Ax). change (ESObs.wl A W Q' wb x) with (wl x).
      change (ESObs.wl A W Q' wb x') with (wl x'). rewrite (ar_wl _ _ _ _ Ax). reflexivity.
    - destruct (nth_error (za z) j) as [x|] eqn:E; [|rewrite (rel1_none _ _ _ _ Ra E); reflexivity].
      destruct (rel1_nth _ _ _ _ _ Ra E) as (x' & -> & Ax).
      destruct (nth_error (za z1) j) as [x1|] eqn:E1; [|rewrite (rel1_none _ _ _ _ Rb E1); reflexivity].
      destruct (rel1_nth _ _ _ _ _ Rb E1) as (x1' & -> & Ax1).
      unfold ESObs.oback. rewrite C1, C2, (ar_dlv _ _ _ _ Ax), (ar_dlv _ _ _ _ Ax1). reflexivity.
  Qed.

  Definition keepe (e : CompTrace.ev W) : Prop := match e with ERead _ | EBClose _ => False | _ => True end.

  Lemma cl_step i j s e s1 : Stp s e s1 -> (j = i -> keepe e) -> Stp (cl i j s) e (cl i j s1).
  Proof.
    intros St K. unfold cl. destruct (Nat.eqb_spec j i) as [->|]; [|exact St].
    specialize (K eq_refl). destruct St; cbn in K |- *; try contradiction.
    - apply SWrite; assumption.
    - apply SAbort; assumption.
    - apply SDeliver; assumption.
  Qed.

  Lemma clr_back s e s1 : Stp s e s1 -> ~ keepe e -> clr s1 = clr s.
  Proof. intros St K. destruct St; cbn in K |- *; try (exfalso; exact (K I)); reflexivity. Qed.

  Lemma ar_fresh i j l k : ar i j (zfresh l k) (zfresh l k).
  Proof. repeat split. unfold cl. destruct (Nat.eqb j i); reflexivity. Qed.

  Theorem es_surgery lv i z h : lcls lv = false -> lcom lv = false -> ZRun z h ->
    exists z' h', ZRun z' h' /\ OH lv h' z' = OH lv h z /\ zc z' = zc z /\ zn z' = zn z /\ Rel1 i (za z) (za z').
  Proof.
    intros C1 C2. induction 1 as [|z z1 h e Zr IH St].
    { exists (zinit A W Q' L), []. split; [constructor|]. split; [reflexivity|]. repeat split. intros j x E. destruct j; discriminate E. }
    destruct IH as ([c' n' a' k'] & h' & Zr' & Eo & Ec & En & Rl). cbn [ESRetryConc.zc ESRetryConc.zn ESRetryConc.za] in Ec, En, Rl.
    (* a kept step: the same event from the surgered state *)
    assert (Keep : forall z1', ZStep (ZS c' n' a' k') e z1' -> zc z1' = zc z1 -> zn z1' = zn z1 -> Rel1 i (za z1) (za z1') ->
              exists z'' h'', ZRun z'' h'' /\ OH lv h'' z'' = OH lv (h ++ [(z, e)]) z1 /\ zc z'' = zc z1 /\ zn z'' = zn z1 /\
                              Rel1 i (za z1) (za z'')).
    { intros z1' St' E1 E2 R1. exists z1', (h' ++ [(ZS c' n' a' k', e)]). split; [exact (ZRS _ _ _ _ _ _ _ _ _ _ _ _ Zr' St')|].
      split; [|split; [exact E1|split; [exact E2|exact R1]]]. rewrite !ohist_snoc, Eo. f_equal. symmetry.
      exact (oev_rel lv i z e z1 (ZS c' n' a' k') z1' C1 C2 Rl R1). }
    (* a skipped step *)
    assert (Skip : oev_of lv z e z1 = [] -> zc z1 = zc z -> zn z1 = zn z -> Rel1 i (za z1) a' ->
              exists z'' h'', ZRun z'' h'' /\ OH lv h'' z'' = OH lv (h ++ [(z, e)]) z1 /\ zc z'' = zc z1 /\ zn z'' = zn z1 /\
                              Rel1 i (za z1) (za z'')).
    { intros Oe E1 E2 R1. exists (ZS c' n' a' k'), h'. split; [exact Zr'|]. rewrite ohist_snoc, Oe, app_nil_r, Eo.
      split; [reflexivity|]. cbn. rewrite E1, E2. split; [exact Ec|split; [exact En|exact R1]]. }
    destruct St as [c n a k q|c n a k Id Ln|c n a k l Id Ll|c n a k j x r s' E Cu F0 Er Sw
                   |c n a k j x r k0 s' E Cu F0 Er Sa|c n a k j x e s' E B Sb Eg|c n a k j x q s' E Sr Eg
                   |c n a k j x E Cu]; cbn [ESRetryConc.zc ESRetryConc.zn ESRetryConc.za] in *; subst c' n'.
    - apply (Keep (ZS (c ++ [q]) n a' k')); [constructor|reflexivity|reflexivity|exact Rl].
    - apply (Keep (ZS c (S n) (a' ++ [zfresh n AFirst]) k')); [constructor; [exact (rel1_idle i a a' Rl Id)|exact Ln]|reflexivity|reflexivity|].
      apply rel1_app; [exact Rl|apply ar_fresh].
    - apply (Keep (ZS c n (a' ++ [zfresh l ARetry]) k')); [constructor; [exact (rel1_idle i a a' Rl Id)|exact Ll]|reflexivity|reflexivity|].
      apply rel1_app; [exact Rl|apply ar_fresh].
    - destruct (rel1_nth _ _ _ _ _ Rl E) as (x' & E' & Ax). pose proof Ax as (Al & Ak & Ac & As).
      apply (Keep (ZS c n (upd a' j (zmove x' (cl i j s'))) k')); [|reflexivity|reflexivity|].
      + apply (ZWrite _ _ _ _ wb P mr fwd c n a' k' j x' r); [exact E'|congruence|rewrite As, (proj1 (cl_fields i j _)); exact F0|congruence|].
        rewrite As. apply cl_step; [exact Sw|intros _; exact I].
      + apply (rel1_upd _ _ _ _ _ _ _ _ Rl E E'). unfold ar; cbn. repeat split; assumption.
    - destruct (rel1_nth _ _ _ _ _ Rl E) as (x' & E' & Ax). pose proof Ax as (Al & Ak & Ac & As).
      apply (Keep (ZS c n (upd a' j (zmove x' (cl i j s'))) k')); [|reflexivity|reflexivity|].
      + apply (ZAbort _ _ _ _ wb P mr fwd c n a' k' j x' r k0); [exact E'|congruence|rewrite As, (proj1 (cl_fields i j _)); exact F0|congruence|].
        rewrite As. apply cl_step; [exact Sa|intros _; exact I].
      + apply (rel1_upd _ _ _ _ _ _ _ _ Rl E E'). unfold ar; cbn. repeat split; assumption.
    - destruct (rel1_nth _ _ _ _ _ Rl E) as (x' & E' & Ax). pose proof Ax as (Al & Ak & Ac & As).
      assert (Kd : (j = i -> keepe e) \/ (j = i /\ ~ keepe e)).
      { destruct (Nat.eqb_spec j i) as [->|N]; [|left; intros H; contradiction].
        destruct e; cbn; [left; intros _; exact I|left; intros _; exact I|left; intros _; exact I|right; split; auto|right; split; auto]. }
      destruct Kd as [Kd|(-> & Kd)].
      + apply (Keep (ZS c n (upd a' j (zmove x' (cl i j s'))) k')); [|reflexivity|reflexivity|].
        * apply (ZBack _ _ _ _ wb P mr fwd c n a' k' j x' e); [exact E'|exact B|rewrite As; exact (cl_step i j _ _ _ Sb Kd)|].
          rewrite As. unfold cl. destruct (Nat.eqb j i); [reflexivity|exact Eg].
        * apply (rel1_upd _ _ _ _ _ _ _ _ Rl E E'). unfold ar; cbn. repeat split; assumption.
      + apply Skip; [|reflexivity|reflexivity|].
        * cbn [oev_of ESObs.oev_of ESRetryConc.za]. rewrite E, nth_upd, Nat.eqb_refl by exact (nth_some_lt _ _ _ E). unfold ESObs.oback. rewrite C1, C2. cbn [z_s zmove ESRetryConc.zmove ESRetryConc.z_s].
          assert (Dl : dlv s' = dlv (z_s x)).
          { destruct Sb; cbn in Kd |- *; try (exfalso; exact (Kd I)); reflexivity. }
          rewrite Dl, Nat.eqb_refl, andb_false_r. reflexivity.
        * apply (rel1_upd_left _ _ _ _ _ _ _ Rl E E'). unfold ar, cl in *; cbn. rewrite Nat.eqb_refl in As |- *.
          rewrite (clr_back _ _ _ Sb Kd). repeat split; assumption.
    - destruct (rel1_nth _ _ _ _ _ Rl E) as (x' & E' & Ax). pose proof Ax as (Al & Ak & Ac & As).
      destruct (Nat.eqb_spec j i) as [->|N].
      + apply Skip; [|reflexivity|reflexivity|].
        * cbn [oev_of ESObs.oev_of ESRetryConc.za]. rewrite E, nth_upd, Nat.eqb_refl by exact (nth_some_lt _ _ _ E). unfold ESObs.oback. rewrite C1, C2.
          cbn [z_s zmove ESRetryConc.zmove ESRetryConc.z_s].
          destruct (stp_commit _ _ _ _ _ _ _ _ _ Sr Eg) as (_ & Dl & _). rewrite Dl, Nat.eqb_refl, andb_false_r. reflexivity.
        * apply (rel1_upd_left _ _ _ _ _ _ _ Rl E E'). unfold ar, cl in *; cbn. rewrite Nat.eqb_refl in As |- *.
          rewrite (clr_back _ _ _ Sr (fun H => H)). repeat split; assumption.
      + assert (Es : z_s x' = z_s x) by (rewrite As; unfold cl; destruct (Nat.eqb_spec j i); [contradiction|reflexivity]).
        apply (Keep (ZS c n (upd a' j (zmove x' s')) (k' ++ [(j, q)]))); [|reflexivity|reflexivity|].
        * apply (ZCommit _ _ _ _ wb P mr fwd c n a' k' j x' q s'); [exact E'|rewrite Es; exact Sr|rewrite Es; exact Eg].
        * apply (rel1_upd _ _ _ _ _ _ _ _ Rl E E'). unfold ar, cl; cbn. destruct (Nat.eqb_spec j i); [contradiction|].
          repeat split; assumption.
    - destruct (rel1_nth _ _ _ _ _ Rl E) as (x' & E' & Ax). pose proof Ax as (Al & Ak & Ac & As).
      apply (Keep (ZS c n (upd a' j (zend x')) k')); [|reflexivity|reflexivity|].
      + apply (ZEnd _ _ _ _ wb P mr fwd c n a' k' j x'); [exact E'|congruence].
      + apply (rel1_upd _ _ _ _ _ _ _ _ Rl E E'). unfold ar; cbn. repeat split; assumption.
  Qed.

  (** ** ES74-ES75: [O0] and [O1] *)
  Theorem es_kd_complete01 lv z h l : lcls lv = false -> lcom lv = false -> ZRun z h -> Idle (za z) -> l < zn z ->
    KS lv (OH lv h z) l -> KDP lv (OH lv h z) l.
  Proof.
    intros C1 C2 Zr I Lt K v Iv El. rewrite (es_recon A W Q' L wb P mr fwd lv z h Zr) in Iv. unfold vst in Iv. cbn [snd] in Iv.
    apply in_map_iff in Iv as (x & <- & Ix). destruct (KD lv (zview lv x)) eqn:Kx; [reflexivity|exfalso].
    pose proof (I x Ix) as Cx. apply In_nth_error in Ix as (i & Ei).
    destruct (es_surgery lv i z h C1 C2 Zr) as (z' & h' & Zr' & Eo & Ec & En & Rl).
    destruct (rel1_nth _ _ _ _ _ Rl Ei) as (x' & Ei' & Al & Ak & Ac & As).
    apply (safe_at_not z' l x' (nth_error_In _ _ Ei')); [rewrite Al; exact El| |].
    - unfold KD, zview in Kx. rewrite C1, C2 in Kx. rewrite Cx in Kx.
      destruct (ldlv lv); cbn [andb orb negb v_ab v_cur v_wl v_bcl v_dlv] in Kx; rewrite ?orb_false_r in Kx;
        apply orb_false_iff in Kx as (F & Wn).
      all: unfold babs, deadb, cst; cbn [a_st a_rcl]; rewrite As; unfold cl, clr; rewrite Nat.eqb_refl; cbn.
      all: unfold wl, ESObs.wl in Wn; destruct (fwds (z_s x)) as [|w r]; [discriminate Wn|]; destruct (Nat.leb _ _); reflexivity.
    - apply (K z' h' Zr' (eq_trans Eo eq_refl)); [exact (rel1_idle i _ _ Rl I)|rewrite En; exact Lt].
  Qed.

  Lemma kd01 x : KD O0 (zview O0 x) = KD O1 (zview O1 x).
  Proof. reflexivity. Qed.

  (** ** ES77: [O3], without the contract *)
  Theorem es_exec_o3 : ExecOn O3 (KDb O3) (KS O3).
  Proof.
    intros z h l Zr I Lt. rewrite kdb_spec, (es_o3_exact A W Q' L wb P mr fwd z h l Zr I Lt), safe_view.
    unfold KDP. rewrite (es_recon A W Q' L wb P mr fwd O3 z h Zr). reflexivity.
  Qed.

  Corollary es_o3_safe z h l : ZRun z h -> Idle (za z) -> l < zn z -> (KDb O3 (OH O3 h z) l = true <-> SafeAt z l).
  Proof. intros Zr I Lt. rewrite (es_exec_o3 z h l Zr I Lt). exact (es_o3_exact A W Q' L wb P mr fwd z h l Zr I Lt). Qed.

  Section Contract01.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    Theorem es_ks_kd01 lv z h l : lcls lv = false -> lcom lv = false -> ZRun z h -> Idle (za z) -> l < zn z ->
      (KS lv (OH lv h z) l <-> KDP lv (OH lv h z) l).
    Proof.
      intros C1 C2 Zr I Lt. split; [exact (es_kd_complete01 lv z h l C1 C2 Zr I Lt)|].
      exact (kd_ks A W Q Q' L wb view R P mr fwd Hf Hs lv _ l).
    Qed.

    Theorem es_exec_o01 lv : lv = O0 \/ lv = O1 -> ExecOn lv (KDb lv) (KS lv).
    Proof.
      intros Hl z h l Zr I Lt. rewrite kdb_spec. symmetry.
      destruct Hl as [->| ->]; [exact (es_ks_kd01 O0 z h l eq_refl eq_refl Zr I Lt)|exact (es_ks_kd01 O1 z h l eq_refl eq_refl Zr I Lt)].
    Qed.

    (** ES74, on every reachable history (the review's conjecture A). *)
    Theorem es_ks_o0_o1 z h l : ZRun z h -> (KS O0 (OH O0 h z) l <-> KS O1 (OH O1 h z) l).
    Proof.
      intros Zr. destruct (idle_dec (za z)) as [I|I]; [destruct (Nat.ltb_spec l (zn z)) as [Lt|Ge]|].
      - rewrite (es_ks_kd01 O0 z h l eq_refl eq_refl Zr I Lt), (es_ks_kd01 O1 z h l eq_refl eq_refl Zr I Lt).
        unfold KDP. rewrite (es_recon A W Q' L wb P mr fwd O0 z h Zr), (es_recon A W Q' L wb P mr fwd O1 z h Zr).
        unfold vst. cbn [snd]. split; intros H v Iv El; apply in_map_iff in Iv as (x & <- & Ix).
        + rewrite <- kd01. apply H; [exact (in_map _ _ _ Ix)|exact El].
        + rewrite kd01. apply H; [exact (in_map _ _ _ Ix)|exact El].
      - split; intros _; apply ks_nondec; auto; lia.
      - split; intros _; apply ks_nondec; auto; tauto.
    Qed.
  End Contract01.

  (** ** ES76: [O2] *)
  (** What one step does to attempt [i]. *)
  Lemma step_at z e z1 i x1 : ZStep z e z1 -> nth_error (za z1) i = Some x1 ->
    (nth_error (za z) i = None /\ z_s x1 = CompTrace.init A W Q' /\ z_cur x1 = true) \/
    exists x, nth_error (za z) i = Some x /\ z_lid x1 = z_lid x /\ z_kind x1 = z_kind x /\
      ((z_s x1 = z_s x /\ (z_cur x1 = true -> z_cur x = true)) \/
       (exists e0, e = ZEBack W L i e0 /\ zbev W e0 /\ Stp (z_s x) e0 (z_s x1) /\ got (z_s x1) = got (z_s x)) \/
       (exists q, e = ZEBack W L i (ERead W) /\ Stp (z_s x) (ERead W) (z_s x1) /\ got (z_s x1) = got (z_s x) ++ [q]) \/
       (exists w, e = ZEWrite W L i /\ fwds (z_s x) = [] /\ Stp (z_s x) (EWrite W w) (z_s x1)) \/
       (exists w k0, e = ZEAbort W L i k0 /\ fwds (z_s x) = [] /\ Stp (z_s x) (EAbort W w k0) (z_s x1))).
  Proof.
    intros St E1. destruct St as [c n a k q|c n a k Id Ln|c n a k l Id Ll|c n a k j x r s' E Cu F0 Er Sw
                   |c n a k j x r k0 s' E Cu F0 Er Sa|c n a k j x e s' E B Sb Eg|c n a k j x q s' E Sr Eg
                   |c n a k j x E Cu]; cbn [ESRetryConc.za] in *.
    - right. exists x1. repeat split; auto.
    - apply nth_app_inv in E1 as [E1|(-> & ->)]; [right; exists x1; repeat split; auto|].
      left. repeat split. apply nth_error_None. lia.
    - apply nth_app_inv in E1 as [E1|(-> & ->)]; [right; exists x1; repeat split; auto|].
      left. repeat split. apply nth_error_None. lia.
    - rewrite nth_upd in E1 by exact (nth_some_lt _ _ _ E). destruct (Nat.eqb_spec i j) as [->|N].
      + injection E1 as <-. right. exists x. split; [exact E|]. split; [reflexivity|]. split; [reflexivity|].
        right; right; right; left. exists (fwd r). repeat split; assumption.
      + right. exists x1. repeat split; auto.
    - rewrite nth_upd in E1 by exact (nth_some_lt _ _ _ E). destruct (Nat.eqb_spec i j) as [->|N].
      + injection E1 as <-. right. exists x. split; [exact E|]. split; [reflexivity|]. split; [reflexivity|].
        right; right; right; right. exists (fwd r), k0. repeat split; assumption.
      + right. exists x1. repeat split; auto.
    - rewrite nth_upd in E1 by exact (nth_some_lt _ _ _ E). destruct (Nat.eqb_spec i j) as [->|N].
      + injection E1 as <-. right. exists x. split; [exact E|]. split; [reflexivity|]. split; [reflexivity|].
        right; left. exists e. repeat split; assumption.
      + right. exists x1. repeat split; auto.
    - rewrite nth_upd in E1 by exact (nth_some_lt _ _ _ E). destruct (Nat.eqb_spec i j) as [->|N].
      + injection E1 as <-. right. exists x. split; [exact E|]. split; [reflexivity|]. split; [reflexivity|].
        right; right; left. exists q. repeat split; assumption.
      + right. exists x1. repeat split; auto.
    - rewrite nth_upd in E1 by exact (nth_some_lt _ _ _ E). destruct (Nat.eqb_spec i j) as [->|N].
      + injection E1 as <-. right. exists x. split; [exact E|]. split; [reflexivity|]. split; [reflexivity|].
        left. split; [reflexivity|cbn; discriminate].
      + right. exists x1. repeat split; auto.
  Qed.

  Lemma stp_dlv_bcl s e s1 : Stp s e s1 -> dlv s <> dlv s1 -> bcl s1 = bcl s.
  Proof. intros St N. destruct St; cbn in *; try reflexivity; contradiction. Qed.

  Lemma stp_bcl_mono s e s1 : Stp s e s1 -> bcl s = true -> bcl s1 = true /\ got s1 = got s.
  Proof. intros St B. destruct St; cbn in *; try congruence; split; auto. Qed.

  Lemma stp_keep s e s1 : Stp s e s1 -> (forall w, e <> EWrite W w) -> (forall w k, e <> EAbort W w k) ->
    fwds s1 = fwds s /\ tl s1 = tl s /\ fcl s1 = fcl s.
  Proof. intros St N1 N2. destruct St; cbn; try (exfalso; eapply N1; reflexivity); try (exfalso; eapply N2; reflexivity); auto. Qed.

  (** At [O2] the close of attempt [i] is seen, with the view just before it. *)
  Lemma earlyf_nil st os i : (forall j, ~ In (OClose j) os) -> earlyf st os i = false.
  Proof.
    revert st. induction os as [|o r IH]; intros st N; [reflexivity|]. cbn [earlyf].
    rewrite IH by (intros j Ij; exact (N j (or_intror Ij))).
    destruct o; try reflexivity. exfalso. exact (N i0 (or_introl eq_refl)).
  Qed.

  Lemma early_step z e z1 i : ZStep z e z1 ->
    (earlyf (vst A W Q' L wb O2 z) (oev_of O2 z e z1) i = true <->
     exists x x1, nth_error (za z) i = Some x /\ nth_error (za z1) i = Some x1 /\ bcl (z_s x) = false /\ bcl (z_s x1) = true /\
                  earlyv (zview O2 x) = true).
  Proof.
    intros St. destruct St as [c n a k q|c n a k Id Ln|c n a k l Id Ll|c n a k j x r s' E Cu F0 Er Sw
                   |c n a k j x r k0 s' E Cu F0 Er Sa|c n a k j x e s' E B Sb Eg|c n a k j x q s' E Sr Eg
                   |c n a k j x E Cu]; cbn [oev_of ESObs.oev_of ESRetryConc.za].
    - split; [discriminate|]. intros (x & x1 & E & E1 & B & B1 & _). congruence.
    - split; [discriminate|]. intros (x & x1 & E & E1 & B & B1 & _). rewrite (nth_app_old _ _ _ _ E) in E1. congruence.
    - split; [discriminate|]. intros (x & x1 & E & E1 & B & B1 & _). rewrite (nth_app_old _ _ _ _ E) in E1. congruence.
    - split.
      + intros H. rewrite earlyf_nil in H; [discriminate|]. intros m. destruct (nth_error (upd a j (zmove x s')) j) as [y|]; [destruct (wl y)|]; cbn; intuition discriminate.
      + intros (y & y1 & Ey & Ey1 & By & B1 & _). rewrite nth_upd in Ey1 by exact (nth_some_lt _ _ _ E).
        destruct (Nat.eqb_spec i j) as [->|]; [|congruence]. injection Ey1 as <-. rewrite E in Ey. injection Ey as <-.
        cbn in B1. destruct (stp_write _ _ _ _ _ _ _ _ _ Sw) as (_ & _ & _ & _ & _ & _ & Eb). congruence.
    - split; [discriminate|].
      intros (y & y1 & Ey & Ey1 & By & B1 & _). rewrite nth_upd in Ey1 by exact (nth_some_lt _ _ _ E).
      destruct (Nat.eqb_spec i j) as [->|]; [|congruence]. injection Ey1 as <-. rewrite E in Ey. injection Ey as <-.
      cbn in B1. destruct (stp_abort _ _ _ _ _ _ _ _ _ _ Sa) as (_ & _ & _ & _ & Eb). congruence.
    - rewrite E, nth_upd, Nat.eqb_refl by exact (nth_some_lt _ _ _ E). unfold ESObs.oback. cbn [ldlv lcls lcom O2 z_s zmove ESRetryConc.zmove ESRetryConc.z_s].
      pose proof (stp_dlv_bcl _ _ _ Sb) as Db.
      destruct (Nat.eqb (dlv (z_s x)) (dlv s')) eqn:Dq.
      + cbn [negb andb app].
        destruct (bcl (z_s x)) eqn:Bx, (bcl s') eqn:Bs; cbn [negb andb app earlyf].
        * split; [discriminate|]. intros (y & y1 & Ey & Ey1 & By & B1 & _). rewrite nth_upd in Ey1 by exact (nth_some_lt _ _ _ E).
          destruct (Nat.eqb_spec i j) as [->|]; [congruence|]. congruence.
        * split; [discriminate|]. intros (y & y1 & Ey & Ey1 & By & B1 & _). rewrite nth_upd in Ey1 by exact (nth_some_lt _ _ _ E).
          destruct (Nat.eqb_spec i j) as [->|]; [congruence|]. congruence.
        * rewrite orb_false_r. unfold vst. cbn [snd ESRetryConc.za]. rewrite nth_error_map. split.
          { intros H. destruct (Nat.eqb_spec j i) as [->|]; [|discriminate H]. rewrite E in H. cbn in H.
            exists x, (zmove x s'). rewrite nth_upd, Nat.eqb_refl by exact (nth_some_lt _ _ _ E). repeat split; assumption. }
          { intros (y & y1 & Ey & Ey1 & By & B1 & Ev). rewrite nth_upd in Ey1 by exact (nth_some_lt _ _ _ E).
            destruct (Nat.eqb_spec i j) as [->|]; [|congruence]. rewrite Nat.eqb_refl, Ey. exact Ev. }
        * split; [discriminate|]. intros (y & y1 & Ey & Ey1 & By & B1 & _). rewrite nth_upd in Ey1 by exact (nth_some_lt _ _ _ E).
          destruct (Nat.eqb_spec i j) as [->|]; [|congruence]. injection Ey1 as <-. rewrite E in Ey. injection Ey as <-. cbn in B1. congruence.
      + apply Nat.eqb_neq in Dq. pose proof (Db Dq) as Bq. rewrite Bq, andb_negb_l. cbn [negb andb app earlyf].
        rewrite orb_false_l. split; [discriminate|].
        intros (y & y1 & Ey & Ey1 & By & B1 & _). rewrite nth_upd in Ey1 by exact (nth_some_lt _ _ _ E).
        destruct (Nat.eqb_spec i j) as [->|]; [|congruence]. injection Ey1 as <-. rewrite E in Ey. injection Ey as <-. cbn in B1. congruence.
    - rewrite E, nth_upd, Nat.eqb_refl by exact (nth_some_lt _ _ _ E). unfold ESObs.oback. cbn [ldlv lcls lcom O2 z_s zmove ESRetryConc.zmove ESRetryConc.z_s].
      destruct (stp_commit _ _ _ _ _ _ _ _ _ Sr Eg) as (_ & Dl & Bx). rewrite Dl, Nat.eqb_refl, Bx. cbn [negb andb app].
      destruct (bcl s') eqn:Bs; cbn [andb app earlyf].
      + rewrite orb_false_r. unfold vst. cbn [snd ESRetryConc.za]. rewrite nth_error_map. split.
        { intros H. destruct (Nat.eqb_spec j i) as [->|]; [|discriminate H]. rewrite E in H. cbn in H.
          exists x, (zmove x s'). rewrite nth_upd, Nat.eqb_refl by exact (nth_some_lt _ _ _ E). repeat split; assumption. }
        { intros (y & y1 & Ey & Ey1 & By & B1 & Ev). rewrite nth_upd in Ey1 by exact (nth_some_lt _ _ _ E).
          destruct (Nat.eqb_spec i j) as [->|]; [|congruence]. rewrite Nat.eqb_refl, Ey. exact Ev. }
      + split; [discriminate|]. intros (y & y1 & Ey & Ey1 & By & B1 & _). rewrite nth_upd in Ey1 by exact (nth_some_lt _ _ _ E).
        destruct (Nat.eqb_spec i j) as [->|]; [|congruence]. injection Ey1 as <-. cbn in B1. congruence.
    - split; [discriminate|]. intros (y & y1 & Ey & Ey1 & By & B1 & _). rewrite nth_upd in Ey1 by exact (nth_some_lt _ _ _ E).
      destruct (Nat.eqb_spec i j) as [->|]; [|congruence]. injection Ey1 as <-. rewrite E in Ey. injection Ey as <-. cbn in B1. congruence.
  Qed.

  Lemma early_snoc z h e z1 i : ZRun z h ->
    early (OH O2 (h ++ [(z, e)]) z1) i = early (OH O2 h z) i || earlyf (vst A W Q' L wb O2 z) (oev_of O2 z e z1) i.
  Proof.
    intros Zr. unfold early. rewrite ohist_snoc, earlyf_app. f_equal.
    change (fold_left vstep (OH O2 h z) (0, [])) with (recon (OH O2 h z)). rewrite (es_recon A W Q' L wb P mr fwd O2 z h Zr). reflexivity.
  Qed.

  Lemma at_facts e i x x1 :
    ((z_s x1 = z_s x /\ (z_cur x1 = true -> z_cur x = true)) \/
     (exists e0, e = ZEBack W L i e0 /\ zbev W e0 /\ Stp (z_s x) e0 (z_s x1) /\ got (z_s x1) = got (z_s x)) \/
     (exists q, e = ZEBack W L i (ERead W) /\ Stp (z_s x) (ERead W) (z_s x1) /\ got (z_s x1) = got (z_s x) ++ [q]) \/
     (exists w, e = ZEWrite W L i /\ fwds (z_s x) = [] /\ Stp (z_s x) (EWrite W w) (z_s x1)) \/
     (exists w k0, e = ZEAbort W L i k0 /\ fwds (z_s x) = [] /\ Stp (z_s x) (EAbort W w k0) (z_s x1))) ->
    (fwds (z_s x1) = fwds (z_s x) \/ (fwds (z_s x) = [] /\ exists w, fwds (z_s x1) = [w])) /\
    (bcl (z_s x) = true -> bcl (z_s x1) = true /\ got (z_s x1) = got (z_s x)) /\
    (fcl (z_s x1) = false -> fcl (z_s x) = false) /\ (got (z_s x1) = [] -> got (z_s x) = []) /\
    (bcl (z_s x) = false -> bcl (z_s x1) = true -> fwds (z_s x1) = fwds (z_s x) /\ dlv (z_s x1) = dlv (z_s x) /\
       tl (z_s x1) = tl (z_s x) /\ fcl (z_s x1) = fcl (z_s x)).
  Proof.
    intros [(Es & _)|[(e0 & -> & B & Sb & Eg)|[(q & -> & Sr & Eg)|[(w & -> & F0 & Sw)|(w & k0 & -> & F0 & Sa)]]]].
    - rewrite Es. repeat split; auto; try (intros; congruence).
    - destruct (stp_bev _ _ _ _ _ _ _ _ _ Sb B) as (Ef & Efc & Et & _).
      split; [left; exact Ef|]. split; [intros Bx; split; [exact (proj1 (stp_bcl_mono _ _ _ Sb Bx))|exact Eg]|].
      split; [rewrite Efc; auto|]. split; [rewrite Eg; auto|]. intros Bx B1. split; [exact Ef|]. split; [|split; assumption].
      destruct (Nat.eq_dec (dlv (z_s x)) (dlv (z_s x1))) as [D|D]; [auto|]. rewrite (stp_dlv_bcl _ _ _ Sb D) in B1. congruence.
    - destruct (stp_commit _ _ _ _ _ _ _ _ _ Sr Eg) as (Ef & Dl & Bx).
      destruct (stp_keep _ _ _ Sr (fun w H => ltac:(discriminate H)) (fun w k H => ltac:(discriminate H))) as (_ & Et & Efc).
      repeat split; auto; try congruence. intros G. rewrite Eg in G. destruct (got (z_s x)); discriminate G.
    - destruct (stp_write _ _ _ _ _ _ _ _ _ Sw) as (Ef & Eg & Fc & Fc' & Et & Dl & Eb).
      split; [right; split; [exact F0|exists w; rewrite Ef, F0; reflexivity]|]. repeat split; try congruence.
    - destruct (stp_abort _ _ _ _ _ _ _ _ _ _ Sa) as (Ef & Eg & Fc & Fc' & Eb).
      repeat split; try congruence. left; exact Ef.
  Qed.

  Lemma step_nth z e z1 i x : ZStep z e z1 -> nth_error (za z) i = Some x -> exists x1, nth_error (za z1) i = Some x1.
  Proof.
    intros St E. assert (L1 : length (za z) <= length (za z1)).
    { destruct St; cbn [ESRetryConc.za]; rewrite ?length_app, ?upd_length by (eapply nth_some_lt; eassumption); cbn; lia. }
    destruct (nth_error (za z1) i) as [x1|] eqn:E1; [exists x1; reflexivity|].
    apply nth_error_None in E1. pose proof (nth_some_lt _ _ _ E). lia.
  Qed.

  (** A read side closed while nothing or not all was written... is seen at [O2]. *)
  Lemma early_close z h : ZRun z h -> forall i x, nth_error (za z) i = Some x -> bcl (z_s x) = true -> fwds (z_s x) = [] ->
    early (OH O2 h z) i = true.
  Proof.
    induction 1 as [|z z1 h e Zr IH St]; [intros i x E; destruct i; discriminate E|].
    intros i x1 E1 B1 F1. rewrite (early_snoc z h e z1 i Zr).
    destruct (step_at z e z1 i x1 St E1) as [(_ & Es & _)|(x & E & _ & _ & D)]; [rewrite Es in B1; discriminate B1|].
    destruct (at_facts e i x x1 D) as (Ff & Bm & _ & _ & Fl).
    assert (F0 : fwds (z_s x) = []) by (destruct Ff as [Ff|(F0 & _)]; [congruence|exact F0]).
    destruct (bcl (z_s x)) eqn:B0; [rewrite (IH i x E B0 F0); reflexivity|].
    apply orb_true_iff. right. apply (early_step z e z1 i St). exists x, x1. repeat split; try assumption.
    unfold earlyv, zview, ESObs.zview, wl, ESObs.wl. cbn [v_wl]. rewrite F0. reflexivity.
  Qed.

  Section Contract2.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    Lemma reach_at z h i x : ZRun z h -> nth_error (za z) i = Some x ->
      Reach A W Q' wb P mr (z_s x) /\ length (got (z_s x)) <= length (fwds (z_s x)) <= 1.
    Proof.
      intros Zr E. destruct (es_zinv _ _ _ _ _ _ _ _ _ _ _ Hf Hs _ _ Zr) as (_ & Ok & _).
      destruct (Ok x (nth_error_In _ _ E)) as (_ & Xe & L1 & _).
      split; [exact (exec_reach _ _ _ _ _ _ _ _ Xe)|split; [exact (got_le_fwds _ _ _ _ _ _ _ _ _ Hf Hs _ _ Xe)|exact L1]].
    Qed.

    (** A read side seen to close early stays closed with nothing committed. *)
    Lemma early_dead z h : ZRun z h -> forall i, early (OH O2 h z) i = true ->
      exists x, nth_error (za z) i = Some x /\ bcl (z_s x) = true /\ got (z_s x) = [].
    Proof.
      intros Zr. induction Zr as [|z z1 h e Zr IH St] using ZRun_ind; [intros i H; discriminate H|].
      pose proof (ZRS _ _ _ _ _ _ _ _ _ _ _ _ Zr St) as Zr1.
      intros i H. rewrite (early_snoc z h e z1 i Zr) in H. apply orb_true_iff in H as [H|H].
      - destruct (IH i H) as (x & E & B & G). destruct (step_nth z e z1 i x St E) as (x1 & E1). exists x1. split; [exact E1|].
        destruct (step_at z e z1 i x1 St E1) as [(N & _)|(x' & E' & _ & _ & D)]; [congruence|].
        rewrite E in E'. injection E' as <-. destruct (at_facts e i x x1 D) as (_ & Bm & _). destruct (Bm B) as (B1 & G1).
        split; [exact B1|congruence].
      - apply (early_step z e z1 i St) in H as (x & x1 & E & E1 & B & B1 & Ev). exists x1. split; [exact E1|]. split; [exact B1|].
        destruct (step_at z e z1 i x1 St E1) as [(N & _)|(x' & E' & _ & _ & D)]; [congruence|].
        rewrite E in E'. injection E' as <-. destruct (at_facts e i x x1 D) as (_ & _ & _ & _ & Fl).
        destruct (Fl B B1) as (Ef & Dl & _ & _).
        destruct (reach_at z1 _ i x1 Zr1 E1) as (Rx1 & Lg & L1).
        destruct (got (z_s x1)) as [|q g] eqn:G; [reflexivity|exfalso].
        unfold earlyv, zview, ESObs.zview, wl, ESObs.wl in Ev. cbn [v_wl v_dlv ldlv O2] in Ev. rewrite <- Ef in Ev.
        destruct (fwds (z_s x1)) as [|w r] eqn:F; [cbn in Lg; lia|].
        pose proof (committed_delivered _ _ _ _ wb view R P mr Hf Hs _ 0 Rx1 ltac:(rewrite G; cbn; lia)) as Cd.
        rewrite F in Cd. cbn in Cd. rewrite app_nil_r in Cd. apply Nat.ltb_lt in Ev. lia.
    Qed.

    Theorem kd2_sound z h l : ZRun z h -> Idle (za z) -> l < zn z -> KDP2 (OH O2 h z) l -> SafeAt z l.
    Proof.
      intros Zr I _ K y Iy El. cbn [abs ra] in Iy. apply in_map_iff in Iy as (x & <- & Ix).
      apply In_nth_error in Ix as (i & Ei).
      assert (Ev : nth_error (snd (recon (OH O2 h z))) i = Some (zview O2 x)).
      { rewrite (es_recon A W Q' L wb P mr fwd O2 z h Zr). unfold vst. cbn [snd]. rewrite nth_error_map, Ei. reflexivity. }
      specialize (K i _ Ev El). unfold KD2 in K. apply orb_true_iff in K as [K|K].
      - exact (kd_dead A W Q Q' L wb view R P mr fwd Hf Hs O2 z h x Zr (nth_error_In _ _ Ei) K).
      - destruct (early_dead z h Zr i K) as (x' & E' & B & G). rewrite Ei in E'. injection E' as <-.
        unfold babs, deadb, cst. cbn [a_st a_rcl]. rewrite G. cbn.
        destruct (fwds (z_s x)); [|destruct (Nat.leb _ _); exact B].
        destruct (fcl (z_s x)); [reflexivity|]. rewrite (I x (nth_error_In _ _ Ei)). reflexivity.
    Qed.

    Corollary kd2_ks o l : (forall z h, ZRun z h -> OH O2 h z = o -> Idle (za z) -> l < zn z -> KDP2 o l) -> KS O2 o l.
    Proof. intros H z h Zr E I Lt. subst o. exact (kd2_sound z h l Zr I Lt (H z h Zr eq_refl I Lt)). Qed.

    Corollary kd2_ks' z h l : ZRun z h -> KDP2 (OH O2 h z) l -> KS O2 (OH O2 h z) l.
    Proof. intros Zr K z' h' Zr' E I Lt. rewrite <- E in K. exact (kd2_sound z' h' l Zr' I Lt K). Qed.
  End Contract2.

  (** *** ES76: a late close can be a commit followed by the close *)
  Definition AccAll : Prop := forall w, P w -> exists q r c, mr (wb w) = MAcc q r c.

  Definition ar2 (i j : nat) (x x' : zat) : Prop :=
    z_lid x' = z_lid x /\ z_kind x' = z_kind x /\ z_cur x' = z_cur x /\ fwds (z_s x') = fwds (z_s x) /\
    tl (z_s x') = tl (z_s x) /\ fcl (z_s x') = fcl (z_s x) /\ dlv (z_s x') = dlv (z_s x) /\ bcl (z_s x') = bcl (z_s x) /\
    (j <> i -> z_s x' = z_s x) /\ (j = i -> got (z_s x') <> []).
  Definition Rel2 (i : nat) (a a' : list zat) : Prop :=
    length a' = length a /\ forall j x, nth_error a j = Some x -> exists x', nth_error a' j = Some x' /\ ar2 i j x x'.

  Lemma rel2_nth i a a' j x : Rel2 i a a' -> nth_error a j = Some x -> exists x', nth_error a' j = Some x' /\ ar2 i j x x'.
  Proof. intros (_ & H). exact (H j x). Qed.

  Lemma rel2_none i a a' j : Rel2 i a a' -> nth_error a j = None -> nth_error a' j = None.
  Proof. intros (Ln & _) E. apply nth_error_None in E. apply nth_error_None. lia. Qed.

  Lemma rel2_idle i a a' : Rel2 i a a' -> Idle a -> Idle a'.
  Proof.
    intros Rl I y Iy. apply In_nth_error in Iy as (j & Ej).
    destruct (nth_error a j) as [x|] eqn:E; [|rewrite (rel2_none i a a' j Rl E) in Ej; discriminate].
    destruct (rel2_nth i a a' j x Rl E) as (x' & E' & _ & _ & Cu & _). rewrite Ej in E'. injection E' as ->.
    rewrite Cu. exact (I x (nth_error_In _ _ E)).
  Qed.

  Lemma ar2_refl i j x : j <> i -> ar2 i j x x.
  Proof. intros N. repeat split; auto; intros; contradiction. Qed.

  Lemma rel2_app i a a' y : Rel2 i a a' -> length a <> i -> Rel2 i (a ++ [y]) (a' ++ [y]).
  Proof.
    intros (Ln & H) Ni. split; [rewrite !length_app; cbn; lia|]. intros j x E.
    apply nth_app_inv in E as [E|(-> & ->)].
    - destruct (H j x E) as (x' & E' & Ax). exists x'. split; [exact (nth_app_old _ _ _ _ E')|exact Ax].
    - exists y. split; [rewrite nth_error_app2, Ln, Nat.sub_diag by lia; reflexivity|exact (ar2_refl _ _ _ Ni)].
  Qed.

  Lemma rel2_upd i a a' j x x' y y' : Rel2 i a a' -> nth_error a j = Some x -> nth_error a' j = Some x' -> ar2 i j y y' ->
    Rel2 i (upd a j y) (upd a' j y').
  Proof.
    intros (Ln & H) E E' Ay. pose proof (nth_some_lt _ _ _ E) as Lj. pose proof (nth_some_lt _ _ _ E') as Lj'.
    split; [rewrite !upd_length by lia; exact Ln|]. intros m z0 Em. rewrite nth_upd in Em |- * by lia.
    destruct (Nat.eqb_spec m j) as [->|]; [injection Em as <-; exists y'; split; [reflexivity|exact Ay]|exact (H m z0 Em)].
  Qed.

  Lemma rel2_same i a j x : nth_error a j = Some x -> j <> i -> forall y, Rel2 i a a -> Rel2 i (upd a j y) (upd a j y).
  Proof. intros E N y Rl. exact (rel2_upd i a a j x x y y Rl E E (ar2_refl _ _ _ N)). Qed.

  Lemma ar2_wl i j x x' : ar2 i j x x' -> wl x' = wl x.
  Proof. intros (_ & _ & _ & Ef & _). unfold wl, ESObs.wl. rewrite Ef. reflexivity. Qed.

  Lemma oev_rel2 i z e z1 z' z1' : Rel2 i (za z) (za z') -> Rel2 i (za z1) (za z1') -> oev_of O2 z e z1 = oev_of O2 z' e z1'.
  Proof.
    intros Ra Rb. destruct e as [q| |l|j|j k|j e|j]; try reflexivity; cbn [oev_of ESObs.oev_of].
    - destruct (nth_error (za z1) j) as [x|] eqn:E; [|rewrite (rel2_none _ _ _ _ Rb E); reflexivity].
      destruct (rel2_nth _ _ _ _ _ Rb E) as (x' & -> & Ax). change (ESObs.wl A W Q' wb x) with (wl x).
      change (ESObs.wl A W Q' wb x') with (wl x'). rewrite (ar2_wl _ _ _ _ Ax). reflexivity.
    - destruct (nth_error (za z) j) as [x|] eqn:E; [|rewrite (rel2_none _ _ _ _ Ra E); reflexivity].
      destruct (rel2_nth _ _ _ _ _ Ra E) as (x' & -> & (_ & _ & _ & _ & _ & _ & D & B & _)).
      destruct (nth_error (za z1) j) as [x1|] eqn:E1; [|rewrite (rel2_none _ _ _ _ Rb E1); reflexivity].
      destruct (rel2_nth _ _ _ _ _ Rb E1) as (x1' & -> & (_ & _ & _ & _ & _ & _ & D1 & B1 & _)).
      unfold ESObs.oback. cbn [ldlv lcls lcom O2]. rewrite D, B, D1, B1. reflexivity.
  Qed.

  Lemma ar2_move i x x' s s' : ar2 i i x x' -> fwds s' = fwds s -> tl s' = tl s -> fcl s' = fcl s -> dlv s' = dlv s -> bcl s' = bcl s ->
    got s' <> [] -> ar2 i i (zmove x s) (zmove x' s').
  Proof. intros (Al & Ak & Ac & _) F T C D B G. unfold zmove, ESRetryConc.zmove. repeat split; cbn; auto; intros; contradiction. Qed.

  Lemma rel2_upd_i a i y y' : i < length a -> ar2 i i y y' -> Rel2 i (upd a i y) (upd a i y').
  Proof.
    intros Li Ay. split; [rewrite !upd_length by lia; reflexivity|]. intros j x Ej. rewrite nth_upd in Ej |- * by lia.
    destruct (Nat.eqb_spec j i) as [->|N]; [injection Ej as <-; exists y'; split; [reflexivity|exact Ay]|].
    exists x. split; [exact Ej|exact (ar2_refl _ _ _ N)].
  Qed.

  Lemma back_inv c n a k i e0 z1 : ZStep (ZS c n a k) (ZEBack W L i e0) z1 ->
    exists x s1, nth_error a i = Some x /\ Stp (z_s x) e0 s1 /\
      ((got s1 = got (z_s x) /\ z1 = ZS c n (upd a i (zmove x s1)) k) \/
       (exists q, got s1 = got (z_s x) ++ [q] /\ z1 = ZS c n (upd a i (zmove x s1)) (k ++ [(i, q)]))).
  Proof.
    intros St. inversion St; subst.
    - exists x, s'. split; [assumption|]. split; [assumption|]. left. split; [assumption|reflexivity].
    - exists x, s'. split; [assumption|]. split; [assumption|]. right. exists q. split; [assumption|reflexivity].
  Qed.

  Lemma oev_back c n a k i x s1 k' e0 : nth_error a i = Some x ->
    oev_of O2 (ZS c n a k) (ZEBack W L i e0) (ZS c n (upd a i (zmove x s1)) k') = oback O2 i x (zmove x s1).
  Proof. intros E. cbn [oev_of ESObs.oev_of ESRetryConc.za]. rewrite E, nth_upd, Nat.eqb_refl by exact (nth_some_lt _ _ _ E). reflexivity. Qed.

  Lemma oback_o2 i x x' : dlv (z_s x') = dlv (z_s x) ->
    oback O2 i x x' = if negb (bcl (z_s x)) && bcl (z_s x') then [OClose i] else [].
  Proof. intros D. unfold ESObs.oback. cbn [ldlv lcls lcom O2 andb]. rewrite D, Nat.eqb_refl. cbn [negb app]. rewrite app_nil_r. reflexivity. Qed.

  Section Contract3.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr) (Hacc : AccAll).

    Theorem es_surgery2 z h : ZRun z h -> forall i x, nth_error (za z) i = Some x -> bcl (z_s x) = true -> got (z_s x) = [] ->
      fcl (z_s x) = false -> fwds (z_s x) <> [] -> early (OH O2 h z) i = false ->
      exists z' h', ZRun z' h' /\ OH O2 h' z' = OH O2 h z /\ zc z' = zc z /\ zn z' = zn z /\ Rel2 i (za z) (za z').
    Proof.
      intros Zr. induction Zr as [|z z1 h e Zr IH St] using ZRun_ind; [intros i x E; destruct i; discriminate E|].
      pose proof (ZRS _ _ _ _ _ _ _ _ _ _ _ _ Zr St) as Zr1.
      intros i x1 E1 B1 G1 C1 F1 Ea. rewrite (early_snoc z h e z1 i Zr) in Ea. apply orb_false_iff in Ea as (Ea & Es).
      destruct (step_at z e z1 i x1 St E1) as [(_ & Ei & _)|(x & E & Al & Ak & D)]; [rewrite Ei in B1; discriminate B1|].
      destruct (at_facts e i x x1 D) as (Ff & Bm & Fc & Gg & Fl).
      pose proof (Gg G1) as G0. pose proof (Fc C1) as C0.
      destruct (bcl (z_s x)) eqn:B0.
      - (* closed before: simulate the step *)
        assert (F0 : fwds (z_s x) <> []).
        { intros F0. rewrite (early_close z h Zr i x E B0 F0) in Ea. discriminate Ea. }
        destruct (IH i x E B0 G0 C0 F0 Ea) as ([c' n' a' k'] & h' & Zr' & Eo & Ec & En & Rl).
        cbn [ESRetryConc.zc ESRetryConc.zn ESRetryConc.za] in Ec, En, Rl.
        assert (Keep : forall z1', ZStep (ZS c' n' a' k') e z1' -> zc z1' = zc z1 -> zn z1' = zn z1 -> Rel2 i (za z1) (za z1') ->
                  exists z'' h'', ZRun z'' h'' /\ OH O2 h'' z'' = OH O2 (h ++ [(z, e)]) z1 /\ zc z'' = zc z1 /\ zn z'' = zn z1 /\
                                  Rel2 i (za z1) (za z'')).
        { intros z1' St' Q1 Q2 R1. exists z1', (h' ++ [(ZS c' n' a' k', e)]). split; [exact (ZRS _ _ _ _ _ _ _ _ _ _ _ _ Zr' St')|].
          split; [|split; [exact Q1|split; [exact Q2|exact R1]]]. rewrite !ohist_snoc, Eo. f_equal. symmetry.
          exact (oev_rel2 i z e z1 (ZS c' n' a' k') z1' Rl R1). }
        clear D Ff Bm Fc Gg Fl Al Ak.
        destruct St as [c n a k q|c n a k Id Ln|c n a k l Id Ll|c n a k j y r s' Ey Cu Fy Er Sw
                       |c n a k j y r k0 s' Ey Cu Fy Er Sa|c n a k j y e s' Ey Bv Sb Eg|c n a k j y q s' Ey Sr Eg
                       |c n a k j y Ey Cu]; cbn [ESRetryConc.zc ESRetryConc.zn ESRetryConc.za] in *; subst c' n'.
        + apply (Keep (ZS (c ++ [q]) n a' k')); [constructor|reflexivity|reflexivity|exact Rl].
        + apply (Keep (ZS c (S n) (a' ++ [zfresh n AFirst]) k')); [constructor; [exact (rel2_idle i a a' Rl Id)|exact Ln]|reflexivity|reflexivity|].
          apply rel2_app; [exact Rl|pose proof (nth_some_lt _ _ _ E); lia].
        + apply (Keep (ZS c n (a' ++ [zfresh l ARetry]) k')); [constructor; [exact (rel2_idle i a a' Rl Id)|exact Ll]|reflexivity|reflexivity|].
          apply rel2_app; [exact Rl|pose proof (nth_some_lt _ _ _ E); lia].
        + destruct (Nat.eqb_spec j i) as [->|N]; [rewrite E in Ey; injection Ey as <-; contradiction|].
          destruct (rel2_nth _ _ _ _ _ Rl Ey) as (y' & Ey' & Ay). pose proof Ay as (_ & _ & _ & _ & _ & _ & _ & _ & Sy & _).
          pose proof (Sy N) as Ys. apply (Keep (ZS c n (upd a' j (zmove y' s')) k')); [|reflexivity|reflexivity|].
          * apply (ZWrite _ _ _ _ wb P mr fwd c n a' k' j y' r); [exact Ey'|destruct Ay as (_ & _ & Ac & _); congruence|rewrite Ys; exact Fy|destruct Ay as (Al & _); congruence|rewrite Ys; exact Sw].
          * apply (rel2_upd _ _ _ _ _ _ _ _ Rl Ey Ey'). destruct Ay as (Al & Ak & Ac & _). repeat split; cbn; auto; intros; contradiction.
        + destruct (Nat.eqb_spec j i) as [->|N]; [rewrite E in Ey; injection Ey as <-; contradiction|].
          destruct (rel2_nth _ _ _ _ _ Rl Ey) as (y' & Ey' & Ay). pose proof Ay as (_ & _ & _ & _ & _ & _ & _ & _ & Sy & _).
          pose proof (Sy N) as Ys. apply (Keep (ZS c n (upd a' j (zmove y' s')) k')); [|reflexivity|reflexivity|].
          * apply (ZAbort _ _ _ _ wb P mr fwd c n a' k' j y' r k0); [exact Ey'|destruct Ay as (_ & _ & Ac & _); congruence|rewrite Ys; exact Fy|destruct Ay as (Al & _); congruence|rewrite Ys; exact Sa].
          * apply (rel2_upd _ _ _ _ _ _ _ _ Rl Ey Ey'). destruct Ay as (Al & Ak & Ac & _). repeat split; cbn; auto; intros; contradiction.
        + destruct (rel2_nth _ _ _ _ _ Rl Ey) as (y' & Ey' & Ay). destruct (Nat.eqb_spec j i) as [->|N].
          * rewrite E in Ey. injection Ey as <-.
            pose proof Ay as (Al & Ak & Ac & Af & At & Afc & Ad & Ab & _ & Ag). specialize (Ag eq_refl).
            destruct Sb; cbn in Bv; try contradiction; cbn in B0; try congruence.
            -- apply (Keep (ZS c n (upd a' i (zmove y' (CompTrace.St A W Q' (fwds (z_s y')) (tl (z_s y')) (fcl (z_s y')) d (got (z_s y')) (pos (z_s y')) (bcl (z_s y'))))) k')); [|reflexivity|reflexivity|].
               ++ apply (ZBack _ _ _ _ wb P mr fwd c n a' k' i y' (EDeliver W d)); [exact Ey'|exact I| |reflexivity].
                  apply SDeliver; [rewrite Ad; assumption|unfold wire; rewrite Af, At; assumption].
               ++ apply (rel2_upd _ _ _ _ _ _ _ _ Rl E Ey'). apply ar2_move; [exact Ay|cbn; auto ..].
            -- apply (Keep (ZS c n (upd a' i (zmove y' (CompTrace.St A W Q' (fwds (z_s y')) (tl (z_s y')) (fcl (z_s y')) (dlv (z_s y')) (got (z_s y')) (pos (z_s y')) true))) k')); [|reflexivity|reflexivity|].
               ++ apply (ZBack _ _ _ _ wb P mr fwd c n a' k' i y' (EBClose W)); [exact Ey'|exact I|apply SBClose|reflexivity].
               ++ apply (rel2_upd _ _ _ _ _ _ _ _ Rl E Ey'). apply ar2_move; [exact Ay|cbn; auto ..].
          * pose proof Ay as (_ & _ & _ & _ & _ & _ & _ & _ & Sy & _). pose proof (Sy N) as Ys.
            apply (Keep (ZS c n (upd a' j (zmove y' s')) k')); [|reflexivity|reflexivity|].
            -- apply (ZBack _ _ _ _ wb P mr fwd c n a' k' j y' e); [exact Ey'|exact Bv|rewrite Ys; exact Sb|rewrite Ys; exact Eg].
            -- apply (rel2_upd _ _ _ _ _ _ _ _ Rl Ey Ey'). destruct Ay as (Al & Ak & Ac & _). repeat split; cbn; auto; intros; contradiction.
        + destruct (Nat.eqb_spec j i) as [->|N].
          * rewrite E in Ey. injection Ey as <-. destruct (stp_commit _ _ _ _ _ _ _ _ _ Sr Eg) as (_ & _ & Bx). congruence.
          * destruct (rel2_nth _ _ _ _ _ Rl Ey) as (y' & Ey' & Ay). pose proof Ay as (_ & _ & _ & _ & _ & _ & _ & _ & Sy & _). pose proof (Sy N) as Ys.
            apply (Keep (ZS c n (upd a' j (zmove y' s')) (k' ++ [(j, q)]))); [|reflexivity|reflexivity|].
            -- apply (ZCommit _ _ _ _ wb P mr fwd c n a' k' j y' q s'); [exact Ey'|rewrite Ys; exact Sr|rewrite Ys; exact Eg].
            -- apply (rel2_upd _ _ _ _ _ _ _ _ Rl Ey Ey'). destruct Ay as (Al & Ak & Ac & _). repeat split; cbn; auto; intros; contradiction.
        + destruct (rel2_nth _ _ _ _ _ Rl Ey) as (y' & Ey' & Ay).
          apply (Keep (ZS c n (upd a' j (zend y')) k')); [|reflexivity|reflexivity|].
          * apply (ZEnd _ _ _ _ wb P mr fwd c n a' k' j y'); [exact Ey'|destruct Ay as (_ & _ & Ac & _); congruence].
          * apply (rel2_upd _ _ _ _ _ _ _ _ Rl Ey Ey'). destruct Ay as (Al & Ak & Ac & Af & At & Afc & Ad & Ab & Sy & Ag).
            unfold zend, ESRetryConc.zend. repeat split; cbn; auto; intros Nj; try (rewrite (Sy Nj); reflexivity); exact (Ag Nj).
      - (* the closing step: replace it *)
        destruct (Fl eq_refl B1) as (Ef & Dl & Et & Efc).
        assert (Ev : earlyv (zview O2 x) = false).
        { destruct (earlyv (zview O2 x)) eqn:H; [|reflexivity]. exfalso.
          assert (T : earlyf (vst A W Q' L wb O2 z) (oev_of O2 z e z1) i = true)
            by (apply (early_step z e z1 i St); exists x, x1; repeat split; assumption).
          rewrite T in Es. discriminate Es. }
        destruct (reach_at Hf Hs z h i x Zr E) as (Rx & Lg & L1).
        destruct (trace_safe _ _ _ _ wb view R P mr Hf Hs _ Rx) as (Pf & _ & Pb & Tt).
        destruct (fwds (z_s x)) as [|w [|w' r']] eqn:Fx; [rewrite Ef in F1; contradiction|..|cbn in L1; lia].
        unfold earlyv, zview, ESObs.zview, wl, ESObs.wl in Ev. cbn [v_wl v_dlv ldlv O2] in Ev. rewrite Fx in Ev. apply Nat.ltb_ge in Ev.
        assert (Pw : P w) by (exact (Forall_inv Pf)).
        assert (P0 : pos (z_s x) = 0) by (rewrite (Pb B0), G0; reflexivity).
        assert (T0 : tl (z_s x) = []) by (destruct Tt as [T|(T & _)]; [exact T|congruence]).
        destruct (Hacc w Pw) as (q & r & c & Hm).
        assert (Av : CompTrace.avail A W Q' wb (z_s x) = wb w).
        { unfold CompTrace.avail, CompTrace.wire, CompRefine.carrier.
          rewrite P0, Fx, T0, Nat.sub_0_r. cbn [skipn flat_map]. rewrite !app_nil_r. apply firstn_all2. exact Ev. }
        destruct D as [(Ex1 & _)|[(e0 & -> & Bv & Sb & Eg)|[(q' & -> & Sr & Eg)|[(w0 & -> & _ & Sw)|(w0 & k0 & -> & _ & Sa)]]]].
        { rewrite Ex1 in B1. congruence. }
        2: { rewrite Eg, G0 in G1. discriminate G1. }
        2: { destruct (stp_write _ _ _ _ _ _ _ _ _ Sw) as (_ & _ & _ & _ & _ & _ & Eb). congruence. }
        2: { destruct (stp_abort _ _ _ _ _ _ _ _ _ _ Sa) as (_ & _ & _ & _ & Eb). congruence. }
        destruct z as [c0 n0 a0 k0]. cbn [ESRetryConc.za ESRetryConc.zc ESRetryConc.zn] in *.
        destruct (back_inv c0 n0 a0 k0 i e0 z1 St) as (x' & s1 & E' & Sb' & Z1). rewrite E in E'. injection E' as <-.
        assert (Ez1 : z1 = ZS c0 n0 (upd a0 i (zmove x s1)) k0).
        { destruct Z1 as [(_ & Z1)|(q0 & Gq & Z1)]; [exact Z1|]. exfalso. subst z1. cbn [ESRetryConc.za] in E1.
          rewrite nth_upd, Nat.eqb_refl in E1 by exact (nth_some_lt _ _ _ E). injection E1 as <-. cbn in G1.
          rewrite G1 in Gq. destruct (got (z_s x)); discriminate Gq. }
        subst z1. cbn [ESRetryConc.za ESRetryConc.zc ESRetryConc.zn] in *.
        rewrite nth_upd, Nat.eqb_refl in E1 by exact (nth_some_lt _ _ _ E). injection E1 as <-. cbn [z_s zmove ESRetryConc.zmove ESRetryConc.z_s] in *.
        set (s2 := CompTrace.St A W Q' (fwds (z_s x)) (tl (z_s x)) (fcl (z_s x)) (dlv (z_s x)) (got (z_s x) ++ [q])
                     (pos (z_s x) + (length (CompTrace.avail A W Q' wb (z_s x)) - length r)) c).
        assert (Sr2 : Stp (z_s x) (ERead W) s2) by (apply SReadAcc; [exact B0|rewrite Av; exact Hm]).
        pose proof (ZCommit _ _ _ _ wb P mr fwd c0 n0 a0 k0 i x q s2 E Sr2 eq_refl) as St2.
        pose proof (ZRS _ _ _ _ _ _ _ _ _ _ _ _ Zr St2) as Zr2.
        assert (Oorig : oev_of O2 (ZS c0 n0 a0 k0) (ZEBack W L i e0) (ZS c0 n0 (upd a0 i (zmove x s1)) k0) = [OClose i]).
        { rewrite (oev_back _ _ _ _ _ _ _ _ _ E), oback_o2 by (cbn; exact Dl). cbn [zmove ESRetryConc.zmove ESRetryConc.z_s]. rewrite B0, B1. reflexivity. }
        assert (Li : i < length a0) by exact (nth_some_lt _ _ _ E).
        destruct c.
        + exists (ZS c0 n0 (upd a0 i (zmove x s2)) (k0 ++ [(i, q)])), (h ++ [(ZS c0 n0 a0 k0, ZEBack W L i (ERead W))]).
          split; [exact Zr2|]. split.
          * rewrite !ohist_snoc, Oorig, (oev_back _ _ _ _ _ _ _ _ _ E), oback_o2 by reflexivity. cbn [zmove ESRetryConc.zmove ESRetryConc.z_s s2].
            rewrite B0. reflexivity.
          * split; [reflexivity|split; [reflexivity|]]. apply rel2_upd_i; [exact Li|].
            unfold ar2, zmove, ESRetryConc.zmove. cbn. repeat split; auto; try congruence; intros _; destruct (got (z_s x)); discriminate.
        + set (x2 := zmove x s2).
          set (s3 := CompTrace.St A W Q' (fwds s2) (tl s2) (fcl s2) (dlv s2) (got s2) (pos s2) true).
          assert (E2 : nth_error (upd a0 i x2) i = Some x2) by (rewrite nth_upd, Nat.eqb_refl by exact Li; reflexivity).
          pose proof (ZBack _ _ _ _ wb P mr fwd c0 n0 (upd a0 i x2) (k0 ++ [(i, q)]) i x2 (EBClose W) s3 E2 I (SBClose _ _ _ _ _ _ s2) eq_refl) as St3.
          exists (ZS c0 n0 (upd (upd a0 i x2) i (zmove x2 s3)) (k0 ++ [(i, q)])),
                 (h ++ [(ZS c0 n0 a0 k0, ZEBack W L i (ERead W))] ++ [(ZS c0 n0 (upd a0 i x2) (k0 ++ [(i, q)]), ZEBack W L i (EBClose W))]).
          split; [rewrite app_assoc; exact (ZRS _ _ _ _ _ _ _ _ _ _ _ _ Zr2 St3)|]. split.
          * unfold x2 in *. rewrite app_assoc, !ohist_snoc, Oorig, (oev_back _ _ _ _ _ _ _ _ _ E), (oev_back _ _ _ _ _ _ _ _ _ E2), !oback_o2 by reflexivity.
            cbn [zmove ESRetryConc.zmove ESRetryConc.z_s x2 s2 s3]. rewrite B0. cbn. rewrite <- app_assoc. reflexivity.
          * split; [reflexivity|split; [reflexivity|]]. rewrite upd_upd by exact Li. apply rel2_upd_i; [exact Li|].
            unfold ar2, x2, zmove, ESRetryConc.zmove. cbn. repeat split; auto; try congruence; intros _; destruct (got (z_s x)); discriminate.
    Qed.

    Theorem es_kd2_complete z h l : ZRun z h -> Idle (za z) -> l < zn z -> KS O2 (OH O2 h z) l -> KDP2 (OH O2 h z) l.
    Proof.
      intros Zr I Lt K i v Ev El.
      rewrite (es_recon A W Q' L wb P mr fwd O2 z h Zr) in Ev. unfold vst in Ev. cbn [snd] in Ev. rewrite nth_error_map in Ev.
      destruct (nth_error (za z) i) as [x|] eqn:E; [|discriminate Ev]. injection Ev as <-. cbn in El.
      destruct (KD2 (OH O2 h z) i (zview O2 x)) eqn:Kx; [reflexivity|exfalso].
      unfold KD2 in Kx. apply orb_false_iff in Kx as (Kd & Ea).
      pose proof (I x (nth_error_In _ _ E)) as Cx.
      unfold KD, zview in Kd. cbn [ldlv lcls lcom O2 andb v_ab v_cur v_wl v_bcl v_dlv] in Kd. rewrite Cx in Kd.
      apply orb_false_iff in Kd as (Kd & _). apply orb_false_iff in Kd as (F & Wn). cbn [negb andb] in Wn.
      assert (Fn : fwds (z_s x) <> []) by (intros F0; unfold wl, ESObs.wl in Wn; rewrite F0 in Wn; discriminate Wn).
      destruct (deadb (babs x)) eqn:Dx.
      - assert (G : got (z_s x) = []).
        { unfold babs, deadb, cst in Dx. cbn [a_st] in Dx. destruct (got (z_s x)); [reflexivity|cbn in Dx; discriminate Dx]. }
        assert (B : bcl (z_s x) = true).
        { unfold babs, deadb, cst in Dx. cbn [a_st a_rcl] in Dx. rewrite G in Dx. cbn in Dx.
          destruct (fwds (z_s x)); [contradiction|]. destruct (Nat.leb _ _); exact Dx. }
        destruct (es_surgery2 z h Zr i x E B G F Fn Ea) as (z' & h' & Zr' & Eo & Ec & En & Rl).
        destruct (rel2_nth _ _ _ _ _ Rl E) as (x' & E' & (Al & _ & _ & _ & _ & _ & _ & _ & _ & Ag)).
        apply (safe_at_not z' l x' (nth_error_In _ _ E')); [rewrite Al; exact El| |].
        + unfold babs, deadb, cst. cbn [a_st]. destruct (got (z_s x')) eqn:G'; [exfalso; exact (Ag eq_refl eq_refl)|reflexivity].
        + apply (K z' h' Zr' Eo (rel2_idle _ _ _ Rl I)). rewrite En. exact Lt.
      - exact (safe_at_not z l x (nth_error_In _ _ E) El Dx (K z h Zr eq_refl I Lt)).
    Qed.

    Theorem es_exec_o2 : ExecOn O2 KDb2 (KS O2).
    Proof.
      intros z h l Zr I Lt. rewrite kdb2_spec. split; [exact (kd2_ks' Hf Hs z h l Zr)|exact (es_kd2_complete z h l Zr I Lt)].
    Qed.
  End Contract3.

  (** ** ES79: maximality relative to [SafeRetry] and to logical at-most-once *)
  Definition AMOSound (lv : lvl) (Pol : OPol) : Prop :=
    forall z h, ZRun z h -> ZOAuth A W Q' L wb lv Pol h -> ZLogicalAMO A W Q' L z.

  (** [SafeRetry]-soundness on the runs the policy authorizes. *)
  Definition SoundOn (lv : lvl) (Pol : OPol) : Prop :=
    forall z h l, ZRun z h -> ZOAuth A W Q' L wb lv Pol h -> Idle (za z) -> l < zn z -> Pol (OH lv h z) l -> SafeAt z l.

  Lemma sound_soundon lv Pol : Sound A W Q' L wb P mr fwd lv Pol -> SoundOn lv Pol.
  Proof. intros S z h l Zr _ I Lt Pl. exact (S z h l Zr I Lt Pl). Qed.

  Lemma zoauth_prefix lv Pol h1 p h2 : ZOAuth A W Q' L wb lv Pol (h1 ++ p :: h2) -> ZOAuth A W Q' L wb lv Pol h1.
  Proof. intros Au g1 z0 l g2 E. apply (Au g1 z0 l (g2 ++ p :: h2)). rewrite E, <- app_assoc. reflexivity. Qed.

  Lemma zoauth_app lv Pol h h2 : ZOAuth A W Q' L wb lv Pol h -> (forall z0 l, ~ In (z0, ZERetry W L l) h2) ->
    ZOAuth A W Q' L wb lv Pol (h ++ h2).
  Proof.
    intros Au N g1 z0 l g2 E. apply app_eq_app in E as (m & [(E1 & E2)|(E1 & E2)]).
    - destruct m as [|p m'].
      + exfalso. apply (N z0 l). cbn in E2. rewrite <- E2. left. reflexivity.
      + injection E2 as Ep Em. subst p. apply (Au g1 z0 l m'). exact E1.
    - exfalso. apply (N z0 l). rewrite E2. apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma zoauth_retry lv Pol h z l : ZOAuth A W Q' L wb lv Pol h -> Pol (OH lv h z) l ->
    ZOAuth A W Q' L wb lv Pol (h ++ [(z, ZERetry W L l)]).
  Proof.
    intros Au Pl g1 z0 l0 g2 E. apply app_eq_app in E as (m & [(E1 & E2)|(E1 & E2)]).
    - destruct m as [|p m'].
      + cbn in E2. injection E2 as Ez El Eg. subst. rewrite ?app_nil_r in *. exact Pl.
      + injection E2 as Ep Em. subst p. apply (Au g1 z0 l0 m'). exact E1.
    - destruct m as [|p m'].
      + cbn in E2. injection E2 as Ez El Eg. subst. rewrite ?app_nil_r in *. exact Pl.
      + apply (f_equal (@length _)) in E2. cbn in E2. rewrite length_app in E2. cbn in E2. lia.
  Qed.

  Lemma nth_last {T} (l : list T) x : nth_error (l ++ [x]) (length l) = Some x.
  Proof. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.

  (** Authorization is a property of the observation history: retries are seen. *)
  Definition HAuth (Pol : OPol) (o : list oev) : Prop := forall o1 l o2, o = o1 ++ ORetry l :: o2 -> Pol o1 l.

  Lemma hauth_app_noretry Pol o oe : (forall l, ~ In (ORetry l) oe) -> (HAuth Pol (o ++ oe) <-> HAuth Pol o).
  Proof.
    intros N. split.
    - intros H o1 l o2 E. apply (H o1 l (o2 ++ oe)). rewrite E, <- app_assoc. reflexivity.
    - intros H o1 l o2 E. apply app_eq_app in E as (m & [(E1 & E2)|(E1 & E2)]).
      + destruct m as [|p m'].
        * exfalso. apply (N l). cbn in E2. rewrite <- E2. left. reflexivity.
        * injection E2 as Ep Em. subst p. exact (H o1 l m' E1).
      + exfalso. apply (N l). rewrite E2. apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma hauth_retry Pol o l : HAuth Pol (o ++ [ORetry l]) <-> HAuth Pol o /\ Pol o l.
  Proof.
    split.
    - intros H. split; [intros o1 l' o2 E; apply (H o1 l' (o2 ++ [ORetry l])); rewrite E, <- app_assoc; reflexivity|].
      exact (H o l [] eq_refl).
    - intros (H & Pl) o1 l0 o2 E. apply app_eq_app in E as (m & [(E1 & E2)|(E1 & E2)]).
      + destruct m as [|p m'].
        * cbn in E2. injection E2 as El Eo. subst. rewrite ?app_nil_r in *. exact Pl.
        * injection E2 as Ep Em. subst p. exact (H o1 l0 m' E1).
      + destruct m as [|p m'].
        * cbn in E2. injection E2 as El Eo. subst. rewrite ?app_nil_r in *. exact Pl.
        * apply (f_equal (@length _)) in E2. cbn in E2. rewrite length_app in E2. cbn in E2. lia.
  Qed.

  Lemma zoauth_snoc lv Pol h z e : ZOAuth A W Q' L wb lv Pol (h ++ [(z, e)]) <->
    ZOAuth A W Q' L wb lv Pol h /\ (forall l, e = ZERetry W L l -> Pol (OH lv h z) l).
  Proof.
    split.
    - intros Au. split; [exact (zoauth_prefix lv Pol h (z, e) [] Au)|]. intros l ->. exact (Au h z l [] eq_refl).
    - intros (Au & Pl). destruct e as [q| |l|j|j k|j e|j];
        try (apply zoauth_app; [exact Au|intros z0 l0 [H|[]]; discriminate H]).
      apply zoauth_retry; [exact Au|exact (Pl l eq_refl)].
  Qed.

  Lemma oback_noretry lv i x x' l : ~ In (ORetry l) (oback lv i x x').
  Proof.
    unfold ESObs.oback. intros H. repeat (apply in_app_or in H as [H|H]); revert H;
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn; intuition discriminate.
  Qed.

  Lemma oev_noretry lv z e z1 l : (forall l', e <> ZERetry W L l') -> ~ In (ORetry l) (oev_of lv z e z1).
  Proof.
    intros N. destruct e as [q| |l'|j|j k|j e|j]; cbn [oev_of ESObs.oev_of].
    - intros [H|[]]; discriminate H.
    - intros [H|[]]; discriminate H.
    - exfalso. exact (N l' eq_refl).
    - destruct (nth_error (za z1) j) as [x|]; [destruct (ESObs.wl A W Q' wb x)|]; intros H; cbn in H; intuition discriminate.
    - intros [H|[]]; discriminate H.
    - destruct (nth_error (za z) j), (nth_error (za z1) j); [apply oback_noretry|intros []..].
    - intros [H|[]]; discriminate H.
  Qed.

  Theorem zoauth_hist lv Pol z h : ZRun z h -> (ZOAuth A W Q' L wb lv Pol h <-> HAuth Pol (OH lv h z)).
  Proof.
    induction 1 as [|z z1 h e Zr IH St].
    - split; intros _; [intros o1 l o2 E; destruct o1; discriminate E|intros h1 z0 l h2 E; destruct h1; discriminate E].
    - rewrite zoauth_snoc, ohist_snoc, IH. destruct e as [q| |l|j|j k|j e|j];
        try (rewrite hauth_app_noretry by (intros l'; apply oev_noretry; intros l'' E; discriminate E);
             split; [intros (H & _); exact H|intros H; split; [exact H|intros l' E; discriminate E]]).
      cbn [oev_of ESObs.oev_of]. rewrite hauth_retry. split.
      + intros (H & Pl). split; [exact H|exact (Pl l eq_refl)].
      + intros (H & Pl). split; [exact H|intros l' E; injection E as <-; exact Pl].
  Qed.

  Corollary zoauth_obs lv Pol z h z' h' : ZRun z h -> ZRun z' h' -> OH lv h z = OH lv h' z' ->
    ZOAuth A W Q' L wb lv Pol h -> ZOAuth A W Q' L wb lv Pol h'.
  Proof. intros Zr Zr' E Au. apply (zoauth_hist lv Pol z' h' Zr'). rewrite <- E. exact (proj1 (zoauth_hist lv Pol z h Zr) Au). Qed.

  Section Contract4.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    Theorem es_soundon_amo lv Pol : SoundOn lv Pol -> AMOSound lv Pol.
    Proof.
      intros S z h Zr Au. apply (es_z_safe A W Q Q' L wb view R P mr fwd Hf Hs z h Zr). intros z0 l Iin.
      apply in_split in Iin as (h1 & h2 & E). destruct (zrun_split A W Q' L wb P mr fwd z h Zr h1 z0 _ h2 E) as (R0 & z1 & St).
      assert (D : Idle (za z0) /\ l < zn z0) by (inversion St; subst; cbn; split; assumption).
      rewrite E in Au. exact (S z0 h1 l R0 (zoauth_prefix _ _ _ _ _ Au) (proj1 D) (proj2 D) (Au h1 z0 l h2 eq_refl)).
    Qed.

    Hypothesis Hacc : AccAll.

    Lemma commit_step c n a k i x w : nth_error a i = Some x -> bcl (z_s x) = false -> fwds (z_s x) = [w] -> tl (z_s x) = [] ->
      pos (z_s x) = 0 -> length (wb w) <= dlv (z_s x) -> P w ->
      exists q s', ZStep (ZS c n a k) (ZEBack W L i (ERead W)) (ZS c n (upd a i (zmove x s')) (k ++ [(i, q)])).
    Proof.
      intros E B F T P0 D Pw. destruct (Hacc w Pw) as (q & r & cc & Hm).
      assert (Av : CompTrace.avail A W Q' wb (z_s x) = wb w).
      { unfold CompTrace.avail, CompTrace.wire, CompRefine.carrier. rewrite P0, F, T, Nat.sub_0_r. cbn [skipn flat_map].
        rewrite !app_nil_r. apply firstn_all2. exact D. }
      exists q, (CompTrace.St A W Q' (fwds (z_s x)) (tl (z_s x)) (fcl (z_s x)) (dlv (z_s x)) (got (z_s x) ++ [q])
                  (pos (z_s x) + (length (CompTrace.avail A W Q' wb (z_s x)) - length r)) cc).
      apply (ZCommit _ _ _ _ wb P mr fwd c n a k i x q); [exact E| |reflexivity]. apply SReadAcc; [exact B|rewrite Av; exact Hm].
    Qed.

    (** A written attempt with its read side open and nothing committed can commit, by back-end steps alone. *)
    Lemma can_commit z h i x w : ZRun z h -> nth_error (za z) i = Some x -> got (z_s x) = [] -> bcl (z_s x) = false ->
      fwds (z_s x) = [w] ->
      exists z' h2 q, ZRun z' (h ++ h2) /\ (forall z0 l, ~ In (z0, ZERetry W L l) h2) /\ zk z' = zk z ++ [(i, q)] /\
        zc z' = zc z /\ zn z' = zn z /\ length (za z') = length (za z) /\
        (forall j, j <> i -> nth_error (za z') j = nth_error (za z) j) /\ (exists x', nth_error (za z') i = Some x' /\ z_lid x' = z_lid x).
    Proof.
      intros Zr E G B F. destruct (reach_at Hf Hs z h i x Zr E) as (Rx & _ & _).
      destruct (trace_safe _ _ _ _ wb view R P mr Hf Hs _ Rx) as (Pf & _ & Pb & Tt).
      assert (Pw : P w) by (rewrite F in Pf; exact (Forall_inv Pf)).
      assert (P0 : pos (z_s x) = 0) by (rewrite (Pb B), G; reflexivity).
      assert (C0 : fcl (z_s x) = false).
      { destruct (fcl (z_s x)) eqn:C; [|reflexivity]. rewrite (es_z_abort_nofwd A W Q' L wb P mr fwd z h Zr x (nth_error_In _ _ E) C) in F. discriminate F. }
      assert (T0 : tl (z_s x) = []) by (destruct Tt as [T|(T & _)]; [exact T|congruence]).
      pose proof (nth_some_lt _ _ _ E) as Li.
      destruct z as [c n a k]. cbn [ESRetryConc.za ESRetryConc.zk ESRetryConc.zc ESRetryConc.zn] in *.
      destruct (Nat.le_gt_cases (length (wb w)) (dlv (z_s x))) as [D|D].
      - destruct (commit_step c n a k i x w E B F T0 P0 D Pw) as (q & s' & St).
        exists (ZS c n (upd a i (zmove x s')) (k ++ [(i, q)])), [(ZS c n a k, ZEBack W L i (ERead W))], q.
        split; [exact (ZRS _ _ _ _ _ _ _ _ _ _ _ _ Zr St)|]. split; [intros z0 l [H|[]]; discriminate H|]. cbn.
        split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [apply upd_length; exact Li|split]]]].
        + intros j N. rewrite nth_upd by exact Li. destruct (Nat.eqb_spec j i); [contradiction|reflexivity].
        + exists (zmove x s'). rewrite nth_upd, Nat.eqb_refl by exact Li. split; reflexivity.
      - set (s1 := CompTrace.St A W Q' (fwds (z_s x)) (tl (z_s x)) (fcl (z_s x)) (length (wb w)) (got (z_s x)) (pos (z_s x)) (bcl (z_s x))).
        assert (Sd : Stp (z_s x) (EDeliver W (length (wb w))) s1).
        { apply SDeliver; [lia|]. unfold CompTrace.wire, CompRefine.carrier. rewrite F, T0. cbn. rewrite !app_nil_r. lia. }
        pose proof (ZBack _ _ _ _ wb P mr fwd c n a k i x (EDeliver W (length (wb w))) s1 E I Sd eq_refl) as St1.
        pose proof (ZRS _ _ _ _ _ _ _ _ _ _ _ _ Zr St1) as Zr1.
        assert (E1 : nth_error (upd a i (zmove x s1)) i = Some (zmove x s1)) by (rewrite nth_upd, Nat.eqb_refl by exact Li; reflexivity).
        destruct (commit_step c n (upd a i (zmove x s1)) k i (zmove x s1) w E1 B F T0 P0 ltac:(cbn; lia) Pw) as (q & s' & St).
        exists (ZS c n (upd (upd a i (zmove x s1)) i (zmove (zmove x s1) s')) (k ++ [(i, q)])),
               [(ZS c n a k, ZEBack W L i (EDeliver W (length (wb w)))); (ZS c n (upd a i (zmove x s1)) k, ZEBack W L i (ERead W))], q.
        assert (Eh : forall p1 p2 : zs * zev, h ++ [p1; p2] = (h ++ [p1]) ++ [p2]) by (intros; rewrite <- app_assoc; reflexivity).
        split; [rewrite Eh;
                exact (ZRS _ _ _ _ _ _ _ _ _ _ _ _ Zr1 St)|].
        split; [intros z0 l [H|[H|[]]]; discriminate H|]. cbn. rewrite upd_upd by exact Li.
        split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [apply upd_length; exact Li|split]]]].
        + intros j N. rewrite nth_upd by exact Li. destruct (Nat.eqb_spec j i); [contradiction|reflexivity].
        + exists (zmove (zmove x s1) s'). rewrite nth_upd, Nat.eqb_refl by exact Li. split; reflexivity.
    Qed.

    Hypothesis HP : forall r, P (fwd r).

    (** An AMO-sound policy allows a retry only where [SafeRetry] does, on every run it authorizes. *)
    Theorem es_amo_safe lv Pol : AMOSound lv Pol -> SoundOn lv Pol.
    Proof.
      intros Sa z h l Zr Au I Lt Pl. destruct (safe_at_dec z l) as [ok|(x & Ix & El & Dx)]; [exact ok|exfalso].
      destruct (es_zinv _ _ _ _ _ _ _ _ _ _ _ Hf Hs _ _ Zr) as (Zn & _ & _ & _ & K5).
      apply In_nth_error in Ix as (i & Ei). pose proof (nth_some_lt _ _ _ Ei) as Li.
      destruct (reach_at Hf Hs z h i x Zr Ei) as (_ & Lg & L1).
      destruct z as [c n a k]. cbn [ESRetryConc.za ESRetryConc.zk ESRetryConc.zc ESRetryConc.zn] in *.
      destruct (nth_error c l) as [r|] eqn:Er; [|apply nth_error_None in Er; lia].
      (* retry, then write the new attempt *)
      pose proof (ZRetry _ _ _ _ wb P mr fwd c n a k l I Lt) as St1. pose proof (ZRS _ _ _ _ _ _ _ _ _ _ _ _ Zr St1) as Zr1.
      pose proof (zoauth_retry lv Pol h _ l Au Pl) as Au1.
      set (m := length a). set (y := zfresh l ARetry).
      assert (Em : nth_error (a ++ [y]) m = Some y) by (unfold m; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
      set (s1 := CompTrace.St A W Q' [fwd r] [] false 0 [] 0 false).
      assert (Sw : Stp (z_s y) (EWrite W (fwd r)) s1) by (apply (SWrite _ _ _ _ _ _ (CompTrace.init A W Q') (fwd r) (HP r) eq_refl)).
      pose proof (ZWrite _ _ _ _ wb P mr fwd c n (a ++ [y]) k m y r s1 Em eq_refl eq_refl Er Sw) as St2.
      pose proof (ZRS _ _ _ _ _ _ _ _ _ _ _ _ Zr1 St2) as Zr2.
      assert (Au2 : ZOAuth A W Q' L wb lv Pol ((h ++ [(ZS c n a k, ZERetry W L l)]) ++ [(ZS c n (a ++ [y]) k, ZEWrite W L m)]))
        by (apply zoauth_app; [exact Au1|intros z0 l0 [H|[]]; discriminate H]).
      assert (Lm : m < length (a ++ [y])) by (unfold m; rewrite length_app; cbn; lia).
      assert (Em2 : nth_error (upd (a ++ [y]) m (zmove y s1)) m = Some (zmove y s1)) by (rewrite nth_upd, Nat.eqb_refl by exact Lm; reflexivity).
      destruct (can_commit _ _ m (zmove y s1) (fwd r) Zr2 Em2 eq_refl eq_refl eq_refl)
        as (z3 & h3 & q & Zr3 & N3 & K3 & _ & _ & _ & O3 & (x3 & E3 & L3)).
      cbn [ESRetryConc.za ESRetryConc.zk] in K3, O3.
      pose proof (zoauth_app _ _ _ _ Au2 N3) as Au3.
      assert (Ei3 : nth_error (za z3) i = Some x).
      { rewrite (O3 i ltac:(unfold m; lia)), nth_upd by exact Lm. destruct (Nat.eqb_spec i m); [unfold m in *; lia|]. exact (nth_app_old _ _ _ _ Ei). }
      cbn in L3.
      destruct (got (z_s x)) as [|q0 g] eqn:G.
      - (* the old attempt is live: commit it as well *)
        assert (Fw : exists w, fwds (z_s x) = [w] /\ bcl (z_s x) = false).
        { unfold babs, deadb, cst in Dx. cbn [a_st a_rcl] in Dx. rewrite G in Dx. cbn in Dx.
          destruct (fwds (z_s x)) as [|w [|w' r']] eqn:F; [|exists w; split; [reflexivity|destruct (Nat.leb _ _); exact Dx]|cbn in L1; lia].
          destruct (fcl (z_s x)); [discriminate Dx|]. rewrite (I x (nth_error_In _ _ Ei)) in Dx. discriminate Dx. }
        destruct Fw as (w & Fx & Bx).
        destruct (can_commit _ _ i x w Zr3 Ei3 G Bx Fx) as (z4 & h4 & q' & Zr4 & N4 & K4 & _ & _ & _ & O4 & (x4 & E4 & L4)).
        pose proof (zoauth_app _ _ _ _ Au3 N4) as Au4.
        assert (Em4 : nth_error (za z4) m = Some x3) by (rewrite (O4 m ltac:(unfold m; lia)); exact E3).
        pose proof (Sa z4 _ Zr4 Au4) as Lz. unfold ZLogicalAMO in Lz. specialize (Lz (length k) (S (length k)) m i q q' x3 x4).
        rewrite K4, K3 in Lz. assert (C : length k = S (length k)).
        { apply Lz; [exact (nth_app_old _ _ _ _ (nth_last k (m, q)))
                   |replace (S (length k)) with (length (k ++ [(m, q)])) by (rewrite length_app; cbn; lia); apply nth_last
                   |exact Em4|exact E4|rewrite L3, L4; exact (eq_sym El)]. }
        lia.
      - (* the old attempt has committed *)
        assert (G1 : g = []) by (cbn in Lg; destruct g; [reflexivity|cbn in Lg; lia]). subst g.
        destruct (K5 i x q0 Ei G) as (c0 & Ec0). pose proof (nth_some_lt _ _ _ Ec0) as Lc0.
        pose proof (Sa z3 _ Zr3 Au3) as Lz. unfold ZLogicalAMO in Lz. specialize (Lz c0 (length k) i m q0 q x x3). rewrite K3 in Lz.
        assert (C : c0 = length k).
        { apply Lz; [exact (nth_app_old _ _ _ _ Ec0)|rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|exact Ei3|exact E3|rewrite L3; exact El]. }
        lia.
    Qed.

    Corollary es_amo_iff lv Pol : AMOSound lv Pol <-> SoundOn lv Pol.
    Proof. split; [exact (es_amo_safe lv Pol)|exact (es_soundon_amo lv Pol)]. Qed.

    (** So on the histories its own runs produce, every AMO-sound policy is contained in [KS]. *)
    Theorem es_amo_ks lv Pol z h l : AMOSound lv Pol -> ZRun z h -> ZOAuth A W Q' L wb lv Pol h -> Idle (za z) -> l < zn z ->
      Pol (OH lv h z) l -> KS lv (OH lv h z) l.
    Proof.
      intros Sa Zr Au I Lt Pl z' h' Zr' E I' Lt'.
      apply (es_amo_safe lv Pol Sa z' h' l Zr' (zoauth_obs lv Pol z h z' h' Zr Zr' (eq_sym E) Au) I' Lt'). rewrite E. exact Pl.
    Qed.

    (** And [KS] is AMO-sound. *)
    Corollary es_ks_amo lv : AMOSound lv (KS lv).
    Proof. apply es_soundon_amo. apply sound_soundon. apply ks_sound. Qed.
  End Contract4.
End Dec.
