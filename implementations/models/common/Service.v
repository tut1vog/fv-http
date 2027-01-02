(** * DELTA-O94-A (file Service): a server as a part of its own

    [Compose.origin] is one connection of a server: its states, its steps and
    its port.  Here is the server with all its connections.  Of whoever is at
    the other end it asks that no octet that came is taken back, and nothing
    of what the octets are, who wrote them, how many programs there are, or
    when they come.  A system that has the server as a part must show more
    ([Hosted]): that the part starts as the server does, and moves by the
    server's own rules, on one connection at a time.

    - [svc]: for each connection the octets that were brought to it ([v_in])
      and the state of the server there ([v_or]); [svc_step]: more is brought,
      to any of them, or the server takes one step on one of them, and read
      only what is there;
    - [Hosted view start step]: a system of any kind that uses the server so.
      [view] says what is brought and where the server is.  Two conditions, on
      the first state and on a step; neither names a proxy.  [host_hist]: each
      execution of the system is one of the server alone, with the same states
      of it;
    - [each_runs], [each_covered], [one_moves]: on each connection the server
      does a run of its own, has read no more than what was brought, and a step
      is of one connection or of none.  [hosted_runs]: so for a system: what is
      proved of one connection of the server holds there, whatever it is;
    - [still_can]: a step that the server can take stays open to it as long as
      it does not move there, whatever is done elsewhere;
    - [family]: any runs of it, one on each of some connections, happen
      together in one execution.  So no connection keeps another from
      anything, and the interface leaves out no execution of the server;
    - [joint_hosts]: [Compose.Joint] is such a system, with any proxy.

    [service]: a server and what it tells of itself ([sv_says]), which grows
    ([told_on]).  A fact is told for a connection, by its name; who else uses
    that name is not said.

    Nothing here is about one implementation, and nothing says that two
    programs agree.  The connections share nothing: a server that lets one
    wait for another (a limit on their number, one on the memory) is not such
    a server.  No axiom. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes.
From DMCommon Require Import Compose Hist.
Import ListNotations.
Local Open Scope list_scope.
Set Default Goal Selector "!".

(** ** One connection *)
Inductive or_run (O : origin) : or_st O -> Prop :=
| OrInit o : or_init O o -> or_run O o
| OrNext o o' : or_run O o -> or_step O o o' -> or_run O o'.
(** [fb_back]: what is enough for a state was enough for the one before it. *)
Record Fed (O : origin) : Prop := mkFed { fb_fit : Fit_origin O; fb_back : forall o o' x, or_step O o o' -> covers (or_down O) o' x -> covers (or_down O) o x }.

(** ** All of them *)
Section SERVER.
Variables (O : origin) (I : Type).
Record svc := Svc { v_in : I -> bytes; v_or : I -> or_st O }.
Definition svc_start (v : svc) : Prop := forall c, or_init O (v_or v c).
Inductive svc_step (v v' : svc) : Prop :=
| SvBring : (forall c, starts (v_in v c) (v_in v' c)) -> (forall c, v_or v' c = v_or v c) -> svc_step v v'
| SvMove c : or_step O (v_or v c) (v_or v' c) -> covers (or_down O) (v_or v' c) (v_in v c) -> (forall d, v_in v' d = v_in v d) -> (forall d, d = c \/ v_or v' d = v_or v d) -> svc_step v v'.
Definition svc_hist : (nat -> svc) -> nat -> Prop := Hist svc_start svc_step.

Theorem one_moves v v' : svc_step v v' -> (forall c, v_or v' c = v_or v c) \/ exists c, or_step O (v_or v c) (v_or v' c) /\ (forall d, v_in v' d = v_in v d) /\ forall d, d = c \/ v_or v' d = v_or v d.
Proof. intros [B E|c S _ In N]; [left; exact E|right; exists c; auto]. Qed.
Lemma in_grows v v' c : svc_step v v' -> starts (v_in v c) (v_in v' c).
Proof. intros [B _|d _ _ In _]; [exact (B c)|rewrite In; apply starts_refl]. Qed.
Lemma at_one v v' c : svc_step v v' -> v_or v' c = v_or v c \/ (or_step O (v_or v c) (v_or v' c) /\ covers (or_down O) (v_or v' c) (v_in v' c)).
Proof. intros [_ E|d S C In N]; [auto|]. destruct (N c) as [->|E]; [right; rewrite In; auto|auto]. Qed.
Lemma each_maybe v v' c : svc_step v v' -> Maybe (or_step O) (v_or v c) (v_or v' c).
Proof. intros S. destruct (at_one _ _ c S) as [E|(T & _)]; [left; exact E|right; exact T]. Qed.
Theorem each_runs h M n c : svc_hist h M -> n <= M -> or_run O (v_or (h n) c).
Proof.
  intros H L. revert c. refine (hist_all _ _ (fun v => forall c, or_run O (v_or v c)) h M _ _ H n L).
  - intros v S c. exact (OrInit _ _ (S c)).
  - intros v v' R S c. destruct (each_maybe _ _ c S) as [->|T]; [apply R|exact (OrNext _ _ _ (R c) T)].
Qed.
Theorem each_covered h M n c : Fit_origin O -> svc_hist h M -> n <= M -> covers (or_down O) (v_or (h n) c) (v_in (h n) c).
Proof.
  intros [_ W N] H L. revert c. refine (hist_all _ _ (fun v => forall c, covers (or_down O) (v_or v c) (v_in v c)) h M _ _ H n L).
  - intros v S c. exact (W _ [] _ (N _ (S c))).
  - intros v v' R S c. destruct (at_one _ _ c S) as [E|(_ & C)]; [|exact C]. destruct (in_grows _ _ c S) as (x & ->). rewrite E. exact (W _ _ _ (R c)).
Qed.
Lemma in_later h M n m c : svc_hist h M -> n <= m -> m <= M -> starts (v_in (h n) c) (v_in (h m) c).
Proof.
  intros H L. induction L as [|m L IH]; intros K; [apply starts_refl|]. exact (starts_trans _ _ _ (IH ltac:(lia)) (in_grows _ _ c (hi_step _ _ _ _ H m ltac:(lia)))).
Qed.

(** ** What can happen on one, whatever happens on the others *)
Hypothesis dec : forall a b : I, {a = b} + {a <> b}.
Definition set {T : Type} (c : I) (x : T) (f : I -> T) : I -> T := fun d => if dec d c then x else f d.
Lemma set_at {T : Type} c (x : T) f : set c x f c = x. Proof. unfold set. destruct (dec c c); [reflexivity|contradiction]. Qed.
Lemma set_off {T : Type} c (x : T) f d : d <> c -> set c x f d = f d. Proof. unfold set. intros N. destruct (dec d c); [contradiction|reflexivity]. Qed.
Lemma move v c o : or_step O (v_or v c) o -> covers (or_down O) o (v_in v c) -> svc_step v (Svc (v_in v) (set c o (v_or v))).
Proof.
  intros S C. apply (SvMove _ _ c); cbn [v_in v_or]; rewrite ?set_at; auto. intros d. destruct (dec d c) as [E|N]; [auto|right; exact (set_off _ _ _ _ N)].
Qed.
Theorem still_can h M n m c o : Fit_origin O -> svc_hist h M -> n <= m -> m <= M -> v_or (h m) c = v_or (h n) c ->
  or_step O (v_or (h n) c) o -> covers (or_down O) o (v_in (h n) c) -> svc_step (h m) (Svc (v_in (h m)) (set c o (v_or (h m)))).
Proof. intros [_ W _] H L K E S C. destruct (in_later _ _ _ _ c H L K) as (x & X). apply move; [rewrite E; exact S|rewrite X; exact (W _ _ _ C)]. Qed.

Definition There (v : svc) : Prop := exists h M, svc_hist h M /\ h M = v.
Lemma there_on v v' : There v -> svc_step v v' -> There v'.
Proof. intros (h & M & H & <-) S. exists (goes_on h M v'), (Datatypes.S M). split; [exact (hist_on _ _ _ _ _ H S)|apply goes_last]. Qed.
Variable o0 : or_st O.
Hypotheses (In0 : or_init O o0) (One : forall o, or_init O o -> o = o0).
Lemma walk o : Fed O -> or_run O o -> forall v c, covers (or_down O) o (v_in v c) -> There v -> v_or v c = o0 ->
  exists v', There v' /\ v_or v' c = o /\ (forall d, v_in v' d = v_in v d) /\ forall d, d <> c -> v_or v' d = v_or v d.
Proof.
  intros F R. induction R as [o N|o o' _ IH S]; intros v c C T E; [exists v; rewrite (One _ N); auto|]. destruct (IH v c (fb_back _ F _ _ _ S C) T E) as (v1 & T1 & E1 & I1 & N1).
  exists (Svc (v_in v1) (set c o' (v_or v1))). split; [apply (there_on _ _ T1), move; [rewrite E1; exact S|rewrite I1; exact C]|]. cbn [v_in v_or]. split; [apply set_at|]. split; [exact I1|]. intros d N. rewrite (set_off _ _ _ _ N). exact (N1 _ N).
Qed.
Theorem family cs (x : I -> bytes) (o : I -> or_st O) : Fed O -> NoDup cs -> (forall c, In c cs -> or_run O (o c) /\ covers (or_down O) (o c) (x c)) ->
  exists h M, svc_hist h M /\ (forall c, v_in (h M) c = x c) /\ (forall c, In c cs -> v_or (h M) c = o c) /\ forall c, ~ In c cs -> v_or (h M) c = o0.
Proof.
  intros F Nd A. enough (G : exists v, There v /\ (forall c, v_in v c = x c) /\ (forall c, In c cs -> v_or v c = o c) /\ forall c, ~ In c cs -> v_or v c = o0) by (destruct G as (v & (h & M & H & <-) & G); eauto).
  induction Nd as [|c cs No Nd IH].
  - exists (Svc x (fun _ => o0)). split; [|split; [reflexivity|split; [intros c []|reflexivity]]]. exists (fun _ => Svc x (fun _ => o0)), 0. split; [split; [intros c; exact In0|intros k K; lia]|reflexivity].
  - destruct IH as (v & T & X & B & Z); [intros d D; apply A; right; exact D|]. destruct (A c (or_introl eq_refl)) as (R & C). rewrite <- (X c) in C. destruct (walk _ F R v c C T (Z _ No)) as (v' & T' & E' & I' & N').
    exists v'. split; [exact T'|]. split; [intros d; rewrite I'; apply X|]. split.
    + intros d D. destruct (dec d c) as [->|N]; [exact E'|]. destruct D as [D|D]; [congruence|]. rewrite (N' _ N). exact (B _ D).
    + intros d D. rewrite N'; [apply Z; intros Q; apply D; right; exact Q|intros ->; apply D; left; reflexivity].
Qed.
End SERVER.
Arguments Svc {O I}. Arguments v_in {O I}. Arguments v_or {O I}.

(** ** A system that uses it *)
Record Hosted (O : origin) (I : Type) {W : Type} (view : W -> svc O I) (start : W -> Prop) (step : W -> W -> Prop) : Prop := mkHosted {
  ho_start : forall w, start w -> svc_start O I (view w); ho_step : forall w w', step w w' -> svc_step O I (view w) (view w') }.
Theorem host_hist O I W (view : W -> svc O I) start step h M : Hosted O I view start step -> Hist start step h M -> svc_hist O I (fun n => view (h n)) M.
Proof. intros [A B] [C D]. split; [exact (A _ C)|intros k K; exact (B _ _ (D _ K))]. Qed.
Corollary hosted_runs O I W (view : W -> svc O I) start step h M n c : Fit_origin O -> Hosted O I view start step -> Hist start step h M -> n <= M ->
  or_run O (v_or (view (h n)) c) /\ covers (or_down O) (v_or (view (h n)) c) (v_in (view (h n)) c).
Proof. intros F H R L. pose proof (host_hist _ _ _ _ _ _ _ _ H R) as R'. split; [exact (each_runs _ _ _ _ n c R' L)|exact (each_covered _ _ _ _ n c F R' L)]. Qed.
(** One connection, one client and any proxy. *)
Definition joint_view (P : proxy) (O : origin) (j : joint P O) : svc O unit := Svc (fun _ => jo_net j) (fun _ => jo_or j).
Theorem joint_hosts P O Cl B : Hosted O unit (joint_view P O) (jo_start P O B) (jo_step P O Cl).
Proof.
  split; [intros j (p & o & _ & N & _ & ->) c; exact N|]. intros j j' S. destruct S as [c p r o x _|c p r o p' _ _ _|c p r o x _|c p r o o' S C].
  - apply SvBring; intros; [apply starts_refl|reflexivity].
  - apply SvBring; intros; [apply starts_refl|reflexivity].
  - apply SvBring; intros; [exists x; reflexivity|reflexivity].
  - apply (SvMove _ _ _ _ tt); cbn; auto. intros []. auto.
Qed.

(** ** What it tells *)
Record service := Service { sv_origin : origin; sv_fact : Type; sv_says : or_st sv_origin -> sv_fact -> Prop }.
Record Fit_service (V : service) : Prop := mkFitS { fs_fed : Fed (sv_origin V); fs_grows : forall o o' f, or_step (sv_origin V) o o' -> sv_says V o f -> sv_says V o' f }.
Definition told (V : service) {I : Type} (v : svc (sv_origin V) I) (x : I * sv_fact V) : Prop := sv_says V (v_or v (fst x)) (snd x).
Lemma told_step V I (v v' : svc (sv_origin V) I) x : Fit_service V -> svc_step _ _ v v' -> told V v x -> told V v' x.
Proof. intros [_ G] S. unfold told. destruct (each_maybe _ _ _ _ (fst x) S) as [->|T]; [auto|exact (G _ _ _ T)]. Qed.
Theorem told_on V I W (view : W -> svc (sv_origin V) I) start step h M n m x : Fit_service V -> Hosted _ _ view start step -> Hist start step h M -> n <= m -> m <= M ->
  told V (view (h n)) x -> told V (view (h m)) x.
Proof.
  intros F H R L K. pose proof (host_hist _ _ _ _ _ _ _ _ H R) as R'. exact (grows_along _ _ (told V) (fun k => view (h k)) M x (fun v v' S => told_step V I v v' x F S) R' n m L K).
Qed.
