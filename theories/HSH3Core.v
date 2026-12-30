(** * HS669 (file HSH3Core): from an HF-X execution to the facts SD 2.0
      asks of it

    SD 2.0 is frozen.  Its HTTP/3 extraction is [TRUnits3.Src3], over a
    connection [HFXH3End.CRun] whose octet events are exactly an HF-X
    execution ([HFXH3End.xs]), and [TRUnits3.src3_core] says the core
    holds of those facts exactly when there is no desync - provided the
    connection satisfies [TRExact3.Full_frames], [TRExact3.One_way] and
    [TRExact3.Done_then].

    This file supplies those inputs for the HS domain, and **only** from
    what the execution and the two ends' obligations already give: no
    source is filled in from outside.

    - [said_says], [in_two], [one_way_in]: [TRExact3.One_way] follows from
      the reader's own rules - [HSH3Once.delivered_once] already says that
      two deliveries at one index are on different streams;
    - [lift_ends]: an execution plus the ends' acts is a connection.  The
      acts are placed after every octet event, so [TRExact3.Done_then] and
      [HFXH3End.Prompted] hold by construction and the facts of
      [TRConn3.Conn3] see the same octets;
    - the three witnesses: each is a connection, with the core equivalence
      of [TRUnits3.src3_core] in hand.

    Whether the core actually holds - that is, whether these executions
    are free of [TRUnits3.Desync3] - is the next round's question (HS670),
    and attribution is after it (HS671). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXH3End HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg HSH3Read HSH3Hold HSH3Live HSH3Part
  TRCommon TRGate TRDesync TRDesyncThree TRExact3 TRConn3 TRUnits TRUnits3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** What a written unit is *)

Lemma said_says w i x t :
  In x (said w i t) -> exists ww ii u fs, In (XSay ww ii (fst x) u fs) t.
Proof.
  induction t as [|e t IH]; [cbn; contradiction|].
  cbn [said flat_map]. intros I. apply in_app_or in I as [I|I].
  - destruct e as [w0 i0 txt u fs| | | | | | | | ]; cbn in I; try contradiction.
    destruct (same_side w0 w && (i0 =? i)); cbn in I; [|contradiction].
    destruct I as [<-|[]]. cbn [fst]. exists w0, i0, u, fs. now left.
  - destruct (IH I) as (a & b & c & d & J). exists a, b, c, d. now right.
Qed.

(** ** Two members of one list *)

Lemma in_two {A} (a b : A) (t : list A) :
  In a t -> In b t ->
  a = b \/ (exists t1 u1 u2, t = t1 ++ a :: u1 ++ b :: u2)
        \/ (exists t1 u1 u2, t = t1 ++ b :: u1 ++ a :: u2).
Proof.
  induction t as [|e t IH]; [contradiction|].
  intros [<-|Ia] [<-|Ib].
  - now left.
  - right. left. apply in_split in Ib as (u1 & u2 & ->). exists [], u1, u2. reflexivity.
  - right. right. apply in_split in Ia as (u1 & u2 & ->). exists [], u1, u2. reflexivity.
  - destruct (IH Ia Ib) as [E|[(t1 & u1 & u2 & ->)|(t1 & u1 & u2 & ->)]].
    + now left.
    + right. left. exists (e :: t1), u1, u2. reflexivity.
    + right. right. exists (e :: t1), u1, u2. reflexivity.
Qed.

(** ** One index, one stream, one field list *)

(** This is [TRExact3.One_way] for one reader, and it is the reader's own
    rule that gives it: by [HSH3Once.delivered_once] two deliveries at one
    index are on different streams, so two on the same stream at one index
    are the same delivery. *)
Theorem one_way_in p q m b w t i :
  In_ p q m b w t i ->
  forall s s' fs fs' f f' j,
    In (XDec w (Deliver s fs f) j) t -> In (XDec w (Deliver s' fs' f') j) t ->
    stream s = stream s' -> fs = fs'.
Proof.
  intros H s s' fs fs' f f' j I1 I2 Es.
  destruct (in_two _ _ _ I1 I2) as [E|[(t1 & u1 & u2 & E)|(t1 & u1 & u2 & E)]].
  - now injection E as _ <- _.
  - exfalso. exact (delivered_once p q m b w t i t1 u1 u2 s s' fs fs' f f' j H E Es).
  - exfalso. refine (delivered_once p q m b w t i t1 u1 u2 s' s fs' fs f' f j H E _).
    now symmetry.
Qed.

(** ** The ends' acts, after the octets *)

(** [CEnd w i] is [w] learning that the half it reads on stream [i] is
    over; [CDone w i] is [w] declaring the message there whole.  Both
    leave the state as it is, so they can follow a finished execution. *)
Fixpoint acts (l : list (side * nat)) : list cev :=
  match l with [] => [] | (w, i) :: r => CEnd w i :: CDone w i :: acts r end.

Definition Can_end (s : ist) (a : side * nat) : Prop :=
  let '(w, i) := a in
  x_live s w = true /\ x_stop s (opposite w) i = false
  /\ x_fin s (opposite w) i = true
  /\ x_took s (opposite w) i = length (x_txt s (opposite w) i).

Lemma app_split_at {A} (a : A) (c : list A) : forall d t1 t2,
  c ++ d = t1 ++ a :: t2 ->
  (exists u2, t1 ++ a :: u2 = c) \/ (exists u1, t1 = c ++ u1 /\ d = u1 ++ a :: t2).
Proof.
  induction c as [|e c IH]; intros d t1 t2 E.
  - right. exists t1. split; [reflexivity|exact E].
  - destruct t1 as [|f t1]; cbn in E.
    + injection E as <- <-. left. exists c. reflexivity.
    + injection E as <- E. destruct (IH _ _ _ E) as [(u2 & Eu)|(u1 & -> & Eu)].
      * left. exists u2. cbn. now rewrite Eu.
      * right. exists u1. split; [reflexivity|exact Eu].
Qed.

Lemma xs_nil c : (forall x, ~ In (CX x) c) -> xs c = [].
Proof.
  induction c as [|e c IH]; [reflexivity|]. intros H. destruct e as [x| | ].
  - exfalso. exact (H x (or_introl eq_refl)).
  - cbn [xs flat_map]. apply IH. intros y I. exact (H y (or_intror I)).
  - cbn [xs flat_map]. apply IH. intros y I. exact (H y (or_intror I)).
Qed.

Lemma acts_no_cx l x : ~ In (CX x) (acts l).
Proof.
  induction l as [|[w i] l IH]; cbn [acts]; [cbn; intros []|].
  intros [E|[E|I]]; [discriminate E|discriminate E|exact (IH I)].
Qed.

Lemma acts_xs l : xs (acts l) = [].
Proof. apply xs_nil. intros x. apply acts_no_cx. Qed.

Lemma cx_no_done t who i : forall t1 t2, map CX t <> t1 ++ CDone who i :: t2.
Proof.
  intros t1 t2 E. assert (I : In (CDone who i) (map CX t))
    by (rewrite E; apply in_or_app; right; now left).
  apply in_map_iff in I as (x & E2 & _). discriminate E2.
Qed.

Lemma act_run s w i c : CRun c s -> Can_end s (w, i) -> CRun (c ++ [CEnd w i; CDone w i]) s.
Proof.
  intros R (Lv & St & Fi & To).
  assert (R1 : CRun (c ++ [CEnd w i]) s)
    by (apply (CR_step _ _ _ _ R); constructor; assumption).
  assert (R2 : CRun ((c ++ [CEnd w i]) ++ [CDone w i]) s)
    by (apply (CR_step _ _ _ _ R1); constructor; assumption).
  rewrite <- app_assoc in R2. exact R2.
Qed.

Lemma acts_run s l : forall c, CRun c s -> Forall (Can_end s) l -> CRun (c ++ acts l) s.
Proof.
  induction l as [|[w i] l IH]; intros c R F.
  - cbn [acts]. now rewrite app_nil_r.
  - inversion F as [|? ? Ca Fl]; subst.
    replace (c ++ acts ((w, i) :: l)) with ((c ++ [CEnd w i; CDone w i]) ++ acts l)
      by (cbn [acts]; rewrite <- app_assoc; reflexivity).
    exact (IH _ (act_run _ _ _ _ R Ca) Fl).
Qed.

Lemma prompted_pair c w i : Prompted c -> Prompted (c ++ [CEnd w i; CDone w i]).
Proof.
  intros Pr who j t1 t2 E.
  destruct (app_split_at (CDone who j) c _ _ _ E) as [(u2 & Eu)|(u1 & -> & Eu)].
  - exact (Pr who j t1 u2 (eq_sym Eu)).
  - destruct u1 as [|a [|b u1]]; cbn in Eu; [discriminate Eu| |].
    + inversion Eu; subst. apply in_or_app. right. now left.
    + exfalso. assert (L := f_equal (@length cev) Eu). cbn in L.
      rewrite length_app in L. cbn in L. lia.
Qed.

Lemma prompted_acts l : forall c, Prompted c -> Prompted (c ++ acts l).
Proof.
  induction l as [|[w i] l IH]; intros c Pr.
  - cbn [acts]. now rewrite app_nil_r.
  - replace (c ++ acts ((w, i) :: l)) with ((c ++ [CEnd w i; CDone w i]) ++ acts l)
      by (cbn [acts]; rewrite <- app_assoc; reflexivity).
    exact (IH _ (prompted_pair _ _ _ Pr)).
Qed.

(** The octets are the execution's own. *)
Lemma xs_map t : xs (map CX t) = t.
Proof.
  induction t as [|e t IH]; [reflexivity|].
  replace (map CX (e :: t)) with ([CX e] ++ map CX t) by reflexivity.
  rewrite xs_app. change (xs [CX e]) with [e]. now rewrite IH.
Qed.

Lemma lift_xs t l : xs (map CX t ++ acts l) = t.
Proof. rewrite xs_app, acts_xs, app_nil_r. apply xs_map. Qed.

(** Every declaration follows the learning it needs. *)
Lemma lift_prompted t l : Prompted (map CX t ++ acts l).
Proof.
  apply prompted_acts. intros who i t1 t2 E. exfalso. exact (cx_no_done t who i t1 t2 E).
Qed.

(** Nothing of a message is read after a declaration about it. *)
Lemma lift_done_then t l : Done_then (map CX t ++ acts l).
Proof.
  intros w i t1 t2 E.
  destruct (app_split_at (CDone w i) (map CX t) _ _ _ E) as [(u2 & Eu)|(u1 & -> & Eu)].
  - exfalso. exact (cx_no_done t w i t1 u2 (eq_sym Eu)).
  - assert (N : forall x, ~ In (CX x) t2).
    { intros x I. refine (acts_no_cx l x _). rewrite Eu. apply in_or_app. right. now right. }
    now rewrite (xs_nil _ N).
Qed.

(** An execution, with the ends' acts placed after every octet event, is a
    connection; it holds the same octets, every declaration follows the
    learning it needs, and nothing of a message is read after a
    declaration about it. *)
Theorem lift_ends t s l :
  XRun t s -> Forall (Can_end s) l ->
  CRun (map CX t ++ acts l) s
  /\ xs (map CX t ++ acts l) = t
  /\ Prompted (map CX t ++ acts l)
  /\ Done_then (map CX t ++ acts l).
Proof.
  intros R F. split; [exact (acts_run _ _ _ (proj1 (xrun_c _ _ R)) F)|].
  split; [apply lift_xs|]. split; [apply lift_prompted|apply lift_done_then].
Qed.

(** ** One index, one stream: the connection's own form *)

(** Each end brings its own limits and budget: nothing here asks the two
    to agree on them (F358). *)
Theorem one_way_pair p1 q1 m1 b1 p2 q2 m2 b2 t i1 i2 (c : list cev) :
  In_ p1 q1 m1 b1 AtClient t i1 -> In_ p2 q2 m2 b2 AtServer t i2 -> xs c = t -> One_way c.
Proof.
  intros H1 H2 E w s s' fs fs' f f' j I1 I2 Es. rewrite E in I1, I2.
  destruct w.
  - exact (one_way_in _ _ _ _ AtClient t i1 H1 s s' fs fs' f f' j I1 I2 Es).
  - exact (one_way_in _ _ _ _ AtServer t i2 H2 s s' fs fs' f f' j I1 I2 Es).
Qed.

(** ** HS660's execution as a connection *)

Definition fit_acts : list (side * nat) := [(AtServer, 0); (AtClient, 0)].
Definition fit_c : list cev := map CX fit_t ++ acts fit_acts.

Lemma fit_c_xs : xs fit_c = fit_t.
Proof. apply lift_xs. Qed.

Theorem fit_prompted : Prompted fit_c.
Proof. apply lift_prompted. Qed.

Theorem fit_done_then : Done_then fit_c.
Proof. apply lift_done_then. Qed.

Theorem fit_one_way : One_way fit_c.
Proof.
  destruct fit_reads_client as (i1 & H1). destruct fit_reads_server as (i2 & H2).
  exact (one_way_pair _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 fit_c_xs).
Qed.

(** [TRExact3.Full_frames] asks that no written unit is empty.  For any
    execution it is exactly "the execution says no empty unit". *)
Lemma full_frames_of t c :
  xs c = t -> (forall ww ii u fs, ~ In (XSay ww ii [] u fs) t) -> Full_frames c.
Proof.
  intros E NE w i x I N. rewrite E in I.
  apply said_says in I as (a & b & u & fs & J). rewrite N in J. exact (NE a b u fs J).
Qed.

Theorem fit_full_frames : Full_frames fit_c.
Proof.
  apply (full_frames_of fit_t); [exact fit_c_xs|].
  intros a b u fs J. vm_compute in J. repeat (destruct J as [E|J]; [inversion E|]). exact J.
Qed.

Theorem fit_is_a_connection : exists s,
  CRun fit_c s /\ xs fit_c = fit_t /\ Prompted fit_c /\ Done_then fit_c.
Proof.
  destruct (xgo ist0 fit_t) as [s|] eqn:G; [|vm_compute in G; discriminate G].
  exists s. unfold fit_c. apply lift_ends; [exact (xgo_ok _ _ G)|].
  vm_compute in G. injection G as <-.
  repeat (apply Forall_cons; [now vm_compute|]). apply Forall_nil.
Qed.

(** And so the frozen equivalence of SD 2.0 applies to it: the core of the
    facts extracted from this execution holds exactly when the execution
    has no desync.  Nothing was filled in from outside - the connection is
    the execution, and the three side conditions came from the two ends'
    own obligations. *)
Theorem fit_core_iff : Core (Src3 fit_c) <-> ~ Desync3 fit_c.
Proof.
  destruct fit_is_a_connection as (s & R & _).
  exact (src3_core fit_c s R fit_full_frames fit_one_way fit_done_then).
Qed.

(** ** What a declaration needs from the reader (HS669-C-1)

    [Can_end] is liveness, no reset, and [HSH3Live.ReadComplete] - the
    reader's own consumption, not the writer's FIN.  So SD 2.0's
    declaration of a whole message, in this lifting, rests on exactly the
    fact HS669-C-1 separated out. *)
Theorem can_end_is_read_complete s w i :
  Can_end s (w, i) <->
  (x_live s w = true /\ x_stop s (opposite w) i = false /\ ReadComplete w i s).
Proof. unfold Can_end, ReadComplete, Drained. reflexivity. Qed.

(** ** The staged execution as a connection *)

Definition part_acts : list (side * nat) := [(AtServer, 0); (AtClient, 0)].
Definition part_c : list cev := map CX par_t ++ acts part_acts.

Lemma part_c_xs : xs part_c = par_t.
Proof. apply lift_xs. Qed.

Theorem part_prompted : Prompted part_c.
Proof. apply lift_prompted. Qed.

Theorem part_done_then : Done_then part_c.
Proof. apply lift_done_then. Qed.

Theorem part_one_way : One_way part_c.
Proof.
  destruct par_reads_client as (i1 & H1). destruct par_reads_server as (i2 & H2).
  exact (one_way_pair _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 part_c_xs).
Qed.

Theorem part_full_frames : Full_frames part_c.
Proof.
  apply (full_frames_of par_t); [exact part_c_xs|].
  intros a b u fs J. vm_compute in J. repeat (destruct J as [E|J]; [inversion E|]). exact J.
Qed.

Theorem part_is_a_connection : exists s,
  CRun part_c s /\ xs part_c = par_t /\ Prompted part_c /\ Done_then part_c.
Proof.
  destruct (xgo ist0 par_t) as [s|] eqn:G; [|vm_compute in G; discriminate G].
  exists s. unfold part_c. apply lift_ends; [exact (xgo_ok _ _ G)|].
  vm_compute in G. injection G as <-.
  repeat (apply Forall_cons; [now vm_compute|]). apply Forall_nil.
Qed.

Theorem part_core_iff : Core (Src3 part_c) <-> ~ Desync3 part_c.
Proof.
  destruct part_is_a_connection as (s & R & _).
  exact (src3_core part_c s R part_full_frames part_one_way part_done_then).
Qed.

(** ** Stage B is not told the lane is over; stage C is

    [HFXH3End.CEnd] is the transport telling the reader that the half it
    reads is over and taken; [Can_end] is its condition.  At B that
    condition fails and at C it holds. **This is not the same as being
    unable to declare**: see the next section. *)
Theorem stage_b_no_end_notice :
  exists s, XRun par_b s /\ ~ Can_end s (AtClient, 0).
Proof.
  eexists. split; [apply xgo_ok; vm_compute; reflexivity|].
  intros (_ & _ & _ & E). vm_compute in E. discriminate E.
Qed.

Theorem stage_c_end_notice :
  exists s, XRun par_c s /\ Can_end s (AtClient, 0).
Proof.
  eexists. split; [apply xgo_ok; vm_compute; reflexivity|].
  now vm_compute.
Qed.

(** ** HS661's two-stream execution, and HS666's cancelled one

    The same lifting, with the acts each execution's own state allows.  In
    HS666 the server stopped reading the client's stream 0 and never ended
    its own, so neither end may declare anything there: the acts are the
    two halves of stream 4 only. *)

Definition mix_acts : list (side * nat) :=
  [(AtServer, 0); (AtClient, 0); (AtServer, 4); (AtClient, 4)].
Definition mix_c : list cev := map CX mix_t ++ acts mix_acts.

Lemma mix_c_xs : xs mix_c = mix_t.
Proof. apply lift_xs. Qed.

Theorem mix_one_way : One_way mix_c.
Proof.
  destruct mix_reads_client as (i1 & H1). destruct mix_reads_server as (i2 & H2).
  exact (one_way_pair _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 mix_c_xs).
Qed.

Theorem mix_full_frames : Full_frames mix_c.
Proof.
  apply (full_frames_of mix_t); [exact mix_c_xs|].
  intros a b u fs J. vm_compute in J. repeat (destruct J as [E|J]; [inversion E|]). exact J.
Qed.

Theorem mix_is_a_connection : exists s,
  CRun mix_c s /\ xs mix_c = mix_t /\ Prompted mix_c /\ Done_then mix_c.
Proof.
  destruct (xgo ist0 mix_t) as [s|] eqn:G; [|vm_compute in G; discriminate G].
  exists s. unfold mix_c. apply lift_ends; [exact (xgo_ok _ _ G)|].
  vm_compute in G. injection G as <-.
  repeat (apply Forall_cons; [now vm_compute|]). apply Forall_nil.
Qed.

Theorem mix_core_iff : Core (Src3 mix_c) <-> ~ Desync3 mix_c.
Proof.
  destruct mix_is_a_connection as (s & R & _).
  exact (src3_core mix_c s R mix_full_frames mix_one_way (lift_done_then _ _)).
Qed.

Definition cut_acts : list (side * nat) := [(AtServer, 4); (AtClient, 4)].
Definition cut_c : list cev := map CX cut_t ++ acts cut_acts.

Lemma cut_c_xs : xs cut_c = cut_t.
Proof. apply lift_xs. Qed.

Theorem cut_one_way : One_way cut_c.
Proof.
  destruct cut_reads_client as (i1 & H1). destruct cut_reads_server as (i2 & H2).
  exact (one_way_pair _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 cut_c_xs).
Qed.

Theorem cut_full_frames : Full_frames cut_c.
Proof.
  apply (full_frames_of cut_t); [exact cut_c_xs|].
  intros a b u fs J. vm_compute in J. repeat (destruct J as [E|J]; [inversion E|]). exact J.
Qed.

Theorem cut_is_a_connection : exists s,
  CRun cut_c s /\ xs cut_c = cut_t /\ Prompted cut_c /\ Done_then cut_c.
Proof.
  destruct (xgo ist0 cut_t) as [s|] eqn:G; [|vm_compute in G; discriminate G].
  exists s. unfold cut_c. apply lift_ends; [exact (xgo_ok _ _ G)|].
  vm_compute in G. injection G as <-.
  repeat (apply Forall_cons; [now vm_compute|]). apply Forall_nil.
Qed.

Theorem cut_core_iff : Core (Src3 cut_c) <-> ~ Desync3 cut_c.
Proof.
  destruct cut_is_a_connection as (s & R & _).
  exact (src3_core cut_c s R cut_full_frames cut_one_way (lift_done_then _ _)).
Qed.

(** The cancelled lane admits no declaration from either end: the server
    stopped reading the client's stream 0, and its own stream 0 never
    ended. *)
Theorem cut_zero_no_declaration :
  exists s, XRun cut_t s /\ ~ Can_end s (AtServer, 0) /\ ~ Can_end s (AtClient, 0).
Proof.
  eexists. split; [apply xgo_ok; vm_compute; reflexivity|].
  split.
  - intros (_ & E & _). vm_compute in E. discriminate E.
  - intros (_ & _ & E & _). vm_compute in E. discriminate E.
Qed.

(** ** An early declaration is still a run (F357)

    [HFXH3End.CS_done] asks only that the declaring end is alive.  So the
    HTTP reader may declare a message whole where the transport has told
    it nothing - at stage B, with a DATA frame still unread, and on
    HS666's cancelled lane.  HF keeps that ability on purpose
    ([HFXH3End.done_anywhere]). *)
Theorem declare_needs_only_life s w i : x_live s w = true -> CStep s (CDone w i) s.
Proof. exact (CS_done s w i). Qed.

(** Such a declaration is a legal connection, holding the same octets. *)
Lemma early_done_run t s w i :
  XRun t s -> x_live s w = true ->
  CRun (map CX t ++ [CDone w i]) s /\ xs (map CX t ++ [CDone w i]) = t.
Proof.
  intros R L. destruct (xrun_c _ _ R) as (CR & E).
  assert (CR2 : CRun (map CX t ++ []) s) by now rewrite app_nil_r.
  destruct (done_anywhere (map CX t) [] s s w i CR CR2 L) as (D1 & D2).
  split; [exact D1|]. rewrite D2, app_nil_r. exact E.
Qed.

(** And it is exactly what [HFXH3End.Prompted] forbids: no [CEnd] came
    before it. *)
Lemma early_done_not_prompted t w i : ~ Prompted (map CX t ++ [CDone w i]).
Proof.
  intros P. specialize (P w i (map CX t) [] eq_refl).
  apply in_map_iff in P as (x & E & _). discriminate E.
Qed.

(** Stage B: the reader is told nothing ([stage_b_no_end_notice]) and
    declares anyway.  Whether that early declaration is a desync is for
    SD 2.0's frozen definition to say - this file does not judge it. *)
Theorem stage_b_early_done :
  exists s, CRun (map CX par_b ++ [CDone AtClient 0]) s
    /\ xs (map CX par_b ++ [CDone AtClient 0]) = par_b
    /\ ~ Prompted (map CX par_b ++ [CDone AtClient 0]).
Proof.
  destruct (xgo ist0 par_b) as [s|] eqn:G; [|vm_compute in G; discriminate G].
  assert (R : XRun par_b s) by exact (xgo_ok _ _ G).
  assert (L : x_live s AtClient = true) by (vm_compute in G; injection G as <-; reflexivity).
  destruct (early_done_run _ _ AtClient 0 R L) as (D1 & D2).
  exists s. split; [exact D1|]. split; [exact D2|apply early_done_not_prompted].
Qed.

(** HS666's cancelled lane, the same way: the server can declare the
    request whole on stream 0 although it stopped reading it. *)
Theorem cut_zero_early_done :
  exists s, CRun (map CX cut_t ++ [CDone AtServer 0]) s
    /\ xs (map CX cut_t ++ [CDone AtServer 0]) = cut_t
    /\ ~ Prompted (map CX cut_t ++ [CDone AtServer 0]).
Proof.
  destruct (xgo ist0 cut_t) as [s|] eqn:G; [|vm_compute in G; discriminate G].
  assert (R : XRun cut_t s) by exact (xgo_ok _ _ G).
  assert (L : x_live s AtServer = true) by (vm_compute in G; injection G as <-; reflexivity).
  destruct (early_done_run _ _ AtServer 0 R L) as (D1 & D2).
  exists s. split; [exact D1|]. split; [exact D2|apply early_done_not_prompted].
Qed.

(** ** [Full_frames] comes from the domain after all (F358)

    Every writing step of [HFXH3Plays.Out] asks [HFXH3Units.read_unit] to
    succeed on the text it writes, and [HFXH3Units.unit_nonempty] says no
    read succeeds on no octets.  So a compliant end never writes an empty
    unit, and the side condition needs no new premise on the domain. *)
Lemma out_says_nonempty p q m b w t o :
  Out p q m b w t o -> forall i x, In x (said w i t) -> fst x <> [].
Proof.
  induction 1 as [|t o sid txt ty O IH R En|t o sid txt c e' O IH El R Up
                  |t o sid txt blk sec fs e' O IH K R Ps Em|t o sid txt f O IH N R
                  |t o sid txt f O IH R|t o sid txt ty O IH R En|t o sid txt f e' O IH Dl R Rs
                  |t o sid txt u O IH N1 N2|t o op j O IH|t o e O IH Q];
    intros i x I; try (cbn [said flat_map] in I; contradiction);
    rewrite said_app in I; apply in_app_or in I as [I|I]; try (exact (IH i x I));
    cbn [said flat_map app] in I.
  - destruct (same_side w w && (sid =? i)); cbn in I; [|contradiction].
    destruct I as [<-|[]]. cbn [fst]. intros ->. exact (unit_nonempty _ _ _ _ R).
  - destruct (same_side w w && (sid =? i)); cbn in I; [|contradiction].
    destruct I as [<-|[]]. cbn [fst]. intros ->. exact (unit_nonempty _ _ _ _ R).
  - destruct (same_side w w && (sid =? i)); cbn in I; [|contradiction].
    destruct I as [<-|[]]. cbn [fst]. intros ->. exact (unit_nonempty _ _ _ _ R).
  - destruct (same_side w w && (sid =? i)); cbn in I; [|contradiction].
    destruct I as [<-|[]]. cbn [fst]. intros ->. exact (unit_nonempty _ _ _ _ R).
  - destruct (same_side w w && (sid =? i)); cbn in I; [|contradiction].
    destruct I as [<-|[]]. cbn [fst]. intros ->. exact (unit_nonempty _ _ _ _ R).
  - contradiction.
  - contradiction.
  - contradiction.
  - contradiction.
  - destruct e as [v k txt u fs| | | | | | | | ]; cbn [said flat_map] in I; try contradiction.
    cbn [quiet] in Q. destruct (same_side v w); [discriminate Q|cbn in I; contradiction].
Qed.

Theorem full_frames_from_fit t s c1 b1 d1 e1 (c : list cev) :
  H3Fit t s c1 b1 d1 e1 -> xs c = t -> Full_frames c.
Proof.
  intros F E w i x I. rewrite E in I.
  destruct (ft_client _ _ _ _ _ _ F) as ((pc & qc & oc & Oc) & _).
  destruct (ft_server _ _ _ _ _ _ F) as ((ps & qs & os & Os) & _).
  destruct w.
  - exact (out_says_nonempty _ _ _ _ _ _ _ Oc i x I).
  - exact (out_says_nonempty _ _ _ _ _ _ _ Os i x I).
Qed.

(** So the four per-execution checks above are consequences of the domain
    alone, and [TRExact3.Full_frames] is no longer an extra assumption. *)
Theorem domain_gives_full_frames :
  Full_frames fit_c /\ Full_frames part_c /\ Full_frames mix_c /\ Full_frames cut_c.
Proof.
  split; [destruct fit_is_a_pair as (s & F); exact (full_frames_from_fit _ _ _ _ _ _ _ F fit_c_xs)|].
  split; [destruct par_is_a_pair as (s & F); exact (full_frames_from_fit _ _ _ _ _ _ _ F part_c_xs)|].
  split; [destruct mix_is_a_pair as (s & F); exact (full_frames_from_fit _ _ _ _ _ _ _ F mix_c_xs)
         |destruct cut_is_a_pair as (s & F); exact (full_frames_from_fit _ _ _ _ _ _ _ F cut_c_xs)].
Qed.
