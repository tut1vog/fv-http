(** * HS669-A (file HSH3Read): the reader's message instance, by the
      positions it read at (F347), and the split is unique (F348)

    HS668 put the reader's instance as a pair of lists - the fields it
    delivered and the DATA it read - and that pair loses the order the
    reads came in.  HS660's own execution shows why that matters: the
    client reads the HEADERS frame, then two DATA frames, and only then
    delivers the decoded response fields.  So the instance cannot be put
    back together by delivery time.

    Here the instance is built at the positions the reader read at:

    - [Delivered], [dlv_of], [dlv_of_sound]: what the reader delivered for
      the j-th unit of a lane, as a relation and as the function that
      finds it in the execution.  The index is HS664's: the one that
      [HFXH3Plays.In_] and [HFXH3Life.Consistent3] already use;
    - [read_evs], [reads_as], [ReadsAs], [reads_as_sound]: the lane's
      frame events in read order, each field section filled in with the
      fields delivered *for that position*.  A lane with a field section
      that was never delivered has no event list at all - that is what
      HS666's cancelled stream looks like here;
    - [ReaderNone], [ReaderPart], [ReaderWhole]: not delivered, a message
      so far, a message whose lane is over.  The delivery time is kept
      apart from the structure: [fit_delivery_after_data] shows the
      client's delivery of the response fields coming after both DATA
      reads, on the very execution whose instance is in read order;
    - [split_cases], [split_unique]: the split of HS668 is unique (F348).

    Still open: the field sections of interim responses have no instance
    of their own, a lane that ends with a trailer is not covered, and the
    reader's instance is still not a general source of SD 2.0 facts
    (F349, F350).  Attribution stays outside the model (F311, F312). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg
  TRCommon.
From FvHttp Require XH3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** What the reader delivered for one position *)

Definition Delivered (w : side) (sid j : nat) (t : list xev) (fs : list field) : Prop :=
  exists s f, In (XDec w (Deliver s fs f) j) t /\ stream s = sid.

Fixpoint dlv_of (w : side) (sid : nat) (t : list xev) (j : nat) : option (list field) :=
  match t with
  | [] => None
  | XDec v (Deliver s fs _) k :: r =>
      if same_side v w && (stream s =? sid) && (k =? j) then Some fs else dlv_of w sid r j
  | _ :: r => dlv_of w sid r j
  end.

Lemma dlv_of_sound w sid t j fs : dlv_of w sid t j = Some fs -> Delivered w sid j t fs.
Proof.
  induction t as [|e t IH]; [discriminate|].
  destruct e as [| | |v [s0|cmd|s fs0 f|id nt|n] k| | | | | ]; cbn [dlv_of];
    try (intros H; destruct (IH H) as (s & f & I & Es); exists s, f; split; [now right|exact Es]).
  destruct (same_side v w && (stream s =? sid) && (k =? j)) eqn:K.
  - intros H. injection H as <-.
    apply andb_true_iff in K as (K1 & Ej). apply andb_true_iff in K1 as (Kw & Esid).
    apply Nat.eqb_eq in Ej. apply Nat.eqb_eq in Esid.
    apply same_side_iff in Kw. subst.
    exists s, f. split; [|reflexivity]. now left.
  - intros H. destruct (IH H) as (s1 & f1 & I & Es). exists s1, f1. split; [now right|exact Es].
Qed.

(** ** The lane's events, in the order they were read *)

Fixpoint read_evs (dlv : nat -> option (list field)) (j : nat) (l : list (bytes * unit3))
  : option (list event) :=
  match l with
  | [] => Some []
  | (_, u) :: r =>
      match u with
      | UFrame (FHeaders _) =>
          match dlv j, read_evs dlv (S j) r with
          | Some fs, Some evs => Some (Headers fs :: evs)
          | _, _ => None
          end
      | UFrame (FData d) => option_map (fun evs => Data d :: evs) (read_evs dlv (S j) r)
      | _ => read_evs dlv (S j) r
      end
  end.

Definition reads_as (w : side) (sid : nat) (t : list xev) : option (list event) :=
  read_evs (dlv_of w sid t) 0 (heard w sid t).

Inductive ReadsAs (w : side) (sid : nat) (t : list xev)
  : nat -> list (bytes * unit3) -> list event -> Prop :=
| RA_nil j : ReadsAs w sid t j [] []
| RA_head j txt blk fs r evs :
    Delivered w sid j t fs -> ReadsAs w sid t (S j) r evs ->
    ReadsAs w sid t j ((txt, UFrame (FHeaders blk)) :: r) (Headers fs :: evs)
| RA_data j txt d r evs :
    ReadsAs w sid t (S j) r evs ->
    ReadsAs w sid t j ((txt, UFrame (FData d)) :: r) (Data d :: evs)
| RA_skip j txt u r evs :
    (forall b, u <> UFrame (FHeaders b)) -> (forall d, u <> UFrame (FData d)) ->
    ReadsAs w sid t (S j) r evs -> ReadsAs w sid t j ((txt, u) :: r) evs.

Lemma read_evs_sound w sid t l : forall j evs,
  read_evs (dlv_of w sid t) j l = Some evs -> ReadsAs w sid t j l evs.
Proof.
  induction l as [|[txt u] l IH]; intros j evs H.
  - cbn in H. injection H as <-. constructor.
  - destruct u as [ty|[d|blk|ci|ps|pid pb|gi|mi|pt|ut up]|c|f]; cbn [read_evs] in H;
      try (constructor; [discriminate|discriminate|exact (IH _ _ H)]).
    + destruct (read_evs (dlv_of w sid t) (S j) l) as [evs0|] eqn:E; cbn in H; [|discriminate].
      injection H as <-. constructor. exact (IH _ _ E).
    + destruct (dlv_of w sid t j) as [fs|] eqn:D; [|discriminate].
      destruct (read_evs (dlv_of w sid t) (S j) l) as [evs0|] eqn:E; [|discriminate].
      injection H as <-. constructor; [exact (dlv_of_sound _ _ _ _ _ D)|exact (IH _ _ E)].
Qed.

(** Every field section in the reader's instance was delivered for the
    position it stands at, and every DATA payload was read at its own. *)
Theorem reads_as_sound w sid t evs :
  reads_as w sid t = Some evs -> ReadsAs w sid t 0 (heard w sid t) evs.
Proof. apply read_evs_sound. Qed.

(** ** Not delivered, a message so far, a message whose lane is over *)

(** The lane the reader reads has been ended by its writer. *)
Definition PeerFinished (w : side) (sid : nat) (t : list xev) : Prop :=
  In (XFin (opposite w) sid) t.

Definition ReaderNone (d : direction) (w : side) (sid : nat) (t : list xev) : Prop :=
  forall evs is_ h bs, reads_as w sid t = Some evs -> scan d evs <> Some (Content is_ h bs).

Definition ReaderPart (d : direction) (w : side) (sid : nat) (t : list xev)
  (is_ : list (list field)) (h : list field) (bs : list bytes) : Prop :=
  exists evs, reads_as w sid t = Some evs /\ scan d evs = Some (Content is_ h bs)
    /\ ~ PeerFinished w sid t.

Definition ReaderWhole (d : direction) (w : side) (sid : nat) (t : list xev)
  (is_ : list (list field)) (h : list field) (bs : list bytes) : Prop :=
  exists evs, reads_as w sid t = Some evs /\ scan d evs = Some (Content is_ h bs)
    /\ PeerFinished w sid t.

(** The three are apart, and each says what it says of the same lane. *)
Theorem reader_part_not_whole d w sid t is_ h bs is' h' bs' :
  ReaderPart d w sid t is_ h bs -> ReaderWhole d w sid t is' h' bs' -> False.
Proof. intros (_ & _ & _ & N) (_ & _ & _ & F). exact (N F). Qed.

Theorem reader_none_not_part d w sid t is_ h bs :
  ReaderNone d w sid t -> ReaderPart d w sid t is_ h bs -> False.
Proof. intros N (evs & E & S & _). exact (N evs is_ h bs E S). Qed.

Theorem reader_none_not_whole d w sid t is_ h bs :
  ReaderNone d w sid t -> ReaderWhole d w sid t is_ h bs -> False.
Proof. intros N (evs & E & S & _). exact (N evs is_ h bs E S). Qed.

(** ** HS660: the reader's instance is the writer's event list *)

Theorem fit_reader_streams :
  reads_as AtServer 0 fit_t = Some qstream
  /\ reads_as AtClient 0 fit_t = Some XH3.rs0.
Proof. split; vm_compute; reflexivity. Qed.

Theorem fit_reader_whole :
  ReaderWhole HFH3Frames.Request AtServer 0 fit_t [] query []
  /\ ReaderWhole (HFH3Frames.Reply get) AtClient 0 fit_t [] answer [B "a"; B "b"].
Proof.
  split.
  - exists qstream. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    unfold PeerFinished. vm_compute.
    repeat (try (now left); right). 
  - exists XH3.rs0. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    unfold PeerFinished. vm_compute.
    repeat (try (now left); right).
Qed.

(** The structure is by read position; when the fields were delivered is
    kept apart from it.  Here the client reads the HEADERS frame, then
    both DATA frames, and only then delivers the response fields. *)
Theorem fit_delivery_after_data :
  nth_error fit_t 42 = Some (XRead AtClient 0 rhead (UFrame (FHeaders rblk)))
  /\ nth_error fit_t 43 = Some (XRead AtClient 0 da (UFrame (FData (B "a"))))
  /\ nth_error fit_t 44 = Some (XRead AtClient 0 db (UFrame (FData (B "b"))))
  /\ nth_error fit_t 45 = Some (XDec AtClient (Deliver rsec answer (Some (Ack 0))) 0).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.

(** ** HS663 and HS666 *)

Theorem mix_reader_streams :
  reads_as AtServer 0 mix_t = Some qstream
  /\ reads_as AtClient 0 mix_t = Some XH3.rs0
  /\ reads_as AtServer 4 mix_t = Some [Headers q2]
  /\ reads_as AtClient 4 mix_t = Some [Headers a4].
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.

(** The cancelled stream: the reader read the field section and never
    delivered it, so it has no event list at all - and so no instance. *)
Theorem cut_reader_zero_none :
  reads_as AtServer 0 cut_t = None /\ ReaderNone HFH3Frames.Request AtServer 0 cut_t.
Proof.
  assert (E : reads_as AtServer 0 cut_t = None) by (vm_compute; reflexivity).
  split; [exact E|]. intros evs is_ h bs E2. rewrite E in E2. discriminate E2.
Qed.

Theorem cut_reader_four :
  reads_as AtServer 4 cut_t = Some [Headers q2]
  /\ reads_as AtClient 4 cut_t = Some [Headers a4].
Proof. split; vm_compute; reflexivity. Qed.

(** ** The split is unique (F348) *)

Lemma split_cases {A} (x y : A) (a c a' c' : list A) :
  a ++ x :: c = a' ++ y :: c' ->
  (a = a' /\ x = y /\ c = c')
  \/ (exists m, a' = a ++ x :: m /\ c = m ++ y :: c')
  \/ (exists m, a = a' ++ y :: m /\ c' = m ++ x :: c).
Proof.
  revert a'. induction a as [|e a IH]; intros a' E.
  - destruct a' as [|e' a']; cbn in E.
    + injection E as <- <-. left. auto.
    + injection E as <- E. right. left. exists a'. split; [reflexivity|exact E].
  - destruct a' as [|e' a']; cbn in E.
    + injection E as <- E. right. right. exists a. split; [reflexivity|now symmetry].
    + injection E as <- E. destruct (IH _ E) as [(<- & <- & <-)|[(m & -> & ->)|(m & -> & ->)]].
      * left. auto.
      * right. left. exists m. split; reflexivity.
      * right. right. exists m. split; reflexivity.
Qed.

Theorem split_unique (evs a c a' c' : list event) h h' :
  evs = a ++ Headers h :: c -> heads c = [] ->
  evs = a' ++ Headers h' :: c' -> heads c' = [] ->
  a = a' /\ h = h' /\ c = c'.
Proof.
  intros -> Hc E Hc'.
  destruct (split_cases _ _ _ _ _ _ E) as [(<- & Eh & <-)|[(m & -> & ->)|(m & -> & ->)]].
  - injection Eh as <-. auto.
  - exfalso. rewrite heads_app in Hc. cbn [heads] in Hc. destruct (heads m); discriminate Hc.
  - exfalso. rewrite heads_app in Hc'. cbn [heads] in Hc'. destruct (heads m); discriminate Hc'.
Qed.

(** So HS668's split is the only one: the message's reads are determined. *)
Theorem one_instance_unique d evs is_ h bs :
  scan d evs = Some (Content is_ h bs) ->
  exists! ac : list event * list event,
    evs = fst ac ++ Headers h :: snd ac /\ heads (snd ac) = [] /\ datas (snd ac) = bs.
Proof.
  intros H. destruct (one_instance_per_direction _ _ _ _ _ H) as (a & c & E & Hc & Dc & _ & _).
  exists (a, c). split; [cbn; auto|].
  intros (a' & c') (E' & Hc' & _). cbn in E', Hc'.
  destruct (split_unique _ _ _ _ _ _ _ E Hc E' Hc') as (<- & _ & <-). reflexivity.
Qed.
