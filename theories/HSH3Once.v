(** * HS661 (file HSH3Once): a field section is delivered once

    HS659's [HSH3Same.delivery_unique] says that two deliveries at the
    same place on a stream carry the same fields.  It does not say that
    the place is delivered only once, and the review (HS-F331) asked for
    that as a proposition of its own, because a field section delivered
    twice is a duplicated message however equal the two copies are.

    This file proves it from [HFXH3Plays.In_] alone - one end's reading
    part, with no assumption about the other end.  The reader keeps a
    queue [i_src] of the sections it has begun and not yet delivered,
    each with the place on its stream where the HEADERS frame was read;
    [HFXH3Plays.take_src] takes the first entry of the stream and
    [HFXH3Plays.In_deliver] requires the event's place to be that entry's.
    The invariant below says three things about the queue and one about
    the past, and together they close the question:
    - [Bound]: every queued place is below the number of units read on its
      stream, because that is what it was when the frame was read;
    - [Keyed]: no two entries have the same stream and place;
    - [Below]: every place already delivered was below that number at the
      moment of its delivery;
    - [Fresh]: no queued entry has the place of a delivery already made on
      its stream.
    - [src_inv]: the four hold of every reading run;
    - [delivered_once]: so one stream place is never delivered twice;
    - [fit_delivered_once]: on HS660's compliant exchange, each of the two
      deliveries is the only one at its place. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFH3Examples
  HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HSH3Dom HSH3Inst HSH3Fit.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** Pieces *)

Definition key (x : section * nat) : nat * nat := (stream (fst x), snd x).

(** The section a block parses to is a section of the stream it was read
    on, so a queued entry's stream is the lane the frame came in on. *)
Lemma parse_stream p tb id x s : HFQpackWire.parse_section p tb id x = Some s -> stream s = id.
Proof.
  unfold HFQpackWire.parse_section.
  destruct (number p 8 x) as [[encoded [|bb tail]]|]; try discriminate.
  destruct (reconstruct (maximum tb) (inserted tb) encoded); try discriminate.
  destruct (number p 7 (bb :: tail)) as [[delta rest]|]; try discriminate.
  destruct (section_base _ _ _); try discriminate.
  destruct (read_lines p (length rest) rest); try discriminate.
  intros H. injection H as <-. reflexivity.
Qed.

(** A place in an execution that has just grown by one event is either a
    place in the execution before it or that event. *)
Lemma split_snoc {A : Type} (t : list A) (e : A) t1 x t2 : t ++ [e] = t1 ++ x :: t2 ->
  (exists u, t = t1 ++ x :: u) \/ (x = e /\ t1 = t).
Proof.
  revert t t2. induction t1 as [|z t1 IH]; intros t t2 E.
  - destruct t as [|y t]; cbn in E.
    + injection E as <- <-. right. split; reflexivity.
    + injection E as <- E. left. exists t. reflexivity.
  - destruct t as [|y t]; cbn in E.
    + injection E as <- E. destruct t1; discriminate E.
    + injection E as <- E. destruct (IH t t2 E) as [(u & Eu)|(Ex & Et)].
      * left. exists u. cbn. rewrite Eu. reflexivity.
      * right. split; [exact Ex|cbn; rewrite Et; reflexivity].
Qed.

(** [take_src] takes one entry out and keeps the others in order. *)
Lemma take_src_split id l sc k rest : take_src id l = Some ((sc, k), rest) ->
  exists l1 l2, l = l1 ++ (sc, k) :: l2 /\ rest = l1 ++ l2.
Proof.
  revert rest. induction l as [|y l IH]; [discriminate|].
  cbn. destruct (stream (fst y) =? id) eqn:E.
  - intros rest H. injection H as E1 E2. subst y rest. exists [], l. split; reflexivity.
  - intros rest H. destruct (take_src id l) as [[z r]|] eqn:T; cbn in H; [|discriminate H].
    injection H as E1 E2. subst z rest.
    destruct (IH r eq_refl) as (l1 & l2 & Ea & Eb).
    exists (y :: l1), l2. split; cbn; [f_equal; exact Ea|f_equal; exact Eb].
Qed.

Lemma nodup_snoc {A : Type} (l : list A) a : NoDup l -> ~ In a l -> NoDup (l ++ [a]).
Proof.
  induction l as [|x l IH]; cbn; intros N M; [constructor; [intros []|constructor]|].
  apply NoDup_cons_iff in N as [Nx N]. apply NoDup_cons_iff. split.
  - intros I. apply in_app_or in I as [I|[I|[]]]; [exact (Nx I)|apply M; left; exact (eq_sym I)].
  - apply IH; [exact N|intros I; apply M; right; exact I].
Qed.

Lemma nodup_map_filter {A B : Type} (f : A -> B) (g : A -> bool) (l : list A) :
  NoDup (map f l) -> NoDup (map f (filter g l)).
Proof.
  induction l as [|x l IH]; [intros _; constructor|]. cbn. intros N.
  apply NoDup_cons_iff in N as [Nx N]. destruct (g x); [|exact (IH N)].
  cbn. apply NoDup_cons_iff. split; [|exact (IH N)].
  intros M. apply Nx. apply in_map_iff in M as (y & Ey & My).
  apply in_map_iff. exists y. split; [exact Ey|exact (proj1 (proj1 (filter_In g y l) My))].
Qed.

Section Once.
Variables (p q : limits) (m b : nat) (w : side).

(** ** The invariant *)

Definition Bound (t : list xev) (i : inst) : Prop :=
  forall sc k, In (sc, k) (i_src i) -> k < length (heard w (stream sc) t).
Definition Keyed (i : inst) : Prop := NoDup (map key (i_src i)).
Definition Below (t : list xev) : Prop :=
  forall t1 t2 sc fs f k, t = t1 ++ XDec w (Deliver sc fs f) k :: t2 ->
    k < length (heard w (stream sc) t1).
Definition Fresh (t : list xev) (i : inst) : Prop :=
  forall t1 t2 sc fs f k sc' k', t = t1 ++ XDec w (Deliver sc fs f) k :: t2 ->
    In (sc', k') (i_src i) -> stream sc' = stream sc -> k' <> k.

Lemma heard_len_mono sid t t' : length (heard w sid t) <= length (heard w sid (t ++ t')).
Proof. rewrite heard_app, app_length. lia. Qed.

Lemma heard_quiet sid e : quiet w e = true -> heard w sid [e] = [].
Proof.
  intros Q. destruct e as [v j txt u fs|v j txt u|v op j| | | | | |]; cbn in *; try reflexivity.
  apply negb_true_iff in Q. rewrite Q. reflexivity.
Qed.

Lemma heard_read_at sid txt u : heard w sid [XRead w sid txt u] = [(txt, u)].
Proof. cbn. rewrite same_side_refl, Nat.eqb_refl. reflexivity. Qed.

Lemma bound_step t e i i' : Bound t i -> (forall x, In x (i_src i') -> In x (i_src i)) ->
  Bound (t ++ [e]) i'.
Proof.
  intros B S sc k I. apply S in I. pose proof (B sc k I).
  pose proof (heard_len_mono (stream sc) t [e]). lia.
Qed.

Lemma below_step t e : Below t -> (forall sc fs f k, e <> XDec w (Deliver sc fs f) k) ->
  Below (t ++ [e]).
Proof.
  intros B N t1 t2 sc fs f k E. destruct (split_snoc t e t1 _ t2 E) as [(u & Eu)|(Ex & _)].
  - exact (B t1 u sc fs f k Eu).
  - exfalso. exact (N sc fs f k (eq_sym Ex)).
Qed.

Lemma fresh_step t e i i' : Fresh t i -> (forall sc fs f k, e <> XDec w (Deliver sc fs f) k) ->
  (forall x, In x (i_src i') -> In x (i_src i)) -> Fresh (t ++ [e]) i'.
Proof.
  intros F N S t1 t2 sc fs f k sc' k' E I Es.
  destruct (split_snoc t e t1 _ t2 E) as [(u & Eu)|(Ex & _)].
  - exact (F t1 u sc fs f k sc' k' Eu (S _ I) Es).
  - exfalso. exact (N sc fs f k (eq_sym Ex)).
Qed.

Ltac nodeliver := intros ? ? ? ? Ec; discriminate Ec.
Ltac keepsrc := intros ? Hx; exact Hx.

(** ** Every reading run keeps it *)

Theorem src_inv t i : In_ p q m b w t i -> Bound t i /\ Keyed i /\ Below t /\ Fresh t i.
Proof.
  intros H. induction H as
    [ | t i sid txt ty H IH U E | t i sid txt c d' H IH L U D
    | t i sid txt blk s d' H IH Kp U P D | t i sid txt f H IH Nh U
    | t i sid txt f H IH U | t i s fs f j rest d' H IH T D
    | t i id f j d' H IH D | t i n j d' H IH D
    | t i sid txt ty H IH U E | t i sid txt f owe H IH L U Eo
    | t i sid txt u fs H IH Nt Nf | t i e H IH Q ].
  (* In_here *)
  - split; [intros sc k []|]. split; [constructor|].
    split; [intros t1 t2 sc fs f k E; destruct t1; discriminate E|].
    intros t1 t2 sc fs f k sc' k' E; destruct t1; discriminate E.
  (* In_rtype *)
  - destruct IH as (B & K & Bl & F). split; [apply (bound_step t _ i); [exact B|keepsrc]|].
    split; [exact K|]. split; [apply below_step; [exact Bl|nodeliver]|].
    apply (fresh_step t _ i); [exact F|nodeliver|keepsrc].
  (* In_rins *)
  - destruct IH as (B & K & Bl & F). split; [apply (bound_step t _ i); [exact B|keepsrc]|].
    split; [exact K|]. split; [apply below_step; [exact Bl|nodeliver]|].
    apply (fresh_step t _ i); [exact F|nodeliver|keepsrc].
  (* In_rhead: one entry is added, with the place the frame was read at *)
  - destruct IH as (B & K & Bl & F).
    assert (Es : stream s = sid) by exact (parse_stream _ _ _ _ _ P).
    assert (Eh : length (heard w sid (t ++ [XRead w sid txt (UFrame (FHeaders blk))]))
                 = S (length (heard w sid t))).
    { rewrite heard_app, app_length, heard_read_at. cbn. lia. }
    assert (Bnew : forall sc k, In (sc, k) (i_src i ++ [(s, length (heard w sid t))]) ->
             k < length (heard w (stream sc) (t ++ [XRead w sid txt (UFrame (FHeaders blk))]))).
    { intros sc k I. apply in_app_or in I as [I|[I|[]]].
      - pose proof (B sc k I). pose proof (heard_len_mono (stream sc) t [XRead w sid txt (UFrame (FHeaders blk))]). lia.
      - injection I as <- <-. rewrite Es, Eh. lia. }
    split; [exact Bnew|].
    split.
    { unfold Keyed. cbn [i_src]. rewrite map_app. apply nodup_snoc; [exact K|].
      intros M. apply in_map_iff in M as ((sc & k) & Ek & I).
      unfold key in Ek. cbn in Ek. injection Ek as Ea Eb. subst k.
      pose proof (B sc _ I) as Lt. rewrite Ea, Es in Lt. lia. }
    split; [apply below_step; [exact Bl|nodeliver]|].
    intros t1 t2 sc fs f k sc' k' E I Esc.
    destruct (split_snoc t _ t1 _ t2 E) as [(u & Eu)|(Ex & _)]; [|discriminate Ex].
    apply in_app_or in I as [I|[I|[]]]; [exact (F t1 u sc fs f k sc' k' Eu I Esc)|].
    injection I as <- <-. intros Ek.
    pose proof (Bl t1 u sc fs f k Eu) as Lt. rewrite <- Esc, Es in Lt.
    pose proof (heard_len_mono sid t1 (XDec w (Deliver sc fs f) k :: u)) as Mo.
    rewrite <- Eu in Mo. lia.
  (* In_rframe *)
  - destruct IH as (B & K & Bl & F). split; [apply (bound_step t _ i); [exact B|keepsrc]|].
    split; [exact K|]. split; [apply below_step; [exact Bl|nodeliver]|].
    apply (fresh_step t _ i); [exact F|nodeliver|keepsrc].
  (* In_rfeed *)
  - destruct IH as (B & K & Bl & F). split; [apply (bound_step t _ i); [exact B|keepsrc]|].
    split; [exact K|]. split; [apply below_step; [exact Bl|nodeliver]|].
    apply (fresh_step t _ i); [exact F|nodeliver|keepsrc].
  (* In_deliver: the entry is taken out, and its place is now a past one *)
  - destruct IH as (B & K & Bl & F).
    destruct (take_src_split _ _ _ _ _ T) as (l1 & l2 & El & Er).
    assert (Sub : forall x, In x rest -> In x (i_src i)).
    { intros x I. rewrite El. rewrite Er in I. apply in_app_or in I as [I|I];
        apply in_or_app; [left; exact I|right; right; exact I]. }
    assert (Ej : j < length (heard w (stream s) t)).
    { apply B. rewrite El. apply in_or_app. right. left. reflexivity. }
    split; [apply (bound_step t _ i); [exact B|exact Sub]|].
    split.
    { unfold Keyed. cbn [i_src]. rewrite Er. unfold Keyed in K. rewrite El in K.
      rewrite map_app in K. cbn in K. rewrite map_app. exact (NoDup_remove_1 _ _ _ K). }
    split.
    { intros t1 t2 sc fs' f' k E.
      destruct (split_snoc t _ t1 _ t2 E) as [(u & Eu)|(Ex & Et)].
      - exact (Bl t1 u sc fs' f' k Eu).
      - injection Ex as <- <- <- <-. subst t1. exact Ej. }
    intros t1 t2 sc fs' f' k sc' k' E I Esc.
    destruct (split_snoc t _ t1 _ t2 E) as [(u & Eu)|(Ex & Et)].
    + exact (F t1 u sc fs' f' k sc' k' Eu (Sub _ I) Esc).
    + injection Ex as <- <- <- <-. intros Ek. subst k'.
      unfold Keyed in K. rewrite El in K. rewrite map_app in K. cbn in K.
      pose proof (NoDup_remove_2 _ _ _ K) as Nin. apply Nin.
      rewrite <- map_app. apply in_map_iff. exists (sc', k).
      split; [unfold key; cbn; rewrite Esc; reflexivity|].
      rewrite Er in I. exact I.
  (* In_abandon *)
  - destruct IH as (B & K & Bl & F).
    assert (Sub : forall x, In x (filter (fun x => negb (stream (fst x) =? id)) (i_src i)) -> In x (i_src i)).
    { intros x I. exact (proj1 (proj1 (filter_In _ x (i_src i)) I)). }
    split; [apply (bound_step t _ i); [exact B|exact Sub]|].
    split; [unfold Keyed; cbn [i_src]; exact (nodup_map_filter key _ _ K)|].
    split; [apply below_step; [exact Bl|nodeliver]|].
    apply (fresh_step t _ i); [exact F|nodeliver|exact Sub].
  (* In_notify *)
  - destruct IH as (B & K & Bl & F). split; [apply (bound_step t _ i); [exact B|keepsrc]|].
    split; [exact K|]. split; [apply below_step; [exact Bl|nodeliver]|].
    apply (fresh_step t _ i); [exact F|nodeliver|keepsrc].
  (* In_stype *)
  - destruct IH as (B & K & Bl & F). split; [apply (bound_step t _ i); [exact B|keepsrc]|].
    split; [exact K|]. split; [apply below_step; [exact Bl|nodeliver]|].
    apply (fresh_step t _ i); [exact F|nodeliver|keepsrc].
  (* In_sfeed *)
  - destruct IH as (B & K & Bl & F). split; [apply (bound_step t _ i); [exact B|keepsrc]|].
    split; [exact K|]. split; [apply below_step; [exact Bl|nodeliver]|].
    apply (fresh_step t _ i); [exact F|nodeliver|keepsrc].
  (* In_sother *)
  - destruct IH as (B & K & Bl & F). split; [apply (bound_step t _ i); [exact B|keepsrc]|].
    split; [exact K|]. split; [apply below_step; [exact Bl|nodeliver]|].
    apply (fresh_step t _ i); [exact F|nodeliver|keepsrc].
  (* In_else *)
  - destruct IH as (B & K & Bl & F).
    assert (N : forall sc fs f k, e <> XDec w (Deliver sc fs f) k).
    { intros sc fs f k Ec. subst e. cbn in Q. rewrite same_side_refl in Q. discriminate Q. }
    split; [apply (bound_step t _ i); [exact B|keepsrc]|].
    split; [exact K|]. split; [apply below_step; [exact Bl|exact N]|].
    apply (fresh_step t _ i); [exact F|exact N|keepsrc].
Qed.

(** ** One place, one delivery (HS-F331) *)

(** In one reading run, two deliveries at the same place of the same
    stream are the same event: a second one would have to find that place
    in the queue again, and no queued place is one already delivered. *)
Theorem delivered_once t i t1 u1 u2 s1 s2 fs1 fs2 f1 f2 j :
  In_ p q m b w t i ->
  t = t1 ++ XDec w (Deliver s1 fs1 f1) j :: u1 ++ XDec w (Deliver s2 fs2 f2) j :: u2 ->
  stream s1 <> stream s2.
Proof.
  intros H E Es.
  assert (E2 : t = ((t1 ++ XDec w (Deliver s1 fs1 f1) j :: u1)
                      ++ [XDec w (Deliver s2 fs2 f2) j]) ++ u2)
    by (rewrite E, <- !app_assoc; reflexivity).
  rewrite E2 in H.
  destruct (in_prefix _ _ _ _ _ _ _ _ H) as [i1 H1].
  destruct (in_snoc _ _ _ _ _ _ _ _ H1) as (i0 & H0 & S0).
  destruct (src_inv _ _ H0) as (_ & _ & _ & F).
  assert (T : exists rest, take_src (stream s2) (i_src i0) = Some ((s2, j), rest)).
  { inversion S0; subst; [eauto|].
    match goal with Q : quiet _ _ = true |- _ => cbn in Q; rewrite same_side_refl in Q; discriminate Q end. }
  destruct T as (rest & T). destruct (take_src_split _ _ _ _ _ T) as (l1 & l2 & El & _).
  assert (I : In (s2, j) (i_src i0)) by (rewrite El; apply in_or_app; right; left; reflexivity).
  exact (F t1 u1 s1 fs1 f1 j s2 j eq_refl I (eq_sym Es) eq_refl).
Qed.

End Once.

(** ** On HS660's compliant exchange *)

(** The server delivers the request's field section at place 0 of stream 0
    once: no second delivery at that place of that stream follows it. *)
Theorem fit_delivered_once t1 u1 u2 s2 fs2 f2 :
  fit_t = t1 ++ XDec AtServer (Deliver qsec query (Some (Ack 0))) 0
            :: u1 ++ XDec AtServer (Deliver s2 fs2 f2) 0 :: u2 ->
  stream s2 <> 0.
Proof.
  intros E Es. destruct fit_reads_server as (i & I).
  exact (delivered_once unlimited unlimited 128 1 AtServer fit_t i t1 u1 u2 qsec s2
    query fs2 (Some (Ack 0)) f2 0 I E (eq_sym Es)).
Qed.
