(** Composition at the byte-stream interface. Each socket reports only
    bytes already written by its peer. FIN is delivered after those bytes.
    Loss, abort and partial writes need no fairness hypothesis. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import RefClient RefLife HFConn.
Import ListNotations.

Definition joined k s := JRun ua origin jfresh (k,s).
Definition reading k a e x o p := tracks_from (joined k) a e x o p.

Lemma extend_peer k s t : joined k s -> SRun origin s t ->
  s_all t = s_all s -> s_end t = s_end s -> joined k t.
Proof.
  intros J R A E. eapply jrun_trans; [exact J|]. apply lift_server; [exact R| |].
  - rewrite A. exact (proj1 (proj2 (proj2 (conn_ends _ _ _ _ J)))).
  - rewrite E. apply fin_same.
Qed.

Definition replenish s w := mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (s_mode s)
  (s_due s) (s_done s) (s_said s) (s_out s ++ w) [] (s_write s) (s_pre s).

Definition pending k a e o w n :=
  exists s, joined k s /\ s_all s = a /\ s_end s = e /\ s_out s = o /\
    s_left s = w /\ (s_write s = WOpen \/ s_write s = WLast \/ s_write s = WSwitched) /\
    represents e n (replenish s w).
Definition in_flight k a e o w n :=
  match n with
  | Again z (Some h) => HeadOf z h /\ forall q, HeadOf z q -> pending k a e o w (Again z (Some q))
  | _ => pending k a e o w n
  end.

Lemma stage_with f k a e x o p w n : reading k a e x o p -> drive_with f e x p = Output w n ->
  in_flight k a e o w n.
Proof.
  intros H D. pose proof (push_with _ f _ _ _ _ _ _ _ H D) as P.
  assert (L : forall b, emitted_from (joined k) a e x o w b -> pending k a e o w b).
  { intros b (l & g & h & J & t & R & _ & W & E & A & O & M & N).
    exists t. split; [eapply extend_peer; eauto|]. repeat (split; [assumption|]); auto. }
  destruct n as [z [h|]| |]; try (apply L; exact P).
  destruct P as [A B]. split; [exact A|]. intros q Q. apply L,B,Q.
Qed.

Lemma stage k a e x o p w n : reading k a e x o p -> drive e x p = Output w n ->
  in_flight k a e o w n.
Proof. exact (stage_with original _ _ _ _ _ _ _ _). Qed.

Lemma written k a e o v u n : in_flight k a e o (v ++ u) n ->
  in_flight k a e (o ++ v) u n.
Proof.
  assert (L : forall b, pending k a e o (v ++ u) b -> pending k a e (o ++ v) u b).
  { intros b (s & J & A & E & O & W & M & N).
    pose proof (W_write origin s v u W M) as T.
    eexists. split; [eapply (extend_peer _ _ _ J); [eapply SR_step; [constructor|exact T]|reflexivity|reflexivity]|].
    cbn [replenish s_all s_in s_end s_mode s_log s_due s_done s_said s_out s_left s_write s_pre].
    split; [exact A|]. split; [exact E|]. split; [now rewrite O|].
    split; [reflexivity|]. split; [exact M|]. unfold replenish; cbn [s_out]; rewrite <- app_assoc. exact N. }
  destruct n as [z [h|]| |]; try apply L.
  intros [H F]. split; [exact H|]. intros q Q. apply L,F,Q.
Qed.

Lemma resumed k a e o z p : in_flight k a e o [] (Again z p) -> reading k a e z o p.
Proof.
  assert (L : forall h, pending k a e o [] (Again z h) -> live_from (joined k) a e z o h).
  { intros h (s & J & A & E & O & W & _ & b & l & g & y & N).
    assert (X : replenish s [] = s).
    { destruct s as [a1 x1 e1 l1 m1 b1 i1 g1 o1 u1 v1 p1]. cbn [s_left] in W. subst u1. unfold replenish; simpl. now rewrite app_nil_r. }
    rewrite X in N. subst s. cbn [s_all s_out cursor] in A,O. subst. exists l,g. exact J. }
  destruct p; [intros [H F]; split; [exact H|intros q Q; apply L,F,Q]|apply L].
Qed.

Inductive phase :=
| Await (x : bytes) (p : option request)
| Writing (w : bytes) (n : cont)
| Gone
| PassedOn (z : bytes).

Definition agrees k a e o b :=
  match b with
  | Await x p => reading k a e x o p
  | Writing w n => in_flight k a e o w n
  | Gone => exists s, joined k s /\ s_all s = a /\ s_end s = e /\ s_out s = o /\ s_write s = WGone
  | PassedOn z => exists s, joined k s /\ s_all s = a /\ s_end s = e /\ s_out s = o /\ s_write s = WSwitched /\ s_in s = z
  end.

Definition receives (k : cconn) ev (o : bytes) b :=
  match ev with
  | Input y => exists rest, o = (c_all k ++ y) ++ rest
  | Ended EFin => b = Gone /\ c_all k = o
  | _ => True end.

Lemma joint_client k a e o b ev : agrees k a e o b -> receives k ev o b ->
  agrees (client k ev) a e o b.
Proof.
  intros A R.
  assert (L : forall s, joined k s -> s_out s = o -> (b = Gone -> s_write s = WGone) ->
    joined (client k ev) s).
  { intros s J O G. destruct (client_step k ev) as [->|K]; [exact J|].
    eapply JR_step; [exact J|]. apply J_client; [exact K| |].
    - rewrite O. pose proof (proj2 (proj2 (proj2 (conn_ends _ _ _ _ J)))) as B.
      rewrite O in B. unfold client. destruct (c_mode k); try exact B;
        destruct ev; try exact B; try (destruct (c_end k); first [exact R|exact B]);
        try (destruct (c_end k), e0; exact B);
        try (unfold poll; destruct (c_wait k); [exact B|destruct (client_says _ _ _ _); exact B]);
        (destruct (ready k); [destruct (check_q _); exact B|exact B]).
    - intros E F. unfold client in F |- *. rewrite E in F |- *. rewrite O.
      destruct (c_mode k); try congruence; destruct ev; try discriminate; try congruence; try (change (c_end k = EFin) in F; congruence);
        try (destruct e0; try discriminate; try congruence; destruct R as [-> D]; split; [right; auto|exact D]);
        try (unfold poll in F; destruct (c_wait k); [congruence|destruct (client_says _ _ _ _); cbn [answer shut c_end] in F; congruence]);
        (destruct (ready k) in F; [destruct (check_q _) in F|]; cbn [enqueue c_end] in F; congruence). }
  destruct b as [x p|w n| |z].
  - assert (V : forall h, live_from (joined k) a e x o h -> live_from (joined (client k ev)) a e x o h).
    { intros h (l & g & J). exists l,g. apply L; auto; discriminate. }
    destruct p; [destruct A as [H F]; split; [exact H|intros q Q; apply V,F,Q]|apply V,A].
  - assert (V : forall d, pending k a e o w d -> pending (client k ev) a e o w d).
    { intros d (s & J & U & E & O & D). exists s. split; [apply L; auto; discriminate|auto]. }
    destruct n as [z [h|]| |]; try (apply V; exact A).
    destruct A as [H F]. split; [exact H|intros q Q; apply V,F,Q].
  - destruct A as (s & J & U & E & O & G). exists s. split; [apply L; auto|auto].
  - destruct A as (s & J & U & E & O & G). exists s. split; [apply L; auto; discriminate|auto].
Qed.

Lemma current k a e o b : agrees k a e o b ->
  exists s, joined k s /\ s_all s = a /\ s_end s = e /\ s_out s = o.
Proof.
  destruct b as [x p|w n| |z]; intros H.
  - assert (L : live_from (joined k) a e x o p).
    { destruct p; [destruct H as [A F]; exact (F _ A)|exact H]. }
    destruct L as (l & g & J). eexists. split; [exact J|auto].
  - assert (L : pending k a e o w n).
    { destruct n as [z [h|]| |]; try exact H. destruct H as [A F]. exact (F _ A). }
    destruct L as (s & J & A & E & O & _). exists s. auto.
  - destruct H as (s & J & A & E & O & _). exists s. auto.
  - destruct H as (s & J & A & E & O & _). exists s. auto.
Qed.

Lemma stopped k a e o b : agrees k a e o b -> agrees k a e o Gone.
Proof.
  intros H. destruct (current _ _ _ _ _ H) as (s & J & A & E & O).
  destruct (s_write s) eqn:M; try (exists s; auto; fail).
  all: assert (G : s_write s <> WGone) by congruence;
    eexists; split; [eapply (extend_peer _ _ _ J);
      [eapply SR_step; [eapply SR_step; [constructor|exact (W_shut _ _ G)]|apply W_gone; reflexivity]|reflexivity|reflexivity]
      |repeat split; assumption || reflexivity].
Qed.

Lemma read_peer k a x o p y : reading k a EOpen x o p ->
  (exists rest, c_out k = (a ++ y) ++ rest) -> reading k (a ++ y) EOpen (x ++ y) o p.
Proof.
  intros R B.
  assert (L : forall h, live_from (joined k) a EOpen x o h ->
    live_from (joined k) (a ++ y) EOpen (x ++ y) o h).
  { intros h (l & g & J). exists l,g. eapply JR_step; [exact J|].
    apply J_server; [exact (W_arrive origin (cursor a x EOpen l g o h) y eq_refl ltac:(discriminate))|exact B|apply fin_same]. }
  destruct p as [h|]; [|apply L,R]. destruct R as [H F]. split; [now apply head_of_more|].
  intros q Q. apply L,F. exact (proj1 (earlier_head _ _ _ _ H Q)).
Qed.

Lemma peer_end k a x o p e : reading k a EOpen x o p ->
  (e = EFin -> c_mode k = MClosed /\ a = c_out k) -> reading k a e x o p.
Proof.
  intros R B.
  assert (L : forall h, live_from (joined k) a EOpen x o h -> live_from (joined k) a e x o h).
  { intros h (l & g & J). exists l,g. destruct e; [exact J| |].
    all: eapply JR_step; [exact J|]; apply J_server;
      [apply W_end; [reflexivity|discriminate]|exact (proj1 (proj2 (proj2 (conn_ends _ _ _ _ J))))|].
    - intros _ _. destruct (B eq_refl) as [M A]. split; [left; exact M|exact A].
    - intros _ D. discriminate. }
  destruct p; [destruct R as [H F]; split; [exact H|intros q Q; apply L,F,Q]|apply L,R].
Qed.

(** A transport schedule contains no HF step or compliance premise.
    Tx fragments may interleave arbitrarily with peer events. *)
Inductive Duplex : cconn -> bytes -> ending -> bytes -> phase -> Prop :=
| Begin : Duplex cfresh [] EOpen [] (Await [] None)
| Peer k a e o b ev : Duplex k a e o b -> receives k ev o b ->
    Duplex (client k ev) a e o b
| BytesIn k a o x p y : Duplex k a EOpen o (Await x p) -> drive EOpen x p = Pull ->
    (exists rest, c_out k = (a ++ y) ++ rest) ->
    Duplex k (a ++ y) EOpen o (Await (x ++ y) p)
| EndIn k a o x p e : Duplex k a EOpen o (Await x p) -> drive EOpen x p = Pull ->
    (e = EFin -> c_mode k = MClosed /\ a = c_out k) -> Duplex k a e o (Await x p)
| Emit k a e o x p w n : Duplex k a e o (Await x p) -> drive e x p = Output w n ->
    Duplex k a e o (Writing w n)
| EmitWith f k a e o x p w n : Duplex k a e o (Await x p) -> drive_with f e x p = Output w n ->
    Duplex k a e o (Writing w n)
| BytesOut k a e o v u n : Duplex k a e o (Writing (v ++ u) n) ->
    Duplex k a e (o ++ v) (Writing u n)
| Resume k a e o z p : Duplex k a e o (Writing [] (Again z p)) -> Duplex k a e o (Await z p)
| Switch k a e o z : Duplex k a e o (Writing [] (Handoff z)) -> Duplex k a e o (PassedOn z)
| Close k a e o b : Duplex k a e o b -> Duplex k a e o Gone.

Theorem coupled k a e o b : Duplex k a e o b -> agrees k a e o b.
Proof.
  induction 1.
  - exists [],[]. constructor.
  - now apply joint_client.
  - now apply read_peer.
  - now apply peer_end.
  - eapply stage; eassumption.
  - eapply stage_with; eassumption.
  - now apply written.
  - now apply resumed.
  - destruct IHDuplex as (s & J & A & E & O & W & M & S & Z).
    exists s. repeat split; assumption.
  - now apply stopped with (b:=b).
Qed.
Theorem joint_sound k a e o b : Duplex k a e o b ->
  exists s, JRun ua origin jfresh (k,s) /\ s_all s = a /\ s_end s = e /\ s_out s = o.
Proof. intros D. exact (current _ _ _ _ _ (coupled _ _ _ _ _ D)). Qed.
