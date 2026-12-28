(** * REF in SD-TR's system of octets, and [Judge] on it (TR33, TR34) *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFClientConn HFServerConn RefDesk RefRelay RefClosed.
From FvHttp Require RefUser RTSys TRObs RefClosedEx RSStatusEx RSTwoWays.
From FvHttp Require Import RSRelay RSFacts RSCommit RSApart RSBlind.
From FvHttp Require Import TRMach TREarly TRGround TRConsume RSEarly RSRight RSRegress.
Import ListNotations.
Set Default Goal Selector "!".

Section Ground.
Variables (u0 : RefUser.user) (y : system) (svs : list (sconn * list sconn)) (w : world).
Hypothesis (Fresh : RefUser.u_conn u0 = cfresh) (Cl : Closed u0 y) (St : RSRelay.stands y svs w).
Local Abbreviation fact_ := (told y w).
(** How much the origin's program of connection [c] has read. *)
Definition came_to c := match nth_error (y_desks y) c with Some (h, _) => length (in_of h) | None => 0 end.
(** [s] is a state of SD-TR's system in which the origins have read what
    those of REF have, and no more. *)
Definition Reads_as (s : state) := forall c j a m, nth_error (p_eps (st_pipe s c)) j = Some (a, m) -> m <= came_to c.

(** ** Whatever run tells such a history *)
Theorem ground_intact s : Run true s -> Early y w (st_log s) -> Reads_as s -> Intact s.
Proof.
  intros R O A c j a m E. destruct (t_eps _ _ _ (told_run _ _ R) _ _ _ _ E) as (I & _). pose proof (ea_true _ _ _ O _ I) as H.
  destruct (began_read _ _ _ St _ _ _ H) as (i & k & q & cl & h & d & N & D & Q & _ & -> & _). exists i, (length (queued k)).
  destruct (began_told _ _ _ St _ _ _ H) as (-> & _ & i' & k' & q' & N' & _ & S). rewrite N in N'. injection N' as <- <-. split.
  - apply in_split in I as (p1 & p2 & E1). rewrite E1 in O |- *. apply in_or_app. left. exact (ea_after _ _ _ O _ _ _ _ eq_refl S (B_began _ _ _ _ _)).
  - specialize (A _ _ _ _ E). unfold came_to in A. rewrite D in A. destruct (came_begins _ _ _ _ _ _ _ _ St N D) as (z & Z). rewrite Z, length_app. lia.
Qed.
Theorem ground_judge s : Run true s -> Early y w (st_log s) -> Reads_as s -> Judge s /\ Right s /\ Starts s /\ Within s.
Proof.
  intros R O A. pose proof (ground_intact _ R O A) as I. pose proof (early_follows _ _ _ _ Fresh Cl St _ O) as K.
  split; [exact (intact_judge _ R K I)|]. split; [exact (intact_right _ R K I)|]. exact (proj1 (intact_two _ _ R) I).
Qed.

(** ** Every history is told by a run, and the run says what was done *)
Record Mirror (p : list fact) (s : state) : Prop := {
  mi_log : st_log s = p;
  mi_up : forall i c b, In (Sent i c 0 b) p -> p_up (st_pipe s c) = repeat i b;
  mi_up0 : forall c, (forall i a b, ~ In (Sent i c a b) p) -> p_up (st_pipe s c) = [];
  mi_eps : forall c, In (Began c 0 0) p -> p_eps (st_pipe s c) = [(0, came_to c)] /\ p_pos (st_pipe s c) = came_to c;
  mi_eps0 : forall c, (forall j a, ~ In (Began c j a) p) -> p_eps (st_pipe s c) = [] /\ p_pos (st_pipe s c) = 0;
  mi_back : forall c e, In (Answered c 0 0 e) p -> exists i, (exists b, In (Sent i c 0 b) p) /\ p_back (st_pipe s c) = repeat (repeat i (came_to c)) e;
  mi_back0 : forall c, (forall j a e, ~ In (Answered c j a e) p) -> p_back (st_pipe s c) = [];
  mi_heard : forall c e, In (Read_ c 0 0 e) p -> p_heard (st_pipe s c) = [(0, e)];
  mi_heard0 : forall c, (forall n a e, ~ In (Read_ c n a e) p) -> p_heard (st_pipe s c) = [] /\ p_hpos (st_pipe s c) = 0;
  mi_placed : forall i z, In (i, z) (st_out s) -> In (Place i) p;
  mi_out : forall i z, In (i, z) (st_out s) -> match z with Some A => exists c, In (Use i c 0) p /\ A = repeat i (came_to c) | None => In (Own i) p \/ exists c, In (Swap i c 0) p end;
  mi_there : forall i, In (Place i) p -> exists z, In (i, z) (st_out s) }.
End Ground.
