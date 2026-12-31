(** * IV1284 (file FrontRun): the client of RFC 9112 before a proxy and an
      origin that may be any

    [ClientRun] puts the client before nginx and an nginx that does not
    refuse.  Here the steps of the proxy ([Ps]) and of the origin ([Os]) are
    left open; their states and ports are those of nginx.  So the same client
    stands before an origin that refuses, and before a proxy that refuses.

    - [seen]: a state; [front_step]: the client goes on by itself, or the
      servers do.  The client takes octets of what the proxy sent, and an end
      of the line after the proxy closed, as in [ClientRun];
    - [front_owns]: at each moment the servers have of the client what it
      wrote, and the client's own books are in order;
    - [front_joint] (IV1284): each execution is one of the composition
      without a client's account, for a client that may send anything.

    Whether the two servers refuse is not in question here.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts.
From DMNgxProxy Require NgxProxy.
From DMJoint Require PairFacts.
From IVPair Require Import ClientRun JoinLined.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module X := DMNgxProxy.NgxProxy.
Module D := DMNginx.NgxSide.

Definition proxy_by (Ps : X.pst -> X.pst -> Prop) : proxy := Proxy X.pst (fun s => s = X.p0) Ps (Port (fun s c => D.covers_down (X.p_n s) c) (fun s => D.s_wire (X.p_n s))) (Port X.up_covers X.up_gives).
Definition origin_by (Os : D.st -> D.st -> Prop) : origin := Origin D.st (fun s => s = D.s0) Os D.down_port.

Section RUN.
Variables (c : ccfg) (Ps : X.pst -> X.pst -> Prop) (Os : D.st -> D.st -> Prop).
Local Abbreviation PX := (proxy_by Ps).
Local Abbreviation OX := (origin_by Os).
Local Abbreviation Jt := (joint PX OX).
Record seen := mkSeen { f_t : list xev; f_k : cconn; f_j : Jt }.
Definition front_wire (j : Jt) : bytes := D.s_wire (X.p_n (jo_px j)).
Definition front_out (k : cconn) (j : Jt) : Jt := @Joint PX OX (c_out k) (jo_px j) (jo_net j) (jo_or j).
Inductive front_step (w : seen) : seen -> Prop :=
| FClient e : let k' := kapply e (f_k w) in Kstep c e (f_k w) -> HFConn.Begins (c_all k') (front_wire (f_j w)) -> HFConn.FinFrom (c_end (f_k w)) (c_end k') (D.s_shut (X.p_n (jo_px (f_j w))) = true) (c_all k') (front_wire (f_j w)) ->
    front_step w (mkSeen (f_t w ++ [e]) k' (front_out k' (f_j w)))
| FServer j' : jo_step PX OX Nobody (f_j w) j' -> front_step w (mkSeen (f_t w) (f_k w) j').
Definition front_start (w : seen) : Prop := f_t w = [] /\ f_k w = cfresh /\ jo_start PX OX [] (f_j w).
Definition front_hist : (nat -> seen) -> nat -> Prop := Hist front_start front_step.

Record Owned (w : seen) : Prop := mkOwned { fo_out : jo_client (f_j w) = c_out (f_k w); fo_own : Own (f_t w) (f_k w) }.
Lemma still_client (j j' : Jt) : jo_step PX OX Nobody j j' -> jo_client j' = jo_client j /\ jo_step PX OX Free j j'.
Proof. intros S. destruct S; [destruct H|split; [reflexivity|]..]; [apply JoProxy|apply JoNet|apply JoOrigin]; assumption. Qed.
Lemma owned_step w w' : front_step w w' -> Owned w -> Owned w'.
Proof.
  intros S [A B]. destruct S as [e k' K _ _|j' S]; split; cbn [f_t f_k f_j front_out jo_client].
  - reflexivity.
  - exact (own_step _ _ _ _ K B).
  - rewrite (proj1 (still_client _ _ S)). exact A.
  - exact B.
Qed.
Lemma owned_start w : front_start w -> Owned w.
Proof. intros (A & B & (p & o & Ip & _ & _ & E)). split; rewrite ?A, ?B, ?E; [reflexivity|exact own_fresh]. Qed.
Theorem front_owns h M k : front_hist h M -> k <= M -> Owned (h k).
Proof. intros H K. exact (hist_all _ _ Owned h M owned_start (fun s s' J S => owned_step s s' S J) H k K). Qed.
Lemma front_goes w w' : front_step w w' -> Client_goes c (f_t w) (f_t w') (f_k w) (f_k w').
Proof. intros S. destruct S as [e k' K _ _|j' _]; [right; exists e; auto|left; auto]. Qed.
Lemma front_step_joint w w' : Owned w -> front_step w w' -> jo_step PX OX Free (f_j w) (f_j w').
Proof.
  intros [A _] S. destruct S as [e k' K _ _|j' S]; cbn [f_j]; [|exact (proj2 (still_client _ _ S))]. destruct (kapply_grows _ _ _ K) as ((x & Ex) & _). fold k' in Ex. unfold front_out. destruct (f_j w) as [b p r o]. cbn [jo_client jo_px jo_net jo_or] in *. subst b. rewrite Ex. apply JoClient. exact Logic.I.
Qed.
(** IV1284 *)
Theorem front_joint h M : front_hist h M -> jo_hist PX OX Free [] (fun k => f_j (h k)) M.
Proof.
  intros H. split; [exact (proj2 (proj2 (hi_start _ _ _ _ H)))|]. intros k K. exact (front_step_joint _ _ (front_owns h M k H ltac:(lia)) (hi_step _ _ _ _ H k K)).
Qed.
(** The client's account and that of the servers, neither from the other. *)
Section SAYS.
Variables (cd1 cd2 : D.code) (h : nat -> seen) (M : nat).
Definition Front_upto : nat -> cfact -> Prop := Join_upto c cd1 cd2 (fun k => f_t (h k)) (fun k => f_k (h k)) (fun k => jo_px (f_j (h k))) (fun k => jo_net (f_j (h k))) (fun k => jo_or (f_j (h k))) M.
Definition Servers_upto (k : nat) (f : cfact) : Prop := k <= M /\ PairFacts.says cd1 cd2 (jo_client (f_j (h k))) (jo_px (f_j (h k))) (jo_net (f_j (h k))) (jo_or (f_j (h k))) f.
Lemma servers_same (H : front_hist h M) k f : Bare_upto cd1 cd2 (fun k => f_k (h k)) (fun k => jo_px (f_j (h k))) (fun k => jo_net (f_j (h k))) (fun k => jo_or (f_j (h k))) M k f <-> Servers_upto k f.
Proof. unfold Bare_upto, Servers_upto. split; intros (K & Q); (split; [exact K|]); [rewrite (fo_out _ (front_owns h M k H K))|rewrite <- (fo_out _ (front_owns h M k H K))]; exact Q. Qed.
End SAYS.
End RUN.
Arguments f_t {Ps Os}. Arguments f_k {Ps Os}. Arguments f_j {Ps Os}. Arguments mkSeen {Ps Os}.
