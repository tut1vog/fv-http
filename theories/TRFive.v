(** * SD-2.0-X-A: the core and what it was, protocol by protocol

    The core had [Life] as a sixth clause ([TRCommon.Core_six]).  On the
    facts that there are now, with the source by the making, the pledges,
    the units that were in no message (SD2-F54), and HTTP/2 where the ends
    differ on what a frame is, the two still say the same:

    - [six_units]: if they do of a connection, they do with those units;
    - [six1]: a connection of HTTP/1.1, any order of responses;
    - [six2]: any events of an HTTP/2 connection;
    - [six3]: an HTTP/3 connection where the frames read are not empty.

    That the core holds exactly if there is no desync, by the definition
    with SD2-F54, asks nothing of [Life]: [five1], and [TRUnits2.src2_core]
    and [TRUnits3.src3_core], here [five2] and [five3]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXH2Free HFXH3Free HFXH3Units HFXH3Life TRCommon TRHop TRConn3 TRDesync TRDesyncThree TRExact3 TRGate TRBreachVia TRFreeTwo TRFreeRun TRUnits TRUnits2 TRUnits3 TRShape HXWrite HXReply HXPledge HXOrder TRHistPart TRHistOrder TRMade TRLife TRHistMade.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Section Units.
Context {W L : Type}.
Variables (P : @fact W L -> Prop) (Took : L -> nat -> W -> Prop) (Unsent : L -> nat -> Prop).
Lemma units_life : P_life P -> P_life (With_units P Took Unsent).
Proof.
  intros H c d x A B X Y Li Sc Sd La. destruct (wu_says _ _ _ _ A) as [(c0 & -> & A0)|(l & p & n & -> & _)]; [|discriminate La]. destruct (wu_says _ _ _ _ B) as [(d0 & -> & B0)|(l & p & n & -> & _)]; [|discriminate Li].
  injection Li as Li. exact (H _ _ _ A0 B0 X Y Li Sc Sd La).
Qed.
Theorem six_units : (P_line P -> P_life P) -> (Core_six (With_units P Took Unsent) <-> Core (With_units P Took Unsent)).
Proof.
  intros F. apply less_core. intros K. apply units_life, F.
  intros c d U V [Li M]. destruct (K _ _ (U_old _ _ _ _ (R_says inl _ _ U)) (U_old _ _ _ _ (R_says inl _ _ V))) as (X1 & X2 & X3 & X4 & X5); [split; [cbn; now rewrite Li|exact M]|]. repeat split; assumption || (now apply X4) || (now apply X5).
Qed.
End Units.

(** ** HTTP/1.1 *)
Lemma bound_life Pr t : P_life (Sourced t) -> P_life (with_bound Pr t).
Proof. intros H c d x [A|(? & ? & _ & [= ->])] [B|(? & ? & _ & [= ->])] X Y; try discriminate X; try discriminate Y. exact (H _ _ _ A B X Y). Qed.
Theorem six1 hd g o c d t x : ORun hd g o c d t x -> (Core_six (Sourced_ g c d t) <-> Core (Sourced_ g c d t)).
Proof. intros R. apply less_core. intros _. apply bound_life. exact (proj2 (life_order _ _ _ _ _ _ _ R)). Qed.
Theorem five1 hd g o c d t x : Plain_ g -> ORun hd g o c d t x -> (Core (Sourced_ g c d t) <-> ~ Desync_u (deeds_o g c d t) (fun l p (_ : nat) => Taken (deeds_s t) l p) (Nowhere (deeds_s t))).
Proof. intros Pl R. rewrite (order_u_same _ _ _ _ _ _ _ Pl R). exact (formal_exact _ _ _ _ _ Pl _ _ R). Qed.

(** ** HTTP/2 *)
Lemma free_life t : P_life (Free t).
Proof. intros c d x A B X Y Li _ _ La. refine (two_life _ _ _ _ _ _ _ _ _ A B X Y Li La); intros up; apply frames_rows, le_n. Qed.
Theorem six2 t : (Core_six (Free t) <-> Core (Free t)) /\ (Core_six (Src2 t) <-> Core (Src2 t)).
Proof. split; [apply less_core; intros _; apply free_life|exact (six_units _ _ _ (fun _ => free_life t))]. Qed.
Theorem five2 t : Core (Src2 t) <-> ~ Desync2 t.
Proof. exact (src2_core t). Qed.

(** ** HTTP/3 *)
Theorem six3 t : Read_some t -> (Core_six (Src3 t) <-> Core (Src3 t)).
Proof. intros Rs. exact (six_units _ _ _ (life3 t Rs)). Qed.
Theorem five3 t s : CRun t s -> Full_frames t -> One_way t -> Done_then t -> (Core (Src3 t) <-> ~ Desync3 t).
Proof. exact (src3_core t s). Qed.
