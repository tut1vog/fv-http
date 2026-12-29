(** * SD-2.0-X-A: the core without [k_life], protocol by protocol

    [TRTwice.five_enough] is of any facts, if the deeds are among them.
    Here it is of the facts that there are: the five other clauses hold
    exactly if there is no desync, by the definition with SD2-F54.

    - [less_units]: if it is so of a connection, it is so with the units
      that were in no message;
    - [five1]: a connection of HTTP/1.1 with the source by the making and
      the pledges, any order of responses, rules that are [TRMade.Plain_];
    - [five2]: any events of an HTTP/2 connection, also where the ends
      differ on what a frame is ([HFXH2Free]);
    - [five3]: an execution of an HTTP/3 connection, with the three
      premises of [TRExact3.exact3], and frames read that are not empty.
    So [k_life] can be left out on each of these with nothing lost. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXH2Free HFXH3Free HFXH3Units HFXH3Life TRCommon TRHop TRConn3 TRDesync TRDesyncThree TRExact3 TRGate TRBreachVia TRFreeTwo TRFreeRun TRUnits TRUnits2 TRUnits3 TRShape HXWrite HXReply HXPledge HXOrder TRHistPart TRHistOrder TRMade TRLife TRHistMade.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Section Units.
Context {W L : Type}.
Variables (P : @fact W L -> Prop) (E : deed L -> Prop) (Took : L -> nat -> W -> Prop) (Unsent : L -> nat -> Prop).
Hypothesis One : forall l p n n', Took l p n -> Took l p n' -> n = n'.
Lemma units_life : P_life P -> P_life (With_units P Took Unsent).
Proof.
  intros H c d x A B X Y Li Sc Sd La. destruct (wu_says _ _ _ _ A) as [(c0 & -> & A0)|(l & p & n & -> & _)]; [|discriminate La]. destruct (wu_says _ _ _ _ B) as [(d0 & -> & B0)|(l & p & n & -> & _)]; [|discriminate Li].
  injection Li as Li. exact (H _ _ _ A0 B0 X Y Li Sc Sd La).
Qed.
Theorem less_units : (P_line P -> P_life P) -> (Core P <-> ~ Desync E) -> (Core_less (With_units P Took Unsent) <-> ~ Desync_u E Took Unsent).
Proof.
  intros F X. rewrite <- (units_core P E Took Unsent One X). symmetry. apply less_core. intros K. apply units_life, F.
  intros c d U V [Li M]. destruct (K _ _ (U_old _ _ _ _ (R_says inl _ _ U)) (U_old _ _ _ _ (R_says inl _ _ V))) as (X1 & X2 & X3 & X4 & X5); [split; [cbn; now rewrite Li|exact M]|]. repeat split; assumption || (now apply X4) || (now apply X5).
Qed.
End Units.

(** ** HTTP/1.1 *)
Lemma bound_life Pr t : P_life (Sourced t) -> P_life (with_bound Pr t).
Proof. intros H c d x [A|(? & ? & _ & [= ->])] [B|(? & ? & _ & [= ->])] X Y; try discriminate X; try discriminate Y. exact (H _ _ _ A B X Y). Qed.
Theorem five1 hd g o c d t x : Plain_ g -> ORun hd g o c d t x -> (Core_less (Sourced_ g c d t) <-> ~ Desync_u (deeds_o g c d t) (fun l p (_ : nat) => Taken (deeds_s t) l p) (Nowhere (deeds_s t))).
Proof.
  intros Pl R. rewrite (order_u_same _ _ _ _ _ _ _ Pl R), <- (formal_exact _ _ _ _ _ Pl _ _ R). symmetry. apply less_core. intros _. apply bound_life. exact (proj2 (life_order _ _ _ _ _ _ _ R)).
Qed.

(** ** HTTP/2 *)
Lemma free_life t : P_life (Free t).
Proof. intros c d x A B X Y Li _ _ La. refine (two_life _ _ _ _ _ _ _ _ _ A B X Y Li La); intros up; apply frames_rows, le_n. Qed.
Theorem five2 t : Core_less (Src2 t) <-> ~ Desync2 t.
Proof. exact (less_units _ _ _ _ (took2_one t) (fun _ => free_life t) (free_core t)). Qed.

(** ** HTTP/3 *)
Theorem five3 t s : CRun t s -> Full_frames t -> One_way t -> Done_then t -> Read_some t -> (Core_less (Src3 t) <-> ~ Desync3 t).
Proof. intros R Ff Ow Dt Rs. exact (less_units _ _ _ _ (took3_one t) (life3 t Rs) (exact3 _ _ R Ow Dt Ff)). Qed.
