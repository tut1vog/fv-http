(** * SD-2.0-X, F45: a response taken for whole before its FIN was noticed

    Is every violation of the core a desync?  Here is one that was not.  In
    [late3] the server writes a response and ends the stream; the client
    reads all of it, declares it whole, and only then notices the FIN.  In
    [TRVia3Ex.replies3] it notices first.

    - [noticed_late], [late3_same]: the transport's events are the same, one
      by one, and so is what the intermediary did.  So whatever is said of
      octets sent and read, of ends, resets and of whose a response is,
      is true of both or of neither.
    - [placed_out]: an earlier version of [TRConn3.Conn3] gave the end of a
      half a place of its own ([Placed]), and a reader that had not noticed
      claimed one place less.  With those facts the core does not hold: a
      matter of grounds was written down as one of where a message ends.
    - [late3_right]: with the facts as they now are, it holds.  The client
      had no grounds ([TRJust.Justified3]), and was not wrong
      ([TRJust.Wrong_done]).
    - [over_core]: so for any connection read alike: if at each declaration
      the sender was done and all was read, noticed or not, the facts agree.

    What is still told apart: more of the message, and a reset
    ([TRJustEx.then_ended]); frames cut otherwise ([TRVia3Ex.glued3_cuts]). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx
  HFXRun HFXInst HFXProxy HFXHops HFXWhole HFXPairEx HFH3ControlWire HFH3Control HFH3Transport HFH3Message HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFHpackWire QARead QAPair TRSafe TRBook TRSurplusEx TRCommon TRHop TRNumber TROrigin TRActualEx TRCheck TRObserve TRGate HFXH3Free HFXH3Units HFXH3Life TRConn3 TRVia3 TRVia3Ex TRJust TRJustOne TRJustVia TRJustEx.
From FvHttp Require HFXH2Front HFXH2PairEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation F := h3_front.
Local Abbreviation ans := HFXH2PairEx.ans.
Local Abbreviation len := List.length.
Local Abbreviation rd up := (opposite (wr up)).

(** ** The same transport, whichever comes first *)
Theorem noticed_late t1 t2 w i s : CRun (t1 ++ CEnd w i :: CDone w i :: t2) s -> CRun (t1 ++ CDone w i :: CEnd w i :: t2) s /\ xs (t1 ++ CDone w i :: CEnd w i :: t2) = xs (t1 ++ CEnd w i :: CDone w i :: t2).
Proof.
  intros R. split; [|rewrite !xs_app; reflexivity]. revert s R. induction t2 as [|e t2 IH] using rev_ind; intros s R.
  - change [CEnd w i; CDone w i] with ([CEnd w i] ++ [CDone w i]) in R. change [CDone w i; CEnd w i] with ([CDone w i] ++ [CEnd w i]). rewrite app_assoc in *.
    inversion R as [E|t0 s0 e0 s1 R0 S0 E]; [destruct (t1 ++ [CEnd w i]); discriminate E|]. apply app_inj_tail in E as [-> ->]. inversion R0 as [E|t0 s2 e0 s3 R1 S1 E]; [destruct t1; discriminate E|]. apply app_inj_tail in E as [-> ->].
    inversion S1; subst. inversion S0; subst. exact (CR_step _ _ _ _ (CR_step _ _ _ _ R1 S0) S1).
  - replace (t1 ++ CEnd w i :: CDone w i :: t2 ++ [e]) with ((t1 ++ CEnd w i :: CDone w i :: t2) ++ [e]) in R by (rewrite <- app_assoc; reflexivity). replace (t1 ++ CDone w i :: CEnd w i :: t2 ++ [e]) with ((t1 ++ CDone w i :: CEnd w i :: t2) ++ [e]) by (rewrite <- app_assoc; reflexivity).
    inversion R as [E|t0 s0 e0 s1 R0 S0 E]; [destruct (t1 ++ CEnd w i :: CDone w i :: t2); discriminate E|]. apply app_inj_tail in E as [-> ->]. exact (CR_step _ _ _ _ (IH _ R0) S0).
Qed.

(** ** The execution *)
Definition late0 : list cev := [say_h 4; say_h 0; come 4 5; get_h 4; say_d 0; fin_ 0; come 0 10; get_h 0; dec_h 0; get_d 0].
Definition late3 : list cev := late0 ++ [CDone AtClient 0; CEnd AtClient 0; say_d 4; fin_ 4; come 4 5; get_d 4; dec_h 4; CEnd AtClient 4; CDone AtClient 4].
Lemma late3_run : ran3 turner3 (both3 0 late3).
Proof.
  apply (both3_ran _ _ Nat.lt_0_2); [vm_compute; reflexivity|]. intros [|[|[|[|[|i]]]]] Rq; try discriminate Rq.
  - apply ans_follow. exists []. vm_compute. reflexivity.
  - apply ans_follow. exists []. vm_compute. reflexivity.
  - replace (out3 _ _) with (@nil part3) by (vm_compute; reflexivity). apply none_follow.
Qed.
Theorem late3_same : xs (asks3 ++ late3) = xs (asks3 ++ replies3) /\ (forall c, up_ev c (both3 0 late3) = up_ev c (both3 0 replies3)) /\ gives (both3 0 late3) = gives (both3 0 replies3) /\ picks (both3 0 late3) = picks (both3 0 replies3) /\ sends (both3 0 late3) = sends (both3 0 replies3) /\ holds (both3 0 late3) = holds (both3 0 replies3).
Proof.
  destruct (both3_up 0 late3) as (A & B & C & D & E). destruct (both3_up 0 replies3) as (A' & B' & C' & D' & E'). split; [vm_compute; reflexivity|]. split; [intros c; now rewrite A, A'|]. repeat split; congruence.
Qed.
Lemma late3_sound w : Sound3 w (xs (asks3 ++ late3)).
Proof. rewrite (proj1 late3_same). apply both3_sound. Qed.
(** ** The facts as they were *)
Definition Told (who : side) (i : nat) (t : list cev) (x : nat) : Prop := x = 1 /\ In (CEnd who i) t \/ x = 0 /\ ~ In (CEnd who i) t.
Inductive Placed (t : list cev) : @fact nat (nat * bool) -> Prop :=
| P_fin up i t1 t2 m : is_req i -> t = t1 ++ CX (XFin (wr up) i) :: t2 -> In m (msgs up true 1 (wrote3 up i t t1)) -> Placed t (Says (claim3 false i up m))
| P_done up i t1 t2 d x m : is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> Decodes (rd up) i (xs t) d -> Told (rd up) i t1 x -> In m (msgs up true x (place 0 0 d (heard (rd up) i (xs t1)))) -> Placed t (Says (claim3 true i up m)).
Lemma late3_eq : asks3 ++ late3 = (asks3 ++ late0) ++ CDone AtClient 0 :: [CEnd AtClient 0; say_d 4; fin_ 4; come 4 5; get_d 4; dec_h 4; CEnd AtClient 4; CDone AtClient 4].
Proof. unfold late3. rewrite app_assoc. reflexivity. Qed.
Theorem placed_out : Placed (asks3 ++ late3) (Says (claim3 false 0 false (0, 11, true, true))) /\ Placed (asks3 ++ late3) (Says (claim3 true 0 false (0, 10, true, true))) /\ ~ Core (Placed (asks3 ++ late3)).
Proof.
  assert (A : Placed (asks3 ++ late3) (Says (claim3 false 0 false (0, 11, true, true)))).
  { refine (P_fin _ false 0 (asks3 ++ [say_h 4; say_h 0; come 4 5; get_h 4; say_d 0]) (skipn 6 late3) _ eq_refl _ _); [reflexivity|vm_compute; now left]. }
  assert (B : Placed (asks3 ++ late3) (Says (claim3 true 0 false (0, 10, true, true)))).
  { refine (P_done _ false 0 _ _ (written AtServer 0 (xs (asks3 ++ late3))) 0 _ eq_refl late3_eq _ (or_intror (conj eq_refl _)) _); [|no_in|vm_compute; now left].
    intros [|[|j]] fs E; vm_compute in E; try discriminate E; try (destruct j; discriminate E). injection E as <-. eexists _, _. split; [is_in|vm_compute; reflexivity]. }
  split; [exact A|]. split; [exact B|]. intros C. destruct (k_line _ C _ _ B A) as (_ & _ & _ & W & _); [split; [reflexivity|cbn; lia]|]. destruct (W eq_refl) as [Q _]. cbn in Q. lia.
Qed.
Theorem late3_not : InStep3 (both3 0 late3) /\ ~ Wrong_done false 0 (asks3 ++ late0) /\ ~ Justified3 (asks3 ++ late3) /\ octets (said AtServer 0 (xs (asks3 ++ late0))) = octets (heard AtClient 0 (xs (asks3 ++ late0))).
Proof.
  split; [exact (own_in_step _ late3_run)|]. split; [intros N; apply N; is_in|]. split; [|vm_compute; reflexivity]. intros J. assert (N : ~ In (CEnd (rd false) 0) (asks3 ++ late0)) by no_in. apply N. refine (proj1 (J false 0 (asks3 ++ late0) _ eq_refl _)). unfold late3. rewrite app_assoc. reflexivity.
Qed.

(** ** The facts as they are *)
(** At each declaration the sender was done, and all that it wrote was read. *)
Definition Over_ (t : list cev) : Prop := forall up i t1 t2, is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> In (XFin (wr up) i) (xs t1) /\ len (octets (said (wr up) i (xs t))) = len (octets (heard (rd up) i (xs t1))).
Theorem over_core t s : CRun t s -> Alike t -> In_turn t -> Over_ t -> Core (Conn3 t).
Proof.
  intros R Sd Tu O. apply (core3_is _ _ R Sd Tu). intros up i t1 t2 d f z Rq E _ D I. destruct (O _ _ _ _ Rq E) as [Fi Eo]. split; [|intros [N _]; apply N; rewrite E, xs_app; apply in_or_app; now left].
  destruct (read_part _ Sd up i _ _ E) as (r & Er). assert (r = []) as ->.
  { destruct r as [|x r]; [reflexivity|]. exfalso. pose proof (proj2 (Sd (wr up)) i x) as Ne. rewrite Er in Ne. specialize (Ne ltac:(apply in_or_app; right; now left)). rewrite Er, octets_app, length_app in Eo. destruct x as [txt u]. cbn in Ne, Eo. destruct txt; [now apply Ne|cbn in Eo; lia]. }
  rewrite app_nil_r in Er. assert (El : len (place 0 0 d (heard (rd up) i (xs t1))) = len (wrote3 up i t t)) by (unfold wrote3; rewrite Er; apply place_length). apply In_nth_error in I as (k & N). destruct (msgs_up up true false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) (read_below _ Sd up i _ _ _ E D) (place_sorted _ _ _ _) (fun _ => conj eq_refl El) N) as (z' & h' & N' & _ & Ez & _).
  rewrite (Ez eq_refl). apply nth_error_In in N'. destruct (msgs_in _ _ _ _ _ _ _ _ N') as [[_ ->]|[Q _]]; [exact N'|discriminate Q].
Qed.
Fixpoint overb (all seen l : list cev) : bool := match l with [] => true
  | e :: r => match e with CDone who i => existsb (fun e' => match e' with XFin w j => same_side w (opposite who) && (j =? i) | _ => false end) (xs seen) && (len (octets (said (opposite who) i (xs all))) =? len (octets (heard who i (xs seen)))) | _ => true end && overb all (seen ++ [e]) r end.
Lemma overb_right l : overb l [] l = true -> Over_ l.
Proof.
  assert (Q : forall all l seen, overb all seen l = true -> forall t1 who i t2, l = t1 ++ CDone who i :: t2 -> In (XFin (opposite who) i) (xs (seen ++ t1)) /\ len (octets (said (opposite who) i (xs all))) = len (octets (heard who i (xs (seen ++ t1))))).
  { clear. intros all. induction l as [|e l IH]; intros seen H t1 who i t2 E; [destruct t1; discriminate E|]. cbn [overb] in H. apply andb_true_iff in H as [H1 H2]. destruct t1 as [|e1 t1]; injection E as -> E.
    - rewrite app_nil_r. apply andb_true_iff in H1 as [H1 H3]. apply Nat.eqb_eq in H3. split; [|exact H3]. apply existsb_exists in H1 as (x & I & K). destruct x; try discriminate K. apply andb_true_iff in K as [K1 K2]. apply same_side_iff in K1 as ->. apply Nat.eqb_eq in K2 as ->. exact I.
    - change (e1 :: t1) with ([e1] ++ t1). rewrite app_assoc. exact (IH _ H2 _ _ _ _ E). }
  intros H up i t1 t2 _ E. specialize (Q l l [] H _ _ _ _ E). rewrite opposite_twice in Q. exact Q.
Qed.
Theorem late3_right : Over_ (asks3 ++ late3) /\ Core (All3 (both3 0 late3)) /\ Known (All3 (both3 0 late3)).
Proof.
  assert (O : Over_ (asks3 ++ late3)) by (apply overb_right; vm_compute; reflexivity). split; [exact O|]. destruct late3_run as (s & R). apply (via3_is _ _ _ _ _ R (both3_straight 0 _)). split; [|exact (proj1 late3_not)]. unfold Dn3. rewrite both3_conn.
  exact (over_core _ _ (goes_ (asks3 ++ late3) ltac:(vm_compute; reflexivity)) late3_sound ltac:(apply in_turn; vm_compute; reflexivity) O).
Qed.
