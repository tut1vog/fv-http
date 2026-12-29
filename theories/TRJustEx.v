(** * SD-2.0: consistent without grounds, and the other way round
      (SD2-F34, SD2-F35, SD2-F37)

    An HTTP/3 client, an intermediary and two HTTP/1.1 connections, as in
    [TRVia3Ex].

    - [hush_run], [hush_in_step]: the client has read and decoded the
      header section of a response, declares the message whole, and nothing
      more happens.  This is an execution, both ends read alike, the facts
      satisfy the core and all that must be known is known; there is a
      relation from the response to its source, so [Known] is not empty.
      The client had not learnt of an end ([hush_groundless]), and there was
      none.
    - [apart3]: so the core and [Known] do not say what [TRJustVia.Secure3]
      says.
    - [never_told]: when the server has left the connection by then, the
      core holds whatever follows: there is nothing left that would
      contradict the declaration.
    - [then_ended]: when the server ends or resets the stream, or writes
      on, the core fails as well.
    - [four_ways]: each of the core and the grounds holds with and without
      the other, in executions with this intermediary.
    - [late_run], [late_apart]: the end is learnt, the message declared, and
      only then the header section decoded.  [Prompted] and the core hold;
      when it was declared, the client could not tell a final response
      from an interim one, and it had no grounds.
    - [two_futures]: what is decoded afterwards decides what is read into
      the earlier declaration, and never what grounds there were.
    - [kept_late]: were a declaration taken for a fact only when the
      message was known at that time, a contradiction would be lost.  So
      the facts take what is decoded later, and the grounds do not.
    - [never_decoded]: a declaration of a message never decoded is no
      fact at all, and the core has nothing to say; it is without grounds.
    - [undecoded_open]: with the end learnt and the section not decoded,
      every history that fits has the whole of the octets, and not every
      one has a final message there.
    - [regress3]: of the earlier executions, those that were in step and
      prompt are secure. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx
  HFXRun HFXInst HFXProxy HFXHops HFXWhole HFXPairEx HFH3ControlWire HFH3Control HFH3Transport HFH3Message HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFHpackWire QARead QAPair TRSafe TRBook TRSurplusEx TRCommon TRHop TRNumber TROrigin TRActualEx TRCheck TRObserve TRGate HFXH3Free HFXH3Units HFXH3Life TRConn3 TRVia3 TRVia3Ex TRJust TRJustOne TRJustVia.
From FvHttp Require HFXH2Front HFXH2PairEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Set Default Goal Selector "!".
Local Abbreviation F := h3_front.
Local Abbreviation ans := HFXH2PairEx.ans.
Local Abbreviation rd up := (opposite (wr up)).
Ltac sound3 := match goal with |- Sound3 ?w _ => apply (sound3_right w _ [0; 4]);
  [intros [|[|[|[|[|i]]]]] N; try (exfalso; apply N; cbn; tauto); split; vm_compute; reflexivity
  |intros i [<-|[<-|[]]]; split; vm_compute; reflexivity
  |intros s fs f j I; vm_compute in I; repeat (destruct I as [I|I]; [first [discriminate I | injection I as <- <- <- <-; eexists _, _; vm_compute; reflexivity]|]); destruct I] end.
Ltac no_in := let I := fresh in intros I; vm_compute in I; repeat (destruct I as [I|I]; [discriminate I|]); destruct I.
Ltac is_in := vm_compute; repeat (try (left; reflexivity); right).

(** ** Nothing after the declaration *)
Definition hush0 : list cev := [say_h 0; come 0 5; get_h 0; dec_h 0].
Definition hush : list cev := hush0 ++ [CDone AtClient 0].
Local Abbreviation fs0 := (fst (fst ans)).
Local Abbreviation unit0 := (head_t, UFrame (FHeaders blk_ok)).
Definition Prompt_from (t0 l : list cev) : Prop := forall who i a b, l = a ++ CDone who i :: b -> In (CEnd who i) (t0 ++ a).
Lemma hush_unmet l : Alike (asks3 ++ hush ++ l) -> Prompt_from (asks3 ++ hush) l -> said AtServer 0 (xs (asks3 ++ hush ++ l)) = [unit0] -> ~ Gone false 0 (asks3 ++ hush ++ l) -> Unmet (asks3 ++ hush ++ l).
Proof.
  intros Sd Pl Es Ng up i t1 t2 d f z Rq E Nc D I. set (t := asks3 ++ hush ++ l) in *. assert (Et : t = (asks3 ++ hush0) ++ CDone AtClient 0 :: l) by (unfold t, hush; rewrite <- !app_assoc; reflexivity).
  assert (Here : t1 = asks3 ++ hush0 /\ CDone (rd up) i = CDone AtClient 0).
  { pose proof E as E1. rewrite Et in E1. apply app_eq_app in E1 as (x & [[A B]|[A B]]); destruct x as [|e x].
    - rewrite app_nil_r in A. injection B as B B1 _. split; [now symmetry|now rewrite B, B1].
    - exfalso. injection B as <- B. apply Nc. refine (promptb_right (asks3 ++ hush0) _ _ _ _ x _); [vm_compute; reflexivity|exact A].
    - rewrite app_nil_r in A. injection B as B B1 _. split; [exact A|now rewrite <- B, <- B1].
    - exfalso. injection B as <- B. apply Nc. rewrite A. change (CDone AtClient 0 :: x) with ([CDone AtClient 0] ++ x). rewrite app_assoc. pose proof (Pl _ _ _ _ B) as Q. unfold hush in Q. now rewrite <- !app_assoc in *. }
  destruct Here as [E1 Ec]. assert (up = false /\ i = 0) as [-> ->] by (destruct up; [discriminate Ec|injection Ec as <-; auto]). split; [|exact Ng].
  assert (Sy : sayings AtServer 0 (xs t) = [(unit0, Some fs0)]).
  { assert (Q : sayings AtServer 0 (xs t) = (unit0, Some fs0) :: sayings AtServer 0 (xs l)) by (unfold t; rewrite app_assoc, xs_app; unfold sayings; rewrite flat_map_app; reflexivity). rewrite Q. rewrite said_sayings, Q in Es. cbn [map fst] in Es. injection Es as Es. apply map_eq_nil in Es. now rewrite Es. }
  assert (Wr : written AtServer 0 (xs t) 0 = Some fs0) by (unfold written; now rewrite Sy). rewrite E1 in I. replace (heard (rd false) 0 (xs (asks3 ++ hush0))) with [unit0] in I by (vm_compute; reflexivity).
  assert (Ei : HFXH2Front.interim_fields fs0 = false) by (vm_compute; reflexivity). unfold wrote3. cbn [wr]. rewrite Es. cbn [place msgs spans3] in I |- *. rewrite Wr. cbn [spans3]. rewrite Ei. destruct (d 0) as [fs|] eqn:D0; [|destruct I].
  pose proof (decode_right _ Sd false 0 _ _ _ D D0) as Q. cbn [wr] in Q. rewrite Wr in Q. assert (fs = fs0) as -> by congruence. cbn [spans3] in I. rewrite Ei in I. destruct I as [I|[]]. injection I as <- <-. now left.
Qed.
Lemma hush_ran l n : n < 2 -> (l = [] \/ l = [CX (XLeave AtServer)] \/ l = [fin_ 0] \/ l = [CX (XReset AtServer 0)] \/ l = [say_d 0; fin_ 0]) -> ran3 turner3 (both3 n (hush ++ l)).
Proof.
  intros L H. apply (both3_ran _ _ L); [destruct H as [-> |[-> |[-> |[-> | ->]]]]; vm_compute; reflexivity|]. intros [|[|[|[|[|i]]]]] Rq; try discriminate Rq.
  - apply ans_follow. destruct H as [-> |[-> |[-> |[-> | ->]]]]; [exists [PData (B "abc")]|exists [PData (B "abc")]|exists [PData (B "abc")]|exists [PData (B "abc")]|exists []]; vm_compute; reflexivity.
  - apply ans_follow. eexists. destruct H as [-> |[-> |[-> |[-> | ->]]]]; vm_compute; reflexivity.
  - replace (out3 _ _) with (@nil part3) by (destruct H as [-> |[-> |[-> |[-> | ->]]]]; vm_compute; reflexivity). apply none_follow.
Qed.
Theorem hush_run : ran3 turner3 (both3 0 hush).
Proof. rewrite <- (app_nil_r hush). apply hush_ran; auto. Qed.
Theorem hush_alike : Alike (asks3 ++ hush).
Proof. intros []; sound3. Qed.
Lemma hush_core : Core (Conn3 (asks3 ++ hush)).
Proof.
  apply (core3_is _ _ (goes_ (asks3 ++ hush) ltac:(vm_compute; reflexivity)) hush_alike); [apply in_turn; vm_compute; reflexivity|]. rewrite <- (app_nil_r hush). apply hush_unmet; rewrite ?app_nil_r; [exact hush_alike| |vm_compute; reflexivity|intros [_ I]; revert I; no_in]. intros who i a b E. destruct a; discriminate E.
Qed.
Theorem hush_groundless l : ~ Prompted (asks3 ++ hush ++ l) /\ ~ Justified3 (asks3 ++ hush ++ l) /\ Wrong_done false 0 (asks3 ++ hush0).
Proof.
  assert (E : asks3 ++ hush ++ l = (asks3 ++ hush0) ++ CDone (rd false) 0 :: l) by (unfold hush; rewrite <- !app_assoc; reflexivity). assert (N : ~ In (CEnd AtClient 0) (asks3 ++ hush0)) by no_in.
  split; [intros P; exact (N (P _ _ _ _ E))|]. split; [intros J; exact (N (proj1 (J false 0 _ _ eq_refl E)))|no_in].
Qed.
Theorem hush_in_step : InStep3 (both3 0 hush) /\ Core (All3 (both3 0 hush)) /\ Known (All3 (both3 0 hush)) /\ Conn3 (conn_ (both3 0 hush)) (Says (claim3 true 0 false (0, 5, true, true))) /\
  exists m r q, All3 (both3 0 hush) (Relays m r) /\ All3 (both3 0 hush) (Answers m q).
Proof.
  pose proof (own_in_step _ hush_run) as I. destruct hush_run as (s & R). assert (C : Core (Dn3 (both3 0 hush))) by (unfold Dn3; rewrite both3_conn; exact hush_core). destruct (proj1 (via3_is _ _ _ _ _ R (both3_straight 0 _)) (conj C I)) as [A K].
  split; [exact I|]. split; [exact A|]. split; [exact K|]. split.
  - rewrite both3_conn. refine (N_done _ false 0 (asks3 ++ hush0) [] (written AtServer 0 (xs (asks3 ++ hush))) _ eq_refl _ _ _); [reflexivity| |vm_compute; now left].
    intros [|j] fs E; [vm_compute in E; injection E as <-|destruct j; discriminate E]. eexists _, _. split; [is_in|vm_compute; reflexivity].
  - destruct (both3_up 0 hush) as (_ & _ & _ & Pk & Gv). assert (N : owed3 (both3 0 hush) 0 0 (0, 5, true, false)) by (split; [unfold put3; rewrite both3_conn; vm_compute; reflexivity|rewrite both3_conn; apply in_turn_at; [vm_compute; reflexivity|reflexivity]]). destruct (put3_out _ _ _ _ ans (eq_refl : is_req 0) N) as (m & S1 & An).
    exists (down_ m), (up_ 0 false 0), (down_ ((0, true), 0)). split.
    + apply J_relays. refine (V_rsp F _ _ _ ((0, 0), ans) (OfHand 0) ha m _ S1 _); [rewrite Gv; right; now left|cbn [in_hand]; now rewrite Pk].
    + exact (J_answers _ _ None _ _ (R_answers inl _ _ _ An)).
Qed.
Theorem apart3 : (forall c, Straight_ (up_ev c (both3 0 hush))) /\ Alike (conn_ (both3 0 hush)) /\ Core (All3 (both3 0 hush)) /\ Known (All3 (both3 0 hush)) /\ ~ Secure3 origin2 (both3 0 hush) /\ (forall t', ~ Secure3 origin2 (both3 0 hush ++ t')).
Proof.
  destruct hush_in_step as (_ & A & K & _). assert (N : ~ Justified3 (conn_ (both3 0 hush))) by (rewrite both3_conn, <- (app_nil_r hush); exact (proj1 (proj2 (hush_groundless [])))).
  split; [exact (both3_straight 0 hush)|]. split; [rewrite both3_conn; exact hush_alike|]. split; [exact A|]. split; [exact K|]. split; [intros (_ & _ & J & _); exact (N J)|]. intros t'. exact (unjust3_stays origin2 _ t' N).
Qed.
(** The server is gone. *)
Theorem never_told l s : CRun (asks3 ++ hush ++ CX (XLeave AtServer) :: l) s -> Alike (asks3 ++ hush ++ CX (XLeave AtServer) :: l) -> Prompt_from (asks3 ++ hush ++ [CX (XLeave AtServer)]) l -> Core (Conn3 (asks3 ++ hush ++ CX (XLeave AtServer) :: l)).
Proof.
  intros R Sd P. refine (unmet_core _ _ R Sd _ _). 2: { replace (asks3 ++ hush ++ CX (XLeave AtServer) :: l) with ((asks3 ++ hush ++ [CX (XLeave AtServer)]) ++ l) in * by (rewrite <- !app_assoc; reflexivity). apply turn_more; [apply in_turn; vm_compute; reflexivity|].
    intros i. destruct (quiet_after _ _ AtServer (goes_ (asks3 ++ hush ++ [CX (XLeave AtServer)]) ltac:(vm_compute; reflexivity)) ltac:(vm_compute; reflexivity) _ _ R) as [_ Q]. destruct (Q i) as (Q1 & _). rewrite xs_app, said_app in Q1. rewrite <- (app_nil_r (said AtServer i (xs (asks3 ++ hush ++ [CX (XLeave AtServer)])))) in Q1 at 2. exact (app_inv_head _ _ _ Q1). }
  set (t0 := asks3 ++ hush ++ [CX (XLeave AtServer)]). assert (E : asks3 ++ hush ++ CX (XLeave AtServer) :: l = t0 ++ l) by (unfold t0; rewrite <- !app_assoc; reflexivity).
  assert (R0 : CRun t0 (state_ t0)) by (apply goes_; vm_compute; reflexivity). pose proof R as R1. rewrite E in R1. destruct (quiet_after _ _ AtServer R0 ltac:(vm_compute; reflexivity) _ _ R1) as [_ Q]. destruct (Q 0) as (Q1 & Q2 & Q3).
  apply hush_unmet; [exact Sd| |rewrite E, Q1; vm_compute; reflexivity|rewrite E; intros [_ I]; apply Q3 in I; revert I; no_in].
  intros who i a b Ea. destruct a as [|e a]; [discriminate Ea|]. injection Ea as <- Ea. specialize (P _ _ _ _ Ea). unfold t0 in P. rewrite <- !app_assoc in *. exact P.
Qed.
Theorem left_run : ran3 turner3 (both3 0 (hush ++ [CX (XLeave AtServer)])).
Proof. apply hush_ran; auto. Qed.
(** The server goes on. *)
Lemma dn_core t s : PRun (F := F) turner3 cx origin2 hst30 t s -> (forall c, Straight_ (up_ev c t)) -> Core (All3 t) -> Core (Conn3 (conn_ t)).
Proof. intros R St C. exact (proj1 (proj1 (via3_exact _ _ _ _ _ R St) C)). Qed.
Theorem then_ended l : l = [say_d 0; fin_ 0] \/ l = [CX (XReset AtServer 0)] -> ran3 turner3 (both3 0 (hush ++ l)) /\ ~ Core (All3 (both3 0 (hush ++ l))) /\ ~ Justified3 (conn_ (both3 0 (hush ++ l))).
Proof.
  intros H. assert (R : ran3 turner3 (both3 0 (hush ++ l))) by (apply hush_ran; [auto|tauto]). split; [exact R|]. split; [|rewrite both3_conn; exact (proj1 (proj2 (hush_groundless l)))]. destruct R as (s & R). intros C. apply (dn_core _ _ R (both3_straight 0 _)) in C. rewrite both3_conn in C.
  exact (proj2 (proj2 (hurry3_out l H)) C).
Qed.
(** The server ends it there, and the client was right, without grounds:
    nothing is out of step, whatever was missing to know so. *)
Theorem then_right : ran3 turner3 (both3 0 (hush ++ [fin_ 0])) /\ InStep3 (both3 0 (hush ++ [fin_ 0])) /\ Core (All3 (both3 0 (hush ++ [fin_ 0]))) /\ ~ Justified3 (conn_ (both3 0 (hush ++ [fin_ 0]))).
Proof.
  assert (Sd : Alike (asks3 ++ hush ++ [fin_ 0])) by (intros []; sound3). assert (R : ran3 turner3 (both3 0 (hush ++ [fin_ 0]))) by (apply hush_ran; auto). pose proof (own_in_step _ R) as I. split; [exact R|]. split; [exact I|]. split; [|rewrite both3_conn; exact (proj1 (proj2 (hush_groundless _)))]. destruct R as (s & R).
  refine (via3_core _ _ _ _ _ R _ I). unfold Dn3. rewrite both3_conn. apply (core3_is _ _ (goes_ (asks3 ++ hush ++ [fin_ 0]) ltac:(vm_compute; reflexivity)) Sd); [apply in_turn; vm_compute; reflexivity|].
  apply hush_unmet; [exact Sd| |vm_compute; reflexivity|intros [_ N]; revert N; no_in]. intros who i a b E. destruct a as [|e [|e1 a]]; discriminate E.
Qed.

(** ** Each with and without the other *)
Definition known3 (who : side) (i : nat) (seen : list cev) (j : nat) : option (list field) :=
  match find (fun e => match e with XDec w (Deliver s _ _) j' => same_side w who && (stream s =? i) && (j' =? j) | _ => false end) (xs seen) with Some (XDec _ (Deliver _ fs _) _) => Some fs | _ => None end.
Lemma known3_right who i seen : Decodes who i (xs seen) (known3 who i seen).
Proof.
  intros j fs E. unfold known3 in E. destruct (find _ _) as [e|] eqn:Fd; [|discriminate E]. apply find_some in Fd as [I B]. destruct e as [| | |w op j'| | | | |]; try discriminate E. destruct op; try discriminate E. injection E as ->.
  rewrite !andb_true_iff in B. destruct B as [[B1 B2] B3]. apply same_side_iff in B1 as ->. apply Nat.eqb_eq in B2, B3. subst j'. eauto.
Qed.
Definition groundb (who : side) (i : nat) (seen : list cev) : bool := let l := place 0 0 (known3 who i seen) (heard who i (xs seen)) in
  existsb (fun e' => match e' with CEnd w j => same_side w who && (j =? i) | _ => false end) seen && forallb (fun p : piece => match p with (_, _, PHead None) => false | _ => true end) l &&
  existsb (fun m : nat * nat * bool * bool => match m with (_, _, true, true) => true | _ => false end) (msgs (same_side who AtServer) true 0 l).
Fixpoint groundsb (seen l : list cev) : bool := match l with [] => true | e :: r => match e with CDone who i => groundb who i seen | _ => true end && groundsb (seen ++ [e]) r end.
Lemma groundsb_right l : groundsb [] l = true -> Justified3 l.
Proof.
  assert (Q : forall l seen, groundsb seen l = true -> forall t1 who i t2, l = t1 ++ CDone who i :: t2 -> groundb who i (seen ++ t1) = true).
  { clear. induction l as [|e l IH]; intros seen H t1 who i t2 E; [destruct t1; discriminate E|]. cbn [groundsb] in H. apply andb_true_iff in H as [H1 H2]. destruct t1 as [|e1 t1]; injection E as -> E; [rewrite app_nil_r; exact H1|]. change (e1 :: t1) with ([e1] ++ t1). rewrite app_assoc. exact (IH _ H2 _ _ _ _ E). }
  intros H up i t1 t2 _ E. specialize (Q l [] H _ _ _ _ E). cbn [app] in Q. unfold groundb in Q. rewrite !andb_true_iff in Q. destruct Q as [[A B] C]. split.
  - apply existsb_exists in A as ([x|w j|w j] & I & K); try discriminate K. apply andb_true_iff in K as [K1 K2]. apply same_side_iff in K1 as ->. apply Nat.eqb_eq in K2 as ->. exact I.
  - exists (known3 (rd up) i t1). split; [apply known3_right|]. split; [intros a z I; exact (Bool.diff_false_true (proj1 (forallb_forall _ _) B _ I))|]. replace (same_side (rd up) AtServer) with up in C by (now destruct up). apply existsb_exists in C as ([[[f z] la] h] & I & K). destruct la, h; try discriminate K. eauto.
Qed.
Theorem four_ways :
  (ran3 turner3 (both3 0 replies3) /\ Core (All3 (both3 0 replies3)) /\ Justified3 (conn_ (both3 0 replies3))) /\
  (ran3 turner3 (both3 0 hush) /\ Core (All3 (both3 0 hush)) /\ ~ Justified3 (conn_ (both3 0 hush))) /\
  (ran3 turner3 (both3 1 replies3) /\ ~ Core (All3 (both3 1 replies3)) /\ Justified3 (conn_ (both3 1 replies3))) /\
  (ran3 turner3 (both3 0 (hush ++ [say_d 0; fin_ 0])) /\ ~ Core (All3 (both3 0 (hush ++ [say_d 0; fin_ 0]))) /\ ~ Justified3 (conn_ (both3 0 (hush ++ [say_d 0; fin_ 0])))).
Proof.
  assert (J : forall n, Justified3 (conn_ (both3 n replies3))) by (intros n; rewrite both3_conn; apply groundsb_right; vm_compute; reflexivity).
  destruct both3_right as (R & _ & C). destruct both3_wrong as (R' & C'). destruct apart3 as (_ & _ & C2 & _). split; [auto|]. split; [split; [exact hush_run|split; [exact C2|rewrite both3_conn, <- (app_nil_r hush); exact (proj1 (proj2 (hush_groundless [])))]]|]. split; [auto|]. apply then_ended. auto.
Qed.
Theorem regress3 : Secure3 origin2 (both3 0 replies3) /\ Secure3 origin2 (both3 0 cut_replies) /\ ~ Secure3 origin2 (both3 1 replies3) /\
  forall l, l = [say_d 0; fin_ 0] \/ l = [fin_ 0] \/ l = [CX (XReset AtServer 0)] -> conn_ (both3 0 (hush ++ l)) = hurried l /\ ~ Secure3 origin2 (both3 0 (hush ++ l)).
Proof.
  split; [|split; [|split]].
  - destruct both3_right as ((s & R) & I & _). apply (secure3_is _ _ _ _ _ R (both3_straight 0 _)); [rewrite both3_conn; exact both3_sound|rewrite both3_conn; apply in_turn; vm_compute; reflexivity|]. split; [exact I|]. rewrite both3_conn. apply groundsb_right. vm_compute. reflexivity.
  - destruct short3_run as (s & R). apply (secure3_is _ _ _ _ _ R (both3_straight 0 _)); [rewrite both3_conn; exact cut_sound|rewrite both3_conn; apply in_turn; vm_compute; reflexivity|]. split; [exact (proj1 short3_in_step)|]. rewrite both3_conn. apply groundsb_right. vm_compute. reflexivity.
  - intros [C _]. exact (proj2 both3_wrong C).
  - intros l H. split; [rewrite both3_conn; unfold hurried, hush, hush0; rewrite <- !app_assoc; reflexivity|]. intros (_ & _ & J & _). rewrite both3_conn in J. exact (proj1 (proj2 (hush_groundless l)) J).
Qed.

(** ** Decoded afterwards *)
Definition learnt : list cev := asks3 ++ [say_h 0; fin_ 0; come 0 5; get_h 0; CEnd AtClient 0].
Definition late : list cev := learnt ++ [CDone AtClient 0; dec_h 0].
Definition first_ : list cev := learnt ++ [dec_h 0; CDone AtClient 0].
Definition hints : list field := [(B ":status", B "103")].
Definition dec_other : cev := CX (XDec AtClient (Deliver (sec_ 0 blk_ok) hints None) 0).
Lemma none_decoded t1 d : (forall s fs f j, stream s = 0 -> ~ In (XDec AtClient (Deliver s fs f) j) (xs t1)) -> Decodes AtClient 0 (xs t1) d -> forall j, d j = None.
Proof. intros H D j. destruct (d j) as [fs|] eqn:E; [|reflexivity]. destruct (D _ _ E) as (s & f & I & S). destruct (H _ _ _ _ S I). Qed.
Ltac undecoded := let I := fresh in intros ? ? ? ? ? I; vm_compute in I; repeat (destruct I as [I|I]; [first [discriminate I|injection I as <- _ _ _; discriminate]|]); destruct I.
Lemma not_said t1 m : (forall s fs f j, stream s = 0 -> ~ In (XDec AtClient (Deliver s fs f) j) (xs t1)) -> heard AtClient 0 (xs t1) = [unit0] -> ~ Done_says false 0 t1 m.
Proof. intros H Eh (d & D & I). cbn [wr opposite] in *. rewrite Eh in I. cbn [place msgs spans3] in I. rewrite (none_decoded _ _ H D 0) in I. exact I. Qed.
Lemma one_decoded t fs s f : In (XDec AtClient (Deliver s fs f) 0) (xs t) -> stream s = 0 -> Decodes AtClient 0 (xs t) (fun j => match j with 0 => Some fs | _ => None end).
Proof. intros I S [|j] fs' E; [injection E as <-; eauto|discriminate E]. Qed.
Theorem late_run : CRun late (state_ late) /\ Alike late /\ Prompted late /\ Core (Conn3 late) /\ CRun first_ (state_ first_) /\ Justified3 first_ /\ Core (Conn3 first_).
Proof.
  assert (R : CRun late (state_ late)) by (apply goes_; vm_compute; reflexivity). assert (R' : CRun first_ (state_ first_)) by (apply goes_; vm_compute; reflexivity). assert (Sd : Alike late) by (intros []; sound3). assert (Sd' : Alike first_) by (intros []; sound3).
  assert (P : Prompted late) by (apply promptb_right; vm_compute; reflexivity). assert (J : Justified3 first_) by (apply groundsb_right; vm_compute; reflexivity). split; [exact R|]. split; [exact Sd|]. split; [exact P|]. split; [refine (conn3_core _ _ R Sd P _); apply in_turn; vm_compute; reflexivity|]. split; [exact R'|]. split; [exact J|refine (just_core _ _ R' Sd' _ J); apply in_turn; vm_compute; reflexivity].
Qed.
Lemma undecoded_early l : ~ Justified3 (learnt ++ CDone AtClient 0 :: l).
Proof.
  intros J. destruct (J false 0 learnt l eq_refl eq_refl) as (_ & d & D & K & _). apply (K 0 5). replace (heard (rd false) 0 (xs learnt)) with [unit0] by (vm_compute; reflexivity). cbn [place]. rewrite (none_decoded learnt d ltac:(undecoded) D 0). now left.
Qed.
Theorem late_apart : ~ Justified3 late /\ (forall m, ~ Done_says false 0 learnt m) /\ Late_says false 0 learnt late (0, 5, true, true) /\ Conn3 late (Says (claim3 true 0 false (0, 5, true, true))).
Proof.
  assert (E : late = learnt ++ CDone (rd false) 0 :: [dec_h 0]) by reflexivity. assert (U : forall s fs f j, stream s = 0 -> ~ In (XDec AtClient (Deliver s fs f) j) (xs learnt)) by undecoded. split; [|split; [|split]].
  - exact (undecoded_early [dec_h 0]).
  - intros m. apply not_said; [exact U|vm_compute; reflexivity].
  - eexists. split; [apply (one_decoded late fs0 (sec_ 0 blk_ok) None); [is_in|vm_compute; reflexivity]|vm_compute; now left].
  - refine (N_done late false 0 learnt [dec_h 0] _ _ eq_refl E (one_decoded late fs0 (sec_ 0 blk_ok) None _ _) _); [is_in|vm_compute; reflexivity|vm_compute; now left].
Qed.
(** One past, two futures. *)
Definition other_way : list cev := learnt ++ [CDone AtClient 0; dec_other].
Theorem two_futures : CRun other_way (state_ other_way) /\ Late_says false 0 learnt late (0, 5, true, true) /\ Late_says false 0 learnt other_way (0, 5, false, true) /\ ~ Late_says false 0 learnt other_way (0, 5, true, true) /\ ~ Justified3 late /\ ~ Justified3 other_way.
Proof.
  destruct late_apart as (J & _ & L & _). split; [apply goes_; vm_compute; reflexivity|]. split; [exact L|]. split; [|split; [|split; [exact J|]]].
  - eexists. split; [apply (one_decoded other_way hints (sec_ 0 blk_ok) None); [is_in|vm_compute; reflexivity]|vm_compute; now left].
  - intros (d & D & I). replace (heard (rd false) 0 (xs learnt)) with [unit0] in I by (vm_compute; reflexivity). cbn [place msgs spans3] in I. destruct (d 0) as [fs|] eqn:D0; [|exact I]. destruct (D _ _ D0) as (sc & f & Id & _).
    assert (fs = hints) as ->. { vm_compute in Id. repeat (destruct Id as [Id|Id]; [first [discriminate Id|injection Id as _ <- _; reflexivity]|]). destruct Id. }
    replace (HFXH2Front.interim_fields hints) with true in I by (vm_compute; reflexivity). destruct I as [I|[]]; discriminate I.
  - exact (undecoded_early [dec_other]).
Qed.
(** Taken for a fact only when known at the time, it would be lost. *)
Definition soon_ended : list cev := asks3 ++ [say_h 0; come 0 5; get_h 0; CDone AtClient 0; dec_h 0; CX (XReset AtServer 0)].
Definition before_ : list cev := asks3 ++ [say_h 0; come 0 5; get_h 0].
Theorem kept_late : CRun soon_ended (state_ soon_ended) /\ Alike soon_ended /\ ~ Core (Conn3 soon_ended) /\ (forall m, ~ Done_says false 0 before_ m) /\ ~ Justified3 soon_ended.
Proof.
  assert (R : CRun soon_ended (state_ soon_ended)) by (apply goes_; vm_compute; reflexivity). assert (Sd : Alike soon_ended) by (intros []; sound3). assert (E : soon_ended = before_ ++ CDone (rd false) 0 :: [dec_h 0; CX (XReset AtServer 0)]) by reflexivity. assert (N : ~ In (CEnd AtClient 0) before_) by no_in.
  split; [exact R|]. split; [exact Sd|]. split; [|split].
  - intros C. assert (D : Decodes AtClient 0 (xs soon_ended) (fun j => match j with 0 => Some fs0 | _ => None end)) by (apply (one_decoded soon_ended fs0 (sec_ 0 blk_ok) None); [is_in|vm_compute; reflexivity]).
    destruct (core_unmet _ _ R Sd C false 0 before_ _ _ 0 5 eq_refl E N D ltac:(vm_compute; now left)) as (_ & Ng). apply Ng. split; [no_in|is_in].
  - intros m. apply not_said; [undecoded|vm_compute; reflexivity].
  - intros J. exact (N (proj1 (J false 0 _ _ eq_refl E))).
Qed.
Definition unread_end : list cev := before_ ++ [CDone AtClient 0; fin_ 0].
Theorem never_decoded : CRun unread_end (state_ unread_end) /\ Alike unread_end /\ Core (Conn3 unread_end) /\ (forall m, ~ Late_says false 0 before_ unread_end m) /\ ~ Justified3 unread_end /\ Wrong_done false 0 before_.
Proof.
  assert (R : CRun unread_end (state_ unread_end)) by (apply goes_; vm_compute; reflexivity). assert (Sd : Alike unread_end) by (intros []; sound3). assert (E : unread_end = before_ ++ CDone (rd false) 0 :: [fin_ 0]) by reflexivity. assert (N : ~ In (CEnd AtClient 0) before_) by no_in.
  assert (L : forall m, ~ Late_says false 0 before_ unread_end m).
  { intros m (d & D & I). replace (heard (rd false) 0 (xs before_)) with [unit0] in I by (vm_compute; reflexivity). cbn [place msgs spans3] in I. rewrite (none_decoded unread_end d ltac:(undecoded) D 0) in I. exact I. }
  split; [exact R|]. split; [exact Sd|]. split; [|split; [exact L|split; [intros J; exact (N (proj1 (J false 0 _ _ eq_refl E)))|no_in]]]. apply (core3_is _ _ R Sd); [apply in_turn; vm_compute; reflexivity|]. intros up i t1 t2 d f z Rq E1 Nc D I. exfalso.
  assert (Q : t1 = before_ /\ up = false /\ i = 0).
  { assert (G : forall l t0 who j t3, l = t0 ++ CDone who j :: t3 -> forall l0, promptb l0 l = true -> In (CEnd who j) (l0 ++ t0)) by (intros l t0 who j t3 -> l0 H; revert l0 H; induction t0 as [|e t0 IH]; intros l0 H; cbn [app promptb] in H; apply andb_true_iff in H as [H1 H2]; [rewrite app_nil_r; apply existsb_exists in H1 as ([x|w k|w k] & I1 & K); try discriminate K; apply andb_true_iff in K as [K1 K2]; apply same_side_iff in K1 as ->; apply Nat.eqb_eq in K2 as ->; exact I1|specialize (IH _ H2); apply in_or_app; cbn in IH; destruct IH as [->|I1]; [right; now left|apply in_app_or in I1 as [I1|I1]; [now left|right; now right]]]).
    pose proof E1 as E2. unfold unread_end in E2. apply app_eq_app in E2 as (x & [[A B]|[A B]]); destruct x as [|e x].
    - rewrite app_nil_r in A. injection B as B B1 _. destruct up; [discriminate B|auto].
    - exfalso. injection B as <- B. apply Nc. exact (G _ _ _ _ _ A [] ltac:(vm_compute; reflexivity)).
    - rewrite app_nil_r in A. injection B as B B1 _. destruct up; [discriminate B|auto].
    - injection B as <- B. destruct x as [|e x]; [discriminate B|]. injection B as <- B. destruct x; discriminate B. }
  destruct Q as (-> & -> & ->). apply (L (f, z, true, true)). exists d. split; [exact D|exact I].
Qed.

(** ** Not yet decoded, not yet known *)
(** The same view, and a sender that meant an interim response. *)
Definition meant_other : list cev := asks3 ++ [CX (XSay AtServer 0 head_t (UFrame (FHeaders blk_ok)) (Some hints)); fin_ 0; come 0 5; get_h 0; CEnd AtClient 0].
Theorem undecoded_open : Supports (fun _ => True) AtClient (View AtClient learnt) (All_read AtClient 0) /\ ~ Supports Alike AtClient (View AtClient learnt) (There false 0 0 5).
Proof.
  split; [apply (supports_end learnt (state_ learnt) AtClient 0 (goes_ learnt ltac:(vm_compute; reflexivity))); is_in|]. intros [_ H]. destruct (H meant_other) as [_ I]; [split; [eexists; apply (goes_ meant_other); vm_compute; reflexivity|vm_compute; reflexivity]|intros []; sound3|].
  vm_compute in I. destruct I as [I|[]]. discriminate I.
Qed.
