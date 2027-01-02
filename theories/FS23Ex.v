(** * FS-VI-C, FS127 (file FS23Ex): the executions of before, and what is
      new, in the formal candidate of SD 2.3

    - [bare3_ok]: no message on a stream of the server's own, computed;
    - [nine_covered]: for each of the nine pairs, the executions of
      [TRLinkNine] as they are in SD 2.3: each is covered, with the verdict
      of SD 2.2.  So [Sd23_safe] has an execution for each pair, and so has
      [Sd23_viol], over the very same connections;
    - [carried23]: every HTTP/1.1 connection, with an intermediary on either
      side of it and any version on the other: the three states are those of
      [FSCandState], so what was found of HTTP/1.1 is so here;
    - [boundary3]: the four of [FSFinalEx] where SD 2.2 is not SD 2.1, over
      HTTP/3: what is there but not begun;
    - [clash_case], [swapped_case], [proper_case]: HTTP/2 by numbers: one
      that the record does not settle, one that is a desync whatever they
      mean, and one that is neither;
    - [fields_case], [forked_case]: HTTP/3, one Push ID promised for two
      requests, and one on two push streams;
    - [trust_case]: of the two, which may be relied on ([FS23Trust]);
    - [missing_case]: one promise, and two, with the fields on record and
      without: the same verdict, and only the first may be relied on;
    - [outside]: an intermediary with a pushed response to its client and no
      desync: it has a verdict as an execution, and is not [Sd23_safe].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFXH3Free HFXH3Units HFXH3End HFXBackH3 TRConn3 TRDesyncPair HFServerConn HFClientConn HFConn HFMultiEx HFExpectConnEx HFXRun HFXInst HFXPairEx QARead QABound HFH2Control HFXH2Unit HFXH2Free TRHop TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRSides TRTalk TRLink TRLinks TRLinkEx TRLinkNine FSEnd FSEnd21 FSCandSide FSCandState FSJoin FSJoinState FSJoinEx FSJoinGap FSJoinGap FSH3Side FSFinal FSFinalNine FSFinalEx FSFinalHist FSH3Push FSH3Push23 FSH3PushOld FS23H2 FS23H2Old FS23Read FS23Narrow FS23Kept FS23Nine FS23Fields FS23Trust.
From FvHttp Require TRMade1 TRMade2 TRMade3 HSH3Core FSPush23 FSPush23Ex SKH2PushEx TRMade2Ex FSPush23Use SKH2PushDuty FSH3PushConf FSH3PushMsg FSH3PushCheck FSH3Push23Ex FSH3Local FSH3Conf HFXH2PairEx TRVia3Ex HFQpackDecode HFH3Transport FSH3Done FSThree22.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation E_ := (engine_of (QARead.std px) cl2 px).
Local Abbreviation E23 := (engine23_of (QARead.std px) cl2 px).
Local Abbreviation So := (QABound.solid_std px).
Local Abbreviation law := (lawful_of (QARead.std px) cl2 px So).
Local Abbreviation lift_ vd vu := (lift23 (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation Viol_ vd vu := (Sd23_viol (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation Open_ vd vu := (Sd23_open (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation Safe_ vd vu := (Sd23_safe (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation Quiet_ vd vu := (Sd23_quiet (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation Cov_ vd vu := (Covered (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation Keeps_ vd vu := (Keeps (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).

(** ** Computed *)
Definition bareb (c : list cev) : bool := forallb (fun e => match e with CX (XSay _ i _ u _) | CX (XRead _ i _ u) => negb (own_uni i && of_message u) | _ => true end) c.
Theorem bare3_ok c : bareb c = true -> Bare_uni c.
Proof.
  intros H w i x u O I. unfold bareb in H. rewrite forallb_forall in H. destruct (of_message u) eqn:M; [exfalso|reflexivity]. destruct I as [I|I].
  - apply FSH3Conf.said_in in I as (fs & I). apply FSH3Stage.cx_in_xs in I. specialize (H _ I). cbn -[own_uni of_message] in H. now rewrite O, M in H.
  - apply FSH3Conf.heard_in in I. apply FSH3Stage.cx_in_xs in I. specialize (H _ I). cbn -[own_uni of_message] in H. now rewrite O, M in H.
Qed.
Definition promisesb (c : list cev) : bool := existsb (fun e => match e with CX (XSay AtServer _ _ (UFrame (FPromise _ _)) _) => true | _ => false end) c.
Lemma unpromised_ok c : promisesb c = false -> forall q, ~ Promised q c.
Proof.
  intros H q (i & txt & blk & fs & I). assert (Y : promisesb c = true) by (apply existsb_exists; eexists; split; [exact I|reflexivity]). rewrite Y in H. discriminate H.
Qed.

(** ** The seven, for each pair *)
Lemma sample_keeps v w : Of_sample v (sample_of v) w -> Keeps_of (QARead.std px) cl2 px v w.
Proof.
  destruct v; [intros _; exact I|intros _; exact I|]. intros H. cbn [Keeps_of]. unfold Bare3. destruct H as [->|H]; [now apply bare3_ok|].
  assert (Q : TRMade3.conn w = HSH3Core.mix_c) by (destruct H as [->|[->| ->]]; vm_compute; reflexivity). rewrite Q. apply bare3_ok. vm_compute. reflexivity.
Qed.
Lemma given_none c : SKH2PushDuty.prows 0 (isaid Server c) = [] -> forall q, ~ FSPush23.Given c q.
Proof. intros H q (i & a & z & P). unfold SKH2PushDuty.promise_at in P. rewrite H in P. destruct P. Qed.
Lemma up_bare w : (forall q, ~ FSPush23.Given (TRMade2.conn w) q) -> Bare2 (up2 w).
Proof.
  intros H. split; [now rewrite up_conn|]. split; [intros q I|intros p q I]; apply in_map_iff in I as (e & E & _); destruct e as [[n|]|k e|e|p' n]; discriminate E.
Qed.
Lemma new_bare w : (forall q, ~ Promised q (TRMade3.conn w)) -> Bare3 w -> Bare3p (new w).
Proof.
  intros H B. split; [now rewrite new_conn|]. split; [now rewrite new_conn|]. split; [apply new_told|]. split; [intros q I|intros i p q I]; apply in_map_iff in I as (e & E & _); destruct e as [[[n|]|k e|e]|i' p' n]; discriminate E.
Qed.
Lemma sample_plain v w : Of_sample v (sample_of v) w -> Plain_of (QARead.std px) cl2 px v (into (QARead.std px) cl2 px v w).
Proof.
  intros H. pose proof (sample_keeps _ _ H) as K. destruct v; [exact I| |].
  - apply up_bare, given_none. destruct H as [->|[->|[->| ->]]]; vm_compute; reflexivity.
  - apply new_bare; [|exact K]. apply unpromised_ok. destruct H as [->|H]; [reflexivity|].
    assert (Q : TRMade3.conn w = HSH3Core.mix_c) by (destruct H as [->|[->| ->]]; vm_compute; reflexivity). rewrite Q. vm_compute. reflexivity.
Qed.
Section Nine.
Variables vd vu : version.
Local Abbreviation A := (sample_of vd).
Local Abbreviation B := (sample_of vu).
Definition Same23 (t t' : list (jev (E23 vd) (E23 vu))) : Prop := dn _ _ t = dn _ _ t' /\ forall c, ups _ _ c t = ups _ _ c t'.
Lemma told_covered t up0 u : TRLinkEx.Told _ _ A B t up0 u -> u = z_use0 A \/ u = z_use1 A -> up0 = z_ask B ++ z_say B ++ [z_use0 B] \/ up0 = z_ask B ++ z_lost B ->
  JRun _ _ (lift_ vd vu t) /\ Goods _ _ (lift_ vd vu t) /\ Cov_ vd vu (lift_ vd vu t) /\ (Link_desync _ _ t <-> Viol_ vd vu (lift_ vd vu t)) /\ ~ Open_ vd vu (lift_ vd vu t).
Proof.
  intros T Hu H0. destruct (told_final _ _ _ _ _ T Hu H0) as (_ & V & Op). destruct T as (R & G & D & U & _).
  assert (Sd : Of_sample vd A (dn _ _ t)) by (rewrite D; destruct Hu as [->| ->]; [right; left|right; right; left]; reflexivity).
  assert (Su : forall c, Of_sample vu B (ups _ _ c t)) by (intros c; rewrite U; destruct c as [|[|c]]; [destruct H0 as [->| ->]; [right; left|do 3 right]; reflexivity|right; left; reflexivity|now left]).
  assert (K : Keeps_ vd vu t) by (split; [exact (sample_keeps _ _ Sd)|intros c; exact (sample_keeps _ _ (Su c))]).
  destruct (sd23_kept (QARead.std px) (QARead.std px) cl2 px cl2 px So So vd vu t R K G) as (V' & O' & _).
  split; [exact (lift_run _ _ _ _ _ _ So So vd vu t R K)|]. split; [exact (lift_goods _ _ _ _ _ _ So So vd vu t R K G)|].
  split; [split; [rewrite lift_dn; exact (sample_plain _ _ Sd)|intros c; rewrite lift_ups; exact (sample_plain _ _ (Su c))]|]. rewrite V', O'. auto.
Qed.
(** Right, an answer of its own, and one with a source that is not on
    record: covered and safe.  The wrong one, the tail, the detour and the
    lost one: covered, and a desync.  The first two over the very same
    connections. *)
Theorem nine_covered : exists right_ wrong_ tail_ own_ unknown_ detour_ lost_ : list (jev (E23 vd) (E23 vu)),
  (forall t, In t [right_; own_; unknown_] -> JRun _ _ t /\ Goods _ _ t /\ Safe_ vd vu t) /\ (forall t, In t [wrong_; tail_; detour_; lost_] -> JRun _ _ t /\ Goods _ _ t /\ Cov_ vd vu t /\ Viol_ vd vu t) /\ Same23 wrong_ right_.
Proof.
  pose proof (law vd) as La. pose proof (law vu) as Lb. pose proof (lane_dec vd) as Ld.
  destruct (right_fine _ _ La Lb A B Ld) as (T1 & O1 & N1 & _). destruct (wrong_seen _ _ La Lb A B Ld) as (T2 & O2 & D2 & _). destruct (tail_seen _ _ La Lb A B Ld) as (T3 & O3 & D3 & _).
  destruct (own_fine _ _ La Lb A B Ld) as (T4 & O4 & N4 & _). destruct (unknown_quiet _ _ La Lb A B Ld) as (T5 & N5 & _ & R5 & _). destruct (detour_seen _ _ La Lb A B Ld) as (T6 & O6 & D6 & _). destruct (lost_seen _ _ La Lb A B Ld) as (T7 & O7 & D7 & _).
  assert (Good : forall t up0 u, TRLinkEx.Told _ _ A B t up0 u -> u = z_use0 A \/ u = z_use1 A -> up0 = z_ask B ++ z_say B ++ [z_use0 B] \/ up0 = z_ask B ++ z_lost B -> ~ Link_desync _ _ t -> JRun _ _ (lift_ vd vu t) /\ Goods _ _ (lift_ vd vu t) /\ Safe_ vd vu (lift_ vd vu t)).
  { intros t up0 u T Hu H0 N. destruct (told_covered _ _ _ T Hu H0) as (R & G & C & V & O). split; [exact R|]. split; [exact G|]. split; [exact C|]. split; [intros X; exact (N (proj2 V X))|exact O]. }
  assert (Bad : forall t up0 u, TRLinkEx.Told _ _ A B t up0 u -> u = z_use0 A \/ u = z_use1 A -> up0 = z_ask B ++ z_say B ++ [z_use0 B] \/ up0 = z_ask B ++ z_lost B -> Link_desync _ _ t -> JRun _ _ (lift_ vd vu t) /\ Goods _ _ (lift_ vd vu t) /\ Cov_ vd vu (lift_ vd vu t) /\ Viol_ vd vu (lift_ vd vu t)).
  { intros t up0 u T Hu H0 N. destruct (told_covered _ _ _ T Hu H0) as (R & G & C & V & O). split; [exact R|]. split; [exact G|]. split; [exact C|exact (proj1 V N)]. }
  pose proof (Good _ _ _ T1 (or_introl eq_refl) (or_introl eq_refl) N1) as P1. pose proof (Bad _ _ _ T2 (or_introl eq_refl) (or_introl eq_refl) D2) as P2. pose proof (Bad _ _ _ T3 (or_introl eq_refl) (or_introl eq_refl) D3) as P3.
  pose proof (Good _ _ _ T4 (or_introl eq_refl) (or_introl eq_refl) N4) as P4. pose proof (Good _ _ _ T5 (or_introl eq_refl) (or_introl eq_refl) N5) as P5. pose proof (Bad _ _ _ T6 (or_intror eq_refl) (or_introl eq_refl) D6) as P6. pose proof (Bad _ _ _ T7 (or_introl eq_refl) (or_intror eq_refl) D7) as P7.
  do 7 eexists. split; [intros t [<-|[<-|[<-|[]]]]; [exact P1|exact P4|exact P5]|]. split; [intros t [<-|[<-|[<-|[<-|[]]]]]; [exact P2|exact P3|exact P6|exact P7]|].
  destruct T1 as (_ & _ & E & F & _), T2 as (_ & _ & E' & F' & _). split; [rewrite !lift_dn, E, E'; reflexivity|intros c; rewrite !lift_ups, F, F'; reflexivity].
Qed.
End Nine.

(** ** Every HTTP/1.1 connection of before *)
Section Carry.
Variables (r : rule) (c : ccfg) (s : scfg).
Hypothesis Sr : Solid r.
Lemma keeps_nil v r' c' s' : Keeps_of r' c' s' v [].
Proof. destruct v; [exact I|exact I|]. now apply bare3_ok. Qed.
Theorem carried23 e : (exists b, TRMade1.RRun r c s e b) -> forall v,
  (exists t : list (jev (engine23_of r c s Http1) (E23 v)), dn _ _ t = e /\ (forall k, ups _ _ k t = []) /\ JRun _ _ t /\ Goods _ _ t /\
     (Sd23_viol r (QARead.std px) c s cl2 px Http1 v t <-> Viol r c s e) /\ (Sd23_pending r (QARead.std px) c s cl2 px Http1 v t <-> Pending r c s e) /\ (Sd23_quiet r (QARead.std px) c s cl2 px Http1 v t <-> Safe r c s e)) /\
  (exists t : list (jev (E23 v) (engine23_of r c s Http1)), dn _ _ t = [] /\ (forall k, ups _ _ k t = match k with 0 => e | _ => [] end) /\ JRun _ _ t /\ Goods _ _ t /\
     (Sd23_viol (QARead.std px) r cl2 px c s v Http1 t <-> Viol r c s e) /\ (Sd23_pending (QARead.std px) r cl2 px c s v Http1 t <-> Pending r c s e) /\ (Sd23_quiet (QARead.std px) r cl2 px c s v Http1 t <-> Safe r c s e)).
Proof.
  intros Re v. destruct (carried_final r c s Sr e Re v) as [(t & D & U & R & G & _ & _ & V & P & S) (t' & D' & U' & R' & G' & _ & _ & V' & P' & S')]. split.
  - assert (K : Keeps r (QARead.std px) c s cl2 px Http1 v t) by (split; [exact I|intros k; rewrite U; apply keeps_nil]). destruct (sd23_kept r (QARead.std px) c s cl2 px Sr So Http1 v t R K G) as (V1 & _ & P1 & S1).
    exists (lift23 r (QARead.std px) c s cl2 px Http1 v t). split; [rewrite lift_dn, D; apply map_id|]. split; [intros k; rewrite lift_ups, U; reflexivity|]. split; [exact (lift_run _ _ _ _ _ _ Sr So _ _ t R K)|]. split; [exact (lift_goods _ _ _ _ _ _ Sr So _ _ t R K G)|]. rewrite V1, P1, S1. auto.
  - assert (K : Keeps (QARead.std px) r cl2 px c s v Http1 t') by (split; [rewrite D'; apply keeps_nil|intros k; exact I]). destruct (sd23_kept (QARead.std px) r cl2 px c s So Sr v Http1 t' R' K G') as (V1 & _ & P1 & S1).
    exists (lift23 (QARead.std px) r cl2 px c s v Http1 t'). split; [rewrite lift_dn, D'; reflexivity|]. split; [intros k; rewrite lift_ups, U'; destruct k; [apply map_id|reflexivity]|]. split; [exact (lift_run _ _ _ _ _ _ So Sr _ _ t' R' K)|]. split; [exact (lift_goods _ _ _ _ _ _ So Sr _ _ t' R' K G')|]. rewrite V1, P1, S1. auto.
Qed.
End Carry.

(** ** Where SD 2.2 is not SD 2.1, over HTTP/3 *)
Theorem boundary3 : (Desync_on (side3 gap_) /\ ~ Viol23 (new gap_)) /\ (Viol23 (new crossed3) /\ Viol23 (new before3) /\ Viol23 (new unnamed3)).
Proof.
  assert (K : forall t, TRMade3.conn t = TRMade3.conn t -> bareb (TRMade3.conn t) = true -> g_run engine3 t -> Good3 (TRMade3.conn t) -> (Viol23 (new t) <-> Desync_on (side3o t))) by (intros t _ B (s & R) G; exact (old_viol _ _ R (bare3_ok _ B) G)).
  destruct gap_fixed as (R & G & D & N & _). split; [split; [exact D|]; rewrite (K gap_ eq_refl ltac:(vm_compute; reflexivity) R G); exact N|].
  destruct crossed_seen as ((R1 & G1 & _ & _ & _ & D1 & _) & _), before_seen as ((R2 & G2 & _ & _ & _ & D2 & _) & _), unnamed_seen as (R3 & G3 & _ & _ & _ & D3 & _).
  split; [|split]; [rewrite (K crossed3 eq_refl ltac:(vm_compute; reflexivity) R1 G1); exact D1|rewrite (K before3 eq_refl ltac:(vm_compute; reflexivity) R2 G2); exact D2|rewrite (K unnamed3 eq_refl ltac:(vm_compute; reflexivity) R3 G3); exact D3].
Qed.
Local Abbreviation E3 := engine3.
(** And through an intermediary. *)
Theorem relayed3 : Viol_ Http3 Http3 (lift_ Http3 Http3 soon_t) /\ ~ Viol_ Http3 Http3 (lift_ Http3 Http3 relayed) /\ Viol_ Http3 Http3 (lift_ Http3 Http3 newly_t).
Proof.
  assert (K : forall t, Keeps_ Http3 Http3 t -> JRun E3 E3 t -> Goods E3 E3 t -> (Viol_ Http3 Http3 (lift_ Http3 Http3 t) <-> Final_desync (QARead.std px) (QARead.std px) cl2 px cl2 px Http3 Http3 t)) by (intros t Kt R G; exact (proj1 (sd23_kept (QARead.std px) (QARead.std px) cl2 px cl2 px So So Http3 Http3 t R Kt G))).
  destruct soon_seen as (R1 & G1 & _ & _ & D1 & _). destruct relayed_fixed as (R2 & G2 & _ & _ & _ & _ & D2 & _). destruct newly_seen as (R3 & G3 & _ & _ & D3 & _).
  split; [|split].
  - apply (K _); [|exact R1|exact G1|exact D1]. split; [apply bare3_ok; vm_compute; reflexivity|]. intros [|c]; apply bare3_ok; [vm_compute; reflexivity|]. reflexivity.
  - rewrite K; [exact D2| |exact R2|exact G2]. split; [apply bare3_ok; vm_compute; reflexivity|]. intros [|c]; apply bare3_ok; [vm_compute; reflexivity|]. reflexivity.
  - apply (K _); [|exact R3|exact G3|exact D3]. split; [apply bare3_ok; vm_compute; reflexivity|]. intros [|c]; apply bare3_ok; [vm_compute; reflexivity|]. reflexivity.
Qed.

(** ** HTTP/2, by numbers *)
Import FSPush23Ex.
Theorem clash_case : (exists s, SKH2PushDuty.PRun clash_ s) /\ ~ Certain clash_ /\ Unclear clash_ /\ (exists h, Sound_reading h clash_ /\ Desync_on (side2p h)) /\ (exists h, Sound_reading h clash_ /\ ~ Desync_on (side2p h)).
Proof.
  destruct clash_there as ((s & R) & _ & _ & _ & V & N). pose proof (SKH2PushDuty.prun_wide _ _ R) as P. assert (Nc : ~ Certain clash_) by (intros C; exact (N (use_less _ _ P C))).
  assert (U : Unclear clash_) by (destruct (clash_unclear _ _ R V) as [C|U]; [destruct (Nc C)|exact U]). split; [now exists s|]. split; [exact Nc|]. split; [exact U|]. split; [exact (proj1 (unclear_is _ _ P Nc) U)|].
  destruct (best_sound _ _ P Nc) as (h & S & _ & _ & Q). now exists h.
Qed.
Lemma first_make t n l : TRMade2.makes t = Some n :: l -> exists t0, TRMade2.Made t 0 (Some n) t0.
Proof.
  induction t as [|e t IH]; intros E; [discriminate E|]. destruct e as [src|k e|e|p m]; [injection E as -> _; exists [], t; split; reflexivity|..]; (destruct (IH E) as (t0 & t3 & -> & L); eexists (_ :: t0), t3; split; [reflexivity|exact L]).
Qed.
Local Abbreviation v2 := (fun _ : endpoint => FSH2Local.LShould).
Local Abbreviation r2 := (fun _ : endpoint => FSH2Local.Lit).
Theorem swapped_case : (exists s, SKH2PushDuty.PRun swapped_ s) /\ Certain swapped_ /\ forall h, Reading h swapped_ -> Desync_on (side2p h).
Proof.
  destruct (told_apart FSH2Push.ByPromise v2 r2) as ((((s & R) & _) & _) & _). split; [now exists s|].
  assert (C : Certain swapped_).
  { right. right. destruct (first_make swapped_ 1 (tl (TRMade2.makes swapped_)) ltac:(vm_compute; reflexivity)) as (t0 & M). refine (other_number swapped_ 43 2 1 0 t0 _ _ M _); [apply SKH2PushEx.takes_ok; vm_compute; reflexivity|exists 1; apply (TRMade2Ex.owner_ok 43 0 1 swapped_ []); vm_compute; reflexivity|discriminate]. }
  split; [exact C|]. exact (proj1 (certain_is _ _ R) C).
Qed.
Theorem proper_case : (exists s, SKH2PushDuty.PRun proper_ s) /\ ~ Certain proper_ /\ ~ Unclear proper_ /\ forall h, Sound_reading h proper_ -> ~ Desync_on (side2p h).
Proof.
  destruct (told_apart FSH2Push.ByPromise v2 r2) as (_ & (((s & R) & C) & _) & _ & _ & _ & _ & (N & _)). assert (Nc : ~ Certain proper_) by (intros X; exact (N (use_less _ _ R X))). pose proof (conf_clear _ _ _ _ _ C) as Nu.
  split; [now exists s|]. split; [exact Nc|]. split; [exact Nu|]. intros h S D. exact (Nc (proj1 (proj2 (clear_one _ _ S Nu)) D)).
Qed.

(** ** HTTP/3: one Push ID, two requests, or two streams *)
Import FSH3Push23Ex FSH3PushCheck.
Local Abbreviation fields2 := HFXH2PairEx.fields2.
(** Push ID 0 is promised for "/b", and then for "/a" ([other_]), and the
    response is used after that ([mixed_]) or between the two ([between_]). *)
Definition blk_a : bytes := TRVia3Ex.blk_ Byte.x61.
Definition other_ : list qev := [QConn (CX (XSay AtServer 0 ([Byte.x05; Byte.x0c; Byte.x00] ++ blk_a) (UFrame (FPromise 0 blk_a)) (Some (fields2 qa))))].
Definition once_ : list qev := start_ ++ vow 0 0 Byte.x00 ++ mk (TPush 0) ++ begin_ 7 0 Byte.x00 ++ FSH3Push23Ex.answer 0 7 ++ fetch 7 0 Byte.x00.
Definition mixed_ : list qev := once_ ++ other_ ++ [QTake 7 9 (TPush 0)].
Definition between_ : list qev := once_ ++ [QTake 7 9 (TPush 0)] ++ other_.
(** Two push streams for Push ID 0.  The response on the second one was made
    for [x]. *)
Definition forked_ (x : tx) : list qev := once_ ++ mk x ++ begin_ 11 0 Byte.x00 ++ FSH3Push23Ex.answer 1 11 ++ fetch 11 0 Byte.x00 ++ [QTake 7 9 (TPush 0); QTake 11 9 (TPush 0)].
Lemma four_run : Forall (fun t => exists s, QRun t s) [mixed_; between_; forked_ (TReq 0); forked_ (TPush 0)].
Proof. repeat constructor; apply goes_qrun; vm_compute; reflexivity. Qed.
Lemma apart_ : Some (fields2 qb) <> Some (fields2 qa). Proof. vm_compute. intros E. discriminate E. Qed.
(** At the use in [mixed_] the record does not say which of the two is
    meant; in [between_] there was one, and what came later is not asked. *)
Theorem fields_case : Use3 mixed_ (once_ ++ other_) 7 9 0 0 /\ Unlike (Said3 (FSH3Push.conn (once_ ++ other_))) 0 /\ ~ AstrayQ RUse mixed_ /\
  Use3 between_ once_ 7 9 0 0 /\ Alike (Said3 (FSH3Push.conn once_)) 0 /\ Unlike (Said3 (FSH3Push.conn between_)) 0 /\ ~ AstrayQ RUse between_.
Proof.
  assert (B : In (CX (XSay AtServer 0 (vow_t Byte.x00) (UFrame (FPromise 0 blk_b)) (Some (fields2 qb)))) (FSH3Push.conn once_)) by (vm_compute; auto 60).
  assert (A : forall a b, In (CX (XSay AtServer 0 ([Byte.x05; Byte.x0c; Byte.x00] ++ blk_a) (UFrame (FPromise 0 blk_a)) (Some (fields2 qa)))) (FSH3Push.conn (a ++ other_ ++ b))).
  { intros a b. rewrite !FSH3Push.conn_app. apply in_or_app. right. apply in_or_app. left. now left. }
  split; [exists []; split; [unfold mixed_; now rewrite <- app_assoc|apply owner_is; vm_compute; reflexivity]|].
  split; [exists (Some (fields2 qb)), (Some (fields2 qa)); split; [exists 0, (vow_t Byte.x00), blk_b; rewrite FSH3Push.conn_app; apply in_or_app; left; exact B|split; [exists 0, ([Byte.x05; Byte.x0c; Byte.x00] ++ blk_a), blk_a; specialize (A once_ []); rewrite app_nil_r in A; exact A|exact apart_]]|].
  split; [apply astray_not; vm_compute; reflexivity|].
  split; [exists other_; split; [reflexivity|apply owner_is; vm_compute; reflexivity]|].
  split.
  - assert (F : forall f, Said3 (FSH3Push.conn once_) 0 f -> f = Some (fields2 qb)).
    { intros f (i & txt & blk & I). clear B A. vm_compute in I. repeat (destruct I as [I|I]; [first [discriminate I|injection I as _ _ _ <-; vm_compute; reflexivity]|]). destruct I. }
    intros f f' X Y. now rewrite (F _ X), (F _ Y).
  - split; [|apply astray_not; vm_compute; reflexivity]. exists (Some (fields2 qb)), (Some (fields2 qa)). split; [|split; [|exact apart_]].
    + exists 0, (vow_t Byte.x00), blk_b. unfold between_. rewrite FSH3Push.conn_app. apply in_or_app. left. exact B.
    + exists 0, ([Byte.x05; Byte.x0c; Byte.x00] ++ blk_a), blk_a. specialize (A (once_ ++ [QTake 7 9 (TPush 0)]) []). rewrite app_nil_r, <- app_assoc in A. exact A.
Qed.
(** So the first has no wrong source and may not be relied on; the second may. *)
Theorem trust_case : ~ Clear3 mixed_ /\ Clear3 between_.
Proof.
  assert (B : Said3 (FSH3Push.conn once_) 0 (Some (fields2 qb))) by (exists 0, (vow_t Byte.x00), blk_b; vm_compute; auto 60). destruct fields_case as (U & (f & f' & X & Y & D) & _ & _ & A & _). split; [intros C; exact (D (known_alike _ _ (C _ _ _ _ _ U) f f' X Y))|].
  intros a i p k q (b & E & _). assert (H : a = once_ /\ q = 0).
  { assert (N : forall i p x, ~ In (QTake i p x) once_) by (intros i0 p0 x I; vm_compute in I; repeat (destruct I as [I|I]; [discriminate I|]); destruct I).
    unfold between_ in E. revert N E. generalize once_ as w. induction a as [|e a IH]; intros w N E.
    - destruct w as [|e w]; [injection E as _ _ <- _; auto|]. injection E as -> _. destruct (N i p (TPush q)). now left.
    - destruct w as [|e' w]; [injection E as _ E; symmetry in E; destruct a as [|? a]; [discriminate E|injection E as _ E; destruct a; discriminate E]|].
      injection E as -> E. destruct (IH w ltac:(intros i0 p0 x I; apply (N i0 p0 x); now right) E) as [-> ->]. auto. }
  destruct H as [-> ->]. exists (fields2 qb). split; [exact B|]. intros g Z. exact (A _ _ Z B).
Qed.
(** *** Promises whose fields are not on record (FS-F39) *)
(** [dim t]: [t], with no fields on record for any promise.  The octets, the
    frames, the sources and the uses are the same.  It is an execution too, so
    nothing in an execution excludes it. *)
Definition dimc (e : cev) : cev := match e with CX (XSay w i txt (UFrame (FPromise q blk)) _) => CX (XSay w i txt (UFrame (FPromise q blk)) None) | e => e end.
Definition dim1 (e : qev) : qev := match e with QPut k e => QPut k (dimc e) | QConn e => QConn (dimc e) | e => e end.
Definition dim (t : list qev) : list qev := map dim1 t.
Lemma dim_wc t : wc (dim t) = map dimc (wc t).
Proof.
  unfold dim. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite map_app, !wc_app, map_app, IH. f_equal. clear. destruct e as [src|k e|e|j op|i p n]; try reflexivity;
    (destruct e as [[w i txt u fs| | | | | | | |]| |]; try reflexivity; destruct u as [|f| |]; try reflexivity; destruct f; reflexivity).
Qed.
Lemma dim_sound w c : TRConn3.Sound3 w (xs c) -> TRConn3.Sound3 w (xs (map dimc c)).
Proof.
  assert (S : forall w i c, said w i (xs (map dimc c)) = said w i (xs c)).
  { intros w0 i c0. induction c0 as [|e l IH]; [reflexivity|]. change (map dimc (e :: l)) with ([dimc e] ++ map dimc l). change (e :: l) with ([e] ++ l). rewrite !xs_app, !said_app, IH. f_equal. destruct e as [[w1 j txt u fs| | | | | | | |]| |]; try reflexivity. destruct u as [|f| |]; try reflexivity. destruct f; reflexivity. }
  assert (H : forall w i c, heard w i (xs (map dimc c)) = heard w i (xs c)).
  { intros w0 i c0. induction c0 as [|e l IH]; [reflexivity|]. change (map dimc (e :: l)) with ([dimc e] ++ map dimc l). change (e :: l) with ([e] ++ l). rewrite !xs_app, !heard_app, IH. f_equal. destruct e as [[w1 j txt u fs| | | | | | | |]| |]; try reflexivity. destruct u as [|f| |]; try reflexivity. destruct f; reflexivity. }
  assert (N : forall w i c k txt blk fs, nth_error (sayings w i (xs c)) k = Some (txt, UFrame (FHeaders blk), fs) -> nth_error (sayings w i (xs (map dimc c))) k = Some (txt, UFrame (FHeaders blk), fs)).
  { intros w0 i c0. induction c0 as [|e l IH]; intros k txt blk fs E; [exact E|]. destruct e as [[w1 j txt1 u fs1| | | | | | | |]| |]; try (exact (IH _ _ _ _ E)).
    assert (Q : exists fs2, xs (map dimc (CX (XSay w1 j txt1 u fs1) :: l)) = XSay w1 j txt1 u fs2 :: xs (map dimc l) /\ forall b, u = UFrame (FHeaders b) -> fs2 = fs1) by (destruct u as [|f| |]; [eexists; split; [reflexivity|reflexivity]| |eexists; split; [reflexivity|reflexivity]|eexists; split; [reflexivity|reflexivity]]; destruct f; (eexists; split; [reflexivity|]; intros b X; first [discriminate X|reflexivity])).
    destruct Q as (fs2 & -> & Q). change (nth_error ((if same_side w1 w0 && (j =? i) then [(txt1, u, fs1)] else []) ++ sayings w0 i (xs l)) k = Some (txt, UFrame (FHeaders blk), fs)) in E. change (nth_error ((if same_side w1 w0 && (j =? i) then [(txt1, u, fs2)] else []) ++ sayings w0 i (xs (map dimc l))) k = Some (txt, UFrame (FHeaders blk), fs)). destruct (same_side w1 w0 && (j =? i)); [|exact (IH _ _ _ _ E)]. destruct k as [|k]; [|exact (IH _ _ _ _ E)]. cbn in E |- *. injection E as -> -> ->. now rewrite (Q _ eq_refl). }
  assert (D : forall c w0 op j, In (XDec w0 op j) (xs (map dimc c)) -> In (XDec w0 op j) (xs c)).
  { intros c0 w0 op j. induction c0 as [|e l IH]; intros I; [exact I|]. change (map dimc (e :: l)) with ([dimc e] ++ map dimc l) in I. change (e :: l) with ([e] ++ l). rewrite xs_app in I |- *. apply in_or_app. apply in_app_or in I as [I|I]; [left|right; exact (IH I)]. destruct e as [[w1 j1 txt1 u fs1| | | | | | | |]| |]; try exact I. destruct u as [|f| |]; try exact I. destruct f; try exact I. destruct I as [I|[]]. discriminate I. }
  intros [[A B] C]. split; [split|].
  - intros i. rewrite S, H. apply A.
  - intros t1 t2 s fs f j E. assert (I : In (XDec (HFH3Transport.opposite w) (HFQpackDecode.Deliver s fs f) j) (xs c)) by (apply D; rewrite E; apply in_elt). apply in_split in I as (a & b & I). destruct (B _ _ _ _ _ _ I) as (txt & blk & X). exists txt, blk. now apply N.
  - intros i x I. rewrite S in I. exact (C i x I).
Qed.
(** Of a conforming execution the verdict stays what it was. *)
Local Abbreviation v0 := (fun _ : HFH3Control.side => FSH3Local.LMust).
Lemma dim_safe t : In t these -> goes_q (dim t) = true -> astrayb RUse (dim t) = false -> forallb (fun x => match x with CDone _ _ => false | _ => true end) (FSH3Push.conn (dim t)) = true -> g_good engine3p (dim t) /\ Safe23 (dim t).
Proof.
  intros I G A N. pose proof (these_linked FSH3PushConf.AnyOrder v0 FSH3Local.ByteG t I) as L. destruct L as ((s & R) & C & Lb & _). apply goes_qrun in G as (s' & R'). apply no_done3 in N.
  assert (Sd : forall w, TRConn3.Sound3 w (xs (wc (dim t)))) by (intros w; rewrite dim_wc; apply dim_sound; exact (FSH3PushMsg.wc_sound _ _ _ _ _ _ _ R C Lb w)).
  pose proof (proj2 (FSH3PushMsg.read_out_wc (dim t)) N) as O. destruct (lw_run _ _ R') as (s1 & W & _ & Rc & _). pose proof (FSThree22.out_good _ _ Rc Sd O) as Gd. split; [exact Gd|]. split.
  - intros D. destruct (proj1 (FSH3Done.unmet_exact _ _ Rc Sd) (FSH3Done.out_unmet _ _ Rc Sd O)) as (Nm & Ns & _). apply (proj1 (sound23 RUse _ _ R' Gd Sd Nm Ns)) in D. exact (astray_not _ _ A D).
  - apply (FSThree22.out_closed _ _ W); rewrite lw_conn; assumption.
Qed.
Local Abbreviation Trust_ := (Trusted_of (QARead.std px) cl2 px Http3).
(** One promise, and two of one Push ID: with the same fields on record the
    verdict may be relied on.  With none it is the same verdict, and may not:
    once missing, or twice. *)
Theorem missing_case : forall t, In t [blind_; twice_] -> (exists s, QRun t s) /\ (exists s, QRun (dim t) s) /\ Safe23 t /\ Safe23 (dim t) /\ Trust_ t /\ ~ Trust_ (dim t) /\
  exists a i p k, Use3 (dim t) a i p k 0 /\ Alike (Said3 (FSH3Push.conn a)) 0 /\ ~ Known3 (FSH3Push.conn a) 0.
Proof.
  assert (Un : forall a t, t = a ++ [QTake 7 9 (TPush 0)] -> owner t 7 9 = Some 0 -> Use3 t a 7 9 0 0) by (intros a t E O; exists []; split; [exact E|now apply owner_is]).
  assert (Go : forall t a, In t [blind_; twice_] -> t = a ++ [QTake 7 9 (TPush 0)] -> owner (dim t) 7 9 = Some 0 -> goes_q t = true -> goes_q (dim t) = true -> astrayb RUse t = false -> astrayb RUse (dim t) = false ->
    forallb (fun x => match x with CDone _ _ => false | _ => true end) (FSH3Push.conn (dim t)) = true -> (exists txt blk i, In (CX (XSay AtServer i txt (UFrame (FPromise 0 blk)) None)) (FSH3Push.conn (dim a))) ->
    (exists s, QRun t s) /\ (exists s, QRun (dim t) s) /\ Safe23 t /\ Safe23 (dim t) /\ Trust_ t /\ ~ Trust_ (dim t) /\ exists a i p k, Use3 (dim t) a i p k 0 /\ Alike (Said3 (FSH3Push.conn a)) 0 /\ ~ Known3 (FSH3Push.conn a) 0).
  { intros t a I E O G G' A A' N (txt & blk & i & X). assert (J : In t these) by (destruct I as [<-|[<-|[]]]; cbn [these In]; auto 20).
    pose proof (these_linked FSH3PushConf.AnyOrder v0 FSH3Local.ByteG t J) as L. pose proof (verdict_by _ _ _ _ L) as V. rewrite A in V. destruct (dim_safe t J G' A' N) as [_ V']. destruct L as (R & C & _).
    assert (U : Use3 (dim t) (dim a) 7 9 0 0) by (apply Un; [rewrite E; unfold dim; now rewrite map_app|exact O]).
    assert (K : ~ Known3 (FSH3Push.conn (dim a)) 0) by (intros (F & _ & H); discriminate (H None (ex_intro _ i (ex_intro _ txt (ex_intro _ blk X))))).
    split; [exact R|]. split; [now apply goes_qrun|]. split; [exact V|]. split; [exact V'|].
    split; [split; [exact V|]; destruct R as (s & R); exact (conf_clear3 _ _ _ _ _ _ _ R C (astray_not _ _ A))|]. split; [intros [_ H]; exact (K (H _ _ _ _ _ U))|].
    exists (dim a), 7, 9, 0. split; [exact U|]. split; [|exact K]. assert (Nn : forall f, Said3 (FSH3Push.conn (dim a)) 0 f -> f = None).
    { clear. intros f (i & txt & blk & I). unfold dim in I. induction a as [|e a IH]; [destruct I|]. change (e :: a) with ([e] ++ a) in I. rewrite map_app, FSH3Push.conn_app in I. apply in_app_or in I as [I|I]; [|exact (IH I)].
      destruct e as [src|k e|e|j op|i0 p n]; cbn in I; try (destruct I as [I|[]]; discriminate I); try contradiction I; (destruct I as [I|[]]; destruct e as [[w i1 txt1 u fs| | | | | | | |]| |]; try discriminate I; destruct u as [|f1| |]; try discriminate I; destruct f1; try discriminate I; cbn in I; now injection I). }
    intros f f' Y Y'. now rewrite (Nn _ Y), (Nn _ Y'). }
  intros t I. apply (Go t (removelast t) I); destruct I as [<-|[<-|[]]]; try (vm_compute; reflexivity); do 3 eexists; vm_compute; eauto 60.
Qed.
(** Two streams for one Push ID break the protocol.  It is a desync if one of
    them has the response to something else, and only then. *)
Theorem forked_case : (forall x, Push_lane (FSH3Push.conn (forked_ x)) 7 0 /\ Push_lane (FSH3Push.conn (forked_ x)) 11 0) /\ AstrayQ RUse (forked_ (TReq 0)) /\ ~ AstrayQ RUse (forked_ (TPush 0)).
Proof. split; [intros x; split; (split; [reflexivity|vm_compute; eauto])|]. split; [apply astrayb_is|apply astray_not]; vm_compute; reflexivity. Qed.

(** ** A pushed response through an intermediary *)
Lemma nothing23 v : g_good (E23 v) [] /\ ~ Desync_on (side23_of (QARead.std px) cl2 px v []) /\ ~ Open23_of (QARead.std px) cl2 px v [].
Proof.
  destruct (nothing_yet v) as (G & _ & _). destruct (one_same (QARead.std px) cl2 px v [] (g_here _ (law v)) (keeps_nil v _ _ _) G) as (_ & G' & V & O). split; [exact G'|]. split; [intros D; exact (nothing_final v (proj1 V D))|intros X; exact (proj2 (plain_nil v _ _ _) (proj1 O X))].
Qed.
(** Any execution of a connection to the client, and an intermediary that
    makes every response itself. *)
Theorem alone v v' w : g_run (E23 v) w -> g_good (E23 v) w -> exists t : list (jev (E23 v) (E23 v')), dn _ _ t = w /\ (forall k, ups _ _ k t = []) /\ JRun _ _ t /\ Goods _ _ t /\
  (Viol_ v v' t <-> Viol23_of (QARead.std px) cl2 px v w) /\ (Open_ v v' t <-> Open23_of (QARead.std px) cl2 px v w).
Proof.
  intros R G. pose proof (lawful23_of (QARead.std px) cl2 px So v) as L. destruct (nothing23 v') as (G0 & N0 & O0). set (t := dns (E23 v) (E23 v') (fun _ _ => Some []) w). destruct (dns_is (E23 v) (E23 v') (fun _ _ => Some []) w) as [D U].
  assert (Rt : JRun _ _ t) by (apply (dns_run _ _ L (fun _ _ => Some []) [] w (JR_here _ _)); [exact R|right; intros x p l c y p' [= <-] []]). assert (Gt : Goods _ _ t) by (split; [unfold t; now rewrite D|intros c; unfold t; now rewrite U]).
  exists t. split; [exact D|]. split; [exact U|]. split; [exact Rt|]. split; [exact Gt|]. split.
  - unfold Sd23_viol. rewrite (sd23_is (QARead.std px) (QARead.std px) cl2 px cl2 px So So v v' t Rt Gt). change (dn (E23 v) (E23 v') t) with (dn (E23 v) (E23 v') (dns (E23 v) (E23 v') (fun _ _ => Some []) w)). rewrite D. split; [|now left].
    assert (By : All_by (E23 v) (E23 v') (fun _ _ => Some []) (fun _ _ => Some ProxyOwn) t) by (intros e I; unfold t, dns in I; apply in_map_iff in I as (e0 & <- & _); reflexivity).
    intros [Y|[(k & Y)|[(x & p & q & i & k & y & p' & _ & _ & (l & Rl & I) & _)|(k & j & t1 & e & ds & t2 & E & x & p & l & y & p' & q' & _ & _ & El & I & _)]]]; [exact Y|unfold t in Y; rewrite U in Y; destruct (N0 Y)| |].
    + apply (TRLinkEx.by_rec _ _ _ _ _ _ _ _ By) in Rl. injection Rl as ->. destruct I.
    + pose proof (By (JDn _ _ e ds) ltac:(rewrite E; apply in_or_app; right; now left)) as Q. cbn in Q. subst ds. injection El as <-. destruct I.
  - unfold Sd23_open, t. rewrite D. split; [intros [Y|(k & Y)]; [exact Y|rewrite U in Y; destruct (O0 Y)]|now left].
Qed.
Theorem outside v : exists t : list (jev (E23 Http3) (E23 v)), dn _ _ t = FSH3Push23Ex.usual_ /\ JRun _ _ t /\ Goods _ _ t /\ Quiet_ Http3 v t /\ ~ Cov_ Http3 v t /\ ~ Safe_ Http3 v t.
Proof.
  assert (I : In FSH3Push23Ex.usual_ FSH3Push23Ex.these) by now left. pose proof (FSH3Push23Ex.these_linked FSH3PushConf.AnyOrder (fun _ => FSH3Local.LMust) FSH3Local.ByteG _ I) as Lk. destruct (proj1 FSH3Push23Ex.outcomes FSH3Push23Ex.usual_ ltac:(now left)) as [Nv No].
  destruct (alone Http3 v FSH3Push23Ex.usual_ (proj1 Lk) (FSH3PushMsg.push_good _ _ _ _ _ _ Lk)) as (t & D & U & R & G & V & O). exists t. split; [exact D|]. split; [exact R|]. split; [exact G|].
  assert (Nc : ~ Cov_ Http3 v t).
  { intros [C _]. rewrite D in C. destruct C as (_ & _ & _ & C & _). apply (C 0). assert (Y : existsb (fun e => match e with QMake (Some (TPush 0)) => true | _ => false end) FSH3Push23Ex.usual_ = true) by (vm_compute; reflexivity).
    apply existsb_exists in Y as (e & J & Q). destruct e as [[[|[|q]]|]|? ?|?|? ?|? ? ?]; try discriminate Q. exact J. }
  split; [split; [intros X; exact (Nv (proj1 V X))|intros X; exact (No (proj1 O X))]|]. split; [exact Nc|]. intros [C _]. exact (Nc C).
Qed.
