(** * FS-III-A, FS47, FS48: the moments apart, and a server that looks at
      what has not come

    - [moments_apart]: five connections that conform under every reading,
      each at one of the five moments and not at the next: the stream is
      open and no octet of the request has come; octets have come and no
      frame has been read; the head has been read and not decoded; it is
      decoded and the application has nothing; the application has it;
    - [answered_unapplied]: two whole responses, under the narrowest
      reading, with the application never given anything;
    - [early_pair]: two executions in which the client's requests differ,
      five octets have come that are the same in both, and the server has
      seen the same.  The server answers in both, and both conform;
    - [peeks]: the server that answers if what the client has WRITTEN, come
      or not, is the one request and not the other.  It is a server; it
      answers in one of the two and cannot in the other, so it is not
      independent ([peeks_dependent]);
    - [no_trace_property]: and there is no property of executions that the
      independent servers are those to have: each execution of [peeks] is
      one of an independent server too. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HSH3Fit HFXPairEx TRConn3 TRVia3Ex FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Early.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** FS47: no two of the moments are one *)
Lemma conns_run c s : CRun c s -> forallb (fun e => negb (carries e)) c = true -> MRun (map MConn c) s.
Proof.
  induction 1 as [|c s e s' R IH S]; intros F; [constructor|]. rewrite forallb_app in F. apply andb_true_iff in F as [F1 F2]. cbn in F2. rewrite andb_true_r in F2. apply negb_true_iff in F2. rewrite map_app. exact (MR_conn _ _ _ _ (IH F1) S F2).
Qed.
Definition of_c (c : list cev) : list sev := map SOf (map MConn c).
Lemma of_c_run c : goes_c c = true -> forallb (fun e => negb (carries e)) c = true -> SRun (of_c c) (state_ c) /\ wire (of_c c) = c.
Proof.
  intros G F. destruct (mrun_s _ _ (conns_run _ _ (goes_ _ G) F)) as [R E]. split; [exact R|]. unfold wire, of_c. rewrite E. apply under_conns.
Qed.
Definition at_open : list cev := greet ++ say_q 4 x62 qb ++ [CX (XArrive AtClient 4 13)].
Definition at_come : list cev := greet ++ say_q 0 x61 qa ++ [CX (XArrive AtClient 0 5)].
Definition at_read : list cev := greet ++ say_q 0 x61 qa ++ [CX (XArrive AtClient 0 13); CX (XRead AtServer 0 (blocks (blk_ x61)) (UFrame (FHeaders (blk_ x61))))].
Definition at_dec : list cev := greet ++ asks3.
Theorem moments_apart v r :
  (Conf v r plain at_open /\ opened 0 at_open = true /\ arrived 0 at_open = false) /\ (Conf v r plain at_come /\ arrived 0 at_come = true /\ taken_up 0 at_come = false) /\
  (Conf v r plain at_read /\ taken_up 0 at_read = true /\ decoded 0 at_read = false) /\
  (exists h s, SRun h s /\ wire h = at_dec /\ Conf v r plain at_dec /\ decoded 0 at_dec = true /\ ~ In (SApply 0) h) /\
  (exists h s, SRun h s /\ wire h = at_dec /\ In (SApply 0) h).
Proof.
  assert (Any : forall c d, fits v r c = true -> goes_c c = true -> plays (c ++ d) -> plays c).
  { intros c d _ _ P w. destruct (P w) as ((o & O) & (i & I) & N). rewrite own_app, xs_app in O, I, N. destruct (out_prefix _ _ _ _ _ _ _ _ O) as (o1 & O1), (in_prefix _ _ _ _ _ _ _ _ I) as (i1 & I1). split; [eauto|]. split; [eauto|]. unfold gives_up in *. rewrite existsb_app in N. now apply orb_false_iff in N as [N _]. }
  assert (Mk : forall c d, goes_c c = true -> plays (c ++ d) -> fits v r c = true -> Conf v r plain c) by (intros c d G P F; exact (plain_conf _ _ _ G (Any _ _ F G P) F)).
  assert (Fit : fits v r at_open = true /\ fits v r at_come = true /\ fits v r at_read = true) by (unfold fits; generalize (v AtClient); generalize (v AtServer); intros a b; destruct a, b, r; vm_compute; auto).
  destruct Fit as (F1 & F2 & F3).
  assert (D : Conf v r plain at_dec) by (pose proof (there_is v r) as C; unfold full_ in C; rewrite app_assoc in C; exact (conf_front _ _ _ _ _ C)).
  destruct (of_c_run at_dec ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as [R W].
  split; [split; [apply (Mk _ [say_h 0; fin_ 0]); [vm_compute; reflexivity|exact open_plays|exact F1]|split; vm_compute; reflexivity]|].
  split; [split; [apply (Mk _ [say_h 0; fin_ 0]); [vm_compute; reflexivity|exact come_plays|exact F2]|split; vm_compute; reflexivity]|].
  split; [split; [apply (Mk _ [say_h 0; fin_ 0]); [vm_compute; reflexivity|exact got_plays|exact F3]|split; vm_compute; reflexivity]|]. split.
  - exists (of_c at_dec), (state_ at_dec). split; [exact R|]. split; [exact W|]. split; [exact D|]. split; [vm_compute; reflexivity|]. intros I. unfold of_c in I. apply in_map_iff in I as (x & E & _). discriminate E.
  - exists (of_c at_dec ++ [SApply 0]), (state_ at_dec). split; [apply S_apply; [exact R|vm_compute; reflexivity|rewrite W; vm_compute; reflexivity]|]. split; [rewrite wire_app, W; apply app_nil_r|apply in_or_app; right; now left].
Qed.
Theorem answered_unapplied v : Conf v DecodeG plain full_ /\ exists h s, SRun h s /\ wire h = full_ /\ forall i, ~ In (SApply i) h.
Proof.
  pose proof (there_is v DecodeG) as C. split; [exact C|]. destruct C as ((s & R) & _). destruct (any_labels full_ s 1 (fun _ _ => 0) (fun _ => None) R) as (m & M & U & _); [intros; lia|intros n j E; discriminate E|].
  destruct (mrun_s _ _ M) as [S E]. exists (map SOf m), s. split; [exact S|]. split; [unfold wire; now rewrite E|]. intros i I. apply in_map_iff in I as (x & X & _). discriminate X.
Qed.

(** ** FS48: two requests, and the same octets come *)
Definition asked_ (c : byte) (q : request) : list cev := greet ++ say_q 0 c q ++ [CX (XArrive AtClient 0 5)].
Definition answer_ : list sev := [SOf (MMake (Some 0)); SOf (MPut 0 (say_h 0)); SOf (MConn (fin_ 0))].
Definition one_ := of_c (asked_ x61 qa).
Definition two_ := of_c (asked_ x62 qb).
Lemma two_plays : plays (wire (two_ ++ answer_)). Proof. ends_play. Qed.
Lemma asked_runs c q : goes_c (asked_ c q) = true -> forallb (fun e => negb (carries e)) (asked_ c q) = true -> goes_c (asked_ c q ++ [say_h 0; fin_ 0]) = true -> x_live (state_ (asked_ c q)) AtServer = true -> exists s, SRun (of_c (asked_ c q) ++ answer_) s.
Proof.
  intros G F G' L. destruct (of_c_run _ G F) as [R W]. pose proof (mstep _ _ (MMake (Some 0)) _ R (conj eq_refl (conj L (fun j (E : Some 0 = Some j) => match E in _ = y return match y with Some j => on_request j = true | None => True end with eq_refl => eq_refl end)))) as R1.
  unfold goes_c in G'. rewrite cgo_app in G'. pose proof G as G0. unfold goes_c in G0. unfold state_ in *. destruct (cgo ist0 (asked_ c q)) as [s|]; [|discriminate G0]. cbn [cgo] in G'. destruct (cok s (say_h 0)) eqn:K1; [|discriminate G']. destruct (cok _ (fin_ 0)) eqn:K2; [|discriminate G'].
  assert (M1 : 0 < len (makes (bare (of_c (asked_ c q) ++ [SOf (MMake (Some 0))])))) by (rewrite bare_app, makes_app, length_app; cbn; lia).
  pose proof (mstep _ _ (MPut 0 (say_h 0)) _ R1 (conj (cok_step _ _ K1) (conj eq_refl M1))) as R2. pose proof (mstep _ _ (MConn (fin_ 0)) _ R2 (conj (cok_step _ _ K2) eq_refl)) as R3. rewrite <- !app_assoc in R3. eexists. exact R3.
Qed.
Lemma one_runs : exists s, SRun (one_ ++ answer_) s. Proof. apply asked_runs; vm_compute; reflexivity. Qed.
Lemma two_runs : exists s, SRun (two_ ++ answer_) s. Proof. apply asked_runs; vm_compute; reflexivity. Qed.
Theorem early_pair v : (Conf v ByteG plain (wire (one_ ++ answer_)) /\ Conf v ByteG plain (wire (two_ ++ answer_))) /\ seen one_ = seen two_ /\ said AtClient 0 (xs (wire one_)) <> said AtClient 0 (xs (wire two_)) /\
  (forall i, taken_up i (wire (one_ ++ answer_)) = false) /\ forall B, Server B -> Independent B -> B one_ -> B two_ -> (B (one_ ++ answer_) <-> B (two_ ++ answer_)).
Proof.
  split; [split|split; [vm_compute; reflexivity|split; [vm_compute; discriminate|split]]].
  - replace (wire (one_ ++ answer_)) with (mark ByteG) by (vm_compute; reflexivity). apply mark_conf.
  - apply plain_conf; [vm_compute; reflexivity|exact two_plays|]. unfold fits. generalize (v AtClient); generalize (v AtServer). intros a b. destruct a, b; vm_compute; reflexivity.
  - intros i. destruct (taken_up i _) eqn:T; [|reflexivity]. apply existsb_exists in T as ([txt u] & I & Q). apply heard_in in I. vm_compute in I. repeat (destruct I as [I|I]; [first [discriminate I|injection I as <- <- <-; discriminate Q]|]). destruct I.
  - intros B Sv Id H1 H2. exact (not_come_blind B Sv Id answer_ _ _ H1 H2 ltac:(vm_compute; reflexivity) ltac:(reflexivity)).
Qed.

(** ** A server that looks *)
Definition wrote_one (c : list cev) : bool := existsb (fun e => match e with CX (XSay AtClient 0 txt _ _) => bytes_eqb txt (blocks (blk_ x61)) | _ => false end) c.
Definition peeks (h : list sev) : Prop := (exists s, SRun h s) /\ forall a src b, h = a ++ SOf (MMake src) :: b -> wrote_one (wire a) = true.
Theorem peeks_server : Server peeks.
Proof.
  split; [split; [exists ist0; constructor|intros [|? a] src b E; discriminate E]|intros h (S & _); exact S| |].
  - intros a b ((s & S) & P). split; [exact (srun_front _ _ _ S)|]. intros a0 src b0 E. apply (P a0 src (b0 ++ b)). now rewrite E, <- app_assoc.
  - intros h e s (_ & P) A S. split; [now exists s|]. intros a src b E. destruct b as [|y b _] using rev_ind; [apply app_inj_tail in E as [_ ->]; discriminate A|]. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. exact (P _ _ _ eq_refl).
Qed.
Lemma no_make c a src b : of_c c <> a ++ SOf (MMake src) :: b.
Proof. intros E. assert (I : In (SOf (MMake src)) (of_c c)) by (rewrite E; apply in_or_app; right; now left). unfold of_c in I. apply in_map_iff in I as (x & X & I). injection X as ->. apply in_map_iff in I as (y & Y & _). discriminate Y. Qed.
Theorem peeks_dependent : peeks one_ /\ peeks two_ /\ peeks (one_ ++ answer_) /\ ~ peeks (two_ ++ answer_) /\ ~ Independent peeks.
Proof.
  assert (P1 : peeks one_) by (split; [destruct one_runs as (s & R); exact (srun_front _ _ _ R)|intros a src b E; destruct (no_make _ _ _ _ E)]).
  assert (P2 : peeks two_) by (split; [destruct two_runs as (s & R); exact (srun_front _ _ _ R)|intros a src b E; destruct (no_make _ _ _ _ E)]).
  assert (P3 : peeks (one_ ++ answer_)).
  { split; [exact one_runs|]. intros a src b E. apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]).
    - destruct l as [|x l]; [rewrite app_nil_r in E1; rewrite <- E1; vm_compute; reflexivity|]. injection E2 as <- _. destruct (no_make _ _ _ _ E1).
    - rewrite E1, wire_app. unfold wrote_one. rewrite existsb_app. replace (existsb _ (wire one_)) with true by (vm_compute; reflexivity). reflexivity. }
  assert (N : ~ peeks (two_ ++ answer_)) by (intros (_ & P); specialize (P two_ (Some 0) _ eq_refl); vm_compute in P; discriminate P).
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact N|]. intros Id. apply N. apply (not_come_blind _ peeks_server Id answer_ _ _ P1 P2); [vm_compute; reflexivity|reflexivity|exact P3].
Qed.
Theorem no_trace_property : ~ exists P : list sev -> Prop, forall B, Server B -> (Independent B <-> forall h, B h -> P h).
Proof.
  intros (P & H). destruct every_run as [Sv Id]. pose proof (proj1 (H _ Sv) Id) as All. destruct peeks_dependent as (_ & _ & _ & _ & N). apply N. apply (H _ peeks_server). intros h (S & _). exact (All _ S).
Qed.
