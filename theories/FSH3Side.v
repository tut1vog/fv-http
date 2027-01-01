(** * FS-S10-D: HTTP/3 for SD 2.2: a request is there from the first frame
      on its stream (S10-D01 to S10-D05)

    SD 2.1 has a request over HTTP/3 from its first HEADERS or DATA frame
    on ([TRMade3.Begun]).  A client may write a frame of an unknown type
    first, and a response made in between was then for no request
    ([FSJoinGap.gap_there]).  Here the request is there from the first
    frame of any type ([FSJoinGap.Opened]).  The executions stay as they
    are, and so does all that is said of the two ends of a message.

    - [Arrived], [arrived_opened], [begun_opened]: what has
      arrived at the server was written, so the request is there.  Not the
      other way round: [Opened] is of what the client has done alone;
    - [Made_no]: a response made for none, or for a request that was not
      there yet, by [Opened];
    - [hello j], [wire3o], [asks3o]: the facts and the deeds have a request
      as soon as it is there.  The new fact says that what the client
      writes on the stream from octet 0 on is request [j], and no more;
    - [hello_core]: this fact is at odds with no other.  So the core of the
      wire says what it said;
    - [side3o], [fair3o], [lawful3o]: a connection as [TRRelay] and
      [TRLink] want it;
    - [exact3o]: the core of the facts holds exactly where there is no
      desync.  [desync3o]: that is [D_message], [D_state], [D_unsourced],
      as they were, or [FSJoinGap.Astray_open];
    - [split3o]: SD 2.1 has a desync exactly where this one has, or where
      an octet was used for its own request, which was there but not begun
      when the response was made ([FSJoinGap.Ahead]).  [stray3o_old]: every
      wrong source here is one there;
    - [stays3o]: a desync stays;
    - [sound3o]: with two ends that read alike it is [Astray_open];
    - [Headfirst], [headfirst_same], [headfirst_none]: with a client that
      writes a frame of a message first on each of its streams, the two
      versions have one source for every response.
    A write is one whole frame in these executions.  A client that has
    written a part of its first frame is not in them, so nothing is said of
    it.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFXH3Free HFXH3Units HFXH3End HXMade3 TRCommon TRGate TRDesync TRBreach TRUnits TRUnits3 TRSpots TRConn3 TRDesyncThree TRExact3 TRBreach3 TRMade3 TRRelay TRDesyncPair TRSides TRLink TRLinks FSJoinGap.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** The core of a connection with the source of every octet, for any that is
    [Fair]. *)
Theorem fair_core {L X} (a : side L X) : Fair a -> (Core (Spot_facts (s_facts a) (s_takes a) (s_for a) (s_none a) (s_took a) (s_unsent a)) <-> ~ Desync_on a).
Proof. intros F. refine (spots_core _ _ _ _ _ (f_in _ F) (f_plain _ F) (f_exact _ F) (f_req _ F) _ _ (f_one _ F) _). intros Nu x p n n' T T'. exact (f_once _ F Nu x p n n' T T'). Qed.

(** ** When a request is there *)
Lemma opened_dec j c : Opened j c \/ ~ Opened j c.
Proof. unfold Opened. destruct (said AtClient j (xs c)); [right; intros H; now apply H|left; discriminate]. Qed.
Lemma full_begun c j : is_req j -> full3 c true j <> [] -> Begun j c.
Proof.
  intros _ N. destruct (full3 c true j) as [|[[f z] x] l] eqn:E; [now destruct N|]. assert (I : In (f, z, x) (full3 c true j)) by (rewrite E; now left).
  apply place_at in I as (l1 & txt & u & l2 & Q & M & _). change (wr true) with AtClient in Q. exists (txt, u). split; [rewrite Q; apply in_or_app; right; now left|exact M].
Qed.

(** What has arrived was written. *)
Definition Arrived (j : nat) (s : ist) : Prop := 0 < x_come s AtClient j.
Theorem arrived_opened c s j : CRun c s -> Arrived j s -> Opened j c.
Proof.
  intros R A. pose proof (carried _ _ (crun_x _ _ R) AtClient j) as K. unfold Arrived in A. intros E. pose proof (ca_le _ _ _ _ K) as L. rewrite (ca_txt _ _ _ _ K), E in L. cbn in L. lia.
Qed.

(** ** What a response was made for *)
Definition Made_no (t : list wev) (i p : nat) : Prop := exists k src m0, Octet (inner t) i p k /\ Made (inner t) k src m0 /\ forall j, src = Some j -> ~ Opened j (under m0).
Lemma cause_open t s i p k : WRun t s -> Octet (inner t) i p k -> (exists j, Made_for Opened t i p j /\ Right_open (inner t) k j) \/ Made_no t i p.
Proof.
  intros W O. destruct (octet_made _ _ _ _ _ (wrun_m _ _ W) O) as (src & m0 & K). destruct src as [j|]; [|right; exists k, None, m0; repeat split; auto; discriminate].
  destruct (opened_dec j (under m0)) as [B|B]; [left; exists j; split; [exists k, m0; auto|exists m0; auto]|]. right. exists k, (Some j), m0. repeat split; auto. now intros j' [= <-].
Qed.
(** What was for a request is for the same one, and what is for none was. *)
Lemma for_wider t i p j : Made_for Begun t i p j -> Made_for Opened t i p j.
Proof. intros (k & m0 & O & M & B). exists k, m0. auto using begun_opened. Qed.
Lemma none_narrower t i p : Made_no t i p -> Made_none t i p.
Proof. intros (k & src & m0 & O & M & Z). exists k, src, m0. split; [exact O|]. split; [exact M|]. intros j E B. exact (Z j E (begun_opened _ _ B)). Qed.

(** ** The facts and the deeds *)
Definition hello (j : nat) : @claim nat line3 := Claim (Some j) (j, true) 0 1 Part true.
Inductive wire3o (c : list cev) : @fact nat line3 -> Prop :=
| H_wire f : Wire c f -> wire3o c f
| H_hello j : is_req j -> Opened j c -> wire3o c (Says (hello j)).
Inductive asks3o (c : list cev) : deed line3 -> Prop :=
| K_wire d : deeds3w c d -> asks3o c d
| K_asked j : is_req j -> Opened j c -> asks3o c (Asked ((j, true), 0) j).
Definition side3o (t : list wev) : side line3 nat :=
  Side _ _ (wire3o (conn t)) (asks3o (conn t)) (Takes t) (fun i p q => exists j, Made_for Opened t i p j /\ q = ((j, true), 0)) (Made_no t) (Took3 (conn t)) (Unsent3 (conn t)).
Lemma asks3o_is c q j : asks3o c (Asked q j) <-> q = ((j, true), 0) /\ is_req j /\ Opened j c.
Proof.
  split; [|intros (-> & Rq & O); now apply K_asked]. intros H. inversion H as [d D|j0 Rq O]; subst; [|auto]. apply asked3 in D as (E & Rq & N). split; [exact E|]. split; [exact Rq|]. exact (begun_opened _ _ (full_begun _ _ Rq N)).
Qed.
Lemma asks3o_else c d : (forall q j, d <> Asked q j) -> (asks3o c d <-> deeds3w c d).
Proof. intros N. split; [|apply K_wire]. intros H. inversion H; subst; [assumption|edestruct N; reflexivity]. Qed.
(** The new deeds are of no desync by themselves. *)
Lemma plain3o c d : asks3o c d -> plain d.
Proof. intros [d0 [H _]|j _ _]; [destruct d0; try exact I; destruct H|exact I]. Qed.
Lemma asks3o_desync c : Desync (asks3o c) <-> Desync (deeds3w c).
Proof.
  split; [|apply desync_more; intros d; apply K_wire]. rewrite (wire_only _ (plain3o c)).
  assert (K : forall d, asks3o c d -> match d with Asked _ _ => True | _ => deeds3w c d end) by (intros d [d0 H|j _ _]; [destruct d0; first [exact I|exact H]|exact I]).
  intros [D|(m & x & y & A & B & N)]; [left|right; right; right; exists m, x, y; split; [exact (K _ A)|split; [exact (K _ B)|exact N]]].
  destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; apply K in P, G;
    [exact (DM_inside _ _ _ _ _ _ _ _ P G M)|exact (DM_across _ _ _ _ _ _ _ _ P G M1 M2)|exact (DM_short _ _ _ _ _ _ P G M)|exact (DM_long _ _ _ _ _ _ P G M)|exact (DM_cut _ _ _ _ _ P G M)].
Qed.
(** Whatever else is said where the request is, is of it. *)
Lemma hello_core c s : CRun c s -> (Core (wire3o c) <-> Core (Wire c)).
Proof.
  intros R. split; intros C; [exact (core_less _ _ (H_wire c) C)|].
  assert (HW : forall j d, Wire c (Says d) -> Meet (hello j) d -> Agree (hello j) d /\ Agree d (hello j)).
  { intros j d H [L M]. cbn [hello c_line c_from c_to] in L, M. destruct (asks_whole _ _ _ H (eq_sym L)) as [F La]. assert (Wh : forall x, c_who d = Some x -> x = j) by (intros x X; pose proof (who_line _ _ R _ _ H X) as Y; now rewrite <- L in Y).
    unfold Agree, Within. cbn. split; (split; [intros x y X Y|split; [auto|split; [auto|split; [|]]]]).
    - injection X as <-. symmetry. now apply Wh.
    - discriminate.
    - intros _. split; [lia|discriminate].
    - injection Y as <-. now apply Wh.
    - intros _. split; [lia|discriminate].
    - discriminate. }
  constructor.
  - intros x d Hx Hd M. inversion Hx as [f A|j Rq O]; inversion Hd as [f' B|j' Rq' O']; subst.
    + exact (k_line _ C _ _ A B M).
    + refine (proj2 (HW _ _ A _)). destruct M as [L M]. cbn [hello c_from c_to] in M |- *. split; [now symmetry|cbn [hello c_from c_to]; lia].
    + exact (proj1 (HW _ _ B M)).
    + destruct M as [L _]. injection L as <-. unfold Agree, Within. cbn. repeat split; try discriminate; intros; congruence.
  - intros m q x d a b H. inversion H as [f A|]; subst. destruct A.
  - intros m q r H. inversion H as [f A|]; subst. destruct A.
  - intros m x H. inversion H as [f A|]; subst. destruct A.
  - intros m b b' H. inversion H as [f A|]; subst. destruct A.
Qed.

(** ** One connection *)
Section One.
Variables (t : list wev) (s : ist).
Hypothesis W : WRun t s.
Local Abbreviation c := (conn t).
Local Abbreviation Rc := (wrun_c _ _ W).
Lemma for_there i p j : Made_for Opened t i p j -> asks3o c (Asked ((j, true), 0) j).
Proof.
  intros (k & m0 & O & M & E). apply K_asked; [exact (named_run _ _ (wrun_m _ _ W) _ _ _ M)|]. destruct M as (m3 & Em & _). unfold conn. rewrite Em, under_app. exact (opened_stays _ _ _ E).
Qed.
Lemma stray3o : Stray_on (side3o t) <-> Astray_open t.
Proof.
  split.
  - intros (i & p & n & T & [(k & src & m0 & O & M & Z)|(q & j & (j' & (k & m0 & O & M & E) & ->) & A & N)]); exists i, p, n, k; (split; [exact T|]; split; [exact O|]); intros (m1 & M' & B); destruct (made_one _ _ _ _ _ _ M M') as [Q <-].
    + exact (Z _ Q B).
    + injection Q as ->. apply asks3o_is in A as (Q & _). injection Q as ->. now apply N.
  - intros (i & p & n & k & T & O & N). exists i, p, n. split; [exact T|]. destruct (cause_open _ _ _ _ _ W O) as [(j & F & Rj)|F]; [right|now left].
    exists ((j, true), 0), j. split; [now exists j|]. split; [exact (for_there _ _ _ F)|now intros ->].
Qed.
Lemma double_open i p k n n' : Octet (inner t) i p k -> Takes t i p n -> Takes t i p n' -> n <> n' -> Astray_open t.
Proof.
  intros O T T' N. destruct (octet_made _ _ _ _ _ (wrun_m _ _ W) O) as (src & m0 & M).
  assert (D : src = Some n \/ src <> Some n) by (destruct src as [j|]; [destruct (Nat.eq_dec j n); [left; congruence|right; congruence]|right; discriminate]).
  destruct D as [->|D]; [exists i, p, n', k|exists i, p, n, k]; (split; [assumption|]; split; [exact O|]); intros (m1 & M1 & _); destruct (made_one _ _ _ _ _ _ M M1) as [E _]; congruence.
Qed.
Hypothesis Gd : Good3 c.
Theorem fair3o : Fair (side3o t).
Proof.
  destruct Gd as (Ow & Dt & Ff). constructor; cbn [side3o s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f [g H|j _ _]; [|exact I]. destruct g; try exact I; destruct H.
  - exact (plain3o c).
  - rewrite (hello_core _ _ Rc), asks3o_desync. exact (f_exact _ (fair3 _ _ W Ff Ow Dt)).
  - intros i p q (j & F & ->). exists j. pose proof (for_there _ _ _ F) as A. split; [exact A|]. apply asks3o_is in A as (_ & Rq & O). split; [intros n H; apply asks3o_is in H as (E & _); now injection E|].
    split; [exists (hello j); split; [now apply H_hello|]; repeat split; unfold Some_unit; cbn; lia|]. intros d n H E Wh. injection E as E1 _. inversion H as [f B|j' Rq' O']; subst; [|cbn in E1, Wh; congruence].
    pose proof (who_line _ _ Rc _ _ B Wh) as El. now rewrite El, E1.
  - exact (took3_one _).
  - intros Nu i p n n' T T'. destruct (Nat.eq_dec n n') as [E|N]; [now left|right; right]. destruct (taken_put _ _ W _ _ _ Nu T) as (k & O). apply stray3o. exact (double_open _ _ _ _ _ O T T' N).
  - intros Nu i p n T. destruct (taken_put _ _ W _ _ _ Nu T) as (k & O). destruct (cause_open _ _ _ _ _ W O) as [(j & F & _)|F]; [left; exists ((j, true), 0), j; auto|now right].
  - intros i p q q' (j & (k & m0 & O & M & _) & ->) (j' & (k' & m0' & O' & M' & _) & ->). rewrite <- (octet_one _ _ _ _ _ O O') in M'. destruct (made_one _ _ _ _ _ _ M M') as [E _]. now injection E as ->.
  - intros i p q (j & (k & m0 & O & M & B) & _) (k' & src & m0' & O' & M' & Z). rewrite <- (octet_one _ _ _ _ _ O O') in M'. destruct (made_one _ _ _ _ _ _ M M') as [E <-]. exact (Z _ (eq_sym E) B).
  - intros q q' j H H'. apply asks3o_is in H as [-> _], H' as [-> _]. reflexivity.
  - intros q i j H H'. apply asks3o_is in H as [-> _], H' as [E _]. now injection E.
  - intros q j d H Hc E _. apply asks3o_is in H as [-> _]. injection E as El _. inversion Hc as [f B|j' Rq' O']; subst; [exact (proj2 (asks_whole _ _ _ B El))|reflexivity].
Qed.
(** The facts with the source of every octet, and the desync. *)
Definition Facts3o : @fact nat ((line3 + nat) + (line3 + nat)) -> Prop := Spot_facts (s_facts (side3o t)) (s_takes (side3o t)) (s_for (side3o t)) (s_none (side3o t)) (s_took (side3o t)) (s_unsent (side3o t)).
Theorem exact3o : Core Facts3o <-> ~ Desync_on (side3o t).
Proof. exact (fair_core _ fair3o). Qed.
Theorem desync3o : Desync_on (side3o t) <-> D_message (deeds3 c) \/ D_state (deeds3 c) \/ D_unsourced (Took3 c) (Unsent3 c) \/ Astray_open t.
Proof.
  rewrite (side_desync _ fair3o). unfold Acts_of. rewrite (acts_desync _ _ _ _ (plain3o c)). change (Strays (s_deeds (side3o t)) (s_takes (side3o t)) (s_for (side3o t)) (s_none (side3o t))) with (Stray_on (side3o t)). rewrite stray3o.
  change (s_deeds (side3o t)) with (asks3o c). rewrite asks3o_desync, (wire3 t). unfold Loose_on. cbn. tauto.
Qed.
(** *** Against SD 2.1 *)
Theorem split3o : Desync_on (side3 t) <-> Desync_on (side3o t) \/ Ahead t.
Proof. destruct Gd as (Ow & Dt & Ff). rewrite (desync3 _ _ W Ff Ow Dt), (desync_is _ _ W), desync3o, (astray_split _ _ W). tauto. Qed.
Corollary stray3o_old : Astray_open t -> Astray t. Proof. intros A. apply (astray_split _ _ W). now left. Qed.
Theorem sound3o : (forall w, Sound3 w (xs c)) -> Prompted c -> (Desync_on (side3o t) <-> Astray_open t).
Proof.
  intros Sd Pr. destruct Gd as (Ow & Dt & Ff). destruct (wire_out _ _ Rc Ff (wire_core _ _ Rc Sd Pr)) as [Nm Ns]. pose proof (sound_sourced _ Sd) as Nu. rewrite desync3o. tauto.
Qed.
End One.

(** ** What is there stays *)
Lemma grows3o t t' : Grows (side3o t) (side3o (t ++ t')).
Proof.
  constructor; cbn [side3o s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f [g H|j Rq O]; rewrite conn_app3; [apply H_wire; now apply wire3_more|apply H_hello; [exact Rq|now apply opened_stays]].
  - intros q j H. apply asks3o_is in H as (E & Rq & O). apply asks3o_is. rewrite conn_app3. auto using opened_stays.
  - intros i p n T. apply in_or_app. now left.
  - intros i p q (j & (k & m0 & O & M & B) & ->). exists j. split; [|reflexivity]. exists k, m0. rewrite inner_app. auto using octet_more, made_more.
  - intros i p (k & src & m0 & O & M & Z). exists k, src, m0. rewrite inner_app. auto using octet_more, made_more.
  - intros l p n. rewrite conn_app3. apply took_stays.
  - intros l p. rewrite conn_app3. apply unsent_stays.
Qed.
Lemma made3o t s x p : WRun t s -> (Is_made (side3o t) x p <-> Is_made (side3 t) x p).
Proof.
  intros W. rewrite (made3 _ _ _ _ W). split; [intros [(q & j & (k & m0 & O & _) & _)|(k & src & m0 & O & _)]; now exists k|]. intros (k & O). destruct (cause_open _ _ _ _ _ W O) as [(j & F & _)|F]; [left; exists ((j, true), 0), j; auto|now right].
Qed.
Definition engine3o : engine := Engine wev line3 nat (g_run engine3) (g_good engine3) side3o (g_came engine3) (g_base engine3) (g_conn engine3) (g_base_run engine3).
Theorem lawful3o : Lawful engine3o.
Proof.
  destruct lawful3 as [Hh Hn Hu Hf Hg Hfair Hgr Had Hmd Hk Hc Hd Hb He Hw].
  constructor; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run engine3o]; auto.
  - intros j (q & H). apply asks3o_is in H as (_ & _ & N). now apply N.
  - intros x p H. apply (Hu x p). exact (proj1 (made3o [] ist0 x p W_here) H).
  - intros t (s & R) G. exact (fair3o _ _ R G).
  - intros t t' _. apply grows3o.
  - intros t j _. unfold Is_asked. destruct (Nat.eq_dec (j mod 4) 0) as [Rq|Rq]; [|right; intros (q & H); apply asks3o_is in H as (_ & X & _); exact (Rq X)].
    destruct (opened_dec j (conn t)) as [O|O]; [left; exists ((j, true), 0); now apply K_asked|right; intros (q & H); apply asks3o_is in H as (_ & _ & X); exact (O X)].
  - intros t x p (s & R). rewrite (made3o _ _ _ _ R). exact (Hmd t x p (ex_intro _ s R)).
  - intros t x p (s & R) G Nu C. rewrite (made3o _ _ _ _ R). exact (Hk t x p (ex_intro _ s R) G Nu C).
  - intros t t' R G D. apply asks3o_desync. apply asks3o_desync in D. exact (Hd t t' R G D).
Qed.
Theorem stays3o t t' s : WRun (t ++ t') s -> Good3 (conn (t ++ t')) -> Desync_on (side3o t) -> Desync_on (side3o (t ++ t')).
Proof.
  intros R G D. pose proof (ex_intro _ s R : g_run engine3o (t ++ t')) as R1. pose proof (g_front _ lawful3o _ _ R1) as R0. pose proof (g_good_front _ lawful3o _ _ G) as G0.
  exact (side_stays _ _ (grows3o t t') (g_fair _ lawful3o _ R0 G0) (g_fair _ lawful3o _ R1 G) (g_desync_stays _ lawful3o _ _ R1 G) D).
Qed.

(** ** A client that begins each stream with a message *)
Definition Headfirst (c : list cev) : Prop := forall j x l, is_req j -> said AtClient j (xs c) = x :: l -> of_message (snd x) = true.
Lemma headfirst_begun c c' j : Headfirst (c ++ c') -> is_req j -> Opened j c -> Begun j c.
Proof.
  intros H Rq O. unfold Opened in O. destruct (said AtClient j (xs c)) as [|x l] eqn:E; [now destruct O|]. exists x. split; [rewrite E; now left|]. apply (H j x (l ++ said AtClient j (xs c')) Rq). rewrite xs_app, said_app, E. reflexivity.
Qed.
(** Then the two versions have one source for every response. *)
Theorem headfirst_same t s i p j : WRun t s -> Headfirst (conn t) -> Made_for Opened t i p j -> Made_for Begun t i p j /\ ~ Made_none t i p.
Proof.
  intros W H (k & m0 & O & M & E). pose proof (named_run _ _ (wrun_m _ _ W) _ _ _ M) as Rq. assert (B : Begun j (under m0)).
  { pose proof M as (m3 & Em & _). unfold conn in H. rewrite Em, under_app in H. exact (headfirst_begun _ _ _ H Rq E). }
  split; [exists k, m0; auto|]. intros (k' & src & m0' & O' & M' & Z). rewrite <- (octet_one _ _ _ _ _ O O') in M'. destruct (made_one _ _ _ _ _ _ M M') as [<- <-]. exact (Z _ eq_refl B).
Qed.
Theorem headfirst_none t s : WRun t s -> Headfirst (conn t) -> ~ Ahead t.
Proof. intros W H (i & p & n & k & m0 & _ & O & M & E & N). destruct (headfirst_same _ _ i p n W H (ex_intro _ k (ex_intro _ m0 (conj O (conj M E))))) as [_ X]. apply X. exists k, (Some n), m0. split; [exact O|]. split; [exact M|]. now intros j [= <-]. Qed.
