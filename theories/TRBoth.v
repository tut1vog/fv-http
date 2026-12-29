(** * SD-2.0-IV: both sides of the gateway at once (SD2-37, SD2-39)

    [CoreD]: the core and [TRStory.DownConsistent], of one story.

    - [both_core]: over any way up, [CoreD] holds exactly if six things
      are so of the execution: one of the way up, four of what the gateway
      did, one of the client.  [line_both]: over a connection with any
      rule for reading requests, the first is of its events.
    - [both_stays]: errors do not repair one another: once [CoreD] fails
      it fails for good.
    - [up_silent]: what happens on the way up is nothing to
      [DownConsistent].
    - [both_right]: under [CoreD] the client has no octet of another
      request, with nothing else asked of the execution.
    - [four_ways]: one system in which the origin may cut the requests
      wrongly and the client may misfile: each, both or neither. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRFree TRServe TRServeStay TRReader TRServeEx TRStory TRStoryEx QAFrame QARead QADiffer TRLine.
From FvHttp Require TRCut.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition CoreD {B} (d : story B) : Prop := Core2F (thin d) /\ DownConsistent d.

(** ** Over any way up *)
Section Any.
Context {B U : Type}.
Variables (parse : nat -> list B -> option (bool * nat)) (u0 : U) (ustep : U -> turn -> U -> Prop).
Hypothesis Ureal : forall u h, URun u0 ustep u h -> Real h.
Hypothesis Uquiet : forall u h, URun u0 ustep u h -> Forall quiet (deeds h) /\ convs h = [].
Local Abbreviation Exec := (Exec parse u0 ustep).
Lemma up_laid u h : URun u0 ustep u h -> Happened h.
Proof. intros R. destruct (Ureal _ _ R) as (s & A). exists s. exact (actual_laid _ _ A). Qed.
Theorem both_core t u s : Exec t u -> Laid (ups t) s -> (CoreD (story_of t) <-> UpRight s (ups t) /\ (PutsRight s t /\ MadeRight s t /\ NamedRight s t /\ Living (tale_of t)) /\ DownConsistent (story_of t)).
Proof. intros X L. unfold CoreD. rewrite thin_story, (serve_core parse _ _ up_laid Uquiet _ _ _ X L). tauto. Qed.
Theorem both_right t u : Exec t u -> CoreD (story_of t) -> forall s, Laid (base (tale_of t)) s -> ~ Foreign s t.
Proof. intros X [C D]. exact (story_right parse _ _ Uquiet _ _ X C D). Qed.
Theorem both_stays t t' u' : Exec (t ++ t') u' -> In_time t -> ~ CoreD (story_of t) -> ~ CoreD (story_of (t ++ t')).
Proof.
  intros X T N [C D]. apply N. split.
  - rewrite thin_story in *. exact (serve_prefix parse _ _ Ureal Uquiet _ _ _ X T C).
  - destruct (dcb (story_of t)) eqn:E; [now apply dcb_iff|]. exfalso. rewrite story_app in D. refine (down_stays _ _ _ D). intros D'. apply dcb_iff in D'. congruence.
Qed.
End Any.
Section Silent.
Context {B : Type}.
Local Abbreviation story := (story B).
Definition is_up (x : @fact2 B) : bool := match x with Was (Do _) => true | _ => false end.
Definition downs (d : story) : story := filter (fun x => negb (is_up x)) d.
Lemma downs_app d d' : downs (d ++ d') = downs d ++ downs d'.
Proof. apply filter_app. Qed.
Lemma downs_same d : filed (downs d) = filed d /\ owners (downs d) = owners d /\ writer_of (downs d) = writer_of d.
Proof.
  induction d as [|x d (I1 & I2 & I3)] using rev_ind; [auto|]. rewrite downs_app, !filed_app, !owners_app, !writer_app, I1, I2, I3. destruct x as [[y|y]|i bs y|j f n]; cbn; rewrite ?app_nil_r; repeat split; now destruct (writer_of d).
Qed.
Lemma downs_front d d0 d1 : downs d = d0 ++ d1 -> exists e0 e1, d = e0 ++ e1 /\ downs e0 = d0.
Proof.
  revert d0. induction d as [|x d IH]; intros d0 E; [cbn in E; symmetry in E; apply app_eq_nil in E as [-> _]; exists [], []; auto|]. cbn in E. destruct (is_up x) eqn:Q; cbn in E.
  - destruct (IH _ E) as (e0 & e1 & -> & <-). exists (x :: e0), e1. split; [reflexivity|]. cbn. now rewrite Q.
  - destruct d0 as [|y d0]; [exists [], (x :: d); auto|]. cbn in E. injection E as <- E. destruct (IH _ E) as (e0 & e1 & -> & <-). exists (x :: e0), e1. split; [reflexivity|]. cbn. now rewrite Q.
Qed.
Theorem up_silent (d : story) : DownConsistent (downs d) <-> DownConsistent d.
Proof.
  assert (S : forall d, (Serial2 (downs d) <-> Serial2 d) /\ (Down (downs d) <-> Down d) /\ (Owned (downs d) <-> Owned d)) by (intros d1; destruct (downs_same d1) as (E1 & E2 & E3); unfold Serial2, Down, Owned, Same, Pending, from_; rewrite E1, E2, E3; tauto).
  unfold DownConsistent. rewrite (proj2 (proj2 (S d))). split; intros [H1 H2]; (split; [exact H1|]).
  - intros d0 d1 -> Q. apply (S d0). apply (H2 _ (downs d1)); [apply downs_app|now apply S].
  - intros d0 d1 E Q. apply downs_front in E as (e0 & e1 & -> & <-). apply S. apply (H2 _ e1); [reflexivity|now apply S].
Qed.
End Silent.

(** ** Over a connection with any rule *)
Section Rule.
Variables (r : rule) (c : ccfg) (d : scfg).
Hypothesis Or : Orderly r.
Lemma quiet_true e : forall s, Forall quiet e -> play true s e = play false s e.
Proof. induction e as [|a e IH]; intros s F; [reflexivity|]. inversion F as [|? ? Q F']; subst. cbn [play negb orb]. replace (true_put s a) with true by (destruct a; try reflexivity; destruct Q). destruct (does s a); [now apply IH|reflexivity]. Qed.
Theorem line_real u h : URun l0 (lstep r c d) u h -> Real h.
Proof.
  intros U. destruct (line_happened r c d Or _ _ U) as (s & L). destruct (line_quiet r c d _ _ U) as [Q C]. exists s. clear U. induction L as [|h s x s' L IH P T Cv]; [constructor|]. rewrite deeds_app, deeds_one in Q. apply Forall_app in Q as [Q1 Q2]. rewrite convs_app in C. apply app_eq_nil in C as [C1 C2].
  apply (Ac_more _ _ _ _ (IH Q1 C1)); [now rewrite quiet_true|exact T|]. unfold convs in C2. cbn in C2. rewrite app_nil_r in C2. rewrite C2. intros v [].
Qed.
(** A rule that only takes whole requests, as it sees them: then the
    stretches are the takings, and [Framed] is [QAFrame.Misframed]'s
    contrary. *)
Record Whole : Prop := { wh_head : forall v q, ~ r_head r v q; wh_take : forall v a m due z, r_take r v a m due z -> took a = true /\ len z < len (v_in v) }.
Definition stretch (x : taking) : nat * nat * bool := (tk_from x, tk_to x - tk_from x, true).
Theorem whole_stretches u h : Whole -> URun l0 (lstep r c d) u h -> l_in (snd u) = false /\ l_eps (snd u) = map stretch (takes (wire 0 h)) /\ Forall (fun x => took (tk_entry x) = true /\ tk_from x < tk_to x) (takes (wire 0 h)).
Proof.
  intros W. induction 1 as [|u h x u' _ (I1 & I2 & I3) (e & S & K & -> & E)]; [repeat split; constructor|]. rewrite wire_app, wire_one. cbn [on_wire tn_wire flat_map fst snd Nat.eqb app]. unfold takes in *. rewrite flat_map_app, map_app. rewrite E. destruct (snd u) as [p o w]. cbn [l_in l_eps] in *. subst w p.
  destruct S as (A & _ & Fa). destruct u as [[k s] L]. cbn [fst snd] in *. destruct e; cbn [line_on ev_takes flat_map app map l_in l_eps]; rewrite ?app_nil_r; auto.
  - unfold Asks, SAsks in A. cbn in A. destruct A as ((_ & _ & T) & _). destruct (wh_take W _ _ _ _ _ T) as [Tk Lt]. cbn [view v_in] in Lt. rewrite length_skipn in Lt. destruct (Nat.ltb_spec a e) as [Q|Q]; [|lia]. cbn [l_in l_eps]. unfold stretch at 2. cbn. rewrite Tk. split; [reflexivity|]. split; [reflexivity|]. apply Forall_app. split; [exact I3|]. repeat constructor; assumption.
  - unfold Asks, SAsks in A. cbn in A. destruct A as ((_ & T) & _). destruct (wh_head W _ _ T).
Qed.
Theorem framed_misframed u h : Whole -> URun l0 (lstep r c d) u h -> (Framed (snd u) (wire 0 h) <-> ~ Misframed (wire 0 h)).
Proof.
  intros W U. destruct (whole_stretches _ _ W U) as (_ & E & F). rewrite Forall_forall in F. unfold Framed, Misframed, SameSpan. rewrite E. split.
  - intros H (x & q & I & T & N). destruct (H _ _ _ (in_map stretch _ _ I)) as (y & Y & At & _ & Al). destruct (F _ I) as [_ Lt]. apply (N y Y). specialize (Al eq_refl). split; [now symmetry|lia].
  - intros N a m f I. apply in_map_iff in I as (x & [= <- <- <-] & I). destruct (F _ I) as [T Lt]. destruct (tk_entry x) as [q| |] eqn:Q; try discriminate T.
    destruct (existsb (fun y => (qi_at y =? tk_from x) && (qi_at y + len (qi_text y) =? tk_to x)) (begun (wire 0 h))) eqn:X.
    + apply existsb_exists in X as (y & Y & X). apply andb_true_iff in X as [X1 X2]. apply Nat.eqb_eq in X1, X2. exists y. split; [exact Y|]. split; [exact X1|]. split; [lia|intros _; lia].
    + destruct N. exists x, q. split; [exact I|]. split; [exact Q|]. intros y Y (S1 & S2). symmetry in S1, S2. enough (existsb (fun y => (qi_at y =? tk_from x) && (qi_at y + len (qi_text y) =? tk_to x)) (begun (wire 0 h)) = true) by congruence. apply existsb_exists. exists y. split; [exact Y|]. apply andb_true_iff. split; apply Nat.eqb_eq; assumption.
Qed.
Context {B : Type}.
Variable parse : nat -> list B -> option (bool * nat).
Theorem line_both t u : Exec parse l0 (lstep r c d) t u -> exists s, Laid (ups t) s /\ (CoreD (story_of t) <->
  (Framed (snd u) (wire 0 (ups t)) /\ TRCore.Answers s (ups t) /\ (forall k, ~ BadSwitch (wire k (ups t))) /\ EndGrounded (ups t)) /\ (PutsRight s t /\ MadeRight s t /\ NamedRight s t /\ Living (tale_of t)) /\ DownConsistent (story_of t)).
Proof. intros X. destruct (line_core r c d Or parse _ _ X) as (s & L & _ & E). exists s. split; [exact L|]. unfold CoreD. rewrite thin_story, E. tauto. Qed.
(** Neither the history nor the judgement of it comes from anywhere but
    the execution, so what was wrong in it stays so. *)
Theorem line_stays t t' u' : Exec parse l0 (lstep r c d) (t ++ t') u' -> In_time t -> ~ CoreD (story_of t) -> ~ CoreD (story_of (t ++ t')).
Proof. exact (both_stays parse _ _ line_real (line_quiet r c d) t t' u'). Qed.
Theorem line_right t u : Exec parse l0 (lstep r c d) t u -> CoreD (story_of t) -> forall s, Laid (base (tale_of t)) s -> ~ Foreign s t.
Proof. exact (both_right parse _ _ (line_quiet r c d) t u). Qed.

End Rule.

(** HF's rule, the family of [QADiffer.off] and the origin of [TRCut] are
    all among the rules allowed. *)
Theorem cuts_whole job cut : (forall j, 0 < cut j) -> Whole (cuts job cut) /\ Orderly (cuts job cut).
Proof.
  intros P. assert (T : forall v a m due z, r_take (cuts job cut) v a m due z -> took a = true /\ len z < len (v_in v)) by (intros v a m due z (-> & _ & _ & u & -> & L); split; [reflexivity|]; rewrite length_app; specialize (P (len (v_log v))); lia).
  split; [split; [intros v q []|exact T]|]. constructor.
  - intros v q [].
  - intros v q a m due z _ H. exact (proj2 (T _ _ _ _ _ H)).
  - intros v a m due z _ [(v1 & q & [])|(v1 & st & a1 & m1 & due1 & z1 & E & _)]. discriminate E.
  - intros v m z _ [].
  - intros v m z _ [].
  - intros v st a m due z (E & _). discriminate E.
Qed.

(** ** Errors on either side, in one system (SD2-39) *)
Section Four.
Let job (_ : nat) := qa.
Let rsp (_ : nat) := ok3_r.
Let rtx (_ : nat) := ok3.
Variable n : nat.
Hypothesis Pn : 0 < n.
Local Abbreviation rule_ := (cuts job (fun _ => n)).
Local Abbreviation up_ := (lstep rule_ cl2 origin2).
Local Abbreviation ev := (@ev oct).
(** One request, over and over, and the origin takes [n] octets for it. *)
Lemma one_taken : exists u h, URun l0 up_ u h /\ (Framed (snd u) (wire 0 h) <-> n = len ga) /\ takes (wire 0 h) <> [].
Proof.
  destruct (cuts_whole job (fun _ => n) (fun _ => Pn)) as [Wh Or].
  assert (Sm : forall i, 0 < TRCut.size (txt job) i) by (intros i; vm_compute; lia).
  destruct (asked_take job (fun _ => n) rsp rtx n 1) as (h0 & A); [cbn [TRCut.upto]; clear -Sm; induction n as [|k IH]; [cbn; lia|]; specialize (Sm k); cbn [TRCut.upto] in *; lia|].
  destruct (cuts_run job (fun _ => n) rsp rtx cl2 origin2 (fun _ => fine_a) (fun _ => eq_refl) (fun _ => ok3_text) (fun _ => eq_refl) (fun _ => ltac:(discriminate)) eq_refl eq_refl _ _ A) as (t & k & s & R & W & H).
  assert (Ns : forallb (fun e => negb (skips e)) t = true).
  { assert (Nw : forallb (fun e => negb (skips e)) (wire 0 h0) = true). { clear -A. induction A as [|e h m e' _ IH St _]; [reflexivity|]. rewrite wire_app, wire_one, forallb_app, IH. now destruct St. } rewrite <- W in Nw. rewrite forallb_forall in Nw |- *. intros e I. destruct (said_ev e) eqn:Q; [apply Nw, filter_In; auto|]. now destruct e. }
  destruct (proj1 (line_run rule_ cl2 origin2 t (k, s)) (conj R Ns)) as (L & h & U & E). exists ((k, s), L), h. split; [exact U|]. split.
  - rewrite (framed_misframed _ _ _ _ _ Wh U), E; pose proof (framed_cut job (fun _ => n) rtx (fun _ => fine_a)) as Fc; rewrite (Fc _ _ _ _ H). cbn [TRCut.x_took]. change (TRCut.size (txt job)) with (fun _ : nat => len ga). split; [intros G; exact (G 0 Nat.lt_0_1)|intros -> j _; reflexivity].
  - rewrite E, (t_takes _ _ _ _ _ _ _ H). discriminate.
Qed.
(** An answer of the gateway's own to the first request, or to the second
    while the client waits for the first. *)
Definition way_down (right : bool) : list ev := let i := if right then 0 else 1 in [ECommit (Open i true None); EPut i Mine (reply true 1) []; ECommit (Close i); EFile 0 true 1].
Lemma ups_only (h : hist) : @files oct (map EUp h) = [] /\ @bytes_of oct (map EUp h) = [] /\ downs (@story_of oct (map EUp h)) = [].
Proof. induction h as [|x h (I1 & I2 & I3)]; [auto|]. cbn. auto. Qed.
Lemma run_ups u h : URun l0 up_ u h -> Exec framed l0 up_ (map EUp h) u.
Proof. induction 1 as [|u h x u' _ IH S]; [constructor|]. rewrite map_app. exact (X_up _ _ _ _ _ _ _ IH S). Qed.
Theorem four_ways right : exists t u, Exec framed l0 up_ t u /\ takes (wire 0 (ups t)) <> [] /\ (Framed (snd u) (wire 0 (ups t)) <-> n = len ga) /\ (DownConsistent (story_of t) <-> right = true) /\ (n <> len ga \/ right = false -> ~ CoreD (story_of t)).
Proof.
  destruct one_taken as (u & h & U & F & Tk). exists (map EUp h ++ way_down right), u. pose proof (ups_only h) as (O1 & O2 & O3).
  assert (Eu : ups (map EUp h ++ way_down right) = h) by (rewrite ups_app, ups_all; destruct right; apply app_nil_r).
  assert (X : Exec framed l0 up_ (map EUp h ++ way_down right) u).
  { unfold way_down. set (i := if right then 0 else 1). replace (map EUp h ++ _) with ((((map EUp h ++ [ECommit (Open i true None)]) ++ [EPut i Mine (reply true 1) []]) ++ [ECommit (Close i)]) ++ [EFile 0 true 1 : ev]) by (rewrite <- !app_assoc; reflexivity).
    assert (Fs : files (((map EUp h ++ [ECommit (Open i true None)]) ++ [EPut i Mine (reply true 1) []]) ++ [ECommit (Close i)]) = []) by (rewrite !files_snoc, O1; reflexivity).
    assert (Bs : bytes_of (((map EUp h ++ [ECommit (Open i true None)]) ++ [EPut i Mine (reply true 1) []]) ++ [ECommit (Close i)]) = reply true 1) by (rewrite !bytes_snoc, O2; reflexivity).
    assert (Y : Exec framed l0 up_ (((map EUp h ++ [ECommit (Open i true None)]) ++ [EPut i Mine (reply true 1) []]) ++ [ECommit (Close i)]) u) by (constructor; constructor; [constructor; exact (run_ups _ _ U)|discriminate|exact Logic.I|intros v []]).
    pose proof (X_file framed l0 up_ _ _ true 1 Y ltac:(rewrite Fs, Bs; reflexivity)) as Z. rewrite Fs in Z. exact Z. }
  assert (D : DownConsistent (story_of (map EUp h ++ way_down right)) <-> right = true).
  { rewrite <- up_silent, story_app, downs_app, O3. cbn [app]. rewrite <- dcb_iff. destruct right; vm_compute; tauto. }
  split; [exact X|]. rewrite Eu. split; [exact Tk|]. split; [exact F|]. split; [exact D|]. intros Bad C. destruct (cuts_whole job (fun _ => n) (fun _ => Pn)) as [_ Or].
  destruct (line_both rule_ cl2 origin2 Or framed _ _ X) as (s & _ & E). rewrite Eu in E. apply E in C as ((C1 & _) & _ & C2). destruct Bad as [B|B]; [exact (B (proj1 F C1))|]. apply D in C2. congruence.
Qed.
End Four.
