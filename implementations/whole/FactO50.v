(** * FS88 (file FactO50): what the reading of one connection loses, and what
      SD 2.2 would need (DELTA-O50)

    [DMAttr.ConnSide.conn_side] reads two histories of units.  A unit of a
    response is of an interim one ([Inter]), or a part of the final one that
    goes on ([Part]), or its end ([Fin]).

    - [same_side] ([side_mute]): the reading is the same if each [Inter] is
      turned into [Part].  So that is what is lost: where an interim response
      ends, and that the next one is for the same request;
    - [Ends22]: what SD 2.2 has of the responses of these histories: each
      response with its own end, the interim ones too, and what its reader
      and its writer hold to come behind it ([Then_]).  A unit [Inter] is
      there a whole interim response.  Nothing of [conn_side] is used in it;
    - [lost]: two histories with the same reading, of which one has a desync
      of its responses for SD 2.2 and the other has none.  So no judgement on
      the reading is that of SD 2.2 ([no_judge]);
    - [enough]: [LineDuty.inter_ok] makes up for it: if both ends agree on
      which units are of interim responses, the two judgements on the line of
      the responses are one.  [needed]: and wherever SD 2.2 has no desync
      they do agree, at each unit that the reader has gone past;
    - [kept_none]: the sources, and the line of the requests, are judged
      without it;
    - [nginx_fine]: nginx behind nginx has no interim unit, so there it
      changes nothing.  [IVPair.ConnSide.conn_side], that [FactNgx] is
      about, has the mark of each response and loses nothing of this.

    The form is that of the smallest case: what the message is, and not its
    octets.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From DMCommon Require Compose.
From DMNginx Require NgxSide NgxChunk.
From DMNgxProxy Require NgxProxyChunk.
From FvNgxBridge Require ReqLineStep.
From DMJoint Require Import ReqAgree RespAgree ReqMade NgxCorr BodyPair BodyAgree.
From FvHttp Require Import TRCommon TRDesync TRRelay.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnSafe LineDuty.
From DMAttr Require Import ConnBook.
From IVConn Require NgxBook.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module D := DMNginx.NgxSide.
Module Y := DMNgxProxy.NgxProxyChunk.
Module NB := DMNginx.NgxChunk.

(** ** What is lost *)
Definition same_side (a b : side bool unit) : Prop :=
  (forall f, s_facts a f <-> s_facts b f) /\ (forall d, s_deeds a d <-> s_deeds b d) /\ (forall x p n, s_takes a x p n <-> s_takes b x p n) /\ (forall x p q, s_for a x p q <-> s_for b x p q) /\
  (forall x p, s_none a x p <-> s_none b x p) /\ (forall l p n, s_took a l p n <-> s_took b l p n) /\ forall l p, s_unsent a l p <-> s_unsent b l p.
Lemma ldeeds_gone w r (q q' : Prop) d : (q <-> q') -> LDeeds w r q d <-> LDeeds w r q' d.
Proof. intros E. split; intros H; destruct H; constructor; tauto. Qed.
Lemma lsays_gone w r (q q' : Prop) a z e : (q <-> q') -> LSays w r q a z e <-> LSays w r q' a z e.
Proof. intros E. split; intros H; destruct H; constructor; tauto. Qed.
Section Read.
Variables (ph ph' : list pev) (sh sh' : list sev).
Hypotheses (Ep : puts ph = puts ph') (Et : takes sh = takes sh') (Ec : claims ph = claims ph') (Er : forall s, roots s sh = roots s sh').
Hypotheses (Eg : finals (gots ph) = finals (gots ph')) (Em : finals (map i_kind (emits sh)) = finals (map i_kind (emits sh'))) (El : In Leave ph <-> In Leave ph') (Es : In Shut sh <-> In Shut sh').
Lemma same_wrote l : wrote ph sh l = wrote ph' sh' l. Proof. destruct l; cbn; unfold put_marks, made_marks; congruence. Qed.
Lemma same_read l : read ph sh l = read ph' sh' l. Proof. destruct l; cbn; unfold read_marks, used_marks; congruence. Qed.
Lemma same_gone l : gone ph sh l <-> gone ph' sh' l. Proof. destruct l; cbn; assumption. Qed.
Lemma same_asks a : asks ph a <-> asks ph' a. Proof. unfold asks, put_marks. rewrite Ep. reflexivity. Qed.
Lemma same_number a : number ph a = number ph' a. Proof. unfold number, put_marks. now rewrite Ep. Qed.
Theorem same_reading : same_side (conn_side ph sh) (conn_side ph' sh').
Proof.
  assert (Ld : forall l d, LDeeds (wrote ph sh l) (read ph sh l) (gone ph sh l) d <-> LDeeds (wrote ph' sh' l) (read ph' sh' l) (gone ph' sh' l) d) by (intros l d; rewrite <- same_wrote, <- same_read; apply ldeeds_gone, same_gone).
  assert (Ls : forall l a z e, LSays (wrote ph sh l) (read ph sh l) (gone ph sh l) a z e <-> LSays (wrote ph' sh' l) (read ph' sh' l) (gone ph' sh' l) a z e) by (intros; rewrite <- same_wrote, <- same_read; apply lsays_gone, same_gone).
  split; [|split; [|split; [|split; [|split; [|split]]]]]; cbn [conn_side s_facts s_deeds s_takes s_for s_none s_took s_unsent]; try tauto.
  - intros f. split; intros H; destruct H as [l a z e H|a H]; [apply CF_say, Ls, H| |apply CF_say, Ls, H|]; [rewrite same_number; apply CF_who, same_asks, H|rewrite <- same_number; apply CF_who, same_asks, H].
  - intros d. split; intros H; destruct H as [l a z e H|l a z v H|a H]; [apply CD_put, Ld, H|apply CD_got, Ld, H| |apply CD_put, Ld, H|apply CD_got, Ld, H|]; [rewrite same_number; apply CD_ask, same_asks, H|rewrite <- same_number; apply CD_ask, same_asks, H].
  - intros x p n. unfold used_for. now rewrite Ec.
  - intros x p q. unfold made_for. rewrite Er, same_asks. reflexivity.
  - intros x p. unfold made_none. rewrite Er. setoid_rewrite same_asks. reflexivity.
Qed.
End Read.
Theorem side_mute ph sh : same_side (conn_side (map mute_p ph) (map mute_s sh)) (conn_side ph sh).
Proof.
  apply same_reading; [apply mute_puts|apply mute_takes|apply mute_claims|intros; apply mute_roots|rewrite mute_gots; apply mute_finals|rewrite mute_emits; apply mute_finals|apply mute_leave|apply mute_shut].
Qed.

(** ** What SD 2.2 has of these responses *)
Definition ends (l : list kind) : list bool := map (fun k => match k with Part => false | _ => true end) l.
Definition then_of (k : kind) : fate := match k with Inter => Goes_on | _ => Ends_ end.
Lemma then_end k : k <> Inter -> then_of k = Ends_. Proof. destruct k; intros N; try reflexivity; now destruct N. Qed.
Lemma kind_eq (a b : kind) : {a = b} + {a <> b}. Proof. decide equality. Qed.
Lemma shut_or sh : In Shut sh \/ ~ In Shut sh.
Proof. induction sh as [|e sh [I|I]]; [right; intros []|left; now right|]. destruct e; [right; intros [X|X]; [discriminate X|exact (I X)]..|left; now left]. Qed.
Section Full.
Variables (ph : list pev) (sh : list sev).
Local Abbreviation made := (map i_kind (emits sh)).
Local Abbreviation got := (gots ph).
Local Abbreviation ew := (ends made).
Local Abbreviation er := (ends got).
Definition Ends22 (d : deed unit) : Prop :=
  LDeeds ew er (In Shut sh) d \/
  (exists a z k, d = Then_ false (tt, a) (then_of k) /\ block ew a (S z) /\ nth_error made z = Some k /\ k <> Part) \/
  exists a z k, d = Then_ true (tt, a) (then_of k) /\ block er a (S z) /\ nth_error got z = Some k /\ k <> Part.
Lemma E_line d : LDeeds ew er (In Shut sh) d -> Ends22 d. Proof. now left. Qed.
Lemma E_made a z k : block ew a (S z) -> nth_error made z = Some k -> k <> Part -> Ends22 (Then_ false (tt, a) (then_of k)).
Proof. intros. right. left. exists a, z, k. auto. Qed.
Lemma E_got a z k : block er a (S z) -> nth_error got z = Some k -> k <> Part -> Ends22 (Then_ true (tt, a) (then_of k)).
Proof. intros. right. right. exists a, z, k. auto. Qed.
Lemma then_inv b a x : Ends22 (Then_ b (tt, a) x) -> exists z k, x = then_of k /\ k <> Part /\ if b then block er a (S z) /\ nth_error got z = Some k else block ew a (S z) /\ nth_error made z = Some k.
Proof.
  intros [H|[(a' & z & k & E & B & N & P)|(a' & z & k & E & B & N & P)]]; [inversion H|injection E as -> -> ->; exists z, k; auto..].
Qed.
Definition Wrong22 : Prop := D_message Ends22 \/ D_state Ends22.
Hypothesis So : Sound ph sh.
Lemma ends_len l : length (ends l) = length l. Proof. apply length_map. Qed.
Lemma ends_at l m k : nth_error l m = Some k -> nth_error (ends l) m = Some (match k with Part => false | _ => true end).
Proof. intros N. unfold ends. now rewrite nth_error_map, N. Qed.
Lemma got_low : length got <= length made.
Proof. rewrite length_map. pose proof (so_come _ _ So). destruct (so_got _ _ So) as (z & E). rewrite E, length_app in *. lia. Qed.
Lemma both_at m : m < length got -> exists k i, nth_error got m = Some k /\ nth_error (emits sh) m = Some i /\ nth_error made m = Some (i_kind i).
Proof. intros L. destruct (nth_in got m L) as (k & G). pose proof got_low as Le. rewrite length_map in Le. destruct (nth_in (emits sh) m ltac:(lia)) as (i & E). exists k, i. rewrite nth_error_map, E. auto. Qed.
Lemma wrong_line : D_message Ends22 <-> D_message (LDeeds ew er (In Shut sh)).
Proof.
  assert (I : forall l a z e, Ends22 (TRDesync.Put l a z e) -> LDeeds ew er (In Shut sh) (TRDesync.Put l a z e)) by (intros l a z e [H|[(? & ? & ? & H & _)|(? & ? & ? & H & _)]]; [exact H|discriminate H..]).
  assert (J : forall l a z e, Ends22 (TRDesync.Got l a z e) -> LDeeds ew er (In Shut sh) (TRDesync.Got l a z e)) by (intros l a z e [H|[(? & ? & ? & H & _)|(? & ? & ? & H & _)]]; [exact H|discriminate H..]).
  split; intros D; destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M].
  - exact (DM_inside _ _ _ _ _ _ _ _ (I _ _ _ _ O) (J _ _ _ _ G) M).
  - exact (DM_across _ _ _ _ _ _ _ _ (I _ _ _ _ O) (J _ _ _ _ G) M1 M2).
  - exact (DM_short _ _ _ _ _ _ (I _ _ _ _ O) (J _ _ _ _ G) M).
  - exact (DM_long _ _ _ _ _ _ (I _ _ _ _ O) (J _ _ _ _ G) M).
  - exact (DM_cut _ _ _ _ _ (I _ _ _ _ O) (J _ _ _ _ G) M).
  - exact (DM_inside _ _ _ _ _ _ _ _ (E_line _ O) (E_line _ G) M).
  - exact (DM_across _ _ _ _ _ _ _ _ (E_line _ O) (E_line _ G) M1 M2).
  - exact (DM_short _ _ _ _ _ _ (E_line _ O) (E_line _ G) M).
  - exact (DM_long _ _ _ _ _ _ (E_line _ O) (E_line _ G) M).
  - exact (DM_cut _ _ _ _ _ (E_line _ O) (E_line _ G) M).
Qed.
Lemma line_fits : Fit ew er (In Shut sh) <-> ~ D_message Ends22.
Proof. rewrite wrong_line. apply fit_is. rewrite !ends_len. exact got_low. Qed.
(** The marks that [conn_side] has, and those of SD 2.2, where the two ends
    agree on the interim ones. *)
Lemma fits_alike : inter_ok ph sh -> (Fit ew er (In Shut sh) <-> line_ok ph sh false).
Proof.
  intros Ok. unfold line_ok, Fit. cbn [wrote read gone]. unfold made_marks, used_marks, finals. rewrite ends_len, length_map.
  assert (K : forall m, m < length got -> ((nth_error er m = Some true <-> nth_error (map is_fin got) m = Some true) /\ (nth_error ew m = Some true <-> nth_error (map is_fin made) m = Some true)) \/
    (nth_error er m = Some true /\ nth_error ew m = Some true /\ nth_error (map is_fin got) m = Some false /\ nth_error (map is_fin made) m = Some false)).
  { intros m L. destruct (both_at m L) as (k & i & G & E & Ma). pose proof (Ok m k i G E) as [O1 O2]. rewrite (ends_at _ _ _ G), (ends_at _ _ _ Ma), !nth_error_map, G, E. cbn [option_map].
    destruct k, (i_kind i); cbn; try (specialize (O1 eq_refl); discriminate O1); try (specialize (O2 eq_refl); discriminate O2); first [right; repeat split; reflexivity|left; split; split; congruence]. }
  rewrite !length_map. split; intros H m L; specialize (H m L); destruct (K m L) as [(A & B)|(A & B & C & D)]; rewrite ?ends_len, ?length_map in *; first [tauto|rewrite ?A, ?B, ?C, ?D in *; split; intros; discriminate || reflexivity].
Qed.
(** An end that both have is of the same kind. *)
Theorem enough : inter_ok ph sh -> (Wrong22 <-> line_desync ph sh false).
Proof.
  intros Ok. assert (Dm : D_message Ends22 <-> line_desync ph sh false).
  { assert (Q : ~ D_message Ends22 <-> ~ line_desync ph sh false) by (rewrite <- line_fits, (fits_alike Ok); apply ok_line; exact So).
    destruct (ok_or ph sh false So) as [A|A]; [pose proof (proj1 (ok_line _ _ _ So) A) as A'; pose proof (proj2 Q A'); tauto|]. split; [auto|intros _].
    destruct (fit_or ew er (In Shut sh) ltac:(rewrite !ends_len; exact got_low) (shut_or sh)) as [F|D]; [|now apply wrong_line]. destruct (proj1 Q (proj1 line_fits F) A). }
  split; [|intros H; left; now apply Dm]. intros [D|D]; [now apply Dm|]. destruct (ok_or ph sh false So) as [A|A]; [exfalso|exact A].
  destruct D as ((l & a) & x & y & H1 & H2 & Ne). destruct l. apply then_inv in H1 as (z1 & k1 & -> & P1 & B1 & N1). apply then_inv in H2 as (z2 & k2 & -> & P2 & B2 & N2).
  apply (fits_alike Ok) in A. pose proof B1 as [O1 L1 I1 N1']. pose proof B2 as [O2 L2 I2 N2']. rewrite !ends_len in *.
  assert (z1 = z2) as ->.
  { destruct (Nat.lt_trichotomy z1 z2) as [Q|[Q|Q]]; [|exact Q|]; exfalso.
    - pose proof (proj2 (A z1 ltac:(rewrite ends_len; lia)) ltac:(rewrite (ends_at _ _ _ N1); now destruct k1) ltac:(rewrite ends_len; lia)) as X0. rewrite (N2' z1 ltac:(lia) ltac:(lia)) in X0. discriminate X0.
    - pose proof (proj1 (A z2 ltac:(rewrite ends_len; lia)) ltac:(rewrite (ends_at _ _ _ N2); now destruct k2) ltac:(left; rewrite ends_len; lia)) as X0. rewrite (N1' z2 ltac:(lia) ltac:(lia)) in X0. discriminate X0. }
  rewrite nth_error_map in N1. destruct (nth_error (emits sh) z2) as [i|] eqn:E; [|discriminate N1]. injection N1 as <-. pose proof (Ok _ _ _ N2 E) as [Q1 Q2]. apply Ne. destruct k2, (i_kind i); try reflexivity; try congruence; try (specialize (Q1 eq_refl); discriminate Q1); specialize (Q2 eq_refl); discriminate Q2.
Qed.
(** And it is no more than SD 2.2 asks: where the reader has gone past a
    unit and nothing is wrong, both have it of the same kind. *)
Theorem needed : ~ Wrong22 -> forall m k i, nth_error got m = Some k -> nth_error (emits sh) m = Some i -> S m < length got -> (k = Inter <-> i_kind i = Inter).
Proof.
  intros N m k i G E L. assert (F : Fit ew er (In Shut sh)) by (apply line_fits; intros D; apply N; now left). assert (Ma : nth_error made m = Some (i_kind i)) by now rewrite nth_error_map, E.
  pose proof (ends_at _ _ _ G) as G'. pose proof (ends_at _ _ _ Ma) as E'. pose proof got_low as Le.
  destruct (F m ltac:(rewrite ends_len; lia)) as (F1 & F2). rewrite !ends_len in F1, F2. rewrite G', E' in F1, F2. destruct (kind_eq k Part) as [->|Nk].
  - split; [discriminate|]. intros Q. rewrite Q in F2. specialize (F2 eq_refl L). discriminate F2.
  - assert (Nm : i_kind i <> Part) by (intros Q; rewrite Q in F1; assert (X0 : Some false = Some true) by (apply F1; [now destruct k|left; lia]); discriminate X0).
    destruct (block_at er m ltac:(rewrite ends_len; lia)) as (a & La & B). assert (Bw : block ew a (S m)).
    { destruct B as [O A I Nn]. constructor; [|exact A|rewrite ends_len; lia|].
      - apply (fit_opens ew er (In Shut sh) ltac:(rewrite !ends_len; exact Le) a F ltac:(rewrite ends_len; lia)). exact O.
      - intros j J1 J2. specialize (Nn j J1 J2). destruct (nth_in ew j ltac:(rewrite ends_len; lia)) as (v & V). destruct v; [|exact V]. pose proof (proj2 (F j ltac:(rewrite ends_len; lia)) V ltac:(rewrite ends_len; lia)). congruence. }
    destruct (kind_eq k Inter) as [->|Ni], (kind_eq (i_kind i) Inter) as [Q|Q]; try tauto; exfalso; apply N; right; exists (tt, a).
    + exists Ends_, Goes_on. split; [|split; [exact (E_got a m Inter B G ltac:(discriminate))|discriminate]]. rewrite <- (then_end _ Q). exact (E_made a m _ Bw Ma Nm).
    + exists Goes_on, Ends_. split; [|split; [|discriminate]]; [pose proof (E_made a m _ Bw Ma Nm) as X0; now rewrite Q in X0|]. rewrite <- (then_end _ Ni). exact (E_got a m k B G Nk).
Qed.
End Full.

(** ** So it matters in general *)
Definition hint_m : list sev := map mute_s hint_s.
Theorem lost : Sound hint_p hint_s /\ Sound hint_p hint_m /\ same_side (conn_side hint_p hint_s) (conn_side hint_p hint_m) /\ Wrong22 hint_p hint_s /\ ~ Wrong22 hint_p hint_m.
Proof.
  destruct hint_taken as (So & Nd & _). assert (Ep : map mute_p hint_p = hint_p) by reflexivity. pose proof (mute_sound _ _ So) as So'. rewrite Ep in So'.
  split; [exact So|]. split; [exact So'|]. split.
  - apply same_reading; try reflexivity. cbn. split; intros H; repeat destruct H as [H|H]; try discriminate H; contradiction.
  - split.
    + left. apply (proj2 (wrong_line _ _)). assert (Nf : ~ Fit (ends (map i_kind (emits hint_s))) (ends (gots hint_p)) (In Shut hint_s)) by (intros F; pose proof (proj2 (F 0 ltac:(cbn; lia)) eq_refl ltac:(cbn; lia)) as X0; discriminate X0).
      destruct (fit_or (ends (map i_kind (emits hint_s))) (ends (gots hint_p)) (In Shut hint_s) ltac:(cbn; lia) ltac:(right; cbn; intros [X0|[X0|[X0|[]]]]; discriminate X0)) as [F|D]; [contradiction|exact D].
    + intros W. apply (enough _ _ So') in W.
      * apply Nd. pose proof (proj2 (mute_same _ _ So)) as Ms. rewrite Ep in Ms. fold hint_m in Ms. apply (proj1 (mute_same _ _ So)). rewrite Ep. fold hint_m. apply (desync_is _ _ So'). auto.
      * intros [|[|m]] k i G E; cbn in G, E; [injection G as <-; injection E as <-; cbn; split; discriminate|injection G as <-; injection E as <-; cbn; split; discriminate|destruct m; discriminate G].
Qed.
(** No judgement on the reading is that of SD 2.2. *)
Theorem no_judge : ~ exists J : side bool unit -> Prop, (forall a b, same_side a b -> J a -> J b) /\ forall ph sh, Sound ph sh -> (J (conn_side ph sh) <-> Wrong22 ph sh).
Proof. intros (J & R & H). destruct lost as (A & B & S & W & N). apply N, (H _ _ B), (R _ _ S), (H _ _ A). exact W. Qed.
(** ** What is judged without it *)
Theorem kept_none ph sh : (sourceless (map mute_p ph) (map mute_s sh) <-> sourceless ph sh) /\ (misgiven (map mute_p ph) (map mute_s sh) <-> misgiven ph sh) /\ (line_ok (map mute_p ph) (map mute_s sh) true <-> line_ok ph sh true).
Proof.
  destruct (side_mute ph sh) as (_ & _ & T & Fo & No & _ & _). cbn [conn_side s_takes s_for s_none] in *. split; [|split; [|apply mute_line]].
  - unfold sourceless. setoid_rewrite T. setoid_rewrite No. reflexivity.
  - assert (Nu : forall a, number (map mute_p ph) a = number ph a) by (intros a; unfold number, put_marks; now rewrite mute_puts). unfold misgiven. setoid_rewrite T. setoid_rewrite Fo. setoid_rewrite Nu. reflexivity.
Qed.
(** ** And not for nginx behind nginx *)
Lemma none_inter ph sh : ~ In Inter (map i_kind (emits sh)) -> ~ In Inter (gots ph) -> inter_ok ph sh.
Proof.
  intros A B m k i G E. split; intros Q; exfalso; [apply B; rewrite <- Q; exact (nth_error_In _ _ G)|]. apply A. rewrite <- Q. apply in_map. exact (nth_error_In _ _ E).
Qed.
Section NGX.
Variables (cd1 cd2 : D.code) (hostv : Bytes.bytes) (Cl : Bytes.bytes -> Bytes.bytes -> Bytes.bytes -> Prop) (B : Bytes.bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Theorem nginx_fine (j : DMCommon.Compose.joint (Y.nginx_proxy_body cd1 (ReqLineStep.zs hostv)) (NB.nginx_body cd2)) : BodyDomain cd1 cd2 hostv Cl B j -> exists t g, ConnBook.shows t g /\ NgxBook.shown cd1 cd2 hostv j g /\
  inter_ok (px t) (sc t) /\ ~ Conn_desync (px t) (sc t) /\ ~ Wrong22 (px t) (sc t).
Proof.
  intros Do. destruct (NgxBook.nginx_conn_safe cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do) as (t & g & R & Sh & V & _ & _ & N). exists t, g. split; [exact Sh|]. split; [exact V|].
  destruct (NgxBook.nginx_no_inter cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j g Do V) as (A1 & A2). assert (Ok : inter_ok (px t) (sc t)) by (apply none_inter; [rewrite (ConnBook.sh_emit _ _ Sh); exact A1|rewrite (ConnBook.sh_got _ _ Sh); exact A2]).
  assert (So : Sound (px t) (sc t)) by (eapply crun_sound; [|exact R]; exact turned_orderly). split; [exact Ok|]. split; [exact N|]. intros W. apply (enough _ _ So Ok) in W. apply N, (desync_is _ _ So). auto.
Qed.
End NGX.
