(** * FS-VI-B, FS114 (file FSH3PushOld): without pushes the candidate is SD 2.2

    [FSH3Push23.split22] has the sources.  Here is the whole verdict, for
    the executions of SD 2.2 ([TRMade3.WRun]) as they are in the candidate
    ([FSH3Push23.new]).

    - [Bare_uni]: no HEADERS or DATA is written or read on a unidirectional
      stream of the server.  SD 2.2 does not look there.  The candidate
      does, since a push stream is such a stream;
    - [old_viol], [old_open], [old_safe]: then a desync, an open end and a
      safe execution are the same in the two.  No rule of HTTP/3 is asked
      for, only what SD 2.2 itself asks for, [TRDesyncPair.Good3];
    - [conf_new]: what conforms for SD 2.2 conforms with pushes, in either
      order, under any of the rules;  [conf_bare]: and is [Bare_uni];
    - [full_new]: so on the formal domain [FSThree22.FullMessageConf22]
      nothing changes; [full_old]: and an execution with pushes allowed, and
      none there, is one of that domain.

    The streams are renamed in the candidate ([FSH3Push.xl]), so the
    proof compares deed by deed.  No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXH3Life HFXBackH3 HFXH3End HXMade3 TRCommon TRGate TRDesync TRBreach TRUnits TRUnits3 TRSpots TRConn3 TRDesyncThree TRExact3 TRBreach3 TRJust TRMade3 TRMade3Ex TRRelay TRDesyncPair TRSides TRLink FSJoinGap FSH3Side FSH3Local FSH3Conf FSH3Stage FSH3Use FSH3Msg FSH3Done FSH3Entry FSH3Full FSThree22 FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg.
From FvHttp Require HFH2Push FSJoinState.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := FSH3Push.conn.

Definition Bare_uni (c : list cev) : Prop := forall w i x u, own_uni i = true -> In (x, u) (said w i (xs c)) \/ In (x, u) (heard w i (xs c)) -> of_message u = false.
Definition No_told (t : list qev) : Prop := forall j op, ~ In (QDecode j op) t.

(** ** One message, in the two *)
Lemma piece_in up e x a n d l m : In m (msgs up e x (place a n d l)) -> exists y u, In (y, u) l /\ of_message u = true.
Proof.
  destruct (existsb (fun y => of_message (snd y)) l) eqn:E; [apply existsb_exists in E as ([y u] & I & B); eauto|]. intros I. exfalso.
  assert (Z : forall l a n, existsb (fun y => of_message (snd y)) l = false -> place a n d l = []).
  { clear. induction l as [|[y u] l IH]; intros a n E; [reflexivity|]. cbn [existsb snd] in E. apply orb_false_iff in E as [E1 E2]. cbn [place]. destruct u as [|[]| |]; try discriminate E1; exact (IH _ _ E2). }
  rewrite (Z _ _ _ E) in I. destruct up; destruct I.
Qed.
Lemma wc_cut t c1 c2 : wc t = c1 ++ c2 -> exists a b, t = a ++ b /\ wc a = c1 /\ wc b = c2.
Proof.
  intros E. destruct c2 as [|e c2]; [exists t, []; rewrite !app_nil_r in *; auto|]. destruct (wc_back _ _ _ _ E) as (a & x & b & -> & A & _). exists a, (x :: b). split; [reflexivity|]. split; [exact A|]. rewrite wc_app, A in E. exact (app_inv_head _ _ _ E).
Qed.
Lemma conn_cut t c1 c2 : conn t = c1 ++ c2 -> exists a b, t = a ++ b /\ conn a = c1 /\ conn b = c2.
Proof.
  intros E. destruct c2 as [|e c2]; [exists t, []; rewrite !app_nil_r in *; auto|]. destruct (conn_back _ _ _ _ E) as (a & x & b & -> & A & _). exists a, (x :: b). split; [reflexivity|]. split; [exact A|]. rewrite conn_app, A in E. exact (app_inv_head _ _ _ E).
Qed.
Lemma done_wc t w i c1 c2 : conn t = c1 ++ CDone w i :: c2 -> exists a b, wc t = wc a ++ CDone w (xl i) :: wc b /\ conn a = c1 /\ conn b = c2.
Proof.
  intros E. destruct (conn_back _ _ _ _ E) as (a & x & b & -> & A & X). exists a, b. split; [|split; [exact A|]].
  - change (x :: b) with ([x] ++ b). rewrite !wc_app. f_equal. destruct x; try discriminate X; injection X as ->; reflexivity.
  - change (x :: b) with ([x] ++ b) in E. rewrite !conn_app, A, X in E. apply app_inv_head in E. now injection E.
Qed.
Lemma wc_done t w j c1 c2 : wc t = c1 ++ CDone w j :: c2 -> exists a b i, j = xl i /\ conn t = conn a ++ CDone w i :: conn b /\ wc a = c1 /\ wc b = c2.
Proof.
  intros E. destruct (wc_back _ _ _ _ E) as (a & x & b & -> & A & e0 & H & X). destruct e0 as [?|? ?|v i]; try discriminate H. injection H as <- ->. exists a, b, i. split; [reflexivity|]. change (x :: b) with ([x] ++ b) in *. rewrite !conn_app. split; [f_equal; destruct X as [-> |(k & ->)]; reflexivity|]. split; [exact A|].
  rewrite !wc_app, A in E. apply app_inv_head in E. destruct X as [-> |(k & ->)]; now injection E.
Qed.
Local Ltac ends := split; intros I;
  [ apply wc_in_back in I as (x & E & X); destruct x; try discriminate E; injection E as -> E; apply xl_inj in E as <-; apply cx_in_xs; destruct X as [X|(k & X)]; apply in_split in X as (b & c & ->); rewrite conn_app; apply in_or_app; right; now left
  | apply cx_in_xs, conn_in in I as (b & x & c & -> & X); apply cx_in_xs; rewrite wc_app; apply in_or_app; right; change (x :: c) with ([x] ++ c); rewrite wc_app; apply in_or_app; left; destruct x; try discriminate X; injection X as ->; now left].
Lemma fin_wc w i a : In (XFin w (xl i)) (xs (wc a)) <-> In (XFin w i) (xs (conn a)). Proof. ends. Qed.
Lemma reset_wc w i a : In (XReset w (xl i)) (xs (wc a)) <-> In (XReset w i) (xs (conn a)). Proof. ends. Qed.
Lemma full_wc t up i : full3 (wc t) up (xl i) = full3 (conn t) up i.
Proof. unfold full3, wrote3. rewrite said_wc. unfold written. now rewrite sayings_wc. Qed.
Lemma decodes_wc t w i d : No_told t -> (Decodes w (xl i) (xs (wc t)) d <-> Decodes w i (xs (conn t)) d).
Proof.
  intros N. split; intros D j fs E; destruct (D j fs E) as (s & f & I & S).
  - apply wc_in_back in I as (x & Ex & X). destruct x as [| | |w0 op j0| | | | |]; try discriminate Ex. destruct op as [| |s1 fs1 f1| |]; try discriminate Ex. cbn -[xl] in Ex. injection Ex as <- -> <- <- <-. cbn [stream] in S. apply xl_inj in S as <-. exists s1, f. split; [|reflexivity].
    apply cx_in_xs. destruct X as [X|(k & X)]; apply in_split in X as (b & c & ->); rewrite conn_app; apply in_or_app; right; now left.
  - exists (SectionData (xl i) (ric s) (base s) (lines s)), f. split; [|reflexivity]. apply cx_in_xs, conn_in in I as (b & x & c & -> & X). apply cx_in_xs. rewrite wc_app. apply in_or_app. right. change (x :: c) with ([x] ++ c). rewrite wc_app. apply in_or_app. left. subst i.
    destruct x as [|k e|e|j0 op|]; try discriminate X; [injection X as ->; now left|injection X as ->; now left|]. destruct (N j0 op). apply in_elt.
Qed.
Lemma xl_is i : is_req i -> is_req (xl i). Proof. intros Q. exact (reply_req _ (req_reply _ Q)). Qed.

Section Same.
Variable t : list qev.
Hypothesis N : No_told t.
Lemma put_wc i up f z e : is_req i -> (deeds3 (wc t) (Put (xl i, up) f z e) <-> deeds3 (conn t) (Put (i, up) f z e)).
Proof.
  intros Q. split; intros D.
  - inversion D as [up0 i0 f0 z0 l h Q0 I|up0 i0 f0 z0 l h Q0 F I|up0 i0 f0 z0 Q0 F F' I| | | | | | | |]; subst; rewrite full_wc in I.
    + exact (T_put _ _ _ _ _ _ _ Q I).
    + apply fin_wc in F. exact (T_fin _ _ _ _ _ _ _ Q F I).
    + apply reset_wc in F. rewrite fin_wc in F'. exact (T_cut _ _ _ _ _ Q F F' I).
  - inversion D as [up0 i0 f0 z0 l h Q0 I|up0 i0 f0 z0 l h Q0 F I|up0 i0 f0 z0 Q0 F F' I| | | | | | | |]; subst; rewrite <- full_wc in I.
    + exact (T_put _ _ _ _ _ _ _ (xl_is _ Q) I).
    + apply fin_wc in F. exact (T_fin _ _ _ _ _ _ _ (xl_is _ Q) F I).
    + apply reset_wc in F. rewrite <- fin_wc in F'. exact (T_cut _ _ _ _ _ (xl_is _ Q) F F' I).
Qed.
Lemma write_wc i up f x : is_req i -> (deeds3 (wc t) (Then_ false ((xl i, up), f) x) <-> deeds3 (conn t) (Then_ false ((i, up), f) x)).
Proof.
  intros Q. split; intros D; inversion D as [| | |up0 i0 f0 z0 l h Q0 I| | | | | | |]; subst; [rewrite full_wc in I|rewrite <- full_wc in I]; [exact (T_then_w _ _ _ _ _ _ _ Q I)|exact (T_then_w _ _ _ _ _ _ _ (xl_is _ Q) I)].
Qed.
Lemma got_wc i up f z v : is_req i -> (deeds3 (wc t) (Got (xl i, up) f z v) <-> deeds3 (conn t) (Got (i, up) f z v)).
Proof.
  intros Q. split; intros D; inversion D as [| | | | | | |up0 i0 t1 t2 d f0 z0 l h Q0 E Dc I L|up0 i0 t1 t2 d f0 z0 l h Q0 E Dc I L| |]; subst.
  - destruct (wc_cut _ _ _ E) as (a & b & Et & <- & _). apply (decodes_wc _ _ _ _ N) in Dc. rewrite heard_wc in I. refine (T_got _ _ _ (conn a) (conn b) d _ _ _ _ Q _ Dc I L). now rewrite Et, conn_app.
  - destruct (wc_done _ _ _ _ _ E) as (a & b & i' & Ei & Et & <- & _). apply xl_inj in Ei as <-. apply (decodes_wc _ _ _ _ N) in Dc. rewrite heard_wc in I. exact (T_done _ _ _ _ _ d _ _ _ _ Q Et Dc I L).
  - destruct (conn_cut _ _ _ E) as (a & b & Et & <- & _). apply (decodes_wc _ _ _ _ N) in Dc. rewrite <- heard_wc in I. refine (T_got _ _ _ (wc a) (wc b) d _ _ _ _ (xl_is _ Q) _ Dc I L). now rewrite Et, wc_app.
  - destruct (done_wc _ _ _ _ _ E) as (a & b & Et & <- & _). apply (decodes_wc _ _ _ _ N) in Dc. rewrite <- heard_wc in I. exact (T_done _ _ _ _ _ d _ _ _ _ (xl_is _ Q) Et Dc I L).
Qed.
Lemma read_wc i up f x : is_req i -> (deeds3 (wc t) (Then_ true ((xl i, up), f) x) <-> deeds3 (conn t) (Then_ true ((i, up), f) x)).
Proof.
  intros Q. split; intros D; inversion D as [| | | | | | | | |up0 i0 t1 t2 d f0 z0 l h Q0 E Dc I L|]; subst.
  - destruct (wc_cut _ _ _ E) as (a & b & Et & <- & _). apply (decodes_wc _ _ _ _ N) in Dc. rewrite heard_wc in I. refine (T_then_r _ _ _ (conn a) (conn b) d _ _ _ _ Q _ Dc I L). now rewrite Et, conn_app.
  - destruct (conn_cut _ _ _ E) as (a & b & Et & <- & _). apply (decodes_wc _ _ _ _ N) in Dc. rewrite <- heard_wc in I. refine (T_then_r _ _ _ (wc a) (wc b) d _ _ _ _ (xl_is _ Q) _ Dc I L). now rewrite Et, wc_app.
Qed.
Hypothesis U : Bare_uni (conn t).
Lemma heard_req w j x u : is_req j -> In (x, u) (heard w j (xs (wc t))) -> of_message u = true -> exists i, j = xl i /\ is_req i.
Proof.
  intros Q I M. destruct (lane_or_none t w j) as [(i & ->)|[_ E]]; [|rewrite E in I; destruct I]. exists i. split; [reflexivity|]. rewrite heard_wc in I.
  assert (Rl : reply_lane i = true) by (rewrite <- xl_req; now apply Nat.eqb_eq). unfold reply_lane in Rl. apply orb_true_iff in Rl as [Rl|Rl]; [now apply Nat.eqb_eq|]. rewrite (U w i x u Rl (or_intror I)) in M. discriminate M.
Qed.
Lemma took_part up j t1 t2 d e f z l h : is_req j -> wc t = t1 ++ t2 -> In (f, z, l, h) (msgs up e 0 (place 0 0 d (heard (rdr up) j (xs t1)))) -> exists i, j = xl i /\ is_req i.
Proof.
  intros Q E I. apply piece_in in I as (y & u & I & M). apply (heard_req (rdr up) j y u Q); [|exact M]. rewrite E, xs_app, heard_app. apply in_or_app. now left.
Qed.
Lemma got_where l f z v : deeds3 (wc t) (Got l f z v) -> exists i, fst l = xl i /\ is_req i.
Proof. intros D. inversion D as [| | | | | | |up0 i0 t1 t2 d f0 z0 l0 h Q0 E Dc I L|up0 i0 t1 t2 d f0 z0 l0 h Q0 E Dc I L| |]; subst; exact (took_part _ _ _ _ _ _ _ _ _ _ Q0 E I). Qed.
Lemma read_where l f x : deeds3 (wc t) (Then_ true (l, f) x) -> exists i, fst l = xl i /\ is_req i.
Proof. intros D. inversion D as [| | | | | | | | |up0 i0 t1 t2 d f0 z0 l0 h Q0 E Dc I L|]; subst; exact (took_part _ _ _ _ _ _ _ _ _ _ Q0 E I). Qed.
Lemma put_req c l f z e : deeds3 c (Put l f z e) -> is_req (fst l). Proof. intros D. now inversion D. Qed.
Lemma got_req c l f z v : deeds3 c (Got l f z v) -> is_req (fst l). Proof. intros D. now inversion D. Qed.
Theorem message_wc : D_message (deeds3 (wc t)) <-> D_message (deeds3 (conn t)).
Proof.
  split; intros D.
  - destruct D as [l a z e a' z' v A B L|l a z e a' z' v A B L L'|l a z e z' A B L|l a z z' v A B L|l a z z' A B L]; destruct (got_where _ _ _ _ B) as (i & E & Q); destruct l as [j up]; cbn [fst] in E; subst j; apply (put_wc _ _ _ _ _ Q) in A; apply (got_wc _ _ _ _ _ Q) in B;
      [eapply DM_inside|eapply DM_across|eapply DM_short|eapply DM_long|eapply DM_cut]; eassumption.
  - destruct D as [l a z e a' z' v A B L|l a z e a' z' v A B L L'|l a z e z' A B L|l a z z' v A B L|l a z z' A B L]; pose proof (got_req _ _ _ _ _ B) as Q; destruct l as [j up]; cbn [fst] in Q; apply (put_wc _ _ _ _ _ Q) in A; apply (got_wc _ _ _ _ _ Q) in B;
      [eapply DM_inside|eapply DM_across|eapply DM_short|eapply DM_long|eapply DM_cut]; eassumption.
Qed.
Theorem state_wc : D_state (deeds3 (wc t)) <-> D_state (deeds3 (conn t)).
Proof.
  split; intros ([[j up] f] & x & y & A & B & Ne).
  - destruct (read_where _ _ _ B) as (i & E & Q). cbn [fst] in E. subst j. exists ((i, up), f), x, y. split; [now apply write_wc|]. split; [now apply read_wc|exact Ne].
  - assert (Q : is_req j) by (now inversion B). exists ((xl j, up), f), x, y. split; [now apply write_wc|]. split; [now apply read_wc|exact Ne].
Qed.
Theorem unsourced_wc : D_unsourced (Took3 (wc t)) (Unsent3 (wc t)) <-> D_unsourced (Took3 (conn t)) (Unsent3 (conn t)).
Proof.
  split; intros ([j up] & p & n & (Q & En & I) & L & Nu); cbn [fst snd] in *.
  - pose proof I as (v & x & u & w & E & M & _). destruct (heard_req (rdr up) j x u Q ltac:(rewrite E; apply in_elt) M) as (i & -> & Qi). exists (i, up), p, i. unfold Took3, Unsent3. cbn [fst snd]. rewrite <- heard_wc, <- said_wc. auto.
  - exists (xl j, up), p, (xl j). unfold Took3, Unsent3. cbn [fst snd]. rewrite heard_wc, said_wc. split; [split; [now apply xl_is|auto]|auto].
Qed.
Theorem open_wc : FSJoinState.Open_end (side3 (lw t)) <-> exists l a z, a < z /\ deeds3w (conn t) (Got l a z true) /\ deeds3w (conn t) (Put l a z Open_) /\ ~ deeds3w (conn t) (Put l a z Over) /\ ~ deeds3w (conn t) (Put l a z Cut).
Proof.
  unfold FSJoinState.Open_end. cbn [side3 s_deeds]. rewrite lw_conn. unfold deeds3w. cbn [of_wire]. split; intros ([j up] & a & z & L & (_ & G) & (_ & Pu) & No & Nc).
  - destruct (got_where _ _ _ _ G) as (i & E & Q). cbn [fst] in E. subst j. exists (i, up), a, z. rewrite <- got_wc, <- !put_wc by exact Q. tauto.
  - pose proof (got_req _ _ _ _ _ G) as Q. cbn [fst] in Q. exists (xl j, up), a, z. rewrite got_wc, !put_wc by exact Q. tauto.
Qed.
(** What SD 2.2 asks of a connection. *)
Theorem good_wc : Good3 (conn t) -> Good3 (wc t).
Proof.
  intros (Ow & Dt & Fu). split; [|split].
  - intros w s s' fs fs' f f' j I I' E. apply wc_in_back in I as (x & Ex & X), I' as (x' & Ex' & X'). destruct x as [| | |w0 op j0| | | | |]; try discriminate Ex. destruct op as [| |s1 fs1 f1| |]; try discriminate Ex. cbn -[xl] in Ex. injection Ex as <- -> <- <- <-.
    destruct x' as [| | |w0 op' j0| | | | |]; try discriminate Ex'. destruct op' as [| |s2 fs2 f2| |]; try discriminate Ex'. cbn -[xl] in Ex'. injection Ex' as <- -> <- <- <-. cbn [stream] in E. apply xl_inj in E.
    assert (K : forall x, In (QConn (CX x)) t \/ (exists k, In (QPut k (CX x)) t) -> In x (xs (conn t))) by (intros x [Y|(k & Y)]; apply in_split in Y as (b & c & Et); apply cx_in_xs; rewrite Et, conn_app; apply in_or_app; right; now left).
    exact (Ow _ _ _ _ _ _ _ _ (K _ X) (K _ X') E).
  - intros w j c1 c2 E. destruct (wc_done _ _ _ _ _ E) as (a & b & i & -> & Ec & _ & <-). rewrite heard_wc. exact (Dt _ _ _ _ Ec).
  - intros w j x I. destruct (lane_or_none t w j) as [(i & ->)|[E _]]; [|rewrite E in I; destruct I]. rewrite said_wc in I. exact (Fu _ _ _ I).
Qed.
End Same.

(** ** The executions of SD 2.2 *)
Section Old.
Variables (t : list wev) (s : ist).
Hypothesis W : WRun t s.
Hypothesis U : Bare_uni (TRMade3.conn t).
Hypothesis G : Good3 (TRMade3.conn t).
Lemma bare_frames : No_stray_frame (TRMade3.conn t).
Proof.
  intros e I C. destruct e as [[[] i x u fs| | | | | | | |]| |]; try discriminate C. change (reply_lane i && message_frame u = true) in C. change (on_request i && message_frame u = true). apply andb_true_iff in C as [Rl M]. rewrite M, andb_true_r. unfold reply_lane in Rl. apply orb_true_iff in Rl as [Rl|Rl]; [exact Rl|].
  assert (J : In (x, u) (said AtServer i (xs (TRMade3.conn t)))) by (apply said_in; exists fs; now apply cx_in_xs). pose proof (U AtServer i x u Rl (or_introl J)) as Z. destruct u as [|[]| |]; discriminate M || discriminate Z.
Qed.
Lemma new_told : No_told (new t).
Proof. intros j op I. unfold new in I. apply in_map_iff in I as ([[src|k e|e]|i p n] & E & _); discriminate E. Qed.
Theorem old_viol_by r : Desync_on (side23 r (new t)) <-> Desync_on (side3o t).
Proof.
  destruct (new_same r _ _ W bare_frames) as (R & C & A). assert (U' : Bare_uni (conn (new t))) by (now rewrite C). assert (G' : Good3 (wc (new t))) by (apply good_wc; now rewrite C).
  rewrite (desync23 r _ _ R G'), (desync3o _ _ W G), (message_wc _ new_told U'), (state_wc _ new_told U'), (unsourced_wc _ U'), C, A. reflexivity.
Qed.
Theorem old_viol : Viol23 (new t) <-> Desync_on (side3o t). Proof. exact (old_viol_by RUse). Qed.
Theorem old_open : Open23 (new t) <-> FSJoinState.Open_end (side3 t).
Proof. destruct (new_same RUse _ _ W bare_frames) as (_ & C & _). unfold Open23. rewrite (open_wc _ new_told), C by (now rewrite C). reflexivity. Qed.
Theorem old_safe : (Pending23 (new t) <-> ~ Desync_on (side3o t) /\ FSJoinState.Open_end (side3 t)) /\ (Safe23 (new t) <-> ~ Desync_on (side3o t) /\ ~ FSJoinState.Open_end (side3 t)).
Proof. unfold Pending23, Safe23. rewrite old_viol, old_open. tauto. Qed.
End Old.

(** ** The formal domain *)
Lemma bare_by P o v r cfg c : PushConf P o v r cfg c -> (forall i, pushes P i = false) -> Bare_uni c.
Proof.
  intros C Np.
  assert (S : forall w i x u, own_uni i = true -> In (x, u) (said w i (xs c)) -> of_message u = false).
  { intros w i x u Ui I. destruct (of_message u) eqn:M; [exfalso|reflexivity]. apply said_in in I as (fs & I). destruct w.
    - destruct (push_parts _ _ _ _ _ _ _ (proj2 C AtClient)) as ((m & n & _ & _ & _ & _ & S) & _). assert (I' : In (XSay AtClient i x u fs) (xs (strip P c))).
      { apply cx_in_xs. apply filter_In. split; [now apply cx_in_xs|]. cbn [push_event]. rewrite Np. cbn [orb]. destruct u as [|[]| |]; try discriminate M; reflexivity. }
      destruct (each_event _ AtClient (XSay AtClient i x u fs) _ S eq_refl I') as (a & b & _ & Q). cbn [step_ok_] in Q. unfold say_ok in Q. cbv zeta in Q. rewrite !andb_true_iff in Q. destruct Q as [[[Q _] _] _]. unfold lane_ok in Q. apply andb_true_iff in Q as [_ Q]. unfold own_uni in Ui. apply Nat.eqb_eq in Ui. rewrite Ui in Q. discriminate Q.
    - assert (Mf : message_frame u = true) by (destruct u as [|[]| |]; auto). pose proof (reply_lanes _ _ _ _ _ _ _ _ _ _ C I Mf Ui) as Q. rewrite Np in Q. discriminate Q. }
  intros w i x u Ui [I|I]; [exact (S _ _ _ _ Ui I)|]. apply (S (opposite w) i x u Ui), (in_heard_said _ _ _ _ _ _ _ _ _ C). now rewrite opposite_twice.
Qed.
Theorem conf_new v r cfg c : Conf v r cfg c -> (forall o, PushConf none o v r cfg c) /\ Bare_uni c.
Proof. intros C. split; [intros o; now apply conf_push|]. exact (bare_by _ AnyOrder _ _ _ _ (conf_push AnyOrder _ _ _ _ C) pushes_none). Qed.
Section Formal.
Variables (q : rule) (p : policy) (v : HFH3Control.side -> level) (r : timing) (cfg : config) (o : order) (f : HFH3Control.side -> HFH2Push.facts).
Theorem full_new t : FullMessageConf22 q p v r cfg t -> FullPushConf none o v r cfg q p f (new t) /\ (Viol23 (new t) <-> Desync_on (side3o t)) /\ ~ Open23 (new t) /\ ~ FSJoinState.Open_end (side3 t).
Proof.
  intros F. pose proof F as [(((s & W) & C) & As & Sh & An) O]. destruct (conf_new _ _ _ _ C) as (Cp & Br). pose proof (conf21_sound _ _ _ _ (proj1 (proj1 F))) as Sd. pose proof (out_good _ _ (wrun_c _ _ W) Sd O) as G.
  destruct (new_same RUse _ _ W (bare_frames _ Br)) as (R & E & _). pose proof (conf_of_none _ _ _ _ C) as Nn. destruct (strip_none _ Nn) as [Es _].
  assert (Np : forall i x q0 blk fs, ~ In (CX (XSay AtServer i x (UFrame (FPromise q0 blk)) fs)) (TRMade3.conn t)) by (intros i x q0 blk fs I; apply Nn in I; cbn [push_event push_unit no_push negb] in I; rewrite orb_true_r in I; discriminate I).
  assert (Nh : forall h j, ~ Promise_unit (TRMade3.conn t) h j).
  { intros h j (x & q0 & blk & N). apply nth_error_In, heard_in, cx_in_xs, Nn in N. cbn [push_event push_unit no_push negb] in N. rewrite orb_true_r in N. discriminate N. }
  assert (X : FullPushConf none o v r cfg q p f (new t)).
  { split; [|now rewrite E]. split; [now exists s|]. rewrite E. split; [apply Cp|]. split.
    - intros a e b Et. assert (Ie : In e (new t)) by (rewrite Et; apply in_elt). destruct e as [src|k e|e|j op|i p0 n]; try exact I; [|destruct (new_told t _ _ Ie)]. destruct e as [[| | |[] [] j| | | | |]| |]; try exact I. rewrite E. apply Nh.
    - split; [split; [rewrite Es; auto|split]|].
      + intros i x q0 blk fs I. destruct (Np _ _ _ _ _ I).
      + intros i q0 L. destruct (head_rules _ _ _ _ _ _ _ _ (Cp AnyOrder) L) as [Q _]. rewrite pushes_none in Q. discriminate Q.
      + intros i u q0 fs T. apply in_map_iff in T as ([[src|k e|e]|i' p' n'] & Q & _); discriminate Q. }
  split; [exact X|]. split; [exact (old_viol _ _ W Br G)|]. split; [exact (push_closed _ _ _ _ _ _ (full_linked _ _ _ _ _ _ _ _ _ X))|]. exact (out_closed _ _ W Sd O).
Qed.
(** And back: an execution in which pushes may be, and none is. *)
Theorem full_old t : FullPushConf none o v r cfg q p f t -> Of_none (conn t) -> (forall i u n, Takes t i u n -> ~ Push_use i n) -> FullMessageConf22 q p v r cfg (old t) /\ (Viol23 t <-> Desync_on (side3o (old t))).
Proof.
  intros F Nn Nu. pose proof F as [((s & R) & C & _ & ((As & Sh & An) & _) & _) O]. destruct (strip_none _ Nn) as [Es _]. rewrite Es in As, Sh, An. pose proof (push_conf _ _ _ _ _ C Nn) as Co. pose proof (old_run _ _ R) as W.
  assert (X : FullMessageConf22 q p v r cfg (old t)) by (split; [split; [split; [now exists s|now rewrite old_conn]|rewrite old_conn; auto]|now rewrite old_conn]).
  split; [exact X|]. rewrite (push_verdict _ _ _ _ _ _ (full_linked _ _ _ _ _ _ _ _ _ F)), (no_push_same RUse _ _ R Nu), (full22_verdict _ _ _ _ _ _ X). reflexivity.
Qed.
End Formal.
