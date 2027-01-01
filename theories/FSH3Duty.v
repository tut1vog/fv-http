(** * FS-IV-B, FS71 to FS73 and FS76: servers of HTTP/3 that keep the rules
      on messages too

    [FSH3Serve] has the servers that are independent and keep the rules on
    the connection.  Here the duty has the rules on messages ([FSH3Msg])
    and HSD-H3-G5 ([FSH3Done.Read_out]) besides.

    - [Duty3]: with a client that conforms, each act of the server
      conforms, its responses are [Shaped] and [Answers] the requests, and
      it declares whole only what is over and read.  [Kept3]: a server,
      independent, that always does so.  [duty3_stable]: what comes does
      not break it;
    - [kept_exact]: the executions of such servers are those that are
      [Full_] and [Bound]: at each moment, what looks the same to the
      server is in order too.  Nothing is lost if the server has no choice
      left.  The executions are those of SD 2.1 and SD 2.2, so sources and
      uses are in them.

    Which of the duties the server can tell by itself (FS72):
    - [acts_same], [shaped_same]: the connection, and the shape;
      [answers_same]: the answers, under [KnownR] and [CautiousR];
    - not that the client's half is over.  That it ended is seen by [CEnd]
      alone.  [bound_told]: so a request is declared whole after [CEnd]
      only.  [Read_out] by itself does not ask for it;
    - not the method, under [SentR].

    So the domain gets smaller (FS73):
    - [bound_local]: under [KnownR] and [CautiousR], by [Told_first] and by
      nothing else;
    - [bound_split]: under [SentR], by [Told_first], and by that the
      answer is one to each method that the request may yet have;
    - [cautious_bound]: for which [CautiousR] is enough, and
      [arrived_bound]: so is that the method could be decoded from what has
      come, read or not.

    For SK: [ServersM3], [servers3_msg], [servers3_known],
    [within_servers3].

    What a response is registered for is an act of the server and seen by
    it, and no duty above is on it.  [Filed] is one that is: made for the
    request of a stream once octets of that have come, and written on that
    stream.  [filed_exact]: what the servers do that keep to it as well;
    [filed_fine]: it gives [Own_stream] and [Timely_open].

    Witnesses are in [FSH3DutyEx].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require FSEarly.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXBudget HFXH3End HFXBackH3 HXMade3 HSH3Dom TRConn3 TRUnits3 TRMade3 FSH3Local FSH3Conf FSH3Stage FSH3Early FSH3Use FSH3Done FSH3Msg FSH3Entry FSH3Full FSServer.
From FvHttp Require HFH3Frames.
Import ListNotations FSServer.Three.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation act_split := (FSEarly.act_split view3 view3_lawful).

(** ** What is asked *)
Definition Out_of (w : side) (c : list cev) : Prop := forall i c1 c2, c = c1 ++ CDone w i :: c2 -> Out_by w i c1.
Lemma read_out_ends c : Read_out c <-> forall w, Out_of w c. Proof. split; intros H w; exact (H w). Qed.

Section Duty.
Variables (q : rule) (p : policy) (v : side -> level) (r : timing) (cfg : config).
(** What the client owes that the server builds on. *)
Definition Client_ (c : list cev) : Prop := EndConf (v AtClient) r cfg AtClient (own AtClient c) /\ Asks p c.
Definition Acts_conf (h : list sev) : Prop := forall a e b, h = a ++ e :: b -> acts e = true -> EndConf (v AtServer) r cfg AtServer (own AtServer (wire (a ++ [e]))).
Definition Duty3 (h : list sev) : Prop := Client_ (wire h) -> Acts_conf h /\ Shaped p (wire h) /\ Answers q p (wire h) /\ Out_of AtServer (wire h).
Definition Kept3 (B : list sev -> Prop) : Prop := FSEarly.Good view3 Duty3 B.
Definition Bound (h : list sev) : Prop := FSEarly.Always view3 (FSEarly.Shadow view3 Duty3) h.
End Duty.

(** ** An event that the server did not do, left out *)
(** The same, but for how much has come to the server. *)
Definition Less (s s' : ist) : Prop := x_txt s = x_txt s' /\ x_took s = x_took s' /\ x_fin s = x_fin s' /\ x_reset s = x_reset s' /\ x_stop s = x_stop s' /\ x_live s = x_live s' /\ forall i, x_come s AtServer i = x_come s' AtServer i.
(** The same, but for the end of the client's half of [i]. *)
Definition Open_at (i : nat) (s s' : ist) : Prop := x_txt s = x_txt s' /\ x_come s = x_come s' /\ x_took s = x_took s' /\ x_reset s = x_reset s' /\ x_stop s = x_stop s' /\ x_live s = x_live s' /\
  (forall w j, x_fin s w j = (x_fin s' w j || (same_side w AtClient && (j =? i)))).
Definition no_told (i : nat) (x : cev) : bool := match x with CEnd AtServer j => negb (j =? i) | _ => true end.
Lemma less_step x s s' t : by_c AtServer x = false -> Less s s' -> CStep s x t -> exists t', CStep s' x t' /\ Less t t'.
Proof.
  intros H (E1 & E2 & E3 & E4 & E5 & E6 & E7) S. destruct s as [a1 a2 a3 a4 a5 a6 a7], s' as [b1 b2 b3 b4 b5 b6 b7]. cbn in *. subst.
  assert (K : forall t t' y, XStep (Ist b1 b2 b3 b4 b5 b6 b7) y t' -> Less t t' -> exists t', CStep (Ist b1 b2 b3 b4 b5 b6 b7) (CX y) t' /\ Less t t') by (intros t0 t' y X Q; exists t'; split; [now constructor|exact Q]).
  inversion S as [y s1 X|w i L1 S1 F1 T1|w i L1]; subst.
  - inversion X; subst; cbn in *; (eapply K; [constructor; cbn in *; try eassumption; try reflexivity; try (match goal with w : side |- _ => destruct w; cbn in *; try discriminate H end; rewrite <- ?E7; assumption)|]);
      (unfold Less; cbn; repeat split; try reflexivity; try exact E7; intros j; unfold at_lane; match goal with w : side |- _ => destruct w; try discriminate H end; cbn; rewrite ?E7; reflexivity).
  - exists (Ist b1 b2 b3 b4 b5 b6 b7). split; [now constructor|unfold Less; cbn; auto 10].
  - exists (Ist b1 b2 b3 b4 b5 b6 b7). split; [now constructor|unfold Less; cbn; auto 10].
Qed.
Lemma open_step i x s s' t : no_told i x = true -> Open_at i s s' -> CStep s x t -> exists t', CStep s' x t' /\ Open_at i t t'.
Proof.
  intros H (E1 & E2 & E3 & E4 & E5 & E6 & E7) S. destruct s as [a1 a2 a3 a4 a5 a6 a7], s' as [b1 b2 b3 b4 b5 b6 b7]. cbn in *. subst.
  assert (Nf : forall w j, a4 w j = false -> b4 w j = false) by (intros w j Q; rewrite E7 in Q; now apply orb_false_iff in Q as [Q _]).
  assert (K : forall t t' y, XStep (Ist b1 b2 b3 b4 b5 b6 b7) y t' -> Open_at i t t' -> exists t', CStep (Ist b1 b2 b3 b4 b5 b6 b7) (CX y) t' /\ Open_at i t t') by (intros t0 t' y X Q; exists t'; split; [now constructor|exact Q]).
  inversion S as [y s1 X|w j L1 S1 F1 T1|w j L1]; subst.
  - inversion X; subst; cbn in *; (eapply K; [constructor; cbn in *; try eassumption; try reflexivity; auto|]); unfold Open_at; cbn; repeat split; try reflexivity; try exact E7.
    intros w j. unfold at_lane. destruct (same_side w who && (j =? sid)); [reflexivity|apply E7].
  - exists (Ist b1 b2 b3 b4 b5 b6 b7). split; [|unfold Open_at; cbn; auto 10]. constructor; cbn in *; try assumption. rewrite E7 in F1. apply orb_true_iff in F1 as [F1|F1]; [exact F1|]. exfalso. apply andb_true_iff in F1 as [W J]. destruct w; cbn in W; [discriminate W|]. cbn in H. rewrite J in H. discriminate H.
  - exists (Ist b1 b2 b3 b4 b5 b6 b7). split; [now constructor|unfold Open_at; cbn; auto 10].
Qed.
Lemma wire_mid a x b : wire (a ++ SOf (MConn x) :: b) = wire a ++ x :: wire b. Proof. rewrite wire_app. reflexivity. Qed.
Lemma makes_mid a x b : makes (bare (a ++ SOf (MConn x) :: b)) = makes (bare (a ++ b)). Proof. rewrite !bare_app. change (bare (SOf (MConn x) :: b)) with (MConn x :: bare b). rewrite !makes_app. reflexivity. Qed.
Section Left_out.
Variables (Rel : ist -> ist -> Prop) (ok : cev -> bool).
Hypothesis St : forall x s s' t, ok x = true -> Rel s s' -> CStep s x t -> exists t', CStep s' x t' /\ Rel t t'.
Hypothesis Lv : forall s s', Rel s s' -> x_live s = x_live s'.
Lemma left_out x a : (forall s t, CStep s x t -> Rel t s) -> (forall i, decoded i [x] = false) -> forall b s, SRun (a ++ SOf (MConn x) :: b) s -> forallb ok (wire b) = true -> exists s', SRun (a ++ b) s' /\ Rel s s'.
Proof.
  intros Be Nd. induction b as [|e b IH] using rev_ind; intros s R K.
  - rewrite app_nil_r. destruct (srun_last _ _ _ R) as (s0 & R0 & M). exists s0. split; [exact R0|]. apply mrun_last in M as (s1 & M & S & _). rewrite (mrun_det _ _ _ M (srun_m _ _ R0)) in S. exact (Be _ _ S).
  - change (SOf (MConn x) :: b ++ [e]) with ((SOf (MConn x) :: b) ++ [e]) in R. rewrite app_assoc in R |- *. destruct (srun_last _ _ _ R) as (s0 & R0 & M). rewrite wire_app, forallb_app in K. apply andb_true_iff in K as [K1 K2]. destruct (IH _ R0 K1) as (s0' & R0' & Q). destruct e as [e|i].
    + apply mrun_last in M as (s1 & M & S). rewrite (mrun_det _ _ _ M (srun_m _ _ R0)) in S. destruct e as [src|n y|y].
      * destruct S as (-> & L & N). exists s0'. split; [|exact Q]. apply (mstep _ _ _ _ R0'). rewrite <- (Lv _ _ Q). auto.
      * destruct S as (S & C & L). cbn in K2. rewrite andb_true_r in K2. destruct (St _ _ _ _ K2 Q S) as (t' & S' & Q'). exists t'. split; [|exact Q']. apply (mstep _ _ _ _ R0'). split; [exact S'|]. split; [exact C|]. now rewrite makes_mid in L.
      * destruct S as (S & C). cbn in K2. rewrite andb_true_r in K2. destruct (St _ _ _ _ K2 Q S) as (t' & S' & Q'). exists t'. split; [|exact Q']. apply (mstep _ _ _ _ R0'). auto.
    + destruct M as (-> & L & D). exists s0'. split; [|exact Q]. apply S_apply; [exact R0'|now rewrite <- (Lv _ _ Q)|]. rewrite wire_mid in D. change (x :: wire b) with ([x] ++ wire b) in D. rewrite !decoded_app, Nd in D. now rewrite wire_app, decoded_app.
Qed.
End Left_out.

(** ** What comes *)
Definition comes (x : cev) : bool := match x with CX (XArrive AtClient _ _) | CEnd AtServer _ => true | _ => false end.
Lemma hidden_wire b : forallb hidden b = true -> forallb (fun x => negb (by_c AtServer x)) (wire b) = true.
Proof. induction b as [|[[| |x]|] b IH]; cbn; try discriminate; [reflexivity|]. intros H. apply andb_true_iff in H as [-> H]. exact (IH H). Qed.
Lemma hidden_own b : forallb hidden b = true -> own AtServer (wire b) = [].
Proof. intros H. apply hidden_wire in H. induction (wire b) as [|x l IH]; [reflexivity|]. cbn in *. apply andb_true_iff in H as [A H]. apply negb_true_iff in A. rewrite A. exact (IH H). Qed.
Lemma hidden_acts b e : forallb hidden b = true -> In e b -> acts e = false.
Proof. intros H I. pose proof (proj1 (forallb_forall _ _) H _ I) as Q. destruct e as [[| |x]|]; try discriminate Q. cbn in Q. apply negb_true_iff in Q. destruct x as [[]| |]; try reflexivity; exact Q. Qed.
Lemma shows_kinds s e : (shows s e = [] /\ hidden e = true) \/ (exists y, shows s e = [y] /\ (y = Did e /\ acts e = true \/ (forall d, y <> Did d) /\ exists x, e = SOf (MConn x) /\ comes x = true)).
Proof.
  destruct e as [[src|n c|[[[] i txt u fs|[] i m|[] i txt u|[] op j|[] i|[] i|[] i|[] y|[]]|[] i|[] i]]|i]; cbn;
    first [left; split; reflexivity|right; eexists; split; [reflexivity|first [left; split; reflexivity|right; split; [discriminate|eexists; split; reflexivity]]]].
Qed.
Lemma came_last h : forall s l y, SRun h s -> seen h = l ++ [y] -> (forall d, y <> Did d) -> exists a x b, h = a ++ SOf (MConn x) :: b /\ comes x = true /\ seen a = l /\ forallb hidden b = true.
Proof.
  induction h as [|e h IH] using rev_ind; intros s l y R E N; [destruct l; discriminate E|]. destruct (srun_last _ _ _ R) as (s0 & R0 & _). rewrite (seen_snoc _ _ _ R0) in E. destruct (shows_kinds s0 e) as [[Q H]|(z & Q & K)]; rewrite Q in E.
  - rewrite app_nil_r in E. destruct (IH _ _ _ R0 E N) as (a & x & b & -> & C & S & Hb). exists a, x, (b ++ [e]). split; [now rewrite <- app_assoc|]. split; [exact C|]. split; [exact S|]. rewrite forallb_app, Hb. cbn. now rewrite H.
  - apply app_inj_tail in E as [E ->]. destruct K as [[-> _]|(_ & x & -> & C)]; [destruct (N _ eq_refl)|]. exists h, x, []. auto.
Qed.
Lemma comes_own x : comes x = true -> by_c AtServer x = true /\ by_c AtClient x = false /\ xs [x] = match x with CX y => [y] | _ => [] end /\ (forall i, events AtServer i [x] = []) /\ (forall i, events AtClient i [x] = []) /\ (forall i w, ~ In (XFin w i) (xs [x])) /\ forall i, decoded i [x] = false.
Proof. destruct x as [[| [] | | | | | | |]| [] |]; try discriminate; intros _; repeat split; try reflexivity; cbn; intuition discriminate. Qed.
Lemma without_come a x b s : SRun (a ++ SOf (MConn x) :: b) s -> comes x = true -> forallb hidden b = true -> exists s', SRun (a ++ b) s'.
Proof.
  intros R C H. destruct (left_out Less (fun x => negb (by_c AtServer x)) (fun y s s' t Hy => less_step y s s' t (proj1 (negb_true_iff _) Hy)) (fun s s' Q => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Q)))))) x a) with (b := b) (s := s) as (s' & R' & _); [|exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (comes_own _ C)))))))|exact R|exact (hidden_wire _ H)|now exists s'].
  intros s0 t S. destruct S as [y t X|w i _ _ _ _|w i _]; [|unfold Less; auto 10|discriminate C]. destruct X; try discriminate C. destruct w; [|discriminate C]. unfold Less. cbn. repeat split.
Qed.
Lemma skip_events w i a x b : events w i [x] = [] -> events w i (a ++ x :: b) = events w i (a ++ b).
Proof. intros E. change (x :: b) with ([x] ++ b). now rewrite !events_app, E. Qed.
Lemma skip_fin w i a x b : ~ In (XFin w i) (xs [x]) -> (In (XFin w i) (xs (a ++ x :: b)) <-> In (XFin w i) (xs (a ++ b))).
Proof. intros N. change (x :: b) with ([x] ++ b). rewrite !xs_app, !in_app_iff. tauto. Qed.
Lemma in_front wa x wb c1 y c2 : own AtServer wb = [] -> by_c AtServer y = true -> y <> x -> wa ++ x :: wb = c1 ++ y :: c2 -> exists c3, wa = c1 ++ y :: c3 /\ c2 = c3 ++ x :: wb.
Proof.
  intros O B N E. apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]); destruct l as [|z l]; cbn in E2.
  - injection E2 as E2 _. congruence.
  - injection E2 as <- ->. eauto.
  - injection E2 as E2 _. congruence.
  - injection E2 as <- E2. exfalso. assert (I : In y (own AtServer wb)) by (apply filter_In; split; [rewrite E2; apply in_or_app; right; now left|exact B]). rewrite O in I. destruct I.
Qed.

Section Stays.
Variables (q : rule) (p : policy) (v : side -> level) (r : timing) (cfg : config).
Local Abbreviation D := (Duty3 q p v r cfg).
Lemma client_come a x b : comes x = true -> (Client_ p v r cfg (wire (a ++ SOf (MConn x) :: b)) <-> Client_ p v r cfg (wire (a ++ b))).
Proof.
  intros C. unfold Client_. rewrite <- (asks_own p (wire (a ++ _ :: b))), <- (asks_own p (wire (a ++ b))). assert (E : own AtClient (wire (a ++ SOf (MConn x) :: b)) = own AtClient (wire (a ++ b))); [|rewrite E; reflexivity].
  rewrite wire_mid, wire_app, !own_app. f_equal. cbn [own filter]. now rewrite (proj1 (proj2 (comes_own _ C))).
Qed.
Lemma duty_come a x b : comes x = true -> forallb hidden b = true -> D (a ++ b) -> D (a ++ SOf (MConn x) :: b).
Proof.
  intros C H K Cl. apply (proj1 (client_come a x b C)) in Cl. destruct (K Cl) as (A & S & An & O). clear K Cl. destruct (comes_own _ C) as (B1 & _ & _ & Ev & Ec & Nf & _). pose proof (hidden_own _ H) as Ob. split; [|split; [|split]].
  - intros a0 e b0 E Ae. apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]); destruct l as [|z l]; cbn in E2.
    + injection E2 as -> _. exfalso. destruct x as [[| [] | | | | | | |]| [] |]; discriminate C || discriminate Ae.
    + injection E2 as <- ->. apply (A a0 e (l ++ b)); [rewrite E1, <- app_assoc; reflexivity|exact Ae].
    + injection E2 as <- _. exfalso. destruct x as [[| [] | | | | | | |]| [] |]; discriminate C || discriminate Ae.
    + injection E2 as <- E2. exfalso. rewrite (hidden_acts b e H) in Ae; [discriminate Ae|]. rewrite E2. apply in_or_app. right. now left.
  - intros i Rq. destruct (S i Rq) as (m & N & F). exists m. split; [exact N|]. rewrite wire_app in F. rewrite wire_mid, skip_events by apply Ev. destruct F as [F1 F2]. split; [exact F1|]. intros I. apply F2. exact (proj1 (skip_fin _ _ _ _ _ (Nf _ _)) I).
  - intros i m c1 y c2 Rq N E Bd. rewrite wire_mid in E.
    assert (X : (exists txt u fs, y = XSay AtServer i txt u fs) \/ y = XFin AtServer i -> (((exists txt u fs, y = XSay AtServer i txt u fs) -> Goes_well p (HFH3Frames.Reply m) (events AtServer i (c1 ++ [CX y]))) /\ (y = XFin AtServer i -> accepted p (HFH3Frames.Reply m) (events AtServer i c1)))); [|split; intros P; apply X; auto].
    intros P. assert (By : by_c AtServer (CX y) = true) by (destruct P as [(? & ? & ? & ->)| ->]; reflexivity). assert (Ne : CX y <> x) by (intros <-; destruct P as [(? & ? & ? & ->)| ->]; discriminate C). destruct (in_front _ _ _ _ _ _ Ob By Ne E) as (c3 & E3 & _).
    apply (An i m c1 y (c3 ++ wire b) Rq N); [now rewrite wire_app, E3, <- app_assoc|]. destruct q; cbn in *; auto. now rewrite wire_app, <- (skip_events _ _ _ x), <- wire_mid by apply Ec.
  - intros i c1 c2 E. rewrite wire_mid in E. assert (Ne : CDone AtServer i <> x) by (intros <-; discriminate C). assert (By : by_c AtServer (CDone AtServer i) = true) by reflexivity. destruct (in_front _ _ _ _ _ _ Ob By Ne E) as (c3 & E3 & _). apply (O i c1 (c3 ++ wire b)). now rewrite wire_app, E3, <- app_assoc.
Qed.
Theorem duty3_stable : FSEarly.Stable view3 D.
Proof.
  intros h e (s & R) A S h' (s' & R') E. cbn [view3 FSEarly.v_act FSEarly.v_seen FSEarly.v_ev] in *. destruct (srun_last _ _ _ R) as (s0 & R0 & _). rewrite (seen_snoc _ _ _ R0) in E. destruct (shows_kinds s0 e) as [[Q _]|(y & Q & [[_ K]|[N _]])]; rewrite Q in E.
  - rewrite app_nil_r in E. exact (S h' (ex_intro _ _ R') E).
  - rewrite K in A. discriminate A.
  - destruct (came_last _ _ _ _ R' E N) as (a & x & b & -> & C & Ea & H). destruct (without_come _ _ _ _ R' C H) as (s1 & R1). apply (duty_come _ _ _ C H). apply S; [now exists s1|]. cbn. now rewrite (unseen_tail _ _ _ H R1).
Qed.

(** ** What such servers do *)
Definition Full_ (t : list wev) : Prop := FullMessageConf21 q p v r cfg t.
Definition under_ (t : list wev) : list sev := map SOf (inner t).
Lemma under_run_ t : Full_ t -> exists s, SRun (under_ t) s.
Proof. intros ((((s & W) & _) & _) & _). exists s. exact (proj1 (mrun_s _ _ (wrun_m _ _ W))). Qed.
Lemma under_wire t : Full_ t -> wire (under_ t) = conn t.
Proof. intros ((((s & W) & _) & _) & _). unfold wire, under_. now rewrite (proj2 (mrun_s _ _ (wrun_m _ _ W))). Qed.
Theorem kept_exact (P : list wev -> Prop) : ((forall B, Kept3 q p v r cfg B -> forall t, B (under_ t) -> Full_ t -> P t) <-> forall t, Full_ t -> Bound q p v r cfg (under_ t) -> P t) /\
  ((forall B, Kept3 q p v r cfg B -> FSEarly.One_way view3 B -> forall t, B (under_ t) -> Full_ t -> P t) <-> forall t, Full_ t -> Bound q p v r cfg (under_ t) -> P t).
Proof.
  assert (Sv : forall t, Full_ t -> Bound q p v r cfg (under_ t) -> exists B, Kept3 q p v r cfg B /\ FSEarly.One_way view3 B /\ B (under_ t)) by (intros t F Bd; exact (FSEarly.served view3 view3_lawful D _ duty3_stable (under_run_ _ F) Bd)).
  split; split; intros H.
  - intros t F Bd. destruct (Sv t F Bd) as (B & G & _ & I). exact (H B G t I F).
  - intros B G t I F. exact (H t F (proj2 (FSEarly.served_only view3 view3_lawful D B _ G I))).
  - intros t F Bd. destruct (Sv t F Bd) as (B & G & O & I). exact (H B G O t I F).
  - intros B G _ t I F. exact (H t F (proj2 (FSEarly.served_only view3 view3_lawful D B _ G I))).
Qed.
End Stays.

(** ** The same seen, the same kept *)
Lemma seen_act a e b : acts e = true -> exists w, seen (a ++ e :: b) = seen a ++ Did e :: w.
Proof. intros A. unfold seen. rewrite seen_app_. cbn [seen_]. rewrite (FSH3Serve.shows_act _ _ A). cbn. eauto. Qed.
Lemma told_own w c : Told_first w (own w c) <-> Told_first w c.
Proof.
  split.
  - intros H i c1 c2 E. assert (X : own w c = own w c1 ++ CDone w i :: own w c2) by (rewrite E, own_app; unfold own; cbn [filter by_c]; now rewrite same_self). pose proof (H _ _ _ X) as I. unfold own in I. now apply filter_In in I as [I _].
  - intros P i a b E. destruct (own_cut _ _ _ _ _ E) as (c1 & c2 & Ec & <-). unfold own. apply filter_In. split; [exact (P _ _ _ Ec)|apply same_self].
Qed.
Lemma told_front w a b : Told_first w (a ++ b) -> Told_first w a.
Proof. intros T i c1 c2 E. apply (T i c1 (c2 ++ b)). now rewrite E, <- app_assoc. Qed.
Section Same.
Variables (p : policy) (v : side -> level) (r : timing) (cfg : config).
Variables (h h' : list sev).
Hypothesis R : exists s, SRun h s.
Hypothesis R' : exists s, SRun h' s.
Hypothesis E : seen h' = seen h.
Lemma own_same : own AtServer (wire h') = own AtServer (wire h).
Proof. destruct R as (s & R0), R' as (s' & R1). now rewrite (seen_own _ _ R0), (seen_own _ _ R1), E. Qed.
Theorem acts_same : Acts_conf v r cfg h -> Acts_conf v r cfg h'.
Proof.
  intros A a e b Eh Ae. destruct (seen_act a e b Ae) as (w & Sw). rewrite <- Eh, E in Sw. destruct (act_split h R (seen a) e w Ae Sw) as (a1 & e1 & b1 & E1 & S1 & A1 & D1). injection D1 as ->. cbn in S1.
  destruct R as (s & R0), R' as (s' & R1). rewrite E1 in R0. rewrite Eh in R1. destruct (srun_front _ _ _ R0) as (s1 & R2), (srun_front _ _ _ R1) as (s2 & R3). apply (duty_blind _ _ _ _ _ _ _ _ R2 R3 S1). exact (A _ _ _ E1 A1).
Qed.
Theorem shaped_same : Shaped p (wire h) -> Shaped p (wire h').
Proof. intros S. apply shaped_own. rewrite own_same. now apply shaped_own. Qed.
Theorem answers_same q : q <> SentR -> Answers q p (wire h) -> Answers q p (wire h').
Proof. intros N A. apply (local_own q p _ N). rewrite own_same. now apply (local_own q p _ N). Qed.
Theorem told_same : Told_first AtServer (wire h) -> Told_first AtServer (wire h').
Proof. intros T. apply told_own. rewrite own_same. now apply told_own. Qed.
End Same.
Lemma told_out_of w c : (exists s, CRun c s) -> (forall w, Sound3 w (xs c)) -> Told_first w c -> Out_of w c.
Proof. intros (s & R) Sd T i c1 c2 E. exact (told_before _ _ _ _ _ _ R Sd E (T _ _ _ E)). Qed.

(** ** The end of the client's half, left out *)
Lemma wire_split h : forall c1 x c2, wire h = c1 ++ x :: c2 -> exists a e b, h = a ++ e :: b /\ wire a = c1 /\ wire [e] = [x] /\ wire b = c2.
Proof.
  induction h as [|e h IH]; intros c1 x c2 E; [destruct c1; discriminate E|]. change (e :: h) with ([e] ++ h) in E. rewrite wire_app in E. assert (K : wire [e] = [] \/ exists y, wire [e] = [y]) by (destruct e as [[]|]; cbn; eauto). destruct K as [K|(y & K)]; rewrite K in E.
  - destruct (IH _ _ _ E) as (a & e1 & b & -> & E1 & E2 & E3). exists (e :: a), e1, b. split; [reflexivity|]. split; [|auto]. change (e :: a) with ([e] ++ a). now rewrite wire_app, K.
  - destruct c1 as [|z c1]; cbn in E; injection E as -> E; [exists [], e, h; auto|]. destruct (IH _ _ _ E) as (a & e1 & b & -> & E1 & E2 & E3). exists (e :: a), e1, b. split; [reflexivity|]. split; [|auto]. change (e :: a) with ([e] ++ a). now rewrite wire_app, K, E1.
Qed.
Lemma fin_once c1 w i c2 s : CRun (c1 ++ CX (XFin w i) :: c2) s -> ~ In (XFin w i) (xs c1) /\ ~ In (XFin w i) (xs c2).
Proof.
  assert (One : forall c1 c2 s, CRun (c1 ++ CX (XFin w i) :: c2) s -> ~ In (XFin w i) (xs c1)).
  { intros a b s0 R I. change (CX (XFin w i) :: b) with ([CX (XFin w i)] ++ b) in R. rewrite app_assoc in R. destruct (crun_split _ _ _ R) as (s1 & R1). inversion R1 as [X|t s2 e s3 R2 S X Y]; [destruct a; discriminate X|]. apply app_inj_tail in X as [-> ->].
    pose proof (proj1 (flags_run _ _ (crun_x _ _ R2) _ _) I) as F. inversion S as [y s4 X| |]; subst. inversion X; subst. congruence. }
  intros R. split; [exact (One _ _ _ R)|]. intros I. destruct (in_xs_split _ _ I) as (a & b & ->). change (c1 ++ CX (XFin w i) :: a ++ CX (XFin w i) :: b) with (c1 ++ (CX (XFin w i) :: a) ++ CX (XFin w i) :: b) in R. rewrite app_assoc in R. apply (One _ _ _ R). rewrite xs_app. apply in_or_app. right. now left.
Qed.
Lemma seen_by_lanes l : forall s s', x_txt s = x_txt s' -> x_come s = x_come s' -> seen_ s l = seen_ s' l.
Proof.
  induction l as [|e l IH]; intros s s' T C; [reflexivity|]. cbn [seen_]. f_equal.
  - destruct e as [[| |x]|]; try reflexivity. destruct x as [x| |]; try reflexivity. destruct x as [| w ? ?| | | | | | |]; try reflexivity. destruct w; cbn; rewrite ?T, ?C; reflexivity.
  - apply IH; unfold after; destruct (xof e) as [x|]; try assumption; destruct x; cbn; now rewrite ?T, ?C.
Qed.
Lemma seen_unfin a i b : seen (a ++ SOf (MConn (CX (XFin AtClient i))) :: b) = seen (a ++ b).
Proof. unfold seen. rewrite !seen_app_. f_equal. cbn [seen_ shows acts by_c by_x same_side app]. now apply seen_by_lanes. Qed.
Lemma without_fin a i b s : SRun (a ++ SOf (MConn (CX (XFin AtClient i))) :: b) s -> ~ In (CEnd AtServer i) (wire b) -> exists s', SRun (a ++ b) s'.
Proof.
  intros R N. destruct (left_out (Open_at i) (no_told i) (open_step i) (fun s s' Q => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Q)))))) (CX (XFin AtClient i)) a) with (b := b) (s := s) as (s' & R' & _); [|reflexivity|exact R| |now exists s'].
  - intros s0 t S. inversion S as [y t0 X| |]; subst. inversion X; subst. unfold Open_at. cbn. repeat split. intros w j. unfold at_lane. destruct (same_side w AtClient && (j =? i)); [now rewrite orb_true_r|now rewrite orb_false_r].
  - apply forallb_forall. intros x I. destruct x as [|[] j|]; try reflexivity. cbn. apply negb_true_iff, Nat.eqb_neq. intros ->. exact (N I).
Qed.
Section Unfin.
Variables (i : nat) (l1 l2 : list xev).
Local Abbreviation f := (XFin AtClient i).
Lemma unfin_out p q m b w o : Out p q m b w (l1 ++ f :: l2) o -> Out p q m b w (l1 ++ l2) o.
Proof.
  revert o. induction l2 as [|e l IH] using rev_ind; intros o O.
  - rewrite app_nil_r. inversion O; try (exfalso; eapply app_cons_not_nil; eassumption); match goal with E : _ ++ [_] = _ ++ [_] |- _ => apply app_inj_tail in E as [<- E]; try discriminate E end; assumption.
  - change (f :: l ++ [e]) with ((f :: l) ++ [e]) in O. rewrite app_assoc in O |- *. inversion O; try (exfalso; eapply app_cons_not_nil; eassumption); match goal with E : _ ++ [_] = _ ++ [_] |- _ => apply app_inj_tail in E as [-> <-] end; econstructor; eauto.
Qed.
Lemma unfin_heard w j a b : heard w j (a ++ f :: b) = heard w j (a ++ b). Proof. now rewrite !heard_app. Qed.
Lemma unfin_in p q m b w o : In_ p q m b w (l1 ++ f :: l2) o -> In_ p q m b w (l1 ++ l2) o.
Proof.
  revert o. induction l2 as [|e l IH] using rev_ind; intros o O.
  - rewrite app_nil_r. inversion O; try (exfalso; eapply app_cons_not_nil; eassumption); match goal with E : _ ++ [_] = _ ++ [_] |- _ => apply app_inj_tail in E as [<- E]; try discriminate E end; assumption.
  - change (f :: l ++ [e]) with ((f :: l) ++ [e]) in O. rewrite app_assoc in O |- *. inversion O; try (exfalso; eapply app_cons_not_nil; eassumption); match goal with E : _ ++ [_] = _ ++ [_] |- _ => apply app_inj_tail in E as [-> <-] end; rewrite ?unfin_heard; econstructor; eauto.
Qed.
End Unfin.
Lemma unfin_step o v r c b d e i a b' x : step_ok_ o v r c b d e AtClient (a ++ CX (XFin AtClient i) :: b') x = step_ok_ o v r c b d e AtClient (a ++ b') x.
Proof.
  destruct x as [x|u j|u j]; cbn [step_ok_]; try reflexivity; [destruct x; try reflexivity|]; unfold say_ok, read_ok, said_kind, heard_kind, ctl_said, ctl_heard, set_said, byes_said, byes_heard; cbv zeta; rewrite ?xs_app; change (xs (CX (XFin AtClient i) :: b')) with (XFin AtClient i :: xs b');
    rewrite ?said_app, ?heard_app, ?existsb_app, ?flat_map_app; reflexivity.
Qed.
Lemma unfin_each o v r c b d e i : forall l2 a l1, each (step_ok_ o v r c b d e AtClient) a (l1 ++ CX (XFin AtClient i) :: l2) = true -> each (step_ok_ o v r c b d e AtClient) a (l1 ++ l2) = true.
Proof.
  assert (K : forall z l y, each (step_ok_ o v r c b d e AtClient) (z ++ CX (XFin AtClient i) :: y) l = each (step_ok_ o v r c b d e AtClient) (z ++ y) l).
  { intros z. induction l as [|x l IH]; intros y; [reflexivity|]. cbn [each]. rewrite unfin_step, <- !app_assoc. cbn [app]. now rewrite IH. }
  intros l2 a l1. rewrite !each_app. cbn [each]. rewrite !andb_true_iff. intros (A & _ & C). split; [exact A|]. rewrite K, app_nil_r in C. exact C.
Qed.
Theorem end_unfin o v r cfg i l1 l2 : EndConf_ o v r cfg AtClient (l1 ++ CX (XFin AtClient i) :: l2) -> EndConf_ o v r cfg AtClient (l1 ++ l2).
Proof.
  unfold EndConf_. destruct (cfg AtClient) as [d e]. rewrite !xs_app. change (xs (CX (XFin AtClient i) :: l2)) with (XFin AtClient i :: xs l2). intros (c & b & (p & q & z & O) & (p' & q' & z' & I) & F & E & S). exists c, b.
  split; [exists p, q, z; exact (unfin_out _ _ _ _ _ _ _ _ _ O)|]. split; [exists p', q', z'; exact (unfin_in _ _ _ _ _ _ _ _ _ I)|]. split; [|split; [|exact (unfin_each _ _ _ _ _ _ _ _ _ _ _ S)]].
  - intros t1 t2 id f j txt blk Q J. apply app_eq_app in Q as (l & [[E1 E2]|[E1 E2]]).
    + destruct l as [|y l]; cbn in E2.
      * apply (F (xs l1 ++ [XFin AtClient i]) t2 id f j txt blk); [rewrite <- app_assoc, E2; reflexivity|exact J].
      * injection E2 as <- ->. apply (F t1 (l ++ XFin AtClient i :: xs l2) id f j txt blk); [rewrite E1, <- app_assoc; reflexivity|]. apply in_or_app. apply in_app_or in J as [J|J]; [now left|right; now right].
    + apply (F (xs l1 ++ XFin AtClient i :: l) t2 id f j txt blk); [rewrite E2, <- app_assoc; reflexivity|exact J].
  - intros t1 t2 Q U. apply app_eq_app in Q as (l & [[E1 E2]|[E1 E2]]).
    + apply (E t1 (l ++ XFin AtClient i :: xs l2)); [rewrite E1, <- app_assoc; reflexivity|exact U].
    + subst t1. destruct (E (xs l1 ++ XFin AtClient i :: l) t2) as (p0 & q0 & o0 & O0); [rewrite E2, <- app_assoc; reflexivity|intros sid pairs; rewrite unfin_heard; apply U|]. exists p0, q0, o0. exact (unfin_out _ _ _ _ _ _ _ _ _ O0).
Qed.

(** ** What an independent server has to keep *)
Section Keeps.
Variables (q : rule) (p : policy) (v : side -> level) (r : timing) (cfg : config).
Local Abbreviation D := (Duty3 q p v r cfg).
Local Abbreviation Full := (Full_ q p v r cfg).
Local Abbreviation Bd := (Bound q p v r cfg).
(** Every execution that looks the same, with a client that conforms,
    answers as it should. *)
Definition Fits_all (h : list sev) : Prop := forall h', (exists s, SRun h' s) -> seen h' = seen h -> Client_ p v r cfg (wire h') -> Answers q p (wire h').
Lemma full_client t a b : Full t -> under_ t = a ++ b -> Client_ p v r cfg (wire a) /\ EndConf (v AtServer) r cfg AtServer (own AtServer (wire a)) /\ Shaped p (wire a) /\ Answers q p (wire a) /\ Out_of AtServer (wire a).
Proof.
  intros F E. pose proof (under_wire _ _ _ _ _ _ F) as W. destruct (under_run_ _ _ _ _ _ _ F) as (s & R). destruct F as (((_ & _ & C) & A & S & An) & O). rewrite <- W, E, wire_app in *. apply srun_c in R. rewrite wire_app in R.
  split; [split; [specialize (C AtClient); rewrite own_app in C; exact (end_front _ _ _ _ _ _ C)|exact (asks_front _ _ _ _ R A)]|]. split; [specialize (C AtServer); rewrite own_app in C; exact (end_front _ _ _ _ _ _ C)|].
  split; [exact (shaped_front _ _ _ _ R S)|]. split; [exact (answers_front _ _ _ _ An)|]. exact (fun i c1 c2 Ec => full_front _ _ O AtServer i c1 c2 Ec).
Qed.
Lemma full_acts t a b : Full t -> under_ t = a ++ b -> Acts_conf v r cfg a.
Proof.
  intros F E x e y -> _. apply (full_client t (x ++ [e]) (y ++ b) F). rewrite E, <- !app_assoc. reflexivity.
Qed.
Lemma is_told i c : In (CEnd AtServer i) c \/ ~ In (CEnd AtServer i) c.
Proof.
  destruct (existsb (fun x => match x with CEnd AtServer j => j =? i | _ => false end) c) eqn:Q.
  - left. apply existsb_exists in Q as (x & I & H). destruct x as [|[] j|]; try discriminate H. apply Nat.eqb_eq in H as ->. exact I.
  - right. intros I. apply Bool.diff_true_false. rewrite <- Q. symmetry. apply existsb_exists. eexists. split; [exact I|apply Nat.eqb_refl].
Qed.
Lemma conn_event a e b s x : SRun (a ++ e :: b) s -> wire [e] = [x] -> carries x = false -> e = SOf (MConn x).
Proof.
  intros R W C. change (e :: b) with ([e] ++ b) in R. rewrite app_assoc in R. destruct (srun_front _ _ _ R) as (s1 & R1). destruct (srun_last _ _ _ R1) as (s0 & _ & M). destruct e as [[src|n y|y]|j]; try discriminate W; injection W as ->; [|reflexivity].
  apply mrun_last in M as (s2 & _ & _ & K & _). congruence.
Qed.
(** A server that is not told of the end cannot know of it, so it cannot
    declare the request whole. *)
Theorem bound_told t : Full t -> Bd (under_ t) -> Told_first AtServer (conn t).
Proof.
  intros F B i c1 c2 E. destruct (is_told i c1) as [Y|N]; [exact Y|exfalso]. rewrite <- (under_wire _ _ _ _ _ _ F) in E. destruct (under_run_ _ _ _ _ _ _ F) as (s & R).
  destruct (wire_split _ _ _ _ E) as (a & e & b & Eh & Wa & We & _). assert (Eh' : under_ t = (a ++ [e]) ++ b) by (rewrite Eh, <- app_assoc; reflexivity). rewrite Eh' in R. destruct (srun_front _ _ _ R) as (s1 & R1).
  destruct (full_client t _ _ F Eh') as ((Ce & Ca) & _ & _ & _ & O). assert (Wd : wire (a ++ [e]) = c1 ++ [CDone AtServer i]) by now rewrite wire_app, Wa, We. rewrite Wd in O. destruct (O i c1 [] eq_refl) as [Fin _]. cbn [opposite] in Fin.
  destruct (in_xs_split _ _ Fin) as (d1 & d2 & Ed). rewrite <- Wa in Ed. destruct (wire_split _ _ _ _ Ed) as (a1 & f & a2 & Ea & Wa1 & Wf & Wa2). subst a. rewrite <- app_assoc in R1. cbn [app] in R1.
  pose proof (conn_event _ _ _ _ _ R1 Wf eq_refl) as ->. assert (Nt : ~ In (CEnd AtServer i) (wire (a2 ++ [e]))).
  { rewrite wire_app, We. intros I. apply in_app_or in I as [I|[I|[]]]; [|discriminate I]. apply N. rewrite <- Wa, wire_mid. apply in_or_app. right. now right. }
  destruct (without_fin _ _ _ _ R1 Nt) as (s2 & R2). rewrite <- app_assoc in Wd, Ce, Ca. cbn [app] in Wd, Ce, Ca. rewrite wire_mid in Ce, Ca.
  assert (S : D (a1 ++ a2 ++ [e])).
  { apply (B (a1 ++ SOf (MConn (CX (XFin AtClient i))) :: a2 ++ [e]) b); [rewrite Eh; repeat (rewrite <- app_assoc; cbn [app]); reflexivity|now exists s2|]. cbn. symmetry. apply seen_unfin. }
  assert (Cl : Client_ p v r cfg (wire (a1 ++ a2 ++ [e]))).
  { rewrite wire_app. split.
    - rewrite own_app in Ce |- *. exact (end_unfin _ _ _ _ i _ _ Ce).
    - intros j Rq. destruct (Ca j Rq) as [G1 G2]. rewrite skip_events in G1, G2 by reflexivity. split; [exact G1|]. intros I. apply G2. change (?x :: ?y) with ([x] ++ y). rewrite !xs_app in *. rewrite !in_app_iff in *. tauto. }
  destruct (S Cl) as (_ & _ & _ & O'). destruct (O' i (wire a1 ++ wire a2) []) as [Fin' _]; [now rewrite !wire_app, We, <- app_assoc|]. cbn [opposite] in Fin'.
  apply srun_c in R1. rewrite wire_mid in R1. destruct (fin_once _ _ _ _ _ R1) as [N1 N2]. rewrite wire_app, xs_app in N2. rewrite xs_app in Fin'. apply in_app_or in Fin' as [I|I]; [exact (N1 I)|]. apply N2. apply in_or_app. now left.
Qed.
Theorem bound_split t : Full t -> (Bd (under_ t) <-> Told_first AtServer (conn t) /\ FSEarly.Always view3 Fits_all (under_ t)).
Proof.
  intros F. split.
  - intros B. split; [exact (bound_told t F B)|]. intros a b E h' R' S Cl. exact (proj1 (proj2 (proj2 (B a b E h' R' S Cl)))).
  - intros (T & A) a b E h' R' S Cl. cbn [view3 FSEarly.v_ev FSEarly.v_seen FSEarly.v_run] in *. destruct (under_run_ _ _ _ _ _ _ F) as (s & R). rewrite E in R. destruct (srun_front _ _ _ R) as (s1 & R1). pose proof (ex_intro (fun s => SRun a s) _ R1) as Ra.
    destruct (full_client t a b F E) as (_ & Es & Sh & _ & _). split; [exact (acts_same _ _ _ _ _ Ra R' S (full_acts t a b F E))|]. split; [exact (shaped_same _ _ _ Ra R' S Sh)|]. split; [exact (A a b E h' R' S Cl)|].
    rewrite <- (own_same _ _ Ra R' S) in Es. destruct R' as (s' & R'). pose proof (srun_c _ _ R') as Rc. apply told_out_of; [now exists s'|exact (conf_sound _ _ _ _ (ends_conf _ _ _ _ _ Rc (proj1 Cl) Es))|].
    refine (told_same _ _ Ra (ex_intro _ _ R') S _). rewrite <- (under_wire _ _ _ _ _ _ F), E, wire_app in T. exact (told_front _ _ _ T).
Qed.
End Keeps.

(** ** By the rule on the method *)
Theorem bound_local q p v r cfg t : q <> SentR -> Full_ q p v r cfg t -> (Bound q p v r cfg (under_ t) <-> Told_first AtServer (conn t)).
Proof.
  intros N F. rewrite (bound_split _ _ _ _ _ _ F). split; [intros [T _]; exact T|]. intros T. split; [exact T|]. intros a b E h' R' S _. destruct (under_run_ _ _ _ _ _ _ F) as (s & R). rewrite E in R. destruct (srun_front _ _ _ R) as (s1 & R1).
  exact (answers_same _ _ _ (ex_intro _ _ R1) R' S q N (proj1 (proj2 (proj2 (proj2 (full_client _ _ _ _ _ t a b F E)))))).
Qed.
Lemma cautious_full p v r cfg t : Full_ CautiousR p v r cfg t -> Full_ SentR p v r cfg t.
Proof. intros ((C & A & S & An) & O). split; [|exact O]. split; [exact C|]. split; [exact A|]. split; [exact S|]. exact (cautious_sent _ _ (conf21_sound _ _ _ _ C AtClient) An). Qed.
Theorem cautious_bound p v r cfg t : Full_ CautiousR p v r cfg t -> Told_first AtServer (conn t) -> Bound SentR p v r cfg (under_ t).
Proof.
  intros F T. apply (bound_split _ _ _ _ _ _ (cautious_full _ _ _ _ _ F)). split; [exact T|]. intros a b E h' R' S Cl. destruct (under_run_ _ _ _ _ _ _ F) as (s & R). rewrite E in R. destruct (srun_front _ _ _ R) as (s1 & R1). pose proof (ex_intro (fun s => SRun a s) _ R1) as Ra.
  destruct (full_client _ _ _ _ _ t a b F E) as (_ & Es & _ & An & _). rewrite <- (own_same _ _ Ra R' S) in Es. pose proof R' as (s' & R0). apply cautious_sent; [exact (conf_sound _ _ _ _ (ends_conf _ _ _ _ _ (srun_c _ _ R0) (proj1 Cl) Es) AtClient)|].
  exact (answers_same _ _ _ Ra R' S CautiousR ltac:(discriminate) An).
Qed.

(** ** What has come is as good as known *)
(** [es]: acts by which the server would have the method of stream [i]. *)
Definition Could_know (v : side -> level) r cfg (h : list sev) (i : nat) (m : bytes) : Prop := exists es s, SRun (h ++ es) s /\ forallb acts es = true /\ forallb (fun x => negb (by_c AtClient x)) (wire es) = true /\
  EndConf (v AtServer) r cfg AtServer (own AtServer (wire (h ++ es))) /\ Knows (wire (h ++ es)) i m.
Lemma own_none w c : forallb (fun x => negb (by_c w x)) c = true -> own w c = [].
Proof. induction c as [|x c IH]; [reflexivity|]. cbn. intros H. apply andb_true_iff in H as [A H]. apply negb_true_iff in A. rewrite A. exact (IH H). Qed.
Theorem could_same p v r cfg h h' i m : Could_know v r cfg h i m -> (exists s, SRun h s) -> (exists s, SRun h' s) -> seen h' = seen h -> Client_ p v r cfg (wire h') -> method_of (events AtClient i (wire h')) = Some m.
Proof.
  intros (es & s & Re & A & Nc & Es & K) R R' S (Ec & _). destruct every_run as [Sv Id]. destruct (proj1 (not_come_blind _ Sv Id es h h' R R' (eq_sym S) A) (ex_intro _ s Re)) as (s' & Re').
  assert (Se : seen (h' ++ es) = seen (h ++ es)).
  { pose proof (FSEarly.seen_acts view3 view3_lawful es h (ex_intro _ s Re) A) as Q1. pose proof (FSEarly.seen_acts view3 view3_lawful es h' (ex_intro _ s' Re') A) as Q2. exact (eq_trans Q2 (eq_trans (f_equal (fun z => z ++ map Did es) S) (eq_sym Q1))). }
  pose proof (own_same _ _ (ex_intro _ s Re) (ex_intro _ s' Re') Se) as Ow. rewrite <- Ow in Es. apply knows_own in K. rewrite <- Ow in K. apply (proj1 (knows_own _ _ _)) in K.
  assert (Oc : own AtClient (wire (h' ++ es)) = own AtClient (wire h')) by (rewrite wire_app, own_app, (own_none _ _ Nc); apply app_nil_r). rewrite <- Oc in Ec.
  pose proof (method_same _ _ _ (conf_sound _ _ _ _ (ends_conf _ _ _ _ _ (srun_c _ _ Re') Ec Es) AtClient) K) as M. now rewrite <- events_own, Oc, events_own in M.
Qed.
(** It has said something on [i], or ended it. *)
Definition Answered (i : nat) (c : list cev) : Prop := events AtServer i c <> [] \/ In (XFin AtServer i) (xs c).
Theorem arrived_bound p v r cfg t : Full_ SentR p v r cfg t -> Told_first AtServer (conn t) ->
  (forall a b i, under_ t = a ++ b -> is_req i -> Answered i (wire a) -> exists m, Could_know v r cfg a i m) -> Bound SentR p v r cfg (under_ t).
Proof.
  intros F T K. apply (bound_split _ _ _ _ _ _ F). split; [exact T|]. intros a b E h' R' S Cl. destruct (under_run_ _ _ _ _ _ _ F) as (s & R). rewrite E in R. destruct (srun_front _ _ _ R) as (s1 & R1). pose proof (ex_intro (fun s => SRun a s) _ R1) as Ra.
  destruct (full_client _ _ _ _ _ t a b F E) as (Ca & _ & _ & An & _). pose proof (own_same _ _ Ra R' S) as Ow. destruct R' as (s' & R'). apply (sent_by _ _ s' (srun_c _ _ R')). intros i m Rq N M.
  assert (Ev : events AtServer i (wire h') = events AtServer i (wire a)) by now rewrite <- events_own, Ow, events_own. assert (Fn : In (XFin AtServer i) (xs (wire h')) <-> In (XFin AtServer i) (xs (wire a))) by now rewrite <- fin_own, Ow, fin_own.
  rewrite Ev. assert (Me : Answered i (wire a) -> method_of (events AtClient i (wire a)) = Some m).
  { intros X. destruct (K a b i E Rq X) as (m0 & Cm). pose proof (could_same p _ _ _ _ _ _ _ Cm Ra (ex_intro _ s' R') S Cl) as M'. rewrite M in M'. injection M' as <-. exact (could_same p _ _ _ _ _ _ _ Cm Ra Ra eq_refl Ca). }
  split.
  - intros Nn. exact (answers_well _ _ _ _ An Rq (Me (or_introl Nn)) N Nn).
  - intros I. apply Fn in I. exact (answers_right _ _ _ _ An Rq I (Me (or_intror I)) N (ex_intro _ s1 (srun_c _ _ R1))).
Qed.

(** ** What a response is registered for *)
(** A response is made for the request of stream [j] once octets of [j]
    have come, and written on the stream it was made for.  Of [seen], so
    any server can keep to it. *)
Definition Rule_ (v : list sight) (a : sight) : Prop := match a with
  | Did (SOf (MMake (Some j))) => k_in j v <> []
  | Did (SOf (MPut n (CX (XSay _ i _ _ _)))) => nth_error (k_makes v) n = Some (Some i)
  | _ => True end.
Definition Filed (h : list sev) : Prop := FSEarly.Obeys view3 Rule_ h.
Lemma bare_cut h : forall m1 e m2, bare h = m1 ++ e :: m2 -> exists a b, h = a ++ SOf e :: b /\ bare a = m1.
Proof.
  induction h as [|x h IH]; intros m1 e m2 E; [destruct m1; discriminate E|]. destruct x as [x|i]; cbn in E.
  - destruct m1 as [|y m1]; injection E as -> E; [exists [], h; auto|]. destruct (IH _ _ _ E) as (a & b & -> & <-). exists (SOf y :: a), b. auto.
  - destruct (IH _ _ _ E) as (a & b & -> & <-). exists (SApply i :: a), b. auto.
Qed.
Theorem filed_fine h : Filed h -> Own_stream (bare h) /\ Timely_open (bare h).
Proof.
  intros ((s & R) & O). cbn [view3 FSEarly.v_act FSEarly.v_seen FSEarly.v_did] in O. split.
  - intros i a src (n & (t1 & txt & u & fs & t2 & E & _) & N). destruct (bare_cut _ _ _ _ E) as (x & y & Eh & Ex). specialize (O x _ y Eh eq_refl). cbn in O. rewrite Eh in R. destruct (srun_front _ _ _ R) as (s0 & R0). rewrite <- (kn_makes _ _ _ (known_ _ _ R0)) in O.
    rewrite Eh, bare_app, makes_app in N. rewrite (nth_kept _ _ _ _ O) in N. now injection N as <-.
  - intros m1 j m2 E. destruct (bare_cut _ _ _ _ E) as (x & y & Eh & Ex). specialize (O x _ y Eh eq_refl). cbn in O. rewrite Eh in R. destruct (srun_front _ _ _ R) as (s0 & R0). rewrite <- (kn_in _ _ _ (known_ _ _ R0)) in O.
    rewrite <- Ex. fold (wire x). unfold FSJoinGap.Opened. intros Z. destruct (carried _ _ (crun_x _ _ (srun_c _ _ R0)) AtClient j) as [T _ _ _]. fold (wire x) in Z. rewrite Z in T. cbn in T. apply O. rewrite T. apply firstn_nil.
Qed.
Section Source.
Variables (q : rule) (p : policy) (v : side -> level) (r : timing) (cfg : config).
Theorem filed_exact (P : list wev -> Prop) : (forall B, Kept3 q p v r cfg B -> (forall h, B h -> Filed h) -> forall t, B (under_ t) -> Full_ q p v r cfg t -> P t) <->
  forall t, Full_ q p v r cfg t -> Bound q p v r cfg (under_ t) -> Filed (under_ t) -> P t.
Proof.
  split.
  - intros H t F Bd Fd. destruct (FSEarly.served view3 view3_lawful (Duty3 q p v r cfg) _ (duty3_stable _ _ _ _ _) (under_run_ _ _ _ _ _ _ F) Bd) as (B & (Sv & I & D) & _ & Bt). destruct (FSEarly.obeys_server view3 view3_lawful Rule_) as [So Io].
    apply (H (fun h => B h /\ Filed h)); [|intros h [_ X]; exact X|exact (conj Bt Fd)|exact F]. split; [|split; [|intros h [X _]; exact (D h X)]].
    + destruct Sv as [A1 A2 A3 A4], So as [B1 B2 B3 B4]. split; [exact (conj A1 B1)|intros h [X _]; exact (A2 h X)|intros a b [X Y]; exact (conj (A3 a b X) (B3 a b Y))|intros h e [X Y] N Re; exact (conj (A4 h e X N Re) (B4 h e Y N Re))].
    + intros h1 h2 e e' [X1 Y1] [X2 Y2] E A A' Q [X3 Y3] Re. split; [exact (I h1 h2 e e' X1 X2 E A A' Q X3 Re)|exact (Io h1 h2 e e' Y1 Y2 E A A' Q Y3 Re)].
  - intros H B G Fl t I F. exact (H t F (proj2 (FSEarly.served_only view3 view3_lawful _ B _ G I)) (Fl _ I)).
Qed.
End Source.
Definition ruleb (v : list sight) (e : sev) : bool := match e with
  | SOf (MMake (Some j)) => negb (len (k_in j v) =? 0)
  | SOf (MPut n (CX (XSay _ i _ _ _))) => match nth_error (k_makes v) n with Some (Some j) => j =? i | _ => false end
  | _ => true end.
Definition filedb (h : list sev) : bool := forallb (fun n => match skipn n h with e :: _ => ruleb (seen (firstn n h)) e | [] => true end) (seq 0 (len h)).
Lemma filedb_ok h : (exists s, SRun h s) -> filedb h = true -> Filed h.
Proof.
  intros R H. split; [exact R|]. cbn [view3 FSEarly.v_act FSEarly.v_seen FSEarly.v_did]. intros a e b -> _. unfold filedb in H. rewrite forallb_forall in H. specialize (H (len a)). rewrite length_app, in_seq in H. cbn in H. specialize (H ltac:(lia)).
  rewrite skipn_app, skipn_all, Nat.sub_diag, firstn_app, firstn_all, Nat.sub_diag in H. cbn [skipn firstn app] in H. rewrite app_nil_r in H.
  destruct e as [[[j|]|n x|x]|j]; cbn in *; try exact I.
  - intros Z. rewrite Z in H. discriminate H.
  - destruct x as [[]| |]; try exact I. destruct (nth_error _ n) as [[j|]|]; try discriminate H. now apply Nat.eqb_eq in H as ->.
Qed.

(** ** For SK *)
Definition ServersM3 q p v r cfg (P : list wev -> Prop) : Prop := forall B, Kept3 q p v r cfg B -> forall t, B (under_ t) -> Full_ q p v r cfg t -> P t.
Theorem servers3_msg q p v r cfg P : ServersM3 q p v r cfg P <-> forall t, Full_ q p v r cfg t -> Bound q p v r cfg (under_ t) -> P t.
Proof. exact (proj1 (kept_exact q p v r cfg P)). Qed.
Corollary servers3_known q p v r cfg P : q <> SentR -> (ServersM3 q p v r cfg P <-> forall t, Full_ q p v r cfg t -> Told_first AtServer (conn t) -> P t).
Proof. intros N. rewrite servers3_msg. split; intros H t F T; apply (H t F); now apply (bound_local _ _ _ _ _ _ N F). Qed.
Corollary within_servers3 q p v r cfg P : (forall t, Full_ q p v r cfg t -> P t) -> ServersM3 q p v r cfg P.
Proof. intros W. apply servers3_msg. auto. Qed.
