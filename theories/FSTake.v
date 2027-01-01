(** * FS-V-C: what was taken, and what is on record as taken (FS89-FS94)

    SD 2.2 judges the sources on record.  Here two executions are set side
    by side that differ in nothing but the takings: one has those that were
    ([s]), the other at least those ([t]).  The definitions are those of
    [FSFinal]; none is changed.

    - [Widens] (FS89): event by event the same, at the same place; only that
      for an octet made by an event [t] may name more.  [No_less]: nothing on
      record may become anything; [Some l] only what has all of [l], so that
      [Some []], taken from nothing, never becomes [None], not known;
    - [Soon_at], [Bad_at]: what is wrong with one taking, if it was: a
      matter of the connections, of what the requests were sent for and of
      the moment the octet was made, and not of the other takings
      ([bad_same]).  [desync_by]: SD 2.2 has a desync exactly where one is on
      a connection by itself or a taking on record is such a one.
      [early_by]: in particular [Early] is fixed by the takings and the place
      of the octets they are of;
    - [drew_wide], [sent_wide], [mis_wide], [early_wide] (FS90): each part
      by itself.  [sentf_flips]: [SentF] does not go along: more takings may
      take a request from the client's to nobody's;
    - [viol_wide], [core_wide] (FS91): more takings, and a desync stays;
    - [source_wide] (FS92): whatever was really taken has the right source;
    - [viol_back], [viol_extra], [viol_same] (FS93): a desync in [t] is one
      in [s] exactly where it is on a connection or a wrong taking is one
      that was; the verdicts agree if no wrong taking was added;
    - [real22], [Registers22] (FS94): as [TRLinkReal.Registers], for SD 2.2:
      a program's own facts, with one more: for which requests upstream it
      passed on an answer too soon.  [registered22_safe],
      [registered22_back], [registered22_same], [registered22_source];
      [widens_registers]: an execution with the real takings is such a
      program.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRLink TRLinkReal FSJoin FSFinal.
Import ListNotations.
Set Default Goal Selector "!".

(** [None]: nothing is known.  [Some []]: taken from nothing. *)
Definition No_less {A} (r r' : option (list A)) : Prop := match r with None => True | Some l => exists l', r' = Some l' /\ incl l l' end.
Lemma no_less_refl {A} (r : option (list A)) : No_less r r.
Proof. destruct r as [l|]; [exists l; split; [reflexivity|apply incl_refl]|exact I]. Qed.
Lemma no_less_trans {A} (r s w : option (list A)) : No_less r s -> No_less s w -> No_less r w.
Proof. destruct r as [l|]; [|now intros]. intros (l1 & -> & H1) (l2 & -> & H2). exists l2. split; [reflexivity|exact (incl_tran H1 H2)]. Qed.
(** What is declared stays declared; what is not known is less than it. *)
Lemma no_less_none {A} (r : option (list A)) : No_less r None <-> r = None.
Proof. destruct r; split; [intros (l' & [=] & _)|discriminate|reflexivity|now intros]. Qed.
Lemma none_least {A} (r : option (list A)) : No_less None r. Proof. exact I. Qed.

Section Take.
Variables (a b : engine) (sa : list (g_ev a) -> side (g_L a) (g_X a)) (sb : list (g_ev b) -> side (g_L b) (g_X b)).
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
Hypothesis La' : Lawful (with_side a sa).
Hypothesis Lb' : Lawful (with_side b sb).
Hypothesis Wa : Wider a sa.
Local Abbreviation D t := (sa (dn a b t)).
Local Abbreviation U t := (fun c => sb (ups a b c t)).
Local Abbreviation jev := (jev a b).
Local Abbreviation Viol_ := (FL_desync a b sa sb).
Local Abbreviation Soon_ := (Early a b sa sb).
Local Abbreviation takes_ := (g_X a -> nat -> nat -> g_X b -> nat -> Prop).

(** ** FS89: the same execution, with more takings on record *)
Inductive Wide_ev (l : list (g_ev a)) : jev -> jev -> Prop :=
| WE_dn e ds ds' : (forall x p, New_made a l e x p -> No_less (ds x p) (ds' x p)) -> Wide_ev l (JDn a b e ds) (JDn a b e ds')
| WE_up c e o o' : (forall j, o j = o' j) -> Wide_ev l (JUp a b c e o) (JUp a b c e o').
Inductive Widens : list jev -> list jev -> Prop :=
| W_here : Widens [] []
| W_next s t x y : Widens s t -> Wide_ev (dn a b s) x y -> Widens (s ++ [x]) (t ++ [y]).
Lemma widens_refl t : Widens t t.
Proof. induction t as [|e t IH] using rev_ind; constructor; [exact IH|]. destruct e; constructor; [intros; apply no_less_refl|reflexivity]. Qed.
Lemma widens_conns s t : Widens s t -> dn a b s = dn a b t /\ forall c, ups a b c s = ups a b c t.
Proof.
  induction 1 as [|s t x y W [Ed Eu] V]; [auto|]. split; [rewrite !dn_app, Ed|intros c; rewrite !ups_app, Eu]; destruct V; reflexivity.
Qed.
Lemma widens_length s t : Widens s t -> List.length s = List.length t.
Proof. induction 1 as [|s t x y W IH V]; [reflexivity|]. rewrite !length_app, IH. reflexivity. Qed.
Lemma widens_trans s t u : Widens s t -> Widens t u -> Widens s u.
Proof.
  intros W. revert u. induction W as [|s t x y W IH V]; intros u W'; [exact W'|]. inversion W' as [E|t0 u0 y0 z W0 V0 E E']; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. constructor; [now apply IH|].
  destruct V as [e ds ds' H|c e o o' H]; inversion V0; subst; constructor; [|intros j; etransitivity; eauto]. intros x p N. eapply no_less_trans; [now apply H|]. match goal with K : forall _ _, New_made _ _ _ _ _ -> _ |- _ => apply K end. now rewrite <- (proj1 (widens_conns _ _ W)).
Qed.
(** An event of the one is at the same place in the other. *)
Lemma widens_split s1 x s2 t : Widens (s1 ++ x :: s2) t -> exists t1 y t2, t = t1 ++ y :: t2 /\ Widens s1 t1 /\ Wide_ev (dn a b s1) x y.
Proof.
  revert t. induction s2 as [|z s2 IH] using rev_ind; intros t W.
  - inversion W as [E|s t0 x0 y W0 V E E']; [destruct s1; discriminate E|]. apply app_inj_tail in E as [-> ->]. exists t0, y, []. auto.
  - rewrite app_comm_cons, app_assoc in W. inversion W as [E|s t0 x0 y W0 V E E']; [destruct (s1 ++ x :: s2); discriminate E|]. apply app_inj_tail in E as [-> ->]. destruct (IH _ W0) as (t1 & y1 & t2 & -> & H). exists t1, y1, (t2 ++ [y]). split; [now rewrite <- app_assoc|exact H].
Qed.
Lemma widens_split_back s t1 y t2 : Widens s (t1 ++ y :: t2) -> exists s1 x s2, s = s1 ++ x :: s2 /\ Widens s1 t1 /\ Wide_ev (dn a b s1) x y.
Proof.
  revert s. induction t2 as [|z t2 IH] using rev_ind; intros s W.
  - inversion W as [E E'|s0 t0 x y0 W0 V E E']; [destruct t1; discriminate E'|]. apply app_inj_tail in E' as [-> ->]. exists s0, x, []. auto.
  - rewrite app_comm_cons, app_assoc in W. inversion W as [E E'|s0 t0 x y0 W0 V E E']; [destruct (t1 ++ y :: t2); discriminate E'|]. apply app_inj_tail in E' as [-> ->]. destruct (IH _ W0) as (s1 & x1 & s2 & -> & H). exists s1, x1, (s2 ++ [x]). split; [now rewrite <- app_assoc|exact H].
Qed.
(** So whatever is shown holds at every moment. *)
Lemma widens_front s1 s2 t : Widens (s1 ++ s2) t -> exists t1 t2, t = t1 ++ t2 /\ Widens s1 t1.
Proof. destruct s2 as [|x s2]; [rewrite app_nil_r; exists t, []; now rewrite app_nil_r|]. intros W. destruct (widens_split _ _ _ _ W) as (t1 & y & t2 & E & W1 & _). eauto. Qed.
(** If all that is on record had come, so had what was taken. *)
Lemma widens_run s t : Widens s t -> JRun a b t -> JRun a b s.
Proof.
  induction 1 as [|s t x y W IH V]; intros R; [exact R|]. destruct (widens_conns _ _ W) as [Ed Eu]. inversion R as [E|t0 e0 ds0 R0 S C E|t0 c0 e0 o R0 S C E]; [destruct t; discriminate E| |]; apply app_inj_tail in E as [-> <-]; inversion V as [e ds ds' H|c e o1 o2 H]; subst.
  - apply JR_dn; [exact (IH R0)|now rewrite Ed|]. intros x p l c y p' M E I. pose proof (H _ _ M) as N. rewrite E in N. destruct N as (l' & E' & Inc). rewrite Eu. rewrite Ed in M. exact (C _ _ _ _ _ _ M E' (Inc _ I)).
  - apply JR_up; [exact (IH R0)|now rewrite Eu|]. intros j i M E. rewrite Ed. rewrite Eu in M. apply (C j i M). now rewrite <- H.
Qed.
Lemma widens_goods s t : Widens s t -> Goods a b t -> Goods a b s.
Proof. intros W [A B]. destruct (widens_conns _ _ W) as [Ed Eu]. split; [now rewrite Ed|intros c; now rewrite Eu]. Qed.

(** ** What is wrong with a taking *)
(** Octet [p] of [x] was made, for a request of the client, when the
    request [j] upstream, whose response has octet [p'] of [y], was there
    but not begun. *)
Definition Soon_at (t : list jev) (x : g_X a) (p c : nat) (y : g_X b) (p' j : nat) : Prop := exists t1 e ds t2 q', t = t1 ++ JDn a b e ds :: t2 /\ New_made a (dn a b t1) e x p /\
  (exists q, s_for (sa (dn a b t1 ++ [e])) x p q) /\ s_for (sb (ups a b c t1)) y p' q' /\ s_deeds (sb (ups a b c t1)) (Asked q' j) /\ ~ Is_asked (g_side b (ups a b c t1)) j.
Definition Cross_at (t : list jev) (x : g_X a) (p c : nat) (y : g_X b) (p' : nat) : Prop := exists q i, s_for (D t) x p q /\ s_deeds (D t) (Asked q i) /\
  (s_none (U t c) y p' \/ exists q' j o, s_for (U t c) y p' q' /\ s_deeds (U t c) (Asked q' j) /\ snt_ a b t c j o /\ o <> ClientRequest i).
Definition Bad_at (t : list jev) (x : g_X a) (p c : nat) (y : g_X b) (p' : nat) : Prop := Cross_at t x p c y p' \/ exists j, Soon_at t x p c y p' j.
Definition Wire_desync (t : list jev) : Prop := Desync_on (D t) \/ exists c, Desync_on (U t c).
Definition Desync_by (t : list jev) (w : takes_) : Prop := Wire_desync t \/ exists x p c y p', w x p c y p' /\ Bad_at t x p c y p'.
Lemma cross_mis t w : Misdrawn (D t) (U t) (snt_ a b t) w <-> exists x p c y p', w x p c y p' /\ Cross_at t x p c y p'.
Proof.
  split; [intros (x & p & q & i & c & y & p' & F & A & Dr & H); exists x, p, c, y, p'; split; [exact Dr|exists q, i; auto]|intros (x & p & c & y & p' & Dr & q & i & F & A & H); exists x, p, q, i, c, y, p'; auto].
Qed.
Theorem early_by t c j : JRun a b t -> (Soon_ t c j <-> exists x p y p', drew_ a b t x p c y p' /\ Soon_at t x p c y p' j).
Proof.
  intros R. split.
  - intros (t1 & e & ds & t2 & E & x & p & l0 & y & p' & q' & M & F & El & I & F' & A & N). exists x, p, y, p'. split; [exists l0; split; [exists t1, e, ds, t2; auto|exact I]|]. exists t1, e, ds, t2, q'. auto 7.
  - intros (x & p & y & p' & (l & Rl & I) & t1 & e & ds & t2 & q' & E & M & F & F' & A & N). exists t1, e, ds, t2. split; [exact E|]. exists x, p, l, y, p', q'.
    assert (Q : ds x p = Some l) by (apply (rec_one _ _ La t x p _ _ R); [exists t1, e, ds, t2; auto|exact Rl]). auto 8.
Qed.
Theorem desync_by t : JRun a b t -> Goods a b t -> (Viol_ t <-> Desync_by t (drew_ a b t)).
Proof.
  intros R G. rewrite (finalg_is _ _ _ _ La Lb La' Lb' Wa t R G). unfold FL_mis0. rewrite cross_mis. unfold Desync_by, Wire_desync, Bad_at. split.
  - intros [H|[H|[(x & p & c & y & p' & Dr & H)|(c & j & H)]]]; [auto|auto|right; exists x, p, c, y, p'; auto|]. apply (early_by _ _ _ R) in H as (x & p & y & p' & Dr & H). right. exists x, p, c, y, p'. eauto.
  - intros [[H|H]|(x & p & c & y & p' & Dr & [H|(j & H)])]; [auto|auto|right; right; left; exists x, p, c, y, p'; auto|]. right. right. right. exists c, j. apply (early_by _ _ _ R). eauto 6.
Qed.
Lemma desync_by_more t (w w' : takes_) : (forall x p c y p', w x p c y p' -> w' x p c y p') -> Desync_by t w -> Desync_by t w'.
Proof. intros H [X|(x & p & c & y & p' & Dr & B)]; [now left|right]. exists x, p, c, y, p'. auto. Qed.
(** One wrong taking on record is enough. *)
Corollary bad_found t x p c y p' : JRun a b t -> Goods a b t -> drew_ a b t x p c y p' -> Bad_at t x p c y p' -> Viol_ t.
Proof. intros R G Dr B. apply (desync_by _ R G). right. exists x, p, c, y, p'. auto. Qed.

(** ** Two executions side by side *)
Section Two.
Variables s t : list jev.
Hypothesis W : Widens s t.
Lemma wide_dn : dn a b s = dn a b t. Proof. exact (proj1 (widens_conns _ _ W)). Qed.
Lemma wide_up c : ups a b c s = ups a b c t. Proof. exact (proj2 (widens_conns _ _ W) c). Qed.
(** *** FS90 *)
Theorem rec_wide x p r : Rec_of a b s x p r -> exists r', Rec_of a b t x p r' /\ No_less r r'.
Proof.
  intros (s1 & e & ds & s2 & E & M & ->). assert (W0 := W). rewrite E in W0. destruct (widens_split _ _ _ _ W0) as (t1 & y & t2 & -> & W1 & V). inversion V as [e0 ds0 ds' H|]; subst. exists (ds' x p). split; [|exact (H _ _ M)].
  exists t1, e, ds', t2. rewrite <- (proj1 (widens_conns _ _ W1)). auto.
Qed.
Theorem drew_wide x p c y p' : drew_ a b s x p c y p' -> drew_ a b t x p c y p'.
Proof. intros (l & H & I). destruct (rec_wide _ _ _ H) as (r' & H' & l' & -> & Inc). exists l'. split; [exact H'|exact (Inc _ I)]. Qed.
Theorem sent_wide c j r : Sent_as a b s c j r <-> Sent_as a b t c j r.
Proof.
  split.
  - intros (s1 & e & o & s2 & E & M & ->). assert (W0 := W). rewrite E in W0. destruct (widens_split _ _ _ _ W0) as (t1 & y & t2 & -> & W1 & V). inversion V as [|c0 e0 o0 o' H]; subst. exists t1, e, o', t2. rewrite <- (proj2 (widens_conns _ _ W1)). auto.
  - intros (t1 & e & o & t2 & E & M & ->). assert (W0 := W). rewrite E in W0. destruct (widens_split_back _ _ _ _ W0) as (s1 & x & s2 & -> & W1 & V). inversion V as [|c0 e0 o0 o' H]; subst. exists s1, e, o0, s2. rewrite (proj2 (widens_conns _ _ W1)). auto.
Qed.
Lemma soon_same x p c y p' j : Soon_at s x p c y p' j <-> Soon_at t x p c y p' j.
Proof.
  split.
  - intros (s1 & e & ds & s2 & q' & E & H). assert (W0 := W). rewrite E in W0. destruct (widens_split _ _ _ _ W0) as (t1 & z & t2 & -> & W1 & V). inversion V as [e0 ds0 ds' K|]; subst. exists t1, e, ds', t2, q'. destruct (widens_conns _ _ W1) as [Ed Eu]. rewrite <- Ed, <- Eu. auto.
  - intros (t1 & e & ds & t2 & q' & E & H). assert (W0 := W). rewrite E in W0. destruct (widens_split_back _ _ _ _ W0) as (s1 & z & s2 & -> & W1 & V). inversion V as [e0 ds0 ds' K|]; subst. exists s1, e, ds0, s2, q'. destruct (widens_conns _ _ W1) as [Ed Eu]. rewrite Ed, Eu. auto.
Qed.
Theorem bad_same x p c y p' : Bad_at s x p c y p' <-> Bad_at t x p c y p'.
Proof.
  assert (C : Cross_at s x p c y p' <-> Cross_at t x p c y p').
  { unfold Cross_at. rewrite wide_dn, wide_up. split; intros (q & i & F & A & [Z|(q' & j & o & F' & A' & S & Ne)]); exists q, i; (split; [exact F|]); (split; [exact A|]); [now left| |now left|]; right; exists q', j, o; (split; [exact F'|]); (split; [exact A'|]); (split; [now apply sent_wide|exact Ne]). }
  unfold Bad_at. rewrite C. split; (intros [H|(j & H)]; [now left|right; exists j; now apply soon_same]).
Qed.
Lemma wire_same : Wire_desync s <-> Wire_desync t.
Proof. unfold Wire_desync. rewrite wide_dn. split; (intros [H|(c & H)]; [now left|right; exists c]); [now rewrite <- wide_up|now rewrite wide_up]. Qed.
Theorem mis_wide : FL_mis0 a b sa sb s -> FL_mis0 a b sa sb t.
Proof. unfold FL_mis0. rewrite !cross_mis. intros (x & p & c & y & p' & Dr & q & i & F & A & H). exists x, p, c, y, p'. split; [now apply drew_wide|]. exists q, i. rewrite <- wide_dn, <- wide_up. split; [exact F|]. split; [exact A|]. destruct H as [Z|(q' & j & o & F' & A' & S & Ne)]; [now left|right]. exists q', j, o. split; [exact F'|]. split; [exact A'|]. split; [now apply sent_wide|exact Ne]. Qed.
Hypothesis R : JRun a b t.
Hypothesis G : Goods a b t.
Local Abbreviation Rs := (widens_run _ _ W R).
Local Abbreviation Gs := (widens_goods _ _ W G).
Theorem early_wide c j : Soon_ s c j -> Soon_ t c j.
Proof. rewrite (early_by _ _ _ Rs), (early_by _ _ _ R). intros (x & p & y & p' & Dr & H). exists x, p, y, p'. split; [now apply drew_wide|now apply soon_same]. Qed.
(** What a request was sent for, as SD 2.2 has it, may change. *)
Theorem sentf_flips c j o : SentF a b sa sb s c j o -> o <> ProxyOwn -> Soon_ t c j -> SentF a b sa sb t c j ProxyOwn /\ ~ SentF a b sa sb t c j o.
Proof. intros _ Ne E. split; [now left|]. intros [[_ ->]|[N _]]; [now apply Ne|exact (N E)]. Qed.

(** *** FS91 *)
Lemma desync_wide w : Desync_by s w <-> Desync_by t w.
Proof. unfold Desync_by. rewrite wire_same. split; (intros [H|(x & p & c & y & p' & Dr & B)]; [now left|right; exists x, p, c, y, p'; split; [exact Dr|now apply bad_same]]). Qed.
Lemma viol_is : Viol_ s <-> Desync_by t (drew_ a b s).
Proof. rewrite (desync_by _ Rs Gs). apply desync_wide. Qed.
Theorem viol_wide : Viol_ s -> Viol_ t.
Proof. rewrite viol_is, (desync_by _ R G). apply desync_by_more. exact drew_wide. Qed.
Theorem core_wide : Core (FL_facts a b sa sb t) -> Core (FL_facts a b sa sb s).
Proof. rewrite (finalg_exact _ _ _ _ La Lb La' Lb' Wa _ R G), (finalg_exact _ _ _ _ La Lb La' Lb' Wa _ Rs Gs). intros N V. exact (N (viol_wide V)). Qed.

(** *** FS92 *)
(** If each taking was declared, then each is on record. *)
Lemma known_wide : On_record a b s -> On_record a b t.
Proof.
  intros [Ra Rb]. split; [|intros c j S; apply (Rb c j); now apply sent_wide]. intros x p (t1 & e & ds & t2 & E & M & Q). assert (W0 := W). rewrite E in W0. destruct (widens_split_back _ _ _ _ W0) as (s1 & z & s2 & E' & W1 & V). inversion V as [e0 ds0 ds' K|]; subst.
  rewrite <- (proj1 (widens_conns _ _ W1)) in M. pose proof (K _ _ M) as N. rewrite <- Q in N. apply no_less_none in N. apply (Ra x p). exists s1, e, ds0, s2. auto.
Qed.
Theorem source_wide x p n l c y p' : On_record a b t -> ~ Viol_ t -> s_takes (D s) x p n -> Rec_of a b s x p (Some l) -> In (c, (y, p')) l ->
  exists q' j, s_for (U s c) y p' q' /\ s_deeds (U s c) (Asked q' j) /\ Is_asked (g_side b (ups a b c s)) j /\ snt_ a b s c j (ClientRequest n).
Proof.
  intros O N T Rl I. rewrite wide_dn in T. destruct (finalg_source _ _ _ _ La Lb La' Lb' Wa _ _ _ _ R G O N T) as (l1 & R1 & H). destruct (rec_wide _ _ _ Rl) as (r' & R' & l' & -> & Inc). pose proof (rec_one _ _ La _ _ _ _ _ R R1 R') as [= ->].
  destruct (H _ _ _ (Inc _ I)) as (q' & j & F & A & As & S). exists q', j. rewrite wide_up. split; [exact F|]. split; [exact A|]. split; [exact As|now apply sent_wide].
Qed.

(** *** FS93 *)
Theorem viol_back : Viol_ s <-> Viol_ t /\ (Wire_desync t \/ exists x p c y p', drew_ a b s x p c y p' /\ Bad_at t x p c y p').
Proof. split; [intros V; split; [exact (viol_wide V)|now apply viol_is]|intros [_ H]; now apply viol_is]. Qed.
(** A desync that is only in [t]: then it is none of the connections, a
    wrong taking is on record, and none of those on record was. *)
Theorem viol_extra : Viol_ t /\ ~ Viol_ s <-> ~ Wire_desync t /\ (exists x p c y p', drew_ a b t x p c y p' /\ Bad_at t x p c y p') /\ forall x p c y p', Bad_at t x p c y p' -> ~ drew_ a b s x p c y p'.
Proof.
  rewrite viol_is, (desync_by _ R G). unfold Desync_by. split.
  - intros [[H|H] N]; [destruct N; now left|]. split; [tauto|]. split; [exact H|]. intros x p c y p' B Dr. apply N. right. exists x, p, c, y, p'. auto.
  - intros (Nw & H & K). split; [now right|]. intros [X|(x & p & c & y & p' & Dr & B)]; [exact (Nw X)|exact (K _ _ _ _ _ B Dr)].
Qed.
Theorem viol_same : (forall x p c y p', drew_ a b t x p c y p' -> Bad_at t x p c y p' -> drew_ a b s x p c y p') -> (Viol_ s <-> Viol_ t).
Proof. intros H. split; [exact viol_wide|]. rewrite viol_is, (desync_by _ R G). intros [X|(x & p & c & y & p' & Dr & B)]; [now left|right]. exists x, p, c, y, p'. auto. Qed.
End Two.

(** ** FS94: the program beside the record *)
Variable Op : list jev -> Prop.     (* some end is open *)
(** [real] is that of [TRLinkReal].  [r_soon c j]: the program passed on
    octets of the response to request [j] when that was not begun. *)
Record real22 := Real22 { r_real :> real a b; r_soon : nat -> nat -> Prop; r_open : Prop }.
Definition SentR (r : real22) (c j : nat) (o : Origin nat) : Prop := r_soon r c j /\ o = ProxyOwn \/ ~ r_soon r c j /\ r_sent r c j o.
Definition Real22_desync (r : real22) : Prop := Relay_desync (r_dn r) (r_up r) (SentR r) (r_took r).
Record Registers22 (t : list jev) (r : real22) : Prop := {
  r2_dn : Same_side (r_dn r) (D t); r2_up : forall c, Same_side (r_up r c) (U t c);
  r2_sent : forall c j o, r_sent r c j o <-> snt_ a b t c j o;
  r2_known : On_record a b t;
  r2_took : forall x p c y p', r_took r x p c y p' -> drew_ a b t x p c y p';
  r2_soon : forall c j, r_soon r c j <-> exists x p y p', r_took r x p c y p' /\ Soon_at t x p c y p' j;
  r2_open : r_open r <-> Op t }.
Lemma soon_made t x p c y p' j : JRun a b t -> Goods a b t -> Soon_at t x p c y p' j -> exists q i q', s_for (D t) x p q /\ s_deeds (D t) (Asked q i) /\ s_for (U t c) y p' q' /\ s_deeds (U t c) (Asked q' j).
Proof.
  intros R G (t1 & e & ds & t2 & q' & E & _ & (q & F) & F' & A' & _). assert (Ed : t = (t1 ++ [JDn a b e ds]) ++ t2) by (rewrite <- app_assoc; exact E). assert (Q : dn a b (t1 ++ [JDn a b e ds]) = dn a b t1 ++ [e]) by (rewrite dn_app; reflexivity).
  assert (R1 := R). rewrite Ed in R1. pose proof (dnf_grows _ _ sa La La' _ _ R1) as Gd. rewrite Q, <- Ed in Gd. assert (R2 := R). rewrite E in R2. pose proof (upf_grows _ _ sb Lb Lb' _ _ c R2) as Gu. cbn beta in Gu. rewrite <- E in Gu.
  pose proof (gr_for _ _ Gd _ _ _ F) as Ft. destruct (f_req _ (fairf_dn _ _ sa La La' t R G) _ _ _ Ft) as (i & A & _). exists q, i, q'. split; [exact Ft|]. split; [exact A|]. split; [exact (gr_for _ _ Gu _ _ _ F')|exact (gr_asked _ _ Gu _ _ A')].
Qed.
Section Of.
Variables (t : list jev) (r : real22).
Hypothesis K : Registers22 t r.
Hypothesis R : JRun a b t.
Hypothesis G : Goods a b t.
Lemma real22_split : Real22_desync r <-> Wire_desync t \/ Misdrawn (D t) (U t) (SentR r) (r_took r).
Proof.
  assert (E : Real22_desync r <-> Relay_desync (D t) (U t) (SentR r) (r_took r)).
  { split; apply relay_more; auto; try (apply (r2_dn _ _ K)); intros c; apply (r2_up _ _ K). }
  rewrite E, (relay_is _ _ (SentR r) (fairf_dn _ _ sa La La' t R G) (fairf_up _ _ sb Lb Lb' t R G)); [unfold Wire_desync; tauto|].
  intros c q j i _ [[_ [=]]|[_ S]]. apply (r2_sent _ _ K) in S. destruct (sent_asked _ _ Lb t c j _ R S) as (q0 & A). exact (wide_is_asked Wa _ _ (sent_for_asked _ _ La _ _ _ _ _ R A S)).
Qed.
Lemma real22_by : Real22_desync r -> Desync_by t (r_took r).
Proof.
  rewrite real22_split. intros [H|(x & p & q & i & c & y & p' & F & A & Dr & H)]; [now left|right].
  assert (C : (s_none (U t c) y p' \/ exists q' j o, s_for (U t c) y p' q' /\ s_deeds (U t c) (Asked q' j) /\ snt_ a b t c j o /\ o <> ClientRequest i) -> exists x p c y p', r_took r x p c y p' /\ Bad_at t x p c y p') by (intros X; exists x, p, c, y, p'; split; [exact Dr|left; exists q, i; auto]).
  destruct H as [Z|(q' & j & o & F' & A' & [[S _]|[_ S]] & Ne)]; [apply C; now left| |apply C; right; exists q', j, o; split; [exact F'|]; split; [exact A'|]; split; [now apply (r2_sent _ _ K)|exact Ne]].
  apply (r2_soon _ _ K) in S as (x1 & p1 & y1 & p2 & Dr1 & B). exists x1, p1, c, y1, p2. split; [exact Dr1|right; now exists j].
Qed.
(** Back, where the program can tell which answers it passed on too soon. *)
Hypothesis Tell : forall c j, r_soon r c j \/ ~ r_soon r c j.
Theorem real22_is : Real22_desync r <-> Desync_by t (r_took r).
Proof.
  split; [exact real22_by|]. rewrite real22_split. intros [H|(x & p & c & y & p' & Dr & B)]; [now left|right].
  destruct B as [(q & i & F & A & [Z|(q' & j & o & F' & A' & S & Ne)])|(j & B)].
  - exists x, p, q, i, c, y, p'. auto.
  - exists x, p, q, i, c, y, p'. split; [exact F|]. split; [exact A|]. split; [exact Dr|]. right. destruct (Tell c j) as [X|X]; [exists q', j, ProxyOwn|exists q', j, o]; (split; [exact F'|]); (split; [exact A'|]).
    + split; [now left|discriminate].
    + split; [right; split; [exact X|now apply (r2_sent _ _ K)]|exact Ne].
  - destruct (soon_made _ _ _ _ _ _ _ R G B) as (q & i & q' & F & A & F' & A'). exists x, p, q, i, c, y, p'. split; [exact F|]. split; [exact A|]. split; [exact Dr|]. right. exists q', j, ProxyOwn. split; [exact F'|]. split; [exact A'|]. split; [|discriminate].
    left. split; [|reflexivity]. apply (r2_soon _ _ K). eauto 6.
Qed.
End Of.
Section From.
Variables (t : list jev) (r : real22).
Hypothesis K : Registers22 t r.
Hypothesis R : JRun a b t.
Hypothesis G : Goods a b t.
(** No desync on record, and all that was taken is there: none in fact. *)
Theorem registered22_safe : ~ Viol_ t -> ~ Real22_desync r.
Proof. intros N H. apply N, (desync_by _ R G). apply (real22_by _ _ K R G) in H. revert H. apply desync_by_more. exact (r2_took _ _ K). Qed.
Theorem registered22_settled : ~ Viol_ t /\ ~ Op t -> ~ Real22_desync r /\ ~ r_open r.
Proof. intros [N O]. split; [exact (registered22_safe N)|]. now rewrite (r2_open _ _ K). Qed.
(** On record as taken from nothing: then it was. *)
Theorem registered22_own x p : Rec_of a b t x p (Some []) -> forall c y p', ~ r_took r x p c y p'.
Proof. intros E c y p' T. destruct (r2_took _ _ K _ _ _ _ _ T) as (l & E' & I). pose proof (rec_one _ _ La _ _ _ _ _ R E E') as [= <-]. exact I. Qed.
Theorem registered22_source x p n : ~ Viol_ t -> s_takes (r_dn r) x p n -> (exists l, Rec_of a b t x p (Some l)) /\
  forall c y p', r_took r x p c y p' -> exists q' j, s_for (r_up r c) y p' q' /\ s_deeds (r_up r c) (Asked q' j) /\ Is_asked (g_side b (ups a b c t)) j /\ r_sent r c j (ClientRequest n).
Proof.
  intros N T. apply (wi_takes _ _ (proj1 (r2_dn _ _ K))) in T. destruct (finalg_source _ _ _ _ La Lb La' Lb' Wa _ _ _ _ R G (r2_known _ _ K) N T) as (l & E & H). split; [now exists l|]. intros c y p' Tk.
  destruct (r2_took _ _ K _ _ _ _ _ Tk) as (l' & E' & I). pose proof (rec_one _ _ La _ _ _ _ _ R E E') as [= <-]. destruct (H _ _ _ I) as (q' & j & F & A & As & S). exists q', j.
  split; [exact (wi_for _ _ (proj2 (r2_up _ _ K c)) _ _ _ F)|]. split; [exact (wi_deeds _ _ (proj2 (r2_up _ _ K c)) _ A)|]. split; [exact As|now apply (r2_sent _ _ K)].
Qed.
(** From the record to the program. *)
Hypothesis Tell : forall c j, r_soon r c j \/ ~ r_soon r c j.
Theorem registered22_found : Wire_desync t \/ (exists x p c y p', r_took r x p c y p' /\ Bad_at t x p c y p') <-> Real22_desync r.
Proof. symmetry. exact (real22_is _ _ K R G Tell). Qed.
Theorem registered22_back : Viol_ t -> Real22_desync r \/ exists x p c y p', drew_ a b t x p c y p' /\ Bad_at t x p c y p' /\ (r_took r x p c y p' -> Real22_desync r).
Proof.
  intros V. apply (desync_by _ R G) in V as [V|(x & p & c & y & p' & Dr & B)]; [left; apply registered22_found; now left|right]. exists x, p, c, y, p'. split; [exact Dr|]. split; [exact B|]. intros T. apply registered22_found. right. exists x, p, c, y, p'. auto.
Qed.
(** The verdicts are one where no wrong taking was made up. *)
Theorem registered22_same : (forall x p c y p', drew_ a b t x p c y p' -> Bad_at t x p c y p' -> r_took r x p c y p') -> (Viol_ t <-> Real22_desync r).
Proof.
  intros H. rewrite (desync_by _ R G), (real22_is _ _ K R G Tell). split; [|apply desync_by_more; exact (r2_took _ _ K)]. intros [X|(x & p & c & y & p' & Dr & B)]; [now left|right]. exists x, p, c, y, p'. auto.
Qed.
End From.

(** *** An execution with the real takings is such a program *)
Definition real_of (s : list jev) : real22 := Real22 (TRLinkReal.Real (D s) (U s) (snt_ a b s) (drew_ a b s)) (Soon_ s) (Op s).
Lemma real_of_is s : Real22_desync (real_of s) <-> Viol_ s.
Proof. reflexivity. Qed.
Hypothesis Op_wide : forall s t, Widens s t -> (Op s <-> Op t).
Theorem widens_registers s t : Widens s t -> JRun a b t -> On_record a b t -> Registers22 t (real_of s).
Proof.
  intros W R O. constructor; cbn [real_of r_real r_soon r_open r_dn r_up r_sent r_took].
  - rewrite (wide_dn _ _ W). apply same_refl.
  - intros c. rewrite (wide_up _ _ W). apply same_refl.
  - intros c j o. exact (sent_wide _ _ W c j (Some o)).
  - exact O.
  - exact (drew_wide _ _ W).
  - intros c j. rewrite (early_by _ _ _ (widens_run _ _ W R)). split; intros (x & p & y & p' & Dr & B); exists x, p, y, p'; (split; [exact Dr|now apply (soon_same _ _ W)]).
  - exact (Op_wide _ _ W).
Qed.
Lemma real_tells s : JRun a b s -> Goods a b s -> forall c j, r_soon (real_of s) c j \/ ~ r_soon (real_of s) c j.
Proof. intros R G c j. exact (early_dec _ _ _ _ La Lb La' Lb' Wa s c j R G). Qed.

(** *** A model between, and step after step *)
Theorem registers22_via t (r m : real22) : Registers22 t m -> Same_side (r_dn r) (r_dn m) -> (forall c, Same_side (r_up r c) (r_up m c)) -> (forall c j o, r_sent r c j o <-> r_sent m c j o) -> (forall x p c y p', r_took r x p c y p' -> r_took m x p c y p') ->
  (forall c j, r_soon r c j <-> exists x p y p', r_took r x p c y p' /\ Soon_at t x p c y p' j) -> (r_open r <-> r_open m) -> Registers22 t r.
Proof.
  intros [A B C K T _ O] A' B' C' T' S' O'. constructor; [exact (same_trans _ _ _ A' A)|intros c; exact (same_trans _ _ _ (B' c) (B c))|intros c j o; rewrite C'; apply C|exact K|auto|exact S'|now rewrite O'].
Qed.
Lemma soon_later t t' x p c y p' j : Soon_at t x p c y p' j -> Soon_at (t ++ t') x p c y p' j.
Proof. intros (t1 & e & ds & t2 & q' & -> & H). exists t1, e, ds, (t2 ++ t'), q'. split; [now rewrite <- app_assoc|exact H]. Qed.
(** An octet has one moment: what is wrong with its taking is settled. *)
Lemma soon_settled t t' x p c y p' j : JRun a b (t ++ t') -> Is_made (g_side a (dn a b t)) x p -> Soon_at (t ++ t') x p c y p' j -> Soon_at t x p c y p' j.
Proof.
  intros R M (t1 & e & ds & t2 & q' & E & [M1 N1] & H). apply app_eq_app in E as (w & [[-> E]|[-> E]]).
  - destruct w as [|z w]; cbn in E; [rewrite app_nil_r in M; destruct (N1 M)|]. injection E as <- ->. exists t1, e, ds, w, q'. split; [reflexivity|]. split; [split; assumption|exact H].
  - destruct N1. rewrite E, app_assoc in R. apply jrun_front in R. exact (made_grows _ _ _ _ (dn_grows _ _ La _ _ R) M).
Qed.
Theorem registers22_more t t' (r r' : real22) : Registers22 t r -> Same_side (r_dn r') (D (t ++ t')) -> (forall c, Same_side (r_up r' c) (U (t ++ t') c)) -> (forall c j o, r_sent r' c j o <-> snt_ a b (t ++ t') c j o) -> On_record a b (t ++ t') ->
  (forall x p c y p', r_took r' x p c y p' -> r_took r x p c y p' \/ drew_ a b (t ++ t') x p c y p') -> (forall c j, r_soon r' c j <-> exists x p y p', r_took r' x p c y p' /\ Soon_at (t ++ t') x p c y p' j) -> (r_open r' <-> Op (t ++ t')) -> Registers22 (t ++ t') r'.
Proof. intros H A B C K T S O. constructor; auto. intros x p c y p' X. destruct (T _ _ _ _ _ X) as [Y|Y]; [apply drew_more; exact (r2_took _ _ H _ _ _ _ _ Y)|exact Y]. Qed.
End Take.
