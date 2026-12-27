(** One direction between the two HTTP/2 programs: what [a] has said and
    [b] has not yet heard ([P]), and in return what [b] has said and [a]
    has not yet heard ([Q]).

    [Way] says that nothing is lost between the two: the units of the
    messages, the header table, the acknowledgements, and the credit. The
    window that [a] has left, the content under way, what [b] still has to
    give back and the credit under way come to 65535 together. It is kept
    by all that either end says or hears. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2Watch RefH2Run RefH2Safe RefH2Notes.
From FvHttp Require HFH2ControlSync HFH2DebtHistory HFHpack HFH2Compression.
Import ListNotations.
Local Open Scope Z_scope.

Definition sum {A} (f : A -> Z) (l : list A) : Z := fold_right (fun x s => f x + s) 0 l.
Lemma sum_app {A} (f : A -> Z) a b : sum f (a ++ b) = sum f a + sum f b.
Proof. induction a as [|x a IH]; cbn [Datatypes.app sum fold_right]; [reflexivity|]. fold (sum f (a ++ b)) (sum f a). lia. Qed.
Lemma sum_cons {A} (f : A -> Z) x l : sum f (x :: l) = f x + sum f l.
Proof. reflexivity. Qed.
Lemma sum_nil {A} (f : A -> Z) : sum f [] = 0.
Proof. reflexivity. Qed.
Lemma sum_least {A} (f : A -> Z) l : (forall x, In x l -> 0 <= f x) -> 0 <= sum f l /\ forall x, In x l -> f x <= sum f l.
Proof.
  induction l as [|x l IH]; intros H; [split; [reflexivity|intros x []]|]. rewrite sum_cons. destruct (IH (fun y I => H y (or_intror I))) as [L M]. pose proof (H x (or_introl eq_refl)).
  split; [lia|]. intros y [<-|I]; [lia|]. specialize (M _ I). lia.
Qed.
(** The connection is 0. *)
Definition loaded j x := match x with Bulk i _ d => if Nat.eqb j 0 || Nat.eqb j i then Z.of_nat (length d) else 0 | _ => 0 end.
Definition granted j x := match x with Give i n => if Nat.eqb j i then n else 0 | _ => 0 end.
Definition owing j (y : debt) := match y with Refill i n => if Nat.eqb j i then n else 0 | _ => 0 end.
Definition hellos x := match x with Hello => 1 | _ => 0 end.
Definition gots x := match x with Got => 1 | _ => 0 end.
Definition acks (y : debt) := match y with AckSettings _ => 1 | _ => 0 end.
Definition debt_known (y : debt) := match y with AckSettings k => k = 4096%N | Pong _ => False | Refill i n => 0 < n <= 16384 /\ Z.of_nat i < 2147483648 end.

Record Way who (a b : watch) (P Q : list note) : Prop := {
  wy_fine : Forall fine P;
  wy_read : exists ev, replay (w_in b) P = Some (w_out a,ev) /\ half Local (w_seen a) = half Remote (w_seen b) ++ ev;
  wy_free : w_part_in a = None /\ w_part_out a = None;
  wy_start : C.started (w_ctl a) = true;
  wy_hello : if C.received (w_ctl b) then ~ In Hello P /\ C.effective (w_ctl b) = terms who
             else C.effective (w_ctl b) = HFH2ControlSettings.initial /\ exists P', P = Hello :: P' /\ ~ In Hello P';
  wy_limit : Forall (fun v => HFH2Compression.limit v = 4096%N) (C.awaiting (w_ctl b));
  wy_acks : Z.of_nat (length (C.awaiting (w_ctl b))) = sum hellos Q + sum acks (w_due a) + sum gots P;
  wy_due : Forall debt_known (w_due a);
  wy_even : even_flow (w_flow a);
  wy_windows : forall j, j = 0%nat \/ In j (D.sending (w_flow a)) -> win (w_flow a) j + sum (loaded j) P + sum (owing j) (w_due b) + sum (granted j) Q = 65535;
  wy_none : forall j, j <> 0%nat -> view (streams_of a) j = Idle -> sum (loaded j) P = 0 /\ sum (owing j) (w_due b) = 0 /\ sum (granted j) Q = 0;
  wy_shut : forall i d, In (Bulk i true d) P -> ~ In i (D.sending (w_flow a)) }.

(** A stream that is idle afterwards was idle before, and is not the one
    of the message. *)
Lemma idle_before who d x w w' j : effect who d x w w' -> view (streams_of w') j = Idle ->
  view (streams_of w) j = Idle /\ match x with Top i _ _ | Bulk i _ _ => i <> j | _ => True end.
Proof.
  intros [_ _ _ _ _ _ B _] V.
  assert (M : forall i op e, message_op e = Some op -> moved who d i op w w' -> view (streams_of w) j = Idle /\ i <> j).
  { intros i op e O (t & A & E & _). rewrite E in V. pose proof (never_idle _ _ _ _ _ _ O A) as N. destruct (Nat.eq_dec j i) as [->|K]; [rewrite write_here in V; contradiction|].
    split; [|congruence]. destruct (write_view (streams_of w) i t j K) as [X|(X & _)]; [now rewrite X in V|exact X]. }
  destruct x as [| |i n|i fin pl|i fin d'|l n]; try (rewrite (proj1 B) in V; auto).
  - exact (M _ _ (Fields (HFH2Frames.Headers fin) []) eq_refl B).
  - exact (M _ _ (Payload fin [] 0) eq_refl B).
Qed.
Lemma fresh_idle x w i fin pl : x = Top i fin pl -> fresh_top x w = true -> view (streams_of w) i = Idle.
Proof. intros ->. unfold fresh_top, idle. now destruct (view _ _). Qed.
Lemma load_sign j x : fine x -> 0 <= loaded j x /\ 0 <= granted j x.
Proof. destruct x; cbn; intros H; try lia. - destruct (Nat.eqb j i); lia. - destruct (_ || _)%bool; lia. Qed.
Lemma owe_sign j y : debt_known y -> 0 <= owing j y.
Proof. destruct y; cbn; try lia. destruct (Nat.eqb j i); lia. Qed.
Lemma sums_sign who a b P Q j : Way who a b P Q -> Way (other who) b a Q P -> 0 <= sum (loaded j) P /\ 0 <= sum (owing j) (w_due b) /\ 0 <= sum (granted j) Q.
Proof.
  intros A B. repeat split; apply sum_least; intros x I.
  - apply load_sign. pose proof (wy_fine _ _ _ _ _ A) as F. rewrite Forall_forall in F. auto.
  - apply owe_sign. pose proof (wy_due _ _ _ _ _ B) as F. rewrite Forall_forall in F. auto.
  - apply load_sign. pose proof (wy_fine _ _ _ _ _ B) as F. rewrite Forall_forall in F. auto.
Qed.
(** The next credit fits, and it is for a stream that has been opened. *)
Theorem next_credit who a b P Q i n : Way who a b P Q -> Way (other who) b a Q P -> In (Give i n) Q ->
  credit_fits Remote (Give i n) a /\ (i <> 0%nat -> view (streams_of a) i <> Idle).
Proof.
  intros A B I. destruct (sums_sign _ _ _ _ _ i A B) as (S1 & S2 & S3).
  pose proof (wy_fine _ _ _ _ _ B) as F. rewrite Forall_forall in F.
  assert (G : 0 < n <= sum (granted i) Q).
  { split; [exact (proj1 (proj1 (F _ I)))|]. pose proof (proj2 (sum_least (granted i) Q (fun x X => proj2 (load_sign i x (F _ X)))) _ I) as X. cbn [granted] in X. now rewrite Nat.eqb_refl in X. }
  split.
  - cbn [credit_fits]. intros L. pose proof (wy_windows _ _ _ _ _ A i L). lia.
  - intros N V. destruct (wy_none _ _ _ _ _ A i N V) as (_ & _ & X). lia.
Qed.

(** ** What each end does *)
Lemma other_in x y (l : list note) : In x (l ++ [y]) -> In x l \/ x = y.
Proof. intros I. apply in_app_or in I as [I|[I|[]]]; auto. Qed.
Theorem a_says who a b P Q x a' : Way who a b P Q -> effect who Local x a a' -> fine x -> x <> Hello ->
  match x with Bulk i _ _ => view (streams_of a) i <> Idle | _ => True end -> Way who a' b (P ++ [x]) Q.
Proof.
  intros W E Fx NH Nb. pose proof E as [(ev & R & S) (_ & _) Pt Ct Du Fl _ _]. destruct W as [Wf (e0 & R0 & S0) _ Ws Wh Wl Wa Wd We Ww Wn Wc].
  assert (Ct' : w_ctl a' = w_ctl a) by (destruct x; try exact Ct; now destruct NH). cbn [ctx] in R.
  constructor.
  - apply Forall_app. auto.
  - exists (e0 ++ ev). split; [eapply replay_app; eassumption|]. rewrite S, S0. now rewrite app_assoc.
  - exact Pt.
  - now rewrite Ct'.
  - destruct (C.received _).
    + destruct Wh as [A B]. split; [|exact B]. intros I. apply other_in in I as [I|I]; [contradiction|now destruct NH].
    + destruct Wh as [A (P' & -> & B)]. split; [exact A|]. exists (P' ++ [x]). split; [reflexivity|]. intros I. apply other_in in I as [I|I]; [contradiction|now destruct NH].
  - exact Wl.
  - rewrite sum_app, sum_cons, sum_nil, Wa. destruct x as [| |i n| | | ]; cbn [gots]; try (rewrite Du; lia); [destruct Du as [k ->]|rewrite Du]; rewrite sum_cons; cbn [acks]; lia.
  - destruct x as [| |i n| | | ]; try (rewrite Du; exact Wd); [destruct Du as [k Du]|]; rewrite Du in Wd; now inversion Wd.
  - apply (fw_even _ _ _ _ _ Fl). exact We.
  - intros j J. rewrite sum_app, sum_cons, sum_nil.
    assert (Old : (fresh_top x a = true -> match x with Top i _ _ => i <> j | _ => True end) -> win (w_flow a') j + (sum (loaded j) P + (loaded j x + 0)) + sum (owing j) (w_due b) + sum (granted j) Q = 65535).
    { intros N. rewrite (fw_win _ _ _ _ _ Fl j J N). assert (J' : j = 0%nat \/ In j (D.sending (w_flow a))).
      { destruct J as [J|J]; [now left|right]. destruct (fw_sending _ _ _ _ _ Fl _ J) as [K|(K & f & pl & ->)]; [exact K|]. now destruct (N K). }
      specialize (Ww j J'). destruct x as [| |i n|i f pl|i f d|l n]; cbn [loaded]; try lia. destruct (_ || _)%bool; lia. }
    destruct x as [| |i n|i f pl|i f d|l n]; try (apply Old; discriminate).
    destruct (Nat.eq_dec i j) as [->|N]; [|now apply Old]. destruct (fresh_top (Top j f pl) a) eqn:Fr; [|now apply Old].
    pose proof (fresh_idle _ _ _ _ _ eq_refl Fr) as V. destruct (fw_new _ _ _ _ _ Fl eq_refl) as [[_ ->]|[_ N]].
    + pose proof (fw_ended _ _ _ _ _ Fl eq_refl) as X. destruct J as [->|J]; [destruct Fx as [[X0 _] _]; lia|contradiction].
    + destruct Fx as [[X0 _] _]. rewrite N by (try exact We; lia). destruct (Wn j ltac:(lia) V) as (-> & -> & ->). cbn [loaded]. lia.
  - intros j J V. destruct (idle_before _ _ _ _ _ _ E V) as [V' K]. destruct (Wn j J V') as (A & B & D0). rewrite sum_app, sum_cons, sum_nil, A. split; [|auto].
    destruct x as [| |i n|i f pl|i f d|l n]; cbn [loaded]; try lia. rewrite (proj2 (Nat.eqb_neq j 0) J), (proj2 (Nat.eqb_neq j i)) by congruence. reflexivity.
  - intros i d I. apply other_in in I as [I| <-]; [|exact (fw_ended _ _ _ _ _ Fl eq_refl)].
    intros K. destruct (fw_sending _ _ _ _ _ Fl _ K) as [K'|(Fr & f & pl & ->)]; [exact (Wc _ _ I K')|].
    pose proof (fresh_idle _ _ _ _ _ eq_refl Fr) as V. rewrite Forall_forall in Wf. pose proof (Wf _ I) as [[X0 _] [_ N0]]. destruct (Wn i ltac:(lia) V) as (Z0 & _).
    pose proof (proj2 (sum_least (loaded i) P (fun x X => proj1 (load_sign i x (Wf _ X)))) _ I) as X. cbn [loaded] in X. rewrite Nat.eqb_refl, orb_true_r in X. destruct d; [now destruct N0|]. cbn [length] in X. lia.
Qed.
Theorem b_says who a b P Q y b' : Way who a b P Q -> Forall debt_known (w_due b) -> effect (other who) Local y b b' -> y <> Hello -> Way who a b' P (Q ++ [y]).
Proof.
  intros W Db E NH. pose proof E as [_ (R1 & R2) _ Ct Du _ _ _]. destruct W as [Wf (e0 & R0 & S0) Wp Ws Wh Wl Wa Wd We Ww Wn Wc]. cbn [ctx flip] in R1, R2.
  assert (Ct' : w_ctl b' = w_ctl b) by (destruct y; try exact Ct; now destruct NH).
  assert (Ow : forall j, sum (owing j) (w_due b') + sum (granted j) (Q ++ [y]) = sum (owing j) (w_due b) + sum (granted j) Q).
  { intros j. rewrite sum_app, sum_cons, sum_nil. destruct y as [| |i n| | | ]; try (rewrite Du; cbn [granted]; lia); [destruct Du as [k ->]|rewrite Du]; rewrite sum_cons; cbn [owing granted]; lia. }
  constructor; auto.
  - exists e0. now rewrite R1, R2.
  - now rewrite Ct'.
  - now rewrite Ct'.
  - rewrite Ct', sum_app, sum_cons, sum_nil, Wa. destruct y; cbn [hellos]; try lia. now destruct NH.
  - intros j J. specialize (Ww j J). specialize (Ow j). lia.
  - intros j J V. destruct (Wn j J V) as (A & B & D0). split; [exact A|]. specialize (Ow j). rewrite B, D0 in Ow.
    rewrite sum_app, sum_cons, sum_nil, D0 in *. destruct y as [| |i n| | | ]; cbn [granted] in *; try (split; lia).
    rewrite Du in B, Db. rewrite sum_cons in B. cbn [owing] in B. inversion Db as [|? ? N Db']; subst. destruct N as [N _].
    assert (0 <= sum (owing j) (w_due b')) by (apply sum_least; intros y I; apply owe_sign; rewrite Forall_forall in Db'; auto). destruct (Nat.eqb j i); split; lia.
Qed.
Lemma owing_back j i (fin : bool) (d : bytes) : sum (owing j) (back i fin d) = if Nat.eqb j 0 then Z.of_nat (length d) + (if fin then 0 else if Nat.eqb j i then Z.of_nat (length d) else 0) else if fin then 0 else if Nat.eqb j i then Z.of_nat (length d) else 0.
Proof. unfold back. destruct fin; rewrite ?sum_cons, ?sum_nil; cbn [owing]; destruct (Nat.eqb j 0), (Nat.eqb j i); lia. Qed.
Theorem b_hears who a b P Q x b' : Way who a b (x :: P) Q -> effect (other who) Remote x b b' -> Way who a b' P Q.
Proof.
  intros W E. pose proof E as [(ev & R & S) (_ & _) _ Ct Du _ _ _]. destruct W as [Wf (e0 & R0 & S0) Wp Ws Wh Wl Wa Wd We Ww Wn Wc]. cbn [ctx] in R.
  destruct (replay_first _ _ _ _ _ R0) as (c1 & e1 & e2 & R1 & R2 & ->). rewrite R1 in R. injection R as -> ->.
  assert (Oo : other (other who) = who) by (now destruct who). rewrite Oo in Ct.
  inversion Wf as [|? ? Fx Wf']; subst.
  assert (Nx : C.received (w_ctl b) = true -> x <> Hello /\ ~ In Hello P).
  { intros Rc. rewrite Rc in Wh. destruct Wh as [A _]. split; [intros ->; apply A; now left|intros I; apply A; now right]. }
  assert (Fh : C.received (w_ctl b) = false -> x = Hello /\ ~ In Hello P).
  { intros Rc. rewrite Rc in Wh. destruct Wh as [_ (P' & X & A)]. injection X as -> ->. auto. }
  assert (Ge : forall j, j = 0%nat \/ (forall d i, x = Bulk i true d -> i <> j) -> sum (loaded j) P + sum (owing j) (w_due b') = sum (loaded j) (x :: P) + sum (owing j) (w_due b)).
  { intros j K. rewrite sum_cons. destruct x as [| |i n|i f pl|i f d|l n]; rewrite Du; cbn [loaded]; rewrite ?sum_app, ?sum_cons, ?sum_nil; cbn [owing]; try lia.
    rewrite owing_back. destruct Fx as [[X0 _] _]. destruct (Nat.eqb_spec j 0) as [->|J0]; cbn [orb].
    - rewrite (proj2 (Nat.eqb_neq 0 i)) by lia. destruct f; lia.
    - destruct (Nat.eqb_spec j i) as [->|N]; destruct f; try lia. destruct K as [K|K]; [contradiction|]. now destruct (K _ _ eq_refl). }
  constructor; auto.
  - exists e2. split; [exact R2|]. now rewrite S0, S, app_assoc.
  - destruct (C.received (w_ctl b)) eqn:Rc.
    + destruct (Nx eq_refl) as [Nh Ni]. destruct Wh as [_ B]. destruct x as [| |i n|i f pl|i f d|l n]; try (rewrite Ct, Rc; auto); [now destruct Nh|]. destruct Ct as (v & vs & _ & ->). cbn [C.confirm C.received C.effective]. rewrite Rc. auto.
    + destruct (Fh eq_refl) as [-> Ni]. rewrite Ct. cbn [C.adopt C.received C.effective]. auto.
  - destruct x as [| |i n|i f pl|i f d|l n]; try (rewrite Ct; exact Wl). destruct Ct as (v & vs & Av & ->). rewrite Av in Wl. now inversion Wl.
  - rewrite sum_cons in Wa. destruct x as [| |i n|i f pl|i f d|l n]; cbn [gots] in Wa; try (rewrite Ct; cbn [C.adopt C.awaiting]; lia). destruct Ct as (v & vs & Av & ->). rewrite Av in Wa. cbn [C.confirm C.awaiting length] in *. lia.
  - intros j J. specialize (Ww j J). assert (G := Ge j ltac:(destruct J as [J|J]; [now left|right; intros d i -> ->; exact (Wc _ _ (or_introl eq_refl) J)])). lia.
  - intros j J V. destruct (Wn j J V) as (A & B & D0). rewrite Forall_forall in Wf'. pose proof (proj1 (sum_least (loaded j) P (fun x X => proj1 (load_sign j x (Wf' _ X))))) as P0. pose proof (proj1 (load_sign j x Fx)) as P1.
    assert (G := Ge j ltac:(right; intros d i -> ->; rewrite sum_cons in A; cbn [loaded] in A, P1; rewrite Nat.eqb_refl, orb_true_r in A; destruct Fx as [_ [_ Fx]]; destruct d; [now destruct Fx|]; cbn [length] in A; lia)).
    rewrite sum_cons in *. repeat split; lia.
  - intros i d I. exact (Wc _ _ (or_intror I)).
Qed.
Theorem a_hears who a b P Q y a' : Way who a b P (y :: Q) -> effect who Remote y a a' -> Forall fine (y :: Q) -> Way who a' b P Q.
Proof.
  intros W E FQ. inversion FQ as [|? ? Fy FQ']; subst. pose proof E as [_ (R1 & R2) Pt Ct Du Fl _ _]. destruct W as [Wf (e0 & R0 & S0) Wp Ws Wh Wl Wa Wd We Ww Wn Wc]. cbn [ctx flip] in R1, R2.
  constructor; auto.
  - exists e0. now rewrite R1, R2.
  - destruct y; try (now rewrite Ct). destruct Ct as (v & vs & _ & ->). exact Ws.
  - rewrite sum_cons in Wa. destruct y as [| |i n|i f pl|i f d|l n]; cbn [hellos] in Wa; rewrite Du; rewrite ?sum_app, ?sum_cons, ?sum_nil; cbn [acks]; try lia. unfold back. destruct f; rewrite ?sum_cons, ?sum_nil; cbn [acks]; lia.
  - destruct y as [| |i n|i f pl|i f d|l n]; rewrite Du; auto; apply Forall_app; (split; [exact Wd|]); [now repeat constructor|]. destruct Fy as [[X0 X1] [X2 X3]]. assert (0 < Z.of_nat (length d)) by (destruct d; [now destruct X3|cbn; lia]).
    unfold back. destruct f; repeat constructor; cbn; lia.
  - apply (fw_even _ _ _ _ _ Fl). exact We.
  - intros j J.
    assert (Old : (fresh_top y a = true -> match y with Top i _ _ => i <> j | _ => True end) -> win (w_flow a') j + sum (loaded j) P + sum (owing j) (w_due b) + sum (granted j) Q = 65535).
    { intros N. rewrite (fw_win _ _ _ _ _ Fl j J N). assert (J' : j = 0%nat \/ In j (D.sending (w_flow a))).
      { destruct J as [J|J]; [now left|right]. destruct (fw_sending _ _ _ _ _ Fl _ J) as [K|(K & f & pl & ->)]; [exact K|]. now destruct (N K). }
      specialize (Ww j J'). rewrite sum_cons in Ww. destruct y as [| |i n|i f pl|i f d|l n]; cbn [granted] in Ww; lia. }
    destruct y as [| |i n|i f pl|i f d|l n]; try (apply Old; discriminate).
    destruct (Nat.eq_dec i j) as [->|N]; [|now apply Old]. destruct (fresh_top (Top j f pl) a) eqn:Fr; [|now apply Old].
    pose proof (fresh_idle _ _ _ _ _ eq_refl Fr) as V. destruct (fw_new _ _ _ _ _ Fl eq_refl) as [[X _]|[_ N]]; [discriminate X|].
    destruct Fy as [[X0 _] _]. rewrite N by (try exact We; lia). destruct (Wn j ltac:(lia) V) as (-> & -> & Z0). rewrite sum_cons in Z0. cbn [granted] in Z0. lia.
  - intros j J V. destruct (idle_before _ _ _ _ _ _ E V) as [V' K]. destruct (Wn j J V') as (A & B & D0). split; [exact A|]. split; [exact B|]. rewrite sum_cons in D0.
    rewrite Forall_forall in FQ'. pose proof (proj1 (sum_least (granted j) Q (fun x X => proj2 (load_sign j x (FQ' _ X))))). pose proof (proj2 (load_sign j y Fy)). lia.
  - intros i d I K. destruct (fw_sending _ _ _ _ _ Fl _ K) as [K'|(Fr & f & pl & ->)]; [exact (Wc _ _ I K')|].
    pose proof (fresh_idle _ _ _ _ _ eq_refl Fr) as V. rewrite Forall_forall in Wf. pose proof (Wf _ I) as [[X0 _] [_ N0]]. destruct (Wn i ltac:(lia) V) as (Z0 & _).
    pose proof (proj2 (sum_least (loaded i) P (fun x X => proj1 (load_sign i x (Wf _ X)))) _ I) as X. cbn [loaded] in X. rewrite Nat.eqb_refl, orb_true_r in X. destruct d; [now destruct N0|]. cbn [length] in X. lia.
Qed.
