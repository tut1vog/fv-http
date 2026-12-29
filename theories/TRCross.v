(** * SD-2.0-IX: an intermediary, whatever is spoken on either side

    [TRGate] leaves the client's side open and has HTTP/1.1 upstream: it
    speaks of octets and of counting there.  Here neither side has a
    version.  Of a connection there are only its facts ([TRCommon]); of the
    intermediary, three records ([Asked], [Sent], [Given]): where
    a request that it received begins, where one that it sent begins and
    for whom that was made, and where a response that it gives begins, for
    which request, and of which response upstream it was made.

    - [Sides]: what is asked of the two sides.  Each clause speaks of one
      side alone, so an instance for one version is good with any on the
      other.
    - [For_], the request that a response upstream answers: it comes from
      that connection's own facts, and the record of what was sent.
    - [cross_exact]: the core holds of it all exactly if it holds of each
      connection, no response is given for a request while it answers one
      sent for another, and final ones are made of final ones.
    - [cross_is]: with known origins, exactly if each response given is of
      one that answers a request sent for the same.
    - [cross_wrong], [cross_twice]: a response that answers another's
      request, and one response for two, whatever connections or streams
      they are on, are out of step.
    - [cross_right]: from end to end.

    Which response the intermediary has in hand, and when, is on the
    record that is given.  That such a record is what a program does is for
    an execution to show ([TRCrossH1] for HTTP/1.1 upstream). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRGate.
Import ListNotations.
Set Default Goal Selector "!".

Section Cross.
Context {E Ld Lu Rq : Type}.          (* [Rq]: the requests received *)
Variable Dn : @fact E Ld -> Prop.                      (* the facts of the client's side *)
Variable Up : nat -> @fact E Lu -> Prop.               (* those of each connection upstream *)
Variable Asked : Rq -> @spot Ld -> Prop.               (* that request begins there *)
Variable Sent : nat -> @spot Lu -> Origin Rq -> Prop.  (* a request sent begins there on that connection, and was made for that *)
Variable Given : @spot Ld -> Rq -> option (nat * @spot Lu) -> Prop.  (* a response begins there, given for that, made of the one there upstream *)

(** What a version answers for: of its own facts only.  [Rq] are the
    places where requests begin.  The same is asked of it whichever side
    of the intermediary it is on. *)
Record Talk {L} (K : @fact E L -> Prop) (Q : @spot L -> Prop) : Prop := {
  t_plain : forall m r, ~ K (Relays m r);
  t_asks : forall p q, K (Answers p q) -> Q q;
  t_way : forall p q, Q p -> ~ K (Answers p q);
  t_one : forall p q q', K (Answers p q) -> K (Answers p q') -> q = q';
  t_last : forall a c, Q a -> K (Says c) -> c_at c = a -> Some_unit c -> c_last c = true }.
(** What the record of the intermediary has to be, on each side. *)
Record Log_down (Q : @spot Ld -> Prop) : Prop := {
  l_asked : forall i a, Asked i a -> Q a;
  l_place : forall i a a', Asked i a -> Asked i a' -> a = a';
  l_owner : forall c q i j a, Sent c q (ClientRequest j) -> Asked i a -> Asked j a -> i = j;   (* no other stands where one does that something was sent for *)
  l_for : forall m i src q, Core Dn -> Given m i src -> Dn (Answers m q) -> Asked i q }.
Record Log_up (Q : @spot Lu -> Prop) : Prop := {
  l_sent : forall c q o, Sent c q o -> Q q;
  l_once : forall c q o o', Sent c q o -> Sent c q o' -> o = o' }.

Record Down_side : Prop := {
  dn_plain : forall m r, ~ Dn (Relays m r);
  dn_for : forall m i src q, Core Dn -> Given m i src -> Dn (Answers m q) -> Asked i q;
  dn_place : forall i a a', Asked i a -> Asked i a' -> a = a';
  dn_owner : forall c q i j a, Sent c q (ClientRequest j) -> Asked i a -> Asked j a -> i = j;
  dn_last : forall i a c, Asked i a -> Dn (Says c) -> c_at c = a -> Some_unit c -> c_last c = true }.
Record Up_side : Prop := {
  up_plain : forall c m r, ~ Up c (Relays m r);
  up_once : forall c q o o', Sent c q o -> Sent c q o' -> o = o';
  up_one : forall c p q q', Up c (Answers p q) -> Up c (Answers p q') -> q = q';
  up_way : forall c q o r, Sent c q o -> ~ Up c (Answers q r) }.
Theorem down_side Q : Talk Dn Q -> Log_down Q -> Down_side.
Proof. intros T L. constructor; [exact (t_plain _ _ T)|exact (l_for _ L)|exact (l_place _ L)|exact (l_owner _ L)|]. intros i a c A. exact (t_last _ _ T _ _ (l_asked _ L _ _ A)). Qed.
Theorem up_side Q : (forall c, Talk (Up c) Q) -> Log_up Q -> Up_side.
Proof. intros T L. constructor; [intros c; exact (t_plain _ _ (T c))|exact (l_once _ L)|intros c; exact (t_one _ _ (T c))|]. intros c q o r S. exact (t_way _ _ (T c) _ _ (l_sent _ L _ _ _ S)). Qed.
(** What was sent for a request was sent for one that is there. *)
Definition Held : Prop := forall c q i, Sent c q (ClientRequest i) -> exists a, Asked i a.
Hypothesis Ds : Down_side.
Hypothesis Us : Up_side.
Hypothesis Hd : Held.

(** ** All of it *)
Local Abbreviation line := (Ld + Lu)%type.
Definition side_ (h : option nat) : @fact E line -> Prop := match h with None => Re inl Dn | Some c => Re inr (Up c) end.
Definition dn_ (m : @spot Ld) : @spot (option nat * line) := ((None, inl (fst m)), snd m).
Definition up_at (c : nat) (p : @spot Lu) : @spot (option nat * line) := ((Some c, inr (fst p)), snd p).
Inductive Made3 : @fact (option nat * E) (option nat * line) -> Prop :=
| M_rsp m i c p : Given m i (Some (c, p)) -> Made3 (Relays (dn_ m) (up_at c p))
| M_req c q i a : Sent c q (ClientRequest i) -> Asked i a -> Made3 (Relays (up_at c q) (dn_ a))
| M_own c q : Sent c q ProxyOwn -> Made3 (Own (up_at c q)).
Definition Whole_run : @fact (option nat * E) (option nat * line) -> Prop := Joined side_ Made3.

Definition For_ (c : nat) (p : @spot Lu) (o : Origin Rq) : Prop := exists q, Up c (Answers p q) /\ Sent c q o.
Definition Due_ : Prop := forall m i c p q, Given m i (Some (c, p)) -> Dn (Answers m q) -> For_ c p (ClientRequest i).
Definition Due_not_else : Prop := forall m i c p q o, Given m i (Some (c, p)) -> Dn (Answers m q) -> For_ c p o -> o = ClientRequest i.
Definition Finals : Prop := forall m i c p x y, Given m i (Some (c, p)) -> Dn (Says x) -> Up c (Says y) -> c_at x = m -> c_at y = p -> Some_unit x -> Some_unit y -> c_last x = true -> c_last y = true.
Definition No_clash_ : Prop := Core Dn /\ (forall c, Core (Up c)) /\ Due_not_else /\ Finals.
Definition In_step : Prop := Core Dn /\ (forall c, Core (Up c)) /\ Due_ /\ Finals.

Lemma dn_same m m' : dn_ m = dn_ m' -> m = m'.
Proof. destruct m, m'. unfold dn_. cbn. now intros [= -> ->]. Qed.
Lemma up_same c c' p p' : up_at c p = up_at c' p' -> c = c' /\ p = p'.
Proof. destruct p, p'. unfold up_at. cbn. now intros [= -> -> ->]. Qed.
Lemma l_inj (a b : Ld) : @inl Ld Lu a = inl b -> a = b. Proof. now intros [= ->]. Qed.
Lemma r_inj (a b : Lu) : @inr Ld Lu a = inr b -> a = b. Proof. now intros [= ->]. Qed.
Lemma sides_core : (forall h, Core (side_ h)) <-> Core Dn /\ forall c, Core (Up c).
Proof.
  split.
  - intros H. split; [exact (proj1 (re_core _ l_inj _) (H None))|]. intros c. exact (proj1 (re_core _ r_inj _) (H (Some c))).
  - intros [A B] [c|]; [exact (proj2 (re_core _ r_inj _) (B c))|exact (proj2 (re_core _ l_inj _) A)].
Qed.
Lemma sides_plain h m r : ~ side_ h (Relays m r).
Proof. destruct h as [c|]; intros H; apply re_relays_ in H as (? & ? & _ & _ & H); [exact (up_plain Us _ _ _ H)|exact (dn_plain Ds _ _ H)]. Qed.
Lemma run_answers m q : Whole_run (Answers m q) -> (exists m0 q0, Dn (Answers m0 q0) /\ m = dn_ m0 /\ q = dn_ q0) \/ exists c p0 q0, Up c (Answers p0 q0) /\ m = up_at c p0 /\ q = up_at c q0.
Proof. intros J. apply join_answers in J as ([c|] & m1 & q1 & H & -> & ->); apply re_answers_ in H as (m0 & q0 & -> & -> & H); [right|left]; eauto 7. Qed.
Lemma run_relays m r : Whole_run (Relays m r) -> (exists m0 i c p, Given m0 i (Some (c, p)) /\ m = dn_ m0 /\ r = up_at c p) \/ exists c q i a, Sent c q (ClientRequest i) /\ Asked i a /\ m = up_at c q /\ r = dn_ a.
Proof. intros J. apply join_relays in J. inversion J; subst; [left|right]; eauto 9. Qed.
Lemma run_own m : Whole_run (Own m) -> exists c q, Sent c q ProxyOwn /\ m = up_at c q.
Proof. intros J. apply join_own in J. inversion J; subst. eauto. Qed.
Lemma ans_dn m q : Dn (Answers m q) -> Whole_run (Answers (dn_ m) (dn_ q)).
Proof. intros H. exact (J_answers _ _ None _ _ (R_answers inl _ _ _ H)). Qed.
Lemma ans_up c p q : Up c (Answers p q) -> Whole_run (Answers (up_at c p) (up_at c q)).
Proof. intros H. exact (J_answers _ _ (Some c) _ _ (R_answers inr _ _ _ H)). Qed.
Lemma says_split c0 : Whole_run (Says c0) -> (exists x, Dn (Says x) /\ c_at c0 = dn_ (c_at x) /\ (Some_unit c0 <-> Some_unit x) /\ c_last c0 = c_last x) \/ exists c x, Up c (Says x) /\ c_at c0 = up_at c (c_at x) /\ (Some_unit c0 <-> Some_unit x) /\ c_last c0 = c_last x.
Proof. intros J. apply join_says in J as ([c|] & c1 & H & ->); apply re_says_ in H as (x & -> & H); [right; exists c, x|left; exists x]; (split; [exact H|]); (split; [reflexivity|]); (split; [reflexivity|reflexivity]). Qed.

Theorem clash_free : No_clash_ -> Core Whole_run.
Proof.
  intros (Dc & Uc & Du & Fi). apply hops_core; [apply sides_core; auto| |].
  - intros m q r q' A Re A'. fold Whole_run in *. apply run_relays in Re as [(m0 & i & c & p & G & -> & ->)|(c & q0 & i & a & S & _ & -> & _)].
    + apply run_answers in A as [(m1 & q1 & A & Em & ->)|(? & ? & ? & _ & X & _)]; [|discriminate X]. apply dn_same in Em as <-. apply run_answers in A' as [(? & ? & _ & X & _)|(c1 & p1 & q2 & A' & Ep & ->)]; [discriminate X|]. apply up_same in Ep as [<- <-].
      split.
      * intros O. apply run_own in O as (c1 & q3 & S & Eq). apply up_same in Eq as [<- <-]. discriminate (Du _ _ _ _ _ _ G A (ex_intro _ _ (conj A' S))).
      * intros x Re. apply run_relays in Re as [(? & ? & ? & ? & _ & X & _)|(c1 & q3 & j & a & S & As & Eq & ->)]; [discriminate X|]. apply up_same in Eq as [<- <-]. pose proof (Du _ _ _ _ _ _ G A (ex_intro _ _ (conj A' S))) as Ej. injection Ej as ->. f_equal. exact (dn_place Ds _ _ _ As (dn_for Ds _ _ _ _ Dc G A)).
    + exfalso. apply run_answers in A as [(? & ? & _ & X & _)|(c1 & p1 & q1 & A & Ep & _)]; [discriminate X|]. apply up_same in Ep as [<- <-]. exact (up_way Us _ _ _ _ S A).
  - intros m r x y Re Jx Jy Ex Ey Sx Sy La. fold Whole_run in *. apply says_split in Jy as [(y0 & Hy & Ay & Uy & ->)|(c1 & y0 & Hy & Ay & Uy & ->)]; apply says_split in Jx as [(x0 & Hx & Ax & Ux & Lx)|(c2 & x0 & Hx & Ax & Ux & Lx)]; rewrite Lx in La; rewrite Ax in Ex; rewrite Ay in Ey; subst m r;
      apply run_relays in Re as [(m0 & i & c & p & G & Em & Er)|(c & q0 & i & a & S & As & Em & Er)]; try discriminate Em; try discriminate Er.
    + apply dn_same in Er. exact (dn_last Ds _ _ _ As Hy Er (proj1 Uy Sy)).
    + apply dn_same in Em. apply up_same in Er as [-> Er]. exact (Fi _ _ _ _ _ _ G Hx Hy Em Er (proj1 Ux Sx) (proj1 Uy Sy) La).
Qed.
Lemma core_sides : Core Whole_run -> Core Dn /\ forall c, Core (Up c).
Proof. intros C. apply sides_core. exact (proj1 (core_hops _ _ sides_plain C)). Qed.
Lemma core_due : Core Whole_run -> Due_not_else.
Proof.
  intros C m i c p q o G A (q' & Au & S). destruct (k_cross _ C _ _ _ _ (ans_dn _ _ A) (J_relays _ _ _ _ (M_rsp _ _ _ _ G)) (ans_up _ _ _ Au)) as [No Ro].
  destruct o as [|j]; [destruct No; exact (J_own _ _ _ (M_own _ _ S))|]. destruct (Hd _ _ _ S) as (a & As). pose proof (Ro _ (J_relays _ _ _ _ (M_req _ _ _ _ S As))) as Eq. apply dn_same in Eq as ->. f_equal. symmetry. exact (dn_owner Ds _ _ _ _ _ S (dn_for Ds _ _ _ _ (proj1 (core_sides C)) G A) As).
Qed.
Lemma core_finals : Core Whole_run -> Finals.
Proof.
  intros C m i c p x y G Hx Hy <- <- Sx Sy La. exact (k_kind _ C _ _ _ _ (J_relays _ _ _ _ (M_rsp _ _ _ _ G)) (J_says _ _ None _ (R_says inl _ _ Hx)) (J_says _ _ (Some c) _ (R_says inr _ _ Hy)) eq_refl eq_refl Sx Sy La).
Qed.
Theorem cross_exact : Core Whole_run <-> No_clash_.
Proof. split; [|exact clash_free]. intros C. destruct (core_sides C) as [A B]. split; [exact A|]. split; [exact B|]. split; [exact (core_due C)|exact (core_finals C)]. Qed.
Lemma for_one c p o o' : For_ c p o -> For_ c p o' -> o = o'.
Proof. intros (q & A & S) (q' & A' & S'). rewrite (up_one Us _ _ _ _ A A') in S. exact (up_once Us _ _ _ _ S S'). Qed.
Theorem step_core : In_step -> Core Whole_run.
Proof. intros (A & B & D & Fi). apply clash_free. split; [exact A|]. split; [exact B|]. split; [|exact Fi]. intros m i c p q o G An Fo. exact (for_one _ _ _ _ Fo (D _ _ _ _ _ G An)). Qed.
Theorem cross_is : In_step <-> Core Whole_run /\ Known Whole_run.
Proof.
  split.
  - intros I. split; [exact (step_core I)|]. destruct I as (Dc & _ & D & _). intros m r Re (q & A). apply run_relays in Re as [(m0 & i & c & p & G & -> & ->)|(c & q0 & i & a & S & _ & -> & _)].
    + apply run_answers in A as [(m1 & q1 & A & Em & ->)|(? & ? & ? & _ & X & _)]; [|discriminate X]. apply dn_same in Em as <-. destruct (D _ _ _ _ _ G A) as (q' & Au & S). exists (up_at c q'). split; [exact (ans_up _ _ _ Au)|]. right. exists (dn_ q1). exact (J_relays _ _ _ _ (M_req _ _ _ _ S (dn_for Ds _ _ _ _ Dc G A))).
    + exfalso. apply run_answers in A as [(? & ? & _ & X & _)|(c1 & p1 & q1 & A & Ep & _)]; [discriminate X|]. apply up_same in Ep as [<- <-]. exact (up_way Us _ _ _ _ S A).
  - intros [C Kn]. pose proof (proj1 cross_exact C) as (A & B & D & Fi). split; [exact A|]. split; [exact B|]. split; [|exact Fi]. intros m i c p q G An. destruct (Kn _ _ (J_relays _ _ _ _ (M_rsp _ _ _ _ G)) (ex_intro (fun q => Whole_run (Answers (dn_ m) q)) _ (ans_dn _ _ An))) as (q' & Aq & Kq).
    apply run_answers in Aq as [(? & ? & _ & X & _)|(c1 & p1 & q1 & Au & Ep & ->)]; [discriminate X|]. apply up_same in Ep as [<- <-]. assert (S : exists o, Sent c q1 o).
    { destruct Kq as [O|(z & Re)]; [apply run_own in O as (c2 & q2 & S & E9)|apply run_relays in Re as [(? & ? & ? & ? & _ & X & _)|(c2 & q2 & j & a & S & _ & E9 & _)]; [discriminate X|]]; apply up_same in E9 as [<- <-]; eauto. }
    destruct S as (o & S). assert (Fo : For_ c p o) by (exists q1; auto). rewrite (D _ _ _ _ _ _ G An Fo) in Fo. exact Fo.
Qed.
Theorem cross_wrong m i c p q o : Given m i (Some (c, p)) -> Dn (Answers m q) -> For_ c p o -> o <> ClientRequest i -> ~ Core Whole_run.
Proof. intros G A Fo N C. exact (N (core_due C _ _ _ _ _ _ G A Fo)). Qed.
Theorem cross_unknown m i c p q : Given m i (Some (c, p)) -> Dn (Answers m q) -> (forall o, ~ For_ c p o) -> ~ In_step /\ (Core Whole_run -> ~ Known Whole_run).
Proof. intros G A N. assert (Q : ~ In_step) by (intros (_ & _ & D & _); exact (N _ (D _ _ _ _ _ G A))). split; [exact Q|]. intros C K. exact (Q (proj2 cross_is (conj C K))). Qed.
Theorem cross_twice m m' i j c p q q' o : Given m i (Some (c, p)) -> Dn (Answers m q) -> Given m' j (Some (c, p)) -> Dn (Answers m' q') -> i <> j -> For_ c p o -> ~ Core Whole_run.
Proof. intros G A G' A' N Fo C. pose proof (core_due C _ _ _ _ _ _ G A Fo) as X. rewrite (core_due C _ _ _ _ _ _ G' A' Fo) in X. injection X as X. exact (N (eq_sym X)). Qed.
(** From end to end: the response at [m] answers the request at [q], and
    what it was made of answers one that was made of that. *)
Theorem cross_right m i c p q : In_step -> Given m i (Some (c, p)) -> Dn (Answers m q) -> Asked i q /\ exists q', Up c (Answers p q') /\ Sent c q' (ClientRequest i) /\ Whole_run (Relays (up_at c q') (dn_ q)).
Proof.
  intros (Dc & _ & D & _) G A. pose proof (dn_for Ds _ _ _ _ Dc G A) as As. split; [exact As|]. destruct (D _ _ _ _ _ G A) as (q' & Au & S). exists q'. split; [exact Au|]. split; [exact S|]. exact (J_relays _ _ _ _ (M_req _ _ _ _ S As)).
Qed.
End Cross.
