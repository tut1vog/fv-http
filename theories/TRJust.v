(** * SD-2.0: what is declared, and on what grounds (SD2-F34 to SD2-F37)

    An end that declares a message to be all there makes a claim, and
    [TRCommon.Core] asks of claims that they do not contradict one another.
    Here is asked, of the same declarations, whether what they rest on was
    there when they were made.  Nothing of the core is changed.

    For any version:
    - [Backed]: when a reader says that a message is whole, its writer has
      by then committed itself to that very end.
    - [open_two]: a writer that has said so far this much, and a reader
      that says that this is all: these facts satisfy the core, and
      [Known] (which has nothing to ask here), whatever the version is.
      So the core cannot tell, and no
      condition on facts without their times can: with [lucky_two] the
      writer comes to the same end later, and the facts are those of a
      reader that waited.

    For HTTP/3, where the declaration ([CDone]) is an act of its own:
    - [Justified3]: at each declaration the end had learnt that the half was
      over, had decoded every section that it had read, and had a final
      message.  The declaration is the act itself, and is there whether or
      not a message can be made out.  The condition is on what that end had
      done by then: it speaks neither of what the other end meant nor of
      the core.
    - [Wrong_done]: a declaration made when the sender had not ended the
      half.  It is had from the transport's events alone.
    - [just_not_wrong], [just_backed]: with [Justified3] no declaration is
      wrong, and in an execution read alike every one is backed.
    - [just_core]: the facts of the connection then satisfy the core.
    - [core3_is]: when the core is satisfied in an execution read alike,
      exactly: each declaration made too soon has met with nothing further,
      no more of the message, no end and no reset ([Unmet]).
    - [ended_same]: where the sender of a half comes to end or reset it, the
      core alone finds the declarations there that were made too soon.  It
      does so then, and not when they are made.
    - [just_prefix], [unjust_stays]: what lacks its grounds lacks them
      whatever comes after.
    - [quiet_after]: once a sender has left the connection, nothing comes
      that could contradict what is said of it.

    What grounds are:
    - [View], [Fits], [Supports]: what an end has done itself; the histories
      in which it would have done just that; and what is so in all of
      them.  Which fit is a matter of the transport alone, and the core is
      not in it.
    - [supports_end]: that the other's half is over and all of it was read,
      is so in every history that fits exactly when the end has learnt of
      it ([CEnd]).
    - [evidence_supports]: with the grounds of [Justified3], the message is
      there, final and whole, in every history that fits and in which both
      ends cut and decode alike.
    - [evidence_own]: they are had from the view alone.

    On times (F35):
    - [read_then], [done_then]: what an end claims by what it had decoded at
      the time is among the facts.
    - [Late_says]: the same with whatever is decoded in the end, and so the
      facts of [Conn3] have it; [late_more]: that is never less;
      [late_same]: with grounds, and both ends reading alike, it is the
      same. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Life HSH3Dom HSH3Inst TRCommon TRConn3.
From FvHttp Require HFXH2Front.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation interim := HFXH2Front.interim_fields.
Local Abbreviation rd up := (opposite (wr up)).

(** ** Any version *)
Section Any.
Context {E L T : Type}.
(** What the writers have committed themselves to by the end of a trace,
    and what is declared as its last event. *)
Variables held declared : list T -> @claim E L -> Prop.
Definition Met (c w : @claim E L) : Prop := c_line w = c_line c /\ c_from w = c_from c /\ c_to w = c_to c /\ c_last w = c_last c /\ c_ext w = Whole.
Definition Backed (t : list T) : Prop := forall t1 t2 c, t = t1 ++ t2 -> declared t1 c -> c_ext c = Whole -> exists w, held t1 w /\ Met c w.
Theorem backed_prefix t t' : Backed (t ++ t') -> Backed t.
Proof. intros B t1 t2 c -> D. apply (B t1 (t2 ++ t')); [now rewrite <- app_assoc|exact D]. Qed.
End Any.
Section Two.
Context {E L : Type}.
Variables (l : L) (n : nat) (x : E).
Definition so_far : @claim E L := Claim (Some x) l 0 n Part true.
Definition all_of : @claim E L := Claim (Some x) l 0 n Whole true.
Lemma two_core (P : @fact E L -> Prop) : (forall f, P f -> f = Says so_far \/ f = Says all_of) -> Core P /\ Known P.
Proof.
  intros H. split; [constructor|intros m r K; apply H in K as [K|K]; discriminate K]; try (intros; match goal with K : P _ |- _ => apply H in K as [K|K]; discriminate K end).
  - intros c d Hc Hd _. apply H in Hc as [[= ->]|[= ->]]; apply H in Hd as [[= ->]|[= ->]]; unfold Agree, Within; cbn; (split; [congruence|]); repeat split; intros; auto; try discriminate; lia.
  - intros c d y Hc Hd _ _ _ _ _ _. apply H in Hc as [[= ->]|[= ->]]; apply H in Hd as [[= ->]|[= ->]]; cbn; lia.
Qed.
Definition held2 (t : list bool) (c : @claim E L) : Prop := In true t /\ c = so_far.                                     (* [true]: the writer writes [n] octets *)
Definition held2' (t : list bool) (c : @claim E L) : Prop := held2 t c \/ (exists a b, t = a ++ true :: b /\ In true b) /\ c = all_of.   (* and, the second time, says that this is all *)
Definition done2 (t : list bool) (c : @claim E L) : Prop := (exists t0, t = t0 ++ [false]) /\ c = all_of.                       (* [false]: the reader says that this is all *)
Definition facts2 (h : list bool -> @claim E L -> Prop) (t : list bool) (f : @fact E L) : Prop := exists c t1 t2, t = t1 ++ t2 /\ (h t1 c \/ done2 t1 c) /\ f = Says c.
Theorem open_two : Core (facts2 held2 [true; false]) /\ Known (facts2 held2 [true; false]) /\ facts2 held2 [true; false] (Says all_of) /\ ~ Backed held2 done2 [true; false].
Proof.
  destruct (two_core (facts2 held2 [true; false])) as [C K]; [intros f (c & t1 & t2 & _ & [[_ ->]|[_ ->]] & ->); auto|]. split; [exact C|]. split; [exact K|]. split.
  - exists all_of, [true; false], []. split; [reflexivity|]. split; [right; split; [exists [true]; reflexivity|reflexivity]|reflexivity].
  - intros B. destruct (B [true; false] [] all_of eq_refl) as (w & [_ ->] & (_ & _ & _ & _ & W)); [split; [exists [true]; reflexivity|reflexivity]|reflexivity|discriminate W].
Qed.
(** The writer comes to that very end afterwards, or before. *)
Theorem lucky_two : (forall f, facts2 held2' [true; false; true] f <-> facts2 held2' [true; true; false] f) /\ Core (facts2 held2' [true; false; true]) /\
  ~ Backed held2' done2 [true; false; true] /\ Backed held2' done2 [true; true; false].
Proof.
  assert (A : forall t f, In true t -> (exists a b, t = a ++ true :: b /\ In true b) -> (exists t1 t2 t0, t = t1 ++ t2 /\ t1 = t0 ++ [false]) -> (facts2 held2' t f <-> f = Says so_far \/ f = Says all_of)).
  { intros t f I W _. split; [intros (c & t1 & t2 & _ & [[[_ ->]|[_ ->]]|[_ ->]] & ->); auto|]. intros [->| ->]; [exists so_far|exists all_of]; exists t, []; rewrite app_nil_r; (split; [reflexivity|]); (split; [left|reflexivity]); [left; split; auto|right; auto]. }
  assert (A1 : forall f, facts2 held2' [true; false; true] f <-> f = Says so_far \/ f = Says all_of).
  { intros f. apply A; [now left|exists [], [false; true]; split; [reflexivity|cbn; auto]|exists [true; false], [true], [true]; split; reflexivity]. }
  assert (A2 : forall f, facts2 held2' [true; true; false] f <-> f = Says so_far \/ f = Says all_of).
  { intros f. apply A; [now left|exists [], [true; false]; split; [reflexivity|cbn; auto]|exists [true; true; false], [], [true; true]; split; reflexivity]. }
  split; [intros f; rewrite A1, A2; tauto|]. split; [exact (proj1 (two_core _ (fun f => proj1 (A1 f))))|]. split.
  - intros B. destruct (B [true; false] [true] all_of eq_refl) as (w & H & (_ & _ & _ & _ & W)); [split; [exists [true]; reflexivity|reflexivity]|reflexivity|]. destruct H as [[_ ->]|[(a & b & Q & I) _]]; [discriminate W|].
    destruct a as [|a0 [|a1 a]]; cbn in Q; [injection Q as <-; destruct I as [I|[]]; discriminate I|discriminate Q|destruct a; discriminate Q].
  - intros t1 t2 c Et [(t0 & ->) ->] _. exists all_of. split; [|repeat split; reflexivity]. right. split; [|reflexivity]. destruct t0 as [|a [|b [|d t0]]]; cbn in Et; [discriminate Et|discriminate Et|injection Et as <- <- _; exists [], [true; false]; split; [reflexivity|cbn; auto]|destruct t0; discriminate Et].
Qed.
End Two.

(** ** HTTP/3: what is claimed, at its time *)
Definition Reads_says (up : bool) (i : nat) (t1 : list cev) m : Prop := exists d, Decodes (rd up) i (xs t1) d /\ In m (msgs up false 0 (place 0 0 d (heard (rd up) i (xs t1)))).
Definition Done_says (up : bool) (i : nat) (t1 : list cev) m : Prop := exists d x, Decodes (rd up) i (xs t1) d /\ Told (rd up) i t1 x /\ In m (msgs up true x (place 0 0 d (heard (rd up) i (xs t1)))).
Lemma decodes_then who i (t t1 t2 : list cev) d : t = t1 ++ t2 -> Decodes who i (xs t1) d -> Decodes who i (xs t) d.
Proof. intros ->. rewrite xs_app. intros D j fs E. destruct (D j fs E) as (s & f & I & S). exists s, f. split; [apply in_or_app; now left|exact S]. Qed.
Theorem read_then up i t1 t2 m : is_req i -> Reads_says up i t1 m -> Conn3 (t1 ++ t2) (Says (claim3 i up m)).
Proof. intros Rq (d & D & I). exact (N_read _ _ _ t1 t2 d _ Rq eq_refl (decodes_then _ _ _ _ _ _ eq_refl D) I). Qed.
Theorem done_then up i t1 t2 m : is_req i -> Done_says up i t1 m -> Conn3 (t1 ++ CDone (rd up) i :: t2) (Says (claim3 i up m)).
Proof. intros Rq (d & x & D & X & I). exact (N_done _ _ _ t1 t2 d x _ Rq eq_refl (decodes_then _ _ _ _ _ _ eq_refl D) X I). Qed.
(** With what is decoded at any time in [t]. *)
Definition Late_says (up : bool) (i : nat) (t1 t : list cev) m : Prop := exists d x, Decodes (rd up) i (xs t) d /\ Told (rd up) i t1 x /\ In m (msgs up true x (place 0 0 d (heard (rd up) i (xs t1)))).
Theorem late_more up i t1 t2 m : Done_says up i t1 m -> Late_says up i t1 (t1 ++ t2) m.
Proof. intros (d & x & D & X & I). exists d, x. split; [exact (decodes_then _ _ _ _ _ _ eq_refl D)|auto]. Qed.

(** ** Grounds *)
(** All sections decoded, and a final message there, whole. *)
Definition Justified3 (t : list cev) : Prop := forall up i t1 t2, is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> In (CEnd (rd up) i) t1 /\
  exists d, Decodes (rd up) i (xs t1) d /\ (forall a z, ~ In (a, z, PHead None) (place 0 0 d (heard (rd up) i (xs t1)))) /\ exists f z, In (f, z, true, true) (msgs up true 1 (place 0 0 d (heard (rd up) i (xs t1)))).
Definition Wrong_done (up : bool) (i : nat) (t1 : list cev) : Prop := ~ In (XFin (wr up) i) (xs t1).
Theorem just_prefix t t' : Justified3 (t ++ t') -> Justified3 t.
Proof. intros B up i t1 t2 Rq ->. apply (B up i t1 (t2 ++ t') Rq). now rewrite <- app_assoc. Qed.
Lemma told_fin t s up i t1 t2 : CRun t s -> t = t1 ++ t2 -> In (CEnd (rd up) i) t1 -> In (XFin (wr up) i) (xs t1).
Proof.
  intros R E I. apply in_split in I as (a & b & ->). rewrite E, <- app_assoc in R. destruct (crun_at _ _ _ _ R) as (s1 & s2 & R1 & S). destruct (end_inv _ _ _ _ S) as [Fi _]. rewrite opposite_twice in Fi. rewrite xs_app. apply in_or_app. left. exact (fin_flag _ _ _ _ (crun_x _ _ R1) Fi).
Qed.
Theorem just_not_wrong t s up i t1 t2 : CRun t s -> Justified3 t -> is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> ~ Wrong_done up i t1.
Proof. intros R B Rq E W. exact (W (told_fin _ _ _ _ _ _ R E (proj1 (B _ _ _ _ Rq E)))). Qed.

(** ** Messages with another end *)
Lemma msgs_back up e x l : forall k f z h, nth_error (msgs up e x l) k = Some (f, z, true, h) -> h = e /\ exists z0, z = z0 + x /\ forall e' x', nth_error (msgs up e' x' l) k = Some (f, z0 + x', true, e').
Proof.
  destruct up; cbn [msgs].
  - destruct l as [|[[a z0] p] l]; intros [|k] f z h N; try discriminate N; [|destruct k; discriminate N]. injection N as <- <- <-. eauto 6.
  - induction l as [|[[a z0] p] l IH]; intros k f z h N; [destruct k; discriminate N|]. destruct p as [[fs|]|b]; cbn [spans3] in *; [destruct (interim fs)| |].
    + destruct k as [|k]; [discriminate N|]. exact (IH _ _ _ _ N).
    + destruct k as [|k]; [|destruct k; discriminate N]. injection N as <- <- <-. eauto 6.
    + destruct k; discriminate N.
    + destruct k as [|k]; [|destruct k; discriminate N]. injection N as <- <- <-. eauto 6.
Qed.
Lemma msgs_front up e x l : forall k f z h, nth_error (msgs up e x l) k = Some (f, z, false, h) -> h = true /\ forall e' x', nth_error (msgs up e' x' l) k = Some (f, z, false, true).
Proof.
  destruct up; cbn [msgs].
  - destruct l as [|[[a z0] p] l]; intros [|k] f z h N; try discriminate N. destruct k; discriminate N.
  - induction l as [|[[a z0] p] l IH]; intros k f z h N; [destruct k; discriminate N|]. destruct p as [[fs|]|b]; cbn [spans3] in *; [destruct (interim fs)| |].
    + destruct k as [|k]; [injection N as <- <- <-; auto|]. exact (IH _ _ _ _ N).
    + destruct k as [|k]; [discriminate N|destruct k; discriminate N].
    + destruct k; discriminate N.
    + destruct k as [|k]; [discriminate N|destruct k; discriminate N].
Qed.
Lemma msgs_in up e x l f z la h : In (f, z, la, h) (msgs up e x l) -> (la = true /\ h = e) \/ (la = false /\ h = true).
Proof. intros I. apply In_nth_error in I as (k & N). destruct la; [left|right]; (split; [reflexivity|]); [exact (proj1 (msgs_back _ _ _ _ _ _ _ _ N))|exact (proj1 (msgs_front _ _ _ _ _ _ _ _ N))]. Qed.
Lemma place_some d l : (forall x, In x l -> fst x <> []) -> forall a n f z p, In (f, z, p) (place a n d l) -> a <= f < z.
Proof.
  induction l as [|[txt u] l IH]; intros H a n f z p; [intros []|]. assert (Nt : 0 < len txt) by (specialize (H _ (or_introl eq_refl)); destruct txt; [now destruct H|cbn; lia]). specialize (IH (fun x I => H x (or_intror I)) (a + len txt) (S n) f z p). cbn [place].
  destruct u as [ty|[]|c|g]; intros I; try (specialize (IH I); lia); (destruct I as [[= <- <- _]|I]; [lia|specialize (IH I); lia]).
Qed.
Lemma msgs_some up e x l : (forall f z p, In (f, z, p) l -> f < z) -> forall b f z la h, Sorted3 b l -> In (f, z, la, h) (msgs up e x l) -> f < z.
Proof.
  intros H b f z la h S. destruct up; cbn [msgs].
  - destruct l as [|[[a z0] p] l]; [intros []|]. intros [[= <- <- _ _]|[]]. inversion S; subst. specialize (H _ _ _ (or_introl eq_refl)). pose proof (stop_far l z0 z0 ltac:(assumption) (le_n _)). lia.
  - revert b S. induction l as [|[[a z0] p] l IH]; intros b S; [intros []|]. inversion S; subst. pose proof (H _ _ _ (or_introl eq_refl)) as Lz. pose proof (stop_far l z0 z0 ltac:(assumption) (le_n _)) as Far. cbn [spans3]. destruct p as [[fs|]|b0]; [destruct (interim fs)| |].
    + intros [[= <- <- _ _]|I]; [exact Lz|]. refine (IH _ _ ltac:(eassumption) I). intros f1 z1 p1 J. exact (H f1 z1 p1 (or_intror J)).
    + intros [[= <- <- _ _]|[]]. lia.
    + intros [].
    + intros [[= <- <- _ _]|[]]. lia.
Qed.

(** ** Read alike *)
(** What has not met with anything further. *)
Definition Unmet (t : list cev) : Prop := forall up i t1 t2 d f z, is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> ~ In (CEnd (rd up) i) t1 -> Decodes (rd up) i (xs t) d ->
  In (f, z, true, true) (msgs up true 0 (place 0 0 d (heard (rd up) i (xs t1)))) -> In (f, z, true, false) (msgs up false 0 (wrote3 up i t t)) /\ ~ In (XFin (wr up) i) (xs t) /\ ~ In (XReset (wr up) i) (xs t).
Lemma just_unmet t : Justified3 t -> Unmet t.
Proof. intros B up i t1 t2 d f z Rq E N. destruct (N (proj1 (B _ _ _ _ Rq E))). Qed.
Lemma prompted_unmet t : Prompted t -> Unmet t.
Proof. intros B up i t1 t2 d f z Rq E N. destruct (N (B _ _ _ _ E)). Qed.
Section Alike.
Variables (t : list cev) (s : ist).
Hypothesis R : CRun t s.
Hypothesis Sd : forall w, Sound3 w (xs t).
Local Abbreviation full up i := (wrote3 up i t t).
Lemma in_xs (e : xev) l : In e (xs l) <-> In (CX e) l.
Proof. unfold xs. rewrite in_flat_map. split; [intros ([y| |] & Q1 & Q2); [destruct Q2 as [->|[]]; exact Q1|destruct Q2|destruct Q2]|]. intros I. exists (CX e). split; [exact I|now left]. Qed.
Lemma fin_is w i : x_fin s w i = true <-> In (XFin w i) (xs t).
Proof. pose proof (crun_x _ _ R) as X. split; [exact (fin_flag _ _ _ _ X)|exact (proj1 (flags_run _ _ X w i))]. Qed.
Definition ends_ (up : bool) (i : nat) : nat := if x_fin s (wr up) i then 1 else 0.
Definition Off (up : bool) (i : nat) : Prop := ~ In (XFin (wr up) i) (xs t) /\ In (XReset (wr up) i) (xs t).
Lemma ends_one up i : In (XFin (wr up) i) (xs t) -> ends_ up i = 1.
Proof. intros I. unfold ends_. now rewrite (proj2 (fin_is _ _) I). Qed.
Lemma ends_none up i : ~ In (XFin (wr up) i) (xs t) -> ends_ up i = 0.
Proof. intros I. unfold ends_. destruct (x_fin s (wr up) i) eqn:Q; [|reflexivity]. now destruct (I (proj1 (fin_is _ _) Q)). Qed.
Lemma heard_some up i t1 t2 : t = t1 ++ t2 -> forall x, In x (heard (rd up) i (xs t1)) -> fst x <> [].
Proof. intros E x I. destruct (read_part t Sd up i _ _ E) as (r & Er). apply (proj2 (Sd (wr up)) i). rewrite Er. apply in_or_app. now left. Qed.
Theorem done_some up i t1 t2 d x f z l h : t = t1 ++ t2 -> In (f, z, l, h) (msgs up true x (place 0 0 d (heard (rd up) i (xs t1)))) -> f < z.
Proof. intros E. refine (msgs_some _ _ _ _ (fun a b p I => proj2 (place_some d _ (heard_some up i _ _ E) 0 0 a b p I)) 0 _ _ _ _ (place_sorted _ _ _ _)). Qed.
Definition Of_ (c : @claim nat line3) : Prop := (exists up i k z' h', nth_error (msgs up false (ends_ up i) (full up i)) k = Some (c_from c, z', c_last c, h') /\ c_who c = Some i /\ c_line c = inl (i, up) /\ c_to c <= z' /\
    (c_ext c = Whole -> c_to c = z' /\ (c_last c = true -> ~ Off up i)) /\ (c_ext c = Broken -> c_last c = true /\ Off up i)) \/
  exists up i m, In m (cuts 0 (said (wr up) i (xs t))) /\ c = cut3 i up m.
(** Part of what was written, or an interim response. *)
Lemma of_open up i v k f z l h : Below v (full up i) -> nth_error (msgs up false 0 v) k = Some (f, z, l, h) -> Of_ (claim3 i up (f, z, l, h)).
Proof.
  intros B N. destruct (msgs_up up false false 0 (ends_ up i) _ _ 0 _ _ _ _ _ (Nat.le_0_l _) B (place_sorted _ _ _ _) (fun Q : false = true => False_ind _ (Bool.diff_false_true Q)) N) as (z' & h' & N' & Le & Wh & Lt & Lf). left. exists up, i, k, z', h'. cbn.
  split; [exact N'|]. repeat split; auto; destruct h; try discriminate; auto. intros ->. now specialize (Lt eq_refl).
Qed.
Lemma of_there up i k f z h0 e x : nth_error (msgs up e 0 (full up i)) k = Some (f, z, true, h0) -> x = ends_ up i -> ~ Off up i -> Of_ (claim3 i up (f, z + x, true, true)).
Proof.
  intros N -> No. pose proof (msgs_back _ _ _ _ _ _ _ _ N) as (_ & z0 & E & A). rewrite Nat.add_0_r in E. subst z0. left. exists up, i, k, (z + ends_ up i), false. cbn. split; [apply A|]. repeat split; auto; discriminate.
Qed.
Hypothesis Un : Unmet t.
Lemma conn3_there c : Conn3 t (Says c) -> Of_ c.
Proof.
  intros H. pose proof (crun_x _ _ R) as X. inversion H as [up i t1 t2 m Rq E I|up i t1 t2 m Rq E I|up i t1 t2 f z Rq E No I|up i t1 t2 d m Rq E D I|up i t1 t2 d x m Rq E D Xt I| |up i m I|up i m I]; subst c; try destruct m as [[[f z] l] h].
  - apply In_nth_error in I as (k & N). exact (of_open _ _ _ _ _ _ _ _ (said_part _ _ _ _ _ E) N).
  - assert (If : In (XFin (wr up) i) (xs t)) by (rewrite E, xs_app; apply in_or_app; right; now left). apply In_nth_error in I as (k & N). unfold wrote3 in N. rewrite <- (fin_all _ _ R Sd _ _ _ _ E) in N. fold (full up i) in N. destruct l.
    + destruct (msgs_back _ _ _ _ _ _ _ _ N) as (-> & z0 & -> & A). refine (of_there up i k f z0 true true 1 _ (eq_sym (ends_one _ _ If)) (fun O => proj1 O If)). specialize (A true 0). now rewrite Nat.add_0_r in A.
    + destruct (msgs_front _ _ _ _ _ _ _ _ N) as (-> & A). exact (of_open _ _ _ _ _ _ _ _ (said_part _ up i t [] (eq_sym (app_nil_r _))) (A false 0)).
  - assert (Nf : ~ In (XFin (wr up) i) (xs t)).
    { intros J. rewrite E, xs_app in J. apply in_app_or in J as [J|J]; [exact (No J)|]. change (In (XFin (wr up) i) (XReset (wr up) i :: xs t2)) in J. destruct J as [J|J]; [discriminate J|]. apply in_split in J as (a & b & J). rewrite E, xs_app in X. cbn [xs flat_map app] in X. fold (xs t2) in X. rewrite J in X.
      replace (xs t1 ++ XReset (wr up) i :: a ++ XFin (wr up) i :: b) with (((xs t1 ++ XReset (wr up) i :: a) ++ [XFin (wr up) i]) ++ b) in X by (rewrite <- !app_assoc; reflexivity). destruct (xrun_prefix _ _ _ X) as (s1 & X1). destruct (xrun_last _ _ _ X1) as (s2 & X2 & S).
      pose proof (proj2 (flags_run _ _ X2 (wr up) i) ltac:(apply in_or_app; right; now left)) as F. inversion S; subst. congruence. }
    apply In_nth_error in I as (k & N). destruct (of_open _ _ _ _ _ _ _ _ (said_part _ _ _ _ _ E) N) as [(up' & i' & k' & z' & h' & A & W & L & Le & _)|(up' & i' & m' & _ & Q)]; [|discriminate Q]. cbn in A, W, L, Le. injection L as -> ->. left. exists up', i', k', z', h'. cbn.
    assert (O : Off up' i') by (split; [exact Nf|rewrite E, xs_app; apply in_or_app; right; now left]). repeat split; auto; try discriminate; apply O.
  - apply In_nth_error in I as (k & N). exact (of_open _ _ _ _ _ _ _ _ (read_below _ Sd _ _ _ _ _ E D) N).
  - pose proof (read_below _ Sd up i _ _ _ E D) as B. pose proof I as I0. apply In_nth_error in I as (k & N). destruct l; [|destruct (msgs_front _ _ _ _ _ _ _ _ N) as (-> & A); exact (of_open _ _ _ _ _ _ _ _ B (A false 0))].
    destruct (msgs_back _ _ _ _ _ _ _ _ N) as (-> & z0 & -> & A). destruct Xt as [[-> Ic]|[-> Nc]].
    + pose proof (told_fin _ _ _ _ _ _ R E Ic) as If. assert (If' : In (XFin (wr up) i) (xs t)) by (rewrite E, xs_app; apply in_or_app; now left). specialize (A true 0). rewrite Nat.add_0_r in A.
      destruct (read3_said _ _ R Sd up i true _ _ _ _ _ _ _ _ E (fun _ => Ic) D A) as (z' & h' & N' & _ & Ez). rewrite (Ez eq_refl). exact (of_there up i k f z' h' false 1 N' (eq_sym (ends_one _ _ If')) (fun O => proj1 O If')).
    + rewrite Nat.add_0_r in *. destruct (Un _ _ _ _ _ _ _ Rq E Nc D I0) as (J & Nf & Nr). apply In_nth_error in J as (k' & N'). replace z0 with (z0 + 0) by apply Nat.add_0_r. exact (of_there up i k' f z0 false false 0 N' (eq_sym (ends_none _ _ Nf)) (fun O => Nr (proj2 O))).
  - right. eauto.
  - right. exists up, i, m. split; [|reflexivity]. destruct (read_part t Sd up i t [] ltac:(now rewrite app_nil_r)) as (r & Er). rewrite Er, cuts_app. apply in_or_app. now left.
Qed.
Theorem unmet_core : Core (Conn3 t).
Proof.
  constructor.
  - intros c d Hc Hd [ML M]. apply conn3_there in Hc as [(up & i & k & z & h & N & W & L & Le & Wh & Br)|(up & i & m & I & ->)]; apply conn3_there in Hd as [(up' & i' & k' & z' & h' & N' & W' & L' & Le' & Wh' & Br')|(up' & i' & m' & I' & ->)]; try (rewrite ?L, ?L' in ML; discriminate ML).
    + rewrite L, L' in ML. injection ML as <- <-. destruct (msgs_one _ _ _ _ 0 _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') as [K _]. specialize (K ltac:(lia)). subst k'. rewrite N in N'. injection N' as Ef <- El <-. unfold Agree, Within. rewrite W, W'. split; [congruence|]. split; [exact Ef|]. split; [exact El|]. split; intros Q.
      * destruct (Wh Q) as [-> F]. split; [exact Le'|]. intros B. destruct (Br' B) as [B1 B2]. exact (F ltac:(congruence) B2).
      * destruct (Wh' Q) as [-> F]. split; [exact Le|]. intros B. destruct (Br B) as [B1 B2]. exact (F ltac:(congruence) B2).
    + cbn in ML, M. injection ML as <- <-. rewrite (cuts_one _ _ _ _ I I' M). split; [intros; congruence|]. repeat split; cbn; auto; discriminate.
  - intros m q c d x y A Hc Hd Ec Ed _ _ Wc Wd. apply conn3_answers in A as (i & f & z & l & h & _ & _ & -> & ->). assert (Q : forall c0 j up n x0, Conn3 t (Says c0) -> c_at c0 = (inl (j, up), n) -> c_who c0 = Some x0 -> x0 = j).
    { intros c0 j up n x0 H E W. apply conn3_there in H as [(up' & i' & _ & _ & _ & _ & W' & L' & _)|(up' & i' & m' & _ & ->)]; [|discriminate E]. unfold c_at in E. rewrite L' in E. congruence. }
    rewrite (Q _ _ _ _ _ Hc Ec Wc), (Q _ _ _ _ _ Hd Ed Wd). reflexivity.
  - intros m q r q' _ H. destruct (conn3_plain _ _ _ H).
  - intros m c H. inversion H.
  - intros m r c d H. destruct (conn3_plain _ _ _ H).
  - intros c d x Hc Hd Wc Wd El _ _ La. apply conn3_there in Hc as [(up & i & k & z & h & N & W & L & _)|(up & i & m & I & ->)]; [|discriminate La]. apply conn3_there in Hd as [(up' & i' & k' & z' & h' & N' & W' & L' & _)|(up' & i' & m' & I' & ->)]; [|rewrite L in El; discriminate El].
    rewrite L, L' in El. injection El as <- <-. exact (proj2 (msgs_one _ _ _ _ 0 _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') La).
  - intros m b b' H. inversion H.
Qed.
End Alike.
Theorem core3_is t s : CRun t s -> (forall w, Sound3 w (xs t)) -> (Core (Conn3 t) <-> Unmet t).
Proof.
  intros R Sd. split; [|exact (unmet_core _ _ R Sd)]. intros C up i t1 t2 d f z Rq E N D I. pose proof (done_some _ Sd _ _ _ _ _ _ _ _ _ _ E I) as Fz.
  assert (No : ~ (In (CX (XFin (wr up) i)) t \/ In (CX (XReset (wr up) i)) t)) by (intros A; exact (early3_out _ _ R Sd _ _ _ _ _ _ _ Rq E N D I Fz A C)).
  split; [|split; intros J; apply in_xs in J; tauto]. pose proof I as I0. apply In_nth_error in I as (k & Nk). destruct (msgs_back _ _ _ _ _ _ _ _ Nk) as (_ & z0 & Ez & A). rewrite Nat.add_0_r in Ez. subst z0. specialize (A false 0). rewrite Nat.add_0_r in A.
  destruct (read3_said _ _ R Sd up i false _ _ _ _ _ _ _ _ E ltac:(discriminate) D A) as (z' & h' & N' & Le & _). apply nth_error_In in N'. destruct (msgs_in _ _ _ _ _ _ _ _ N') as [[_ ->]|[Q _]]; [|discriminate Q].
  destruct (Nat.eq_dec z z') as [->|Ne]; [exact N'|]. exfalso. refine (short3_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq E D (or_intror (conj eq_refl N)) I0 N' _ _ C); lia.
Qed.
Theorem just_core t s : CRun t s -> (forall w, Sound3 w (xs t)) -> Justified3 t -> Core (Conn3 t).
Proof. intros R Sd B. exact (proj2 (core3_is _ _ R Sd) (just_unmet _ B)). Qed.
(** Where the sender comes to an end, the core finds what was too soon. *)
Theorem ended_same t s up i t1 t2 m : CRun t s -> (forall w, Sound3 w (xs t)) -> Core (Conn3 t) -> is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> Late_says up i t1 t m -> snd (fst m) = true ->
  In (XFin (wr up) i) (xs t) \/ In (XReset (wr up) i) (xs t) -> In (CEnd (rd up) i) t1.
Proof.
  intros R Sd C Rq E (d & x & D & Xt & I) L A. destruct Xt as [[_ J]|[-> N]]; [exact J|]. exfalso. destruct m as [[[f z] l] h]. cbn in L. subst l. destruct (msgs_in _ _ _ _ _ _ _ _ I) as [[_ ->]|[Q _]]; [|discriminate Q].
  destruct (proj1 (core3_is _ _ R Sd) C _ _ _ _ _ _ _ Rq E N D I) as (_ & Nf & Nr). tauto.
Qed.

(** ** What was decoded afterwards *)
Lemma place_known d l : forall a n, (forall x z, ~ In (x, z, PHead None) (place a n d l)) -> forall j txt b, nth_error l j = Some (txt, UFrame (FHeaders b)) -> d (n + j) <> None.
Proof.
  induction l as [|[txt u] l IH]; intros a n H j txt0 b N; [destruct j; discriminate N|]. destruct j as [|j].
  - injection N as -> ->. rewrite Nat.add_0_r. intros Q. apply (H a (a + len txt0)). cbn [place]. rewrite Q. now left.
  - replace (n + S j) with (S n + j) by lia. refine (IH (a + len txt) (S n) _ j txt0 b N). intros x z I. apply (H x z). cbn [place]. destruct u as [ty|[]|c|g]; try exact I; now right.
Qed.
Theorem late_same t s up i t1 t2 m : CRun t s -> (forall w, Sound3 w (xs t)) -> Justified3 t -> is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> (Late_says up i t1 t m <-> Done_says up i t1 m).
Proof.
  intros R Sd J Rq E. split; [|rewrite E; apply late_more]. intros (d & x & D & Xt & I). destruct (J _ _ _ _ Rq E) as (_ & d1 & D1 & Kn & _). exists d1, x. split; [exact D1|]. split; [exact Xt|]. destruct m as [[[f z] l] h].
  assert (B : Below (place 0 0 d (heard (rd up) i (xs t1))) (place 0 0 d1 (heard (rd up) i (xs t1)))).
  { rewrite <- (app_nil_r (heard (rd up) i (xs t1))) at 2. apply place_below. intros j fs [_ Lj] Q. pose proof (decode_right _ Sd up i _ _ _ D Q) as W. unfold written in W. destruct (nth_error (sayings (wr up) i (xs t)) j) as [[[txt u] o]|] eqn:N; [|discriminate W]. subst o.
    destruct (D _ _ Q) as (sc & fb & Id & Es). apply in_split in Id as (a & b & Id). destruct (Sd (wr up)) as [[_ C] _]. destruct (C _ _ _ _ _ _ Id) as (txt' & blk & N'). rewrite Es, N in N'. injection N' as -> ->.
    destruct (read_part _ Sd up i _ _ E) as (r & Er). assert (Nh : nth_error (heard (rd up) i (xs t1)) j = Some (txt', UFrame (FHeaders blk))) by (rewrite <- (nth_error_app1 _ r Lj), <- Er, said_sayings, nth_error_map, N; reflexivity).
    pose proof (place_known _ _ _ _ Kn _ _ _ Nh) as Q1. cbn in Q1. destruct (d1 j) as [fs1|] eqn:Q2; [|now destruct Q1]. pose proof (decode_right _ Sd up i _ _ _ (decodes_then _ _ _ _ _ _ E D1) Q2) as W1. unfold written in W1. rewrite N in W1. congruence. }
  pose proof (msgs_in _ _ _ _ _ _ _ _ I) as Hh. apply In_nth_error in I as (k & N). destruct (msgs_up up true true x x _ _ 0 _ _ _ _ _ (le_n x) B (place_sorted _ _ _ _) (fun _ => conj eq_refl (place_length _ _ _ _ _)) N) as (z' & h' & N' & _ & Wh & _). apply nth_error_In in N'. pose proof (msgs_in _ _ _ _ _ _ _ _ N') as Hh'.
  assert (h = true /\ h' = true) as [-> ->] by (split; [destruct Hh as [[_ ->]|[_ ->]]|destruct Hh' as [[_ ->]|[_ ->]]]; reflexivity). rewrite (Wh eq_refl). exact N'.
Qed.

(** ** In every history that fits *)
(** What an end has done itself: what it wrote, read, decoded, learnt and
    declared.  Octets under way are not in it, nor is anything of the other
    end's. *)
Definition own (who : side) (e : cev) : bool := match e with
  | CX (XSay w _ _ _ _) | CX (XRead w _ _ _) | CX (XDec w _ _) | CX (XFin w _) | CX (XReset w _) | CX (XStop w _) | CX (XRefuse w _) | CX (XLeave w) | CEnd w _ | CDone w _ => same_side w who | CX (XArrive _ _ _) => false end.
Definition View (who : side) (t : list cev) : list cev := filter (own who) t.
(** Which histories fit is a matter of the transport ([CRun]) and of what
    the end has done; nothing is asked of how the other end cuts or means
    what it writes, and nothing of the core. *)
Definition Fits (who : side) (v : list cev) (h : list cev) : Prop := (exists s, CRun h s) /\ View who h = v.
Definition Supports (Ok : list cev -> Prop) (who : side) (v : list cev) (c : list cev -> Prop) : Prop := (exists h, Fits who v h /\ Ok h) /\ forall h, Fits who v h -> Ok h -> c h.
Definition Alike (h : list cev) : Prop := forall w, Sound3 w (xs h).
(** The sender has ended its half, and all of it has been read. *)
Definition All_read (who : side) (i : nat) (h : list cev) : Prop := In (XFin (opposite who) i) (xs h) /\ octets (said (opposite who) i (xs h)) = octets (heard who i (xs h)).
Lemma view_in who t e : own who e = true -> (In e t <-> In e (View who t)).
Proof. intros O. unfold View. rewrite filter_In. tauto. Qed.
Lemma view_heard who i t : heard who i (xs t) = heard who i (xs (View who t)).
Proof.
  induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). unfold View in *. rewrite filter_app, !xs_app, !heard_app, IH. f_equal. cbn [filter]. destruct (own who e) eqn:O; [reflexivity|]. destruct e as [[w j txt u fs|w j m|w j txt u|w op j|w j|w j|w j|w y|w]|w j|w j]; try reflexivity. cbn in O |- *. now rewrite O.
Qed.
Lemma view_decodes who i t d : Decodes who i (xs t) d <-> Decodes who i (xs (View who t)) d.
Proof.
  assert (Q : forall op j, In (XDec who op j) (xs t) <-> In (XDec who op j) (xs (View who t))) by (intros op j; rewrite !in_xs; apply view_in; destruct who; reflexivity).
  split; intros D j fs E; destruct (D j fs E) as (s & f & I & S); exists s, f; (split; [|exact S]); apply Q; exact I.
Qed.
Lemma fits_decodes who v h i d : Fits who v h -> (Decodes who i (xs h) d <-> Decodes who i (xs v) d).
Proof. intros [_ <-]. apply view_decodes. Qed.
Lemma end_all who i h s : CRun h s -> In (CEnd who i) h -> All_read who i h.
Proof.
  intros R I. apply in_split in I as (a & b & E). pose proof R as R0. rewrite E in R0. destruct (crun_at _ _ _ _ R0) as (s1 & s2 & R1 & S). pose proof (crun_x _ _ R1) as X. destruct (end_inv _ _ _ _ S) as [Fi To]. pose proof (fin_flag (opposite who) i _ _ X Fi) as If.
  destruct (carried _ _ X (opposite who) i) as [T K _ _]. rewrite opposite_twice in K. split; [rewrite E, xs_app; apply in_or_app; now left|].
  assert (Ec : said (opposite who) i (xs h) = said (opposite who) i (xs a)).
  { apply in_split in If as (a0 & b0 & If). pose proof (crun_x _ _ R) as Y. pose proof X as X1. rewrite If in X1. rewrite E, xs_app, If, <- app_assoc in Y |- *. cbn [app] in Y |- *. rewrite (closed_after_fin _ _ _ _ _ Y), (closed_after_fin _ _ _ _ _ X1). reflexivity. }
  destruct (read_octets _ _ (opposite who) i (crun_x _ _ R)) as (z & Z). rewrite opposite_twice in Z. pose proof (f_equal (@List.length _) Z) as L. rewrite Ec in L. rewrite K, T in To.
  assert (Eh : heard who i (xs h) = heard who i (xs a) ++ heard who i (xs (CEnd who i :: b))) by (rewrite E, xs_app, heard_app; reflexivity). rewrite Eh, octets_app, !length_app in L. destruct z as [|b1 z]; [now rewrite app_nil_r in Z|cbn in L; lia].
Qed.
(** The same history, but for the end of that half. *)
Definition is_fin (w : side) (i : nat) (e : cev) : bool := match e with CX (XFin w' j) => same_side w' w && (j =? i) | _ => false end.
Definition unended (w : side) (i : nat) (t : list cev) : list cev := filter (fun e => negb (is_fin w i e)) t.
Definition Like_but (w : side) (i : nat) (a b : ist) : Prop := x_txt b = x_txt a /\ x_come b = x_come a /\ x_took b = x_took a /\ x_reset b = x_reset a /\ x_stop b = x_stop a /\ x_live b = x_live a /\ x_fin b w i = false /\ forall w' j, (w', j) <> (w, i) -> x_fin b w' j = x_fin a w' j.
Lemma unended_run w i t s : CRun t s -> ~ In (CEnd (opposite w) i) t -> exists s', CRun (unended w i t) s' /\ Like_but w i s s'.
Proof.
  induction 1 as [|t s e s' R IH S]; intros N; [exists ist0; split; [constructor|]; repeat split|]. destruct IH as (b & Rb & L); [intros I; apply N, in_or_app; now left|]. unfold unended in *. rewrite filter_app. cbn [filter].
  destruct (is_fin w i e) eqn:F; cbn [negb].
  - rewrite app_nil_r. exists b. split; [exact Rb|]. destruct e as [[]| |]; try discriminate F. apply andb_true_iff in F as [F1 F2]. apply same_side_iff in F1 as ->. apply Nat.eqb_eq in F2 as ->. inversion S as [e0 s0 S0| |]; subst. inversion S0; subst. destruct L as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8).
    unfold Like_but. cbn. repeat split; auto. intros w' j Q. rewrite at_lane_there by exact Q. auto.
  - assert (Go : exists b', CStep b e b' /\ Like_but w i s' b'); [|destruct Go as (b' & Sb & Lb); exists b'; split; [exact (CR_step _ _ _ _ Rb Sb)|exact Lb]]. destruct L as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8). assert (Lf : forall w' j, x_fin s w' j = false -> x_fin b w' j = false).
    { intros w' j Q. destruct (lane_cases w' w j i) as [(_ & -> & ->)|(_ & K)]; [exact L7|]. rewrite L8; [exact Q|congruence]. }
    inversion S as [e0 s0 S0|who j A1 A2 A3 A4|who j A1]; subst.
    + inversion S0; subst; (eexists; split; [constructor; constructor; rewrite ?L1, ?L2, ?L3, ?L4, ?L5, ?L6; auto|unfold Like_but; cbn; rewrite ?L1, ?L2, ?L3, ?L4, ?L5, ?L6; repeat split; auto]).
      * unfold at_lane. cbn in F. destruct (same_side w who && (i =? sid)) eqn:Q; [|exact L7]. apply andb_true_iff in Q as [Q1 Q2]. apply same_side_iff in Q1 as ->. apply Nat.eqb_eq in Q2 as ->. rewrite Nat.eqb_refl in F. destruct who; discriminate F.
      * intros w' j Q. unfold at_lane. destruct (same_side w' who && (j =? sid)); auto.
    + exists b. split; [|repeat split; auto]. constructor; rewrite ?L1, ?L3, ?L5, ?L6; auto. rewrite L8; [exact A3|]. intros Q. injection Q as Q ->. apply N. apply in_or_app. right. left. f_equal. rewrite <- Q. now rewrite opposite_twice.
    + exists b. split; [|repeat split; auto]. constructor. now rewrite L6.
Qed.
Lemma unended_view w i t : View (opposite w) (unended w i t) = View (opposite w) t.
Proof.
  induction t as [|e t IH]; [reflexivity|]. unfold unended, View in *. cbn [filter]. destruct (is_fin w i e) eqn:F; cbn [negb filter]; [|now rewrite IH]. destruct e as [[]| |]; try discriminate F. apply andb_true_iff in F as [F1 _]. apply same_side_iff in F1 as ->. cbn [own]. destruct w; exact IH.
Qed.
(** To have learnt of the end is what it takes, no more and no less. *)
Theorem supports_end t s who i : CRun t s -> (Supports (fun _ => True) who (View who t) (All_read who i) <-> In (CEnd who i) t).
Proof.
  intros R. assert (O : own who (CEnd who i) = true) by (destruct who; reflexivity). split.
  - intros [_ H]. assert (Dc : {In (CEnd who i) t} + {~ In (CEnd who i) t}).
    { destruct (existsb (fun e => match e with CEnd w j => same_side w who && (j =? i) | _ => false end) t) eqn:Q; [left|right].
      - apply existsb_exists in Q as ([x|w j|w j] & I & Q); try discriminate Q. apply andb_true_iff in Q as [Q1 Q2]. apply same_side_iff in Q1 as ->. apply Nat.eqb_eq in Q2 as ->. exact I.
      - intros I. rewrite <- not_true_iff_false in Q. apply Q. apply existsb_exists. exists (CEnd who i). split; [exact I|]. rewrite Nat.eqb_refl. destruct who; reflexivity. }
    destruct Dc as [I|N]; [exact I|exfalso]. rewrite <- (opposite_twice who) in N. destruct (unended_run (opposite who) i _ _ R N) as (s' & R' & _). destruct (H (unended (opposite who) i t)) as [If _]; [|exact I|].
    + split; [eauto|]. rewrite <- (opposite_twice who) at 1 3. apply unended_view.
    + apply in_xs in If. unfold unended in If. apply filter_In in If as [_ If]. cbn in If. rewrite Nat.eqb_refl in If. destruct who; discriminate If.
  - intros I. split; [exists t; repeat split; eauto|]. intros h [(sh & Rh) Vh] _. refine (end_all _ _ _ _ Rh _). apply (view_in who h _ O). rewrite Vh. now apply view_in.
Qed.
(** The final message on that half, as its sender wrote it, whole. *)
Definition There (up : bool) (i f z : nat) (h : list cev) : Prop := All_read (rd up) i h /\ In (f, z, true, true) (msgs up true 1 (wrote3 up i h h)).
Definition Evidence3 (up : bool) (i : nat) (t1 : list cev) (d : nat -> option (list field)) (f z : nat) : Prop := In (CEnd (rd up) i) t1 /\ Decodes (rd up) i (xs t1) d /\ (forall a z, ~ In (a, z, PHead None) (place 0 0 d (heard (rd up) i (xs t1)))) /\
  In (f, z, true, true) (msgs up true 1 (place 0 0 d (heard (rd up) i (xs t1)))).
Theorem just_is t : Justified3 t <-> forall up i t1 t2, is_req i -> t = t1 ++ CDone (rd up) i :: t2 -> exists d f z, Evidence3 up i t1 d f z.
Proof. split; intros H up i t1 t2 Rq E; [destruct (H _ _ _ _ Rq E) as (I & d & D & K & f & z & J); exists d, f, z; repeat split; auto|destruct (H _ _ _ _ Rq E) as (d & f & z & I & D & K & J); split; [exact I|]; exists d; eauto]. Qed.
(** With a contract that both ends cut and decode alike, the evidence
    supports the declaration: whatever history fits, the message is there. *)
Theorem evidence_supports up i t s d f z : CRun t s -> Alike t -> Evidence3 up i t d f z -> Supports Alike (rd up) (View (rd up) t) (There up i f z).
Proof.
  intros R Sd (I & D & _ & J). split; [exists t; split; [split; [eauto|reflexivity]|exact Sd]|]. intros h [(sh & Rh) Vh] Sh. assert (O : own (rd up) (CEnd (rd up) i) = true) by (destruct up; reflexivity).
  assert (Ih : In (CEnd (rd up) i) h) by (apply (view_in (rd up) h _ O); rewrite Vh; now apply view_in). split; [exact (end_all _ _ _ _ Rh Ih)|].
  assert (Dh : Decodes (rd up) i (xs h) d) by (apply (proj2 (view_decodes _ _ _ _)); rewrite Vh; exact (proj1 (view_decodes _ _ _ _) D)). assert (Hh : heard (rd up) i (xs h) = heard (rd up) i (xs t)) by (rewrite view_heard, Vh; symmetry; apply view_heard).
  apply In_nth_error in J as (k & N). destruct (msgs_back _ _ _ _ _ _ _ _ N) as (_ & z0 & -> & A). specialize (A true 0). rewrite Nat.add_0_r, <- Hh in A.
  destruct (read3_said _ _ Rh Sh up i true h [] d _ _ _ _ _ (eq_sym (app_nil_r h)) (fun _ => Ih) Dh A) as (z' & h' & N' & _ & Ez). rewrite (Ez eq_refl). destruct (msgs_back _ _ _ _ _ _ _ _ N') as (_ & z1 & Q & A'). rewrite Nat.add_0_r in Q. subst z1. exact (nth_error_In _ _ (A' true 1)).
Qed.
(** Grounds are an end's own: they are the same wherever its view is. *)
Theorem evidence_own up i t t' d f z : View (rd up) t = View (rd up) t' -> Evidence3 up i t d f z -> Evidence3 up i t' d f z.
Proof.
  intros V (I & D & K & J). assert (O : own (rd up) (CEnd (rd up) i) = true) by (destruct up; reflexivity). assert (H : heard (rd up) i (xs t') = heard (rd up) i (xs t)) by (rewrite view_heard, <- V; symmetry; apply view_heard).
  split; [|split; [|split]]; [apply (view_in (rd up) t' _ O); rewrite <- V; now apply view_in|apply (proj2 (view_decodes _ _ _ _)); rewrite <- V; exact (proj1 (view_decodes _ _ _ _) D)|now rewrite H|now rewrite H].
Qed.
(** ** No remedy afterwards *)
Theorem unjust_stays t t' : ~ Justified3 t -> ~ Justified3 (t ++ t').
Proof. intros N J. exact (N (just_prefix _ _ J)). Qed.
Lemma quiet_after t s w : CRun t s -> x_live s w = false -> forall t' s', CRun (t ++ t') s' -> x_live s' w = false /\ forall i, said w i (xs (t ++ t')) = said w i (xs t) /\ (In (XFin w i) (xs (t ++ t')) -> In (XFin w i) (xs t)) /\ (In (XReset w i) (xs (t ++ t')) -> In (XReset w i) (xs t)).
Proof.
  intros R L. induction t' as [|e t' IH] using rev_ind; intros s' R'.
  - rewrite app_nil_r in *. rewrite (xrun_det _ _ _ (crun_x _ _ R') (crun_x _ _ R)). auto.
  - rewrite app_assoc in R'. inversion R' as [E|t0 s0 e0 s1 R0 S E]; [destruct (t ++ t'); discriminate E|]. apply app_inj_tail in E as [-> ->]. destruct (IH _ R0) as [L0 Q]. assert (Ne : same_side w w = true) by (destruct w; reflexivity).
    assert (G : x_live s' w = false /\ forall i, said w i (xs [e]) = [] /\ ~ In (XFin w i) (xs [e]) /\ ~ In (XReset w i) (xs [e])).
    { inversion S as [e1 s2 S0|who j|who j]; subst; [|split; [exact L0|cbn; tauto]..]. split.
      - inversion S0; subst; cbn [x_live]; try exact L0; unfold at_side; destruct (same_side w who); auto.
      - intros i0. cbn [xs flat_map app]. inversion S0; subst; cbn [said flat_map app In]; (split; [|split; (intros [Q0|[]]; try discriminate Q0; injection Q0 as -> ->; congruence)]); try reflexivity.
        destruct (same_side who w && (sid =? i0)) eqn:Q0; [|reflexivity]. apply andb_true_iff in Q0 as [Q0 _]. apply same_side_iff in Q0 as ->. congruence. }
    destruct G as [L1 G]. split; [exact L1|]. intros i. destruct (Q i) as (Q1 & Q2 & Q3), (G i) as (G1 & G2 & G3). rewrite app_assoc, xs_app, said_app, G1, app_nil_r. split; [exact Q1|]. split; intros I; apply in_app_or in I as [I|I]; tauto.
Qed.

(** ** Backed *)
(** What a sender has committed itself to in its messages by the end of a
    trace, and what its last event declares. *)
Definition held3 (t1 : list cev) (c : @claim nat line3) : Prop := exists up i m, is_req i /\ c = claim3 i up m /\ (In m (msgs up false 0 (wrote3 up i t1 t1)) \/ In (XFin (wr up) i) (xs t1) /\ In m (msgs up true 1 (wrote3 up i t1 t1))).
Definition declared3 (t1 : list cev) (c : @claim nat line3) : Prop := exists up i f z t0, is_req i /\ t1 = t0 ++ [CDone (rd up) i] /\ c = claim3 i up (f, z, true, true) /\ Done_says up i t0 (f, z, true, true).
Theorem just_backed t s : CRun t s -> (forall t1 t2, t = t1 ++ t2 -> Alike t1) -> Justified3 t -> Backed held3 declared3 t.
Proof.
  intros R Sd J t1 t2 c E (up & i & f & z & t0 & Rq & -> & -> & d & x & D & Xt & I) _. exists (claim3 i up (f, z, true, true)). split; [|repeat split; reflexivity]. rewrite <- app_assoc in E. destruct (J _ _ _ _ Rq E) as (Ic & _). destruct Xt as [[-> _]|[_ N]]; [|destruct (N Ic)].
  pose proof R as R0. rewrite E in R0. destruct (crun_split _ _ _ R0) as (s0 & R1). apply In_nth_error in I as (k & N). destruct (msgs_back _ _ _ _ _ _ _ _ N) as (_ & z0 & -> & A). specialize (A true 0). rewrite Nat.add_0_r in A.
  destruct (read3_said _ _ R1 (Sd _ _ E) up i true t0 [] d _ _ _ _ _ (eq_sym (app_nil_r t0)) (fun _ => Ic) D A) as (z' & h' & N' & _ & Ez). rewrite (Ez eq_refl). destruct (msgs_back _ _ _ _ _ _ _ _ N') as (_ & z1 & Q & A'). rewrite Nat.add_0_r in Q. subst z1. exists up, i, (f, z' + 1, true, true). split; [exact Rq|]. split; [reflexivity|]. right.
  assert (Ex : xs (t0 ++ [CDone (rd up) i]) = xs t0) by (rewrite xs_app; apply app_nil_r). split; [rewrite Ex; exact (told_fin _ _ _ _ t0 [] R1 (eq_sym (app_nil_r t0)) Ic)|]. unfold wrote3 in *. rewrite Ex. exact (nth_error_In _ _ (A' true 1)).
Qed.
