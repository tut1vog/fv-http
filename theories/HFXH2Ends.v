(** * HF-X-IV, HFX36 and HFX37 (file HFXH2Ends): what is over, stream by stream

    Four things may end what goes on, and they do not end the same.

    - END_STREAM: the end that said it says no more on this stream but a
      reset ([fin_over]); the other direction goes on;
    - RST_STREAM: the end that said it says nothing more on this stream
      and keeps nothing more of it ([reset_over]).  What the other end has
      under way is still read, and not kept; and the other end may go on
      until it has read the reset;
    - GOAWAY: the end that read it opens no more streams ([bye_over]).
      The streams that are open go on ([goes_on]).  That the other end
      does nothing with the streams above the one it names is what the
      GOAWAY declares: no step here makes it so;
    - the connection: all of it ([stop_over], [leave_over]).

    [Works] are the things that an end does on a stream, [OverU a s] a
    state in which it does one of them no more, whatever happens
    ([over_step], [over_never]).  [NeverU] and [OpenU] are [HFXEnds.Never]
    and [Open] for this connection. *)

From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit.
From FvHttp Require HFH2Frames.
Import ListNotations.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** Works *)
Inductive work :=
| SaysOn (who : endpoint) (i : nat)      (* says a part of a message on the stream *)
| ResetsOn (who : endpoint) (i : nat)    (* resets the stream *)
| KeepsOn (who : endpoint) (i : nat)     (* reads and keeps a part of a message on the stream *)
| Starts (who : endpoint)                (* opens a stream *)
| Utters (who : endpoint)                (* says anything at all *)
| Listens (who : endpoint).              (* reads anything at all *)
(** That the step from [s] is one of them. *)
Definition does (s : ust) (e : uev) (a : work) : Prop :=
  match a with
  | SaysOn who i => exists n x, e = USay who n i (Msg x)
  | ResetsOn who i => exists n, e = USay who n i Rst
  | KeepsOn who i => exists n x, e = URead who n i (Msg x) true
  | Starts who => exists n i x, e = USay who n i (Msg x) /\ sv s who i = Idle
  | Utters who => exists n i x, e = USay who n i x
  | Listens who => exists n i x k, e = URead who n i x k end.
Definition OverU (a : work) (s : ust) : Prop :=
  match a with
  | SaysOn who i => p_says (u_end s who) = false \/ done_local (sv s who i)
  | ResetsOn who i => p_says (u_end s who) = false \/ sv s who i = Closed
  | KeepsOn who i => p_hears (u_end s who) = false \/ done_remote (sv s who i)
  | Starts who => p_says (u_end s who) = false \/ p_bye (u_end s who) <> None
  | Utters who => p_says (u_end s who) = false
  | Listens who => p_hears (u_end s who) = false end.

Lemma flags_step s e s' who : UStep s e s' -> (p_says (u_end s who) = false -> p_says (u_end s' who) = false) /\ (p_hears (u_end s who) = false -> p_hears (u_end s' who) = false) /\ (p_bye (u_end s who) <> None -> p_bye (u_end s' who) <> None).
Proof.
  intros S. destruct S as [w j x t P M _|w g P|w j x t P N M|w j x P N V L|w g P N L|w P|w P]; cbn [say_ read_ put_ u_end]; unfold now_, at_end; destruct (is_end who w) eqn:E; auto; apply is_end_eq in E as <-; cbn; repeat split; try congruence; auto.
Qed.
Theorem over_step a s e s' : UStep s e s' -> OverU a s -> OverU a s' /\ ~ does s e a.
Proof.
  intros S O. split.
  { destruct a as [who i|who i|who i|who|who|who]; destruct (flags_step _ _ _ who S) as (F1 & F2 & F3); cbn [OverU] in *; try (destruct O as [O|O]); auto; right;
      [exact (done_local_step _ _ _ _ _ S O)|exact (closed_step _ _ _ _ _ S O)|exact (done_remote_step _ _ _ _ _ S O)]. }
  destruct a as [who i|who i|who i|who|who|who]; cbn [OverU does] in *.
  - intros (n & x & ->). inversion S as [w j y t P (op & Q & A & _) _ E| | | | | |]; subst. destruct O as [O|O]; [congruence|]. unfold sv in O. destruct x as [[f|id] fs|f c z|]; try discriminate Q; injection Q as <-; destruct (view _ i); try destruct O; discriminate A.
  - intros (n & ->). inversion S as [w j y t P (op & Q & A & _) _ E| | | | | |]; subst. destruct O as [O|O]; [congruence|]. unfold sv in O. injection Q as <-. rewrite O in A. discriminate A.
  - intros (n & x & ->). inversion S as [| |w j y t P N (op & Q & A & _) E| | | |]; subst. destruct O as [O|O]; [congruence|]. unfold sv in O. destruct x as [[f|id] fs|f c z|]; try discriminate Q; injection Q as <-; destruct (view _ i); try destruct O; discriminate A.
  - intros (n & i & x & -> & I). inversion S as [w j y t P M L E| | | | | |]; subst. destruct O as [O|O]; [congruence|]. exact (O (L I)).
  - intros (n & i & x & ->). inversion S; subst; congruence.
  - intros (n & i & x & k & ->). inversion S; subst; congruence.
Qed.
Theorem over_more a s t s' : UMore s t s' -> OverU a s -> OverU a s'.
Proof. intros M O. exact (more_keeps (OverU a) (fun s e s' H S => proj1 (over_step a s e s' S H)) _ _ _ M O). Qed.
(** No event of a continuation is such a work. *)
Theorem over_never a s t s' t1 e t2 s1 s2 : UMore s t s' -> OverU a s -> t = t1 ++ e :: t2 -> UMore s t1 s1 -> UStep s1 e s2 -> ~ does s1 e a.
Proof. intros _ O _ M S. exact (proj2 (over_step a _ _ _ S (over_more _ _ _ _ M O))). Qed.

(** ** What ends what *)
Theorem fin_over s who n i x s' : UStep s (USay who n i x) s' -> fin_of x = true -> OverU (SaysOn who i) s'.
Proof.
  intros S F. right. inversion S as [w j y t P (op & Q & A & _) _ E| | | | | |]; subst; [|discriminate F]. unfold sv. cbn [say_ u_end]. unfold now_. rewrite at_here. cbn [moved p_book]. rewrite write_here.
  destruct x as [[[f|id] fs|f c z|]| |]; try discriminate F; injection Q as <-; cbn in F; subst f; destruct (view _ i); try discriminate A; cbn [advance] in A; try (destruct (initiator _ _)); try discriminate A; injection A as <-; exact I.
Qed.
(** What the other end has said last is kept with it. *)
Theorem fin_read s who n i x s' : UStep s (URead who n i x true) s' -> fin_of x = true -> OverU (KeepsOn who i) s'.
Proof.
  intros S F. right. inversion S as [| |w j y t P N (op & Q & A & _) E| | | |]; subst; [|discriminate F]. unfold sv. cbn [read_ u_end]. unfold now_. rewrite at_here. cbn [moved p_book]. rewrite write_here.
  destruct x as [[[f|id] fs|f c z|]| |]; try discriminate F; injection Q as <-; cbn in F; subst f; destruct (view _ i); try discriminate A; cbn [advance] in A; try (destruct (initiator _ _)); try discriminate A; injection A as <-; exact I.
Qed.
Lemma closed_over s who i : sv s who i = Closed -> OverU (SaysOn who i) s /\ OverU (ResetsOn who i) s /\ OverU (KeepsOn who i) s.
Proof. cbn. intros ->. cbn. auto. Qed.
Lemma reset_closes who d st : advance who st d Reset = Some Closed \/ advance who st d Reset = None.
Proof. destruct st; cbn; auto. Qed.
Theorem reset_over s who n i s' : UStep s (USay who n i Rst) s' -> OverU (SaysOn who i) s' /\ OverU (ResetsOn who i) s' /\ OverU (KeepsOn who i) s'.
Proof.
  intros S. apply closed_over. inversion S as [w j y t P (op & Q & A & _) _ E| | | | | |]; subst. injection Q as <-. unfold sv. cbn [say_ u_end]. unfold now_. rewrite at_here. cbn [moved p_book]. rewrite write_here.
  destruct (reset_closes who Local (view (p_book (u_end s who)) i)); congruence.
Qed.
Theorem reset_read s who n i k s' : UStep s (URead who n i Rst k) s' -> OverU (SaysOn who i) s' /\ OverU (ResetsOn who i) s' /\ OverU (KeepsOn who i) s'.
Proof.
  intros S. apply closed_over. inversion S as [| |w j y t P N (op & Q & A & _) E|w j y P N V L E| | |]; subst.
  - injection Q as <-. unfold sv. cbn [read_ u_end]. unfold now_. rewrite at_here. cbn [moved p_book]. rewrite write_here. destruct (reset_closes who Remote (view (p_book (u_end s who)) i)); congruence.
  - unfold sv. cbn [read_ u_end]. unfold now_. rewrite at_here. exact V.
Qed.
Theorem bye_over s who n g k s' : UStep s (URead who n 0 (Bye g) k) s' -> OverU (Starts who) s'.
Proof.
  intros S. right. inversion S as [| |w j y t P N (op & Q & _) E|w j y P N V L E|w h P N L E| |]; subst; [discriminate Q|destruct L as [[_ L]|L]; discriminate L|].
  cbn [read_ u_end]. unfold now_. rewrite at_here. discriminate.
Qed.
Theorem stop_over s who s' : UStep s (UStop who) s' -> OverU (Utters who) s'.
Proof. intros S. inversion S; subst. cbn. unfold now_. rewrite at_here. reflexivity. Qed.
Theorem leave_over s who s' : UStep s (ULeave who) s' -> OverU (Utters who) s' /\ OverU (Listens who) s'.
Proof. intros S. inversion S; subst. cbn. unfold now_. rewrite at_here. auto. Qed.
Theorem utters_all s who i : OverU (Utters who) s -> OverU (SaysOn who i) s /\ OverU (ResetsOn who i) s /\ OverU (Starts who) s.
Proof. cbn. auto. Qed.
Theorem listens_all s who i : OverU (Listens who) s -> OverU (KeepsOn who i) s.
Proof. cbn. auto. Qed.

(** ** What one stream does to another: nothing, once both are open *)
Definition active_ st := active_state st = true.
Theorem streams_apart s e s' who i j : UStep s e s' -> (exists n x, e = USay who n j x \/ exists k, e = URead who n j x k) -> i <> j -> active_ (sv s who i) -> sv s' who i = sv s who i.
Proof.
  intros S D N A. pose proof (turns _ _ _ who i S) as T. destruct T as [T|T1 _|n x op E _ _|n x op E _ _]; [exact T|rewrite T1 in A; discriminate A|..]; destruct D as (n' & x' & [D|(k & D)]); rewrite E in D; try discriminate D; injection D; intros; exfalso; auto.
Qed.
(** A GOAWAY leaves the open streams as they are. *)
Theorem goes_on s who n g k s' i : UStep s (URead who n 0 (Bye g) k) s' -> sv s' who i = sv s who i /\ p_says (u_end s' who) = p_says (u_end s who).
Proof.
  intros S. inversion S as [| |w j y t P N (op & Q & _) E|w j y P N V L E|w h P N L E| |]; subst; [discriminate Q|destruct L as [[_ L]|L]; discriminate L|]. unfold sv. cbn [read_ u_end]. unfold now_. rewrite at_here. auto.
Qed.

(** ** Facts of a stream *)
Definition Fact := list uev -> Prop.
Definition NeverU (t : list uev) (P : Fact) : Prop := forall t' s, URun (t ++ t') s -> ~ P (t ++ t').
Definition OpenU (t : list uev) (P : Fact) : Prop := ~ P t /\ exists t' s, URun (t ++ t') s /\ P (t ++ t').
Definition StaysU (P : Fact) : Prop := forall t t', P t -> P (t ++ t').
Theorem never_not_done t s P : URun t s -> NeverU t P -> ~ P t.
Proof. intros R N. specialize (N [] s). rewrite app_nil_r in N. exact (N R). Qed.
Theorem never_not_open t P : NeverU t P -> ~ OpenU t P.
Proof. intros N (_ & t' & s & R & H). exact (N _ _ R H). Qed.
Theorem never_stays t t' P : NeverU t P -> NeverU (t ++ t') P.
Proof. intros N t2 s. rewrite <- app_assoc. apply N. Qed.
Theorem done_stays t t' s P : StaysU P -> P t -> URun (t ++ t') s -> P (t ++ t') /\ ~ NeverU (t ++ t') P.
Proof. intros K H R. split; [apply K; exact H|]. intros N. exact (never_not_done _ _ _ R N (K _ _ H)). Qed.

(** [who] has said a message on the stream to its end; the other has kept
    it to its end. *)
Definition Finished who i : Fact := fun t => exists n x, In (USay who n i x) t /\ fin_of x = true.
Definition Got who i : Fact := fun t => exists n x, In (URead who n i x true) t /\ fin_of x = true.
Definition ResetBy who i : Fact := fun t => exists n, In (USay who n i Rst) t.
Definition Started who i : Fact := fun t => exists n x, In (USay who n i (Msg x)) t.
Theorem finished_stays who i : StaysU (Finished who i). Proof. intros t t' (n & x & I & F). exists n, x. split; [apply in_or_app; auto|exact F]. Qed.
Theorem got_stays who i : StaysU (Got who i). Proof. intros t t' (n & x & I & F). exists n, x. split; [apply in_or_app; auto|exact F]. Qed.
Theorem reset_stays who i : StaysU (ResetBy who i). Proof. intros t t' (n & I). exists n. apply in_or_app; auto. Qed.
Lemma fin_msg x : fin_of x = true -> exists e, x = Msg e.
Proof. destruct x as [e| |]; [eauto|discriminate..]. Qed.
Lemma new_only (t : list uev) t' s e a : URun (t ++ t') s -> (forall s0, URun t s0 -> OverU a s0) -> In e t' -> (forall s1, does s1 e a) -> False.
Proof.
  intros R O I D. apply urun_split in R as (s0 & R & M).
  destruct (more_in (OverU a) (fun s e s' H S => proj1 (over_step a s e s' S H)) _ _ _ _ M (O _ R) I) as (s1 & s2 & O1 & S). exact (proj2 (over_step a _ _ _ S O1) (D s1)).
Qed.
(** The events say what the state is. *)
Theorem run_only t s : URun t s -> forall s', URun t s' -> s' = s.
Proof.
  induction 1 as [|t s e s1 R IH S]; intros s' R'.
  - inversion R' as [|t0 ? ? ? ? ? E]; [reflexivity|destruct t0; discriminate E].
  - apply urun_last in R' as (s0 & R0 & S0). rewrite (IH _ R0) in S0. clear - S S0. destruct S as [w j x t0 P (op & Q & A & _) O|w g P|w j x t0 P N (op & Q & A & _)|w j x P N V L|w g P N L|w P|w P]; inversion S0; subst; try reflexivity.
    + match goal with M : Moves _ _ _ _ _ _ |- _ => destruct M as (op' & Q' & A' & _) end. rewrite Q in Q'. injection Q' as <-. rewrite A in A'. injection A' as <-. reflexivity.
    + discriminate Q.
    + match goal with M : Moves _ _ _ _ (Bye _) _ |- _ => destruct M as (? & Q' & _); discriminate Q' end.
    + match goal with M : Moves _ _ _ _ _ _ |- _ => destruct M as (op' & Q' & A' & _) end. rewrite Q in Q'. injection Q' as <-. rewrite A in A'. injection A' as <-. reflexivity.
    + discriminate Q.
    + match goal with M : Moves _ _ _ _ (Bye _) _ |- _ => destruct M as (? & Q' & _); discriminate Q' end.
Qed.
Ltac never a := intros t' s' R' H; match goal with R : URun ?t ?s, O : OverU a ?s |- _ => assert (Ov : forall s0, URun t s0 -> OverU a s0) by (intros s0 R0; rewrite (run_only _ _ R _ R0); exact O) end.
(** The saying is over and it has not come to its end: it never does. *)
Theorem never_finished t s who i : URun t s -> OverU (SaysOn who i) s -> ~ Finished who i t -> NeverU t (Finished who i).
Proof.
  intros R O N. never (SaysOn who i). destruct H as (n & x & I & F). apply in_app_or in I as [I|I]; [apply N; exists n, x; auto|]. destruct (fin_msg _ F) as (e & ->). exact (new_only _ _ _ _ _ R' Ov I (fun _ => ex_intro _ n (ex_intro _ e eq_refl))).
Qed.
Theorem never_got t s who i : URun t s -> OverU (KeepsOn who i) s -> ~ Got who i t -> NeverU t (Got who i).
Proof.
  intros R O N. never (KeepsOn who i). destruct H as (n & x & I & F). apply in_app_or in I as [I|I]; [apply N; exists n, x; auto|]. destruct (fin_msg _ F) as (e & ->). exact (new_only _ _ _ _ _ R' Ov I (fun _ => ex_intro _ n (ex_intro _ e eq_refl))).
Qed.
Lemma got_finished t s who i : URun t s -> Got who i t -> Finished (other who) i t.
Proof.
  intros R (n & x & I & F). apply in_split in I as (t1 & t2 & E). destruct (read_number _ _ _ _ _ _ _ _ _ R E) as [_ N]. apply nth_error_In in N.
  unfold says in N. apply in_flat_map in N as (e & I & J). destruct e as [w m j y| | |]; try destruct J. destruct (is_end w (other who)) eqn:W; [|destruct J]. apply is_end_eq in W as ->. destruct J as [J|[]]. injection J as -> ->. exists m, x. split; [rewrite E; apply in_or_app; auto|exact F].
Qed.
(** Nor is what is never said to its end ever kept to its end. *)
Theorem never_got_unsaid t who i : NeverU t (Finished (other who) i) -> NeverU t (Got who i).
Proof. intros N t' s R G. exact (N t' s R (got_finished _ _ _ _ R G)). Qed.
(** An end that resets a stream before it has all of a message never has it. *)
Theorem reset_never_got t s who n i s' : URun t s -> UStep s (USay who n i Rst) s' -> ~ Got who i t -> NeverU (t ++ [USay who n i Rst]) (Got who i).
Proof.
  intros R S N. apply (never_got _ s'); [econstructor; eassumption|exact (proj2 (proj2 (reset_over _ _ _ _ _ S)))|]. intros (m & x & I & F). apply in_app_or in I as [I|[I|[]]]; [apply N; exists m, x; auto|discriminate I].
Qed.
(** No stream is started that had not been when the GOAWAY was read. *)
Lemma shut_out who i s t s' : UMore s t s' -> OverU (Starts who) s -> sv s who i = Idle \/ sv s who i = Closed -> (forall n x k, ~ In (URead who n i x k) t) ->
  (sv s' who i = Idle \/ sv s' who i = Closed) /\ forall n x, ~ In (USay who n i (Msg x)) t.
Proof.
  intros M O I N. induction M as [|t s1 e s2 M IH S]; [split; [exact I|intros n x []]|]. destruct IH as [I1 N1]; [intros n x k J; apply (N n x k); apply in_or_app; auto|].
  pose proof (over_more _ _ _ _ M O) as O1. destruct (over_step _ _ _ _ S O1) as [_ D]. split.
  - pose proof (turns _ _ _ who i S) as T. destruct T as [T|_ T|n x op E Q T|n x op E Q T].
    + rewrite T. exact I1.
    + right. exact T.
    + subst e. destruct I1 as [I1|I1]; [|right; exact (closed_step _ _ _ _ _ S I1)]. exfalso. destruct x as [x| |]; [apply D; exists n, i, x; auto| |discriminate Q]. injection Q as <-. rewrite I1 in T. discriminate T.
    + exfalso. apply (N n x true). apply in_or_app. right. left. exact E.
  - intros n x J. apply in_app_or in J as [J|[J|[]]]; [exact (N1 _ _ J)|]. subst e. destruct I1 as [I1|I1]; [apply D; exists n, i, x; auto|].
    apply (proj2 (over_step (SaysOn who i) _ _ _ S (proj1 (closed_over _ _ _ I1)))). exists n, x. reflexivity.
Qed.
Theorem never_started t s t' s' who i : URun t s -> OverU (Starts who) s -> sv s who i = Idle -> UMore s t' s' -> (forall n x k, ~ In (URead who n i x k) t') -> forall n x, ~ In (USay who n i (Msg x)) t'.
Proof. intros _ O I M N. exact (proj2 (shut_out _ _ _ _ _ M O (or_introl I) N)). Qed.
