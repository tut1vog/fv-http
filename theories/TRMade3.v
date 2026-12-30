(** * SD-2.1-A (file TRMade3): what a response was made for and what it
      was used for, on one HTTP/3 connection

    SD 2.0 reads both off the connection: a response is for the request on
    its stream if something of that had been read when it was begun
    ([TRConn3.Unasked_at]), and what the client reads on a stream it uses
    for the request there ([TRDesyncThree.T_used]).  The facts and the deeds
    take the one condition from the same place, so what it leaves out is
    left out of both.  Here the two are acts of the execution.  [TRCommon.Core]
    and [TRDesync.Desync] are as they were frozen; only what they are given
    is another.

    - [WRun]: an execution of [HXMade3.MRun], where the server makes
      responses and each of its frames is of one, with one more act:
      [WTake i p n], the client takes octet [p] of what the server wrote on
      stream [i] for a part of the answer to its request [n].  Nothing asks
      that [n] be [i];
    - [Right]: a response was made for request [n], and that request had
      been begun by its client before the response was made.  To name a
      request that is not there yet is not to have made something for it;
    - [Astray]: an octet was used for a request that its response was not
      made for.  It is said of the acts alone: no fact, no deed, no
      message, no stream number compared with another;
    - [Facts], [Deeds]: the facts and the deeds, octet by octet.  The
      frames of one message may be of several responses, and each octet has
      the source of its own frame;
    - [plus_exact]: the frozen core of these facts holds exactly where
      there is no desync ([Desync_u], as frozen) of these deeds.
      [desync_is]: and that is what the frozen [D_message], [D_state] and
      [D_unsourced] say of the connection, or [Astray].  [sound_verdict]:
      with two ends that read alike it is [Astray] and nothing else;
    - [facts_keep]: two executions of the same facts are both astray or
      neither.  That is not so of the frozen facts ([TRMade3Ex]);
    - [ev_exact]: the same where a source counts only with evidence [Ev]
      that is more than the request's having been begun.  What has none is
      left unknown, and the core then says less: [settled_enough]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFXH3Free HFXH3Units HFXH3Life HFXBackH3 HXMade3 TRCommon TRGate TRConn3 TRDesync TRDesyncThree TRExact3 TRBreach TRBreach3 TRUnits TRUnits3.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The connection by itself: the frozen facts and deeds without sources *)
Definition Wire (c : list cev) (f : @fact nat line3) : Prop := match f with Says _ => Conn3 c f | _ => False end.
Section Wire_.
Variables (c : list cev) (s : ist).
Hypothesis R : CRun c s.
Lemma wire_core : (forall w, Sound3 w (xs c)) -> Prompted c -> Core (Wire c).
Proof.
  intros Sd Pr. constructor; try (intros; cbn [Wire] in *; contradiction).
  intros x d Hc Hd [ML M]. apply (conn3_of _ _ R Sd Pr) in Hc as (up & i & k & z & h & _ & N & W & L & Le & Wh & Br). apply (conn3_of _ _ R Sd Pr) in Hd as (up' & i' & k' & z' & h' & _ & N' & W' & L' & Le' & Wh' & Br').
  rewrite L, L' in ML. injection ML as <- <-. destruct (msgs_one _ _ _ _ 0 _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') as [K _]. specialize (K ltac:(lia)). subst k'. rewrite N in N'. injection N' as Ef <- El <-.
  unfold Agree, Within. split; [intros a b X Y; rewrite (W _ X), (W' _ Y); reflexivity|]. split; [exact Ef|]. split; [exact El|]. split; intros Q.
  - destruct (Wh Q) as [-> F]. split; [exact Le'|]. intros B. destruct (Br' B) as [B1 B2]. apply B2, F. congruence.
  - destruct (Wh' Q) as [-> F]. split; [exact Le|]. intros B. destruct (Br B) as [B1 B2]. apply B2, F. congruence.
Qed.
Hypothesis Ff : Full_frames c.
Lemma wire_out : Core (Wire c) -> ~ D_message (deeds3 c) /\ ~ D_state (deeds3 c).
Proof.
  intros C. split.
  - assert (PG : forall l a z e a' z' v, deeds3 c (Put l a z e) -> deeds3 c (Got l a' z' v) -> Nat.max a a' < Nat.min z z' -> a = a' /\ (e = Over -> z' <= z) /\ (v = true -> z <= z' /\ e <> Cut)).
    { intros l a z e a' z' v P G M. destruct (put_claim _ _ R _ _ _ _ P) as (w & x & la & P1 & P2 & P3). destruct (got_claim _ _ _ _ _ G) as (_ & w' & la' & G1). destruct (k_line _ C _ _ P1 G1 (conj eq_refl M)) as (_ & E1 & _ & W1 & W2). cbn in E1, W1, W2. split; [exact E1|]. split.
      - intros Q. exact (proj1 (W1 (P2 Q))).
      - intros ->. destruct (W2 eq_refl) as [W3 W4]. cbn in W3, W4. split; [exact W3|]. intros Q. exact (W4 (P3 Q)). }
    intros D. destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; pose proof (proj1 (got_claim _ _ _ _ _ G)) as L; destruct (PG _ _ _ _ _ _ _ P G ltac:(lia)) as (E1 & A1 & A2); try lia.
    destruct (A2 eq_refl) as [_ N]. now apply N.
  - intros ([l a] & x & y & A & B & N). apply (then_wrote _ Ff) in A as (w & z & e & la & -> & Lz & A). apply then_claim in B as (w' & z' & e' & la' & -> & Lz' & B).
    destruct (k_line _ C _ _ A B ltac:(split; [reflexivity|cbn; lia])) as (_ & _ & E1 & _). cbn in E1. subst la'. now apply N.
Qed.
Hypothesis Ow : One_way c.
Hypothesis Dt : Done_then c.
Lemma wire_in : ~ D_message (deeds3 c) -> ~ D_state (deeds3 c) -> Core (Wire c).
Proof.
  intros Nm Ns.
  assert (PG : forall up i k f z l h a z' v l', is_req i -> nth_error (msgs up false 0 (full3 c up i)) k = Some (f, z, l, h) -> deeds3 c (Got (i, up) a z' v) -> deeds3 c (Then_ true ((i, up), a) (fate3 l')) -> Nat.max f a < Nat.min z z' -> a = f /\ l' = l /\ (h = true -> z' <= z) /\ (v = true -> z <= z')).
  { intros up i k f z l h a z' v l' Rq N G Th M. pose proof (nth_error_In _ _ N) as I. pose proof (T_put _ _ _ _ _ _ _ Rq I) as P.
    assert (E : a = f) by (destruct (Nat.lt_trichotomy a f) as [Q|[Q|Q]]; [exfalso|exact Q|exfalso]; apply Nm; [eapply DM_across|eapply DM_inside]; eauto; lia).
    subst a. split; [reflexivity|]. split; [|split].
    - destruct (Bool.bool_dec l' l) as [Q|Q]; [exact Q|exfalso]. apply Ns. exists ((i, up), f), (fate3 l), (fate3 l'). split; [exact (T_then_w _ _ _ _ _ _ _ Rq I)|]. split; [exact Th|]. destruct l, l'; try congruence; discriminate.
    - intros ->. destruct (Nat.le_gt_cases z' z) as [Q|Q]; [exact Q|exfalso]. apply Nm. eapply DM_long; eauto. lia.
    - intros ->. destruct (Nat.le_gt_cases z z') as [Q|Q]; [exact Q|exfalso]. apply Nm. eapply DM_short; eauto. }
  assert (WR : forall up i x d, is_req i -> Wrote_ c up i x -> Read_ c up i d -> Nat.max (c_from x) (c_from d) < Nat.min (c_to x) (c_to d) -> c_from x = c_from d /\ c_last x = c_last d /\ Within x d /\ Within d x).
  { intros up i x d Rq (k & z & h & N & Le & Wh & Br) (Nb & _ & G) M. destruct (G ltac:(unfold Some_unit; lia)) as [G1 G2]. destruct (PG _ _ _ _ _ _ _ _ _ _ _ Rq N G1 G2 ltac:(lia)) as (E1 & E2 & A1 & A2). split; [auto|]. split; [auto|]. rewrite E1 in G1. split.
    - intros Q. destruct (Wh Q) as [Ez If]. split; [|exact Nb]. rewrite Ez. destruct (c_last x) eqn:La.
      + pose proof (T_fin _ _ _ _ _ _ _ Rq (If eq_refl) (nth_error_In _ _ (ended3' _ _ _ _ _ _ N))) as P. destruct (Nat.le_gt_cases (c_to d) z) as [X|X]; [exact X|exfalso; apply Nm; refine (DM_long _ _ _ _ _ _ P G1 _); lia].
      + pose proof (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N) as Fh. subst h. exact (A1 eq_refl).
    - intros Q. rewrite Q in *. split; [specialize (A2 eq_refl); lia|]. intros B. destruct (Br B) as (La & Rs & Nf). rewrite La in N. pose proof (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N) as Fh. cbn in Fh. subst h. apply Nm. refine (DM_cut _ _ _ _ _ (T_cut _ _ _ _ _ Rq Rs Nf (nth_error_In _ _ N)) G1 _). lia. }
  constructor; try (intros; cbn [Wire] in *; contradiction).
  intros x d Hc Hd [ML M]. pose proof (who_line _ _ R) as Wl. destruct (says3 _ _ R Ow Dt _ Hc) as (up & i & Rq & Lc & Kc). destruct (says3 _ _ R Ow Dt _ Hd) as (up' & i' & Rq' & Ld & Kd).
  split; [intros a b X Y; rewrite (Wl _ _ Hc X), (Wl _ _ Hd Y), ML; reflexivity|]. rewrite Lc, Ld in ML. injection ML as <- <-.
  destruct Kc as [[_ Kc]|[_ Kc]], Kd as [[_ Kd]|[_ Kd]].
  - destruct Kc as (k & z & h & N & Le & Wh & Br), Kd as (k' & z' & h' & N' & Le' & Wh' & Br'). destruct (one_msg _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N' ltac:(lia)) as (E1 & <- & E3). split; [exact E1|]. split; [exact E3|]. split; intros Q.
    + destruct (Wh Q) as [E If]. split; [lia|]. intros B. destruct (Br' B) as (La & _ & Nf). apply Nf, If. congruence.
    + destruct (Wh' Q) as [E If]. split; [lia|]. intros B. destruct (Br B) as (La & _ & Nf). apply Nf, If. congruence.
  - exact (WR _ _ _ _ Rq Kc Kd M).
  - destruct (WR _ _ _ _ Rq Kd Kc ltac:(lia)) as (E1 & E2 & W1 & W2). auto.
  - destruct Kc as (Nb & (k & z & h & N & Le & Wh) & _), Kd as (Nb' & (k' & z' & h' & N' & Le' & Wh') & _). destruct (one_msg _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N' ltac:(lia)) as (E1 & <- & E3). split; [exact E1|]. split; [exact E3|]. split; intros Q; [pose proof (Wh Q)|pose proof (Wh' Q)]; (split; [lia|assumption]).
Qed.
End Wire_.

(** ** The execution, with what the client uses *)
Inductive wev := WOf (e : mev) | WTake (i p n : nat).
Definition inner (t : list wev) : list mev := flat_map (fun e => match e with WOf e => [e] | WTake _ _ _ => [] end) t.
Definition conn (t : list wev) : list cev := under (inner t).
(** The client has begun request [j]: it wrote a frame of a message there. *)
Definition Begun (j : nat) (c : list cev) : Prop := exists x, In x (said AtClient j (xs c)) /\ of_message (snd x) = true.
Inductive WRun : list wev -> ist -> Prop :=
| W_here : WRun [] ist0
| W_of t s e s' : WRun t s -> MRun (inner t ++ [e]) s' -> WRun (t ++ [WOf e]) s'
| W_take t s i p n : WRun t s -> x_live s AtClient = true -> is_req i -> is_req n -> In_message (heard AtClient i (xs (conn t))) p -> Begun n (conn t) -> WRun (t ++ [WTake i p n]) s.
Lemma inner_app a b : inner (a ++ b) = inner a ++ inner b.
Proof. apply flat_map_app. Qed.
Theorem wrun_m t s : WRun t s -> MRun (inner t) s.
Proof. induction 1 as [|t s e s' W IH M|t s i p n W IH _ _ _ _ _]; [constructor| |]; rewrite inner_app; [exact M|cbn; now rewrite app_nil_r]. Qed.
Lemma wrun_c t s : WRun t s -> CRun (conn t) s.
Proof. intros W. exact (under_run _ _ (wrun_m _ _ W)). Qed.
(** Every execution of G10 is one here, where nothing is used. *)
Theorem mrun_w m s : MRun m s -> WRun (map WOf m) s /\ inner (map WOf m) = m.
Proof.
  assert (I : forall l, inner (map WOf l) = l) by (induction l as [|e l IH]; [reflexivity|exact (f_equal (cons e) IH)]).
  intros M. split; [|apply I]. induction M as [|t s src M IH L N|t s n e s' M IH S C L|t s e s' M IH S C]; [constructor| | |]; rewrite map_app; (eapply W_of; [exact IH|]); rewrite I; econstructor; eauto.
Qed.

(** ** Of which response an octet is, and when that was made *)
Definition Octet (m : list mev) (i p k : nat) : Prop := exists m1 txt u fs m2, m = m1 ++ MPut k (CX (XSay AtServer i txt u fs)) :: m2 /\ at_octet i (under m1) <= p < at_octet i (under m1) + len txt.
Definition Made (m : list mev) (k : nat) (src : option nat) (m0 : list mev) : Prop := exists m3, m = m0 ++ MMake src :: m3 /\ len (makes m0) = k.
Definition Right (m : list mev) (k n : nat) : Prop := exists m0, Made m k (Some n) m0 /\ Begun n (under m0).
Definition Takes (t : list wev) (i p n : nat) : Prop := In (WTake i p n) t.
(** An octet used for a request that its response was not made for. *)
Definition Astray (t : list wev) : Prop := exists i p n k, Takes t i p n /\ Octet (inner t) i p k /\ ~ Right (inner t) k n.

Lemma begun_dec j c : Begun j c \/ ~ Begun j c.
Proof.
  destruct (existsb (fun x => of_message (snd x)) (said AtClient j (xs c))) eqn:Q; [left; apply existsb_exists in Q as (x & I & M); exists x; auto|right].
  intros (x & I & M). apply Bool.diff_true_false. rewrite <- Q. symmetry. apply existsb_exists. eauto.
Qed.
Lemma begun_stays j c c' : Begun j c -> Begun j (c ++ c').
Proof. intros (x & I & M). exists x. split; [|exact M]. rewrite xs_app, said_app. apply in_or_app. now left. Qed.
Lemma made_one m k src m0 src' m0' : Made m k src m0 -> Made m k src' m0' -> src = src' /\ m0 = m0'.
Proof.
  intros (a & E & L) (b & E' & L'). rewrite E in E'. apply app_eq_app in E' as (x & [[A B]|[A B]]); (destruct x as [|e x]; cbn in B; [rewrite app_nil_r in A; injection B as -> _; auto|injection B as <- _]; exfalso; subst; rewrite makes_app, length_app in *; cbn in *; lia).
Qed.
Lemma octet_one m i p k k' : Octet m i p k -> Octet m i p k' -> k = k'.
Proof.
  assert (X : forall a k txt u fs b, at_octet i (under (a ++ MPut k (CX (XSay AtServer i txt u fs)) :: b)) >= at_octet i (under a) + len txt).
  { intros a n txt u fs b. rewrite under_app, at_octet_app. change (under (MPut n (CX (XSay AtServer i txt u fs)) :: b)) with ([CX (XSay AtServer i txt u fs)] ++ under b). rewrite at_octet_app. unfold at_octet at 2. rewrite octets_say. lia. }
  intros (a & txt & u & fs & b & E & L) (a' & txt' & u' & fs' & b' & E' & L'). rewrite E in E'. apply app_eq_app in E' as (x & [[A B]|[A B]]); (destruct x as [|e x]; cbn in B; [now injection B|injection B as <- _]); exfalso; subst.
  - pose proof (X a' k' txt' u' fs' x). lia.
  - pose proof (X a k txt u fs x). lia.
Qed.
Lemma octet_made m s i p k : MRun m s -> Octet m i p k -> exists src m0, Made m k src m0.
Proof.
  intros M (a & txt & u & fs & b & -> & _). destruct (put_in_run _ _ _ _ _ M) as [_ L]. destruct (nth_error (makes a) k) as [src|] eqn:N; [|apply nth_error_None in N; lia].
  destruct (made_at _ _ _ N) as (m0 & m3 & -> & Lk). exists src, m0. eexists. rewrite <- app_assoc. split; [reflexivity|exact Lk].
Qed.
(** Of every octet of a message there is one. *)
Lemma octet_there m s i p : MRun m s -> is_req i -> In_message (said AtServer i (xs (under m))) p -> exists k, Octet m i p k.
Proof.
  intros M Rq (v & txt & u & w & E & Mu & L). apply said_at in E as (a & fs & b & E & <-). apply xs_at in E as (c1 & c2 & E & <-).
  destruct (under_split _ _ _ _ E) as (m1 & x & m2 & -> & U & [->|[k ->]]).
  - pose proof (conn_in_run _ _ _ _ M) as C. change (on_request i && of_message u = false) in C. rewrite Mu in C. unfold on_request in C. rewrite Rq in C. discriminate C.
  - exists k, m1, txt, u, fs, m2. rewrite U. auto.
Qed.
Lemma named_run m s : MRun m s -> forall k j m0, Made m k (Some j) m0 -> is_req j.
Proof.
  intros M k j m0 (m3 & -> & _). change (MMake (Some j) :: m3) with ([MMake (Some j)] ++ m3) in M. rewrite app_assoc in M. destruct (mrun_split _ _ _ M) as (s1 & M1).
  inversion M1 as [E|t s0 src _ _ Nm E|t s0 n x s' _ _ _ _ E|t s0 x s' _ _ _ E]; [destruct m0; discriminate E| | |]; apply app_inj_tail in E as [_ E]; try discriminate E. injection E as ->. exact (proj1 (Nat.eqb_eq _ _) (Nm _ eq_refl)).
Qed.
Lemma take_heard t s i p n : WRun t s -> Takes t i p n -> is_req i /\ In_message (heard AtClient i (xs (conn t))) p.
Proof.
  intros W. assert (Up : forall c c', In_message (heard AtClient i (xs c)) p -> In_message (heard AtClient i (xs (c ++ c'))) p).
  { intros c c' I. rewrite xs_app, heard_app. apply in_message_app; [exact (in_message_low _ _ I)|exact I]. }
  induction W as [|t s e s' W IH M|t s i' p' n' W IH _ Rq _ I _]; intros T; [destruct T| |]; apply in_app_or in T as [T|[T|[]]]; try discriminate T; try (destruct (IH T) as [A B]; split; [exact A|]; unfold conn; rewrite inner_app, under_app; exact (Up _ _ B)).
  injection T as -> -> ->. split; [exact Rq|]. unfold conn. rewrite inner_app, under_app. exact (Up _ _ I).
Qed.
Lemma asked_begun c j : is_req j -> Begun j c -> deeds3 c (Asked ((j, true), 0) j).
Proof.
  intros Rq (x & I & M). assert (Q : forall d l a n, In x l -> place a n d l <> []).
  { clear I. intros d l. induction l as [|[txt u] l IH]; intros a n; [intros []|]. intros [E|I]; [subst x; cbn in M; destruct u as [ty|[]|y|f]; try discriminate M; discriminate|]. specialize (IH (a + len txt) (S n) I). cbn [place]. destruct u as [ty|[]|y|f]; try exact IH; discriminate. }
  specialize (Q (written (wr true) j (xs c)) _ 0 0 I). destruct (full3 c true j) as [|[[a z] q] r] eqn:E; [now destruct Q|]. refine (T_asked _ _ _ _ _ _ Rq _). rewrite E. now left.
Qed.

(** ** The facts and the deeds, octet by octet *)
(** A line of the connection, or one where each octet that the server wrote
    stands by itself. *)
Definition line5 : Type := (line3 + line3)%type.
Definition re_deed {L L'} (f : L -> L') (d : deed L) : deed L' := let g m := (f (fst m), snd m) in match d with
  | Put l a z e => Put (f l) a z e | Got l a z v => Got (f l) a z v | Then_ r m x => Then_ r (g m) x | Asked q n => Asked (g q) n
  | Made_at m q => Made_at (g m) (g q) | Made_unasked m => Made_unasked (g m) | Used p n => Used (g p) n
  | Passed m r q => Passed (g m) (g r) (g q) | Behalf q' q => Behalf (g q') (g q) | Own_ask q => Own_ask (g q) end.
Definition of_wire {L} (d : deed L) : Prop := match d with Put _ _ _ _ | Got _ _ _ _ | Then_ _ _ _ | Asked _ _ => True | _ => False end.
Section Extract.
(** What counts as evidence that a response was made for request [j], of
    the connection as it was when the response was made. *)
Variable Ev : nat -> list cev -> Prop.
Variable t : list wev.
Definition Made_for (i p j : nat) : Prop := exists k m0, Octet (inner t) i p k /\ Made (inner t) k (Some j) m0 /\ Ev j (under m0).
Definition Made_none (i p : nat) : Prop := exists k src m0, Octet (inner t) i p k /\ Made (inner t) k src m0 /\ forall j, src = Some j -> ~ Begun j (under m0).
Definition spot_ (i p : nat) : line5 * nat := (inr (i, false), p).
Inductive Parts : @fact nat line5 -> Prop :=
| P_wire f : Re inl (Wire (conn t)) f -> Parts f
| P_take i p n : Takes t i p n -> Parts (Says (Claim (Some n) (inr (i, false)) p (S p) Part false))
| P_for i p j : Made_for i p j -> Parts (Answers (spot_ i p) (inl (j, true), 0))
| P_none i p : Made_none i p -> Parts (Stray (spot_ i p)).
Inductive Acts : deed line5 -> Prop :=
| A_wire d : deeds3 (conn t) d -> of_wire d -> Acts (re_deed inl d)
| A_octet i p k : Octet (inner t) i p k -> Acts (Put (inr (i, false)) p (S p) Over)
| A_take i p n : Takes t i p n -> Acts (Used (spot_ i p) n)
| A_for i p j : Made_for i p j -> Acts (Made_at (spot_ i p) (inl (j, true), 0))
| A_none i p : Made_none i p -> Acts (Made_unasked (spot_ i p)).
Definition Took5 (l : line5) (p n : nat) : Prop := match l with inl l => Took3 (conn t) l p n | inr _ => False end.
Definition Unsent5 (l : line5) (p : nat) : Prop := match l with inl l => Unsent3 (conn t) l p | inr _ => False end.
Definition Facts_ : @fact nat (line5 + line5) -> Prop := With_units Parts Took5 Unsent5.
Definition Desync_ev : Prop := Desync_u Acts Took5 Unsent5.
Lemma took5_one l p n n' : Took5 l p n -> Took5 l p n' -> n = n'.
Proof. destruct l; cbn; [apply took3_one|intros []]. Qed.
Lemma unsourced5 : D_unsourced Took5 Unsent5 <-> D_unsourced (Took3 (conn t)) (Unsent3 (conn t)).
Proof. split; [intros ([l|l] & p & n & A & B); [now exists l, p, n|destruct A]|intros (l & p & n & A & B); now exists (inl l), p, n]. Qed.

(** What there is of each kind. *)
Lemma acts_put l a z e : Acts (Put l a z e) -> (exists l0, l = inl l0 /\ deeds3 (conn t) (Put l0 a z e)) \/ (exists i k, l = inr (i, false) /\ z = S a /\ Octet (inner t) i a k).
Proof. intros H. inversion H as [d D W E|i p k O| | |]; subst; [destruct d; try discriminate E; injection E as <- <- <- <-; eauto|eauto 6]. Qed.
Lemma acts_got l a z v : Acts (Got l a z v) -> exists l0, l = inl l0 /\ deeds3 (conn t) (Got l0 a z v).
Proof. intros H. inversion H as [d D W E| | | |]; subst. destruct d; try discriminate E. injection E as <- <- <- <-. eauto. Qed.
Lemma acts_then r m x : Acts (Then_ r m x) -> exists m0, m = (inl (fst m0), snd m0) /\ deeds3 (conn t) (Then_ r m0 x).
Proof. intros H. inversion H as [d D W E| | | |]; subst. destruct d; try discriminate E. injection E as <- <- <-. eauto. Qed.
Lemma acts_asked q n : Acts (Asked q n) -> exists q0, q = (inl (fst q0), snd q0) /\ deeds3 (conn t) (Asked q0 n).
Proof. intros H. inversion H as [d D W E| | | |]; subst. destruct d; try discriminate E. injection E as <- <-. eauto. Qed.
Lemma acts_used m n : Acts (Used m n) -> exists i p, m = spot_ i p /\ Takes t i p n.
Proof. intros H. inversion H as [d D W E| |i p n0 T| |]; subst; [destruct d; try discriminate E; destruct W|eauto]. Qed.
Lemma acts_made m q : Acts (Made_at m q) -> exists i p j, m = spot_ i p /\ q = (inl (j, true), 0) /\ Made_for i p j.
Proof. intros H. inversion H as [d D W E| | |i p j F|]; subst; [destruct d; try discriminate E; destruct W|eauto 6]. Qed.
Lemma acts_unasked m : Acts (Made_unasked m) -> exists i p, m = spot_ i p /\ Made_none i p.
Proof. intros H. inversion H as [d D W E| | | |i p F]; subst; [destruct d; try discriminate E; destruct W|eauto]. Qed.
Lemma acts_inner d : Acts d -> match d with Passed _ _ _ | Behalf _ _ | Own_ask _ => False | _ => True end.
Proof. intros H. inversion H as [d0 D W E| | | |]; subst; try exact I. destruct d0; try exact I; destruct W. Qed.
Lemma parts_says x : Parts (Says x) -> (exists x0, x = re_claim inl x0 /\ Conn3 (conn t) (Says x0)) \/ exists i p n, x = Claim (Some n) (inr (i, false)) p (S p) Part false /\ Takes t i p n.
Proof. intros H. inversion H as [f F|i p n T| |]; subst; [left; apply re_says_ in F as (x0 & -> & F); eauto|right; eauto 6]. Qed.
Lemma parts_answers m q : Parts (Answers m q) -> exists i p j, m = spot_ i p /\ q = (inl (j, true), 0) /\ Made_for i p j.
Proof. intros H. inversion H as [f F| |i p j F|]; subst; [apply re_answers_ in F as (? & ? & _ & _ & []) |eauto 6]. Qed.
Lemma parts_stray m : Parts (Stray m) -> exists i p, m = spot_ i p /\ Made_none i p.
Proof. intros H. inversion H as [f F| | |i p F]; subst; [apply re_stray_ in F as (? & _ & [])|eauto]. Qed.
Lemma wire_message : D_message Acts <-> D_message (deeds3 (conn t)).
Proof.
  split.
  - intros D. destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; apply acts_got in G as (l0 & -> & G); (apply acts_put in P as [(l1 & E & P)|(i & k & E & _)]; [injection E as <-|discriminate E]).
    + exact (DM_inside _ _ _ _ _ _ _ _ P G M).
    + exact (DM_across _ _ _ _ _ _ _ _ P G M1 M2).
    + exact (DM_short _ _ _ _ _ _ P G M).
    + exact (DM_long _ _ _ _ _ _ P G M).
    + exact (DM_cut _ _ _ _ _ P G M).
  - intros D. destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; pose proof (A_wire _ P I) as P'; pose proof (A_wire _ G I) as G'; cbn in P', G'.
    + exact (DM_inside _ _ _ _ _ _ _ _ P' G' M).
    + exact (DM_across _ _ _ _ _ _ _ _ P' G' M1 M2).
    + exact (DM_short _ _ _ _ _ _ P' G' M).
    + exact (DM_long _ _ _ _ _ _ P' G' M).
    + exact (DM_cut _ _ _ _ _ P' G' M).
Qed.
Lemma wire_state : D_state Acts <-> D_state (deeds3 (conn t)).
Proof.
  split.
  - intros (m & x & y & A & B & N). apply acts_then in A as ([l a] & -> & A). apply acts_then in B as ([l' a'] & E & B). cbn in E. injection E as <- <-. now exists (l, a), x, y.
  - intros (m & x & y & A & B & N). exists (inl (fst m), snd m), x, y. split; [exact (A_wire _ A I)|]. split; [exact (A_wire _ B I)|exact N].
Qed.
Lemma asked_own j n : deeds3 (conn t) (Asked ((j, true), 0) n) -> n = j.
Proof. intros H. now inversion H. Qed.
(** On octets the two kinds of misuse are one. *)
Lemma consumed_other : D_consumption Acts -> exists i p j n, Made_for i p j /\ Takes t i p n /\ j <> n /\ Acts (Asked (inl (j, true), 0) j).
Proof.
  intros (l & a & z & e & p & q & n & n' & P & Lp & M & A & U & N). apply acts_made in M as (i & p0 & j & E & -> & F). injection E as -> ->. apply acts_put in P as [(l0 & E & _)|(i' & k & E & -> & _)]; [discriminate E|]. assert (p = p0) as -> by lia. apply acts_used in U as (i1 & p1 & E1 & T). injection E1 as <- <-.
  pose proof A as A0. apply acts_asked in A as ([l1 b] & E1 & A). cbn in E1. injection E1 as <- <-. apply asked_own in A as ->. eauto 8.
Qed.
Lemma attributed : D_attribution Acts -> (exists i p j n, Made_for i p j /\ Takes t i p n /\ j <> n /\ Acts (Asked (inl (j, true), 0) j)) \/ exists i p n, Made_none i p /\ Takes t i p n.
Proof.
  intros [m q n n' M A U N|l a z e p n P Lp M U|m r q q' q0 P|m r q q' P|m r q P]; try (destruct (acts_inner _ P)).
  - left. apply acts_made in M as (i & p & j & -> & -> & F). apply acts_used in U as (i' & p' & E & T). injection E as <- <-. pose proof A as A0. apply acts_asked in A as ([l1 b] & E1 & A). cbn in E1. injection E1 as <- <-. apply asked_own in A as ->. eauto 8.
  - right. apply acts_unasked in M as (i & p0 & E & F). injection E as -> ->. apply acts_put in P as [(l0 & E & _)|(i' & k & E & -> & _)]; [discriminate E|]. assert (p = p0) as -> by lia. apply acts_used in U as (i1 & p1 & E1 & T). injection E1 as <- <-. eauto.
Qed.

(** ** The frozen core and the frozen desync, of these *)
Variable s : ist.
Hypothesis W : WRun t s.
Hypothesis Ff : Full_frames (conn t).
Local Abbreviation R := (wrun_c _ _ W).
Lemma none_out i p n : Made_none i p -> Takes t i p n -> D_attribution Acts.
Proof. intros F T. pose proof F as (k & src & m0 & O & _). refine (DA_none _ _ _ _ _ p n (A_octet _ _ _ O) _ (A_none _ _ F) (A_take _ _ _ T)). lia. Qed.
Lemma parts_no_desync : Core Parts -> ~ Desync Acts.
Proof.
  intros C. assert (Cw : Core (Wire (conn t))) by (apply (re_core inl left_inj); exact (core_less _ _ P_wire C)). destruct (wire_out _ _ R Ff Cw) as [Nm Ns].
  assert (Ot : (exists i p j n, Made_for i p j /\ Takes t i p n /\ j <> n /\ Acts (Asked (inl (j, true), 0) j)) -> False).
  { intros (i & p & j & n & F & T & N & A). apply acts_asked in A as ([l b] & E & A). cbn in E. injection E as <- <-. inversion A as [| | | |j' f z l h Rq I0| | | | | |]; subst.
    pose proof (N_said (conn t) true j (conn t) [] _ Rq (eq_sym (app_nil_r _)) I0) as Q. apply N. symmetry.
    refine (k_answer _ C _ _ _ _ n j (P_for _ _ _ F) (P_take _ _ _ T) (P_wire _ (R_says inl _ _ Q)) eq_refl eq_refl _ _ eq_refl eq_refl); unfold Some_unit; cbn; [lia|]. exact (put_some _ Ff _ _ _ _ _ _ I0). }
  intros [D|[D|[D|D]]]; [exact (Nm (proj1 wire_message D))|exact (Ot (consumed_other D))| |exact (Ns (proj1 wire_state D))].
  destruct (attributed D) as [D'|(i & p & n & F & T)]; [exact (Ot D')|]. pose proof (k_stray _ C _ _ (P_none _ _ F) (P_take _ _ _ T) eq_refl ltac:(unfold Some_unit; cbn; lia)) as Q. discriminate Q.
Qed.
Hypothesis Ow : One_way (conn t).
Hypothesis Dt : Done_then (conn t).
Hypothesis Eb : forall m0 src m3 j, inner t = m0 ++ MMake src :: m3 -> Ev j (under m0) -> Begun j (under m0).
Lemma for_out i p j n : Made_for i p j -> Takes t i p n -> j <> n -> D_attribution Acts.
Proof.
  intros F T N. pose proof F as (k & m0 & O & M & E). pose proof (named_run _ _ (wrun_m _ _ W) _ _ _ M) as Rq. pose proof M as (m3 & Em & _). pose proof (Eb _ _ _ _ Em E) as B.
  assert (B' : Begun j (conn t)) by (unfold conn; rewrite Em, under_app; exact (begun_stays _ _ _ B)). exact (DA_other _ _ _ _ _ (A_for _ _ _ F) (A_wire _ (asked_begun _ _ Rq B') I) (A_take _ _ _ T) N).
Qed.
Lemma parts_core : (forall i p n n', Takes t i p n -> Takes t i p n' -> n = n' \/ Desync Acts) -> ~ Desync Acts -> Core Parts.
Proof.
  intros Cl No. assert (Cw : Core (Re (@inl line3 line3) (Wire (conn t)))).
  { apply (re_core inl left_inj). apply (wire_in _ _ R Ow Dt); intros D; apply No; [left; exact (proj2 wire_message D)|right; right; right; exact (proj2 wire_state D)]. }
  assert (Na : ~ D_attribution Acts) by (intros D; apply No; right; right; now left). constructor.
  - intros x d A B M. destruct (parts_says _ A) as [(x0 & -> & A0)|(i & p & n & -> & T)], (parts_says _ B) as [(d0 & -> & B0)|(i' & p' & n' & -> & T')]; destruct M as [Li M]; try discriminate Li.
    + exact (k_line _ Cw _ _ (R_says inl (Wire (conn t)) _ A0) (R_says inl (Wire (conn t)) _ B0) (conj Li M)).
    + cbn in Li, M. injection Li as <-. assert (p' = p) as -> by lia. destruct (Cl _ _ _ _ T T') as [<-|D]; [|now destruct No]. repeat split; auto; cbn; discriminate || congruence.
  - intros m q x d a b A Hx Hd Ex Ed Sx Sd Wx Wd. apply parts_answers in A as (i & p & j & -> & -> & F). destruct (parts_says _ Hx) as [(x0 & -> & _)|(i' & p' & n & -> & T)]; [discriminate Ex|]. unfold c_at, spot_ in Ex. cbn in Ex, Wx. injection Ex as -> ->. injection Wx as ->.
    destruct (parts_says _ Hd) as [(d0 & -> & D0)|(i' & p' & n & -> & _)]; [|discriminate Ed]. cbn in Wd. pose proof (who_line _ _ R _ _ D0 Wd) as ->. unfold c_at in Ed. cbn in Ed. injection Ed as Ed _. rewrite Ed. cbn. destruct (Nat.eq_dec j a) as [Q|Q]; [auto|]. destruct (Na (for_out _ _ _ _ F T Q)).
  - intros m q r _ H. inversion H as [f F| | |]; subst. apply re_relays_ in F as (? & ? & _ & _ & []).
  - intros m x A Hx Ex Sx. apply parts_stray in A as (i & p & -> & F). destruct (parts_says _ Hx) as [(x0 & -> & _)|(i' & p' & n & -> & T)]; [discriminate Ex|]. unfold c_at, spot_ in Ex. cbn in Ex. injection Ex as -> ->. destruct (Na (none_out _ _ _ F T)).
  - intros m b b' H. inversion H as [f F| | |]; subst. apply re_exits_ in F as (? & _ & []).
Qed.
Lemma ev_core : (~ D_unsourced (Took3 (conn t)) (Unsent3 (conn t)) -> forall i p n n', Takes t i p n -> Takes t i p n' -> n = n' \/ Desync Acts) -> (Core Facts_ <-> ~ Desync_ev).
Proof.
  intros Cl. unfold Desync_ev. split.
  - intros C D. apply desync_u_is in D as [D|D].
    + refine (parts_no_desync _ D). apply (re_core inl left_inj). exact (core_less _ _ (U_old _ _ _) C).
    + exact (breach_out _ (proj2 (units_breach _ _ _ took5_one) (or_intror D)) C).
  - intros N. assert (Nu : ~ D_unsourced (Took3 (conn t)) (Unsent3 (conn t))) by (intros D; apply N, desync_u_is; right; exact (proj2 unsourced5 D)).
    refine (proj2 (units_core _ _ _ _ took5_one _) N). split; [exact parts_no_desync|exact (parts_core (Cl Nu))].
Qed.
End Extract.

(** ** The source as the acts have it *)
Definition Facts (t : list wev) := Facts_ Begun t.
Definition Deeds (t : list wev) := Acts Begun t.
Definition Desync_plus (t : list wev) : Prop := Desync_ev Begun t.
Section True_.
Variables (t : list wev) (s : ist).
Hypothesis W : WRun t s.
Local Abbreviation M := (wrun_m _ _ W).
(** Every response is for a request that was there, or for none. *)
Lemma octet_cause i p k : Octet (inner t) i p k -> (exists j, Made_for Begun t i p j /\ Right (inner t) k j) \/ Made_none t i p.
Proof.
  intros O. destruct (octet_made _ _ _ _ _ M O) as (src & m0 & K). destruct src as [j|]; [|right; exists k, None, m0; repeat split; auto; discriminate].
  destruct (begun_dec j (under m0)) as [B|B]; [left; exists j; split; [exists k, m0; auto|exists m0; auto]|]. right. exists k, (Some j), m0. repeat split; auto. now intros j' [= <-].
Qed.
Theorem astray_is : Astray t <-> D_attribution (Deeds t).
Proof.
  split.
  - intros (i & p & n & k & T & O & N). destruct (octet_cause _ _ _ O) as [(j & F & Rj)|F]; [|exact (none_out _ _ _ _ _ F T)].
    refine (for_out Begun t s W (fun _ _ _ _ _ B => B) _ _ _ _ F T _). now intros ->.
  - intros D. apply attributed in D as [(i & p & j & n & (k & m0 & O & K & _) & T & N & _)|(i & p & n & (k & src & m0 & O & K & Z) & T)]; exists i, p, n, k; (split; [exact T|]; split; [exact O|]); intros (m1 & K' & B); destruct (made_one _ _ _ _ _ _ K K') as [E ->].
    + injection E as E. now apply N.
    + exact (Z _ E B).
Qed.
Theorem desync_is : Desync_plus t <-> D_message (deeds3 (conn t)) \/ D_state (deeds3 (conn t)) \/ D_unsourced (Took3 (conn t)) (Unsent3 (conn t)) \/ Astray t.
Proof.
  unfold Desync_plus, Desync_ev. rewrite desync_u_is, unsourced5, astray_is. unfold Desync, Deeds. rewrite wire_message, wire_state.
  assert (Q : D_consumption (Acts Begun t) -> D_attribution (Acts Begun t)).
  { intros D. apply consumed_other in D as (i & p & j & n & F & T & N & _). exact (for_out Begun t s W (fun _ _ _ _ _ B => B) _ _ _ _ F T N). }
  tauto.
Qed.
Lemma taken_put i p n : ~ D_unsourced (Took3 (conn t)) (Unsent3 (conn t)) -> Takes t i p n -> exists k, Octet (inner t) i p k.
Proof.
  intros Nu T. destruct (take_heard _ _ _ _ _ W T) as [Rq I]. apply (octet_there _ _ _ _ M Rq). apply in_message_dec. destruct (in_message 0 _ p) eqn:Q; [reflexivity|]. destruct Nu.
  assert (Tk : Took3 (conn t) (i, false) p i) by (split; [exact Rq|]; split; [reflexivity|exact I]). exists (i, false), p, i. split; [exact Tk|]. split; [exact (took_written _ _ _ _ _ (wrun_c _ _ W) Tk)|]. rewrite in_message_dec. change (inner t) with (inner t) in Q. unfold conn. cbn [snd fst wr]. rewrite Q. discriminate.
Qed.
(** An octet that is used for two requests is astray for one of them. *)
Theorem double_out i p k n n' : Octet (inner t) i p k -> Takes t i p n -> Takes t i p n' -> n <> n' -> Astray t.
Proof.
  intros O T T' N. destruct (octet_cause _ _ _ O) as [(j & F & Rj)|F].
  - assert (U : forall x, Right (inner t) k x -> x = j) by (intros x (m0 & K & _); destruct Rj as (m1 & K' & _); destruct (made_one _ _ _ _ _ _ K K') as [E _]; congruence).
    destruct (Nat.eq_dec n j) as [->|Q]; [exists i, p, n', k|exists i, p, n, k]; repeat split; auto; intros X; apply U in X; congruence.
  - apply astray_is. exact (none_out _ _ _ _ _ F T).
Qed.
Theorem plus_exact : Full_frames (conn t) -> One_way (conn t) -> Done_then (conn t) -> (Core (Facts t) <-> ~ Desync_plus t).
Proof.
  intros Ff Ow Dt. refine (ev_core Begun t s W Ff Ow Dt (fun _ _ _ _ _ B => B) _). intros Nu i p n n' T T'. destruct (Nat.eq_dec n n') as [E|N]; [now left|right]. destruct (taken_put _ _ _ Nu T) as (k & O). right. right. left. apply astray_is. exact (double_out _ _ _ _ _ O T T' N).
Qed.
(** Two ends that read alike: what is left is whose the response is. *)
Theorem sound_desync : (forall w, Sound3 w (xs (conn t))) -> Prompted (conn t) -> (Desync_plus t <-> Astray t).
Proof.
  intros Sd Pr. assert (Ff : Full_frames (conn t)) by (intros w i x; exact (proj2 (Sd w) i x)). destruct (wire_out _ _ (wrun_c _ _ W) Ff (wire_core _ _ (wrun_c _ _ W) Sd Pr)) as [Nm Ns].
  pose proof (sound_sourced _ Sd) as Nu. rewrite desync_is. tauto.
Qed.
Theorem sound_verdict : (forall w, Sound3 w (xs (conn t))) -> Prompted (conn t) -> One_way (conn t) -> Done_then (conn t) -> (Core (Facts t) <-> ~ Astray t).
Proof.
  intros Sd Pr Ow Dt. rewrite <- (sound_desync Sd Pr). apply plus_exact; auto. intros w i x. exact (proj2 (Sd w) i x).
Qed.
End True_.

(** ** The facts tell it *)
Theorem astray_facts t s : WRun t s -> (Astray t <-> exists i p n, Facts t (Says (re_claim inl (Claim (Some n) (inr (i, false)) p (S p) Part false))) /\
  (Facts t (Stray (inl (inr (i, false)), p)) \/ exists j, j <> n /\ Facts t (Answers (inl (inr (i, false)), p) (inl (inl (j, true)), 0)))).
Proof.
  intros W. split.
  - intros (i & p & n & k & T & O & N). exists i, p, n. split; [exact (U_old _ _ _ _ (R_says inl _ _ (P_take _ _ _ _ _ T)))|]. destruct (octet_cause _ _ W _ _ _ O) as [(j & F & Rj)|F].
    + right. exists j. split; [now intros ->|exact (U_old _ _ _ _ (R_answers inl _ _ _ (P_for _ _ _ _ _ F)))].
    + left. exact (U_old _ _ _ _ (R_stray inl _ _ (P_none _ _ _ _ F))).
  - intros (i & p & n & A & B). apply (astray_is _ _ W).
    assert (T : Takes t i p n).
    { apply wu_says in A as [(x & E & A)|(l & p' & n' & E & _)]; [|discriminate E]. apply parts_says in A as [(x0 & -> & _)|(i' & p' & n' & -> & T)]; [discriminate E|]. injection E as -> -> ->. exact T. }
    destruct B as [B|(j & N & B)].
    + apply wu_stray in B as [B|(l & p' & E & _)]; [|discriminate E]. apply re_stray_ in B as ([l p'] & E & B). apply parts_stray in B as (i' & q & E' & F). injection E' as -> ->. cbn in E. injection E as -> ->. exact (none_out _ _ _ _ _ F T).
    + apply wu_answers in B. apply re_answers_ in B as ([l p'] & [l' q'] & E & E1 & B). apply parts_answers in B as (i' & q & j' & E' & E2 & F). injection E' as -> ->. injection E2 as -> ->. cbn in E, E1. injection E as -> ->. injection E1 as ->.
      exact (for_out Begun t s W (fun _ _ _ _ _ B => B) _ _ _ _ F T N).
Qed.
(** The fourth criterion: the same facts, the same answer. *)
Corollary facts_keep t s t' s' : WRun t s -> WRun t' s' -> (forall f, Facts t f <-> Facts t' f) -> (Astray t <-> Astray t').
Proof. intros W W' E. rewrite (astray_facts _ _ W), (astray_facts _ _ W'). split; intros (i & p & n & A & B); exists i, p, n; (split; [now apply E|]); (destruct B as [B|(j & N & B)]; [left; now apply E|right; exists j; split; [exact N|now apply E]]). Qed.

(** ** Only sources with evidence *)
(** [Ev] may ask for more: that something of the request had arrived, or
    had been read ([HXMade3.Heard_of]).  A response that names a request
    which was there, with no evidence for it, is then neither for that
    request nor for none, and nothing is said against it. *)
Definition Once (t : list wev) : Prop := forall i p n n', Takes t i p n -> Takes t i p n' -> n = n'.
Definition Evident (Ev : nat -> list cev -> Prop) (t : list wev) : Prop := forall m0 src m3 j, inner t = m0 ++ MMake src :: m3 -> Ev j (under m0) -> Begun j (under m0).
Theorem ev_exact Ev t s : WRun t s -> Full_frames (conn t) -> One_way (conn t) -> Done_then (conn t) -> Evident Ev t -> Once t -> (Core (Facts_ Ev t) <-> ~ Desync_ev Ev t).
Proof. intros W Ff Ow Dt Eb On. refine (ev_core Ev t s W Ff Ow Dt Eb _). intros _ i p n n' T T'. left. exact (On _ _ _ _ T T'). Qed.
(** Every octet that is used has a source with evidence, or has none. *)
Definition Settled (Ev : nat -> list cev -> Prop) (t : list wev) : Prop := forall i p n k, Takes t i p n -> Octet (inner t) i p k -> (exists j, Made_for Ev t i p j) \/ Made_none t i p.
Theorem settled_enough Ev t s : WRun t s -> Evident Ev t -> (D_attribution (Acts Ev t) -> Astray t) /\ (Settled Ev t -> (D_attribution (Acts Ev t) <-> Astray t)).
Proof.
  intros W Eb. assert (A : D_attribution (Acts Ev t) -> Astray t).
  { intros D. apply (astray_is _ _ W). apply attributed in D as [(i & p & j & n & (k & m0 & O & K & E) & T & N & _)|(i & p & n & F & T)]; [|exact (none_out _ _ _ _ _ F T)].
    refine (for_out Begun t s W (fun _ _ _ _ _ B => B) i p j n _ T N). exists k, m0. pose proof K as (m3 & Em & _). split; [exact O|]. split; [exact K|exact (Eb _ _ _ _ Em E)]. }
  split; [exact A|]. intros St. split; [exact A|]. intros (i & p & n & k & T & O & N). destruct (St _ _ _ _ T O) as [(j & F)|F]; [|exact (none_out _ _ _ _ _ F T)].
  refine (for_out Ev t s W Eb _ _ _ _ F T _). intros ->. pose proof F as (k' & m0 & O' & K & E). rewrite (octet_one _ _ _ _ _ O O') in N. pose proof K as (m3 & Em & _). apply N. exists m0. split; [exact K|exact (Eb _ _ _ _ Em E)].
Qed.

(** ** What was read had been asked *)
Lemma front_of {A} (f : A -> nat) (l1 : list A) : forall l2 r r', l1 ++ r = l2 ++ r' -> (forall x, In x l1 -> 0 < f x) -> list_sum (map f l1) <= list_sum (map f l2) -> forall x, In x l1 -> In x l2.
Proof.
  induction l1 as [|y l1 IH]; intros l2 r r' E P L x I; [destruct I|]. destruct l2 as [|y' l2].
  - cbn in L. pose proof (P y (or_introl eq_refl)). lia.
  - injection E as <- E. destruct I as [->|I]; [now left|right]. refine (IH _ _ _ E _ _ _ I); [intros z J; apply P; now right|change (f y + list_sum (map f l1) <= f y + list_sum (map f l2)) in L; lia].
Qed.
Lemma octets_sum (l : list (bytes * unit3)) : len (octets l) = list_sum (map (fun x => len (fst x)) l).
Proof. induction l as [|[txt u] l IH]; [reflexivity|]. change (octets ((txt, u) :: l)) with (txt ++ octets l). rewrite length_app, IH. reflexivity. Qed.
Lemma heard_begun c s c0 c1 j : CRun c s -> (forall w, Sound3 w (xs c)) -> c = c0 ++ c1 -> Heard_of j c0 -> Begun j c0.
Proof.
  intros R Sd E (x & I & M). exists x. split; [|exact M]. destruct (read_part c Sd true j c0 c1 E) as (r & Er). cbn [wr opposite] in Er.
  assert (Es : said AtClient j (xs c) = said AtClient j (xs c0) ++ said AtClient j (xs c1)) by (rewrite E, xs_app, said_app; reflexivity). rewrite Es in Er. symmetry in Er.
  refine (front_of (fun x => len (fst x)) _ _ _ _ Er _ _ _ I).
  - intros y J. assert (J' : In y (said AtClient j (xs c))) by (rewrite Es, <- Er; apply in_or_app; now left). pose proof (proj2 (Sd AtClient) _ _ J') as Ne. destruct y as [[|b0 y] u]; [destruct (Ne eq_refl)|cbn; lia].
  - rewrite <- !octets_sum. rewrite E in R. destruct (crun_split _ _ _ R) as (s0 & R0). destruct (read_octets _ _ AtClient j (crun_x _ _ R0)) as (z & Ez). change (opposite AtClient) with AtServer in Ez. rewrite Ez, length_app. lia.
Qed.
(** So to have read something of a request is evidence for it. *)
Theorem heard_evident t s : WRun t s -> (forall w, Sound3 w (xs (conn t))) -> Evident Heard_of t.
Proof. intros W Sd m0 src m3 j E H. refine (heard_begun _ _ _ (under (MMake src :: m3)) _ (wrun_c _ _ W) Sd _ H). unfold conn. now rewrite E, under_app. Qed.

(** ** Where each response is for the request on its stream *)
Definition By_stream (t : list wev) : Prop := forall i p n, Takes t i p n -> n = i.
Theorem own_fine t s : WRun t s -> (forall w, Sound3 w (xs (conn t))) -> Grounded (inner t) -> Own_stream (inner t) -> By_stream t -> ~ Astray t /\ In_turn (conn t).
Proof.
  intros W Sd G O B. pose proof (wrun_m _ _ W) as M. split.
  - intros (i & p & n & k & T & Oc & N). pose proof (B _ _ _ T) as ->. destruct (octet_made _ _ _ _ _ M Oc) as (src & m0 & K). pose proof Oc as (m1 & txt & u & fs & m2 & E & _).
    assert (src = Some i) as ->.
    { apply (O i (at_octet i (under m1))). exists k. split; [exists m1, txt, u, fs, m2; auto|]. destruct K as (m3 & Em & L). rewrite Em, makes_app, <- L, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    apply N. exists m0. split; [exact K|]. destruct K as (m3 & Em & _). exact (heard_evident _ _ W Sd _ _ _ _ Em (G _ _ _ Em)).
  - intros i f Rq (c1 & (txt & u & fs & c2 & E & Mu & L) & N). apply N. destruct (under_split _ _ _ _ E) as (m1 & x & m2 & Em & U & [->|[k ->]]).
    + rewrite Em in M. pose proof (conn_in_run _ _ _ _ M) as C. change (on_request i && of_message u = false) in C. rewrite Mu in C. unfold on_request in C. rewrite Rq in C. discriminate C.
    + rewrite <- U. refine (own_heard _ _ i (at_octet i (under m1)) k m1 M G O _). exists txt, u, fs, m2. auto.
Qed.

(** ** The frozen extraction and this one *)
(** The frozen facts and deeds are of the connection alone.  Where nothing
    is astray and no response was begun before its request was read, both
    leave what the connection says. *)
Lemma old_is c : Desync3 c <-> D_message (deeds3 c) \/ D_state (deeds3 c) \/ D_unsourced (Took3 c) (Unsent3 c) \/ D_attribution (deeds3 c).
Proof. unfold Desync3. rewrite desync_u_is. unfold Desync. pose proof (proj1 (by_stream c)). tauto. Qed.
Section Same.
Variables (t : list wev) (s : ist).
Hypothesis W : WRun t s.
Theorem same_desync : (Astray t <-> D_attribution (deeds3 (conn t))) -> (Desync_plus t <-> Desync3 (conn t)).
Proof. intros H. rewrite (desync_is _ _ W), old_is, H. reflexivity. Qed.
Theorem same_core : (Astray t <-> D_attribution (deeds3 (conn t))) -> Full_frames (conn t) -> One_way (conn t) -> Done_then (conn t) -> (Core (Facts t) <-> Core (Src3 (conn t))).
Proof. intros H Ff Ow Dt. rewrite (plus_exact _ _ W Ff Ow Dt), (src3_core _ _ (wrun_c _ _ W) Ff Ow Dt), (same_desync H). reflexivity. Qed.
Theorem same_fine : ~ Astray t -> In_turn (conn t) -> (Astray t <-> D_attribution (deeds3 (conn t))).
Proof.
  intros N Tu. split; [now intros A|]. intros D. exfalso. destruct D as [m q n n' M A U Ne|l a z e p n P Lp M U|m r q q' q0 P|m r q q' P|m r q P]; try (inversion P; fail).
  - inversion M; subst. inversion A; subst. inversion U; subst. now apply Ne.
  - inversion M as [| | | | | |i f z0 l0 h Rq I Un| | | |]; subst. exact (Tu _ _ Rq Un).
Qed.
(** The rule of the frozen extraction, put as a condition on an execution:
    what the client uses is what it reads, for the request on that stream;
    and a response was made for that request where something of it had been
    read when the message was begun, and not where nothing had. *)
Definition Uses_read : Prop := forall i p n, Takes t i p n <-> deeds3 (conn t) (Used ((i, false), p) n).
Definition Read_rule : Prop := forall i p n, Takes t i p n -> exists a z l h k, In (a, z, l, h) (msgs false false 0 (full3 (conn t) false i)) /\ a <= p < z /\ Octet (inner t) i p k /\
  (Unasked_at (conn t) i a /\ ~ Right (inner t) k i \/ ~ Unasked_at (conn t) i a /\ Right (inner t) k i).
Theorem same_rule : Uses_read -> Read_rule -> (Astray t <-> D_attribution (deeds3 (conn t))).
Proof.
  intros Us Ru. assert (Ow : forall i p n, Takes t i p n -> n = i) by (intros i p n T; apply Us in T; now inversion T). split.
  - intros (i & p & n & k & T & O & N). pose proof (Ow _ _ _ T) as ->. destruct (take_heard _ _ _ _ _ W T) as [Rq _]. destruct (Ru _ _ _ T) as (a & z & l & h & k' & I & Lp & O' & K). rewrite (octet_one _ _ _ _ _ O O') in N.
    destruct K as [[U _]|[_ K]]; [|now destruct N]. exact (DA_none _ _ _ _ _ p i (T_put _ false _ _ _ _ _ Rq I) Lp (T_unasked _ _ _ _ _ _ Rq I U) (proj1 (Us _ _ _) T)).
  - intros [m q n n' M A U Ne|l a z e p n P Lp M U|m r q q' q0 P|m r q q' P|m r q P]; try (exfalso; inversion P; fail).
    + exfalso. inversion M; subst. inversion A; subst. inversion U; subst. now apply Ne.
    + inversion M as [| | | | | |i f z0 l0 h Rq I Un| | | |]; subst l a.
      assert (Pm : exists l1 h1, In (f, z, l1, h1) (msgs false false 0 (full3 (conn t) false i))).
      { inversion P as [up j a z1 l1 h1 _ J|up j a z1 l1 h1 _ _ J|up j a z1 _ _ _ J| | | | | | | |]; subst; eauto. apply In_nth_error in J as (k & J). destruct (ended3 _ _ _ _ _ _ _ J) as [_ J']. eauto using nth_error_In. }
      destruct Pm as (l1 & h1 & Pm). pose proof (proj2 (Us _ _ _) U) as T. pose proof (Ow _ _ _ T) as ->. destruct (Ru _ _ _ T) as (a & z' & l' & h' & k & I' & Lp' & O & K).
      assert (a = f) as ->. { apply In_nth_error in Pm as (x & Nx), I' as (y & Ny). destruct (msgs_one _ _ _ _ 0 _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) Nx Ny) as [Q _]. specialize (Q ltac:(lia)). subst y. rewrite Nx in Ny. now injection Ny. }
      destruct K as [[_ K]|[K _]]; [|now destruct K]. now exists i, p, i, k.
Qed.
End Same.

(** ** A source for each octet, or one for each message *)
(** [Start_astray] goes by the source of the first octet of a message, as
    the frozen [Made_at] does. *)
Definition Start_astray (t : list wev) : Prop := exists i p n a z l h k, Takes t i p n /\ In (a, z, l, h) (msgs false false 0 (full3 (conn t) false i)) /\ a <= p < z /\ Octet (inner t) i a k /\ ~ Right (inner t) k n.
(** The frames of a message are of responses made for the same request. *)
Definition Uniform (t : list wev) : Prop := forall i a z l h p k k', In (a, z, l, h) (msgs false false 0 (full3 (conn t) false i)) -> a <= p < z -> Octet (inner t) i a k -> Octet (inner t) i p k' -> forall n, Right (inner t) k n <-> Right (inner t) k' n.
Lemma first_octet t s i a z l h : WRun t s -> Full_frames (conn t) -> is_req i -> In (a, z, l, h) (msgs false false 0 (full3 (conn t) false i)) -> exists k, Octet (inner t) i a k.
Proof.
  intros W Ff Rq I. apply (octet_there _ _ _ _ (wrun_m _ _ W) Rq). apply spans_at in I as (z' & q & I). apply place_at in I as (l1 & txt & u & l2 & E & M & ->). exists l1, txt, u, l2. split; [exact E|]. split; [exact M|].
  assert (Ne : txt <> []) by (apply (Ff AtServer i (txt, u)); change (wr false) with AtServer in E; rewrite E; apply in_or_app; right; now left). destruct txt; [now destruct Ne|cbn; lia].
Qed.
Theorem start_enough t s : WRun t s -> Full_frames (conn t) -> ~ D_unsourced (Took3 (conn t)) (Unsent3 (conn t)) -> Uniform t ->
  (forall i p n, Takes t i p n -> exists a z l h, In (a, z, l, h) (msgs false false 0 (full3 (conn t) false i)) /\ a <= p < z) -> (Start_astray t <-> Astray t).
Proof.
  intros W Ff Nu Un Pl. split.
  - intros (i & p & n & a & z & l & h & k & T & I & Lp & O & N). destruct (taken_put _ _ W _ _ _ Nu T) as (k' & O'). exists i, p, n, k'. split; [exact T|]. split; [exact O'|]. intros X. apply N. exact (proj2 (Un _ _ _ _ _ _ _ _ I Lp O O' n) X).
  - intros (i & p & n & k & T & O & N). destruct (Pl _ _ _ T) as (a & z & l & h & I & Lp). destruct (take_heard _ _ _ _ _ W T) as [Rq _]. destruct (first_octet _ _ _ _ _ _ _ W Ff Rq I) as (k' & O').
    exists i, p, n, a, z, l, h, k'. repeat split; try assumption; try lia. intros X. apply N. exact (proj1 (Un _ _ _ _ _ _ _ _ I Lp O' O n) X).
Qed.

(** ** Two errors that meet (SD21-F01) *)
(** An octet that is used for the request that it was made for, on the
    stream of another.  By [Astray] nothing is wrong with it.  It takes a
    client that does not use by the stream and a server that does not
    answer by it; [TRMade2.Crossed] has the same of HTTP/2. *)
Definition Crossed3 (t : list wev) : Prop := exists i p n k, Takes t i p n /\ Octet (inner t) i p k /\ Right (inner t) k n /\ i <> n.
Theorem uncrossed3 t : By_stream t \/ (forall i p k n, Octet (inner t) i p k -> Right (inner t) k n -> n = i) -> ~ Crossed3 t.
Proof. intros [F|F] (i & p & n & k & T & O & Y & N); [exact (N (eq_sym (F _ _ _ T)))|exact (N (eq_sym (F _ _ _ _ O Y)))]. Qed.
