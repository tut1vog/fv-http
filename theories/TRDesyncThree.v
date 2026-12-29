(** * SD-2.0-X: desync on an HTTP/3 connection, against the core

    [deeds3] reads the deeds of [TRDesync] off the events of a connection
    ([HFXH3End.CRun]).  A line is one half of a stream; its units are
    octets.  A response is made at the request on its stream if its server
    had come upon one there, and is made for none otherwise.

    - [no_desync_core3]: without a desync the facts satisfy the core, if
      the two ends cut the stream into the same frames ([Cuts_alike]) and
      a reader takes no octets for a message's that its writer put for none
      ([Covered]).
    - [cuts_needed]: the first of these cannot be left out: in [recut] a
      reader takes the two frames of a response for one; what message that
      is, how far it goes and that it is the last are the same for both
      ends.  The core is broken there and there is no desync. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Life HSH3Dom HSH3Inst TRCommon TRConn3 TRDesync.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition half : Type := (nat * bool)%type.
Definition rdr (up : bool) : side := opposite (wr up).
Definition of_message (u : unit3) : bool := match u with UFrame (FHeaders _) | UFrame (FData _) => true | _ => false end.
Definition full3 (t : list cev) (up : bool) (i : nat) := wrote3 up i t t.
(** The server began to write a response there and had read nothing of a request. *)
Definition Unasked_on (t : list cev) (i : nat) : Prop := exists t1 txt u fs t2, t = t1 ++ CX (XSay AtServer i txt u fs) :: t2 /\ of_message u = true /\ forall x, In x (heard AtServer i (xs t1)) -> of_message (snd x) = false.
Definition fate3 (last : bool) : fate := if last then Ends_ else Goes_on.
Inductive deeds3 (t : list cev) : deed half -> Prop :=
| T_put up i f z l h : is_req i -> In (f, z, l, h) (msgs up false 0 (full3 t up i)) -> deeds3 t (Put (i, up) f z (if h then Over else Open_))
| T_fin up i f z l h : is_req i -> In (XFin (wr up) i) (xs t) -> In (f, z, l, h) (msgs up true 0 (full3 t up i)) -> deeds3 t (Put (i, up) f z Over)
| T_cut up i f z : is_req i -> In (XReset (wr up) i) (xs t) -> ~ In (XFin (wr up) i) (xs t) -> In (f, z, true, false) (msgs up false 0 (full3 t up i)) -> deeds3 t (Put (i, up) f z Cut)
| T_then_w up i f z l h : is_req i -> In (f, z, l, h) (msgs up false 0 (full3 t up i)) -> deeds3 t (Then_ false ((i, up), f) (fate3 l))
| T_asked i f z l h : is_req i -> In (f, z, l, h) (msgs true false 0 (full3 t true i)) -> deeds3 t (Asked ((i, true), f) i)
| T_made i f z l h : is_req i -> In (f, z, l, h) (msgs false false 0 (full3 t false i)) -> ~ Unasked_on t i -> deeds3 t (Made_at ((i, false), f) ((i, true), 0))
| T_unasked i f z l h : is_req i -> In (f, z, l, h) (msgs false false 0 (full3 t false i)) -> Unasked_on t i -> deeds3 t (Made_unasked ((i, false), f))
| T_got up i t1 t2 d f z l h : is_req i -> t = t1 ++ t2 -> Decodes (rdr up) i (xs t) d -> In (f, z, l, h) (msgs up false 0 (place 0 0 d (heard (rdr up) i (xs t1)))) -> f < z -> deeds3 t (Got (i, up) f z h)
| T_done up i t1 t2 d f z l h : is_req i -> t = t1 ++ CDone (rdr up) i :: t2 -> Decodes (rdr up) i (xs t) d -> In (f, z, l, h) (msgs up true 0 (place 0 0 d (heard (rdr up) i (xs t1)))) -> f < z -> deeds3 t (Got (i, up) f z h)
| T_then_r up i t1 t2 d f z l h : is_req i -> t = t1 ++ t2 -> Decodes (rdr up) i (xs t) d -> In (f, z, l, h) (msgs up false 0 (place 0 0 d (heard (rdr up) i (xs t1)))) -> f < z -> deeds3 t (Then_ true ((i, up), f) (fate3 l))
| T_used i t1 t2 d f z l h p : is_req i -> t = t1 ++ t2 -> Decodes AtClient i (xs t) d -> In (f, z, l, h) (msgs false false 0 (place 0 0 d (heard AtClient i (xs t1)))) -> f <= p < z -> deeds3 t (Used ((i, false), p) i).
Lemma inner3 t d : deeds3 t d -> match d with Passed _ _ _ | Behalf _ _ | Own_ask _ => False | _ => True end.
Proof. intros []; exact I. Qed.

Definition Cuts_alike (t : list cev) : Prop := forall up i m m', In m (cuts 0 (said (wr up) i (xs t))) -> In m' (cuts 0 (heard (rdr up) i (xs t))) -> Nat.max (fst m) (fst m') < Nat.min (snd m) (snd m') -> m = m'.
Definition Covered (t : list cev) : Prop := forall up i a z v p, deeds3 t (Got (i, up) a z v) -> a <= p < z -> exists m, In m (msgs up false 0 (full3 t up i)) /\ fst (fst (fst m)) <= p < snd (fst (fst m)).

Lemma below_refl l : Below l l.
Proof. induction l as [|[[a z] p] l IH]; constructor; auto. Qed.
Lemma flags3 up l b k f z la h : Sorted3 b l -> nth_error (msgs up false 0 l) k = Some (f, z, la, h) -> h = negb la.
Proof.
  intros S N. destruct (msgs_up up false false 0 0 _ _ b _ _ _ _ _ (le_n 0) (below_refl l) S (fun Q : false = true => False_ind _ (Bool.diff_false_true Q)) N) as (z' & h' & _ & _ & _ & A & B). destruct la; auto.
Qed.
(** The end of a half does not change where its messages are. *)
Lemma ended3 up l : forall k f z la h, nth_error (msgs up true 0 l) k = Some (f, z, la, h) -> h = true /\ nth_error (msgs up false 0 l) k = Some (f, z, la, negb la).
Proof.
  destruct up; cbn [msgs].
  - destruct l as [|[[a z0] p] l]; intros [|k] f z la h N; try discriminate N; [|destruct k; discriminate N]. injection N as <- <- <- <-. auto.
  - induction l as [|[[a z0] p] l IH]; intros k f z la h N; [destruct k; discriminate N|]. destruct p as [[fs|]|b]; cbn [spans3] in *; [destruct (HFXH2Front.interim_fields fs)| |].
    + destruct k as [|k]; [injection N as <- <- <- <-; auto|]. exact (IH _ _ _ _ _ N).
    + destruct k as [|k]; [injection N as <- <- <- <-; auto|destruct k; discriminate N].
    + destruct k; discriminate N.
    + destruct k as [|k]; [injection N as <- <- <- <-; auto|destruct k; discriminate N].
Qed.
Lemma ended3' up l k f z h : nth_error (msgs up false 0 l) k = Some (f, z, true, h) -> nth_error (msgs up true 0 l) k = Some (f, z, true, true).
Proof. intros N. pose proof (msgs_end _ _ true 0 _ _ _ _ _ N) as Q. now rewrite Nat.add_0_r in Q. Qed.

Section Real.
Variables (t : list cev) (s : ist).
Hypothesis R : CRun t s.
Hypothesis No : ~ Desync (deeds3 t).
Hypothesis Cu : Cuts_alike t.
Hypothesis Co : Covered t.
Local Abbreviation full up i := (full3 t up i).
Local Abbreviation nth_msg up i k := (nth_error (msgs up false 0 (full up i)) k).
Lemma no_msg3 : ~ D_message (deeds3 t). Proof. intros D. apply No. now left. Qed.
Lemma full_sorted up i : Sorted3 0 (full up i). Proof. apply place_sorted. Qed.
(** A message put and one taken that share an octet. *)
Lemma put_got up i k f z l h a z' v l' : is_req i -> nth_msg up i k = Some (f, z, l, h) -> deeds3 t (Got (i, up) a z' v) -> deeds3 t (Then_ true ((i, up), a) (fate3 l')) -> Nat.max f a < Nat.min z z' ->
  a = f /\ l' = l /\ (h = true -> z' <= z) /\ (v = true -> z <= z').
Proof.
  intros Rq N G Th M. pose proof (nth_error_In _ _ N) as I. pose proof (T_put _ _ _ _ _ _ _ Rq I) as P.
  assert (E : a = f). { destruct (Nat.lt_trichotomy a f) as [Q|[Q|Q]]; [exfalso|exact Q|exfalso]; apply no_msg3; [eapply DM_across|eapply DM_inside]; eauto; lia. }
  subst a. split; [reflexivity|]. split; [|split].
  - destruct (Bool.bool_dec l' l) as [Q|Q]; [exact Q|exfalso]. apply No. right. right. right. exists ((i, up), f), (fate3 l), (fate3 l'). split; [exact (T_then_w _ _ _ _ _ _ _ Rq I)|]. split; [exact Th|]. destruct l, l'; try congruence; discriminate.
  - intros ->. destruct (Nat.le_gt_cases z' z) as [Q|Q]; [exact Q|exfalso]. apply no_msg3. eapply DM_long; eauto. lia.
  - intros ->. destruct (Nat.le_gt_cases z z') as [Q|Q]; [exact Q|exfalso]. apply no_msg3. eapply DM_short; eauto.
Qed.
Definition By_writer (up : bool) (i : nat) (c : @claim nat line3) : Prop := exists k z h, nth_msg up i k = Some (c_from c, z, c_last c, h) /\ c_to c <= z /\ (c_ext c = Whole -> c_to c = z /\ (c_last c = true -> In (XFin (wr up) i) (xs t))) /\ (c_ext c = Broken -> c_last c = true /\ In (XReset (wr up) i) (xs t) /\ ~ In (XFin (wr up) i) (xs t)).
Definition By_reader (up : bool) (i : nat) (c : @claim nat line3) : Prop := c_ext c <> Broken /\ (Some_unit c -> deeds3 t (Got (i, up) (c_from c) (c_to c) (match c_ext c with Whole => true | _ => false end)) /\ deeds3 t (Then_ true ((i, up), c_from c) (fate3 (c_last c)))).
Definition Read_cut (c : @claim nat line3) : Prop := exists up i m, c = cut3 i up m /\ (In m (cuts 0 (said (wr up) i (xs t))) \/ In m (cuts 0 (heard (rdr up) i (xs t)))).
Lemma claims3 c : Conn3 t (Says c) -> (exists up i, is_req i /\ c_who c = Some i /\ c_line c = inl (i, up) /\ (By_writer up i c \/ By_reader up i c)) \/ Read_cut c.
Proof.
  assert (Up : forall up i v m, is_req i -> Below v (full up i) -> In m (msgs up false 0 v) -> By_writer up i (claim3 i up m)).
  { intros up i v m Rq B I. destruct m as [[[f z] l] h]. apply In_nth_error in I as (k & N). destruct (msgs_up up false false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) B (full_sorted up i) (fun Q : false = true => False_ind _ (Bool.diff_false_true Q)) N) as (z' & h' & N' & Le & Wh & Lt & _). exists k, z', h'. cbn. split; [exact N'|]. split; [exact Le|]. split.
    - intros Q. destruct h; [|discriminate Q]. split; [auto|]. intros La. discriminate (Lt La).
    - destruct h; discriminate. }
  intros H. inversion H as [up i t1 t2 m Rq E I|up i t1 t2 m Rq E I|up i t1 t2 f z Rq E Nf I|up i t1 t2 d m Rq E D I|up i t1 t2 d m Rq E D I| |up i m I|up i m I]; subst c.
  - left. exists up, i. split; [exact Rq|]. split; [now destruct m as [[[? ?] ?] ?]|]. split; [now destruct m as [[[? ?] ?] ?]|]. left. exact (Up _ _ _ _ Rq (said_part t up i _ _ E) I).
  - left. exists up, i. split; [exact Rq|]. split; [now destruct m as [[[? ?] ?] ?]|]. split; [now destruct m as [[[? ?] ?] ?]|]. left. unfold wrote3 in I. assert (Fa : said (wr up) i (xs t1) = said (wr up) i (xs t)) by (pose proof (crun_x _ _ R) as X; rewrite E, xs_app in *; cbn [xs flat_map app] in *; symmetry; exact (closed_after_fin _ _ _ _ _ X)). rewrite Fa in I. change (In m (msgs up true 0 (full up i))) in I. destruct m as [[[f z] l] h]. apply In_nth_error in I as (k & N).
    destruct (ended3 _ _ _ _ _ _ _ N) as [-> N']. exists k, z, (negb l). cbn. split; [exact N'|]. split; [lia|]. split; [|discriminate]. intros _. split; [reflexivity|]. intros _. rewrite E, xs_app. apply in_or_app. right. now left.
  - left. exists up, i. split; [exact Rq|]. split; [reflexivity|]. split; [reflexivity|]. left. pose proof (crun_x _ _ R) as X. destruct (Up _ _ _ _ Rq (said_part t up i _ _ E) I) as (k & z' & h' & N & Le & _). exists k, z', h'. cbn in *. split; [exact N|]. split; [exact Le|]. split; [discriminate|]. intros _. split; [reflexivity|]. split; [rewrite E, xs_app; apply in_or_app; right; now left|].
    intros J. rewrite E, xs_app in J. apply in_app_or in J as [J|J]; [exact (Nf J)|]. change (In (XFin (wr up) i) (XReset (wr up) i :: xs t2)) in J. destruct J as [J|J]; [discriminate J|]. apply in_split in J as (a & b & J). rewrite E, xs_app in X. cbn [xs flat_map app] in X. fold (xs t2) in X. rewrite J in X.
    replace (xs t1 ++ XReset (wr up) i :: a ++ XFin (wr up) i :: b) with (((xs t1 ++ XReset (wr up) i :: a) ++ [XFin (wr up) i]) ++ b) in X by (rewrite <- !app_assoc; reflexivity). destruct (xrun_prefix _ _ _ X) as (s1 & X1). destruct (xrun_last _ _ _ X1) as (s2 & X2 & S).
    pose proof (proj2 (flags_run _ _ X2 (wr up) i) ltac:(apply in_or_app; right; now left)) as F. inversion S; subst. congruence.
  - left. exists up, i. split; [exact Rq|]. destruct m as [[[f z] l] h]. split; [reflexivity|]. split; [reflexivity|]. right. cbn. split; [destruct h; discriminate|]. unfold Some_unit. cbn. intros U. split; [|exact (T_then_r _ _ _ _ _ _ _ _ _ _ Rq E D I U)]. pose proof (T_got _ _ _ _ _ _ _ _ _ _ Rq E D I U) as G. destruct h; exact G.
  - left. exists up, i. split; [exact Rq|]. destruct m as [[[f z] l] h]. split; [reflexivity|]. split; [reflexivity|]. right. cbn. split; [destruct h; discriminate|]. unfold Some_unit. cbn. intros U. pose proof (T_done _ _ _ _ _ _ _ _ _ _ Rq E D I U) as G. split; [destruct h; exact G|].
    apply In_nth_error in I as (k & N). destruct (ended3 _ _ _ _ _ _ _ N) as [_ N']. exact (T_then_r _ up i t1 _ d f z l _ Rq E D (nth_error_In _ _ N') U).
  - right. exists up, i, m. auto.
  - right. exists up, i, m. auto.
Qed.
(** Each claim is one about a message that was put. *)
Lemma about3 up i c p : is_req i -> By_writer up i c \/ By_reader up i c -> c_from c <= p < c_to c -> exists k z h, nth_msg up i k = Some (c_from c, z, c_last c, h) /\ p < z.
Proof.
  intros Rq [(k & z & h & N & Le & _)|(_ & G)] Lp; [exists k, z, h; split; [exact N|lia]|]. destruct (G ltac:(unfold Some_unit; lia)) as [G1 G2]. destruct (Co _ _ _ _ _ _ G1 Lp) as ([[[f z] l] h] & I & Lz). cbn in Lz. apply In_nth_error in I as (k & N).
  destruct (put_got _ _ _ _ _ _ _ _ _ _ _ Rq N G1 G2 ltac:(lia)) as (<- & <- & _). exists k, z, h. split; [exact N|lia].
Qed.
Theorem no_desync_core3 : Core (Conn3 t).
Proof.
  assert (One : forall up i k k' f z l h f' z' l' h', nth_msg up i k = Some (f, z, l, h) -> nth_msg up i k' = Some (f', z', l', h') -> (Nat.max f f' < Nat.min z z' -> k = k') /\ (l = true -> f' <= f)) by (intros; eapply msgs_one; [apply full_sorted|eassumption|eassumption]).
  constructor.
  - intros c d Hc Hd [ML M]. destruct (claims3 _ Hc) as [(up & i & Rq & Wc & Lc & Kc)|(up & i & m & -> & Ic)]; destruct (claims3 _ Hd) as [(up' & i' & Rq' & Wd & Ld & Kd)|(up' & i' & m' & -> & Id)]; try (rewrite ?Lc, ?Ld in ML; discriminate ML).
    + rewrite Lc, Ld in ML. injection ML as <- <-. pose (p := Nat.max (c_from c) (c_from d)). destruct (about3 _ _ _ p Rq Kc ltac:(lia)) as (k & z & h & N & Lz). destruct (about3 _ _ _ p Rq Kd ltac:(lia)) as (k' & z' & h' & N' & Lz').
      destruct (One _ _ _ _ _ _ _ _ _ _ _ _ N N') as [K _]. specialize (K ltac:(lia)). subst k'. pose proof N' as N0. rewrite N in N0. injection N0 as Ef <- El <-. unfold Agree. split; [intros x y; rewrite Wc, Wd; congruence|]. split; [exact Ef|]. split; [exact El|].
      assert (W : forall a b, (By_writer up i a \/ By_reader up i a) -> (By_writer up i b \/ By_reader up i b) -> c_from a = c_from c -> c_from b = c_from c -> c_last a = c_last c -> c_last b = c_last c -> Some_unit a -> Some_unit b -> Within a b).
      { assert (Fz : c_from c < z) by lia. clear - R No Cu Co Rq N One Fz. intros a b Ka Kb Fa Fb La Lb Ua Ub Q. unfold Some_unit in *.
        assert (Far : c_to b <= z). { destruct (about3 _ _ _ (c_to b - 1) Rq Kb ltac:(lia)) as (k1 & z1 & h1 & N1 & L1). rewrite Fb in N1. destruct (One _ _ _ _ _ _ _ _ _ _ _ _ N1 N) as [K _]. specialize (K ltac:(lia)). subst k1. rewrite N in N1. injection N1 as <- _ _. lia. }
        assert (All : c_to a = z /\ (c_last c = true -> ~ (In (XReset (wr up) i) (xs t) /\ ~ In (XFin (wr up) i) (xs t)))).
        { destruct Ka as [(k1 & z1 & h1 & N1 & Le1 & Wh & _)|(_ & G)].
          - rewrite Fa in N1. destruct (Wh Q) as [E1 E2]. destruct (One _ _ _ _ _ _ _ _ _ _ _ _ N1 N) as [K _]. specialize (K ltac:(lia)). subst k1. rewrite N in N1. injection N1 as <- _ _. split; [exact E1|]. intros Lc [_ Nf]. apply Nf, E2. congruence.
          - assert (Ka' : By_writer up i a \/ By_reader up i a) by (right; split; [rewrite Q; discriminate|exact G]). destruct (G Ua) as [G1 G2]. rewrite Q in G1. rewrite Fa in G1, G2. destruct (put_got _ _ _ _ _ _ _ _ _ _ _ Rq N G1 G2 ltac:(lia)) as (_ & _ & A1 & A2). split.
            + assert (Fr : c_to a <= z). { destruct (about3 _ _ _ (c_to a - 1) Rq Ka' ltac:(lia)) as (k1 & z1 & h1 & N1 & L1). rewrite Fa in N1. destruct (One _ _ _ _ _ _ _ _ _ _ _ _ N1 N) as [K _]. specialize (K ltac:(lia)). subst k1. rewrite N in N1. injection N1 as <- _ _. lia. }
              specialize (A2 eq_refl). lia.
            + intros Lc [Rs Nf]. pose proof (flags3 _ _ _ _ _ _ _ _ (full_sorted up i) N) as Fh. rewrite Lc in Fh, N. cbn in Fh. subst h. apply no_msg3. exact (DM_cut _ _ _ _ _ (T_cut _ _ _ _ _ Rq Rs Nf (nth_error_In _ _ N)) G1 Fz). }
        destruct All as [-> Al]. split; [exact Far|]. intros Br. destruct Kb as [(k1 & z1 & h1 & _ & _ & _ & B)|(B & _)]; [|exact (B Br)]. destruct (B Br) as (B1 & B2 & B3). apply Al; [congruence|auto]. }
      split; (apply W; auto; unfold Some_unit; lia).
    + rewrite <- ?Lc in *. injection ML as <- <-. cbn [c_from c_to cut3] in M. assert (m = m') as <-; [|split; [intros; congruence|repeat split; cbn; auto; discriminate]].
      destruct Ic as [Ic|Ic], Id as [Id|Id]; [exact (cuts_one _ _ _ _ Ic Id M)|exact (Cu _ _ _ _ Ic Id M)|symmetry; apply (Cu _ _ _ _ Id Ic); lia|exact (cuts_one _ _ _ _ Ic Id M)].
  - intros m q c d x y A Hc Hd Ec Ed _ _ Wc Wd. apply conn3_answers in A as (i & f & z & l & h & _ & _ & -> & ->). assert (Q : forall c0 j up n x0, Conn3 t (Says c0) -> c_at c0 = (inl (j, up), n) -> c_who c0 = Some x0 -> x0 = j).
    { intros c0 j up n x0 H E W. apply claims3 in H as [(up' & i' & _ & W' & L' & _)|(up' & i' & m' & -> & _)]; [|discriminate E]. unfold c_at in E. rewrite L' in E. congruence. }
    rewrite (Q _ _ _ _ _ Hc Ec Wc), (Q _ _ _ _ _ Hd Ed Wd). reflexivity.
  - intros m q r q' _ H. destruct (conn3_plain _ _ _ H).
  - intros m c H. inversion H.
  - intros m r c d H. destruct (conn3_plain _ _ _ H).
  - intros c d x Hc Hd Wc Wd El Uc Ud La. unfold Some_unit in *. destruct (claims3 _ Hc) as [(up & i & Rq & _ & Lc & Kc)|(up & i & m & -> & _)]; [|discriminate La]. destruct (claims3 _ Hd) as [(up' & i' & _ & _ & Ld & Kd)|(up' & i' & m' & -> & _)]; [|rewrite Lc in El; discriminate El].
    rewrite Lc, Ld in El. injection El as <- <-. destruct (about3 _ _ _ (c_from c) Rq Kc ltac:(lia)) as (k & z & h & N & _). destruct (about3 _ _ _ (c_from d) Rq Kd ltac:(lia)) as (k' & z' & h' & N' & _). exact (proj2 (One _ _ _ _ _ _ _ _ _ _ _ _ N N') La).
  - intros m b b' H. inversion H.
Qed.
End Real.

(** ** Frames cut otherwise, and the same message *)
From FvHttp Require Import HFXPairEx HFXH2PairEx TRVia3Ex.
Definition recut : list cev := say_q 0 x61 qa ++ get_q 0 x61 qa ++ [say_h 0; say_d 0; fin_ 0; come 0 10; CX (XRead AtClient 0 (head_t ++ data_t) (UFrame (FHeaders (blk_ok ++ data_t)))); dec_h 0; CEnd AtClient 0; CDone AtClient 0].
Theorem recut_run : CRun recut (state_ recut). Proof. apply goes_. vm_compute. reflexivity. Qed.
Lemma recut_else w i : i <> 0 -> said w i (xs recut) = [] /\ heard w i (xs recut) = [].
Proof. intros N. destruct i as [|i]; [now destruct N|]. destruct w; split; reflexivity. Qed.
Definition far_ (up : bool) : nat := if up then 13 else 10.
Lemma recut_put up i e m : In m (msgs up e 0 (full3 recut up i)) -> i = 0 /\ m = (0, far_ up, true, e).
Proof.
  intros I. unfold full3, wrote3 in I. destruct (Nat.eq_dec i 0) as [->|N]; [|rewrite (proj1 (recut_else _ _ N)) in I; destruct up; destruct I]. split; [reflexivity|]. destruct up; vm_compute in I; destruct I as [<-|[]]; reflexivity.
Qed.
Lemma recut_dec who i d fs : Decodes who i (xs recut) d -> d 0 = Some fs -> i = 0 -> who = AtClient -> fs = fst (fst ans).
Proof. intros D E -> ->. destruct (D _ _ E) as (sc & f & I & _). vm_compute in I. repeat (destruct I as [I|I]; [try discriminate I|]); [|destruct I]. injection I as _ <- _. reflexivity. Qed.
Lemma recut_got up i e t1 t2 d m : recut = t1 ++ t2 -> Decodes (rdr up) i (xs recut) d -> In m (msgs up e 0 (place 0 0 d (heard (rdr up) i (xs t1)))) -> i = 0 /\ m = (0, far_ up, true, e).
Proof.
  intros E D I. pose proof (heard_app (rdr up) i (xs t1) (xs t2)) as H. rewrite <- xs_app, <- E in H.
  destruct (Nat.eq_dec i 0) as [->|N]; [split; [reflexivity|]|rewrite (proj2 (recut_else _ _ N)) in H; symmetry in H; apply app_eq_nil in H as [H _]; rewrite H in I; destruct up; destruct I].
  assert (X : exists x, heard (rdr up) 0 (xs recut) = [x] /\ len (fst x) = far_ up /\ exists b, snd x = UFrame (FHeaders b)) by (destruct up; (eexists; split; [vm_compute; reflexivity|]); (split; [reflexivity|eexists; reflexivity])). destruct X as ([txt u] & X & Lx & b & Eu). cbn in Lx, Eu. subst u. rewrite X in H.
  destruct (heard (rdr up) 0 (xs t1)) as [|y l]; [destruct up; destruct I|]. injection H as <- H. symmetry in H. apply app_eq_nil in H as [-> _]. cbn [place] in I. rewrite Lx in I. destruct up; cbn [msgs spans3 stop far_ Nat.add] in I; [destruct I as [<-|[]]; reflexivity|].
  destruct (d 0) as [fs|] eqn:Df; [|destruct I]. rewrite (recut_dec _ _ _ _ D Df eq_refl eq_refl) in I. vm_compute in I. destruct I as [<-|[]]; reflexivity.
Qed.
Lemma recut_asked i : ~ Unasked_on recut i.
Proof.
  intros (t1 & txt & u & fs & t2 & E & _ & H). assert (Q : i = 0 -> False).
  { intros ->. unfold recut, say_q, get_q, say_h, say_d, fin_, come, dec_h in E. cbn [app] in E. do 7 (destruct t1 as [|? t1]; [discriminate E|injection E as <- E]). specialize (H _ (or_introl eq_refl)). discriminate H. }
  apply Q. assert (I : In (txt, u) (said AtServer i (xs recut))) by (rewrite E, xs_app; unfold said; rewrite flat_map_app; apply in_or_app; right; cbn; rewrite Nat.eqb_refl; now left). destruct (Nat.eq_dec i 0) as [Z|Z]; [exact Z|]. rewrite (proj1 (recut_else _ _ Z)) in I. destruct I.
Qed.
(** Whose a response is, is settled by its stream. *)
Lemma by_stream t : ~ D_consumption (deeds3 t) /\ (D_attribution (deeds3 t) -> exists i, Unasked_on t i).
Proof.
  split.
  - intros (l & a & z & e & p & q & n & n' & _ & _ & M & A & U & N). inversion M; subst. inversion A; subst. inversion U; subst. now apply N.
  - intros [m q n n' M A U N|l a z e p n _ _ M _|m r q q' q0 P|m r q q' P|m r q P]; try (exfalso; inversion P; fail).
    + exfalso. inversion M; subst. inversion A; subst. inversion U; subst. now apply N.
    + inversion M; subst. eauto.
Qed.
Theorem recut_fine : ~ Desync (deeds3 recut).
Proof.
  assert (P : forall l a z e, deeds3 recut (Put l a z e) -> a = 0 /\ z = far_ (snd l) /\ e <> Cut).
  { intros l a z e H. inversion H as [up i f z0 la h _ I|up i f z0 la h _ _ I|up i f z0 _ Rs _ I| | | | | | | |]; subst; cbn [snd]; [| |exfalso; vm_compute in Rs; repeat (destruct Rs as [Rs|Rs]; [discriminate Rs|]); exact Rs];
      apply recut_put in I as (_ & I); injection I as -> -> _ ->; repeat split; discriminate. }
  assert (G : forall l a z v, deeds3 recut (Got l a z v) -> a = 0 /\ z = far_ (snd l)).
  { intros l a z v H. inversion H as [| | | | | | |up i t1 t2 d f z0 la h _ E D I _|up i t1 t2 d f z0 la h _ E D I _| |]; subst; cbn [snd]; apply (recut_got _ _ _ _ _ _ _ E D) in I as (_ & I); injection I as -> -> _ _; auto. }
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v H H'|l a z e a' z' v H H' ? ?|l a z e z' H H' ?|l a z z' v H H' ?|l a z z' H H' ?]; apply P in H as (? & ? & Nc); apply G in H' as (? & ?); subst; try lia. now apply Nc.
  - exact (proj1 (by_stream recut) D).
  - destruct (proj2 (by_stream recut) D) as (i & U). exact (recut_asked i U).
  - destruct D as (m & x & y & A & B & N). inversion A as [| | |up i f z la h _ I| | | | | | |]; subst. inversion B as [| | | | | | | | |up' i' t1 t2 d f' z' la' h' _ E D I' _|]; subst. apply recut_put in I as (_ & I). apply (recut_got _ _ _ _ _ _ _ E D) in I' as (_ & I'). injection I as _ _ -> _. injection I' as _ _ -> _. now apply N.
Qed.
Theorem cuts_needed : CRun recut (state_ recut) /\ ~ Core (Conn3 recut) /\ ~ Desync (deeds3 recut) /\ ~ Cuts_alike recut /\ deeds3 recut (Put (0, false) 0 10 Over) /\ deeds3 recut (Got (0, false) 0 10 true).
Proof.
  split; [exact recut_run|]. split; [refine (cut3_out recut false 0 0 5 0 10 _ _ _ _); [vm_compute; now left|vm_compute; now left|cbn; lia|discriminate]|]. split; [exact recut_fine|]. split; [|split].
  - intros C. discriminate (C false 0 (0, 5) (0, 10) ltac:(vm_compute; now left) ltac:(vm_compute; now left) ltac:(cbn; lia)).
  - refine (T_fin recut false 0 0 10 true true _ _ _); [reflexivity|vm_compute; tauto|vm_compute; now left].
  - refine (T_done recut false 0 (removelast recut) [] (fun j => match j with 0 => Some (fst (fst ans)) | _ => None end) 0 10 true true _ _ _ _ _); [reflexivity|reflexivity| |vm_compute; now left|lia].
    intros [|j] fs E; [injection E as <-|discriminate E]. exists (sec_ 0 blk_ok), None. split; [vm_compute; tauto|reflexivity].
Qed.

(** ** A response that was there before its request *)
(** The server writes its response on the stream first; the client then
    writes the request there, and reads that response as its answer.  Both
    ends read what was sent, and nothing is claimed too soon. *)
Definition ahead1 : list cev := [say_h 0; say_d 0; fin_ 0] ++ say_q 0 x61 qa ++ get_q 0 x61 qa ++ [come 0 10; get_h 0; dec_h 0; get_d 0; CEnd AtClient 0; CDone AtClient 0].
Theorem ahead1_missed : CRun ahead1 (state_ ahead1) /\ (forall w, Sound3 w (xs ahead1)) /\ Prompted ahead1 /\ Core (Conn3 ahead1) /\ Unasked_on ahead1 0 /\ D_attribution (deeds3 ahead1).
Proof.
  assert (R : CRun ahead1 (state_ ahead1)) by (apply goes_; vm_compute; reflexivity). assert (S : forall w, Sound3 w (xs ahead1)) by (intros []; sound3). assert (P : Prompted ahead1) by (apply promptb_right; vm_compute; reflexivity).
  assert (U : Unasked_on ahead1 0) by (exists [], head_t, (UFrame (FHeaders blk_ok)), (Some (fst (fst ans))), (tl ahead1); split; [reflexivity|]; split; [reflexivity|intros x []]).
  split; [exact R|]. split; [exact S|]. split; [exact P|]. split; [exact (conn3_core _ _ R S P)|]. split; [exact U|].
  apply (DA_none _ (0, false) 0 10 Open_ 0 0); [|lia| |].
  - refine (T_put ahead1 false 0 0 10 true false _ _); [reflexivity|vm_compute; now left].
  - refine (T_unasked ahead1 0 0 10 true false _ _ U); [reflexivity|vm_compute; now left].
  - refine (T_used ahead1 0 ahead1 [] (fun j => match j with 0 => Some (fst (fst ans)) | _ => None end) 0 10 true false 0 _ _ _ _ _); [reflexivity|symmetry; apply app_nil_r| |vm_compute; now left|lia].
    intros [|j] fs E; [injection E as <-|discriminate E]. exists (sec_ 0 blk_ok), None. split; [vm_compute; tauto|reflexivity].
Qed.
