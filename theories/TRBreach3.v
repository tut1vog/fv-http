(** * SD-2.0-X, SD2-F52 and SD2-F53: a violation over HTTP/3, and what its
      equivalence with desync rests on

    [TRExact3.exact3] has three premises.  Here the desync is given from the
    breach ([TRBreach]), and each premise is looked at by itself.

    - [breach3_by]: from a breach a desync, if a reader that contradicts
      itself is one that a desync can be given for ([Self_]).  Only claims
      of one reader against each other need it; whatever is between the two
      ends needs nothing;
    - [self_way]: [One_way] and [Done_then] give that, since such a reader
      never contradicts itself;
    - [self_put]: so does [Put_there], which says nothing of how a reader
      decodes or when it stops: what it takes for a message begins in one
      that was put, and is not longer.  So neither of the two premises is
      needed there;
    - [desync3_breach]: from a desync a breach, where no frame is empty. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Life HSH3Dom HSH3Inst TRCommon TRConn3 TRDesync TRDesyncThree TRExact3 TRBreach.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Claim3 := (@Claim nat line3).

Section Run3.
Variables (t : list cev) (s : ist).
Hypothesis R : CRun t s.
Local Abbreviation Facts := (Conn3 t).
Local Abbreviation Deeds := (deeds3 t).
Local Abbreviation put_ up i := (msgs up false 0 (full3 t up i)).
(** What a reader took, with what it did by that. *)
Definition Reads_ (up : bool) (i : nat) (c : @claim nat line3) : Prop := is_req i /\ c_line c = (i, up) /\ c_who c = who3 up true i /\ c_ext c <> Broken /\
  (Some_unit c -> Deeds (Got (i, up) (c_from c) (c_to c) (match c_ext c with Whole => true | _ => false end)) /\ Deeds (Then_ true ((i, up), c_from c) (fate3 (c_last c)))).
Definition Writes_ (up : bool) (i : nat) (c : @claim nat line3) : Prop := is_req i /\ c_line c = (i, up) /\ c_who c = who3 up false i /\ Wrote_ t up i c.
Lemma says_by c : Facts (Says c) -> exists up i, Writes_ up i c \/ Reads_ up i c.
Proof.
  intros H. inversion H as [up i t1 t2 m Rq E I|up i t1 t2 m Rq E I|up i t1 t2 f z Rq E Nf I|up i t1 t2 d m Rq E D I|up i t1 t2 d m Rq E D I| |]; subst c; exists up, i; try destruct m as [[[f z] l] h].
  - left. split; [exact Rq|]. split; [reflexivity|]. split; [reflexivity|]. apply In_nth_error in I as (k & N). destruct (msgs_up up false false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) (said_low t up i t1 t2 E) (place_sorted _ _ _ _) no_ N) as (z' & h' & N' & Le & Wh & Lt & _). exists k, z', h'. cbn. split; [exact N'|]. split; [exact Le|].
    split; [|destruct h; discriminate]. intros Q. destruct h; [|discriminate Q]. split; [auto|]. intros La. discriminate (Lt La).
  - left. split; [exact Rq|]. split; [reflexivity|]. split; [reflexivity|]. destruct (fin_said _ _ R _ _ _ _ E) as [Ef If]. rewrite Ef in I. apply In_nth_error in I as (k & N). destruct (ended3 _ _ _ _ _ _ _ N) as [-> N']. exists k, z, (negb l). cbn. split; [exact N'|]. split; [lia|]. split; [auto|discriminate].
  - left. split; [exact Rq|]. split; [reflexivity|]. split; [reflexivity|]. apply In_nth_error in I as (k & N). destruct (msgs_up up false false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) (said_low t up i t1 _ E) (place_sorted _ _ _ _) no_ N) as (z' & h' & N' & Le & _). exists k, z', h'. cbn. split; [exact N'|]. split; [exact Le|]. split; [discriminate|]. intros _. split; [reflexivity|]. exact (nofin _ _ R _ _ _ _ E Nf).
  - right. split; [exact Rq|]. split; [reflexivity|]. split; [reflexivity|]. split; [cbn; destruct h; discriminate|]. unfold Some_unit. cbn. intros U. split; [|exact (T_then_r _ _ _ _ _ _ _ _ _ _ Rq E D I U)]. pose proof (T_got _ _ _ _ _ _ _ _ _ _ Rq E D I U) as G. destruct h; exact G.
  - right. split; [exact Rq|]. split; [reflexivity|]. split; [reflexivity|]. split; [cbn; destruct h; discriminate|]. apply In_nth_error in I as I'. destruct I' as (k & N). unfold Some_unit. cbn. intros U. pose proof (T_done _ _ _ _ _ _ _ _ _ _ Rq E D I U) as G. split; [destruct h; exact G|]. destruct (ended3 _ _ _ _ _ _ _ N) as [_ N']. exact (T_then_r _ up i t1 _ d f z l _ Rq E D (nth_error_In _ _ N') U).
Qed.
(** A message put and one taken that share an octet, or the desync. *)
Lemma put_or up i k f z l h a z' v l' : is_req i -> nth_error (put_ up i) k = Some (f, z, l, h) -> Deeds (Got (i, up) a z' v) -> Deeds (Then_ true ((i, up), a) (fate3 l')) -> Nat.max f a < Nat.min z z' ->
  (a = f /\ l' = l /\ (h = true -> z' <= z) /\ (v = true -> z <= z')) \/ Desync Deeds.
Proof.
  intros Rq N G Th M. pose proof (nth_error_In _ _ N) as I. pose proof (T_put _ _ _ _ _ _ _ Rq I) as P.
  destruct (Nat.lt_trichotomy a f) as [Q|[Q|Q]]; [right; left; refine (DM_across _ _ _ _ _ _ _ _ P G _ _); lia| |right; left; refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia]. subst a.
  destruct (Bool.bool_dec l' l) as [->|Q].
  2: { right. right. right. right. exists ((i, up), f), (fate3 l), (fate3 l'). split; [exact (T_then_w _ _ _ _ _ _ _ Rq I)|]. split; [exact Th|]. destruct l, l'; try congruence; discriminate. }
  destruct h, v.
  - destruct (Nat.lt_trichotomy z z') as [Q|[Q|Q]]; [right; left; refine (DM_long _ _ _ _ _ _ P G _); lia|left; repeat split; auto; lia|right; left; exact (DM_short _ _ _ _ _ _ P G Q)].
  - destruct (Nat.le_gt_cases z' z) as [Q|Q]; [left; repeat split; auto; discriminate|right; left; refine (DM_long _ _ _ _ _ _ P G _); lia].
  - destruct (Nat.le_gt_cases z z') as [Q|Q]; [left; repeat split; auto; discriminate|right; left; exact (DM_short _ _ _ _ _ _ P G Q)].
  - left. repeat split; auto; discriminate.
Qed.
Lemma wr_or up i c d : Writes_ up i c -> Reads_ up i d -> Nat.max (c_from c) (c_from d) < Nat.min (c_to c) (c_to d) -> (c_from c = c_from d /\ c_last c = c_last d /\ Within c d /\ Within d c) \/ Desync Deeds.
Proof.
  intros (Rq & _ & _ & k & z & h & N & Le & Wh & Br) (_ & _ & _ & Nb & G) M. destruct (G ltac:(unfold Some_unit; lia)) as [G1 G2]. destruct (put_or _ _ _ _ _ _ _ _ _ _ _ Rq N G1 G2 ltac:(lia)) as [(E1 & E2 & A1 & A2)|D]; [|now right]. rewrite E1 in G1.
  assert (W1 : Within c d \/ Desync Deeds).
  { unfold Within. destruct (ext_dec (c_ext c) Whole) as [Q|Q]; [|left; intros X; now destruct Q]. destruct (Wh Q) as [Ez If]. destruct (c_last c) eqn:La.
    - pose proof (T_fin _ _ _ _ _ _ _ Rq (If eq_refl) (nth_error_In _ _ (ended3' _ _ _ _ _ _ N))) as P. destruct (Nat.le_gt_cases (c_to d) z) as [X|X]; [left; intros _; split; [lia|exact Nb]|right; left; refine (DM_long _ _ _ _ _ _ P G1 _); lia].
    - pose proof (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N) as Fh. subst h. left. intros _. specialize (A1 eq_refl). split; [lia|exact Nb]. }
  assert (W2 : Within d c \/ Desync Deeds).
  { unfold Within. destruct (ext_dec (c_ext d) Whole) as [Q|Q]; [|left; intros X; now destruct Q]. rewrite Q in *. specialize (A2 eq_refl). destruct (ext_dec (c_ext c) Broken) as [B|B]; [right|left; intros _; split; [lia|exact B]]. destruct (Br B) as (La & Rs & Nf). rewrite La in N. pose proof (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N) as Fh. cbn in Fh. subst h. left. refine (DM_cut _ _ _ _ _ (T_cut _ _ _ _ _ Rq Rs Nf (nth_error_In _ _ N)) G1 _). lia. }
  destruct W1 as [W1|D]; [|now right]. destruct W2 as [W2|D]; [|now right]. left. repeat split; auto; try apply W1; try apply W2; auto.
Qed.

(** What is between the two ends needs nothing more.  A reader against
    itself is put aside. *)
Definition Self_ : Prop := forall up i c d, Facts (Says c) -> Facts (Says d) -> Reads_ up i c -> Reads_ up i d -> (Meet c d /\ Differ c d \/ up = false /\ c_last c = true /\ Some_unit c /\ Some_unit d /\ c_from c < c_from d) -> Desync Deeds.
Definition Put_some : Prop := forall i f z l h, is_req i -> In (f, z, l, h) (put_ false i) -> f < z.
Lemma who_line c x : Facts (Says c) -> c_who c = Some x -> x = fst (c_line c).
Proof. intros H W. destruct (says_by _ H) as (up & i & [(_ & L & K & _)|(_ & L & K & _)]); rewrite L; rewrite K in W; unfold who3 in W; destruct (Bool.eqb up _); cbn; congruence. Qed.
Theorem breach3_by : Self_ -> (forall i f c, is_req i -> Unasked_at t i f -> (exists z l h, In (f, z, l, h) (put_ false i)) -> Facts (Says c) -> Reads_ false i c -> c_who c <> None -> c_from c = f -> Some_unit c -> Desync Deeds) -> Breach Facts -> Desync Deeds.
Proof.
  intros Se Sy [c d A B M D|c d x y A Pc Pd Sc Sd X Y N|m q r A Re _|m q r q' A Re _ _|m q r q' q0 A Re _ _ _|c x St Pc Sc X|c d x Pc Pd X Y Li Sc Sd La Fr|m b b' A B N]; try (destruct (conn3_plain _ _ _ Re)); try (inversion A; fail).
  - destruct (says_by _ A) as (up & i & Kc), (says_by _ B) as (up' & i' & Kd). assert (E : up' = up /\ i' = i). { destruct M as [El _]. destruct Kc as [(_ & Lc & _)|(_ & Lc & _)], Kd as [(_ & Ld & _)|(_ & Ld & _)]; rewrite Lc, Ld in El; now injection El as -> ->. } destruct E as [-> ->].
    destruct Kc as [Kc|Kc], Kd as [Kd|Kd].
    + exfalso. apply (differ_not _ _ D). split; [intros x y X Y; rewrite (who_line _ _ A X), (who_line _ _ B Y); now rewrite (proj1 M)|]. destruct M as [_ M]. destruct Kc as (_ & _ & _ & k & z & h & N & Le & Wh & Br), Kd as (_ & _ & _ & k' & z' & h' & N' & Le' & Wh' & Br'). destruct (one_msg _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N' ltac:(lia)) as (E1 & <- & E3).
      split; [exact E1|]. split; [exact E3|]. split; intros Q; [destruct (Wh Q) as [E If]|destruct (Wh' Q) as [E If]]; (split; [lia|]); intros Bk; [destruct (Br' Bk) as (La & _ & Nf)|destruct (Br Bk) as (La & _ & Nf)]; apply Nf, If; congruence.
    + destruct (wr_or _ _ _ _ Kc Kd (proj2 M)) as [(E1 & E2 & E3 & E4)|Q]; [exfalso|exact Q]. apply (differ_not _ _ D). split; [intros x y X Y; rewrite (who_line _ _ A X), (who_line _ _ B Y); now rewrite (proj1 M)|auto].
    + destruct (wr_or _ _ _ _ Kd Kc ltac:(destruct M; lia)) as [(E1 & E2 & E3 & E4)|Q]; [exfalso|exact Q]. apply (differ_not _ _ D). split; [intros x y X Y; rewrite (who_line _ _ A X), (who_line _ _ B Y); now rewrite (proj1 M)|auto].
    + exact (Se _ _ _ _ A B Kc Kd (or_introl (conj M D))).
  - exfalso. apply conn3_answers in A as (i & f & z & l & h & _ & _ & Ec & Ed & _). apply N. rewrite (who_line _ _ Pc X), (who_line _ _ Pd Y). unfold c_at in *. injection Ec as -> _. injection Ed as -> _. reflexivity.
  - apply conn3_stray in St as (i & f & z & l & h & Rq & I & Ec & U). unfold c_at in Ec. injection Ec as Ec Ef. destruct (says_by _ Pc) as (up & j & [(_ & L & K & _)|K]).
    + rewrite L in Ec. injection Ec as -> ->. rewrite K in X. discriminate X.
    + pose proof K as (_ & L & _). rewrite L in Ec. injection Ec as -> ->. exact (Sy _ _ _ Rq U ltac:(eauto) Pc K ltac:(congruence) Ef Sc).
  - destruct (says_by _ Pc) as (up & i & Kc), (says_by _ Pd) as (up' & i' & Kd). assert (E : up' = up /\ i' = i). { destruct Kc as [(_ & Lc & _)|(_ & Lc & _)], Kd as [(_ & Ld & _)|(_ & Ld & _)]; rewrite Lc, Ld in Li; now injection Li as -> ->. } destruct E as [-> ->].
    destruct Kc as [Kc|Kc], Kd as [Kd|Kd].
    + exfalso. destruct Kc as (_ & _ & _ & k & z & h & N & _), Kd as (_ & _ & _ & k' & z' & h' & N' & _). rewrite La in N. pose proof (proj2 (msgs_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') eq_refl). lia.
    + exfalso. destruct Kc as (_ & _ & K & _), Kd as (_ & _ & K' & _). rewrite K in X. rewrite K' in Y. unfold who3 in *. destruct up; discriminate.
    + exfalso. destruct Kc as (_ & _ & K & _), Kd as (_ & _ & K' & _). rewrite K in X. rewrite K' in Y. unfold who3 in *. destruct up; discriminate.
    + assert (up = false) as -> by (destruct Kc as (_ & _ & K & _); rewrite K in X; unfold who3 in X; destruct up; [discriminate X|reflexivity]). exact (Se _ _ _ _ Pc Pd Kc Kd (or_intror (conj eq_refl (conj La (conj Sc (conj Sd Fr)))))).
Qed.

(** ** What a reader takes begins in what was put *)
(** It says nothing of a reader's decoding, nor of when it is done.  With
    the message that it begins in, what it takes is not longer. *)
Definition Put_there : Prop := forall up i c, Reads_ up i c -> Some_unit c -> exists k a z l h, nth_error (put_ up i) k = Some (a, z, l, h) /\ a <= c_from c < z /\ (a = c_from c -> l = true -> c_last c = true -> c_to c <= z).
Hypothesis Pt : Put_there.
Lemma met_or up i c : Reads_ up i c -> Some_unit c -> (exists k z h, nth_error (put_ up i) k = Some (c_from c, z, c_last c, h) /\ c_from c < z /\ c_to c <= z /\ (c_ext c = Whole -> z <= c_to c)) \/ Desync Deeds.
Proof.
  intros Rc U. destruct (Pt _ _ _ Rc U) as (k & a & z & l & h & N & L & W). pose proof Rc as (Rq & _ & _ & _ & G). destruct (G U) as [G1 G2]. unfold Some_unit in U.
  destruct (put_or _ _ _ _ _ _ _ _ _ _ _ Rq N G1 G2 ltac:(lia)) as [(E1 & E2 & A1 & A2)|D]; [|now right]. left. subst a l. exists k, z, h. split; [exact N|]. split; [lia|]. split; [|intros Q; rewrite Q in A2; auto]. destruct (c_last c) eqn:La; [exact (W eq_refl eq_refl eq_refl)|]. apply A1. now rewrite (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N).
Qed.
Theorem self_put : Self_.
Proof.
  intros up i c d Pc Pd Rc Rd H. assert (U : Some_unit c /\ Some_unit d) by (unfold Some_unit; destruct H as [((_ & M) & _)|(_ & _ & Uc & Ud & _)]; [lia|auto]). destruct U as [Uc Ud].
  destruct (met_or _ _ _ Rc Uc) as [(k & z & h & N & L & T & W)|D]; [|exact D]. destruct (met_or _ _ _ Rd Ud) as [(k' & z' & h' & N' & L' & T' & W')|D]; [|exact D]. exfalso. destruct H as [(M & D)|(_ & La & _ & _ & Fr)].
  - destruct (one_msg _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N' ltac:(destruct M; lia)) as (E1 & <- & E3). destruct Rc as (_ & Lc & _ & Nb & _), Rd as (_ & Ld & _ & Nb' & _). apply (differ_not _ _ D). split; [intros x y X Y; rewrite (who_line _ _ Pc X), (who_line _ _ Pd Y); now rewrite (proj1 M)|].
    split; [exact E1|]. split; [exact E3|]. split; intros Q; [specialize (W Q)|specialize (W' Q)]; (split; [lia|assumption]).
  - rewrite La in N. pose proof (proj2 (msgs_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') eq_refl). lia.
Qed.
Theorem breach3_there : Breach Facts -> Desync Deeds.
Proof.
  apply (breach3_by self_put). intros i f c Rq U (z0 & l0 & h0 & I0) Pc Rc W <- Uc. destruct (met_or _ _ _ Rc Uc) as [(k & z & h & N & L & _)|D]; [|exact D]. pose proof Rc as (_ & Lc & _).
  right. right. left. refine (DA_none _ _ _ _ _ (c_from c) _ (T_put _ _ _ _ _ _ _ Rq (nth_error_In _ _ N)) _ (T_unasked _ _ _ _ _ _ Rq I0 U) (used_ _ _ _ Pc Lc W Uc (c_from c) _)); unfold Some_unit in Uc; lia.
Qed.
End Run3.

(** ** With the premises of before *)
Section Way.
Variables (t : list cev) (s : ist).
Hypothesis R : CRun t s.
Hypothesis Ff : Full_frames t.
Section Mind.
Hypothesis Ow : One_way t.
Hypothesis Dt : Done_then t.
Lemma read_is up i c : Conn3 t (Says c) -> Reads_ t up i c -> Read_ t up i c.
Proof.
  intros H (_ & L & W & _). destruct (says3 _ _ R Ow Dt _ H) as (up' & i' & _ & L' & K). rewrite L in L'. injection L' as <- <-. destruct K as [[W' _]|[_ K]]; [exfalso|exact K]. rewrite W in W'. unfold who3 in W'. destruct up; discriminate W'.
Qed.
Theorem self_way : Self_ t.
Proof.
  intros up i c d Pc Pd Rc Rd H. exfalso. destruct (read_is _ _ _ Pc Rc) as (Nb & (k & z & h & N & Le & Wh) & _), (read_is _ _ _ Pd Rd) as (Nb' & (k' & z' & h' & N' & Le' & Wh') & _). destruct H as [(M & D)|(-> & La & _ & _ & Fr)].
  - apply (differ_not _ _ D). split; [intros x y X Y; rewrite (who_line _ _ R _ _ Pc X), (who_line _ _ R _ _ Pd Y); now rewrite (proj1 M)|]. destruct (one_msg _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N' ltac:(destruct M; lia)) as (E1 & <- & E3). split; [exact E1|]. split; [exact E3|]. split; intros Q; [pose proof (Wh Q)|pose proof (Wh' Q)]; (split; [lia|assumption]).
  - rewrite La in N. pose proof (proj2 (msgs_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') eq_refl). lia.
Qed.
(** So the last response is the last, whatever [k_line] says, and though a
    reader has empty frames. *)
Theorem life3_way c d x : Conn3 t (Says c) -> Conn3 t (Says d) -> c_who c = Some x -> c_who d = Some x -> c_line c = c_line d -> Some_unit c -> Some_unit d -> c_last c = true -> c_from d <= c_from c.
Proof.
  intros Pc Pd X Y Li Sc Sd La. destruct (Nat.le_gt_cases (c_from d) (c_from c)) as [Q|Fr]; [exact Q|exfalso].
  destruct (says_by _ _ R _ Pc) as (up & i & Kc), (says_by _ _ R _ Pd) as (up' & i' & Kd). assert (E : up' = up /\ i' = i). { destruct Kc as [(_ & Lc & _)|(_ & Lc & _)], Kd as [(_ & Ld & _)|(_ & Ld & _)]; rewrite Lc, Ld in Li; now injection Li as -> ->. } destruct E as [-> ->].
  destruct Kc as [Kc|Kc], Kd as [Kd|Kd].
  - destruct Kc as (_ & _ & _ & k & z & h & N & _), Kd as (_ & _ & _ & k' & z' & h' & N' & _). rewrite La in N. pose proof (proj2 (msgs_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') eq_refl). lia.
  - destruct Kc as (_ & _ & K & _), Kd as (_ & _ & K' & _). rewrite K in X. rewrite K' in Y. unfold who3 in *. destruct up; discriminate.
  - destruct Kc as (_ & _ & K & _), Kd as (_ & _ & K' & _). rewrite K in X. rewrite K' in Y. unfold who3 in *. destruct up; discriminate.
  - destruct (read_is _ _ _ Pc Kc) as (_ & (k & z & h & N & _) & _), (read_is _ _ _ Pd Kd) as (_ & (k' & z' & h' & N' & _) & _). rewrite La in N. pose proof (proj2 (msgs_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') eq_refl). lia.
Qed.
Theorem breach3_way : Breach (Conn3 t) -> Desync (deeds3 t).
Proof.
  apply (breach3_by _ _ R self_way). intros i f c Rq U (z & l & h & I) Pc (_ & Lc & _) W E Uc. pose proof (put_some _ Ff _ _ _ _ _ _ I) as Lz.
  right. right. left. refine (DA_none _ _ _ _ _ f _ (T_put _ _ _ _ _ _ _ Rq I) _ (T_unasked _ _ _ _ _ _ Rq I U) (used_ _ _ _ Pc Lc W Uc f _)); unfold Some_unit in Uc; lia.
Qed.
End Mind.
(** *** From a desync to a breach: what a reader does is no matter here *)
Theorem desync3_breach : Desync (deeds3 t) -> Breach (Conn3 t).
Proof.
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; destruct (put_claim _ _ R _ _ _ _ P) as (w & x & la & P1 & P2 & P3); destruct (got_claim _ _ _ _ _ G) as (L & w' & la' & G1).
    + apply (Br_line _ _ _ P1 G1); [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_from; cbn; lia].
    + apply (Br_line _ _ _ P1 G1); [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_from; cbn; lia].
    + apply (Br_line _ _ _ P1 G1); [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_past_; [reflexivity|cbn [c_from c_to]; lia]].
    + apply (Br_line _ _ _ P1 G1); [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_past; [exact (P2 eq_refl)|cbn [c_from c_to]; lia]].
    + apply (Br_line _ _ _ P1 G1); [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_broken_; [reflexivity|exact (P3 eq_refl)]].
  - destruct (proj1 (by_stream t) D).
  - destruct D as [m q n n' M A U N|l a z e p n P Lp M U|m r q q' q0 P|m r q q' P|m r q P]; try (inversion P; fail).
    + exfalso. inversion M; subst m q. inversion A; subst n. inversion U; subst n'. congruence.
    + destruct (put_claim _ _ R _ _ _ _ P) as (w & x & la & P1 & _ & _). apply unasked_stray in M. apply used_claim in U as (f & z' & x' & la' & -> & Lp' & G1). destruct (Nat.eq_dec f a) as [->|Nf].
      * refine (Br_stray _ (Claim3 (Some n) (n, false) a z' x' la') n M G1 _ eq_refl). unfold Some_unit. cbn. lia.
      * apply (Br_line _ _ _ P1 G1); [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_from; cbn; lia].
  - destruct D as ([l a] & x & y & A & B & N). apply (then_wrote _ Ff) in A as (w & z & e & la & -> & Lz & A). apply then_claim in B as (w' & z' & e' & la' & -> & Lz' & B).
    apply (Br_line _ _ _ A B); [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_last; cbn; congruence].
Qed.
Theorem breach3_exact : One_way t -> Done_then t -> (Breach (Conn3 t) <-> Desync (deeds3 t)).
Proof. intros Ow Dt. split; [exact (breach3_way Ow Dt)|exact desync3_breach]. Qed.
(** Neither of the two is needed where what is read begins in what was put. *)
Theorem breach3_put : Put_there t -> (Breach (Conn3 t) <-> Desync (deeds3 t)).
Proof. intros Pt. split; [exact (breach3_there _ _ R Pt)|exact desync3_breach]. Qed.
Lemma line3_dec (x y : line3) : {x = y} + {x <> y}. Proof. decide equality; [apply Bool.bool_dec|apply Nat.eq_dec]. Defined.
Theorem core3_put : Put_there t -> (Core (Conn3 t) <-> ~ Desync (deeds3 t)).
Proof. intros Pt. rewrite (breach_free _ Nat.eq_dec line3_dec), (breach3_put Pt). reflexivity. Qed.
End Way.
