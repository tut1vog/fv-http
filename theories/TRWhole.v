(** * SD-2.0-V: what is right, what is wrong, and what is not known
      (SD2-F06, SD2-F07, SD2-F08)

    [TRSafe.SafeE] says that nothing is out of step.  It does not say that
    enough is known to be sure of every message.  Here the two are put in
    one interface, for tellings in general and for a whole intermediary.

    - [Settled], [Wrong], [Unknown]: of a telling.  Two of them never hold
      together ([apart3]); [wrong_stays].
    - [tell_serial]: a telling made by [TRPairs.tell] is always written one
      message at a time, whatever the intermediary does.  So
      [tell_known]: [Each] and [Covered] follow from [Consistent] there.
    - [Read_whole]: every response made of one received was made after that
      one was read to its end.  [source_known]: under it, a response that
      has no source is one that the intermediary declares its own.
      [Straight]: the client threw no octet away.
    - [Secure], [Desync], [Unsettled]: the three answers for a whole
      intermediary; [one_of_three], [desync_stays], [secure_back].
    - [place_told]: what the client read [i]'s response from is where the
      telling has it.  [secure_right]: the theorem to use: of each octet
      that the client files, which response it is of, for whom that was
      written, and which request it was asked with. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRFree TRServe TRServeStay TRReader TRStory TRMend TREach QARead QAKeep QAPair QABound TRLine TREnds TRBook TRSafe TRPairs.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Of a telling *)
Section Telling.
Context {B : Type}.
Variable ref : nat -> list B -> option (bool * nat).
Local Abbreviation ev := (@TRServe.ev B).
Definition Settled (t : list ev) : Prop := SafeE ref t /\ Each ref (story_of t) /\ Covered (story_of t).
Definition Wrong (t : list ev) : Prop := ~ SafeE ref t \/ ~ Each ref (story_of t).
Definition Unknown (t : list ev) : Prop := SafeE ref t /\ Each ref (story_of t) /\ ~ Covered (story_of t).
Theorem apart3 t : ~ (Settled t /\ Wrong t) /\ ~ (Settled t /\ Unknown t) /\ ~ (Wrong t /\ Unknown t).
Proof. unfold Settled, Wrong, Unknown. tauto. Qed.
(** Of what is settled, each response that was filed is a message of its
    exchange. *)
Theorem settled_told t : Settled t -> ToldAll ref (story_of t).
Proof. intros (_ & [O E] & C). split; [exact O|]. exact (covered_told ref _ (conj O E) C). Qed.
End Telling.
Theorem wrong_stays {B U} files_ (ref : nat -> list B -> option (bool * nat)) (u0 : U) ustep r cc sc :
  (forall u h, TRServe.URun u0 ustep u h -> forall c, exists b, QARead.Run r cc sc (wire c h) b) ->
  (forall u h, TRServe.URun u0 ustep u h -> forall c, len (asked_on c h) = len (begun (wire c h))) -> (forall v q, r_head r v q -> v_in v <> []) ->
  forall t t' u, Run_ files_ u0 ustep (t ++ t') u -> Read_by t -> Wrong ref t -> Wrong ref (t ++ t').
Proof.
  intros W A H t t' u X T [N|N]; [left; exact (safe_stays files_ ref u0 ustep r cc sc W A H _ _ _ X T N)|right].
  unfold story_of in *. rewrite map_app. now apply each_stays.
Qed.

Section Whole.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Variable own : nat.
Variable ref : nat -> list Init.Byte.byte -> option (bool * nat).
Local Abbreviation PairR := (Pair rd ru cd sd cu su G).
Local Abbreviation ev := (@TRServe.ev Init.Byte.byte).
Local Abbreviation tell := (tell cd sd own).
Local Abbreviation piece := (piece cd sd).
Local Abbreviation wrote := (wrote cd sd).
Local Abbreviation read_of := (read_of cd sd).
Local Abbreviation given := (HFXRun.rinst * HFXProxy.source)%type.

(** ** One message at a time *)
(** The message in the middle of which position [p] is. *)
Fixpoint at_ (l : list given) (p : nat) : option (nat * bool * nat) := match l with [] => None
  | g :: l => if (ri_at (fst g) <? p) && (p <? ends (fst g)) then Some (ri_group (fst g), last_ (ri_rsp (fst g)), ri_at (fst g)) else at_ l p end.
Local Abbreviation insts_ l := (map IRsp (map fst l)).
Local Abbreviation puts_ l := (fold_left writes_on l).
Lemma low_none (l : list given) : forall a p, Tiles a (insts_ l) -> p <= a -> at_ l p = None.
Proof.
  induction l as [|g l IH]; intros a p T L; [reflexivity|]. cbn [map Tiles] in T. destruct T as [T1 T2]. cbn [mi_at] in T1. change (mi_end (IRsp (fst g))) with (ends (fst g)) in T2. cbn [at_]. rewrite (proj2 (Nat.ltb_ge _ _)) by lia. cbn. apply (IH _ _ T2). unfold ends. lia.
Qed.
Lemma low_piece t q (l : list given) : forall a p, Tiles a (insts_ l) -> p <= a -> flat_map (piece t p q) l = flat_map (piece t a q) l.
Proof.
  induction l as [|g l IH]; intros a p T L; [reflexivity|]. cbn [map Tiles] in T. destruct T as [T1 T2]. cbn [mi_at] in T1. change (mi_end (IRsp (fst g))) with (ends (fst g)) in T2. cbn [flat_map].
  rewrite (IH (ends (fst g)) p T2), (IH (ends (fst g)) a T2) by (unfold ends; lia). f_equal. destruct g as [x src]. unfold TRPairs.piece. cbn [fst] in *. now rewrite !Nat.max_r by lia.
Qed.
Lemma high_piece t p q (l : list given) : forall a, Tiles a (insts_ l) -> q <= a -> flat_map (piece t p q) l = [].
Proof.
  induction l as [|g l IH]; intros a T L; [reflexivity|]. cbn [map Tiles] in T. destruct T as [T1 T2]. cbn [mi_at] in T1. change (mi_end (IRsp (fst g))) with (ends (fst g)) in T2. cbn [flat_map].
  rewrite (IH _ T2) by (unfold ends; lia). destruct g as [x src]. unfold TRPairs.piece. cbn [fst] in *. now rewrite (proj2 (Nat.ltb_ge _ _)) by lia.
Qed.
Lemma texts_one (g : given) (l : list given) : len (texts (insts_ (g :: l))) = len (ri_text (fst g)) + len (texts (insts_ l)).
Proof. unfold texts. cbn [map concat mi_text]. apply length_app. Qed.
Lemma go_on t (l : list given) : forall a p q w, Tiles a (insts_ l) -> a <= p -> p <= q -> q <= a + len (texts (insts_ l)) -> w_ok w = true -> w_pos w = p -> w_cur w = at_ l p ->
  w_ok (puts_ (flat_map (piece t p q) l) w) = true /\ w_pos (puts_ (flat_map (piece t p q) l) w) = q /\ w_cur (puts_ (flat_map (piece t p q) l) w) = at_ l q.
Proof.
  induction l as [|g l IH]; intros a p q w T La Lq Lt K P C.
  { cbn in *. repeat split; auto; lia. }
  rewrite texts_one in Lt. cbn [map Tiles] in T. destruct T as [T1 T2]. cbn [mi_at] in T1. change (mi_end (IRsp (fst g))) with (ends (fst g)) in T2. assert (En : ends (fst g) = a + len (ri_text (fst g))) by (unfold ends; lia).
  cbn [flat_map]. rewrite fold_left_app. destruct (Nat.le_gt_cases (ends (fst g)) p) as [Q|Q].
  - (* already past it *)
    assert (E : piece t p q g = []) by (destruct g as [x src]; unfold TRPairs.piece; cbn [fst] in *; rewrite (proj2 (Nat.ltb_ge _ _)) by lia; reflexivity). rewrite E. cbn [fold_left at_] in *.
    rewrite (proj2 (Nat.ltb_ge p (ends (fst g)))) in C by lia. rewrite andb_false_r in C. rewrite (proj2 (Nat.ltb_ge q (ends (fst g)))) by lia. rewrite andb_false_r. apply (IH _ _ _ _ T2); auto; lia.
  - destruct (Nat.eq_dec p q) as [->|Np].
    { (* nothing is written *)
      assert (E : piece t q q g = []) by (destruct g as [x src]; unfold TRPairs.piece; cbn [fst] in *; rewrite (proj2 (Nat.ltb_ge _ _)) by lia; reflexivity). rewrite E, (high_piece t q q l _ T2) by lia. cbn [fold_left]. auto. }
    destruct w as [d c p0 k]. cbn [w_ok w_pos w_cur] in *. subst k p0. rewrite <- T1 in *.
    set (z := Nat.min q (ends (fst g))). assert (Lz : p < z) by (unfold z; lia).
    assert (W : exists d', puts_ (piece t p q g) (Wr d c p true) = Wr d' (if z =? ends (fst g) then None else Some (ri_group (fst g), last_ (ri_rsp (fst g)), ri_at (fst g))) z true).
    { destruct g as [x src]. unfold TRPairs.piece. cbn [fst] in *. rewrite Nat.max_l by lia. fold z. rewrite (proj2 (Nat.ltb_lt _ _) Lz). rewrite !fold_left_app.
      assert (Op : puts_ (if p =? ri_at x then [@ECommit Init.Byte.byte (Open (ri_group x) (last_ (ri_rsp x)) (named cd sd t src))] else []) (Wr d c p true) = Wr d (Some (ri_group x, last_ (ri_rsp x), ri_at x)) p true).
      { destruct (Nat.eqb_spec p (ri_at x)) as [Ep|Ep].
        - cbn [at_ fst] in C. rewrite (proj2 (Nat.ltb_ge (ri_at x) p)) in C by lia. cbn [andb] in C. rewrite (low_none _ _ _ T2) in C by lia. subst c p. reflexivity.
        - cbn [at_ fst] in C. rewrite (proj2 (Nat.ltb_lt (ri_at x) p)), (proj2 (Nat.ltb_lt p (ends x))) in C by lia. cbn [andb] in C. subst c. reflexivity. }
      rewrite Op. cbn [fold_left writes_on]. rewrite Nat.eqb_refl. cbn [andb]. rewrite slice_len by (unfold ends, z in *; cbn [fst] in *; unfold ends in *; lia). replace (p + (z - p)) with z by lia.
      destruct (z =? ends x); cbn [fold_left writes_on]; rewrite ?Nat.eqb_refl; eauto. }
    destruct W as (d' & ->). destruct (Nat.lt_ge_cases q (ends (fst g))) as [R|R].
    + rewrite (high_piece t p q l _ T2) by lia. assert (z = q) as -> by (unfold z; lia). rewrite (proj2 (Nat.eqb_neq _ _)) by lia. cbn [fold_left w_ok w_pos w_cur at_]. rewrite (proj2 (Nat.ltb_lt (ri_at (fst g)) q)), (proj2 (Nat.ltb_lt q (ends (fst g)))) by lia. auto.
    + assert (z = ends (fst g)) as -> by (unfold z; lia). rewrite Nat.eqb_refl. cbn [at_]. rewrite (proj2 (Nat.ltb_ge q (ends (fst g)))) by lia. rewrite andb_false_r.
      rewrite (low_piece t q l _ p T2) by lia. apply (IH _ _ _ _ T2); cbn [w_ok w_pos w_cur]; auto; try lia. symmetry. apply (low_none _ _ _ T2). lia.
Qed.
Lemma at_more (l l' : list given) a p : Tiles a (insts_ (l ++ l')) -> p <= a + len (texts (insts_ l)) -> at_ (l ++ l') p = at_ l p.
Proof.
  revert a. induction l as [|g l IH]; intros a T L; [cbn [app] in *; apply (low_none _ _ _ T); cbn in L; lia|]. rewrite texts_one in L. cbn [app map Tiles] in T. destruct T as [T1 T2]. cbn [mi_at] in T1. change (mi_end (IRsp (fst g))) with (ends (fst g)) in T2.
  cbn [app at_]. destruct (_ && _) eqn:E; [reflexivity|]. destruct (Nat.lt_ge_cases p (ends (fst g))) as [Q|Q]; [|apply (IH _ T2); unfold ends in *; lia]. rewrite !(low_none _ (ends (fst g))); auto; try lia. rewrite !map_app in T2. exact (proj1 (proj1 (tiles_app _ _ _) T2)).
Qed.
(** The responses generated lie one after the other, and what was written
    is a first part of them. *)
Lemma given_lie t s : PairR t s -> Tiles 0 (insts_ (gives (F := F) t)) /\ texts (insts_ (gives (F := F) t)) = outs ToClient (down_ev (F := F) t) ++ to_go ToClient (p_dn s).
Proof.
  intros R. pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. cbn [p_dn] in Rd. destruct (mades_lie _ _ _ ToClient _ _ Rd) as [T Tx]. pose proof (given_recorded _ _ _ _ _ _ _ _ _ R) as Gi. cbn [f_puts h1_front] in Gi.
  assert (Md : mades ToClient (down_ev (F := F) t) = insts_ (gives (F := F) t)) by (rewrite Gi; unfold mades; clear; induction (down_ev t) as [|a l IH]; [reflexivity|]; cbn [flat_map]; now rewrite IH, map_app). now rewrite Md in *.
Qed.
Lemma wrote_one t e : wrote (t ++ [e]) = wrote t + len (outs ToClient (@ev_down F e)).
Proof. unfold TRPairs.wrote, down_ev, outs. rewrite flat_one, flat_map_app. apply length_app. Qed.
Lemma quiet_below t e : (forall y, e <> PDown (F := F) (XsWrite y)) -> forall w, puts_ (below cd sd t e) w = w.
Proof. intros N w. destruct e as [e| | | | | |]; try reflexivity. destruct e; try reflexivity; [destruct w as [? ? ? ?]; reflexivity|destruct w as [? ? ? ?]; reflexivity|now destruct (N v)]. Qed.
Theorem tell_writer t s : PairR t s -> w_ok (TRReader.written (tell t)) = true /\ w_pos (TRReader.written (tell t)) = wrote t /\ w_cur (TRReader.written (tell t)) = at_ (gives (F := F) t) (wrote t).
Proof.
  intros R. induction R as [|t s e s' R IH S]; [repeat split|]. pose proof (Jt_step _ _ _ _ _ _ _ _ _ _ _ R S) as R'. destruct IH as (K & P & C).
  destruct (given_lie _ _ R) as [T Tx]. destruct (given_lie _ _ R') as [T' Tx']. rewrite tell_one. unfold TRReader.written in *. rewrite fold_left_app. cbn [fold_left]. assert (Up : forall w x, writes_on w (@EUp Init.Byte.byte x) = w) by (intros [? ? ? ?] ?; reflexivity). rewrite Up.
  assert (Lw : wrote t <= 0 + len (texts (insts_ (gives (F := F) t)))) by (rewrite Tx, length_app; unfold TRPairs.wrote; lia).
  assert (Gm : at_ (gives (F := F) (t ++ [e])) (wrote t) = at_ (gives (F := F) t) (wrote t)) by (unfold gives in *; rewrite flat_one in *; exact (at_more _ _ _ _ T' Lw)).
  assert (Q : (exists y, e = PDown (F := F) (XsWrite y)) \/ forall y, e <> PDown (F := F) (XsWrite y)) by (destruct e as [e| | | | | |]; try (right; discriminate); destruct e; try (right; discriminate); left; eauto).
  destruct Q as [(y & ->)|N].
  - assert (Eg : gives (F := F) (t ++ [PDown (F := F) (XsWrite y)]) = gives (F := F) t) by (unfold gives; rewrite flat_one; apply app_nil_r). rewrite Eg in *. rewrite wrote_one. cbn [ev_down outs flat_map put]. rewrite app_nil_r.
    cbn [below]. apply (go_on t _ 0 _ _ _ T); auto; try lia. cbn [Nat.add]. refine (Nat.le_trans _ _ _ _ (Nat.eq_le_incl _ _ (eq_sym (f_equal (@List.length _) Tx')))). rewrite length_app. unfold down_ev. rewrite flat_one. unfold outs. rewrite flat_map_app. cbn [ev_down flat_map put]. rewrite app_nil_r, length_app. unfold TRPairs.wrote, down_ev, outs. apply Nat.le_add_r.
  - rewrite (quiet_below _ _ N). assert (Wo : wrote (t ++ [e]) = wrote t).
    { rewrite wrote_one. replace (outs ToClient (@ev_down F e)) with (@nil Init.Byte.byte); [cbn; lia|]. destruct S as [d ups0 e d' _ _|d ups0 e d' srcs _ Pu _| | |s e s' In S]; try reflexivity.
      - cbn. destruct e; try reflexivity. now destruct (N v).
      - cbn. destruct e; try reflexivity. now destruct Pu.
      - destruct e; try discriminate In; reflexivity. }
    rewrite Wo, Gm. auto.
Qed.
Corollary tell_serial t s : PairR t s -> Serial2 (story_of (tell t)).
Proof. intros R. apply agree_story. exact (proj1 (tell_writer _ _ R)). Qed.
Theorem tell_known t s : PairR t s -> Consistent ref (story_of (tell t)) -> Each ref (story_of (tell t)) /\ Covered (story_of (tell t)).
Proof. intros R C. pose proof (tell_serial _ _ R) as S. split; [exact (serial_each ref _ S C)|exact (serial_covered ref _ S)]. Qed.
(** So here the three answers of a telling are two. *)
Corollary tell_settled t s : PairR t s -> (SafeE ref (tell t) <-> Settled ref (tell t)) /\ ~ Unknown ref (tell t).
Proof. intros R. split; [split; [intros H; split; [exact H|exact (tell_known _ _ R (se_down _ _ H))]|intros H; exact (proj1 H)]|]. intros (_ & _ & N). exact (N (serial_covered ref _ (tell_serial _ _ R))). Qed.

(** ** Where a response comes from *)
(** What is made of a response received was made when that had been read to
    its end.  This is a condition on what executions are spoken of; an
    intermediary that hands on what is still arriving is outside it. *)
Definition whole_view (h : hand) : bool := match h_view h with HFXProxy.Read _ _ => true | Arriving _ => false end.
Definition whole_src (t : list (pev F)) (src : HFXProxy.source) : bool := match src with OfHand k => match nth_error (picks t) k with Some h => whole_view h | None => false end | _ => true end.
Definition read_wholeb (t : list (pev F)) : bool := forallb (fun g : given => whole_src t (snd g)) (gives (F := F) t).
Definition Read_whole (t : list (pev F)) : Prop := read_wholeb t = true.
Definition Its_own (t : list (pev F)) (x : HFXRun.rinst) (src : HFXProxy.source) : Prop := (src = HFXProxy.Own \/ exists k, src = InPlace k) /\ exists t1 t2, t = t1 ++ t2 /\ GivenOf G t1 x src.
Definition Known_from (t : list (pev F)) (src : HFXProxy.source) (h : hand) (n : nat) (r : response) : Prop := (exists k, src = OfHand k) /\ read_of t src = Some (h, n, r).
Theorem source_known t s x src : PairR t s -> Read_whole t -> In (x, src) (gives (F := F) t) -> Its_own t x src \/ exists h n r, Known_from t src h n r.
Proof.
  intros R W I. unfold Read_whole, read_wholeb in W. rewrite forallb_forall in W. specialize (W _ I). cbn [snd] in W. apply In_nth_error in I as (m & N). destruct (given_before _ _ _ _ _ _ _ _ _ _ _ _ R N) as (t1 & e & srcs & t2 & E & _ & Gv).
  destruct src as [|k|k]; [left; split; [now left|exists t1, (PGive e srcs :: t2); auto]| |left; split; [right; eauto|exists t1, (PGive e srcs :: t2); auto]].
  right. cbn [whole_src] in W. unfold Known_from, TRPairs.read_of. destruct (nth_error (picks t) k) as [h|]; [|discriminate W]. unfold whole_view in W. destruct (h_view h) as [n r|]; [|discriminate W]. exists h, n, r. split; [eauto|reflexivity].
Qed.
(** And no other way: without it there is a response made of one received
    of which nothing can be said. *)
Theorem source_gap t s : PairR t s -> ~ Read_whole t -> exists x k h hd, In (x, OfHand k) (gives (F := F) t) /\ nth_error (picks t) k = Some h /\ h_view h = Arriving hd /\ read_of t (OfHand k) = None.
Proof.
  intros R N. unfold Read_whole, read_wholeb in N. apply Bool.not_true_is_false in N. assert (X : exists g, In g (gives (F := F) t) /\ whole_src t (snd g) = false).
  { revert N. generalize (gives (F := F) t). intros l. induction l as [|g l IH]; intros N; [discriminate N|]. cbn in N. apply andb_false_iff in N as [N|N]; [exists g; split; [now left|exact N]|]. destruct (IH N) as (g' & I & W). exists g'. split; [now right|exact W]. }
  destruct X as ([x src] & I & W). cbn [snd] in W. destruct src as [|k|k]; try discriminate W. pose proof I as J. apply In_nth_error in J as (m & Nm). destruct (given_before _ _ _ _ _ _ _ _ _ _ _ _ R Nm) as (t1 & e & srcs & t2 & E & _ & (h & Nh & _)).
  assert (P : nth_error (picks t) k = Some h) by (rewrite E; destruct (records_kept F t1 (PGive e srcs :: t2)) as (_ & Ep & _); rewrite Ep; exact (nth_kept _ _ _ _ Nh)).
  cbn [whole_src] in W. rewrite P in W. unfold whole_view in W. destruct (h_view h) as [n r|hd] eqn:V; [discriminate W|]. exists x, k, h, hd. repeat split; auto. cbn [TRPairs.read_of]. now rewrite P, V.
Qed.
Lemma read_whole_back t t' s : PairR (t ++ t') s -> Read_whole (t ++ t') -> Read_whole t.
Proof.
  intros R W. unfold Read_whole, read_wholeb in *. rewrite forallb_forall in *. intros [x src] I. assert (I' : In (x, src) (gives (F := F) (t ++ t'))) by (unfold gives; rewrite flat_map_app; apply in_or_app; now left). specialize (W _ I'). cbn [snd] in *.
  destruct src as [|k|k]; try reflexivity. destruct (joint_app _ _ _ _ _ _ _ _ _ _ R) as (s0 & R0). apply In_nth_error in I as (m & Nm). destruct (given_before _ _ _ _ _ _ _ _ _ _ _ _ R0 Nm) as (t1 & e & srcs & t2 & E & _ & (h & Nh & _)).
  assert (P : nth_error (picks t) k = Some h) by (rewrite E; destruct (records_kept F t1 (PGive e srcs :: t2)) as (_ & Ep & _); rewrite Ep; exact (nth_kept _ _ _ _ Nh)).
  cbn [whole_src] in *. destruct (records_kept F t t') as (_ & Ep & _). rewrite Ep, (nth_kept _ _ _ _ P) in W. now rewrite P.
Qed.
(** The client threw away no octet that it had no request for.  After it
    did, what it files next is not where the telling has it. *)
Definition no_extra (e : xev) : bool := match e with XcExtra a z => z <=? a | _ => true end.
Definition straightb (t : list (pev F)) : bool := forallb no_extra (down_ev (F := F) t).
Definition Straight (t : list (pev F)) : Prop := straightb t = true.
Lemma straight_back t t' : Straight (t ++ t') -> Straight t.
Proof. unfold Straight, straightb, down_ev. rewrite flat_map_app, forallb_app, andb_true_iff. tauto. Qed.

(** ** The three answers *)
Local Abbreviation SafeW_ := (SafeW cd sd own ref).
Definition Enough (t : list (pev F)) : Prop := Read_whole t /\ Straight t /\ Each ref (story_of (tell t)) /\ Covered (story_of (tell t)).
Definition Secure (t : list (pev F)) : Prop := SafeW_ t /\ Enough t.
Definition Desync (t : list (pev F)) : Prop := ~ SafeW_ t.
Definition Unsettled (t : list (pev F)) : Prop := SafeW_ t /\ ~ Enough t.
Theorem one_of_three t : ~ (Secure t /\ Desync t) /\ ~ (Secure t /\ Unsettled t) /\ ~ (Desync t /\ Unsettled t).
Proof. unfold Secure, Desync, Unsettled. tauto. Qed.
(** What has to be looked at besides [SafeW]: the two conditions on the
    execution, and no more. *)
Theorem enough_is t s : PairR t s -> SafeW_ t -> (Enough t <-> Read_whole t /\ Straight t).
Proof. intros R [H _]. unfold Enough. pose proof (tell_known _ _ R (se_down _ _ H)). tauto. Qed.
Theorem secure_or_not t s : PairR t s -> SafeW_ t -> Secure t \/ Unsettled t.
Proof.
  intros R H. unfold Secure, Unsettled. rewrite (enough_is _ _ R H). unfold Read_whole, Straight. destruct (read_wholeb t); destruct (straightb t); [left; auto|right..]; (split; [exact H|]); intros [A B]; discriminate.
Qed.
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Theorem desync_stays t t' s : PairR (t ++ t') s -> Desync t -> Desync (t ++ t').
Proof. exact (wholly_stays rd ru cd sd cu su G own ref Su t t' s Sd). Qed.
Theorem secure_back t t' s : PairR (t ++ t') s -> Secure (t ++ t') -> ~ Desync t /\ ~ Unsettled t.
Proof.
  intros R (H & W & St & _). split; [intros N; exact (desync_stays _ _ _ R N H)|]. intros [Ht N]. destruct (joint_app _ _ _ _ _ _ _ _ _ _ R) as (s0 & R0). apply N. apply (enough_is _ _ R0 Ht). split; [exact (read_whole_back _ _ _ R W)|exact (straight_back _ _ St)].
Qed.

(** ** Where each octet is *)
Definition owner_of (g : given) : list nat := repeat (ri_group (fst g)) (len (ri_text (fst g))).
Lemma told_owners (l l' : list ev) : owners (story_of (l ++ l')) = owners (story_of l) ++ owners (story_of l').
Proof. unfold owners, story_of. now rewrite map_app, flat_map_app. Qed.
Lemma piece_owners t p q (g : given) : owners (story_of (piece t p q g)) = repeat (ri_group (fst g)) (Nat.min q (ends (fst g)) - Nat.max p (ri_at (fst g))).
Proof.
  destruct g as [x src]. unfold TRPairs.piece. cbn [fst]. destruct (Nat.ltb_spec (Nat.max p (ri_at x)) (Nat.min q (ends x))) as [L|L]; [|now replace (Nat.min q (ends x) - Nat.max p (ri_at x)) with 0 by lia].
  rewrite !told_owners. replace (owners (story_of (if _ =? ri_at x then _ else _))) with (@nil nat) by (now destruct (_ =? ri_at x)). replace (owners (story_of (if _ =? ends x then _ else _))) with (@nil nat) by (now destruct (_ =? ends x)).
  cbn. rewrite !app_nil_r. f_equal. apply slice_len. unfold ends in *. lia.
Qed.
Lemma nth_repeat_in (x n p : nat) : p < n -> nth_error (repeat x n) p = Some x.
Proof. revert p. induction n as [|n IH]; intros [|p] L; try lia; [reflexivity|]. cbn. apply IH. lia. Qed.
(** Of what lies one after the other, the piece at a position. *)
Lemma piece_at t (l : list given) : forall a p q v, Tiles a (insts_ l) -> a <= p -> p <= v < q -> v < a + len (texts (insts_ l)) ->
  exists g, In g l /\ ri_at (fst g) <= v < ends (fst g) /\ nth_error (owners (story_of (flat_map (piece t p q) l))) (v - p) = Some (ri_group (fst g)) /\
    nth_error (texts (insts_ l)) (v - a) = nth_error (ri_text (fst g)) (v - ri_at (fst g)).
Proof.
  induction l as [|g l IH]; intros a p q v T La Lv Lt; [cbn in Lt; lia|]. rewrite texts_one in Lt. cbn [map Tiles] in T. destruct T as [T1 T2]. cbn [mi_at] in T1. change (mi_end (IRsp (fst g))) with (ends (fst g)) in T2. assert (En : ends (fst g) = a + len (ri_text (fst g))) by (unfold ends; lia).
  cbn [flat_map]. rewrite told_owners, piece_owners. unfold texts. cbn [map concat mi_text]. fold (texts (insts_ l)). destruct (Nat.lt_ge_cases v (ends (fst g))) as [Q|Q].
  - exists g. split; [now left|]. split; [lia|]. rewrite !nth_error_app1 by (rewrite ?repeat_length; lia). split; [apply nth_repeat_in; lia|now rewrite T1].
  - destruct (Nat.le_ge_cases (ends (fst g)) p) as [Z|Z].
    + replace (Nat.min q (ends (fst g)) - Nat.max p (ri_at (fst g))) with 0 by lia. cbn [repeat app]. destruct (IH _ p q v T2 Z Lv ltac:(lia)) as (g' & I & L & E1 & E2). exists g'. split; [now right|]. split; [exact L|]. split; [exact E1|]. rewrite nth_error_app2 by lia. rewrite <- E2. f_equal. lia.
    + destruct (IH _ (ends (fst g)) q v T2 (Nat.le_refl _) ltac:(lia) ltac:(lia)) as (g' & I & L & E1 & E2). exists g'. split; [now right|]. split; [exact L|]. rewrite (low_piece t q l _ p T2 Z). split.
      * rewrite nth_error_app2 by (rewrite repeat_length; lia). rewrite repeat_length. rewrite <- E1. f_equal. lia.
      * rewrite nth_error_app2 by lia. rewrite <- E2. f_equal. lia.
Qed.
(** What is on the way down at position [p]: the response that it is of,
    which was put out, and for whom. *)
Definition On_way (t : list (pev F)) (p : nat) (x : HFXRun.rinst) (src : HFXProxy.source) : Prop :=
  In (x, src) (gives (F := F) t) /\ Put_out cd sd t x src /\ ri_at x <= p < ends x /\ nth_error (outs ToClient (down_ev (F := F) t)) p = nth_error (ri_text x) (p - ri_at x).
Lemma quiet_owners t e : (forall y, e <> PDown (F := F) (XsWrite y)) -> owners (story_of (below cd sd t e)) = [].
Proof. intros N. destruct e as [e| | | | | |]; try reflexivity. destruct e; try reflexivity. now destruct (N v). Qed.
Theorem on_way t s : PairR t s -> len (owners (story_of (tell t))) = wrote t /\ forall p, p < wrote t -> exists x src, On_way t p x src /\ nth_error (owners (story_of (tell t))) p = Some (ri_group x).
Proof.
  intros R. assert (Ln : forall t s, PairR t s -> len (owners (story_of (tell t))) = wrote t).
  { intros t0 s0 R0. rewrite owners_len. destruct (story_reads (tell t0)) as (E & _). rewrite E, (tell_octets _ _ _ _ _ _ _ own _ _ R0). reflexivity. }
  split; [exact (Ln _ _ R)|]. induction R as [|t s e s' R IH S]; intros p Lp; [cbn in Lp; lia|]. pose proof (Jt_step _ _ _ _ _ _ _ _ _ _ _ R S) as R'. rewrite tell_one.
  assert (Eo : owners (story_of (tell t ++ EUp (turn_of cd sd own t e) :: below cd sd t e)) = owners (story_of (tell t)) ++ owners (story_of (below cd sd t e))) by (rewrite told_owners; reflexivity). rewrite Eo.
  destruct (Nat.lt_ge_cases p (wrote t)) as [Q|Q].
  - destruct (IH _ Q) as (x & src & (I & (t1 & y & t2 & Et & I1 & Ov) & L & O) & W). exists x, src. split; [|rewrite nth_error_app1 by (rewrite (Ln _ _ R); exact Q); exact W]. split; [unfold gives; rewrite flat_one; apply in_or_app; now left|].
    split; [exists t1, y, (t2 ++ [e]); split; [rewrite Et, <- app_assoc; reflexivity|auto]|]. split; [exact L|]. rewrite <- O. unfold down_ev, outs. rewrite flat_one, flat_map_app. apply nth_error_app1. exact Q.
  - assert (D : (exists y, e = PDown (F := F) (XsWrite y)) \/ forall y, e <> PDown (F := F) (XsWrite y)) by (destruct e as [e| | | | | |]; try (right; discriminate); destruct e; try (right; discriminate); left; eauto).
    destruct D as [(y & ->)|N].
    + destruct (given_lie _ _ R) as [T Tx]. destruct (given_lie _ _ R') as [T' Tx']. assert (Eg : gives (F := F) (t ++ [PDown (F := F) (XsWrite y)]) = gives (F := F) t) by (unfold gives; rewrite flat_one; apply app_nil_r). rewrite Eg in *.
      assert (Wr : wrote (t ++ [PDown (F := F) (XsWrite y)]) = wrote t + len y) by (rewrite wrote_one; cbn; now rewrite app_nil_r). rewrite Wr in *.
      destruct (piece_at t _ 0 (wrote t) (wrote t + len y) p T (Nat.le_0_l _) ltac:(lia)) as ([x src] & I & L & E1 & E2).
      { cbn [Nat.add]. refine (Nat.lt_le_trans _ _ _ Lp _). refine (Nat.le_trans _ _ _ _ (Nat.eq_le_incl _ _ (eq_sym (f_equal (@List.length _) Tx')))). rewrite length_app. rewrite <- Wr. apply Nat.le_add_r. }
      cbn [fst] in *. exists x, src. split; [|rewrite nth_error_app2 by (rewrite (Ln _ _ R); lia); rewrite (Ln _ _ R); exact E1]. split; [rewrite Eg; exact I|]. split; [exists t, y, []; split; [reflexivity|]; split; [exact I|]; unfold ends in *; lia|]. split; [exact L|].
      rewrite Nat.sub_0_r in E2. rewrite <- E2. refine (eq_trans _ (f_equal (fun l => nth_error l p) (eq_sym Tx'))). symmetry. apply nth_error_app1. rewrite <- Wr in Lp. exact Lp.
    + exfalso. pose proof (Ln _ _ R') as Z. rewrite tell_one, Eo, (quiet_owners _ _ N), app_nil_r, (Ln _ _ R) in Z. lia.
Qed.

(** ** What the client files *)
Lemma file_reads t e : files (below cd sd t e) = map (fun x => let '(i, fin, a, z) := x in (i, fin, z - a)) (match e with PDown (XcRead i _ a z fin _) | PDown (XcSkip i _ a z fin _) => [(i, fin, a, z)] | _ => [] end).
Proof.
  destruct e as [e| | | | | |]; try reflexivity. destruct e; try reflexivity. cbn [below]. induction (gives (F := F) t) as [|[x src] l IH]; [reflexivity|]. cbn [flat_map]. unfold files in *. rewrite flat_map_app, IH, app_nil_r. unfold TRPairs.piece.
  destruct (_ <? _); [|reflexivity]. rewrite !flat_map_app. destruct (_ =? ri_at x); destruct (_ =? ends x); reflexivity.
Qed.
Theorem place_told t s : PairR t s -> Straight t -> forall i a z, In (i, a, z) (took_in (down_ev (F := F) t)) -> exists k f, nth_error (files (tell t)) k = Some (i, f, z - a) /\ gone (firstn k (files (tell t))) = a /\ a <= z <= wrote t.
Proof.
  intros R. enough (H : Straight t -> gone (files (tell t)) = kpos (fst (p_dn s)) /\ forall i a z, In (i, a, z) (took_in (down_ev (F := F) t)) -> exists k f, nth_error (files (tell t)) k = Some (i, f, z - a) /\ gone (firstn k (files (tell t))) = a /\ a <= z <= wrote t) by (intros St; exact (proj2 (H St))).
  induction R as [|t s e s' R IH S]; intros St; [split; [reflexivity|intros i a z []]|]. destruct (IH (straight_back _ _ St)) as [Gn H]. clear IH. rewrite tell_one.
  assert (Ef : files (tell t ++ EUp (turn_of cd sd own t e) :: below cd sd t e) = files (tell t) ++ files (below cd sd t e)) by (unfold files; rewrite flat_map_app; reflexivity). rewrite Ef.
  assert (Mo : wrote t <= wrote (t ++ [e])) by (rewrite wrote_one; lia).
  assert (Old : forall i a z, In (i, a, z) (took_in (down_ev (F := F) t)) -> exists k f, nth_error (files (tell t) ++ files (below cd sd t e)) k = Some (i, f, z - a) /\ gone (firstn k (files (tell t) ++ files (below cd sd t e))) = a /\ a <= z <= wrote (t ++ [e])).
  { intros i a z I. destruct (H _ _ _ I) as (k & f & N & Go & L). exists k, f. assert (Lk : k < len (files (tell t))) by (apply nth_error_Some; congruence). rewrite nth_error_app1 by exact Lk. rewrite firstn_app. replace (k - len (files (tell t))) with 0 by lia. cbn [firstn]. rewrite app_nil_r. split; [exact N|]. split; [exact Go|lia]. }
  pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. pose proof (proj2 (both_begin _ _ _ _ _ Rd)) as Be. pose proof (state_outs _ _ _ ToClient _ _ Rd) as So. pose proof (proj2 (in_kept _ _ _ _ _ Rd)) as Ke.
  assert (Al : len (c_all (fst (p_dn s))) <= wrote t). { destruct Be as (w & E). apply (f_equal (@List.length _)) in E. rewrite length_app in E. cbn [s_side] in So. unfold TRPairs.wrote. rewrite <- So. lia. }
  assert (New : forall i a z f, files (below cd sd t e) = [(i, f, z - a)] -> a = kpos (fst (p_dn s)) -> a <= z <= len (c_all (fst (p_dn s))) -> took_in (@ev_down F e) = [(i, a, z)] -> kpos (fst (p_dn s')) = z ->
    gone (files (tell t) ++ files (below cd sd t e)) = kpos (fst (p_dn s')) /\ forall i a z, In (i, a, z) (took_in (down_ev (F := F) (t ++ [e]))) -> exists k f, nth_error (files (tell t) ++ files (below cd sd t e)) k = Some (i, f, z - a) /\ gone (firstn k (files (tell t) ++ files (below cd sd t e))) = a /\ a <= z <= wrote (t ++ [e])).
  { intros i a z f E Ea Lz Tk Kp. split; [rewrite gone_app, Gn, E, Kp; cbn; lia|]. intros i0 a0 z0 I. unfold down_ev, took_in in I. rewrite flat_one, flat_map_app in I. apply in_app_or in I as [I|I]; [exact (Old _ _ _ I)|]. change (In (i0, a0, z0) (took_in (@ev_down F e))) in I. rewrite Tk in I. destruct I as [[= <- <- <-]|[]].
    exists (len (files (tell t))), f. rewrite nth_error_app2, Nat.sub_diag, E by lia. split; [reflexivity|]. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r, Gn. split; [now symmetry|lia]. }
  assert (Same_ : files (below cd sd t e) = [] -> took_in (@ev_down F e) = [] -> kpos (fst (p_dn s')) = kpos (fst (p_dn s)) ->
    gone (files (tell t) ++ files (below cd sd t e)) = kpos (fst (p_dn s')) /\ forall i a z, In (i, a, z) (took_in (down_ev (F := F) (t ++ [e]))) -> exists k f, nth_error (files (tell t) ++ files (below cd sd t e)) k = Some (i, f, z - a) /\ gone (firstn k (files (tell t) ++ files (below cd sd t e))) = a /\ a <= z <= wrote (t ++ [e])).
  { intros E Tk Kp. split; [rewrite E, app_nil_r, Gn; now symmetry|]. intros i0 a0 z0 I. unfold down_ev, took_in in I. rewrite flat_one, flat_map_app in I. apply in_app_or in I as [I|I]; [exact (Old _ _ _ I)|]. change (In (i0, a0, z0) (took_in (@ev_down F e))) in I. rewrite Tk in I. destruct I. }
  assert (Fb : files (below cd sd t e) = map (fun x => let '(i, fin, a, z) := x in (i, fin, z - a)) (match e with PDown (XcRead i _ a z fin _) | PDown (XcSkip i _ a z fin _) => [(i, fin, a, z)] | _ => [] end)) by apply file_reads.
  destruct S as [d ups0 e d' S P|d ups0 e d' srcs S P _| | |s e s' In_ S]; try (apply Same_; first [exact Fb|reflexivity]).
  - pose proof S as (_ & Ed & Fa). rewrite Ed in *. destruct d as [k v]. cbn [p_dn fst snd xapply] in *. destruct e; cbn [xfacts fst snd] in Fa; cbn [map] in Fb;
      try (apply Same_; [exact Fb|reflexivity|cbn [kapply]; unfold kpos in *; cbn [c_all c_in with_mode]; rewrite ?length_app; lia]).
    + destruct Fa as (-> & -> & L & _). refine (New _ _ _ _ Fb eq_refl _ eq_refl _); [lia|]. cbn [kapply]. unfold kpos in *. cbn [c_all c_in with_mode]. rewrite ?length_skipn. lia.
    + destruct Fa as (-> & -> & L & _). refine (New _ _ _ _ Fb eq_refl _ eq_refl _); [lia|]. cbn [kapply]. unfold kpos in *. cbn [c_all c_in with_mode]. rewrite ?length_skipn. lia.
    + destruct Fa as (-> & -> & _). apply Same_; [exact Fb|reflexivity|]. unfold Straight, straightb, down_ev in St. rewrite flat_one, forallb_app in St. apply andb_true_iff in St as [_ St]. cbn in St. rewrite andb_true_r in St. apply Nat.leb_le in St. cbn [kapply]. unfold kpos in *. cbn [c_all c_in with_mode]. rewrite ?length_skipn. lia.
  - pose proof S as (_ & Ed & Fa). rewrite Ed in *. destruct d as [k v]. cbn [p_dn fst snd xapply f_puts h1_front] in *. destruct e; try (exfalso; apply P; reflexivity); apply Same_; first [exact Fb|reflexivity].
  - assert (E : p_dn s' = p_dn s) by (destruct S; try discriminate In_; reflexivity). rewrite E in *. destruct e; try discriminate In_; apply Same_; first [exact Fb|reflexivity].
Qed.

(** ** End to end *)
(** The client reads the octets from [a] to [z] as a response to its
    request [i].  Each of them is of a response that the intermediary wrote
    for [i], and is at its place in it; and that response is either one that
    the intermediary declares its own, or made of one read whole for a
    request sent for [i], every octet of which rests on such requests. *)
Definition Right_from (t : list (pev F)) (i : nat) (x : HFXRun.rinst) (src : HFXProxy.source) : Prop :=
  Its_own t x src \/ exists h n r, Known_from t src h n r /\ Sent_for cd sd own t h i /\
    exists y, nth_error (reads_in (up_ev (h_conn h) t)) n = Some y /\ rd_owner y = h_for h /\ rd_rsp y = r /\ forall q, rd_from y <= q < rd_to y -> RestsFor (ups (tell t)) (h_conn h) q i.
Theorem secure_right t s : PairR t s -> Secure t -> forall i a z p, In (i, a, z) (took_in (down_ev (F := F) t)) -> a <= p < z ->
  exists x src, On_way t p x src /\ nth_error (owners (story_of (tell t))) p = Some i /\ ri_group x = i /\ Right_from t i x src /\ Rests (down_ev (F := F) t) p i.
Proof.
  intros R ((H & Dn) & W & St & _) i a z p I Lp. destruct (place_told _ _ R St _ _ _ I) as (k & f & N & Go & Lz). destruct (proj2 (on_way _ _ R) p ltac:(lia)) as (x & src & O & Ow).
  pose proof (proj1 (whole_safe _ _ _ _ _ _ _ own ref _ _ R) H) as (Up & Gb & _ & _ & D).
  assert (Eg : ri_group x = i). { pose proof (proj1 (proj1 (consistent_iff ref _) D)) as Ob. destruct (story_reads (tell t)) as (_ & Fi & _). apply (Ob k i f (z - a) p (ri_group x)); [now rewrite Fi| |exact Ow]. unfold from_. rewrite Fi, Go. lia. }
  exists x, src. split; [exact O|]. split; [now rewrite <- Eg|]. split; [exact Eg|]. split; [|exact (down_right cd sd t Dn _ _ _ _ I Lp)].
  destruct O as (Gx & Po & _). destruct (source_known _ _ _ _ R W Gx) as [Ow_|(h & n & r & Kn)]; [now left|right]. exists h, n, r. split; [exact Kn|]. destruct Kn as [_ Rd]. pose proof (Gb _ _ _ _ _ Po Rd) as Sf. rewrite Eg in Sf. split; [exact Sf|].
  destruct (read_there _ _ _ _ _ _ _ _ _ _ _ _ _ R Rd) as (_ & e & fin & _ & _ & _ & Nr & _). eexists. split; [exact Nr|]. split; [reflexivity|]. split; [reflexivity|]. cbn [rd_from rd_to]. intros q Lq.
  assert (Tk : In (h_for h, h_at h, e) (took_in (up_ev (h_conn h) t))). { apply nth_error_In in Nr. unfold reads_in in Nr. apply in_flat_map in Nr as (w & Iz & J). unfold took_in. apply in_flat_map. exists w. split; [exact Iz|]. destruct w; try (destruct J; fail). destruct J as [J|[]]. injection J as -> -> -> -> ->. now left. }
  destruct (proj1 (proj2 (Up (h_conn h))) _ _ _ _ Tk Lq) as (a' & w & Ea & Al). exists a', w. rewrite tell_wire. split; [exact Ea|]. intros q' Lq'. exists (h_for h). split; [exact (Al _ Lq')|]. now apply (asked_there _ _ _ _ _ _ _ own _ _ _ R).
Qed.
End Whole.
